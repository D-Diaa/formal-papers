/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.GardingRegularization
public import PaperLib.Analysis.Sobolev.Duality.Divergence
public import TauCeti.Analysis.PDE.Spectrum.Sequence

import TauCeti.Analysis.PDE.Spectrum.Interval

/-!
# Non-Symmetric Dirichlet Spectrum, Symmetric `a.e.` Eigenbasis, and `H⁻¹` Divergence Duality

Spectral theory, uniform resolvent bounds, symmetric `a.e.` Hilbert eigenbases, `H⁻¹` divergence
representations, and unit-ball witnesses for `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` on bounded open
`Ω ⊆ ℝᵈ`, proved under standard Lean axioms:

1. **Non-symmetric Existence III & uniform resolvent bound**:
   `EllipticPDE.exists_countable_dirichletSpectrum_nonSymmetric`,
   `EllipticPDE.resolvent_bound_of_notMem_dirichletSpectrum`, and entrywise `L^∞` counterparts.
2. **Symmetric `a.e.` Dirichlet spectral theorem**:
   `EllipticPDE.exists_hilbertBasis_nat_isDirichletEigenvalue_monotone_ae` (`c ≥ 0` `a.e.`) and
   `EllipticPDE.exists_hilbertBasis_nat_isDirichletEigenvalue_monotone_of_ae` (arbitrary-sign `c`).
3. **`H⁻¹(Ω)` divergence representation & PDE specialization**:
   `TauCeti.W1p0.hneg_characterization`, `TauCeti.W1p0.hneg_characterization_coord`,
   `TauCeti.W1p0.exists_pure_divergence_eq_of_subset_ball`, and
   `EllipticPDE.dirichlet_eigen_divergence_specialization`.
4. **Unit-ball witnesses**: `EllipticPDE.unitBallOpens`, `EllipticPDE.coe_unitBallOpens`,
   `EllipticPDE.unitBall_zero_mem_spectrum_laplacian`,
   `EllipticPDE.unitBall_dim_zero_identity_zero_notMem_spectrum`,
   `EllipticPDE.unitBall_nonSymmetric_ae_witness`,
   `EllipticPDE.unitBall_1d_laplacian_resonance_witness`.
-/

public section

noncomputable section

open Bornology Filter Matrix MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace EllipticPDE

open TauCeti TauCeti.PDE

/-! ### Section 1: Non-Symmetric Existence III & Uniform Resolvent Bound -/

section NonSymmetricPDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section PrivateHelpers

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}
  (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  {C₀ γ₀ : ℝ} (hC₀ : 0 < C₀)
  (hgarding : ∀ w : W1p0 mu Omega 2,
    C₀ * ‖w‖ ^ 2 ≤ energyFormH1 a b c w.1 w.1 + γ₀ * ‖W1p.value w.1‖ ^ 2)

include hcoeff in
private lemma ker_energyFormH1L0_mass_sub_const {s : ℝ}
    (hs : ¬ IsDirichletEigenvalue mu Omega a b c s) (u : W1p0 mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1L0 (memLp_energyIntegrand_mass_sub_const hcoeff s) u v = 0) : u = 0 := by
  by_contra hne; refine hs ((isDirichletEigenvalue_iff s).mpr ⟨u, hne, fun v ↦ ?_⟩)
  have huv := hu v
  rwa [energyFormH1L0_apply, energyFormH1_mass_sub_const hcoeff s, sub_eq_zero] at huv

include hcoeff hgarding in
private lemma garding_mass_sub_const (s : ℝ) (w : W1p0 mu Omega 2) :
    C₀ * ‖w‖ ^ 2 ≤ energyFormH1L0 (memLp_energyIntegrand_mass_sub_const hcoeff s) w w +
      (γ₀ + s) * ‖W1p0.valueL w‖ ^ 2 := by
  have h1 := hgarding w
  have h2 : energyFormH1L0 (memLp_energyIntegrand_mass_sub_const hcoeff s) w w =
      energyFormH1 a b c w.1 w.1 - s * ‖W1p.value w.1‖ ^ 2 := by
    rw [energyFormH1L0_apply, energyFormH1_mass_sub_const hcoeff s, real_inner_self_eq_norm_sq]
  rw [h2, W1p0.valueL_apply]; linarith

include hOmega hcoeff hC₀ hgarding

private lemma pde_solvability_dual_iff_of_garding (s : ℝ) :
    ¬ IsDirichletEigenvalue mu Omega a b c s ↔
      ∀ ℓ : StrongDual ℝ (W1p0 mu Omega 2), ∃! u : W1p0 mu Omega 2,
        ∀ v : W1p0 mu Omega 2,
          energyFormH1 a b c u.1 v.1 = s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ℓ v := by
  constructor
  · intro hnot ℓ
    obtain ⟨u, hu, huniq⟩ := existsUnique_forall_energyFormH1L0_eq_of_garding hOmega
      (memLp_energyIntegrand_mass_sub_const hcoeff s) hC₀
      (garding_mass_sub_const hcoeff hgarding s)
      (ker_energyFormH1L0_mass_sub_const hcoeff hnot) ℓ
    refine ⟨u, fun v ↦ ?_, fun y hy ↦ huniq y fun v ↦ ?_⟩
    · have huv := hu v
      rwa [energyFormH1L0_apply, energyFormH1_mass_sub_const hcoeff s, sub_eq_iff_eq_add,
        add_comm] at huv
    · rw [energyFormH1L0_apply, energyFormH1_mass_sub_const hcoeff s, hy v]; ring
  · intro hall hs; obtain ⟨u, hu, heq⟩ := (isDirichletEigenvalue_iff s).mp hs
    have hval0 : W1p.value (0 : W1p mu Omega 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
    exact hu ((hall 0).unique (fun v ↦ by simpa using heq v) fun v ↦ by
      rw [Submodule.coe_zero, energyFormH1_zero_left, hval0, inner_zero_left, mul_zero,
        zero_apply, add_zero])

private lemma pde_existence_three_of_garding :
    ∃ S : Set ℝ, S.Countable ∧ S ⊆ Set.Ioi (-γ₀) ∧ (∀ C : ℝ, (S ∩ Set.Iic C).Finite) ∧
      (∀ s : ℝ, s ∈ S ↔ IsDirichletEigenvalue mu Omega a b c s) ∧
      (∀ s : ℝ, s ∉ S ↔ ∀ f : Lp ℝ 2 (mu.restrict Omega), ∃! u : W1p0 mu Omega 2,
        ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u.1 v.1 =
          s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ∫ x in Omega, f x * W1p.value v.1 x ∂mu) ∧
      (∀ s : ℝ, s ∉ S ↔ ∀ ℓ : StrongDual ℝ (W1p0 mu Omega 2), ∃! u : W1p0 mu Omega 2,
        ∀ v : W1p0 mu Omega 2,
          energyFormH1 a b c u.1 v.1 = s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ℓ v) := by
  have hg : ∀ w : W1p0 mu Omega 2,
      C₀ * ‖w‖ ^ 2 ≤ energyFormH1L0 hcoeff w w + γ₀ * ‖W1p0.valueL w‖ ^ 2 := fun w ↦ by
    rw [energyFormH1L0_apply hcoeff w w, W1p0.valueL_apply w]; exact hgarding w
  obtain ⟨hcount, hgt, hfin⟩ := spectrum_of_garding (V := W1p0 mu Omega 2)
    (H := Lp ℝ 2 (mu.restrict Omega)) (B := energyFormH1L0 hcoeff) (J := W1p0.valueL)
    (W1p0.isCompactOperator_valueL (by simp) hOmega) hC₀ hg
  have hS_sub : ∀ s : ℝ, IsDirichletEigenvalue mu Omega a b c s → ∃ u : W1p0 mu Omega 2, u ≠ 0 ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1L0 hcoeff u v = s * ⟪W1p0.valueL u, W1p0.valueL v⟫_ℝ :=
    fun s hs ↦ by
      simpa only [isDirichletEigenvalue_iff, energyFormH1L0_apply, W1p0.valueL_apply] using hs
  refine ⟨{s : ℝ | IsDirichletEigenvalue mu Omega a b c s}, hcount.mono fun s hs ↦ hS_sub s hs,
    fun s hs ↦ hgt (hS_sub s hs), fun C ↦ (hfin C).subset fun s ⟨hs, hsC⟩ ↦ ⟨hS_sub s hs, hsC⟩,
    fun _ ↦ Iff.rfl, fun s ↦ ?_,
    fun s ↦ pde_solvability_dual_iff_of_garding hOmega hcoeff hC₀ hgarding s⟩
  constructor
  · intro hnot f
    refine ((pde_solvability_dual_iff_of_garding hOmega hcoeff hC₀ hgarding s).mp hnot
        (dirichletForcing f)).imp fun u ⟨hu, huniq⟩ ↦
      ⟨fun v ↦ by simpa only [dirichletForcing_apply_eq_setIntegral] using hu v,
       fun y hy ↦ huniq y fun v ↦ by
         simpa only [dirichletForcing_apply_eq_setIntegral] using hy v⟩
  · intro hall hs; obtain ⟨u, hu, heq⟩ := (isDirichletEigenvalue_iff s).mp hs
    have hval0 : W1p.value (0 : W1p mu Omega 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
    have h0f : ∀ v : W1p0 mu Omega 2,
        ∫ x in Omega, (0 : Lp ℝ 2 (mu.restrict Omega)) x * W1p.value v.1 x ∂mu = 0 := fun v ↦ by
      rw [← dirichletForcing_apply_eq_setIntegral, dirichletForcing_apply, inner_zero_left]
    exact hu ((hall 0).unique (fun v ↦ by rw [h0f v, add_zero]; exact heq v) fun v ↦ by
      rw [h0f v, Submodule.coe_zero, energyFormH1_zero_left, hval0, inner_zero_left,
        mul_zero, add_zero])

private lemma pde_resolvent_bound_of_garding {s : ℝ}
    (hs : ¬ IsDirichletEigenvalue mu Omega a b c s) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2),
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u.1 v.1 =
          s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ∫ x in Omega, f x * W1p.value v.1 x ∂mu) →
          ‖W1p.value u.1‖ ≤ C * ‖f‖ ∧ ‖u‖ ≤ C * ‖f‖) ∧
      (∀ (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) (u : W1p0 mu Omega 2),
        (∀ v : W1p0 mu Omega 2,
          energyFormH1 a b c u.1 v.1 = s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ℓ v) →
          ‖W1p.value u.1‖ ≤ C * ‖ℓ‖ ∧ ‖u‖ ≤ C * ‖ℓ‖) := by
  obtain ⟨C, hC, hbound⟩ := resolvent_bound_of_garding (V := W1p0 mu Omega 2)
    (H := Lp ℝ 2 (mu.restrict Omega))
    (B := energyFormH1L0 (memLp_energyIntegrand_mass_sub_const hcoeff s)) (J := W1p0.valueL)
    (W1p0.isCompactOperator_valueL (by simp) hOmega) hC₀
    (garding_mass_sub_const hcoeff hgarding s) (ker_energyFormH1L0_mass_sub_const hcoeff hs)
  refine ⟨C, hC, fun f u hu ↦ ?_, fun ℓ u hu ↦ ?_⟩
  · have hle : ‖u‖ ≤ C * ‖f‖ := hbound u ‖f‖ (norm_nonneg f) fun v ↦ by
      rw [energyFormH1L0_apply, energyFormH1_mass_sub_const hcoeff s, hu v,
        ← dirichletForcing_apply_eq_setIntegral, add_sub_cancel_left]
      exact ((dirichletForcing f).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_dirichletForcing_le f) (norm_nonneg _))
    exact ⟨((W1p.norm_value_le u.1).trans_eq (Submodule.norm_coe u).symm).trans hle, hle⟩
  · have hle : ‖u‖ ≤ C * ‖ℓ‖ := hbound u ‖ℓ‖ (norm_nonneg ℓ) fun v ↦ by
      rw [energyFormH1L0_apply, energyFormH1_mass_sub_const hcoeff s, hu v, add_sub_cancel_left]
      exact ℓ.le_opNorm v
    exact ⟨((W1p.norm_value_le u.1).trans_eq (Submodule.norm_coe u).symm).trans hle, hle⟩

end PrivateHelpers

section L2OperatorExistenceThree

open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d) → ℝ}
  {lam : ℝ} (ha : MemLp a ⊤ (volume.restrict Omega)) (hb : MemLp b ⊤ (volume.restrict Omega))
  (hc : MemLp c ⊤ (volume.restrict Omega)) (hlam : 0 < lam)
  (ha_ell : ∀ᵐ x ∂(volume.restrict Omega), ∀ ξ : EuclideanSpace ℝ (Fin d),
    lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)

include hOmega ha hb hc hlam ha_ell

/-- **Non-symmetric Existence III (`L^∞` coefficients, `L2Operator` norm).**
For bounded open `Ω ⊆ ℝᵈ` and `a.e.` uniformly elliptic `L^∞` coefficients `(a, b, c)`, the
Dirichlet spectrum `S ⊆ (-γ₀, ∞)` is countable with finite sublevel sets `S ∩ (-∞, C]`, and
`s ∉ S` characterizes unique solvability in `H¹₀(Ω)` for every `L²(Ω)` or `H⁻¹(Ω)` forcing. -/
theorem exists_countable_dirichletSpectrum_nonSymmetric :
    let γ₀ : ℝ := lam / 2 + (eLpNorm c ⊤ (volume.restrict Omega)).toReal +
      (eLpNorm b ⊤ (volume.restrict Omega)).toReal ^ 2 / (2 * lam)
    ∃ S : Set ℝ, S.Countable ∧ S ⊆ Set.Ioi (-γ₀) ∧ (∀ C : ℝ, (S ∩ Set.Iic C).Finite) ∧
      (∀ s : ℝ, s ∈ S ↔ IsDirichletEigenvalue volume Omega a b c s) ∧
      (∀ s : ℝ, s ∉ S ↔ ∀ f : Lp ℝ 2 (volume.restrict Omega), ∃! u : W1p0 volume Omega 2,
        ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
          s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ∫ x in Omega, f x * W1p.value v.1 x) ∧
      (∀ s : ℝ, s ∉ S ↔ ∀ ℓ : StrongDual ℝ (W1p0 volume Omega 2), ∃! u : W1p0 volume Omega 2,
        ∀ v : W1p0 volume Omega 2,
          energyFormH1 a b c u.1 v.1 = s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ℓ v) :=
  pde_existence_three_of_garding (ι := Fin d) (mu := volume) hOmega
    (memLp_energyIntegrand_of_l2Op_ae ha hb hc) (half_pos hlam)
    (fun w ↦ garding_inequality_ae ha hb hc hlam ha_ell w)

/-- **Uniform resolvent bound (`L^∞` coefficients, `L2Operator` norm).**
For real `s` outside the Dirichlet spectrum, weak solutions of `(L - s) u = f` (or `ℓ`) satisfy
`‖u‖_{L²} ≤ ‖u‖_{H¹} ≤ C ‖f‖` (resp. `C ‖ℓ‖`) for a uniform constant `C > 0`. -/
theorem resolvent_bound_of_notMem_dirichletSpectrum
    {s : ℝ} (hs : ¬ IsDirichletEigenvalue volume Omega a b c s) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (f : Lp ℝ 2 (volume.restrict Omega)) (u : W1p0 volume Omega 2),
        (∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
          s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ∫ x in Omega, f x * W1p.value v.1 x) →
          ‖W1p.value u.1‖ ≤ C * ‖f‖ ∧ ‖u‖ ≤ C * ‖f‖) ∧
      (∀ (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) (u : W1p0 volume Omega 2),
        (∀ v : W1p0 volume Omega 2,
          energyFormH1 a b c u.1 v.1 = s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ℓ v) →
          ‖W1p.value u.1‖ ≤ C * ‖ℓ‖ ∧ ‖u‖ ≤ C * ‖ℓ‖) :=
  pde_resolvent_bound_of_garding (ι := Fin d) (mu := volume) hOmega
    (memLp_energyIntegrand_of_l2Op_ae ha hb hc) (half_pos hlam)
    (fun w ↦ garding_inequality_ae ha hb hc hlam ha_ell w) hs

end L2OperatorExistenceThree

section EntrywiseExistenceThree

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d) → ℝ}
  {lam : ℝ} (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict Omega))
  (hb : ∀ i, MemLp (fun x ↦ b x i) ⊤ (volume.restrict Omega))
  (hc : MemLp c ⊤ (volume.restrict Omega)) (hlam : 0 < lam)
  (ha_ell : ∀ᵐ x ∂(volume.restrict Omega), ∀ ξ : EuclideanSpace ℝ (Fin d),
    lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)

include hOmega ha hb hc hlam ha_ell

/-- **Non-symmetric Existence III (entrywise `L^∞` coefficients).**
Entrywise `L^∞` counterpart of `exists_countable_dirichletSpectrum_nonSymmetric` with Gårding
shift expressed in terms of `⨆ i, ‖bᵢ‖_∞`. -/
theorem exists_countable_dirichletSpectrum_nonSymmetric_entrywise :
    let γ₀ : ℝ := lam / 2 + (eLpNorm c ⊤ (volume.restrict Omega)).toReal +
      (d : ℝ) * (⨆ i, (eLpNorm (fun x ↦ b x i) ⊤ (volume.restrict Omega)).toReal) ^ 2 / (2 * lam)
    ∃ S : Set ℝ, S.Countable ∧ S ⊆ Set.Ioi (-γ₀) ∧ (∀ C : ℝ, (S ∩ Set.Iic C).Finite) ∧
      (∀ s : ℝ, s ∈ S ↔ IsDirichletEigenvalue volume Omega a b c s) ∧
      (∀ s : ℝ, s ∉ S ↔ ∀ f : Lp ℝ 2 (volume.restrict Omega), ∃! u : W1p0 volume Omega 2,
        ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
          s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ∫ x in Omega, f x * W1p.value v.1 x) ∧
      (∀ s : ℝ, s ∉ S ↔ ∀ ℓ : StrongDual ℝ (W1p0 volume Omega 2), ∃! u : W1p0 volume Omega 2,
        ∀ v : W1p0 volume Omega 2,
          energyFormH1 a b c u.1 v.1 = s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ℓ v) :=
  pde_existence_three_of_garding (ι := Fin d) (mu := volume) hOmega
    (memLp_energyIntegrand_of_entrywise_ae ha hb hc) (half_pos hlam)
    (fun w ↦ garding_inequality_entrywise_ae ha hb hc hlam ha_ell w)

/-- **Uniform resolvent bound (entrywise `L^∞` coefficients).**
Entrywise `L^∞` counterpart of `resolvent_bound_of_notMem_dirichletSpectrum`. -/
theorem resolvent_bound_of_notMem_dirichletSpectrum_entrywise
    {s : ℝ} (hs : ¬ IsDirichletEigenvalue volume Omega a b c s) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (f : Lp ℝ 2 (volume.restrict Omega)) (u : W1p0 volume Omega 2),
        (∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
          s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ∫ x in Omega, f x * W1p.value v.1 x) →
          ‖W1p.value u.1‖ ≤ C * ‖f‖ ∧ ‖u‖ ≤ C * ‖f‖) ∧
      (∀ (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) (u : W1p0 volume Omega 2),
        (∀ v : W1p0 volume Omega 2,
          energyFormH1 a b c u.1 v.1 = s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ℓ v) →
          ‖W1p.value u.1‖ ≤ C * ‖ℓ‖ ∧ ‖u‖ ≤ C * ‖ℓ‖) :=
  pde_resolvent_bound_of_garding (ι := Fin d) (mu := volume) hOmega
    (memLp_energyIntegrand_of_entrywise_ae ha hb hc) (half_pos hlam)
    (fun w ↦ garding_inequality_entrywise_ae ha hb hc hlam ha_ell w) hs

end EntrywiseExistenceThree

end NonSymmetricPDE

/-! ### Section 2: Symmetric `a.e.` Spectral Bridge -/

section SymmetricSpectralBridge

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} (hd : 0 < d) {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d) → ℝ}
  {lam : ℝ} (ha : open scoped Matrix.Norms.L2Operator in MemLp a ⊤ (volume.restrict Omega))
  (hb_zero : b =ᵐ[volume.restrict Omega] 0) (hc : MemLp c ⊤ (volume.restrict Omega))
  (hlam : 0 < lam)
  (ha_ell : ∀ᵐ x ∂(volume.restrict Omega), ∀ ξ : EuclideanSpace ℝ (Fin d),
    lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)

include hd hOmega ha hb_zero hc hlam ha_ell

/-- **Symmetric `a.e.` divergence-form spectral theorem (nonnegative mass).**
On nonempty bounded open `Ω ⊆ ℝᵈ` (`d ≥ 1`) with `a.e.` symmetric uniformly elliptic `a`,
`a.e.` zero drift `b`, and `a.e.` nonnegative bounded `c`, `L²(Ω)` admits an orthonormal eigenbasis
with monotone positive eigenvalues `0 < kappa 0 ≤ kappa 1 ≤ ⋯ → ∞` exhausting the spectrum. -/
theorem exists_hilbertBasis_nat_isDirichletEigenvalue_monotone_ae
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (ha_symm : ∀ᵐ x ∂(volume.restrict Omega), (a x).IsSymm)
    (hc_nonneg : ∀ᵐ x ∂(volume.restrict Omega), 0 ≤ c x) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
      (kappa : ℕ → ℝ) (u : ℕ → W1p0 volume Omega 2),
      0 < kappa 0 ∧ Monotone kappa ∧ Tendsto kappa atTop atTop ∧
      (∀ k, W1p.value (u k).1 = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Omega 2),
        energyFormH1 a b c (u k).1 v.1 = kappa k * ⟪W1p.value (u k).1, W1p.value v.1⟫_ℝ) ∧
      (∀ kappa' : ℝ, IsDirichletEigenvalue volume Omega a b c kappa' ↔ ∃ k, kappa k = kappa') := by
  open scoped Matrix.Norms.L2Operator in
  have hb_mem : MemLp b ⊤ (volume.restrict Omega) :=
    (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⊤ _).ae_eq
      hb_zero.symm
  have hcoeff := memLp_energyIntegrand_of_l2Op_ae ha hb_mem hc
  have hcoerc := isCoercive_energyFormH1L0_of_zero_drift_ae hd hOmega ha hb_zero hc hlam ha_ell
    hc_nonneg hcoeff
  have hsymm : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 a b c u.1 v.1 = energyFormH1 a b c v.1 u.1 := fun u v ↦ by
    rw [energyFormH1_congr_ae Filter.EventuallyEq.rfl hb_zero Filter.EventuallyEq.rfl,
      energyFormH1_congr_ae Filter.EventuallyEq.rfl hb_zero Filter.EventuallyEq.rfl]
    exact energyFormH1_comm_of_isSymm_ae ha_symm _ _
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ n =>
    refine (exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoerc hOmega hsymm
      hOmega_ne).elim fun basis h ↦ h.elim fun kappa h ↦ h.elim fun u h ↦ ?_
    refine ⟨basis, kappa, u, ?_, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    simpa only [h.2.2.1] using firstDirichletEigenvalue_pos hcoeff hcoerc hOmega hsymm hOmega_ne

/-- **Symmetric `a.e.` divergence-form spectral theorem (arbitrary-sign `c ∈ L^∞`).**
Shifting `c` by `σ = ‖c‖_∞` yields an orthonormal `L²(Ω)` eigenbasis with monotone Dirichlet
eigenvalues `-σ < kappa 0 ≤ kappa 1 ≤ ⋯ → ∞` exhausting the Dirichlet spectrum. -/
theorem exists_hilbertBasis_nat_isDirichletEigenvalue_monotone_of_ae
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (ha_symm : ∀ᵐ x ∂(volume.restrict Omega), (a x).IsSymm) :
    let σ : ℝ := (eLpNorm c ⊤ (volume.restrict Omega)).toReal
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
      (kappa : ℕ → ℝ) (u : ℕ → W1p0 volume Omega 2),
      -σ < kappa 0 ∧ Monotone kappa ∧ Tendsto kappa atTop atTop ∧
      (∀ k, W1p.value (u k).1 = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Omega 2),
        energyFormH1 a b c (u k).1 v.1 = kappa k * ⟪W1p.value (u k).1, W1p.value v.1⟫_ℝ) ∧
      (∀ kappa' : ℝ, IsDirichletEigenvalue volume Omega a b c kappa' ↔ ∃ k, kappa k = kappa') := by
  intro σ
  have _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hOmega.measure_lt_top⟩
  let c_shift : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c x + σ
  have hc_shift : MemLp c_shift ⊤ (volume.restrict Omega) := hc.add (memLp_const σ)
  have hc_shift_nn : ∀ᵐ x ∂(volume.restrict Omega), 0 ≤ c_shift x := by
    have htop := (eLpNorm_exponent_top hc.aestronglyMeasurable).symm
    filter_upwards [ae_le_eLpNormEssSup (f := c) (μ := volume.restrict Omega)] with x hx
    rw [htop, ← ENNReal.ofReal_toReal hc.eLpNorm_lt_top.ne, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, Real.norm_eq_abs] at hx
    linarith [neg_abs_le (c x)]
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_monotone_ae hd hOmega ha hb_zero hc_shift
    hlam ha_ell hOmega_ne ha_symm hc_shift_nn).elim fun basis h ↦
      h.elim fun mu h ↦ h.elim fun u h ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  have hb_mem : MemLp b ⊤ (volume.restrict Omega) :=
    (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⊤ _).ae_eq
      hb_zero.symm
  have hcoeff := memLp_energyIntegrand_of_l2Op_ae ha hb_mem hc
  have hshift_form : ∀ u₁ v₁ : W1p volume Omega 2,
      energyFormH1 a b c_shift u₁ v₁ =
        energyFormH1 a b c u₁ v₁ + σ * ⟪W1p.value u₁, W1p.value v₁⟫_ℝ := fun u₁ v₁ ↦ by
    simpa only [c_shift, sub_neg_eq_add, neg_mul] using
      energyFormH1_mass_sub_const hcoeff (-σ) u₁ v₁
  refine ⟨basis, fun k ↦ mu k - σ, u, by linarith [h.1],
    fun i j hij ↦ sub_le_sub_right (h.2.1 hij) σ, h.2.2.1.atTop_add tendsto_const_nhds,
    h.2.2.2.1, fun k v ↦ ?_, fun kappa' ↦ ?_⟩
  · have hk := h.2.2.2.2.1 k v; rw [hshift_form] at hk; linarith
  · have h_shift_eig : IsDirichletEigenvalue volume Omega a b c kappa' ↔
        IsDirichletEigenvalue volume Omega a b c_shift (kappa' + σ) := by
      simp only [isDirichletEigenvalue_iff, hshift_form]
      constructor <;> rintro ⟨w, hw, heqw⟩ <;> refine ⟨w, hw, fun v ↦ ?_⟩
      · rw [heqw v]; ring
      · linarith [heqw v]
    rw [h_shift_eig, h.2.2.2.2.2 (kappa' + σ)]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

end SymmetricSpectralBridge

end EllipticPDE

/-! ### Section 3: `H⁻¹(Ω)` Divergence Representations -/

namespace TauCeti.W1p0

attribute [local instance] instNormedAddCommGroup instInnerProductSpace

/-- **`H⁻¹(Ω)` divergence representation (`L²` scalar + vector field).**
Every `ℓ ∈ StrongDual ℝ (W1p0 mu Omega 2)` is represented by `(f₀, F) ∈ L²(Ω) × L²(Ω; ℝ^ι)` with
`ℓ v = ∫_Ω f₀ v + ∫_Ω ⟪F, ∇v⟫` and exact isometric norm identity `‖f₀‖² + ‖F‖² = ‖ℓ‖²`. -/
theorem hneg_characterization
    {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃ (f₀ : Lp ℝ 2 (mu.restrict Omega)) (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)),
      divergencePairing 2 2 (f₀, F) = ℓ ∧
      (∀ v : W1p0 mu Omega 2, ℓ v = (∫ x in Omega, f₀ x * W1p.value v.1 x ∂mu) +
        ∫ x in Omega, ⟪F x, W1p.gradient v.1 x⟫_ℝ ∂mu) ∧
      ‖f₀‖ ^ 2 + ‖F‖ ^ 2 = ‖ℓ‖ ^ 2 := by
  obtain ⟨f₀, F, hpair, hnorm, -, -⟩ :=
    exists_divergencePairing_eq (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
      ENNReal.one_lt_two ENNReal.ofNat_ne_top ℓ
  refine ⟨f₀, F, hpair, fun v ↦ by rw [← hpair, divergencePairing_apply], ?_⟩
  have hsq := Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (assembleJetLp mu Omega 2 (f₀, F))
  rw [value_assembleJetLp, gradient_assembleJetLp, hnorm] at hsq; exact hsq.symm

/-- **`H⁻¹(Ω)` coordinatewise divergence representation.**
Every `ℓ ∈ StrongDual ℝ (W1p0 mu Omega 2)` on `Ω ⊆ ℝᵈ` admits `(f₀, f_vec)` in `L²(Ω)` with
`ℓ v = ∫_Ω f₀ v - ∑ i, ∫_Ω (f_vec i) ∂ᵢv` and `‖f₀‖² + ∑ i, ‖f_vec i‖² = ‖ℓ‖²`. -/
theorem hneg_characterization_coord
    {d : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃ (f₀ : Lp ℝ 2 (mu.restrict Omega)) (f_vec : Fin d → Lp ℝ 2 (mu.restrict Omega)),
      (∀ v : W1p0 mu Omega 2, ℓ v = (∫ x in Omega, f₀ x * W1p.value v.1 x ∂mu) -
        ∑ i : Fin d, ∫ x in Omega, f_vec i x * (W1p.gradient v.1 x) i ∂mu) ∧
      ‖f₀‖ ^ 2 + ∑ i : Fin d, ‖f_vec i‖ ^ 2 = ‖ℓ‖ ^ 2 := by
  obtain ⟨f₀, F, -, hrepr, hsq⟩ := hneg_characterization ℓ
  let coordL : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun i ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hcoordL : ∀ i (y : EuclideanSpace ℝ (Fin d)), coordL i y = y i := fun i y ↦ by
    simp [coordL, EuclideanSpace.single, PiLp.inner_apply]
  let f_vec : Fin d → Lp ℝ 2 (mu.restrict Omega) :=
    fun i ↦ -((coordL i).compLpL 2 (mu.restrict Omega) F)
  have hf_ae : ∀ i : Fin d, (f_vec i : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ -(F x i) := fun i ↦ by
    filter_upwards [Lp.coeFn_neg ((coordL i).compLpL 2 (mu.restrict Omega) F),
      (coordL i).coeFn_compLpL F] with x hneg hcomp
    dsimp only [f_vec]; rw [hneg, Pi.neg_apply, hcomp, hcoordL]
  have hF_mem : ∀ i : Fin d, MemLp (fun x ↦ F x i) 2 (mu.restrict Omega) := fun i ↦
    (Lp.memLp ((coordL i).compLpL 2 (mu.restrict Omega) F)).ae_eq
      (((coordL i).coeFn_compLpL F).mono fun x hx ↦ by simpa only [hcoordL] using hx)
  refine ⟨f₀, f_vec, fun v ↦ ?_, ?_⟩
  · rw [hrepr v, sub_eq_add_neg]; congr 1
    have hG_mem : ∀ i : Fin d, MemLp (fun x ↦ (W1p.gradient v.1 x) i) 2 (mu.restrict Omega) :=
      fun i ↦ (Lp.memLp ((coordL i).compLpL 2 (mu.restrict Omega) (W1p.gradient v.1))).ae_eq
        (((coordL i).coeFn_compLpL _).mono fun x hx ↦ by simpa only [hcoordL] using hx)
    calc ∫ x in Omega, ⟪F x, W1p.gradient v.1 x⟫_ℝ ∂mu
        = ∫ x in Omega, ∑ i : Fin d, -(f_vec i x * (W1p.gradient v.1 x) i) ∂mu := by
            refine integral_congr_ae ?_
            filter_upwards [ae_all_iff.2 hf_ae] with x hx; rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [hx i, RCLike.inner_apply, conj_trivial]; ring
      _ = ∑ i : Fin d, ∫ x in Omega, -(f_vec i x * (W1p.gradient v.1 x) i) ∂mu :=
            integral_finsetSum _ fun i _ ↦ ((Lp.memLp (f_vec i)).integrable_mul (hG_mem i)).neg
      _ = -∑ i : Fin d, ∫ x in Omega, f_vec i x * (W1p.gradient v.1 x) i ∂mu := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ integral_neg _
  · rw [← hsq]; congr 1
    have hF_sq : ‖F‖ ^ 2 = ∫ x in Omega, ∑ i : Fin d, (F x i) ^ 2 ∂mu := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hfi_sq : ∀ i : Fin d, ‖f_vec i‖ ^ 2 = ∫ x in Omega, (F x i) ^ 2 ∂mu := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((hf_ae i).mono fun x hx ↦ ?_); dsimp only
      rw [hx, RCLike.inner_apply, conj_trivial]; ring
    rw [hF_sq, integral_finsetSum _ fun i _ ↦ (hF_mem i).integrable_sq]
    exact Finset.sum_congr rfl fun i _ ↦ hfi_sq i

/-- **Pure divergence representation on bounded open domains in `ℝᵈ` (`d ≥ 1`).**
When `Ω ⊆ B(z, R)`, every `ℓ ∈ H⁻¹(Ω)` equals `v ↦ ∫_Ω ⟪G, ∇v⟫` for some `G ∈ L²(Ω; ℝᵈ)` with
`‖G‖ ≤ (1 + 2R) ‖ℓ‖`. -/
theorem exists_pure_divergence_eq_of_subset_ball
    {d : ℕ} (hd : 0 < d) {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 ≤ R)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball z R)
    (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    ∃ G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Omega),
      (∀ v : W1p0 volume Omega 2, ℓ v = ∫ x in Omega, ⟪G x, W1p.gradient v.1 x⟫_ℝ) ∧
      ‖G‖ ≤ (1 + 2 * R) * ‖ℓ‖ := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ n =>
    exact exists_pure_divergence_eq_of_poincare ENNReal.one_lt_two ENNReal.ofNat_ne_top
      (mul_nonneg zero_le_two hR)
      (fun v ↦ W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball v.2) ℓ

end TauCeti.W1p0

namespace EllipticPDE

open TauCeti TauCeti.PDE

/-! ### Section 4: `H⁻¹` Divergence-Form Specialization -/

section DivergenceSpec

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d) → ℝ}
  {lam : ℝ} (ha : open scoped Matrix.Norms.L2Operator in MemLp a ⊤ (volume.restrict Omega))
  (hb : MemLp b ⊤ (volume.restrict Omega)) (hc : MemLp c ⊤ (volume.restrict Omega))
  (hlam : 0 < lam)
  (ha_ell : ∀ᵐ x ∂(volume.restrict Omega), ∀ ξ : EuclideanSpace ℝ (Fin d),
    lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)

include hOmega ha hb hc hlam ha_ell

private lemma dirichlet_divergence_unique {s : ℝ}
    (hs : ¬ IsDirichletEigenvalue volume Omega a b c s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f₀ : Lp ℝ 2 (volume.restrict Omega))
      (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Omega)),
      ∃! u : W1p0 volume Omega 2,
        (∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
          s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ +
            ((∫ x in Omega, f₀ x * W1p.value v.1 x) + ∫ x in Omega, ⟪F x, W1p.gradient v.1 x⟫_ℝ)) ∧
        ‖u‖ ≤ C * √(‖f₀‖ ^ 2 + ‖F‖ ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  refine (exists_countable_dirichletSpectrum_nonSymmetric hOmega ha hb hc hlam ha_ell).elim
    fun S hS ↦ (resolvent_bound_of_notMem_dirichletSpectrum hOmega ha hb hc hlam ha_ell hs).elim
      fun C hC ↦ ⟨C, hC.1, fun f₀ F ↦ ?_⟩
  have hsS : s ∉ S := fun h ↦ hs ((hS.2.2.2.1 s).mp h)
  let ℓ : StrongDual ℝ (W1p0 volume Omega 2) := W1p0.divergencePairing 2 2 (f₀, F)
  refine ((hS.2.2.2.2.2 s).mp hsS ℓ).elim fun u hu huniq ↦ ?_
  have hℓ_norm : ‖ℓ‖ ≤ √(‖f₀‖ ^ 2 + ‖F‖ ^ 2) := by
    have h1 := W1p0.norm_divergencePairing_le (mu := volume) (Omega := Omega) 2 2 f₀ F
    have hsq : ‖assembleJetLp volume Omega 2 (f₀, F)‖ ^ 2 = ‖f₀‖ ^ 2 + ‖F‖ ^ 2 := by
      simpa only [value_assembleJetLp, gradient_assembleJetLp] using
        Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
          (assembleJetLp volume Omega 2 (f₀, F))
    exact Real.le_sqrt_of_sq_le (hsq ▸ pow_le_pow_left₀ (norm_nonneg _) h1 2)
  refine ⟨u, ⟨fun v ↦ by simpa only [ℓ, W1p0.divergencePairing_apply] using hu v,
    (hC.2.2 ℓ u hu).2.trans (mul_le_mul_of_nonneg_left hℓ_norm hC.1.le)⟩,
    fun y ⟨hy, _⟩ ↦ huniq y fun v ↦ by simpa only [ℓ, W1p0.divergencePairing_apply] using hy v⟩

private lemma dirichlet_divergence_compat_ae (s : ℝ)
    (f₀ : Lp ℝ 2 (volume.restrict Omega))
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Omega))
    (horth : ∀ w : W1p0 volume Omega 2,
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a b c v.1 w.1 = s * ⟪W1p.value v.1, W1p.value w.1⟫_ℝ) →
      (∫ x in Omega, f₀ x * W1p.value w.1 x) + ∫ x in Omega, ⟪F x, W1p.gradient w.1 x⟫_ℝ = 0) :
    ∃ u : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
      s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ +
        ((∫ x in Omega, f₀ x * W1p.value v.1 x) + ∫ x in Omega, ⟪F x, W1p.gradient v.1 x⟫_ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  have hcoeff := memLp_energyIntegrand_of_l2Op_ae ha hb hc
  have hcoeff_s := memLp_energyIntegrand_mass_sub_const hcoeff s
  have hgard_s := garding_mass_sub_const hcoeff
    (fun w ↦ garding_inequality_ae ha hb hc hlam ha_ell w) s
  let ℓ : StrongDual ℝ (W1p0 volume Omega 2) := W1p0.divergencePairing 2 2 (f₀, F)
  have horth' : ∀ w : W1p0 volume Omega 2,
      (∀ v : W1p0 volume Omega 2, energyFormH1L0 hcoeff_s v w = 0) → ℓ w = 0 := fun w hw ↦ by
    dsimp only [ℓ]; rw [W1p0.divergencePairing_apply]
    refine horth w fun v ↦ ?_
    have hv := hw v
    rwa [energyFormH1L0_apply hcoeff_s v w, energyFormH1_mass_sub_const hcoeff s, sub_eq_zero] at hv
  obtain ⟨u, hu⟩ := (exists_forall_energyFormH1L0_eq_iff_of_garding hOmega hcoeff_s
    (half_pos hlam) hgard_s ℓ).mpr horth'
  refine ⟨u, fun v ↦ ?_⟩
  have hv := hu v
  rw [energyFormH1L0_apply hcoeff_s u v, energyFormH1_mass_sub_const hcoeff s,
    sub_eq_iff_eq_add, add_comm] at hv
  dsimp only [ℓ] at hv; rwa [W1p0.divergencePairing_apply] at hv

omit hOmega hlam ha_ell in
private lemma dirichlet_eigen_principal_ae {s : ℝ} {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a b c u.1 v.1 = s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ) :
    ∃ g : Lp ℝ 2 (volume.restrict Omega), ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 u.1 v.1 = ∫ x in Omega, g x * W1p.value v.1 x := by
  open scoped Matrix.Norms.L2Operator in
  have hpa := memLp_energyIntegrand_of_l2Op_ae ha
    (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⊤ _)
    (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin d) → ℝ) ⊤ _)
  refine exists_forcing_energyFormH1_principal_eq hpa hb hc (f := s • W1p.value u.1) fun v ↦ ?_
  rw [hu v, ← dirichletForcing_apply_eq_setIntegral, dirichletForcing_apply,
    inner_smul_left, conj_trivial]

/-- **`H⁻¹` divergence-form solvability, Fredholm compatibility, and eigenfunction
specialization.** For `a.e.` uniformly elliptic `L^∞` coefficients `(a, b, c)` on bounded
`Ω ⊆ ℝᵈ`: (1) away from the Dirichlet spectrum, every `f₀ - div F` forcing has a unique weak
solution with `‖u‖ ≤ C √(‖f₀‖² + ‖F‖²)`; (2) at any `s ∈ ℝ`, solvability is equivalent to
orthogonality against the adjoint kernel; (3) every eigenfunction solves a principal-part equation
with `L²(Ω)` right-hand side. -/
theorem dirichlet_eigen_divergence_specialization :
    (∀ s : ℝ, ¬ IsDirichletEigenvalue volume Omega a b c s →
      ∃ C : ℝ, 0 < C ∧ ∀ (f₀ : Lp ℝ 2 (volume.restrict Omega))
        (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Omega)),
        ∃! u : W1p0 volume Omega 2,
          (∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
            s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ +
              ((∫ x in Omega, f₀ x * W1p.value v.1 x) +
                ∫ x in Omega, ⟪F x, W1p.gradient v.1 x⟫_ℝ)) ∧
          ‖u‖ ≤ C * √(‖f₀‖ ^ 2 + ‖F‖ ^ 2)) ∧
    (∀ (s : ℝ) (f₀ : Lp ℝ 2 (volume.restrict Omega))
        (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Omega)),
      (∃ u : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
        s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ +
          ((∫ x in Omega, f₀ x * W1p.value v.1 x) + ∫ x in Omega, ⟪F x, W1p.gradient v.1 x⟫_ℝ)) ↔
      ∀ w : W1p0 volume Omega 2,
        (∀ v : W1p0 volume Omega 2,
          energyFormH1 a b c v.1 w.1 = s * ⟪W1p.value v.1, W1p.value w.1⟫_ℝ) →
        (∫ x in Omega, f₀ x * W1p.value w.1 x) + ∫ x in Omega, ⟪F x, W1p.gradient w.1 x⟫_ℝ = 0) ∧
    (∀ (s : ℝ) (u : W1p0 volume Omega 2),
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a b c u.1 v.1 = s * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ) →
      ∃ g : Lp ℝ 2 (volume.restrict Omega), ∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 u.1 v.1 = ∫ x in Omega, g x * W1p.value v.1 x) :=
  ⟨fun _ hs ↦ dirichlet_divergence_unique hOmega ha hb hc hlam ha_ell hs,
   fun s f₀ F ↦ ⟨fun ⟨u, hu⟩ w hw ↦
      add_left_cancel (a := s * ⟪W1p.value u.1, W1p.value w.1⟫_ℝ) (by rw [← hu w, hw u, add_zero]),
      dirichlet_divergence_compat_ae hOmega ha hb hc hlam ha_ell s f₀ F⟩,
   fun _ _ hu ↦ dirichlet_eigen_principal_ae ha hb hc hu⟩

end DivergenceSpec

/-! ### Section 5: Positive and Sharpness Witnesses on the Unit Ball -/

section UnitBallWitnesses

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- The open unit ball `B(0, 1) ⊆ ℝᵈ`. -/
@[expose] def unitBallOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩

/-- The underlying set of `unitBallOpens d` is `Metric.ball 0 1`. -/
@[simp, grind =]
theorem coe_unitBallOpens (d : ℕ) :
    (unitBallOpens d : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 1 := rfl

/-- On `B(0, 1) ⊆ ℝ^{n+1}`, `W^{1,2}_0(B(0, 1))` is infinite-dimensional and `0` lies in the
spectrum of `dirichletSolutionOperator` for `-Δ`. -/
theorem unitBall_zero_mem_spectrum_laplacian (n : ℕ) :
    ¬ FiniteDimensional ℝ (W1p0 volume (unitBallOpens (n + 1)) 2) ∧
      ∃ (hcoeff : MemLp (fun x ↦
          energyIntegrand ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
            ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
            ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
          (volume.restrict (unitBallOpens (n + 1))))
        (hcoerc : IsCoercive (energyFormH1L0 hcoeff)),
        (0 : ℝ) ∈ spectrum ℝ (dirichletSolutionOperator hcoeff hcoerc) := by
  have hne : (unitBallOpens (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty :=
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨hcoeff, hcoerc⟩ := exists_isCoercive_laplacian_of_isBounded (n := n)
    (Omega := unitBallOpens (n + 1)) Metric.isBounded_ball
  exact ⟨W1p0.not_finiteDimensional hne, hcoeff, hcoerc,
    (isCompactOperator_dirichletSolutionOperator hcoeff hcoerc
      Metric.isBounded_ball).zero_mem_spectrum_of_not_finiteDimensional
      (L2.not_finiteDimensional_restrict_of_isOpen volume (unitBallOpens (n + 1)).isOpen hne)⟩

/-- **Sharpness of infinite dimensionality in `IsCompactOperator.spectrum_compact_operator`.**
On `B(0, 1) ⊆ ℝ⁰`, `L²(B(0, 1))` is finite-dimensional, `id` is compact, and `0 ∉ σ(id)`. -/
theorem unitBall_dim_zero_identity_zero_notMem_spectrum :
    let H := Lp ℝ 2 (volume.restrict (unitBallOpens 0 : Set (EuclideanSpace ℝ (Fin 0))))
    FiniteDimensional ℝ H ∧ IsCompactOperator (ContinuousLinearMap.id ℝ H) ∧
      (0 : ℝ) ∉ spectrum ℝ (ContinuousLinearMap.id ℝ H) := by
  intro H
  have _ : IsFiniteMeasure (volume.restrict (unitBallOpens 0 : Set (EuclideanSpace ℝ (Fin 0)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ
      (Fin 0))) (r := 1)).measure_lt_top⟩
  let v₀ : H := (memLp_const (1 : ℝ)).toLp fun _ ↦ (1 : ℝ)
  have hspan : Submodule.span ℝ ({v₀} : Set H) = ⊤ := by
    rw [eq_top_iff]; intro f _
    have hfeq : f = (f 0) • v₀ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (f 0) v₀, (memLp_const (1 : ℝ)).coeFn_toLp] with x hx h1
      rw [hx, Pi.smul_apply, h1, smul_eq_mul, mul_one, Subsingleton.elim x 0]
    rw [hfeq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have _ : FiniteDimensional ℝ ↥(⊤ : Submodule ℝ H) :=
    Module.Finite.iff_fg.mpr ⟨{v₀}, by simpa only [Finset.coe_singleton] using hspan⟩
  have hfin : FiniteDimensional ℝ H := Submodule.topEquiv.finiteDimensional
  have hcomp : IsCompactOperator (ContinuousLinearMap.id ℝ H) := by
    change IsCompactOperator (_root_.id : H → H)
    rw [isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)]; exact hfin
  refine ⟨hfin, hcomp, ?_⟩
  rw [spectrum.mem_iff, map_zero, zero_sub]
  exact fun hnot ↦ hnot (isUnit_one : IsUnit (1 : H →L[ℝ] H)).neg

/-- **Positive and pointwise-failure witness on `B(0, 1) ⊆ ℝ^{n+1}`.**
The operator with `a(0) = 0`, `a(x) = I` for `x ≠ 0`, drift `b = e₀`, and mass `c = -10` fails
pointwise uniform ellipticity on `B(0, 1)` yet has unique solvability and a uniform resolvent bound
at `s = -11`. -/
theorem unitBall_nonSymmetric_ae_witness (n : ℕ) :
    let Omega := unitBallOpens (n + 1)
    let a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      fun x ↦ if x = 0 then 0 else 1
    let b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun _ ↦ -10
    (∀ lam Lam : ℝ, ¬ UniformlyEllipticOn (Omega : Set _) a lam Lam) ∧
      (∃ C : ℝ, 0 < C ∧
        (∀ f : Lp ℝ 2 (volume.restrict Omega), ∃! u : W1p0 volume Omega 2,
          ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
            (-11 : ℝ) * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ∫ x in Omega, f x * W1p.value v.1 x) ∧
        (∀ (f : Lp ℝ 2 (volume.restrict Omega)) (u : W1p0 volume Omega 2),
          (∀ v : W1p0 volume Omega 2, energyFormH1 a b c u.1 v.1 =
            (-11 : ℝ) * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ + ∫ x in Omega, f x * W1p.value v.1 x) →
          ‖u‖ ≤ C * ‖f‖)) := by
  intro Omega a b c
  refine ⟨fun lam Lam h ↦ ?_, ?_⟩
  · have hlow := h.lower_bound (Metric.mem_ball_self zero_lt_one) (EuclideanSpace.single 0 1)
    have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
    have h0 : a 0 = 0 := by simp [a]
    rw [h0, toQuadraticForm'_apply, zero_mulVec, dotProduct_zero, hnorm, one_pow, mul_one] at hlow
    exact h.pos.not_ge hlow
  · open scoped Matrix.Norms.L2Operator in
    have _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ
        (Fin (n + 1)))) (r := 1)).measure_lt_top⟩
    have ha_ae : a =ᵐ[volume.restrict Omega]
        fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      have h0_null : volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) {0} = 0 := by
        rw [← nonpos_iff_eq_zero]
        exact (Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0)
      filter_upwards [compl_mem_ae_iff.mpr h0_null] with x hx
      simp [a, show x ≠ 0 from by simpa using hx]
    have ha_mem : MemLp a ⊤ (volume.restrict Omega) :=
      (memLp_const (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).ae_eq ha_ae.symm
    have hb_mem : MemLp b ⊤ (volume.restrict Omega) :=
      memLp_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    have hc_mem : MemLp c ⊤ (volume.restrict Omega) := memLp_const (-10 : ℝ)
    have ha_ell : ∀ᵐ x ∂(volume.restrict Omega), ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        (1 : ℝ) * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ := by
      filter_upwards [ha_ae] with x hax ξ; rw [hax, toQuadraticForm'_one, one_mul]
    refine (exists_countable_dirichletSpectrum_nonSymmetric Metric.isBounded_ball
      ha_mem hb_mem hc_mem one_pos ha_ell).elim fun S hS ↦ ?_
    have hb_le : (eLpNorm b ⊤ (volume.restrict Omega)).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| by
        rw [eLpNorm_exponent_top hb_mem.aestronglyMeasurable]
        exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun _ ↦ by simp [b])).trans_eq
        (ENNReal.toReal_ofReal zero_le_one)
    have hc_le : (eLpNorm c ⊤ (volume.restrict Omega)).toReal ≤ 10 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| by
        rw [eLpNorm_exponent_top hc_mem.aestronglyMeasurable]
        exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun _ ↦ by norm_num [c])).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have hnot : (-11 : ℝ) ∉ S := fun hmem ↦ by
      have hgt := mem_Ioi.mp (hS.2.1 hmem)
      have hb_sq : (eLpNorm b ⊤ (volume.restrict Omega)).toReal ^ 2 ≤ 1 := by
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm b ⊤ (volume.restrict Omega)), hb_le]
      linarith
    refine (resolvent_bound_of_notMem_dirichletSpectrum Metric.isBounded_ball
      ha_mem hb_mem hc_mem one_pos ha_ell (fun h ↦ hnot ((hS.2.2.2.1 _).mpr h))).elim
      fun C hC ↦ ⟨C, hC.1, (hS.2.2.2.2.1 (-11)).mp hnot, fun f u hu ↦ (hC.2.1 f u hu).2⟩

private lemma intervalDomain_eig_neg_one_one {k : ℕ} (hk : 0 < k) :
    IsDirichletEigenvalue volume (intervalDomain (-1) 1) (fun _ ↦ 1) 0 0
      ((k * Real.pi / 2) ^ 2) := by
  have he := isDirichletEigenvalue_laplacian_intervalDomain (a := -1) (b := 1) (by norm_num) hk
  rwa [show ((k : ℝ) * Real.pi / (1 - -1)) ^ 2 = ((k : ℝ) * Real.pi / 2) ^ 2 by ring] at he

private lemma intervalDomain_no_soln_at_first_eig :
    ∃ f : Lp ℝ 2 (volume.restrict (intervalDomain (-1) 1)),
      ¬ ∃ u : W1p0 volume (intervalDomain (-1) 1) 2,
        ∀ v : W1p0 volume (intervalDomain (-1) 1) 2, energyFormH1 (fun _ ↦ 1) 0 0 u.1 v.1 =
          (Real.pi / 2) ^ 2 * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ +
            ∫ x in intervalDomain (-1) 1, f x * W1p.value v.1 x := by
  let Ω := intervalDomain (-1) 1
  obtain ⟨u₀, hu₀, heq₀⟩ :=
    (isDirichletEigenvalue_iff _).mp (intervalDomain_eig_neg_one_one (k := 1) one_pos)
  refine ⟨W1p.value u₀.1, ?_⟩; rintro ⟨u, hu⟩
  have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := Ω)
    (c := (0 : EuclideanSpace ℝ (Fin 1) → ℝ)) (ae_of_all _ fun _ ↦ Matrix.isSymm_one) u.1 u₀.1
  have hint : ∫ x in Ω, W1p.value u₀.1 x * W1p.value u₀.1 x = ‖W1p.value u₀.1‖ ^ 2 := by
    rw [← W1p.inner_value_eq_setIntegral (mu := volume), real_inner_self_eq_norm_sq]
  have hdiff : ((1 : ℕ) * Real.pi / 2) ^ 2 * ⟪W1p.value u.1, W1p.value u₀.1⟫_ℝ =
      (Real.pi / 2) ^ 2 * ⟪W1p.value u.1, W1p.value u₀.1⟫_ℝ + ‖W1p.value u₀.1‖ ^ 2 :=
    (congrArg (_ * ·) (real_inner_comm _ _).symm).trans
      ((heq₀ u).symm.trans (hsymm.symm.trans ((hu u₀).trans (congrArg (_ + ·) hint))))
  have hu₀_val : W1p.value u₀.1 = 0 := by norm_num at hdiff; exact hdiff
  have hv0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  exact hu₀ (Subtype.ext ((W1p.ext_value (hu₀_val.trans hv0.symm)).trans Submodule.coe_zero.symm))

/-- **Sharpness of `s ∉ S` on the 1D unit ball `(-1, 1)`.**
Every `(k π / 2)²` (`k ≥ 1`) is a Dirichlet eigenvalue of `-Δ` on `B(0, 1) ⊆ ℝ¹`, resonance fails
existence at `s = (π / 2)²`, and `0` is not a Dirichlet eigenvalue. -/
theorem unitBall_1d_laplacian_resonance_witness :
    (∀ k : ℕ, 0 < k → IsDirichletEigenvalue volume (unitBallOpens 1) (fun _ ↦ 1) 0 0
      ((k * Real.pi / 2) ^ 2)) ∧
      (∃ f : Lp ℝ 2 (volume.restrict (unitBallOpens 1)),
        ¬ ∃ u : W1p0 volume (unitBallOpens 1) 2, ∀ v : W1p0 volume (unitBallOpens 1) 2,
          energyFormH1 (fun _ ↦ 1) 0 0 u.1 v.1 =
            (Real.pi / 2) ^ 2 * ⟪W1p.value u.1, W1p.value v.1⟫_ℝ +
              ∫ x in unitBallOpens 1, f x * W1p.value v.1 x) ∧
      (¬ IsDirichletEigenvalue volume (unitBallOpens 1) (fun _ ↦ 1) 0 0 0) := by
  have hdom : unitBallOpens 1 = intervalDomain (-1) 1 := by
    apply Opens.ext; ext x
    simp only [coe_intervalDomain, mem_ofPred_eq, mem_Ioo]
    rw [coe_unitBallOpens, Metric.mem_ball, dist_zero_right]
    have hnorm : ‖x‖ = |x 0| := by
      have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by simp [EuclideanSpace.norm_sq_eq, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hnorm, abs_lt]
  refine hdom ▸ ⟨fun _ hk ↦ intervalDomain_eig_neg_one_one hk,
    intervalDomain_no_soln_at_first_eig, fun h0 ↦ ?_⟩
  obtain ⟨k, hk, hzero⟩ :=
    (isDirichletEigenvalue_laplacian_intervalDomain_iff (a := -1) (b := 1) (by norm_num)).mp h0
  have hpos : (0 : ℝ) < ((k : ℝ) * Real.pi / (1 - -1)) ^ 2 := by positivity
  linarith

end UnitBallWitnesses

end EllipticPDE
