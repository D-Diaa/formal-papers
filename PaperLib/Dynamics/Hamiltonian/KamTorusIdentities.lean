module

public import PaperLib.Dynamics.Hamiltonian.ComplexHamiltonianDeriv

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symplectic and Vanishing-Mean Identities for Approximate KAM Tori

This module provides the exact algebraic and analytic identities underlying the direct
Lagrangian-graph KAM Newton scheme (Salamon–Zehnder / de la Llave–González–Jorba–Villanueva)
on complex strips `complexStrip ι s`:

1. Polynomial-in-`σ⁻¹` Rüssmann homological estimate (`homological_bound_nat_pow`) and torus
   averaging linear/norm/reality lemmas (`vecAvg`, `matAvg`).
2. `KamEnv` and `TorusApprox`: bundled analytic/geometric hypotheses and approximate Lagrangian
   invariant tori `K z = (z + u z, y₀ + v z)`.
3. Exact symplectic and vanishing-mean identities:
   - `kam_avgS_isUnit`: invertibility, operator-norm bound, and reality of `matAvg T.S`.
   - `kam_identity_one`: directional derivatives `∂_ω A` and `∂_ω B` of `A = 1 + Du` and `B = Dv`.
   - `kam_omega_zero_mean`, `kam_omega_dirDeriv`, `kam_omega_bound`: symplectic defect
     `Ω = Aᵀ B - Bᵀ A` has zero torus mean, satisfies `∂_ω Ω = O(DE)`, and is controlled by `e`.
   - `kam_rhs_zero_mean`: projected normal error `-(Aᵀ E₂ - Bᵀ E₁)` has zero torus mean.
-/

@[expose] public section

namespace Dynamics

noncomputable section

open Complex Filter Set Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### Rüssmann polynomial loss bound, torus averages, and matrix entry bounds -/

section Helpers

/-- Polynomial-loss constant for Rüssmann homological estimates on a complex strip. -/
def homologicalConst (γ τ : ℝ) (d : ℕ) : ℝ :=
  max 1 (γ⁻¹ * (2 * τ / Real.exp 1) ^ τ * (5 : ℝ) ^ d)

lemma one_le_homologicalConst (γ τ : ℝ) (d : ℕ) :
    1 ≤ homologicalConst γ τ d :=
  le_max_left _ _

lemma homologicalConst_pos (γ τ : ℝ) (d : ℕ) :
    0 < homologicalConst γ τ d :=
  lt_of_lt_of_le zero_lt_one (one_le_homologicalConst γ τ d)

theorem homological_bound_nat_pow {γ τ σ M : ℝ} {d : ℕ}
    (hγ : 0 < γ) (hτ : 0 ≤ τ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 ≤ M) :
    γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ * (1 + 4 / σ) ^ d ≤
      homologicalConst γ τ d * (1 / σ) ^ (Nat.ceil τ + d) * M := by
  have h1σ : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ, one_mul]; exact hσ1
  have h1σ_nonneg : 0 ≤ 1 / σ := by positivity
  have hbase_nonneg : 0 ≤ 2 * τ / Real.exp 1 := by positivity
  have hrpow1 : (2 * τ / (Real.exp 1 * σ)) ^ τ =
      (2 * τ / Real.exp 1) ^ τ * (1 / σ) ^ τ := by
    have hsplit : 2 * τ / (Real.exp 1 * σ) = (2 * τ / Real.exp 1) * (1 / σ) := by ring
    rw [hsplit]
    exact Real.mul_rpow hbase_nonneg h1σ_nonneg
  have hrpow2 : (1 / σ) ^ τ ≤ (1 / σ) ^ (Nat.ceil τ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1σ (Nat.le_ceil τ)
  have h5 : (1 + 4 / σ) ^ d ≤ (5 : ℝ) ^ d * (1 / σ) ^ d := by
    have hle : 1 + 4 / σ ≤ 5 * (1 / σ) := by
      have : 4 / σ = 4 * (1 / σ) := by ring
      linarith
    calc
      (1 + 4 / σ) ^ d ≤ (5 * (1 / σ)) ^ d :=
        pow_le_pow_left₀ (by positivity) hle d
      _ = (5 : ℝ) ^ d * (1 / σ) ^ d := mul_pow 5 (1 / σ) d
  have hC : γ⁻¹ * (2 * τ / Real.exp 1) ^ τ * (5 : ℝ) ^ d ≤ homologicalConst γ τ d :=
    le_max_right _ _
  calc
    γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ * (1 + 4 / σ) ^ d
        = (γ⁻¹ * (2 * τ / Real.exp 1) ^ τ * M) * (1 / σ) ^ τ * (1 + 4 / σ) ^ d := by
          rw [hrpow1]; ring
    _ ≤ (γ⁻¹ * (2 * τ / Real.exp 1) ^ τ * M) * (1 / σ) ^ (Nat.ceil τ) *
          ((5 : ℝ) ^ d * (1 / σ) ^ d) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow2 (by positivity)) h5
            (by positivity) (by positivity)
    _ = (γ⁻¹ * (2 * τ / Real.exp 1) ^ τ * (5 : ℝ) ^ d) *
          (1 / σ) ^ (Nat.ceil τ + d) * M := by
          rw [pow_add]; ring
    _ ≤ homologicalConst γ τ d * (1 / σ) ^ (Nat.ceil τ + d) * M := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (by positivity)) hM

private lemma integrableOn_unitCube_of_continuous {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] {f : (ι → ℝ) → E} (hf : Continuous f) :
    MeasureTheory.IntegrableOn f (unitCube ι) MeasureTheory.volume := by
  have hcomp : IsCompact (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set
    (Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self)

lemma continuous_realStrip_eval {ι E : Type*} [TopologicalSpace E]
    {s : ℝ} (hs : 0 < s) {g : (ι → ℂ) → E}
    (hg : ContinuousOn g (complexStrip ι s)) :
    Continuous fun x : ι → ℝ ↦ g (ofRealVec (fun i ↦ 2 * Real.pi * x i)) := by
  have hmap : Continuous fun x : ι → ℝ ↦ ofRealVec (fun i ↦ 2 * Real.pi * x i) :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_apply i))
  exact hg.comp_continuous hmap fun x ↦ ofRealVec_mem_complexStrip hs _

private lemma stripFourierCoeff_zero_const {ι : Type*} [Fintype ι] (c : ℂ) :
    stripFourierCoeff (fun _ : ι → ℂ ↦ c) 0 = c := by
  rw [stripFourierCoeff_def]
  simp only [neg_zero, fourierMode_zero, mul_one, MeasureTheory.setIntegral_const,
    MeasureTheory.Measure.real_def, volume_unitCube, ENNReal.toReal_one, one_smul]

private lemma stripFourierCoeff_zero_add {ι : Type*} [Fintype ι]
    {g₁ g₂ : (ι → ℂ) → ℂ}
    (h₁ : Continuous fun x : ι → ℝ ↦ g₁ (ofRealVec (fun i ↦ 2 * Real.pi * x i)))
    (h₂ : Continuous fun x : ι → ℝ ↦ g₂ (ofRealVec (fun i ↦ 2 * Real.pi * x i))) :
    stripFourierCoeff (fun z ↦ g₁ z + g₂ z) 0 =
      stripFourierCoeff g₁ 0 + stripFourierCoeff g₂ 0 := by
  simp only [stripFourierCoeff_def, neg_zero, fourierMode_zero, mul_one]
  exact MeasureTheory.integral_add (integrableOn_unitCube_of_continuous h₁)
    (integrableOn_unitCube_of_continuous h₂)

private lemma stripFourierCoeff_zero_sub {ι : Type*} [Fintype ι]
    {g₁ g₂ : (ι → ℂ) → ℂ}
    (h₁ : Continuous fun x : ι → ℝ ↦ g₁ (ofRealVec (fun i ↦ 2 * Real.pi * x i)))
    (h₂ : Continuous fun x : ι → ℝ ↦ g₂ (ofRealVec (fun i ↦ 2 * Real.pi * x i))) :
    stripFourierCoeff (fun z ↦ g₁ z - g₂ z) 0 =
      stripFourierCoeff g₁ 0 - stripFourierCoeff g₂ 0 := by
  simp only [stripFourierCoeff_def, neg_zero, fourierMode_zero, mul_one]
  exact MeasureTheory.integral_sub (integrableOn_unitCube_of_continuous h₁)
    (integrableOn_unitCube_of_continuous h₂)

private lemma stripFourierCoeff_zero_mul_const {ι : Type*} [Fintype ι]
    {g : (ι → ℂ) → ℂ} (c : ℂ) :
    stripFourierCoeff (fun z ↦ g z * c) 0 = stripFourierCoeff g 0 * c := by
  simp only [stripFourierCoeff_def, neg_zero, fourierMode_zero, mul_one]
  exact MeasureTheory.integral_mul_const c _

private lemma stripFourierCoeff_zero_sum {ι κ : Type*} [Fintype ι] (s : Finset κ)
    {g : κ → (ι → ℂ) → ℂ}
    (hg : ∀ a ∈ s, Continuous fun x : ι → ℝ ↦ g a (ofRealVec (fun i ↦ 2 * Real.pi * x i))) :
    stripFourierCoeff (fun z ↦ ∑ a ∈ s, g a z) 0 =
      ∑ a ∈ s, stripFourierCoeff (g a) 0 := by
  simp only [stripFourierCoeff_def, neg_zero, fourierMode_zero, mul_one]
  exact MeasureTheory.integral_finsetSum s fun a ha ↦
    integrableOn_unitCube_of_continuous (hg a ha)

/-- Torus mean (0th Fourier coefficient) of a vector-valued function on a complex strip. -/
def vecAvg {ι : Type*} [Fintype ι] (g : (ι → ℂ) → (ι → ℂ)) : ι → ℂ :=
  fun i ↦ stripFourierCoeff (fun z ↦ g z i) 0

@[simp]
lemma vecAvg_apply {ι : Type*} [Fintype ι] (g : (ι → ℂ) → (ι → ℂ)) (i : ι) :
    vecAvg g i = stripFourierCoeff (fun z ↦ g z i) 0 := rfl

/-- Torus mean (0th Fourier coefficient) of a matrix-valued function on a complex strip. -/
def matAvg {ι : Type*} [Fintype ι] (A : (ι → ℂ) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ stripFourierCoeff (fun z ↦ A z i j) 0

lemma vecAvg_add {ι : Type*} [Fintype ι] {g₁ g₂ : (ι → ℂ) → (ι → ℂ)}
    (h₁ : Continuous fun x : ι → ℝ ↦ g₁ (ofRealVec (fun i ↦ 2 * Real.pi * x i)))
    (h₂ : Continuous fun x : ι → ℝ ↦ g₂ (ofRealVec (fun i ↦ 2 * Real.pi * x i))) :
    vecAvg (fun z ↦ g₁ z + g₂ z) = vecAvg g₁ + vecAvg g₂ := by
  ext i
  exact stripFourierCoeff_zero_add ((continuous_apply i).comp h₁) ((continuous_apply i).comp h₂)

lemma vecAvg_mat_mulVec_const {ι : Type*} [Fintype ι]
    {A : (ι → ℂ) → Matrix ι ι ℂ} (c : ι → ℂ)
    (hA : Continuous fun x : ι → ℝ ↦ A (ofRealVec (fun i ↦ 2 * Real.pi * x i))) :
    vecAvg (fun z ↦ A z *ᵥ c) = matAvg A *ᵥ c := by
  ext i
  simp only [vecAvg, Matrix.mulVec, dotProduct, matAvg, Matrix.of_apply]
  rw [stripFourierCoeff_zero_sum Finset.univ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hA)).mul continuous_const]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact stripFourierCoeff_zero_mul_const (c j)

theorem norm_vecAvg_le {ι : Type*} [Fintype ι] {g : (ι → ℂ) → (ι → ℂ)} {B : ℝ}
    (hB : 0 ≤ B)
    (hg : Continuous fun x : ι → ℝ ↦ g (ofRealVec (fun i ↦ 2 * Real.pi * x i)))
    (hbd : ∀ x : ι → ℝ, ‖g (ofRealVec x)‖ ≤ B) :
    ‖vecAvg g‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun i ↦ ?_
  simp only [vecAvg, stripFourierCoeff_def, neg_zero, fourierMode_zero, mul_one]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ x ∈ unitCube ι,
      ‖g (ofRealVec (fun j ↦ 2 * Real.pi * x j)) i‖ ≤ B := fun x _ ↦
    (norm_le_pi_norm _ i).trans (hbd _)
  have hint_const : ∫ _ in unitCube ι, B = B := by
    simp [MeasureTheory.Measure.real_def, volume_unitCube]
  calc
    ∫ x in unitCube ι, ‖g (ofRealVec (fun j ↦ 2 * Real.pi * x j)) i‖
        ≤ ∫ _ in unitCube ι, B :=
          MeasureTheory.setIntegral_mono_on
            (integrableOn_unitCube_of_continuous (((continuous_apply i).comp hg).norm))
            (integrableOn_unitCube_of_continuous continuous_const)
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hle
    _ = B := hint_const

private lemma norm_matAvg_sub_le {ι : Type*} [Fintype ι] {A : (ι → ℂ) → Matrix ι ι ℂ}
    (M₀ : Matrix ι ι ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hA : Continuous fun x : ι → ℝ ↦ A (ofRealVec (fun i ↦ 2 * Real.pi * x i)))
    (hbd : ∀ x : ι → ℝ, ‖A (ofRealVec x) - M₀‖ ≤ B) :
    ‖matAvg A - M₀‖ ≤ B := by
  rw [Matrix.linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  change ‖(matAvg A - M₀) *ᵥ v‖ ≤ B * ‖v‖
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg v))).mpr fun i ↦ ?_
  have hentry : ∀ j : ι, (matAvg A - M₀) i j =
      stripFourierCoeff (fun z ↦ A z i j - M₀ i j) 0 := by
    intro j
    have hconst : M₀ i j = stripFourierCoeff (fun _ : ι → ℂ ↦ M₀ i j) 0 :=
      (stripFourierCoeff_zero_const (M₀ i j)).symm
    have hsub := stripFourierCoeff_zero_sub (g₁ := fun z ↦ A z i j) (g₂ := fun _ ↦ M₀ i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hA)) continuous_const
    change stripFourierCoeff (fun z ↦ A z i j) 0 - M₀ i j = _
    rw [hsub, ← hconst]
  have hmul : ((matAvg A - M₀) *ᵥ v) i =
      ∫ x in unitCube ι, ((A (ofRealVec (fun k ↦ 2 * Real.pi * x k)) - M₀) *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct]
    have hsum : ∑ j : ι, (matAvg A - M₀) i j * v j =
        ∑ j : ι, stripFourierCoeff (fun z ↦ (A z i j - M₀ i j) * v j) 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hentry j, ← stripFourierCoeff_zero_mul_const]
    rw [hsum, ← stripFourierCoeff_zero_sum Finset.univ fun j _ ↦
      (((continuous_apply j).comp ((continuous_apply i).comp hA)).sub
        continuous_const).mul continuous_const]
    simp only [stripFourierCoeff_def, neg_zero, fourierMode_zero, mul_one, Matrix.sub_apply]
    rfl
  rw [hmul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hcont_fn : Continuous fun x : ι → ℝ ↦
      ‖((A (ofRealVec (fun k ↦ 2 * Real.pi * x k)) - M₀) *ᵥ v) i‖ := by
    have hsub : Continuous fun x : ι → ℝ ↦ A (ofRealVec (fun k ↦ 2 * Real.pi * x k)) - M₀ :=
      hA.sub continuous_const
    have hmv : Continuous fun x : ι → ℝ ↦
        (A (ofRealVec (fun k ↦ 2 * Real.pi * x k)) - M₀) *ᵥ v :=
      (mulVecCLM (ι := ι)).continuous₂.comp (hsub.prodMk continuous_const)
    exact ((continuous_apply i).comp hmv).norm
  have hle : ∀ x ∈ unitCube ι,
      ‖((A (ofRealVec (fun k ↦ 2 * Real.pi * x k)) - M₀) *ᵥ v) i‖ ≤ B * ‖v‖ := by
    intro x _
    calc
      ‖((A (ofRealVec (fun k ↦ 2 * Real.pi * x k)) - M₀) *ᵥ v) i‖
          ≤ ‖(A (ofRealVec (fun k ↦ 2 * Real.pi * x k)) - M₀) *ᵥ v‖ := norm_le_pi_norm _ i
      _ ≤ ‖A (ofRealVec (fun k ↦ 2 * Real.pi * x k)) - M₀‖ * ‖v‖ :=
        Matrix.linfty_opNorm_mulVec _ _
      _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg v)
  have hint_const : ∫ _ in unitCube ι, B * ‖v‖ = B * ‖v‖ := by
    simp [MeasureTheory.Measure.real_def, volume_unitCube]
  calc
    ∫ x in unitCube ι, ‖((A (ofRealVec (fun k ↦ 2 * Real.pi * x k)) - M₀) *ᵥ v) i‖
        ≤ ∫ _ in unitCube ι, B * ‖v‖ :=
          MeasureTheory.setIntegral_mono_on
            (integrableOn_unitCube_of_continuous hcont_fn)
            (integrableOn_unitCube_of_continuous continuous_const)
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hle
    _ = B * ‖v‖ := hint_const

lemma isRealVec_vecAvg {ι : Type*} [Fintype ι] {g : (ι → ℂ) → (ι → ℂ)}
    (hg : IsRealVecOnReal g) : ∀ i : ι, (vecAvg g i).im = 0 :=
  fun i ↦ im_stripFourierCoeff_zero_of_isRealOnReal (hg i)

private lemma isRealMatrix_matAvg {ι : Type*} [Fintype ι] {A : (ι → ℂ) → Matrix ι ι ℂ}
    (hA : IsRealMatOnReal A) : IsRealMatrix (matAvg A) :=
  fun i j ↦ im_stripFourierCoeff_zero_of_isRealOnReal (hA i j)

private lemma norm_matrix_entry_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (i j : ι) :
    ‖M i j‖ ≤ ‖M‖ := by
  exact_mod_cast Matrix.nnNorm_apply_le_linfty_opNNNorm M i j

private lemma norm_matrix_le_card_mul_entry {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j : ι, ‖M i j‖ ≤ B) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) * B := by
  rw [Matrix.linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hB) fun v ↦ ?_
  change ‖M *ᵥ v‖ ≤ (Fintype.card ι : ℝ) * B * ‖v‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  calc
    ‖∑ j : ι, M i j * v j‖ ≤ ∑ j : ι, ‖M i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : ι, ‖M i j‖ * ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    _ ≤ ∑ _j : ι, B * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (h i j) (norm_le_pi_norm v j) (norm_nonneg _) hB
    _ = (Fintype.card ι : ℝ) * B * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma jac_add_id {ι : Type*} [Fintype ι] [DecidableEq ι] {u : (ι → ℂ) → (ι → ℂ)}
    {z : ι → ℂ} (hu : DifferentiableAt ℂ u z) :
    jac (fun w ↦ w + u w) z = 1 + jac u z := by
  have h := jac_add (u := fun w : ι → ℂ ↦ w) (v := u) differentiableAt_id hu
  rw [jac_id] at h
  exact h

private lemma jac_const_add {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ)
    {v : (ι → ℂ) → (ι → ℂ)} {z : ι → ℂ} (hv : DifferentiableAt ℂ v z) :
    jac (fun w ↦ c + v w) z = jac v z := by
  have h := jac_add (u := fun _ : ι → ℂ ↦ c) (v := v) (differentiableAt_const c) hv
  rw [jac_const, zero_add] at h
  exact h

private lemma differentiableOn_hessII {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U) {H : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hH : AnalyticOnNhd ℂ H U) :
    DifferentiableOn ℂ (hessII H) U := by
  have hga := (analyticOnNhd_gradAction hU hH).fderiv_of_isOpen hU
  change DifferentiableOn ℂ (fun p i j ↦ hessII H p i j) U
  rw [differentiableOn_pi]
  intro i
  rw [differentiableOn_pi]
  intro j
  have hclm : DifferentiableOn ℂ
      (fun p ↦ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).comp
        (ContinuousLinearMap.apply ℂ (ι → ℂ) ((0 : ι → ℂ), (Pi.single j (1 : ℂ) : ι → ℂ))))
        (fderiv ℂ (gradAction H) p)) U :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).comp
      (ContinuousLinearMap.apply ℂ (ι → ℂ)
        ((0 : ι → ℂ), (Pi.single j (1 : ℂ) : ι → ℂ)))).differentiable.comp_differentiableOn
      hga.differentiableOn
  exact hclm

private lemma fderiv_mat_entry_apply {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix ι ι ℂ} {x v : E} (hA : DifferentiableAt ℂ A x) (i j : ι) :
    fderiv ℂ (fun w ↦ A w i j) x v = fderiv ℂ A x v i j := by
  rcases nonempty_fintype ι with ⟨_⟩
  let L : Matrix ι ι ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hd := L.hasFDerivAt.comp x hA.hasFDerivAt
  have hcomp : L ∘ A = fun w ↦ A w i j := rfl
  rw [hcomp] at hd
  exact congrArg (fun f : E →L[ℂ] ℂ ↦ f v) hd.fderiv

private lemma fderiv_vec_coord_apply {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → (ι → ℂ)} {x v : E} (hu : DifferentiableAt ℂ u x) (i : ι) :
    fderiv ℂ (fun w ↦ u w i) x v = fderiv ℂ u x v i := by
  rw [fderiv_apply hu i]
  rfl

private lemma fderiv_const_add_mat {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : Matrix ι ι ℂ) (A : E → Matrix ι ι ℂ) (x : E) :
    fderiv ℂ (fun w ↦ C + A w) x = fderiv ℂ A x := by
  rcases nonempty_fintype ι with ⟨_⟩
  exact fderiv_const_add C

private lemma jac_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {u : (ι → ℂ) → (ι → ℂ)}
    {z : ι → ℂ} (hu : DifferentiableAt ℂ u z) :
    jac (fun w ↦ -u w) z = -jac u z := by
  have h := jac_sub (u := fun _ : ι → ℂ ↦ (0 : ι → ℂ)) (v := u) (differentiableAt_const 0) hu
  simp only [zero_sub, jac_zero] at h
  exact h

private lemma one_le_card_real (ι : Type*) [Fintype ι] [Nonempty ι] :
    (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := ι)

end Helpers

/-! ### Exact symplectic and vanishing-mean identities for approximate tori -/

section KamIdentities

/-- Analytic Hamiltonian and Kolmogorov non-degeneracy parameters for the KAM Newton scheme. -/
structure KamEnv (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] where
  /-- Diophantine frequency vector. -/
  ω : ι → ℝ
  /-- Diophantine constant `γ > 0`. -/
  γ : ℝ
  /-- Diophantine exponent `τ ≥ 0`. -/
  τ : ℝ
  hω : IsDiophantineVector ω γ τ
  /-- Base real action coordinate `y₀`. -/
  y₀ : ι → ℝ
  /-- Initial complex angle-strip half-width `s₁`. -/
  s₁ : ℝ
  /-- Initial complex action-ball radius `r₁`. -/
  r₁ : ℝ
  hs₁_pos : 0 < s₁
  hs₁_le : s₁ ≤ 1
  hr₁_pos : 0 < r₁
  /-- Complexified Hamiltonian `H(θ, I)`. -/
  H : (ι → ℂ) × (ι → ℂ) → ℂ
  /-- Uniform sup-norm bound on `H`. -/
  boundH : ℝ
  hboundH : 0 ≤ boundH
  hH_an : AnalyticOnNhd ℂ H (complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁)
  hH_per : ∀ θ ∈ complexStrip ι s₁, ∀ y ∈ Metric.ball (ofRealVec y₀) r₁, ∀ k : ι → ℤ,
    H (θ + twoPiLatticeComplex k, y) = H (θ, y)
  hH_real : ∀ θ : ι → ℝ, ∀ y ∈ Metric.ball y₀ r₁, (H (ofRealVec θ, ofRealVec y)).im = 0
  hH_bd : ∀ p ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁, ‖H p‖ ≤ boundH
  /-- Uniform Cauchy/Taylor derivative bound `≥ 1` on `H`. -/
  derivBound : ℝ
  hderivBound : 1 ≤ derivBound
  hgrad_bd : ∀ p ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁,
    ‖gradTheta H p‖ ≤ derivBound ∧ ‖gradAction H p‖ ≤ derivBound
  hhess_bd : ∀ p ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁,
    ‖hessTT H p‖ ≤ derivBound ∧ ‖hessTI H p‖ ≤ derivBound ∧
      ‖hessIT H p‖ ≤ derivBound ∧ ‖hessII H p‖ ≤ derivBound
  hhessII_lip : ∀ p ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁,
    ∀ q ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁,
    ‖hessII H q - hessII H p‖ ≤ derivBound * ‖q - p‖
  htay_act : ∀ p ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁,
    ∀ q ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁,
    ‖gradAction H q - gradAction H p -
      (hessIT H p *ᵥ (q.1 - p.1) + hessII H p *ᵥ (q.2 - p.2))‖ ≤ derivBound * ‖q - p‖ ^ 2
  htay_ang : ∀ p ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁,
    ∀ q ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁,
    ‖gradTheta H q - gradTheta H p -
      (hessTT H p *ᵥ (q.1 - p.1) + hessTI H p *ᵥ (q.2 - p.2))‖ ≤ derivBound * ‖q - p‖ ^ 2
  /-- Reference invertible action Hessian matrix `M₀`. -/
  M₀ : Matrix ι ι ℂ
  hM₀_unit : IsUnit M₀
  /-- Upper bound `κ ≥ 1` on `‖M₀⁻¹‖`. -/
  κ : ℝ
  hκ_ge : 1 ≤ κ
  hκ_inv : ‖Ring.inverse M₀‖ ≤ κ
  hhessII_close : ∀ θ ∈ complexStrip ι s₁,
    ‖hessII H (θ, ofRealVec y₀) - M₀‖ ≤ 1 / (4 * κ)
  /-- Target uniform `C¹` deformation budget `ρStar`. -/
  ρStar : ℝ
  hρStar_pos : 0 < ρStar
  hρStar_s : ρStar ≤ s₁ / 4
  hρStar_r : ρStar ≤ r₁ / 2
  hρStar_half : ρStar ≤ 1 / 2
  hρStar_avg : 7 * (Fintype.card ι : ℝ) * derivBound * ρStar ≤ 1 / (4 * κ)

/-- Complex strip-ball phase-space domain `complexStrip ι P.s₁ ×ˢ ball (ofRealVec P.y₀) P.r₁`. -/
def KamEnv.U1 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : KamEnv ι) : Set ((ι → ℂ) × (ι → ℂ)) :=
  complexStrip ι P.s₁ ×ˢ Metric.ball (ofRealVec P.y₀) P.r₁

lemma KamEnv.U1_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (P : KamEnv ι) :
    P.U1 = complexStrip ι P.s₁ ×ˢ Metric.ball (ofRealVec P.y₀) P.r₁ := rfl

lemma KamEnv.isOpen_U1 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : KamEnv ι) : IsOpen P.U1 :=
  (isOpen_complexStrip P.s₁).prod Metric.isOpen_ball

/-- An approximate analytic invariant torus on a complex strip `complexStrip ι s`. -/
structure TorusApprox {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : KamEnv ι) where
  /-- Current complex strip half-width. -/
  s : ℝ
  /-- Current uniform invariance residual bound. -/
  e : ℝ
  /-- Current uniform `C¹` deformation bound. -/
  ρ : ℝ
  hs_pos : 0 < s
  hs_le : s ≤ P.s₁ / 2
  he_nonneg : 0 ≤ e
  hρ_nonneg : 0 ≤ ρ
  hρ_le : ρ ≤ P.ρStar
  /-- Periodic angle-component deformation `u`. -/
  u : (ι → ℂ) → (ι → ℂ)
  /-- Periodic action-component deformation `v`. -/
  v : (ι → ℂ) → (ι → ℂ)
  hu_diff : DifferentiableOn ℂ u (complexStrip ι s)
  hv_diff : DifferentiableOn ℂ v (complexStrip ι s)
  hu_per : IsTwoPiPeriodicOnC u (complexStrip ι s)
  hv_per : IsTwoPiPeriodicOnC v (complexStrip ι s)
  hu_real : IsRealVecOnReal u
  hv_real : IsRealVecOnReal v
  hu_bd : ∀ z ∈ complexStrip ι s, ‖u z‖ ≤ ρ
  hv_bd : ∀ z ∈ complexStrip ι s, ‖v z‖ ≤ ρ
  hDu_bd : ∀ z ∈ complexStrip ι s, ‖jac u z‖ ≤ ρ
  hDv_bd : ∀ z ∈ complexStrip ι s, ‖jac v z‖ ≤ ρ
  hE₁_bd : ∀ z ∈ complexStrip ι s,
    ‖fderiv ℂ u z (ofRealVec P.ω) + ofRealVec P.ω -
      gradAction P.H (z + u z, ofRealVec P.y₀ + v z)‖ ≤ e
  hE₂_bd : ∀ z ∈ complexStrip ι s,
    ‖fderiv ℂ v z (ofRealVec P.ω) +
      gradTheta P.H (z + u z, ofRealVec P.y₀ + v z)‖ ≤ e

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Complexified torus embedding `K(z) = (z + u(z), y₀ + v(z))`. -/
def TorusApprox.K {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) : (ι → ℂ) × (ι → ℂ) :=
  (z + T.u z, ofRealVec P.y₀ + T.v z)

lemma TorusApprox.K_def {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) :
    T.K z = (z + T.u z, ofRealVec P.y₀ + T.v z) := rfl

/-- Angle Jacobian block `A(z) = I + Du(z)`. -/
def TorusApprox.A {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) : Matrix ι ι ℂ :=
  1 + jac T.u z

lemma TorusApprox.A_def {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) :
    T.A z = 1 + jac T.u z := rfl

/-- Action Jacobian block `B(z) = Dv(z)`. -/
def TorusApprox.B {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) : Matrix ι ι ℂ :=
  jac T.v z

lemma TorusApprox.B_def {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) :
    T.B z = jac T.v z := rfl

/-- Angle invariance residual `E₁(z) = ∂_ω u(z) + ω - ∂_I H(K(z))`. -/
def TorusApprox.E₁ {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) : ι → ℂ :=
  fderiv ℂ T.u z (ofRealVec P.ω) + ofRealVec P.ω - gradAction P.H (T.K z)

lemma TorusApprox.E₁_def {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) :
    T.E₁ z = fderiv ℂ T.u z (ofRealVec P.ω) + ofRealVec P.ω - gradAction P.H (T.K z) := rfl

/-- Action invariance residual `E₂(z) = ∂_ω v(z) + ∂_θ H(K(z))`. -/
def TorusApprox.E₂ {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) : ι → ℂ :=
  fderiv ℂ T.v z (ofRealVec P.ω) + gradTheta P.H (T.K z)

lemma TorusApprox.E₂_def {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) :
    T.E₂ z = fderiv ℂ T.v z (ofRealVec P.ω) + gradTheta P.H (T.K z) := rfl

/-- Torsion matrix `S(z) = A(z)⁻¹ ∂²_{II} H(K(z)) A(z)⁻ᵀ`. -/
def TorusApprox.S {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) : Matrix ι ι ℂ :=
  Ring.inverse (T.A z) * hessII P.H (T.K z) * (Ring.inverse (T.A z))ᵀ

lemma TorusApprox.S_def {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) :
    T.S z = Ring.inverse (T.A z) * hessII P.H (T.K z) * (Ring.inverse (T.A z))ᵀ := rfl

/-- Symplectic isotropy defect `Ω(z) = A(z)ᵀ B(z) - B(z)ᵀ A(z)`. -/
def TorusApprox.Ω {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) : Matrix ι ι ℂ :=
  (T.A z)ᵀ * T.B z - (T.B z)ᵀ * T.A z

lemma TorusApprox.Ω_def {P : KamEnv ι} (T : TorusApprox P) (z : ι → ℂ) :
    T.Ω z = (T.A z)ᵀ * T.B z - (T.B z)ᵀ * T.A z := rfl

lemma TorusApprox.hu_an {P : KamEnv ι} (T : TorusApprox P) :
    AnalyticOnNhd ℂ T.u (complexStrip ι T.s) :=
  analyticOnNhd_vec_of_differentiableOn_complexStrip T.hs_pos T.hu_diff T.hu_per T.hu_bd

lemma TorusApprox.hv_an {P : KamEnv ι} (T : TorusApprox P) :
    AnalyticOnNhd ℂ T.v (complexStrip ι T.s) :=
  analyticOnNhd_vec_of_differentiableOn_complexStrip T.hs_pos T.hv_diff T.hv_per T.hv_bd

lemma TorusApprox.mem_U1 {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) : T.K z ∈ P.U1 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · change |(z i + T.u z i).im| < P.s₁
    have hu_im : |(T.u z i).im| ≤ T.ρ :=
      (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (T.u z) i).trans (T.hu_bd z hz))
    have htri : |(z i + T.u z i).im| ≤ |(z i).im| + |(T.u z i).im| := by
      rw [Complex.add_im]; exact abs_add_le _ _
    have hzi : |(z i).im| < T.s := hz i
    linarith [T.hs_le, T.hρ_le, P.hρStar_s, P.hs₁_pos]
  · rw [Metric.mem_ball, dist_eq_norm]
    change ‖ofRealVec P.y₀ + T.v z - ofRealVec P.y₀‖ < P.r₁
    rw [add_sub_cancel_left]
    calc
      ‖T.v z‖ ≤ T.ρ := T.hv_bd z hz
      _ ≤ P.ρStar := T.hρ_le
      _ ≤ P.r₁ / 2 := P.hρStar_r
      _ < P.r₁ := half_lt_self P.hr₁_pos

lemma TorusApprox.isUnit_A {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) : IsUnit (T.A z) :=
  isUnit_one_add_of_norm_le_half ((T.hDu_bd z hz).trans (T.hρ_le.trans P.hρStar_half))

lemma TorusApprox.norm_A_le {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) : ‖T.A z‖ ≤ 2 := by
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := norm_one_matrix_le
  have h2 : ‖jac T.u z‖ ≤ 1 / 2 := (T.hDu_bd z hz).trans (T.hρ_le.trans P.hρStar_half)
  calc
    ‖T.A z‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖jac T.u z‖ := norm_add_le _ _
    _ ≤ 1 + 1 / 2 := add_le_add h1 h2
    _ ≤ 2 := by norm_num

lemma TorusApprox.norm_B_le {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) : ‖T.B z‖ ≤ 1 :=
  (T.hDv_bd z hz).trans (T.hρ_le.trans (P.hρStar_half.trans (by norm_num)))

lemma TorusApprox.norm_Ainv_le {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) : ‖Ring.inverse (T.A z)‖ ≤ 2 :=
  norm_ringInverse_one_add_le ((T.hDu_bd z hz).trans (T.hρ_le.trans P.hρStar_half))

lemma TorusApprox.norm_Ainv_sub_one_le {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) : ‖Ring.inverse (T.A z) - 1‖ ≤ 2 * T.ρ := by
  have hmul : Ring.inverse (T.A z) * T.A z = 1 := Ring.inverse_mul_cancel (T.A z) (T.isUnit_A hz)
  have heq : Ring.inverse (T.A z) - 1 = -(Ring.inverse (T.A z) * jac T.u z) := by
    have hadd : Ring.inverse (T.A z) + Ring.inverse (T.A z) * jac T.u z = 1 := by
      simpa [TorusApprox.A, mul_add, mul_one] using hmul
    have hsub : Ring.inverse (T.A z) - 1 = -(Ring.inverse (T.A z) * jac T.u z) := by
      rw [← hadd]; abel
    exact hsub
  rw [heq, norm_neg]
  exact (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul (T.norm_Ainv_le hz) (T.hDu_bd z hz) (norm_nonneg _) (by norm_num))

lemma TorusApprox.norm_AinvT_le {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) :
    ‖(Ring.inverse (T.A z))ᵀ‖ ≤ 2 * (Fintype.card ι : ℝ) := by
  calc
    ‖(Ring.inverse (T.A z))ᵀ‖ ≤ (Fintype.card ι : ℝ) * ‖Ring.inverse (T.A z)‖ :=
      norm_transpose_le _
    _ ≤ (Fintype.card ι : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (T.norm_Ainv_le hz) (Nat.cast_nonneg _)
    _ = 2 * (Fintype.card ι : ℝ) := mul_comm _ _

lemma TorusApprox.norm_S_le {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) :
    ‖T.S z‖ ≤ 4 * (Fintype.card ι : ℝ) * P.derivBound := by
  have hH2 : ‖hessII P.H (T.K z)‖ ≤ P.derivBound := (P.hhess_bd (T.K z) (T.mem_U1 hz)).2.2.2
  calc
    ‖T.S z‖ ≤ ‖Ring.inverse (T.A z) * hessII P.H (T.K z)‖ * ‖(Ring.inverse (T.A z))ᵀ‖ :=
      Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖Ring.inverse (T.A z)‖ * ‖hessII P.H (T.K z)‖) * ‖(Ring.inverse (T.A z))ᵀ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (2 * P.derivBound) * (2 * (Fintype.card ι : ℝ)) := by
      refine mul_le_mul (mul_le_mul (T.norm_Ainv_le hz) hH2 (norm_nonneg _) (by norm_num))
        (T.norm_AinvT_le hz) (norm_nonneg _) (by linarith [P.hderivBound])
    _ = 4 * (Fintype.card ι : ℝ) * P.derivBound := by ring

lemma TorusApprox.diff_A {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ T.A (complexStrip ι T.s) :=
  (differentiableOn_const (1 : Matrix ι ι ℂ)).add
    (differentiableOn_jac (isOpen_complexStrip T.s) T.hu_an)

lemma TorusApprox.diff_B {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ T.B (complexStrip ι T.s) :=
  differentiableOn_jac (isOpen_complexStrip T.s) T.hv_an

lemma TorusApprox.diff_Ainv {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ (fun z ↦ Ring.inverse (T.A z)) (complexStrip ι T.s) :=
  differentiableOn_comp_ringInverse (isOpen_complexStrip T.s) T.diff_A (fun _ hz ↦ T.isUnit_A hz)

lemma TorusApprox.diff_AinvT {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ (fun z ↦ (Ring.inverse (T.A z))ᵀ) (complexStrip ι T.s) :=
  differentiableOn_mat_transpose T.diff_Ainv

lemma TorusApprox.diff_K {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ T.K (complexStrip ι T.s) :=
  (differentiableOn_id.add T.hu_diff).prodMk ((differentiableOn_const _).add T.hv_diff)

lemma TorusApprox.diff_gradAction_K {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ (fun z ↦ gradAction P.H (T.K z)) (complexStrip ι T.s) :=
  ((analyticOnNhd_gradAction P.isOpen_U1 P.hH_an).differentiableOn).comp T.diff_K
    (fun _ hz ↦ T.mem_U1 hz)

lemma TorusApprox.diff_gradTheta_K {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ (fun z ↦ gradTheta P.H (T.K z)) (complexStrip ι T.s) :=
  ((analyticOnNhd_gradTheta P.isOpen_U1 P.hH_an).differentiableOn).comp T.diff_K
    (fun _ hz ↦ T.mem_U1 hz)

lemma TorusApprox.diff_hessII_K {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ (fun z ↦ hessII P.H (T.K z)) (complexStrip ι T.s) :=
  (differentiableOn_hessII P.isOpen_U1 P.hH_an).comp T.diff_K (fun _ hz ↦ T.mem_U1 hz)

lemma TorusApprox.diff_dirDeriv_u {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ (fun z ↦ fderiv ℂ T.u z (ofRealVec P.ω)) (complexStrip ι T.s) := by
  have heq : (fun z ↦ fderiv ℂ T.u z (ofRealVec P.ω)) =
      fun z ↦ jac T.u z *ᵥ ofRealVec P.ω := by
    ext z i; rw [jac_mulVec]
  rw [heq]
  exact differentiableOn_mat_mulVec (differentiableOn_jac (isOpen_complexStrip T.s) T.hu_an)
    (differentiableOn_const _)

lemma TorusApprox.diff_dirDeriv_v {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ (fun z ↦ fderiv ℂ T.v z (ofRealVec P.ω)) (complexStrip ι T.s) := by
  have heq : (fun z ↦ fderiv ℂ T.v z (ofRealVec P.ω)) =
      fun z ↦ jac T.v z *ᵥ ofRealVec P.ω := by
    ext z i; rw [jac_mulVec]
  rw [heq]
  exact differentiableOn_mat_mulVec (differentiableOn_jac (isOpen_complexStrip T.s) T.hv_an)
    (differentiableOn_const _)

lemma TorusApprox.diff_E₁ {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ T.E₁ (complexStrip ι T.s) :=
  (T.diff_dirDeriv_u.add (differentiableOn_const _)).sub T.diff_gradAction_K

lemma TorusApprox.diff_E₂ {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ T.E₂ (complexStrip ι T.s) :=
  T.diff_dirDeriv_v.add T.diff_gradTheta_K

lemma TorusApprox.diff_S {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ T.S (complexStrip ι T.s) :=
  differentiableOn_mat_mul (differentiableOn_mat_mul T.diff_Ainv T.diff_hessII_K) T.diff_AinvT

lemma TorusApprox.diff_Ω {P : KamEnv ι} (T : TorusApprox P) :
    DifferentiableOn ℂ T.Ω (complexStrip ι T.s) :=
  (differentiableOn_mat_mul (differentiableOn_mat_transpose T.diff_A) T.diff_B).sub
    (differentiableOn_mat_mul (differentiableOn_mat_transpose T.diff_B) T.diff_A)

lemma TorusApprox.per_A {P : KamEnv ι} (T : TorusApprox P) :
    IsTwoPiPeriodicOnC T.A (complexStrip ι T.s) := by
  intro z hz k
  simp [TorusApprox.A, isTwoPiPeriodicOnC_jac T.hu_diff T.hu_per z hz k]

lemma TorusApprox.per_B {P : KamEnv ι} (T : TorusApprox P) :
    IsTwoPiPeriodicOnC T.B (complexStrip ι T.s) :=
  isTwoPiPeriodicOnC_jac T.hv_diff T.hv_per

lemma TorusApprox.per_Ainv {P : KamEnv ι} (T : TorusApprox P) :
    IsTwoPiPeriodicOnC (fun z ↦ Ring.inverse (T.A z)) (complexStrip ι T.s) := by
  intro z hz k; simp [T.per_A z hz k]

lemma TorusApprox.per_grad_hess {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) (k : ι → ℤ) :
    gradTheta P.H (T.K (z + twoPiLatticeComplex k)) = gradTheta P.H (T.K z) ∧
    gradAction P.H (T.K (z + twoPiLatticeComplex k)) = gradAction P.H (T.K z) ∧
    hessII P.H (T.K (z + twoPiLatticeComplex k)) = hessII P.H (T.K z) := by
  have hKshift : T.K (z + twoPiLatticeComplex k) =
      ((z + T.u z) + twoPiLatticeComplex k, ofRealVec P.y₀ + T.v z) := by
    simp only [TorusApprox.K, T.hu_per z hz k, T.hv_per z hz k]
    exact Prod.ext (by abel_nf) rfl
  rw [hKshift]
  have hmem := T.mem_U1 hz
  exact grad_hessII_twoPiPeriodic P.hH_an P.hH_per hmem.1 hmem.2 k

lemma TorusApprox.per_E₁ {P : KamEnv ι} (T : TorusApprox P) :
    IsTwoPiPeriodicOnC T.E₁ (complexStrip ι T.s) := by
  intro z hz k
  have hdu : fderiv ℂ T.u (z + twoPiLatticeComplex k) (ofRealVec P.ω) =
      fderiv ℂ T.u z (ofRealVec P.ω) := by
    rw [← jac_mulVec, ← jac_mulVec, isTwoPiPeriodicOnC_jac T.hu_diff T.hu_per z hz k]
  simp [TorusApprox.E₁, hdu, (T.per_grad_hess hz k).2.1]

lemma TorusApprox.per_E₂ {P : KamEnv ι} (T : TorusApprox P) :
    IsTwoPiPeriodicOnC T.E₂ (complexStrip ι T.s) := by
  intro z hz k
  have hdv : fderiv ℂ T.v (z + twoPiLatticeComplex k) (ofRealVec P.ω) =
      fderiv ℂ T.v z (ofRealVec P.ω) := by
    rw [← jac_mulVec, ← jac_mulVec, isTwoPiPeriodicOnC_jac T.hv_diff T.hv_per z hz k]
  simp [TorusApprox.E₂, hdv, (T.per_grad_hess hz k).1]

lemma TorusApprox.per_S {P : KamEnv ι} (T : TorusApprox P) :
    IsTwoPiPeriodicOnC T.S (complexStrip ι T.s) := by
  intro z hz k
  simp [TorusApprox.S, T.per_A z hz k, (T.per_grad_hess hz k).2.2]

lemma TorusApprox.per_Ω {P : KamEnv ι} (T : TorusApprox P) :
    IsTwoPiPeriodicOnC T.Ω (complexStrip ι T.s) := by
  intro z hz k
  simp [TorusApprox.Ω, T.per_A z hz k, T.per_B z hz k]

lemma TorusApprox.real_A {P : KamEnv ι} (T : TorusApprox P) : IsRealMatOnReal T.A :=
  isRealMatOnReal_add isRealMatOnReal_one (isRealMatOnReal_jac T.hs_pos T.hu_diff T.hu_real)

lemma TorusApprox.real_B {P : KamEnv ι} (T : TorusApprox P) : IsRealMatOnReal T.B :=
  isRealMatOnReal_jac T.hs_pos T.hv_diff T.hv_real

lemma TorusApprox.real_Ainv {P : KamEnv ι} (T : TorusApprox P) :
    IsRealMatOnReal (fun z ↦ Ring.inverse (T.A z)) :=
  isRealMatOnReal_ringInverse (fun x ↦ T.isUnit_A (ofRealVec_mem_complexStrip T.hs_pos x))
    T.real_A

lemma TorusApprox.real_grad_hess {P : KamEnv ι} (T : TorusApprox P) (x : ι → ℝ) :
    (∀ i, (gradTheta P.H (T.K (ofRealVec x)) i).im = 0) ∧
    (∀ i, (gradAction P.H (T.K (ofRealVec x)) i).im = 0) ∧
    IsRealMatrix (hessII P.H (T.K (ofRealVec x))) := by
  let θ' : ι → ℝ := fun i ↦ x i + (T.u (ofRealVec x) i).re
  let y' : ι → ℝ := fun i ↦ P.y₀ i + (T.v (ofRealVec x) i).re
  have hx : ofRealVec x ∈ complexStrip ι T.s := ofRealVec_mem_complexStrip T.hs_pos x
  have hK : T.K (ofRealVec x) = (ofRealVec θ', ofRealVec y') := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · apply Complex.ext
      · simp [TorusApprox.K, θ', ofRealVec_apply]
      · simp [TorusApprox.K, θ', ofRealVec_apply, T.hu_real i x]
    · apply Complex.ext
      · simp [TorusApprox.K, y', ofRealVec_apply]
      · simp [TorusApprox.K, y', ofRealVec_apply, T.hv_real i x]
  have hy' : y' ∈ Metric.ball P.y₀ P.r₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖y' - P.y₀‖ ≤ T.ρ := by
      refine (pi_norm_le_iff_of_nonneg T.hρ_nonneg).mpr fun i ↦ ?_
      have hre : ‖(y' - P.y₀) i‖ = ‖T.v (ofRealVec x) i‖ := by
        simp only [Pi.sub_apply, y', add_sub_cancel_left]
        rw [Real.norm_eq_abs, ← Complex.abs_re_eq_norm.mpr (T.hv_real i x)]
      rw [hre]
      exact (norm_le_pi_norm (T.v (ofRealVec x)) i).trans (T.hv_bd _ hx)
    linarith [T.hρ_le, P.hρStar_r, P.hr₁_pos]
  rw [hK]
  exact grad_hessII_real_on_real P.hs₁_pos P.hH_an P.hH_real hy'

lemma TorusApprox.real_E₁ {P : KamEnv ι} (T : TorusApprox P) : IsRealVecOnReal T.E₁ := by
  have hdu : IsRealVecOnReal (fun z ↦ fderiv ℂ T.u z (ofRealVec P.ω)) := by
    have heq : (fun z ↦ fderiv ℂ T.u z (ofRealVec P.ω)) =
        fun z ↦ jac T.u z *ᵥ ofRealVec P.ω := by
      ext z i; rw [jac_mulVec]
    rw [heq]
    exact isRealVecOnReal_mulVec (isRealMatOnReal_jac T.hs_pos T.hu_diff T.hu_real)
      (isRealVecOnReal_const_ofRealVec P.ω)
  exact isRealVecOnReal_sub (isRealVecOnReal_add hdu (isRealVecOnReal_const_ofRealVec P.ω))
    (fun i x ↦ (T.real_grad_hess x).2.1 i)

lemma TorusApprox.real_E₂ {P : KamEnv ι} (T : TorusApprox P) : IsRealVecOnReal T.E₂ := by
  have hdv : IsRealVecOnReal (fun z ↦ fderiv ℂ T.v z (ofRealVec P.ω)) := by
    have heq : (fun z ↦ fderiv ℂ T.v z (ofRealVec P.ω)) =
        fun z ↦ jac T.v z *ᵥ ofRealVec P.ω := by
      ext z i; rw [jac_mulVec]
    rw [heq]
    exact isRealVecOnReal_mulVec (isRealMatOnReal_jac T.hs_pos T.hv_diff T.hv_real)
      (isRealVecOnReal_const_ofRealVec P.ω)
  exact isRealVecOnReal_add hdv (fun i x ↦ (T.real_grad_hess x).1 i)

lemma TorusApprox.real_S {P : KamEnv ι} (T : TorusApprox P) : IsRealMatOnReal T.S :=
  isRealMatOnReal_mul
    (isRealMatOnReal_mul T.real_Ainv (fun i j x ↦ (T.real_grad_hess x).2.2 i j))
    (isRealMatOnReal_transpose T.real_Ainv)

/-- Invertibility, inverse bound, and reality of the averaged torsion matrix `matAvg T.S`. -/
theorem kam_avgS_isUnit {P : KamEnv ι} (T : TorusApprox P) :
    IsUnit (matAvg T.S) ∧
    ‖Ring.inverse (matAvg T.S)‖ ≤ 2 * P.κ ∧
    IsRealMatrix (Ring.inverse (matAvg T.S)) := by
  have hpt : ∀ z ∈ complexStrip ι T.s, ‖T.S z - P.M₀‖ ≤ 1 / (2 * P.κ) := by
    intro z hz
    set Ainv := Ring.inverse (T.A z)
    set H2 := hessII P.H (T.K z)
    set H2₀ := hessII P.H (z, ofRealVec P.y₀)
    have htel : T.S z - P.M₀ =
        (Ainv - 1) * H2 * Ainvᵀ + H2 * (Ainvᵀ - 1) + (H2 - H2₀) + (H2₀ - P.M₀) := by
      simp only [TorusApprox.S, Ainv, H2, H2₀]
      noncomm_ring
    rw [htel]
    have hH2 : ‖H2‖ ≤ P.derivBound := (P.hhess_bd (T.K z) (T.mem_U1 hz)).2.2.2
    have hAinv1 : ‖Ainv - 1‖ ≤ 2 * T.ρ := T.norm_Ainv_sub_one_le hz
    have hAinvT : ‖Ainvᵀ‖ ≤ 2 * (Fintype.card ι : ℝ) := T.norm_AinvT_le hz
    have hAinvT1 : ‖Ainvᵀ - 1‖ ≤ 2 * (Fintype.card ι : ℝ) * T.ρ := by
      have htr : Ainvᵀ - 1 = (Ainv - 1)ᵀ := by simp [Matrix.transpose_sub, Matrix.transpose_one]
      rw [htr]
      calc
        ‖(Ainv - 1)ᵀ‖ ≤ (Fintype.card ι : ℝ) * ‖Ainv - 1‖ := norm_transpose_le _
        _ ≤ (Fintype.card ι : ℝ) * (2 * T.ρ) :=
          mul_le_mul_of_nonneg_left hAinv1 (Nat.cast_nonneg _)
        _ = 2 * (Fintype.card ι : ℝ) * T.ρ := by ring
    have hρ0 : 0 ≤ T.ρ := T.hρ_nonneg
    have hL0 : 0 ≤ P.derivBound := by linarith [P.hderivBound]
    have hκ0_pos : 0 < P.κ := by linarith [P.hκ_ge]
    have ht1 : ‖(Ainv - 1) * H2 * Ainvᵀ‖ ≤ 4 * (Fintype.card ι : ℝ) * P.derivBound * T.ρ := by
      calc
        ‖(Ainv - 1) * H2 * Ainvᵀ‖ ≤ ‖(Ainv - 1) * H2‖ * ‖Ainvᵀ‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ (‖Ainv - 1‖ * ‖H2‖) * ‖Ainvᵀ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((2 * T.ρ) * P.derivBound) * (2 * (Fintype.card ι : ℝ)) := by
          refine mul_le_mul (mul_le_mul hAinv1 hH2 (norm_nonneg _) (by positivity))
            hAinvT (norm_nonneg _) (by positivity)
        _ = 4 * (Fintype.card ι : ℝ) * P.derivBound * T.ρ := by ring
    have ht2 : ‖H2 * (Ainvᵀ - 1)‖ ≤ 2 * (Fintype.card ι : ℝ) * P.derivBound * T.ρ := by
      calc
        ‖H2 * (Ainvᵀ - 1)‖ ≤ ‖H2‖ * ‖Ainvᵀ - 1‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ P.derivBound * (2 * (Fintype.card ι : ℝ) * T.ρ) :=
          mul_le_mul hH2 hAinvT1 (norm_nonneg _) hL0
        _ = 2 * (Fintype.card ι : ℝ) * P.derivBound * T.ρ := by ring
    have hz1 : z ∈ complexStrip ι P.s₁ :=
      complexStrip_mono (by linarith [T.hs_le, P.hs₁_pos]) hz
    have hmem0 : (z, ofRealVec P.y₀) ∈ P.U1 := ⟨hz1, Metric.mem_ball_self P.hr₁_pos⟩
    have ht3 : ‖H2 - H2₀‖ ≤ (Fintype.card ι : ℝ) * P.derivBound * T.ρ := by
      have hdiff : T.K z - (z, ofRealVec P.y₀) = (T.u z, T.v z) := by
        ext i <;> simp [TorusApprox.K]
      have hnorm : ‖T.K z - (z, ofRealVec P.y₀)‖ ≤ T.ρ := by
        rw [hdiff, Prod.norm_def]
        exact max_le (T.hu_bd z hz) (T.hv_bd z hz)
      have h1d : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := one_le_card_real ι
      calc
        ‖H2 - H2₀‖ ≤ P.derivBound * ‖T.K z - (z, ofRealVec P.y₀)‖ :=
          P.hhessII_lip _ hmem0 _ (T.mem_U1 hz)
        _ ≤ P.derivBound * T.ρ := mul_le_mul_of_nonneg_left hnorm hL0
        _ ≤ (Fintype.card ι : ℝ) * (P.derivBound * T.ρ) :=
          le_mul_of_one_le_left (by positivity) h1d
        _ = (Fintype.card ι : ℝ) * P.derivBound * T.ρ := by ring
    have ht4 : ‖H2₀ - P.M₀‖ ≤ 1 / (4 * P.κ) := P.hhessII_close z hz1
    have h123 : 7 * (Fintype.card ι : ℝ) * P.derivBound * T.ρ ≤ 1 / (4 * P.κ) := by
      calc
        7 * (Fintype.card ι : ℝ) * P.derivBound * T.ρ
            ≤ 7 * (Fintype.card ι : ℝ) * P.derivBound * P.ρStar := by
              have hnonneg : 0 ≤ 7 * (Fintype.card ι : ℝ) * P.derivBound := by positivity
              exact mul_le_mul_of_nonneg_left T.hρ_le hnonneg
        _ ≤ 1 / (4 * P.κ) := P.hρStar_avg
    have htri1 := norm_add_le ((Ainv - 1) * H2 * Ainvᵀ + H2 * (Ainvᵀ - 1) + (H2 - H2₀))
      (H2₀ - P.M₀)
    have htri2 := norm_add_le ((Ainv - 1) * H2 * Ainvᵀ + H2 * (Ainvᵀ - 1)) (H2 - H2₀)
    have htri3 := norm_add_le ((Ainv - 1) * H2 * Ainvᵀ) (H2 * (Ainvᵀ - 1))
    have hhalf : 1 / (4 * P.κ) + 1 / (4 * P.κ) = 1 / (2 * P.κ) := by
      field_simp [hκ0_pos.ne']; ring
    linarith
  have hκ_pos : 0 < P.κ := by linarith [P.hκ_ge]
  have havg_sub : ‖matAvg T.S - P.M₀‖ ≤ 1 / (2 * P.κ) :=
    norm_matAvg_sub_le P.M₀ (by positivity)
      (continuous_realStrip_eval T.hs_pos T.diff_S.continuousOn)
      (fun x ↦ hpt _ (ofRealVec_mem_complexStrip T.hs_pos x))
  have hmul : ‖Ring.inverse P.M₀‖ * ‖matAvg T.S - P.M₀‖ ≤ 1 / 2 := by
    calc
      ‖Ring.inverse P.M₀‖ * ‖matAvg T.S - P.M₀‖ ≤ P.κ * (1 / (2 * P.κ)) :=
        mul_le_mul P.hκ_inv havg_sub (norm_nonneg _) hκ_pos.le
      _ = 1 / 2 := by field_simp [hκ_pos.ne']
  have ⟨hunit, hinv_le⟩ := isUnit_of_norm_sub_le P.hM₀_unit hmul
  refine ⟨hunit, hinv_le.trans (by linarith [P.hκ_inv]),
    isRealMatrix_ringInverse hunit (isRealMatrix_matAvg T.real_S)⟩

/-- Identity 1: directional derivatives `∂_ω A` and `∂_ω B` along `ofRealVec P.ω`. -/
theorem kam_identity_one {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) :
    fderiv ℂ T.A z (ofRealVec P.ω) =
      hessIT P.H (T.K z) * T.A z + hessII P.H (T.K z) * T.B z + jac T.E₁ z ∧
    fderiv ℂ T.B z (ofRealVec P.ω) =
      -(hessTT P.H (T.K z) * T.A z + hessTI P.H (T.K z) * T.B z) + jac T.E₂ z := by
  have hopen := isOpen_complexStrip (ι := ι) T.s
  have hdu_at : DifferentiableAt ℂ T.u z := (T.hu_diff z hz).differentiableAt (hopen.mem_nhds hz)
  have hdv_at : DifferentiableAt ℂ T.v z := (T.hv_diff z hz).differentiableAt (hopen.mem_nhds hz)
  have hmemU := T.mem_U1 hz
  have hθ_at : DifferentiableAt ℂ (fun w ↦ w + T.u w) z := differentiableAt_id.fun_add hdu_at
  have hI_at : DifferentiableAt ℂ (fun w ↦ ofRealVec P.y₀ + T.v w) z :=
    (differentiableAt_const _).fun_add hdv_at
  have hjac_θ : jac (fun w ↦ w + T.u w) z = T.A z := jac_add_id hdu_at
  have hjac_I : jac (fun w ↦ ofRealVec P.y₀ + T.v w) z = T.B z :=
    jac_const_add (ofRealVec P.y₀) hdv_at
  constructor
  · have hA_def : T.A = fun w ↦ (1 : Matrix ι ι ℂ) + jac T.u w := rfl
    rw [hA_def, fderiv_const_add_mat,
      fderiv_jac_eq_jac_dirDeriv hopen T.hu_an hz (ofRealVec P.ω)]
    have hfun : (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω)) =
        fun w ↦ (gradAction P.H (T.K w) + T.E₁ w) - ofRealVec P.ω := by
      ext w i; simp [TorusApprox.E₁]
    rw [hfun]
    have hd_ga : DifferentiableAt ℂ (fun w ↦ gradAction P.H (T.K w)) z :=
      (T.diff_gradAction_K z hz).differentiableAt (hopen.mem_nhds hz)
    have hd_E1 : DifferentiableAt ℂ T.E₁ z := (T.diff_E₁ z hz).differentiableAt (hopen.mem_nhds hz)
    have hga_at : DifferentiableAt ℂ (gradAction P.H) (z + T.u z, ofRealVec P.y₀ + T.v z) :=
      (analyticOnNhd_gradAction P.isOpen_U1 P.hH_an _ hmemU).differentiableAt
    rw [jac_sub (hd_ga.fun_add hd_E1) (differentiableAt_const _), jac_const, sub_zero,
      jac_add hd_ga hd_E1]
    have hKga : jac (fun w ↦ gradAction P.H (T.K w)) z =
        hessIT P.H (T.K z) * T.A z + hessII P.H (T.K z) * T.B z := by
      change jac (fun w ↦ gradAction P.H (w + T.u w, ofRealVec P.y₀ + T.v w)) z = _
      rw [jac_gradAction_comp hga_at hθ_at hI_at, hjac_θ, hjac_I]
      rfl
    rw [hKga]
    rfl
  · have hB_def : T.B = jac T.v := rfl
    rw [hB_def, fderiv_jac_eq_jac_dirDeriv hopen T.hv_an hz (ofRealVec P.ω)]
    have hfun : (fun w ↦ fderiv ℂ T.v w (ofRealVec P.ω)) =
        fun w ↦ T.E₂ w - gradTheta P.H (T.K w) := by
      ext w i; simp [TorusApprox.E₂]
    rw [hfun]
    have hd_gt : DifferentiableAt ℂ (fun w ↦ gradTheta P.H (T.K w)) z :=
      (T.diff_gradTheta_K z hz).differentiableAt (hopen.mem_nhds hz)
    have hd_E2 : DifferentiableAt ℂ T.E₂ z := (T.diff_E₂ z hz).differentiableAt (hopen.mem_nhds hz)
    have hgt_at : DifferentiableAt ℂ (gradTheta P.H) (z + T.u z, ofRealVec P.y₀ + T.v z) :=
      (analyticOnNhd_gradTheta P.isOpen_U1 P.hH_an _ hmemU).differentiableAt
    rw [jac_sub hd_E2 hd_gt]
    have hKgt : jac (fun w ↦ gradTheta P.H (T.K w)) z =
        hessTT P.H (T.K z) * T.A z + hessTI P.H (T.K z) * T.B z := by
      change jac (fun w ↦ gradTheta P.H (w + T.u w, ofRealVec P.y₀ + T.v w)) z = _
      rw [jac_gradTheta_comp hgt_at hθ_at hI_at, hjac_θ, hjac_I]
      rfl
    rw [hKgt, sub_eq_neg_add]
    rfl

/-- Identity 2a: every entry of the symplectic defect `Ω = Aᵀ B - Bᵀ A` has zero torus mean. -/
theorem kam_omega_zero_mean {P : KamEnv ι} (T : TorusApprox P) (j ℓ : ι) :
    stripFourierCoeff (fun z ↦ T.Ω z j ℓ) 0 = 0 := by
  have hopen := isOpen_complexStrip (ι := ι) T.s
  let α : ι → (ι → ℂ) → ℂ := fun a z ↦ ∑ m : ι, T.A z m a * T.v z m
  have hα_diff : ∀ a : ι, DifferentiableOn ℂ (α a) (complexStrip ι T.s) := by
    intro a
    refine DifferentiableOn.fun_sum fun m _ ↦ ?_
    have hA_ent : DifferentiableOn ℂ (fun z ↦ T.A z m a) (complexStrip ι T.s) := by
      have h1 := (differentiableOn_pi.mp T.diff_A) m
      exact (differentiableOn_pi.mp h1) a
    have hv_ent : DifferentiableOn ℂ (fun z ↦ T.v z m) (complexStrip ι T.s) :=
      (differentiableOn_pi.mp T.hv_diff) m
    exact hA_ent.mul hv_ent
  have hα_per : ∀ a : ι, IsTwoPiPeriodicOnC (α a) (complexStrip ι T.s) := by
    intro a z hz k
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [T.per_A z hz k, T.hv_per z hz k]
  have hα_bd : ∀ a : ι, ∀ z ∈ complexStrip ι T.s, ‖α a z‖ ≤ (Fintype.card ι : ℝ) * (2 * T.ρ) := by
    intro a z hz
    calc
      ‖α a z‖ ≤ ∑ m : ι, ‖T.A z m a * T.v z m‖ := norm_sum_le _ _
      _ = ∑ m : ι, ‖T.A z m a‖ * ‖T.v z m‖ := Finset.sum_congr rfl fun m _ ↦ norm_mul _ _
      _ ≤ ∑ _m : ι, 2 * T.ρ := Finset.sum_le_sum fun m _ ↦
        mul_le_mul ((norm_matrix_entry_le _ _ _).trans (T.norm_A_le hz))
          ((norm_le_pi_norm _ m).trans (T.hv_bd z hz)) (norm_nonneg _) (by norm_num)
      _ = (Fintype.card ι : ℝ) * (2 * T.ρ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hα_fderiv : ∀ a b : ι, ∀ z ∈ complexStrip ι T.s,
      fderiv ℂ (α a) z (Pi.single b 1) =
        ∑ m : ι, (fderiv ℂ (fun w ↦ T.A w m a) z (Pi.single b 1) * T.v z m +
          T.A z m a * T.B z m b) := by
    intro a b z hz
    have hterm : ∀ m ∈ (Finset.univ : Finset ι),
        HasFDerivAt (fun w ↦ T.A w m a * T.v w m)
          (T.v z m • fderiv ℂ (fun w ↦ T.A w m a) z +
            T.A z m a • fderiv ℂ (fun w ↦ T.v w m) z) z := by
      intro m _
      have hA_at : DifferentiableAt ℂ (fun w ↦ T.A w m a) z :=
        ((differentiableOn_pi.mp ((differentiableOn_pi.mp T.diff_A) m) a) z hz).differentiableAt
          (hopen.mem_nhds hz)
      have hv_at : DifferentiableAt ℂ (fun w ↦ T.v w m) z :=
        ((differentiableOn_pi.mp T.hv_diff m) z hz).differentiableAt (hopen.mem_nhds hz)
      have hmul := hA_at.hasFDerivAt.fun_mul hv_at.hasFDerivAt
      simpa [add_comm] using hmul
    have hsum := HasFDerivAt.fun_sum hterm
    have hfn : (fun w ↦ ∑ m : ι, T.A w m a * T.v w m) = α a := rfl
    rw [← hfn, hsum.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdv_at : DifferentiableAt ℂ T.v z := (T.hv_diff z hz).differentiableAt (hopen.mem_nhds hz)
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← jac_apply_eq_fderiv_coord hdv_at m b]
    change T.v z m * fderiv ℂ (fun w ↦ T.A w m a) z (Pi.single b 1) + T.A z m a * T.B z m b = _
    ring
  have hsymm_A : ∀ m : ι, ∀ z ∈ complexStrip ι T.s,
      fderiv ℂ (fun w ↦ T.A w m j) z (Pi.single ℓ 1) =
        fderiv ℂ (fun w ↦ T.A w m ℓ) z (Pi.single j 1) := by
    intro m z hz
    have hA_at : DifferentiableAt ℂ T.A z := (T.diff_A z hz).differentiableAt (hopen.mem_nhds hz)
    rw [fderiv_mat_entry_apply hA_at m j, fderiv_mat_entry_apply hA_at m ℓ]
    have hAfun : T.A = fun w ↦ (1 : Matrix ι ι ℂ) + jac T.u w := rfl
    rw [hAfun, fderiv_const_add_mat,
      fderiv_jac_eq_jac_dirDeriv hopen T.hu_an hz (Pi.single ℓ 1),
      fderiv_jac_eq_jac_dirDeriv hopen T.hu_an hz (Pi.single j 1)]
    have hfd_an : DifferentiableAt ℂ (fderiv ℂ T.u) z :=
      (T.hu_an.fderiv_of_isOpen hopen z hz).differentiableAt
    have h1 : jac (fun w ↦ fderiv ℂ T.u w (Pi.single ℓ 1)) z m j =
        fderiv ℂ (fderiv ℂ T.u) z (Pi.single j 1) (Pi.single ℓ 1) m := by
      have hd := (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single ℓ 1)).hasFDerivAt.comp z
        hfd_an.hasFDerivAt
      have hcomp : (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single ℓ 1)) ∘ fderiv ℂ T.u =
          fun w ↦ fderiv ℂ T.u w (Pi.single ℓ 1) := rfl
      rw [hcomp] at hd
      rw [jac_apply, hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have h2 : jac (fun w ↦ fderiv ℂ T.u w (Pi.single j 1)) z m ℓ =
        fderiv ℂ (fderiv ℂ T.u) z (Pi.single ℓ 1) (Pi.single j 1) m := by
      have hd := (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single j 1)).hasFDerivAt.comp z
        hfd_an.hasFDerivAt
      have hcomp : (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single j 1)) ∘ fderiv ℂ T.u =
          fun w ↦ fderiv ℂ T.u w (Pi.single j 1) := rfl
      rw [hcomp] at hd
      rw [jac_apply, hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [h1, h2]
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) T.u z := (T.hu_an z hz).contDiffAt
    exact congrFun
      (ContDiffAt.isSymmSndFDerivAt_of_omega hcd (Pi.single j 1) (Pi.single ℓ 1)) m
  have hΩ_eq : ∀ z ∈ complexStrip ι T.s,
      T.Ω z j ℓ = fderiv ℂ (α j) z (Pi.single ℓ 1) - fderiv ℂ (α ℓ) z (Pi.single j 1) := by
    intro z hz
    rw [hα_fderiv j ℓ z hz, hα_fderiv ℓ j z hz, ← Finset.sum_sub_distrib]
    have hΩ_sum : T.Ω z j ℓ = ∑ m : ι, (T.A z m j * T.B z m ℓ - T.A z m ℓ * T.B z m j) := by
      simp only [TorusApprox.Ω, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hΩ_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hsymm_A m z hz]; ring
  have hρ0 : 0 ≤ T.ρ := T.hρ_nonneg
  have h01 := stripFourierCoeff_fderiv_zero T.hs_pos
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) * (2 * T.ρ))
    (hα_diff j) (hα_per j) (hα_bd j) (Pi.single ℓ 1)
  have h02 := stripFourierCoeff_fderiv_zero T.hs_pos
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) * (2 * T.ρ))
    (hα_diff ℓ) (hα_per ℓ) (hα_bd ℓ) (Pi.single j 1)
  have hcont_fd : ∀ a b : ι,
      Continuous fun x : ι → ℝ ↦
        fderiv ℂ (α a) (ofRealVec (fun i ↦ 2 * Real.pi * x i)) (Pi.single b 1) := by
    intro a b
    have hα_an : AnalyticOnNhd ℂ (α a) (complexStrip ι T.s) :=
      analyticOnNhd_of_differentiableOn_complexStrip T.hs_pos (hα_diff a) (hα_per a) (hα_bd a)
    have hfd_cont : ContinuousOn (fun z ↦ fderiv ℂ (α a) z (Pi.single b 1))
        (complexStrip ι T.s) :=
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single b 1)).continuous.comp_continuousOn
        (hα_an.fderiv_of_isOpen hopen).continuousOn
    exact continuous_realStrip_eval T.hs_pos hfd_cont
  have hsub_eq : stripFourierCoeff (fun z ↦ T.Ω z j ℓ) 0 =
      stripFourierCoeff
        (fun z ↦ fderiv ℂ (α j) z (Pi.single ℓ 1) - fderiv ℂ (α ℓ) z (Pi.single j 1)) 0 := by
    rw [stripFourierCoeff_def, stripFourierCoeff_def]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
    exact congrArg (· * fourierMode (-0) _)
      (hΩ_eq _ (ofRealVec_mem_complexStrip T.hs_pos _))
  rw [hsub_eq, stripFourierCoeff_zero_sub (hcont_fd j ℓ) (hcont_fd ℓ j), h01, h02, sub_self]

/-- Identity 2b: directional derivative of the symplectic defect `Ω = Aᵀ B - Bᵀ A`. -/
theorem kam_omega_dirDeriv {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) :
    let Q := (jac T.E₁ z)ᵀ * T.B z + (T.A z)ᵀ * jac T.E₂ z
    fderiv ℂ T.Ω z (ofRealVec P.ω) = Q - Qᵀ := by
  intro Q
  have hopen := isOpen_complexStrip (ι := ι) T.s
  have hA_at : DifferentiableAt ℂ T.A z := (T.diff_A z hz).differentiableAt (hopen.mem_nhds hz)
  have hB_at : DifferentiableAt ℂ T.B z := (T.diff_B z hz).differentiableAt (hopen.mem_nhds hz)
  have hAB_diff : DifferentiableAt ℂ (fun w ↦ (T.A w)ᵀ * T.B w) z :=
    (differentiableOn_mat_mul (differentiableOn_mat_transpose T.diff_A) T.diff_B z
      hz).differentiableAt (hopen.mem_nhds hz)
  have hAT_at : DifferentiableAt ℂ (fun w ↦ (T.A w)ᵀ) z :=
    (differentiableOn_mat_transpose T.diff_A z hz).differentiableAt (hopen.mem_nhds hz)
  have hΩ_fun : T.Ω = fun w ↦ (T.A w)ᵀ * T.B w - ((T.A w)ᵀ * T.B w)ᵀ := by
    ext w i j; simp [TorusApprox.Ω, Matrix.transpose_mul]
  have hfd_AB : fderiv ℂ (fun w ↦ (T.A w)ᵀ * T.B w) z (ofRealVec P.ω) =
      (T.B z)ᵀ * hessII P.H (T.K z) * T.B z - (T.A z)ᵀ * hessTT P.H (T.K z) * T.A z + Q := by
    rw [fderiv_mat_mul_apply hAT_at hB_at, fderiv_mat_transpose_apply hA_at]
    have ⟨hdA, hdB⟩ := kam_identity_one T hz
    rw [hdA, hdB]
    have hmemU := T.mem_U1 hz
    have hTI : (hessIT P.H (T.K z))ᵀ = hessTI P.H (T.K z) := by
      have h := hessTI_transpose P.isOpen_U1 P.hH_an hmemU
      rw [← h, Matrix.transpose_transpose]
    have hII : (hessII P.H (T.K z))ᵀ = hessII P.H (T.K z) :=
      hessII_transpose P.isOpen_U1 P.hH_an hmemU
    simp only [Matrix.transpose_add, Matrix.transpose_mul, hTI, hII, Q]
    noncomm_ring
  have hsub_fd : HasFDerivAt (fun w ↦ (T.A w)ᵀ * T.B w - ((T.A w)ᵀ * T.B w)ᵀ)
      (fderiv ℂ (fun w ↦ (T.A w)ᵀ * T.B w) z -
        (transposeCLM ι).comp (fderiv ℂ (fun w ↦ (T.A w)ᵀ * T.B w) z)) z :=
    hAB_diff.hasFDerivAt.sub ((transposeCLM ι).hasFDerivAt.comp z hAB_diff.hasFDerivAt)
  have happly : fderiv ℂ T.Ω z (ofRealVec P.ω) =
      fderiv ℂ (fun w ↦ (T.A w)ᵀ * T.B w) z (ofRealVec P.ω) -
        (fderiv ℂ (fun w ↦ (T.A w)ᵀ * T.B w) z (ofRealVec P.ω))ᵀ := by
    rw [hΩ_fun, hsub_fd.fderiv]
    change fderiv ℂ (fun w ↦ (T.A w)ᵀ * T.B w) z (ofRealVec P.ω) -
      transposeCLM ι (fderiv ℂ (fun w ↦ (T.A w)ᵀ * T.B w) z (ofRealVec P.ω)) = _
    rw [transposeCLM_apply]
  rw [happly, hfd_AB]
  have hmemU := T.mem_U1 hz
  have hTT : (hessTT P.H (T.K z))ᵀ = hessTT P.H (T.K z) :=
    hessTT_transpose P.isOpen_U1 P.hH_an hmemU
  have hII : (hessII P.H (T.K z))ᵀ = hessII P.H (T.K z) :=
    hessII_transpose P.isOpen_U1 P.hH_an hmemU
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, hTT, hII]
  noncomm_ring

/-- Quantitative bound on the symplectic defect `Ω = Aᵀ B - Bᵀ A` on a shrunken strip. -/
theorem kam_omega_bound {P : KamEnv ι} (T : TorusApprox P)
    {σ : ℝ} (hσ : 0 < σ) (hσs : σ < T.s) :
    ∀ z ∈ complexStrip ι (T.s - σ),
      ‖T.Ω z‖ ≤ 12 * (Fintype.card ι : ℝ) ^ 2 *
        (2 : ℝ) ^ (Nat.ceil P.τ + Fintype.card ι) *
        homologicalConst P.γ P.τ (Fintype.card ι) *
        (1 / σ) ^ (Nat.ceil P.τ + Fintype.card ι + 1) * T.e := by
  have hopen := isOpen_complexStrip (ι := ι) T.s
  have hσ2 : 0 < σ / 2 := half_pos hσ
  have hσ2_lt : σ / 2 < T.s - σ / 2 := by linarith
  have hs2 : 0 < T.s - σ / 2 := by linarith
  have hσ2_le1 : σ / 2 ≤ 1 := by linarith [T.hs_le, P.hs₁_le]
  let d : ℕ := Fintype.card ι
  let Qfun : (ι → ℂ) → Matrix ι ι ℂ :=
    fun z ↦ (jac T.E₁ z)ᵀ * T.B z + (T.A z)ᵀ * jac T.E₂ z
  let Gfun : (ι → ℂ) → Matrix ι ι ℂ := fun z ↦ Qfun z - (Qfun z)ᵀ
  have hE1_an : AnalyticOnNhd ℂ T.E₁ (complexStrip ι T.s) :=
    analyticOnNhd_vec_of_differentiableOn_complexStrip T.hs_pos T.diff_E₁ T.per_E₁ T.hE₁_bd
  have hE2_an : AnalyticOnNhd ℂ T.E₂ (complexStrip ι T.s) :=
    analyticOnNhd_vec_of_differentiableOn_complexStrip T.hs_pos T.diff_E₂ T.per_E₂ T.hE₂_bd
  have hQ_diff : DifferentiableOn ℂ Qfun (complexStrip ι T.s) :=
    (differentiableOn_mat_mul
      (differentiableOn_mat_transpose (differentiableOn_jac hopen hE1_an)) T.diff_B).add
      (differentiableOn_mat_mul (differentiableOn_mat_transpose T.diff_A)
        (differentiableOn_jac hopen hE2_an))
  have hG_diff : DifferentiableOn ℂ Gfun (complexStrip ι T.s) :=
    hQ_diff.sub (differentiableOn_mat_transpose hQ_diff)
  have hG_per : IsTwoPiPeriodicOnC Gfun (complexStrip ι T.s) := by
    intro z hz k
    have hQ : Qfun (z + twoPiLatticeComplex k) = Qfun z := by
      simp only [Qfun, isTwoPiPeriodicOnC_jac T.diff_E₁ T.per_E₁ z hz k,
        isTwoPiPeriodicOnC_jac T.diff_E₂ T.per_E₂ z hz k, T.per_A z hz k, T.per_B z hz k]
    simp [Gfun, hQ]
  have hG_bd : ∀ z ∈ complexStrip ι (T.s - σ / 2), ∀ j ℓ : ι,
      ‖Gfun z j ℓ‖ ≤ 12 * (d : ℝ) * T.e / σ := by
    intro z hz j ℓ
    have hzs : z ∈ complexStrip ι T.s := complexStrip_mono (by linarith) hz
    have hJE1 : ‖jac T.E₁ z‖ ≤ 2 * T.e / σ := by
      rw [norm_jac]
      have h := norm_fderiv_le_of_complexStrip hσ2 T.he_nonneg T.diff_E₁ T.hE₁_bd hz
      have hdiv : T.e / (σ / 2) = 2 * T.e / σ := by ring
      rwa [hdiv] at h
    have hJE2 : ‖jac T.E₂ z‖ ≤ 2 * T.e / σ := by
      rw [norm_jac]
      have h := norm_fderiv_le_of_complexStrip hσ2 T.he_nonneg T.diff_E₂ T.hE₂_bd hz
      have hdiv : T.e / (σ / 2) = 2 * T.e / σ := by ring
      rwa [hdiv] at h
    have hQ_norm : ‖Qfun z‖ ≤ 6 * (d : ℝ) * T.e / σ := by
      have ht1 : ‖(jac T.E₁ z)ᵀ * T.B z‖ ≤ 2 * (d : ℝ) * T.e / σ := by
        calc
          ‖(jac T.E₁ z)ᵀ * T.B z‖ ≤ ‖(jac T.E₁ z)ᵀ‖ * ‖T.B z‖ := Matrix.linfty_opNorm_mul _ _
          _ ≤ ((d : ℝ) * ‖jac T.E₁ z‖) * 1 :=
            mul_le_mul (norm_transpose_le _) (T.norm_B_le hzs) (norm_nonneg _) (by positivity)
          _ ≤ ((d : ℝ) * (2 * T.e / σ)) * 1 := by
            rw [mul_one, mul_one]
            exact mul_le_mul_of_nonneg_left hJE1 (Nat.cast_nonneg _)
          _ = 2 * (d : ℝ) * T.e / σ := by ring
      have ht2 : ‖(T.A z)ᵀ * jac T.E₂ z‖ ≤ 4 * (d : ℝ) * T.e / σ := by
        calc
          ‖(T.A z)ᵀ * jac T.E₂ z‖ ≤ ‖(T.A z)ᵀ‖ * ‖jac T.E₂ z‖ := Matrix.linfty_opNorm_mul _ _
          _ ≤ ((d : ℝ) * 2) * (2 * T.e / σ) :=
            mul_le_mul ((norm_transpose_le _).trans
              (mul_le_mul_of_nonneg_left (T.norm_A_le hzs) (Nat.cast_nonneg _)))
              hJE2 (norm_nonneg _) (by positivity)
          _ = 4 * (d : ℝ) * T.e / σ := by ring
      calc
        ‖Qfun z‖ ≤ ‖(jac T.E₁ z)ᵀ * T.B z‖ + ‖(T.A z)ᵀ * jac T.E₂ z‖ := norm_add_le _ _
        _ ≤ 2 * (d : ℝ) * T.e / σ + 4 * (d : ℝ) * T.e / σ := add_le_add ht1 ht2
        _ = 6 * (d : ℝ) * T.e / σ := by ring
    change ‖Qfun z j ℓ - Qfun z ℓ j‖ ≤ 12 * (d : ℝ) * T.e / σ
    calc
      ‖Qfun z j ℓ - Qfun z ℓ j‖ ≤ ‖Qfun z j ℓ‖ + ‖Qfun z ℓ j‖ := norm_sub_le _ _
      _ ≤ ‖Qfun z‖ + ‖Qfun z‖ :=
        add_le_add (norm_matrix_entry_le _ _ _) (norm_matrix_entry_le _ _ _)
      _ ≤ 6 * (d : ℝ) * T.e / σ + 6 * (d : ℝ) * T.e / σ := add_le_add hQ_norm hQ_norm
      _ = 12 * (d : ℝ) * T.e / σ := by ring
  have hΩ_bd : ∀ z ∈ complexStrip ι T.s, ∀ j ℓ : ι, ‖T.Ω z j ℓ‖ ≤ 4 * (d : ℝ) := by
    intro z hz j ℓ
    have hAB : ‖(T.A z)ᵀ * T.B z‖ ≤ 2 * (d : ℝ) := by
      calc
        ‖(T.A z)ᵀ * T.B z‖ ≤ ‖(T.A z)ᵀ‖ * ‖T.B z‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ ((d : ℝ) * 2) * 1 :=
          mul_le_mul ((norm_transpose_le _).trans
            (mul_le_mul_of_nonneg_left (T.norm_A_le hz) (Nat.cast_nonneg _)))
            (T.norm_B_le hz) (norm_nonneg _) (by positivity)
        _ = 2 * (d : ℝ) := by ring
    have hBA : ‖(T.B z)ᵀ * T.A z‖ ≤ 2 * (d : ℝ) := by
      calc
        ‖(T.B z)ᵀ * T.A z‖ ≤ ‖(T.B z)ᵀ‖ * ‖T.A z‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ ((d : ℝ) * 1) * 2 :=
          mul_le_mul ((norm_transpose_le _).trans
            (mul_le_mul_of_nonneg_left (T.norm_B_le hz) (Nat.cast_nonneg _)))
            (T.norm_A_le hz) (norm_nonneg _) (by positivity)
        _ = 2 * (d : ℝ) := by ring
    exact (norm_matrix_entry_le _ _ _).trans ((norm_sub_le _ _).trans
      (by linarith))
  have hentry : ∀ j ℓ : ι, ∀ z ∈ complexStrip ι (T.s - σ),
      ‖T.Ω z j ℓ‖ ≤ 12 * (d : ℝ) * (2 : ℝ) ^ (Nat.ceil P.τ + d) *
        homologicalConst P.γ P.τ d * (1 / σ) ^ (Nat.ceil P.τ + d + 1) * T.e := by
    intro j ℓ z hz
    have hsub : complexStrip ι (T.s - σ / 2) ⊆ complexStrip ι T.s :=
      complexStrip_mono (by linarith)
    have hΩ_ent_diff : DifferentiableOn ℂ (fun w ↦ T.Ω w j ℓ) (complexStrip ι (T.s - σ / 2)) :=
      ((differentiableOn_pi.mp ((differentiableOn_pi.mp T.diff_Ω) j) ℓ).mono hsub)
    have hG_ent_diff : DifferentiableOn ℂ (fun w ↦ Gfun w j ℓ) (complexStrip ι (T.s - σ / 2)) :=
      ((differentiableOn_pi.mp ((differentiableOn_pi.mp hG_diff) j) ℓ).mono hsub)
    have heq_dir : ∀ w ∈ complexStrip ι (T.s - σ / 2),
        fderiv ℂ (fun y ↦ T.Ω y j ℓ) w (ofRealVec P.ω) = Gfun w j ℓ := by
      intro w hw
      have hws : w ∈ complexStrip ι T.s := hsub hw
      have hΩ_at : DifferentiableAt ℂ T.Ω w :=
        (T.diff_Ω w hws).differentiableAt (hopen.mem_nhds hws)
      rw [fderiv_mat_entry_apply hΩ_at j ℓ, kam_omega_dirDeriv T hws]
    have hz' : z ∈ complexStrip ι ((T.s - σ / 2) - σ / 2) := by
      have hsub_eq : (T.s - σ / 2) - σ / 2 = T.s - σ := by ring
      rwa [hsub_eq]
    have he0 : 0 ≤ T.e := T.he_nonneg
    have hraw := norm_le_of_dirDeriv_eq P.hω hσ2 hσ2_lt (by positivity)
      (by positivity : 0 ≤ 12 * (d : ℝ) * T.e / σ)
      hΩ_ent_diff (fun w hw k ↦ by simpa using congrFun (congrFun (T.per_Ω w (hsub hw) k) j) ℓ)
      (fun w hw ↦ hΩ_bd w (hsub hw) j ℓ) (kam_omega_zero_mean T j ℓ)
      hG_ent_diff (fun w hw k ↦ by simpa using congrFun (congrFun (hG_per w (hsub hw) k) j) ℓ)
      (fun w hw ↦ hG_bd w hw j ℓ) heq_dir z hz'
    have hnat := homological_bound_nat_pow P.hω.1 P.hω.2.1 hσ2 hσ2_le1
      (by positivity : 0 ≤ 12 * (d : ℝ) * T.e / σ) (d := d)
    have h1 := hraw.trans hnat
    have h2 : homologicalConst P.γ P.τ d * (1 / (σ / 2)) ^ (Nat.ceil P.τ + d) *
        (12 * (d : ℝ) * T.e / σ) =
        12 * (d : ℝ) * (2 : ℝ) ^ (Nat.ceil P.τ + d) *
          homologicalConst P.γ P.τ d * (1 / σ) ^ (Nat.ceil P.τ + d + 1) * T.e := by
      have hdiv2 : 1 / (σ / 2) = 2 * (1 / σ) := by ring
      rw [hdiv2, mul_pow, pow_succ]
      ring
    rwa [h2] at h1
  intro z hz
  have h := norm_matrix_le_card_mul_entry
    (by
      have hC := homologicalConst_pos P.γ P.τ d
      have hTe := T.he_nonneg
      positivity)
    (fun j ℓ ↦ hentry j ℓ z hz)
  refine h.trans_eq ?_
  simp only [d]; ring

/-- Identity 3: the projected normal residual `-(Aᵀ E₂ - Bᵀ E₁)` has zero torus mean. -/
theorem kam_rhs_zero_mean {P : KamEnv ι} (T : TorusApprox P) (j : ι) :
    stripFourierCoeff (fun z ↦ -(((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z) j)) 0 = 0 := by
  have hopen := isOpen_complexStrip (ι := ι) T.s
  let φ₁ : (ι → ℂ) → ℂ := fun z ↦ ∑ m : ι, T.A z m j * T.v z m
  let φ₂ : (ι → ℂ) → ℂ := fun z ↦
    P.H (T.K z) - ∑ m : ι, T.v z m * (fderiv ℂ T.u z (ofRealVec P.ω) m + ofRealVec P.ω m)
  have hφ₁_diff : DifferentiableOn ℂ φ₁ (complexStrip ι T.s) := by
    refine DifferentiableOn.fun_sum fun m _ ↦ ?_
    exact ((differentiableOn_pi.mp ((differentiableOn_pi.mp T.diff_A) m) j).mul
      ((differentiableOn_pi.mp T.hv_diff) m))
  have hφ₂_diff : DifferentiableOn ℂ φ₂ (complexStrip ι T.s) := by
    have hH_K : DifferentiableOn ℂ (fun z ↦ P.H (T.K z)) (complexStrip ι T.s) :=
      P.hH_an.differentiableOn.comp T.diff_K (fun _ hz ↦ T.mem_U1 hz)
    refine hH_K.sub (DifferentiableOn.fun_sum fun m _ ↦ ?_)
    exact ((differentiableOn_pi.mp T.hv_diff) m).mul
      (((differentiableOn_pi.mp T.diff_dirDeriv_u) m).add (differentiableOn_const _))
  have hφ₁_per : IsTwoPiPeriodicOnC φ₁ (complexStrip ι T.s) := by
    intro z hz k
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [T.per_A z hz k, T.hv_per z hz k]
  have hφ₂_per : IsTwoPiPeriodicOnC φ₂ (complexStrip ι T.s) := by
    intro z hz k
    have hKshift : T.K (z + twoPiLatticeComplex k) =
        ((z + T.u z) + twoPiLatticeComplex k, ofRealVec P.y₀ + T.v z) := by
      simp only [TorusApprox.K, T.hu_per z hz k, T.hv_per z hz k]
      exact Prod.ext (by abel_nf) rfl
    have hHK : P.H (T.K (z + twoPiLatticeComplex k)) = P.H (T.K z) := by
      rw [hKshift]
      exact P.hH_per _ (T.mem_U1 hz).1 _ (T.mem_U1 hz).2 k
    have hdu : fderiv ℂ T.u (z + twoPiLatticeComplex k) (ofRealVec P.ω) =
        fderiv ℂ T.u z (ofRealVec P.ω) := by
      rw [← jac_mulVec, ← jac_mulVec, isTwoPiPeriodicOnC_jac T.hu_diff T.hu_per z hz k]
    simp only [φ₂, hHK, T.hv_per z hz k, hdu]
  let M₁ : ℝ := (Fintype.card ι : ℝ) * (2 * T.ρ)
  let M₂ : ℝ :=
    P.boundH + (Fintype.card ι : ℝ) * (T.ρ * (T.ρ * ‖ofRealVec P.ω‖ + ‖ofRealVec P.ω‖))
  have hφ₁_bd : ∀ z ∈ complexStrip ι T.s, ‖φ₁ z‖ ≤ M₁ := by
    intro z hz
    calc
      ‖φ₁ z‖ ≤ ∑ m : ι, ‖T.A z m j * T.v z m‖ := norm_sum_le _ _
      _ = ∑ m : ι, ‖T.A z m j‖ * ‖T.v z m‖ := Finset.sum_congr rfl fun m _ ↦ norm_mul _ _
      _ ≤ ∑ _m : ι, 2 * T.ρ := Finset.sum_le_sum fun m _ ↦
        mul_le_mul ((norm_matrix_entry_le _ _ _).trans (T.norm_A_le hz))
          ((norm_le_pi_norm _ m).trans (T.hv_bd z hz)) (norm_nonneg _) (by norm_num)
      _ = M₁ := by simp [M₁, Finset.sum_const, nsmul_eq_mul]
  have hφ₂_bd : ∀ z ∈ complexStrip ι T.s, ‖φ₂ z‖ ≤ M₂ := by
    intro z hz
    have h1 : ‖P.H (T.K z)‖ ≤ P.boundH := P.hH_bd (T.K z) (T.mem_U1 hz)
    have hdu : ‖fderiv ℂ T.u z (ofRealVec P.ω)‖ ≤ T.ρ * ‖ofRealVec P.ω‖ := by
      rw [← jac_mulVec]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (T.hDu_bd z hz) (norm_nonneg _))
    have hsum : ‖∑ m : ι, T.v z m * (fderiv ℂ T.u z (ofRealVec P.ω) m + ofRealVec P.ω m)‖ ≤
        (Fintype.card ι : ℝ) * (T.ρ * (T.ρ * ‖ofRealVec P.ω‖ + ‖ofRealVec P.ω‖)) := by
      calc
        ‖∑ m : ι, T.v z m * (fderiv ℂ T.u z (ofRealVec P.ω) m + ofRealVec P.ω m)‖
            ≤ ∑ m : ι, ‖T.v z m * (fderiv ℂ T.u z (ofRealVec P.ω) m + ofRealVec P.ω m)‖ :=
              norm_sum_le _ _
        _ = ∑ m : ι, ‖T.v z m‖ * ‖fderiv ℂ T.u z (ofRealVec P.ω) m + ofRealVec P.ω m‖ :=
              Finset.sum_congr rfl fun m _ ↦ norm_mul _ _
        _ ≤ ∑ _m : ι, T.ρ * (T.ρ * ‖ofRealVec P.ω‖ + ‖ofRealVec P.ω‖) := by
              refine Finset.sum_le_sum fun m _ ↦
                mul_le_mul ((norm_le_pi_norm _ m).trans (T.hv_bd z hz)) ?_ (norm_nonneg _)
                  T.hρ_nonneg
              exact (norm_add_le _ _).trans (add_le_add ((norm_le_pi_norm _ m).trans hdu)
                (norm_le_pi_norm _ m))
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (norm_sub_le _ _).trans (add_le_add h1 hsum)
  have hid : ∀ z ∈ complexStrip ι T.s,
      fderiv ℂ φ₁ z (ofRealVec P.ω) + fderiv ℂ φ₂ z (Pi.single j 1) =
        ((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z) j := by
    intro z hz
    have hA_at : DifferentiableAt ℂ T.A z := (T.diff_A z hz).differentiableAt (hopen.mem_nhds hz)
    have hdu_at : DifferentiableAt ℂ T.u z := (T.hu_diff z hz).differentiableAt (hopen.mem_nhds hz)
    have hdv_at : DifferentiableAt ℂ T.v z := (T.hv_diff z hz).differentiableAt (hopen.mem_nhds hz)
    have hdir_at : DifferentiableAt ℂ (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω)) z :=
      (T.diff_dirDeriv_u z hz).differentiableAt (hopen.mem_nhds hz)
    -- Derivative of φ₁ along ofRealVec P.ω
    have hd1 : fderiv ℂ φ₁ z (ofRealVec P.ω) =
        ∑ m : ι, (fderiv ℂ (fun w ↦ T.A w m j) z (ofRealVec P.ω) * T.v z m +
          T.A z m j * fderiv ℂ T.v z (ofRealVec P.ω) m) := by
      have hterm : ∀ m ∈ (Finset.univ : Finset ι),
          HasFDerivAt (fun w ↦ T.A w m j * T.v w m)
            (T.v z m • fderiv ℂ (fun w ↦ T.A w m j) z +
              T.A z m j • fderiv ℂ (fun w ↦ T.v w m) z) z := by
        intro m _
        have hAm : DifferentiableAt ℂ (fun w ↦ T.A w m j) z :=
          ((differentiableOn_pi.mp ((differentiableOn_pi.mp T.diff_A) m) j) z hz).differentiableAt
            (hopen.mem_nhds hz)
        have hvm : DifferentiableAt ℂ (fun w ↦ T.v w m) z :=
          ((differentiableOn_pi.mp T.hv_diff m) z hz).differentiableAt (hopen.mem_nhds hz)
        simpa [add_comm] using hAm.hasFDerivAt.fun_mul hvm.hasFDerivAt
      have hsum := HasFDerivAt.fun_sum hterm
      have hfn : (fun w ↦ ∑ m : ι, T.A w m j * T.v w m) = φ₁ := rfl
      rw [← hfn, hsum.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, fderiv_vec_coord_apply hdv_at m]
      ring
    -- Derivative of φ₂ along Pi.single j 1
    have hHK_at : DifferentiableAt ℂ (fun w ↦ P.H (T.K w)) z :=
      (P.hH_an _ (T.mem_U1 hz)).differentiableAt.comp z
        ((T.diff_K z hz).differentiableAt (hopen.mem_nhds hz))
    have hsum_term : ∀ m ∈ (Finset.univ : Finset ι),
        HasFDerivAt (fun w ↦ T.v w m * (fderiv ℂ T.u w (ofRealVec P.ω) m + ofRealVec P.ω m))
          ((fderiv ℂ T.u z (ofRealVec P.ω) m + ofRealVec P.ω m) • fderiv ℂ (fun w ↦ T.v w m) z +
            T.v z m • fderiv ℂ (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω) m) z) z := by
      intro m _
      have hvm : DifferentiableAt ℂ (fun w ↦ T.v w m) z :=
        ((differentiableOn_pi.mp T.hv_diff m) z hz).differentiableAt (hopen.mem_nhds hz)
      have hdm : DifferentiableAt ℂ (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω) m) z :=
        ((differentiableOn_pi.mp T.diff_dirDeriv_u m) z hz).differentiableAt (hopen.mem_nhds hz)
      have hadd : HasFDerivAt (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω) m + ofRealVec P.ω m)
          (fderiv ℂ (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω) m) z) z :=
        hdm.hasFDerivAt.add_const (ofRealVec P.ω m)
      simpa [add_comm] using hvm.hasFDerivAt.fun_mul hadd
    have hsum_fd := HasFDerivAt.fun_sum hsum_term
    have hd2_sub : HasFDerivAt φ₂ (fderiv ℂ (fun w ↦ P.H (T.K w)) z -
        ∑ m : ι, ((fderiv ℂ T.u z (ofRealVec P.ω) m + ofRealVec P.ω m) •
          fderiv ℂ (fun w ↦ T.v w m) z +
          T.v z m • fderiv ℂ (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω) m) z)) z :=
      hHK_at.hasFDerivAt.fun_sub hsum_fd
    have hHK_dir : fderiv ℂ (fun w ↦ P.H (T.K w)) z (Pi.single j 1) =
        ∑ m : ι, (gradTheta P.H (T.K z) m * T.A z m j + gradAction P.H (T.K z) m * T.B z m j) := by
      have hθ_at : DifferentiableAt ℂ (fun w ↦ w + T.u w) z :=
        differentiableAt_id.fun_add hdu_at
      have hI_at : DifferentiableAt ℂ (fun w ↦ ofRealVec P.y₀ + T.v w) z :=
        (differentiableAt_const _).fun_add hdv_at
      change fderiv ℂ (fun w ↦ P.H (w + T.u w, ofRealVec P.y₀ + T.v w)) z (Pi.single j 1) = _
      rw [fderiv_comp_pair_eq (P.hH_an _ (T.mem_U1 hz)).differentiableAt hθ_at hI_at,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hθ : fderiv ℂ (fun w ↦ w + T.u w) z (Pi.single j 1) m = T.A z m j := by
        rw [← jac_apply, jac_add_id hdu_at]; rfl
      have hI : fderiv ℂ (fun w ↦ ofRealVec P.y₀ + T.v w) z (Pi.single j 1) m = T.B z m j := by
        rw [← jac_apply, jac_const_add (ofRealVec P.y₀) hdv_at]; rfl
      rw [hθ, hI]
      rfl
    have hcancel : ∀ m : ι,
        fderiv ℂ (fun w ↦ T.A w m j) z (ofRealVec P.ω) =
          fderiv ℂ (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω) m) z (Pi.single j 1) := by
      intro m
      rw [fderiv_mat_entry_apply hA_at m j]
      have hAfun : T.A = fun w ↦ (1 : Matrix ι ι ℂ) + jac T.u w := rfl
      rw [hAfun, fderiv_const_add_mat,
        fderiv_jac_eq_jac_dirDeriv hopen T.hu_an hz (ofRealVec P.ω),
        jac_apply_eq_fderiv_coord hdir_at m j]
    rw [hd1, hd2_sub.fderiv, sub_apply, sum_apply, hHK_dir,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hrhs : ((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z) j =
        ∑ m : ι, (T.A z m j * T.E₂ z m - T.B z m j * T.E₁ z m) := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
    rw [hrhs]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul,
      ← jac_apply_eq_fderiv_coord hdv_at m j, hcancel m]
    change fderiv ℂ (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω) m) z (Pi.single j 1) * T.v z m +
      T.A z m j * fderiv ℂ T.v z (ofRealVec P.ω) m +
      (gradTheta P.H (T.K z) m * T.A z m j + gradAction P.H (T.K z) m * T.B z m j -
        ((fderiv ℂ T.u z (ofRealVec P.ω) m + ofRealVec P.ω m) * T.B z m j +
          T.v z m * fderiv ℂ (fun w ↦ fderiv ℂ T.u w (ofRealVec P.ω) m) z (Pi.single j 1))) =
      T.A z m j * (fderiv ℂ T.v z (ofRealVec P.ω) m + gradTheta P.H (T.K z) m) -
      T.B z m j * (fderiv ℂ T.u z (ofRealVec P.ω) m + ofRealVec P.ω m -
        gradAction P.H (T.K z) m)
    ring
  have hM1 : 0 ≤ M₁ := by
    have hρ := T.hρ_nonneg
    simp only [M₁]; positivity
  have hM2 : 0 ≤ M₂ := by
    have hMH := P.hboundH
    have hρ := T.hρ_nonneg
    simp only [M₂]; positivity
  have h01 := stripFourierCoeff_fderiv_zero T.hs_pos hM1 hφ₁_diff hφ₁_per hφ₁_bd (ofRealVec P.ω)
  have h02 := stripFourierCoeff_fderiv_zero T.hs_pos hM2 hφ₂_diff hφ₂_per hφ₂_bd (Pi.single j 1)
  have hcont1 : Continuous fun x : ι → ℝ ↦
      fderiv ℂ φ₁ (ofRealVec (fun i ↦ 2 * Real.pi * x i)) (ofRealVec P.ω) := by
    have h1 := analyticOnNhd_of_differentiableOn_complexStrip T.hs_pos hφ₁_diff hφ₁_per hφ₁_bd
    exact continuous_realStrip_eval T.hs_pos
      ((ContinuousLinearMap.apply ℂ ℂ (ofRealVec P.ω)).continuous.comp_continuousOn
        (h1.fderiv_of_isOpen hopen).continuousOn)
  have hcont2 : Continuous fun x : ι → ℝ ↦
      fderiv ℂ φ₂ (ofRealVec (fun i ↦ 2 * Real.pi * x i)) (Pi.single j 1) := by
    have h2 := analyticOnNhd_of_differentiableOn_complexStrip T.hs_pos hφ₂_diff hφ₂_per hφ₂_bd
    exact continuous_realStrip_eval T.hs_pos
      ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1)).continuous.comp_continuousOn
        (h2.fderiv_of_isOpen hopen).continuousOn)
  have hpos_zero : stripFourierCoeff
      (fun z ↦ ((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z) j) 0 = 0 := by
    have heq : stripFourierCoeff (fun z ↦ ((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z) j) 0 =
        stripFourierCoeff
          (fun z ↦ fderiv ℂ φ₁ z (ofRealVec P.ω) + fderiv ℂ φ₂ z (Pi.single j 1)) 0 := by
      rw [stripFourierCoeff_def, stripFourierCoeff_def]
      refine MeasureTheory.setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
      exact congrArg (· * fourierMode (-0) _)
        (hid _ (ofRealVec_mem_complexStrip T.hs_pos _)).symm
    rw [heq, stripFourierCoeff_zero_add hcont1 hcont2, h01, h02, add_zero]
  have hneg : stripFourierCoeff
      (fun z ↦ -(((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z) j)) 0 =
      -stripFourierCoeff (fun z ↦ ((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z) j) 0 := by
    simp only [stripFourierCoeff_def, neg_zero, fourierMode_zero, mul_one,
      MeasureTheory.integral_neg]
  rw [hneg, hpos_zero, neg_zero]

end KamIdentities

end

end Dynamics
