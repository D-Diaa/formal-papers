module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SymmetricHyperbolic

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Constant-Coefficient Weighted `L²` Energy Theory for Symmetric Hyperbolic Systems

Weighted `L²(ℝ^d, ℂ)^M` energy coercivity, inhomogeneous Duhamel–Grönwall stability estimates,
and Cauchy uniqueness for spatially homogeneous Friedrichs symmetric hyperbolic systems
`A₀ ∂_t u + ∑_j A_j ∂_{x_j} u + B(t) u = F(t)` on `[0, T] × ℝ^d` (`s ≥ 1`), proved under
standard Lean axioms.

## Main declarations

* `PseudodifferentialHyperbolic.constCoeffWeightedEnergy`,
  `PseudodifferentialHyperbolic.constCoeffWeightedEnergy_def`,
  `PseudodifferentialHyperbolic.constCoeffWeightedEnergy_apply`
* `PseudodifferentialHyperbolic.le_constCoeffWeightedEnergy`,
  `PseudodifferentialHyperbolic.constCoeffWeightedEnergy_le`
* `PseudodifferentialHyperbolic.constCoeff_symmetric_hyperbolic_energy_gronwall`
* `PseudodifferentialHyperbolic.constCoeff_symmetric_hyperbolic_l2_gronwall`
* `PseudodifferentialHyperbolic.constCoeff_symmetric_hyperbolic_uniqueness`
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform Set TauCeti
open BesselPotentialSpace (inclusion besselLineDerivCLM toLpₗᵢ)
open EuclideanSpace (single)
open scoped ENNReal BesselPotentialSpace RealInnerProductSpace InnerProductSpace

namespace PseudodifferentialHyperbolic

/-! ### Private `L²` and PDE algebraic helpers -/

section Helpers

variable {d M : ℕ}

private lemma re_dotProduct_star_mulVec_eq (A : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) :
    (dotProduct (star v) (A.mulVec v)).re = (∑ α, ∑ β, star (v α) * A α β * v β).re := by
  congr 1; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]

private def energyBesselToL2CLM {r : ℝ} (hr : 0 ≤ r) :
    H^{r}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  (toLpₗᵢ (CoordinateSpace d) ℂ 0 2).toLinearIsometry.toContinuousLinearMap ∘L inclusion hr

private lemma energyBesselToL2CLM_apply {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(CoordinateSpace d, ℂ)) :
    energyBesselToL2CLM hr u = (inclusion hr u).toLp := by
  simp [energyBesselToL2CLM]

private lemma energyBesselToL2CLM_injective {r : ℝ} (hr : 0 ≤ r) :
    Function.Injective (energyBesselToL2CLM (d := d) hr) := fun _ _ h ↦
  BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hr
    (Lp.ext_iff.mp (by simpa [energyBesselToL2CLM_apply] using h))

private def energyBesselCoordDerivToL2CLM {s : ℝ} (hs : 1 ≤ s) (j : Fin d) :
    H^{s}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  energyBesselToL2CLM (sub_nonneg.mpr hs) ∘L besselLineDerivCLM s (single j (1 : ℝ))

private lemma energyBesselCoordDerivToL2CLM_apply {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    (u : H^{s}(CoordinateSpace d, ℂ)) : energyBesselCoordDerivToL2CLM hs j u =
      (inclusion (sub_nonneg.mpr hs) (besselLineDerivCLM s (single j (1 : ℝ)) u)).toLp := by
  simp [energyBesselCoordDerivToL2CLM, energyBesselToL2CLM_apply]

private lemma energy_inclusion_inclusion_eq {s₁ s₂ s₃ : ℝ} (h₁₂ : s₁ ≤ s₂) (h₂₃ : s₂ ≤ s₃)
    (u : H^{s₃}(CoordinateSpace d, ℂ)) :
    inclusion h₁₂ (inclusion h₂₃ u) = inclusion (h₁₂.trans h₂₃) u :=
  BesselPotentialSpace.ext (by simp)

private lemma energy_coeFn_sum_smul_lp {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ((∑ i ∈ s, c i • f i : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : _ → ℂ) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, c i * (f i : _ → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert ha]

private lemma energy_constCoeff_ae_pde_iff_lp {s : ℝ} (hs1 : 1 ≤ s)
    (A₀_c : Matrix (Fin M) (Fin M) ℂ) (A_c : Fin d → Matrix (Fin M) (Fin M) ℂ)
    (B_t : Matrix (Fin M) (Fin M) ℂ) {U_t F_t : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU_t : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)} (α : Fin M) :
    (∀ᵐ x : CoordinateSpace d ∂volume,
      (∑ β, A₀_c α β * ((inclusion (sub_nonneg.mpr hs1) (dtU_t β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A_c j α β * ((inclusion (sub_nonneg.mpr hs1)
          (besselLineDerivCLM s (single j (1 : ℝ)) (U_t β))).toLp : _ → ℂ) x) +
        (∑ β, B_t α β * ((inclusion (zero_le_one.trans hs1) (U_t β)).toLp : _ → ℂ) x) =
        ((inclusion (zero_le_one.trans hs1) (F_t α)).toLp : _ → ℂ) x) ↔
    (∑ β, A₀_c α β • energyBesselToL2CLM (sub_nonneg.mpr hs1) (dtU_t β)) +
      (∑ j, ∑ β, A_c j α β • energyBesselCoordDerivToL2CLM hs1 j (U_t β)) +
      (∑ β, B_t α β • energyBesselToL2CLM (zero_le_one.trans hs1) (U_t β)) =
      energyBesselToL2CLM (zero_le_one.trans hs1) (F_t α) := by
  let S₁ := ∑ β, A₀_c α β • energyBesselToL2CLM (sub_nonneg.mpr hs1) (dtU_t β)
  let S₂j := fun j ↦ ∑ β, A_c j α β • energyBesselCoordDerivToL2CLM hs1 j (U_t β)
  let S₂ := ∑ j, S₂j j
  let S₃ := ∑ β, B_t α β • energyBesselToL2CLM (zero_le_one.trans hs1) (U_t β)
  have hS₂ : ((S₂ : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : _ → ℂ) =ᵐ[volume]
      fun x ↦ ∑ j, (S₂j j : _ → ℂ) x := by
    simpa only [one_smul, one_mul] using energy_coeFn_sum_smul_lp Finset.univ (fun _ ↦ (1 : ℂ)) S₂j
  have hLHS : ((S₁ + S₂ + S₃ : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : _ → ℂ) =ᵐ[volume]
      fun x ↦ (∑ β, A₀_c α β * ((inclusion (sub_nonneg.mpr hs1) (dtU_t β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A_c j α β * ((inclusion (sub_nonneg.mpr hs1)
          (besselLineDerivCLM s (single j (1 : ℝ)) (U_t β))).toLp : _ → ℂ) x) +
        (∑ β, B_t α β * ((inclusion (zero_le_one.trans hs1) (U_t β)).toLp : _ → ℂ) x) := by
    filter_upwards [Lp.coeFn_add (S₁ + S₂) S₃, Lp.coeFn_add S₁ S₂,
      energy_coeFn_sum_smul_lp Finset.univ (fun β ↦ A₀_c α β) _, hS₂,
      eventually_all.mpr fun j ↦ energy_coeFn_sum_smul_lp Finset.univ (fun β ↦ A_c j α β) _,
      energy_coeFn_sum_smul_lp Finset.univ (fun β ↦ B_t α β) _] with x ha1 ha2 h1 h2 h2j h3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, h1, h2, h3]
    simp_rw [energyBesselToL2CLM_apply]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [h2j j]; simp_rw [energyBesselCoordDerivToL2CLM_apply]
  rw [Lp.ext_iff, energyBesselToL2CLM_apply]
  exact ⟨fun h ↦ hLHS.trans h, fun h ↦ hLHS.symm.trans h⟩

end Helpers

/-! ### Weighted `L²` energy functional and coercivity -/

/-- Weighted `L²(ℝ^d, ℂ)^M` energy functional `∑_{α, β} Re ⟪u_α, A_{0, α β} u_β⟫_{L²}`. -/
def constCoeffWeightedEnergy {d M : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (A₀ : Matrix (Fin M) (Fin M) ℂ)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) : ℝ :=
  ∑ α, ∑ β, (⟪(inclusion hs0 (U α)).toLp, A₀ α β • (inclusion hs0 (U β)).toLp⟫_ℂ).re

/-- Function-level unfolding of `PseudodifferentialHyperbolic.constCoeffWeightedEnergy`. -/
theorem constCoeffWeightedEnergy_def {d M : ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    (A₀ : Matrix (Fin M) (Fin M) ℂ) : constCoeffWeightedEnergy (d := d) hs0 A₀ = fun U ↦
      ∑ α, ∑ β, (⟪(inclusion hs0 (U α)).toLp, A₀ α β • (inclusion hs0 (U β)).toLp⟫_ℂ).re := by rfl

/-- Evaluation formula for `PseudodifferentialHyperbolic.constCoeffWeightedEnergy`. -/
@[simp, grind =]
theorem constCoeffWeightedEnergy_apply {d M : ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    (A₀ : Matrix (Fin M) (Fin M) ℂ) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    constCoeffWeightedEnergy hs0 A₀ U =
      ∑ α, ∑ β, (⟪(inclusion hs0 (U α)).toLp, A₀ α β • (inclusion hs0 (U β)).toLp⟫_ℂ).re := by rfl

/-- Lower `L²(ℝ^d, ℂ)^M` coercivity bound for
`PseudodifferentialHyperbolic.constCoeffWeightedEnergy`. -/
theorem le_constCoeffWeightedEnergy {d M : ℕ} {c₀ s : ℝ} (hs0 : 0 ≤ s)
    {A₀ : Matrix (Fin M) (Fin M) ℂ}
    (hLower : ∀ v : Fin M → ℂ, c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) (A₀.mulVec v)).re)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    c₀ * (∑ α, ‖(inclusion hs0 (U α)).toLp‖ ^ 2) ≤ constCoeffWeightedEnergy hs0 A₀ U := by
  let f : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    fun α ↦ (inclusion hs0 (U α)).toLp
  have hre : ∀ α β x, Complex.reCLM (A₀ α β * ⟪(f α : _ → ℂ) x, (f β : _ → ℂ) x⟫_ℂ) =
      (star ((f α : _ → ℂ) x) * A₀ α β * (f β : _ → ℂ) x).re := fun α β x ↦ by
    rw [Complex.reCLM_apply]; congr 1
    change A₀ α β * ((f β : _ → ℂ) x * (starRingEnd ℂ) ((f α : _ → ℂ) x)) = _
    rw [← Complex.star_def]; ring
  have hint : ∀ α β, Integrable
      (fun x ↦ (star ((f α : _ → ℂ) x) * A₀ α β * (f β : _ → ℂ) x).re) volume := fun α β ↦
    (Complex.reCLM.integrable_comp ((L2.integrable_inner (f α) (f β)).const_mul (A₀ α β))).congr
      (.of_forall (hre α β))
  have hsum : (∑ α, ‖f α‖ ^ 2) = ∫ x, ∑ α, ‖(f α : _ → ℂ) x‖ ^ 2 := by
    rw [integral_finsetSum _ fun α _ ↦ (Lp.memLp (f α)).norm.integrable_sq]
    exact Finset.sum_congr rfl fun α _ ↦ (Lp.integral_norm_sq_eq_norm_sq (f α)).symm
  have hE : constCoeffWeightedEnergy hs0 A₀ U = ∫ x : CoordinateSpace d,
      (dotProduct (star fun α ↦ (f α : _ → ℂ) x) (A₀.mulVec fun α ↦ (f α : _ → ℂ) x)).re := by
    simp_rw [re_dotProduct_star_mulVec_eq, Complex.re_sum]
    rw [constCoeffWeightedEnergy_apply,
      integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint α β]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_finsetSum _ fun β _ ↦ hint α β]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [inner_smul_right, L2.inner_def, ← integral_const_mul, ← Complex.reCLM_apply,
      (Complex.reCLM.integral_comp_comm ((L2.integrable_inner (f α) (f β)).const_mul _)).symm]
    exact integral_congr_ae (.of_forall (hre α β))
  rw [show (∑ α, ‖(inclusion hs0 (U α)).toLp‖ ^ 2) = ∑ α, ‖f α‖ ^ 2 from rfl, hsum, hE,
    ← integral_const_mul]
  exact integral_mono_ae
    ((integrable_finsetSum _ fun α _ ↦ (Lp.memLp (f α)).norm.integrable_sq).const_mul c₀)
    (by simp_rw [re_dotProduct_star_mulVec_eq, Complex.re_sum]
        exact integrable_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint α β)
    (.of_forall fun x ↦ hLower fun α ↦ (f α : _ → ℂ) x)

/-- Upper `L²(ℝ^d, ℂ)^M` quadratic bound for
`PseudodifferentialHyperbolic.constCoeffWeightedEnergy`. -/
theorem constCoeffWeightedEnergy_le {d M : ℕ} {C₀ s : ℝ} (hs0 : 0 ≤ s)
    {A₀ : Matrix (Fin M) (Fin M) ℂ}
    (hUpper : ∀ v : Fin M → ℂ, (dotProduct (star v) (A₀.mulVec v)).re ≤ C₀ * (∑ α, ‖v α‖ ^ 2))
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    constCoeffWeightedEnergy hs0 A₀ U ≤ C₀ * (∑ α, ‖(inclusion hs0 (U α)).toLp‖ ^ 2) := by
  have hnegE : constCoeffWeightedEnergy hs0 (-A₀) U = -constCoeffWeightedEnergy hs0 A₀ U := by
    simp [constCoeffWeightedEnergy_apply, neg_smul, Finset.sum_neg_distrib]
  linarith [le_constCoeffWeightedEnergy (c₀ := -C₀) hs0 (A₀ := -A₀) (fun v ↦ by
    have hv := hUpper v; simp only [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]; linarith) U]

/-! ### Flux skew-adjointness, energy differentiation, and inhomogeneous Grönwall stability -/

private lemma constCoeff_flux_skew_adjoint {d M : ℕ} {s : ℝ} (hs1 : 1 ≤ s)
    (A : Matrix (Fin M) (Fin M) ℂ) (hHerm : A.IsHermitian) (j : Fin d)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    (∑ α, ∑ β, (⟪energyBesselToL2CLM (zero_le_one.trans hs1) (U α),
      A α β • energyBesselCoordDerivToL2CLM hs1 j (U β)⟫_ℂ).re) = 0 := by
  let hs0 : 0 ≤ s := zero_le_one.trans hs1
  let fu := fun α : Fin M ↦ (𝓕 (energyBesselToL2CLM hs0 (U α)) : Lp ℂ 2 volume)
  let fdu := fun β : Fin M ↦ (𝓕 (energyBesselCoordDerivToL2CLM hs1 j (U β)) : Lp ℂ 2 volume)
  have hint : ∀ α β, Integrable
      (fun ξ ↦ (A α β * ⟪(fu α : _ → ℂ) ξ, (fdu β : _ → ℂ) ξ⟫_ℂ).re) volume := fun α β ↦
    Complex.reCLM.integrable_comp ((L2.integrable_inner (fu α) (fdu β)).const_mul (A α β))
  have hterm : ∀ α β, (⟪energyBesselToL2CLM hs0 (U α),
      A α β • energyBesselCoordDerivToL2CLM hs1 j (U β)⟫_ℂ).re =
      ∫ ξ, (A α β * ⟪(fu α : _ → ℂ) ξ, (fdu β : _ → ℂ) ξ⟫_ℂ).re := fun α β ↦ by
    rw [inner_smul_right, ← Lp.inner_fourier_eq, L2.inner_def]
    change (A α β * ∫ ξ, ⟪(fu α : _ → ℂ) ξ, (fdu β : _ → ℂ) ξ⟫_ℂ).re = _
    rw [← integral_const_mul, ← Complex.reCLM_apply,
      (Complex.reCLM.integral_comp_comm ((L2.integrable_inner (fu α) (fdu β)).const_mul _)).symm]
    rfl
  simp_rw [hterm]
  rw [← Finset.sum_congr rfl fun α _ ↦ (integral_finsetSum _ fun β _ ↦ hint α β),
    ← integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint α β]
  refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [eventually_all.mpr fun β ↦
      BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq hs1
        (single j (1 : ℝ)) (U β)] with ξ hξ
  let S : ℂ := ∑ α, ∑ β, star ((fu α : _ → ℂ) ξ) *
    (A α β * (((2 * π * ⟪ξ, single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I * (fu β : _ → ℂ) ξ))
  have hS_eq : (∑ α, ∑ β, (A α β * ⟪(fu α : _ → ℂ) ξ, (fdu β : _ → ℂ) ξ⟫_ℂ).re) = S.re := by
    dsimp only [S]; simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    have hξ' : (fdu β : _ → ℂ) ξ =
        2 * π * Complex.I * (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ) * (fu β : _ → ℂ) ξ := by
      simpa only [fdu, fu, energyBesselCoordDerivToL2CLM_apply, energyBesselToL2CLM_apply,
        smul_eq_mul] using hξ β
    rw [hξ']
    change A α β * ((2 * π * Complex.I * (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ) * (fu β : _ → ℂ) ξ) *
      (starRingEnd ℂ) ((fu α : _ → ℂ) ξ)) = _
    rw [← Complex.star_def]; push_cast; ring
  have hconj : star S = -S := by
    dsimp only [S]; simp only [star_sum, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hA : star (A β α) = A α β := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun m ↦ m α β) hHerm
    simp only [star_mul', hA, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      Complex.conj_I]; ring
  have hre : (star S).re = S.re := Complex.conj_re S
  have hneg : (star S).re = -S.re := by rw [hconj, Complex.neg_re]
  linarith

private lemma constCoeff_instantaneous_energy_bound {d M : ℕ} {c₀ s : ℝ} (hs1 : 1 ≤ s)
    (hc₀_pos : 0 < c₀) {A₀_c : Matrix (Fin M) (Fin M) ℂ} {A_c : Fin d → Matrix (Fin M) (Fin M) ℂ}
    {B_t : Matrix (Fin M) (Fin M) ℂ} (hHermA : ∀ j, (A_c j).IsHermitian)
    (hLower : ∀ v : Fin M → ℂ, c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) (A₀_c.mulVec v)).re)
    {M_B : ℝ} (hM_B : 0 ≤ M_B) (hB_bound : ∀ α β, ‖B_t α β‖ ≤ M_B)
    {U_t F_t : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU_t : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
    (hpde : ∀ α, (∑ β, A₀_c α β • energyBesselToL2CLM (sub_nonneg.mpr hs1) (dtU_t β)) +
        (∑ j, ∑ β, A_c j α β • energyBesselCoordDerivToL2CLM hs1 j (U_t β)) +
        (∑ β, B_t α β • energyBesselToL2CLM (zero_le_one.trans hs1) (U_t β)) =
        energyBesselToL2CLM (zero_le_one.trans hs1) (F_t α)) :
    2 * (∑ α, ∑ β, (⟪energyBesselToL2CLM (zero_le_one.trans hs1) (U_t α),
        A₀_c α β • energyBesselToL2CLM (sub_nonneg.mpr hs1) (dtU_t β)⟫_ℂ).re) ≤
      (1 + 2 * (M : ℝ) * M_B / c₀) * constCoeffWeightedEnergy (zero_le_one.trans hs1) A₀_c U_t +
        c₀⁻¹ * (∑ α, ‖(inclusion (zero_le_one.trans hs1) (F_t α)).toLp‖ ^ 2) := by
  let hs0 : 0 ≤ s := zero_le_one.trans hs1
  let hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs1
  have hflux : ∑ j, ∑ α, ∑ β, (⟪energyBesselToL2CLM hs0 (U_t α),
      A_c j α β • energyBesselCoordDerivToL2CLM hs1 j (U_t β)⟫_ℂ).re = 0 :=
    Finset.sum_eq_zero fun j _ ↦ constCoeff_flux_skew_adjoint hs1 (A_c j) (hHermA j) j U_t
  have hsum_dt : (∑ α, ∑ β, (⟪energyBesselToL2CLM hs0 (U_t α),
        A₀_c α β • energyBesselToL2CLM hs_sub (dtU_t β)⟫_ℂ).re) =
      (∑ α, (⟪energyBesselToL2CLM hs0 (U_t α), energyBesselToL2CLM hs0 (F_t α)⟫_ℂ).re) -
        (∑ α, ∑ β, (⟪energyBesselToL2CLM hs0 (U_t α),
          B_t α β • energyBesselToL2CLM hs0 (U_t β)⟫_ℂ).re) := by
    have hsplit : ∀ α, (∑ β, (⟪energyBesselToL2CLM hs0 (U_t α),
          A₀_c α β • energyBesselToL2CLM hs_sub (dtU_t β)⟫_ℂ).re) =
        (⟪energyBesselToL2CLM hs0 (U_t α), energyBesselToL2CLM hs0 (F_t α)⟫_ℂ).re -
        (∑ j, ∑ β, (⟪energyBesselToL2CLM hs0 (U_t α),
            A_c j α β • energyBesselCoordDerivToL2CLM hs1 j (U_t β)⟫_ℂ).re) -
        (∑ β, (⟪energyBesselToL2CLM hs0 (U_t α),
            B_t α β • energyBesselToL2CLM hs0 (U_t β)⟫_ℂ).re) := fun α ↦ by
      have hdt : (∑ β, A₀_c α β • energyBesselToL2CLM hs_sub (dtU_t β)) =
          energyBesselToL2CLM hs0 (F_t α) -
            (∑ j, ∑ β, A_c j α β • energyBesselCoordDerivToL2CLM hs1 j (U_t β)) -
            (∑ β, B_t α β • energyBesselToL2CLM hs0 (U_t β)) := by
        rw [sub_right_comm]
        exact eq_sub_of_add_eq (eq_sub_of_add_eq (hpde α))
      rw [← Complex.re_sum, ← inner_sum, hdt, inner_sub_right, inner_sub_right, Complex.sub_re,
        Complex.sub_re]
      congr 1
      · congr 1
        rw [inner_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_sum, Complex.re_sum]
      · rw [inner_sum, Complex.re_sum]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm, hflux, sub_zero]
  have hB_est : -(∑ α, ∑ β, (⟪energyBesselToL2CLM hs0 (U_t α),
        B_t α β • energyBesselToL2CLM hs0 (U_t β)⟫_ℂ).re) ≤
      (M : ℝ) * M_B * (∑ α, ‖energyBesselToL2CLM hs0 (U_t α)‖ ^ 2) := by
    refine (?_ : _ ≤ ∑ α, ∑ β, M_B * ((‖energyBesselToL2CLM hs0 (U_t α)‖ ^ 2 +
        ‖energyBesselToL2CLM hs0 (U_t β)‖ ^ 2) / 2)).trans (le_of_eq <| by
      simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun β _ ↦ ?_
    have hcs : -(⟪energyBesselToL2CLM hs0 (U_t α),
          B_t α β • energyBesselToL2CLM hs0 (U_t β)⟫_ℂ).re ≤
        ‖B_t α β‖ * (‖energyBesselToL2CLM hs0 (U_t α)‖ * ‖energyBesselToL2CLM hs0 (U_t β)‖) :=
      ((by rw [← Complex.neg_re]; exact (Complex.re_le_norm _).trans (by rw [norm_neg])) :
        _ ≤ ‖⟪energyBesselToL2CLM hs0 (U_t α), B_t α β • energyBesselToL2CLM hs0 (U_t β)⟫_ℂ‖).trans
        ((norm_inner_le_norm _ _).trans (by rw [norm_smul, mul_left_comm]))
    exact hcs.trans (mul_le_mul (hB_bound α β)
      (by nlinarith [sq_nonneg (‖energyBesselToL2CLM hs0 (U_t α)‖ -
        ‖energyBesselToL2CLM hs0 (U_t β)‖)]) (by positivity) hM_B)
  have hF_est : 2 * (∑ α, (⟪energyBesselToL2CLM hs0 (U_t α),
        energyBesselToL2CLM hs0 (F_t α)⟫_ℂ).re) ≤
      c₀ * (∑ α, ‖energyBesselToL2CLM hs0 (U_t α)‖ ^ 2) +
        c₀⁻¹ * (∑ α, ‖energyBesselToL2CLM hs0 (F_t α)‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have hcs : (⟪energyBesselToL2CLM hs0 (U_t α), energyBesselToL2CLM hs0 (F_t α)⟫_ℂ).re ≤
        ‖energyBesselToL2CLM hs0 (U_t α)‖ * ‖energyBesselToL2CLM hs0 (F_t α)‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hyoung : 2 * (‖energyBesselToL2CLM hs0 (U_t α)‖ * ‖energyBesselToL2CLM hs0 (F_t α)‖) ≤
        c₀ * ‖energyBesselToL2CLM hs0 (U_t α)‖ ^ 2 +
          c₀⁻¹ * ‖energyBesselToL2CLM hs0 (F_t α)‖ ^ 2 := by
      have hsq := sq_nonneg (c₀ * ‖energyBesselToL2CLM hs0 (U_t α)‖ -
        ‖energyBesselToL2CLM hs0 (F_t α)‖)
      have hdiv := div_le_div_of_nonneg_right (by linarith :
        2 * c₀ * (‖energyBesselToL2CLM hs0 (U_t α)‖ * ‖energyBesselToL2CLM hs0 (F_t α)‖) ≤
          c₀ ^ 2 * ‖energyBesselToL2CLM hs0 (U_t α)‖ ^ 2 + ‖energyBesselToL2CLM hs0 (F_t α)‖ ^ 2)
        hc₀_pos.le
      have hne : c₀ ≠ 0 := hc₀_pos.ne'
      calc 2 * (‖energyBesselToL2CLM hs0 (U_t α)‖ * ‖energyBesselToL2CLM hs0 (F_t α)‖)
          = 2 * c₀ * (‖energyBesselToL2CLM hs0 (U_t α)‖ * ‖energyBesselToL2CLM hs0 (F_t α)‖) /
              c₀ := by field_simp [hne]
        _ ≤ (c₀ ^ 2 * ‖energyBesselToL2CLM hs0 (U_t α)‖ ^ 2 +
              ‖energyBesselToL2CLM hs0 (F_t α)‖ ^ 2) / c₀ := hdiv
        _ = c₀ * ‖energyBesselToL2CLM hs0 (U_t α)‖ ^ 2 +
              c₀⁻¹ * ‖energyBesselToL2CLM hs0 (F_t α)‖ ^ 2 := by field_simp [hne]
    linarith
  have hcoerc : c₀ * (∑ α, ‖energyBesselToL2CLM hs0 (U_t α)‖ ^ 2) ≤
      constCoeffWeightedEnergy hs0 A₀_c U_t := by
    simpa only [energyBesselToL2CLM_apply] using le_constCoeffWeightedEnergy hs0 hLower U_t
  have hnorm_le_E : (∑ α, ‖energyBesselToL2CLM hs0 (U_t α)‖ ^ 2) ≤
      constCoeffWeightedEnergy hs0 A₀_c U_t / c₀ :=
    (le_div_iff₀' hc₀_pos).mpr hcoerc
  have hF_eq : (∑ α, ‖energyBesselToL2CLM hs0 (F_t α)‖ ^ 2) =
      ∑ α, ‖(inclusion hs0 (F_t α)).toLp‖ ^ 2 := by
    simp_rw [energyBesselToL2CLM_apply]
  rw [hsum_dt, ← hF_eq]
  have hB2 := mul_le_mul_of_nonneg_left hnorm_le_E (by positivity : 0 ≤ (M : ℝ) * M_B)
  have hgoal : 2 * (∑ α, (⟪energyBesselToL2CLM hs0 (U_t α),
          energyBesselToL2CLM hs0 (F_t α)⟫_ℂ).re) +
        2 * (-(∑ α, ∑ β, (⟪energyBesselToL2CLM hs0 (U_t α),
          B_t α β • energyBesselToL2CLM hs0 (U_t β)⟫_ℂ).re)) ≤
      constCoeffWeightedEnergy hs0 A₀_c U_t +
        c₀⁻¹ * (∑ α, ‖energyBesselToL2CLM hs0 (F_t α)‖ ^ 2) +
        2 * ((M : ℝ) * M_B * (constCoeffWeightedEnergy hs0 A₀_c U_t / c₀)) := by
    linarith
  linarith [show (1 + 2 * (M : ℝ) * M_B / c₀) * constCoeffWeightedEnergy hs0 A₀_c U_t =
      constCoeffWeightedEnergy hs0 A₀_c U_t +
        2 * ((M : ℝ) * M_B * (constCoeffWeightedEnergy hs0 A₀_c U_t / c₀)) by ring]

private lemma deriv_constCoeffWeightedEnergy {d M : ℕ} {T s : ℝ} (hs1 : 1 ≤ s)
    (A₀ : Matrix (Fin M) (Fin M) ℂ) (hHerm : A₀.IsHermitian)
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
    (hd : ∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
      (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α)) (dtU t α) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ constCoeffWeightedEnergy (zero_le_one.trans hs1) A₀ (U τ))
      (2 * ∑ α, ∑ β, (⟪energyBesselToL2CLM (zero_le_one.trans hs1) (U t α),
        A₀ α β • energyBesselToL2CLM (sub_nonneg.mpr hs1) (dtU t β)⟫_ℂ).re) (Icc 0 T) t := by
  let hs0 : 0 ≤ s := zero_le_one.trans hs1
  let hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs1
  have hE_eq : (fun τ ↦ constCoeffWeightedEnergy hs0 A₀ (U τ)) = fun τ ↦ ∑ α, ∑ β,
      (⟪energyBesselToL2CLM hs0 (U τ α), A₀ α β • energyBesselToL2CLM hs0 (U τ β)⟫_ℂ).re := by
    funext τ; simp only [constCoeffWeightedEnergy_apply, energyBesselToL2CLM_apply]
  have hd_L2 : ∀ α, HasDerivWithinAt (fun τ ↦ energyBesselToL2CLM hs0 (U τ α))
      (energyBesselToL2CLM hs_sub (dtU t α)) (Icc 0 T) t := fun α ↦ by
    rw [show (fun τ ↦ energyBesselToL2CLM hs0 (U τ α)) = fun τ ↦ energyBesselToL2CLM hs_sub
        (inclusion (sub_le_self s zero_le_one) (U τ α)) from funext fun τ ↦ by
        rw [energyBesselToL2CLM_apply, energyBesselToL2CLM_apply, energy_inclusion_inclusion_eq]]
    exact ((energyBesselToL2CLM hs_sub).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hd t ht α)
  rw [hE_eq]
  refine (HasDerivWithinAt.fun_sum fun α _ ↦ HasDerivWithinAt.fun_sum fun β _ ↦ by
    simpa only [Function.comp_def, Complex.reCLM_apply, map_add, Pi.smul_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
        ((hd_L2 α).inner ℂ ((hd_L2 β).const_smul (A₀ α β)))).congr_deriv ?_
  rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib, two_mul,
    add_comm]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hA : (starRingEnd ℂ) (A₀ β α) = A₀ α β := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun m ↦ m α β) hHerm
  have hconj := Complex.conj_re
    (A₀ β α * ⟪energyBesselToL2CLM hs_sub (dtU t β), energyBesselToL2CLM hs0 (U t α)⟫_ℂ)
  rw [map_mul, hA, inner_conj_symm] at hconj
  rw [inner_smul_right, inner_smul_right, hconj.symm]

/-- Elementary integrating-factor Grönwall inequality on `[0, T]` for `E'(t) ≤ κ E(t) + g(t)`
with `g` continuous on `[0, T]`. -/
private lemma inhomogeneous_gronwall_of_hasDerivWithinAt {T κ : ℝ} (hT : 0 < T)
    {E E' g : ℝ → ℝ} (hE_cont : ContinuousOn E (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hE_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t)
    (hineq : ∀ t ∈ Icc 0 T, E' t ≤ κ * E t + g t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t ≤ exp (κ * t) * E 0 + ∫ τ in (0 : ℝ)..t, exp (κ * (t - τ)) * g τ := by
  let h : ℝ → ℝ := fun τ ↦ exp (-κ * τ) * g τ
  have hh_cont : ContinuousOn h (Icc 0 T) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hg_cont
  let Φ : ℝ → ℝ := fun τ ↦ exp (-κ * τ) * E τ - ∫ s in (0 : ℝ)..τ, h s
  have hprim_cont : ContinuousOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, h s) (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
      (μ := volume) (f := h) (by rw [uIcc_of_le hT.le]; exact hh_cont.integrableOn_Icc)
    simpa only [uIcc_of_le hT.le] using h1
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE_cont).sub
      hprim_cont
  have hΦ_deriv : ∀ τ ∈ interior (Icc 0 T), HasDerivAt Φ
      (exp (-κ * τ) * (E' τ - κ * E τ - g τ)) τ := fun τ hτ ↦ by
    rw [interior_Icc] at hτ
    have hτ_icc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
    have hE_at : HasDerivAt E (E' τ) τ :=
      (hE_deriv τ hτ_icc).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have hexp_at : HasDerivAt (fun σ ↦ exp (-κ * σ)) (-κ * exp (-κ * τ)) τ :=
      (((hasDerivAt_id τ).const_mul (-κ)).exp).congr_deriv (by dsimp only [id]; ring)
    have hprod_at : HasDerivAt (fun σ ↦ exp (-κ * σ) * E σ)
        (exp (-κ * τ) * (E' τ - κ * E τ)) τ :=
      (hexp_at.mul hE_at).congr_deriv (by ring)
    have hint_at : HasDerivAt (fun σ ↦ ∫ s in (0 : ℝ)..σ, h s) (h τ) τ :=
      intervalIntegral.integral_hasDerivAt_right
        ((hh_cont.mono (Icc_subset_Icc_right hτ.2.le)).intervalIntegrable_of_Icc hτ.1.le)
        ((hh_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
        (hh_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
    exact (hprod_at.sub hint_at).congr_deriv (by dsimp only [h]; ring)
  have hΦ_anti : AntitoneOn Φ (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hΦ_cont
    (fun τ hτ ↦ (hΦ_deriv τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by
      rw [(hΦ_deriv τ hτ).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (by linarith [hineq τ (interior_subset hτ)]))
  have hle : Φ t ≤ Φ 0 := hΦ_anti ⟨le_rfl, hT.le⟩ ht ht.1
  have hΦ0 : Φ 0 = E 0 := by simp [Φ]
  have hbase : exp (-κ * t) * E t ≤ E 0 + ∫ τ in (0 : ℝ)..t, h τ := by
    rw [hΦ0] at hle; dsimp only [Φ] at hle; linarith
  have hmul := mul_le_mul_of_nonneg_left hbase (exp_pos (κ * t)).le
  rw [← mul_assoc, ← exp_add, show κ * t + -κ * t = 0 by ring, exp_zero, one_mul, mul_add,
    ← intervalIntegral.integral_const_mul] at hmul
  refine hmul.trans (le_of_eq ?_)
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  dsimp only [h]
  rw [← mul_assoc, ← exp_add]
  congr 2; ring

section ConstCoeffTheorems

variable {d M : ℕ} {T c₀ C₀ s : ℝ} {A₀_c : Matrix (Fin M) (Fin M) ℂ}
  {A_c : Fin d → Matrix (Fin M) (Fin M) ℂ} {B_c : ℝ → Matrix (Fin M) (Fin M) ℂ} {M_B : ℝ}

/-- **Weighted `L²` Energy Duhamel–Grönwall Inequality** (under standard Lean axioms) for
spatially homogeneous symmetric hyperbolic systems `A₀ ∂_t u + ∑_j A_j ∂_j u + B(t) u = F(t)` on
`[0, T] × ℝ^d` with continuous forcing `F ∈ C([0, T]; H^s)` and bounded time-dependent `B(t)`
(`‖B(t)_{αβ}‖ ≤ M_B`). -/
theorem constCoeff_symmetric_hyperbolic_energy_gronwall (hs1 : 1 ≤ s)
    (hSys : IsUniformLinearSymmetricHyperbolic T c₀ C₀
      (fun _ _ ↦ A₀_c) (fun j _ _ ↦ A_c j) (fun t _ ↦ B_c t))
    (hM_B : 0 ≤ M_B) (hB_bound : ∀ t ∈ Icc 0 T, ∀ α β, ‖B_c t α β‖ ≤ M_B)
    {U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)} {F U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hF_cont : ContinuousOn F (Icc 0 T))
    (hSol : IsLinearSymmetricHyperbolicSolution T s
      (fun _ _ ↦ A₀_c) (fun j _ _ ↦ A_c j) (fun t _ ↦ B_c t) U₀ F U)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    constCoeffWeightedEnergy (zero_le_one.trans hs1) A₀_c (U t) ≤
      exp ((1 + 2 * (M : ℝ) * M_B / c₀) * t) *
          constCoeffWeightedEnergy (zero_le_one.trans hs1) A₀_c U₀ +
        ∫ τ in (0 : ℝ)..t, exp ((1 + 2 * (M : ℝ) * M_B / c₀) * (t - τ)) *
          (c₀⁻¹ * ∑ α, ‖(inclusion (zero_le_one.trans hs1) (F τ α)).toLp‖ ^ 2) := by
  let hs0 : 0 ≤ s := zero_le_one.trans hs1
  obtain ⟨hT, hc₀_pos, _, hHerm0, hHermA, hCoerc, _, _⟩ :=
    isUniformLinearSymmetricHyperbolic_iff.mp hSys
  obtain ⟨_, dtU, hU_cont, _, hDeriv, hInit, hPDE⟩ :=
    isLinearSymmetricHyperbolicSolution_iff.mp hSol
  have hE_cont : ContinuousOn (fun τ ↦ constCoeffWeightedEnergy hs0 A₀_c (U τ)) (Icc 0 T) := by
    rw [show (fun τ ↦ constCoeffWeightedEnergy hs0 A₀_c (U τ)) = fun τ ↦ ∑ α, ∑ β,
        (⟪energyBesselToL2CLM hs0 (U τ α), A₀_c α β • energyBesselToL2CLM hs0 (U τ β)⟫_ℂ).re from
        funext fun _ ↦ by simp only [constCoeffWeightedEnergy_apply, energyBesselToL2CLM_apply]]
    have hL₀ : ∀ α, ContinuousOn (fun τ ↦ energyBesselToL2CLM hs0 (U τ α)) (Icc 0 T) := fun α ↦
      (energyBesselToL2CLM hs0).continuous.comp_continuousOn
        ((continuous_apply α).comp_continuousOn hU_cont)
    exact continuousOn_finsetSum Finset.univ fun α _ ↦ continuousOn_finsetSum Finset.univ fun β _ ↦
      Complex.continuous_re.comp_continuousOn
        ((hL₀ α).inner (𝕜 := ℂ) ((continuous_const_smul (A₀_c α β)).comp_continuousOn (hL₀ β)))
  have hg_cont : ContinuousOn (fun τ ↦
      c₀⁻¹ * ∑ α, ‖(inclusion hs0 (F τ α)).toLp‖ ^ 2) (Icc 0 T) := by
    have hL : ∀ α, ContinuousOn (fun τ ↦ ‖(inclusion hs0 (F τ α)).toLp‖ ^ 2) (Icc 0 T) := fun α ↦
      (((energyBesselToL2CLM hs0).continuous.comp_continuousOn
        ((continuous_apply α).comp_continuousOn hF_cont)).norm.pow 2).congr fun τ _ ↦ by
          simp only [Pi.pow_apply, Function.comp_apply, energyBesselToL2CLM_apply]
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun α _ ↦ hL α)
  have hgron := inhomogeneous_gronwall_of_hasDerivWithinAt (κ := 1 + 2 * (M : ℝ) * M_B / c₀) hT
    hE_cont hg_cont
    (fun τ hτ ↦ deriv_constCoeffWeightedEnergy hs1 A₀_c (hHerm0 τ hτ 0) hDeriv hτ)
    (fun τ hτ ↦ constCoeff_instantaneous_energy_bound hs1 hc₀_pos (fun j ↦ hHermA j τ hτ 0)
      (fun v ↦ (hCoerc τ hτ 0 v).1) hM_B (hB_bound τ hτ) fun α ↦
        (energy_constCoeff_ae_pde_iff_lp hs1 A₀_c A_c (B_c τ) α).mp (hPDE τ hτ α)) ht
  rwa [hInit] at hgron

/-- **`L²(ℝ^d, ℂ)^M` Norm Duhamel–Grönwall Stability Bound** (under standard Lean axioms) for
spatially homogeneous symmetric hyperbolic systems `A₀ ∂_t u + ∑_j A_j ∂_j u + B(t) u = F(t)` on
`[0, T] × ℝ^d` with continuous forcing `F ∈ C([0, T]; H^s)`. -/
theorem constCoeff_symmetric_hyperbolic_l2_gronwall (hs1 : 1 ≤ s)
    (hSys : IsUniformLinearSymmetricHyperbolic T c₀ C₀
      (fun _ _ ↦ A₀_c) (fun j _ _ ↦ A_c j) (fun t _ ↦ B_c t))
    (hM_B : 0 ≤ M_B) (hB_bound : ∀ t ∈ Icc 0 T, ∀ α β, ‖B_c t α β‖ ≤ M_B)
    {U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)} {F U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hF_cont : ContinuousOn F (Icc 0 T))
    (hSol : IsLinearSymmetricHyperbolicSolution T s
      (fun _ _ ↦ A₀_c) (fun j _ _ ↦ A_c j) (fun t _ ↦ B_c t) U₀ F U)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑ α, ‖(inclusion (zero_le_one.trans hs1) (U t α)).toLp‖ ^ 2) ≤
      (C₀ / c₀) * exp ((1 + 2 * (M : ℝ) * M_B / c₀) * t) *
          (∑ α, ‖(inclusion (zero_le_one.trans hs1) (U₀ α)).toLp‖ ^ 2) +
        c₀⁻¹ * ∫ τ in (0 : ℝ)..t, exp ((1 + 2 * (M : ℝ) * M_B / c₀) * (t - τ)) *
          (c₀⁻¹ * ∑ α, ‖(inclusion (zero_le_one.trans hs1) (F τ α)).toLp‖ ^ 2) := by
  let hs0 : 0 ≤ s := zero_le_one.trans hs1
  obtain ⟨hT, hc₀_pos, _, _, _, hCoerc, _, _⟩ :=
    isUniformLinearSymmetricHyperbolic_iff.mp hSys
  have h1 := (le_constCoeffWeightedEnergy hs0 (fun v ↦ (hCoerc t ht 0 v).1) (U t)).trans
    ((constCoeff_symmetric_hyperbolic_energy_gronwall hs1 hSys hM_B hB_bound hF_cont hSol ht).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (constCoeffWeightedEnergy_le hs0 (fun v ↦ (hCoerc 0 ⟨le_rfl, hT.le⟩ 0 v).2) U₀)
        (exp_pos _).le) le_rfl))
  rw [← le_div_iff₀' hc₀_pos] at h1
  exact h1.trans (le_of_eq (by ring))

/-- **Cauchy Uniqueness** (under standard Lean axioms) for spatially homogeneous symmetric
hyperbolic systems on `[0, T] × ℝ^d` with arbitrary forcing `F`. -/
theorem constCoeff_symmetric_hyperbolic_uniqueness (hs1 : 1 ≤ s)
    (hSys : IsUniformLinearSymmetricHyperbolic T c₀ C₀
      (fun _ _ ↦ A₀_c) (fun j _ _ ↦ A_c j) (fun t _ ↦ B_c t))
    (hM_B : 0 ≤ M_B) (hB_bound : ∀ t ∈ Icc 0 T, ∀ α β, ‖B_c t α β‖ ≤ M_B)
    {U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)} {F U₁ U₂ : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hSol₁ : IsLinearSymmetricHyperbolicSolution T s
      (fun _ _ ↦ A₀_c) (fun j _ _ ↦ A_c j) (fun t _ ↦ B_c t) U₀ F U₁)
    (hSol₂ : IsLinearSymmetricHyperbolicSolution T s
      (fun _ _ ↦ A₀_c) (fun j _ _ ↦ A_c j) (fun t _ ↦ B_c t) U₀ F U₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) : U₁ t = U₂ t := by
  let W : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun τ α ↦ U₁ τ α - U₂ τ α
  obtain ⟨_, dtU₁, hU₁_c, hdtU₁_c, hD₁, hI₁, hP₁⟩ :=
    isLinearSymmetricHyperbolicSolution_iff.mp hSol₁
  obtain ⟨_, dtU₂, hU₂_c, hdtU₂_c, hD₂, hI₂, hP₂⟩ :=
    isLinearSymmetricHyperbolicSolution_iff.mp hSol₂
  have hSolW : IsLinearSymmetricHyperbolicSolution T s
      (fun _ _ ↦ A₀_c) (fun j _ _ ↦ A_c j) (fun t _ ↦ B_c t) 0 0 W := by
    rw [isLinearSymmetricHyperbolicSolution_iff]
    refine ⟨hs1, fun τ α ↦ dtU₁ τ α - dtU₂ τ α,
      continuousOn_pi.mpr fun α ↦ ((continuous_apply α).comp_continuousOn hU₁_c).sub
        ((continuous_apply α).comp_continuousOn hU₂_c),
      continuousOn_pi.mpr fun α ↦ ((continuous_apply α).comp_continuousOn hdtU₁_c).sub
        ((continuous_apply α).comp_continuousOn hdtU₂_c),
      fun τ hτ α ↦ by
        have hd := (hD₁ τ hτ α).sub (hD₂ τ hτ α)
        rwa [show ((fun σ ↦ inclusion (sub_le_self s zero_le_one) (U₁ σ α)) -
            fun σ ↦ inclusion (sub_le_self s zero_le_one) (U₂ σ α)) =
            fun σ ↦ inclusion (sub_le_self s zero_le_one) (W σ α) from
            funext fun σ ↦ by simp [W, map_sub]] at hd,
      by ext α; simp [W, hI₁, hI₂],
      fun τ hτ α ↦ (energy_constCoeff_ae_pde_iff_lp hs1 A₀_c A_c (B_c τ) α).mpr
        (by have h0 := sub_eq_zero.mpr
              (((energy_constCoeff_ae_pde_iff_lp hs1 A₀_c A_c (B_c τ) α).mp (hP₁ τ hτ α)).trans
                ((energy_constCoeff_ae_pde_iff_lp hs1 A₀_c A_c (B_c τ) α).mp (hP₂ τ hτ α)).symm)
            rw [Pi.zero_apply, Pi.zero_apply, map_zero, ← h0]
            simp only [W, map_sub, smul_sub, Finset.sum_sub_distrib]; abel)⟩
  let hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hgron := constCoeff_symmetric_hyperbolic_l2_gronwall hs1 hSys hM_B hB_bound
    continuousOn_const hSolW ht
  simp only [Pi.zero_apply, map_zero, BesselPotentialSpace.toLp_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero,
    intervalIntegral.integral_zero, add_zero] at hgron
  funext α
  exact sub_eq_zero.mp (energyBesselToL2CLM_injective hs0 (by
    rw [energyBesselToL2CLM_apply, map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (f := fun β ↦ ‖(inclusion hs0 (W t β)).toLp‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans hgron) (sq_nonneg _)))))

end ConstCoeffTheorems

end PseudodifferentialHyperbolic

end

end
