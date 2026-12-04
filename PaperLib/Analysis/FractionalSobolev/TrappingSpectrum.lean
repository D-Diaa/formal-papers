module

public import PaperLib.Analysis.FractionalSobolev.TrappingCompactness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.FractionalSobolev.Gagliardo
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh

/-!
# Spectral Gap and Fredholm Splitting for Trapping Fractional Schrödinger Operators

For a finite-dimensional real inner product space `E` (`N = Module.finrank ℝ E`), `0 < s < 1` with
`2 * s < N`, and a coercive locally bounded trapping potential `V : E → ℝ` (`IsTrappingPotential`),
this module develops the principal spectral theory and Fredholm alternative for the fractional
Schrödinger operator `(-Δ)^s + V` on `InhomogWeightedFracSobolev`:

1. **Principal eigenvalue `μ₁` and nonnegative normalized eigenfunction `φ₁`**:
   positive Rayleigh minimum `principalEigval`, nonnegative `L²`-normalized `principalEigfun`,
   weak eigenfunction equation `schrodingerForm_principalEigfun`, and Gagliardo sign-rigidity and
   simplicity `principalEigenspace_iff`.
2. **Spectral gap `μ₂ > μ₁` and Fredholm splitting**:
   orthogonal complement `principalOrthogonal = (ℝ ∙ φ₁)ᗮ`, second Rayleigh eigenvalue
   `secondEigval`, strict spectral gap `principalEigval_lt_secondEigval`, coercivity on
   `principalOrthogonal` (`exists_coercive_on_principalOrthogonal`), closed codimension-`1` range
   `{ℓ | ℓ φ₁ = 0}`, and the augmented continuous linear isomorphism
   `augmentedFredholmEquiv : principalOrthogonal × ℝ ≃L[ℝ] StrongDual ℝ ℋ`.

## Main declarations

* `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.principalEigval`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.principalEigfun`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.principalEigval_pos`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.principalEigval_mul_norm_toL2_sq_le`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.schrodingerForm_principalEigfun`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.sign_ae_of_principalEigenfunction`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.principalEigenspace_iff`.
* `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.principalOrthogonal`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.mem_principalOrthogonal_iff`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.secondEigval`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.secondEigval_mul_norm_toL2_sq_le`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.principalEigval_lt_secondEigval`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.exists_coercive_on_principalOrthogonal`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.ker_shiftedSchrodingerOp_principalEigval`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.l2DualEmbed_principalEigfun_not_mem_image`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.range_shiftedSchrodingerOp_eq_map`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.coe_range_shiftedSchrodingerOp`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.isClosed_range_shiftedSchrodingerOp`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.finrank_quotient_range_shiftedSchrodingerOp`,
  `TauCeti.RealFracSobolev.InhomogWeightedFracSobolev.augmentedFredholmEquiv`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace InhomogWeightedFracSobolev

open PaperLib.RealFracSobolev.InhomogWeightedFracSobolev

section SpectralAndFredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

private theorem isCoercive_rieszBilin {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    IsCoercive (rieszBilin W) :=
  ⟨1, zero_lt_one, fun u ↦ by rw [rieszBilin_apply, real_inner_self_eq_norm_sq]; nlinarith⟩

private theorem integrable_lp_mul (f g : Lp ℝ 2 (volume : Measure E)) :
    Integrable (fun x : E ↦ f x * g x) volume :=
  (L2.integrable_inner (𝕜 := ℝ) f g).congr
    (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])

private theorem eq_of_rayleigh_min {hs : 0 < s} {hN : 2 * s < Module.finrank ℝ E}
    {V : E → ℝ} {hV_meas : AEStronglyMeasurable V volume} {hV_nn : ∀ x, 0 ≤ V x} {μ : ℝ}
    (hmin : ∀ v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn,
      μ * ‖toL2CLM hs hN hV_meas hV_nn v‖ ^ 2 ≤ schrodingerEnergy v)
    {w : InhomogWeightedFracSobolev hs hN hV_meas hV_nn}
    (hw : schrodingerEnergy w = μ * ‖toL2CLM hs hN hV_meas hV_nn w‖ ^ 2)
    (v : InhomogWeightedFracSobolev hs hN hV_meas hV_nn) :
    schrodingerForm w v =
      μ * ⟪toL2CLM hs hN hV_meas hV_nn w, toL2CLM hs hN hV_meas hV_nn v⟫_ℝ := by
  let Q := shiftedSchrodingerOp hs hN hV_meas hV_nn μ
  have hQ_nn : ∀ z, 0 ≤ Q z z := fun z ↦ by
    rw [shiftedSchrodingerOp_apply, schrodingerForm_self, real_inner_self_eq_norm_sq]
    linarith [hmin z]
  have hQ_w : Q w w = 0 := by
    rw [shiftedSchrodingerOp_apply, schrodingerForm_self, real_inner_self_eq_norm_sq, hw, sub_self]
  have hcs := Q.toBilinForm.apply_sq_le_of_symm hQ_nn ⟨shiftedSchrodingerOp_symm μ⟩ w v
  change (Q w v) ^ 2 ≤ Q w w * Q v v at hcs
  rw [hQ_w, zero_mul] at hcs
  have h0 : Q w v = 0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  rw [shiftedSchrodingerOp_apply, sub_eq_zero] at h0
  exact h0

/-- The principal eigenvalue `μ₁ = sInf {schrodingerEnergy u | ‖toL2CLM u‖² = 1}` of `(-Δ)^s + V`
on `InhomogWeightedFracSobolev`. -/
def principalEigval (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) : ℝ :=
  sInf {r : ℝ | ∃ u : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg,
    ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg u‖ ^ 2 = 1 ∧ schrodingerEnergy u = r}

/-- Definitional formula for `principalEigval`. -/
theorem principalEigval_def (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    principalEigval hs hN hV =
      sInf {r : ℝ | ∃ u : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg,
        ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg u‖ ^ 2 = 1 ∧ schrodingerEnergy u = r} :=
  by rfl

private theorem exists_principalEigfun_aux (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    (∃ φ : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg,
      ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg φ‖ ^ 2 = 1 ∧
      (0 ≤ᵐ[volume] (φ.toFracSobolev.toLp : E → ℝ)) ∧
      schrodingerEnergy φ = principalEigval hs hN hV) ∧
    (∀ u : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg,
      principalEigval hs hN hV * ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg u‖ ^ 2 ≤
        schrodingerEnergy u) := by
  let hB : IsCoercive
      (rieszBilin (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg)) :=
    isCoercive_rieszBilin
  let J := toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg
  have hsymm : ∀ a b : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg,
      rieszBilin _ a b = rieszBilin _ b a := fun a b ↦ by
    rw [rieszBilin_apply, rieszBilin_apply, real_inner_comm]
  have hleast := hB.isLeast_rayleighQuotient (isCompactOperator_toL2CLM hV.tendsto_cobounded)
    hsymm (toL2CLM_ne_zero hV.bddAbove_ball)
  set κ₁ : ℝ := ‖hB.formSolutionOperator J‖⁻¹
  obtain ⟨u₀, hJu₀, hu₀_ray⟩ := hleast.1
  have hJu₀_pos : 0 < ‖J u₀‖ := norm_pos_iff.mpr hJu₀
  let φ : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg :=
    ‖J u₀‖⁻¹ • InhomogWeightedFracSobolev.abs hs₁ u₀
  have hJφ : ‖J φ‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJu₀_pos),
      norm_toL2_abs hs₁, inv_mul_cancel₀ hJu₀_pos.ne']
  have hJφ_sq : ‖J φ‖ ^ 2 = 1 := by rw [hJφ, one_pow]
  have hφ_nn : 0 ≤ᵐ[volume] (φ.toFracSobolev.toLp : E → ℝ) := by
    filter_upwards [Lp.coeFn_smul ‖J u₀‖⁻¹
        (InhomogWeightedFracSobolev.abs hs₁ u₀).toFracSobolev.toLp,
      InhomogWeightedFracSobolev.abs_toLp_ae hs₁ u₀] with x hsm habs
    rw [WeightedFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_smul, hsm, Pi.smul_apply,
      habs, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hJu₀_pos.le) (_root_.abs_nonneg _)
  have hlow_κ : ∀ v : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg,
      (κ₁ - 1) * ‖J v‖ ^ 2 ≤ schrodingerEnergy v := fun v ↦ by
    have h := hB.inv_norm_formSolutionOperator_mul_norm_apply_sq_le J hsymm v
    rw [rieszBilin_apply, real_inner_self_eq_norm_sq, norm_sq_eq_schrodingerEnergy_add] at h
    linarith
  have hφ_le : schrodingerEnergy φ ≤ κ₁ - 1 := by
    have hu₀_eq : schrodingerEnergy u₀ = (κ₁ - 1) * ‖J u₀‖ ^ 2 := by
      have hu₀_ray' : ⟪u₀, u₀⟫_ℝ / ‖J u₀‖ ^ 2 = κ₁ := by
        simpa only [rieszBilin_apply] using hu₀_ray
      rw [div_eq_iff (pow_ne_zero 2 hJu₀_pos.ne'), real_inner_self_eq_norm_sq,
        norm_sq_eq_schrodingerEnergy_add] at hu₀_ray'; linarith
    calc schrodingerEnergy φ
        = (‖J u₀‖⁻¹) ^ 2 * schrodingerEnergy (InhomogWeightedFracSobolev.abs hs₁ u₀) :=
            schrodingerEnergy_smul _ _
      _ ≤ (‖J u₀‖⁻¹) ^ 2 * schrodingerEnergy u₀ :=
          mul_le_mul_of_nonneg_left (schrodingerEnergy_abs_le hs₁ u₀) (sq_nonneg _)
      _ = (‖J u₀‖⁻¹) ^ 2 * ((κ₁ - 1) * ‖J u₀‖ ^ 2) := by rw [hu₀_eq]
      _ = κ₁ - 1 := by field_simp [hJu₀_pos.ne']
  have hφ_eq_κ : schrodingerEnergy φ = κ₁ - 1 :=
    le_antisymm hφ_le (by simpa [hJφ_sq] using hlow_κ φ)
  have hLeast_sphere : IsLeast
      {r : ℝ | ∃ u : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg,
        ‖J u‖ ^ 2 = 1 ∧ schrodingerEnergy u = r} (κ₁ - 1) :=
    ⟨⟨φ, hJφ_sq, hφ_eq_κ⟩, by rintro r ⟨u, hu1, rfl⟩; simpa [hu1] using hlow_κ u⟩
  have hμ_eq : principalEigval hs hN hV = κ₁ - 1 := hLeast_sphere.csInf_eq
  exact ⟨⟨φ, hJφ_sq, hφ_nn, hφ_eq_κ.trans hμ_eq.symm⟩, fun u ↦ hμ_eq ▸ hlow_κ u⟩

/-- Canonical nonnegative `L²`-normalized principal eigenfunction `φ₁` of `(-Δ)^s + V` for
`0 < s < 1` and `2 * s < dim E`. -/
def principalEigfun (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg :=
  (exists_principalEigfun_aux hs hs₁ hN hV).1.choose

/-- `‖toL2CLM principalEigfun‖ ^ 2 = 1`. -/
theorem norm_toL2_principalEigfun_sq (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg (principalEigfun hs hs₁ hN hV)‖ ^ 2 = 1 :=
  (exists_principalEigfun_aux hs hs₁ hN hV).1.choose_spec.1

/-- `‖toL2CLM principalEigfun‖ = 1`. -/
theorem norm_toL2_principalEigfun (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg (principalEigfun hs hs₁ hN hV)‖ = 1 := by
  have hsq := norm_toL2_principalEigfun_sq hs hs₁ hN hV
  nlinarith [norm_nonneg (toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg
    (principalEigfun hs hs₁ hN hV))]

@[simp]
theorem norm_principalEigfun_toLp (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    ‖(principalEigfun hs hs₁ hN hV).toFracSobolev.toLp‖ = 1 := by
  simpa using norm_toL2_principalEigfun hs hs₁ hN hV

/-- `principalEigfun ≠ 0`. -/
theorem principalEigfun_ne_zero (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    principalEigfun hs hs₁ hN hV ≠ 0 := by
  intro h0
  have h1 := norm_toL2_principalEigfun hs hs₁ hN hV
  rw [h0, map_zero, norm_zero] at h1; norm_num at h1

/-- Nonnegativity a.e. of `principalEigfun`. -/
theorem principalEigfun_nonneg_ae (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    0 ≤ᵐ[volume] ((principalEigfun hs hs₁ hN hV).toFracSobolev.toLp : E → ℝ) :=
  (exists_principalEigfun_aux hs hs₁ hN hV).1.choose_spec.2.1

/-- `principalEigfun` attains `principalEigval`:
`schrodingerEnergy principalEigfun = principalEigval`. -/
@[simp]
theorem schrodingerEnergy_principalEigfun (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    schrodingerEnergy (principalEigfun hs hs₁ hN hV) = principalEigval hs hN hV :=
  (exists_principalEigfun_aux hs hs₁ hN hV).1.choose_spec.2.2

/-- **Rayleigh lower bound**: `principalEigval * ‖toL2CLM u‖² ≤ schrodingerEnergy u` for all `u`. -/
theorem principalEigval_mul_norm_toL2_sq_le (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V)
    (u : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) :
    principalEigval hs hN hV *
        ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg u‖ ^ 2 ≤
      schrodingerEnergy u :=
  (exists_principalEigfun_aux hs hs₁ hN hV).2 u

/-- Strict positivity `0 < principalEigval` (`0 < s < 1`, `2 * s < dim E`). -/
theorem principalEigval_pos (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    0 < principalEigval hs hN hV := by
  have hge : 0 ≤ principalEigval hs hN hV := by
    rw [← schrodingerEnergy_principalEigfun hs hs₁ hN hV]
    exact schrodingerEnergy_nonneg _
  refine hge.lt_of_ne' fun h0 ↦ principalEigfun_ne_zero hs hs₁ hN hV ?_
  exact schrodingerEnergy_eq_zero_iff.mp
    ((schrodingerEnergy_principalEigfun hs hs₁ hN hV).trans h0)

/-- **Weak principal eigenfunction equation**: for every `v`,
`schrodingerForm principalEigfun v = principalEigval * ⟪toL2CLM principalEigfun, toL2CLM v⟫`. -/
theorem schrodingerForm_principalEigfun (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V)
    (v : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) :
    schrodingerForm (principalEigfun hs hs₁ hN hV) v =
      principalEigval hs hN hV *
        ⟪toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg (principalEigfun hs hs₁ hN hV),
          toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg v⟫_ℝ :=
  eq_of_rayleigh_min (principalEigval_mul_norm_toL2_sq_le hs hs₁ hN hV)
    (by rw [schrodingerEnergy_principalEigfun, norm_toL2_principalEigfun_sq, mul_one]) v

private theorem sq_sub_sq_abs_sub (a b : ℝ) :
    (a - b) ^ 2 - (|a| - |b|) ^ 2 =
      4 * (max a 0 * max (-b) 0 + max (-a) 0 * max b 0) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_right (neg_nonpos.mpr hb),
      max_eq_right (neg_nonpos.mpr ha)]; ring
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, max_eq_left ha, max_eq_left (neg_nonneg.mpr hb),
      max_eq_right (neg_nonpos.mpr ha)]; ring
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, max_eq_right ha, max_eq_left (neg_nonneg.mpr ha),
      max_eq_left hb]; ring
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, max_eq_right ha, max_eq_right hb]; ring

private theorem aemeasurable_comp_add_swap {g : E → ℝ} (hg : AEMeasurable g volume) :
    AEMeasurable (fun p : E × E ↦ g (p.2 + p.1)) (volume.prod volume) := by
  have h1 : AEMeasurable (fun p : E × E ↦ g (p.1 + p.2)) (volume.prod volume) :=
    (hg.comp_fst).comp_quasiMeasurePreserving
      (measurePreserving_add_prod volume volume).quasiMeasurePreserving
  exact h1.comp_quasiMeasurePreserving (Measure.measurePreserving_swap).quasiMeasurePreserving

/-- Gagliardo sign-rigidity: if `fracSeminormSq (w.abs hs hs₁) = fracSeminormSq w`, then
`(0 ≤ᵐ w.toLp) ∨ (w.toLp ≤ᵐ 0)`. -/
private theorem nonneg_ae_or_nonpos_ae_of_fracSeminormSq_abs_eq (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (w : RealFracSobolev E s)
    (heq : fracSeminormSq (RealFracSobolev.abs hs hs₁ w) = fracSeminormSq w) :
    (0 ≤ᵐ[volume] (w.toLp : E → ℝ)) ∨ ((w.toLp : E → ℝ) ≤ᵐ[volume] 0) := by
  have hN_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (by linarith : (0 : ℝ) < Module.finrank ℝ E)
  have : Nontrivial E := Module.finrank_pos_iff.mp hN_pos
  set f : Lp ℝ 2 (volume : Measure E) := w.toLp
  set fa : Lp ℝ 2 (volume : Measure E) := (RealFracSobolev.abs hs hs₁ w).toLp
  have hgag_eq : gagliardoLIntegral s fa = gagliardoLIntegral s f := by
    rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs hs₁ (RealFracSobolev.abs hs hs₁ w),
      gagliardoLIntegral_eq_mul_fracSeminormSq hs hs₁ w, heq]
  have hgag_fin : gagliardoLIntegral s fa ≠ ⊤ := by
    rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs hs₁ (RealFracSobolev.abs hs hs₁ w)]
    exact ENNReal.mul_ne_top (gagliardoConst_ne_top hs hs₁) ENNReal.ofReal_ne_top
  set α : ℝ := -((Module.finrank ℝ E : ℝ) + 2 * s)
  let G : E → ℝ≥0∞ := fun h ↦ ‖h‖ₑ ^ α * ∫⁻ x : E, ‖fa (x + h) - fa x‖ₑ ^ 2
  let F : E → ℝ≥0∞ := fun h ↦ ‖h‖ₑ ^ α * ∫⁻ x : E, ‖f (x + h) - f x‖ₑ ^ 2
  have hG_meas : AEMeasurable G volume := by
    have hm : AEMeasurable (Function.uncurry fun h x : E ↦ ‖fa (x + h) - fa x‖ₑ ^ 2)
        (volume.prod volume) :=
      ((aemeasurable_comp_add_swap (Lp.aestronglyMeasurable fa).aemeasurable).sub
        (Lp.aestronglyMeasurable fa).aemeasurable.comp_snd).eNorm.pow_const 2
    exact (measurable_id.eNorm.pow_const α).aemeasurable.mul hm.lintegral_prod_right'
  have hGF_le : G ≤ F := fun h ↦ by
    refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [RealFracSobolev.abs_toLp_ae hs hs₁ w,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (RealFracSobolev.abs_toLp_ae hs hs₁ w)] with x hx hxh
    simp only [Function.comp_apply] at hxh
    rw [hxh, hx]; gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    have habs := abs_abs_sub_abs_le_abs_sub (f (x + h)) (f x)
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using habs)
  have hG_fin : ∫⁻ h : E, G h ≠ ⊤ := by rwa [← gagliardoLIntegral_def]
  have hsub_zero : ∫⁻ h : E, (F h - G h) = 0 := by
    rw [lintegral_sub' hG_meas hG_fin (.of_forall hGF_le)]
    have hF_eq : (∫⁻ h : E, F h) = gagliardoLIntegral s f := (gagliardoLIntegral_def s f).symm
    have hG_eq : (∫⁻ h : E, G h) = gagliardoLIntegral s fa := (gagliardoLIntegral_def s fa).symm
    rw [hF_eq, hG_eq, hgag_eq, tsub_self]
  let P : E → E → ℝ≥0∞ := fun h x ↦
    ENNReal.ofReal (4 * (max (f (x + h)) 0 * max (-f x) 0 + max (-f (x + h)) 0 * max (f x) 0))
  have hP_meas : ∀ h : E, AEMeasurable (P h) volume := fun h ↦ by
    have hf1 : AEMeasurable (fun x : E ↦ f (x + h)) volume :=
      (Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume h).quasiMeasurePreserving
    have hf2 : AEMeasurable f volume := (Lp.aestronglyMeasurable f).aemeasurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable <|
      aemeasurable_const.mul
        (((hf1.max aemeasurable_const).mul (hf2.neg.max aemeasurable_const)).add
          ((hf1.neg.max aemeasurable_const).mul (hf2.max aemeasurable_const)))
  have hG_ae_fin : ∀ᵐ h : E ∂volume, G h ≠ ⊤ :=
    (ae_lt_top' hG_meas hG_fin).mono fun _ h ↦ h.ne
  have hP_le : ∀ᵐ h : E ∂volume, ‖h‖ₑ ^ α * (∫⁻ x : E, P h x) ≤ F h - G h := by
    filter_upwards [hG_ae_fin] with h hG_top
    have hpt : ∀ᵐ x : E ∂volume,
        ‖fa (x + h) - fa x‖ₑ ^ 2 + P h x = ‖f (x + h) - f x‖ₑ ^ 2 := by
      filter_upwards [RealFracSobolev.abs_toLp_ae hs hs₁ w,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (RealFracSobolev.abs_toLp_ae hs hs₁ w)] with x hx hxh
      simp only [Function.comp_apply] at hxh
      have hsq_r : ∀ r : ℝ, ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := fun r ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (_root_.abs_nonneg _), sq_abs]
      rw [hxh, hx, hsq_r, hsq_r]
      have hP_nn : 0 ≤ 4 * (max (f (x + h)) 0 * max (-f x) 0 +
          max (-f (x + h)) 0 * max (f x) 0) := by positivity
      rw [← ENNReal.ofReal_add (sq_nonneg _) hP_nn]
      congr 1
      linarith [sq_sub_sq_abs_sub (f (x + h)) (f x)]
    have hsum : (∫⁻ x : E, ‖fa (x + h) - fa x‖ₑ ^ 2) + ∫⁻ x : E, P h x =
        ∫⁻ x : E, ‖f (x + h) - f x‖ₑ ^ 2 := by
      rw [← lintegral_add_right' _ (hP_meas h)]; exact lintegral_congr_ae hpt
    have heq_FG : ‖h‖ₑ ^ α * (∫⁻ x : E, P h x) + G h = F h := by
      dsimp only [F, G]; rw [add_comm, ← mul_add, hsum]
    exact (ENNReal.add_le_add_iff_right hG_top).mp (heq_FG.le.trans le_tsub_add)
  have hf_add := aemeasurable_comp_add_swap (Lp.aestronglyMeasurable f).aemeasurable
  have hf_snd : AEMeasurable (fun p : E × E ↦ f p.2) (volume.prod volume) :=
    (Lp.aestronglyMeasurable f).aemeasurable.comp_snd
  have hQ_meas : AEMeasurable
      (fun p : E × E ↦ ‖p.1‖ₑ ^ α * ENNReal.ofReal (max (f (p.2 + p.1)) 0 * max (-f p.2) 0))
      (volume.prod volume) :=
    (measurable_fst.eNorm.pow_const α).aemeasurable.mul
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((hf_add.max aemeasurable_const).mul (hf_snd.neg.max aemeasurable_const)))
  have hQ_int_zero :
      ∫⁻ h : E, ∫⁻ x : E, ‖h‖ₑ ^ α * ENNReal.ofReal (max (f (x + h)) 0 * max (-f x) 0) = 0 := by
    refine le_antisymm ?_ (by positivity)
    rw [← hsub_zero]
    refine lintegral_mono_ae (hP_le.mono fun h hPh ↦ ?_)
    calc (∫⁻ x : E, ‖h‖ₑ ^ α * ENNReal.ofReal (max (f (x + h)) 0 * max (-f x) 0))
        ≤ ∫⁻ x : E, ‖h‖ₑ ^ α * P h x := by
          refine lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_)
            (by positivity)
          have h1 : 0 ≤ max (f (x + h)) 0 * max (-f x) 0 := by positivity
          have h2 : 0 ≤ max (-f (x + h)) 0 * max (f x) 0 := by positivity
          linarith
      _ = ‖h‖ₑ ^ α * ∫⁻ x : E, P h x := lintegral_const_mul'' _ (hP_meas h)
      _ ≤ F h - G h := hPh
  have hQ_ae : ∀ᵐ p : E × E ∂(volume.prod volume),
      ‖p.1‖ₑ ^ α * ENNReal.ofReal (max (f (p.2 + p.1)) 0 * max (-f p.2) 0) = 0 := by
    rwa [← lintegral_prod _ hQ_meas, lintegral_eq_zero_iff' hQ_meas] at hQ_int_zero
  have h_nozero : ∀ᵐ p : E × E ∂(volume.prod volume), p.1 ≠ 0 := by
    have h1 : ∀ᵐ x : E ∂volume, x ≠ 0 := by
      rw [ae_iff]
      have hs : {a : E | ¬a ≠ 0} = ({0} : Set E) := by ext a; simp
      rw [hs, measure_singleton]
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hprod_ae : ∀ᵐ p : E × E ∂(volume.prod volume),
      ENNReal.ofReal (max (f (p.2 + p.1)) 0) * ENNReal.ofReal (max (-f p.2) 0) = 0 := by
    filter_upwards [hQ_ae, h_nozero] with p hp hp0
    have hpow_ne : ‖p.1‖ₑ ^ α ≠ 0 := (ENNReal.rpow_pos (eNorm_pos.mpr hp0) eNorm_ne_top).ne'
    have hof := (mul_eq_zero.mp hp).resolve_left hpow_ne
    rwa [ENNReal.ofReal_mul (le_max_right _ _)] at hof
  have hM_prod : AEMeasurable
      (fun p : E × E ↦ ENNReal.ofReal (max (f (p.2 + p.1)) 0) * ENNReal.ofReal (max (-f p.2) 0))
      (volume.prod volume) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable (hf_add.max aemeasurable_const)).mul
      (ENNReal.measurable_ofReal.comp_aemeasurable (hf_snd.neg.max aemeasurable_const))
  have hm_neg : AEMeasurable (fun y : E ↦ ENNReal.ofReal (max (-f y) 0)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Lp.aestronglyMeasurable f).aemeasurable.neg.max aemeasurable_const)
  have hprod_int :
      (∫⁻ y : E, ENNReal.ofReal (max (f y) 0)) * (∫⁻ x : E, ENNReal.ofReal (max (-f x) 0)) = 0 := by
    have h0 : ∫⁻ p : E × E,
        ENNReal.ofReal (max (f (p.2 + p.1)) 0) * ENNReal.ofReal (max (-f p.2) 0)
        ∂(volume.prod volume) = 0 := (lintegral_eq_zero_iff' hM_prod).mpr hprod_ae
    rw [lintegral_prod_symm _ hM_prod] at h0
    have hinner : ∀ x : E,
        (∫⁻ h : E, ENNReal.ofReal (max (f (x + h)) 0) * ENNReal.ofReal (max (-f x) 0)) =
          (∫⁻ y : E, ENNReal.ofReal (max (f y) 0)) * ENNReal.ofReal (max (-f x) 0) := fun x ↦ by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      congr 1
      simpa only [add_comm x] using
        lintegral_add_right_eq_self (fun y : E ↦ ENNReal.ofReal (max (f y) 0)) x
    simp_rw [hinner] at h0
    rwa [lintegral_const_mul'' (∫⁻ y : E, ENNReal.ofReal (max (f y) 0)) hm_neg] at h0
  rcases mul_eq_zero.mp hprod_int with hpos0 | hneg0
  · right
    have hm : AEMeasurable (fun y : E ↦ ENNReal.ofReal (max (f y) 0)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable f).aemeasurable.max aemeasurable_const)
    filter_upwards [(lintegral_eq_zero_iff' hm).mp hpos0] with y hy
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, max_le_iff] at hy; exact hy.1
  · left
    filter_upwards [(lintegral_eq_zero_iff' hm_neg).mp hneg0] with x hx
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, max_le_iff, neg_nonpos] at hx; exact hx.1

/-- Every `μ₁`-eigenfunction has definite sign almost everywhere. -/
theorem sign_ae_of_principalEigenfunction (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V)
    {w : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg}
    (hw : ∀ v, schrodingerForm w v =
      principalEigval hs hN hV *
        ⟪toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg w,
          toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg v⟫_ℝ) :
    (0 ≤ᵐ[volume] (w.toFracSobolev.toLp : E → ℝ)) ∨
      ((w.toFracSobolev.toLp : E → ℝ) ≤ᵐ[volume] 0) := by
  have hw_diag : schrodingerEnergy w =
      principalEigval hs hN hV * ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg w‖ ^ 2 := by
    simpa only [schrodingerForm_self, real_inner_self_eq_norm_sq] using hw w
  have hle1 := schrodingerEnergy_abs_le hs₁ w
  have hle2 := principalEigval_mul_norm_toL2_sq_le hs hs₁ hN hV
    (InhomogWeightedFracSobolev.abs hs₁ w)
  rw [norm_toL2_abs hs₁, ← hw_diag] at hle2
  have heq_en : schrodingerEnergy (InhomogWeightedFracSobolev.abs hs₁ w) = schrodingerEnergy w :=
    le_antisymm hle1 hle2
  rw [schrodingerEnergy_def, schrodingerEnergy_def, toFracSobolev_abs] at heq_en
  have hint : (∫ x : E, V x * ((RealFracSobolev.abs hs hs₁ w.toFracSobolev).toLp x) ^ 2) =
      ∫ x : E, V x * (w.toFracSobolev.toLp x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [RealFracSobolev.abs_toLp_ae hs hs₁ w.toFracSobolev] with x hx
    rw [hx, sq_abs]
  rw [hint] at heq_en
  exact nonneg_ae_or_nonpos_ae_of_fracSeminormSq_abs_eq hs hs₁ hN w.toFracSobolev (by linarith)

/-- **Simplicity of the principal eigenvalue `μ₁`**: `u` solves the weak `μ₁`-eigenvalue equation
if and only if `u ∈ ℝ ∙ principalEigfun`. -/
theorem principalEigenspace_iff (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V)
    (u : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) :
    (∀ v, schrodingerForm u v =
      principalEigval hs hN hV *
        ⟪toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg u,
          toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg v⟫_ℝ) ↔
      u ∈ ℝ ∙ principalEigfun hs hs₁ hN hV := by
  let J := toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg
  let φ₁ := principalEigfun hs hs₁ hN hV
  let μ₁ := principalEigval hs hN hV
  have hφ_eq : shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg μ₁ φ₁ = 0 := by
    ext v; simp [φ₁, μ₁, schrodingerForm_principalEigfun hs hs₁ hN hV v]
  constructor
  · intro hu
    have hker : ∀ z : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg,
        shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg μ₁ z = 0 →
          (0 ≤ᵐ[volume] (z.toFracSobolev.toLp : E → ℝ)) → z ∈ ℝ ∙ φ₁ := by
      intro z hz hznn
      set h : Lp ℝ 2 (volume : Measure E) := J φ₁ + J z
      set den : ℝ := ∫ x : E, J φ₁ x * h x
      set num : ℝ := ∫ x : E, J z x * h x
      set c : ℝ := num / den
      set w := z - c • φ₁
      have hh_ae : (h : E → ℝ) =ᵐ[volume] fun x ↦ J φ₁ x + J z x :=
        Lp.coeFn_add (J φ₁) (J z)
      have hden_pos : 0 < den := by
        have h1 : ∫ x : E, (J φ₁ x) ^ 2 = 1 := by
          have hnorm : ‖J φ₁‖ ^ 2 = ∫ x : E, (J φ₁ x) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
          exact hnorm.symm.trans (norm_toL2_principalEigfun_sq hs hs₁ hN hV)
        have hle : (∫ x : E, (J φ₁ x) ^ 2) ≤ den := by
          refine integral_mono_ae ((Lp.memLp (J φ₁)).integrable_sq)
            (integrable_lp_mul (J φ₁) h) ?_
          filter_upwards [hh_ae, principalEigfun_nonneg_ae hs hs₁ hN hV, hznn] with x hhx hφx hzx
          have hφ_nn : 0 ≤ J φ₁ x := by
            rw [toL2CLM_apply]; exact hφx
          have hz_nn : 0 ≤ J z x := by
            rw [toL2CLM_apply]; exact hzx
          have hh_eq : h x = J φ₁ x + J z x := hhx
          change (J φ₁ x) ^ 2 ≤ J φ₁ x * h x
          rw [hh_eq]; nlinarith [mul_nonneg hφ_nn hz_nn]
        linarith
      have hw_ker : shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg μ₁ w = 0 := by
        simp [w, map_sub, map_smul, hz, hφ_eq]
      have hw_eq : ∀ v, schrodingerForm w v = μ₁ * ⟪J w, J v⟫_ℝ := fun v ↦ by
        have hv := DFunLike.congr_fun hw_ker v
        rw [shiftedSchrodingerOp_apply, zero_apply, sub_eq_zero] at hv; exact hv
      have hw_ae : (J w : E → ℝ) =ᵐ[volume] fun x ↦ J z x - c * J φ₁ x := by
        filter_upwards [Lp.coeFn_sub (J z) (c • J φ₁), Lp.coeFn_smul c (J φ₁)] with x h1 h2
        simp only [w, map_sub, map_smul]
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
      have hw_int : ∫ x : E, J w x * h x = 0 := by
        have heq : (∫ x : E, J w x * h x) = num - c * den := by
          have hsub : (fun x : E ↦ J w x * h x) =ᵐ[volume]
              fun x ↦ J z x * h x - c * (J φ₁ x * h x) :=
            hw_ae.mono fun x hx ↦ by
              change J w x * h x = J z x * h x - c * (J φ₁ x * h x)
              have hx' : J w x = J z x - c * J φ₁ x := hx
              rw [hx']; ring
          rw [integral_congr_ae hsub,
            integral_sub (integrable_lp_mul (J z) h) ((integrable_lp_mul (J φ₁) h).const_mul c),
            integral_const_mul]
        rw [heq]; dsimp only [c]; exact sub_eq_zero.mpr (div_mul_cancel₀ num hden_pos.ne').symm
      have habs_int : ∫ x : E, |J w x| * h x = 0 := by
        rcases sign_ae_of_principalEigenfunction hs hs₁ hN hV hw_eq with hwnn | hwnp
        · rw [← hw_int]; refine integral_congr_ae (hwnn.mono fun x hx ↦ ?_)
          have hx' : 0 ≤ J w x := by rw [toL2CLM_apply]; exact hx
          change |J w x| * h x = J w x * h x; rw [abs_of_nonneg hx']
        · rw [← neg_eq_zero, ← integral_neg, ← hw_int]
          refine integral_congr_ae (hwnp.mono fun x hx ↦ ?_)
          have hx' : J w x ≤ 0 := by rw [toL2CLM_apply]; exact hx
          change -(|J w x| * h x) = J w x * h x; rw [abs_of_nonpos hx']; ring
      have hw_sq_zero : ∫ x : E, (J w x) ^ 2 = 0 := by
        refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
        have hdom : ∀ᵐ x : E ∂volume,
            (J w x) ^ 2 ≤ max 1 |c| * (|J w x| * h x) := by
          filter_upwards [hw_ae, hh_ae, principalEigfun_nonneg_ae hs hs₁ hN hV, hznn]
            with x hwx hhx hφx hzx
          have hh_eq : h x = J φ₁ x + J z x := hhx
          have hwx' : J w x = J z x - c * J φ₁ x := hwx
          have hφ_nn : 0 ≤ J φ₁ x := by rw [toL2CLM_apply]; exact hφx
          have hz_nn : 0 ≤ J z x := by rw [toL2CLM_apply]; exact hzx
          have hbd : |J w x| ≤ max 1 |c| * h x := by
            rw [hwx', hh_eq]
            calc |J z x - c * J φ₁ x|
                ≤ |J z x| + |c * J φ₁ x| := abs_sub _ _
              _ = 1 * J z x + |c| * J φ₁ x := by
                  rw [abs_of_nonneg hz_nn, abs_mul, abs_of_nonneg hφ_nn, one_mul]
              _ ≤ max 1 |c| * J z x + max 1 |c| * J φ₁ x :=
                  add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hz_nn)
                    (mul_le_mul_of_nonneg_right (le_max_right _ _) hφ_nn)
              _ = max 1 |c| * (J φ₁ x + J z x) := by ring
          calc (J w x) ^ 2 = |J w x| * |J w x| := by rw [← sq_abs, sq]
            _ ≤ |J w x| * (max 1 |c| * h x) := mul_le_mul_of_nonneg_left hbd (_root_.abs_nonneg _)
            _ = max 1 |c| * (|J w x| * h x) := by ring
        have hint_abs : Integrable (fun x : E ↦ |J w x| * h x) volume := by
          refine (integrable_lp_mul ((Lp.memLp (J w)).norm.toLp _) h).congr ?_
          filter_upwards [(Lp.memLp (J w)).norm.coeFn_toLp] with x hx
          rw [hx]; simp only [Real.norm_eq_abs]
        calc (∫ x : E, (J w x) ^ 2)
            ≤ ∫ x : E, max 1 |c| * (|J w x| * h x) :=
              integral_mono_ae ((Lp.memLp (J w)).integrable_sq) (hint_abs.const_mul _) hdom
          _ = max 1 |c| * ∫ x : E, |J w x| * h x := integral_const_mul _ _
          _ = 0 := by rw [habs_int, mul_zero]
      have hJw0 : J w = 0 := by
        refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hw_sq_zero]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
      have hw0 : w = 0 := toL2CLM_injective (hJw0.trans J.map_zero.symm)
      rw [sub_eq_zero.mp hw0]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self φ₁)
    have hu_ker : shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg μ₁ u = 0 := by
      ext v
      rw [shiftedSchrodingerOp_apply, zero_apply, sub_eq_zero]
      exact hu v
    rcases sign_ae_of_principalEigenfunction hs hs₁ hN hV hu with hunn | hunp
    · exact hker u hu_ker hunn
    · have hneg_nn : 0 ≤ᵐ[volume] ((-u).toFracSobolev.toLp : E → ℝ) := by
        filter_upwards [Lp.coeFn_neg u.toFracSobolev.toLp, hunp] with x hneg hle
        have hle' : u.toFracSobolev.toLp x ≤ 0 := hle
        change 0 ≤ (-u).toFracSobolev.toLp x
        rw [WeightedFracSobolev.toFracSobolev_neg, RealFracSobolev.toLp_neg, hneg, Pi.neg_apply]
        linarith
      have hmem := hker (-u) (by simp [hu_ker]) hneg_nn
      simpa using (ℝ ∙ φ₁).neg_mem hmem
  · intro hmem v
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    have hc : shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg μ₁ (c • φ₁) v = 0 := by
      simp [map_smul, hφ_eq]
    rw [shiftedSchrodingerOp_apply, sub_eq_zero] at hc
    exact hc

/-- The `InhomogWeightedFracSobolev`-orthogonal complement `H₁ = (ℝ ∙ principalEigfun)ᗮ`. -/
def principalOrthogonal (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    Submodule ℝ (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) :=
  (ℝ ∙ principalEigfun hs hs₁ hN hV)ᗮ

/-- Definitional formula for `principalOrthogonal`. -/
theorem principalOrthogonal_def (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    principalOrthogonal hs hs₁ hN hV = (ℝ ∙ principalEigfun hs hs₁ hN hV)ᗮ := by rfl

/-- `⟪u, principalEigfun⟫_ℝ = (1 + principalEigval) * ⟪toL2CLM u, toL2CLM principalEigfun⟫_ℝ`. -/
theorem inner_principalEigfun_right (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V)
    (u : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) :
    ⟪u, principalEigfun hs hs₁ hN hV⟫_ℝ =
      (1 + principalEigval hs hN hV) *
        ⟪toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg u,
          toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg (principalEigfun hs hs₁ hN hV)⟫_ℝ := by
  let J := toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg
  let φ₁ := principalEigfun hs hs₁ hN hV
  rw [real_inner_comm, inner_eq_schrodingerForm_add, schrodingerForm_principalEigfun,
    real_inner_comm (J φ₁) (J u)]
  ring

/-- `‖principalEigfun‖ ^ 2 = 1 + principalEigval`. -/
theorem norm_sq_principalEigfun (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    ‖principalEigfun hs hs₁ hN hV‖ ^ 2 = 1 + principalEigval hs hN hV := by
  rw [norm_sq_eq_schrodingerEnergy_add, schrodingerEnergy_principalEigfun,
    norm_toL2_principalEigfun_sq, add_comm]

/-- Membership in `principalOrthogonal` is equivalent to `L²`-orthogonality to `principalEigfun`. -/
@[simp]
theorem mem_principalOrthogonal_iff (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V)
    {u : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg} :
    u ∈ principalOrthogonal hs hs₁ hN hV ↔
      ⟪toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg u,
        toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg (principalEigfun hs hs₁ hN hV)⟫_ℝ = 0 := by
  rw [principalOrthogonal_def, Submodule.mem_orthogonal_singleton_iff_inner_left,
    inner_principalEigfun_right, mul_eq_zero]
  have hpos : 1 + principalEigval hs hN hV ≠ 0 := by linarith [principalEigval_pos hs hs₁ hN hV]
  simp [hpos]

/-- `principalOrthogonal` is a complete Hilbert subspace. -/
instance instCompleteSpace_principalOrthogonal (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    CompleteSpace (principalOrthogonal hs hs₁ hN hV) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

/-- The second Rayleigh eigenvalue
`secondEigval = sInf {schrodingerEnergy h | h ∈ H₁ ∧ ‖toL2CLM h‖² = 1}` on `principalOrthogonal`. -/
def secondEigval (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) : ℝ :=
  sInf {r : ℝ | ∃ h : principalOrthogonal hs hs₁ hN hV,
    ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg h.1‖ ^ 2 = 1 ∧ schrodingerEnergy h.1 = r}

/-- Definitional formula for `secondEigval`. -/
theorem secondEigval_def (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    secondEigval hs hs₁ hN hV =
      sInf {r : ℝ | ∃ h : principalOrthogonal hs hs₁ hN hV,
        ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg h.1‖ ^ 2 = 1 ∧
          schrodingerEnergy h.1 = r} := by rfl

private theorem exists_secondEigfun_aux (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    (∃ ψ : principalOrthogonal hs hs₁ hN hV,
      ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg ψ.1‖ ^ 2 = 1 ∧
      schrodingerEnergy ψ.1 = secondEigval hs hs₁ hN hV) ∧
    (∀ h ∈ principalOrthogonal hs hs₁ hN hV,
      secondEigval hs hs₁ hN hV * ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg h‖ ^ 2 ≤
        schrodingerEnergy h) := by
  let H₁ := principalOrthogonal hs hs₁ hN hV
  let J := toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg
  let J₁ : H₁ →L[ℝ] Lp ℝ 2 (volume : Measure E) := J.comp H₁.subtypeL
  have hJ₁_ne : J₁ ≠ 0 := by
    have hrk := one_lt_rank (hs := hs) (hN := hN)
      (hV_meas := hV.aestronglyMeasurable) (hV_nn := hV.nonneg) hV.bddAbove_ball
    have hnot_top : ℝ ∙ principalEigfun hs hs₁ hN hV ≠ ⊤ := fun htop ↦ by
      have hle : Module.rank ℝ
          (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) ≤ 1 := by
        rw [← rank_top, ← htop]
        simpa using rank_span_le ({principalEigfun hs hs₁ hN hV} : Set _)
      exact not_lt_of_ge hle hrk
    have hH₁_ne : H₁ ≠ ⊥ := fun hbot ↦ by
      have horth := Submodule.orthogonal_orthogonal (ℝ ∙ principalEigfun hs hs₁ hN hV)
      change H₁ᗮ = ℝ ∙ principalEigfun hs hs₁ hN hV at horth
      rw [hbot, Submodule.bot_orthogonal_eq_top] at horth
      exact hnot_top horth.symm
    obtain ⟨h, hhH₁, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH₁_ne
    exact fun h0 ↦ hh0 (toL2CLM_injective ((DFunLike.congr_fun h0 ⟨h, hhH₁⟩).trans J.map_zero.symm))
  let hB₁ : IsCoercive (rieszBilin H₁) := isCoercive_rieszBilin
  have hsymm : ∀ a b : H₁, rieszBilin H₁ a b = rieszBilin H₁ b a := fun a b ↦ by
    rw [rieszBilin_apply, rieszBilin_apply, real_inner_comm]
  have hleast := hB₁.isLeast_rayleighQuotient
    ((isCompactOperator_toL2CLM hV.tendsto_cobounded).comp_clm H₁.subtypeL) hsymm hJ₁_ne
  set κ₂ : ℝ := ‖hB₁.formSolutionOperator J₁‖⁻¹
  obtain ⟨u₂, hJu₂, hu₂_ray⟩ := hleast.1
  have hJu₂_pos : 0 < ‖J₁ u₂‖ := norm_pos_iff.mpr hJu₂
  let ψ : H₁ := ‖J₁ u₂‖⁻¹ • u₂
  have hJψ_sq : ‖J ψ.1‖ ^ 2 = 1 := by
    have hJψ : ‖J₁ ψ‖ = 1 := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJu₂_pos),
        inv_mul_cancel₀ hJu₂_pos.ne']
    have hcoe : J ψ.1 = J₁ ψ := rfl
    rw [hcoe, hJψ, one_pow]
  have hlow : ∀ w : H₁, (κ₂ - 1) * ‖J w.1‖ ^ 2 ≤ schrodingerEnergy w.1 := fun w ↦ by
    have h := hB₁.inv_norm_formSolutionOperator_mul_norm_apply_sq_le J₁ hsymm w
    have hcoe_w : J₁ w = J w.1 := rfl
    rw [rieszBilin_apply, hcoe_w] at h
    have hinner : ⟪w, w⟫_ℝ = ‖w.1‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; rfl
    rw [hinner, norm_sq_eq_schrodingerEnergy_add] at h; linarith
  have hψ_eq : schrodingerEnergy ψ.1 = κ₂ - 1 := by
    have hu₂_ray' : ⟪u₂, u₂⟫_ℝ / ‖J₁ u₂‖ ^ 2 = κ₂ := by
      simpa only [rieszBilin_apply] using hu₂_ray
    have hinner_u₂ : ⟪u₂, u₂⟫_ℝ = ‖u₂.1‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; rfl
    rw [div_eq_iff (pow_ne_zero 2 hJu₂_pos.ne'), hinner_u₂,
      norm_sq_eq_schrodingerEnergy_add] at hu₂_ray'
    have hcoe_u₂ : J u₂.1 = J₁ u₂ := rfl
    rw [hcoe_u₂] at hu₂_ray'
    have hsm : ψ.1 = ‖J₁ u₂‖⁻¹ • u₂.1 := rfl
    rw [hsm, schrodingerEnergy_smul]
    have h1 : schrodingerEnergy u₂.1 = (κ₂ - 1) * ‖J₁ u₂‖ ^ 2 := by linarith
    rw [h1]; field_simp [hJu₂_pos.ne']
  have hLeast_sphere : IsLeast
      {r : ℝ | ∃ h : H₁, ‖J h.1‖ ^ 2 = 1 ∧ schrodingerEnergy h.1 = r} (κ₂ - 1) :=
    ⟨⟨ψ, hJψ_sq, hψ_eq⟩, by rintro r ⟨h, hh1, rfl⟩; simpa [hh1] using hlow h⟩
  have hμ₂_eq : secondEigval hs hs₁ hN hV = κ₂ - 1 := hLeast_sphere.csInf_eq
  exact ⟨⟨ψ, hJψ_sq, hψ_eq.trans hμ₂_eq.symm⟩, fun h hh ↦ hμ₂_eq ▸ hlow ⟨h, hh⟩⟩

/-- **Rayleigh inequality on `principalOrthogonal`**:
`∀ h ∈ H₁, secondEigval * ‖toL2CLM h‖² ≤ schrodingerEnergy h`. -/
theorem secondEigval_mul_norm_toL2_sq_le (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V)
    {h : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg}
    (hh : h ∈ principalOrthogonal hs hs₁ hN hV) :
    secondEigval hs hs₁ hN hV *
        ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg h‖ ^ 2 ≤
      schrodingerEnergy h :=
  (exists_secondEigfun_aux hs hs₁ hN hV).2 h hh

/-- **Strict spectral gap**: `principalEigval < secondEigval`. -/
theorem principalEigval_lt_secondEigval (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    principalEigval hs hN hV < secondEigval hs hs₁ hN hV := by
  obtain ⟨ψ, hJψ, hψ_en⟩ := (exists_secondEigfun_aux hs hs₁ hN hV).1
  have hle : principalEigval hs hN hV ≤ secondEigval hs hs₁ hN hV := by
    have h := principalEigval_mul_norm_toL2_sq_le hs hs₁ hN hV ψ.1
    rwa [hJψ, mul_one, hψ_en] at h
  refine hle.lt_of_ne fun heq ↦ ?_
  have hw := eq_of_rayleigh_min (principalEigval_mul_norm_toL2_sq_le hs hs₁ hN hV)
    (by rw [hψ_en, ← heq, hJψ, mul_one])
  have hmem : ψ.1 ∈ ℝ ∙ principalEigfun hs hs₁ hN hV :=
    (principalEigenspace_iff hs hs₁ hN hV ψ.1).mp hw
  have h0 : ψ.1 = 0 := (Submodule.inf_orthogonal_eq_bot _).le ⟨hmem, ψ.2⟩
  rw [h0, map_zero, norm_zero, zero_pow two_ne_zero] at hJψ
  norm_num at hJψ

/-- **Coercivity of `L_V - μ₁` on `principalOrthogonal`**: there exists `γ > 0` such that
`γ * ‖h‖² ≤ schrodingerForm h h - principalEigval * ‖toL2CLM h‖²` for every `h ∈ H₁`. -/
theorem exists_coercive_on_principalOrthogonal (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h ∈ principalOrthogonal hs hs₁ hN hV,
      γ * ‖h‖ ^ 2 ≤
        schrodingerForm h h -
          principalEigval hs hN hV *
            ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg h‖ ^ 2 := by
  let μ₁ := principalEigval hs hN hV
  let μ₂ := secondEigval hs hs₁ hN hV
  have hμ₁_pos : 0 < μ₁ := principalEigval_pos hs hs₁ hN hV
  have hgap : μ₁ < μ₂ := principalEigval_lt_secondEigval hs hs₁ hN hV
  have hden : 0 < 1 + μ₂ := by linarith
  refine ⟨(μ₂ - μ₁) / (1 + μ₂), div_pos (sub_pos.mpr hgap) hden, fun h hh ↦ ?_⟩
  rw [schrodingerForm_self]
  have hnorm := norm_sq_eq_schrodingerEnergy_add h
  have hμ₂ := secondEigval_mul_norm_toL2_sq_le hs hs₁ hN hV hh
  have hbound : (1 + μ₂) * ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    linarith
  rw [div_mul_eq_mul_div, ← sub_nonneg]
  have hcalc : schrodingerEnergy h -
        μ₁ * ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg h‖ ^ 2 -
        (μ₂ - μ₁) * ‖h‖ ^ 2 / (1 + μ₂) =
      (1 + μ₁) / (1 + μ₂) *
        (‖h‖ ^ 2 - (1 + μ₂) * ‖toL2CLM hs hN hV.aestronglyMeasurable hV.nonneg h‖ ^ 2) := by
    rw [hnorm]; field_simp [hden.ne']; ring
  rw [hcalc]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hbound)

/-- **Fredholm splitting part (1)**: `ker(shiftedSchrodingerOp μ₁) = ℝ ∙ principalEigfun`. -/
theorem ker_shiftedSchrodingerOp_principalEigval (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    LinearMap.ker
        (shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
          (principalEigval hs hN hV)).toLinearMap =
      ℝ ∙ principalEigfun hs hs₁ hN hV := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff,
    ← principalEigenspace_iff hs hs₁ hN hV u]
  simp [shiftedSchrodingerOp_apply, sub_eq_zero]

/-- **Fredholm splitting part (2)**: `l2DualEmbed principalEigfun` does not belong to the image
`shiftedSchrodingerOp μ₁ '' H₁`. -/
theorem l2DualEmbed_principalEigfun_not_mem_image (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    l2DualEmbed hs hN hV.aestronglyMeasurable hV.nonneg (principalEigfun hs hs₁ hN hV) ∉
      shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg (principalEigval hs hN hV) ''
        (principalOrthogonal hs hs₁ hN hV : Set _) := by
  rintro ⟨h, -, hh⟩
  let φ₁ := principalEigfun hs hs₁ hN hV
  have h1 := DFunLike.congr_fun hh φ₁
  have hlhs : shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
      (principalEigval hs hN hV) h φ₁ = 0 := by
    rw [shiftedSchrodingerOp_symm, shiftedSchrodingerOp_apply,
      schrodingerForm_principalEigfun hs hs₁ hN hV h, sub_self]
  have hrhs : l2DualEmbed hs hN hV.aestronglyMeasurable hV.nonneg φ₁ φ₁ = 1 := by
    rw [l2DualEmbed_apply, real_inner_self_eq_norm_sq, norm_toL2_principalEigfun_sq]
  linarith

private def orthogFormCLM (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    principalOrthogonal hs hs₁ hN hV →L[ℝ]
      principalOrthogonal hs hs₁ hN hV →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (principalOrthogonal hs hs₁ hN hV)
      (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) ℝ).flip
      (principalOrthogonal hs hs₁ hN hV).subtypeL).comp
    ((shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
      (principalEigval hs hN hV)).comp (principalOrthogonal hs hs₁ hN hV).subtypeL)

private theorem orthogFormCLM_apply (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V)
    (h k : principalOrthogonal hs hs₁ hN hV) :
    orthogFormCLM hs hs₁ hN hV h k =
      shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
        (principalEigval hs hN hV) h.1 k.1 := by rfl

private theorem isCoercive_orthogFormCLM (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    IsCoercive (orthogFormCLM hs hs₁ hN hV) := by
  obtain ⟨γ, hγ_pos, hγ⟩ := exists_coercive_on_principalOrthogonal hs hs₁ hN hV
  refine ⟨γ, hγ_pos, fun h ↦ ?_⟩
  rw [orthogFormCLM_apply, shiftedSchrodingerOp_apply, real_inner_self_eq_norm_sq]
  have hnorm_sub : ‖h‖ = ‖h.1‖ := rfl
  rw [hnorm_sub, mul_assoc, ← sq]
  exact hγ h.1 h.2

private theorem orthogonal_decomp_principalEigfun (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V)
    (v : InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) :
    ∃ (c : ℝ) (k : principalOrthogonal hs hs₁ hN hV),
      v = c • principalEigfun hs hs₁ hN hV + k.1 := by
  let K := ℝ ∙ principalEigfun hs hs₁ hN hV
  have hdecomp := K.starProjection_add_starProjection_orthogonal v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (K.orthogonalProjectionOnto v).2
  refine ⟨c, Kᗮ.orthogonalProjectionOnto v, ?_⟩
  change v = c • principalEigfun hs hs₁ hN hV + Kᗮ.starProjection v
  have hc' : K.starProjection v = c • principalEigfun hs hs₁ hN hV := hc.symm
  rw [← hc']; exact hdecomp.symm

/-- **Fredholm splitting part (3a)**: `range(shiftedSchrodingerOp μ₁)` equals the image of `H₁`
under `shiftedSchrodingerOp μ₁`. -/
theorem range_shiftedSchrodingerOp_eq_map (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    LinearMap.range
        (shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
          (principalEigval hs hN hV)).toLinearMap =
      Submodule.map
        (shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
          (principalEigval hs hN hV)).toLinearMap
        (principalOrthogonal hs hs₁ hN hV) := by
  let L := shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg (principalEigval hs hN hV)
  have hLφ : L (principalEigfun hs hs₁ hN hV) = 0 := by
    have hmem : principalEigfun hs hs₁ hN hV ∈ LinearMap.ker L.toLinearMap := by
      rw [ker_shiftedSchrodingerOp_principalEigval hs hs₁ hN hV]
      exact Submodule.mem_span_singleton_self _
    exact hmem
  ext ℓ; constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨c, h, rfl⟩ := orthogonal_decomp_principalEigfun hs hs₁ hN hV u
    refine ⟨h.1, h.2, ?_⟩
    simp [L, map_add, map_smul, hLφ]
  · rintro ⟨h, -, rfl⟩; exact ⟨h, rfl⟩

/-- **Fredholm splitting part (3b)**: `range(shiftedSchrodingerOp μ₁) = {ℓ | ℓ φ₁ = 0}`. -/
theorem coe_range_shiftedSchrodingerOp (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    ((LinearMap.range
        (shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
          (principalEigval hs hN hV)).toLinearMap :
        Submodule ℝ
          (StrongDual ℝ (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg))) :
        Set (StrongDual ℝ (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg))) =
      {ℓ | ℓ (principalEigfun hs hs₁ hN hV) = 0} := by
  let L := shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg (principalEigval hs hN hV)
  let φ₁ := principalEigfun hs hs₁ hN hV
  have hLφ : L φ₁ = 0 := by
    have hmem : φ₁ ∈ LinearMap.ker L.toLinearMap := by
      rw [ker_shiftedSchrodingerOp_principalEigval hs hs₁ hN hV]
      exact Submodule.mem_span_singleton_self _
    exact hmem
  ext ℓ; simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl⟩
    rw [shiftedSchrodingerOp_symm]; exact DFunLike.congr_fun hLφ u
  · intro hℓ
    let hB := isCoercive_orthogFormCLM hs hs₁ hN hV
    let h : principalOrthogonal hs hs₁ hN hV :=
      hB.solutionOfFunctional (ℓ.comp (principalOrthogonal hs hs₁ hN hV).subtypeL)
    refine ⟨h.1, ContinuousLinearMap.ext fun v ↦ ?_⟩
    obtain ⟨c, k, rfl⟩ := orthogonal_decomp_principalEigfun hs hs₁ hN hV v
    have hk : L h.1 k.1 = ℓ k.1 := by
      have hsol := hB.apply_solutionOfFunctional_eq
        (ℓ.comp (principalOrthogonal hs hs₁ hN hV).subtypeL) k
      rwa [orthogFormCLM_apply] at hsol
    have hφ : L h.1 φ₁ = 0 := by
      rw [shiftedSchrodingerOp_symm]; exact DFunLike.congr_fun hLφ h.1
    rw [map_add, map_smul, map_add, map_smul, hφ, hℓ, hk]

/-- **Fredholm splitting part (3c)**: `Set.range (shiftedSchrodingerOp μ₁)` is closed in
`StrongDual ℝ ℋ`. -/
theorem isClosed_range_shiftedSchrodingerOp (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    IsClosed (Set.range (shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
      (principalEigval hs hN hV))) := by
  let L := shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg (principalEigval hs hN hV)
  have heq : Set.range L =
      (ContinuousLinearMap.apply ℝ ℝ (principalEigfun hs hs₁ hN hV)) ⁻¹' {0} := by
    have hcoe : Set.range L = (LinearMap.range L.toLinearMap : Set _) := rfl
    rw [hcoe, coe_range_shiftedSchrodingerOp hs hs₁ hN hV]
    ext ℓ; simp
  rw [heq]
  exact isClosed_singleton.preimage (ContinuousLinearMap.apply ℝ ℝ _).continuous

/-- **Fredholm splitting part (4a)**: `StrongDual ℝ ℋ ⧸ range(shiftedSchrodingerOp μ₁)` has
`ℝ`-dimension `1`. -/
theorem finrank_quotient_range_shiftedSchrodingerOp (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V) :
    Module.finrank ℝ
      (StrongDual ℝ (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) ⧸
        LinearMap.range
          (shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
            (principalEigval hs hN hV)).toLinearMap) = 1 := by
  let φ₁ := principalEigfun hs hs₁ hN hV
  let ev : StrongDual ℝ (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) →ₗ[ℝ]
      ℝ := (ContinuousLinearMap.apply ℝ ℝ φ₁).toLinearMap
  have hker : LinearMap.ker ev =
      LinearMap.range (shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg
        (principalEigval hs hN hV)).toLinearMap := by
    ext ℓ
    have hset := Set.ext_iff.mp (coe_range_shiftedSchrodingerOp hs hs₁ hN hV) ℓ
    simpa [ev, Set.mem_ofPred_eq] using hset.symm
  have hsurj : Function.Surjective ev := fun r ↦ by
    refine ⟨r • l2DualEmbed hs hN hV.aestronglyMeasurable hV.nonneg φ₁, ?_⟩
    change r * l2DualEmbed hs hN hV.aestronglyMeasurable hV.nonneg φ₁ φ₁ = r
    rw [l2DualEmbed_apply, real_inner_self_eq_norm_sq, norm_toL2_principalEigfun_sq, mul_one]
  rw [← hker, (ev.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]

/-- **Fredholm splitting part (4b)**: the augmented linearization
`(h, τ) ↦ shiftedSchrodingerOp μ₁ h - τ • l2DualEmbed φ₁` is a continuous linear isomorphism
`H₁ × ℝ ≃L[ℝ] StrongDual ℝ ℋ`. -/
def augmentedFredholmEquiv (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V) :
    (principalOrthogonal hs hs₁ hN hV × ℝ) ≃L[ℝ]
      StrongDual ℝ (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg) :=
  let H₁ := principalOrthogonal hs hs₁ hN hV
  let φ₁ := principalEigfun hs hs₁ hN hV
  let L := shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg (principalEigval hs hN hV)
  let e₀ := l2DualEmbed hs hN hV.aestronglyMeasurable hV.nonneg φ₁
  let hB := isCoercive_orthogFormCLM hs hs₁ hN hV
  let fwd : (H₁ × ℝ) →L[ℝ] StrongDual ℝ _ :=
    (L.comp H₁.subtypeL).comp (ContinuousLinearMap.fst ℝ H₁ ℝ) -
      (ContinuousLinearMap.snd ℝ H₁ ℝ).smulRight e₀
  let projDual : StrongDual ℝ _ →L[ℝ] StrongDual ℝ _ :=
    ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.apply ℝ ℝ φ₁).smulRight e₀
  let invH : StrongDual ℝ _ →L[ℝ] H₁ :=
    hB.solutionOfFunctional.comp
      (((ContinuousLinearMap.compL ℝ H₁ _ ℝ).flip H₁.subtypeL).comp projDual)
  let inv : StrongDual ℝ _ →L[ℝ] (H₁ × ℝ) :=
    invH.prod (-(ContinuousLinearMap.apply ℝ ℝ φ₁))
  have hLφ : L φ₁ = 0 := by
    have hmem : φ₁ ∈ LinearMap.ker L.toLinearMap := by
      rw [ker_shiftedSchrodingerOp_principalEigval hs hs₁ hN hV]
      exact Submodule.mem_span_singleton_self _
    exact hmem
  have he₀φ : e₀ φ₁ = 1 := by
    change l2DualEmbed hs hN hV.aestronglyMeasurable hV.nonneg φ₁ φ₁ = 1
    rw [l2DualEmbed_apply, real_inner_self_eq_norm_sq]
    exact norm_toL2_principalEigfun_sq hs hs₁ hN hV
  have he₀_orth : ∀ k : H₁, e₀ k.1 = 0 := fun k ↦ by
    change l2DualEmbed hs hN hV.aestronglyMeasurable hV.nonneg φ₁ k.1 = 0
    rw [l2DualEmbed_apply, real_inner_comm]
    exact (mem_principalOrthogonal_iff hs hs₁ hN hV).mp k.2
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun ⟨h, τ⟩ ↦ by
      have hfwd_φ : fwd (h, τ) φ₁ = -τ := by
        have hLhφ : L h.1 φ₁ = 0 := by
          rw [shiftedSchrodingerOp_symm]; exact DFunLike.congr_fun hLφ h.1
        change L h.1 φ₁ - τ * e₀ φ₁ = -τ
        rw [hLhφ, he₀φ]; ring
      refine Prod.ext ?_ (by change -(fwd (h, τ) φ₁) = τ; rw [hfwd_φ, neg_neg])
      refine (hB.eq_solutionOfFunctional fun k ↦ ?_).symm
      rw [orthogFormCLM_apply]
      change L h.1 k.1 = fwd (h, τ) k.1 - fwd (h, τ) φ₁ * e₀ k.1
      change L h.1 k.1 = (L h.1 k.1 - τ * e₀ k.1) - fwd (h, τ) φ₁ * e₀ k.1
      rw [he₀_orth k]; ring)
    (fun ℓ ↦ by
      ext v
      obtain ⟨c, k, rfl⟩ := orthogonal_decomp_principalEigfun hs hs₁ hN hV v
      have hk : L (invH ℓ).1 k.1 = ℓ k.1 - ℓ φ₁ * e₀ k.1 := by
        have hsol := hB.apply_solutionOfFunctional_eq ((projDual ℓ).comp H₁.subtypeL) k
        rw [orthogFormCLM_apply] at hsol
        exact hsol
      have hLhφ : L (invH ℓ).1 φ₁ = 0 := by
        rw [shiftedSchrodingerOp_symm]; exact DFunLike.congr_fun hLφ (invH ℓ).1
      change L (invH ℓ).1 (c • φ₁ + k.1) - (-ℓ φ₁) * e₀ (c • φ₁ + k.1) = ℓ (c • φ₁ + k.1)
      rw [map_add, map_smul, map_add, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, hLhφ, hk, he₀φ, he₀_orth k]
      ring)

@[simp]
theorem augmentedFredholmEquiv_apply (hs : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV : IsTrappingPotential V)
    (p : principalOrthogonal hs hs₁ hN hV × ℝ) :
    augmentedFredholmEquiv hs hs₁ hN hV p =
      shiftedSchrodingerOp hs hN hV.aestronglyMeasurable hV.nonneg (principalEigval hs hN hV) p.1.1
        - p.2 • l2DualEmbed hs hN hV.aestronglyMeasurable hV.nonneg
            (principalEigfun hs hs₁ hN hV) := by rfl

@[simp]
theorem augmentedFredholmEquiv_symm_snd (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) {V : E → ℝ} (hV : IsTrappingPotential V)
    (ℓ : StrongDual ℝ (InhomogWeightedFracSobolev hs hN hV.aestronglyMeasurable hV.nonneg)) :
    ((augmentedFredholmEquiv hs hs₁ hN hV).symm ℓ).2 =
      -ℓ (principalEigfun hs hs₁ hN hV) := by rfl

end SpectralAndFredholm

end InhomogWeightedFracSobolev

end TauCeti.RealFracSobolev
