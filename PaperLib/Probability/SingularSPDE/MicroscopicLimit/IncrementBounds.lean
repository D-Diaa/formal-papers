module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NoiseIncrements

/-!
# Duhamel Drift $L^{32}$ Spatial Increment Bounds for Microscopic Lattice SHE

Defines the Duhamel initial and drift terms for the upgraded microscopic lattice SHE, derives
rescaled weighted $\ell^1$ kernel difference bounds and $L^{32}$ product-Hölder helpers, and
proves an $L^{32}$ spatial increment bound for the Duhamel drift term.

## Main definitions

- `duhamelInitTerm`: Duhamel initial-condition heat propagation term.
- `duhamelDriftTerm`: Duhamel drift integral term.

## Main results

- `duhamel_decomp_of_upgraded`: Duhamel decomposition for an upgraded microscopic heat solution.
- `tsum_discreteHeatKernel_sub_space_rescaled_l1`: Rescaled weighted $\ell^1$ spatial kernel
  difference bound.
- `tsum_discreteHeatKernel_sub_time_rescaled_l1`: Rescaled weighted $\ell^1$ temporal kernel
  difference bound.
- `lintegral_rpow32_integral_tsum_le`: $L^{32}$ Hölder bound for weighted time-space integrals.
- `duhamelDriftTerm_space_lintegral_rpow32_le`: $L^{32}$ spatial increment bound for the Duhamel
  drift term.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section DuhamelTermsAndDriftBounds

/-- Duhamel initial-condition heat propagation term at microscopic time `τ ≥ a`:
`∑' y : ℤ, discreteHeatKernel α (τ - a) (x - y) * z y`. -/
noncomputable def duhamelInitTerm (α a τ : ℝ) (x : ℤ) (z : ℤ → ℝ) : ℝ :=
  ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (τ - a) (x - y) * z y

/-- Definitional formula for `duhamelInitTerm`. -/
lemma duhamelInitTerm_def (α a τ : ℝ) (x : ℤ) (z : ℤ → ℝ) :
    duhamelInitTerm α a τ x z =
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (τ - a) (x - y) * z y := rfl

/-- Duhamel drift integral term at microscopic time `τ ≥ a`:
`∫ u in a..τ, ∑' y : ℤ, discreteHeatKernel α (τ - u) (x - y) * d u y`. -/
noncomputable def duhamelDriftTerm (α a τ : ℝ) (x : ℤ) (d : ℝ → ℤ → ℝ) : ℝ :=
  ∫ u in a..τ, ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * d u y

/-- Definitional formula for `duhamelDriftTerm`. -/
lemma duhamelDriftTerm_def (α a τ : ℝ) (x : ℤ) (d : ℝ → ℤ → ℝ) :
    duhamelDriftTerm α a τ x d =
      ∫ u in a..τ,
        ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * d u y := rfl

/-- `duhamelInitTerm` vanishes identically when the initial profile is zero. -/
@[simp] lemma duhamelInitTerm_zero (α a τ : ℝ) (x : ℤ) :
    duhamelInitTerm α a τ x 0 = 0 := by
  simp [duhamelInitTerm_def]

/-- `duhamelDriftTerm` vanishes identically when the drift field is zero. -/
@[simp] lemma duhamelDriftTerm_zero (α a τ : ℝ) (x : ℤ) :
    duhamelDriftTerm α a τ x 0 = 0 := by
  simp [duhamelDriftTerm_def]

lemma summable_discreteHeatKernel_sub_exp {α τ b : ℝ} (hb : 0 ≤ b) {N : ℕ}
    (hN_pos : (0 : ℝ) < N) (x : ℤ) :
    Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (b * |(y : ℝ)| / (N : ℝ)) := by
  have hbase := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α τ
    (b / (N : ℝ))).comp_injective
      (show Function.Injective (fun y : ℤ ↦ x - y) from
        fun y₁ y₂ h ↦ by dsimp only at h; omega)
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg
    (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
    (fun y ↦ ?_) (hbase.mul_left (Real.exp (b * |(x : ℝ)| / (N : ℝ))))
  have htri : |(y : ℝ)| ≤ |((x - y : ℤ) : ℝ)| + |(x : ℝ)| := by
    have hyx : (y : ℝ) = (x : ℝ) - ((x - y : ℤ) : ℝ) := by push_cast; ring
    rw [hyx]; exact (abs_sub _ _).trans_eq (add_comm _ _)
  have hexp : Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
      Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
        Real.exp ((b / (N : ℝ)) * |((x - y : ℤ) : ℝ)|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left htri (div_nonneg hb hN_pos.le)
    linarith [show b * |(y : ℝ)| / (N : ℝ) = (b / (N : ℝ)) * |(y : ℝ)| by ring,
      show b * |(x : ℝ)| / (N : ℝ) + (b / (N : ℝ)) * |((x - y : ℤ) : ℝ)| =
        (b / (N : ℝ)) * (|((x - y : ℤ) : ℝ)| + |(x : ℝ)|) by ring]
  calc DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (b * |(y : ℝ)| / (N : ℝ))
      ≤ _ := mul_le_mul_of_nonneg_left hexp (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    _ = _ := by dsimp only [Function.comp_def]; ring

lemma duhamel_decomp_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {C₂ β₀ : ℝ} (hC₂ : 0 ≤ C₂) (hβ₀ : 0 ≤ β₀)
    (hZ_int2 : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
      Integrable (fun om ↦ |Z' τ x om| ^ 2) μ)
    (hZ_bd2 : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
      ∫ om, |Z' τ x om| ^ 2 ∂μ ≤ C₂ * Real.exp (2 * β₀ * |(x : ℝ)|)) :
    let M' := microscopicHeatMartingale α Z' D'
    ∀ᵐ om ∂μ, ∃ Cω : ℝ, 0 ≤ Cω ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
        |Z' τ x om| ≤ Cω * Real.exp ((β₀ + 1) * |(x : ℝ)|) ∧
        |D' τ x om| ≤ Cω * Real.exp ((β₀ + 1) * |(x : ℝ)|) ∧
        |M' τ x om| ≤ Cω * Real.exp ((β₀ + 1) * |(x : ℝ)|)) ∧
      (∀ a b τ : ℝ, 0 ≤ a → a ≤ τ → τ ≤ b →
          b ≤ (N : ℝ) ^ 2 * T → ∀ x : ℤ,
        Z' τ x om =
          duhamelInitTerm α a τ x (Z' a · om) +
          duhamelDriftTerm α a τ x (D' · · om) +
          duhamelNoiseTerm α a τ x (M' · · om)) := by
  intro M'
  filter_upwards [exists_ae_exp_growth_and_duhamel_of_upgraded hα hT hN hCD hCE hU hC₂ hβ₀
    hZ_int2 hZ_bd2] with om ⟨Cω, hCω, hbd, hduh⟩
  refine ⟨Cω, hCω, hbd, fun a b τ ha hat htb hb x ↦ ?_⟩
  rw [duhamelInitTerm_def, duhamelDriftTerm_def, duhamelNoiseTerm_def]
  have heq := hduh a b τ ha hat htb hb x
  linarith

lemma tsum_discreteHeatKernel_sub_space_rescaled_l1 {α T κ r : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hr0 : 0 ≤ r) (hrT : r ≤ T) {N : ℕ} (hN : 1 ≤ N) (x x' : ℤ) :
    let Csp : ℝ := 4 * (min 1 α) ^ (-(3 / 4 : ℝ))
    let Cexp5 : ℝ := 2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * T / 2)
    let C_l1 : ℝ := (19 + 2 * Cexp5) * Csp ^ (5 / 8 : ℝ) +
      2 * Cexp5 * (T + 1) ^ (15 / 32 : ℝ)
    let dX : ℝ := |(x' : ℝ) - (x : ℝ)| / (N : ℝ)
    Summable (fun y : ℤ ↦
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)| *
          Real.exp (κ * |(y : ℝ)| / (N : ℝ))) ∧
      (∑' y : ℤ,
          |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)| *
            Real.exp (κ * |(y : ℝ)| / (N : ℝ))) ≤
        C_l1 * dX ^ (1 / 4 : ℝ) * (r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ)) *
          (Real.exp ((5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))) := by
  intro Csp Cexp5 C_l1 dX
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let K : ℤ → ℝ := fun y ↦
    |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) -
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)|
  have hK_nn : ∀ y, 0 ≤ K y := fun _ ↦ abs_nonneg _
  have hK_le : ∀ y, K y ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) +
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) := fun y ↦ by
    dsimp only [K]
    have hp2 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r) (x' - y)
    have hp1 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r) (x - y)
    rw [abs_le]; constructor <;> linarith
  have hs_k : Summable fun y : ℤ ↦ K y * Real.exp (κ * |(y : ℝ)| / (N : ℝ)) := by
    have hx' :=
      summable_discreteHeatKernel_sub_exp (α := α) (τ := (N : ℝ) ^ 2 * r) hκ hN_pos x'
    have hx :=
      summable_discreteHeatKernel_sub_exp (α := α) (τ := (N : ℝ) ^ 2 * r) hκ hN_pos x
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hK_nn y) (Real.exp_pos _).le)
      (fun y ↦ ?_) (hx'.add hx)
    calc K y * Real.exp (κ * |(y : ℝ)| / (N : ℝ))
        ≤ (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) +
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) *
            Real.exp (κ * |(y : ℝ)| / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (hK_le y) (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨hs_k, ?_⟩
  let E_hi : ℝ := Real.exp ((5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
    Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))
  have hE_hi_pos : 0 < E_hi := by dsimp only [E_hi]; positivity
  have hsup := (tsum_sq_discreteHeatKernel_sub_space_rescaled_le hα hκ hr0 hrT hN x x').1
  let dr : ℝ := r + ((N : ℝ) ^ 2)⁻¹
  have hdr_pos : 0 < dr := by dsimp only [dr]; positivity
  let η : ℝ := Csp * dX ^ (1 / 2 : ℝ) * dr ^ (-(3 / 4 : ℝ))
  have hη_nn : 0 ≤ η := by dsimp only [η, Csp, dX]; positivity
  have hCexp5_nn : 0 ≤ Cexp5 := by dsimp only [Cexp5]; positivity
  let f : ℤ → ℝ := fun y ↦ K y / E_hi
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ div_nonneg (hK_nn y) hE_hi_pos.le
  have hE_hi_ge1 : 1 ≤ E_hi := by
    dsimp only [E_hi]
    have h1 : 1 ≤ Real.exp ((5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) :=
      Real.one_le_exp (by positivity)
    linarith [Real.exp_pos ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))]
  have hf_sup : ∀ y, f y ≤ η * (N : ℝ)⁻¹ := fun y ↦ by
    have hK_sup : K y ≤ η * (N : ℝ)⁻¹ := by
      have h1 : (N : ℝ) * K y ≤ η := hsup y
      calc K y = ((N : ℝ) * K y) * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']
        _ ≤ η * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hN_pos.le)
    calc f y = K y / E_hi := rfl
      _ ≤ K y := div_le_self (hK_nn y) hE_hi_ge1
      _ ≤ η * (N : ℝ)⁻¹ := hK_sup
  have h5_nn : 0 ≤ 5 * κ + 2 := by positivity
  have hx'5 := summable_discreteHeatKernel_sub_exp (α := α) (τ := (N : ℝ) ^ 2 * r)
    h5_nn hN_pos x'
  have hx5 := summable_discreteHeatKernel_sub_exp (α := α) (τ := (N : ℝ) ^ 2 * r)
    h5_nn hN_pos x
  have hsum_f5 : Summable
      fun y : ℤ ↦ f y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hf_nn y) (Real.exp_pos _).le)
      (fun y ↦ ?_) ((hx'5.add hx5).div_const E_hi)
    have h1 : K y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) ≤
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) := by
      have hexp := (Real.exp_pos ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))).le
      linarith [mul_le_mul_of_nonneg_right (hK_le y) hexp]
    calc f y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))
        = (K y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) / E_hi := by
            dsimp only [f]; ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hE_hi_pos.le
  have hts_x' := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr0 h5_nn hN x'
  have hts_x := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr0 h5_nn hN x
  have hCexp5_bd :
      2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * r / 2) ≤ Cexp5 := by
    dsimp only [Cexp5]; gcongr
  have htsum_f5 :
      (∑' y : ℤ, f y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) ≤ Cexp5 := by
    have hadd : (∑' y : ℤ, (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) / E_hi) ≤ Cexp5 := by
      rw [tsum_div_const, hx'5.tsum_add hx5]
      refine div_le_of_le_mul₀ hE_hi_pos.le hCexp5_nn ?_
      have h1 : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) ≤
          Cexp5 * Real.exp ((5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) :=
        hts_x'.trans (mul_le_mul_of_nonneg_right hCexp5_bd (Real.exp_pos _).le)
      have h2 : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) ≤
          Cexp5 * Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ)) :=
        hts_x.trans (mul_le_mul_of_nonneg_right hCexp5_bd (Real.exp_pos _).le)
      dsimp only [E_hi]; linarith
    refine (hsum_f5.tsum_le_tsum (fun y ↦ ?_) ((hx'5.add hx5).div_const E_hi)).trans hadd
    have h1 : K y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) ≤
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x' - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) := by
      have hexp := (Real.exp_pos ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))).le
      linarith [mul_le_mul_of_nonneg_right (hK_le y) hexp]
    calc f y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))
        = (K y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) / E_hi := by
            dsimp only [f]; ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hE_hi_pos.le
  have hwt := tsum_weighted_exp_of_sup_and_higher_exp hN hκ hη_nn hCexp5_nn hf_nn hf_sup
    hsum_f5 htsum_f5
  have heq_f : (∑' y : ℤ, K y * Real.exp (κ * |(y : ℝ)| / (N : ℝ))) =
      E_hi * ∑' y : ℤ, f y * Real.exp (κ * |(y : ℝ)| / (N : ℝ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    dsimp only [f]; field_simp [hE_hi_pos.ne']
  rw [heq_f]
  rcases le_or_gt dX 1 with hdX1 | hdX1
  · have hη_rp : η ^ (5 / 8 : ℝ) ≤
        Csp ^ (5 / 8 : ℝ) * dX ^ (1 / 4 : ℝ) * dr ^ (-(15 / 32 : ℝ)) := by
      dsimp only [η]
      rw [Real.mul_rpow (by dsimp only [Csp]; positivity) (Real.rpow_nonneg hdr_pos.le _),
        Real.mul_rpow (by dsimp only [Csp]; positivity) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by dsimp only [dX]; positivity), ← Real.rpow_mul hdr_pos.le]
      have h12 : (1 / 2 : ℝ) * (5 / 8 : ℝ) = 5 / 16 := by norm_num
      have h34 : -(3 / 4 : ℝ) * (5 / 8 : ℝ) = -(15 / 32 : ℝ) := by norm_num
      rw [h12, h34]
      have hdX_le : dX ^ (5 / 16 : ℝ) ≤ dX ^ (1 / 4 : ℝ) := by
        rcases eq_or_lt_of_le (show 0 ≤ dX by dsimp only [dX]; positivity) with hd0 | hd_pos
        · rw [← hd0]; norm_num
        · exact Real.rpow_le_rpow_of_exponent_ge hd_pos hdX1 (by norm_num)
      gcongr
    have hcoeff_le : (17 + 2 + Cexp5) * Csp ^ (5 / 8 : ℝ) ≤ C_l1 := by
      have hc2 : 0 ≤ 2 * Cexp5 * (T + 1) ^ (15 / 32 : ℝ) := by
        have hT1 : 0 ≤ T + 1 := by linarith
        positivity
      dsimp only [C_l1]
      have hle : 17 + 2 + Cexp5 ≤ 19 + 2 * Cexp5 := by linarith
      have hcsp_nn : 0 ≤ Csp ^ (5 / 8 : ℝ) :=
        Real.rpow_nonneg (by dsimp only [Csp]; positivity) _
      linarith [mul_le_mul_of_nonneg_right hle hcsp_nn]
    calc E_hi * ∑' y : ℤ, f y * Real.exp (κ * |(y : ℝ)| / (N : ℝ))
        ≤ E_hi * ((17 + 2 + Cexp5) * η ^ (5 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hwt.2 hE_hi_pos.le
      _ ≤ E_hi * ((17 + 2 + Cexp5) *
            (Csp ^ (5 / 8 : ℝ) * dX ^ (1 / 4 : ℝ) * dr ^ (-(15 / 32 : ℝ)))) := by gcongr
      _ = ((17 + 2 + Cexp5) * Csp ^ (5 / 8 : ℝ)) *
            dX ^ (1 / 4 : ℝ) * dr ^ (-(15 / 32 : ℝ)) * E_hi := by ring
      _ ≤ C_l1 * dX ^ (1 / 4 : ℝ) * dr ^ (-(15 / 32 : ℝ)) * E_hi := by gcongr
  · have hsum_fκ : (∑' y : ℤ, f y * Real.exp (κ * |(y : ℝ)| / (N : ℝ))) ≤ Cexp5 := by
      have hsum_le : (∑' y : ℤ, f y * Real.exp (κ * |(y : ℝ)| / (N : ℝ))) ≤
          ∑' y : ℤ, f y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) :=
        hwt.1.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
            hN_pos.le)) (hf_nn y)) hsum_f5
      exact hsum_le.trans htsum_f5
    have hdX_ge : 1 ≤ dX ^ (1 / 4 : ℝ) := Real.one_le_rpow hdX1.le (by norm_num)
    have hdr_le : dr ≤ T + 1 := by
      dsimp only [dr]
      have hinv : ((N : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      linarith
    have hT1_ge : 1 ≤ (T + 1) ^ (15 / 32 : ℝ) * dr ^ (-(15 / 32 : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ((T + 1) / dr) ^ (15 / 32 : ℝ) :=
        Real.one_le_rpow ((one_le_div hdr_pos).mpr hdr_le) (by norm_num)
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (inv_nonneg.mpr hdr_pos.le),
        Real.inv_rpow hdr_pos.le, ← Real.rpow_neg hdr_pos.le] at h1
      exact h1
    have hCexp5_le : Cexp5 ≤ C_l1 * dX ^ (1 / 4 : ℝ) * dr ^ (-(15 / 32 : ℝ)) := by
      have hc1 : 0 ≤ (19 + 2 * Cexp5) * Csp ^ (5 / 8 : ℝ) := by
        have : 0 ≤ Csp := by dsimp only [Csp]; positivity
        positivity
      have h2 : 2 * Cexp5 * (T + 1) ^ (15 / 32 : ℝ) ≤ C_l1 := by
        dsimp only [C_l1]; linarith
      calc Cexp5 ≤ 2 * Cexp5 := by linarith
        _ = 2 * Cexp5 * 1 * 1 := by ring
        _ ≤ 2 * Cexp5 * dX ^ (1 / 4 : ℝ) *
              ((T + 1) ^ (15 / 32 : ℝ) * dr ^ (-(15 / 32 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdX_ge (by positivity)) hT1_ge zero_le_one
              (by positivity)
        _ = (2 * Cexp5 * (T + 1) ^ (15 / 32 : ℝ)) *
              dX ^ (1 / 4 : ℝ) * dr ^ (-(15 / 32 : ℝ)) := by
            ring
        _ ≤ C_l1 * dX ^ (1 / 4 : ℝ) * dr ^ (-(15 / 32 : ℝ)) := by gcongr
    calc E_hi * ∑' y : ℤ, f y * Real.exp (κ * |(y : ℝ)| / (N : ℝ))
        ≤ E_hi * Cexp5 := mul_le_mul_of_nonneg_left hsum_fκ hE_hi_pos.le
      _ ≤ E_hi * (C_l1 * dX ^ (1 / 4 : ℝ) * dr ^ (-(15 / 32 : ℝ))) :=
          mul_le_mul_of_nonneg_left hCexp5_le hE_hi_pos.le
      _ = _ := by ring

lemma tsum_discreteHeatKernel_sub_time_rescaled_l1 {α T κ r₁ r₂ : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hr1 : 0 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ ≤ T)
    {N : ℕ} (hN : 1 ≤ N) (x : ℤ) :
    let Ctm : ℝ := 8 * α ^ (1 / 4 : ℝ) * (min 1 α) ^ (-(3 / 4 : ℝ))
    let Cexp5 : ℝ := 2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * T / 2)
    let C_l1 : ℝ := (19 + 2 * Cexp5) * Ctm ^ (5 / 8 : ℝ) * (max T 1) ^ (1 / 32 : ℝ)
    Summable (fun y : ℤ ↦
        |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) -
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y)| *
          Real.exp (κ * |(y : ℝ)| / (N : ℝ))) ∧
      (∑' y : ℤ,
          |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) -
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y)| *
            Real.exp (κ * |(y : ℝ)| / (N : ℝ))) ≤
        C_l1 * (r₂ - r₁) ^ (1 / 8 : ℝ) * (r₁ + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ)) *
          Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ)) := by
  intro Ctm Cexp5 C_l1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let K : ℤ → ℝ := fun y ↦
    |DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) -
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y)|
  have hK_nn : ∀ y, 0 ≤ K y := fun _ ↦ abs_nonneg _
  have hK_le : ∀ y, K y ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) +
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y) := fun y ↦ by
    dsimp only [K]
    have hp2 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r₂) (x - y)
    have hp1 := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r₁) (x - y)
    rw [abs_le]; constructor <;> linarith
  have hs_k : Summable fun y : ℤ ↦ K y * Real.exp (κ * |(y : ℝ)| / (N : ℝ)) := by
    have hx2 :=
      summable_discreteHeatKernel_sub_exp (α := α) (τ := (N : ℝ) ^ 2 * r₂) hκ hN_pos x
    have hx1 :=
      summable_discreteHeatKernel_sub_exp (α := α) (τ := (N : ℝ) ^ 2 * r₁) hκ hN_pos x
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hK_nn y) (Real.exp_pos _).le)
      (fun y ↦ ?_) (hx2.add hx1)
    calc K y * Real.exp (κ * |(y : ℝ)| / (N : ℝ))
        ≤ (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) +
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y)) *
            Real.exp (κ * |(y : ℝ)| / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (hK_le y) (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨hs_k, ?_⟩
  let E_hi : ℝ := Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))
  have hE_hi_pos : 0 < E_hi := Real.exp_pos _
  have hE_hi_ge1 : 1 ≤ E_hi := Real.one_le_exp (by positivity)
  have hsup := (tsum_sq_discreteHeatKernel_sub_time_rescaled_le hα hκ hr1 hr12 hr2 hN x).1
  let dt : ℝ := r₂ - r₁
  let dr : ℝ := r₁ + ((N : ℝ) ^ 2)⁻¹
  have hdt_nn : 0 ≤ dt := sub_nonneg.mpr hr12
  have hdr_pos : 0 < dr := by dsimp only [dr]; positivity
  let η : ℝ := Ctm * dt ^ (1 / 4 : ℝ) * dr ^ (-(3 / 4 : ℝ))
  have hη_nn : 0 ≤ η := by dsimp only [η, Ctm]; positivity
  have hCexp5_nn : 0 ≤ Cexp5 := by dsimp only [Cexp5]; positivity
  let f : ℤ → ℝ := fun y ↦ K y / E_hi
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ div_nonneg (hK_nn y) hE_hi_pos.le
  have hf_sup : ∀ y, f y ≤ η * (N : ℝ)⁻¹ := fun y ↦ by
    have hK_sup : K y ≤ η * (N : ℝ)⁻¹ := by
      have h1 : (N : ℝ) * K y ≤ η := hsup y
      calc K y = ((N : ℝ) * K y) * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']
        _ ≤ η * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hN_pos.le)
    exact (div_le_self (hK_nn y) hE_hi_ge1).trans hK_sup
  have h5_nn : 0 ≤ 5 * κ + 2 := by positivity
  have hx25 :=
    summable_discreteHeatKernel_sub_exp (α := α) (τ := (N : ℝ) ^ 2 * r₂) h5_nn hN_pos x
  have hx15 :=
    summable_discreteHeatKernel_sub_exp (α := α) (τ := (N : ℝ) ^ 2 * r₁) h5_nn hN_pos x
  have hsum_f5 : Summable
      fun y : ℤ ↦ f y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hf_nn y) (Real.exp_pos _).le)
      (fun y ↦ ?_) ((hx25.add hx15).div_const E_hi)
    have h1 : K y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) ≤
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) := by
      have hexp := (Real.exp_pos ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))).le
      linarith [mul_le_mul_of_nonneg_right (hK_le y) hexp]
    calc f y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))
        = (K y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) / E_hi := by
            dsimp only [f]; ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hE_hi_pos.le
  have hts2 := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα (hr1.trans hr12) h5_nn hN x
  have hts1 := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr1 h5_nn hN x
  have hC2_bd :
      2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * r₂ / 2) ≤ Cexp5 := by
    dsimp only [Cexp5]; gcongr
  have hC1_bd :
      2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * r₁ / 2) ≤ Cexp5 := by
    dsimp only [Cexp5]; gcongr; exact hr12.trans hr2
  have htsum_f5 :
      (∑' y : ℤ, f y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) ≤ 2 * Cexp5 := by
    have hadd : (∑' y : ℤ, (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) / E_hi) ≤ 2 * Cexp5 := by
      rw [tsum_div_const, hx25.tsum_add hx15]
      refine div_le_of_le_mul₀ hE_hi_pos.le (by positivity) ?_
      have h2 := hts2.trans (mul_le_mul_of_nonneg_right hC2_bd hE_hi_pos.le)
      have h1 := hts1.trans (mul_le_mul_of_nonneg_right hC1_bd hE_hi_pos.le)
      dsimp only [E_hi]; linarith
    refine (hsum_f5.tsum_le_tsum (fun y ↦ ?_) ((hx25.add hx15).div_const E_hi)).trans hadd
    have h1 : K y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) ≤
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₂) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) +
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r₁) (x - y) *
          Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ)) := by
      have hexp := (Real.exp_pos ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))).le
      linarith [mul_le_mul_of_nonneg_right (hK_le y) hexp]
    calc f y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))
        = (K y * Real.exp ((5 * κ + 2) * |(y : ℝ)| / (N : ℝ))) / E_hi := by
            dsimp only [f]; ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hE_hi_pos.le
  have hwt := tsum_weighted_exp_of_sup_and_higher_exp hN hκ hη_nn (by positivity) hf_nn hf_sup
    hsum_f5 htsum_f5
  have heq_f : (∑' y : ℤ, K y * Real.exp (κ * |(y : ℝ)| / (N : ℝ))) =
      E_hi * ∑' y : ℤ, f y * Real.exp (κ * |(y : ℝ)| / (N : ℝ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    dsimp only [f]; field_simp [hE_hi_pos.ne']
  have hη_rp : η ^ (5 / 8 : ℝ) ≤ Ctm ^ (5 / 8 : ℝ) * (max T 1) ^ (1 / 32 : ℝ) *
      dt ^ (1 / 8 : ℝ) * dr ^ (-(15 / 32 : ℝ)) := by
    dsimp only [η]
    rw [Real.mul_rpow (by dsimp only [Ctm]; positivity) (Real.rpow_nonneg hdr_pos.le _),
      Real.mul_rpow (by dsimp only [Ctm]; positivity) (Real.rpow_nonneg hdt_nn _),
      ← Real.rpow_mul hdt_nn, ← Real.rpow_mul hdr_pos.le]
    have h14 : (1 / 4 : ℝ) * (5 / 8 : ℝ) = 5 / 32 := by norm_num
    have h34 : -(3 / 4 : ℝ) * (5 / 8 : ℝ) = -(15 / 32 : ℝ) := by norm_num
    rw [h14, h34]
    have hdt_pow : dt ^ (5 / 32 : ℝ) ≤ (max T 1) ^ (1 / 32 : ℝ) * dt ^ (1 / 8 : ℝ) := by
      rcases eq_or_lt_of_le hdt_nn with hdt0 | hdt_pos
      · rw [← hdt0]; norm_num
      · have hsplit : (5 / 32 : ℝ) = 1 / 32 + 1 / 8 := by norm_num
        rw [hsplit, Real.rpow_add hdt_pos]
        have hdt_T : dt ≤ max T 1 :=
          (show dt ≤ T by dsimp only [dt]; linarith).trans (le_max_left _ _)
        gcongr
    calc Ctm ^ (5 / 8 : ℝ) * dt ^ (5 / 32 : ℝ) * dr ^ (-(15 / 32 : ℝ))
        ≤ Ctm ^ (5 / 8 : ℝ) * ((max T 1) ^ (1 / 32 : ℝ) * dt ^ (1 / 8 : ℝ)) *
            dr ^ (-(15 / 32 : ℝ)) := by gcongr
      _ = _ := by ring
  rw [heq_f]
  calc E_hi * ∑' y : ℤ, f y * Real.exp (κ * |(y : ℝ)| / (N : ℝ))
      ≤ E_hi * ((17 + 2 + 2 * Cexp5) * η ^ (5 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hwt.2 hE_hi_pos.le
    _ ≤ E_hi * ((17 + 2 + 2 * Cexp5) * (Ctm ^ (5 / 8 : ℝ) * (max T 1) ^ (1 / 32 : ℝ) *
          dt ^ (1 / 8 : ℝ) * dr ^ (-(15 / 32 : ℝ)))) := by gcongr
    _ = _ := by dsimp only [C_l1, dt, dr, E_hi]; ring

lemma integral_sub_add_rpow_neg_15_32_le {a τ δ : ℝ} (haτ : a ≤ τ) (hδ : 0 < δ) :
    ∫ r in a..τ, (τ - r + δ) ^ (-(15 / 32 : ℝ)) ≤ 3 * (τ - a) ^ (17 / 32 : ℝ) := by
  let F : ℝ → ℝ := fun r ↦ -(32 / 17 : ℝ) * (τ - r + δ) ^ (17 / 32 : ℝ)
  have hderiv :
      ∀ r ∈ uIcc a τ, HasDerivAt F ((τ - r + δ) ^ (-(15 / 32 : ℝ))) r := fun r hr ↦ by
    have hr_le : r ≤ τ := by rw [uIcc_of_le haτ] at hr; exact hr.2
    have hpos : 0 < τ - r + δ := by linarith
    have hlin : HasDerivAt (fun x ↦ τ - x + δ) (-1) r := by
      simpa using ((hasDerivAt_const r τ).sub (hasDerivAt_id r)).add_const δ
    have hrp := (Real.hasDerivAt_rpow_const (p := (17 / 32 : ℝ)) (Or.inl hpos.ne')).comp r hlin
    refine (hrp.const_mul (-(32 / 17 : ℝ))).congr_deriv ?_
    have hexp : (17 / 32 : ℝ) - 1 = -(15 / 32 : ℝ) := by norm_num
    rw [hexp]; ring
  have hint : IntervalIntegrable (fun r ↦ (τ - r + δ) ^ (-(15 / 32 : ℝ))) volume a τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le haτ]
    exact ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl (by linarith [hr.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [sub_self, zero_add]
  have hx_nn : 0 ≤ τ - a := sub_nonneg.mpr haτ
  have hsub_add :
      (τ - a + δ) ^ (17 / 32 : ℝ) - δ ^ (17 / 32 : ℝ) ≤ (τ - a) ^ (17 / 32 : ℝ) := by
    have hpow := Real.rpow_add_le_add_rpow hx_nn hδ.le
      (by norm_num) (by norm_num : (17 / 32 : ℝ) ≤ 1)
    linarith
  calc -(32 / 17 : ℝ) * δ ^ (17 / 32 : ℝ) - -(32 / 17 : ℝ) * (τ - a + δ) ^ (17 / 32 : ℝ)
      = (32 / 17 : ℝ) * ((τ - a + δ) ^ (17 / 32 : ℝ) - δ ^ (17 / 32 : ℝ)) := by ring
    _ ≤ (32 / 17 : ℝ) * (τ - a) ^ (17 / 32 : ℝ) := by gcongr
    _ ≤ 3 * (τ - a) ^ (17 / 32 : ℝ) := by gcongr; norm_num

end DuhamelTermsAndDriftBounds

section ProductHolderHelper

private lemma measurable_prod_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : ℤ → α → β) (hf : ∀ y : ℤ, Measurable (f y)) :
    Measurable fun p : α × ℤ ↦ f p.2 p.1 := by
  intro s hs
  have heq : (fun p : α × ℤ ↦ f p.2 p.1) ⁻¹' s = ⋃ y : ℤ, (f y ⁻¹' s) ×ˢ {y} := by
    ext ⟨a, y⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun y ↦ (hf y hs).prod (measurableSet_singleton y)

lemma lintegral_rpow32_integral_tsum_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {a₀ s K_W C_G : ℝ} (ha₀s : a₀ ≤ s)
    (hKW : 0 ≤ K_W) (_hCG : 0 ≤ C_G)
    (W : ℝ → ℤ → ℝ) (hW_m : ∀ y : ℤ, Measurable (fun r ↦ W r y))
    (G : ℝ → ℤ → Ω → ℝ)
    (hG_jm : ∀ y : ℤ, Measurable (fun p : Icc a₀ s × Ω ↦ G p.1.1 y p.2))
    (hW_int : (∫⁻ r in Ioc a₀ s, ∑' y : ℤ, ENNReal.ofReal (W r y)) ≤ ENNReal.ofReal K_W)
    (hG_bd : ∀ r ∈ Ioc a₀ s, ∀ y : ℤ,
      ∫⁻ om, ENNReal.ofReal (|G r y om| ^ 32) ∂μ ≤ ENNReal.ofReal C_G) :
    ∫⁻ om, (∫⁻ r in Ioc a₀ s, ∑' y : ℤ,
        ENNReal.ofReal (W r y) * ENNReal.ofReal |G r y om|) ^ (32 : ℝ) ∂μ ≤
      ENNReal.ofReal (K_W ^ 32 * C_G) := by
  let μIoc : Measure ℝ := volume.restrict (Ioc a₀ s)
  have hμIoc_fin : IsFiniteMeasure μIoc :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let ν : Measure (ℝ × ℤ) := μIoc.prod Measure.count
  let clamp : ℝ → Icc a₀ s := fun r ↦
    ⟨min s (max a₀ r), le_min ha₀s (le_max_left a₀ r), min_le_left s _⟩
  have hclamp : Measurable clamp := by
    have hc : Continuous clamp :=
      ((continuous_const (y := s)).min
        ((continuous_const (y := a₀)).max continuous_id)).subtype_mk _
    exact hc.measurable
  let W_e : ℝ × ℤ → ℝ≥0∞ := fun p ↦
    if p.1 ∈ Ioc a₀ s then ENNReal.ofReal (W p.1 p.2) else 0
  let G_e : Ω → ℝ × ℤ → ℝ≥0∞ := fun om p ↦
    if p.1 ∈ Ioc a₀ s then ENNReal.ofReal |G (clamp p.1).1 p.2 om| else 0
  have hW_e_m : Measurable W_e := by
    have h1 : Measurable (fun p : ℝ × ℤ ↦ ENNReal.ofReal (W p.1 p.2)) :=
      measurable_prod_int (fun y r ↦ ENNReal.ofReal (W r y)) fun y ↦
        ENNReal.measurable_ofReal.comp (hW_m y)
    exact h1.ite (measurableSet_Ioc.preimage measurable_fst) measurable_const
  have hG_e_jm : Measurable (fun q : Ω × (ℝ × ℤ) ↦ G_e q.1 q.2) := by
    have h1 : Measurable (fun q : Ω × (ℝ × ℤ) ↦
        ENNReal.ofReal |G (clamp q.2.1).1 q.2.2 q.1|) := by
      have hswap : Measurable (fun p : (Ω × ℝ) × ℤ ↦
          ENNReal.ofReal |G (clamp p.1.2).1 p.2 p.1.1|) :=
        measurable_prod_int (fun (y : ℤ) (q : Ω × ℝ) ↦
            ENNReal.ofReal |G (clamp q.2).1 y q.1|) fun y ↦
          (ENNReal.measurable_ofReal.comp ((hG_jm y).norm.comp
            ((hclamp.comp measurable_snd).prodMk measurable_fst)))
      exact hswap.comp (Measurable.prodMk (Measurable.prodMk measurable_fst
        (measurable_fst.comp measurable_snd)) (measurable_snd.comp measurable_snd))
    exact h1.ite (measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd)) measurable_const
  have hG_e_m : ∀ om, Measurable (G_e om) := fun om ↦ hG_e_jm.comp measurable_prodMk_left
  have hpq : Real.HolderConjugate (32 / 31 : ℝ) 32 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hpt_om : ∀ om,
      (∫⁻ r in Ioc a₀ s, ∑' y : ℤ, ENNReal.ofReal (W r y) * ENNReal.ofReal |G r y om|) ^
          (32 : ℝ) ≤
        (∫⁻ p, W_e p ∂ν) ^ (31 : ℝ) *
          (∫⁻ p, W_e p * G_e om p ^ (32 : ℝ) ∂ν) := fun om ↦ by
    have hprod : ∫⁻ p, W_e p * G_e om p ∂ν =
        ∫⁻ r, ∑' y : ℤ, W_e (r, y) * G_e om (r, y) ∂μIoc := by
      rw [MeasureTheory.lintegral_prod (fun p ↦ W_e p * G_e om p)
        (hW_e_m.mul (hG_e_m om)).aemeasurable]
      simp_rw [MeasureTheory.lintegral_count]
    have heq_int : (∫⁻ r in Ioc a₀ s, ∑' y : ℤ,
          ENNReal.ofReal (W r y) * ENNReal.ofReal |G r y om|) =
        ∫⁻ p, W_e p * G_e om p ∂ν := by
      rw [hprod]
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
      refine tsum_congr fun y ↦ ?_
      have hrc : clamp r = ⟨r, Ioc_subset_Icc_self hr⟩ := by
        ext; dsimp only [clamp]
        rw [max_eq_right hr.1.le, min_eq_right hr.2]
      simp only [W_e, G_e, hr, ↓reduceIte, hrc]
    rw [heq_int]
    have hsplit : (fun p : ℝ × ℤ ↦ W_e p * G_e om p) =
        fun p ↦ W_e p ^ (31 / 32 : ℝ) * (W_e p ^ (1 / 32 : ℝ) * G_e om p) := by
      ext p
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [hsplit]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
      (hW_e_m.pow_const (31 / 32 : ℝ)).aemeasurable
      ((hW_e_m.pow_const (1 / 32 : ℝ)).mul (hG_e_m om)).aemeasurable
    have hrpow := ENNReal.rpow_le_rpow hhold (by norm_num : (0 : ℝ) ≤ 32)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hrpow
    simp only [Pi.mul_apply] at hrpow
    have h1 :
        ((∫⁻ p, (W_e p ^ (31 / 32 : ℝ)) ^ (32 / 31 : ℝ) ∂ν) ^ (1 / (32 / 31 : ℝ))) ^
          (32 : ℝ) =
        (∫⁻ p, W_e p ∂ν) ^ (31 : ℝ) := by
      rw [← ENNReal.rpow_mul, show (1 / (32 / 31 : ℝ)) * 32 = 31 by norm_num]
      congr 1; refine lintegral_congr fun p ↦ ?_
      rw [← ENNReal.rpow_mul, show (31 / 32 : ℝ) * (32 / 31 : ℝ) = 1 by norm_num,
        ENNReal.rpow_one]
    have h2 :
        ((∫⁻ p, (W_e p ^ (1 / 32 : ℝ) * G_e om p) ^ (32 : ℝ) ∂ν) ^ (1 / (32 : ℝ))) ^
          (32 : ℝ) =
        ∫⁻ p, W_e p * G_e om p ^ (32 : ℝ) ∂ν := by
      rw [← ENNReal.rpow_mul, show (1 / (32 : ℝ)) * 32 = 1 by norm_num, ENNReal.rpow_one]
      refine lintegral_congr fun p ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 32 : ℝ) * 32 = 1 by norm_num, ENNReal.rpow_one]
    rw [h1, h2] at hrpow
    exact hrpow
  have hW_tot : ∫⁻ p, W_e p ∂ν ≤ ENNReal.ofReal K_W := by
    rw [MeasureTheory.lintegral_prod W_e hW_e_m.aemeasurable]
    simp_rw [MeasureTheory.lintegral_count]
    refine (lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
      refine tsum_congr fun y ↦ ?_
      simp only [W_e, hr, ↓reduceIte])).le.trans hW_int
  have hswap : ∫⁻ om, (∫⁻ p, W_e p * G_e om p ^ (32 : ℝ) ∂ν) ∂μ ≤
      ENNReal.ofReal K_W * ENNReal.ofReal C_G := by
    have hm : Measurable fun q : Ω × (ℝ × ℤ) ↦ W_e q.2 * G_e q.1 q.2 ^ (32 : ℝ) :=
      (hW_e_m.comp measurable_snd).mul (hG_e_jm.pow_const (32 : ℝ))
    rw [MeasureTheory.lintegral_lintegral_swap hm.aemeasurable]
    have hinner : ∀ p : ℝ × ℤ,
        (∫⁻ om, W_e p * G_e om p ^ (32 : ℝ) ∂μ) ≤
          W_e p * ENNReal.ofReal C_G := fun p ↦ by
      have hgm : Measurable (fun om ↦ G_e om p ^ (32 : ℝ)) :=
        (hG_e_jm.comp measurable_prodMk_right).pow_const (32 : ℝ)
      rw [lintegral_const_mul _ hgm]
      gcongr
      by_cases hp : p.1 ∈ Ioc a₀ s
      · have hrc : clamp p.1 = ⟨p.1, Ioc_subset_Icc_self hp⟩ := by
          ext; dsimp only [clamp]; rw [max_eq_right hp.1.le, min_eq_right hp.2]
        have hrew : (fun om ↦ G_e om p ^ (32 : ℝ)) =
            fun om ↦ ENNReal.ofReal (|G p.1 p.2 om| ^ 32) := by
          ext om
          dsimp only [G_e]
          simp only [hp, ↓reduceIte, hrc]
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
            show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hrew]
        exact hG_bd p.1 hp p.2
      · have hp' : ¬(a₀ < p.1 ∧ p.1 ≤ s) := hp
        simp [G_e, hp']
    calc ∫⁻ p, (∫⁻ om, W_e p * G_e om p ^ (32 : ℝ) ∂μ) ∂ν
        ≤ ∫⁻ p, W_e p * ENNReal.ofReal C_G ∂ν := lintegral_mono hinner
      _ = (∫⁻ p, W_e p ∂ν) * ENNReal.ofReal C_G :=
          lintegral_mul_const _ hW_e_m
      _ ≤ ENNReal.ofReal K_W * ENNReal.ofReal C_G := by gcongr
  have hmeas_rhs :
      Measurable (fun om ↦ ∫⁻ p, W_e p * G_e om p ^ (32 : ℝ) ∂ν) :=
    ((hW_e_m.comp measurable_snd).mul
      (hG_e_jm.pow_const (32 : ℝ))).lintegral_prod_right'
  calc ∫⁻ om, (∫⁻ r in Ioc a₀ s, ∑' y : ℤ,
          ENNReal.ofReal (W r y) * ENNReal.ofReal |G r y om|) ^ (32 : ℝ) ∂μ
      ≤ ∫⁻ om, (∫⁻ p, W_e p ∂ν) ^ (31 : ℝ) *
          (∫⁻ p, W_e p * G_e om p ^ (32 : ℝ) ∂ν) ∂μ := lintegral_mono hpt_om
    _ = (∫⁻ p, W_e p ∂ν) ^ (31 : ℝ) *
          ∫⁻ om, (∫⁻ p, W_e p * G_e om p ^ (32 : ℝ) ∂ν) ∂μ :=
        lintegral_const_mul _ hmeas_rhs
    _ ≤ ENNReal.ofReal K_W ^ (31 : ℝ) * (ENNReal.ofReal K_W * ENNReal.ofReal C_G) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hW_tot (by norm_num)) hswap
    _ = ENNReal.ofReal (K_W ^ 32 * C_G) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hKW (by norm_num : (0 : ℝ) ≤ 31),
          show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma lintegral_rpow32_tsum_count_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K_W C_G : ℝ} (hKW : 0 ≤ K_W) (_hCG : 0 ≤ C_G)
    (W : ℤ → ℝ) (G : ℤ → Ω → ℝ) (hG_m : ∀ w : ℤ, Measurable (G w))
    (hW_sum : (∑' w : ℤ, ENNReal.ofReal (W w)) ≤ ENNReal.ofReal K_W)
    (hG_sum : (∑' w : ℤ, ENNReal.ofReal (W w) *
        ∫⁻ om, ENNReal.ofReal (|G w om| ^ 32) ∂μ) ≤ ENNReal.ofReal C_G) :
    ∫⁻ om, (∑' w : ℤ, ENNReal.ofReal (W w) * ENNReal.ofReal |G w om|) ^ (32 : ℝ) ∂μ ≤
      ENNReal.ofReal (K_W ^ 31 * C_G) := by
  let ν : Measure ℤ := Measure.count
  let W_e : ℤ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (W w)
  let G_e : Ω → ℤ → ℝ≥0∞ := fun om w ↦ ENNReal.ofReal |G w om|
  have hW_e_m : Measurable W_e := measurable_of_countable W_e
  have hG_e_jm : Measurable (fun q : Ω × ℤ ↦ G_e q.1 q.2) :=
    measurable_prod_int (fun w om ↦ G_e om w)
      fun w ↦ ENNReal.measurable_ofReal.comp (hG_m w).norm
  have hG_e_m : ∀ om, Measurable (G_e om) := fun om ↦ measurable_of_countable (G_e om)
  have hpq : Real.HolderConjugate (32 / 31 : ℝ) 32 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hpt_om : ∀ om,
      (∑' w : ℤ, ENNReal.ofReal (W w) * ENNReal.ofReal |G w om|) ^ (32 : ℝ) ≤
        (∑' w : ℤ, W_e w) ^ (31 : ℝ) *
          ∑' w : ℤ, W_e w * G_e om w ^ (32 : ℝ) := fun om ↦ by
    have heq1 : (∑' w : ℤ, ENNReal.ofReal (W w) * ENNReal.ofReal |G w om|) =
        ∫⁻ w, W_e w ^ (31 / 32 : ℝ) * (W_e w ^ (1 / 32 : ℝ) * G_e om w) ∂ν := by
      rw [MeasureTheory.lintegral_count]
      refine tsum_congr fun w ↦ ?_
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num; rfl
    rw [heq1]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
      (hW_e_m.pow_const (31 / 32 : ℝ)).aemeasurable
      ((hW_e_m.pow_const (1 / 32 : ℝ)).mul (hG_e_m om)).aemeasurable
    have hrpow := ENNReal.rpow_le_rpow hhold (by norm_num : (0 : ℝ) ≤ 32)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hrpow
    simp only [Pi.mul_apply] at hrpow
    have h1 :
        ((∫⁻ w, (W_e w ^ (31 / 32 : ℝ)) ^ (32 / 31 : ℝ) ∂ν) ^ (1 / (32 / 31 : ℝ))) ^
          (32 : ℝ) =
        (∑' w : ℤ, W_e w) ^ (31 : ℝ) := by
      rw [← ENNReal.rpow_mul, show (1 / (32 / 31 : ℝ)) * 32 = 31 by norm_num,
        MeasureTheory.lintegral_count]
      congr 1; refine tsum_congr fun w ↦ ?_
      rw [← ENNReal.rpow_mul, show (31 / 32 : ℝ) * (32 / 31 : ℝ) = 1 by norm_num,
        ENNReal.rpow_one]
    have h2 :
        ((∫⁻ w, (W_e w ^ (1 / 32 : ℝ) * G_e om w) ^ (32 : ℝ) ∂ν) ^ (1 / (32 : ℝ))) ^
          (32 : ℝ) =
        ∑' w : ℤ, W_e w * G_e om w ^ (32 : ℝ) := by
      rw [← ENNReal.rpow_mul, show (1 / (32 : ℝ)) * 32 = 1 by norm_num, ENNReal.rpow_one,
        MeasureTheory.lintegral_count]
      refine tsum_congr fun w ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 32 : ℝ) * 32 = 1 by norm_num, ENNReal.rpow_one]
    rw [h1, h2] at hrpow
    exact hrpow
  have hswap :
      ∫⁻ om, (∑' w : ℤ, W_e w * G_e om w ^ (32 : ℝ)) ∂μ ≤ ENNReal.ofReal C_G := by
    have hm : ∀ w : ℤ, AEMeasurable (fun om ↦ W_e w * G_e om w ^ (32 : ℝ)) μ := fun w ↦
      ((hG_e_jm.comp measurable_prodMk_right).pow_const (32 : ℝ)).const_mul _ |>.aemeasurable
    rw [MeasureTheory.lintegral_tsum hm]
    refine (tsum_congr fun w ↦ ?_).le.trans hG_sum
    have hgm : Measurable (fun om ↦ G_e om w ^ (32 : ℝ)) :=
      (ENNReal.measurable_ofReal.comp (hG_m w).norm).pow_const (32 : ℝ)
    rw [lintegral_const_mul _ hgm]
    congr 1
    refine lintegral_congr fun om ↦ ?_
    dsimp only [G_e]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
      show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hmeas_sum : Measurable fun om ↦ ∑' w : ℤ, W_e w * G_e om w ^ (32 : ℝ) :=
    Measurable.tsum fun w ↦
      ((hG_e_jm.comp measurable_prodMk_right).pow_const (32 : ℝ)).const_mul _
  calc ∫⁻ om, (∑' w : ℤ, ENNReal.ofReal (W w) * ENNReal.ofReal |G w om|) ^ (32 : ℝ) ∂μ
      ≤ ∫⁻ om, (∑' w : ℤ, W_e w) ^ (31 : ℝ) *
          (∑' w : ℤ, W_e w * G_e om w ^ (32 : ℝ)) ∂μ := lintegral_mono hpt_om
    _ = (∑' w : ℤ, W_e w) ^ (31 : ℝ) *
          ∫⁻ om, (∑' w : ℤ, W_e w * G_e om w ^ (32 : ℝ)) ∂μ :=
        lintegral_const_mul _ hmeas_sum
    _ ≤ ENNReal.ofReal K_W ^ (31 : ℝ) * ENNReal.ofReal C_G :=
        mul_le_mul' (ENNReal.rpow_le_rpow hW_sum (by norm_num)) hswap
    _ = ENNReal.ofReal (K_W ^ 31 * C_G) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hKW (by norm_num : (0 : ℝ) ≤ 31),
          show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← ENNReal.ofReal_mul (by positivity)]

end ProductHolderHelper

section DriftTermBounds

lemma ennreal_ofReal_tsum_le {f : ℤ → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_sum : Summable f) :
    (∑' y : ℤ, ENNReal.ofReal (f y)) ≤ ENNReal.ofReal (∑' y : ℤ, f y) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hf_nn y]
  exact ENNReal.ofReal_le_ofReal (hf_sum.sum_le_tsum s fun y _ ↦ hf_nn y)

private lemma intervalIntegrable_D'_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (om : Ω) (y : ℤ) :
    IntervalIntegrable (fun u ↦ D' u y om) volume a b := by
  have hTN : 0 ≤ (N : ℝ) ^ 2 * T := ha.trans (hab.trans hb)
  have hlap_int : IntervalIntegrable
      (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y) volume 0 b := by
    have hcad : ∀ z : ℤ, IntervalIntegrable (fun u ↦ Z' u z om) volume 0 b := fun z ↦
      DiscreteHeat.intervalIntegrable_of_isCadlag (hU.Z'_cad om z)
        ⟨le_rfl, hTN⟩ ⟨ha.trans hab, hb⟩
    have hsum : IntervalIntegrable
        (fun u ↦ Z' u (y + 1) om + Z' u (y - 1) om - 2 * Z' u y om) volume 0 b :=
      ((hcad (y + 1)).add (hcad (y - 1))).sub ((hcad y).const_mul 2)
    exact (hsum.congr fun u _ ↦ by
      rw [DiscreteHeat.discreteLaplacian_def]).const_mul (α / 2)
  have hdr_tot := hU.drift_int om y b ⟨ha.trans hab, hb⟩
  have hD_0b : IntervalIntegrable (fun u ↦ D' u y om) volume 0 b :=
    (hdr_tot.sub hlap_int).congr fun u _ ↦ by ring
  exact hD_0b.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha)

private lemma continuousOn_discreteHeatKernel_sub_pt (α τ : ℝ) (z : ℤ) (a : ℝ) :
    ContinuousOn (fun u ↦ DiscreteHeat.discreteHeatKernel α (τ - u) z) (Icc a τ) :=
  (DiscreteHeat.continuousOn_discreteHeatKernel_Ici α z).comp
    (continuousOn_const.sub continuousOn_id) fun _ hu ↦ sub_nonneg.mpr hu.2

lemma intervalIntegrable_duhamelDriftTerm_integrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℝ) ^ 2 * T) (om : Ω)
    (hZ_bd : ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' u y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    IntervalIntegrable (fun u ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (b - u) (x - y) * D' u y om) volume a b := by
  obtain ⟨Cω, β, hCω, hβ, hZ⟩ := hZ_bd
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let f : ℤ → ℝ → ℝ := fun y u ↦
    DiscreteHeat.discreteHeatKernel α (b - u) (x - y) * D' u y om
  have hf_int : ∀ y : ℤ, IntervalIntegrable (f y) volume a b := fun y ↦ by
    refine (intervalIntegrable_D'_of_upgraded hU ha hab hb om y).continuousOn_mul ?_
    rw [uIcc_of_le hab]
    exact continuousOn_discreteHeatKernel_sub_pt α b (x - y) a
  let μIoc : Measure ℝ := volume.restrict (Ioc a b)
  have hμIoc_fin : IsFiniteMeasure μIoc :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let K₁ : ℝ := C_D * ((N : ℝ) ^ 2)⁻¹ * Cω * Real.exp (α * (b - a))
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hsum_k : Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α (b - a) (x - y) * Real.exp (β * |(y : ℝ)|) := by
    refine (summable_discreteHeatKernel_sub_exp (α := α) (τ := b - a)
      (mul_nonneg hN_pos.le hβ) hN_pos x).congr fun y ↦ ?_
    congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
  have hts_fin : (∑' y : ℤ, ∫⁻ u, ‖f y u‖ₑ ∂μIoc) ≠ ⊤ := by
    have hterm : ∀ y : ℤ, ∫⁻ u, ‖f y u‖ₑ ∂μIoc ≤
        ENNReal.ofReal ((b - a) * K₁ *
          (DiscreteHeat.discreteHeatKernel α (b - a) (x - y) *
            Real.exp (β * |(y : ℝ)|))) := fun y ↦ by
      have hbd_ae : ∀ᵐ u ∂μIoc, ‖f y u‖ₑ ≤
          ENNReal.ofReal (K₁ * (DiscreteHeat.discreteHeatKernel α (b - a) (x - y) *
            Real.exp (β * |(y : ℝ)|))) :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          have hu_TN : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
            ⟨ha.trans hu.1.le, hu.2.trans hb⟩
          have hp_le : DiscreteHeat.discreteHeatKernel α (b - u) (x - y) ≤
              Real.exp (α * (b - a)) * DiscreteHeat.discreteHeatKernel α (b - a) (x - y) := by
            have h1 := discreteHeatKernel_le_exp_mul hα (s₂ := b - a) (sub_nonneg.mpr hu.2)
              (by linarith [hu.1]) (x - y)
            have hexp : Real.exp (α * ((b - a) - (b - u))) ≤ Real.exp (α * (b - a)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hα.le)
            exact h1.trans (mul_le_mul_of_nonneg_right hexp
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
          have hD_le :
              |D' u y om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * (Cω * Real.exp (β * |(y : ℝ)|)) :=
            (hU.D'_bd om y u hu_TN).trans
              (mul_le_mul_of_nonneg_left (hZ u hu_TN y) (by positivity))
          rw [Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have hk_nn := DiscreteHeat.discreteHeatKernel_nonneg α (b - a) (x - y)
          have hD_rhs_nn : 0 ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * (Cω * Real.exp (β * |(y : ℝ)|)) :=
            mul_nonneg (by positivity) (mul_nonneg hCω (Real.exp_pos _).le)
          calc |f y u|
              = DiscreteHeat.discreteHeatKernel α (b - u) (x - y) * |D' u y om| := by
                dsimp only [f]; rw [abs_mul, abs_of_nonneg
                  (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
            _ ≤ (Real.exp (α * (b - a)) * DiscreteHeat.discreteHeatKernel α (b - a) (x - y)) *
                  (C_D * ((N : ℝ) ^ 2)⁻¹ * (Cω * Real.exp (β * |(y : ℝ)|))) :=
                mul_le_mul hp_le hD_le (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hk_nn)
            _ = K₁ * (DiscreteHeat.discreteHeatKernel α (b - a) (x - y) *
                  Real.exp (β * |(y : ℝ)|)) := by dsimp only [K₁]; ring
      refine (lintegral_mono_ae hbd_ae).trans_eq ?_
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, mul_comm,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
      congr 1; ring
    have hsum_le : (∑' y : ℤ, ∫⁻ u, ‖f y u‖ₑ ∂μIoc) ≤
        ENNReal.ofReal (∑' y : ℤ, (b - a) * K₁ *
          (DiscreteHeat.discreteHeatKernel α (b - a) (x - y) *
            Real.exp (β * |(y : ℝ)|))) := by
      refine (tsum_le_tsum hterm).trans (ennreal_ofReal_tsum_le
        (fun y ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hK₁)
          (mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))
        (hsum_k.mul_left ((b - a) * K₁)))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  have hpt_sum : ∀ u ∈ Ioc a b, Summable fun y : ℤ ↦ f y u := fun u hu ↦ by
    have hu_TN : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := ⟨ha.trans hu.1.le, hu.2.trans hb⟩
    have hbu_sum : Summable fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α (b - u) (x - y) * Real.exp (β * |(y : ℝ)|) := by
      refine (summable_discreteHeatKernel_sub_exp (α := α) (τ := b - u)
        (mul_nonneg hN_pos.le hβ) hN_pos x).congr fun y ↦ ?_
      congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
    refine Summable.of_norm_bounded
      (hbu_sum.mul_left (C_D * ((N : ℝ) ^ 2)⁻¹ * Cω)) fun y ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
    have hD_le := (hU.D'_bd om y u hu_TN).trans
      (mul_le_mul_of_nonneg_left (hZ u hu_TN y) (by positivity))
    exact (mul_le_mul_of_nonneg_left hD_le
      (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)).trans_eq (by ring)
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have hasm : AEStronglyMeasurable (fun u ↦ ∑' y : ℤ, f y u) μIoc := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun M : ℕ ↦ Finset.aestronglyMeasurable_sum (Finset.range M) fun n _ ↦
        (hf_int (e n)).1.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    rw [← e.tsum_eq (fun y ↦ f y u)]
    simpa only [Finset.sum_apply, Function.comp_apply] using
      ((hpt_sum u hu).comp_injective e.injective).hasSum.tendsto_sum_nat
  have hfin : HasFiniteIntegral (fun u ↦ ∑' y : ℤ, f y u) μIoc := by
    refine lt_of_le_of_lt (lintegral_mono_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_))
      (by
        rw [lintegral_tsum fun y ↦ (hf_int y).1.aestronglyMeasurable.eNorm]
        exact lt_top_iff_ne_top.mpr hts_fin)
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal
      (norm_tsum_le_tsum_norm (hpt_sum u hu).norm)).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hpt_sum u hu).norm]
    exact le_of_eq (tsum_congr fun y ↦ (Real.eNorm_eq_ofReal_abs _).symm)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ⟨hasm, hfin⟩

lemma measurable_discreteHeatKernel_time {α : ℝ} (hα : 0 < α) (z : ℤ) :
    Measurable (fun τ ↦ DiscreteHeat.discreteHeatKernel α τ z) := by
  have heq : (fun τ ↦ DiscreteHeat.discreteHeatKernel α τ z) =
      fun τ ↦ if 0 ≤ τ then DiscreteHeat.discreteHeatFourier α τ z else 0 := by
    ext τ
    by_cases hτ : 0 ≤ τ
    · simp [hτ, DiscreteHeat.discreteHeatKernel_eq_discreteHeatFourier hα hτ]
    · simp [hτ, DiscreteHeat.discreteHeatKernel_def]
  rw [heq]
  exact (DiscreteHeat.continuous_discreteHeatFourier α z).measurable.ite
    measurableSet_Ici measurable_const

lemma duhamelDrift_piece_ae_and_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (_hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ T)
    {κ C_32 K_W : ℝ} (_hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32) (hKW : 0 ≤ K_W)
    (K_u : ℝ → ℤ → ℝ)
    (hW_m : ∀ y : ℤ, Measurable (fun r ↦
      C_D * |K_u ((N : ℝ) ^ 2 * r) y| * Real.exp (κ * |(y : ℝ)| / (N : ℝ))))
    (hW_int : (∫⁻ r in Ioc c d, ∑' y : ℤ, ENNReal.ofReal
        (C_D * |K_u ((N : ℝ) ^ 2 * r) y| * Real.exp (κ * |(y : ℝ)| / (N : ℝ)))) ≤
      ENNReal.ofReal K_W)
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * c) ((N : ℝ) ^ 2 * d), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' u y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (hK_sum : ∀ r ∈ Ioc c d, ∀ β : ℝ, 0 ≤ β →
      Summable fun y : ℤ ↦ |K_u ((N : ℝ) ^ 2 * r) y| * Real.exp (β * |(y : ℝ)|))
    (hI_ae : ∀ᵐ om ∂μ, IntervalIntegrable
      (fun u ↦ ∑' y : ℤ, K_u u y * D' u y om) volume
      ((N : ℝ) ^ 2 * c) ((N : ℝ) ^ 2 * d)) :
    let W : ℝ → ℤ → ℝ := fun r y ↦
      C_D * |K_u ((N : ℝ) ^ 2 * r) y| * Real.exp (κ * |(y : ℝ)| / (N : ℝ))
    let G : ℝ → ℤ → Ω → ℝ := fun r y om ↦
      Real.exp (-κ * |(y : ℝ)| / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * r) y om
    let F : Ω → ℝ≥0∞ := fun om ↦
      ∫⁻ r in Ioc c d, ∑' y : ℤ, ENNReal.ofReal (W r y) * ENNReal.ofReal |G r y om|
    Measurable F ∧
      (∀ᵐ om ∂μ, ENNReal.ofReal
        |∫ u in ((N : ℝ) ^ 2 * c)..((N : ℝ) ^ 2 * d), ∑' y : ℤ, K_u u y * D' u y om| ≤
          F om) ∧
      ∫⁻ om, (F om) ^ (32 : ℝ) ∂μ ≤ ENNReal.ofReal (K_W ^ 32 * C_32) := by
  intro W G F
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hc0 : 0 ≤ (N : ℝ) ^ 2 * c := mul_nonneg hN2_pos.le hc
  have hcdN : (N : ℝ) ^ 2 * c ≤ (N : ℝ) ^ 2 * d := mul_le_mul_of_nonneg_left hcd hN2_pos.le
  have hdT : (N : ℝ) ^ 2 * d ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hd hN2_pos.le
  have hG_jm : ∀ y : ℤ, Measurable (fun p : Icc c d × Ω ↦ G p.1.1 y p.2) := fun y ↦ by
    have hj := jointMeasurable_Z'_of_upgraded hU hcdN hc0 hdT y
    let φ : Icc c d × Ω → Icc ((N : ℝ) ^ 2 * c) ((N : ℝ) ^ 2 * d) × Ω := fun p ↦
      (⟨(N : ℝ) ^ 2 * p.1.1, mul_le_mul_of_nonneg_left p.1.2.1 hN2_pos.le,
        mul_le_mul_of_nonneg_left p.1.2.2 hN2_pos.le⟩, p.2)
    have hφ_m : Measurable φ :=
      ((measurable_const.mul (continuous_subtype_val.measurable.comp
        measurable_fst)).subtype_mk).prodMk measurable_snd
    exact measurable_const.mul (hj.comp hφ_m)
  have hG_bd : ∀ r ∈ Ioc c d, ∀ y : ℤ,
      ∫⁻ om, ENNReal.ofReal (|G r y om| ^ 32) ∂μ ≤ ENNReal.ofReal C_32 := fun r hr y ↦ by
    have hur : (N : ℝ) ^ 2 * r ∈ Icc ((N : ℝ) ^ 2 * c) ((N : ℝ) ^ 2 * d) :=
      ⟨mul_le_mul_of_nonneg_left hr.1.le hN2_pos.le,
        mul_le_mul_of_nonneg_left hr.2 hN2_pos.le⟩
    have hZ := hZ_32 ((N : ℝ) ^ 2 * r) hur y
    have hrew : (fun om ↦ |G r y om| ^ 32) =
        fun om ↦ Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) *
          |Z' ((N : ℝ) ^ 2 * r) y om| ^ 32 := by
      ext om; dsimp only [G]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hint_G : Integrable (fun om ↦ |G r y om| ^ 32) μ := by
      rw [hrew]; exact hZ.1.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_G (.of_forall fun _ ↦ by positivity), hrew,
      integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcan :
        -(32 * κ * |(y : ℝ)| / (N : ℝ)) + 32 * κ * |(y : ℝ)| / (N : ℝ) = 0 := by ring
    calc Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) *
          ∫ om, |Z' ((N : ℝ) ^ 2 * r) y om| ^ 32 ∂μ
        ≤ Real.exp (-(32 * κ * |(y : ℝ)| / (N : ℝ))) *
            (C_32 * Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hZ.2 (Real.exp_pos _).le
      _ = C_32 := by rw [mul_left_comm, ← Real.exp_add, hcan, Real.exp_zero, mul_one]
  have hF_m : Measurable F := by
    have hcl : Measurable (fun q : ℝ × Ω ↦ ∑' y : ℤ,
        ENNReal.ofReal (W q.1 y) * ENNReal.ofReal |G (min d (max c q.1)) y q.2|) := by
      refine Measurable.tsum fun y ↦ ?_
      have h1 : Measurable (fun q : ℝ × Ω ↦ ENNReal.ofReal (W q.1 y)) :=
        (ENNReal.measurable_ofReal.comp (hW_m y)).comp measurable_fst
      have hclamp : Continuous (fun r : ℝ ↦ (⟨min d (max c r),
          le_min hcd (le_max_left c r), min_le_left d _⟩ : Icc c d)) :=
        ((continuous_const (y := d)).min
          ((continuous_const (y := c)).max continuous_id)).subtype_mk _
      have h2 : Measurable (fun q : ℝ × Ω ↦
          ENNReal.ofReal |G (min d (max c q.1)) y q.2|) :=
        ENNReal.measurable_ofReal.comp
          ((hG_jm y).norm.comp ((hclamp.measurable.comp measurable_fst).prodMk measurable_snd))
      exact h1.mul h2
    have hrew : F = fun om ↦ ∫⁻ r in Ioc c d, ∑' y : ℤ,
        ENNReal.ofReal (W r y) * ENNReal.ofReal |G (min d (max c r)) y om| := by
      ext om
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [max_eq_right hr.1.le, min_eq_right hr.2]
    rw [hrew]
    exact (hcl.comp measurable_swap).lintegral_prod_right'
  refine ⟨hF_m, ?_, lintegral_rpow32_integral_tsum_le hcd hKW hC32 W hW_m G hG_jm hW_int hG_bd⟩
  filter_upwards [hZ_ae, hI_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩ hii
  have hint_eq :
      (∫ u in ((N : ℝ) ^ 2 * c)..((N : ℝ) ^ 2 * d), ∑' y : ℤ, K_u u y * D' u y om) =
        ∫ r in c..d, (N : ℝ) ^ 2 *
          ∑' y : ℤ, K_u ((N : ℝ) ^ 2 * r) y * D' ((N : ℝ) ^ 2 * r) y om := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := c) (b := d)
      (fun u ↦ ∑' y : ℤ, K_u u y * D' u y om) hN2_pos.ne'
    rw [smul_eq_mul] at hcomp
    rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc,
      mul_inv_cancel₀ hN2_pos.ne', one_mul]
  have hii_r : IntervalIntegrable (fun r ↦ (N : ℝ) ^ 2 *
      ∑' y : ℤ, K_u ((N : ℝ) ^ 2 * r) y * D' ((N : ℝ) ^ 2 * r) y om) volume c d := by
    have hc_mul := hii.comp_mul_left (c := (N : ℝ) ^ 2)
    rw [mul_div_cancel_left₀ _ hN2_pos.ne', mul_div_cancel_left₀ _ hN2_pos.ne'] at hc_mul
    exact hc_mul.const_mul ((N : ℝ) ^ 2)
  have habs_int :
      |∫ u in ((N : ℝ) ^ 2 * c)..((N : ℝ) ^ 2 * d), ∑' y : ℤ, K_u u y * D' u y om| ≤
        ∫ r in c..d, |(N : ℝ) ^ 2 *
          ∑' y : ℤ, K_u ((N : ℝ) ^ 2 * r) y * D' ((N : ℝ) ^ 2 * r) y om| := by
    rw [hint_eq]; exact intervalIntegral.abs_integral_le_integral_abs hcd
  refine (ENNReal.ofReal_le_ofReal habs_int).trans ?_
  rw [intervalIntegral.integral_of_le hcd, ofReal_integral_eq_lintegral_ofReal hii_r.abs.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ abs_nonneg _)]
  refine setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun r hr ↦ ?_)
  have hur_TN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg hN2_pos.le (hc.trans hr.1.le),
      mul_le_mul_of_nonneg_left (hr.2.trans hd) hN2_pos.le⟩
  have hWg : ∀ y : ℤ, W r y * |G r y om| =
      C_D * |K_u ((N : ℝ) ^ 2 * r) y| * |Z' ((N : ℝ) ^ 2 * r) y om| := fun y ↦ by
    dsimp only [W, G]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc C_D * |K_u ((N : ℝ) ^ 2 * r) y| * Real.exp (κ * |(y : ℝ)| / (N : ℝ)) *
          (Real.exp (-κ * |(y : ℝ)| / (N : ℝ)) * |Z' ((N : ℝ) ^ 2 * r) y om|)
        = C_D * |K_u ((N : ℝ) ^ 2 * r) y| * (Real.exp (κ * |(y : ℝ)| / (N : ℝ)) *
              Real.exp (-κ * |(y : ℝ)| / (N : ℝ))) * |Z' ((N : ℝ) ^ 2 * r) y om| := by ring
      _ = _ := by
          rw [← Real.exp_add, show κ * |(y : ℝ)| / (N : ℝ) +
            -κ * |(y : ℝ)| / (N : ℝ) = 0 by ring, Real.exp_zero, mul_one]
  have hW_sum : Summable fun y : ℤ ↦ W r y * |G r y om| := by
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (by dsimp only [W]; positivity)
      (abs_nonneg _)) (fun y ↦ ?_) ((hK_sum r hr β hβ).mul_left (C_D * Cω))
    rw [hWg y]
    calc C_D * |K_u ((N : ℝ) ^ 2 * r) y| * |Z' ((N : ℝ) ^ 2 * r) y om|
        ≤ C_D * |K_u ((N : ℝ) ^ 2 * r) y| * (Cω * Real.exp (β * |(y : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (hZ _ hur_TN y) (by positivity)
      _ = _ := by ring
  have hterm_norm : Summable fun y : ℤ ↦
      ‖K_u ((N : ℝ) ^ 2 * r) y * D' ((N : ℝ) ^ 2 * r) y om‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
      (hW_sum.mul_left ((N : ℝ) ^ 2)⁻¹)
    rw [Real.norm_eq_abs, abs_mul]
    calc |K_u ((N : ℝ) ^ 2 * r) y| * |D' ((N : ℝ) ^ 2 * r) y om|
        ≤ |K_u ((N : ℝ) ^ 2 * r) y| *
            (C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' ((N : ℝ) ^ 2 * r) y om|) :=
          mul_le_mul_of_nonneg_left (hU.D'_bd om y ((N : ℝ) ^ 2 * r) hur_TN) (abs_nonneg _)
      _ = ((N : ℝ) ^ 2)⁻¹ * (W r y * |G r y om|) := by rw [hWg y]; ring
  have hreal_pt :
      |(N : ℝ) ^ 2 * ∑' y : ℤ, K_u ((N : ℝ) ^ 2 * r) y * D' ((N : ℝ) ^ 2 * r) y om| ≤
        ∑' y : ℤ, W r y * |G r y om| := by
    rw [abs_mul, abs_of_pos hN2_pos, ← Real.norm_eq_abs]
    have htri := norm_tsum_le_tsum_norm hterm_norm
    calc (N : ℝ) ^ 2 * ‖∑' y : ℤ, K_u ((N : ℝ) ^ 2 * r) y * D' ((N : ℝ) ^ 2 * r) y om‖
        ≤ (N : ℝ) ^ 2 *
            ∑' y : ℤ, ‖K_u ((N : ℝ) ^ 2 * r) y * D' ((N : ℝ) ^ 2 * r) y om‖ :=
          mul_le_mul_of_nonneg_left htri hN2_pos.le
      _ ≤ (N : ℝ) ^ 2 * ∑' y : ℤ, (((N : ℝ) ^ 2)⁻¹ * (W r y * |G r y om|)) := by
          refine mul_le_mul_of_nonneg_left (hterm_norm.tsum_le_tsum (fun y ↦ ?_)
            (hW_sum.mul_left _)) hN2_pos.le
          rw [Real.norm_eq_abs, abs_mul]
          calc |K_u ((N : ℝ) ^ 2 * r) y| * |D' ((N : ℝ) ^ 2 * r) y om|
              ≤ |K_u ((N : ℝ) ^ 2 * r) y| *
                  (C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' ((N : ℝ) ^ 2 * r) y om|) :=
                mul_le_mul_of_nonneg_left (hU.D'_bd om y ((N : ℝ) ^ 2 * r) hur_TN) (abs_nonneg _)
            _ = ((N : ℝ) ^ 2)⁻¹ * (W r y * |G r y om|) := by rw [hWg y]; ring
      _ = ∑' y : ℤ, W r y * |G r y om| := by
          rw [tsum_mul_left, ← mul_assoc, mul_inv_cancel₀ hN2_pos.ne', one_mul]
  refine (ENNReal.ofReal_le_ofReal hreal_pt).trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (by dsimp only [W]; positivity)
    (abs_nonneg _)) hW_sum]
  exact le_of_eq (tsum_congr fun y ↦ ENNReal.ofReal_mul (by dsimp only [W]; positivity))

lemma duhamelDriftTerm_space_lintegral_rpow32_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a₀ s : ℝ} (ha₀ : 0 ≤ a₀) (ha₀s : a₀ ≤ s) (hsT : s ≤ T)
    {κ C_32 : ℝ} (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' u y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (x x' : ℤ) :
    let a : ℝ := (N : ℝ) ^ 2 * a₀
    let b : ℝ := (N : ℝ) ^ 2 * s
    let Csp : ℝ := 4 * (min 1 α) ^ (-(3 / 4 : ℝ))
    let Cexp5 : ℝ := 2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * T / 2)
    let C_l1 : ℝ := (19 + 2 * Cexp5) * Csp ^ (5 / 8 : ℝ) +
      2 * Cexp5 * (T + 1) ^ (15 / 32 : ℝ)
    let A_dr : ℝ := (3 * C_D * C_l1) ^ 32 * T ^ 17 * C_32 * 2 ^ 32
    ∫⁻ om, ENNReal.ofReal
      (|duhamelDriftTerm α a b x' (D' · · om) -
        duhamelDriftTerm α a b x (D' · · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal
        (A_dr * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)))) := by
  intro a b Csp Cexp5 C_l1 A_dr
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have ha : 0 ≤ a := mul_nonneg hN2_pos.le ha₀
  have hab : a ≤ b := mul_le_mul_of_nonneg_left ha₀s hN2_pos.le
  have hb : b ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hsT hN2_pos.le
  let dX : ℝ := |(x' : ℝ) - (x : ℝ)| / (N : ℝ)
  let E_hi : ℝ := Real.exp ((5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
    Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))
  let K_u : ℝ → ℤ → ℝ := fun u y ↦
    DiscreteHeat.discreteHeatKernel α (b - u) (x' - y) -
      DiscreteHeat.discreteHeatKernel α (b - u) (x - y)
  let W : ℝ → ℤ → ℝ := fun r y ↦
    C_D * |K_u ((N : ℝ) ^ 2 * r) y| * Real.exp (κ * |(y : ℝ)| / (N : ℝ))
  let K_W : ℝ := 3 * C_D * C_l1 * dX ^ (1 / 4 : ℝ) * (s - a₀) ^ (17 / 32 : ℝ) * E_hi
  have hCsp_nn : 0 ≤ Csp := by dsimp only [Csp]; positivity
  have hCexp5_nn : 0 ≤ Cexp5 := by dsimp only [Cexp5]; positivity
  have hCl1_nn : 0 ≤ C_l1 := by dsimp only [C_l1]; positivity
  have hdX_nn : 0 ≤ dX := by dsimp only [dX]; positivity
  have hEhi_nn : 0 ≤ E_hi := by dsimp only [E_hi]; positivity
  have hsa_nn : 0 ≤ s - a₀ := sub_nonneg.mpr ha₀s
  have hKW_nn : 0 ≤ K_W := by dsimp only [K_W]; positivity
  have hW_m : ∀ y : ℤ, Measurable (fun r ↦ W r y) := fun y ↦ by
    have hk' := (measurable_discreteHeatKernel_time hα (x' - y)).comp (by fun_prop :
      Measurable fun r ↦ b - (N : ℝ) ^ 2 * r)
    have hk := (measurable_discreteHeatKernel_time hα (x - y)).comp (by fun_prop :
      Measurable fun r ↦ b - (N : ℝ) ^ 2 * r)
    exact ((hk'.sub hk).norm.const_mul C_D).mul measurable_const
  have hW_int :
      (∫⁻ r in Ioc a₀ s, ∑' y : ℤ, ENNReal.ofReal (W r y)) ≤ ENNReal.ofReal K_W := by
    have hpt_r : ∀ r ∈ Ioc a₀ s,
        (∑' y : ℤ, ENNReal.ofReal (W r y)) ≤
          ENNReal.ofReal (C_D * C_l1 * dX ^ (1 / 4 : ℝ) * E_hi *
            (s - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ))) := fun r hr ↦ by
      have hsr0 : 0 ≤ s - r := sub_nonneg.mpr hr.2
      have hsrT : s - r ≤ T := by linarith [hr.1]
      have hl1 := tsum_discreteHeatKernel_sub_space_rescaled_l1 (κ := κ) hα hκ hsr0 hsrT hN x x'
      have hW_eq : ∀ y : ℤ, W r y = C_D *
          (|DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * (s - r)) (x' - y) -
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * (s - r)) (x - y)| *
            Real.exp (κ * |(y : ℝ)| / (N : ℝ))) := fun y ↦ by
        dsimp only [W, K_u, b]
        rw [show (N : ℝ) ^ 2 * s - (N : ℝ) ^ 2 * r = (N : ℝ) ^ 2 * (s - r) by ring, mul_assoc]
      have hW_nn : ∀ y : ℤ, 0 ≤ W r y := fun y ↦ by dsimp only [W]; positivity
      have hW_sum : Summable fun y : ℤ ↦ W r y := by
        simpa only [hW_eq] using hl1.1.mul_left C_D
      refine (ennreal_ofReal_tsum_le hW_nn hW_sum).trans (ENNReal.ofReal_le_ofReal ?_)
      simp_rw [hW_eq, tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left hl1.2 hCD).trans_eq (by
        dsimp only [dX, E_hi, C_l1, Cexp5, Csp]; ring)
    have hint_g : IntegrableOn
        (fun r ↦ C_D * C_l1 * dX ^ (1 / 4 : ℝ) * E_hi *
          (s - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ))) (Ioc a₀ s) volume := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      exact ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const (by fun_prop)
        fun r hr ↦ Or.inl (by
          have : 0 < ((N : ℝ) ^ 2)⁻¹ := inv_pos.mpr hN2_pos
          linarith [hr.2]))
    have hgnn : ∀ r ∈ Ioc a₀ s, 0 ≤ C_D * C_l1 * dX ^ (1 / 4 : ℝ) * E_hi *
        (s - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ)) := fun r hr ↦ by
      have : 0 ≤ s - r := sub_nonneg.mpr hr.2
      positivity
    refine (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall hpt_r)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      (ae_restrict_of_forall_mem measurableSet_Ioc hgnn),
      ← intervalIntegral.integral_of_le ha₀s, intervalIntegral.integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hftc :=
      integral_sub_add_rpow_neg_15_32_le (a := a₀) (τ := s) ha₀s (inv_pos.mpr hN2_pos)
    calc (C_D * C_l1 * dX ^ (1 / 4 : ℝ) * E_hi) *
          ∫ r in a₀..s, (s - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ))
        ≤ (C_D * C_l1 * dX ^ (1 / 4 : ℝ) * E_hi) *
            (3 * (s - a₀) ^ (17 / 32 : ℝ)) := by gcongr
      _ = K_W := by dsimp only [K_W]; ring
  have hK_sum : ∀ r ∈ Ioc a₀ s, ∀ β : ℝ, 0 ≤ β →
      Summable fun y : ℤ ↦ |K_u ((N : ℝ) ^ 2 * r) y| * Real.exp (β * |(y : ℝ)|) :=
    fun r _ β hβ ↦ by
      have hk1 : Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α (b - (N : ℝ) ^ 2 * r) (x' - y) *
            Real.exp (β * |(y : ℝ)|) := by
        refine (summable_discreteHeatKernel_sub_exp (α := α)
          (τ := b - (N : ℝ) ^ 2 * r) (mul_nonneg hN_pos.le hβ) hN_pos x').congr fun y ↦ ?_
        congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
      have hk2 : Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α (b - (N : ℝ) ^ 2 * r) (x - y) *
            Real.exp (β * |(y : ℝ)|) := by
        refine (summable_discreteHeatKernel_sub_exp (α := α)
          (τ := b - (N : ℝ) ^ 2 * r) (mul_nonneg hN_pos.le hβ) hN_pos x).congr fun y ↦ ?_
        congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ ?_) (hk1.add hk2)
      have h1 := DiscreteHeat.discreteHeatKernel_nonneg α (b - (N : ℝ) ^ 2 * r) (x' - y)
      have h2 := DiscreteHeat.discreteHeatKernel_nonneg α (b - (N : ℝ) ^ 2 * r) (x - y)
      have habs : |K_u ((N : ℝ) ^ 2 * r) y| ≤
          DiscreteHeat.discreteHeatKernel α (b - (N : ℝ) ^ 2 * r) (x' - y) +
            DiscreteHeat.discreteHeatKernel α (b - (N : ℝ) ^ 2 * r) (x - y) := by
        dsimp only [K_u]; rw [abs_le]; constructor <;> linarith
      calc |K_u ((N : ℝ) ^ 2 * r) y| * Real.exp (β * |(y : ℝ)|)
          ≤ (DiscreteHeat.discreteHeatKernel α (b - (N : ℝ) ^ 2 * r) (x' - y) +
              DiscreteHeat.discreteHeatKernel α (b - (N : ℝ) ^ 2 * r) (x - y)) *
              Real.exp (β * |(y : ℝ)|) := mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
        _ = _ := by ring
  have hI_ae : ∀ᵐ om ∂μ, IntervalIntegrable
      (fun u ↦ ∑' y : ℤ, K_u u y * D' u y om) volume a b := by
    filter_upwards [hZ_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩
    have hii' := intervalIntegrable_duhamelDriftTerm_integrand hα hN hCD hU ha hab hb om
      ⟨Cω, β, hCω, hβ, hZ⟩ x'
    have hii := intervalIntegrable_duhamelDriftTerm_integrand hα hN hCD hU ha hab hb om
      ⟨Cω, β, hCω, hβ, hZ⟩ x
    refine (hii'.sub hii).congr fun u hu ↦ ?_
    rw [uIoc_of_le hab] at hu
    have hu_TN : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := ⟨ha.trans hu.1.le, hu.2.trans hb⟩
    have hs_sub : ∀ z : ℤ, Summable fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α (b - u) (z - y) * D' u y om := fun z ↦ by
      have hbase : Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α (b - u) (z - y) * Real.exp (β * |(y : ℝ)|) := by
        refine (summable_discreteHeatKernel_sub_exp (α := α) (τ := b - u)
          (mul_nonneg hN_pos.le hβ) hN_pos z).congr fun y ↦ ?_
        congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
      refine Summable.of_norm_bounded
        (hbase.mul_left (C_D * ((N : ℝ) ^ 2)⁻¹ * Cω)) fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      have hD_le := (hU.D'_bd om y u hu_TN).trans
        (mul_le_mul_of_nonneg_left (hZ u hu_TN y) (by positivity))
      calc DiscreteHeat.discreteHeatKernel α (b - u) (z - y) * |D' u y om|
          ≤ DiscreteHeat.discreteHeatKernel α (b - u) (z - y) *
              (C_D * ((N : ℝ) ^ 2)⁻¹ * (Cω * Real.exp (β * |(y : ℝ)|))) :=
            mul_le_mul_of_nonneg_left hD_le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ = _ := by ring
    rw [← (hs_sub x').tsum_sub (hs_sub x)]
    exact tsum_congr fun y ↦ by dsimp only [K_u]; ring
  obtain ⟨_, hF_ae, hF_lin⟩ := duhamelDrift_piece_ae_and_lintegral hT hN hCD hU ha₀ ha₀s hsT
    hκ hC32 hKW_nn K_u hW_m hW_int hZ_32 hZ_ae hK_sum hI_ae
  have hae_pt : ∀ᵐ om ∂μ,
      ENNReal.ofReal
          (|duhamelDriftTerm α a b x' (D' · · om) -
            duhamelDriftTerm α a b x (D' · · om)| ^ 32) ≤
        (∫⁻ r in Ioc a₀ s, ∑' y : ℤ, ENNReal.ofReal (W r y) *
          ENNReal.ofReal |Real.exp (-κ * |(y : ℝ)| / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * r) y om|) ^
          (32 : ℝ) := by
    filter_upwards [hZ_ae, hF_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩ hF_om
    have hii' := intervalIntegrable_duhamelDriftTerm_integrand hα hN hCD hU ha hab hb om
      ⟨Cω, β, hCω, hβ, hZ⟩ x'
    have hii := intervalIntegrable_duhamelDriftTerm_integrand hα hN hCD hU ha hab hb om
      ⟨Cω, β, hCω, hβ, hZ⟩ x
    have hdiff_eq :
        duhamelDriftTerm α a b x' (D' · · om) - duhamelDriftTerm α a b x (D' · · om) =
          ∫ u in a..b, ∑' y : ℤ, K_u u y * D' u y om := by
      rw [duhamelDriftTerm_def, duhamelDriftTerm_def, ← intervalIntegral.integral_sub hii' hii]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hab] at hu
      have hu_TN : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := ⟨ha.trans hu.1, hu.2.trans hb⟩
      have hs_sub : ∀ z : ℤ, Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α (b - u) (z - y) * D' u y om := fun z ↦ by
        have hbase : Summable fun y : ℤ ↦
            DiscreteHeat.discreteHeatKernel α (b - u) (z - y) * Real.exp (β * |(y : ℝ)|) := by
          refine (summable_discreteHeatKernel_sub_exp (α := α) (τ := b - u)
            (mul_nonneg hN_pos.le hβ) hN_pos z).congr fun y ↦ ?_
          congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'
        refine Summable.of_norm_bounded
          (hbase.mul_left (C_D * ((N : ℝ) ^ 2)⁻¹ * Cω)) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
        have hD_le := (hU.D'_bd om y u hu_TN).trans
          (mul_le_mul_of_nonneg_left (hZ u hu_TN y) (by positivity))
        calc DiscreteHeat.discreteHeatKernel α (b - u) (z - y) * |D' u y om|
            ≤ DiscreteHeat.discreteHeatKernel α (b - u) (z - y) *
                (C_D * ((N : ℝ) ^ 2)⁻¹ * (Cω * Real.exp (β * |(y : ℝ)|))) :=
              mul_le_mul_of_nonneg_left hD_le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          _ = _ := by ring
      rw [← (hs_sub x').tsum_sub (hs_sub x)]
      exact tsum_congr fun y ↦ by dsimp only [K_u]; ring
    rw [hdiff_eq]
    have hrpow := ENNReal.rpow_le_rpow hF_om (by norm_num : (0 : ℝ) ≤ 32)
    rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
      show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrpow
  refine (lintegral_mono_ae hae_pt).trans (hF_lin.trans (ENNReal.ofReal_le_ofReal ?_))
  have hdX_pow : (dX ^ (1 / 4 : ℝ)) ^ 32 = dX ^ 8 := by
    rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul hdX_nn]
    norm_num
  have hsa_pow : ((s - a₀) ^ (17 / 32 : ℝ)) ^ 32 ≤ T ^ 17 := by
    rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul hsa_nn]
    have heq : (17 / 32 : ℝ) * ((32 : ℕ) : ℝ) = ((17 : ℕ) : ℝ) := by norm_num
    rw [heq, Real.rpow_natCast]
    exact pow_le_pow_left₀ hsa_nn (by linarith) 17
  have hEhi_pow : E_hi ^ 32 ≤ 2 ^ 32 *
      (Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) := by
    let e₁ : ℝ := Real.exp ((5 * κ + 2) * |(x' : ℝ)| / (N : ℝ))
    let e₂ : ℝ := Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))
    have htri : E_hi ≤ 2 * max e₁ e₂ := by
      dsimp only [E_hi, e₁, e₂]
      linarith [le_max_left e₁ e₂, le_max_right e₁ e₂]
    have hpow : E_hi ^ 32 ≤ (2 * max e₁ e₂) ^ 32 := pow_le_pow_left₀ hEhi_nn htri 32
    have hmax : (max e₁ e₂) ^ 32 ≤ e₁ ^ 32 + e₂ ^ 32 := by
      rcases max_cases e₁ e₂ with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; linarith [pow_nonneg (by dsimp only [e₂]; positivity : 0 ≤ e₂) 32]
      · rw [hm]; linarith [pow_nonneg (by dsimp only [e₁]; positivity : 0 ≤ e₁) 32]
    have he1_eq : e₁ ^ 32 = Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) := by
      dsimp only [e₁]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he2_eq : e₂ ^ 32 = Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) := by
      dsimp only [e₂]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc E_hi ^ 32 ≤ (2 * max e₁ e₂) ^ 32 := hpow
      _ = 2 ^ 32 * (max e₁ e₂) ^ 32 := mul_pow _ _ 32
      _ ≤ 2 ^ 32 * (e₁ ^ 32 + e₂ ^ 32) := mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = _ := by rw [he1_eq, he2_eq]
  have hKW32 : K_W ^ 32 ≤ (3 * C_D * C_l1) ^ 32 * dX ^ 8 * T ^ 17 *
      (2 ^ 32 * (Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)))) := by
    have hKW_eq : K_W ^ 32 = (3 * C_D * C_l1) ^ 32 * (dX ^ (1 / 4 : ℝ)) ^ 32 *
        ((s - a₀) ^ (17 / 32 : ℝ)) ^ 32 * E_hi ^ 32 := by
      dsimp only [K_W]
      simp only [mul_pow]
    rw [hKW_eq, hdX_pow]
    gcongr
  have htot : K_W ^ 32 * C_32 ≤ ((3 * C_D * C_l1) ^ 32 * dX ^ 8 * T ^ 17 *
      (2 ^ 32 * (Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))))) * C_32 := by gcongr
  refine htot.trans_eq ?_
  change _ = A_dr * dX ^ 8 * _
  dsimp only [A_dr]
  ac_rfl

end DriftTermBounds

end ProbabilityTheory.MicroscopicLimit
