module

public import PaperLib.Probability.VariationalSPDE.GalerkinEnergy
public import PaperLib.Probability.VariationalSPDE.GalerkinPicard

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Untruncated Mollified Galerkin SDE Solutions via Radial Cutoffs and Localization

Constructs global strong continuous `L^2`-supremum solutions `(X^m, I^m)` on the finite-dimensional
Galerkin Hilbert subspace `galerkinHilbert ι d n` for the untruncated mollified Galerkin SDE
`(regMollDrift, regMollDiff)` with uniform-in-`m` energy, `L^p(V)`, `L^q(V*)`, and Hilbert–Schmidt
diffusion bounds.

## Main declarations

* `ProbabilityTheory.exists_galerkin_mollified_solution`: for each fixed Galerkin level `n` and
  initial datum `X₀ ∈ L^2(ℱ 0; H)`, constructs for every mollification index `m : ℕ` a strong
  continuous `L^2`-supremum solution `(X^m, I^m)` on `H_n` starting from `P_n X₀`, with
  uniform-in-`m` bounds on `E[sup_{t ≤ T} ‖X^m t‖^2]`, `E[∫_0^T ‖j_n(X^m s)‖^p ds]`,
  `E[∫_0^T ‖b̂_m(X^m s)‖^q ds]`, and `E[∫_0^T ‖σ̂_m(X^m s)‖_HS^2 ds]`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology ProbabilityTheory

namespace ProbabilityTheory

section GalerkinTruncated

private lemma sSup_norm_image_Iic_nonneg {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (f : ℝ≥0 → E) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma setIntegral_Icc_const_one (T : ℝ≥0) :
    ∫ _ in Icc (0 : ℝ) (T : ℝ), (1 : ℝ) = (T : ℝ) := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]

variable {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence of untruncated mollified Galerkin SDE solutions** on `H_n = galerkinHilbert ι d n`
with **uniform-in-`m`** a priori bounds in `S^2(H_n)`, `L^p(V)`, `L^q(H_n)`, and `L^2(HS)`. -/
theorem exists_galerkin_mollified_solution
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ (CS2 CV Cq Cσ : ℝ), 0 ≤ CS2 ∧ 0 ≤ CV ∧ 0 ≤ Cq ∧ 0 ≤ Cσ ∧
      ∀ m : ℕ, ∃ (X I : ℝ≥0 → Ω → galerkinHilbert ι d n),
        HasContinuousSupMoment ℱ P T 2 X ∧
        IsStronglyProgressiveOn ℱ T
          (fun s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f m s ω (X s ω)) ∧
        IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s ω ↦ regMollDiff e ι hadm.injective_embed d n B f m s ω (X s ω)) I ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
          regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω))
          (Icc (0 : ℝ) T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          |⟪regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω),
            X s.toNNReal ω⟫_ℝ|) P ∧
        (∀ᵐ ω ∂P, ∀ t ≤ T,
          X t ω = (galerkinHilbert ι d n).orthogonalProjectionOnto (X₀ ω) +
            (∫ s in Icc (0 : ℝ) t,
              regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)) +
            I t ω) ∧
        (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 ∂P ≤ CS2) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
          ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) P ∧
        (∫ ω, (∫ s in Icc (0 : ℝ) T,
          ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) ∂P ≤ CV) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
          ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)‖ ^
            (p / (p - 1))) (Icc (0 : ℝ) T)) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)‖ ^
            (p / (p - 1))) P ∧
        (∫ ω, (∫ s in Icc (0 : ℝ) T,
          ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)‖ ^
            (p / (p - 1))) ∂P ≤ Cq) ∧
        (∫ ω, (∫ s in Icc (0 : ℝ) T,
          (regMollDiff e ι hadm.injective_embed d n B f m s.toNNReal ω
            (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤ Cσ) := by
  classical
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  let ξ : Ω → Hn := fun ω ↦ Hn.orthogonalProjectionOnto (X₀ ω)
  have hξ_meas : StronglyMeasurable[ℱ 0] ξ :=
    Hn.orthogonalProjectionOnto.continuous.comp_stronglyMeasurable hX₀_meas
  have hξ_lp : MemLp ξ 2 P :=
    hX₀_lp.continuousLinearMap_comp Hn.orthogonalProjectionOnto
  have hp := hadm.one_lt_exp
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  obtain ⟨_, Cq0, _, _, hCq0, _, hest⟩ := regMoll_and_regCut_estimates hadm e d n
  obtain ⟨_, CV, Cσ, CS2, _, hCV_nn, hCσ_nn, hCS2_nn, hapriori⟩ :=
    galerkinTruncated_apriori_bounds hadm e d n hX₀_lp
  let Ef : ℝ := ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P
  have hEf_nn : 0 ≤ Ef := integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc
    fun s hs ↦ hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  let Cq : ℝ := Cq0 * (Ef + CV + (T : ℝ))
  have hCq_nn : 0 ≤ Cq := by positivity
  refine ⟨CS2, CV, Cq, Cσ, hCS2_nn, hCV_nn, hCq_nn, hCσ_nn, fun m ↦ ?_⟩
  let M : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  have hM_pos (k : ℕ) : 0 < M k := by positivity
  have hM_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : M k₁ ≤ M k₂ := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
  have hex_k (k : ℕ) : ∃ (C0 : ℝ) (X I : ℝ≥0 → Ω → Hn),
      0 ≤ C0 ∧
      HasContinuousSupMoment ℱ P T 2 X ∧
      IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ regCutDrift ι hadm.injective_embed d n A p θ f m (M k) s ω (X s ω)) ∧
      (∀ s ≤ T, ∀ ω,
        ‖regCutDrift ι hadm.injective_embed d n A p θ f m (M k) s ω (X s ω)‖ ≤ C0) ∧
      IsCylindricalHSWienerIntegral ℱ P β e T
        (fun s ω ↦ regCutDiff e ι hadm.injective_embed d n B f m (M k) s ω (X s ω)) I ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = ξ ω + (∫ s in Icc (0 : ℝ) t,
        regCutDrift ι hadm.injective_embed d n A p θ f m (M k) s.toNNReal ω (X s.toNNReal ω)) +
        I t ω) := by
    obtain ⟨C0, L, hC0, hL, hprog, hbd, hlip⟩ :=
      regCut_lipschitz_bounded_progressive hadm e d n m (hM_pos k).le
    obtain ⟨X, I, hX, hI, hrep⟩ := exists_globalLipschitz_hilbert_sde hβ e T hξ_meas hξ_lp hC0 hL
      (fun x ↦ (hprog x).1) (fun x ↦ (hprog x).2)
      (fun t ht ω x ↦ (hbd t ht ω x).1) (fun t ht ω x ↦ (hbd t ht ω x).2.1)
      (fun t ht ω x ↦ (hbd t ht ω x).2.2) (fun t ht ω x y ↦ (hlip t ht ω x y).1)
      (fun t ht ω x y ↦ (hlip t ht ω x y).2)
    have hb_cont : ∀ t ≤ T, ∀ ω,
        Continuous (regCutDrift ι hadm.injective_embed d n A p θ f m (M k) t ω) := fun t ht ω ↦
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        simpa [Real.coe_toNNReal L hL] using (hlip t ht ω u v).1).continuous
    have hbX_prog : IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ regCutDrift ι hadm.injective_embed d n A p θ f m (M k) s ω (X s ω)) :=
      isStronglyProgressiveOn_comp_caratheodory (fun x ↦ (hprog x).1) hb_cont
        hX.isStronglyProgressiveOn
    exact ⟨C0, X, I, hC0, hX, hbX_prog, fun s hs ω ↦ (hbd s hs ω (X s ω)).2.1, hI, hrep⟩
  choose Ck Xk Ik hCk_nn hXk hbk_prog hbk_bd hIk hrepk using hex_k
  have hbd_k (k : ℕ) := hapriori m (hM_pos k).le (hCk_nn k) (hXk k) (hIk k) (hbk_prog k)
    (hbk_bd k) (hrepk k)
  let Sk : ℕ → Ω → ℝ := fun k ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T)
  let Eset : ℕ → Set Ω := fun k ↦ {ω | M k ≤ Sk k ω}
  have hsum_P : ∑' k : ℕ, P (Eset k) ≠ ⊤ := by
    have hE_le (k : ℕ) : P (Eset k) ≤ ENNReal.ofReal (CS2 * (1 / 4 : ℝ) ^ k) := by
      have hsub : Eset k ⊆ {ω | (4 : ℝ) ^ k ≤ Sk k ω ^ 2} := by
        intro ω hω
        have hsq : (M k) ^ 2 ≤ Sk k ω ^ 2 := pow_le_pow_left₀ (hM_pos k).le hω 2
        have h4 : (M k) ^ 2 = (4 : ℝ) ^ k := by
          dsimp only [M]; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rwa [h4] at hsq
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hXk k).memLp_sSup_norm.integrable_sq ((4 : ℝ) ^ k)
      have hpos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have hreal : P.real (Eset k) ≤ CS2 * (1 / 4 : ℝ) ^ k := by
        have h1 : P.real (Eset k) ≤ P.real {ω | (4 : ℝ) ^ k ≤ Sk k ω ^ 2} :=
          measureReal_mono hsub
        have h2 : (4 : ℝ) ^ k * P.real {ω | (4 : ℝ) ^ k ≤ Sk k ω ^ 2} ≤ CS2 :=
          hmarkov.trans (hbd_k k).2.2.2
        have h3 : P.real {ω | (4 : ℝ) ^ k ≤ Sk k ω ^ 2} ≤ CS2 / (4 : ℝ) ^ k :=
          (le_div_iff₀' hpos).mpr h2
        refine h1.trans (h3.trans_eq ?_)
        rw [div_eq_mul_inv, one_div, inv_pow]
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Eset k))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsumR : Summable (fun k : ℕ ↦ CS2 * (1 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left CS2
    have hne : ∑' k : ℕ, ENNReal.ofReal (CS2 * (1 / 4 : ℝ) ^ k) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumR]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne (tsum_le_tsum hE_le)
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ Eset k := ae_eventually_notMem hsum_P
  have hstop_all : ∀ᵐ ω ∂P, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ∀ t ≤ T,
      Xk k₁ (min t (min (firstHitTime T (M k₁) (Xk k₁) ω)
        (firstHitTime T (M k₁) (Xk k₂) ω))) ω =
      Xk k₂ (min t (min (firstHitTime T (M k₁) (Xk k₁) ω)
        (firstHitTime T (M k₁) (Xk k₂) ω))) ω := by
    refine ae_all_iff.mpr fun k₁ ↦ ae_all_iff.mpr fun k₂ ↦ ?_
    by_cases h12 : k₁ ≤ k₂
    · exact (galerkinTruncated_stopped_eq hadm e d n m (hM_pos k₁) (hM_mono h12)
        (hCk_nn k₁) (hCk_nn k₂) (hXk k₁) (hIk k₁) (hbk_prog k₁) (hbk_bd k₁) (hrepk k₁)
        (hXk k₂) (hIk k₂) (hbk_prog k₂) (hbk_bd k₂) (hrepk k₂)).mono fun ω hω _ ↦ hω
    · exact Eventually.of_forall fun _ h ↦ (h12 h).elim
  have hstab_ae : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ k ≥ N,
      Sk k ω < M k ∧ ∀ k' ≥ k, ∀ t ≤ T, Xk k t ω = Xk k' t ω := by
    filter_upwards [hbc, hstop_all] with ω hbcω hstω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbcω
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt : Sk k ω < M k := lt_of_not_ge (hN k hk)
    refine ⟨hlt, fun k' hk' t ht ↦ ?_⟩
    have hτ1 : firstHitTime T (M k) (Xk k) ω = T :=
      firstHitTime_eq_of_sSup_lt ((hXk k).continuousOn_path ω) hlt
    have hτ2 : firstHitTime T (M k) (Xk k') ω = T := by
      refine le_antisymm (firstHitTime_le T (M k) (Xk k') ω) ?_
      by_contra hlt2
      have h2ltT : firstHitTime T (M k) (Xk k') ω < T := lt_of_not_ge hlt2
      have hge : M k ≤ ‖Xk k' (firstHitTime T (M k) (Xk k') ω) ω‖ := by
        rcases firstHitTime_mem_of_continuousOn (M := M k) ((hXk k').continuousOn_path ω) with
          ⟨_, hge⟩ | hT
        · exact hge
        · exact absurd hT h2ltT.ne
      have heq := hstω k k' hk' (firstHitTime T (M k) (Xk k') ω) h2ltT.le
      rw [hτ1, min_eq_right h2ltT.le, min_self] at heq
      have hle_s : ‖Xk k (firstHitTime T (M k) (Xk k') ω) ω‖ ≤ Sk k ω :=
        norm_le_sSup_image_Iic h2ltT.le ((hXk k).continuousOn_path ω)
      rw [← heq] at hge
      linarith
    have heq := hstω k k' hk' t ht
    simpa only [hτ1, hτ2, min_self, min_eq_left ht] using heq
  let good : Set Ω := {ω | ∃ N : ℕ, ∀ k ≥ N,
    Sk k ω < M k ∧ ∀ k' ≥ k, ∀ t ≤ T, Xk k t ω = Xk k' t ω}
  have hPgoodc : P goodᶜ = 0 := by
    change P {ω | ¬ (∃ N : ℕ, ∀ k ≥ N,
      Sk k ω < M k ∧ ∀ k' ≥ k, ∀ t ≤ T, Xk k t ω = Xk k' t ω)} = 0
    rw [← ae_iff]; exact hstab_ae
  let bad : Set Ω := toMeasurable P goodᶜ
  have hbad_meas : MeasurableSet bad := measurableSet_toMeasurable P goodᶜ
  have hPbad : P bad = 0 := by rw [measure_toMeasurable, hPgoodc]
  have hbad_F0 : MeasurableSet[ℱ 0] bad := hβ.measurableSet_zero_of_null hbad_meas hPbad
  have hgood_of_nbad {ω : Ω} (hω : ω ∉ bad) : ∃ N : ℕ, ∀ k ≥ N,
      Sk k ω < M k ∧ ∀ k' ≥ k, ∀ t ≤ T, Xk k t ω = Xk k' t ω :=
    not_not.mp fun hng ↦ hω (subset_toMeasurable P goodᶜ hng)
  let X : ℝ≥0 → Ω → Hn := fun t ω ↦
    if ω ∈ bad then 0 else limUnder atTop (fun k ↦ Xk k t ω)
  have hX_ev_eq {ω : Ω} (hω : ω ∉ bad) :
      ∃ N : ℕ, ∀ k ≥ N, Sk k ω < M k ∧ ∀ t ≤ T, X t ω = Xk k t ω := by
    obtain ⟨N, hN⟩ := hgood_of_nbad hω
    refine ⟨N, fun k hk ↦ ⟨(hN k hk).1, fun t ht ↦ ?_⟩⟩
    have hlim : Tendsto (fun k' ↦ Xk k' t ω) atTop (𝓝 (Xk k t ω)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun k' hk' ↦ (hN k hk).2 k' hk' t ht⟩)
    simp only [X, hω, ↓reduceIte, hlim.limUnder_eq]
  have hX_cont (ω : Ω) : ContinuousOn (fun t ↦ X t ω) (Iic T) := by
    by_cases hω : ω ∈ bad
    · have : (fun t : ℝ≥0 ↦ X t ω) = fun _ ↦ 0 := funext fun t ↦ by simp [X, hω]
      rw [this]; exact continuousOn_const
    · obtain ⟨N, hN⟩ := hX_ev_eq hω
      exact ((hXk N).continuousOn_path ω).congr fun t ht ↦ (hN N le_rfl).2 t ht
  have hX_adapt (t : ℝ≥0) (ht : t ≤ T) : StronglyMeasurable[ℱ t] (X t) := by
    let Yk : ℕ → Ω → Hn := fun k ω ↦ if ω ∈ bad then 0 else Xk k t ω
    have hYk_sm (k : ℕ) : StronglyMeasurable[ℱ t] (Yk k) := by
      have heq : Yk k = badᶜ.indicator (Xk k t) := by
        funext ω; by_cases h : ω ∈ bad <;> simp [Yk, h]
      rw [heq]
      exact ((hXk k).stronglyAdapted ht).indicator
        (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hbad_F0).compl
    refine @stronglyMeasurable_of_tendsto Ω Hn ℕ (ℱ t) _ _ atTop _ _ Yk (X t) hYk_sm ?_
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ bad
    · simp only [Yk, X, hω, ↓reduceIte]; exact tendsto_const_nhds
    · obtain ⟨N, hN⟩ := hX_ev_eq hω
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ by
        simp only [Yk, hω, ↓reduceIte]; exact (hN k hk).2 t ht⟩)
  have hS_meas : Measurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) :=
    measurable_sSup_norm_image_Iic (fun t ht ↦ (hX_adapt t ht).mono (ℱ.le t)) hX_cont
  have hS_sq_fatou : ∫⁻ ω, ENNReal.ofReal ((sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2) ∂P ≤
      ENNReal.ofReal CS2 := by
    have hSk_meas (k : ℕ) : Measurable (fun ω ↦ Sk k ω ^ 2) :=
      (measurable_sSup_norm_image_Iic (fun t ht ↦ ((hXk k).stronglyAdapted ht).mono (ℱ.le t))
        (hXk k).continuousOn_path).pow_const 2
    have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ENNReal.ofReal (Sk k ω ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2))) := by
      filter_upwards [compl_mem_ae_iff.mpr hPbad] with ω hω
      obtain ⟨N, hN⟩ := hX_ev_eq hω
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ by
        congr 2; dsimp only [Sk]; congr 1; ext r; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [(hN k hk).2 t ht]⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [(hN k hk).2 t ht]⟩⟩)
    have hlint_k (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (Sk k ω ^ 2) ∂P ≤ ENNReal.ofReal CS2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hXk k).memLp_sSup_norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbd_k k).2.2.2
    rw [lintegral_congr_ae (hlim_ae.mono fun ω hω ↦ hω.liminf_eq.symm)]
    exact (lintegral_liminf_le fun k ↦ (hSk_meas k).ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hlint_k).frequently)
  have hS_sq_int : Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2) P :=
    ⟨(hS_meas.pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact hS_sq_fatou.trans_lt ENNReal.ofReal_lt_top⟩
  have hX_sup : HasContinuousSupMoment ℱ P T 2 X := ⟨hX_adapt, hX_cont,
    (memLp_two_iff_integrable_sq_norm hS_meas.aestronglyMeasurable).mpr
      (hS_sq_int.congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg _)]))⟩
  have hX_S2 : ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 ∂P ≤ CS2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff hCS2_nn,
      ofReal_integral_eq_lintegral_ofReal hS_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hS_sq_fatou
  obtain ⟨hmoll_prog, hmoll_cont⟩ := regMoll_continuous_and_progressive hadm e d n m
  have hbX_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f m s ω (X s ω)) :=
    isStronglyProgressiveOn_comp_caratheodory (fun x ↦ (hmoll_prog x).1)
      (fun t ht ω ↦ (hmoll_cont t ht ω).1) hX_sup.isStronglyProgressiveOn
  have hσX_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regMollDiff e ι hadm.injective_embed d n B f m s ω (X s ω)) :=
    isStronglyProgressiveOn_comp_caratheodory (fun x ↦ (hmoll_prog x).2)
      (fun t ht ω ↦ (hmoll_cont t ht ω).2) hX_sup.isStronglyProgressiveOn
  have hσX_hs : ∀ s ≤ T, ∀ ω,
      (regMollDiff e ι hadm.injective_embed d n B f m s ω (X s ω)).IsHilbertSchmidt :=
    fun s _ ω ↦ isHilbertSchmidt_columnOperator e _
  have hjX_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖j (X s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦ by
      have hcont : ContinuousOn (fun s : ℝ ↦ ‖j (X s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T) :=
        ((j.continuous.comp_continuousOn ((hX_cont ω).comp
          continuous_real_toNNReal.continuousOn
          fun s (hs : s ∈ Icc (0 : ℝ) T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2)).norm).rpow_const
          fun _ _ ↦ Or.inr (by linarith)
      exact hcont.integrableOn_Icc
  have hjX_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖j (X r ω)‖ ^ p) := fun r hr ↦
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
      (j.continuous.comp_stronglyMeasurable (hX_sup.isStronglyProgressiveOn r hr)).norm
  have hjX_fatou : ∫⁻ ω, ENNReal.ofReal (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) ∂P ≤
      ENNReal.ofReal CV := by
    let fk : ℕ → Ω → ℝ := fun k ω ↦ ∫ s in Icc (0 : ℝ) T,
      radialCutoff (M k) ‖Xk k s.toNNReal ω‖ * ‖j (Xk k s.toNNReal ω)‖ ^ p
    have hfk_meas (k : ℕ) : Measurable (fk k) := by
      have hpr : IsStronglyProgressiveOn ℱ T
          (fun r ω ↦ radialCutoff (M k) ‖Xk k r ω‖ * ‖j (Xk k r ω)‖ ^ p) := fun r hr ↦
        ((radialCutoff_continuous (M k)).comp_stronglyMeasurable
          ((hXk k).isStronglyProgressiveOn r hr).norm).mul
          ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
            (j.continuous.comp_stronglyMeasurable
              ((hXk k).isStronglyProgressiveOn r hr)).norm)
      exact ((hpr.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)).measurable
    have hfk_int (k : ℕ) : Integrable (fk k) P := by
      refine (integrable_const ((T : ℝ) * (‖j‖ * (M k + 1)) ^ p)).mono'
        (hfk_meas k).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        mul_nonneg (radialCutoff_nonneg (M k) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      have hcont : ContinuousOn (fun s : ℝ ↦
          radialCutoff (M k) ‖Xk k s.toNNReal ω‖ * ‖j (Xk k s.toNNReal ω)‖ ^ p)
          (Icc (0 : ℝ) T) := by
        have hXc : ContinuousOn (fun s : ℝ ↦ Xk k s.toNNReal ω) (Icc (0 : ℝ) T) :=
          ((hXk k).continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
            fun s (hs : s ∈ Icc (0 : ℝ) T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
        exact ((radialCutoff_continuous (M k)).comp_continuousOn hXc.norm).mul
          ((j.continuous.comp_continuousOn hXc).norm.rpow_const fun _ _ ↦ Or.inr (by linarith))
      calc fk k ω ≤ ∫ _ in Icc (0 : ℝ) T, (‖j‖ * (M k + 1)) ^ p :=
            setIntegral_mono_on hcont.integrableOn_Icc (integrableOn_const measure_Icc_lt_top.ne)
              measurableSet_Icc fun s _ ↦ by
              by_cases hx : ‖Xk k s.toNNReal ω‖ ≤ M k + 1
              · refine (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
                  (radialCutoff_le_one (M k) _)).trans ?_
                exact Real.rpow_le_rpow (norm_nonneg _)
                  ((j.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
                  (by linarith)
              · rw [radialCutoff_eq_zero_of_le (le_of_not_ge hx), zero_mul]; positivity
        _ = (T : ℝ) * (‖j‖ * (M k + 1)) ^ p := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
    have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ENNReal.ofReal (fk k ω)) atTop
        (𝓝 (ENNReal.ofReal (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p))) := by
      filter_upwards [compl_mem_ae_iff.mpr hPbad] with ω hω
      obtain ⟨N, hN⟩ := hX_ev_eq hω
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ by
        congr 1; refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have hnx : ‖Xk k s.toNNReal ω‖ ≤ M k :=
          (norm_le_sSup_image_Iic hsT ((hXk k).continuousOn_path ω)).trans (hN k hk).1.le
        rw [radialCutoff_eq_one_of_le hnx, one_mul, (hN k hk).2 s.toNNReal hsT]⟩)
    have hlint_k (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (fk k ω) ∂P ≤ ENNReal.ofReal CV := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hfk_int k) (Eventually.of_forall fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          mul_nonneg (radialCutoff_nonneg (M k) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      exact ENNReal.ofReal_le_ofReal (hbd_k k).2.1
    rw [lintegral_congr_ae (hlim_ae.mono fun ω hω ↦ hω.liminf_eq.symm)]
    exact (lintegral_liminf_le fun k ↦ (hfk_meas k).ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hlint_k).frequently)
  have hjX_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) P :=
    ⟨((hjX_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact hjX_fatou.trans_lt ENNReal.ofReal_lt_top⟩
  have hjX_le : ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) ∂P ≤ CV := by
    rw [← ENNReal.ofReal_le_ofReal_iff hCV_nn,
      ofReal_integral_eq_lintegral_ofReal hjX_int (Eventually.of_forall fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact hjX_fatou
  have hσX_sq_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hσX_prog hσX_hs
  have hσX_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      (regMollDiff e ι hadm.injective_embed d n B f m s.toNNReal ω
        (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [compl_mem_ae_iff.mpr hPbad, ae_all_iff.mpr fun k ↦
      (hIk k).ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω hIkω
    obtain ⟨N, hN⟩ := hX_ev_eq hω
    refine (hIkω N).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hnx : ‖Xk N s.toNNReal ω‖ ≤ M N :=
      (norm_le_sSup_image_Iic hsT ((hXk N).continuousOn_path ω)).trans (hN N le_rfl).1.le
    dsimp only
    rw [(hN N le_rfl).2 s.toNNReal hsT,
      (regCut_eq_regMoll_of_norm_le e ι hadm.injective_embed d n A B p θ f m s.toNNReal ω
        hnx).2]
  have hσX_fatou : ∫⁻ ω, ENNReal.ofReal (∫ s in Icc (0 : ℝ) T,
      (regMollDiff e ι hadm.injective_embed d n B f m s.toNNReal ω
        (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤ ENNReal.ofReal Cσ := by
    let gk : ℕ → Ω → ℝ := fun k ω ↦ ∫ s in Icc (0 : ℝ) T,
      (regCutDiff e ι hadm.injective_embed d n B f m (M k) s.toNNReal ω
        (Xk k s.toNNReal ω)).hilbertSchmidtNorm ^ 2
    have hgk_meas (k : ℕ) : Measurable (gk k) :=
      (((isStronglyProgressiveOn_hilbertSchmidtNorm_sq e (hIk k).isStronglyProgressiveOn
        (fun s hs ω ↦ (hIk k).isHilbertSchmidt hs ω)).stronglyMeasurable_setIntegral_Icc
          le_rfl).mono (ℱ.le T)).measurable
    have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ENNReal.ofReal (gk k ω)) atTop
        (𝓝 (ENNReal.ofReal (∫ s in Icc (0 : ℝ) T,
          (regMollDiff e ι hadm.injective_embed d n B f m s.toNNReal ω
            (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2))) := by
      filter_upwards [compl_mem_ae_iff.mpr hPbad] with ω hω
      obtain ⟨N, hN⟩ := hX_ev_eq hω
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ by
        congr 1; refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have hnx : ‖Xk k s.toNNReal ω‖ ≤ M k :=
          (norm_le_sSup_image_Iic hsT ((hXk k).continuousOn_path ω)).trans (hN k hk).1.le
        rw [(hN k hk).2 s.toNNReal hsT,
          (regCut_eq_regMoll_of_norm_le e ι hadm.injective_embed d n A B p θ f m s.toNNReal ω
            hnx).2]⟩)
    have hlint_k (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (gk k ω) ∂P ≤ ENNReal.ofReal Cσ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hIk k).integrable_integral_hilbertSchmidtNorm_sq
        (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbd_k k).2.2.1
    rw [lintegral_congr_ae (hlim_ae.mono fun ω hω ↦ hω.liminf_eq.symm)]
    exact (lintegral_liminf_le fun k ↦ (hgk_meas k).ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hlint_k).frequently)
  have hσX_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (regMollDiff e ι hadm.injective_embed d n B f m s.toNNReal ω
        (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P :=
    ⟨((hσX_sq_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
        (ℱ.le T)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      exact hσX_fatou.trans_lt ENNReal.ofReal_lt_top⟩
  have hσX_le : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (regMollDiff e ι hadm.injective_embed d n B f m s.toNNReal ω
        (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤ Cσ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hCσ_nn,
      ofReal_integral_eq_lintegral_ofReal hσX_int (Eventually.of_forall fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact hσX_fatou
  have hbXq_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m r ω (X r ω)‖ ^ (p / (p - 1))) :=
    fun r hr ↦
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
        (hbX_prog r hr).norm
  have hbXq_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)‖ ^
        (p / (p - 1))) (Icc (0 : ℝ) T) := by
    filter_upwards [hadm.ae_integrableOn_forcing, hjX_ae] with ω hfω hjω
    refine (((hfω.fun_add hjω).fun_add
        (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)).const_mul Cq0
      ).mono' (stronglyMeasurable_eval_of_progressive hbXq_prog ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact (hest m s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω (X s.toNNReal ω)).2.2.1)
  have hbXq_pt_le : ∀ᵐ ω ∂P, (∫ s in Icc (0 : ℝ) T,
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)‖ ^
        (p / (p - 1))) ≤
      Cq0 * ((∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) +
        (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) + (T : ℝ)) := by
    filter_upwards [hadm.ae_integrableOn_forcing, hjX_ae, hbXq_ae] with ω hfω hjω hqω
    have hrhs : Cq0 * ((∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) +
        (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) + (T : ℝ)) =
        ∫ s in Icc (0 : ℝ) T, Cq0 * (f s.toNNReal ω + ‖j (X s.toNNReal ω)‖ ^ p + 1) := by
      symm
      rw [integral_const_mul,
        integral_add (hfω.fun_add hjω) (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne),
        integral_add hfω hjω, setIntegral_Icc_const_one]
    rw [hrhs]
    exact setIntegral_mono_on hqω
      (((hfω.fun_add hjω).fun_add
        (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)).const_mul Cq0)
      measurableSet_Icc fun s hs ↦
      (hest m s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω (X s.toNNReal ω)).2.2.1
  have hdom_q : Integrable (fun ω ↦ Cq0 * ((∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) +
      (∫ s in Icc (0 : ℝ) T, ‖j (X s.toNNReal ω)‖ ^ p) + (T : ℝ))) P :=
    ((hadm.integrable_integral_forcing.fun_add hjX_int).fun_add
      (integrable_const (T : ℝ))).const_mul Cq0
  have hbXq_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)‖ ^
        (p / (p - 1))) P := by
    have hsm := (hbXq_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine hdom_q.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hbXq_pt_le] with ω hle
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)]
    exact hle
  have hbXq_le : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)‖ ^
        (p / (p - 1))) ∂P ≤ Cq := by
    have hle := integral_mono_ae hbXq_int hdom_q hbXq_pt_le
    rw [integral_const_mul,
      integral_add (hadm.integrable_integral_forcing.fun_add hjX_int) (integrable_const (T : ℝ)),
      integral_add hadm.integrable_integral_forcing hjX_int,
      integral_const, probReal_univ, one_smul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by dsimp only [Ef]; linarith) hCq0)
  have hbX_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω))
      (Icc (0 : ℝ) T) :=
    hbXq_ae.mono fun ω hqω ↦
      ((integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).fun_add hqω).mono'
        (stronglyMeasurable_eval_of_progressive hbX_prog ω)
        (Eventually.of_forall fun s ↦ self_le_one_add_rpow hq (norm_nonneg _))
  have hbX_inner_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |⟪regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω),
        X s.toNNReal ω⟫_ℝ|) P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦
        |⟪regMollDrift ι hadm.injective_embed d n A p θ f m r ω (X r ω), X r ω⟫_ℝ|) :=
      fun r hr ↦ continuous_abs.comp_stronglyMeasurable
        ((hbX_prog r hr).inner (hX_sup.isStronglyProgressiveOn r hr))
    have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hbXq_int.fun_add (hjX_int.const_mul (‖ι‖ ^ p))).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hbXq_ae, hjX_ae] with ω hqω hjω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
    have hbi : IntegrableOn (fun s : ℝ ↦
        |⟪regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω),
          X s.toNNReal ω⟫_ℝ|) (Icc (0 : ℝ) T) :=
      (hqω.fun_add (hjω.const_mul (‖ι‖ ^ p))).mono'
        (stronglyMeasurable_eval_of_progressive hprog ω)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact abs_inner_le_rpow_add_lift_rpow ι hadm.injective_embed d n hp _ _)
    rw [← integral_const_mul, ← integral_add hqω (hjω.const_mul (‖ι‖ ^ p))]
    exact setIntegral_mono_on hbi (hqω.fun_add (hjω.const_mul (‖ι‖ ^ p))) measurableSet_Icc
      fun s _ ↦ abs_inner_le_rpow_add_lift_rpow ι hadm.injective_embed d n hp _ _
  obtain ⟨I, hI, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral e T
    hσX_prog hσX_hs hσX_ae hσX_int
  have hI_agree (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      I (min t (min (firstHitTime T (M k) X ω) (firstHitTime T (M k) (Xk k) ω))) ω =
      Ik k (min t (min (firstHitTime T (M k) X ω) (firstHitTime T (M k) (Xk k) ω))) ω := by
    let τ : Ω → ℝ≥0 := fun ω ↦ min (firstHitTime T (M k) X ω) (firstHitTime T (M k) (Xk k) ω)
    have hτ_le : ∀ ω, τ ω ≤ T := fun ω ↦ (min_le_left _ _).trans (firstHitTime_le T (M k) X ω)
    have hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t} := fun t ht ↦
      measurableSet_min_stop_le ht
        (fun s hs ↦ measurableSet_firstHitTime_le hs (M k) (fun _ h ↦ hX_sup.stronglyAdapted h)
          hX_sup.continuousOn_path)
        (fun s hs ↦ measurableSet_firstHitTime_le hs (M k) (fun _ h ↦ (hXk k).stronglyAdapted h)
          (hXk k).continuousOn_path)
    have hsubI := (hI.wSub hβ (hIk k)).stopped hβ hτ_le hτ_stop
    refine (ae_forall_eq_zero_of_integral_norm_sq_eq_zero hsubI.hasContinuousSupMoment
      fun t ht ↦ ?_).mono fun ω hω t ht ↦ sub_eq_zero.mp (hω t ht)
    rw [hsubI.integral_norm_sq_eq ht]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hPbad, hstop_all] with ω hω hstω
    obtain ⟨N, hN⟩ := hX_ev_eq hω
    let k' : ℕ := max k N
    have hk_le : k ≤ k' := le_max_left k N
    have hN_le : N ≤ k' := le_max_right k N
    have hX_eq_k' : ∀ r ≤ T, X r ω = Xk k' r ω := (hN k' hN_le).2
    have hfh_eq : firstHitTime T (M k) X ω = firstHitTime T (M k) (Xk k') ω := by
      have hiff : ∀ t < T,
          firstHitTime T (M k) X ω ≤ t ↔ firstHitTime T (M k) (Xk k') ω ≤ t := fun t ht ↦ by
        rw [firstHitTime_le_iff_of_lt ht (hX_cont ω),
          firstHitTime_le_iff_of_lt ht ((hXk k').continuousOn_path ω)]
        have himg : (fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t =
            (fun s : ℝ≥0 ↦ ‖Xk k' s ω‖) '' Iic t :=
          Set.image_congr fun s hs ↦ by rw [hX_eq_k' s (hs.trans ht.le)]
        rw [himg]
      refine le_antisymm ?_ ?_
      · by_contra hlt
        have hlt' : firstHitTime T (M k) (Xk k') ω < firstHitTime T (M k) X ω := lt_of_not_ge hlt
        have hltT : firstHitTime T (M k) (Xk k') ω < T :=
          hlt'.trans_le (firstHitTime_le T (M k) X ω)
        exact not_le_of_gt hlt' ((hiff _ hltT).mpr le_rfl)
      · by_contra hlt
        have hlt' : firstHitTime T (M k) X ω < firstHitTime T (M k) (Xk k') ω := lt_of_not_ge hlt
        have hltT : firstHitTime T (M k) X ω < T :=
          hlt'.trans_le (firstHitTime_le T (M k) (Xk k') ω)
        exact not_le_of_gt hlt' ((hiff _ hltT).mp le_rfl)
    have hgt0 : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) t), (0 : ℝ) < s := by
      have h0 : volume.restrict (Icc (0 : ℝ) t) ({0} : Set ℝ) = 0 := by
        rw [Measure.restrict_apply (MeasurableSet.singleton (0 : ℝ))]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_iff.mpr (show volume.restrict (Icc (0 : ℝ) t) {r | ¬ (r ≠ 0)} = 0 by
          simp [h0])] with s hs hne
      exact lt_of_le_of_ne hs.1 (Ne.symm hne)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hgt0] with s hs hspos
    by_cases hle : s.toNNReal ≤ τ ω
    · have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
      have hsn_pos : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hspos
      have hτ2_pos : 0 < firstHitTime T (M k) (Xk k) ω :=
        hsn_pos.trans_le (hle.trans (min_le_right _ _))
      have hnxk : ‖Xk k s.toNNReal ω‖ ≤ M k :=
        norm_le_of_le_firstHitTime_of_pos ((hXk k).continuousOn_path ω) hτ2_pos
          (hle.trans (min_le_right _ _))
      have hXk_eq : X s.toNNReal ω = Xk k s.toNNReal ω := by
        have hst := hstω k k' hk_le s.toNNReal hsT
        have hmin_eq : min s.toNNReal (min (firstHitTime T (M k) (Xk k) ω)
            (firstHitTime T (M k) (Xk k') ω)) = s.toNNReal := by
          rw [min_eq_left]; rw [min_comm, ← hfh_eq]; exact hle
        rw [hmin_eq] at hst
        rw [hX_eq_k' s.toNNReal hsT, hst]
      simp only [hle, ↓reduceIte, hXk_eq,
        (regCut_eq_regMoll_of_norm_le e ι hadm.injective_embed d n A B p θ f m s.toNNReal ω
          hnxk).2,
        sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero, Pi.zero_apply]
    · simp only [hle, ↓reduceIte, ContinuousLinearMap.hilbertSchmidtNorm_zero,
        zero_pow two_ne_zero, Pi.zero_apply]
  have hrep : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = ξ ω + (∫ s in Icc (0 : ℝ) t,
      regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)) +
      I t ω := by
    filter_upwards [compl_mem_ae_iff.mpr hPbad, ae_all_iff.mpr hrepk,
      ae_all_iff.mpr hI_agree] with ω hω hrepkω hIω t ht
    obtain ⟨N, hN⟩ := hX_ev_eq hω
    have hX_eq : ∀ r ≤ T, X r ω = Xk N r ω := (hN N le_rfl).2
    have hSk_lt : Sk N ω < M N := (hN N le_rfl).1
    have hτX : firstHitTime T (M N) X ω = T := by
      refine firstHitTime_eq_of_sSup_lt (hX_cont ω) ?_
      have heq : sSup ((fun r : ℝ≥0 ↦ ‖X r ω‖) '' Iic T) = Sk N ω := by
        dsimp only [Sk]; congr 1; ext r; constructor
        · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by dsimp only; rw [hX_eq s hs]⟩
        · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by dsimp only; rw [hX_eq s hs]⟩
      rwa [heq]
    have hτk : firstHitTime T (M N) (Xk N) ω = T :=
      firstHitTime_eq_of_sSup_lt ((hXk N).continuousOn_path ω) hSk_lt
    have hIeq : I t ω = Ik N t ω := by
      simpa only [hτX, hτk, min_self, min_eq_left ht] using hIω N t ht
    have hb_eq : (∫ s in Icc (0 : ℝ) t,
        regMollDrift ι hadm.injective_embed d n A p θ f m s.toNNReal ω (X s.toNNReal ω)) =
        ∫ s in Icc (0 : ℝ) t,
          regCutDrift ι hadm.injective_embed d n A p θ f m (M N) s.toNNReal ω
            (Xk N s.toNNReal ω) := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
      have hnx : ‖Xk N s.toNNReal ω‖ ≤ M N :=
        (norm_le_sSup_image_Iic hsT ((hXk N).continuousOn_path ω)).trans hSk_lt.le
      rw [hX_eq s.toNNReal hsT,
        (regCut_eq_regMoll_of_norm_le e ι hadm.injective_embed d n A B p θ f m s.toNNReal ω
          hnx).1]
    rw [hX_eq t ht, hIeq, hb_eq]
    exact hrepkω N t ht
  exact ⟨X, I, hX_sup, hbX_prog, hI, hbX_ae, hbX_inner_int, hrep, hX_S2,
    hjX_ae, hjX_int, hjX_le, hbXq_ae, hbXq_int, hbXq_le, hσX_le⟩

end GalerkinTruncated

end ProbabilityTheory
