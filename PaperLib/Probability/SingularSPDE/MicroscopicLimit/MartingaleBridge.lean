module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.SpatialPairing

/-!
# Rescaled Martingale and Covariation Bridge

Establishes summation by parts with vanishing boundary terms
(`sum_latticeBox_mul_intDiscreteLaplacian`), orthogonality of increments
(`integral_mul_eq_zero_of_isAeMartingaleOn`, `integral_mul_shifted_quad_eq_zero`), the
macroscopically rescaled box martingale `rescaledHeatMartBox` and covariation integral
`rescaledCovIntegralBox`, and their discrete decompositions
(`rescaledHeatMartBox_eq_discrete_decomp`, `rescaledCovIntegralBox_sub_eq`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ContDiff ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section StochasticPairingBridge

private lemma abs_ge_sub_one_phi_eq_zero {φ : ℝ → ℝ} {K₀ : ℝ} (_hK₀ : 1 ≤ K₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) {N : ℕ} (hN : 1 ≤ N) {y : ℤ}
    (hy : (Nat.ceil (K₀ * (N : ℝ)) + 1 : ℤ) ≤ |y|) :
    φ ((y : ℝ) / (N : ℝ)) = 0 := by
  refine hsupp _ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hce : K₀ * (N : ℝ) ≤ (Nat.ceil (K₀ * (N : ℝ)) : ℝ) := Nat.le_ceil _
  have hyR : (Nat.ceil (K₀ * (N : ℝ)) : ℝ) + 1 ≤ |(y : ℝ)| := by exact_mod_cast hy
  rw [abs_div, abs_of_pos hN_pos, le_div_iff₀ hN_pos]
  linarith

/-- Summation by parts on `latticeBox L` with `L = Nat.ceil (K₀ * N) + 2` where `φ` vanishes
for `|z| ≥ K₀`: all boundary terms vanish identically. -/
lemma sum_latticeBox_mul_intDiscreteLaplacian {φ : ℝ → ℝ} {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) {N : ℕ} (hN : 1 ≤ N) (u : ℤ → ℝ) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * intDiscreteLaplacian u x =
      ∑ x ∈ DiscreteHeat.latticeBox L,
        DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x * u x := by
  intro L
  have hL_edge : ∀ y : ℤ, (L : ℤ) - 1 ≤ |y| → φ ((y : ℝ) / (N : ℝ)) = 0 := fun y hy ↦
    abs_ge_sub_one_phi_eq_zero hK₀ hsupp hN (by dsimp only [L] at hy; omega)
  have h_split_lhs :
      ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * intDiscreteLaplacian u x =
      (∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u (x + 1)) +
        (∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u (x - 1)) -
        2 * ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u x := by
    simp only [intDiscreteLaplacian_def]
    calc ∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * (u (x + 1) + u (x - 1) - 2 * u x)
        = ∑ x ∈ DiscreteHeat.latticeBox L,
            (φ ((x : ℝ) / (N : ℝ)) * u (x + 1) + φ ((x : ℝ) / (N : ℝ)) * u (x - 1) -
              2 * (φ ((x : ℝ) / (N : ℝ)) * u x)) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 :
      ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u (x + 1) =
      ∑ y ∈ DiscreteHeat.latticeBox L, φ (((y - 1 : ℤ) : ℝ) / (N : ℝ)) * u y := by
    have hshift :
        ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u (x + 1) =
        ∑ y ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) + 1),
          φ (((y - 1 : ℤ) : ℝ) / (N : ℝ)) * u y :=
      Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr (by
          rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun y hy ↦ ⟨y - 1, DiscreteHeat.mem_latticeBox_of_le (abs_le.mpr (by
          rw [Finset.mem_Icc] at hy; constructor <;> omega)), by ring⟩)
        (fun x _ ↦ by simp)
    have hA : Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) + 1) =
        insert ((L : ℤ) + 1) (Finset.Icc (-(L : ℤ) + 1) (L : ℤ)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hB : DiscreteHeat.latticeBox L =
        insert (-(L : ℤ)) (Finset.Icc (-(L : ℤ) + 1) (L : ℤ)) := by
      ext y
      simp only [DiscreteHeat.latticeBox_def, Finset.mem_Icc, Finset.mem_insert]; omega
    have hAm : ((L : ℤ) + 1) ∉ Finset.Icc (-(L : ℤ) + 1) (L : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hBm : (-(L : ℤ)) ∉ Finset.Icc (-(L : ℤ) + 1) (L : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hz1 : φ ((((L : ℤ) + 1 - 1 : ℤ) : ℝ) / (N : ℝ)) = 0 := by
      rw [show ((L : ℤ) + 1 - 1 : ℤ) = (L : ℤ) by ring]
      exact hL_edge (L : ℤ) (by rw [abs_of_nonneg (by omega)]; omega)
    have hz2 : φ (((-(L : ℤ) - 1 : ℤ) : ℝ) / (N : ℝ)) = 0 :=
      hL_edge (-(L : ℤ) - 1) (by rw [abs_of_nonpos (by omega)]; omega)
    rw [hshift, hA, Finset.sum_insert hAm, hz1, zero_mul, zero_add]
    rw [hB, Finset.sum_insert hBm, hz2, zero_mul, zero_add]
  have h2 :
      ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u (x - 1) =
      ∑ y ∈ DiscreteHeat.latticeBox L, φ (((y + 1 : ℤ) : ℝ) / (N : ℝ)) * u y := by
    have hshift :
        ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u (x - 1) =
        ∑ y ∈ Finset.Icc (-(L : ℤ) - 1) ((L : ℤ) - 1),
          φ (((y + 1 : ℤ) : ℝ) / (N : ℝ)) * u y :=
      Finset.sum_bij (fun x _ ↦ x - 1)
        (fun x hx ↦ Finset.mem_Icc.mpr (by
          rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun y hy ↦ ⟨y + 1, DiscreteHeat.mem_latticeBox_of_le (abs_le.mpr (by
          rw [Finset.mem_Icc] at hy; constructor <;> omega)), by ring⟩)
        (fun x _ ↦ by simp)
    have hA : Finset.Icc (-(L : ℤ) - 1) ((L : ℤ) - 1) =
        insert (-(L : ℤ) - 1) (Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hB : DiscreteHeat.latticeBox L =
        insert (L : ℤ) (Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)) := by
      ext y
      simp only [DiscreteHeat.latticeBox_def, Finset.mem_Icc, Finset.mem_insert]; omega
    have hAm : (-(L : ℤ) - 1) ∉ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hBm : (L : ℤ) ∉ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hz1 : φ ((((-(L : ℤ) - 1) + 1 : ℤ) : ℝ) / (N : ℝ)) = 0 := by
      rw [show ((-(L : ℤ) - 1) + 1 : ℤ) = -(L : ℤ) by ring]
      exact hL_edge (-(L : ℤ)) (by rw [abs_of_nonpos (by omega)]; omega)
    have hz2 : φ ((((L : ℤ) + 1 : ℤ) : ℝ) / (N : ℝ)) = 0 :=
      hL_edge ((L : ℤ) + 1) (by rw [abs_of_nonneg (by omega)]; omega)
    rw [hshift, hA, Finset.sum_insert hAm, hz1, zero_mul, zero_add]
    rw [hB, Finset.sum_insert hBm, hz2, zero_mul, zero_add]
  rw [h_split_lhs, h1, h2]
  simp only [DiscreteHeat.discreteLaplacian_def]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Scalar multiple of an `IsAeMartingaleOn` is an `IsAeMartingaleOn`. -/
lemma isAeMartingaleOn_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {a b : ℝ} (c : ℝ) {X : ℝ → Ω → ℝ}
    (hX : IsAeMartingaleOn μ ℱ a b X) :
    IsAeMartingaleOn μ ℱ a b (fun t om ↦ c * X t om) := by
  refine ⟨fun t ht ↦ (hX.1 t ht).const_mul c, fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · obtain ⟨Y, hYm, hYae⟩ := hX.2.1 t ht
    exact ⟨fun om ↦ c * Y om, hYm.const_mul c, hYae.mono fun om h ↦ by simp [h]⟩
  · change μ[c • X t | ℱ s] =ᵐ[μ] fun om ↦ c * X s om
    refine (condExp_smul c (X t) (ℱ s)).trans ?_
    filter_upwards [hX.2.2 s hs t ht hst] with om hom
    simp [Pi.smul_apply, smul_eq_mul, hom]

/-- Finite sum of `IsAeMartingaleOn` processes is an `IsAeMartingaleOn`. -/
lemma isAeMartingaleOn_finset_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {a b : ℝ} (S : Finset ι) {X : ι → ℝ → Ω → ℝ}
    (hX : ∀ i ∈ S, IsAeMartingaleOn μ ℱ a b (X i)) :
    IsAeMartingaleOn μ ℱ a b (fun t om ↦ ∑ i ∈ S, X i t om) := by
  refine ⟨fun t ht ↦ integrable_finsetSum S fun i hi ↦ (hX i hi).1 t ht,
    fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · choose Y hYm hYae using fun i (hi : i ∈ S) ↦ (hX i hi).2.1 t ht
    refine ⟨fun om ↦ ∑ i ∈ S.attach, Y i.1 i.2 om,
      Finset.measurable_sum _ fun i _ ↦ hYm i.1 i.2, ?_⟩
    have hae : ∀ᵐ om ∂μ, ∀ (i : ι) (hi : i ∈ S), X i t om = Y i hi om :=
      (ae_ball_iff S.countable_toSet).mpr fun i hi ↦ hYae i hi
    filter_upwards [hae] with om hom
    rw [← Finset.sum_attach S fun i ↦ X i t om]
    exact Finset.sum_congr rfl fun i _ ↦ hom i.1 i.2
  · have hsum_ce := condExp_finsetSum (fun i hi ↦ (hX i hi).1 t ht) (ℱ s)
    rw [show (fun t om ↦ ∑ i ∈ S, X i t om) t = ∑ i ∈ S, X i t by ext om; simp]
    refine hsum_ce.trans ?_
    have hae : ∀ᵐ om ∂μ, ∀ i ∈ S, μ[X i t | ℱ s] om = X i s om :=
      (ae_ball_iff S.countable_toSet).mpr fun i hi ↦ (hX i hi).2.2 s hs t ht hst
    filter_upwards [hae] with om hom
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl hom

/-- Orthogonality of martingale increments to bounded `ℱ s`-measurable functionals. -/
lemma integral_mul_eq_zero_of_isAeMartingaleOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℝ mΩ} {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) {X : ℝ → Ω → ℝ}
    (hX : IsAeMartingaleOn μ ℱ a b X) {F : Ω → ℝ} (hFm : Measurable[ℱ s] F)
    {C : ℝ} (hFbd : ∀ om, |F om| ≤ C) :
    Integrable (fun om ↦ F om * (X t om - X s om)) μ ∧
      ∫ om, F om * (X t om - X s om) ∂μ = 0 := by
  have hdiff_int : Integrable (fun om ↦ X t om - X s om) μ :=
    (hX.1 t ht).sub (hX.1 s hs)
  have hF_bd : ∀ᵐ om ∂μ, ‖F om‖ ≤ C :=
    Eventually.of_forall fun om ↦ by simpa only [Real.norm_eq_abs] using hFbd om
  have hmul_int : Integrable (fun om ↦ F om * (X t om - X s om)) μ :=
    hdiff_int.bdd_mul (hFm.mono (ℱ.le s) le_rfl).aestronglyMeasurable hF_bd
  refine ⟨hmul_int, ?_⟩
  have hce_pull : μ[fun om ↦ F om * (X t om - X s om) | ℱ s] =ᵐ[μ]
      fun om ↦ F om * μ[fun om ↦ X t om - X s om | ℱ s] om :=
    condExp_mul_of_stronglyMeasurable_left hFm.stronglyMeasurable hmul_int hdiff_int
  have hce_zero : μ[fun om ↦ X t om - X s om | ℱ s] =ᵐ[μ] (0 : Ω → ℝ) := by
    have hsub : μ[fun om ↦ X t om - X s om | ℱ s] =ᵐ[μ] μ[X t | ℱ s] - μ[X s | ℱ s] :=
      condExp_sub (hX.1 t ht) (hX.1 s hs) (ℱ s)
    obtain ⟨Ys, hYsm, hYsae⟩ := hX.2.1 s hs
    have hce_s : μ[X s | ℱ s] =ᵐ[μ] X s :=
      (condExp_congr_ae hYsae).trans
        ((EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
          hYsm.stronglyMeasurable ((hX.1 s hs).congr hYsae))).trans hYsae.symm)
    filter_upwards [hsub, hX.2.2 s hs t ht hst, hce_s] with om h1 h2 h3
    simp only [Pi.zero_apply]
    rw [h1, Pi.sub_apply, h2, h3, sub_self]
  have h_tot : μ[fun om ↦ F om * (X t om - X s om) | ℱ s] =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [hce_pull, hce_zero] with om h1 h2
    simp only [Pi.zero_apply] at h2 ⊢
    rw [h1, h2, mul_zero]
  rw [← integral_condExp (ℱ.le s), integral_congr_ae h_tot]
  simp only [Pi.zero_apply, integral_zero]

/-- Orthogonality of shifted compensated quadratic martingale increments `(X_t - X_ε)^2 -
(X_s - X_ε)^2 - (A_t - A_s)` to bounded `ℱ s`-measurable functionals when `a ≤ ε ≤ s ≤ t ≤ b`. -/
lemma integral_mul_shifted_quad_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℝ mΩ} {a b ε s t : ℝ}
    (hε : ε ∈ Icc a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hεs : ε ≤ s) (hst : s ≤ t)
    {X A : ℝ → Ω → ℝ}
    (hX : IsAeMartingaleOn μ ℱ a b X) (hX2 : ∀ r ∈ Icc a b, MemLp (X r) 2 μ)
    (hQ : IsAeMartingaleOn μ ℱ a b (fun r om ↦ X r om ^ 2 - A r om))
    {F : Ω → ℝ} (hFm : Measurable[ℱ s] F) {C : ℝ} (hFbd : ∀ om, |F om| ≤ C) :
    Integrable (fun om ↦ F om * ((X t om - X ε om) ^ 2 - (X s om - X ε om) ^ 2 -
        (A t om - A s om))) μ ∧
      ∫ om, F om * ((X t om - X ε om) ^ 2 - (X s om - X ε om) ^ 2 -
        (A t om - A s om)) ∂μ = 0 := by
  have hQ_res := integral_mul_eq_zero_of_isAeMartingaleOn hs ht hst hQ hFm hFbd
  have hXε_s : ∃ Yε : Ω → ℝ, Measurable[ℱ s] Yε ∧ X ε =ᵐ[μ] Yε := by
    obtain ⟨Yε, hYm, hYae⟩ := hX.2.1 ε hε
    exact ⟨Yε, hYm.mono (ℱ.mono hεs) le_rfl, hYae⟩
  obtain ⟨Yε, hYεm, hYεae⟩ := hXε_s
  have hYε_lp2 : MemLp Yε 2 μ := (hX2 ε hε).ae_eq hYεae
  have hFY_sm : StronglyMeasurable[ℱ s] (fun om ↦ F om * Yε om) :=
    (hFm.mul hYεm).stronglyMeasurable
  have hdiff_lp2 : MemLp (fun om ↦ X t om - X s om) 2 μ := (hX2 t ht).sub (hX2 s hs)
  have hY_prod_int : Integrable (fun om ↦ Yε om * (X t om - X s om)) μ :=
    hYε_lp2.integrable_mul hdiff_lp2
  have hF_bd : ∀ᵐ om ∂μ, ‖F om‖ ≤ C :=
    Eventually.of_forall fun om ↦ by simpa only [Real.norm_eq_abs] using hFbd om
  have hFY_prod_int : Integrable (fun om ↦ (F om * Yε om) * (X t om - X s om)) μ := by
    simpa only [mul_assoc] using
      hY_prod_int.bdd_mul (hFm.mono (ℱ.le s) le_rfl).aestronglyMeasurable hF_bd
  have hdiff_int : Integrable (fun om ↦ X t om - X s om) μ :=
    (hX.1 t ht).sub (hX.1 s hs)
  have hXε_int : ∫ om, F om * X ε om * (X t om - X s om) ∂μ = 0 := by
    have hae_eq : (fun om ↦ F om * X ε om * (X t om - X s om)) =ᵐ[μ]
        fun om ↦ (F om * Yε om) * (X t om - X s om) :=
      hYεae.mono fun om h ↦ by simp [h]
    rw [integral_congr_ae hae_eq]
    have hce_pull : μ[fun om ↦ (F om * Yε om) * (X t om - X s om) | ℱ s] =ᵐ[μ]
        fun om ↦ (F om * Yε om) * μ[fun om ↦ X t om - X s om | ℱ s] om :=
      condExp_mul_of_stronglyMeasurable_left hFY_sm hFY_prod_int hdiff_int
    have hce_zero : μ[fun om ↦ X t om - X s om | ℱ s] =ᵐ[μ] (0 : Ω → ℝ) := by
      have hsub : μ[fun om ↦ X t om - X s om | ℱ s] =ᵐ[μ] μ[X t | ℱ s] - μ[X s | ℱ s] :=
        condExp_sub (hX.1 t ht) (hX.1 s hs) (ℱ s)
      obtain ⟨Ys, hYsm, hYsae⟩ := hX.2.1 s hs
      have hce_s : μ[X s | ℱ s] =ᵐ[μ] X s :=
        (condExp_congr_ae hYsae).trans
          ((EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
            hYsm.stronglyMeasurable ((hX.1 s hs).congr hYsae))).trans hYsae.symm)
      filter_upwards [hsub, hX.2.2 s hs t ht hst, hce_s] with om h1 h2 h3
      simp only [Pi.zero_apply]
      rw [h1, Pi.sub_apply, h2, h3, sub_self]
    have h_tot : μ[fun om ↦ (F om * Yε om) * (X t om - X s om) | ℱ s] =ᵐ[μ]
        (0 : Ω → ℝ) := by
      filter_upwards [hce_pull, hce_zero] with om h1 h2
      simp only [Pi.zero_apply] at h2 ⊢
      rw [h1, h2, mul_zero]
    rw [← integral_condExp (ℱ.le s), integral_congr_ae h_tot]
    simp only [Pi.zero_apply, integral_zero]
  have hFXε_int : Integrable (fun om ↦ 2 * (F om * X ε om * (X t om - X s om))) μ := by
    have hae_eq : (fun om ↦ (F om * Yε om) * (X t om - X s om)) =ᵐ[μ]
        fun om ↦ F om * X ε om * (X t om - X s om) :=
      hYεae.mono fun om h ↦ by simp [h]
    exact (hFY_prod_int.congr hae_eq).const_mul 2
  have h_id : (fun om ↦ F om * ((X t om - X ε om) ^ 2 - (X s om - X ε om) ^ 2 -
      (A t om - A s om))) =
      fun om ↦ F om * ((X t om ^ 2 - A t om) - (X s om ^ 2 - A s om)) -
        2 * (F om * X ε om * (X t om - X s om)) := by
    ext om; ring
  rw [h_id]
  refine ⟨hQ_res.1.sub hFXε_int, ?_⟩
  rw [integral_sub hQ_res.1 hFXε_int, integral_const_mul, hQ_res.2, hXε_int]; ring

/-- Macroscopic box martingale `N⁻¹ ∑_{x ∈ Λ_L} φ(x/N) M'_{N^2 t}(x)`. -/
noncomputable def rescaledHeatMartBox {Ω : Type*} (α : ℝ) (N : ℕ) (φ : ℝ → ℝ) (K₀ : ℝ)
    (Z' D' : ℝ → ℤ → Ω → ℝ) (t : ℝ) (om : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
    φ ((x : ℝ) / (N : ℝ)) * microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * t) x om

/-- Definitional formula for `rescaledHeatMartBox`. -/
lemma rescaledHeatMartBox_def {Ω : Type*} (α : ℝ) (N : ℕ) (φ : ℝ → ℝ) (K₀ : ℝ)
    (Z' D' : ℝ → ℤ → Ω → ℝ) (t : ℝ) (om : Ω) :
    rescaledHeatMartBox α N φ K₀ Z' D' t om =
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
        φ ((x : ℝ) / (N : ℝ)) *
          microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * t) x om := rfl

/-- Rescaled box covariation integral
`N⁻² ∑_{x,y ∈ Λ_L} φ(x/N) φ(y/N) ∫_0^{N^2 t} γ_u(x,y) du`. -/
noncomputable def rescaledCovIntegralBox {Ω : Type*} (lam : ℝ) (N : ℕ) (φ : ℝ → ℝ) (K₀ : ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (E' : ℝ → ℤ → ℤ → Ω → ℝ) (t : ℝ) (om : Ω) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
    ∑ y ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
        ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t), microscopicCovDensity lam N Z' E' u x y om

/-- Definitional formula for `rescaledCovIntegralBox`. -/
lemma rescaledCovIntegralBox_def {Ω : Type*} (lam : ℝ) (N : ℕ) (φ : ℝ → ℝ) (K₀ : ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (E' : ℝ → ℤ → ℤ → Ω → ℝ) (t : ℝ) (om : Ω) :
    rescaledCovIntegralBox lam N φ K₀ Z' E' t om =
      ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
        ∑ y ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
            ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
              microscopicCovDensity lam N Z' E' u x y om := rfl

/-- `rescaledHeatMartBox` vanishes when the test function $\varphi = 0$. -/
@[simp] lemma rescaledHeatMartBox_zero_test {Ω : Type*} (α : ℝ) (N : ℕ) (K₀ : ℝ)
    (Z' D' : ℝ → ℤ → Ω → ℝ) (t : ℝ) (om : Ω) :
    rescaledHeatMartBox α N 0 K₀ Z' D' t om = 0 := by
  simp [rescaledHeatMartBox_def]

/-- `rescaledCovIntegralBox` vanishes when the test function $\varphi = 0$. -/
@[simp] lemma rescaledCovIntegralBox_zero_test {Ω : Type*} (lam : ℝ) (N : ℕ) (K₀ : ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (E' : ℝ → ℤ → ℤ → Ω → ℝ) (t : ℝ) (om : Ω) :
    rescaledCovIntegralBox lam N 0 K₀ Z' E' t om = 0 := by
  simp [rescaledCovIntegralBox_def]

/-- `rescaledHeatMartBox` is a square-integrable martingale under `rescaledFiltration` on `[0, T]`
for any `IsUpgradedMicroscopicHeat`. -/
lemma rescaledHeatMartBox_memLp_and_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (φ : ℝ → ℝ) (K₀ : ℝ) :
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    (∀ t ∈ Icc (0 : ℝ) T, MemLp (rescaledHeatMartBox α N φ K₀ Z' D' t) 2 μ) ∧
      IsAeMartingaleOn μ (rescaledFiltration N 𝒢) 0 T
        (rescaledHeatMartBox α N φ K₀ Z' D') := by
  intro 𝒢
  have hmem : ∀ t ∈ Icc (0 : ℝ) T,
      MemLp (rescaledHeatMartBox α N φ K₀ Z' D' t) 2 μ := fun t ht ↦ by
    have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    exact (memLp_finsetSum _ fun x _ ↦ (hU.M'_lp2 _ htN x).const_mul _).const_mul _
  refine ⟨hmem, isAeMartingaleOn_const_mul _ (isAeMartingaleOn_finset_sum _ fun x _ ↦ ?_)⟩
  refine isAeMartingaleOn_const_mul _ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    exact (hU.M'_lp2 _ htN x).integrable one_le_two
  · have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    exact ⟨_, (hU.M'_sm _ htN x).measurable, EventuallyEq.rfl⟩
  · have hsN : (N : ℝ) ^ 2 * s ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) hs.1, mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)⟩
    have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    exact hU.M'_mg _ hsN _ htN (mul_le_mul_of_nonneg_left hst (sq_nonneg _)) x

/-- The compensated quadratic box process `rescaledHeatMartBox ^ 2 - rescaledCovIntegralBox`
is an `IsAeMartingaleOn` under `rescaledFiltration` on `[0, T]`. -/
lemma rescaledQuadBox_isAeMartingaleOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (φ : ℝ → ℝ) (K₀ : ℝ) :
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    IsAeMartingaleOn μ (rescaledFiltration N 𝒢) 0 T
      (fun t om ↦ rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
        rescaledCovIntegralBox lam N φ K₀ Z' E' t om) := by
  intro 𝒢
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  have heq : (fun t om ↦ rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
        rescaledCovIntegralBox lam N φ K₀ Z' E' t om) =
      fun t om ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        ∑ y ∈ DiscreteHeat.latticeBox L, (φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ))) *
          microscopicBracketMartingale α lam N Z' D' E' x y ((N : ℝ) ^ 2 * t) om := by
    ext t om
    dsimp only [rescaledHeatMartBox, rescaledCovIntegralBox, microscopicBracketMartingale_def]
    rw [mul_pow, inv_pow,
      sq (∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2), _),
      Finset.sum_mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [mul_sub]
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [heq]
  refine isAeMartingaleOn_const_mul _ (isAeMartingaleOn_finset_sum _ fun x _ ↦
    isAeMartingaleOn_finset_sum _ fun y _ ↦ isAeMartingaleOn_const_mul _ ?_)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    exact hU.B'_int _ htN x y
  · have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    exact ⟨_, (hU.B'_sm _ htN x y).measurable, EventuallyEq.rfl⟩
  · have hsN : (N : ℝ) ^ 2 * s ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) hs.1, mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)⟩
    have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    exact hU.B'_mg _ hsN _ htN (mul_le_mul_of_nonneg_left hst (sq_nonneg _)) x y

/-- Exact pathwise algebraic decomposition of `rescaledHeatMartBox` into lattice field,
discrete Laplacian integral, and `microscopicDriftPairing` integral. -/
lemma rescaledHeatMartBox_eq_discrete_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (om : Ω) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    rescaledHeatMartBox α N φ K₀ Z' D' t om =
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * t) x om -
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om -
        (α / 2) * (∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          ((N : ℝ) ^ 2 *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
              Z' ((N : ℝ) ^ 2 * r) x om) -
        ∫ r in (0 : ℝ)..t,
          microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om) := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  have h0N : (0 : ℝ) ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := ⟨le_rfl, htN.1.trans htN.2⟩
  have hL_ge : ∀ x : ℤ, x ∉ DiscreteHeat.latticeBox L → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ abs_ge_sub_one_phi_eq_zero hK₀ hsupp hN (by
      rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc, not_and_or] at hx
      dsimp only [L] at hx
      push_cast at hx
      rcases hx with hx | hx
      · exact le_trans (by omega) (neg_le_abs _)
      · exact le_trans (by omega) (le_abs_self _))
  have h_res_lap : ∀ x : ℤ,
      IntervalIntegrable (fun u ↦ (α / 2) * intDiscreteLaplacian (Z' u · om) x)
        volume 0 ((N : ℝ) ^ 2 * t) ∧
      IntervalIntegrable (fun u ↦ D' u x om) volume 0 ((N : ℝ) ^ 2 * t) := fun x ↦ by
    have hL_cad : IsCadlag (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦
        (α / 2) * intDiscreteLaplacian (Z' u.1 · om) x) := by
      simp only [intDiscreteLaplacian_def]
      exact isCadlag_const_mul (α / 2)
        (((hU.Z'_cad om (x + 1)).add (hU.Z'_cad om (x - 1))).sub
          (isCadlag_const_mul 2 (hU.Z'_cad om x)))
    have hiL : IntervalIntegrable (fun u ↦ (α / 2) * intDiscreteLaplacian (Z' u · om) x)
        volume 0 ((N : ℝ) ^ 2 * t) :=
      DiscreteHeat.intervalIntegrable_of_isCadlag hL_cad h0N htN
    have hiSum := hU.drift_int om x ((N : ℝ) ^ 2 * t) htN
    have hi_eq : (fun u ↦ D' u x om) = fun u ↦
        ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om) -
          (α / 2) * intDiscreteLaplacian (Z' u · om) x := by
      ext u; change D' u x om = (α / 2) * intDiscreteLaplacian (Z' u · om) x + D' u x om -
        (α / 2) * intDiscreteLaplacian (Z' u · om) x; ring
    refine ⟨hiL, ?_⟩
    rw [hi_eq]; exact hiSum.sub hiL
  have hstep1 : rescaledHeatMartBox α N φ K₀ Z' D' t om =
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * t) x om -
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om -
        (N : ℝ)⁻¹ * (∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
          ∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * ((α / 2) * intDiscreteLaplacian (Z' u · om) x)) -
        (N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
          ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * D' u x om := by
    dsimp only [rescaledHeatMartBox]
    have hsplit : ∀ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) *
            microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * t) x om =
          φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * t) x om -
          φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om -
          (∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
            φ ((x : ℝ) / (N : ℝ)) * ((α / 2) * intDiscreteLaplacian (Z' u · om) x)) -
          ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t), φ ((x : ℝ) / (N : ℝ)) * D' u x om :=
      fun x _ ↦ by
        have hi_mul : φ ((x : ℝ) / (N : ℝ)) *
            ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
              ((α / 2) * intDiscreteLaplacian (Z' u · om) x + D' u x om) =
            (∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
              φ ((x : ℝ) / (N : ℝ)) * ((α / 2) * intDiscreteLaplacian (Z' u · om) x)) +
            (∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t), φ ((x : ℝ) / (N : ℝ)) * D' u x om) := by
          rw [intervalIntegral.integral_add (h_res_lap x).1 (h_res_lap x).2, mul_add,
            ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        rw [microscopicHeatMartingale_def, mul_sub, mul_sub, hi_mul]
        ring
    rw [Finset.sum_congr rfl hsplit]
    simp_rw [Finset.sum_sub_distrib]
    have hsum1 : (∑ x ∈ DiscreteHeat.latticeBox L,
          ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
            φ ((x : ℝ) / (N : ℝ)) * ((α / 2) * intDiscreteLaplacian (Z' u · om) x)) =
        ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t), ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * ((α / 2) * intDiscreteLaplacian (Z' u · om) x) :=
      (intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := (N : ℝ) ^ 2 * t)
        (s := DiscreteHeat.latticeBox L) fun x _ ↦ (h_res_lap x).1.const_mul _).symm
    have hsum2 : (∑ x ∈ DiscreteHeat.latticeBox L,
          ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t), φ ((x : ℝ) / (N : ℝ)) * D' u x om) =
        ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t), ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * D' u x om :=
      (intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := (N : ℝ) ^ 2 * t)
        (s := DiscreteHeat.latticeBox L) fun x _ ↦ (h_res_lap x).2.const_mul _).symm
    rw [hsum1, hsum2]
    ring
  rw [hstep1]
  have hlap_term :
      (N : ℝ)⁻¹ * (∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
        ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * ((α / 2) * intDiscreteLaplacian (Z' u · om) x)) =
      (α / 2) * ∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        ((N : ℝ) ^ 2 *
          DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om := by
    have heq_f : (fun u ↦ ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * ((α / 2) * intDiscreteLaplacian (Z' u · om) x)) =
        fun u ↦ (α / 2) * ∑ x ∈ DiscreteHeat.latticeBox L,
          DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x * Z' u x om := by
      ext u
      calc ∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * ((α / 2) * intDiscreteLaplacian (Z' u · om) x)
          = (α / 2) * ∑ x ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) * intDiscreteLaplacian (Z' u · om) x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (α / 2) * ∑ x ∈ DiscreteHeat.latticeBox L,
              DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x * Z' u x om := by
            rw [sum_latticeBox_mul_intDiscreteLaplacian hK₀ hsupp hN (Z' u · om)]
    rw [heq_f, intervalIntegral.integral_const_mul]
    have hcomp := (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t)
      (f := fun u ↦ ∑ x ∈ DiscreteHeat.latticeBox L,
        DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x * Z' u x om)
      ((N : ℝ) ^ 2)).symm
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [hcomp]
    calc (N : ℝ)⁻¹ * ((α / 2) * ((N : ℝ) ^ 2 *
          ∫ r in (0 : ℝ)..t, ∑ x ∈ DiscreteHeat.latticeBox L,
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              Z' ((N : ℝ) ^ 2 * r) x om))
        = (α / 2) * ((N : ℝ)⁻¹ * ((N : ℝ) ^ 2 *
          ∫ r in (0 : ℝ)..t, ∑ x ∈ DiscreteHeat.latticeBox L,
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x *
              Z' ((N : ℝ) ^ 2 * r) x om)) := by ring
      _ = (α / 2) * ∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 *
              DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                Z' ((N : ℝ) ^ 2 * r) x om := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hdr_term :
      (N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
        ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * D' u x om =
      ∫ r in (0 : ℝ)..t, microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om) := by
    have hcomp := (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t)
      (f := fun u ↦ ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * D' u x om)
      ((N : ℝ) ^ 2)).symm
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hN0 : N ≠ 0 := by omega
    rw [microscopicDriftPairing_def]
    simp only [hN0, ↓reduceIte]
    rw [tsum_eq_sum (s := DiscreteHeat.latticeBox L)
      (fun x hx ↦ by rw [hL_ge x hx, zero_mul])]
    field_simp [hN_ne]
  exact congr_arg₂ (· - ·) (congr_arg₂ (· - ·) rfl hlap_term) hdr_term

/-- Difference of `rescaledCovIntegralBox` on `[s, t]` expressed via rescaled diagonal sums
and `microscopicCovErrorPairing`. -/
lemma rescaledCovIntegralBox_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (om : Ω) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    rescaledCovIntegralBox lam N φ K₀ Z' E' t om -
        rescaledCovIntegralBox lam N φ K₀ Z' E' s om =
      (lam ^ 2 * ∫ r in s..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) +
        ∫ r in s..t,
          microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om) := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsN : (N : ℝ) ^ 2 * s ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) hs.1, mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)⟩
  have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  have hL_ge : ∀ x : ℤ, x ∉ DiscreteHeat.latticeBox L → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ abs_ge_sub_one_phi_eq_zero hK₀ hsupp hN (by
      rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc, not_and_or] at hx
      dsimp only [L] at hx
      push_cast at hx
      rcases hx with hx | hx
      · exact le_trans (by omega) (neg_le_abs _)
      · exact le_trans (by omega) (le_abs_self _))
  have hcad_Z2 : ∀ x : ℤ,
      IsCadlag (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z' u.1 x om ^ 2) := fun x ↦ by
    have heq : (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z' u.1 x om ^ 2) =
        (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z' u.1 x om) *
        (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z' u.1 x om) := by
      ext u; simp [sq]
    rw [heq]; exact (hU.Z'_cad om x).mul (hU.Z'_cad om x)
  have hi_diag : ∀ x : ℤ, IntervalIntegrable
      (fun u ↦ lam ^ 2 * (N : ℝ)⁻¹ * Z' u x om ^ 2)
      volume ((N : ℝ) ^ 2 * s) ((N : ℝ) ^ 2 * t) :=
    fun x ↦ (DiscreteHeat.intervalIntegrable_of_isCadlag (hcad_Z2 x) hsN htN).const_mul _
  have hi_cov_st : ∀ x y : ℤ, IntervalIntegrable
      (fun u ↦ microscopicCovDensity lam N Z' E' u x y om)
      volume ((N : ℝ) ^ 2 * s) ((N : ℝ) ^ 2 * t) := fun x y ↦
    (hU.cov_int om x y ((N : ℝ) ^ 2 * s) hsN).symm.trans
      (hU.cov_int om x y ((N : ℝ) ^ 2 * t) htN)
  have hi_E_st : ∀ x y : ℤ,
      IntervalIntegrable (fun u ↦ E' u x y om) volume ((N : ℝ) ^ 2 * s) ((N : ℝ) ^ 2 * t) :=
    fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy
        have heq : (fun u ↦ E' u x x om) = fun u ↦
            microscopicCovDensity lam N Z' E' u x x om -
              lam ^ 2 * (N : ℝ)⁻¹ * Z' u x om ^ 2 := by
          ext u; simp [microscopicCovDensity_def]
        rw [heq]; exact (hi_cov_st x x).sub (hi_diag x)
      · have heq : (fun u ↦ E' u x y om) = fun u ↦
            microscopicCovDensity lam N Z' E' u x y om := by
          ext u; simp [microscopicCovDensity_def, hxy]
        rw [heq]; exact hi_cov_st x y
  have hsub_st :
      rescaledCovIntegralBox lam N φ K₀ Z' E' t om -
          rescaledCovIntegralBox lam N φ K₀ Z' E' s om =
        ((N : ℝ) ^ 2)⁻¹ * ∫ u in ((N : ℝ) ^ 2 * s)..((N : ℝ) ^ 2 * t),
          ∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              microscopicCovDensity lam N Z' E' u x y om := by
    dsimp only [rescaledCovIntegralBox]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have h_inner : ∀ x ∈ DiscreteHeat.latticeBox L,
        (∑ y ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
            ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * t),
              microscopicCovDensity lam N Z' E' u x y om) -
          (∑ y ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
            ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * s),
              microscopicCovDensity lam N Z' E' u x y om) =
        ∑ y ∈ DiscreteHeat.latticeBox L,
          ∫ u in ((N : ℝ) ^ 2 * s)..((N : ℝ) ^ 2 * t),
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              microscopicCovDensity lam N Z' E' u x y om := fun x _ ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_sub, intervalIntegral.integral_interval_sub_left
        (hU.cov_int om x y _ htN) (hU.cov_int om x y _ hsN),
        intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl h_inner]
    have hsum_out :
        (∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L,
            ∫ u in ((N : ℝ) ^ 2 * s)..((N : ℝ) ^ 2 * t),
              φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                microscopicCovDensity lam N Z' E' u x y om) =
        ∫ u in ((N : ℝ) ^ 2 * s)..((N : ℝ) ^ 2 * t),
          ∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              microscopicCovDensity lam N Z' E' u x y om := by
      have h1 : ∀ x ∈ DiscreteHeat.latticeBox L,
          (∑ y ∈ DiscreteHeat.latticeBox L,
              ∫ u in ((N : ℝ) ^ 2 * s)..((N : ℝ) ^ 2 * t),
                φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                  microscopicCovDensity lam N Z' E' u x y om) =
          ∫ u in ((N : ℝ) ^ 2 * s)..((N : ℝ) ^ 2 * t),
            ∑ y ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                microscopicCovDensity lam N Z' E' u x y om := fun x _ ↦
        (intervalIntegral.integral_finsetSum (μ := volume) (a := (N : ℝ) ^ 2 * s)
          (b := (N : ℝ) ^ 2 * t) (s := DiscreteHeat.latticeBox L)
          fun y _ ↦ (hi_cov_st x y).const_mul _).symm
      rw [Finset.sum_congr rfl h1]
      exact (intervalIntegral.integral_finsetSum (μ := volume) (a := (N : ℝ) ^ 2 * s)
        (b := (N : ℝ) ^ 2 * t) (s := DiscreteHeat.latticeBox L)
        fun x _ ↦ by
          have hsum_i : IntervalIntegrable (∑ y ∈ DiscreteHeat.latticeBox L, fun u ↦
              φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                microscopicCovDensity lam N Z' E' u x y om)
              volume ((N : ℝ) ^ 2 * s) ((N : ℝ) ^ 2 * t) :=
            IntervalIntegrable.sum _ fun y _ ↦ (hi_cov_st x y).const_mul _
          have heq : (fun u ↦ ∑ y ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                microscopicCovDensity lam N Z' E' u x y om) =
              ∑ y ∈ DiscreteHeat.latticeBox L, fun u ↦
                φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                  microscopicCovDensity lam N Z' E' u x y om := by
            ext u; simp only [Finset.sum_apply]
          rw [heq]; exact hsum_i).symm
    rw [hsum_out]
  rw [hsub_st]
  have hcomp := (intervalIntegral.smul_integral_comp_mul_left (a := s) (b := t)
    (f := fun u ↦ ∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L,
      φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
        microscopicCovDensity lam N Z' E' u x y om) ((N : ℝ) ^ 2)).symm
  rw [smul_eq_mul] at hcomp
  rw [hcomp, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hN_ne), one_mul]
  have heq_integrand : ∀ r : ℝ,
      (∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
            microscopicCovDensity lam N Z' E' ((N : ℝ) ^ 2 * r) x y om) =
      lam ^ 2 * ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) +
        microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om) := fun r ↦ by
    have hdiag :
        (∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              (if x = y then lam ^ 2 * (N : ℝ)⁻¹ * Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0)) =
        lam ^ 2 * ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) := by
      have h_in : ∀ x ∈ DiscreteHeat.latticeBox L,
          (∑ y ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                (if x = y then lam ^ 2 * (N : ℝ)⁻¹ * Z' ((N : ℝ) ^ 2 * r) x om ^ 2
                  else 0)) =
          lam ^ 2 * ((N : ℝ)⁻¹ * (φ ((x : ℝ) / (N : ℝ)) ^ 2 *
              Z' ((N : ℝ) ^ 2 * r) x om ^ 2)) := fun x hx ↦ by
        rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [Ne.symm hyx])
          (fun h ↦ absurd hx h)]
        simp only [↓reduceIte]
        ring
      rw [Finset.sum_congr rfl h_in, ← Finset.mul_sum, ← Finset.mul_sum]
    have hoff :
        (∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              E' ((N : ℝ) ^ 2 * r) x y om) =
        microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om) := by
      have hN0 : N ≠ 0 := by omega
      rw [microscopicCovErrorPairing_def]
      simp only [hN0, ↓reduceIte]
      symm
      calc ∑' p : ℤ × ℤ, φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) *
              E' ((N : ℝ) ^ 2 * r) p.1 p.2 om
          = ∑ p ∈ DiscreteHeat.latticeBox L ×ˢ DiscreteHeat.latticeBox L,
              φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) *
                E' ((N : ℝ) ^ 2 * r) p.1 p.2 om :=
            tsum_eq_sum fun p hp ↦ by
              rw [Finset.mem_product, not_and_or] at hp
              rcases hp with hx | hy
              · rw [hL_ge p.1 hx, zero_mul, zero_mul]
              · rw [hL_ge p.2 hy, mul_zero, zero_mul]
        _ = _ := Finset.sum_product' (DiscreteHeat.latticeBox L) (DiscreteHeat.latticeBox L)
              (fun x y ↦ φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                E' ((N : ℝ) ^ 2 * r) x y om)
    simp only [microscopicCovDensity_def, mul_add, Finset.sum_add_distrib]
    rw [hdiag, hoff]
  have hi_diag_r : IntervalIntegrable
      (fun r ↦ lam ^ 2 * ((N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2)) volume s t := by
    have hsum_ii : IntervalIntegrable (∑ x ∈ DiscreteHeat.latticeBox L, fun r ↦
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) volume s t :=
      IntervalIntegrable.sum _ fun x _ ↦ by
        have hii : IntervalIntegrable (fun u ↦ Z' u x om ^ 2) volume
            ((N : ℝ) ^ 2 * s) ((N : ℝ) ^ 2 * t) :=
          DiscreteHeat.intervalIntegrable_of_isCadlag (hcad_Z2 x) hsN htN
        have hcomp := hii.comp_mul_left (c := (N : ℝ) ^ 2)
        rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_ne),
          mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_ne)] at hcomp
        exact hcomp.const_mul _
    have h0 : IntervalIntegrable (fun r ↦ ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) volume s t := by
      have heq : (fun r ↦ ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) =
          ∑ x ∈ DiscreteHeat.latticeBox L, fun r ↦
            φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2 := by
        ext r; simp only [Finset.sum_apply]
      rw [heq]; exact hsum_ii
    exact (h0.const_mul _).const_mul _
  have hi_err_r : IntervalIntegrable
      (fun r ↦ microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)) volume s t := by
    have heq_e : (fun r ↦ microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)) =
        fun r ↦ ∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om := by
      ext r
      have hN0 : N ≠ 0 := by omega
      rw [microscopicCovErrorPairing_def]
      simp only [hN0, ↓reduceIte]
      calc ∑' p : ℤ × ℤ, φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) *
              E' ((N : ℝ) ^ 2 * r) p.1 p.2 om
          = ∑ p ∈ DiscreteHeat.latticeBox L ×ˢ DiscreteHeat.latticeBox L,
              φ ((p.1 : ℝ) / (N : ℝ)) * φ ((p.2 : ℝ) / (N : ℝ)) *
                E' ((N : ℝ) ^ 2 * r) p.1 p.2 om :=
            tsum_eq_sum fun p hp ↦ by
              rw [Finset.mem_product, not_and_or] at hp
              rcases hp with hx | hy
              · rw [hL_ge p.1 hx, zero_mul, zero_mul]
              · rw [hL_ge p.2 hy, mul_zero, zero_mul]
        _ = _ := Finset.sum_product' (DiscreteHeat.latticeBox L) (DiscreteHeat.latticeBox L)
              (fun x y ↦ φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                E' ((N : ℝ) ^ 2 * r) x y om)
    rw [heq_e]
    have hsum_ii : IntervalIntegrable (∑ x ∈ DiscreteHeat.latticeBox L,
        ∑ y ∈ DiscreteHeat.latticeBox L, fun r ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om)
        volume s t :=
      IntervalIntegrable.sum _ fun x _ ↦ IntervalIntegrable.sum _ fun y _ ↦ by
        have hcomp := (hi_E_st x y).comp_mul_left (c := (N : ℝ) ^ 2)
        rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_ne),
          mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_ne)] at hcomp
        exact hcomp.const_mul _
    have heq : (fun r ↦ ∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om) =
        ∑ x ∈ DiscreteHeat.latticeBox L, ∑ y ∈ DiscreteHeat.latticeBox L, fun r ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om := by
      ext r; simp only [Finset.sum_apply]
    rw [heq]; exact hsum_ii
  simp_rw [heq_integrand]
  rw [intervalIntegral.integral_add hi_diag_r hi_err_r, intervalIntegral.integral_const_mul]

end StochasticPairingBridge

end ProbabilityTheory.MicroscopicLimit
