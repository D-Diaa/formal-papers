module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SignFlipCoupling

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Entry Sign-Flip Expectation and Off-Diagonal Monomial Bounds

Pure-proof under standard Lean axioms of the multi-entry sign-flip cancellation bound and
multi-row parity cancellation
bound for linearized sample-covariance resolvent monomials on product entry measures
`Measure.pi (entryRowMeasure ν)`.

## Main declarations

* `ProbabilityTheory.product_entry_signFlip_evalLinComb_integral_le`,
  `ProbabilityTheory.product_entry_signFlip_monomial_integral_le`:
  sharp `O(n^ε * (n^(-3/2))^ℓ * Ψ^c₀)` bound on the `ℓ`-fold sign-flip expectation of any
  resolvent linear combination with at least `c₀` cross-class edges.
-/

public section
noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Private local-law and inner-integral helpers -/

private def localLawEvent (p n : ℕ) (w m m_c : ℂ) (thr : ℝ) : Set (Fin p → Fin n → ℂ) :=
  {X | (∀ i j : Fin p,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j) -
        (if i = j then m else 0)‖ ≤ thr) ∧
    (∀ μ₁ ν₁ : Fin n,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr ν₁) -
        (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ thr) ∧
    (∀ (i : Fin p) (μ₁ : Fin n),
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ thr ∧
      ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ thr)}

private lemma measurableSet_localLawEvent {p n : ℕ} {w : ℂ} (hw : 0 < w.im)
    (m m_c : ℂ) (thr : ℝ) : MeasurableSet (localLawEvent p n w m m_c thr) := by
  have hcont (a b : Fin p ⊕ Fin n) :
      Continuous (fun Y : Fin p → Fin n → ℂ ↦ linearizedResolvent (Matrix.of Y) w a b) := by
    simpa only [zeroRows_empty] using continuous_linearizedResolvent_entry hw.ne' ∅ a b
  have h1 : MeasurableSet {Y : Fin p → Fin n → ℂ | ∀ i j : Fin p,
      ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
        (if i = j then m else 0)‖ ≤ thr} := by
    have heq : {Y : Fin p → Fin n → ℂ | ∀ i j : Fin p,
        ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
          (if i = j then m else 0)‖ ≤ thr} =
        ⋂ i : Fin p, ⋂ j : Fin p,
          {Y | ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl j) -
            (if i = j then m else 0)‖ ≤ thr} := by ext Y; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le ((hcont _ _).sub continuous_const).norm continuous_const).measurableSet
  have h2 : MeasurableSet {Y : Fin p → Fin n → ℂ | ∀ μ₁ ν₁ : Fin n,
      ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
        (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ thr} := by
    have heq : {Y : Fin p → Fin n → ℂ | ∀ μ₁ ν₁ : Fin n,
        ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
          (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ thr} =
        ⋂ μ₁ : Fin n, ⋂ ν₁ : Fin n,
          {Y | ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inr ν₁) -
            (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ thr} := by ext Y; simp
    rw [heq]
    exact MeasurableSet.iInter fun μ₁ ↦ MeasurableSet.iInter fun ν₁ ↦
      (isClosed_le ((hcont _ _).sub continuous_const).norm continuous_const).measurableSet
  have h3 : MeasurableSet {Y : Fin p → Fin n → ℂ | ∀ (i : Fin p) (μ₁ : Fin n),
      ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ thr ∧
      ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ thr} := by
    have heq : {Y : Fin p → Fin n → ℂ | ∀ (i : Fin p) (μ₁ : Fin n),
        ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ thr ∧
        ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ thr} =
        ⋂ i : Fin p, ⋂ μ₁ : Fin n,
          ({Y | ‖linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inr μ₁)‖ ≤ thr} ∩
           {Y | ‖linearizedResolvent (Matrix.of Y) w (Sum.inr μ₁) (Sum.inl i)‖ ≤ thr}) := by
      ext Y; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun μ₁ ↦
      (isClosed_le (hcont _ _).norm continuous_const).measurableSet.inter
        (isClosed_le (hcont _ _).norm continuous_const).measurableSet
  exact h1.inter (h2.inter h3)

private lemma entry_bounds_of_mem_localLawEvent {p n : ℕ} {w m m_c : ℂ}
    {thr C_m C_mc B_all : ℝ} (hthr : thr ≤ 1) (hB1 : 1 ≤ B_all)
    (hCm : C_m + 1 ≤ B_all) (hCmc : C_mc ≤ B_all)
    (hm : ‖m‖ ≤ C_m) (hmc : ‖w * m_c‖ ≤ C_mc - 1)
    {X : Fin p → Fin n → ℂ} (hX : X ∈ localLawEvent p n w m m_c thr) :
    (∀ a b : Fin p ⊕ Fin n, ‖linearizedResolvent (Matrix.of X) w a b‖ ≤ B_all) ∧
    (∀ a b : Fin p ⊕ Fin n, a ≠ b → ‖linearizedResolvent (Matrix.of X) w a b‖ ≤ thr) := by
  refine ⟨fun a b ↦ ?_, fun a b hab ↦ ?_⟩
  · cases a with
    | inl i =>
      cases b with
      | inl j =>
        have h := hX.1 i j
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at h
          have htri := norm_le_norm_sub_add
            (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)) m
          linarith
        · simp only [hij, ↓reduceIte, sub_zero] at h; linarith
      | inr μ₁ => linarith [(hX.2.2 i μ₁).1]
    | inr μ₁ =>
      cases b with
      | inl i => linarith [(hX.2.2 i μ₁).2]
      | inr ν₁ =>
        have h := hX.2.1 μ₁ ν₁
        by_cases hμν : μ₁ = ν₁
        · subst hμν; simp only [↓reduceIte] at h
          have htri := norm_le_norm_sub_add
            (linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr μ₁)) (w * m_c)
          linarith
        · simp only [hμν, ↓reduceIte, sub_zero] at h; linarith
  · cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inl h)
        simpa [hij] using hX.1 i j
      | inr μ₁ => exact (hX.2.2 i μ₁).1
    | inr μ₁ =>
      cases b with
      | inl i => exact (hX.2.2 i μ₁).2
      | inr ν₁ =>
        have hμν : μ₁ ≠ ν₁ := fun h ↦ hab (congrArg Sum.inr h)
        simpa [hμν] using hX.2.1 μ₁ ν₁

private lemma inner_signFlip_norm_le {p n k ℓ : ℕ} {w : ℂ} (hw : 0 < w.im)
    (X : Fin p → Fin n → ℂ) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
    (hinj : Function.Injective (fun s ↦ (rows s, cols s)))
    (L : List (ℂ × ResMonomial p n)) (hk : ∀ t ∈ L, t.2.length = k)
    (ν_sel : Fin ℓ → Measure ℂ) [∀ s, IsProbabilityMeasure (ν_sel s)]
    (hmean : ∀ s, ∫ z : ℂ, z ∂(ν_sel s) = 0)
    (h3 : ∀ s, Integrable (fun z : ℂ ↦ ‖z‖ ^ 3) (ν_sel s))
    (goodX : Set (Fin p → Fin n → ℂ)) (goodZ : Set (Fin ℓ → ℂ))
    {M_good M_bad : ℝ} (hMg : 0 ≤ M_good) (hMb : 0 ≤ M_bad)
    (hZ3_int : Integrable (fun z : Fin ℓ → ℂ ↦ ∏ s : Fin ℓ, ‖z s‖ ^ 3) (Measure.pi ν_sel))
    (hZ_bad_int : Integrable (fun z : Fin ℓ → ℂ ↦
      goodZᶜ.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3) (Measure.pi ν_sel))
    (hH_good : X ∈ goodX → ∀ t : Fin ℓ → ℝ, (∀ s, t s ∈ Set.Icc (0 : ℝ) 1) →
      ∀ z ∈ goodZ,
        ‖∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
          evalLinComb (multiEntryUpdate (zeroEntries (Matrix.of X) rows cols) rows cols
            (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w
            (iterDeriv3LinComb rows cols (signFlipVec S z) L)‖ ≤
        M_good * ∏ s : Fin ℓ, ‖z s‖ ^ 3)
    (hH_bad : ∀ (t : Fin ℓ → ℝ) (z : Fin ℓ → ℂ),
        ‖∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
          evalLinComb (multiEntryUpdate (zeroEntries (Matrix.of X) rows cols) rows cols
            (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w
            (iterDeriv3LinComb rows cols (signFlipVec S z) L)‖ ≤
        M_bad * ∏ s : Fin ℓ, ‖z s‖ ^ 3) :
    ‖∫ z : Fin ℓ → ℂ, (∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
        evalLinComb (flipEntries (Matrix.of (putEntries X rows cols z)) rows cols S) w L)
        ∂(Measure.pi ν_sel)‖ ≤
      (2 : ℝ)⁻¹ ^ ℓ *
        ((M_good + M_bad * goodXᶜ.indicator (fun _ ↦ (1 : ℝ)) X) *
            (∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, ‖z s‖ ^ 3) ∂(Measure.pi ν_sel)) +
          M_bad * (∫ z : Fin ℓ → ℂ,
            (goodZᶜ.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3)
            ∂(Measure.pi ν_sel))) := by
  let μZ := Measure.pi ν_sel
  let μT : Measure (Fin ℓ → ℝ) := Measure.pi fun _ : Fin ℓ ↦ unitIccMeasure
  let H_rem (t : Fin ℓ → ℝ) (z : Fin ℓ → ℂ) : ℂ :=
    ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
      evalLinComb (multiEntryUpdate (zeroEntries (Matrix.of X) rows cols) rows cols
        (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w
        (iterDeriv3LinComb rows cols (signFlipVec S z) L)
  have hF_eq (z : Fin ℓ → ℂ) :
      (∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
        evalLinComb (flipEntries (Matrix.of (putEntries X rows cols z)) rows cols S) w L) =
      ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
        evalLinComb (multiEntryUpdate (zeroEntries (Matrix.of X) rows cols) rows cols
          (signFlipVec S z)) w L :=
    Finset.sum_congr rfl fun S _ ↦ by rw [flipEntries_putEntries_eq X rows cols hinj z S]
  simp_rw [hF_eq]
  rw [integral_signFlip_multi hw (zeroEntries (Matrix.of X) rows cols) rows cols L hk ν_sel
    hmean h3, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set R_const : ℝ :=
    (M_good + M_bad * goodXᶜ.indicator (fun _ ↦ (1 : ℝ)) X) *
        (∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, ‖z s‖ ^ 3) ∂μZ) +
      M_bad * (∫ z : Fin ℓ → ℂ,
        (goodZᶜ.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3) ∂μZ)
  have hT_bound : ∀ᵐ t : Fin ℓ → ℝ ∂μT,
      ‖(∏ s : Fin ℓ, (((1 - t s) ^ 2 : ℝ) : ℂ)) * ∫ z : Fin ℓ → ℂ, H_rem t z ∂μZ‖ ≤ R_const := by
    filter_upwards [ae_mem_unitIcc_pi (ℓ := ℓ)] with t ht
    rw [norm_mul, norm_prod]
    have hwt_le : (∏ s : Fin ℓ, ‖(((1 - t s) ^ 2 : ℝ) : ℂ)‖) ≤ 1 := by
      refine Finset.induction_on (Finset.univ : Finset (Fin ℓ)) (by simp) ?_
      intro a s ha ih
      rw [Finset.prod_insert ha]
      have h1a : ‖(((1 - t a) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [(ht a).1, (ht a).2]
      have h0s : 0 ≤ ∏ x ∈ s, ‖(((1 - t x) ^ 2 : ℝ) : ℂ)‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith [norm_nonneg (((1 - t a) ^ 2 : ℝ) : ℂ)]
    have hz_bound : ‖∫ z : Fin ℓ → ℂ, H_rem t z ∂μZ‖ ≤ R_const := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hH_int_z : Integrable (fun z : Fin ℓ → ℂ ↦ ‖H_rem t z‖) μZ := by
        have hH_cont_z : Continuous (fun z : Fin ℓ → ℂ ↦ H_rem t z) :=
          continuous_finset_sum_complex Finset.univ fun S _ ↦ by
            have hsf_c (s : Fin ℓ) : Continuous (fun z : Fin ℓ → ℂ ↦ signFlipVec S z s) := by
              simp only [signFlipVec_apply]; split_ifs
              · exact (continuous_apply s).neg
              · exact continuous_apply s
            exact continuous_const.mul (continuous_evalLinComb_of_isContLinComb hw
              (fun a b ↦ (continuous_multiEntryUpdate_entry
                  (zeroEntries (Matrix.of X) rows cols) rows cols a b).comp
                (continuous_const.prodMk (continuous_pi hsf_c)))
              (isContLinComb_iterDeriv3LinComb rows cols hsf_c (isContLinComb_const L)))
        exact (hZ3_int.const_mul M_bad).mono' hH_cont_z.norm.aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hH_bad t z)
      have hdom_int : Integrable (fun z : Fin ℓ → ℂ ↦
          (M_good + M_bad * goodXᶜ.indicator (fun _ ↦ (1 : ℝ)) X) * (∏ s : Fin ℓ, ‖z s‖ ^ 3) +
            M_bad * (goodZᶜ.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3)) μZ :=
        (hZ3_int.const_mul _).add (hZ_bad_int.const_mul _)
      refine (integral_mono hH_int_z hdom_int fun z ↦ ?_).trans_eq ?_
      · have hprod_nn : 0 ≤ ∏ s : Fin ℓ, ‖z s‖ ^ 3 :=
          Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 3
        have hX_nn : 0 ≤ M_bad * goodXᶜ.indicator (fun _ ↦ (1 : ℝ)) X *
            ∏ s : Fin ℓ, ‖z s‖ ^ 3 :=
          mul_nonneg (mul_nonneg hMb (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) X)) hprod_nn
        have hZ_nn : 0 ≤ M_bad * (goodZᶜ.indicator (fun _ ↦ (1 : ℝ)) z *
            ∏ s : Fin ℓ, ‖z s‖ ^ 3) :=
          mul_nonneg hMb (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) hprod_nn)
        by_cases hXz : X ∈ goodX ∧ z ∈ goodZ
        · have h1 := hH_good hXz.1 t ht z hXz.2; linarith
        · have h1 := hH_bad t z
          have hG_nn : 0 ≤ M_good * ∏ s : Fin ℓ, ‖z s‖ ^ 3 := mul_nonneg hMg hprod_nn
          by_cases hX' : X ∈ goodX
          · have hz' : z ∈ goodZᶜ := fun hz ↦ hXz ⟨hX', hz⟩
            simp only [Set.indicator_of_mem hz', one_mul]; linarith
          · have hXc : X ∈ goodXᶜ := hX'
            simp only [Set.indicator_of_mem hXc, mul_one]; linarith
      · rw [integral_add (hZ3_int.const_mul _) (hZ_bad_int.const_mul _),
          integral_const_mul, integral_const_mul]
    calc (∏ s : Fin ℓ, ‖(((1 - t s) ^ 2 : ℝ) : ℂ)‖) * ‖∫ z : Fin ℓ → ℂ, H_rem t z ∂μZ‖
        ≤ 1 * R_const := mul_le_mul hwt_le hz_bound (norm_nonneg _) zero_le_one
      _ = R_const := one_mul _
  refine (norm_integral_le_integral_norm _).trans ?_
  have hT_int : Integrable (fun t : Fin ℓ → ℝ ↦
      ‖(∏ s : Fin ℓ, (((1 - t s) ^ 2 : ℝ) : ℂ)) * ∫ z : Fin ℓ → ℂ, H_rem t z ∂μZ‖) μT := by
    have hfull := integrable_iterDeriv3_weighted (zeroEntries (Matrix.of X) rows cols) hw
      rows cols L hk ν_sel h3
    have hsec := hfull.integral_prod_left
    have heq : (fun t : Fin ℓ → ℝ ↦
        ‖(∏ s : Fin ℓ, (((1 - t s) ^ 2 : ℝ) : ℂ)) * ∫ z : Fin ℓ → ℂ, H_rem t z ∂μZ‖) =
        fun t ↦ ‖∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, (((1 - t s) ^ 2 : ℝ) : ℂ)) * H_rem t z ∂μZ‖ :=
      funext fun t ↦ by rw [integral_const_mul]
    rw [heq]; exact hsec.norm
  exact (integral_mono_ae hT_int (integrable_const R_const) hT_bound).trans (by simp)

/-- Pure real-algebra assembly combining the good-event and bad-event sign-flip remainder bounds
into `L_len * C * n^ε * (n^(-3/2))^ℓ * Ψ^c₀`. -/
private lemma signFlip_assemble_bound {k ℓ c₀ : ℕ}
    {n_r L_len C B_all C_det c_ψ Ψ ε ε₁ D m3 m6 I_Z3 I_badZ p_badX : ℝ}
    (hn1 : 1 ≤ n_r) (hL_nn : 0 ≤ L_len) (hC : 0 ≤ C) (hB1 : 1 ≤ B_all) (hCdet : 1 ≤ C_det)
    (hcψ : 0 < c_ψ) (hΨ_nn : 0 ≤ Ψ) (hΨ_ge : (c_ψ * Real.sqrt n_r)⁻¹ ≤ Ψ)
    (hε : 0 < ε) (hε₁_mul : (c₀ : ℝ) * ε₁ ≤ ε / 4)
    (hD_eq : D = 2 * ((k + 3 * ℓ + c₀ : ℕ) : ℝ) + 4)
    (hm3 : 0 ≤ m3) (hm6 : 0 ≤ m6)
    (hI3_nn : 0 ≤ I_Z3) (hI3_le : I_Z3 ≤ m3 ^ ℓ * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ)
    (hIb_le : I_badZ ≤ ((ℓ : ℝ) + m6 ^ ℓ) * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * n_r ^ (-(D / 2)))
    (hpX_le : p_badX ≤ ((ℓ : ℝ) + 1) * n_r ^ (-D))
    (hNg : 2 * (((8 * (k + 3 * ℓ) ^ 3) ^ ℓ : ℝ) *
      (2 * B_all) ^ (k + 3 * ℓ - c₀) * 2 ^ c₀ * m3 ^ ℓ) * n_r ^ (-(ε / 2)) ≤ 1)
    (hNb : 2 * (((8 * (k + 3 * ℓ) ^ 3) ^ ℓ : ℝ) * C_det ^ (k + 3 * ℓ) *
      (m3 ^ ℓ + 1 + m6 ^ ℓ) * (2 * (ℓ : ℝ) + 1) * c_ψ ^ c₀) * n_r ^ (-(1 : ℝ)) ≤ 1) :
    let M_good := (2 : ℝ) ^ ℓ * ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * L_len) * C *
      (2 * B_all) ^ (k + 3 * ℓ - c₀) * (2 * (n_r ^ ε₁ * Ψ)) ^ c₀
    let M_bad := (2 : ℝ) ^ ℓ * ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * L_len) * C *
      (C_det * n_r) ^ (k + 3 * ℓ)
    (2 : ℝ)⁻¹ ^ ℓ * ((M_good + M_bad * p_badX) * I_Z3 + M_bad * I_badZ) ≤
      L_len * C * n_r ^ ε * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * Ψ ^ c₀ := by
  intro M_good M_bad
  have hn_pos : 0 < n_r := zero_lt_one.trans_le hn1
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  set K_good : ℝ := ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ : ℝ) *
      (2 * B_all) ^ (k + 3 * ℓ - c₀) * 2 ^ c₀ * m3 ^ ℓ
  set K_bad : ℝ := ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ : ℝ) * C_det ^ (k + 3 * ℓ) *
      (m3 ^ ℓ + 1 + m6 ^ ℓ) * (2 * (ℓ : ℝ) + 1) * c_ψ ^ c₀
  set S_base : ℝ := L_len * C * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * Ψ ^ c₀
  have hS_nn : 0 ≤ S_base := by positivity
  have hinv2 : ((2 : ℝ)⁻¹ ^ ℓ) * (2 : ℝ) ^ ℓ = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have hgood_part : (2 : ℝ)⁻¹ ^ ℓ * (M_good * I_Z3) ≤ (1 / 2) * (n_r ^ ε * S_base) := by
    have hKg_le : K_good ≤ (1 / 2) * n_r ^ (ε / 2) := by
      have h1 : (2 * K_good) * n_r ^ (-(ε / 2)) ≤ 1 := hNg
      rw [Real.rpow_neg hn_pos.le] at h1
      have h2 := (mul_inv_le_iff₀ (Real.rpow_pos_of_pos hn_pos (ε / 2))).mp h1
      linarith
    have hpow_c₀ : (n_r ^ ε₁) ^ c₀ ≤ n_r ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (hε₁_mul.trans (by linarith))
    have hadd : n_r ^ (ε / 2) * n_r ^ (ε / 2) = n_r ^ ε := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc (2 : ℝ)⁻¹ ^ ℓ * (M_good * I_Z3)
        ≤ (2 : ℝ)⁻¹ ^ ℓ * (M_good * (m3 ^ ℓ * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI3_le (by positivity))
            (by positivity)
      _ = ((2 : ℝ)⁻¹ ^ ℓ * (2 : ℝ) ^ ℓ) * (K_good * (n_r ^ ε₁) ^ c₀) * S_base := by
          dsimp only [M_good, K_good, S_base]; rw [mul_pow, mul_pow]; ring
      _ = (K_good * (n_r ^ ε₁) ^ c₀) * S_base := by rw [hinv2, one_mul]
      _ ≤ ((1 / 2) * n_r ^ (ε / 2) * n_r ^ (ε / 2)) * S_base :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hKg_le hpow_c₀ (by positivity) (by positivity)) hS_nn
      _ = (1 / 2) * ((n_r ^ (ε / 2) * n_r ^ (ε / 2)) * S_base) := by ring
      _ = (1 / 2) * (n_r ^ ε * S_base) := by rw [hadd]
  have hbad_part : (2 : ℝ)⁻¹ ^ ℓ * (M_bad * p_badX * I_Z3 + M_bad * I_badZ) ≤
      (1 / 2) * (n_r ^ ε * S_base) := by
    have hD_half : n_r ^ (-D) ≤ n_r ^ (-(D / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hpX_I3 : p_badX * I_Z3 ≤
        ((ℓ : ℝ) + 1) * m3 ^ ℓ * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * n_r ^ (-(D / 2)) := by
      calc p_badX * I_Z3
          ≤ (((ℓ : ℝ) + 1) * n_r ^ (-D)) * (m3 ^ ℓ * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ) :=
            mul_le_mul hpX_le hI3_le hI3_nn (by positivity)
        _ ≤ (((ℓ : ℝ) + 1) * n_r ^ (-(D / 2))) * (m3 ^ ℓ * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hD_half (by positivity)) (by positivity)
        _ = _ := by ring
    have hcomb : p_badX * I_Z3 + I_badZ ≤
        (m3 ^ ℓ + 1 + m6 ^ ℓ) * (2 * (ℓ : ℝ) + 1) *
          (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * n_r ^ (-(D / 2)) := by
      have hcoef : ((ℓ : ℝ) + 1) * m3 ^ ℓ + ((ℓ : ℝ) + m6 ^ ℓ) ≤
          (m3 ^ ℓ + 1 + m6 ^ ℓ) * (2 * (ℓ : ℝ) + 1) := by
        have h3nn : 0 ≤ m3 ^ ℓ := by positivity
        have h6nn : 0 ≤ m6 ^ ℓ := by positivity
        have hℓnn : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        nlinarith
      calc p_badX * I_Z3 + I_badZ
          ≤ ((ℓ : ℝ) + 1) * m3 ^ ℓ * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * n_r ^ (-(D / 2)) +
              ((ℓ : ℝ) + m6 ^ ℓ) * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * n_r ^ (-(D / 2)) :=
            add_le_add hpX_I3 hIb_le
        _ = (((ℓ : ℝ) + 1) * m3 ^ ℓ + ((ℓ : ℝ) + m6 ^ ℓ)) *
              ((n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * n_r ^ (-(D / 2))) := by ring
        _ ≤ ((m3 ^ ℓ + 1 + m6 ^ ℓ) * (2 * (ℓ : ℝ) + 1)) *
              ((n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * n_r ^ (-(D / 2))) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = _ := by ring
    have hΨ_inv : 1 ≤ c_ψ ^ c₀ * n_r ^ c₀ * Ψ ^ c₀ := by
      have h1 : 1 ≤ c_ψ * Real.sqrt n_r * Ψ := by
        have := mul_le_mul_of_nonneg_left hΨ_ge (by positivity : 0 ≤ c_ψ * Real.sqrt n_r)
        rw [mul_inv_cancel₀ (by positivity)] at this; exact this
      have hsq_le : Real.sqrt n_r ≤ n_r := by
        calc Real.sqrt n_r ≤ Real.sqrt (n_r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = n_r := Real.sqrt_sq hn_pos.le
      calc (1 : ℝ) ≤ (c_ψ * Real.sqrt n_r * Ψ) ^ c₀ := one_le_pow₀ h1
        _ ≤ (c_ψ * n_r * Ψ) ^ c₀ :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hcψ.le) hΨ_nn) c₀
        _ = c_ψ ^ c₀ * n_r ^ c₀ * Ψ ^ c₀ := by rw [mul_pow, mul_pow]
    have hexp_le : n_r ^ (k + 3 * ℓ) * n_r ^ c₀ * n_r ^ (-(D / 2)) ≤ n_r ^ (-(1 : ℝ)) := by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [hD_eq]; push_cast; linarith
    have hKb_le : K_bad * n_r ^ (-(1 : ℝ)) ≤ 1 / 2 := by linarith
    have hnε_ge1 : 1 ≤ n_r ^ ε := Real.one_le_rpow hn1 hε.le
    calc (2 : ℝ)⁻¹ ^ ℓ * (M_bad * p_badX * I_Z3 + M_bad * I_badZ)
        = (2 : ℝ)⁻¹ ^ ℓ * M_bad * (p_badX * I_Z3 + I_badZ) := by ring
      _ ≤ (2 : ℝ)⁻¹ ^ ℓ * M_bad *
            ((m3 ^ ℓ + 1 + m6 ^ ℓ) * (2 * (ℓ : ℝ) + 1) *
              (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * n_r ^ (-(D / 2))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ ≤ ((2 : ℝ)⁻¹ ^ ℓ * M_bad *
            ((m3 ^ ℓ + 1 + m6 ^ ℓ) * (2 * (ℓ : ℝ) + 1) *
              (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * n_r ^ (-(D / 2)))) *
            (c_ψ ^ c₀ * n_r ^ c₀ * Ψ ^ c₀) :=
          le_mul_of_one_le_right (by positivity) hΨ_inv
      _ = ((2 : ℝ)⁻¹ ^ ℓ * (2 : ℝ) ^ ℓ) *
            (K_bad * (n_r ^ (k + 3 * ℓ) * n_r ^ c₀ * n_r ^ (-(D / 2)))) * S_base := by
          dsimp only [M_bad, K_bad, S_base]; rw [mul_pow]; ring
      _ = (K_bad * (n_r ^ (k + 3 * ℓ) * n_r ^ c₀ * n_r ^ (-(D / 2)))) * S_base := by
          rw [hinv2, one_mul]
      _ ≤ (K_bad * n_r ^ (-(1 : ℝ))) * S_base :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hS_nn
      _ ≤ (1 / 2) * S_base := mul_le_mul_of_nonneg_right hKb_le hS_nn
      _ = (1 / 2) * (1 * S_base) := by rw [one_mul]
      _ ≤ (1 / 2) * (n_r ^ ε * S_base) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnε_ge1 hS_nn) (by norm_num)
  calc (2 : ℝ)⁻¹ ^ ℓ * ((M_good + M_bad * p_badX) * I_Z3 + M_bad * I_badZ)
      = (2 : ℝ)⁻¹ ^ ℓ * (M_good * I_Z3) +
          (2 : ℝ)⁻¹ ^ ℓ * (M_bad * p_badX * I_Z3 + M_bad * I_badZ) := by ring
    _ ≤ (1 / 2) * (n_r ^ ε * S_base) + (1 / 2) * (n_r ^ ε * S_base) :=
        add_le_add hgood_part hbad_part
    _ = L_len * C * n_r ^ ε * (n_r ^ (-(3 : ℝ) / 2)) ^ ℓ * Ψ ^ c₀ := by dsimp only [S_base]; ring

/-! ### Main Multi-Entry Sign-Flip Expectation Bound -/

/-- **Multi-Entry Sign-Flip Expectation Bound on Product Entry Measures.**
For `X ~ Measure.pi (entryRowMeasure ν)` with independent centered entries of variance `n⁻¹` and
uniform rescaled moment bounds `μ`, pairwise distinct coordinates `(rows s, cols s)` (`s : Fin ℓ`),
any class-representative map `rep` identifying `Sum.inl (rows s)` with `Sum.inr (cols s)`, and any
linear combination `L` of length-`k` resolvent monomials with coefficient bound `C` and at least
`c₀` cross-class edges, the `ℓ`-fold sign-flip expectation satisfies
`‖∫ ∑ S, (-1)^|S| evalLinComb (flipEntries X rows cols S) w L ∂P‖ ≤`
`L.length * C * n^ε * (n^(-3/2))^ℓ * Ψ^c₀`
uniformly over `w ∈ mpSpectralDomain n τ` for all `n ≥ N₀(γMin, γMax, μ, τ, ε, k, ℓ, c₀)`. -/
theorem product_entry_signFlip_evalLinComb_integral_le {γMin γMax τ ε : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (μ : ℕ → ℝ) (k ℓ c₀ : ℕ) (hc₀ : c₀ ≤ k) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n),
      Function.Injective (fun s ↦ (rows s, cols s)) →
      ∀ (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n),
      (∀ s : Fin ℓ, rep (Sum.inl (rows s)) = rep (Sum.inr (cols s))) →
      ∀ (L : List (ℂ × ResMonomial p n)) {C : ℝ}, 0 ≤ C →
      (∀ t ∈ L, ‖t.1‖ ≤ C ∧ t.2.length = k ∧ c₀ ≤ crossCount rep t.2) →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let P := Measure.pi (entryRowMeasure ν)
      let Ψ := mpControl 1 ((p : ℝ) / n) n w
      ‖∫ X : Fin p → Fin n → ℂ,
          (∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
            evalLinComb (flipEntries (Matrix.of X) rows cols S) w L) ∂P‖ ≤
        (L.length : ℝ) * C * (n : ℝ) ^ ε *
          ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ * Ψ ^ c₀ := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set ε₁ : ℝ := min (ε / (4 * ((c₀ : ℝ) + 1))) (τ / 8)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by linarith [hτ.1])
  have hε₁_le_τ4 : ε₁ ≤ τ / 4 := (min_le_right _ _).trans (by linarith [hτ.1])
  have hε₁_mul_c₀ : (c₀ : ℝ) * ε₁ ≤ ε / 4 := by
    have h1 : ε₁ ≤ ε / (4 * ((c₀ : ℝ) + 1)) := min_le_left _ _
    have hc1 : (0 : ℝ) < (c₀ : ℝ) + 1 := by positivity
    calc (c₀ : ℝ) * ε₁ ≤ ((c₀ : ℝ) + 1) * (ε / (4 * ((c₀ : ℝ) + 1))) :=
          mul_le_mul (by linarith) h1 hε₁_pos.le hc1.le
      _ = ε / 4 := by field_simp [hc1.ne']
  set D : ℝ := 2 * ((k + 3 * ℓ + c₀ : ℕ) : ℝ) + 4
  have hD_pos : 0 < D := by positivity
  set r_tail : ℕ := max 1 (Nat.ceil ((D + 1) / (ε₁ / 2)) + 1)
  have hr_ge1 : 1 ≤ r_tail := le_max_left _ _
  have hr_mul : D + 1 ≤ (r_tail : ℝ) * (ε₁ / 2) := by
    have hceil : (D + 1) / (ε₁ / 2) ≤ (r_tail : ℝ) := by
      have h1 : Nat.ceil ((D + 1) / (ε₁ / 2)) ≤ r_tail :=
        (Nat.le_succ _).trans (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    exact (div_le_iff₀ (by positivity : 0 < ε₁ / 2)).mp hceil
  set C_m : ℝ := mpMaxStieltjes γMin τ
  set C_mc : ℝ := mpMaxNorm γMax τ * C_m * γMax + 1 + γMax + 1
  set B_all : ℝ := max (C_m + 1) C_mc
  have hB_all_ge1 : 1 ≤ B_all := by
    have hms := mpMaxStieltjes_pos hγMin hτ.1
    exact le_trans (by linarith) (le_max_left _ _)
  set c_ψ : ℝ := τ⁻¹ + 1 + Real.sqrt γMax
  have hc_ψ_pos : 0 < c_ψ := by have : 0 < τ⁻¹ := inv_pos.mpr hτ.1; positivity
  set C_det : ℝ := max 1 τ⁻¹
  have hC_det_ge1 : 1 ≤ C_det := le_max_left _ _
  set K_good : ℝ := ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ : ℝ) *
      (2 * B_all) ^ (k + 3 * ℓ - c₀) * 2 ^ c₀ * (max (μ 3) 0) ^ ℓ
  set K_bad : ℝ := ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ : ℝ) * C_det ^ (k + 3 * ℓ) *
      ((max (μ 3) 0) ^ ℓ + 1 + (max (μ 6) 0) ^ ℓ) * (2 * (ℓ : ℝ) + 1) * c_ψ ^ c₀
  obtain ⟨N_law, hN_law, hlaw⟩ := product_entry_linearizedResolvent_local_law
    hγMin hγ_le hτ hε₁_pos hD_pos μ
  obtain ⟨N_ψ, _, hN_ψ⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := Real.sqrt C_m + 1) (α := τ / 4) (by linarith [hτ.1])
  obtain ⟨N_w1, _, hN_w1⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 8 * B_all) (α := (1 - ε₁) / 2) (by linarith [hτ.2, hε₁_le_τ4])
  obtain ⟨N_w2, _, hN_w2⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 16 * (ℓ : ℝ) * B_all ^ 2 * c_ψ) (α := ε₁ / 2) (by positivity)
  obtain ⟨N_t, _, hN_t⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := max (μ r_tail) 0 * 2 ^ r_tail) (α := 1) one_pos
  obtain ⟨N_g, _, hN_g⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2 * K_good) (α := ε / 2) (by positivity)
  obtain ⟨N_b, _, hN_b⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2 * K_bad) (α := 1) one_pos
  set N₀ : ℕ := max (max (max N_law N_ψ) (max N_w1 N_w2)) (max (max N_t N_g) N_b)
  refine ⟨N₀, le_trans hN_law (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))), ?_⟩
  intro n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom rows cols hinj rep hrep L C hC hL w hw
  have hn1 : 1 ≤ n := le_trans (le_trans hN_law (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _)))) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hw_unp := (mpSpectralDomain_def n τ w).mp hw
  have hw_im : 0 < w.im := hw_unp.1
  have hγ_pos : 0 < (p : ℝ) / n := hγMin.trans_le hγ_lo
  set γ : ℝ := (p : ℝ) / n
  set P := Measure.pi (entryRowMeasure ν)
  set Ψ := mpControl 1 γ n w
  have hΨ_nn : 0 ≤ Ψ := mpControl_nonneg 1 γ n hw_im.le
  have hΨ_ge : (c_ψ * Real.sqrt n)⁻¹ ≤ Ψ := inv_sqrt_mul_le_mpControl hγ_pos hγ_hi hτ hn1 hw
  have hdom_all := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn1 hw_im hw_unp.2.1
    (hw_unp.2.2.1.trans (inv_le_mpMaxNorm_self hτ.1))
  have hΨ_small : (n : ℝ) ^ ε₁ * Ψ ≤ 1 := by
    have hnη_ge : (n : ℝ) ^ τ ≤ (n : ℝ) * w.im := by
      calc (n : ℝ) ^ τ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) + τ) := by
            rw [← Real.rpow_one_add' hn_pos.le (by linarith [hτ.1])]; congr 1; ring
        _ ≤ (n : ℝ) * w.im := mul_le_mul_of_nonneg_left hw_unp.2.2.2.1 hn_pos.le
    have hΨ_le : Ψ ≤ (Real.sqrt C_m + 1) * (n : ℝ) ^ (-(τ / 2)) := by
      dsimp only [Ψ]; rw [mpControl_def]
      have him_le : (mpStieltjesScaled 1 γ w).im ≤ C_m := (Complex.im_le_norm _).trans hdom_all.1
      have h1' : Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) ≤
          Real.sqrt C_m * (n : ℝ) ^ (-(τ / 2)) := by
        calc _ ≤ Real.sqrt (C_m / (n : ℝ) ^ τ) :=
              Real.sqrt_le_sqrt (div_le_div₀ (mpMaxStieltjes_pos hγMin hτ.1).le him_le
                (Real.rpow_pos_of_pos hn_pos τ) hnη_ge)
          _ = Real.sqrt C_m / Real.sqrt ((n : ℝ) ^ τ) :=
              Real.sqrt_div (mpMaxStieltjes_pos hγMin hτ.1).le _
          _ = Real.sqrt C_m * (n : ℝ) ^ (-(τ / 2)) := by
              rw [Real.sqrt_eq_rpow ((n : ℝ) ^ τ), ← Real.rpow_mul hn_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hn_pos.le]; congr 2; ring
      have h2' : ((n : ℝ) * w.im)⁻¹ ≤ (n : ℝ) ^ (-(τ / 2)) := by
        calc ((n : ℝ) * w.im)⁻¹ ≤ ((n : ℝ) ^ τ)⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos τ) hnη_ge
          _ = (n : ℝ) ^ (-τ) := (Real.rpow_neg hn_pos.le τ).symm
          _ ≤ (n : ℝ) ^ (-(τ / 2)) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])
      linarith
    have hpow_le : (n : ℝ) ^ ε₁ ≤ (n : ℝ) ^ (τ / 4) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hε₁_le_τ4
    have hnψ := hN_ψ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_left _ _) |>.trans hn)
    calc (n : ℝ) ^ ε₁ * Ψ
        ≤ (n : ℝ) ^ (τ / 4) * ((Real.sqrt C_m + 1) * (n : ℝ) ^ (-(τ / 2))) :=
          mul_le_mul hpow_le hΨ_le hΨ_nn (by positivity)
      _ = (Real.sqrt C_m + 1) * (n : ℝ) ^ (-(τ / 4)) := by
          rw [mul_left_comm, ← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ 1 := hnψ
  have hdet_le (Y : Matrix (Fin p) (Fin n) ℂ) (a b : Fin p ⊕ Fin n) :
      ‖linearizedResolvent Y w a b‖ ≤ C_det * (n : ℝ) := by
    have h1 := norm_linearizedResolvent_apply_le Y hw_im a b
    have hnum : max 1 ‖w‖ ≤ C_det :=
      max_le (le_max_left _ _) (hw_unp.2.2.1.trans (le_max_right _ _))
    have hinv_im : w.im⁻¹ ≤ (n : ℝ) := by
      have hge : (n : ℝ) ^ (-(1 : ℝ)) ≤ w.im :=
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])).trans hw_unp.2.2.2.1
      rw [Real.rpow_neg_one] at hge
      exact (inv_le_comm₀ hw_im hn_pos).mpr hge
    calc ‖linearizedResolvent Y w a b‖ ≤ max 1 ‖w‖ / w.im := h1
      _ = max 1 ‖w‖ * w.im⁻¹ := div_eq_mul_inv _ _
      _ ≤ C_det * (n : ℝ) := mul_le_mul hnum hinv_im (inv_nonneg.mpr hw_im.le) (by positivity)
  set δ : ℝ := (n : ℝ) ^ ((ε₁ - 1) / 2)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn_pos _
  have h8δ : 8 * B_all * δ ≤ 1 := by
    have h := hN_w1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_left _ _) |>.trans hn)
    simpa only [δ, show -((1 - ε₁) / 2) = (ε₁ - 1) / 2 by ring] using h
  have h16δ : 16 * (ℓ : ℝ) * B_all ^ 2 * δ ≤ (n : ℝ) ^ ε₁ * Ψ := by
    have h := hN_w2 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_left _ _) |>.trans hn)
    have hδ_eq : δ = (n : ℝ) ^ (-(ε₁ / 2)) * ((n : ℝ) ^ ε₁ * (Real.sqrt n)⁻¹) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
        ← Real.rpow_add hn_pos]
      dsimp only [δ]; congr 1; ring
    have hle_c : 16 * (ℓ : ℝ) * B_all ^ 2 * (n : ℝ) ^ (-(ε₁ / 2)) ≤ c_ψ⁻¹ := calc
      16 * (ℓ : ℝ) * B_all ^ 2 * (n : ℝ) ^ (-(ε₁ / 2))
          = (16 * (ℓ : ℝ) * B_all ^ 2 * c_ψ * (n : ℝ) ^ (-(ε₁ / 2))) * c_ψ⁻¹ := by
            field_simp [hc_ψ_pos.ne']
      _ ≤ 1 * c_ψ⁻¹ := mul_le_mul_of_nonneg_right h (by positivity)
      _ = c_ψ⁻¹ := one_mul _
    calc 16 * (ℓ : ℝ) * B_all ^ 2 * δ
        = (16 * (ℓ : ℝ) * B_all ^ 2 * (n : ℝ) ^ (-(ε₁ / 2))) *
            ((n : ℝ) ^ ε₁ * (Real.sqrt n)⁻¹) := by rw [hδ_eq]; ring
      _ ≤ c_ψ⁻¹ * ((n : ℝ) ^ ε₁ * (Real.sqrt n)⁻¹) :=
          mul_le_mul_of_nonneg_right hle_c (by positivity)
      _ = (n : ℝ) ^ ε₁ * (c_ψ * Real.sqrt n)⁻¹ := by rw [mul_inv]; ring
      _ ≤ (n : ℝ) ^ ε₁ * Ψ := mul_le_mul_of_nonneg_left hΨ_ge (by positivity)
  -- Coupling `(X, z) ~ P.prod μZ`
  let ν_sel : Fin ℓ → Measure ℂ := fun s ↦ ν (rows s) (cols s)
  let μZ : Measure (Fin ℓ → ℂ) := Measure.pi ν_sel
  let F : (Fin p → Fin n → ℂ) → ℂ := fun X ↦
    ∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
      evalLinComb (flipEntries (Matrix.of X) rows cols S) w L
  have hF_cont : Continuous F :=
    continuous_finset_sum_complex Finset.univ fun S _ ↦
      continuous_const.mul (continuous_evalLinComb_of_isContLinComb hw_im
        (continuous_flipEntries_entry rows cols S) (isContLinComb_const L))
  have hF_int : Integrable F P := by
    refine (integrable_const ((Fintype.card (Finset (Fin ℓ)) : ℝ) *
        ((L.length : ℝ) * C * (C_det * n) ^ k))).mono' hF_cont.aestronglyMeasurable
      (ae_of_all _ fun X ↦ (norm_sum_le _ _).trans ?_)
    have hle : ∀ S ∈ (Finset.univ : Finset (Finset (Fin ℓ))),
        ‖((-1 : ℂ) ^ S.card) * evalLinComb (flipEntries (Matrix.of X) rows cols S) w L‖ ≤
          (L.length : ℝ) * C * (C_det * n) ^ k := fun S _ ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      simpa using norm_evalLinComb_le (flipEntries (Matrix.of X) rows cols S) w rep L
        hC (by positivity) le_rfl (one_le_mul_of_one_le_of_one_le hC_det_ge1 hn_ge1)
        (Nat.zero_le k) (fun t ht ↦ ⟨(hL t ht).1, (hL t ht).2.1, Nat.zero_le _⟩)
        (hdet_le _) (fun a b _ ↦ hdet_le _ a b)
    exact (Finset.sum_le_sum hle).trans (by simp)
  have hmp_put := measurePreserving_putEntries ν rows cols
  have hF_prod_int : Integrable (fun q : (Fin p → Fin n → ℂ) × (Fin ℓ → ℂ) ↦
      F (putEntries q.1 rows cols q.2)) (P.prod μZ) :=
    hmp_put.integrable_comp_of_integrable hF_int
  have hstep1 : ∫ X : Fin p → Fin n → ℂ, F X ∂P =
      ∫ X : Fin p → Fin n → ℂ, (∫ z : Fin ℓ → ℂ, F (putEntries X rows cols z) ∂μZ) ∂P := by
    have hmap : ∫ X : Fin p → Fin n → ℂ, F X ∂P =
        ∫ q : (Fin p → Fin n → ℂ) × (Fin ℓ → ℂ), F (putEntries q.1 rows cols q.2) ∂(P.prod μZ) := by
      have hmap_eq : Measure.map (fun q : (Fin p → Fin n → ℂ) × (Fin ℓ → ℂ) ↦
          putEntries q.1 rows cols q.2) (P.prod μZ) = P := hmp_put.map_eq
      conv_lhs => rw [← hmap_eq]
      exact integral_map hmp_put.measurable.aemeasurable hF_cont.aestronglyMeasurable
    rw [hmap, integral_prod _ hF_prod_int]
  -- Good events and tail bounds
  set m := mpStieltjesScaled 1 γ w
  set m_c := mpCompanionStieltjesScaled 1 γ w
  let S_law := localLawEvent p n w m m_c ((n : ℝ) ^ ε₁ * Ψ)
  let goodX : Set (Fin p → Fin n → ℂ) := S_law ∩ {X | ∀ s : Fin ℓ, ‖X (rows s) (cols s)‖ ≤ δ / 2}
  let goodZ : Set (Fin ℓ → ℂ) := {z | ∀ s : Fin ℓ, ‖z s‖ ≤ δ / 2}
  have hS_law_prob : P.real S_lawᶜ ≤ (n : ℝ) ^ (-D) :=
    hlaw n p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _) |>.trans hn) hp hγ_lo hγ_hi ν hmean hvar hmom hw
  have htail_entry (i : Fin p) (μ' : Fin n) :
      (ν i μ').real {z : ℂ | δ / 2 < ‖z‖} ≤ (n : ℝ) ^ (-D) := by
    have ht := entry_norm_tail_le hn1 (ν := ν i μ') (by positivity : 0 < δ / 2)
      (hmom i μ' r_tail hr_ge1).1 (hmom i μ' r_tail hr_ge1).2
    refine ht.trans ?_
    have hbase : Real.sqrt n * (δ / 2) = (n : ℝ) ^ (ε₁ / 2) / 2 := by
      rw [Real.sqrt_eq_rpow, ← mul_div_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
    rw [hbase, div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have hpow_ge : (n : ℝ) ^ (D + 1) ≤ ((n : ℝ) ^ (ε₁ / 2)) ^ r_tail := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hr_mul
    have hNt := hN_t n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_right _ _) |>.trans hn)
    have hmul : max (μ r_tail) 0 * 2 ^ r_tail ≤ (n : ℝ) := by
      have h1 : (max (μ r_tail) 0 * 2 ^ r_tail) * (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 := hNt
      rw [Real.rpow_neg_one] at h1
      calc max (μ r_tail) 0 * 2 ^ r_tail
          = ((max (μ r_tail) 0 * 2 ^ r_tail) * (n : ℝ)⁻¹) * (n : ℝ) := by
            field_simp [hn_pos.ne']
        _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hn_pos.le
        _ = (n : ℝ) := one_mul _
    calc max (μ r_tail) 0 * 2 ^ r_tail ≤ (n : ℝ) := hmul
      _ = (n : ℝ) ^ (-D) * (n : ℝ) ^ (D + 1) := by
          rw [← Real.rpow_add hn_pos]; ring_nf; exact (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (-D) * ((n : ℝ) ^ (ε₁ / 2)) ^ r_tail :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  have hgoodX_meas : MeasurableSet goodX := by
    have h4 : MeasurableSet
        {X : Fin p → Fin n → ℂ | ∀ s : Fin ℓ, ‖X (rows s) (cols s)‖ ≤ δ / 2} := by
      have heq : {X : Fin p → Fin n → ℂ | ∀ s : Fin ℓ, ‖X (rows s) (cols s)‖ ≤ δ / 2} =
          ⋂ s : Fin ℓ, {X : Fin p → Fin n → ℂ | ‖X (rows s) (cols s)‖ ≤ δ / 2} := by ext X; simp
      rw [heq]
      exact MeasurableSet.iInter fun s ↦
        (isClosed_le ((continuous_apply (cols s)).comp (continuous_apply (rows s))).norm
          continuous_const).measurableSet
    exact (measurableSet_localLawEvent hw_im m m_c _).inter h4
  have hgoodZ_meas : MeasurableSet goodZ := by
    have heq : goodZ = ⋂ s : Fin ℓ, {z : Fin ℓ → ℂ | ‖z s‖ ≤ δ / 2} := by ext z; simp [goodZ]
    rw [heq]
    exact MeasurableSet.iInter fun s ↦
      (isClosed_le (continuous_apply s).norm continuous_const).measurableSet
  have hgoodX_prob : P.real goodXᶜ ≤ ((ℓ : ℝ) + 1) * (n : ℝ) ^ (-D) := by
    have hsub : goodXᶜ ⊆ S_lawᶜ ∪
        ⋃ s : Fin ℓ, {X : Fin p → Fin n → ℂ | δ / 2 < ‖X (rows s) (cols s)‖} := by
      intro X hX
      simp only [goodX, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or,
        not_forall, not_le] at hX
      rcases hX with h1 | ⟨s, hs⟩
      · exact Or.inl h1
      · exact Or.inr (Set.mem_iUnion.mpr ⟨s, hs⟩)
    have hcoord (s : Fin ℓ) :
        P.real {X : Fin p → Fin n → ℂ | δ / 2 < ‖X (rows s) (cols s)‖} ≤ (n : ℝ) ^ (-D) := by
      have hmp_e := (show MeasurePreserving (Function.eval (cols s)) (entryRowMeasure ν (rows s))
            (ν (rows s) (cols s)) by
          simpa only [entryRowMeasure_def] using measurePreserving_eval (ν (rows s)) (cols s)).comp
        (measurePreserving_eval (entryRowMeasure ν) (rows s))
      have hpre : {X : Fin p → Fin n → ℂ | δ / 2 < ‖X (rows s) (cols s)‖} =
          (Function.eval (cols s) ∘ Function.eval (rows s)) ⁻¹' {z : ℂ | δ / 2 < ‖z‖} := rfl
      rw [hpre, hmp_e.measureReal_preimage
        (isOpen_lt continuous_const continuous_norm).measurableSet.nullMeasurableSet]
      exact htail_entry (rows s) (cols s)
    calc P.real goodXᶜ
        ≤ P.real (S_lawᶜ ∪ ⋃ s : Fin ℓ, {X | δ / 2 < ‖X (rows s) (cols s)‖}) :=
          measureReal_mono hsub
      _ ≤ P.real S_lawᶜ + P.real (⋃ s : Fin ℓ, {X | δ / 2 < ‖X (rows s) (cols s)‖}) :=
          measureReal_union_le _ _
      _ ≤ (n : ℝ) ^ (-D) + ∑ s : Fin ℓ, P.real {X | δ / 2 < ‖X (rows s) (cols s)‖} :=
          add_le_add hS_law_prob (measureReal_iUnion_fintype_le _)
      _ ≤ (n : ℝ) ^ (-D) + ∑ _ : Fin ℓ, (n : ℝ) ^ (-D) :=
          add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ hcoord s)
      _ = ((ℓ : ℝ) + 1) * (n : ℝ) ^ (-D) := by simp; ring
  have hgoodZ_prob : μZ.real goodZᶜ ≤ (ℓ : ℝ) * (n : ℝ) ^ (-D) := by
    have hsub : goodZᶜ ⊆ ⋃ s : Fin ℓ, {z : Fin ℓ → ℂ | δ / 2 < ‖z s‖} := by
      intro z hz
      simp only [goodZ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hz
      rcases hz with ⟨s, hs⟩
      exact Set.mem_iUnion.mpr ⟨s, hs⟩
    have hcoord (s : Fin ℓ) : μZ.real {z : Fin ℓ → ℂ | δ / 2 < ‖z s‖} ≤ (n : ℝ) ^ (-D) := by
      have hmp_s : MeasurePreserving (Function.eval s) μZ (ν_sel s) :=
        measurePreserving_eval ν_sel s
      have hpre : {z : Fin ℓ → ℂ | δ / 2 < ‖z s‖} =
          Function.eval s ⁻¹' {u : ℂ | δ / 2 < ‖u‖} := rfl
      rw [hpre, hmp_s.measureReal_preimage
        (isOpen_lt continuous_const continuous_norm).measurableSet.nullMeasurableSet]
      exact htail_entry (rows s) (cols s)
    calc μZ.real goodZᶜ
        ≤ μZ.real (⋃ s : Fin ℓ, {z | δ / 2 < ‖z s‖}) := measureReal_mono hsub
      _ ≤ ∑ s : Fin ℓ, μZ.real {z | δ / 2 < ‖z s‖} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin ℓ, (n : ℝ) ^ (-D) := Finset.sum_le_sum fun s _ ↦ hcoord s
      _ = (ℓ : ℝ) * (n : ℝ) ^ (-D) := by simp
  have hmc_le : ‖w * m_c‖ ≤ C_mc - 1 := by
    have hrew : w * m_c = (γ : ℂ) * (w * m) - (1 - (γ : ℂ)) := by
      dsimp only [m_c, m]; rw [mpCompanionStieltjesScaled_def]
      have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hw_im; exact lt_irrefl 0 hw_im
      field_simp [hw_ne]
    rw [hrew]
    calc ‖(γ : ℂ) * (w * m) - (1 - (γ : ℂ))‖
        ≤ ‖(γ : ℂ) * (w * m)‖ + ‖(1 : ℂ) - (γ : ℂ)‖ := norm_sub_le _ _
      _ ≤ γ * (‖w‖ * ‖m‖) + (1 + γ) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
          have h1γ : ‖(1 : ℂ) - (γ : ℂ)‖ ≤ 1 + γ := by
            calc ‖(1 : ℂ) - (γ : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(γ : ℂ)‖ := norm_sub_le _ _
              _ = 1 + γ := by rw [norm_one, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
          linarith
      _ ≤ γMax * (mpMaxNorm γMax τ * C_m) + (1 + γMax) := by
          have hw_le : ‖w‖ ≤ mpMaxNorm γMax τ := hw_unp.2.2.1.trans (inv_le_mpMaxNorm_self hτ.1)
          have hm_le : ‖m‖ ≤ C_m := hdom_all.1
          nlinarith [mul_le_mul hw_le hm_le (norm_nonneg m) (mpMaxNorm_pos hγMax hτ.1).le,
            mul_le_mul hγ_hi (mul_le_mul hw_le hm_le (norm_nonneg m) (mpMaxNorm_pos hγMax hτ.1).le)
              (by positivity) hγMax.le]
      _ = C_mc - 1 := by dsimp only [C_mc]; ring
  -- Moment integrals and Young-inequality bad-Z bound
  obtain ⟨hZ3_int, hZ3_le⟩ := integral_prod_norm_pow_le hn1 ν (r := 3)
    (fun i μ' ↦ hmom i μ' 3 (by omega)) rows cols
  obtain ⟨hZ6_int, hZ6_le⟩ := integral_prod_norm_pow_le hn1 ν (r := 6)
    (fun i μ' ↦ hmom i μ' 6 (by omega)) rows cols
  have hsq_pow3 : ((Real.sqrt n)⁻¹ ^ 3) = (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hsq_pow6 : ((Real.sqrt n)⁻¹ ^ 6) = ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by
    rw [← hsq_pow3, ← pow_mul]
  have hZ3_bound : ∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, ‖z s‖ ^ 3) ∂μZ ≤
      (max (μ 3) 0) ^ ℓ * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ :=
    hZ3_le.trans_eq (by rw [mul_pow, hsq_pow3])
  have hZ6_bound : ∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, ‖z s‖ ^ 6) ∂μZ ≤
      (max (μ 6) 0) ^ ℓ * (((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ) ^ 2 :=
    hZ6_le.trans_eq (by rw [mul_pow, hsq_pow6, ← pow_mul, mul_comm 2 ℓ, pow_mul])
  let α : ℝ := ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ * (n : ℝ) ^ (D / 2)
  have hα_pos : 0 < α := by positivity
  obtain ⟨hZ_bad_int, hZ_bad_raw⟩ :=
    integral_indicator_mul_prod_cube_le hgoodZ_meas.compl hα_pos hZ3_int hZ6_int
  have hZ_bad_le : ∫ z : Fin ℓ → ℂ,
      (goodZᶜ.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3) ∂μZ ≤
      ((ℓ : ℝ) + (max (μ 6) 0) ^ ℓ) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ * (n : ℝ) ^ (-(D / 2)) := by
    have ht1 : α * μZ.real goodZᶜ ≤
        (ℓ : ℝ) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ * (n : ℝ) ^ (-(D / 2)) := by
      calc α * μZ.real goodZᶜ ≤ α * ((ℓ : ℝ) * (n : ℝ) ^ (-D)) :=
            mul_le_mul_of_nonneg_left hgoodZ_prob hα_pos.le
        _ = (ℓ : ℝ) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
              ((n : ℝ) ^ (D / 2) * (n : ℝ) ^ (-D)) := by dsimp only [α]; ring
        _ = (ℓ : ℝ) * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ * (n : ℝ) ^ (-(D / 2)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
    have ht2 : (4 * α)⁻¹ * ∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, ‖z s‖ ^ 6) ∂μZ ≤
        (max (μ 6) 0) ^ ℓ * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ * (n : ℝ) ^ (-(D / 2)) := by
      calc (4 * α)⁻¹ * ∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, ‖z s‖ ^ 6) ∂μZ
          ≤ (4 * α)⁻¹ * ((max (μ 6) 0) ^ ℓ * (((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ) ^ 2) :=
            mul_le_mul_of_nonneg_left hZ6_bound (by positivity)
        _ = (1 / 4) * ((max (μ 6) 0) ^ ℓ * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
              (n : ℝ) ^ (-(D / 2))) := by
            dsimp only [α]; rw [Real.rpow_neg hn_pos.le]
            have hne1 : ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ ≠ 0 := by positivity
            have hne2 : (n : ℝ) ^ (D / 2) ≠ 0 := by positivity
            field_simp [hne1, hne2]
        _ ≤ 1 * ((max (μ 6) 0) ^ ℓ * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ *
              (n : ℝ) ^ (-(D / 2))) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := one_mul _
    linarith
  -- Apply `inner_signFlip_norm_le` to each `X`
  set M_good : ℝ := (2 : ℝ) ^ ℓ * ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * (L.length : ℝ)) * C *
      (2 * B_all) ^ (k + 3 * ℓ - c₀) * (2 * ((n : ℝ) ^ ε₁ * Ψ)) ^ c₀
  set M_bad : ℝ := (2 : ℝ) ^ ℓ * ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * (L.length : ℝ)) * C *
      (C_det * (n : ℝ)) ^ (k + 3 * ℓ)
  set I_Z3 : ℝ := ∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, ‖z s‖ ^ 3) ∂μZ
  set I_badZ : ℝ := ∫ z : Fin ℓ → ℂ,
      (goodZᶜ.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3) ∂μZ
  have hI_Z3_nn : 0 ≤ I_Z3 :=
    integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 3
  have h3_sel (s : Fin ℓ) : Integrable (fun z : ℂ ↦ ‖z‖ ^ 3) (ν_sel s) := by
    have hmul : (fun u : ℂ ↦ ‖u‖ ^ 3) =
        fun u ↦ (Real.sqrt n)⁻¹ ^ 3 * ‖((Real.sqrt n : ℝ) : ℂ) * u‖ ^ 3 := funext fun u ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, mul_pow, ← mul_assoc,
        ← mul_pow, inv_mul_cancel₀ hsq_pos.ne', one_pow, one_mul]
    rw [hmul]; exact (hmom (rows s) (cols s) 3 (by omega)).1.const_mul _
  have hinner_bound (X : Fin p → Fin n → ℂ) :
      ‖∫ z : Fin ℓ → ℂ, F (putEntries X rows cols z) ∂μZ‖ ≤
        (2 : ℝ)⁻¹ ^ ℓ * ((M_good + M_bad * goodXᶜ.indicator (fun _ ↦ (1 : ℝ)) X) * I_Z3 +
          M_bad * I_badZ) := by
    refine inner_signFlip_norm_le hw_im X rows cols hinj L (fun t ht ↦ (hL t ht).2.1) ν_sel
      (fun s ↦ hmean (rows s) (cols s)) h3_sel goodX goodZ (by positivity) (by positivity)
      hZ3_int hZ_bad_int ?_ ?_
    · intro hX t ht z hz
      have hXent := entry_bounds_of_mem_localLawEvent hΨ_small hB_all_ge1 (le_max_left _ _)
        (le_max_right _ _) hdom_all.1 hmc_le hX.1
      have hwood (S : Finset (Fin ℓ)) :
          (∀ a b : Fin p ⊕ Fin n,
            ‖linearizedResolvent (multiEntryUpdate (zeroEntries (Matrix.of X) rows cols) rows cols
              (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w a b‖ ≤ 2 * B_all) ∧
          (∀ a b : Fin p ⊕ Fin n, a ≠ b →
            ‖linearizedResolvent (multiEntryUpdate (zeroEntries (Matrix.of X) rows cols) rows cols
              (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w a b‖ ≤ 2 * ((n : ℝ) ^ ε₁ * Ψ)) := by
        rw [multiEntryUpdate_zeroEntries_eq]
        refine norm_linearizedResolvent_multiEntryUpdate_bounds (Matrix.of X) rows cols _
          hw_im.ne' hB_all_ge1 (hΨ_small.trans hB_all_ge1) hδ_pos.le hXent.1 hXent.2 (fun s ↦ ?_)
          h8δ h16δ
        have hts : |t s| ≤ 1 := abs_le.mpr ⟨by linarith [(ht s).1], (ht s).2⟩
        have hsf : ‖signFlipVec S z s‖ = ‖z s‖ := by
          simp only [signFlipVec_apply]; split_ifs <;> simp
        have h1 : ‖(t s : ℂ) * signFlipVec S z s‖ ≤ δ / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsf]
          calc |t s| * ‖z s‖ ≤ 1 * (δ / 2) := mul_le_mul hts (hz s) (norm_nonneg _) zero_le_one
            _ = δ / 2 := one_mul _
        calc ‖(t s : ℂ) * signFlipVec S z s - X (rows s) (cols s)‖
            ≤ ‖(t s : ℂ) * signFlipVec S z s‖ + ‖X (rows s) (cols s)‖ := norm_sub_le _ _
          _ ≤ δ / 2 + δ / 2 := add_le_add h1 (hX.2 s)
          _ = δ := by ring
      exact norm_signFlip_iterDeriv3_le (Matrix.of X) rows cols rep hrep L hC
        (by positivity) (mul_le_mul_of_nonneg_left (hΨ_small.trans hB_all_ge1) zero_le_two)
        (by linarith) hc₀ hL t z (fun S ↦ (hwood S).1) (fun S ↦ (hwood S).2)
    · intro t z
      have h := norm_signFlip_iterDeriv3_le (Matrix.of X) rows cols rep hrep L (c₀ := 0) hC
        (by positivity) le_rfl (one_le_mul_of_one_le_of_one_le hC_det_ge1 hn_ge1) (Nat.zero_le k)
        (fun s hs ↦ ⟨(hL s hs).1, (hL s hs).2.1, Nat.zero_le _⟩) t z
        (fun S a b ↦ hdet_le _ a b) (fun S a b _ ↦ hdet_le _ a b)
      simpa only [Nat.sub_zero, pow_zero, mul_one] using h
  -- Integrate `hinner_bound` over `X ~ P` and assemble the final bound
  have houter_int : Integrable (fun X : Fin p → Fin n → ℂ ↦
      ‖∫ z : Fin ℓ → ℂ, F (putEntries X rows cols z) ∂μZ‖) P :=
    hF_prod_int.integral_prod_left.norm
  have hrhs_int : Integrable (fun X : Fin p → Fin n → ℂ ↦
      (2 : ℝ)⁻¹ ^ ℓ * ((M_good + M_bad * goodXᶜ.indicator (fun _ ↦ (1 : ℝ)) X) * I_Z3 +
        M_bad * I_badZ)) P :=
    (((integrable_const M_good).add
      (((integrable_const (1 : ℝ)).indicator hgoodX_meas.compl).const_mul M_bad)).mul_const I_Z3
      |>.add (integrable_const (M_bad * I_badZ))).const_mul _
  have hmain_le : ‖∫ X : Fin p → Fin n → ℂ, F X ∂P‖ ≤
      (2 : ℝ)⁻¹ ^ ℓ * ((M_good + M_bad * P.real goodXᶜ) * I_Z3 + M_bad * I_badZ) := by
    rw [hstep1]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono houter_int hrhs_int hinner_bound).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    have hgi : Integrable (fun X : Fin p → Fin n → ℂ ↦
        M_bad * goodXᶜ.indicator (fun _ ↦ (1 : ℝ)) X) P :=
      ((integrable_const (1 : ℝ)).indicator hgoodX_meas.compl).const_mul M_bad
    rw [integral_add (f := fun X ↦ (M_good + M_bad * goodXᶜ.indicator (fun _ ↦ (1 : ℝ)) X) * I_Z3)
        (g := fun _ ↦ M_bad * I_badZ) (((integrable_const M_good).add hgi).mul_const I_Z3)
        (integrable_const _),
      integral_mul_const,
      integral_add (f := fun _ ↦ M_good)
        (g := fun X ↦ M_bad * goodXᶜ.indicator (fun _ ↦ (1 : ℝ)) X) (integrable_const M_good) hgi,
      integral_const, integral_const, integral_const_mul, integral_indicator hgoodX_meas.compl,
      setIntegral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, mul_one]
  exact hmain_le.trans (signFlip_assemble_bound hn_ge1 (Nat.cast_nonneg _) hC hB_all_ge1
    hC_det_ge1 hc_ψ_pos hΨ_nn hΨ_ge hε hε₁_mul_c₀ rfl (le_max_right _ _) (le_max_right _ _)
    hI_Z3_nn hZ3_bound hZ_bad_le hgoodX_prob
    (hN_g n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_right _ _) |>.trans hn))
    (hN_b n (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hn)))

/-- Single-monomial specialization of `product_entry_signFlip_evalLinComb_integral_le`. -/
theorem product_entry_signFlip_monomial_integral_le {γMin γMax τ ε : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (μ : ℕ → ℝ) (k ℓ c₀ : ℕ) (hc₀ : c₀ ≤ k) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n),
      Function.Injective (fun s ↦ (rows s, cols s)) →
      ∀ (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n),
      (∀ s : Fin ℓ, rep (Sum.inl (rows s)) = rep (Sum.inr (cols s))) →
      ∀ (M : ResMonomial p n), M.length = k → c₀ ≤ crossCount rep M →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let P := Measure.pi (entryRowMeasure ν)
      let Ψ := mpControl 1 ((p : ℝ) / n) n w
      ‖∫ X : Fin p → Fin n → ℂ,
          (∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
            evalMonomial (flipEntries (Matrix.of X) rows cols S) w M) ∂P‖ ≤
        (n : ℝ) ^ ε * ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ ℓ * Ψ ^ c₀ := by
  obtain ⟨N₀, hN₀, hmain⟩ := product_entry_signFlip_evalLinComb_integral_le
    hγMin hγ_le hτ hε μ k ℓ c₀ hc₀
  refine ⟨N₀, hN₀, fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom rows cols hinj rep hrep M hM
      hcc w hw ↦ ?_⟩
  have h := hmain n p hn hp hγ_lo hγ_hi ν hmean hvar hmom rows cols hinj rep hrep
    [(1, M)] zero_le_one (fun t ht ↦ by
      simp only [List.mem_singleton] at ht; subst ht; exact ⟨by simp, hM, hcc⟩) hw
  simpa only [evalLinComb_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, one_mul, List.length_singleton, Nat.cast_one, mul_one] using h

end ProbabilityTheory
