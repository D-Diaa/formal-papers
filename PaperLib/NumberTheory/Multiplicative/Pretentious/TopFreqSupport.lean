module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperLib.NumberTheory.Multiplicative.Pretentious.HalaszMontgomery
public import PaperLib.NumberTheory.Pretentious.HalaszTheorem
public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwill
public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwillBilinear
public import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve

/-!
# Top-Frequency Analytic Support for Matomäki–Radziwiłł

Analytic building blocks supporting the top-frequency ($S_{\mathrm{rem}}$) estimate in
`PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillTop`:

1. Unit-interval even/odd 1-well-spaced reduction (`integral_set_le_sum_even_odd_wellSpaced`)
   and Gallagher Sobolev bound on 1-well-spaced samples of `dyadicDirichletPoly`
   (`sum_dyadicDirichletPoly_wellSpaced_le`).
2. Unified Halász–Montgomery large-values wrappers on `Ioc M (4 * M)` and `Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊`
   when `S.card ≤ X ^ (1 / 10)` (`exists_hm_Ioc_unit_le`, `exists_hm_half_eight_le`).
3. Trapezoidal tent kernel `trapTent` with exact `L¹` Fourier inversion
   (`trapTent_eq_integral_fourier`), uniform `L¹` norm bound (`integral_norm_fourier_trapTent_le`),
   and tail decay (`integral_norm_fourier_trapTent_tail_le`).
4. Twisted Halász–Montgomery–Tenenbaum + Abel partial summation bound for dyadic Dirichlet
   polynomials `∑_{y₁ < m ≤ y₂} f(m) m^{-1 - iτ}` (`exists_twisted_hmt_dyadic_le`).
-/

public section

open Filter Topology Complex Real MeasureTheory ArithmeticFunction
open scoped FourierTransform RealInnerProductSpace Pointwise

namespace PaperLib.Pretentious

/-! ### Section 1: Unit-Interval Even/Odd 1-Well-Spaced Reduction and Sobolev Bound -/

private lemma exists_sample_ge_setIntegral {A : Set ℝ} (hA_meas : MeasurableSet A)
    {k : ℤ} (hA_sub : A ⊆ Set.Ico (k : ℝ) ((k : ℝ) + 1)) (hA_ne : A.Nonempty)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ A, (∫ s in A, g s) ≤ g t + δ := by
  by_contra h
  push Not at h
  set M : ℝ := (∫ s in A, g s) - δ
  rcases hA_ne with ⟨t₀, ht₀⟩
  have hM_pos : 0 < M := by linarith [hg_nn t₀, h t₀ ht₀]
  have hIco_int : IntegrableOn g (Set.Ico (k : ℝ) ((k : ℝ) + 1)) volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hA_int : IntegrableOn g A volume := hIco_int.mono_set hA_sub
  have hvol_le : volume A ≤ ENNReal.ofReal 1 := by
    calc volume A ≤ volume (Set.Ico (k : ℝ) ((k : ℝ) + 1)) := measure_mono hA_sub
      _ = ENNReal.ofReal (((k : ℝ) + 1) - (k : ℝ)) := Real.volume_Ico
      _ = ENNReal.ofReal 1 := by ring_nf
  have hvol_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_le
  have hreal_le : volume.real A ≤ 1 := by
    rw [Measure.real]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    simpa only [ENNReal.toReal_ofReal zero_le_one] using h1
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ M) A volume :=
    integrableOn_const (hs := hvol_fin)
  have hmono : (∫ s in A, g s) ≤ ∫ _ in A, M :=
    setIntegral_mono_on hA_int hconst_int hA_meas fun t ht ↦ by linarith [h t ht]
  rw [setIntegral_const, smul_eq_mul] at hmono
  have : volume.real A * M ≤ 1 * M := mul_le_mul_of_nonneg_right hreal_le hM_pos.le
  dsimp only [M] at this hmono
  linarith

/-- Discretize the integral of a continuous nonnegative function `g` over a measurable subset
`S_rem ⊆ [-T, T]` (`1 ≤ T`) into a sum over two 1-well-spaced finsets `𝒯_e, 𝒯_o ⊆ S_rem` up to
an arbitrary additive error `η > 0`. -/
theorem integral_set_le_sum_even_odd_wellSpaced {S_rem : Set ℝ} (hS_meas : MeasurableSet S_rem)
    {T : ℝ} (hT : 1 ≤ T) (hS_sub : S_rem ⊆ Set.Icc (-T) T)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) {η : ℝ} (hη : 0 < η) :
    ∃ 𝒯_e 𝒯_o : Finset ℝ,
      (∀ t ∈ 𝒯_e, t ∈ S_rem) ∧ (∀ t ∈ 𝒯_o, t ∈ S_rem) ∧
      (∀ t₁ ∈ 𝒯_e, ∀ t₂ ∈ 𝒯_e, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      (∀ t₁ ∈ 𝒯_o, ∀ t₂ ∈ 𝒯_o, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      (∫ t in S_rem, g t) ≤ (∑ t ∈ 𝒯_e, g t) + (∑ t ∈ 𝒯_o, g t) + η := by
  classical
  set N : ℤ := ⌈T⌉
  have hN_ge : T ≤ (N : ℝ) := Int.le_ceil T
  set K : Finset ℤ := Finset.Icc (-N) N
  have hK_pos : 0 < (K.card : ℝ) := by
    have hmem : (0 : ℤ) ∈ K := Finset.mem_Icc.mpr ⟨by
      have : (0 : ℝ) ≤ (N : ℝ) := by linarith
      have : (0 : ℤ) ≤ N := by exact_mod_cast this
      omega, by
      have : (0 : ℝ) ≤ (N : ℝ) := by linarith
      have : (0 : ℤ) ≤ N := by exact_mod_cast this
      omega⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, hmem⟩)
  set δ : ℝ := η / (K.card : ℝ)
  have hδ : 0 < δ := div_pos hη hK_pos
  set A : ℤ → Set ℝ := fun k ↦ S_rem ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ hS_meas.inter measurableSet_Ico
  have hA_disj : Pairwise fun k₁ k₂ : ℤ ↦ Disjoint (A k₁) (A k₂) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      have h1 : (k₁ : ℝ) ≤ t ∧ t < (k₁ : ℝ) + 1 := ht₁.2
      have h2 : (k₂ : ℝ) ≤ t ∧ t < (k₂ : ℝ) + 1 := ht₂.2
      have hk1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := h1.1.trans_lt h2.2
      have hk2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := h2.1.trans_lt h1.2
      have hi1 : k₁ < k₂ + 1 := by exact_mod_cast hk1
      have hi2 : k₂ < k₁ + 1 := by exact_mod_cast hk2
      omega
  have hcover : S_rem = ⋃ k ∈ (K : Set ℤ), A k := by
    ext t; simp only [Set.mem_iUnion, Finset.mem_coe, A, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · intro ht
      have hbd := hS_sub ht
      refine ⟨⌊t⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ht, Int.floor_le t, Int.lt_floor_add_one t⟩
      · have : (-N : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; linarith [hbd.1])
        exact this
      · have : (⌊t⌋ : ℝ) ≤ (N : ℝ) := (Int.floor_le t).trans (hbd.2.trans hN_ge)
        exact_mod_cast this
    · rintro ⟨_, _, ht, _⟩; exact ht
  have hS_int : IntegrableOn g S_rem volume :=
    (hg_cont.continuousOn.integrableOn_Icc (a := -T) (b := T)).mono_set hS_sub
  have hint_eq : (∫ t in S_rem, g t) = ∑ k ∈ K, ∫ t in A k, g t := by
    conv_lhs => rw [hcover]
    exact MeasureTheory.integral_biUnion_finset K (fun k _ ↦ hA_meas k)
      (fun k₁ _ k₂ _ hne ↦ hA_disj hne) (fun k _ ↦ hS_int.mono_set Set.inter_subset_left)
  set K_ne : Finset ℤ := K.filter (fun k ↦ (A k).Nonempty)
  have hpick : ∀ k : ℤ, ∃ t : ℝ, (A k).Nonempty → t ∈ A k ∧ (∫ s in A k, g s) ≤ g t + δ := by
    intro k
    by_cases hne : (A k).Nonempty
    · obtain ⟨t, htA, hle⟩ := exists_sample_ge_setIntegral (hA_meas k) Set.inter_subset_right hne
        hg_cont hg_nn hδ
      exact ⟨t, fun _ ↦ ⟨htA, hle⟩⟩
    · exact ⟨0, fun h ↦ absurd h hne⟩
  choose τ hτ using hpick
  set K_e : Finset ℤ := K_ne.filter (fun k ↦ Even k)
  set K_o : Finset ℤ := K_ne.filter (fun k ↦ ¬ Even k)
  set 𝒯_e : Finset ℝ := K_e.image τ
  set 𝒯_o : Finset ℝ := K_o.image τ
  have hτ_inj : ∀ k₁ ∈ K_ne, ∀ k₂ ∈ K_ne, τ k₁ = τ k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have ht1 : τ k₁ ∈ A k₁ := (hτ k₁ (Finset.mem_filter.mp hk₁).2).1
    have ht2 : τ k₂ ∈ A k₂ := (hτ k₂ (Finset.mem_filter.mp hk₂).2).1
    rw [heq] at ht1
    exact Set.disjoint_left.mp (hA_disj hne) ht1 ht2
  have hsep_parity : ∀ (U : Finset ℤ), U ⊆ K_ne → (∀ k₁ ∈ U, ∀ k₂ ∈ U, k₁ ≠ k₂ → 2 ≤ |k₁ - k₂|) →
      ∀ t₁ ∈ U.image τ, ∀ t₂ ∈ U.image τ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := by
    intro U hU h2 t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_image.mp ht₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨k₂, hk₂, rfl⟩
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg τ h)
    have hA1 := (hτ k₁ (Finset.mem_filter.mp (hU hk₁)).2).1.2
    have hA2 := (hτ k₂ (Finset.mem_filter.mp (hU hk₂)).2).1.2
    have hgap : (2 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by exact_mod_cast h2 k₁ hk₁ k₂ hk₂ hk_ne
    rcases le_total k₁ k₂ with hle | hle
    · have hleR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith)] at hgap
      have h1 : 1 ≤ τ k₂ - τ k₁ := by linarith [hA1.2, hA2.1]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact h1
    · have hleR : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)] at hgap
      have h1 : 1 ≤ τ k₁ - τ k₂ := by linarith [hA2.2, hA1.1]
      rw [abs_of_nonneg (by linarith)]; exact h1
  refine ⟨𝒯_e, 𝒯_o, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
    exact (hτ k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2).1.1
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
    exact (hτ k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2).1.1
  · exact hsep_parity K_e (Finset.filter_subset _ _) fun k₁ hk₁ k₂ hk₂ hne ↦ by
      rcases (Finset.mem_filter.mp hk₁).2 with ⟨m₁, hm₁⟩
      rcases (Finset.mem_filter.mp hk₂).2 with ⟨m₂, hm₂⟩
      rcases le_or_gt k₁ k₂ with hle | hlt
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
  · exact hsep_parity K_o (Finset.filter_subset _ _) fun k₁ hk₁ k₂ hk₂ hne ↦ by
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      rw [Int.not_even_iff_odd] at h1 h2
      rcases h1 with ⟨m₁, hm₁⟩; rcases h2 with ⟨m₂, hm₂⟩
      rcases le_or_gt k₁ k₂ with hle | hlt
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
  · have hsum_e : ∑ t ∈ 𝒯_e, g t = ∑ k ∈ K_e, g (τ k) :=
      Finset.sum_image fun k₁ hk₁ k₂ hk₂ ↦
        hτ_inj k₁ (Finset.filter_subset _ _ hk₁) k₂ (Finset.filter_subset _ _ hk₂)
    have hsum_o : ∑ t ∈ 𝒯_o, g t = ∑ k ∈ K_o, g (τ k) :=
      Finset.sum_image fun k₁ hk₁ k₂ hk₂ ↦
        hτ_inj k₁ (Finset.filter_subset _ _ hk₁) k₂ (Finset.filter_subset _ _ hk₂)
    have hsum_ne : ∑ k ∈ K_e, g (τ k) + ∑ k ∈ K_o, g (τ k) = ∑ k ∈ K_ne, g (τ k) :=
      Finset.sum_filter_add_sum_filter_not K_ne (fun k ↦ Even k) (fun k ↦ g (τ k))
    have hK_le : ∑ k ∈ K, (∫ t in A k, g t) ≤ ∑ k ∈ K_ne, (g (τ k) + δ) := by
      rw [← Finset.sum_filter_add_sum_filter_not K (fun k ↦ (A k).Nonempty)]
      have hzero : ∑ k ∈ K.filter (fun k ↦ ¬ (A k).Nonempty), ∫ t in A k, g t = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hk).2, setIntegral_empty]
      rw [hzero, add_zero]
      exact Finset.sum_le_sum fun k hk ↦ (hτ k (Finset.mem_filter.mp hk).2).2
    have hδ_le : ∑ _k ∈ K_ne, δ ≤ η := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (K_ne.card : ℝ) ≤ (K.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      calc (K_ne.card : ℝ) * δ ≤ (K.card : ℝ) * δ :=
            mul_le_mul_of_nonneg_right hcard hδ.le
        _ = η := mul_div_cancel₀ η hK_pos.ne'
    rw [hint_eq, hsum_e, hsum_o, hsum_ne]
    rw [Finset.sum_add_distrib] at hK_le
    linarith

/-- Gallagher Sobolev bound for a 1-well-spaced sample of `Pretentious.dyadicDirichletPoly`
in `[-X, X]`: `∑_{t ∈ 𝒯} ‖dyadicDirichletPoly f X t‖^2 ≤ 2000`. -/
theorem sum_dyadicDirichletPoly_wellSpaced_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {X : ℝ} (hX : 1 ≤ X) {𝒯 : Finset ℝ} (h𝒯_bd : ∀ t ∈ 𝒯, |t| ≤ X)
    (h𝒯_sep : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    ∑ t ∈ 𝒯, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ 2000 := by
  set N : ℕ := ⌊4 * X⌋₊
  set S : Finset ℕ := Finset.Icc 1 N
  set a : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc ⌊X⌋₊ N then f n / (n : ℂ) else 0
  have hpoly : ∀ t : ℝ, Pretentious.dyadicDirichletPoly f X t =
      LargeSieve.dirichletPoly S a t := fun t ↦ by
    rw [Pretentious.dyadicDirichletPoly_def,
      LargeSieve.dirichletPoly_eq_sum_cpow (fun n hn ↦ (Finset.mem_Icc.mp hn).1)]
    have hsub : Finset.Ioc ⌊X⌋₊ N ⊆ S := fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn; exact Finset.mem_Icc.mpr ⟨by omega, hn.2⟩
    have hrew : ∑ n ∈ S, a n * (n : ℂ) ^ (-Complex.I * (t : ℂ)) =
        ∑ n ∈ Finset.Ioc ⌊X⌋₊ N, (f n / (n : ℂ)) * (n : ℂ) ^ (-Complex.I * (t : ℂ)) := by
      rw [← Finset.sum_subset hsub (fun n _ hn ↦ by
        dsimp only [a]; simp only [hn, ↓reduceIte, zero_mul])]
      exact Finset.sum_congr rfl fun n hn ↦ by dsimp only [a]; simp only [hn, ↓reduceIte]
    rw [hrew]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hexp : -(1 : ℂ) - Complex.I * (t : ℂ) = (-1 : ℂ) + (-Complex.I * (t : ℂ)) := by ring
    rw [hexp, Complex.cpow_add _ _ hnc, Complex.cpow_neg_one, div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl fun t _ ↦ by rw [hpoly t]]
  have hsob := LargeSieve.sum_dirichletPoly_norm_sq_sobolev_le 𝒯 id (δ := 1) (A := -X - 1)
    (B := X + 1) (lam := 1) one_pos (by linarith) one_pos
    (fun t ht ↦ by
      have hbd := abs_le.mp (h𝒯_bd t ht)
      simp only [id_eq]
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩)
    (fun t₁ ht₁ t₂ ht₂ hne ↦ h𝒯_sep t₁ ht₁ t₂ ht₂ hne) S a (Real.log X)
  have hmv1 := Pretentious.integral_dirichletPoly_Icc_norm_sq_le N a (A := -X - 1) (B := X + 1)
    (by linarith)
  have hmv2 := Pretentious.integral_dirichletPoly_Icc_norm_sq_le N
    (LargeSieve.gallagherWindowCoeff (Real.log X) a) (A := -X - 1) (B := X + 1) (by linarith)
  have hN_le : (N : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
  have ha_sq : ∑ n ∈ S, ‖a n‖ ^ 2 ≤ 4 / X := by
    have hterm : ∀ n ∈ S, ‖a n‖ ^ 2 ≤ if n ∈ Finset.Ioc ⌊X⌋₊ N then 1 / X ^ 2 else 0 := by
      intro n _
      dsimp only [a]
      split_ifs with hn
      · have hgt : X < (n : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hn).1
        rw [norm_div, Complex.norm_natCast, div_pow]
        exact div_le_div₀ zero_le_one (by nlinarith [hf n, norm_nonneg (f n)])
          (sq_pos_of_pos (by linarith)) (pow_le_pow_left₀ (by linarith) hgt.le 2)
      · simp
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter]
    have hfilt : S.filter (fun n ↦ n ∈ Finset.Ioc ⌊X⌋₊ N) ⊆ Finset.Ioc ⌊X⌋₊ N :=
      fun n hn ↦ (Finset.mem_filter.mp hn).2
    have hcard : ((S.filter (fun n ↦ n ∈ Finset.Ioc ⌊X⌋₊ N)).card : ℝ) ≤ 4 * X := by
      calc ((S.filter (fun n ↦ n ∈ Finset.Ioc ⌊X⌋₊ N)).card : ℝ)
          ≤ ((Finset.Ioc ⌊X⌋₊ N).card : ℝ) := by exact_mod_cast Finset.card_le_card hfilt
        _ = ((N - ⌊X⌋₊ : ℕ) : ℝ) := by rw [Nat.card_Ioc]
        _ ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N ⌊X⌋₊
        _ ≤ 4 * X := hN_le
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((S.filter (fun n ↦ n ∈ Finset.Ioc ⌊X⌋₊ N)).card : ℝ) * (1 / X ^ 2)
        ≤ (4 * X) * (1 / X ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 / X := by field_simp [(show X ≠ 0 by linarith)]
  have ha'_sq : ∑ n ∈ S, ‖LargeSieve.gallagherWindowCoeff (Real.log X) a n‖ ^ 2 ≤
      4 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hnS ↦ ?_
    rw [LargeSieve.norm_gallagherWindowCoeff_sq (Real.log X) a (Finset.mem_Icc.mp hnS).1]
    by_cases hn : n ∈ Finset.Ioc ⌊X⌋₊ N
    · have hgt : X < (n : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hn).1
      have hle : (n : ℝ) ≤ 4 * X := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans hN_le
      have hlog_ge : 0 ≤ Real.log (n : ℝ) - Real.log X :=
        sub_nonneg.mpr (Real.log_le_log (by linarith) hgt.le)
      have hlog_le : Real.log (n : ℝ) - Real.log X ≤ 2 := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have h4 : (n : ℝ) / X ≤ 4 := (div_le_iff₀ (by linarith)).mpr hle
        calc Real.log ((n : ℝ) / X) ≤ Real.log 4 :=
              Real.log_le_log (div_pos (by linarith) (by linarith)) h4
          _ = Real.log (2 ^ 2) := by norm_num
          _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
          _ ≤ 2 := by linarith [Real.log_two_lt_d9]
      have hsq : (Real.log X - Real.log (n : ℝ)) ^ 2 ≤ 4 := by nlinarith
      have hsq' : (Real.log (n : ℝ) - Real.log X) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg ‖a n‖]
    · dsimp only [a]; simp only [hn, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, le_refl]
  have hlen : ((X + 1) - (-X - 1)) + (N : ℝ) ≤ 8 * X := by linarith
  have h1 : (∫ t in (-X - 1)..(X + 1), ‖LargeSieve.dirichletPoly S a t‖ ^ 2) ≤ 512 := by
    refine hmv1.trans ?_
    calc 16 * ((X + 1 - (-X - 1)) + (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2
        ≤ 16 * (8 * X) * (4 / X) := by gcongr
      _ = 512 := by field_simp [(show X ≠ 0 by linarith)]; ring
  have h2 : (∫ t in (-X - 1)..(X + 1),
      ‖LargeSieve.dirichletPoly S (LargeSieve.gallagherWindowCoeff (Real.log X) a) t‖ ^ 2) ≤
      2048 := by
    refine hmv2.trans ?_
    calc 16 * ((X + 1 - (-X - 1)) + (N : ℝ)) *
          ∑ n ∈ S, ‖LargeSieve.gallagherWindowCoeff (Real.log X) a n‖ ^ 2
        ≤ 16 * (8 * X) * (4 * (4 / X)) := by
          gcongr; exact ha'_sq.trans (by linarith)
      _ = 2048 := by field_simp [(show X ≠ 0 by linarith)]; ring
  simp only [id_eq] at hsob
  linarith

/-! ### Section 2: Unified Halász–Montgomery Large-Values Wrappers -/

/-- Simplified Halász–Montgomery large-values bound on `Finset.Ioc M (4 * M)` whenever
`M ≥ X ^ (3 / 4)` and `S.card ≤ X ^ (1 / 5)` for 1-well-spaced `S ⊆ [-X, X]`. -/
theorem exists_hm_Ioc_unit_le :
    ∃ C_HM X_HM : ℝ, 0 < C_HM ∧ 10 ≤ X_HM ∧
      ∀ {X : ℝ}, X_HM ≤ X → ∀ {M : ℕ}, 1 ≤ M → X ^ (3 / 4 : ℝ) ≤ (M : ℝ) →
        ∀ (b : ℕ → ℂ) (S : Finset ℝ),
          (∀ t ∈ S, |t| ≤ X) →
          (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          (S.card : ℝ) ≤ X ^ (1 / 5 : ℝ) →
          ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc M (4 * M),
              b n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 ≤
            (C_HM / (M : ℝ)) * ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2 := by
  obtain ⟨C, hC, hHM⟩ := exists_halasz_montgomery_dyadic_unit
  have hev : ∀ᶠ X : ℝ in atTop,
      10 ≤ X ∧ 2 * (1 + X) ^ (1 / 2 : ℝ) * Real.log (2 + X) ≤ X ^ (11 / 20 : ℝ) := by
    have hlo : Tendsto (fun X : ℝ ↦ Real.log X / X ^ (1 / 20 : ℝ)) atTop (nhds 0) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).tendsto_div_nhds_zero
      simpa only [Real.norm_eq_abs] using h
    filter_upwards [eventually_ge_atTop (10 : ℝ),
      hlo.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with X hX10 hlt
    refine ⟨hX10, ?_⟩
    have hX_pos : 0 < X := by linarith
    have h1X : (1 + X) ^ (1 / 2 : ℝ) ≤ 2 * X ^ (1 / 2 : ℝ) := by
      calc (1 + X) ^ (1 / 2 : ℝ) ≤ (4 * X) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hX_pos.le
        _ = 2 * X ^ (1 / 2 : ℝ) := by
            congr 1; rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]
    have hlog2X : Real.log (2 + X) ≤ 2 * Real.log X := by
      calc Real.log (2 + X) ≤ Real.log (X ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
    have hlog_bd : Real.log X ≤ (1 / 8 : ℝ) * X ^ (1 / 20 : ℝ) := by
      have hpos : 0 < X ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      exact (div_le_iff₀ hpos).mp hlt.le
    have hexp_eq : X ^ (1 / 2 : ℝ) * X ^ (1 / 20 : ℝ) = X ^ (11 / 20 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    calc 2 * (1 + X) ^ (1 / 2 : ℝ) * Real.log (2 + X)
        ≤ 2 * (2 * X ^ (1 / 2 : ℝ)) * (2 * Real.log X) := by
          gcongr; exact Real.log_nonneg (by linarith)
      _ = 8 * X ^ (1 / 2 : ℝ) * Real.log X := by ring
      _ ≤ 8 * X ^ (1 / 2 : ℝ) * ((1 / 8 : ℝ) * X ^ (1 / 20 : ℝ)) := by
          gcongr
      _ = X ^ (1 / 2 : ℝ) * X ^ (1 / 20 : ℝ) := by ring
      _ = X ^ (11 / 20 : ℝ) := hexp_eq
  rcases eventually_atTop.mp hev with ⟨X_HM', hX_HM'⟩
  set X_HM : ℝ := max X_HM' 10
  refine ⟨2 * C, X_HM, by positivity, le_max_right _ _,
    fun {X} hX {M} hM hM_lo b S hS_bd hS_sep hS_card ↦ ?_⟩
  rcases hX_HM' X ((le_max_left X_HM' 10).trans hX) with ⟨hX10, hgrowth⟩
  have hX_pos : 0 < X := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrew : ∀ t ∈ S,
      ∑ n ∈ Finset.Ioc M (4 * M), b n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        ∑ n ∈ Finset.Ioc M (4 * M), b n * (n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I) := by
    intro t _; refine Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm Complex.I (t : ℂ)]
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [hrew t ht]]
  have hbd := hHM M hM X (by linarith) b S hS_bd hS_sep
  have hlog2X_nn : 0 ≤ Real.log (2 + X) := Real.log_nonneg (by linarith)
  have hrat_le : (S.card : ℝ) * (1 + X) ^ (1 / 2 : ℝ) * Real.log (2 + X) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]
    calc (S.card : ℝ) * (1 + X) ^ (1 / 2 : ℝ) * Real.log (2 + X)
        ≤ X ^ (1 / 5 : ℝ) * ((1 + X) ^ (1 / 2 : ℝ) * Real.log (2 + X)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ ≤ X ^ (1 / 5 : ℝ) * X ^ (11 / 20 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hX_pos.le _)
          linarith [show 0 ≤ (1 + X) ^ (1 / 2 : ℝ) * Real.log (2 + X) by positivity]
      _ = X ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      _ ≤ (M : ℝ) := hM_lo
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine hbd.trans ?_
  calc C * (1 + (S.card : ℝ) * (1 + X) ^ (1 / 2 : ℝ) * Real.log (2 + X) / (M : ℝ)) *
        (1 / (M : ℝ)) * ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2
      ≤ C * (1 + 1) * (1 / (M : ℝ)) * ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2 := by
        gcongr
    _ = (2 * C / (M : ℝ)) * ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2 := by ring

/-- Halász–Montgomery large-values wrapper on `Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊` whenever
`S.card ≤ X ^ (1 / 5)` for 1-well-spaced `S ⊆ [-X, X]`. -/
theorem exists_hm_half_eight_le :
    ∃ C_HM X_HM : ℝ, 0 < C_HM ∧ 10 ≤ X_HM ∧
      ∀ {X : ℝ}, X_HM ≤ X → ∀ (b : ℕ → ℂ) (S : Finset ℝ),
        (∀ t ∈ S, |t| ≤ X) →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        (S.card : ℝ) ≤ X ^ (1 / 5 : ℝ) →
        ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊,
            b n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 ≤
          (C_HM / X) * ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊, ‖b n‖ ^ 2 := by
  obtain ⟨C, X₁, hC, hX₁, hHM⟩ := exists_hm_Ioc_unit_le
  set X_HM : ℝ := max X₁ 300
  refine ⟨16 * C, X_HM, by positivity, by dsimp only [X_HM]; linarith [le_max_right X₁ 300],
    fun {X} hX b S hS_bd hS_sep hS_card ↦ ?_⟩
  have hX100 : 300 ≤ X := (le_max_right X₁ 300).trans hX
  have hX₁_le : X₁ ≤ X := (le_max_left X₁ 300).trans hX
  set M₁ : ℕ := ⌊X / 2⌋₊
  set M₂ : ℕ := 4 * M₁
  set M₃ : ℕ := 4 * M₂
  have hM₁_ge : X / 4 ≤ (M₁ : ℝ) := by
    dsimp only [M₁]; linarith [Nat.lt_floor_add_one (X / 2), hX100]
  have hM₁_pos : 1 ≤ M₁ := Nat.le_floor (by norm_num; linarith)
  have hM₂_pos : 1 ≤ M₂ := by omega
  have hM₃_pos : 1 ≤ M₃ := by omega
  have hX34_le_M₁ : X ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) := by
    have h4 : (4 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
      have h1 : (4 : ℝ) ^ (4 : ℝ) ≤ X ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        have h44 : (4 : ℝ) ^ (4 : ℝ) = (256 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_mul zero_le_four, ← Real.rpow_mul (by linarith)] at h2
      norm_num at h2; exact h2
    calc X ^ (3 / 4 : ℝ) = (X ^ (3 / 4 : ℝ) * 4) / 4 := by ring
      _ ≤ (X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) / 4 := by gcongr
      _ = X / 4 := by rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ (M₁ : ℝ) := hM₁_ge
  have hX34_le_M₂ : X ^ (3 / 4 : ℝ) ≤ (M₂ : ℝ) :=
    hX34_le_M₁.trans (by exact_mod_cast (by omega : M₁ ≤ M₂))
  have hX34_le_M₃ : X ^ (3 / 4 : ℝ) ≤ (M₃ : ℝ) :=
    hX34_le_M₂.trans (by exact_mod_cast (by omega : M₂ ≤ M₃))
  have h8X_le : ⌊8 * X⌋₊ ≤ 4 * M₃ := by
    have h1 : 8 * X ≤ ((4 * M₃ : ℕ) : ℝ) := by
      have h64 : (4 * M₃ : ℕ) = 64 * M₁ := by omega
      rw [h64, Nat.cast_mul]; push_cast; linarith
    have h2 : ⌊8 * X⌋₊ ≤ ⌊((4 * M₃ : ℕ) : ℝ)⌋₊ := Nat.floor_mono h1
    simpa only [Nat.floor_natCast] using h2
  set b' : ℕ → ℂ := fun n ↦ if n ≤ ⌊8 * X⌋₊ then b n else 0
  have hsub_union : Finset.Ioc M₁ ⌊8 * X⌋₊ ⊆
      (Finset.Ioc M₁ M₂ ∪ Finset.Ioc M₂ M₃) ∪ Finset.Ioc M₃ (4 * M₃) := by
    intro n hn; rw [Finset.mem_Ioc] at hn
    simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj12 : Disjoint (Finset.Ioc M₁ M₂) (Finset.Ioc M₂ M₃) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hdisj123 : Disjoint (Finset.Ioc M₁ M₂ ∪ Finset.Ioc M₂ M₃) (Finset.Ioc M₃ (4 * M₃)) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Ioc] at h1 h2; omega
  have hsplit : ∀ t ∈ S,
      ‖∑ n ∈ Finset.Ioc M₁ ⌊8 * X⌋₊, b n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 ≤
        3 * ‖∑ n ∈ Finset.Ioc M₁ (4 * M₁),
            b' n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 +
        3 * ‖∑ n ∈ Finset.Ioc M₂ (4 * M₂),
            b' n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 +
        3 * ‖∑ n ∈ Finset.Ioc M₃ (4 * M₃),
            b' n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 := by
    intro t _
    have heq : ∑ n ∈ Finset.Ioc M₁ ⌊8 * X⌋₊, b n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        (∑ n ∈ Finset.Ioc M₁ M₂, b' n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) +
        (∑ n ∈ Finset.Ioc M₂ M₃, b' n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) +
        (∑ n ∈ Finset.Ioc M₃ (4 * M₃), b' n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
      rw [← Finset.sum_union hdisj12, ← Finset.sum_union hdisj123, ← Finset.sum_subset hsub_union]
      · exact Finset.sum_congr rfl fun n hn ↦ by
          dsimp only [b']; simp only [(Finset.mem_Ioc.mp hn).2, ↓reduceIte]
      · intro n hn hnot
        have hgt : ⌊8 * X⌋₊ < n := by
          simp only [Finset.mem_union, Finset.mem_Ioc] at hn hnot; omega
        dsimp only [b']; simp only [not_le.mpr hgt, ↓reduceIte, zero_mul]
    rw [heq]
    set x := ∑ n ∈ Finset.Ioc M₁ M₂, b' n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
    set y := ∑ n ∈ Finset.Ioc M₂ M₃, b' n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
    set z := ∑ n ∈ Finset.Ioc M₃ (4 * M₃), b' n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
    have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (by nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)])
  have h1 := hHM hX₁_le hM₁_pos hX34_le_M₁ b' S hS_bd hS_sep hS_card
  have h2 := hHM hX₁_le hM₂_pos hX34_le_M₂ b' S hS_bd hS_sep hS_card
  have h3 := hHM hX₁_le hM₃_pos hX34_le_M₃ b' S hS_bd hS_sep hS_card
  have hsum_b' : (∑ n ∈ Finset.Ioc M₁ M₂, ‖b' n‖ ^ 2) +
      (∑ n ∈ Finset.Ioc M₂ M₃, ‖b' n‖ ^ 2) +
      (∑ n ∈ Finset.Ioc M₃ (4 * M₃), ‖b' n‖ ^ 2) =
      ∑ n ∈ Finset.Ioc M₁ ⌊8 * X⌋₊, ‖b n‖ ^ 2 := by
    rw [← Finset.sum_union hdisj12, ← Finset.sum_union hdisj123, ← Finset.sum_subset hsub_union]
    · exact Finset.sum_congr rfl fun n hn ↦ by
        dsimp only [b']; simp only [(Finset.mem_Ioc.mp hn).2, ↓reduceIte]
    · intro n hn hnot
      have hgt : ⌊8 * X⌋₊ < n := by
        simp only [Finset.mem_union, Finset.mem_Ioc] at hn hnot; omega
      dsimp only [b']; simp only [not_le.mpr hgt, ↓reduceIte, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hdiv1 : C / (M₁ : ℝ) ≤ 4 * (C / X) := by
    calc C / (M₁ : ℝ) ≤ C / (X / 4) := div_le_div_of_nonneg_left hC.le (by linarith) hM₁_ge
      _ = 4 * (C / X) := by ring
  have hdiv2 : C / (M₂ : ℝ) ≤ 4 * (C / X) :=
    (div_le_div_of_nonneg_left hC.le (by exact_mod_cast hM₁_pos)
      (by exact_mod_cast (by omega : M₁ ≤ M₂))).trans hdiv1
  have hdiv3 : C / (M₃ : ℝ) ≤ 4 * (C / X) :=
    (div_le_div_of_nonneg_left hC.le (by exact_mod_cast hM₁_pos)
      (by exact_mod_cast (by omega : M₁ ≤ M₃))).trans hdiv1
  have hnn1 : 0 ≤ ∑ n ∈ Finset.Ioc M₁ M₂, ‖b' n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ n ∈ Finset.Ioc M₂ M₃, ‖b' n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn3 : 0 ≤ ∑ n ∈ Finset.Ioc M₃ (4 * M₃), ‖b' n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_le : ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc M₁ ⌊8 * X⌋₊,
      b n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 ≤
      3 * ((C / (M₁ : ℝ)) * ∑ n ∈ Finset.Ioc M₁ M₂, ‖b' n‖ ^ 2) +
      3 * ((C / (M₂ : ℝ)) * ∑ n ∈ Finset.Ioc M₂ M₃, ‖b' n‖ ^ 2) +
      3 * ((C / (M₃ : ℝ)) * ∑ n ∈ Finset.Ioc M₃ (4 * M₃), ‖b' n‖ ^ 2) := by
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    gcongr
  have hCX_nn : 0 ≤ C / X := div_nonneg hC.le (by linarith)
  have h12_16 : 3 * (4 * (C / X)) ≤ 16 * C / X := by
    rw [show 16 * C / X = 16 * (C / X) by ring]; linarith
  calc _ ≤ (16 * C / X) * ∑ n ∈ Finset.Ioc M₁ M₂, ‖b' n‖ ^ 2 +
          (16 * C / X) * ∑ n ∈ Finset.Ioc M₂ M₃, ‖b' n‖ ^ 2 +
          (16 * C / X) * ∑ n ∈ Finset.Ioc M₃ (4 * M₃), ‖b' n‖ ^ 2 := by
        nlinarith
    _ = (16 * C / X) * ∑ n ∈ Finset.Ioc M₁ ⌊8 * X⌋₊, ‖b n‖ ^ 2 := by
        rw [← mul_add, ← mul_add, hsum_b']

/-! ### Section 3: Trapezoidal Tent Kernel and Exact `L¹` Fourier Inversion -/

/-- Continuous piecewise-linear trapezoidal tent equal to `1` on `[L₁, L₂]`, `0` outside
`(L₁ - δ, L₂ + δ)`, and linear on `[L₁ - δ, L₁]` and `[L₂, L₂ + δ]`. -/
noncomputable def trapTent (L₁ L₂ δ y : ℝ) : ℝ :=
  max 0 (min 1 (min ((y - (L₁ - δ)) / δ) (((L₂ + δ) - y) / δ)))

theorem trapTent_continuous (L₁ L₂ δ : ℝ) : Continuous (trapTent L₁ L₂ δ) := by
  unfold trapTent; fun_prop

theorem trapTent_nonneg (L₁ L₂ δ y : ℝ) : 0 ≤ trapTent L₁ L₂ δ y := le_max_left _ _

theorem trapTent_le_one (L₁ L₂ δ y : ℝ) : trapTent L₁ L₂ δ y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem trapTent_eq_one_of_mem_Icc {L₁ L₂ δ y : ℝ} (hδ : 0 < δ) (h1 : L₁ ≤ y) (h2 : y ≤ L₂) :
    trapTent L₁ L₂ δ y = 1 := by
  unfold trapTent
  have ha : 1 ≤ (y - (L₁ - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have hb : 1 ≤ ((L₂ + δ) - y) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_left (le_min ha hb), max_eq_right zero_le_one]

theorem trapTent_eq_zero_of_le {L₁ L₂ δ y : ℝ} (hδ : 0 < δ) (hy : y ≤ L₁ - δ) :
    trapTent L₁ L₂ δ y = 0 := by
  unfold trapTent
  have ha : (y - (L₁ - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans ha))

theorem trapTent_eq_zero_of_ge {L₁ L₂ δ y : ℝ} (hδ : 0 < δ) (hy : L₂ + δ ≤ y) :
    trapTent L₁ L₂ δ y = 0 := by
  unfold trapTent
  have hb : ((L₂ + δ) - y) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans hb))

private lemma trapTent_eq_left_ramp {L₁ L₂ δ y : ℝ} (hL : L₁ ≤ L₂) (hδ : 0 < δ)
    (h1 : L₁ - δ ≤ y) (h2 : y ≤ L₁) :
    trapTent L₁ L₂ δ y = (y - (L₁ - δ)) / δ := by
  unfold trapTent
  have hnn : 0 ≤ (y - (L₁ - δ)) / δ := div_nonneg (by linarith) hδ.le
  have hle1 : (y - (L₁ - δ)) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have hge1 : 1 ≤ ((L₂ + δ) - y) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_left (hle1.trans hge1), min_eq_right hle1, max_eq_right hnn]

private lemma trapTent_eq_right_ramp {L₁ L₂ δ y : ℝ} (hL : L₁ ≤ L₂) (hδ : 0 < δ)
    (h1 : L₂ ≤ y) (h2 : y ≤ L₂ + δ) :
    trapTent L₁ L₂ δ y = ((L₂ + δ) - y) / δ := by
  unfold trapTent
  have hnn : 0 ≤ ((L₂ + δ) - y) / δ := div_nonneg (by linarith) hδ.le
  have hle1 : ((L₂ + δ) - y) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have hge1 : 1 ≤ (y - (L₁ - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_right (hle1.trans hge1), min_eq_right hle1, max_eq_right hnn]

/-- Integrability of `(trapTent L₁ L₂ δ · : ℝ → ℂ)` on `ℝ`. -/
theorem integrable_trapTent_complex {L₁ L₂ δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ)) volume := by
  refine (Complex.continuous_ofReal.comp
    (trapTent_continuous L₁ L₂ δ)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := L₁ - δ) (b := L₂ + δ)) ?_
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact hy (by simp [trapTent_eq_zero_of_le hδ hlt.le])
  · exact hy (by simp [trapTent_eq_zero_of_ge hδ hgt.le])

/-- Uniform bound on the Fourier transform of `trapTent`:
`‖𝓕 (trapTent L₁ L₂ δ) ξ‖ ≤ (L₂ - L₁) + 2 * δ`. -/
theorem norm_fourier_trapTent_le_width {L₁ L₂ δ : ℝ} (hL : L₁ ≤ L₂) (hδ : 0 < δ) (ξ : ℝ) :
    ‖𝓕 (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ)) ξ‖ ≤ (L₂ - L₁) + 2 * δ := by
  refine (Real.norm_fourier_le_integral_norm _ ξ).trans ?_
  have hsupp : Function.support (fun y : ℝ ↦ ‖(trapTent L₁ L₂ δ y : ℂ)‖) ⊆
      Set.Icc (L₁ - δ) (L₂ + δ) := by
    intro y hy; rw [Function.mem_support] at hy
    by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · exact hy (by simp [trapTent_eq_zero_of_le hδ hlt.le])
    · exact hy (by simp [trapTent_eq_zero_of_ge hδ hgt.le])
  have heq : ∫ y : ℝ, ‖(trapTent L₁ L₂ δ y : ℂ)‖ =
      ∫ y in Set.Icc (L₁ - δ) (L₂ + δ), ‖(trapTent L₁ L₂ δ y : ℂ)‖ :=
    (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      by_contra hne; exact hy (hsupp hne)).symm
  rw [heq]
  have hmono : (∫ y in Set.Icc (L₁ - δ) (L₂ + δ), ‖(trapTent L₁ L₂ δ y : ℂ)‖) ≤
      ∫ _ in Set.Icc (L₁ - δ) (L₂ + δ), (1 : ℝ) :=
    setIntegral_mono_on
      ((Complex.continuous_ofReal.comp
        (trapTent_continuous L₁ L₂ δ)).norm.continuousOn.integrableOn_Icc)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun y _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (trapTent_nonneg L₁ L₂ δ y)]
        exact trapTent_le_one L₁ L₂ δ y
  refine hmono.trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  linarith

/-- Quadratic decay bound on the Fourier transform of `trapTent`:
for `ξ ≠ 0`, `‖𝓕 (trapTent L₁ L₂ δ) ξ‖ ≤ 1 / (δ * π ^ 2 * ξ ^ 2)`. -/
theorem norm_fourier_trapTent_le_inv_sq {L₁ L₂ δ ξ : ℝ} (hL : L₁ ≤ L₂) (hδ : 0 < δ)
    (hξ : ξ ≠ 0) :
    ‖𝓕 (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ)) ξ‖ ≤ 1 / (δ * π ^ 2 * ξ ^ 2) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set α : ℂ := ((-2 * π * ξ : ℝ) : ℂ) * Complex.I
  have hα : α ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (by
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hξ)) Complex.I_ne_zero
  have hα_norm : ‖α‖ = 2 * π * |ξ| := by
    dsimp only [α]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos]
  have hpt_eq : ∀ y : ℝ,
      Complex.exp (↑(-2 * π * y * ξ) * Complex.I) • (trapTent L₁ L₂ δ y : ℂ) =
        (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) := fun y ↦ by
    rw [smul_eq_mul, mul_comm]; congr 2; dsimp only [α]; push_cast; ring
  simp_rw [hpt_eq]
  have hsupp : ∀ y ∉ Set.Icc (L₁ - δ) (L₂ + δ),
      (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) = 0 := fun y hy ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hlt | hgt
    · simp [trapTent_eq_zero_of_le hδ hlt.le]
    · simp [trapTent_eq_zero_of_ge hδ hgt.le]
  have hint_eq : ∫ y : ℝ, (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) =
      ∫ y in (L₁ - δ)..(L₂ + δ), (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  rw [hint_eq]
  have hcont : Continuous fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) :=
    (Complex.continuous_ofReal.comp (trapTent_continuous L₁ L₂ δ)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (L₁ - δ) L₂)
    (hcont.intervalIntegrable L₂ (L₂ + δ)),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (L₁ - δ) L₁)
    (hcont.intervalIntegrable L₁ L₂)]
  have hof : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := fun u ↦ by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id u).ofReal_comp
  have hexp_d : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (α * (x : ℂ)))
      (α * Complex.exp (α * (u : ℂ))) u := fun u ↦ by
    convert ((hof u).const_mul α).cexp using 1; ring
  have hδc : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
  have hI1 : ∫ y in (L₁ - δ)..L₁, (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) =
      Complex.exp (α * (L₁ : ℂ)) / α -
        (Complex.exp (α * (L₁ : ℂ)) - Complex.exp (α * ((L₁ - δ : ℝ) : ℂ))) /
          ((δ : ℂ) * α ^ 2) := by
    have hcongr : ∫ y in (L₁ - δ)..L₁, (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) =
        ∫ y in (L₁ - δ)..L₁,
          (((y : ℂ) - ((L₁ - δ : ℝ) : ℂ)) / (δ : ℂ)) * Complex.exp (α * (y : ℂ)) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith : L₁ - δ ≤ L₁)] at hy
        rw [trapTent_eq_left_ramp hL hδ hy.1 hy.2]; push_cast; ring
    rw [hcongr]
    let G : ℝ → ℂ := fun y ↦
      ((((y : ℂ) - ((L₁ - δ : ℝ) : ℂ)) / (δ : ℂ)) / α - 1 / ((δ : ℂ) * α ^ 2)) *
        Complex.exp (α * (y : ℂ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := L₁ - δ) (b := L₁) (f := G)
      (f' := fun y : ℝ ↦ (((y : ℂ) - ((L₁ - δ : ℝ) : ℂ)) / (δ : ℂ)) * Complex.exp (α * (y : ℂ)))
      (fun y _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦
            ((((x : ℂ) - ((L₁ - δ : ℝ) : ℂ)) / (δ : ℂ)) / α - 1 / ((δ : ℂ) * α ^ 2)))
            (1 / ((δ : ℂ) * α)) y := by
          have h1 := ((((hof y).sub_const ((L₁ - δ : ℝ) : ℂ)).div_const
            (δ : ℂ)).div_const α).sub_const (1 / ((δ : ℂ) * α ^ 2))
          convert h1 using 1; field_simp [hδc, hα]
        convert hlin.mul (hexp_d y) using 1; field_simp [hδc, hα]; ring)
      ((((Complex.continuous_ofReal.sub continuous_const).div_const (δ : ℂ)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          Complex.continuous_ofReal))).intervalIntegrable _ _)
    rw [hftc]; dsimp only [G]
    rw [show ((L₁ : ℂ) - ((L₁ - δ : ℝ) : ℂ)) = (δ : ℂ) by push_cast; ring, sub_self, zero_div,
      zero_div, div_self hδc]
    field_simp [hδc, hα]; ring
  have hI2 : ∫ y in L₁..L₂, (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) =
      (Complex.exp (α * (L₂ : ℂ)) - Complex.exp (α * (L₁ : ℂ))) / α := by
    have hcongr : ∫ y in L₁..L₂, (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) =
        ∫ y in L₁..L₂, Complex.exp (α * (y : ℂ)) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hL] at hy
        rw [trapTent_eq_one_of_mem_Icc hδ hy.1 hy.2, Complex.ofReal_one, one_mul]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := L₁) (b := L₂)
      (f := fun y : ℝ ↦ Complex.exp (α * (y : ℂ)) / α)
      (f' := fun y : ℝ ↦ Complex.exp (α * (y : ℂ)))
      (fun y _ ↦ by convert (hexp_d y).div_const α using 1; field_simp [hα])
      ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).intervalIntegrable _ _)
    rw [hftc, ← sub_div]
  have hI3 : ∫ y in L₂..(L₂ + δ), (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) =
      -(Complex.exp (α * (L₂ : ℂ)) / α) +
        (Complex.exp (α * ((L₂ + δ : ℝ) : ℂ)) - Complex.exp (α * (L₂ : ℂ))) /
          ((δ : ℂ) * α ^ 2) := by
    have hcongr : ∫ y in L₂..(L₂ + δ), (trapTent L₁ L₂ δ y : ℂ) * Complex.exp (α * (y : ℂ)) =
        ∫ y in L₂..(L₂ + δ),
          ((((L₂ + δ : ℝ) : ℂ) - (y : ℂ)) / (δ : ℂ)) * Complex.exp (α * (y : ℂ)) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith : L₂ ≤ L₂ + δ)] at hy
        rw [trapTent_eq_right_ramp hL hδ hy.1 hy.2]; push_cast; ring
    rw [hcongr]
    let G : ℝ → ℂ := fun y ↦
      (((((L₂ + δ : ℝ) : ℂ) - (y : ℂ)) / (δ : ℂ)) / α + 1 / ((δ : ℂ) * α ^ 2)) *
        Complex.exp (α * (y : ℂ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := L₂) (b := L₂ + δ) (f := G)
      (f' := fun y : ℝ ↦ ((((L₂ + δ : ℝ) : ℂ) - (y : ℂ)) / (δ : ℂ)) * Complex.exp (α * (y : ℂ)))
      (fun y _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦
            (((((L₂ + δ : ℝ) : ℂ) - (x : ℂ)) / (δ : ℂ)) / α + 1 / ((δ : ℂ) * α ^ 2)))
            (-1 / ((δ : ℂ) * α)) y := by
          have h1 := (((((hasDerivAt_const y ((L₂ + δ : ℝ) : ℂ)).sub (hof y)).div_const
            (δ : ℂ)).div_const α).add_const (1 / ((δ : ℂ) * α ^ 2)))
          convert h1 using 1; field_simp [hδc, hα]; ring
        convert hlin.mul (hexp_d y) using 1; field_simp [hδc, hα]; ring)
      ((((continuous_const.sub Complex.continuous_ofReal).div_const (δ : ℂ)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          Complex.continuous_ofReal))).intervalIntegrable _ _)
    rw [hftc]; dsimp only [G]
    rw [show (((L₂ + δ : ℝ) : ℂ) - (L₂ : ℂ)) = (δ : ℂ) by push_cast; ring, sub_self, zero_div,
      zero_div, div_self hδc]
    field_simp [hδc, hα]; ring
  rw [hI1, hI2, hI3]
  have hcomb :
      Complex.exp (α * (L₁ : ℂ)) / α -
        (Complex.exp (α * (L₁ : ℂ)) - Complex.exp (α * ((L₁ - δ : ℝ) : ℂ))) / ((δ : ℂ) * α ^ 2) +
      (Complex.exp (α * (L₂ : ℂ)) - Complex.exp (α * (L₁ : ℂ))) / α +
      (-(Complex.exp (α * (L₂ : ℂ)) / α) +
        (Complex.exp (α * ((L₂ + δ : ℝ) : ℂ)) - Complex.exp (α * (L₂ : ℂ))) / ((δ : ℂ) * α ^ 2)) =
      (Complex.exp (α * ((L₂ + δ : ℝ) : ℂ)) - Complex.exp (α * (L₂ : ℂ)) -
        Complex.exp (α * (L₁ : ℂ)) + Complex.exp (α * ((L₁ - δ : ℝ) : ℂ))) / ((δ : ℂ) * α ^ 2) := by
    field_simp [hδc, hα]; ring
  rw [hcomb, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le, hα_norm]
  have hexp_one : ∀ r : ℝ, ‖Complex.exp (α * (r : ℂ))‖ = 1 := fun r ↦ by
    dsimp only [α]
    rw [show ((-2 * π * ξ : ℝ) : ℂ) * Complex.I * (r : ℂ) =
      (((-2 * π * ξ * r : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (α * ((L₂ + δ : ℝ) : ℂ)) - Complex.exp (α * (L₂ : ℂ)) -
      Complex.exp (α * (L₁ : ℂ)) + Complex.exp (α * ((L₁ - δ : ℝ) : ℂ))‖ ≤ 4 := by
    calc _ ≤ ‖Complex.exp (α * ((L₂ + δ : ℝ) : ℂ)) - Complex.exp (α * (L₂ : ℂ)) -
              Complex.exp (α * (L₁ : ℂ))‖ +
            ‖Complex.exp (α * ((L₁ - δ : ℝ) : ℂ))‖ := norm_add_le _ _
      _ ≤ (‖Complex.exp (α * ((L₂ + δ : ℝ) : ℂ)) - Complex.exp (α * (L₂ : ℂ))‖ +
            ‖Complex.exp (α * (L₁ : ℂ))‖) + 1 := by
          rw [hexp_one]; gcongr; exact norm_sub_le _ _
      _ ≤ ((‖Complex.exp (α * ((L₂ + δ : ℝ) : ℂ))‖ + ‖Complex.exp (α * (L₂ : ℂ))‖) + 1) + 1 := by
          rw [hexp_one]; gcongr; exact norm_sub_le _ _
      _ = 4 := by rw [hexp_one, hexp_one]; norm_num
  have hden : δ * (2 * π * |ξ|) ^ 2 = 4 * (δ * π ^ 2 * ξ ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  rw [hden]
  calc _ ≤ 4 / (4 * (δ * π ^ 2 * ξ ^ 2)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (δ * π ^ 2 * ξ ^ 2) := by
        have hpos : δ * π ^ 2 * ξ ^ 2 ≠ 0 := by positivity
        field_simp [hpos]

private lemma integrable_inv_sq_Ioi {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun ξ : ℝ ↦ 1 / ξ ^ 2) (Set.Ioi R) volume := by
  have h := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hR
  refine h.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
  have hpos : 0 < ξ := hR.trans hξ
  dsimp only
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    one_div]

private lemma integral_inv_sq_Ioi {R : ℝ} (hR : 0 < R) :
    ∫ ξ in Set.Ioi R, (1 : ℝ) / ξ ^ 2 = 1 / R := by
  have h := integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hR
  have hcongr : ∫ ξ in Set.Ioi R, (1 : ℝ) / ξ ^ 2 = ∫ ξ in Set.Ioi R, ξ ^ (-2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ by
      have hpos : 0 < ξ := hR.trans hξ
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
        one_div]
  rw [hcongr, h, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; field_simp [hR.ne']

private lemma integral_inv_sq_Iio {R : ℝ} (hR : 0 < R) :
    ∫ ξ in Set.Iio (-R), (1 : ℝ) / ξ ^ 2 = 1 / R := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi R = Set.Iio (-R) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun ξ : ℝ ↦ (1 : ℝ) / ξ ^ 2) (Set.Ioi R)
  change ∫ ξ in (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi R, (1 : ℝ) / (-ξ) ^ 2 =
      ∫ ξ in Set.Ioi R, (1 : ℝ) / ξ ^ 2 at h
  rw [hpre] at h
  simp only [neg_sq] at h
  exact h.trans (integral_inv_sq_Ioi hR)

/-- `L¹` integrability of `𝓕 (trapTent L₁ L₂ δ)` on `ℝ`. -/
theorem integrable_fourier_trapTent {L₁ L₂ δ : ℝ} (hL : L₁ ≤ L₂) (hδ : 0 < δ) :
    Integrable (𝓕 (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ))) volume := by
  have hcont : Continuous (𝓕 (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner (integrable_trapTent_complex hδ)
  set g : ℝ → ℝ := fun ξ ↦ if |ξ| ≤ 1 then (L₂ - L₁) + 2 * δ else 1 / (δ * π ^ 2 * ξ ^ 2)
  have hg_int : Integrable g volume := by
    have h1 : IntegrableOn g (Set.Icc (-1) 1) volume := by
      refine (integrableOn_const (C := (L₂ - L₁) + 2 * δ)
        (hs := measure_Icc_lt_top.ne)).congr_fun (fun ξ hξ ↦ ?_) measurableSet_Icc
      dsimp only [g]; simp only [abs_le.mpr hξ, ↓reduceIte]
    have h2 : IntegrableOn g (Set.Ioi 1) volume := by
      have hi : IntegrableOn (fun ξ : ℝ ↦ 1 / (δ * π ^ 2) * (1 / ξ ^ 2)) (Set.Ioi 1) volume :=
        (integrable_inv_sq_Ioi one_pos).const_mul (1 / (δ * π ^ 2))
      refine hi.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
      have hgt : ¬ |ξ| ≤ 1 := by rw [abs_of_pos (one_pos.trans hξ)]; linarith [Set.mem_Ioi.mp hξ]
      dsimp only [g]; simp only [hgt, ↓reduceIte]; ring
    have h3 : IntegrableOn g (Set.Iio (-1)) volume := by
      have hi : IntegrableOn (fun ξ : ℝ ↦ 1 / (δ * π ^ 2) * (1 / (-ξ) ^ 2))
          (-Set.Ioi (1 : ℝ)) volume :=
        ((integrable_inv_sq_Ioi one_pos).comp_neg).const_mul (1 / (δ * π ^ 2))
      rw [Set.neg_Ioi] at hi
      refine hi.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Iio
      have hgt : ¬ |ξ| ≤ 1 := by
        have hlt : ξ < -1 := Set.mem_Iio.mp hξ
        rw [abs_of_neg (by linarith)]; linarith
      dsimp only [g]; simp only [hgt, ↓reduceIte, neg_sq]; ring
    have hunion : (Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi 1) ∪ Set.Iio (-1) = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, Set.mem_univ,
        iff_true]
      by_cases h1 : x < -1
      · right; exact h1
      · by_cases h2 : 1 < x
        · left; right; exact h2
        · left; left; exact ⟨by linarith, by linarith⟩
    rw [← integrableOn_univ, ← hunion]
    exact (h1.union h2).union h3
  refine hg_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [g]
  split_ifs with hξ
  · exact norm_fourier_trapTent_le_width hL hδ ξ
  · have hne : ξ ≠ 0 := fun h0 ↦ hξ (by rw [h0, abs_zero]; norm_num)
    exact norm_fourier_trapTent_le_inv_sq hL hδ hne

/-- Tail `L¹` bound on `𝓕 (trapTent L₁ L₂ δ)`: for any `R > 0`,
`∫_{|ξ| > R} ‖𝓕 (trapTent L₁ L₂ δ) ξ‖ dξ ≤ 1 / (δ * R)`. -/
theorem integral_norm_fourier_trapTent_tail_le {L₁ L₂ δ R : ℝ} (hL : L₁ ≤ L₂) (hδ : 0 < δ)
    (hR : 0 < R) :
    ∫ ξ in {ξ : ℝ | R < |ξ|}, ‖𝓕 (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ)) ξ‖ ≤
      1 / (δ * R) := by
  have hset : {ξ : ℝ | R < |ξ|} = Set.Ioi R ∪ Set.Iio (-R) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi R) (Set.Iio (-R)) :=
    Set.disjoint_left.mpr fun ξ h1 h2 ↦ by linarith [Set.mem_Ioi.mp h1, Set.mem_Iio.mp h2]
  have hint_all := (integrable_fourier_trapTent hL hδ).norm
  rw [hset, setIntegral_union hdisj measurableSet_Iio hint_all.integrableOn hint_all.integrableOn]
  have hpos_bd : ∫ ξ in Set.Ioi R, ‖𝓕 (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ)) ξ‖ ≤
      1 / (δ * π ^ 2 * R) := by
    have hdom : IntegrableOn (fun ξ : ℝ ↦ (1 / (δ * π ^ 2)) * (1 / ξ ^ 2)) (Set.Ioi R) volume :=
      (integrable_inv_sq_Ioi hR).const_mul _
    refine (setIntegral_mono_on hint_all.integrableOn hdom measurableSet_Ioi fun ξ hξ ↦ ?_).trans ?_
    · have hne : ξ ≠ 0 := (hR.trans (Set.mem_Ioi.mp hξ)).ne'
      exact (norm_fourier_trapTent_le_inv_sq hL hδ hne).trans_eq (by ring)
    · rw [integral_const_mul, integral_inv_sq_Ioi hR]; ring_nf; exact le_rfl
  have hneg_bd : ∫ ξ in Set.Iio (-R), ‖𝓕 (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ)) ξ‖ ≤
      1 / (δ * π ^ 2 * R) := by
    have hdom : IntegrableOn (fun ξ : ℝ ↦ (1 / (δ * π ^ 2)) * (1 / ξ ^ 2))
        (Set.Iio (-R)) volume := by
      have hi : IntegrableOn (fun ξ : ℝ ↦ (1 / (δ * π ^ 2)) * (1 / (-ξ) ^ 2))
          (-Set.Ioi R) volume :=
        ((integrable_inv_sq_Ioi hR).comp_neg).const_mul (1 / (δ * π ^ 2))
      rw [Set.neg_Ioi] at hi
      refine hi.congr_fun (fun ξ _ ↦ ?_) measurableSet_Iio
      simp only [neg_sq]
    refine (setIntegral_mono_on hint_all.integrableOn hdom measurableSet_Iio fun ξ hξ ↦ ?_).trans ?_
    · have hne : ξ ≠ 0 := by linarith [Set.mem_Iio.mp hξ]
      exact (norm_fourier_trapTent_le_inv_sq hL hδ hne).trans_eq (by ring)
    · rw [integral_const_mul, integral_inv_sq_Iio hR]; ring_nf; exact le_rfl
  have hpi2 : (2 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  calc _ ≤ 1 / (δ * π ^ 2 * R) + 1 / (δ * π ^ 2 * R) := add_le_add hpos_bd hneg_bd
    _ = 2 / (δ * π ^ 2 * R) := by ring
    _ ≤ π ^ 2 / (δ * π ^ 2 * R) := div_le_div_of_nonneg_right hpi2 (by positivity)
    _ = 1 / (δ * R) := by
        have hpi_ne : π ^ 2 ≠ 0 := by positivity
        field_simp [hδ.ne', hR.ne', hpi_ne]

/-- Total `L¹` bound on `𝓕 (trapTent L₁ L₂ δ)`:
`∫ ξ : ℝ, ‖𝓕 (trapTent L₁ L₂ δ) ξ‖ ≤ 2 * ((L₂ - L₁) + 2 * δ) + 1 / δ`. -/
theorem integral_norm_fourier_trapTent_le {L₁ L₂ δ : ℝ} (hL : L₁ ≤ L₂) (hδ : 0 < δ) :
    ∫ ξ : ℝ, ‖𝓕 (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ)) ξ‖ ≤
      2 * ((L₂ - L₁) + 2 * δ) + 1 / δ := by
  have hint_all := (integrable_fourier_trapTent hL hδ).norm
  have hpart : (Set.Icc (-1 : ℝ) 1) ∪ {ξ : ℝ | 1 < |ξ|} = Set.univ := by
    ext ξ
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true, ← abs_le]
    exact le_or_gt |ξ| 1
  have hdisj : Disjoint (Set.Icc (-1 : ℝ) 1) {ξ : ℝ | 1 < |ξ|} :=
    Set.disjoint_left.mpr fun ξ h1 h2 ↦ by
      have := abs_le.mpr h1; linarith [Set.mem_ofPred_eq.mp h2]
  have hmeas_tail : MeasurableSet {ξ : ℝ | (1 : ℝ) < |ξ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [← setIntegral_univ, ← hpart,
    setIntegral_union hdisj hmeas_tail hint_all.integrableOn hint_all.integrableOn]
  have hmid : ∫ ξ in Set.Icc (-1 : ℝ) 1, ‖𝓕 (fun y : ℝ ↦ (trapTent L₁ L₂ δ y : ℂ)) ξ‖ ≤
      2 * ((L₂ - L₁) + 2 * δ) := by
    refine (setIntegral_mono_on hint_all.integrableOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun ξ _ ↦
        norm_fourier_trapTent_le_width hL hδ ξ).trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.toReal_ofReal zero_le_two]
  have htail := integral_norm_fourier_trapTent_tail_le hL hδ one_pos
  rw [mul_one] at htail
  linarith

/-- Exact `L¹` Fourier inversion for `trapTent`:
`(trapTent L₁ L₂ δ y : ℂ) = ∫ ξ : ℝ, (𝓕 (trapTent L₁ L₂ δ) ξ) * exp (2 * π * I * ξ * y)`. -/
theorem trapTent_eq_integral_fourier {L₁ L₂ δ : ℝ} (hL : L₁ ≤ L₂) (hδ : 0 < δ) (y : ℝ) :
    (trapTent L₁ L₂ δ y : ℂ) =
      ∫ ξ : ℝ, (𝓕 (fun x : ℝ ↦ (trapTent L₁ L₂ δ x : ℂ)) ξ) *
        Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) := by
  have hinv := (Complex.continuous_ofReal.comp (trapTent_continuous L₁ L₂ δ)).fourierInv_fourier_eq
    (integrable_trapTent_complex hδ) (integrable_fourier_trapTent hL hδ)
  have hpt : 𝓕⁻ (𝓕 (fun x : ℝ ↦ (trapTent L₁ L₂ δ x : ℂ))) y = (trapTent L₁ L₂ δ y : ℂ) :=
    congrFun hinv y
  rw [Real.fourierInv_eq'] at hpt
  rw [← hpt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; ring

/-! ### Section 4: Twisted Halász–Montgomery–Tenenbaum + Abel Partial Summation -/

private lemma abel_sum_Ioc_div_eq (g : ℕ → ℂ) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM : M₁ < M₂) :
    let S : ℕ → ℂ := fun k ↦ ∑ n ∈ Finset.Icc 1 k, g n
    ∑ m ∈ Finset.Ioc M₁ M₂, g m / (m : ℂ) =
      S M₂ / (M₂ : ℂ) - S M₁ / ((M₁ + 1 : ℕ) : ℂ) +
      ∑ m ∈ Finset.Ico (M₁ + 1) M₂, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)) := by
  intro S
  have hstep : ∀ m : ℕ, 1 ≤ m → g m = S m - S (m - 1) := fun m hm ↦ by
    dsimp only [S]
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hsum_eq : ∑ m ∈ Finset.Ioc M₁ M₂, g m / (m : ℂ) =
      ∑ m ∈ Finset.Ico (M₁ + 1) (M₂ + 1), (S m / (m : ℂ) - S (m - 1) / (m : ℂ)) := by
    rw [show Finset.Ioc M₁ M₂ = Finset.Ico (M₁ + 1) (M₂ + 1) by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hstep m (by have := (Finset.mem_Ico.mp hm).1; omega), sub_div]
  rw [hsum_eq, Finset.sum_sub_distrib]
  have h1 : ∑ m ∈ Finset.Ico (M₁ + 1) (M₂ + 1), S m / (m : ℂ) =
      S M₂ / (M₂ : ℂ) + ∑ m ∈ Finset.Ico (M₁ + 1) M₂, S m / (m : ℂ) := by
    rw [Finset.sum_Ico_succ_top (by omega : M₁ + 1 ≤ M₂), add_comm]
  have h2 : ∑ m ∈ Finset.Ico (M₁ + 1) (M₂ + 1), S (m - 1) / (m : ℂ) =
      S M₁ / ((M₁ + 1 : ℕ) : ℂ) +
      ∑ m ∈ Finset.Ico (M₁ + 1) M₂, S m / ((m + 1 : ℕ) : ℂ) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : M₁ + 1 < M₂ + 1),
      show M₁ + 1 - 1 = M₁ by omega]
    congr 1
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
    · intro k hk; refine ⟨k + 1, ?_, by omega⟩
      rw [Finset.mem_Ico] at hk ⊢; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      rw [show m - 1 + 1 = m by omega]
  rw [h1, h2]
  have h3 : ∑ m ∈ Finset.Ico (M₁ + 1) M₂, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)) =
      (∑ m ∈ Finset.Ico (M₁ + 1) M₂, S m / (m : ℂ)) -
      (∑ m ∈ Finset.Ico (M₁ + 1) M₂, S m / ((m + 1 : ℕ) : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h3]; ring

private lemma distanceSq_sub_le_of_le {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {x X : ℝ} (hx : 2 ≤ x) (hxX : x ≤ X) :
    Pretentious.distanceSq f g X - Pretentious.distanceSq f g x ≤
      2 * (Real.log (Real.log X) - Real.log (Real.log x) + 30 / Real.log x) := by
  have hsub : Pretentious.primesInRange 0 x ⊆ Pretentious.primesInRange 0 X := fun p hp ↦ by
    rcases Pretentious.mem_primesInRange.mp hp with ⟨hpr, h0, hpx⟩
    exact Pretentious.mem_primesInRange.mpr ⟨hpr, h0, hpx.trans hxX⟩
  have hsdiff : Pretentious.primesInRange 0 X \ Pretentious.primesInRange 0 x =
      Pretentious.primesInRange x X := by
    ext p; simp only [Finset.mem_sdiff, Pretentious.mem_primesInRange]
    constructor
    · rintro ⟨⟨hpr, _, hpX⟩, hnot⟩
      refine ⟨hpr, ?_, hpX⟩
      by_contra hle; push Not at hle
      exact hnot ⟨hpr, Nat.cast_pos.mpr hpr.pos, hle⟩
    · rintro ⟨hpr, hxp, hpX⟩
      exact ⟨⟨hpr, Nat.cast_pos.mpr hpr.pos, hpX⟩, fun ⟨_, _, hpx⟩ ↦ by linarith⟩
  rw [Pretentious.distanceSq_def, Pretentious.distanceSq_def, Pretentious.distanceSqOn_def,
    Pretentious.distanceSqOn_def, ← Finset.sum_sdiff_eq_sub hsub, hsdiff]
  have hterm : ∑ p ∈ Pretentious.primesInRange x X,
      (1 - (f p * (starRingEnd ℂ) (g p)).re) / (p : ℝ) ≤
      2 * ∑ p ∈ Pretentious.primesInRange x X, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos
    have hre : -(f p * (starRingEnd ℂ) (g p)).re ≤ 1 := by
      have h1 : |(f p * (starRingEnd ℂ) (g p)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, Complex.norm_conj]
          nlinarith [hf p, hg p, norm_nonneg (f p), norm_nonneg (g p)])
      linarith [neg_le_abs (f p * (starRingEnd ℂ) (g p)).re]
    rw [show 2 * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
  have hMM := (abs_le.mp (Pretentious.abs_sum_inv_primesInRange_sub_log_log_le hx hxX)).2
  linarith

private lemma one_add_mul_exp_neg_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 + b) * Real.exp (-b) ≤ (1 + a) * Real.exp (-a) := by
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) (-x * Real.exp (-x)) x := fun x _ ↦ by
    have h1 := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).mul
      ((hasDerivAt_id' x).neg.exp)
    convert h1 using 1
    dsimp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]; ring
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (by fun_prop : Continuous fun t : ℝ ↦ (1 + t) * Real.exp (-t)).continuousOn
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hx_mem := interior_subset hx
      rw [(hderiv x hx_mem).deriv]
      have hx_nn : 0 ≤ x := ha.trans hx_mem.1
      nlinarith [Real.exp_pos (-x)])
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma log_div_antitone {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun t : ℝ ↦ Real.log t / t) ((1 - Real.log x) / x ^ 2) x := fun x hx ↦ by
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le (ha.trans hx.1)
    have h1 := (Real.hasDerivAt_log hx_pos.ne').div (hasDerivAt_id' x) hx_pos.ne'
    convert h1 using 1; field_simp [hx_pos.ne']
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx ↦ ((Real.continuousAt_log ((Real.exp_pos 1).trans_le (ha.trans hx.1)).ne').div
      continuousAt_id ((Real.exp_pos 1).trans_le (ha.trans hx.1)).ne').continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hx_mem := interior_subset hx
      change deriv (fun t : ℝ ↦ Real.log t / t) x ≤ 0
      rw [(hderiv x hx_mem).deriv]
      have hlog_ge1 : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (ha.trans hx_mem.1)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x))
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Twisted HMT + Abel partial summation bound** for dyadic Dirichlet polynomials
`∑_{y₁ < m ≤ y₂} f(m) m^{-1 - iτ}` when `f` has pretentious distance `≥ B` from all
`archTwist t` (`|t| ≤ 2 X`), `X ^ c ≤ y₁ ≤ y₂ ≤ 16 * y₁`, `y₂ ≤ 16 * X`, and `|τ| ≤ (3 / 2) * X`. -/
theorem exists_twisted_hmt_dyadic_le :
    ∃ C_HMT : ℝ, 0 < C_HMT ∧
      ∀ {c X B y₁ y₂ τ : ℝ}, 0 < c → c ≤ 1 →
        max 10 (Real.exp (6 / c)) ≤ X → 0 ≤ B →
        ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        (∀ t : ℝ, |t| ≤ 2 * X → B ≤ Pretentious.distance f (Pretentious.archTwist t) X) →
        X ^ c ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 16 * y₁ → y₂ ≤ 16 * X → |τ| ≤ (3 / 2) * X →
        let M₀ : ℝ := max 0 (B ^ 2 - (2 * Real.log (1 / c) + 20))
        ‖∑ m ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊, f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ))‖ ≤
          C_HMT * ((1 + M₀) * Real.exp (-M₀) + 2 / X +
            Real.log (Real.log (X ^ c)) / Real.log (X ^ c)) := by
  obtain ⟨C, hC, hHMT⟩ := Pretentious.exists_halasz_montgomery_tenenbaum
  refine ⟨14 * C, by positivity,
    fun {c X B y₁ y₂ τ} hc hc1 hX hB {f} hf_cm hf hdist hy₁ hy₁₂ hy₂_rat hy₂X hτ ↦ ?_⟩
  intro M₀
  have hX10 : 10 ≤ X := (le_max_left _ _).trans hX
  have hXexp : Real.exp (6 / c) ≤ X := (le_max_right _ _).trans hX
  have hlogX_ge : 6 / c ≤ Real.log X := by
    rw [← Real.log_exp (6 / c)]; exact Real.log_le_log (Real.exp_pos _) hXexp
  have hlogXc_ge6 : 6 ≤ Real.log (X ^ c) := by
    rw [Real.log_rpow (by linarith)]; exact (div_le_iff₀ hc).mp hlogX_ge |> fun h ↦ by linarith
  have hXc_ge10 : 10 ≤ X ^ c := by
    have h1 : Real.exp 6 ≤ X ^ c := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos (by linarith) c)]
      exact Real.exp_le_exp.mpr hlogXc_ge6
    have h2 : (10 : ℝ) ≤ Real.exp 6 := by
      have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (10 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) this 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hy₁_ge10 : 10 ≤ y₁ := hXc_ge10.trans hy₁
  have hM₀_nn : 0 ≤ M₀ := le_max_left _ _
  have hloglog_nn : 0 ≤ Real.log (Real.log (X ^ c)) / Real.log (X ^ c) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  set η : ℝ := 2 * C * ((1 + M₀) * Real.exp (-M₀) + 2 / X +
    Real.log (Real.log (X ^ c)) / Real.log (X ^ c))
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  by_cases hfl : ⌊y₂⌋₊ ≤ ⌊y₁⌋₊
  · have hemp : Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (by positivity)
  push Not at hfl
  set M₁ : ℕ := ⌊y₁⌋₊
  set M₂ : ℕ := ⌊y₂⌋₊
  have hM₁_ge3 : 3 ≤ M₁ := Nat.le_floor (by norm_cast; linarith)
  set g : ArithmeticFunction ℂ :=
    { toFun := fun n ↦ f n * Pretentious.archTwist (-τ) n
      map_zero' := by simp }
  have hg_cm : g.IsCompletelyMultiplicative := by
    refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr
      ⟨by simp [g, hf_cm.map_one, Pretentious.archTwist_def], fun {a b} _ _ ↦ ?_⟩
    simp only [g, ArithmeticFunction.coe_mk, hf_cm.map_mul,
      (Pretentious.isCompletelyMultiplicative_archTwist (-τ)).map_mul]
    ring
  have hg_bd : ∀ n, ‖g n‖ ≤ 1 := fun n ↦ by
    simp only [g, ArithmeticFunction.coe_mk, norm_mul]
    have h2 : ‖Pretentious.archTwist (-τ) n‖ ≤ 1 := by
      rw [Pretentious.archTwist_def]; split_ifs with hn
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [Real.rpow_zero]
    nlinarith [hf n, norm_nonneg (f n), norm_nonneg (Pretentious.archTwist (-τ) n)]
  have hS_bound : ∀ m : ℕ, M₁ ≤ m → m ≤ M₂ →
      ‖∑ n ∈ Finset.Icc 1 m, g n‖ / (m : ℝ) ≤ η := by
    intro m hm₁ hm₂
    have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hM₁_ge3.trans hm₁)
    have hm_lo : X ^ c / 2 ≤ (m : ℝ) := by
      have : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₁
      linarith [Nat.lt_floor_add_one y₁]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    obtain ⟨t₀, ht₀, _, hbound⟩ := hHMT hg_cm hg_bd (x := (m : ℝ)) (T := X / 2) hm_ge3 (by linarith)
    simp only [Nat.floor_natCast] at hbound
    have ht₀_abs : |t₀| ≤ X / 2 := abs_le.mpr ht₀
    have hshift_bd : |τ + t₀| ≤ 2 * X := (abs_add_le τ t₀).trans (by linarith)
    have hdist_eq : Pretentious.distanceSq g (Pretentious.archTwist t₀) (m : ℝ) =
        Pretentious.distanceSq f (Pretentious.archTwist (τ + t₀)) (m : ℝ) := by
      rw [Pretentious.distanceSq_def, Pretentious.distanceSq_def, Pretentious.distanceSqOn_def,
        Pretentious.distanceSqOn_def]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have hp0 : p ≠ 0 := (Pretentious.mem_primesInRange.mp hp).1.ne_zero
      congr 2
      simp only [g, ArithmeticFunction.coe_mk, Pretentious.archTwist_def, hp0, ↓reduceIte]
      rw [mul_assoc]; congr 1
      have hconj : ∀ r : ℝ, (starRingEnd ℂ) ((p : ℂ) ^ (Complex.I * (r : ℂ))) =
          (p : ℂ) ^ (-Complex.I * (r : ℂ)) := fun r ↦ by
        rw [Complex.cpow_def_of_ne_zero hpc, Complex.cpow_def_of_ne_zero hpc, ← Complex.exp_conj,
          map_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le, Complex.conj_ofReal]
        congr 2; apply Complex.ext <;> simp
      rw [hconj t₀, hconj (τ + t₀), ← Complex.cpow_add _ _ hpc]
      congr 1; simp only [Complex.ofReal_add, Complex.ofReal_neg]; ring_nf
    have hlogm_ge : Real.log (X ^ c) - 1 ≤ Real.log (m : ℝ) := by
      have h1 : Real.log (X ^ c / 2) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) hm_lo
      rw [Real.log_div (by positivity) two_ne_zero] at h1
      linarith [Real.log_two_lt_d9]
    have hlogm_ge5 : 5 ≤ Real.log (m : ℝ) := by linarith
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    have hM_ge : M₀ ≤ Pretentious.distanceSq g (Pretentious.archTwist t₀) (m : ℝ) := by
      rw [hdist_eq]
      have harch_bd : ∀ n, ‖Pretentious.archTwist (τ + t₀) n‖ ≤ 1 := fun n ↦ by
        rw [Pretentious.archTwist_def]; split_ifs with hn
        · simp
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          simp [Real.rpow_zero]
      have hBX : B ^ 2 ≤ Pretentious.distanceSq f (Pretentious.archTwist (τ + t₀)) X := by
        have h1 := hdist (τ + t₀) hshift_bd
        rw [Pretentious.distance_def, Pretentious.distanceOn_def] at h1
        have hnn : 0 ≤ Pretentious.distanceSqOn f (Pretentious.archTwist (τ + t₀)) 0 X :=
          Pretentious.distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ harch_bd p)
        have hsq := pow_le_pow_left₀ hB h1 2
        rw [Real.sq_sqrt hnn] at hsq
        exact hsq
      have hm_nn : 0 ≤ Pretentious.distanceSq f (Pretentious.archTwist (τ + t₀)) (m : ℝ) :=
        Pretentious.distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ harch_bd p)
      by_cases hmX : (m : ℝ) ≤ X
      · have hsub := distanceSq_sub_le_of_le (g := Pretentious.archTwist (τ + t₀)) hf harch_bd
          (by linarith : (2 : ℝ) ≤ (m : ℝ)) hmX
        have hlog_rat : Real.log (Real.log X) - Real.log (Real.log (m : ℝ)) ≤
            Real.log (1 / c) + 1 := by
          have hlog_le : Real.log X / Real.log (m : ℝ) ≤ (1 / c) * Real.exp 1 := by
            have h1 : (5 / 6 : ℝ) * Real.log (X ^ c) ≤ Real.log (m : ℝ) := by linarith
            rw [Real.log_rpow (by linarith)] at h1
            rw [div_le_iff₀ (by linarith)]
            have h2 : (6 / 5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            calc Real.log X = (1 / c) * (c * Real.log X) := by field_simp [hc.ne']
              _ ≤ (1 / c) * ((6 / 5 : ℝ) * Real.log (m : ℝ)) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ ≤ (1 / c) * (Real.exp 1 * Real.log (m : ℝ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by linarith))
                      (by positivity)
              _ = (1 / c) * Real.exp 1 * Real.log (m : ℝ) := by ring
          rw [← Real.log_div hlogX_pos.ne' (by linarith)]
          calc Real.log (Real.log X / Real.log (m : ℝ))
              ≤ Real.log ((1 / c) * Real.exp 1) :=
                Real.log_le_log (div_pos hlogX_pos (by linarith)) hlog_le
            _ = Real.log (1 / c) + 1 := by
                rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
        have h30 : 30 / Real.log (m : ℝ) ≤ 6 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact max_le hm_nn (by linarith)
      · push Not at hmX
        have hmono : Pretentious.distanceSq f (Pretentious.archTwist (τ + t₀)) X ≤
            Pretentious.distanceSq f (Pretentious.archTwist (τ + t₀)) (m : ℝ) := by
          rw [Pretentious.distanceSq_def, Pretentious.distanceSq_def, Pretentious.distanceSqOn_def,
            Pretentious.distanceSqOn_def]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p hp _ ↦ ?_
          · rcases Pretentious.mem_primesInRange.mp hp with ⟨hpr, h0, hpX⟩
            exact Pretentious.mem_primesInRange.mpr ⟨hpr, h0, hpX.trans hmX.le⟩
          · have hp_pos : (0 : ℝ) < p := by
              exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos
            have hre : (f p * (starRingEnd ℂ) (Pretentious.archTwist (τ + t₀) p)).re ≤ 1 := by
              refine (Complex.re_le_norm _).trans ?_
              rw [norm_mul, Complex.norm_conj]
              nlinarith [hf p, harch_bd p, norm_nonneg (f p),
                norm_nonneg (Pretentious.archTwist (τ + t₀) p)]
            exact div_nonneg (by linarith) hp_pos.le
        exact max_le hm_nn (by linarith [Real.log_nonneg ((one_le_div hc).mpr hc1)])
    have hexp_le := one_add_mul_exp_neg_antitone hM₀_nn hM_ge
    have hloglog_le : Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) ≤
        2 * (Real.log (Real.log (X ^ c)) / Real.log (X ^ c)) := by
      by_cases hge : Real.log (X ^ c) ≤ Real.log (m : ℝ)
      · have h1 := log_div_antitone
          (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ Real.log (X ^ c)) hge
        linarith
      · push Not at hge
        have hnum : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (X ^ c)) :=
          Real.log_le_log (by linarith) hge.le
        have hden : Real.log (X ^ c) / 2 ≤ Real.log (m : ℝ) := by linarith
        calc Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)
            ≤ Real.log (Real.log (X ^ c)) / (Real.log (X ^ c) / 2) :=
              div_le_div₀ (Real.log_nonneg (by linarith)) hnum (by linarith) hden
          _ = 2 * (Real.log (Real.log (X ^ c)) / Real.log (X ^ c)) := by ring
    refine hbound.trans ?_
    have h1div : 1 / (X / 2) = 2 / X := by ring
    rw [h1div]
    dsimp only [η]
    have hterm_nn : 0 ≤ (1 + M₀) * Real.exp (-M₀) + 2 / X := by positivity
    nlinarith [hC]
  have hsum_rew : ∑ m ∈ Finset.Ioc M₁ M₂, f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ)) =
      ∑ m ∈ Finset.Ioc M₁ M₂, g m / (m : ℂ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    simp only [g, ArithmeticFunction.coe_mk, Pretentious.archTwist_def, hm_pos.ne', ↓reduceIte]
    have hexp : -(1 : ℂ) - Complex.I * (τ : ℂ) = (-1 : ℂ) + Complex.I * ((-τ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp, Complex.cpow_add _ _ hmc, Complex.cpow_neg_one, div_eq_mul_inv]; ring
  rw [hsum_rew, abel_sum_Ioc_div_eq g (by omega : 1 ≤ M₁) hfl]
  set S : ℕ → ℂ := fun k ↦ ∑ n ∈ Finset.Icc 1 k, g n
  have hT1 : ‖S M₂ / (M₂ : ℂ)‖ ≤ η := by
    rw [norm_div, Complex.norm_natCast]; exact hS_bound M₂ hfl.le le_rfl
  have hT2 : ‖S M₁ / ((M₁ + 1 : ℕ) : ℂ)‖ ≤ η := by
    rw [norm_div, Complex.norm_natCast]
    have h1 := hS_bound M₁ le_rfl hfl.le
    calc ‖S M₁‖ / ((M₁ + 1 : ℕ) : ℝ) ≤ ‖S M₁‖ / (M₁ : ℝ) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast (by omega : 0 < M₁))
            (by exact_mod_cast (by omega : M₁ ≤ M₁ + 1))
      _ ≤ η := h1
  have hT3 : ‖∑ m ∈ Finset.Ico (M₁ + 1) M₂, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ ≤
      5 * η := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ m ∈ Finset.Ico (M₁ + 1) M₂,
        ‖S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ ≤ η * (1 / ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      have hm1 : M₁ ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
      have hm2 : m ≤ M₂ := by have := (Finset.mem_Ico.mp hm).2; omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hm1c : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiff : 1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ) = 1 / ((m : ℂ) * ((m + 1 : ℕ) : ℂ)) := by
        field_simp [hmc, hm1c]; push_cast; ring
      rw [norm_mul, hdiff, norm_div, norm_one, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast,
        show ‖S m‖ * (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) =
          (‖S m‖ / (m : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (hS_bound m hm1 hm2) (by positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hharm : ∑ m ∈ Finset.Ico (M₁ + 1) M₂, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 5 := by
      have hlog : ∀ m ∈ Finset.Ico (M₁ + 1) M₂,
          (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        intro m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have := (Finset.mem_Ico.mp hm).1; exact_mod_cast (by omega : 0 < m)
        have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hm_pos.ne' (by positivity)] at h1
        have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [(show (m : ℝ) + 1 ≠ 0 by linarith)]; ring
        linarith
      refine (Finset.sum_le_sum hlog).trans ?_
      have htele : ∑ m ∈ Finset.Ico (M₁ + 1) M₂,
          (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
          Real.log (M₂ : ℝ) - Real.log ((M₁ + 1 : ℕ) : ℝ) :=
        Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) (by omega : M₁ + 1 ≤ M₂)
      have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (by omega : 0 < M₂)
      have hM₁_pos : (0 : ℝ) < ((M₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M₁ + 1)
      rw [htele, ← Real.log_div hM₂_pos.ne' hM₁_pos.ne']
      have hrat : (M₂ : ℝ) / ((M₁ + 1 : ℕ) : ℝ) ≤ 16 := by
        rw [div_le_iff₀ hM₁_pos]
        have h1 : (M₂ : ℝ) ≤ y₂ := Nat.floor_le (by linarith)
        have h2 : y₁ ≤ ((M₁ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one y₁).le
        linarith
      calc Real.log ((M₂ : ℝ) / ((M₁ + 1 : ℕ) : ℝ)) ≤ Real.log 16 :=
            Real.log_le_log (div_pos hM₂_pos hM₁_pos) hrat
        _ = Real.log (2 ^ 4) := by norm_num
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 5 := by linarith [Real.log_two_lt_d9]
    exact (mul_le_mul_of_nonneg_left hharm hη_nn).trans_eq (mul_comm _ _)
  have htri : ‖S M₂ / (M₂ : ℂ) - S M₁ / ((M₁ + 1 : ℕ) : ℂ) +
      ∑ m ∈ Finset.Ico (M₁ + 1) M₂, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ ≤
      ‖S M₂ / (M₂ : ℂ)‖ + ‖S M₁ / ((M₁ + 1 : ℕ) : ℂ)‖ +
      ‖∑ m ∈ Finset.Ico (M₁ + 1) M₂, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  dsimp only [η] at hT1 hT2 hT3
  linarith

end PaperLib.Pretentious
