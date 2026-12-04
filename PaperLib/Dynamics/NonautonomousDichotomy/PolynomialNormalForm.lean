module

public import PaperLib.Dynamics.NonautonomousDichotomy.NormalFormStep

/-!
# Dichotomy Tube Bridge and Nonautonomous Polynomial Normal-Form Reduction

This module implements Step 1 (hyperbolic tube-to-endpoint bridge and spectral localization) and
Step 2 (nonresonant polynomial normal-form reduction up to order `k` without loss of spatial
derivatives) for the nonautonomous Sternberg smooth linearization theorem
(`\label{thm:nonaut-sternberg}`).

## Main declarations

- `Dynamics.AreLocallyContDiffEquiv.areStrongLinearLocallyContDiffEquiv_of_dichotomy`:
  Dichotomy tube-to-endpoint bridge: when `0 ∉ uniformDichotomySpectrum univ T Real.exp`,
  any tube local $C^\ell$-equivalence `AreLocallyContDiffEquiv ℓ T U` upgrades to
  `AreStrongLinearLocallyContDiffEquiv ℓ T U`.
- `Dynamics.NonautSternbergNonresonant`, `Dynamics.nonautSternbergNonresonant_def`,
  `Dynamics.nonautSternbergNonresonant_iff`: multi-index nonresonance predicate
  `[a_i, b_i] ∩ [⟨a, q⟩, ⟨b, q⟩] = ∅` for `i : Fin n` and `q : Fin n → ℕ`
  (`2 ≤ ∑ j, q j ≤ k`).
- `Dynamics.exists_polynomialNormalForm_reduction`: full Step 1 + Step 2 reduction producing a
  globally Lipschitz $k$-flat Carathéodory perturbation `f_hat ∈ MemExpCaratheodoryClass (k + 2)`
  whose mild flow is locally $C^\ell$-equivalent to the original flow `U` for all `ℓ`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Pointwise Topology

namespace Dynamics

/-! ### 1. Dichotomy tube-to-endpoint bridge -/

section DichotomyTubeBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under a uniform exponential dichotomy on `ℝ`, if `x ∈ ball 0 r` and `T t s x ∈ ball 0 r`,
then the entire linear trajectory `τ ↦ T τ s x` for `τ ∈ uIcc s t` remains inside
`ball 0 (2 * N * r)`. -/
lemma norm_evol_mem_uIcc_lt_of_dichotomy {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {ν N : ℝ}
    (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N)
    {r s t τ : ℝ} {x : E} (hx : x ∈ Metric.ball (0 : E) r)
    (hTx : T t s x ∈ Metric.ball (0 : E) r) (hτ : τ ∈ uIcc s t) :
    ‖T τ s x‖ < 2 * N * r := by
  have hν : 0 < ν := hdich.1
  have hN : 1 ≤ N := hdich.2.2.1
  have hidem : ∀ u : ℝ, IsIdempotentElem (P u) := fun u ↦ hdich.2.2.2.1 u (mem_univ _)
  have hdich_sh : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp 0) P Real.exp ν 0 N :=
    hdich.congr_evol fun u _ v _ ↦ by simp [shiftedEvol_exp]
  have hcomm : ∀ u v : ℝ, (T u v).comp (P v) = (P u).comp (T u v) := hdich_sh.comm_all hT
  have hfwd : ∀ u v : ℝ, v ≤ u →
      ‖(T u v).comp (P v)‖ ≤ N * Real.exp (-ν * (u - v)) := fun u v hvu ↦ by
    have hf := hdich.2.2.2.2.2.2.1 u (mem_univ _) v (mem_univ _) hvu
    rwa [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
      mul_comm (u - v) (-ν)] at hf
  have hbwd : ∀ u v : ℝ, u ≤ v →
      ‖(T u v).comp (ContinuousLinearMap.id ℝ E - P v)‖ ≤ N * Real.exp (-ν * (v - u)) :=
    fun u v huv ↦ by
      have hb := hdich.2.2.2.2.2.2.2 u (mem_univ _) v (mem_univ _) huv
      rw [hT.contEvolBack_eq (hidem v) (hcomm v u)] at hb
      have hQQ : ((T u v).comp (ContinuousLinearMap.id ℝ E - P v)).comp
          (ContinuousLinearMap.id ℝ E - P v) =
          (T u v).comp (ContinuousLinearMap.id ℝ E - P v) := by
        ext z
        have hPP : P v (P v z) = P v z := DFunLike.congr_fun (hidem v).eq z
        simp [hPP]
      rwa [hQQ, Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
        mul_comm (v - u) (-ν)] at hb
  have hbound_ordered : ∀ {a b σ : ℝ} {v : E}, a ≤ σ → σ ≤ b →
      v ∈ Metric.ball (0 : E) r → T b a v ∈ Metric.ball (0 : E) r →
      ‖T σ a v‖ < 2 * N * r := fun {a b σ v} haσ hσb hv hTv ↦ by
    have h1 : ‖T σ a (P a v)‖ < N * r := by
      have hle := ((T σ a).comp (P a)).le_opNorm v
      have hf := hfwd σ a haσ
      have hexp : Real.exp (-ν * (σ - a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le)
          (sub_nonneg.mpr haσ))
      have hv_lt : ‖v‖ < r := by simpa [mem_ball_zero_iff] using hv
      calc ‖T σ a (P a v)‖ = ‖((T σ a).comp (P a)) v‖ := rfl
        _ ≤ ‖(T σ a).comp (P a)‖ * ‖v‖ := hle
        _ ≤ (N * Real.exp (-ν * (σ - a))) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hf (norm_nonneg v)
        _ ≤ (N * 1) * ‖v‖ := by gcongr
        _ = N * ‖v‖ := by ring
        _ < N * r := mul_lt_mul_of_pos_left hv_lt (by linarith)
    have h2 : ‖T σ a ((ContinuousLinearMap.id ℝ E - P a) v)‖ < N * r := by
      have hdecomp : T σ a ((ContinuousLinearMap.id ℝ E - P a) v) =
          ((T σ b).comp (ContinuousLinearMap.id ℝ E - P b)) (T b a v) := by
        have hc : T b a (P a v) = P b (T b a v) := DFunLike.congr_fun (hcomm b a) v
        simp only [ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearMap.id_apply, map_sub]
        rw [← hc, hT.comp_apply σ b a v, hT.comp_apply σ b a (P a v)]
      rw [hdecomp]
      have hle := ((T σ b).comp (ContinuousLinearMap.id ℝ E - P b)).le_opNorm (T b a v)
      have hb := hbwd σ b hσb
      have hexp : Real.exp (-ν * (b - σ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le)
          (sub_nonneg.mpr hσb))
      have hTv_lt : ‖T b a v‖ < r := by simpa [mem_ball_zero_iff] using hTv
      calc ‖((T σ b).comp (ContinuousLinearMap.id ℝ E - P b)) (T b a v)‖
        _ ≤ ‖(T σ b).comp (ContinuousLinearMap.id ℝ E - P b)‖ * ‖T b a v‖ := hle
        _ ≤ (N * Real.exp (-ν * (b - σ))) * ‖T b a v‖ :=
            mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        _ ≤ (N * 1) * ‖T b a v‖ := by gcongr
        _ = N * ‖T b a v‖ := by ring
        _ < N * r := mul_lt_mul_of_pos_left hTv_lt (by linarith)
    have hsplit : T σ a v =
        T σ a (P a v) + T σ a ((ContinuousLinearMap.id ℝ E - P a) v) := by
      rw [← map_add]; simp
    calc ‖T σ a v‖ = ‖T σ a (P a v) + T σ a ((ContinuousLinearMap.id ℝ E - P a) v)‖ :=
          congrArg norm hsplit
      _ ≤ ‖T σ a (P a v)‖ + ‖T σ a ((ContinuousLinearMap.id ℝ E - P a) v)‖ :=
          norm_add_le _ _
      _ < N * r + N * r := add_lt_add h1 h2
      _ = 2 * N * r := by ring
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at hτ
    exact hbound_ordered hτ.1 hτ.2 hx hTx
  · rw [uIcc_of_ge hts] at hτ
    obtain ⟨y, rfl⟩ : ∃ y, x = T s t y := ⟨T t s x, (hT.comp_symm_apply s t x).symm⟩
    rw [hT.comp_symm_apply t s y] at hTx
    rw [hT.comp_apply τ s t y]
    exact hbound_ordered hτ.1 hτ.2 hTx hx

/-- **Dichotomy Tube-to-Endpoint Bridge**: if `T` is an invertible whole-line evolution family with
`0 ∉ uniformDichotomySpectrum univ T Real.exp`, then any tube local $C^\ell$-equivalence
`AreLocallyContDiffEquiv ℓ T U` implies `AreStrongLinearLocallyContDiffEquiv ℓ T U`. -/
theorem AreLocallyContDiffEquiv.areStrongLinearLocallyContDiffEquiv_of_dichotomy {ℓ : ℕ}
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    (hspec0 : (0 : ℝ) ∉ uniformDichotomySpectrum univ T Real.exp)
    {U : ℝ → ℝ → E → E} (heq : AreLocallyContDiffEquiv ℓ T U) :
    AreStrongLinearLocallyContDiffEquiv ℓ T U := by
  rw [mem_uniformDichotomySpectrum_iff, not_not, hasUniformContMuDichotomyOn_iff] at hspec0
  obtain ⟨ν, N, P, hdich⟩ := hspec0
  have hdich0 : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N :=
    hdich.congr_evol fun u _ v _ ↦ by simp [shiftedEvol_exp]
  have hN : 1 ≤ N := hdich0.2.2.1
  obtain ⟨p, p', r₀, r', H₁, H₂, hp, hp', hr₀, hr₀p, hr', hr'p', hc₁, hc₂,
    hz₁, hz₂, hb₁, hb₂, hd₁, hd₂, hinv₁, hinv₂, hconj₁, hconj₂, hlim₁, hlim₂⟩ := heq
  set r : ℝ := r₀ / (2 * N)
  have hr_pos : 0 < r := div_pos hr₀ (by positivity)
  have hr_le : r ≤ r₀ := div_le_self hr₀.le (by linarith)
  have hrp : r < p := hr_le.trans_lt hr₀p
  have hsub : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) r₀ := Metric.ball_subset_ball hr_le
  refine ⟨p, p', r, r', H₁, H₂, hp, hp', hr_pos, hrp, hr', hr'p',
    hc₁.mono (prod_mono_right hsub), hc₂, hz₁, hz₂,
    fun t x hx ↦ hb₁ t x (hsub hx), hb₂,
    fun t ↦ (hd₁ t).mono hsub, hd₂,
    fun t x hx hHx ↦ hinv₁ t x hx (hsub hHx),
    fun t x hx hHx ↦ hinv₂ t x (hsub hx) hHx,
    fun t s x hx hTx ↦ ?_, hconj₂,
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hlim₁ ε hε
      ⟨δ, hδ, fun t x hx hδx ↦ h t x (hsub hx) hδx⟩,
    hlim₂⟩
  have htube : ∀ τ ∈ uIcc s t, T τ s x ∈ Metric.ball (0 : E) r₀ := fun τ hτ ↦ by
    rw [mem_ball_zero_iff]
    have hlt := norm_evol_mem_uIcc_lt_of_dichotomy hT hdich0 hx hTx hτ
    have h2N : (2 * N) ≠ 0 := by positivity
    simpa [r, mul_div_cancel₀ _ h2N] using hlt
  exact hconj₁ t s x (hsub hx) htube

end DichotomyTubeBridge

/-! ### 2. Multi-index nonresonance predicate -/

section NonresonanceDef

/-- Multi-index Sacker–Sell nonresonance condition of order `k` for spectral interval endpoints
`a_end, b_end : Fin n → ℝ`: for every output block `i : Fin n` and every multi-index
`q : Fin n → ℕ` with `2 ≤ ∑ j, q j ≤ k`, `[a_i, b_i] ∩ [⟨a, q⟩, ⟨b, q⟩] = ∅`, i.e.,
`b_i < ∑ j, q_j a_j` or `∑ j, q_j b_j < a_i`. -/
def NonautSternbergNonresonant {n : ℕ} (k : ℕ) (a_end b_end : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (q : Fin n → ℕ), 2 ≤ (∑ j : Fin n, q j) → (∑ j : Fin n, q j) ≤ k →
    b_end i < (∑ j : Fin n, (q j : ℝ) * a_end j) ∨
      (∑ j : Fin n, (q j : ℝ) * b_end j) < a_end i

lemma nonautSternbergNonresonant_def {n : ℕ} (k : ℕ) (a_end b_end : Fin n → ℝ) :
    NonautSternbergNonresonant k a_end b_end =
      (∀ (i : Fin n) (q : Fin n → ℕ),
        2 ≤ (∑ j : Fin n, q j) → (∑ j : Fin n, q j) ≤ k →
          b_end i < (∑ j : Fin n, (q j : ℝ) * a_end j) ∨
            (∑ j : Fin n, (q j : ℝ) * b_end j) < a_end i) := rfl

@[simp, grind =] lemma nonautSternbergNonresonant_iff {n : ℕ} {k : ℕ}
    {a_end b_end : Fin n → ℝ} :
    NonautSternbergNonresonant k a_end b_end ↔
      ∀ (i : Fin n) (q : Fin n → ℕ),
        2 ≤ (∑ j : Fin n, q j) → (∑ j : Fin n, q j) ≤ k →
          b_end i < (∑ j : Fin n, (q j : ℝ) * a_end j) ∨
            (∑ j : Fin n, (q j : ℝ) * b_end j) < a_end i := Iff.rfl

/-- Bridge between multi-index nonresonance `NonautSternbergNonresonant k a_end b_end` and
tuple nonresonance for `α : Fin m → Fin n` whenever `2 ≤ m ≤ k`. -/
lemma nonautSternbergNonresonant_tuple_nonresonant {n k m : ℕ} {a_end b_end : Fin n → ℝ}
    (hres : NonautSternbergNonresonant k a_end b_end) (hm2 : 2 ≤ m) (hmk : m ≤ k)
    (i : Fin n) (α : Fin m → Fin n) :
    b_end i < (∑ r : Fin m, a_end (α r)) ∨ (∑ r : Fin m, b_end (α r)) < a_end i := by
  let q : Fin n → ℕ := fun j ↦ (Finset.univ.filter (fun r : Fin m ↦ α r = j)).card
  have hsum_q : (∑ j : Fin n, q j) = m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := α) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin n))) (fun r _ ↦ Finset.mem_univ (α r))
    simpa [q] using h1.symm
  have hsum_eq : ∀ c : Fin n → ℝ,
      (∑ j : Fin n, (q j : ℝ) * c j) = ∑ r : Fin m, c (α r) := fun c ↦ by
    have h1 := Finset.sum_fiberwise_eq_sum_filter (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin n))) α (fun r ↦ c (α r))
    simp only [Finset.mem_univ, Finset.filter_true] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ α r = j), c (α r)) =
        ∑ _ ∈ Finset.univ.filter (fun r : Fin m ↦ α r = j), c j :=
      Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    rw [h2, Finset.sum_const, nsmul_eq_mul]
  have hq_res := hres i q (hsum_q ▸ hm2) (hsum_q ▸ hmk)
  rwa [hsum_eq a_end, hsum_eq b_end] at hq_res

end NonresonanceDef

/-! ### 3. Full Step 1 + Step 2 polynomial normal-form reduction -/

section PolynomialNormalFormReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nonautonomous Polynomial Normal-Form Reduction** (Steps 1–2 of
`\label{thm:nonaut-sternberg}`): given an invertible whole-line evolution family `T` with
exponential bound `‖T t s‖ ≤ K * Real.exp (a * |t - s|)`, its Sacker–Sell spectral interval
decomposition `uniformDichotomySpectrum univ T Real.exp = ⋃ i : Fin n, Icc (a_end i) (b_end i)`,
the nonresonance condition `NonautSternbergNonresonant k a_end b_end`, a perturbation
`f ∈ MemExpCaratheodoryClass (k + 2)`, and a global mild Carathéodory flow `U` for `(T, f)`,
there exist a globally Lipschitz $k$-flat perturbation `f_hat ∈ MemExpCaratheodoryClass (k + 2)`
(`iteratedFDeriv ℝ j (f_hat t) 0 = 0` for all `j ≤ k` a.e.) and a global mild Carathéodory flow
`U_hat` for `(T, f_hat)` such that `AreLocallyContDiffEquivFlows ℓ U U_hat` holds for every
`ℓ : ℕ`. -/
theorem exists_polynomialNormalForm_reduction (k : ℕ) {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ}
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {n : ℕ} (hn : 1 ≤ n) {a_end b_end : Fin n → ℝ}
    (hab : ∀ i : Fin n, a_end i ≤ b_end i)
    (hsep : ∀ i j : Fin n, i < j → b_end i < a_end j)
    (hspec : uniformDichotomySpectrum univ T Real.exp = ⋃ i : Fin n, Icc (a_end i) (b_end i))
    (hres : NonautSternbergNonresonant k a_end b_end)
    {f : ℝ → E → E} (hf : MemExpCaratheodoryClass (k + 2) f)
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T f U) :
    ∃ (f_hat : ℝ → E → E) (L_hat : ℝ≥0) (U_hat : ℝ → ℝ → E → E),
      MemExpCaratheodoryClass (k + 2) f_hat ∧
      (∀ᵐ t ∂volume, ∀ j ≤ k, iteratedFDeriv ℝ j (f_hat t) 0 = 0) ∧
      (∀ᵐ t ∂volume, LipschitzWith L_hat (f_hat t)) ∧
      IsMildCaratheodoryFlow T f_hat U_hat ∧
      (∀ ℓ : ℕ, AreLocallyContDiffEquivFlows ℓ U U_hat) := by
  -- Step 1: Sacker–Sell spectral projections and radial cutoff localization.
  obtain ⟨Q, _, _, hQ_sum, hQ_comm, hQ_exp⟩ :=
    exists_sackerSell_spectralProjections hT hbound hn hab hsep hspec
  obtain ⟨hfcut_mem, hfcut_agree, _, ⟨L_cut, hfcut_lip⟩, _⟩ :=
    memExpCaratheodoryClass_radialCutoff (by omega : 1 ≤ k + 2) hf one_pos
  set f_cut : ℝ → E → E := fun t x ↦ normFormRadialBump 1 one_pos x • f t x
  have hfcut_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ f_cut t x) volume :=
    hfcut_mem.isCaratheodoryContDiff.aestronglyMeasurable
  have hfcut_0_int : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ f_cut t 0) volume a b := fun a b ↦ by
    rw [show (fun t : ℝ ↦ f_cut t 0) = fun _ ↦ (0 : E) from funext hfcut_mem.apply_zero]
    exact intervalIntegrable_const
  obtain ⟨U_cut, hUcut⟩ := exists_isMildCaratheodoryFlow_of_lipschitz hT hfcut_meas hfcut_lip
    hfcut_0_int
  have heq_cut : ∀ ℓ : ℕ, AreLocallyContDiffEquivFlows ℓ U U_cut := fun ℓ ↦
    (areLocallyContDiffEquivFlows_of_eq_on_ball ℓ hT hfcut_lip hUcut hU
      (by norm_num : (0 : ℝ) < 1 / 2)
      fun t x hx ↦ hfcut_agree t x (Metric.ball_subset_closedBall hx)).symm
  have hbase_jet : ∀ᵐ t ∂volume, ∀ j ≤ 1, iteratedFDeriv ℝ j (f_cut t) 0 = 0 := by
    filter_upwards with t j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · ext v; simp [hfcut_mem.apply_zero t]
    · ext v; simp [iteratedFDeriv_one_apply, hfcut_mem.fderiv_zero t]
  -- Step 2: Inductive elimination of Taylor jets of degrees `2, ..., k`.
  have hind : ∀ m : ℕ, m ≤ k →
      ∃ (g : ℝ → E → E) (L_g : ℝ≥0) (U_g : ℝ → ℝ → E → E),
        MemExpCaratheodoryClass (k + 2) g ∧
        (∀ᵐ t ∂volume, ∀ j ≤ m, iteratedFDeriv ℝ j (g t) 0 = 0) ∧
        (∀ᵐ t ∂volume, LipschitzWith L_g (g t)) ∧
        IsMildCaratheodoryFlow T g U_g ∧
        (∀ ℓ : ℕ, AreLocallyContDiffEquivFlows ℓ U U_g) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨f_cut, L_cut, U_cut, hfcut_mem,
          by filter_upwards [hbase_jet] with t ht j hj; exact ht j (by omega),
          hfcut_lip, hUcut, heq_cut⟩
    | succ m ih =>
        intro hmk
        rcases eq_or_ne m 0 with rfl | hm0
        · exact ⟨f_cut, L_cut, U_cut, hfcut_mem, hbase_jet, hfcut_lip, hUcut, heq_cut⟩
        · obtain ⟨g, L_g, U_g, hg, hg_jet, hg_lip, hUg, heq_g⟩ := ih (by omega)
          have hm1_2 : 2 ≤ m + 1 := by omega
          have hjet_lt : ∀ᵐ t ∂volume, ∀ j < m + 1, iteratedFDeriv ℝ j (g t) 0 = 0 := by
            filter_upwards [hg_jet] with t ht j hj
            exact ht j (Nat.lt_succ_iff.mp hj)
          obtain ⟨g_new, L_new, U_new, hgnew, hgnew_jet, hgnew_lip, hUnew, heq_step⟩ :=
            exists_normalForm_step hm1_2 (by omega : m + 1 + 1 ≤ k + 2) hT hQ_sum hQ_comm hQ_exp
              (nonautSternbergNonresonant_tuple_nonresonant hres hm1_2 hmk)
              hg hg_lip hjet_lt hUg
          exact ⟨g_new, L_new, U_new, hgnew, hgnew_jet, hgnew_lip, hUnew,
            fun ℓ ↦ (heq_g ℓ).trans (heq_step ℓ)⟩
  exact hind k le_rfl

end PolynomialNormalFormReduction

/-! ### 4. Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive witness: `NonautSternbergNonresonant` holds vacuously for `k = 0` or `k = 1`
(since no multi-index satisfies `2 ≤ ∑ j, q j ≤ k`). -/
theorem nonautSternbergNonresonant_of_le_one {n k : ℕ} (hk : k ≤ 1)
    (a_end b_end : Fin n → ℝ) : NonautSternbergNonresonant k a_end b_end := by
  intro _ q h2 hle; omega

/-- Positive witness: a single strictly negative spectral interval `[-3, -2]` satisfies
`NonautSternbergNonresonant 2` (since `2 * (-2) = -4 < -3`), exhibiting a genuine nonresonant
configuration at order `k = 2`. -/
theorem nonautSternbergNonresonant_single_interval :
    NonautSternbergNonresonant (n := 1) 2 (fun _ ↦ (-3 : ℝ)) (fun _ ↦ (-2 : ℝ)) := by
  intro i q h2 hle
  right
  have hq : q 0 = 2 := by
    have hsum : (∑ j : Fin 1, q j) = q 0 := by simp
    omega
  simp [hq]
  norm_num

/-- Negative witness: `NonautSternbergNonresonant 2` fails when `0 ∈ [a_0, b_0]`, e.g. on
`[a_0, b_0] = [-1, 1]` with `q = (2)` (`[a_0, b_0] ∩ [2 a_0, 2 b_0] = [-1, 1] ≠ ∅`). -/
theorem not_nonautSternbergNonresonant_zero_mem :
    ¬ NonautSternbergNonresonant (n := 1) 2 (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  intro h
  have h0 := h 0 (fun _ ↦ 2) (by simp) (by simp)
  simp at h0
  norm_num at h0

/-- Positive `[Nontrivial]` witness: for `T(t, s) = e^{-(t - s)} I`, `T` is an invertible
whole-line evolution family with `0 ∉ Σ(T)`, so `AreStrongLinearLocallyContDiffEquiv ℓ T T`
holds for every `ℓ : ℕ`. -/
theorem exists_areStrongLinearLocallyContDiffEquiv_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (ℓ : ℕ) :
    let T : ℝ → ℝ → E →L[ℝ] E := fun t s ↦ Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ E
    IsInvertibleWholeLineEvol T ∧
      (0 : ℝ) ∉ uniformDichotomySpectrum univ T Real.exp ∧
      AreStrongLinearLocallyContDiffEquiv ℓ T (fun t s x ↦ T t s x) := by
  dsimp only
  let T : ℝ → ℝ → E →L[ℝ] E := fun t s ↦ Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ E
  have hT : IsInvertibleWholeLineEvol T := by
    refine ⟨fun t ↦ by simp [T], fun t s r ↦ ?_, fun s v ↦ ?_⟩
    · ext x
      simp only [T, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add]
      congr 2; ring
    · exact (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).smul
        continuous_const
  have hdich : HasContMuDichotomyOnWith univ T
      (fun _ ↦ ContinuousLinearMap.id ℝ E) Real.exp 1 0 1 := by
    refine ⟨one_pos, le_rfl, le_rfl, fun _ _ ↦ ContinuousLinearMap.comp_id _,
      fun _ _ _ _ _ ↦ by simp, fun t _ s _ _ ↦ ?_, fun t _ s _ _ ↦ ?_, fun t _ s _ _ ↦ ?_⟩
    · refine ⟨ContinuousLinearEquiv.refl ℝ _, fun ⟨a, ha⟩ ↦ ?_⟩
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply] at ha
      subst ha
      exact (T t s).map_zero.symm
    · simp only [T, ContinuousLinearMap.comp_id, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ContinuousLinearMap.norm_id, mul_one, Real.rpow_zero]
      rw [one_mul, Real.rpow_neg_one, inv_div, ← Real.exp_sub]
      exact le_of_eq (congrArg Real.exp (by ring))
    · simp only [sub_self, ContinuousLinearMap.comp_zero, norm_zero, Real.rpow_zero, mul_one,
        one_mul]
      positivity
  have hspec0 : (0 : ℝ) ∉ uniformDichotomySpectrum univ T Real.exp := by
    rw [mem_uniformDichotomySpectrum_iff, not_not, hasUniformContMuDichotomyOn_iff]
    refine ⟨1, 1, fun _ ↦ ContinuousLinearMap.id ℝ E, hdich.congr_evol fun u _ v _ ↦ ?_⟩
    simp [shiftedEvol_exp]
  exact ⟨hT, hspec0,
    (AreLocallyContDiffEquiv.refl ℓ T).areStrongLinearLocallyContDiffEquiv_of_dichotomy hT hspec0⟩

end Witnesses

end Dynamics

