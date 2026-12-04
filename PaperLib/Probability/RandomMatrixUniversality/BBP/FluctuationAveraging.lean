module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.ResolventDifference
public import PaperLib.Probability.RandomMatrixUniversality.BBP.HighMomentDeviation

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Quantitative Knowles--Yin Fluctuation Averaging for Sample Covariance Resolvents

Under standard Lean axioms, quantitative `L^{2q}` fluctuation averaging theorem on product-row
probability measures
`Measure.pi μ` over `Fin p → Fin n → ℂ` (viewed as `Matrix (Fin p) (Fin n) ℂ` via `Matrix.of`):

For `F i X = bbpRFlct μ i (fun Y ↦ (linearizedResolvent (Matrix.of Y) w (inl i) (inl i))⁻¹) X`,
expanding `∫ ‖p⁻¹ ∑ i, F i X‖ ^ (2 * q)` over tuples `τ : Fin (2 * q) → Fin p`, applying exact
Möbius reconstruction `sum_subsetAltDiff_sdiff_eq` on the lonely-index set `L(τ)`, annihilating
every choice that misses any lonely index via Fubini (`integral_rowAvg_eq` +
`rowAvg_rowFluct_eq_zero`), and combining `integral_norm_rowFluct_pow_le`,
`norm_subsetAltDiff_inv_linearizedResolvent_le`, and Cauchy--Schwarz on the bad-event complement
`Ξᶜ` proves the optimal averaged gain
`max (p⁻¹/² * Φ_d, p⁻¹/² * Φ₀, Φ_d * Φ₀, Φ₀²)` with explicit constants and tail.

## Main declarations

* `ProbabilityTheory.integral_norm_avg_rowFluct_inv_diag_pow_le`.
-/

public section
noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

section FluctuationAveraging

private lemma prod_nonneg_le_sum_pow {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ)
    (hx : ∀ r, 0 ≤ x r) :
    ∏ r : Fin m, x r ≤ ∑ r : Fin m, x r ^ m := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_max_image Finset.univ x hne
  calc ∏ r : Fin m, x r
      ≤ ∏ _r : Fin m, x r₀ :=
        Finset.prod_le_prod₀ (fun r _ ↦ hx r) (fun r _ ↦ hr₀ r (Finset.mem_univ r))
    _ = x r₀ ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ r : Fin m, x r ^ m :=
        Finset.single_le_sum (f := fun r ↦ x r ^ m) (fun r _ ↦ pow_nonneg (hx r) m)
          (Finset.mem_univ r₀)

private lemma setIntegral_le_sqrt_measureReal_mul_sqrt_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s)
    {g : Ω → ℝ} (hg_nn : ∀ ω, 0 ≤ g ω) (hg1 : Integrable g P)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    ∫ ω in s, g ω ∂P ≤ Real.sqrt (P.real s) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  rw [← integral_indicator hs]
  let ind : Ω → ℝ := s.indicator (1 : Ω → ℝ)
  have heq : s.indicator g = fun ω ↦ ind ω * g ω := by
    ext ω; dsimp only [ind]; by_cases hω : ω ∈ s <;> simp [hω]
  rw [heq]
  have hind_sq_eq : (fun ω ↦ ind ω ^ 2) = ind := by
    ext ω; dsimp only [ind]; by_cases hω : ω ∈ s <;> simp [hω]
  have hind_sq : Integrable (fun ω ↦ ind ω ^ 2) P := by
    rw [hind_sq_eq]; exact (integrable_const (1 : ℝ)).indicator hs
  have hmul : Integrable (fun ω ↦ ind ω * g ω) P := by
    rw [← heq]; exact hg1.indicator hs
  set Acs := ∫ ω, ind ω ^ 2 ∂P
  set Bcs := ∫ ω, g ω ^ 2 ∂P
  set Ccs := ∫ ω, ind ω * g ω ∂P
  have hA_eq : Acs = P.real s := by
    dsimp only [Acs]; rw [hind_sq_eq]; exact integral_indicator_one hs
  have hA_nn : 0 ≤ Acs := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ Bcs := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ Ccs := integral_nonneg fun ω ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (hg_nn ω)
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * Acs - 2 * t * Ccs + Bcs := by
    have hnn : 0 ≤ ∫ ω, (t * ind ω - g ω) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp (ω : Ω) : (t * ind ω - g ω) ^ 2 =
        (t ^ 2 * ind ω ^ 2 - 2 * t * (ind ω * g ω)) + g ω ^ 2 := by ring
    simp_rw [hexp] at hnn
    have hsub_int : Integrable (fun ω ↦ t ^ 2 * ind ω ^ 2 - 2 * t * (ind ω * g ω)) P :=
      (hind_sq.const_mul (t ^ 2)).sub (hmul.const_mul (2 * t))
    have h1 := integral_add hsub_int hg2
    have h2 := integral_sub (hind_sq.const_mul (t ^ 2)) (hmul.const_mul (2 * t))
    rw [h1, h2, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hdisc : Ccs ^ 2 ≤ Acs * Bcs := by
    by_cases hA0 : Acs = 0
    · have hle0 (t : ℝ) : 2 * t * Ccs ≤ Bcs := by
        have := hquad t; rw [hA0, mul_zero, zero_sub] at this; linarith
      have hC0 : Ccs = 0 := by
        by_contra hne
        have hpos : 0 < Ccs := lt_of_le_of_ne hC_nn (Ne.symm hne)
        have := hle0 ((Bcs + 1) / (2 * Ccs))
        have hsimp : 2 * ((Bcs + 1) / (2 * Ccs)) * Ccs = Bcs + 1 := by field_simp [hpos.ne']
        linarith
      rw [hC0, hA0]; norm_num
    · have hApos : 0 < Acs := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have := hquad (Ccs / Acs)
      have hsimp : (Ccs / Acs) ^ 2 * Acs - 2 * (Ccs / Acs) * Ccs + Bcs =
          (Acs * Bcs - Ccs ^ 2) / Acs := by field_simp [hApos.ne']; ring
      rw [hsimp, div_nonneg_iff] at this
      rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  rw [← hA_eq]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]; exact hdisc

private lemma weighted_prod_pow_le {q s u : ℕ} {p Φd Φo : ℝ}
    (hΦd : 0 ≤ Φd) (hΦo : 0 ≤ Φo) (hs : s ≤ 2 * q) (hu : u ≤ 2 * q) :
    (Real.sqrt p)⁻¹ ^ (2 * q - u) * Φd ^ (2 * q - s) * Φo ^ (s + u) ≤
      (max (max ((Real.sqrt p)⁻¹ * Φd) ((Real.sqrt p)⁻¹ * Φo))
        (max (Φd * Φo) (Φo ^ 2))) ^ (2 * q) := by
  set B := max (max ((Real.sqrt p)⁻¹ * Φd) ((Real.sqrt p)⁻¹ * Φo)) (max (Φd * Φo) (Φo ^ 2))
  have h1 : (Real.sqrt p)⁻¹ * Φd ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : (Real.sqrt p)⁻¹ * Φo ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : Φd * Φo ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : Φo ^ 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hsp : 0 ≤ (Real.sqrt p)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  by_cases hcase : u ≤ 2 * q - s
  · have heq : (Real.sqrt p)⁻¹ ^ (2 * q - u) * Φd ^ (2 * q - s) * Φo ^ (s + u) =
        (Φd * Φo) ^ u * ((Real.sqrt p)⁻¹ * Φd) ^ (2 * q - s - u) *
          ((Real.sqrt p)⁻¹ * Φo) ^ s := by
      rw [mul_pow, mul_pow, mul_pow]
      have hsp_eq : (Real.sqrt p)⁻¹ ^ (2 * q - s - u) * (Real.sqrt p)⁻¹ ^ s =
          (Real.sqrt p)⁻¹ ^ (2 * q - u) := by rw [← pow_add]; congr 1; omega
      have hΦd_eq : Φd ^ u * Φd ^ (2 * q - s - u) = Φd ^ (2 * q - s) := by
        rw [← pow_add]; congr 1; omega
      have hΦo_eq : Φo ^ u * Φo ^ s = Φo ^ (s + u) := by rw [← pow_add]; congr 1; omega
      rw [← hsp_eq, ← hΦd_eq, ← hΦo_eq]; ring
    rw [heq]
    calc (Φd * Φo) ^ u * ((Real.sqrt p)⁻¹ * Φd) ^ (2 * q - s - u) * ((Real.sqrt p)⁻¹ * Φo) ^ s
        ≤ B ^ u * B ^ (2 * q - s - u) * B ^ s :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (mul_nonneg hΦd hΦo) h3 u)
            (pow_le_pow_left₀ (mul_nonneg hsp hΦd) h1 _) (by positivity) (by positivity))
            (pow_le_pow_left₀ (mul_nonneg hsp hΦo) h2 s) (by positivity) (by positivity)
      _ = B ^ (u + (2 * q - s - u) + s) := by rw [← pow_add, ← pow_add]
      _ = B ^ (2 * q) := by congr 1; omega
  · have hgt : 2 * q - s < u := Nat.lt_of_not_ge hcase
    have heq : (Real.sqrt p)⁻¹ ^ (2 * q - u) * Φd ^ (2 * q - s) * Φo ^ (s + u) =
        (Φd * Φo) ^ (2 * q - s) * (Φo ^ 2) ^ (u - (2 * q - s)) *
          ((Real.sqrt p)⁻¹ * Φo) ^ (2 * q - u) := by
      rw [mul_pow, mul_pow, ← pow_mul]
      have hΦo_eq : Φo ^ (2 * q - s) * Φo ^ (2 * (u - (2 * q - s))) * Φo ^ (2 * q - u) =
          Φo ^ (s + u) := by rw [← pow_add, ← pow_add]; congr 1; omega
      rw [← hΦo_eq]; ring
    rw [heq]
    calc (Φd * Φo) ^ (2 * q - s) * (Φo ^ 2) ^ (u - (2 * q - s)) *
            ((Real.sqrt p)⁻¹ * Φo) ^ (2 * q - u)
        ≤ B ^ (2 * q - s) * B ^ (u - (2 * q - s)) * B ^ (2 * q - u) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (mul_nonneg hΦd hΦo) h3 _)
            (pow_le_pow_left₀ (sq_nonneg Φo) h4 _) (by positivity) (by positivity))
            (pow_le_pow_left₀ (mul_nonneg hsp hΦo) h2 _) (by positivity) (by positivity)
      _ = B ^ ((2 * q - s) + (u - (2 * q - s)) + (2 * q - u)) := by rw [← pow_add, ← pow_add]
      _ = B ^ (2 * q) := by congr 1; omega

private lemma card_tuples_with_lonely_le {p q u : ℕ} (hq : 1 ≤ q) :
    ((Finset.univ : Finset (Fin (2 * q) → Fin p)).filter (fun τ ↦
      ((Finset.univ.image τ).filter
        (fun k ↦ (Finset.univ.filter (fun r ↦ τ r = k)).card = 1)).card = u)).card ≤
      (2 * q) ^ (2 * q) * p ^ (q + u / 2) := by
  let S := (Finset.univ : Finset (Fin (2 * q) → Fin p)).filter (fun τ ↦
    ((Finset.univ.image τ).filter
      (fun k ↦ (Finset.univ.filter (fun r ↦ τ r = k)).card = 1)).card = u)
  let m0 := q + u / 2
  have him_le (τ : Fin (2 * q) → Fin p) (hτ : τ ∈ S) : (Finset.univ.image τ).card ≤ m0 := by
    let im := Finset.univ.image τ
    let L := im.filter (fun k ↦ (Finset.univ.filter (fun r ↦ τ r = k)).card = 1)
    have hLu : L.card = u := (Finset.mem_filter.mp hτ).2
    have hsum : ∑ k ∈ im, (Finset.univ.filter (fun r ↦ τ r = k)).card = 2 * q := by
      have h := Finset.card_eq_sum_card_fiberwise (f := τ) (s := Finset.univ) (t := im)
        fun r _ ↦ Finset.mem_image_of_mem τ (Finset.mem_univ r)
      rw [Finset.card_univ, Fintype.card_fin] at h; exact h.symm
    have hsplit : ∑ k ∈ im, (Finset.univ.filter (fun r ↦ τ r = k)).card =
        ∑ k ∈ L, (Finset.univ.filter (fun r ↦ τ r = k)).card +
        ∑ k ∈ im \ L, (Finset.univ.filter (fun r ↦ τ r = k)).card := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hLsum : ∑ k ∈ L, (Finset.univ.filter (fun r ↦ τ r = k)).card = u := by
      calc ∑ k ∈ L, (Finset.univ.filter (fun r ↦ τ r = k)).card
          = ∑ _k ∈ L, 1 := Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2
        _ = L.card := by simp
        _ = u := hLu
    have hge2 : 2 * (im \ L).card ≤ ∑ k ∈ im \ L, (Finset.univ.filter (fun r ↦ τ r = k)).card := by
      calc 2 * (im \ L).card = ∑ _k ∈ im \ L, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ im \ L, (Finset.univ.filter (fun r ↦ τ r = k)).card := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            obtain ⟨hkim, hknotL⟩ := Finset.mem_sdiff.mp hk
            obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.mp hkim
            have hpos : 0 < (Finset.univ.filter (fun r ↦ τ r = k)).card :=
              Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
            have hne1 : (Finset.univ.filter (fun r ↦ τ r = k)).card ≠ 1 := fun h1 ↦
              hknotL (Finset.mem_filter.mpr ⟨hkim, h1⟩)
            omega
    have hcard_sdiff : (im \ L).card + L.card = im.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    change im.card ≤ m0
    dsimp only [m0]
    omega
  have hle_2q (τ : Fin (2 * q) → Fin p) : (Finset.univ.image τ).card ≤ 2 * q :=
    Finset.card_image_le.trans_eq (by simp)
  let enc (τ : Fin (2 * q) → Fin p) : (Fin (2 * q) → Fin (2 * q)) × (Fin m0 → Fin p) :=
    if h : (Finset.univ.image τ).card ≤ m0 then
      (fun r ↦ Fin.castLE (hle_2q τ) ((Finset.univ.image τ).equivFin
          ⟨τ r, Finset.mem_image_of_mem τ (Finset.mem_univ r)⟩),
       fun c ↦ if hc : c.1 < (Finset.univ.image τ).card then
          ((Finset.univ.image τ).equivFin.symm ⟨c.1, hc⟩).1
        else τ ⟨0, by omega⟩)
    else (fun _ ↦ ⟨0, by omega⟩, fun _ ↦ τ ⟨0, by omega⟩)
  have hinj : Set.InjOn enc S := by
    intro τ₁ h₁ τ₂ h₂ hEq
    have hc1 : (Finset.univ.image τ₁).card ≤ m0 := him_le τ₁ h₁
    have hc2 : (Finset.univ.image τ₂).card ≤ m0 := him_le τ₂ h₂
    have hfst := congrArg Prod.fst hEq
    have hsnd := congrArg Prod.snd hEq
    have henc1 : enc τ₁ =
        (fun r ↦ Fin.castLE (hle_2q τ₁) ((Finset.univ.image τ₁).equivFin
            ⟨τ₁ r, Finset.mem_image_of_mem τ₁ (Finset.mem_univ r)⟩),
         fun c ↦ if hc : c.1 < (Finset.univ.image τ₁).card then
            ((Finset.univ.image τ₁).equivFin.symm ⟨c.1, hc⟩).1
          else τ₁ ⟨0, by omega⟩) := by
      dsimp only [enc]; rw [dite_eq_left hc1]
    have henc2 : enc τ₂ =
        (fun r ↦ Fin.castLE (hle_2q τ₂) ((Finset.univ.image τ₂).equivFin
            ⟨τ₂ r, Finset.mem_image_of_mem τ₂ (Finset.mem_univ r)⟩),
         fun c ↦ if hc : c.1 < (Finset.univ.image τ₂).card then
            ((Finset.univ.image τ₂).equivFin.symm ⟨c.1, hc⟩).1
          else τ₂ ⟨0, by omega⟩) := by
      dsimp only [enc]; rw [dite_eq_left hc2]
    rw [henc1, henc2] at hfst hsnd
    ext r
    have h1_idx : ((Finset.univ.image τ₁).equivFin
          ⟨τ₁ r, Finset.mem_image_of_mem τ₁ (Finset.mem_univ r)⟩).1 =
        ((Finset.univ.image τ₂).equivFin
          ⟨τ₂ r, Finset.mem_image_of_mem τ₂ (Finset.mem_univ r)⟩).1 := by
      simpa [Fin.val_castLE] using congrArg (fun f : Fin (2 * q) → Fin (2 * q) ↦ (f r).1) hfst
    set k₁ := (Finset.univ.image τ₁).equivFin
      ⟨τ₁ r, Finset.mem_image_of_mem τ₁ (Finset.mem_univ r)⟩
    set k₂ := (Finset.univ.image τ₂).equivFin
      ⟨τ₂ r, Finset.mem_image_of_mem τ₂ (Finset.mem_univ r)⟩
    have hk1_lt : k₁.1 < m0 := lt_of_lt_of_le k₁.2 hc1
    have h2_val := congrArg (fun f : Fin m0 → Fin p ↦ f ⟨k₁.1, hk1_lt⟩) hsnd
    have hd1 : k₁.1 < (Finset.univ.image τ₁).card := k₁.2
    have hd2 : k₁.1 < (Finset.univ.image τ₂).card := h1_idx ▸ k₂.2
    dsimp only at h2_val
    rw [dite_eq_left hd1, dite_eq_left hd2] at h2_val
    have hl : ((Finset.univ.image τ₁).equivFin.symm ⟨k₁.1, hd1⟩).1 = τ₁ r := by
      simp [k₁]
    have hr : ((Finset.univ.image τ₂).equivFin.symm ⟨k₁.1, hd2⟩).1 = τ₂ r := by
      have hk2' : (⟨k₁.1, hd2⟩ : Fin (Finset.univ.image τ₂).card) = k₂ := Fin.ext h1_idx
      rw [hk2']; simp [k₂]
    rw [← hl, ← hr, h2_val]
  calc S.card = (S.image enc).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ((Fin (2 * q) → Fin (2 * q)) × (Fin m0 → Fin p)) := Finset.card_le_univ _
    _ = (2 * q) ^ (2 * q) * p ^ m0 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin]

private lemma zeroRows_update_eq_of_mem {p n : ℕ} (X : Fin p → Fin n → ℂ)
    {T : Finset (Fin p)} {k : Fin p} (hk : k ∈ T) (r : Fin n → ℂ) :
    zeroRows (Matrix.of (Function.update X k r)) T = zeroRows (Matrix.of X) T := by
  ext i μ
  simp only [zeroRows_def, Matrix.of_apply]
  split_ifs with hi
  · rfl
  · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
    exact congrFun (Function.update_of_ne hik r X) μ

/-- Quantitative Knowles--Yin / Erdős--Yau--Yin **Fluctuation Averaging Theorem** on a product-row
probability measure `Measure.pi μ` over `Fin p → Fin n → ℂ`:

If `Ξ` is a high-probability event on which for every `T : Finset (Fin p)` with `T.card ≤ 2 * q`:
* `c₁ ≤ ‖G^{(T)}_{kk}‖` for all `k ∉ T`,
* `‖G^{(T)}_{ab}‖ ≤ Φ₀` for all `a ≠ b` with `a, b ∉ T` (`0 < Φ₀ ≤ 1`),
* `‖Q_k[(G^{(T)}_{kk})⁻¹]‖ ≤ Φ_d` for all `k ∉ T` (`0 < Φ_d`),

and every `(G^{(T)}_{kk})⁻¹` has `4q`-th moment bounded by `B_mom ^ (4 * q)`, then the `2q`-th
moment of the row-averaged fluctuation `p⁻¹ ∑ i, Q_i[(G_{ii})⁻¹]` is bounded by an explicit
polynomial constant times `(max (p⁻¹/² Φ_d, p⁻¹/² Φ₀, Φ_d Φ₀, Φ₀²)) ^ (2 * q)` plus the
`√(P(Ξᶜ))` bad-event tail. -/
theorem integral_norm_avg_rowFluct_inv_diag_pow_le {p n q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (μ : Fin p → Measure (Fin n → ℂ)) [∀ k, IsProbabilityMeasure (μ k)]
    {w : ℂ} (hw : w.im ≠ 0) {c₁ Φd Φo Bmom : ℝ}
    (hc₁ : 0 < c₁) (hΦd : 0 < Φd) (hΦo : 0 < Φo) (hΦo_le : Φo ≤ 1) (hBmom : 0 ≤ Bmom)
    (Ξ : Set (Fin p → Fin n → ℂ)) (hΞ_meas : MeasurableSet Ξ)
    (hdiag : ∀ X ∈ Ξ, ∀ T : Finset (Fin p), T.card ≤ 2 * q → ∀ k ∉ T,
      c₁ ≤ ‖linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl k) (Sum.inl k)‖)
    (hoff : ∀ X ∈ Ξ, ∀ T : Finset (Fin p), T.card ≤ 2 * q → ∀ a b : Fin p, a ≠ b → a ∉ T → b ∉ T →
      ‖linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl a) (Sum.inl b)‖ ≤ Φo)
    (hfluct : ∀ X ∈ Ξ, ∀ T : Finset (Fin p), T.card ≤ 2 * q → ∀ k ∉ T,
      ‖bbpRFlct μ k (fun Y ↦
        (linearizedResolvent (zeroRows (Matrix.of Y) T) w (Sum.inl k) (Sum.inl k))⁻¹) X‖ ≤ Φd)
    (hmem : ∀ T : Finset (Fin p), T.card ≤ 2 * q → ∀ k : Fin p,
      MemLp (fun X : Fin p → Fin n → ℂ ↦
        (linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl k) (Sum.inl k))⁻¹)
        ((4 * q : ℕ) : ℝ≥0∞) (Measure.pi μ) ∧
      ∫ X : Fin p → Fin n → ℂ,
        ‖(linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl k) (Sum.inl k))⁻¹‖ ^ (4 * q)
        ∂(Measure.pi μ) ≤ Bmom ^ (4 * q)) :
    ∫ X : Fin p → Fin n → ℂ,
        ‖((p : ℝ) : ℂ)⁻¹ * ∑ i : Fin p,
          bbpRFlct μ i (fun Y ↦
            (linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl i))⁻¹) X‖ ^ (2 * q)
        ∂(Measure.pi μ) ≤
      (2 * q + 1 : ℝ) ^ 2 * (2 * q : ℝ) ^ (2 * q) * (4 : ℝ) ^ (4 * q ^ 2) * (2 * q : ℝ) *
        (2 : ℝ) ^ (2 * q + 1) * ((4 * max 1 c₁⁻¹) ^ (8 * q ^ 2 + 4 * q + 1)) ^ (2 * q) *
        ((max (max ((Real.sqrt p)⁻¹ * Φd) ((Real.sqrt p)⁻¹ * Φo))
            (max (Φd * Φo) (Φo ^ 2))) ^ (2 * q) +
          (4 * (2 : ℝ) ^ (2 * q) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
            Real.sqrt ((Measure.pi μ).real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
  set P := Measure.pi μ
  set R : ℝ := 4 * max 1 c₁⁻¹
  have hR_ge1 : (1 : ℝ) ≤ R := by dsimp only [R]; linarith [le_max_left (1 : ℝ) c₁⁻¹]
  set C_R : ℝ := R ^ (8 * q ^ 2 + 4 * q + 1)
  have hCR_ge1 : (1 : ℝ) ≤ C_R := one_le_pow₀ hR_ge1
  set M_base : ℝ :=
    max (max ((Real.sqrt p)⁻¹ * Φd) ((Real.sqrt p)⁻¹ * Φo)) (max (Φd * Φo) (Φo ^ 2))
  let F (i : Fin p) (X : Fin p → Fin n → ℂ) : ℂ :=
    bbpRFlct μ i (fun Y ↦ (linearizedResolvent (Matrix.of Y) w (Sum.inl i) (Sum.inl i))⁻¹) X
  let FT (i : Fin p) (T : Finset (Fin p)) (X : Fin p → Fin n → ℂ) : ℂ :=
    (linearizedResolvent (zeroRows (Matrix.of X) T) w (Sum.inl i) (Sum.inl i))⁻¹
  let dFT (i : Fin p) (A S : Finset (Fin p)) (X : Fin p → Fin n → ℂ) : ℂ :=
    subsetAltDiff (fun T ↦ FT i T X) A S
  -- Step 1: `MemLp` and moment control of `dFT i A S`
  have hmem_dFT_4q (i : Fin p) (A S : Finset (Fin p)) (hAS : (A ∪ S).card ≤ 2 * q) :
      MemLp (dFT i A S) ((4 * q : ℕ) : ℝ≥0∞) P ∧
        ∫ X, ‖dFT i A S X‖ ^ (4 * q) ∂P ≤ ((2 : ℝ) ^ A.card * Bmom) ^ (4 * q) := by
    have hsub_card (B : Finset (Fin p)) (hB : B ∈ A.powerset) : (S ∪ B).card ≤ 2 * q := by
      have hsub : S ∪ B ⊆ A ∪ S := by
        intro x hx; rw [Finset.mem_union] at hx ⊢
        rcases hx with hxS | hxB
        · exact Or.inr hxS
        · exact Or.inl (Finset.mem_powerset.mp hB hxB)
      exact (Finset.card_le_card hsub).trans hAS
    have hdFT_eq : dFT i A S = fun X ↦ ∑ B ∈ A.powerset, (-1 : ℂ) ^ B.card * FT i (S ∪ B) X :=
      funext fun X ↦ subsetAltDiff_def (fun T ↦ FT i T X) A S
    have hmem_sum : MemLp (dFT i A S) ((4 * q : ℕ) : ℝ≥0∞) P := by
      rw [hdFT_eq]
      exact memLp_finsetSum A.powerset fun B hB ↦
        (hmem (S ∪ B) (hsub_card B hB) i).1.const_mul ((-1 : ℂ) ^ B.card)
    refine ⟨hmem_sum, ?_⟩
    have hpt (X : Fin p → Fin n → ℂ) :
        ‖dFT i A S X‖ ^ (4 * q) ≤
          ((2 : ℝ) ^ A.card) ^ (4 * q - 1) * ∑ B ∈ A.powerset, ‖FT i (S ∪ B) X‖ ^ (4 * q) := by
      have h1 : ‖dFT i A S X‖ ≤ ∑ B ∈ A.powerset, ‖FT i (S ∪ B) X‖ :=
        norm_subsetAltDiff_le_sum (fun T ↦ FT i T X) A S
      have hcardA : (A.powerset.card : ℝ) = (2 : ℝ) ^ A.card := by
        rw [Finset.card_powerset]; push_cast; rfl
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ A.card := by positivity
      have hconv := (convexOn_pow (4 * q)).map_sum_le (t := A.powerset)
        (w := fun _ ↦ ((2 : ℝ) ^ A.card)⁻¹) (p := fun B ↦ (2 : ℝ) ^ A.card * ‖FT i (S ∪ B) X‖)
        (fun _ _ ↦ inv_nonneg.mpr h2pos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, hcardA, mul_inv_cancel₀ h2pos.ne'])
        (fun _ _ ↦ Set.mem_Ici.mpr (mul_nonneg h2pos.le (norm_nonneg _)))
      simp only [smul_eq_mul, ← Finset.mul_sum, mul_pow] at hconv
      have hcancel : ((2 : ℝ) ^ A.card)⁻¹ ^ (4 * q) * ((2 : ℝ) ^ A.card) ^ (4 * q) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ h2pos.ne', one_pow]
      rw [← mul_assoc, hcancel, one_mul] at hconv
      have hpow_split : ((2 : ℝ) ^ A.card)⁻¹ * ((2 : ℝ) ^ A.card) ^ (4 * q) =
          ((2 : ℝ) ^ A.card) ^ (4 * q - 1) := by
        have h4q1 : 4 * q = 1 + (4 * q - 1) := by omega
        conv_lhs => rw [h4q1, pow_add, pow_one, ← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 (4 * q)).trans (hconv.trans_eq ?_)
      rw [← mul_assoc, hpow_split]
    have hsum_int : Integrable (fun X ↦ ((2 : ℝ) ^ A.card) ^ (4 * q - 1) *
        ∑ B ∈ A.powerset, ‖FT i (S ∪ B) X‖ ^ (4 * q)) P :=
      (integrable_finsetSum _ fun B hB ↦
        (hmem (S ∪ B) (hsub_card B hB) i).1.integrable_norm_pow').const_mul _
    calc ∫ X, ‖dFT i A S X‖ ^ (4 * q) ∂P
        ≤ ∫ X, ((2 : ℝ) ^ A.card) ^ (4 * q - 1) *
            ∑ B ∈ A.powerset, ‖FT i (S ∪ B) X‖ ^ (4 * q) ∂P :=
          integral_mono hmem_sum.integrable_norm_pow' hsum_int hpt
      _ = ((2 : ℝ) ^ A.card) ^ (4 * q - 1) *
            ∑ B ∈ A.powerset, ∫ X, ‖FT i (S ∪ B) X‖ ^ (4 * q) ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun B hB ↦
            (hmem (S ∪ B) (hsub_card B hB) i).1.integrable_norm_pow']
      _ ≤ ((2 : ℝ) ^ A.card) ^ (4 * q - 1) * ∑ _B ∈ A.powerset, Bmom ^ (4 * q) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun B hB ↦ (hmem (S ∪ B) (hsub_card B hB) i).2) (by positivity)
      _ = ((2 : ℝ) ^ A.card * Bmom) ^ (4 * q) := by
          have hp_pow : ((2 : ℝ) ^ A.card) ^ (4 * q - 1) * (2 : ℝ) ^ A.card =
              ((2 : ℝ) ^ A.card) ^ (4 * q) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, mul_pow]
          push_cast; rw [← mul_assoc, hp_pow]
  -- Step 2: `L^{2q}` bound on `bbpRFlct μ i (dFT i A S)` using `Ξ` and Cauchy-Schwarz on `Ξᶜ`
  have hPΞ_le1 : P.real Ξ ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using measure_mono (μ := P) (Set.subset_univ Ξ))
  have hQ_dFT_bound (i : Fin p) (A S : Finset (Fin p)) (hdisj : Disjoint A S)
      (hAS : (A ∪ S).card ≤ 2 * q) (hi : i ∉ A ∪ S) :
      let s_val : ℝ := if A = ∅ then Φd else C_R * Φo ^ (A.card + 1)
      MemLp (bbpRFlct μ i (dFT i A S)) ((2 * q : ℕ) : ℝ≥0∞) P ∧
        ∫ X, ‖bbpRFlct μ i (dFT i A S) X‖ ^ (2 * q) ∂P ≤
          (2 : ℝ) ^ (2 * q + 1) *
            (s_val ^ (2 * q) +
              ((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q) * Real.sqrt (P.real Ξᶜ)) := by
    intro s_val
    obtain ⟨h4q_mem, h4q_bd⟩ := hmem_dFT_4q i A S hAS
    have h2q_mem : MemLp (dFT i A S) ((2 * q : ℕ) : ℝ≥0∞) P :=
      h4q_mem.mono_exponent (by exact_mod_cast (show 2 * q ≤ 4 * q by omega))
    obtain ⟨hQ_int, hQ_le⟩ := integral_norm_rowFluct_pow_le μ i (by omega : 1 ≤ 2 * q) h2q_mem
    have hQ_mem : MemLp (bbpRFlct μ i (dFT i A S)) ((2 * q : ℕ) : ℝ≥0∞) P := by
      have hmp : MeasurePreserving (fun q : (Fin p → Fin n → ℂ) × (Fin n → ℂ) ↦
          Function.update q.1 i q.2) (P.prod (μ i)) P :=
        TauCeti.measurePreserving_update_prod_pi (α := fun _ : Fin p ↦ Fin n → ℂ) μ i
      have hf1 : Integrable (dFT i A S) P :=
        memLp_one_iff_integrable.mp
          (h2q_mem.mono_exponent (by exact_mod_cast (show 1 ≤ 2 * q by omega)))
      have hfluct_eq : bbpRFlct μ i (dFT i A S) =
          dFT i A S - fun x ↦ ∫ y, (dFT i A S ∘ fun q : (Fin p → Fin n → ℂ) × (Fin n → ℂ) ↦
            Function.update q.1 i q.2) (x, y) ∂(μ i) := by
        ext X; simp only [bbpRFlct_def, rowAvg_def, Pi.sub_apply, Function.comp_apply]
      have haesm : AEStronglyMeasurable (bbpRFlct μ i (dFT i A S)) P := by
        rw [hfluct_eq]
        exact h2q_mem.aestronglyMeasurable.sub
          (hmp.integrable_comp_of_integrable hf1).aestronglyMeasurable.integral_prod_right'
      have hm0 : ((2 * q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hiff := integrable_norm_rpow_iff haesm hm0 (ENNReal.natCast_ne_top (2 * q))
      rw [ENNReal.toReal_natCast] at hiff
      exact hiff.mp (by simpa only [Real.rpow_natCast] using hQ_int)
    refine ⟨hQ_mem, ?_⟩
    by_cases hA0 : A = ∅
    · subst hA0
      have hs_eq : s_val = Φd := by simp [s_val]
      rw [hs_eq]
      have hQ_eq (X : Fin p → Fin n → ℂ) :
          bbpRFlct μ i (dFT i ∅ S) X = bbpRFlct μ i (FT i S) X := by
        simp only [dFT, subsetAltDiff_empty]
      obtain ⟨hQ4q_int, hQ4q_le⟩ := integral_norm_rowFluct_pow_le μ i (by omega : 1 ≤ 4 * q) h4q_mem
      have hQ4q_bd : ∫ X, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (4 * q) ∂P ≤
          (2 : ℝ) ^ (4 * q + 1) * Bmom ^ (4 * q) :=
        hQ4q_le.trans (mul_le_mul_of_nonneg_left (by simpa using h4q_bd) (by positivity))
      have hsplit_int : ∫ X, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q) ∂P =
          (∫ X in Ξ, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q) ∂P) +
          (∫ X in Ξᶜ, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q) ∂P) :=
        (integral_add_compl hΞ_meas hQ_int).symm
      have hpart1 : ∫ X in Ξ, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q) ∂P ≤ Φd ^ (2 * q) := by
        have hle_on : ∀ X ∈ Ξ, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q) ≤ Φd ^ (2 * q) := by
          intro X hX; rw [hQ_eq X]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hfluct X hX S (by simpa using hAS) i (by simpa using hi)) (2 * q)
        calc ∫ X in Ξ, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q) ∂P
            ≤ ∫ _X in Ξ, Φd ^ (2 * q) ∂P :=
              setIntegral_mono_on hQ_int.integrableOn (integrableOn_const (by simp)) hΞ_meas hle_on
          _ = P.real Ξ * Φd ^ (2 * q) := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * Φd ^ (2 * q) := mul_le_mul_of_nonneg_right hPΞ_le1 (by positivity)
          _ = Φd ^ (2 * q) := one_mul _
      have hsq_eq : (fun X ↦ (‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q)) ^ 2) =
          fun X ↦ ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (4 * q) := by
        ext X; rw [← pow_mul, show 2 * q * 2 = 4 * q by ring]
      have hpart2 : ∫ X in Ξᶜ, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q) ∂P ≤
          Real.sqrt (P.real Ξᶜ) * Real.sqrt ((2 : ℝ) ^ (4 * q + 1) * Bmom ^ (4 * q)) := by
        have hcs := setIntegral_le_sqrt_measureReal_mul_sqrt_sq hΞ_meas.compl
          (fun _ ↦ pow_nonneg (norm_nonneg _) _) hQ_int (by rwa [hsq_eq])
        rw [hsq_eq] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ4q_bd) (Real.sqrt_nonneg _))
      have hsqrt_bd : Real.sqrt ((2 : ℝ) ^ (4 * q + 1) * Bmom ^ (4 * q)) ≤
          (2 : ℝ) ^ (2 * q + 1) * ((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q) := by
        have h1 : (2 : ℝ) ^ (4 * q + 1) * Bmom ^ (4 * q) ≤
            ((2 : ℝ) ^ (2 * q + 1) * Bmom ^ (2 * q)) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show (2 * q + 1) * 2 = 4 * q + 2 by ring,
            show 2 * q * 2 = 4 * q by ring]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
            (by positivity)
        calc Real.sqrt ((2 : ℝ) ^ (4 * q + 1) * Bmom ^ (4 * q))
            ≤ Real.sqrt (((2 : ℝ) ^ (2 * q + 1) * Bmom ^ (2 * q)) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (2 : ℝ) ^ (2 * q + 1) * Bmom ^ (2 * q) := Real.sqrt_sq (by positivity)
          _ ≤ (2 : ℝ) ^ (2 * q + 1) * ((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q) := by
              rw [mul_pow]
              have h1le : (1 : ℝ) ≤ ((2 : ℝ) ^ (2 * q + 1)) ^ (2 * q) :=
                one_le_pow₀ (one_le_pow₀ (by norm_num))
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (pow_nonneg hBmom (2 * q)) h1le) (by positivity)
      rw [hsplit_int]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q + 1) := one_le_pow₀ (by norm_num)
      calc (∫ X in Ξ, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q) ∂P) +
              (∫ X in Ξᶜ, ‖bbpRFlct μ i (dFT i ∅ S) X‖ ^ (2 * q) ∂P)
          ≤ Φd ^ (2 * q) + Real.sqrt (P.real Ξᶜ) * ((2 : ℝ) ^ (2 * q + 1) *
              ((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q)) :=
            add_le_add hpart1
              (hpart2.trans (mul_le_mul_of_nonneg_left hsqrt_bd (Real.sqrt_nonneg _)))
        _ = Φd ^ (2 * q) + (2 : ℝ) ^ (2 * q + 1) *
              (((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q) * Real.sqrt (P.real Ξᶜ)) := by ring
        _ ≤ (2 : ℝ) ^ (2 * q + 1) * (Φd ^ (2 * q) + ((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q) *
              Real.sqrt (P.real Ξᶜ)) := by
            nlinarith [pow_nonneg hΦd.le (2 * q)]
    · have hs_eq : s_val = C_R * Φo ^ (A.card + 1) := by simp [s_val, hA0]
      rw [hs_eq]
      refine hQ_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hd_int : Integrable (fun X ↦ ‖dFT i A S X‖ ^ (2 * q)) P := h2q_mem.integrable_norm_pow'
      have hsplit_int : ∫ X, ‖dFT i A S X‖ ^ (2 * q) ∂P =
          (∫ X in Ξ, ‖dFT i A S X‖ ^ (2 * q) ∂P) + (∫ X in Ξᶜ, ‖dFT i A S X‖ ^ (2 * q) ∂P) :=
        (integral_add_compl hΞ_meas hd_int).symm
      have hA_le : A.card ≤ 2 * q := (Finset.card_le_card Finset.subset_union_left).trans hAS
      have hpart1 :
          ∫ X in Ξ, ‖dFT i A S X‖ ^ (2 * q) ∂P ≤ (C_R * Φo ^ (A.card + 1)) ^ (2 * q) := by
        have hR_le : R ^ (2 * A.card ^ 2 + 2 * A.card + 1) ≤ C_R :=
          pow_le_pow_right₀ hR_ge1 (by nlinarith)
        have hle_on :
            ∀ X ∈ Ξ, ‖dFT i A S X‖ ^ (2 * q) ≤ (C_R * Φo ^ (A.card + 1)) ^ (2 * q) := by
          intro X hX
          have hd_bd := norm_subsetAltDiff_inv_linearizedResolvent_le (Matrix.of X) hw hc₁ hΦo.le
            hΦo_le (Finset.nonempty_iff_ne_empty.mpr hA0) hdisj
            (fun T hT ↦ hdiag X hX T ((Finset.card_le_card hT).trans hAS))
            (fun T hT ↦ hoff X hX T ((Finset.card_le_card hT).trans hAS)) hi
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hd_bd.trans (mul_le_mul_of_nonneg_right hR_le (pow_nonneg hΦo.le _))) (2 * q)
        calc ∫ X in Ξ, ‖dFT i A S X‖ ^ (2 * q) ∂P
            ≤ ∫ _X in Ξ, (C_R * Φo ^ (A.card + 1)) ^ (2 * q) ∂P :=
              setIntegral_mono_on hd_int.integrableOn (integrableOn_const (by simp)) hΞ_meas hle_on
          _ = P.real Ξ * (C_R * Φo ^ (A.card + 1)) ^ (2 * q) := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * (C_R * Φo ^ (A.card + 1)) ^ (2 * q) :=
              mul_le_mul_of_nonneg_right hPΞ_le1 (by positivity)
          _ = (C_R * Φo ^ (A.card + 1)) ^ (2 * q) := one_mul _
      have hsq_eq : (fun X ↦ (‖dFT i A S X‖ ^ (2 * q)) ^ 2) = fun X ↦ ‖dFT i A S X‖ ^ (4 * q) := by
        ext X; rw [← pow_mul, show 2 * q * 2 = 4 * q by ring]
      have hpart2 : ∫ X in Ξᶜ, ‖dFT i A S X‖ ^ (2 * q) ∂P ≤
          ((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q) * Real.sqrt (P.real Ξᶜ) := by
        have hcs := setIntegral_le_sqrt_measureReal_mul_sqrt_sq hΞ_meas.compl
          (fun _ ↦ pow_nonneg (norm_nonneg _) _) hd_int
          (by rw [hsq_eq]; exact h4q_mem.integrable_norm_pow')
        rw [hsq_eq] at hcs
        have hI2 : ∫ X, ‖dFT i A S X‖ ^ (4 * q) ∂P ≤
            (((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q)) ^ 2 := by
          refine h4q_bd.trans ?_
          rw [← pow_mul, show 2 * q * 2 = 4 * q by ring]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hBmom) (4 * q)
        calc ∫ X in Ξᶜ, ‖dFT i A S X‖ ^ (2 * q) ∂P
            ≤ Real.sqrt (P.real Ξᶜ) * Real.sqrt (∫ X, ‖dFT i A S X‖ ^ (4 * q) ∂P) := hcs
          _ ≤ Real.sqrt (P.real Ξᶜ) * ((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q) :=
              mul_le_mul_of_nonneg_left
                ((Real.sqrt_le_sqrt hI2).trans_eq (Real.sqrt_sq (by positivity)))
                (Real.sqrt_nonneg _)
          _ = ((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q) * Real.sqrt (P.real Ξᶜ) := mul_comm _ _
      rw [hsplit_int]; exact add_le_add hpart1 hpart2
  -- Step 3: Expand `∫ ‖p⁻¹ ∑ i, F i X‖ ^ (2 * q)` over tuples `τ : Fin (2 * q) → Fin p`
  have hF_mem2q (i : Fin p) : MemLp (F i) ((2 * q : ℕ) : ℝ≥0∞) P := by
    have h0 := (hQ_dFT_bound i ∅ ∅ (Finset.disjoint_empty_left _) (by simp) (by simp)).1
    have hfeq : F i = bbpRFlct μ i (dFT i ∅ ∅) := by
      ext X
      simp only [F, bbpRFlct_def, rowAvg_def, dFT, subsetAltDiff_empty, FT, zeroRows_empty]
    rwa [hfeq]
  have hprod_int (τ : Fin (2 * q) → Fin p) :
      Integrable (fun X ↦
        ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X)) P := by
    have haesm : AEStronglyMeasurable
        (fun X ↦ ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X)) P := by
      refine Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ ?_
      split_ifs
      · exact (hF_mem2q (τ r)).aestronglyMeasurable
      · exact Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (hF_mem2q (τ r)).aestronglyMeasurable
    have hdom_int : Integrable (fun X ↦ ∑ r : Fin (2 * q), ‖F (τ r) X‖ ^ (2 * q)) P :=
      integrable_finsetSum _ fun r _ ↦ (hF_mem2q (τ r)).integrable_norm_pow'
    refine hdom_int.mono' haesm (ae_of_all _ fun X ↦ ?_)
    rw [norm_prod]
    have hnorm_eq : ∏ r : Fin (2 * q), ‖if r.1 < q then F (τ r) X else star (F (τ r) X)‖ =
        ∏ r : Fin (2 * q), ‖F (τ r) X‖ :=
      Finset.prod_congr rfl fun r _ ↦ by split_ifs <;> simp
    rw [hnorm_eq]
    exact prod_nonneg_le_sum_pow (by omega) (fun r ↦ ‖F (τ r) X‖) (fun _ ↦ norm_nonneg _)
  have hexpand : ∫ X, ‖((p : ℝ) : ℂ)⁻¹ * ∑ i : Fin p, F i X‖ ^ (2 * q) ∂P =
      ((p : ℝ)⁻¹) ^ (2 * q) * ∑ τ : Fin (2 * q) → Fin p,
        (∫ X, ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X) ∂P).re := by
    have h1 (X : Fin p → Fin n → ℂ) :
        ‖((p : ℝ) : ℂ)⁻¹ * ∑ i : Fin p, F i X‖ ^ (2 * q) =
          ((p : ℝ)⁻¹) ^ (2 * q) *
            (∑ τ : Fin (2 * q) → Fin p,
              ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X)).re := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg p), mul_pow]
      congr 1
      have hre := congrArg Complex.re (show ((((‖∑ i : Fin p, F i X‖ ^ (2 * q) : ℝ) : ℂ))) =
          ∑ τ : Fin (2 * q) → Fin p,
            ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X) by
        have hsq : (((‖∑ i : Fin p, F i X‖ ^ 2 : ℝ) : ℂ)) =
            (∑ i : Fin p, F i X) * (∑ i : Fin p, star (F i X)) := by
          rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]; rfl
        have hpow : (((‖∑ i : Fin p, F i X‖ ^ (2 * q) : ℝ) : ℂ)) =
            (∑ i : Fin p, F i X) ^ q * (∑ i : Fin p, star (F i X)) ^ q := by
          rw [pow_mul, Complex.ofReal_pow, hsq, mul_pow]
        rw [hpow]
        have hsplit : (Finset.univ : Finset (Fin (2 * q))) =
            Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q) ∪
              Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q) := by
          ext r
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          exact em (r.1 < q)
        have hdisj : Disjoint (Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q))
            (Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hcard1 : (Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q)).card = q := by
          have hbij : (Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q)).card =
              (Finset.univ : Finset (Fin q)).card :=
            Finset.card_bij (fun r hr ↦ (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin q))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        have hcard2 : (Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q)).card = q := by
          have htot := Finset.card_union_of_disjoint hdisj
          rw [← hsplit, Finset.card_univ, Fintype.card_fin, hcard1] at htot; omega
        have hprod : ∏ r : Fin (2 * q), (∑ i : Fin p, if r.1 < q then F i X else star (F i X)) =
            (∑ i : Fin p, F i X) ^ q * (∑ i : Fin p, star (F i X)) ^ q := by
          rw [hsplit, Finset.prod_union hdisj]
          congr 1
          · calc ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q),
                    (∑ i : Fin p, if r.1 < q then F i X else star (F i X))
                = ∏ _r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q),
                    ∑ i : Fin p, F i X :=
                  Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
              _ = (∑ i : Fin p, F i X) ^ q := by rw [Finset.prod_const, hcard1]
          · calc ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q),
                    (∑ i : Fin p, if r.1 < q then F i X else star (F i X))
                = ∏ _r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q),
                    ∑ i : Fin p, star (F i X) :=
                  Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
              _ = (∑ i : Fin p, star (F i X)) ^ q := by rw [Finset.prod_const, hcard2]
        rw [← hprod, Fintype.prod_sum])
      rw [Complex.ofReal_re] at hre; exact hre
    simp_rw [h1, integral_const_mul, Complex.re_sum]
    have hre_int (τ : Fin (2 * q) → Fin p) :
        Integrable
          (fun X ↦ (∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X)).re) P :=
      Complex.reCLM.integrable_comp (hprod_int τ)
    rw [integral_finsetSum _ fun τ _ ↦ hre_int τ]
    congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change ∫ X, Complex.reCLM
      (∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X)) ∂P = _
    rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM (hprod_int τ), Complex.reCLM_apply]
  -- Step 4: Bound each tuple `τ` via Möbius inversion on `L(τ)`
  let lonely (τ : Fin (2 * q) → Fin p) : Finset (Fin p) :=
    (Finset.univ.image τ).filter (fun k ↦ (Finset.univ.filter (fun r ↦ τ r = k)).card = 1)
  have htuple_bound (τ : Fin (2 * q) → Fin p) :
      (∫ X, ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X) ∂P).re ≤
        (4 : ℝ) ^ (4 * q ^ 2) * (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) * C_R ^ (2 * q) *
          (Finset.univ.sum fun s : Fin (2 * q + 1) ↦
            Φd ^ (2 * q - s.1) * Φo ^ (s.1 + (lonely τ).card)) +
        (4 : ℝ) ^ (4 * q ^ 2) * (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) * C_R ^ (2 * q) *
          ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
          Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q) := by
    let L := lonely τ
    have hL_card : L.card ≤ 2 * q := by
      calc L.card ≤ (Finset.univ.image τ).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ (Finset.univ : Finset (Fin (2 * q))).card := Finset.card_image_le
        _ = 2 * q := Fintype.card_fin _
    let Lr (r : Fin (2 * q)) : Finset (Fin p) := L.erase (τ r)
    let piece (r : Fin (2 * q)) (A : Finset (Fin p)) (X : Fin p → Fin n → ℂ) : ℂ :=
      let v := bbpRFlct μ (τ r) (dFT (τ r) A (Lr r \ A)) X
      if r.1 < q then v else star v
    have hmob (r : Fin (2 * q)) (X : Fin p → Fin n → ℂ)
        (hint_row : ∀ T ⊆ Lr r,
          Integrable (fun row ↦ FT (τ r) T (Function.update X (τ r) row)) (μ (τ r))) :
        (if r.1 < q then F (τ r) X else star (F (τ r) X)) =
          ∑ A ∈ (Lr r).powerset, piece r A X := by
      have hsum_dFT (Y : Fin p → Fin n → ℂ) :
          ∑ A ∈ (Lr r).powerset, dFT (τ r) A (Lr r \ A) Y = FT (τ r) ∅ Y :=
        sum_subsetAltDiff_sdiff_eq (fun T ↦ FT (τ r) T Y) (Lr r)
      have hfluct_sum :
          ∑ A ∈ (Lr r).powerset, bbpRFlct μ (τ r) (dFT (τ r) A (Lr r \ A)) X = F (τ r) X := by
        simp only [bbpRFlct_def, rowAvg_def, Finset.sum_sub_distrib, hsum_dFT]
        have havg_sum : ∑ A ∈ (Lr r).powerset,
            ∫ row, dFT (τ r) A (Lr r \ A) (Function.update X (τ r) row) ∂(μ (τ r)) =
            ∫ row, FT (τ r) ∅ (Function.update X (τ r) row) ∂(μ (τ r)) := by
          rw [← integral_finsetSum (Lr r).powerset]
          · congr 1; ext row; exact hsum_dFT (Function.update X (τ r) row)
          · intro A hA
            have hd_eq : (fun row ↦ dFT (τ r) A (Lr r \ A) (Function.update X (τ r) row)) =
                fun row ↦ ∑ B ∈ A.powerset,
                  (-1 : ℂ) ^ B.card * FT (τ r) ((Lr r \ A) ∪ B) (Function.update X (τ r) row) :=
              funext fun row ↦ subsetAltDiff_def _ A (Lr r \ A)
            rw [hd_eq]
            refine integrable_finsetSum A.powerset fun B hB ↦ ?_
            have hsub : (Lr r \ A) ∪ B ⊆ Lr r := Finset.union_subset Finset.sdiff_subset
              ((Finset.mem_powerset.mp hB).trans (Finset.mem_powerset.mp hA))
            exact (hint_row _ hsub).const_mul ((-1 : ℂ) ^ B.card)
        rw [havg_sum]
        simp only [F, bbpRFlct_def, rowAvg_def, FT, zeroRows_empty]
      dsimp only [piece]
      split_ifs
      · exact hfluct_sum.symm
      · rw [← hfluct_sum, star_sum]
    have hae_row : ∀ᵐ X ∂P, ∀ r : Fin (2 * q), ∀ T ⊆ Lr r,
        Integrable (fun row ↦ FT (τ r) T (Function.update X (τ r) row)) (μ (τ r)) := by
      rw [ae_all_iff]
      intro r
      have hfin : ∀ T ∈ (Lr r).powerset, ∀ᵐ X ∂P,
          Integrable (fun row ↦ FT (τ r) T (Function.update X (τ r) row)) (μ (τ r)) := by
        intro T hT
        have hTcard : T.card ≤ 2 * q :=
          ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans
            (Finset.card_le_card (Finset.erase_subset _ _))).trans hL_card
        have hmp : MeasurePreserving (fun q : (Fin p → Fin n → ℂ) × (Fin n → ℂ) ↦
            Function.update q.1 (τ r) q.2) (P.prod (μ (τ r))) P :=
          TauCeti.measurePreserving_update_prod_pi (α := fun _ : Fin p ↦ Fin n → ℂ) μ (τ r)
        have h1 : Integrable (FT (τ r) T) P :=
          memLp_one_iff_integrable.mp ((hmem T hTcard (τ r)).1.mono_exponent
            (by exact_mod_cast (show 1 ≤ 4 * q by omega)))
        exact (hmp.integrable_comp_of_integrable h1).prod_right_ae
      have hall := (ae_ball_iff (Finset.countable_toSet (Lr r).powerset)).mpr hfin
      filter_upwards [hall] with X hX T hT
      exact hX T (Finset.mem_powerset.mpr hT)
    have hpiece_mem (r : Fin (2 * q)) (A : Finset (Fin p)) (hA : A ∈ (Lr r).powerset) :
        MemLp (piece r A) ((2 * q : ℕ) : ℝ≥0∞) P := by
      have hAL : A ⊆ Lr r := Finset.mem_powerset.mp hA
      have hAS_eq : A ∪ (Lr r \ A) = Lr r := Finset.union_sdiff_of_subset hAL
      have hAS_card : (A ∪ (Lr r \ A)).card ≤ 2 * q := by
        rw [hAS_eq]; exact (Finset.card_le_card (Finset.erase_subset _ _)).trans hL_card
      have htr : τ r ∉ A ∪ (Lr r \ A) := by rw [hAS_eq]; exact Finset.notMem_erase _ _
      have hQ := (hQ_dFT_bound (τ r) A (Lr r \ A) disjoint_sdiff_self_right hAS_card htr).1
      dsimp only [piece]
      split_ifs
      · exact hQ
      · have hconj : AEStronglyMeasurable
            (fun X ↦ star (bbpRFlct μ (τ r) (dFT (τ r) A (Lr r \ A)) X)) P :=
          Complex.conjCLE.continuous.comp_aestronglyMeasurable hQ.aestronglyMeasurable
        have hm0 : ((2 * q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hiff := integrable_norm_rpow_iff hconj hm0 (ENNReal.natCast_ne_top (2 * q))
        rw [ENNReal.toReal_natCast] at hiff
        exact hiff.mp (by simpa only [norm_star, Real.rpow_natCast] using hQ.integrable_norm_pow')
    have hchoice_int (𝒜 : ∀ r : Fin (2 * q), Finset (Fin p))
        (h𝒜 : ∀ r, 𝒜 r ∈ (Lr r).powerset) :
        Integrable (fun X ↦ ∏ r : Fin (2 * q), piece r (𝒜 r) X) P := by
      have haesm : AEStronglyMeasurable (fun X ↦ ∏ r : Fin (2 * q), piece r (𝒜 r) X) P :=
        Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦
          (hpiece_mem r (𝒜 r) (h𝒜 r)).aestronglyMeasurable
      have hdom : Integrable (fun X ↦ ∑ r : Fin (2 * q), ‖piece r (𝒜 r) X‖ ^ (2 * q)) P :=
        integrable_finsetSum _ fun r _ ↦ (hpiece_mem r (𝒜 r) (h𝒜 r)).integrable_norm_pow'
      refine hdom.mono' haesm (ae_of_all _ fun X ↦ ?_)
      rw [norm_prod]
      exact prod_nonneg_le_sum_pow (by omega) (fun r ↦ ‖piece r (𝒜 r) X‖) (fun _ ↦ norm_nonneg _)
    have hvanish (𝒜 : ∀ r : Fin (2 * q), Finset (Fin p)) (h𝒜 : ∀ r, 𝒜 r ∈ (Lr r).powerset)
        (hmiss : ∃ k ∈ L, ∀ r : Fin (2 * q), τ r ≠ k → k ∉ 𝒜 r) :
        ∫ X, ∏ r : Fin (2 * q), piece r (𝒜 r) X ∂P = 0 := by
      obtain ⟨k, hkL, hk_miss⟩ := hmiss
      have hk_card1 : (Finset.univ.filter (fun r ↦ τ r = k)).card = 1 :=
        (Finset.mem_filter.mp hkL).2
      obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hk_card1
      have hr₀ : τ r₀ = k :=
        (Finset.mem_filter.mp (show r₀ ∈ Finset.univ.filter (fun r ↦ τ r = k) by
          rw [hr₀_eq]; exact Finset.mem_singleton_self r₀)).2
      have hother_ne (r : Fin (2 * q)) (hr : r ≠ r₀) : τ r ≠ k := by
        intro h; have hmem : r ∈ Finset.univ.filter (fun r ↦ τ r = k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩
        rw [hr₀_eq, Finset.mem_singleton] at hmem; exact hr hmem
      have hindep_other (r : Fin (2 * q)) (hr : r ≠ r₀) (X : Fin p → Fin n → ℂ) (row : Fin n → ℂ) :
          piece r (𝒜 r) (Function.update X k row) = piece r (𝒜 r) X := by
        have hne : τ r ≠ k := hother_ne r hr
        have hkLr : k ∈ Lr r := Finset.mem_erase.mpr ⟨hne.symm, hkL⟩
        have hkS : k ∈ Lr r \ 𝒜 r := Finset.mem_sdiff.mpr ⟨hkLr, hk_miss r hne⟩
        have hdFT_eq (Y : Fin p → Fin n → ℂ) :
            dFT (τ r) (𝒜 r) (Lr r \ 𝒜 r) (Function.update Y k row) =
              dFT (τ r) (𝒜 r) (Lr r \ 𝒜 r) Y := by
          simp only [dFT, subsetAltDiff_def, FT]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [zeroRows_update_eq_of_mem Y (Finset.mem_union_left B hkS) row]
        have hQ_eq : bbpRFlct μ (τ r) (dFT (τ r) (𝒜 r) (Lr r \ 𝒜 r)) (Function.update X k row) =
            bbpRFlct μ (τ r) (dFT (τ r) (𝒜 r) (Lr r \ 𝒜 r)) X := by
          simp only [bbpRFlct_def, rowAvg_def, hdFT_eq]
          congr 1; refine integral_congr_ae (ae_of_all _ fun row' ↦ ?_)
          dsimp only; rw [Function.update_comm hne.symm, hdFT_eq]
        dsimp only [piece]; rw [hQ_eq]
      rw [← integral_rowAvg_eq μ k (hchoice_int 𝒜 h𝒜)]
      have hzero_ae : ∀ᵐ X ∂P,
          rowAvg μ k (fun Y ↦ ∏ r : Fin (2 * q), piece r (𝒜 r) Y) X = 0 := by
        filter_upwards [hae_row] with X hX
        have hpull : rowAvg μ k (fun Y ↦ ∏ r : Fin (2 * q), piece r (𝒜 r) Y) X =
            (∏ r ∈ Finset.univ.erase r₀, piece r (𝒜 r) X) * rowAvg μ k (piece r₀ (𝒜 r₀)) X := by
          rw [← rowAvg_mul_of_indep_left μ k
            (fun Y ↦ ∏ r ∈ Finset.univ.erase r₀, piece r (𝒜 r) Y) (piece r₀ (𝒜 r₀)) X
            (fun row ↦ Finset.prod_congr rfl fun r hr ↦
              hindep_other r (Finset.mem_erase.mp hr).1 X row)]
          simp only [rowAvg_def]
          refine integral_congr_ae (ae_of_all _ fun row ↦ ?_)
          exact (Finset.prod_erase_mul Finset.univ
            (fun r ↦ piece r (𝒜 r) (Function.update X k row)) (Finset.mem_univ r₀)).symm
        rw [hpull]
        have hint_dFT :
            Integrable (fun row ↦ dFT k (𝒜 r₀) (Lr r₀ \ 𝒜 r₀) (Function.update X k row)) (μ k) := by
          have hd_eq : (fun row ↦ dFT k (𝒜 r₀) (Lr r₀ \ 𝒜 r₀) (Function.update X k row)) =
              fun row ↦ ∑ B ∈ (𝒜 r₀).powerset,
                (-1 : ℂ) ^ B.card * FT k ((Lr r₀ \ 𝒜 r₀) ∪ B) (Function.update X k row) :=
            funext fun row ↦ subsetAltDiff_def _ (𝒜 r₀) (Lr r₀ \ 𝒜 r₀)
          rw [hd_eq]
          refine integrable_finsetSum (𝒜 r₀).powerset fun B hB ↦ ?_
          have hsub : (Lr r₀ \ 𝒜 r₀) ∪ B ⊆ Lr r₀ := Finset.union_subset Finset.sdiff_subset
            ((Finset.mem_powerset.mp hB).trans (Finset.mem_powerset.mp (h𝒜 r₀)))
          have := hX r₀ _ hsub
          rw [hr₀] at this
          exact this.const_mul ((-1 : ℂ) ^ B.card)
        have havg0 : rowAvg μ k (piece r₀ (𝒜 r₀)) X = 0 := by
          have h0 : rowAvg μ k (bbpRFlct μ k (dFT k (𝒜 r₀) (Lr r₀ \ 𝒜 r₀))) X = 0 :=
            rowAvg_rowFluct_eq_zero μ k (dFT k (𝒜 r₀) (Lr r₀ \ 𝒜 r₀)) X hint_dFT
          dsimp only [piece]
          rw [hr₀]
          split_ifs
          · exact h0
          · rw [rowAvg_def]
            have hstar :
                ∫ row, star (bbpRFlct μ k (dFT k (𝒜 r₀) (Lr r₀ \ 𝒜 r₀))
                    (Function.update X k row)) ∂(μ k) =
                star (∫ row, bbpRFlct μ k (dFT k (𝒜 r₀) (Lr r₀ \ 𝒜 r₀))
                    (Function.update X k row) ∂(μ k)) := by
              simpa [Complex.star_def] using
                (Complex.conjCLE.integral_comp_comm
                  (φ := fun row ↦ bbpRFlct μ k (dFT k (𝒜 r₀) (Lr r₀ \ 𝒜 r₀))
                    (Function.update X k row))
                  (μ := μ k))
            rw [hstar, ← rowAvg_def, h0, star_zero]
        rw [havg0, mul_zero]
      exact integral_eq_zero_of_ae hzero_ae
    have hsurv_bound (𝒜 : ∀ r : Fin (2 * q), Finset (Fin p)) (h𝒜 : ∀ r, 𝒜 r ∈ (Lr r).powerset)
        (hcov : ∀ k ∈ L, ∃ r : Fin (2 * q), τ r ≠ k ∧ k ∈ 𝒜 r) :
        (∫ X, ∏ r : Fin (2 * q), piece r (𝒜 r) X ∂P).re ≤
          (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) * C_R ^ (2 * q) *
            ((Finset.univ.sum fun s : Fin (2 * q + 1) ↦ Φd ^ (2 * q - s.1) * Φo ^ (s.1 + L.card)) +
              ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
      let s_of (r : Fin (2 * q)) : ℝ := if 𝒜 r = ∅ then Φd else C_R * Φo ^ ((𝒜 r).card + 1)
      have hs_pos (r : Fin (2 * q)) : 0 < s_of r := by
        dsimp only [s_of]; split_ifs
        · exact hΦd
        · positivity
      have hs_ge_min (r : Fin (2 * q)) : min Φd (Φo ^ (2 * q + 1)) ≤ s_of r := by
        dsimp only [s_of]; split_ifs with h0
        · exact min_le_left _ _
        · have hc : (𝒜 r).card ≤ 2 * q :=
            ((Finset.card_le_card (Finset.mem_powerset.mp (h𝒜 r))).trans
              (Finset.card_le_card (Finset.erase_subset _ _))).trans hL_card
          have h1 : Φo ^ (2 * q + 1) ≤ Φo ^ ((𝒜 r).card + 1) :=
            pow_le_pow_of_le_one hΦo.le hΦo_le (by omega)
          have h2 : Φo ^ ((𝒜 r).card + 1) ≤ C_R * Φo ^ ((𝒜 r).card + 1) :=
            le_mul_of_one_le_left (pow_nonneg hΦo.le _) hCR_ge1
          exact (min_le_right _ _).trans (h1.trans h2)
      have hpt (X : Fin p → Fin n → ℂ) :
          ‖∏ r : Fin (2 * q), piece r (𝒜 r) X‖ ≤
            (∏ r : Fin (2 * q), s_of r) *
              ∑ r : Fin (2 * q), (s_of r)⁻¹ ^ (2 * q) * ‖piece r (𝒜 r) X‖ ^ (2 * q) := by
        rw [norm_prod]
        have hrew : ∏ r : Fin (2 * q), ‖piece r (𝒜 r) X‖ =
            (∏ r : Fin (2 * q), s_of r) *
              ∏ r : Fin (2 * q), ((s_of r)⁻¹ * ‖piece r (𝒜 r) X‖) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [← mul_assoc, mul_inv_cancel₀ (hs_pos r).ne', one_mul]
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun r _ ↦ (hs_pos r).le)
        have hle := prod_nonneg_le_sum_pow (by omega)
          (fun r : Fin (2 * q) ↦ (s_of r)⁻¹ * ‖piece r (𝒜 r) X‖)
          (fun r ↦ mul_nonneg (inv_nonneg.mpr (hs_pos r).le) (norm_nonneg _))
        simpa [mul_pow] using hle
      have hdom_int : Integrable (fun X ↦ (∏ r : Fin (2 * q), s_of r) *
          ∑ r : Fin (2 * q), (s_of r)⁻¹ ^ (2 * q) * ‖piece r (𝒜 r) X‖ ^ (2 * q)) P :=
        (integrable_finsetSum _ fun r _ ↦
          ((hpiece_mem r (𝒜 r) (h𝒜 r)).integrable_norm_pow').const_mul _).const_mul _
      have hint_le : (∫ X, ∏ r : Fin (2 * q), piece r (𝒜 r) X ∂P).re ≤
          (∏ r : Fin (2 * q), s_of r) *
            ∑ r : Fin (2 * q), (s_of r)⁻¹ ^ (2 * q) * ∫ X, ‖piece r (𝒜 r) X‖ ^ (2 * q) ∂P := by
        calc (∫ X, ∏ r : Fin (2 * q), piece r (𝒜 r) X ∂P).re
            ≤ ‖∫ X, ∏ r : Fin (2 * q), piece r (𝒜 r) X ∂P‖ := Complex.re_le_norm _
          _ ≤ ∫ X, ‖∏ r : Fin (2 * q), piece r (𝒜 r) X‖ ∂P := norm_integral_le_integral_norm _
          _ ≤ ∫ X, (∏ r : Fin (2 * q), s_of r) *
                ∑ r : Fin (2 * q), (s_of r)⁻¹ ^ (2 * q) * ‖piece r (𝒜 r) X‖ ^ (2 * q) ∂P :=
              integral_mono (hchoice_int 𝒜 h𝒜).norm hdom_int hpt
          _ = (∏ r : Fin (2 * q), s_of r) *
                ∑ r : Fin (2 * q), (s_of r)⁻¹ ^ (2 * q) * ∫ X, ‖piece r (𝒜 r) X‖ ^ (2 * q) ∂P := by
              rw [integral_const_mul, integral_finsetSum _ fun r _ ↦
                ((hpiece_mem r (𝒜 r) (h𝒜 r)).integrable_norm_pow').const_mul _]
              simp_rw [integral_const_mul]
      have hfactor_le (r : Fin (2 * q)) :
          (s_of r)⁻¹ ^ (2 * q) * ∫ X, ‖piece r (𝒜 r) X‖ ^ (2 * q) ∂P ≤
            (2 : ℝ) ^ (2 * q + 1) *
              (1 + ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                Real.sqrt (P.real Ξᶜ)) := by
        have hAL : 𝒜 r ⊆ Lr r := Finset.mem_powerset.mp (h𝒜 r)
        have hAS_eq : 𝒜 r ∪ (Lr r \ 𝒜 r) = Lr r := Finset.union_sdiff_of_subset hAL
        have hAS_card : (𝒜 r ∪ (Lr r \ 𝒜 r)).card ≤ 2 * q := by
          rw [hAS_eq]; exact (Finset.card_le_card (Finset.erase_subset _ _)).trans hL_card
        have htr : τ r ∉ 𝒜 r ∪ (Lr r \ 𝒜 r) := by rw [hAS_eq]; exact Finset.notMem_erase _ _
        have hQbd :=
          (hQ_dFT_bound (τ r) (𝒜 r) (Lr r \ 𝒜 r) disjoint_sdiff_self_right hAS_card htr).2
        have hnorm_piece : (fun X ↦ ‖piece r (𝒜 r) X‖ ^ (2 * q)) =
            fun X ↦ ‖bbpRFlct μ (τ r) (dFT (τ r) (𝒜 r) (Lr r \ 𝒜 r)) X‖ ^ (2 * q) := by
          ext X; dsimp only [piece]; split_ifs <;> simp
        rw [hnorm_piece]
        have hmin_pos : 0 < min Φd (Φo ^ (2 * q + 1)) := lt_min hΦd (pow_pos hΦo _)
        have hinv_le : (s_of r)⁻¹ ≤ (min Φd (Φo ^ (2 * q + 1)))⁻¹ :=
          inv_anti₀ hmin_pos (hs_ge_min r)
        calc (s_of r)⁻¹ ^ (2 * q) *
                ∫ X, ‖bbpRFlct μ (τ r) (dFT (τ r) (𝒜 r) (Lr r \ 𝒜 r)) X‖ ^ (2 * q) ∂P
            ≤ (s_of r)⁻¹ ^ (2 * q) * ((2 : ℝ) ^ (2 * q + 1) *
                (s_of r ^ (2 * q) +
                  ((2 : ℝ) ^ (2 * q + 1) * Bmom) ^ (2 * q) * Real.sqrt (P.real Ξᶜ))) :=
              mul_le_mul_of_nonneg_left hQbd (by positivity)
          _ = (2 : ℝ) ^ (2 * q + 1) *
                (1 + ((s_of r)⁻¹ * ((2 : ℝ) ^ (2 * q + 1) * Bmom)) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ)) := by
              have hsne : s_of r ≠ 0 := (hs_pos r).ne'
              have h1 : (s_of r)⁻¹ ^ (2 * q) * s_of r ^ (2 * q) = 1 := by
                rw [← mul_pow, inv_mul_cancel₀ hsne, one_pow]
              rw [mul_left_comm ((s_of r)⁻¹ ^ (2 * q)), mul_add, h1, mul_pow]; ring
          _ ≤ (2 : ℝ) ^ (2 * q + 1) *
                (1 + ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ)) := by
              refine mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
                (by positivity)
              rw [div_eq_mul_inv, mul_comm ((2 : ℝ) ^ (2 * q + 1) * Bmom)]
              exact pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right hinv_le (by positivity)) (2 * q)
      have hsum_card_ge : L.card ≤ ∑ r : Fin (2 * q), (𝒜 r).card := by
        have hsub : L ⊆ Finset.univ.biUnion 𝒜 := fun k hk ↦ by
          obtain ⟨r, -, hkr⟩ := hcov k hk
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hkr⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      set NonEmp := Finset.univ.filter (fun r : Fin (2 * q) ↦ 𝒜 r ≠ ∅)
      have hs_le : NonEmp.card ≤ 2 * q :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      have hprod_s_le : ∏ r : Fin (2 * q), s_of r ≤
          C_R ^ (2 * q) * (Φd ^ (2 * q - NonEmp.card) * Φo ^ (NonEmp.card + L.card)) := by
        have h1 : ∏ r : Fin (2 * q), s_of r =
            (∏ r ∈ Finset.univ \ NonEmp, Φd) * (∏ r ∈ NonEmp, (C_R * Φo ^ ((𝒜 r).card + 1))) := by
          have hu : (Finset.univ : Finset (Fin (2 * q))) = (Finset.univ \ NonEmp) ∪ NonEmp := by
            rw [Finset.sdiff_union_of_subset (Finset.subset_univ _)]
          conv_lhs => rw [hu, Finset.prod_union disjoint_sdiff_self_left]
          congr 1
          · refine Finset.prod_congr rfl fun r hr ↦ ?_
            have h0 : 𝒜 r = ∅ := by simpa [NonEmp] using (Finset.mem_sdiff.mp hr).2
            simp [s_of, h0]
          · refine Finset.prod_congr rfl fun r hr ↦ ?_
            have hne : 𝒜 r ≠ ∅ := (Finset.mem_filter.mp hr).2
            simp [s_of, hne]
        rw [h1, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_pow_eq_pow_sum]
        have hcard_sdiff : (Finset.univ \ NonEmp).card = 2 * q - NonEmp.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        have hsum_ne :
            ∑ r ∈ NonEmp, ((𝒜 r).card + 1) = (∑ r : Fin (2 * q), (𝒜 r).card) + NonEmp.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
            have h0 : 𝒜 r = ∅ := by simpa [NonEmp] using hr
            rw [h0, Finset.card_empty]
        rw [hcard_sdiff, hsum_ne]
        have hCR_le : C_R ^ NonEmp.card ≤ C_R ^ (2 * q) := pow_le_pow_right₀ hCR_ge1 hs_le
        have hΦ_le : Φo ^ ((∑ r : Fin (2 * q), (𝒜 r).card) + NonEmp.card) ≤
            Φo ^ (NonEmp.card + L.card) :=
          pow_le_pow_of_le_one hΦo.le hΦo_le (by omega)
        calc Φd ^ (2 * q - NonEmp.card) *
                (C_R ^ NonEmp.card * Φo ^ ((∑ r : Fin (2 * q), (𝒜 r).card) + NonEmp.card))
            = C_R ^ NonEmp.card *
                (Φd ^ (2 * q - NonEmp.card) *
                  Φo ^ ((∑ r : Fin (2 * q), (𝒜 r).card) + NonEmp.card)) := by ring
          _ ≤ C_R ^ (2 * q) * (Φd ^ (2 * q - NonEmp.card) * Φo ^ (NonEmp.card + L.card)) :=
              mul_le_mul hCR_le (mul_le_mul_of_nonneg_left hΦ_le (by positivity))
                (by positivity) (by positivity)
      have hprod_s_max : ∏ r : Fin (2 * q), s_of r ≤ C_R ^ (2 * q) * (max Φd Φo) ^ (2 * q) := by
        refine hprod_s_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hΦo_pow : Φo ^ (NonEmp.card + L.card) ≤ Φo ^ NonEmp.card :=
          pow_le_pow_of_le_one hΦo.le hΦo_le (by omega)
        calc Φd ^ (2 * q - NonEmp.card) * Φo ^ (NonEmp.card + L.card)
            ≤ (max Φd Φo) ^ (2 * q - NonEmp.card) * (max Φd Φo) ^ NonEmp.card :=
              mul_le_mul (pow_le_pow_left₀ hΦd.le (le_max_left _ _) _)
                (hΦo_pow.trans (pow_le_pow_left₀ hΦo.le (le_max_right _ _) _))
                (by positivity) (by positivity)
          _ = (max Φd Φo) ^ (2 * q) := by rw [← pow_add, Nat.sub_add_cancel hs_le]
      have hsingle_le : Φd ^ (2 * q - NonEmp.card) * Φo ^ (NonEmp.card + L.card) ≤
          ∑ s : Fin (2 * q + 1), Φd ^ (2 * q - s.1) * Φo ^ (s.1 + L.card) :=
        Finset.single_le_sum
          (f := fun s : Fin (2 * q + 1) ↦ Φd ^ (2 * q - s.1) * Φo ^ (s.1 + L.card))
          (fun _ _ ↦ by positivity) (Finset.mem_univ ⟨NonEmp.card, by omega⟩)
      have hsum_fac :
          ∑ r : Fin (2 * q), (s_of r)⁻¹ ^ (2 * q) * ∫ X, ‖piece r (𝒜 r) X‖ ^ (2 * q) ∂P ≤
          (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) *
            (1 + ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
              Real.sqrt (P.real Ξᶜ)) := by
        calc ∑ r : Fin (2 * q), (s_of r)⁻¹ ^ (2 * q) * ∫ X, ‖piece r (𝒜 r) X‖ ^ (2 * q) ∂P
            ≤ ∑ _r : Fin (2 * q), (2 : ℝ) ^ (2 * q + 1) *
                (1 + ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ)) := Finset.sum_le_sum fun r _ ↦ hfactor_le r
          _ = (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) *
                (1 + ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
              ring
      refine hint_le.trans ?_
      refine (mul_le_mul_of_nonneg_left hsum_fac
        (Finset.prod_nonneg fun r _ ↦ (hs_pos r).le)).trans ?_
      rw [mul_add, mul_one, mul_add]
      have hterm1 : (∏ r : Fin (2 * q), s_of r) * ((2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1)) ≤
          (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) * C_R ^ (2 * q) *
            ∑ s : Fin (2 * q + 1), Φd ^ (2 * q - s.1) * Φo ^ (s.1 + L.card) := by
        have h := mul_le_mul_of_nonneg_right (hprod_s_le.trans
          (mul_le_mul_of_nonneg_left hsingle_le (by positivity)))
          (by positivity : 0 ≤ (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1))
        linarith
      have hterm2 : (∏ r : Fin (2 * q), s_of r) * ((2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) *
            (((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
              Real.sqrt (P.real Ξᶜ))) ≤
          (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) * C_R ^ (2 * q) *
            (((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
              Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
        have h := mul_le_mul_of_nonneg_right hprod_s_max
          (by positivity : 0 ≤ (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) *
            (((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
              Real.sqrt (P.real Ξᶜ)))
        linarith
      linarith
    let ChoicesFintype := (r : Fin (2 * q)) → {A : Finset (Fin p) // A ∈ (Lr r).powerset}
    have hprod_ae : ∀ᵐ X ∂P,
        (∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X)) =
          ∑ 𝒜 : ChoicesFintype, ∏ r : Fin (2 * q), piece r (𝒜 r).1 X := by
      filter_upwards [hae_row] with X hX
      have h1 (r : Fin (2 * q)) :
          (if r.1 < q then F (τ r) X else star (F (τ r) X)) =
            ∑ A : {A : Finset (Fin p) // A ∈ (Lr r).powerset}, piece r A.1 X := by
        rw [hmob r X (hX r)]
        exact (Finset.sum_coe_sort (Lr r).powerset (fun A ↦ piece r A X)).symm
      simp_rw [h1]; exact Fintype.prod_sum _
    rw [integral_congr_ae hprod_ae,
      integral_finsetSum _ fun 𝒜 _ ↦ hchoice_int (fun r ↦ (𝒜 r).1) (fun r ↦ (𝒜 r).2),
      Complex.re_sum]
    have hcard_choices : (Fintype.card ChoicesFintype : ℝ) ≤ (4 : ℝ) ^ (4 * q ^ 2) := by
      have h1 : Fintype.card ChoicesFintype = ∏ r : Fin (2 * q), (Lr r).powerset.card := by
        dsimp only [ChoicesFintype]
        rw [Fintype.card_pi]
        exact Finset.prod_congr rfl fun r _ ↦ Fintype.card_coe _
      have h2 : ∏ r : Fin (2 * q), (Lr r).powerset.card ≤ ∏ _r : Fin (2 * q), 2 ^ (2 * q) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun r _ ↦ ?_
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by omega)
          ((Finset.card_le_card (Finset.erase_subset _ _)).trans hL_card)
      have h3 : ∏ _r : Fin (2 * q), (2 : ℕ) ^ (2 * q) ≤ 4 ^ (4 * q ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
          show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      rw [h1]; exact_mod_cast h2.trans h3
    calc ∑ 𝒜 : ChoicesFintype, (∫ X, ∏ r : Fin (2 * q), piece r (𝒜 r).1 X ∂P).re
        ≤ ∑ _𝒜 : ChoicesFintype,
            (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) * C_R ^ (2 * q) *
              ((Finset.univ.sum fun s : Fin (2 * q + 1) ↦
                  Φd ^ (2 * q - s.1) * Φo ^ (s.1 + L.card)) +
                ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
          refine Finset.sum_le_sum fun 𝒜 _ ↦ ?_
          by_cases hcov : ∀ k ∈ L, ∃ r : Fin (2 * q), τ r ≠ k ∧ k ∈ (𝒜 r).1
          · exact hsurv_bound (fun r ↦ (𝒜 r).1) (fun r ↦ (𝒜 r).2) hcov
          · push Not at hcov
            rw [hvanish (fun r ↦ (𝒜 r).1) (fun r ↦ (𝒜 r).2) hcov, Complex.zero_re]
            positivity
      _ = (Fintype.card ChoicesFintype : ℝ) *
            ((2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) * C_R ^ (2 * q) *
              ((Finset.univ.sum fun s : Fin (2 * q + 1) ↦
                  Φd ^ (2 * q - s.1) * Φo ^ (s.1 + L.card)) +
                ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ (4 * q ^ 2) *
            ((2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) * C_R ^ (2 * q) *
              ((Finset.univ.sum fun s : Fin (2 * q + 1) ↦
                  Φd ^ (2 * q - s.1) * Φo ^ (s.1 + L.card)) +
                ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q))) :=
          mul_le_mul_of_nonneg_right hcard_choices (by positivity)
      _ = _ := by ring
  -- Step 5: Group tuples `τ` by `u = (lonely τ).card` and sum!
  change ∫ X : Fin p → Fin n → ℂ, ‖((p : ℝ) : ℂ)⁻¹ * ∑ i : Fin p, F i X‖ ^ (2 * q) ∂P ≤ _
  rw [hexpand]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hfib_sum : ∑ τ : Fin (2 * q) → Fin p,
      (∫ X, ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X) ∂P).re =
      ∑ u : Fin (2 * q + 1),
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin (2 * q) → Fin p ↦ (lonely τ).card = u.1),
          (∫ X, ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X) ∂P).re := by
    have hmap : ∀ τ ∈ (Finset.univ : Finset (Fin (2 * q) → Fin p)),
        (⟨(lonely τ).card, by
          have : (lonely τ).card ≤ 2 * q := by
            calc (lonely τ).card ≤ (Finset.univ.image τ).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ ≤ 2 * q := Finset.card_image_le.trans_eq (by simp)
          omega⟩ : Fin (2 * q + 1)) ∈ Finset.univ := fun _ _ ↦ Finset.mem_univ _
    have h := (Finset.sum_fiberwise_of_maps_to hmap
      (fun τ ↦ (∫ X, ∏ r : Fin (2 * q),
        if r.1 < q then F (τ r) X else star (F (τ r) X) ∂P).re)).symm
    rw [h]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext τ; simp [Fin.ext_iff]
  rw [hfib_sum, Finset.mul_sum]
  set K_fac : ℝ := (4 : ℝ) ^ (4 * q ^ 2) * (2 * q : ℝ) * (2 : ℝ) ^ (2 * q + 1) * C_R ^ (2 * q)
  have hu_bound (u : Fin (2 * q + 1)) :
      ((p : ℝ)⁻¹) ^ (2 * q) *
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin (2 * q) → Fin p ↦ (lonely τ).card = u.1),
          (∫ X, ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X) ∂P).re ≤
      (2 * q : ℝ) ^ (2 * q) * K_fac *
        ((2 * q + 1 : ℝ) * M_base ^ (2 * q) +
          ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
            Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
    have hcard_u :
        ((Finset.univ.filter (fun τ : Fin (2 * q) → Fin p ↦ (lonely τ).card = u.1)).card : ℝ) ≤
        (2 * q : ℝ) ^ (2 * q) * (p : ℝ) ^ (q + u.1 / 2) := by
      exact_mod_cast card_tuples_with_lonely_le (p := p) (u := u.1) hq
    have hp_pow_le :
        ((p : ℝ)⁻¹) ^ (2 * q) * (p : ℝ) ^ (q + u.1 / 2) ≤ (Real.sqrt p)⁻¹ ^ (2 * q - u.1) := by
      set sp := Real.sqrt p
      have hsq : (p : ℝ) = sp ^ 2 := (Real.sq_sqrt hp_pos.le).symm
      have hsqrt_pos : 0 < sp := Real.sqrt_pos.mpr hp_pos
      have hsqrt_ge1 : (1 : ℝ) ≤ sp := by
        dsimp only [sp]; rw [Real.le_sqrt (by norm_num) hp_pos.le]; norm_num; exact_mod_cast hp
      have h1 : sp ^ (2 * q - u.1) * (p : ℝ) ^ (q + u.1 / 2) ≤ (p : ℝ) ^ (2 * q) := by
        rw [hsq, ← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hsqrt_ge1 (by omega)
      rw [inv_pow, inv_pow, inv_mul_le_iff₀ (pow_pos hp_pos _),
        le_mul_inv_iff₀ (pow_pos hsqrt_pos _)]
      linarith [h1]
    have hp_pow_le1 : ((p : ℝ)⁻¹) ^ (2 * q) * (p : ℝ) ^ (q + u.1 / 2) ≤ 1 := by
      refine hp_pow_le.trans ?_
      have hinv_le1 : (Real.sqrt p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
        rw [Real.le_sqrt (by norm_num) hp_pos.le]; norm_num; exact_mod_cast hp)
      exact pow_le_one₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hinv_le1
    have hsum_tu :
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin (2 * q) → Fin p ↦ (lonely τ).card = u.1),
          (∫ X, ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X) ∂P).re ≤
        ((Finset.univ.filter (fun τ : Fin (2 * q) → Fin p ↦ (lonely τ).card = u.1)).card : ℝ) *
          (K_fac * (∑ s : Fin (2 * q + 1), Φd ^ (2 * q - s.1) * Φo ^ (s.1 + u.1)) +
            K_fac * ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
              Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
      calc _ ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : Fin (2 * q) → Fin p ↦ (lonely τ).card = u.1),
              (K_fac * (∑ s : Fin (2 * q + 1), Φd ^ (2 * q - s.1) * Φo ^ (s.1 + u.1)) +
                K_fac * ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
            refine Finset.sum_le_sum fun τ hτ ↦ ?_
            have hu_eq : (lonely τ).card = u.1 := (Finset.mem_filter.mp hτ).2
            simpa [K_fac, hu_eq] using htuple_bound τ
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hterm1 : (Real.sqrt p)⁻¹ ^ (2 * q - u.1) *
        ∑ s : Fin (2 * q + 1), Φd ^ (2 * q - s.1) * Φo ^ (s.1 + u.1) ≤
        (2 * q + 1 : ℝ) * M_base ^ (2 * q) := by
      rw [Finset.mul_sum]
      calc ∑ s : Fin (2 * q + 1),
              (Real.sqrt p)⁻¹ ^ (2 * q - u.1) * (Φd ^ (2 * q - s.1) * Φo ^ (s.1 + u.1))
          ≤ ∑ _s : Fin (2 * q + 1), M_base ^ (2 * q) := Finset.sum_le_sum fun s _ ↦ by
            rw [← mul_assoc]
            exact weighted_prod_pow_le hΦd.le hΦo.le (by omega) (by omega)
        _ = (2 * q + 1 : ℝ) * M_base ^ (2 * q) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    calc ((p : ℝ)⁻¹) ^ (2 * q) *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin (2 * q) → Fin p ↦ (lonely τ).card = u.1),
              (∫ X, ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X) ∂P).re
        ≤ ((p : ℝ)⁻¹) ^ (2 * q) * ((2 * q : ℝ) ^ (2 * q) * (p : ℝ) ^ (q + u.1 / 2)) *
            (K_fac * (∑ s : Fin (2 * q + 1), Φd ^ (2 * q - s.1) * Φo ^ (s.1 + u.1)) +
              K_fac * ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hsum_tu.trans (mul_le_mul_of_nonneg_right hcard_u
            (by positivity))) (by positivity)
      _ = (2 * q : ℝ) ^ (2 * q) * K_fac *
            ((((p : ℝ)⁻¹) ^ (2 * q) * (p : ℝ) ^ (q + u.1 / 2)) *
              (∑ s : Fin (2 * q + 1), Φd ^ (2 * q - s.1) * Φo ^ (s.1 + u.1)) +
              (((p : ℝ)⁻¹) ^ (2 * q) * (p : ℝ) ^ (q + u.1 / 2)) *
                (((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q))) := by ring
      _ ≤ (2 * q : ℝ) ^ (2 * q) * K_fac *
            ((2 * q + 1 : ℝ) * M_base ^ (2 * q) +
              ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact (mul_le_mul_of_nonneg_right hp_pow_le (by positivity)).trans hterm1
          · exact (mul_le_mul_of_nonneg_right hp_pow_le1 (by positivity)).trans_eq (one_mul _)
  calc ∑ u : Fin (2 * q + 1), ((p : ℝ)⁻¹) ^ (2 * q) *
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin (2 * q) → Fin p ↦ (lonely τ).card = u.1),
            (∫ X, ∏ r : Fin (2 * q), if r.1 < q then F (τ r) X else star (F (τ r) X) ∂P).re
      ≤ ∑ _u : Fin (2 * q + 1), (2 * q : ℝ) ^ (2 * q) * K_fac *
          ((2 * q + 1 : ℝ) * M_base ^ (2 * q) +
            ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
              Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) :=
        Finset.sum_le_sum fun u _ ↦ hu_bound u
    _ = (2 * q + 1 : ℝ) * (2 * q : ℝ) ^ (2 * q) * K_fac *
          ((2 * q + 1 : ℝ) * M_base ^ (2 * q) +
            ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
              Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 * q + 1 : ℝ) * (2 * q : ℝ) ^ (2 * q) * K_fac *
          ((2 * q + 1 : ℝ) * (M_base ^ (2 * q) +
            (4 * (2 : ℝ) ^ (2 * q) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
              Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q))) := by
        have h1le : (1 : ℝ) ≤ 2 * q + 1 := by linarith
        have h24 : (2 : ℝ) ^ (2 * q + 1) ≤ 4 * (2 : ℝ) ^ (2 * q) := by
          rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * q)]
        have htail_le : ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) ≤
            (4 * (2 : ℝ) ^ (2 * q) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) := by
          have hmin_pos : 0 < min Φd (Φo ^ (2 * q + 1)) := lt_min hΦd (pow_pos hΦo _)
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h24 hBmom) hmin_pos.le) (2 * q)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_add]
        refine add_le_add le_rfl ?_
        calc ((2 : ℝ) ^ (2 * q + 1) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)
            ≤ (4 * (2 : ℝ) ^ (2 * q) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htail_le (Real.sqrt_nonneg _))
                (by positivity)
          _ ≤ (2 * q + 1 : ℝ) *
                ((4 * (2 : ℝ) ^ (2 * q) * Bmom / min Φd (Φo ^ (2 * q + 1))) ^ (2 * q) *
                  Real.sqrt (P.real Ξᶜ) * (max Φd Φo) ^ (2 * q)) :=
              le_mul_of_one_le_left (by positivity) h1le
    _ = _ := by dsimp only [K_fac, C_R, R, M_base, P]; ring

end FluctuationAveraging

end ProbabilityTheory
