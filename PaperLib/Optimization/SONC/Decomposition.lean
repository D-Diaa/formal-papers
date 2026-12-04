module

public import PaperLib.Optimization.SONC.Circuit

import Mathlib.Analysis.MeanInequalities

/-!
# Cancellation-Free SONC Decompositions (Wang's Theorem)

This module proves Wang's cancellation-free representation theorem for sums of nonnegative circuit
polynomials (`Optimization.SONC.soncCone`), showing that every `f ∈ soncCone σ` admits a
decomposition into nonnegative circuits supported on `(T, β)` (`β ∈ negSupport f`,
`T ∈ circuitFamilies f β`) and nonnegative even-exponent monomials on `posEvenSupport f`, with no
cancellation among monomials and preserving every coefficient on `remainingPosEvenSupport f`.

## Main declarations

- `Optimization.SONC.mem_soncCone_iff_decomposition`: Wang's cancellation-free SONC decomposition
  theorem (`f ∈ soncCone σ` iff `f` decomposes over `negSupport f`, `circuitFamilies f β`, and
  `posEvenSupport f`, with `e α = f.coeff α` on `remainingPosEvenSupport f`).
- `Optimization.SONC.mem_soncCone_iff_remaining_decomposition`: reformulation separating the
  unattached positive even-exponent terms `remainingPosEvenSupport f`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Optimization.SONC

open MvPolynomial

section CancellationFreeDecomposition

variable {σ : Type*}

private structure MonoItem (σ : Type*) where
  α : σ →₀ ℕ
  c : ℝ
  even : EvenExponent α
  c_pos : 0 < c

private noncomputable def MonoItem.poly (m : MonoItem σ) : MvPolynomial σ ℝ :=
  C m.c * monomial m.α 1

private structure CircItem (σ : Type*) where
  T : Finset (σ →₀ ℕ)
  β : σ →₀ ℕ
  c : (σ →₀ ℕ) → ℝ
  d : ℝ
  hsupp : IsProperCircuitSupport T β
  hc : ∀ α ∈ T, 0 < c α
  hd : if EvenExponent β then 0 < d ∧ d ≤ circuitNumber c T β
    else d ≠ 0 ∧ |d| ≤ circuitNumber c T β

private noncomputable def CircItem.poly (q : CircItem σ) : MvPolynomial σ ℝ :=
  circuitPoly q.c q.T q.d q.β

private lemma CircItem.d_ne_zero (q : CircItem σ) : q.d ≠ 0 := by
  have h := q.hd; split_ifs at h; exacts [h.1.ne', h.1]

private lemma CircItem.abs_d_le (q : CircItem σ) : |q.d| ≤ circuitNumber q.c q.T q.β := by
  have h := q.hd; split_ifs at h
  · rw [abs_of_pos h.1]; exact h.2
  · exact h.2

private noncomputable def CircItem.scale (q : CircItem σ) {r : ℝ} (hr : 0 < r) : CircItem σ :=
  ⟨q.T, q.β, fun α ↦ r * q.c α, r * q.d, q.hsupp, fun α hα ↦ mul_pos hr (q.hc α hα), by
    have hnum := q.hsupp.1.circuitNumber_smul hr.le fun α hα ↦ (q.hc α hα).le
    have h := q.hd; split_ifs at h ⊢
    · exact ⟨mul_pos hr h.1, hnum ▸ mul_le_mul_of_nonneg_left h.2 hr.le⟩
    · exact ⟨mul_ne_zero hr.ne' h.1, by
        rw [hnum, abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left h.2 hr.le⟩⟩

private lemma CircItem.scale_poly (q : CircItem σ) {r : ℝ} (hr : 0 < r) :
    (q.scale hr).poly = r • q.poly := by simp [CircItem.poly, CircItem.scale, smul_circuitPoly]

private noncomputable def msOfFinset (S : Finset (σ →₀ ℕ)) (hSev : ∀ α ∈ S, EvenExponent α)
    (c : (σ →₀ ℕ) → ℝ) (hc : ∀ α ∈ S, 0 < c α) : List (MonoItem σ) :=
  let _ := Classical.decPred (· ∈ S)
  S.toList.map fun α ↦ if h : α ∈ S then ⟨α, c α, hSev α h, hc α h⟩
    else ⟨0, 1, evenExponent_zero, one_pos⟩

private lemma msOfFinset_mem (S : Finset (σ →₀ ℕ)) (hSev : ∀ α ∈ S, EvenExponent α)
    (c : (σ →₀ ℕ) → ℝ) (hc : ∀ α ∈ S, 0 < c α) {m : MonoItem σ}
    (hm : m ∈ msOfFinset S hSev c hc) : m.α ∈ S := by
  classical
  rcases List.mem_map.mp hm with ⟨α, hα, rfl⟩; simp [Finset.mem_toList.mp hα]

private lemma msOfFinset_sum (S : Finset (σ →₀ ℕ)) (hSev : ∀ α ∈ S, EvenExponent α)
    (c : (σ →₀ ℕ) → ℝ) (hc : ∀ α ∈ S, 0 < c α) :
    ((msOfFinset S hSev c hc).map MonoItem.poly).sum = ∑ α ∈ S, C (c α) * monomial α 1 := by
  classical
  have hmap : (msOfFinset S hSev c hc).map MonoItem.poly =
      S.toList.map (fun α ↦ C (c α) * monomial α 1) := by
    simp only [msOfFinset, List.map_map, Function.comp_def, List.map_inj_left]
    intro α hα; simp [MonoItem.poly, Finset.mem_toList.mp hα]
  rw [hmap, ← List.sum_toFinset _ S.nodup_toList]; simp

private lemma splitCircuitPoly_branch [DecidableEq σ] (S : Finset (σ →₀ ℕ)) (η : σ →₀ ℕ)
    (w' r : (σ →₀ ℕ) → ℝ) (hw'_nn : ∀ α ∈ S, 0 ≤ w' α) (hw'_sum : ∑ α ∈ S, w' α = 1)
    (hw'_vec : ∑ α ∈ S, w' α • expToReal α = expToReal η) {α0 : σ →₀ ℕ} (hw'0 : w' α0 = 0)
    (hr : ∀ α ∈ S, 0 < r α) {lam : ℝ} (hlam : 0 < lam) :
    let S' := S.filter (0 < w' ·); let c' := fun α ↦ lam * (r α * w' α)
    S' ⊆ S.erase α0 ∧ (∀ α ∈ S', 0 < c' α) ∧ (∀ α ∈ S', 0 < w' α) ∧
      ∑ α ∈ S', w' α = 1 ∧ ∑ α ∈ S', w' α • expToReal α = expToReal η ∧
      ∏ α ∈ S', r α ^ w' α = ∏ α ∈ S, r α ^ w' α ∧
      ∏ α ∈ S', (c' α / w' α) ^ w' α = lam * ∏ α ∈ S, r α ^ w' α ∧
      ∑ α ∈ S', C (c' α) * monomial α 1 = ∑ α ∈ S, C (c' α) * monomial α 1 := by
  classical
  intro S' c'
  have hz : ∀ α ∈ S, α ∉ S' → w' α = 0 := fun α hα hn ↦
    le_antisymm (by by_contra! h; exact hn (Finset.mem_filter.mpr ⟨hα, h⟩)) (hw'_nn α hα)
  have hsum : ∑ α ∈ S', w' α = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ S) (fun α hα hn ↦ hz α hα hn)).trans hw'_sum
  have hprod : ∏ α ∈ S', r α ^ w' α = ∏ α ∈ S, r α ^ w' α :=
    Finset.prod_subset (Finset.filter_subset _ S) fun α hα hn ↦ by rw [hz α hα hn, Real.rpow_zero]
  have hnum : ∏ α ∈ S', (c' α / w' α) ^ w' α = lam * ∏ α ∈ S, r α ^ w' α := by
    have hc : ∏ α ∈ S', (c' α / w' α) ^ w' α = ∏ α ∈ S', (lam ^ w' α * r α ^ w' α) :=
      Finset.prod_congr rfl fun α hα ↦ by
        rw [show c' α / w' α = lam * r α by
            dsimp only [c']; field_simp [(Finset.mem_filter.mp hα).2.ne'],
          Real.mul_rpow hlam.le (hr α (Finset.mem_filter.mp hα).1).le]
    rw [hc, Finset.prod_mul_distrib,
      ← Real.rpow_sum_of_nonneg hlam.le (fun α hα ↦ (Finset.mem_filter.mp hα).2.le),
      hsum, Real.rpow_one, hprod]
  exact ⟨fun α hα ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
        linarith [heq ▸ (Finset.mem_filter.mp hα).2, hw'0], (Finset.mem_filter.mp hα).1⟩,
    fun α hα ↦ mul_pos hlam (mul_pos (hr α (Finset.mem_filter.mp hα).1)
      (Finset.mem_filter.mp hα).2), fun _ hα ↦ (Finset.mem_filter.mp hα).2, hsum,
    (Finset.sum_subset (Finset.filter_subset _ S) fun α hα hn ↦ by simp [hz α hα hn]).trans
      hw'_vec, hprod, hnum,
    Finset.sum_subset (Finset.filter_subset _ S) fun α hα hn ↦ by simp [c', hz α hα hn]⟩

private lemma splitCircuitPoly_aux (n : ℕ) (S : Finset (σ →₀ ℕ)) (hn : S.card ≤ n)
    (hSev : ∀ α ∈ S, EvenExponent α) (η : σ →₀ ℕ) (hη : η ∉ S)
    (c w : (σ →₀ ℕ) → ℝ) (hc : ∀ α ∈ S, 0 < c α) (hw : ∀ α ∈ S, 0 < w α)
    (hw1 : ∑ α ∈ S, w α = 1) (hwη : ∑ α ∈ S, w α • expToReal α = expToReal η)
    (e : ℝ) (he : if EvenExponent η then 0 < e ∧ e ≤ ∏ α ∈ S, (c α / w α) ^ w α
      else e ≠ 0 ∧ |e| ≤ ∏ α ∈ S, (c α / w α) ^ w α) :
    ∃ qs : List (CircItem σ),
      (∀ q ∈ qs, q.β = η ∧ q.T ⊆ S) ∧ (qs.map CircItem.poly).sum = circuitPoly c S e η := by
  classical
  induction n using Nat.strong_induction_on generalizing S c w e with
  | ind n ih =>
    by_cases haff : AffineIndependent ℝ (fun α : S ↦ expToReal α.1)
    · have hsupp : IsProperCircuitSupport S η := ⟨⟨⟨hSev, haff⟩, w, hw, hw1, hwη⟩, hη⟩
      have hnum : circuitNumber c S η = ∏ α ∈ S, (c α / w α) ^ w α := Finset.prod_congr rfl fun α
        hα ↦ by rw [hsupp.1.eq_circuitWeights_of_affineCombination hw1 hwη hα]
      exact ⟨[⟨S, η, c, e, hsupp, hc, hnum ▸ he⟩], by simp, by simp [CircItem.poly]⟩
    · rw [affineIndependent_iff] at haff; push Not at haff
      obtain ⟨s₀, w₀, hw₀_sum, hw₀_vec, x₀, hx₀, hx₀ne⟩ := haff
      let g₀ : (σ →₀ ℕ) → ℝ := fun α ↦ ∑ x ∈ s₀, if x.1 = α then w₀ x else 0
      have hg₀_s : ∑ α ∈ S, g₀ α = 0 := by
        simp only [g₀]; rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun x _ ↦ by simp [x.2]).trans hw₀_sum
      have hg₀_v : ∑ α ∈ S, g₀ α • expToReal α = 0 := by
        simp only [g₀, Finset.sum_smul]; rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun x _ ↦ by simp [ite_smul, x.2]).trans hw₀_vec
      have hg₀_x₀ : g₀ x₀.1 = w₀ x₀ := by
        simp only [g₀]; rw [Finset.sum_eq_single x₀]
        exacts [by simp, fun x _ hxne ↦ by simp [Subtype.ext_iff.ne.mp hxne], fun h ↦ absurd hx₀ h]
      let g : (σ →₀ ℕ) → ℝ := fun α ↦ (if 0 < g₀ x₀.1 then 1 else -1) * g₀ α
      have hg_s : ∑ α ∈ S, g α = 0 := by simp [g, hg₀_s]
      have hg_v : ∑ α ∈ S, g α • expToReal α = 0 := by simp [g, hg₀_v]
      have hpos : ∃ α ∈ S, 0 < g α := ⟨x₀.1, x₀.2, by
        dsimp only [g]; rw [hg₀_x₀]; split_ifs with h0
        exacts [by simpa using h0, by linarith [lt_of_le_of_ne (not_lt.mp h0) hx₀ne]]⟩
      have hneg : ∃ α ∈ S, g α < 0 := by
        by_contra! hnn; obtain ⟨αp, hS, _⟩ := hpos; linarith [Finset.single_le_sum hnn hS]
      obtain ⟨αp, hαp_m, hαp_min⟩ := Finset.exists_min_image (S.filter (0 < g ·))
        (fun α ↦ w α / g α) (let ⟨α, hS, hp⟩ := hpos; ⟨α, Finset.mem_filter.mpr ⟨hS, hp⟩⟩)
      obtain ⟨αm, hαm_m, hαm_min⟩ := Finset.exists_min_image (S.filter (g · < 0))
        (fun α ↦ w α / (-g α)) (let ⟨α, hS, hn⟩ := hneg; ⟨α, Finset.mem_filter.mpr ⟨hS, hn⟩⟩)
      rw [Finset.mem_filter] at hαp_m hαm_m
      let tp := w αp / g αp; let tm := w αm / (-g αm)
      have htp : 0 < tp := div_pos (hw αp hαp_m.1) hαp_m.2
      have htm : 0 < tm := div_pos (hw αm hαm_m.1) (neg_pos.mpr hαm_m.2)
      let w₁ : (σ →₀ ℕ) → ℝ := fun α ↦ w α - tp * g α
      let w₂ : (σ →₀ ℕ) → ℝ := fun α ↦ w α + tm * g α
      have hw₁_nn : ∀ α ∈ S, 0 ≤ w₁ α := fun α hαS ↦ by
        by_cases h : 0 < g α
        · have := (le_div_iff₀ h).mp (hαp_min α (Finset.mem_filter.mpr ⟨hαS, h⟩))
          dsimp only [w₁]; linarith
        · have := mul_nonpos_of_nonneg_of_nonpos htp.le (not_lt.mp h)
          have := hw α hαS; dsimp only [w₁]; linarith
      have hw₂_nn : ∀ α ∈ S, 0 ≤ w₂ α := fun α hαS ↦ by
        by_cases h : g α < 0
        · have := (le_div_iff₀ (neg_pos.mpr h)).mp (hαm_min α (Finset.mem_filter.mpr ⟨hαS, h⟩))
          have hmul : -tm * g α ≤ w α := by dsimp only [tm]; linarith
          dsimp only [w₂]; linarith
        · have := mul_nonneg htm.le (not_lt.mp h); have := hw α hαS; dsimp only [w₂]; linarith
      let θ := tp / (tp + tm); have hden : 0 < tp + tm := add_pos htp htm
      have hθ : 0 < θ := div_pos htp hden
      have h1mθ : 1 - θ = tm / (tp + tm) := by dsimp only [θ]; field_simp; ring
      have h1mθ_p : 0 < 1 - θ := by rw [h1mθ]; exact div_pos htm hden
      have hw_c : ∀ α, (1 - θ) * w₁ α + θ * w₂ α = w α := fun α ↦ by
        dsimp only [w₁, w₂]; rw [h1mθ]; dsimp only [θ]; field_simp; ring
      let r : (σ →₀ ℕ) → ℝ := fun α ↦ c α / w α
      have hr_p : ∀ α ∈ S, 0 < r α := fun α hα ↦ div_pos (hc α hα) (hw α hα)
      obtain ⟨hS₁_sub, hc₁, hw₁', hS₁_s, hS₁_v, hΘ₁_eq, hnum₁, hc₁_ext⟩ :=
        splitCircuitPoly_branch S η w₁ r hw₁_nn
          (by simp [w₁, Finset.sum_sub_distrib, ← Finset.mul_sum, hg_s, hw1])
          (by simp [w₁, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hg_v, hwη])
          (by dsimp only [w₁, tp]; rw [div_mul_cancel₀ _ hαp_m.2.ne', sub_self]) hr_p h1mθ_p
      obtain ⟨hS₂_sub, hc₂, hw₂', hS₂_s, hS₂_v, hΘ₂_eq, hnum₂, hc₂_ext⟩ :=
        splitCircuitPoly_branch S η w₂ r hw₂_nn
          (by simp [w₂, Finset.sum_add_distrib, ← Finset.mul_sum, hg_s, hw1])
          (by simp [w₂, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hg_v, hwη])
          (by dsimp only [w₂, tm]
              rw [div_neg, neg_mul, div_mul_cancel₀ _ hαm_m.2.ne, add_neg_cancel]) hr_p hθ
      let S₁ := S.filter (0 < w₁ ·); let S₂ := S.filter (0 < w₂ ·)
      let c₁ : (σ →₀ ℕ) → ℝ := fun α ↦ (1 - θ) * (r α * w₁ α)
      let c₂ : (σ →₀ ℕ) → ℝ := fun α ↦ θ * (r α * w₂ α)
      let Θ₁ := ∏ α ∈ S₁, r α ^ w₁ α; let Θ₂ := ∏ α ∈ S₂, r α ^ w₂ α
      have hΘ₁ : 0 < Θ₁ := Finset.prod_pos fun α hα ↦
        Real.rpow_pos_of_pos (hr_p α (Finset.mem_filter.mp hα).1) _
      have hΘ₂ : 0 < Θ₂ := Finset.prod_pos fun α hα ↦
        Real.rpow_pos_of_pos (hr_p α (Finset.mem_filter.mp hα).1) _
      have hΘ_le : ∏ α ∈ S, r α ^ w α ≤ (1 - θ) * Θ₁ + θ * Θ₂ := by
        have hΘ_eq : ∏ α ∈ S, r α ^ w α = Θ₁ ^ (1 - θ) * Θ₂ ^ θ := by
          dsimp only [Θ₁, Θ₂, S₁, S₂]; rw [hΘ₁_eq, hΘ₂_eq,
            ← Real.finsetProd_rpow _ _ (fun α hα ↦ Real.rpow_nonneg (hr_p α hα).le _),
            ← Real.finsetProd_rpow _ _ (fun α hα ↦ Real.rpow_nonneg (hr_p α hα).le _),
            ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun α hα ↦ by
            rw [← Real.rpow_mul (hr_p α hα).le, ← Real.rpow_mul (hr_p α hα).le,
              ← Real.rpow_add (hr_p α hα)]; congr 1; linarith [hw_c α]
        rw [hΘ_eq]
        exact Real.geom_mean_le_arith_mean2_weighted h1mθ_p.le hθ.le hΘ₁.le hΘ₂.le (by ring)
      let M := (1 - θ) * Θ₁ + θ * Θ₂
      have hM : 0 < M := add_pos (mul_pos h1mθ_p hΘ₁) (mul_pos hθ hΘ₂)
      let e₁ := e * ((1 - θ) * Θ₁ / M); let e₂ := e * (θ * Θ₂ / M)
      have hbound : ∀ {lamΘ : ℝ}, 0 < lamΘ →
          (if EvenExponent η then 0 < e ∧ e ≤ M else e ≠ 0 ∧ |e| ≤ M) →
          (if EvenExponent η then 0 < e * (lamΘ / M) ∧ e * (lamΘ / M) ≤ lamΘ
           else e * (lamΘ / M) ≠ 0 ∧ |e * (lamΘ / M)| ≤ lamΘ) := fun {lamΘ} hlamΘ hM_b ↦ by
        have hr := div_pos hlamΘ hM; split_ifs at hM_b ⊢
        · exact ⟨mul_pos hM_b.1 hr, by
            have := mul_le_mul_of_nonneg_right hM_b.2 hr.le; rwa [mul_div_cancel₀ _ hM.ne'] at this⟩
        · exact ⟨mul_ne_zero hM_b.1 hr.ne', by
            rw [abs_mul, abs_of_pos hr]
            have := mul_le_mul_of_nonneg_right hM_b.2 hr.le; rwa [mul_div_cancel₀ _ hM.ne'] at this⟩
      have heM : if EvenExponent η then 0 < e ∧ e ≤ M else e ≠ 0 ∧ |e| ≤ M := by
        split_ifs at he ⊢ <;> exact ⟨he.1, he.2.trans hΘ_le⟩
      have hn1_lt : n - 1 < n := by have := Finset.card_pos.mpr ⟨αp, hαp_m.1⟩; omega
      obtain ⟨qs₁, hqs₁_sub, hqs₁_sum⟩ := ih (n - 1) hn1_lt S₁
        ((Finset.card_le_card hS₁_sub).trans
          (by have := Finset.card_erase_lt_of_mem hαp_m.1; omega))
        (fun α hα ↦ hSev α (Finset.mem_filter.mp hα).1) (fun h ↦ hη (Finset.mem_filter.mp h).1)
        c₁ w₁ hc₁ hw₁' hS₁_s hS₁_v e₁
        (by dsimp only [S₁, c₁] at *; rw [hnum₁, ← hΘ₁_eq]; exact hbound (mul_pos h1mθ_p hΘ₁) heM)
      obtain ⟨qs₂, hqs₂_sub, hqs₂_sum⟩ := ih (n - 1) hn1_lt S₂
        ((Finset.card_le_card hS₂_sub).trans
          (by have := Finset.card_erase_lt_of_mem hαm_m.1; omega))
        (fun α hα ↦ hSev α (Finset.mem_filter.mp hα).1) (fun h ↦ hη (Finset.mem_filter.mp h).1)
        c₂ w₂ hc₂ hw₂' hS₂_s hS₂_v e₂
        (by dsimp only [S₂, c₂] at *; rw [hnum₂, ← hΘ₂_eq]; exact hbound (mul_pos hθ hΘ₂) heM)
      refine ⟨qs₁ ++ qs₂, fun q hq ↦ (List.mem_append.mp hq).elim
        (fun hq ↦ ⟨(hqs₁_sub q hq).1, (hqs₁_sub q hq).2.trans (Finset.filter_subset _ S)⟩)
        (fun hq ↦ ⟨(hqs₂_sub q hq).1, (hqs₂_sub q hq).2.trans (Finset.filter_subset _ S)⟩), ?_⟩
      rw [List.map_append, List.sum_append, hqs₁_sum, hqs₂_sum, circuitPoly_def, circuitPoly_def,
        circuitPoly_def]; dsimp only [S₁, S₂, c₁, c₂]; rw [hc₁_ext, hc₂_ext]
      have hsum_c : ∑ α ∈ S, C (c₁ α) * monomial α 1 + ∑ α ∈ S, C (c₂ α) * monomial α 1 =
          ∑ α ∈ S, C (c α) * monomial α 1 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [← add_mul, ← C_add]; congr 2; dsimp only [c₁, c₂, r]
        rw [show (1 - θ) * (c α / w α * w₁ α) + θ * (c α / w α * w₂ α) =
            c α / w α * ((1 - θ) * w₁ α + θ * w₂ α) by ring,
          hw_c α, div_mul_cancel₀ _ (hw α hα).ne']
      calc (∑ α ∈ S, C (c₁ α) * monomial α 1 - C e₁ * monomial η 1) +
            (∑ α ∈ S, C (c₂ α) * monomial α 1 - C e₂ * monomial η 1)
          = (∑ α ∈ S, C (c₁ α) * monomial α 1 + ∑ α ∈ S, C (c₂ α) * monomial α 1) -
              (C e₁ + C e₂) * monomial η 1 := by ring
        _ = ∑ α ∈ S, C (c α) * monomial α 1 - C e * monomial η 1 := by
            rw [hsum_c, ← C_add, show e₁ + e₂ = e by dsimp only [e₁, e₂, M]; field_simp]

private lemma splitCircuitPolyOfNonneg (S : Finset (σ →₀ ℕ))
    (hSev : ∀ α ∈ S, EvenExponent α) (η : σ →₀ ℕ) (hη : η ∉ S)
    (c w : (σ →₀ ℕ) → ℝ) (hc : ∀ α ∈ S, 0 < c α) (hw : ∀ α ∈ S, 0 ≤ w α)
    (hw1 : ∑ α ∈ S, w α = 1) (hwη : ∑ α ∈ S, w α • expToReal α = expToReal η)
    (e : ℝ) (he : if EvenExponent η then 0 < e ∧ e ≤ ∏ α ∈ S, (c α / w α) ^ w α
      else e ≠ 0 ∧ |e| ≤ ∏ α ∈ S, (c α / w α) ^ w α) :
    ∃ (ms : List (MonoItem σ)) (qs : List (CircItem σ)),
      (∀ q ∈ qs, q.β = η ∧ q.T ⊆ S) ∧ (∀ m ∈ ms, m.α ∈ S) ∧
      (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum = circuitPoly c S e η := by
  classical
  let S' := S.filter (0 < w ·); let S0 := S.filter (¬0 < w ·)
  have hw0 : ∀ α ∈ S, α ∉ S' → w α = 0 := fun α hα hn ↦
    le_antisymm (by by_contra! h; exact hn (Finset.mem_filter.mpr ⟨hα, h⟩)) (hw α hα)
  have hprod : ∏ α ∈ S', (c α / w α) ^ w α = ∏ α ∈ S, (c α / w α) ^ w α :=
    Finset.prod_subset (Finset.filter_subset _ S) fun α hα hn ↦ by rw [hw0 α hα hn, Real.rpow_zero]
  obtain ⟨qs, hqs_sub, hqs_sum⟩ := splitCircuitPoly_aux S'.card S' le_rfl
    (fun α hα ↦ hSev α (Finset.mem_filter.mp hα).1) η (fun h ↦ hη (Finset.mem_filter.mp h).1)
    c w (fun α hα ↦ hc α (Finset.mem_filter.mp hα).1) (fun α hα ↦ (Finset.mem_filter.mp hα).2)
    ((Finset.sum_subset (Finset.filter_subset _ S) (fun α hα hn ↦ hw0 α hα hn)).trans hw1)
    ((Finset.sum_subset (Finset.filter_subset _ S) fun α hα hn ↦ by
      simp [hw0 α hα hn]).trans hwη) e (hprod.symm ▸ he)
  let ms := msOfFinset S0 (fun α hα ↦ hSev α (Finset.mem_filter.mp hα).1) c
    (fun α hα ↦ hc α (Finset.mem_filter.mp hα).1)
  refine ⟨ms, qs, fun q hq ↦ ⟨(hqs_sub q hq).1, (hqs_sub q hq).2.trans (Finset.filter_subset _ S)⟩,
    fun m hm ↦ (Finset.mem_filter.mp (msOfFinset_mem _ _ _ _ hm)).1, ?_⟩
  rw [msOfFinset_sum, hqs_sum, circuitPoly_def, circuitPoly_def]
  have hpart : ∑ α ∈ S', C (c α) * monomial α 1 + ∑ α ∈ S0, C (c α) * monomial α 1 =
      ∑ α ∈ S, C (c α) * monomial α 1 := by
    rw [add_comm]; exact Finset.sum_filter_not_add_sum_filter S (0 < w ·) _
  linear_combination hpart

private def takeFirst {α : Type*} (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | x :: xs => if p x then some (x, xs)
    else match takeFirst p xs with
      | none => none
      | some (y, ys) => some (y, x :: ys)

private lemma takeFirst_none {α : Type*} {p : α → Bool} {xs : List α}
    (h : takeFirst p xs = none) {x : α} (hx : x ∈ xs) : p x = false := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    simp only [takeFirst] at h; by_cases ha : p a; · simp [ha] at h
    · rw [Bool.not_eq_true] at ha; rcases h' : takeFirst p as with _ | ⟨y', ys'⟩
      · exact (List.mem_cons.mp hx).elim (· ▸ ha) (ih h')
      · simp [ha, h'] at h

private lemma takeFirst_some {α : Type*} {p : α → Bool} {xs ys : List α} {y : α}
    (h : takeFirst p xs = some (y, ys)) :
    y ∈ xs ∧ p y = true ∧ (∀ z ∈ ys, z ∈ xs) ∧
      (∀ (f : α → MvPolynomial σ ℝ), (xs.map f).sum = f y + (ys.map f).sum) ∧
      (∀ g : α → Bool, xs.countP g = (if g y then 1 else 0) + ys.countP g) := by
  induction xs generalizing ys with
  | nil => simp [takeFirst] at h
  | cons a as ih =>
    simp only [takeFirst] at h; by_cases ha : p a
    · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨List.mem_cons_self, ha, fun _ hz ↦ List.mem_cons_of_mem _ hz, fun _ ↦ by simp,
        fun g ↦ by rw [List.countP_cons]; split_ifs <;> simp [Nat.add_comm]⟩
    · rw [Bool.not_eq_true] at ha; rcases h' : takeFirst p as with _ | ⟨y', ys'⟩
      · simp [ha, h'] at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, h', Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, hy'⟩ := h; subst hy'; obtain ⟨hymem, hpy, hmem, hsum, hcnt⟩ := ih h'
        refine ⟨List.mem_cons_of_mem _ hymem, hpy,
          fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ List.mem_cons_self)
            (fun h ↦ List.mem_cons_of_mem _ (hmem z h)), fun f ↦ by simp [hsum f]; ring,
          fun g ↦ by rw [List.countP_cons, List.countP_cons, hcnt g]; split_ifs <;> omega⟩

private noncomputable def posCoeff [DecidableEq σ] (ms : List (MonoItem σ))
    (qs : List (CircItem σ)) (γ : σ →₀ ℕ) : ℝ :=
  (ms.map fun m ↦ if m.α = γ then m.c else 0).sum +
    (qs.map fun q ↦ if γ ∈ q.T then q.c γ else 0).sum

private noncomputable def negCoeff [DecidableEq σ] (qs : List (CircItem σ)) (γ : σ →₀ ℕ) : ℝ :=
  (qs.map fun q ↦ if q.β = γ then q.d else 0).sum

private noncomputable def posCount [DecidableEq σ] (ms : List (MonoItem σ))
    (qs : List (CircItem σ)) (γ : σ →₀ ℕ) : ℕ :=
  (ms.countP fun m ↦ decide (m.α = γ)) + (qs.countP fun q ↦ decide (γ ∈ q.T))

private noncomputable def negCount [DecidableEq σ] (qs : List (CircItem σ)) (γ : σ →₀ ℕ) : ℕ :=
  qs.countP fun q ↦ decide (q.β = γ)

private lemma posCount_append [DecidableEq σ] (ms₁ ms₂ : List (MonoItem σ))
    (qs₁ qs₂ : List (CircItem σ)) (γ : σ →₀ ℕ) :
    posCount (ms₁ ++ ms₂) (qs₁ ++ qs₂) γ = posCount ms₁ qs₁ γ + posCount ms₂ qs₂ γ := by
  simp only [posCount, List.countP_append]; omega

private lemma negCount_append [DecidableEq σ] (qs₁ qs₂ : List (CircItem σ)) (γ : σ →₀ ℕ) :
    negCount (qs₁ ++ qs₂) γ = negCount qs₁ γ + negCount qs₂ γ := List.countP_append ..

private lemma mvpoly_coeff_add (p q : MvPolynomial σ ℝ) (γ : σ →₀ ℕ) :
    (p + q).coeff γ = p.coeff γ + q.coeff γ := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma msPoly_coeff [DecidableEq σ] (ms : List (MonoItem σ)) (γ : σ →₀ ℕ) :
    (ms.map MonoItem.poly).sum.coeff γ = (ms.map fun m ↦ if m.α = γ then m.c else 0).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, mvpoly_coeff_add, MonoItem.poly, C_mul_monomial,
      mul_one] at ih ⊢; rw [ih, coeff_monomial]

private lemma finsetSum_monomial_coeff [DecidableEq σ] (S : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℝ) (γ : σ →₀ ℕ) :
    (∑ α ∈ S, C (c α) * monomial α (1 : ℝ)).coeff γ = if γ ∈ S then c γ else 0 := by
  rw [coeff_sum]; split_ifs with hγ
  · rw [Finset.sum_eq_single γ (fun α _ hne ↦ by simp [C_mul_monomial, hne])
      (fun h ↦ absurd hγ h), C_mul_monomial, mul_one, coeff_monomial,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact Finset.sum_eq_zero fun α hα ↦ by
      have hne : α ≠ γ := fun h ↦ hγ (h ▸ hα); simp [C_mul_monomial, hne]

private lemma coeff_state [DecidableEq σ] (ms : List (MonoItem σ)) (qs : List (CircItem σ))
    (γ : σ →₀ ℕ) :
    ((ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum).coeff γ =
      posCoeff ms qs γ - negCoeff qs γ := by
  have hq : (qs.map CircItem.poly).sum.coeff γ =
      (qs.map fun q ↦ if γ ∈ q.T then q.c γ else 0).sum - negCoeff qs γ := by
    induction qs with
    | nil => simp [negCoeff]
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, mvpoly_coeff_add]
      have hqc : q.poly.coeff γ =
          (if γ ∈ q.T then q.c γ else 0) - (if q.β = γ then q.d else 0) := by
        by_cases hT : γ ∈ q.T
        · have hne : q.β ≠ γ := fun h ↦ q.hsupp.2 (h ▸ hT)
          simp [CircItem.poly, hT, hne, coeff_circuitPoly_mem_of_notMem _ _ q.hsupp.2 hT]
        · by_cases hβ : q.β = γ
          · subst hβ; simp [CircItem.poly, hT, coeff_circuitPoly_self_of_notMem _ _ q.hsupp.2]
          · simp [CircItem.poly, hT, hβ, coeff_circuitPoly_of_notMem _ _ _ _ hT (Ne.symm hβ)]
      rw [ih, hqc]; simp only [negCoeff, List.map_cons, List.sum_cons]; ring
  rw [mvpoly_coeff_add, msPoly_coeff, hq, posCoeff]; ring

private lemma posCount_eq_zero_iff [DecidableEq σ] {ms : List (MonoItem σ)}
    {qs : List (CircItem σ)} {γ : σ →₀ ℕ} :
    posCount ms qs γ = 0 ↔ (∀ m ∈ ms, m.α ≠ γ) ∧ (∀ q ∈ qs, γ ∉ q.T) := by
  simp [posCount, List.countP_eq_zero]

private lemma negCount_eq_zero_iff [DecidableEq σ] {qs : List (CircItem σ)} {γ : σ →₀ ℕ} :
    negCount qs γ = 0 ↔ ∀ q ∈ qs, q.β ≠ γ := by simp [negCount, List.countP_eq_zero]

private lemma posCoeff_eq_zero_of_count [DecidableEq σ] {ms : List (MonoItem σ)}
    {qs : List (CircItem σ)} {γ : σ →₀ ℕ} (h : posCount ms qs γ = 0) :
    posCoeff ms qs γ = 0 := by
  obtain ⟨hm, hq⟩ := posCount_eq_zero_iff.mp h; simp only [posCoeff]
  rw [List.sum_eq_zero fun x hx ↦ by rcases List.mem_map.mp hx with ⟨m, hm', rfl⟩; simp [hm m hm'],
    List.sum_eq_zero fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, hq', rfl⟩; simp [hq q hq'],
    add_zero]

private lemma negCoeff_eq_zero_of_count [DecidableEq σ] {qs : List (CircItem σ)} {γ : σ →₀ ℕ}
    (h : negCount qs γ = 0) : negCoeff qs γ = 0 :=
  List.sum_eq_zero fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨q, hq', rfl⟩; simp [negCount_eq_zero_iff.mp h q hq']

private lemma rpow_mul_rpow_le_sum_rpow {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hs : 0 < p₁ + p₂) :
    a₁ ^ p₁ * a₂ ^ p₂ ≤ ((p₁ * a₁ + p₂ * a₂) / (p₁ + p₂)) ^ (p₁ + p₂) := by
  have ham := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hp₁ hs.le) (div_nonneg hp₂ hs.le)
    ha₁.le ha₂.le (by field_simp)
  have hr := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ha₁.le _) (Real.rpow_nonneg ha₂.le _))
    ham hs.le
  rw [Real.mul_rpow (Real.rpow_nonneg ha₁.le _) (Real.rpow_nonneg ha₂.le _),
    ← Real.rpow_mul ha₁.le, ← Real.rpow_mul ha₂.le, div_mul_cancel₀ _ hs.ne',
    div_mul_cancel₀ _ hs.ne'] at hr
  simpa [div_mul_eq_mul_div, ← add_div] using hr

private lemma emitCircuitOrSplit (S : Finset (σ →₀ ℕ))
    (hSev : ∀ α ∈ S, EvenExponent α) (β : σ →₀ ℕ) (c w : (σ →₀ ℕ) → ℝ)
    (hc : ∀ α ∈ S, 0 < c α) (hw : ∀ α ∈ S, 0 ≤ w α) (hw1 : ∑ α ∈ S, w α = 1)
    (hwβ : ∑ α ∈ S, w α • expToReal α = expToReal β) (d : ℝ)
    (hd : if EvenExponent β then 0 < d ∧ d ≤ ∏ α ∈ S, (c α / w α) ^ w α
      else d ≠ 0 ∧ |d| ≤ ∏ α ∈ S, (c α / w α) ^ w α) :
    ∃ (ms : List (MonoItem σ)) (qs : List (CircItem σ)),
      (∀ q ∈ qs, q.β = β ∧ q.T ⊆ S) ∧ (∀ m ∈ ms, m.α ∈ S) ∧
      (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum = circuitPoly c S d β := by
  classical
  by_cases hβ : β ∉ S
  · exact splitCircuitPolyOfNonneg S hSev β hβ c w hc hw hw1 hwβ d hd
  · rw [not_not] at hβ; have hβev := hSev β hβ
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hβev hn)] at hd
    by_cases hdc : d ≤ c β
    · let ms₁ := msOfFinset (S.erase β) (fun α h ↦ hSev α (Finset.erase_subset _ _ h))
        c (fun α h ↦ hc α (Finset.erase_subset _ _ h))
      let ms₂ : List (MonoItem σ) :=
        if h : d < c β then [⟨β, c β - d, hβev, sub_pos.mpr h⟩] else []
      refine ⟨ms₁ ++ ms₂, [], fun _ h ↦ by simp at h, fun m hm ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hm with hm | hm
        · exact Finset.erase_subset _ _ (msOfFinset_mem _ _ _ _ hm)
        · dsimp only [ms₂] at hm; split_ifs at hm
          · simp only [List.mem_singleton] at hm; subst hm; exact hβ
          · simp at hm
      · rw [List.map_nil, List.sum_nil, add_zero, List.map_append, List.sum_append,
          msOfFinset_sum, circuitPoly_def]
        have hpart := (Finset.add_sum_erase S (fun α ↦ C (c α) * monomial α 1) hβ).symm
        by_cases hlt : d < c β
        · simp only [ms₂, hlt, ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, MonoItem.poly]; rw [hpart, C_sub]; ring
        · simp only [ms₂, hlt, ↓reduceDIte, List.map_nil, List.sum_nil, add_zero]
          rw [hpart, le_antisymm hdc (not_lt.mp hlt)]; ring
    · rw [not_le] at hdc
      have hwβ_lt : w β < 1 := by
        by_contra! hle
        have hnn : 0 ≤ ∑ α ∈ S.erase β, w α :=
          Finset.sum_nonneg fun α h ↦ hw α (Finset.erase_subset _ _ h)
        have hrem0 : ∑ α ∈ S.erase β, w α = 0 := by linarith [Finset.add_sum_erase S w hβ, hw1]
        have hw0 : ∀ α ∈ S.erase β, w α = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun α hα ↦ hw α (Finset.erase_subset _ _ hα)).mp hrem0
        have hwβ1 : w β = 1 := by linarith [Finset.add_sum_erase S w hβ, hrem0]
        have hprod1 : ∏ α ∈ S, (c α / w α) ^ w α = c β := by
          rw [← Finset.mul_prod_erase S _ hβ, hwβ1, div_one, Real.rpow_one,
            Finset.prod_eq_one (fun α hα ↦ by rw [hw0 α hα, Real.rpow_zero]), mul_one]
        linarith [hd.2, hprod1]
      have h1mw_pos : 0 < 1 - w β := sub_pos.mpr hwβ_lt
      let S' := S.erase β; let w' : (σ →₀ ℕ) → ℝ := fun α ↦ w α / (1 - w β)
      have hw'1 : ∑ α ∈ S', w' α = 1 := by
        rw [← Finset.sum_div, show ∑ α ∈ S', w α = 1 - w β by
          linarith [Finset.add_sum_erase S w hβ, hw1], div_self h1mw_pos.ne']
      have hw'β : ∑ α ∈ S', w' α • expToReal α = expToReal β := by
        apply smul_right_injective (σ → ℝ) h1mw_pos.ne'; dsimp only; rw [Finset.smul_sum]
        have hlhs : ∑ α ∈ S', (1 - w β) • (w' α • expToReal α) =
            ∑ α ∈ S', w α • expToReal α := Finset.sum_congr rfl fun α _ ↦ by
          rw [smul_smul, show (1 - w β) * w' α = w α by dsimp only [w']; field_simp [h1mw_pos.ne']]
        rw [hlhs, show ∑ α ∈ S', w α • expToReal α = expToReal β - w β • expToReal β by
          rw [eq_sub_iff_add_eq', Finset.add_sum_erase S (fun α ↦ w α • expToReal α) hβ, hwβ],
          sub_smul, one_smul]
      let R := ∏ α ∈ S', (c α / w α) ^ w' α
      have hterm_pos : ∀ α ∈ S', 0 < (c α / w α) ^ w' α := fun α hα ↦ by
        rcases (hw α (Finset.erase_subset _ _ hα)).eq_or_lt with h0 | hp
        · simp [w', ← h0]
        · exact Real.rpow_pos_of_pos (div_pos (hc α (Finset.erase_subset _ _ hα)) hp) _
      have hR_pos : 0 < R := Finset.prod_pos hterm_pos
      have hR_pow : R ^ (1 - w β) = ∏ α ∈ S', (c α / w α) ^ w α := by
        dsimp only [R]; rw [← Real.finsetProd_rpow S' _ (fun α hα ↦ (hterm_pos α hα).le) _]
        refine Finset.prod_congr rfl fun α hα ↦ ?_
        rcases (hw α (Finset.erase_subset _ _ hα)).eq_or_lt with h0 | hp
        · simp [w', ← h0]
        · rw [← Real.rpow_mul (div_pos (hc α (Finset.erase_subset _ _ hα)) hp).le,
            show w' α * (1 - w β) = w α by dsimp only [w']; field_simp [h1mw_pos.ne']]
      have hprod_S' : ∏ α ∈ S', (c α / w' α) ^ w' α = (1 - w β) * R := by
        have hcon : ∏ α ∈ S', (c α / w' α) ^ w' α = ∏ α ∈ S', ((1 - w β) ^ w' α *
            (c α / w α) ^ w' α) := Finset.prod_congr rfl fun α hα ↦ by
          rcases (hw α (Finset.erase_subset _ _ hα)).eq_or_lt with h0 | hp
          · simp [w', ← h0]
          · rw [show c α / w' α = (1 - w β) * (c α / w α) by dsimp only [w']; field_simp,
              Real.mul_rpow h1mw_pos.le (div_pos (hc α (Finset.erase_subset _ _ hα)) hp).le]
        rw [hcon, Finset.prod_mul_distrib, ← Real.rpow_sum_of_nonneg h1mw_pos.le
          (fun α hα ↦ div_nonneg (hw α (Finset.erase_subset _ _ hα)) h1mw_pos.le),
          hw'1, Real.rpow_one]
      have hd'_le : d - c β ≤ ∏ α ∈ S', (c α / w' α) ^ w' α := by
        rw [hprod_S']
        rcases (hw β hβ).eq_or_lt with hw0 | hwpos
        · have hS_eq : ∏ α ∈ S, (c α / w α) ^ w α = R := by
            rw [← Finset.mul_prod_erase S _ hβ, ← hw0, Real.rpow_zero, one_mul, ← hR_pow,
              ← hw0, sub_zero, Real.rpow_one]
          rw [← hw0, sub_zero, one_mul]; linarith [hc β hβ, hd.2, hS_eq]
        · have ham := Real.geom_mean_le_arith_mean2_weighted hwpos.le h1mw_pos.le
            (div_pos (hc β hβ) hwpos).le hR_pos.le (by ring)
          have hpow_eq : (c β / w β) ^ w β * R ^ (1 - w β) = ∏ α ∈ S, (c α / w α) ^ w α := by
            rw [hR_pow, Finset.mul_prod_erase S (fun α ↦ (c α / w α) ^ w α) hβ]
          have hmul_eq : w β * (c β / w β) + (1 - w β) * R = c β + (1 - w β) * R := by
            rw [mul_div_cancel₀ _ hwpos.ne']
          linarith [hd.2, ham, hpow_eq, hmul_eq]
      obtain ⟨ms, qs, hq_sub, hm_sub, hsum⟩ := splitCircuitPolyOfNonneg S'
        (fun α hα ↦ hSev α (Finset.erase_subset _ _ hα)) β (Finset.notMem_erase β S) c w'
        (fun α hα ↦ hc α (Finset.erase_subset _ _ hα))
        (fun α hα ↦ div_nonneg (hw α (Finset.erase_subset _ _ hα)) h1mw_pos.le)
        hw'1 hw'β (d - c β) (by simp only [hβev, ↓reduceIte]; exact ⟨sub_pos.mpr hdc, hd'_le⟩)
      refine ⟨ms, qs, fun q hq ↦ ⟨(hq_sub q hq).1, (hq_sub q hq).2.trans (Finset.erase_subset _ _)⟩,
        fun m hm ↦ Finset.erase_subset _ _ (hm_sub m hm), ?_⟩
      have hpart := (Finset.add_sum_erase S (fun α ↦ C (c α) * monomial α 1) hβ).symm
      rw [hsum, circuitPoly_def, circuitPoly_def, hpart, C_sub]; ring

private lemma cancelMonoCirc [DecidableEq σ] (m : MonoItem σ) (q : CircItem σ)
    (hq : q.β = m.α) :
    ∃ (ms : List (MonoItem σ)) (qs : List (CircItem σ)),
      (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum = m.poly + q.poly ∧
      (∀ m' ∈ ms, m'.α = m.α ∨ m'.α ∈ q.T) ∧
      (∀ q' ∈ qs, q'.β = m.α ∧ q'.T = q.T) ∧ posCount ms qs m.α + negCount qs m.α < 2 := by
  have hmev : EvenExponent q.β := hq ▸ m.even
  have hqd := q.hd; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmev hn)] at hqd
  by_cases hmc : m.c < q.d
  · refine ⟨[], [⟨q.T, q.β, q.c, q.d - m.c, q.hsupp, q.hc, by
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmev hn)]
        exact ⟨sub_pos.mpr hmc, by linarith [hqd.2, m.c_pos]⟩⟩],
      by simp only [List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons, add_zero,
        CircItem.poly, MonoItem.poly, circuitPoly_def, C_sub, hq]; ring,
      by simp, fun q' hq' ↦ by simp_all, by simp [posCount, negCount, hq, hq ▸ q.hsupp.2]⟩
  · rw [not_lt] at hmc
    let msT := msOfFinset q.T q.hsupp.1.1.1 q.c q.hc
    have hmsT_cnt : msT.countP (fun m' ↦ decide (m'.α = m.α)) = 0 :=
      List.countP_eq_zero.mpr fun m' hm' ↦ by
        simp only [decide_eq_true_eq]
        exact fun h ↦ q.hsupp.2 (hq ▸ h ▸ msOfFinset_mem _ _ _ _ hm')
    by_cases hlt : q.d < m.c
    · refine ⟨⟨m.α, m.c - q.d, m.even, sub_pos.mpr hlt⟩ :: msT, [], ?_,
        fun m' hm' ↦ (List.mem_cons.mp hm').elim (fun h ↦ Or.inl (h ▸ rfl))
          (fun h ↦ Or.inr (msOfFinset_mem _ _ _ _ h)), by simp,
        by simp [posCount, negCount, hmsT_cnt]⟩
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
        MonoItem.poly, CircItem.poly, circuitPoly_def, hq, C_sub]
      dsimp only [msT]; rw [msOfFinset_sum]; ring
    · refine ⟨msT, [], ?_, fun m' hm' ↦ Or.inr (msOfFinset_mem _ _ _ _ hm'), by simp,
        by simp [posCount, negCount, hmsT_cnt]⟩
      simp only [List.map_nil, List.sum_nil, add_zero, MonoItem.poly, CircItem.poly,
        circuitPoly_def, hq, le_antisymm (not_lt.mp hlt) hmc]
      dsimp only [msT]; rw [msOfFinset_sum]; ring

private lemma cancelCircCirc_eq [DecidableEq σ] (q₁ q₂ : CircItem σ) {γ : σ →₀ ℕ}
    (h₁ : q₁.β = γ) (h₂ : γ ∈ q₂.T) (hd_eq : q₁.d = q₂.c γ) :
    ∃ (ms : List (MonoItem σ)) (qs : List (CircItem σ)),
      (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum = q₂.poly + q₁.poly ∧
      (∀ m ∈ ms, m.α ∈ q₁.T ∪ q₂.T.erase γ) ∧
      (∀ q ∈ qs, q.β = q₂.β ∧ q.T ⊆ q₁.T ∪ q₂.T.erase γ) := by
  let S := q₁.T ∪ q₂.T.erase γ
  have hSev : ∀ α ∈ S, EvenExponent α := fun α hα ↦ (Finset.mem_union.mp hα).elim
    (q₁.hsupp.1.1.1 α) (fun h ↦ q₂.hsupp.1.1.1 α (Finset.erase_subset _ _ h))
  let w₁ := circuitWeights q₁.T γ; let w₂ := circuitWeights q₂.T q₂.β
  have hw₁p : ∀ α ∈ q₁.T, 0 < w₁ α := fun α h ↦ by
    dsimp [w₁]; rw [← h₁]; exact q₁.hsupp.1.circuitWeights_pos h
  have hw₁s : ∑ α ∈ q₁.T, w₁ α = 1 := by
    dsimp [w₁]; rw [← h₁]; exact q₁.hsupp.1.sum_circuitWeights
  have hw₁v : ∑ α ∈ q₁.T, w₁ α • expToReal α = expToReal γ := by
    dsimp [w₁]; rw [← h₁]; exact q₁.hsupp.1.sum_circuitWeights_smul
  have hw₂γ : 0 < w₂ γ := q₂.hsupp.1.circuitWeights_pos h₂
  let p₁ : (σ →₀ ℕ) → ℝ := fun α ↦ if α ∈ q₁.T then w₂ γ * w₁ α else 0
  let p₂ : (σ →₀ ℕ) → ℝ := fun α ↦ if α ∈ q₂.T.erase γ then w₂ α else 0
  let cS : (σ →₀ ℕ) → ℝ := fun α ↦
    (if α ∈ q₁.T then q₁.c α else 0) + (if α ∈ q₂.T.erase γ then q₂.c α else 0)
  let wS : (σ →₀ ℕ) → ℝ := fun α ↦ p₁ α + p₂ α
  have hcS : ∀ α ∈ S, 0 < cS α := fun α hα ↦ (Finset.mem_union.mp hα).elim
    (fun h ↦ add_pos_of_pos_of_nonneg (by simp [h, q₁.hc α h])
      (by split_ifs with h'; exacts [(q₂.hc α (Finset.erase_subset _ _ h')).le, le_rfl]))
    (fun h ↦ add_pos_of_nonneg_of_pos
      (by split_ifs with h'; exacts [(q₁.hc α h').le, le_rfl])
      (by simp [h, q₂.hc α (Finset.erase_subset _ _ h)]))
  have hwS_nn : ∀ α ∈ S, 0 ≤ wS α := fun α _ ↦ add_nonneg
    (by dsimp only [p₁]; split_ifs with h; exacts [mul_nonneg hw₂γ.le (hw₁p α h).le, le_rfl])
    (by dsimp only [p₂]; split_ifs with h
        exacts [(q₂.hsupp.1.circuitWeights_pos (Finset.erase_subset _ _ h)).le, le_rfl])
  have hwS1 : ∑ α ∈ S, wS α = 1 := by
    have hs₁ : ∑ α ∈ S, p₁ α = w₂ γ := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun α _ hα ↦ by simp [p₁, hα]),
        show ∑ α ∈ q₁.T, p₁ α = ∑ α ∈ q₁.T, w₂ γ * w₁ α from
          Finset.sum_congr rfl fun α hα ↦ by simp [p₁, hα],
        ← Finset.mul_sum, hw₁s, mul_one]
    have hs₂ : ∑ α ∈ S, p₂ α = ∑ α ∈ q₂.T.erase γ, w₂ α := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun α _ hα ↦ by
        dsimp only [p₂]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hα)]
      exact Finset.sum_congr rfl fun α hα ↦ by
        dsimp only [p₂]; exact ite_eq_left_iff.mpr fun h ↦ absurd hα h
    rw [Finset.sum_add_distrib, hs₁, hs₂, Finset.add_sum_erase q₂.T w₂ h₂]
    exact q₂.hsupp.1.sum_circuitWeights
  have hwSβ : ∑ α ∈ S, wS α • expToReal α = expToReal q₂.β := by
    simp only [wS, add_smul, Finset.sum_add_distrib]
    have hv₁ : ∑ α ∈ S, p₁ α • expToReal α = w₂ γ • expToReal γ := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun α _ hα ↦ by simp [p₁, hα]),
        show ∑ α ∈ q₁.T, p₁ α • expToReal α = ∑ α ∈ q₁.T, w₂ γ • (w₁ α • expToReal α) from
          Finset.sum_congr rfl fun α hα ↦ by simp [p₁, hα, smul_smul],
        ← Finset.smul_sum, hw₁v]
    have hv₂ : ∑ α ∈ S, p₂ α • expToReal α = ∑ α ∈ q₂.T.erase γ, w₂ α • expToReal α := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun α _ hα ↦ by
        dsimp only [p₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα, zero_smul])]
      exact Finset.sum_congr rfl fun α hα ↦ by
        dsimp only [p₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hα h]
    rw [hv₁, hv₂, Finset.add_sum_erase q₂.T (fun α ↦ w₂ α • expToReal α) h₂]
    exact q₂.hsupp.1.sum_circuitWeights_smul
  let a₁ : (σ →₀ ℕ) → ℝ := fun α ↦ if α ∈ q₁.T then q₁.c α / (w₂ γ * w₁ α) else 1
  let a₂ : (σ →₀ ℕ) → ℝ := fun α ↦ if α ∈ q₂.T.erase γ then q₂.c α / w₂ α else 1
  have ha₁_nn : ∀ α, 0 ≤ a₁ α := fun α ↦ by
    dsimp only [a₁]; split_ifs with h
    exacts [div_nonneg (q₁.hc α h).le (mul_pos hw₂γ (hw₁p α h)).le, zero_le_one]
  have ha₂_nn : ∀ α, 0 ≤ a₂ α := fun α ↦ by
    dsimp only [a₂]; split_ifs with h
    exacts [div_nonneg (q₂.hc α (Finset.erase_subset _ _ h)).le
      (q₂.hsupp.1.circuitWeights_pos (Finset.erase_subset _ _ h)).le, zero_le_one]
  have hpoint : ∀ α ∈ S, a₁ α ^ p₁ α * a₂ α ^ p₂ α ≤ (cS α / wS α) ^ wS α := fun α hα ↦ by
    by_cases h1 : α ∈ q₁.T <;> by_cases h2 : α ∈ q₂.T.erase γ
    · have hp1 : 0 < p₁ α := by simp [p₁, h1, mul_pos hw₂γ (hw₁p α h1)]
      have hp2 : 0 < p₂ α := by
        dsimp only [p₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        exact q₂.hsupp.1.circuitWeights_pos (Finset.erase_subset _ _ h2)
      have ha1 : 0 < a₁ α := by simp [a₁, h1, div_pos (q₁.hc α h1) (mul_pos hw₂γ (hw₁p α h1))]
      have ha2 : 0 < a₂ α := by
        dsimp only [a₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        exact div_pos (q₂.hc α (Finset.erase_subset _ _ h2))
          (q₂.hsupp.1.circuitWeights_pos (Finset.erase_subset _ _ h2))
      have hmul : p₁ α * a₁ α + p₂ α * a₂ α = cS α := by
        simp only [p₁, p₂, a₁, a₂, cS, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; dsimp only [w₂]
        rw [mul_div_cancel₀ _ (mul_pos hw₂γ (hw₁p α h1)).ne',
          mul_div_cancel₀ _ (q₂.hsupp.1.circuitWeights_pos (Finset.erase_subset _ _ h2)).ne']
      rw [show wS α = p₁ α + p₂ α from rfl, ← hmul]
      exact rpow_mul_rpow_le_sum_rpow ha1 ha2 hp1.le hp2.le (add_pos hp1 hp2)
    · simp only [p₁, p₂, a₁, a₂, cS, wS]; split_ifs; simp_all
    · simp only [p₁, p₂, a₁, a₂, cS, wS]; split_ifs; simp_all
    · exact absurd hα (by simp [S, h1, h2])
  have hprod_le : circuitNumber q₂.c q₂.T q₂.β ≤ ∏ α ∈ S, (cS α / wS α) ^ wS α := by
    have hP1 : ∏ α ∈ S, a₁ α ^ p₁ α = (circuitNumber q₁.c q₁.T γ / w₂ γ) ^ w₂ γ := by
      rw [← Finset.prod_subset Finset.subset_union_left (fun α _ hα ↦ by simp [p₁, hα])]
      have hsub : ∏ α ∈ q₁.T, a₁ α ^ p₁ α =
          ∏ α ∈ q₁.T, (((q₁.c α / w₁ α) ^ w₁ α) / w₂ γ ^ w₁ α) ^ w₂ γ :=
        Finset.prod_congr rfl fun α hα ↦ by
          have hnn := (div_pos (q₁.hc α hα) (hw₁p α hα)).le
          simp only [a₁, p₁, hα, ↓reduceIte, mul_comm (w₂ γ) (w₁ α)]
          rw [← div_div, Real.rpow_mul (div_nonneg hnn hw₂γ.le), Real.div_rpow hnn hw₂γ.le]
      have hP1a : (∏ α ∈ q₁.T, ((q₁.c α / w₁ α) ^ w₁ α / w₂ γ ^ w₁ α)) ^ w₂ γ =
          ∏ α ∈ q₁.T, ((q₁.c α / w₁ α) ^ w₁ α / w₂ γ ^ w₁ α) ^ w₂ γ :=
        (Real.finsetProd_rpow q₁.T _ (fun α hα ↦ div_nonneg
          (Real.rpow_nonneg (div_pos (q₁.hc α hα) (hw₁p α hα)).le _)
          (Real.rpow_nonneg hw₂γ.le _)) (w₂ γ)).symm
      rw [hsub, ← hP1a, Finset.prod_div_distrib,
        ← Real.rpow_sum_of_nonneg hw₂γ.le (fun α hα ↦ (hw₁p α hα).le), hw₁s, Real.rpow_one]; rfl
    have hP2 : ∏ α ∈ S, a₂ α ^ p₂ α = ∏ α ∈ q₂.T.erase γ, (q₂.c α / w₂ α) ^ w₂ α := by
      rw [← Finset.prod_subset Finset.subset_union_right (fun α _ hα ↦ by
        simp only [p₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα, Real.rpow_zero])]
      exact Finset.prod_congr rfl fun α hα ↦ by
        simp only [a₂, p₂, ite_eq_left_iff.mpr fun h ↦ absurd hα h]
    have hq₁_ge : q₂.c γ ≤ circuitNumber q₁.c q₁.T γ := by
      have h := q₁.hd; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (h₁ ▸ q₂.hsupp.1.1.1 γ h₂) hn)] at h
      exact hd_eq ▸ h₁ ▸ h.2
    have h1_le : (q₂.c γ / w₂ γ) ^ w₂ γ ≤ ∏ α ∈ S, a₁ α ^ p₁ α := by
      rw [hP1]; exact Real.rpow_le_rpow (div_nonneg (q₂.hc γ h₂).le hw₂γ.le)
        (div_le_div_of_nonneg_right hq₁_ge hw₂γ.le) hw₂γ.le
    calc circuitNumber q₂.c q₂.T q₂.β
        = (q₂.c γ / w₂ γ) ^ w₂ γ * ∏ α ∈ q₂.T.erase γ, (q₂.c α / w₂ α) ^ w₂ α :=
          (Finset.mul_prod_erase q₂.T (fun α ↦ (q₂.c α / w₂ α) ^ w₂ α) h₂).symm
      _ ≤ (∏ α ∈ S, a₁ α ^ p₁ α) * (∏ α ∈ S, a₂ α ^ p₂ α) :=
          mul_le_mul h1_le hP2.symm.le (Finset.prod_nonneg fun α hα ↦ Real.rpow_nonneg
            (div_nonneg (q₂.hc α (Finset.erase_subset _ _ hα)).le
              (q₂.hsupp.1.circuitWeights_pos (Finset.erase_subset _ _ hα)).le) _)
            (Finset.prod_nonneg fun α _ ↦ Real.rpow_nonneg (ha₁_nn α) _)
      _ = ∏ α ∈ S, a₁ α ^ p₁ α * a₂ α ^ p₂ α := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ α ∈ S, (cS α / wS α) ^ wS α := Finset.prod_le_prod₀ (fun α _ ↦ mul_nonneg
            (Real.rpow_nonneg (ha₁_nn α) _) (Real.rpow_nonneg (ha₂_nn α) _)) hpoint
  obtain ⟨ms, qs, hqs, hms, hsum⟩ := emitCircuitOrSplit S hSev q₂.β cS wS hcS hwS_nn hwS1 hwSβ q₂.d
    (by have h := q₂.hd; split_ifs at h ⊢ <;> exact ⟨h.1, h.2.trans hprod_le⟩)
  refine ⟨ms, qs, ?_, hms, hqs⟩
  rw [hsum, CircItem.poly, CircItem.poly, circuitPoly_def, circuitPoly_def, circuitPoly_def]
  have hsum_cS : ∑ α ∈ S, C (cS α) * monomial α 1 =
      ∑ α ∈ q₁.T, C (q₁.c α) * monomial α 1 + ∑ α ∈ q₂.T.erase γ, C (q₂.c α) * monomial α 1 := by
    simp only [cS, C_add, add_mul, Finset.sum_add_distrib]
    rw [← Finset.sum_subset Finset.subset_union_left (fun α _ hα ↦ by simp [hα]),
      ← Finset.sum_subset Finset.subset_union_right (fun α _ hα ↦ by simp [hα])]
    congr 1 <;> exact Finset.sum_congr rfl fun α hα ↦ by simp [hα]
  rw [hsum_cS, ← Finset.add_sum_erase q₂.T (fun α ↦ C (q₂.c α) * monomial α 1) h₂, h₁, hd_eq]; ring

private lemma cancelCircCirc_counts [DecidableEq σ] (q₁ q₂ : CircItem σ) {γ : σ →₀ ℕ}
    (h₁ : q₁.β = γ) (h₂ : γ ∈ q₂.T) {ms : List (MonoItem σ)} {qs : List (CircItem σ)}
    (hms : ∀ m ∈ ms, m.α ∈ q₁.T ∪ q₂.T.erase γ)
    (hqs : ∀ q ∈ qs, q.β = q₂.β ∧ q.T ⊆ q₁.T ∪ q₂.T.erase γ) :
    ms.countP (fun m ↦ decide (m.α = γ)) = 0 ∧
      qs.countP (fun q ↦ decide (γ ∈ q.T)) = 0 ∧ qs.countP (fun q ↦ decide (q.β = γ)) = 0 := by
  refine ⟨List.countP_eq_zero.mpr fun m hm ↦ by
      simp only [decide_eq_true_eq]; intro heq
      exact (Finset.mem_union.mp (hms m hm)).elim (fun h' ↦ q₁.hsupp.2 (h₁ ▸ heq ▸ h'))
        (Finset.ne_of_mem_erase · heq),
    List.countP_eq_zero.mpr fun q hq ↦ by
      simp only [decide_eq_true_eq]; intro hmem
      exact (Finset.mem_union.mp ((hqs q hq).2 hmem)).elim
        (fun h' ↦ q₁.hsupp.2 (h₁ ▸ h')) (Finset.ne_of_mem_erase · rfl),
    List.countP_eq_zero.mpr fun q hq ↦ by
      simp only [decide_eq_true_eq]; intro h'; exact q₂.hsupp.2 ((hqs q hq).1 ▸ h' ▸ h₂)⟩

private lemma cancelCircCirc [DecidableEq σ] (q₁ q₂ : CircItem σ) {γ : σ →₀ ℕ}
    (h₁ : q₁.β = γ) (h₂ : γ ∈ q₂.T) :
    ∃ (ms : List (MonoItem σ)) (qs : List (CircItem σ)),
      (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum = q₂.poly + q₁.poly ∧
      (∀ m ∈ ms, m.α ∈ q₁.T ∪ q₂.T) ∧
      (∀ q ∈ qs, (q.β = q₁.β ∨ q.β = q₂.β) ∧ q.T ⊆ q₁.T ∪ q₂.T) ∧
      posCount ms qs γ + negCount qs γ < 2 := by
  have hγev : EvenExponent γ := q₂.hsupp.1.1.1 γ h₂
  have hq₁d : 0 < q₁.d := by
    have h := q₁.hd; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (h₁ ▸ hγev) hn)] at h; exact h.1
  have hq₂c : 0 < q₂.c γ := q₂.hc γ h₂
  by_cases hle : q₂.c γ ≤ q₁.d
  · let r := q₂.c γ / q₁.d; have hr : 0 < r := div_pos hq₂c hq₁d
    obtain ⟨ms, qs, hsum, hms, hqs⟩ := cancelCircCirc_eq (q₁.scale hr) q₂ h₁ h₂
      (by simp [CircItem.scale, r, div_mul_cancel₀ _ hq₁d.ne'])
    have hT₁ : (q₁.scale hr).T = q₁.T := rfl; rw [hT₁] at hms hqs
    obtain ⟨hmc, hqc, hqn⟩ := cancelCircCirc_counts q₁ q₂ h₁ h₂ hms hqs
    have hm_sub : ∀ m ∈ ms, m.α ∈ q₁.T ∪ q₂.T := fun m hm ↦ Finset.mem_union.mpr
      ((Finset.mem_union.mp (hms m hm)).imp id (fun h ↦ Finset.erase_subset _ _ h))
    have hq_sub : ∀ q ∈ qs, (q.β = q₁.β ∨ q.β = q₂.β) ∧ q.T ⊆ q₁.T ∪ q₂.T := fun q hq ↦
      ⟨Or.inr (hqs q hq).1, (hqs q hq).2.trans
        (Finset.union_subset_union_right (Finset.erase_subset _ _))⟩
    by_cases hlt : q₂.c γ < q₁.d
    · let r' := 1 - r; have hr' : 0 < r' := sub_pos.mpr ((div_lt_one hq₁d).mpr hlt)
      refine ⟨ms, q₁.scale hr' :: qs, ?_, hm_sub, fun q hq ↦ (List.mem_cons.mp hq).elim
          (· ▸ ⟨Or.inl rfl, Finset.subset_union_left⟩) (hq_sub q),
        by simp [posCount, negCount, hmc, hqc, hqn, CircItem.scale, h₁, h₁ ▸ q₁.hsupp.2]⟩
      rw [List.map_cons, List.sum_cons, add_left_comm, hsum, q₁.scale_poly hr, q₁.scale_poly hr',
        add_left_comm, ← add_smul, show r' + r = 1 by dsimp only [r']; ring, one_smul]
    · have heq : r = 1 := by
        dsimp only [r]; rw [le_antisymm (not_lt.mp hlt) hle, div_self hq₂c.ne']
      exact ⟨ms, qs, by rw [hsum, q₁.scale_poly hr, heq, one_smul], hm_sub, hq_sub,
        by simp [posCount, negCount, hmc, hqc, hqn]⟩
  · rw [not_le] at hle
    let r := q₁.d / q₂.c γ; have hr : 0 < r := div_pos hq₁d hq₂c
    let r' := 1 - r; have hr' : 0 < r' := sub_pos.mpr ((div_lt_one hq₂c).mpr hle)
    obtain ⟨ms, qs, hsum, hms, hqs⟩ := cancelCircCirc_eq q₁ (q₂.scale hr) h₁
      (by simp [CircItem.scale, h₂]) (by simp [CircItem.scale, r, div_mul_cancel₀ _ hq₂c.ne'])
    have hT₂ : (q₂.scale hr).T = q₂.T := rfl; have hβ₂ : (q₂.scale hr).β = q₂.β := rfl
    rw [hT₂] at hms; rw [hT₂, hβ₂] at hqs
    obtain ⟨hmc, hqc, hqn⟩ := cancelCircCirc_counts q₁ q₂ h₁ h₂ hms hqs
    refine ⟨ms, q₂.scale hr' :: qs, ?_, fun m hm ↦ Finset.mem_union.mpr
      ((Finset.mem_union.mp (hms m hm)).imp id (fun h ↦ Finset.erase_subset _ _ h)),
      fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ ⟨Or.inr rfl, Finset.subset_union_right⟩)
        (fun hq' ↦ ⟨Or.inr (hqs q hq').1, (hqs q hq').2.trans
          (Finset.union_subset_union_right (Finset.erase_subset _ _))⟩), ?_⟩
    · rw [List.map_cons, List.sum_cons, add_left_comm, hsum, q₂.scale_poly hr, q₂.scale_poly hr',
        ← add_assoc, ← add_smul, show r' + r = 1 by dsimp only [r']; ring, one_smul]
    · have hq₂n : q₂.β ≠ γ := fun h ↦ q₂.hsupp.2 (h ▸ h₂)
      simp [posCount, negCount, List.countP_cons, hmc, hqc, hqn, CircItem.scale, hq₂n]
      split_ifs; omega

private noncomputable def cancelExps [DecidableEq σ] (ms : List (MonoItem σ))
    (qs : List (CircItem σ)) : Finset (σ →₀ ℕ) :=
  (qs.map CircItem.β).toFinset.filter (0 < posCount ms qs ·)

private lemma mem_cancelExps_iff [DecidableEq σ] {ms : List (MonoItem σ)} {qs : List (CircItem σ)}
    {γ : σ →₀ ℕ} : γ ∈ cancelExps ms qs ↔ 0 < negCount qs γ ∧ 0 < posCount ms qs γ := by
  simp only [cancelExps, Finset.mem_filter, List.mem_toFinset, List.mem_map, negCount,
    List.countP_pos_iff, decide_eq_true_eq]

private lemma normalizeCircs_at [DecidableEq σ] (γ : σ →₀ ℕ) (negN posN : ℕ)
    (ms : List (MonoItem σ)) (qs : List (CircItem σ))
    (hneg : negCount qs γ ≤ negN) (hpos : posCount ms qs γ ≤ posN) :
    ∃ (ms' : List (MonoItem σ)) (qs' : List (CircItem σ)),
      (ms'.map MonoItem.poly).sum + (qs'.map CircItem.poly).sum =
        (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum ∧
      (posCount ms' qs' γ = 0 ∨ negCount qs' γ = 0) ∧
      (∀ δ, posCount ms qs δ = 0 → posCount ms' qs' δ = 0) ∧
      (∀ δ, negCount qs δ = 0 → negCount qs' δ = 0) := by
  induction negN using Nat.strong_induction_on generalizing posN ms qs with
  | ind negN ihNeg =>
    induction posN using Nat.strong_induction_on generalizing ms qs with
    | ind posN ihPos =>
      by_cases hdone : posCount ms qs γ = 0 ∨ negCount qs γ = 0
      · exact ⟨ms, qs, rfl, hdone, fun _ h ↦ h, fun _ h ↦ h⟩
      · rw [not_or] at hdone
        have hpos_gt := Nat.pos_of_ne_zero hdone.1; have hneg_gt := Nat.pos_of_ne_zero hdone.2
        rcases hq_tf : takeFirst (fun q : CircItem σ ↦ decide (q.β = γ)) qs with
          _ | ⟨q₁, qsRest⟩
        · exact absurd (negCount_eq_zero_iff.mpr fun q hq ↦
            of_decide_eq_false (takeFirst_none hq_tf hq)) hneg_gt.ne'
        · obtain ⟨hq₁_mem, hq₁β_d, hqsRest_mem, hqs_sum, hqs_cnt⟩ := takeFirst_some hq_tf
          have hq₁β : q₁.β = γ := of_decide_eq_true hq₁β_d
          have hnegRest : negCount qs γ = 1 + negCount qsRest γ := by
            simpa [negCount, hq₁β] using hqs_cnt (fun q ↦ decide (q.β = γ))
          have hq₁T : γ ∉ q₁.T := hq₁β ▸ q₁.hsupp.2
          have hposRest : posCount ms qs γ = posCount ms qsRest γ := by
            have hc := hqs_cnt (fun q ↦ decide (γ ∈ q.T))
            simp only [posCount, hq₁T, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
              at hc ⊢
            exact congrArg (_ + ·) hc
          have hstep : ∀ (msN : List (MonoItem σ)) (qsN : List (CircItem σ))
              (msR : List (MonoItem σ)) (qsR : List (CircItem σ)),
              (msN.map MonoItem.poly).sum + (qsN.map CircItem.poly).sum +
                  ((msR.map MonoItem.poly).sum + (qsR.map CircItem.poly).sum) =
                (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum →
              posCount msN qsN γ + negCount qsN γ < 2 → negCount qs γ = 1 + negCount qsR γ →
              (posCount msN qsN γ = 0 → posCount (msN ++ msR) (qsN ++ qsR) γ ≤ posN - 1) →
              (∀ δ, posCount ms qs δ = 0 → posCount (msN ++ msR) (qsN ++ qsR) δ = 0) →
              (∀ δ, negCount qs δ = 0 → negCount (qsN ++ qsR) δ = 0) →
              ∃ (ms' : List (MonoItem σ)) (qs' : List (CircItem σ)),
                (ms'.map MonoItem.poly).sum + (qs'.map CircItem.poly).sum =
                  (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum ∧
                (posCount ms' qs' γ = 0 ∨ negCount qs' γ = 0) ∧
                (∀ δ, posCount ms qs δ = 0 → posCount ms' qs' δ = 0) ∧
                (∀ δ, negCount qs δ = 0 → negCount qs' δ = 0) := by
            intro msN qsN msR qsR hsum hcnt hnegR hposR0 hp0 hn0
            have hsum' : ((msN ++ msR).map MonoItem.poly).sum +
                ((qsN ++ qsR).map CircItem.poly).sum =
                (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum := by
              simpa [List.map_append, List.sum_append, add_assoc, add_left_comm] using hsum
            by_cases hqz : negCount qsN γ = 0
            · obtain ⟨ms', qs', hs', hd', hp', hn'⟩ := ihNeg (negN - 1) (by omega)
                (posCount (msN ++ msR) (qsN ++ qsR) γ) (msN ++ msR) (qsN ++ qsR)
                (by rw [negCount_append, hqz, zero_add]; omega) le_rfl
              exact ⟨ms', qs', hs'.trans hsum', hd', fun δ h ↦ hp' δ (hp0 δ h),
                fun δ h ↦ hn' δ (hn0 δ h)⟩
            · obtain ⟨ms', qs', hs', hd', hp', hn'⟩ := ihPos (posN - 1) (by omega)
                (msN ++ msR) (qsN ++ qsR) (by rw [negCount_append]; omega) (hposR0 (by omega))
              exact ⟨ms', qs', hs'.trans hsum', hd', fun δ h ↦ hp' δ (hp0 δ h),
                fun δ h ↦ hn' δ (hn0 δ h)⟩
          by_cases hm_pos : 0 < ms.countP (fun m ↦ decide (m.α = γ))
          · rcases hm_tf : takeFirst (fun m : MonoItem σ ↦ decide (m.α = γ)) ms with
              _ | ⟨m₁, msRest⟩
            · exact absurd (List.countP_eq_zero.mpr fun m hm ↦
                of_decide_eq_false (takeFirst_none hm_tf hm)) hm_pos.ne'
            · obtain ⟨hm₁_mem, hm₁_d, hmsRest_mem, hms_sum, hms_cnt⟩ := takeFirst_some hm_tf
              have hm₁ : m₁.α = γ := of_decide_eq_true hm₁_d
              obtain ⟨msN, qsN, hcancel, hmN, hqN, hcnt⟩ := cancelMonoCirc m₁ q₁ (hm₁ ▸ hq₁β)
              have hms_c := hms_cnt (fun m ↦ decide (m.α = γ))
              simp only [hm₁] at hms_c
              refine hstep msN qsN msRest qsRest
                (by rw [hms_sum MonoItem.poly, hqs_sum CircItem.poly, hcancel]; ring)
                (hm₁ ▸ hcnt) hnegRest
                (fun h0 ↦ by
                  rw [posCount_append, h0, zero_add]; dsimp [posCount] at *
                  have hq_c := hqs_cnt (fun q ↦ decide (γ ∈ q.T)); simp [hq₁T] at hq_c; omega)
                (fun δ hδ ↦ by
                  rw [posCount_eq_zero_iff] at hδ ⊢
                  exact ⟨fun m hm ↦ (List.mem_append.mp hm).elim (fun h ↦ (hmN m h).elim
                      (fun e ↦ e ▸ hδ.1 m₁ hm₁_mem) (fun hT he ↦ hδ.2 q₁ hq₁_mem (he ▸ hT)))
                      (fun h ↦ hδ.1 m (hmsRest_mem m h)),
                    fun q hq ↦ (List.mem_append.mp hq).elim
                      (fun h hm ↦ hδ.2 q₁ hq₁_mem ((hqN q h).2 ▸ hm))
                      (fun h ↦ hδ.2 q (hqsRest_mem q h))⟩)
                (fun δ hδ ↦ by
                  rw [negCount_eq_zero_iff] at hδ ⊢
                  exact fun q hq ↦ (List.mem_append.mp hq).elim
                    (fun h ↦ (hqN q h).1 ▸ hm₁ ▸ hq₁β ▸ hδ q₁ hq₁_mem)
                    (fun h ↦ hδ q (hqsRest_mem q h)))
          · have hqRest_pos : 0 < qsRest.countP (fun q ↦ decide (γ ∈ q.T)) := by
              have hc := hqs_cnt (fun q ↦ decide (γ ∈ q.T)); simp [hq₁T] at hc
              dsimp [posCount] at hpos_gt; omega
            rcases hq₂_tf : takeFirst (fun q : CircItem σ ↦ decide (γ ∈ q.T)) qsRest with
              _ | ⟨q₂, qsRest₂⟩
            · exact absurd (List.countP_eq_zero.mpr fun q hq ↦
                of_decide_eq_false (takeFirst_none hq₂_tf hq)) hqRest_pos.ne'
            · obtain ⟨hq₂_mem, hq₂T_d, hqsRest₂_mem, hqs₂_sum, hqs₂_cnt⟩ := takeFirst_some hq₂_tf
              have hq₂T : γ ∈ q₂.T := of_decide_eq_true hq₂T_d
              have hq₂_qs : q₂ ∈ qs := hqsRest_mem q₂ hq₂_mem
              have hq₂βne : q₂.β ≠ γ := fun h ↦ q₂.hsupp.2 (h ▸ hq₂T)
              obtain ⟨msN, qsN, hcancel, hmN, hqN, hcnt⟩ := cancelCircCirc q₁ q₂ hq₁β hq₂T
              have hnegR₂ : negCount qs γ = 1 + negCount qsRest₂ γ := by
                have hc := hqs₂_cnt (fun q ↦ decide (q.β = γ)); simp [hq₂βne] at hc
                dsimp [negCount] at hnegRest ⊢; omega
              have hposR₂ : posCount ms qs γ = 1 + posCount ms qsRest₂ γ := by
                have hc := hqs₂_cnt (fun q ↦ decide (γ ∈ q.T)); simp [hq₂T] at hc
                rw [hposRest]; dsimp [posCount]; omega
              refine hstep msN qsN ms qsRest₂
                (by rw [hqs_sum CircItem.poly, hqs₂_sum CircItem.poly, hcancel]; ring)
                hcnt hnegR₂ (fun h0 ↦ by rw [posCount_append, h0, zero_add]; omega)
                (fun δ hδ ↦ by
                  rw [posCount_eq_zero_iff] at hδ ⊢
                  exact ⟨fun m hm ↦ (List.mem_append.mp hm).elim (fun h he ↦
                      (Finset.mem_union.mp (hmN m h)).elim
                        (fun h1 ↦ hδ.2 q₁ hq₁_mem (he ▸ h1)) (fun h2 ↦ hδ.2 q₂ hq₂_qs (he ▸ h2)))
                      (fun h ↦ hδ.1 m h),
                    fun q hq ↦ (List.mem_append.mp hq).elim (fun h hm ↦
                      (Finset.mem_union.mp ((hqN q h).2 hm)).elim
                        (hδ.2 q₁ hq₁_mem) (hδ.2 q₂ hq₂_qs))
                      (fun h ↦ hδ.2 q (hqsRest_mem q (hqsRest₂_mem q h)))⟩)
                (fun δ hδ ↦ by
                  rw [negCount_eq_zero_iff] at hδ ⊢
                  exact fun q hq ↦ (List.mem_append.mp hq).elim
                    (fun h ↦ (hqN q h).1.elim (· ▸ hδ q₁ hq₁_mem) (· ▸ hδ q₂ hq₂_qs))
                    (fun h ↦ hδ q (hqsRest_mem q (hqsRest₂_mem q h))))

private lemma normalizeCircs [DecidableEq σ] (ms : List (MonoItem σ)) (qs : List (CircItem σ)) :
    ∃ (ms' : List (MonoItem σ)) (qs' : List (CircItem σ)),
      (ms'.map MonoItem.poly).sum + (qs'.map CircItem.poly).sum =
        (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum ∧
      ∀ γ : σ →₀ ℕ, posCount ms' qs' γ = 0 ∨ negCount qs' γ = 0 := by
  classical
  have hmain : ∀ (k : ℕ) (ms : List (MonoItem σ)) (qs : List (CircItem σ)),
      (cancelExps ms qs).card ≤ k →
      ∃ (ms' : List (MonoItem σ)) (qs' : List (CircItem σ)),
        (ms'.map MonoItem.poly).sum + (qs'.map CircItem.poly).sum =
          (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum ∧
        ∀ γ : σ →₀ ℕ, posCount ms' qs' γ = 0 ∨ negCount qs' γ = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro ms qs hk; by_cases hemp : (cancelExps ms qs).Nonempty
      · obtain ⟨γ, hγ⟩ := hemp
        obtain ⟨ms₁, qs₁, hsum₁, _, hp₁, hn₁⟩ :=
          normalizeCircs_at γ (negCount qs γ) (posCount ms qs γ) ms qs le_rfl le_rfl
        have hsub : cancelExps ms₁ qs₁ ⊆ (cancelExps ms qs).erase γ := fun δ hδ ↦ by
          rw [mem_cancelExps_iff] at hδ; rw [Finset.mem_erase, mem_cancelExps_iff]
          refine ⟨fun h ↦ by subst h; omega, ?_⟩
          constructor <;> by_contra! h0; · exact absurd (hn₁ δ (by omega)) (by omega)
          · exact absurd (hp₁ δ (by omega)) (by omega)
        obtain ⟨ms', qs', hsum', hdone'⟩ := ih (cancelExps ms₁ qs₁).card
          ((Finset.card_le_card hsub).trans_lt
            (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hγ) hk)) ms₁ qs₁ le_rfl
        exact ⟨ms', qs', hsum'.trans hsum₁, hdone'⟩
      · refine ⟨ms, qs, rfl, fun γ ↦ ?_⟩
        by_contra! h; exact absurd ((Finset.not_nonempty_iff_eq_empty.mp hemp) ▸
          mem_cancelExps_iff.mpr ⟨Nat.pos_of_ne_zero h.2, Nat.pos_of_ne_zero h.1⟩) (by simp)
  exact hmain (cancelExps ms qs).card ms qs le_rfl

private noncomputable def sumAbsD [DecidableEq σ] (qs : List (CircItem σ)) (β : σ →₀ ℕ) : ℝ :=
  (qs.map fun q ↦ if q.β = β then |q.d| else 0).sum

private lemma abs_negCoeff_le_sumAbsD [DecidableEq σ] (qs : List (CircItem σ)) (β : σ →₀ ℕ) :
    |negCoeff qs β| ≤ sumAbsD qs β := by
  induction qs with
  | nil => simp [negCoeff, sumAbsD]
  | cons q qs ih =>
    simp only [negCoeff, sumAbsD, List.map_cons, List.sum_cons] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add ?_ ih); split_ifs <;> simp

private lemma abs_d_le_sumAbsD [DecidableEq σ] {qs : List (CircItem σ)} {q : CircItem σ}
    (hq : q ∈ qs) : |q.d| ≤ sumAbsD qs q.β := by
  induction qs with
  | nil => simp at hq
  | cons q' qs ih =>
    simp only [sumAbsD, List.map_cons, List.sum_cons]
    have hqs_nn : 0 ≤ (qs.map fun x ↦ if x.β = q.β then |x.d| else 0).sum :=
      List.sum_nonneg fun r hr ↦ by rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; positivity
    rcases List.mem_cons.mp hq with rfl | hmem; · simp only [↓reduceIte]; linarith
    · exact (ih hmem).trans (by dsimp only [sumAbsD]; exact le_add_of_nonneg_left (by positivity))

private lemma alignOddCircs [DecidableEq σ] (f : MvPolynomial σ ℝ) (ms : List (MonoItem σ))
    (qs : List (CircItem σ)) (hf : (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum = f)
    (hnc : ∀ γ, posCount ms qs γ = 0 ∨ negCount qs γ = 0) :
    ∃ (ms' : List (MonoItem σ)) (qs' : List (CircItem σ)),
      (ms'.map MonoItem.poly).sum + (qs'.map CircItem.poly).sum = f ∧
      (∀ γ, posCount ms' qs' γ = 0 ∨ negCount qs' γ = 0) ∧
      (∀ q ∈ qs', ¬EvenExponent q.β → 0 < q.d * (-f.coeff q.β)) := by
  have hodd_neg : ∀ {β : σ →₀ ℕ}, ¬EvenExponent β → f.coeff β = -negCoeff qs β := fun {β} hβ ↦ by
    have hpos0 : posCount ms qs β = 0 := posCount_eq_zero_iff.mpr
      ⟨fun m _ h ↦ hβ (h ▸ m.even), fun q _ h ↦ hβ (q.hsupp.1.1.1 β h)⟩
    rw [← hf, coeff_state, posCoeff_eq_zero_of_count hpos0, zero_sub]
  have hmsOfFinset_coeff : ∀ (S : Finset (σ →₀ ℕ)) (hSev : ∀ α ∈ S, EvenExponent α)
      (c : (σ →₀ ℕ) → ℝ) (hc : ∀ α ∈ S, 0 < c α) (γ : σ →₀ ℕ),
      ((msOfFinset S hSev c hc).map fun m ↦ if m.α = γ then m.c else 0).sum =
        if γ ∈ S then c γ else 0 := fun S hSev c hc γ ↦
    (msPoly_coeff _ γ).symm.trans ((congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff γ)
      (msOfFinset_sum S hSev c hc)).trans (finsetSum_monomial_coeff S c γ))
  have haux : ∀ (l : List (CircItem σ)), (∀ q ∈ l, q ∈ qs) →
      ∃ (msL : List (MonoItem σ)) (qsL : List (CircItem σ)),
        (∀ γ, (msL.map fun m ↦ if m.α = γ then m.c else 0).sum +
            (qsL.map fun q ↦ if γ ∈ q.T then q.c γ else 0).sum =
            (l.map fun q ↦ if γ ∈ q.T then q.c γ else 0).sum) ∧
        (∀ γ, EvenExponent γ → negCoeff qsL γ = negCoeff l γ) ∧
        (∀ γ, ¬EvenExponent γ → f.coeff γ = 0 → negCoeff qsL γ = 0) ∧
        (∀ γ, ¬EvenExponent γ → f.coeff γ ≠ 0 →
            negCoeff qsL γ = (-f.coeff γ) * (sumAbsD l γ / sumAbsD qs γ)) ∧
        (∀ γ, (∀ q ∈ l, γ ∉ q.T) → (∀ m ∈ msL, m.α ≠ γ) ∧ (∀ q ∈ qsL, γ ∉ q.T)) ∧
        (∀ γ, (∀ q ∈ l, q.β ≠ γ) → negCount qsL γ = 0) ∧
        (∀ q ∈ qsL, ¬EvenExponent q.β → 0 < q.d * (-f.coeff q.β)) := by
    intro l hl; induction l with
    | nil =>
      exact ⟨[], [], fun _ ↦ by simp, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ by
        simp [negCoeff, sumAbsD], fun _ _ ↦ ⟨by simp, by simp⟩, fun _ _ ↦ rfl,
        fun _ h ↦ by simp at h⟩
    | cons q l ih =>
      obtain ⟨msL, qsL, hposL, hnegEvL, hneg0L, hnegNeL, hT0L, hβ0L, hsignL⟩ :=
        ih fun q' hq' ↦ hl q' (List.mem_cons_of_mem _ hq')
      have hq_qs : q ∈ qs := hl q List.mem_cons_self
      by_cases hqev : EvenExponent q.β
      · refine ⟨msL, q :: qsL,
          fun γ ↦ by simp only [List.map_cons, List.sum_cons]; linarith [hposL γ],
          fun γ hγ ↦ by
            simp only [negCoeff, List.map_cons, List.sum_cons]
            exact congrArg (_ + ·) (hnegEvL γ hγ),
          fun γ hγ h0 ↦ by
            have hqne : q.β ≠ γ := fun h ↦ hγ (h ▸ hqev)
            simp only [negCoeff, List.map_cons, List.sum_cons, hqne, ↓reduceIte, zero_add]
            exact hneg0L γ hγ h0,
          fun γ hγ hne ↦ by
            have hqne : q.β ≠ γ := fun h ↦ hγ (h ▸ hqev)
            simp only [negCoeff, sumAbsD, List.map_cons, List.sum_cons, hqne, ↓reduceIte,
              zero_add]; exact hnegNeL γ hγ hne,
          fun γ hγ ↦ let t := hT0L γ fun q' hq' ↦ hγ q' (List.mem_cons_of_mem _ hq')
            ⟨t.1, fun q' hq' ↦ (List.mem_cons.mp hq').elim
              (· ▸ hγ q List.mem_cons_self) (t.2 q')⟩,
          fun γ hγ ↦ by
            simpa [negCount, hγ q List.mem_cons_self] using
              hβ0L γ fun q' hq' ↦ hγ q' (List.mem_cons_of_mem _ hq'),
          fun q' hq' hq'ev ↦
            (List.mem_cons.mp hq').elim (fun h ↦ absurd (h ▸ hqev) hq'ev) (hsignL q' · hq'ev)⟩
      · by_cases hq0 : f.coeff q.β = 0
        · refine ⟨msOfFinset q.T q.hsupp.1.1.1 q.c q.hc ++ msL, qsL,
            fun γ ↦ by
              simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
              rw [hmsOfFinset_coeff]; linarith [hposL γ],
            fun γ hγ ↦ by
              have hqne : q.β ≠ γ := fun h ↦ hqev (h ▸ hγ)
              simp only [negCoeff, List.map_cons, List.sum_cons, hqne, ↓reduceIte, zero_add]
              exact hnegEvL γ hγ,
            hneg0L,
            fun γ hγ hne ↦ by
              have hqne : q.β ≠ γ := fun h ↦ hne (h ▸ hq0)
              simp only [sumAbsD, List.map_cons, List.sum_cons, hqne, ↓reduceIte, zero_add]
              exact hnegNeL γ hγ hne,
            fun γ hγ ↦ let hT1 := hT0L γ fun q' hq' ↦ hγ q' (List.mem_cons_of_mem _ hq')
              ⟨fun m hm ↦ (List.mem_append.mp hm).elim
                (fun h he ↦ hγ q List.mem_cons_self (he ▸ msOfFinset_mem _ _ _ _ h))
                (hT1.1 m), hT1.2⟩,
            fun γ hγ ↦ hβ0L γ fun q' hq' ↦ hγ q' (List.mem_cons_of_mem _ hq'), hsignL⟩
        · have hspos : 0 < sumAbsD qs q.β :=
            lt_of_lt_of_le (abs_pos.mpr q.d_ne_zero) (abs_d_le_sumAbsD hq_qs)
          have hf_le : |f.coeff q.β| ≤ sumAbsD qs q.β := by
            rw [hodd_neg hqev, abs_neg]; exact abs_negCoeff_le_sumAbsD qs q.β
          let d' : ℝ := (-f.coeff q.β) * (|q.d| / sumAbsD qs q.β)
          have hd' : if EvenExponent q.β then 0 < d' ∧ d' ≤ circuitNumber q.c q.T q.β
              else d' ≠ 0 ∧ |d'| ≤ circuitNumber q.c q.T q.β := by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqev]
            refine ⟨mul_ne_zero (neg_ne_zero.mpr hq0)
              (div_pos (abs_pos.mpr q.d_ne_zero) hspos).ne', ?_⟩
            dsimp only [d']
            rw [abs_mul, abs_neg, abs_of_pos (div_pos (abs_pos.mpr q.d_ne_zero) hspos)]
            calc |f.coeff q.β| * (|q.d| / sumAbsD qs q.β)
                ≤ sumAbsD qs q.β * (|q.d| / sumAbsD qs q.β) :=
                  mul_le_mul_of_nonneg_right hf_le (div_nonneg (abs_nonneg _) hspos.le)
              _ = |q.d| := by field_simp [hspos.ne']
              _ ≤ circuitNumber q.c q.T q.β := q.abs_d_le
          let q' : CircItem σ := ⟨q.T, q.β, q.c, d', q.hsupp, q.hc, hd'⟩
          refine ⟨msL, q' :: qsL,
            fun γ ↦ by simp only [List.map_cons, List.sum_cons, q']; linarith [hposL γ],
            fun γ hγ ↦ by
              have hqne : q.β ≠ γ := fun h ↦ hqev (h ▸ hγ)
              simp only [negCoeff, List.map_cons, List.sum_cons, q', hqne, ↓reduceIte, zero_add]
              exact hnegEvL γ hγ,
            fun γ hγ h0 ↦ by
              have hqne : q.β ≠ γ := fun h ↦ hq0 (h ▸ h0)
              simp only [negCoeff, List.map_cons, List.sum_cons, q', hqne, ↓reduceIte, zero_add]
              exact hneg0L γ hγ h0,
            fun γ hγ hne ↦ by
              simp only [negCoeff, sumAbsD, List.map_cons, List.sum_cons, q']
              by_cases hqb : q.β = γ
              · subst hqb; simp only [↓reduceIte]
                have hnl := hnegNeL q.β hγ hne; simp only [negCoeff, sumAbsD] at hnl
                rw [hnl]; dsimp only [d', sumAbsD]; ring
              · simp only [hqb, ↓reduceIte, zero_add]; exact hnegNeL γ hγ hne,
            fun γ hγ ↦ let t := hT0L γ fun x hx ↦ hγ x (List.mem_cons_of_mem _ hx)
              ⟨t.1, fun x hx ↦ (List.mem_cons.mp hx).elim
                (· ▸ hγ q List.mem_cons_self) (t.2 x)⟩,
            fun γ hγ ↦ by
              simpa [negCount, q', hγ q List.mem_cons_self] using
                hβ0L γ fun x hx ↦ hγ x (List.mem_cons_of_mem _ hx),
            fun q₁ hq₁ hq₁ev ↦ (List.mem_cons.mp hq₁).elim (by
              rintro rfl; dsimp only [q', d']
              rw [mul_assoc, mul_comm (|q.d| / sumAbsD qs q.β), ← mul_assoc]
              exact mul_pos (mul_self_pos.mpr (neg_ne_zero.mpr hq0))
                (div_pos (abs_pos.mpr q.d_ne_zero) hspos)) (fun h ↦ hsignL q₁ h hq₁ev)⟩
  obtain ⟨msL, qsL, hposL, hnegEvL, hneg0L, hnegNeL, hT0L, hβ0L, hsignL⟩ := haux qs fun _ h ↦ h
  refine ⟨ms ++ msL, qsL, ?_, fun γ ↦ ?_, hsignL⟩
  · rw [← hf]; ext γ; rw [coeff_state, coeff_state]
    have hpos_eq : posCoeff (ms ++ msL) qsL γ = posCoeff ms qs γ := by
      simp only [posCoeff, List.map_append, List.sum_append, add_assoc]; linarith [hposL γ]
    have hneg_eq : negCoeff qsL γ = negCoeff qs γ := by
      by_cases hγev : EvenExponent γ; · exact hnegEvL γ hγev
      · have hfc := hodd_neg hγev
        by_cases h0 : f.coeff γ = 0; · rw [hneg0L γ hγev h0]; linarith
        · rw [hnegNeL γ hγev h0]
          by_cases hn0 : negCount qs γ = 0
          · have hsum0 : sumAbsD qs γ = 0 := List.sum_eq_zero fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; simp [negCount_eq_zero_iff.mp hn0 q hq]
            rw [hsum0, div_zero, mul_zero, negCoeff_eq_zero_of_count hn0]
          · obtain ⟨q₀, hq₀_m, hq₀β⟩ : ∃ q ∈ qs, q.β = γ := by
              by_contra! hall; exact hn0 (negCount_eq_zero_iff.mpr hall)
            have hspos : 0 < sumAbsD qs γ := hq₀β ▸
              lt_of_lt_of_le (abs_pos.mpr q₀.d_ne_zero) (abs_d_le_sumAbsD hq₀_m)
            rw [div_self hspos.ne', mul_one]; linarith
    rw [hpos_eq, hneg_eq]
  · rcases hnc γ with hp0 | hn0
    · left; rw [posCount_eq_zero_iff] at hp0 ⊢; have hsub := hT0L γ hp0.2
      exact ⟨fun m hm ↦ (List.mem_append.mp hm).elim (hp0.1 m) (hsub.1 m), hsub.2⟩
    · right; exact hβ0L γ (negCount_eq_zero_iff.mp hn0)

private lemma extractItems_of_isNonnegCircuit (g : MvPolynomial σ ℝ) (hg : IsNonnegCircuit g) :
    ∃ (ms : List (MonoItem σ)) (qs : List (CircItem σ)),
      (ms.map MonoItem.poly).sum + (qs.map CircItem.poly).sum = g := by
  rw [isNonnegCircuit_iff_proper] at hg
  rcases hg with ⟨c, α, hc, hα, rfl⟩ | ⟨c, T, d, β, hT, hc, rfl, hd⟩
  · rcases hc.eq_or_lt with rfl | hcpos
    · exact ⟨[], [], by simp⟩
    · exact ⟨[⟨α, c, hα, hcpos⟩], [], by simp [MonoItem.poly]⟩
  · by_cases hβev : EvenExponent β
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβev h] at hd
      rcases lt_trichotomy d 0 with hdlt | rfl | hdgt
      · refine ⟨⟨β, -d, hβev, neg_pos.mpr hdlt⟩ :: msOfFinset T hT.1.1.1 c hc, [], ?_⟩
        simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
          MonoItem.poly, msOfFinset_sum, circuitPoly_def, C_neg, neg_mul]; ring
      · exact ⟨msOfFinset T hT.1.1.1 c hc, [], by simp [msOfFinset_sum, circuitPoly_def]⟩
      · exact ⟨[], [⟨T, β, c, d, hT, hc, by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hβev h]; exact ⟨hdgt, hd⟩⟩],
          by simp [CircItem.poly]⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβev] at hd
      by_cases hd0 : d = 0
      · subst hd0; exact ⟨msOfFinset T hT.1.1.1 c hc, [], by simp [msOfFinset_sum, circuitPoly_def]⟩
      · exact ⟨[], [⟨T, β, c, d, hT, hc, by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβev]; exact ⟨hd0, hd⟩⟩],
          by simp [CircItem.poly]⟩

private lemma list_ite_nonneg {α : Type*} (xs : List α) (p : α → Prop) [DecidablePred p]
    (v : α → ℝ) (hv : ∀ x ∈ xs, p x → 0 ≤ v x) :
    0 ≤ (xs.map fun x ↦ if p x then v x else 0).sum :=
  List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; split_ifs with h; exacts [hv x hx h, le_rfl]

private lemma list_ite_le_sum {α : Type*} (xs : List α) (p : α → Prop) [DecidablePred p]
    (v : α → ℝ) (hv : ∀ x ∈ xs, p x → 0 ≤ v x) {x : α} (hx : x ∈ xs) (hp : p x) :
    v x ≤ (xs.map fun y ↦ if p y then v y else 0).sum := by
  have h : v x = if p x then v x else 0 := by simp [hp]
  rw [h]; exact List.single_le_sum (fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨y, hy, rfl⟩; split_ifs with h'; exacts [hv y hy h', le_rfl])
    _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

private lemma sum_filter_circs [DecidableEq σ] (B : Finset (σ →₀ ℕ))
    (F : (σ →₀ ℕ) → Finset (Finset (σ →₀ ℕ))) (l : List (CircItem σ))
    (hl : ∀ q ∈ l, q.β ∈ B ∧ q.T ∈ F q.β) :
    (l.map CircItem.poly).sum = ∑ β ∈ B, ∑ T ∈ F β,
      ((l.filter fun q ↦ decide (q.β = β ∧ q.T = T)).map CircItem.poly).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨hqβ, hqT⟩ := hl q List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih fun q' hq' ↦ hl q' (List.mem_cons_of_mem _ hq')]
    have hinner : ∀ β ∈ B, ∑ T ∈ F β, (((if decide (q.β = β ∧ q.T = T) then q :: l.filter
        (fun q' ↦ decide (q'.β = β ∧ q'.T = T)) else l.filter
        (fun q' ↦ decide (q'.β = β ∧ q'.T = T))).map CircItem.poly).sum) =
        (if q.β = β then q.poly else 0) + ∑ T ∈ F β,
          ((l.filter fun q' ↦ decide (q'.β = β ∧ q'.T = T)).map CircItem.poly).sum := by
      intro β _; by_cases hβ : q.β = β
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hβ hn),
          ← Finset.add_sum_erase (F β) _ (hβ ▸ hqT), ← Finset.add_sum_erase (F β) _ (hβ ▸ hqT)]
        simp only [decide_eq_true_eq, hβ, true_and, ↓reduceIte, List.map_cons, List.sum_cons]
        have hrest : ∑ T ∈ (F β).erase q.T, (((if q.T = T then q :: l.filter (fun q' ↦
            decide (q'.β = β ∧ q'.T = T)) else l.filter (fun q' ↦
            decide (q'.β = β ∧ q'.T = T))).map CircItem.poly).sum) = ∑ T ∈ (F β).erase q.T,
            ((l.filter fun q' ↦ decide (q'.β = β ∧ q'.T = T)).map CircItem.poly).sum :=
          Finset.sum_congr rfl fun T hT ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hT)]
        rw [hrest]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβ), zero_add]
        exact Finset.sum_congr rfl fun T _ ↦ by simp [hβ]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single q.β (fun β _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ absurd hqβ h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- **Wang's cancellation-free SONC decomposition theorem.**
A polynomial `f : MvPolynomial σ ℝ` lies in `soncCone σ` if and only if it decomposes into
nonnegative circuit polynomials supported on `(T, β)` (`β ∈ negSupport f`,
`T ∈ circuitFamilies f β`) plus nonnegative even-exponent monomials on `posEvenSupport f`, with
matching signs on `negSupport f` (`0 < d` when `β` is even, `0 < d * (-f.coeff β)` otherwise) and
no cancellation on `remainingPosEvenSupport f` (`e α = f.coeff α`). -/
theorem mem_soncCone_iff_decomposition [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    f ∈ soncCone σ ↔
      ∃ (g : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → MvPolynomial σ ℝ) (e : (σ →₀ ℕ) → ℝ),
        (∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
          g β T = 0 ∨
            ∃ (c : (σ →₀ ℕ) → ℝ) (d : ℝ),
              (∀ α ∈ T, 0 < c α) ∧
              (if EvenExponent β then 0 < d ∧ d ≤ circuitNumber c T β
               else 0 < d * (-f.coeff β) ∧ |d| ≤ circuitNumber c T β) ∧
              g β T = circuitPoly c T d β) ∧
        (∀ α ∈ posEvenSupport f, 0 ≤ e α) ∧
        (∀ α ∈ remainingPosEvenSupport f, e α = f.coeff α) ∧
        f = (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, g β T) +
            ∑ α ∈ posEvenSupport f, C (e α) * monomial α 1 := by
  constructor
  · intro hf; rw [mem_soncCone_iff_exists_fin_sum] at hf; obtain ⟨n, gs, hgs, rfl⟩ := hf
    have hex : ∃ (ms₀ : List (MonoItem σ)) (qs₀ : List (CircItem σ)),
        (ms₀.map MonoItem.poly).sum + (qs₀.map CircItem.poly).sum = ∑ i : Fin n, gs i := by
      choose msF qsF hF using fun i : Fin n ↦ extractItems_of_isNonnegCircuit (gs i) (hgs i)
      refine ⟨(List.ofFn msF).flatten, (List.ofFn qsF).flatten, ?_⟩
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep := ih (fun i ↦ gs i.succ) (fun i ↦ hgs i.succ)
          (fun i ↦ msF i.succ) (fun i ↦ qsF i.succ) (fun i ↦ hF i.succ)
        simp only [List.ofFn_succ, List.flatten_cons, List.map_append, List.sum_append,
          Fin.sum_univ_succ]; linear_combination hF 0 + hstep
    obtain ⟨ms₀, qs₀, hsum₀⟩ := hex
    obtain ⟨ms₁, qs₁, hsum₁, hnc₁⟩ := normalizeCircs ms₀ qs₀
    obtain ⟨ms, qs, hsum, hnc, hsign⟩ := alignOddCircs (∑ i : Fin n, gs i) ms₁ qs₁
      (hsum₁.trans hsum₀) hnc₁
    set f0 := ∑ i : Fin n, gs i
    have hpos_coeff : ∀ γ, 0 < posCount ms qs γ → 0 < f0.coeff γ := fun γ hpos ↦ by
      have hneg0 : negCount qs γ = 0 := (hnc γ).resolve_left hpos.ne'
      rw [← hsum, coeff_state, negCoeff_eq_zero_of_count hneg0, sub_zero, posCoeff]
      have hmnn := list_ite_nonneg ms (·.α = γ) MonoItem.c fun m _ _ ↦ m.c_pos.le
      have hqnn := list_ite_nonneg qs (γ ∈ ·.T) (·.c γ) fun q _ h ↦ (q.hc γ h).le
      rcases (by dsimp [posCount] at hpos; omega :
          0 < ms.countP (fun m ↦ decide (m.α = γ)) ∨
          0 < qs.countP (fun q ↦ decide (γ ∈ q.T))) with h | h
      · rw [List.countP_pos_iff] at h; obtain ⟨m, hm, hmα⟩ := h
        have hle := list_ite_le_sum ms (·.α = γ) MonoItem.c (fun m' _ _ ↦ m'.c_pos.le) hm
          (of_decide_eq_true hmα)
        linarith [m.c_pos]
      · rw [List.countP_pos_iff] at h; obtain ⟨q, hq, hqT⟩ := h
        have hle := list_ite_le_sum qs (γ ∈ ·.T) (·.c γ) (fun q' _ h' ↦ (q'.hc γ h').le) hq
          (of_decide_eq_true hqT)
        linarith [q.hc γ (of_decide_eq_true hqT)]
    have hm_mem : ∀ m ∈ ms, m.α ∈ posEvenSupport f0 := fun m hm ↦
      have hpos : 0 < posCount ms qs m.α := by
        by_contra! h0; exact (posCount_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)).1 m hm rfl
      have hcoeff := hpos_coeff m.α hpos
      mem_posEvenSupport_iff.mpr ⟨mem_support_iff.mpr hcoeff.ne', m.even, hcoeff⟩
    have hq_mem : ∀ q ∈ qs, q.β ∈ negSupport f0 ∧ q.T ∈ circuitFamilies f0 q.β := fun q hq ↦ by
      have hTsub : q.T ⊆ posEvenSupport f0 := fun α hα ↦
        have hpos : 0 < posCount ms qs α := by
          by_contra! h0; exact (posCount_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)).2 q hq hα
        have hcoeff := hpos_coeff α hpos
        mem_posEvenSupport_iff.mpr ⟨mem_support_iff.mpr hcoeff.ne', q.hsupp.1.1.1 α hα, hcoeff⟩
      have hβmem : q.β ∈ negSupport f0 := by
        have hneg : 0 < negCount qs q.β := by
          by_contra! h0; exact (negCount_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)) q hq rfl
        have hfc : f0.coeff q.β = -negCoeff qs q.β := by
          rw [← hsum, coeff_state, posCoeff_eq_zero_of_count ((hnc q.β).resolve_right hneg.ne'),
            zero_sub]
        by_cases hβev : EvenExponent q.β
        · have hdpos : ∀ q' ∈ qs, q'.β = q.β → 0 < q'.d := fun q' _ hβeq ↦ by
            have h := q'.hd; rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hβeq ▸ hβev) hn] at h
            exact h.1
          have hle : q.d ≤ negCoeff qs q.β := list_ite_le_sum qs (·.β = q.β) CircItem.d
            (fun q' hq' h ↦ (hdpos q' hq' h).le) hq rfl
          have hlt : f0.coeff q.β < 0 := by linarith [hdpos q hq rfl]
          exact mem_negSupport_iff.mpr ⟨mem_support_iff.mpr hlt.ne, fun h ↦ absurd h.2 hlt.not_gt⟩
        · have hne0 : f0.coeff q.β ≠ 0 := fun h0 ↦ by have := hsign q hq hβev; simp [h0] at this
          exact mem_negSupport_iff.mpr ⟨mem_support_iff.mpr hne0, fun h ↦ hβev h.1⟩
      exact ⟨hβmem, mem_circuitFamilies_iff.mpr ⟨hTsub, q.hsupp.1⟩⟩
    classical
    let groupQs (β : σ →₀ ℕ) (T : Finset (σ →₀ ℕ)) : List (CircItem σ) :=
      qs.filter fun q ↦ decide (q.β = β ∧ q.T = T)
    let g : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → MvPolynomial σ ℝ := fun β T ↦
      ((groupQs β T).map CircItem.poly).sum
    let e : (σ →₀ ℕ) → ℝ := fun α ↦ (ms.map fun m ↦ if m.α = α then m.c else 0).sum
    have hg_prop : ∀ β ∈ negSupport f0, ∀ T ∈ circuitFamilies f0 β,
        g β T = 0 ∨ ∃ (c : (σ →₀ ℕ) → ℝ) (d : ℝ), (∀ α ∈ T, 0 < c α) ∧
          (if EvenExponent β then 0 < d ∧ d ≤ circuitNumber c T β
           else 0 < d * (-f0.coeff β) ∧ |d| ≤ circuitNumber c T β) ∧
          g β T = circuitPoly c T d β := by
      intro β hβ T hT
      rcases hgrp : groupQs β T with _ | ⟨q₀, qs₀'⟩
      · left; simp [g, hgrp]
      · right
        have hmem_grp : ∀ q ∈ q₀ :: qs₀', q ∈ qs ∧ q.β = β ∧ q.T = T := fun q hq ↦ by
          have := List.mem_filter.mp (hgrp ▸ hq); exact ⟨this.1, of_decide_eq_true this.2⟩
        have hsuppT := isProperCircuitSupport_of_mem_circuitFamilies hβ hT
        have hcBT : ∀ α ∈ T, 0 < ((q₀ :: qs₀').map fun q ↦ q.c α).sum := fun α hα ↦ by
          have hq₀ := hmem_grp q₀ List.mem_cons_self
          have hnn : 0 ≤ (qs₀'.map fun q ↦ q.c α).sum := List.sum_nonneg fun r hr ↦ by
            rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
            exact (q.hc α ((hmem_grp q (List.mem_cons_of_mem _ hq)).2.2 ▸ hα)).le
          simp only [List.map_cons, List.sum_cons]; linarith [q₀.hc α (hq₀.2.2 ▸ hα)]
        have hbound_aux : ∀ (l : List (CircItem σ)), l ≠ [] → (∀ q ∈ l, q.β = β ∧ q.T = T) →
            ((l.map CircItem.poly).sum = circuitPoly (fun α ↦ (l.map fun q ↦ q.c α).sum) T
                (l.map CircItem.d).sum β) ∧
              |(l.map CircItem.d).sum| ≤
                circuitNumber (fun α ↦ (l.map fun q ↦ q.c α).sum) T β ∧
              (EvenExponent β → 0 < (l.map CircItem.d).sum) ∧
              (¬EvenExponent β → (∀ q ∈ l, q ∈ qs) →
                0 < (l.map CircItem.d).sum * (-f0.coeff β)) := by
          intro l hne hl; induction l with
          | nil => exact absurd rfl hne
          | cons q₁ ls ih =>
            rcases eq_or_ne ls [] with rfl | hls
            · obtain ⟨rfl, rfl⟩ := hl q₁ List.mem_cons_self
              refine ⟨by simp [CircItem.poly], by simpa using q₁.abs_d_le, fun hβev ↦ by
                  have h := q₁.hd; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hβev hn] at h
                  simpa using h.1,
                fun hβev hqs ↦ by simpa using hsign q₁ (hqs q₁ List.mem_cons_self) hβev⟩
            · obtain ⟨hpoly, hnum, hdpos, hdsign⟩ :=
                ih hls (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
              obtain ⟨hβ₁, hT₁⟩ := hl q₁ List.mem_cons_self
              have hq₁_poly : q₁.poly = circuitPoly q₁.c T q₁.d β := by
                simp [CircItem.poly, hβ₁, hT₁]
              refine ⟨by simp only [List.map_cons, List.sum_cons, hq₁_poly, hpoly, circuitPoly_def,
                  C_add, add_mul, Finset.sum_add_distrib]; ring,
                ?_, fun hβev ↦ by
                  have h₁ := q₁.hd
                  rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hβ₁ ▸ hβev) hn] at h₁
                  simp only [List.map_cons, List.sum_cons]; exact add_pos h₁.1 (hdpos hβev),
                fun hβev hqs ↦ by
                  simp only [List.map_cons, List.sum_cons, add_mul]
                  exact add_pos (hβ₁ ▸ hsign q₁ (hqs q₁ List.mem_cons_self) (hβ₁ ▸ hβev))
                    (hdsign hβev fun q hq ↦ hqs q (List.mem_cons_of_mem _ hq))⟩
              have hsum_num := hsuppT.1.circuitNumber_add_le (c₁ := fun α ↦ q₁.c α)
                (c₂ := fun α ↦ (ls.map fun q ↦ q.c α).sum)
                (fun α hα ↦ (q₁.hc α (hT₁ ▸ hα)).le) (fun α hα ↦ List.sum_nonneg fun r hr ↦ by
                  rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
                  exact (q.hc α ((hl q (List.mem_cons_of_mem _ hq)).2 ▸ hα)).le)
              simp only [List.map_cons, List.sum_cons]
              exact (abs_add_le _ _).trans ((add_le_add (by simpa [hβ₁, hT₁] using q₁.abs_d_le)
                hnum).trans hsum_num)
        obtain ⟨hpoly, hnum, hdpos, hdsign⟩ := hbound_aux (q₀ :: qs₀') (List.cons_ne_nil _ _)
          (fun q hq ↦ (hmem_grp q hq).2)
        refine ⟨_, _, hcBT, ?_, by simpa [g, hgrp] using hpoly⟩
        split_ifs with hβev
        · exact ⟨hdpos hβev, le_trans (le_abs_self _) hnum⟩
        · exact ⟨hdsign hβev fun q hq ↦ (hmem_grp q hq).1, hnum⟩
    have hdecomp : f0 = (∑ β ∈ negSupport f0, ∑ T ∈ circuitFamilies f0 β, g β T) +
        ∑ α ∈ posEvenSupport f0, C (e α) * monomial α 1 := by
      have hsum_ms : (ms.map MonoItem.poly).sum =
          ∑ α ∈ posEvenSupport f0, C (e α) * monomial α 1 := by
        ext γ; rw [msPoly_coeff, finsetSum_monomial_coeff]; split_ifs with hγ; · rfl
        · exact List.sum_eq_zero fun r hr ↦ by
            rcases List.mem_map.mp hr with ⟨m, hm, rfl⟩
            exact ite_eq_right_iff.mpr fun (he : m.α = γ) ↦ absurd (he ▸ hm_mem m hm) hγ
      rw [← hsum_ms, ← sum_filter_circs (negSupport f0) (circuitFamilies f0) qs hq_mem,
        add_comm, hsum]
    refine ⟨g, e, hg_prop, fun α _ ↦ list_ite_nonneg ms (·.α = α) MonoItem.c
        fun m _ _ ↦ m.c_pos.le, fun α hα ↦ ?_, hdecomp⟩
    have hα_rem := mem_remainingPosEvenSupport_iff.mp hα
    have hc := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff α) hdecomp
    have hg0 : (∑ β ∈ negSupport f0, ∑ T ∈ circuitFamilies f0 β, g β T).coeff α = 0 := by
      rw [coeff_sum]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
      rw [coeff_sum]; refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hαβ : α ≠ β := fun h ↦
        (mem_negSupport_iff.mp hβ).2 (h ▸ (mem_posEvenSupport_iff.mp hα_rem.1).2)
      rcases hg_prop β hβ T hT with h0 | ⟨c, d, _, _, hpoly⟩
      · simp [h0]
      · rw [hpoly, coeff_circuitPoly_of_notMem _ _ _ _ (hα_rem.2 β hβ T hT) hαβ]
    rw [mvpoly_coeff_add, hg0, zero_add, finsetSum_monomial_coeff,
      ite_eq_left_iff.mpr fun h ↦ absurd hα_rem.1 h] at hc; exact hc.symm
  · rintro ⟨g, e, hg, he, _, hsum⟩; rw [hsum]
    refine (soncCone σ).add_mem ?_ ?_
    · refine Finset.sum_induction _ (· ∈ soncCone σ)
        (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun β hβ ↦
        Finset.sum_induction _ (· ∈ soncCone σ)
          (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun T hT ↦ ?_
      rcases hg β hβ T hT with h0 | ⟨c, d, hc, hd, hpoly⟩
      · rw [h0]; exact zero_mem_soncCone
      · rw [hpoly]; refine subset_soncCone (isNonnegCircuit_circuitPoly
          (isProperCircuitSupport_of_mem_circuitFamilies hβ hT).1 hc ?_)
        split_ifs at hd ⊢ <;> exact hd.2
    · exact Finset.sum_induction _ (· ∈ soncCone σ)
        (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun α hα ↦
        subset_soncCone (isNonnegCircuit_monomial (he α hα) (mem_posEvenSupport_iff.mp hα).2.1)

/-- Corollary of `mem_soncCone_iff_decomposition` separating the unattached positive even-exponent
monomials `remainingPosEvenSupport f`, whose coefficients remain intact (`f.coeff α`). -/
theorem mem_soncCone_iff_remaining_decomposition [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    f ∈ soncCone σ ↔
      ∃ (g : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → MvPolynomial σ ℝ) (e : (σ →₀ ℕ) → ℝ),
        (∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
          g β T = 0 ∨
            ∃ (c : (σ →₀ ℕ) → ℝ) (d : ℝ),
              (∀ α ∈ T, 0 < c α) ∧
              (if EvenExponent β then 0 < d ∧ d ≤ circuitNumber c T β
               else 0 < d * (-f.coeff β) ∧ |d| ≤ circuitNumber c T β) ∧
              g β T = circuitPoly c T d β) ∧
        (∀ α ∈ posEvenSupport f \ remainingPosEvenSupport f, 0 ≤ e α) ∧
        f = (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, g β T) +
            (∑ α ∈ posEvenSupport f \ remainingPosEvenSupport f, C (e α) * monomial α 1) +
            ∑ α ∈ remainingPosEvenSupport f, C (f.coeff α) * monomial α 1 := by
  have hsub : remainingPosEvenSupport f ⊆ posEvenSupport f := Finset.sdiff_subset
  constructor
  · intro hf; obtain ⟨g, e, hg, he, hrem, hsum⟩ := (mem_soncCone_iff_decomposition f).mp hf
    refine ⟨g, e, hg, fun α hα ↦ he α (Finset.mem_sdiff.mp hα).1, ?_⟩
    nth_rw 1 [hsum]; rw [add_assoc, ← Finset.sum_sdiff hsub]
    congr 2; exact Finset.sum_congr rfl fun α hα ↦ by rw [hrem α hα]
  · rintro ⟨g, e, hg, he, hsum⟩
    let e' : (σ →₀ ℕ) → ℝ := fun α ↦ if α ∈ remainingPosEvenSupport f then f.coeff α else e α
    refine (mem_soncCone_iff_decomposition f).mpr ⟨g, e', hg, fun α hα ↦ ?_, fun α hα ↦ ?_, ?_⟩
    · dsimp only [e']; split_ifs with hr
      · exact (mem_posEvenSupport_iff.mp hα).2.2.le
      · exact he α (Finset.mem_sdiff.mpr ⟨hα, hr⟩)
    · simp [e', hα]
    · nth_rw 1 [hsum]; rw [add_assoc, ← Finset.sum_sdiff hsub]
      have h1 : ∑ α ∈ remainingPosEvenSupport f, C (e' α) * monomial α 1 =
          ∑ α ∈ remainingPosEvenSupport f, C (f.coeff α) * monomial α 1 :=
        Finset.sum_congr rfl fun α hα ↦ by simp [e', hα]
      have h2 : ∑ α ∈ posEvenSupport f \ remainingPosEvenSupport f, C (e' α) * monomial α 1 =
          ∑ α ∈ posEvenSupport f \ remainingPosEvenSupport f, C (e α) * monomial α 1 :=
        Finset.sum_congr rfl fun α hα ↦ by simp [e', (Finset.mem_sdiff.mp hα).2]
      rw [h1, h2]

end CancellationFreeDecomposition

/-! ### Benchmark Witness: Cancellation Elimination on `Fin 2` -/

section BenchmarkWitness

/-- Sum of the Motzkin circuit polynomial and `x^2 y^2`, exhibiting cancellation at `(2, 2)`. -/
noncomputable def motzkinPlusMonomial : MvPolynomial (Fin 2) ℝ :=
  circuitPoly (fun _ ↦ (1 : ℝ)) {motzkinAlpha1, motzkinAlpha2, 0} 3 motzkinBeta +
    C 1 * monomial motzkinBeta 1

/-- Adding `x^2 y^2` to the Motzkin polynomial creates term cancellation at `(2, 2)`, yet the sum
lies in `soncCone (Fin 2)` and admits a cancellation-free decomposition. -/
theorem motzkin_plus_monomial_mem_soncCone : motzkinPlusMonomial ∈ soncCone (Fin 2) :=
  (soncCone (Fin 2)).add_mem motzkin_mem_soncCone
    (subset_soncCone (isNonnegCircuit_monomial zero_le_one evenExponent_motzkinBeta))

/-- Existence of a cancellation-free SONC decomposition for `motzkinPlusMonomial` via
`mem_soncCone_iff_decomposition`. -/
theorem motzkin_plus_monomial_has_cancellation_free_decomp :
    ∃ (g : (Fin 2 →₀ ℕ) → Finset (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℝ)
      (e : (Fin 2 →₀ ℕ) → ℝ),
      (∀ β ∈ negSupport motzkinPlusMonomial,
        ∀ T ∈ circuitFamilies motzkinPlusMonomial β, g β T = 0 ∨
          ∃ c d, (∀ α ∈ T, 0 < c α) ∧
            (if EvenExponent β then 0 < d ∧ d ≤ circuitNumber c T β
             else 0 < d * (-motzkinPlusMonomial.coeff β) ∧ |d| ≤ circuitNumber c T β) ∧
            g β T = circuitPoly c T d β) ∧
      (∀ α ∈ posEvenSupport motzkinPlusMonomial, 0 ≤ e α) ∧
      (∀ α ∈ remainingPosEvenSupport motzkinPlusMonomial, e α = motzkinPlusMonomial.coeff α) ∧
      motzkinPlusMonomial =
        (∑ β ∈ negSupport motzkinPlusMonomial,
          ∑ T ∈ circuitFamilies motzkinPlusMonomial β, g β T) +
          ∑ α ∈ posEvenSupport motzkinPlusMonomial, C (e α) * monomial α 1 :=
  (mem_soncCone_iff_decomposition motzkinPlusMonomial).mp motzkin_plus_monomial_mem_soncCone

end BenchmarkWitness

end Optimization.SONC
