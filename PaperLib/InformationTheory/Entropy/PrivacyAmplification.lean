/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Entropy.InformationReconciliation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Leftover Hash Lemma and Privacy Amplification with Side-Message Leakage

This module proves the finite-blocklength conditional leftover hash lemma with side-message leakage
for arbitrary $2$-universal hash families `HashFamily.IsUniversalHashFamily` and derives asymptotic
i.i.d. privacy amplification under arbitrary randomized side-message leakage at any key-plus-leakage
rate strictly below the base-$2$ conditional Shannon entropy `InformationTheory.pmfCondEntropy2`,
all under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.privacyAmplificationRealView`: real adversary-key joint view
  `(h x, (w, c, h))` induced by a joint distribution `P : PMF (X × W × C)` and uniform hash
  choice `h ∈ H`.
* `PaperLib.InformationTheory.privacyAmplificationIdealView`: ideal adversary-key joint view
  pairing an independent uniform key on `K` with the marginal distribution of `(W, C, h)`.

## Main results

* `PaperLib.InformationTheory.privacyAmplificationRealView_def`,
  `PaperLib.InformationTheory.privacyAmplificationIdealView_def`: definitional unfoldings of the
  real and ideal adversary-key views.
* `PaperLib.InformationTheory.leftoverHash_leakage_statisticalDistance_le`: finite-blocklength
  conditional leftover hash lemma with side-message leakage.
* `PaperLib.InformationTheory.privacyAmplification_iid_le`: asymptotic i.i.d. privacy
  amplification under arbitrary randomized side-message channels
  `leak : (Fin m → X) × (Fin m → Z) → PMF C` and arbitrary $2$-universal hash families
  `H : Finset ((Fin m → X) → (Fin l → Bool))`.

## References

* C. H. Bennett, G. Brassard, C. Crépeau, and U. M. Maurer, *Generalized privacy amplification*,
  IEEE Trans. Inform. Theory **41** (1995), no. 6, 1915–1923, `doi:10.1109/18.476316`.
* Y. Dodis, R. Ostrovsky, L. Reyzin, and A. Smith, *Fuzzy extractors: How to generate strong
  keys from biometrics and other noisy data*, SIAM J. Comput. **38** (2008), no. 1, 97–139,
  `doi:10.1137/060651380`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, `ISBN 978-0-471-24195-9`, `doi:10.1002/047174882x`.
* S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science,
  Now Publishers, 2012, `doi:10.1561/0400000010`.
-/

public section
noncomputable section

open scoped BigOperators
open Filter InformationTheory Set

namespace PaperLib.InformationTheory

section Views
variable {X W C K : Type*} [Fintype K] [DecidableEq K]

/-- Real adversary-key joint view $(h(X), (W, C, h))$ induced by a joint source-side-leakage
distribution `P : PMF (X × W × C)` and a uniform choice `h ∈ H` from a $2$-universal hash family
`H : Finset (X → K)`. -/
def privacyAmplificationRealView (P : PMF (X × W × C)) {H : Finset (X → K)}
    (hH : HashFamily.IsUniversalHashFamily H) : PMF (K × (W × C × ↥H)) :=
  let _ : Nonempty ↥H := hH.nonempty.to_subtype
  P.bind fun xwc ↦ (PMF.uniformFintype ↥H).map fun h ↦ (h.1 xwc.1, (xwc.2.1, xwc.2.2, h))

/-- Definitional unfolding of `privacyAmplificationRealView`. -/
lemma privacyAmplificationRealView_def (P : PMF (X × W × C)) {H : Finset (X → K)}
    (hH : HashFamily.IsUniversalHashFamily H) :
    privacyAmplificationRealView P hH =
      let _ : Nonempty ↥H := hH.nonempty.to_subtype
      P.bind fun xwc ↦ (PMF.uniformFintype ↥H).map fun h ↦
        (h.1 xwc.1, (xwc.2.1, xwc.2.2, h)) := by rfl

/-- Ideal adversary-key joint view $U_K \otimes P_{W, C, H}$ pairing an independent uniform key
on `K` with the marginal distribution of `(W, C, h)` from `privacyAmplificationRealView P hH`. -/
def privacyAmplificationIdealView (P : PMF (X × W × C)) {H : Finset (X → K)}
    (hH : HashFamily.IsUniversalHashFamily H) : PMF (K × (W × C × ↥H)) :=
  (@PMF.uniformFintype K _ hH.nonempty_codomain).prod
    ((privacyAmplificationRealView P hH).map Prod.snd)

/-- Definitional unfolding of `privacyAmplificationIdealView`. -/
lemma privacyAmplificationIdealView_def (P : PMF (X × W × C)) {H : Finset (X → K)}
    (hH : HashFamily.IsUniversalHashFamily H) :
    privacyAmplificationIdealView P hH =
      (@PMF.uniformFintype K _ hH.nonempty_codomain).prod
        ((privacyAmplificationRealView P hH).map Prod.snd) := by rfl

end Views

section FiniteBlockLeftoverHash

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s f g)

private lemma uhf_fiber_l2_le {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K]
    {H : Finset (X → K)} (hH : HashFamily.IsUniversalHashFamily H)
    (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) :
    (H.card : ℝ)⁻¹ * ∑ h ∈ H, ∑ k : K,
        ((∑ x ∈ Finset.univ.filter (fun x ↦ h x = k), q x) -
          (∑ x : X, q x) / (Fintype.card K : ℝ)) ^ 2 ≤
      ∑ x : X, q x ^ 2 := by
  classical
  have hH_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH.nonempty.card_pos
  have : Nonempty K := hH.nonempty_codomain
  have hK_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := (Fintype.card K : ℝ)⁻¹
  let ψ : (X → K) → K → X → ℝ := fun h k x ↦ (if h x = k then (1 : ℝ) else 0) - c
  have hlin : ∀ (h : X → K) (k : K),
      (∑ x ∈ Finset.univ.filter (fun x ↦ h x = k), q x) -
        (∑ x : X, q x) / (Fintype.card K : ℝ) = ∑ x : X, q x * ψ h k x := fun h k ↦ by
    rw [Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [ψ, c]; split_ifs <;> ring
  have hinner_prod : ∀ (h : X → K) (x₁ x₂ : X),
      ∑ k : K, ψ h k x₁ * ψ h k x₂ = (if h x₁ = h x₂ then (1 : ℝ) else 0) - c :=
    fun h x₁ x₂ ↦ by
      have hsum_ind : ∀ x : X, ∑ k : K, (if h x = k then (1 : ℝ) else 0) = 1 := fun x ↦ by
        simp [eq_comm]
      have hsum_pair : ∑ k : K, (if h x₁ = k then (1 : ℝ) else 0) *
          (if h x₂ = k then (1 : ℝ) else 0) = if h x₁ = h x₂ then (1 : ℝ) else 0 := by
        simp [eq_comm]
      have hexp : ∀ k : K, ψ h k x₁ * ψ h k x₂ =
          (if h x₁ = k then (1 : ℝ) else 0) * (if h x₂ = k then (1 : ℝ) else 0) -
          (if h x₁ = k then (1 : ℝ) else 0) * c -
          (if h x₂ = k then (1 : ℝ) else 0) * c + c ^ 2 := fun k ↦ by dsimp [ψ]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hsum_pair, hsum_ind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [c]; field_simp [hK_pos.ne']; ring
  have hexpand : ∀ h : X → K,
      ∑ k : K, (∑ x : X, q x * ψ h k x) ^ 2 =
        ∑ x₁ : X, ∑ x₂ : X, q x₁ * q x₂ * ((if h x₁ = h x₂ then (1 : ℝ) else 0) - c) :=
    fun h ↦ by
      have hsq : ∀ k : K, (∑ x : X, q x * ψ h k x) ^ 2 =
          ∑ x₁ : X, ∑ x₂ : X, q x₁ * q x₂ * (ψ h k x₁ * ψ h k x₂) := fun k ↦ by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
      simp_rw [hsq]
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset K))]
      exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by
        rw [← Finset.mul_sum, hinner_prod]
  simp_rw [hlin, hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := H)]
  have hpair_bound : ∀ x₁ x₂ : X,
      ∑ h ∈ H, (H.card : ℝ)⁻¹ * (q x₁ * q x₂ * ((if h x₁ = h x₂ then (1 : ℝ) else 0) - c)) ≤
        if x₁ = x₂ then q x₁ ^ 2 else 0 := fun x₁ x₂ ↦ by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    by_cases h12 : x₁ = x₂
    · subst h12; simp only [↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      have hc_nn : 0 ≤ c := inv_nonneg.mpr hK_pos.le
      have h1 : (H.card : ℝ)⁻¹ * (q x₁ * q x₁ * ((H.card : ℝ) * (1 - c))) =
          q x₁ ^ 2 * (1 - c) := by field_simp [hH_pos.ne']
      rw [h1]
      exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
    · simp only [h12, ↓reduceIte]
      have havg : (H.card : ℝ)⁻¹ * ∑ h ∈ H, ((if h x₁ = h x₂ then (1 : ℝ) else 0) - c) ≤ 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, mul_one, nsmul_eq_mul]
        have hcoll := hH.collision_prob_le h12
        have hrew : (H.card : ℝ)⁻¹ * (((H.filter fun h ↦ h x₁ = h x₂).card : ℝ) -
            (H.card : ℝ) * c) =
            ((H.filter fun h ↦ h x₁ = h x₂).card : ℝ) / (H.card : ℝ) -
              1 / (Fintype.card K : ℝ) := by
          dsimp only [c]; field_simp [hH_pos.ne']
        rw [hrew]; linarith
      have hrew2 : (H.card : ℝ)⁻¹ * (q x₁ * q x₂ *
          ∑ h ∈ H, ((if h x₁ = h x₂ then (1 : ℝ) else 0) - c)) =
          (q x₁ * q x₂) * ((H.card : ℝ)⁻¹ *
            ∑ h ∈ H, ((if h x₁ = h x₂ then (1 : ℝ) else 0) - c)) := by ring
      rw [hrew2]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq x₁) (hq x₂)) havg
  calc ∑ x₁ : X, ∑ x₂ : X, ∑ h ∈ H, (H.card : ℝ)⁻¹ *
          (q x₁ * q x₂ * ((if h x₁ = h x₂ then (1 : ℝ) else 0) - c))
      ≤ ∑ x₁ : X, ∑ x₂ : X, if x₁ = x₂ then q x₁ ^ 2 else 0 :=
        Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ hpair_bound x₁ x₂
    _ = ∑ x₁ : X, q x₁ ^ 2 := Finset.sum_congr rfl fun x₁ _ ↦ by simp

private lemma uhf_fiber_l1_le {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K]
    {H : Finset (X → K)} (hH : HashFamily.IsUniversalHashFamily H)
    (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) :
    (H.card : ℝ)⁻¹ * ∑ h ∈ H, ∑ k : K,
        |(∑ x ∈ Finset.univ.filter (fun x ↦ h x = k), q x) -
          (∑ x : X, q x) / (Fintype.card K : ℝ)| ≤
      Real.sqrt ((Fintype.card K : ℝ) * ∑ x : X, q x ^ 2) := by
  have hH_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH.nonempty.card_pos
  let S : Finset ((X → K) × K) := H ×ˢ Finset.univ
  let δf : ((X → K) × K) → ℝ := fun hk ↦
    |(∑ x ∈ Finset.univ.filter (fun x ↦ hk.1 x = hk.2), q x) -
      (∑ x : X, q x) / (Fintype.card K : ℝ)|
  have hsum_S : ∑ h ∈ H, ∑ k : K, |(∑ x ∈ Finset.univ.filter (fun x ↦ h x = k), q x) -
      (∑ x : X, q x) / (Fintype.card K : ℝ)| = ∑ hk ∈ S, 1 * δf hk := by
    rw [Finset.sum_product]; simp [δf]
  have hsq_S : ∑ hk ∈ S, (δf hk) ^ 2 = ∑ h ∈ H, ∑ k : K,
      ((∑ x ∈ Finset.univ.filter (fun x ↦ h x = k), q x) -
        (∑ x : X, q x) / (Fintype.card K : ℝ)) ^ 2 := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ sq_abs _
  have h1_S : ∑ _ ∈ S, (1 : ℝ) ^ 2 = (H.card : ℝ) * (Fintype.card K : ℝ) := by
    simp [S]
  have hcs := sum_mul_le_sqrt_mul_sqrt S (fun _ ↦ 1) δf
  rw [← hsum_S, h1_S, hsq_S] at hcs
  set Sq := ∑ h ∈ H, ∑ k : K,
    ((∑ x ∈ Finset.univ.filter (fun x ↦ h x = k), q x) -
      (∑ x : X, q x) / (Fintype.card K : ℝ)) ^ 2
  have hsqrt_id : (H.card : ℝ)⁻¹ * (Real.sqrt ((H.card : ℝ) * (Fintype.card K : ℝ)) *
      Real.sqrt Sq) = Real.sqrt ((Fintype.card K : ℝ) * ((H.card : ℝ)⁻¹ * Sq)) := by
    have hinv : (H.card : ℝ)⁻¹ = Real.sqrt (((H.card : ℝ)⁻¹) ^ 2) :=
      (Real.sqrt_sq (inv_nonneg.mpr hH_pos.le)).symm
    conv_lhs => rw [hinv]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (H.card : ℝ) * (Fintype.card K : ℝ)),
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [hH_pos.ne']
  calc (H.card : ℝ)⁻¹ * ∑ h ∈ H, ∑ k : K,
          |(∑ x ∈ Finset.univ.filter (fun x ↦ h x = k), q x) -
            (∑ x : X, q x) / (Fintype.card K : ℝ)|
      ≤ (H.card : ℝ)⁻¹ * (Real.sqrt ((H.card : ℝ) * (Fintype.card K : ℝ)) * Real.sqrt Sq) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hH_pos.le)
    _ = Real.sqrt ((Fintype.card K : ℝ) * ((H.card : ℝ)⁻¹ * Sq)) := hsqrt_id
    _ ≤ Real.sqrt ((Fintype.card K : ℝ) * ∑ x : X, q x ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (uhf_fiber_l2_le hH q hq)
          (Nat.cast_nonneg _))

private lemma pmf_map_apply_eq_zero {α β : Type*} (p : PMF α) (f : α → β) {b : β}
    (h : ∀ a, b ≠ f a) : (p.map f) b = 0 := by
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro a
  simp [h a]

private lemma realView_toReal_apply {X W C K : Type*} [Fintype X] [Finite W] [Finite C]
    [Fintype K] [DecidableEq K] (P : PMF (X × W × C)) {H : Finset (X → K)}
    (hH : HashFamily.IsUniversalHashFamily H) (k : K) (w : W) (c : C) (h : ↥H) :
    (privacyAmplificationRealView P hH (k, (w, c, h))).toReal =
      (H.card : ℝ)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : X ↦ h.1 x = k),
        (P (x, w, c)).toReal := by
  classical
  cases nonempty_fintype W; cases nonempty_fintype C
  let _ : Nonempty ↥H := hH.nonempty.to_subtype
  rw [privacyAmplificationRealView_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (P.apply_ne_top _) (PMF.apply_ne_top _ _),
    Fintype.sum_prod_type]
  have hx_row : ∀ x : X, (∑ wc : W × C,
      (P (x, wc) * ((PMF.uniformFintype ↥H).map
        (fun h' : ↥H ↦ (h'.1 x, (wc.1, wc.2, h'))) (k, (w, c, h)))).toReal) =
      if h.1 x = k then (P (x, w, c)).toReal * (H.card : ℝ)⁻¹ else 0 := fun x ↦ by
    rw [Finset.sum_eq_single (w, c)]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single h]
      · simp only [PMF.uniformFintype_apply, Fintype.card_coe, Prod.mk.injEq, and_true]
        by_cases hkx : h.1 x = k
        · subst hkx
          simp only [↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        · have hkx' : ¬ k = h.1 x := fun heq ↦ hkx heq.symm
          simp only [hkx, hkx', ↓reduceIte, mul_zero, ENNReal.toReal_zero]
      · intro h' _ hh'; simp [hh'.symm]
      · intro hh; exact (hh (Finset.mem_univ _)).elim
    · rintro ⟨w', c'⟩ _ hwc
      have h0 : (PMF.uniformFintype ↥H).map
          (fun h' : ↥H ↦ (h'.1 x, (w', c', h'))) (k, (w, c, h)) = 0 :=
        pmf_map_apply_eq_zero _ _ fun h' heq ↦ by
          have h3 := Prod.mk.inj (Prod.mk.inj heq).2
          exact hwc (Prod.ext h3.1.symm (Prod.mk.inj h3.2).1.symm)
      simp [h0]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hx_row, Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring

private lemma idealView_toReal_apply {X W C K : Type*} [Fintype X] [Finite W] [Finite C]
    [Fintype K] [DecidableEq K] (P : PMF (X × W × C)) {H : Finset (X → K)}
    (hH : HashFamily.IsUniversalHashFamily H) (k : K) (w : W) (c : C) (h : ↥H) :
    (privacyAmplificationIdealView P hH (k, (w, c, h))).toReal =
      (H.card : ℝ)⁻¹ * ((∑ x : X, (P (x, w, c)).toReal) / (Fintype.card K : ℝ)) := by
  cases nonempty_fintype W; cases nonempty_fintype C
  let _ : Nonempty K := hH.nonempty_codomain
  rw [privacyAmplificationIdealView_def, PMF.prod_apply, PMF.uniformFintype_apply,
    PMF.map_snd_apply_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _]
  simp_rw [realView_toReal_apply P hH _ w c h, ← Finset.mul_sum]
  have hpart : ∑ k' : K, ∑ x ∈ Finset.univ.filter (fun x : X ↦ h.1 x = k'),
      (P (x, w, c)).toReal = ∑ x : X, (P (x, w, c)).toReal :=
    Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (h.1 x)) _
  rw [hpart]; ring

private lemma sum_weighted_fiber_l1_le {X W C K : Type*} [Fintype X] [Fintype W] [Fintype C]
    [Fintype K] [DecidableEq K] {H : Finset (X → K)} (hH : HashFamily.IsUniversalHashFamily H)
    (q : X → W → C → ℝ) (hq : ∀ x w c, 0 ≤ q x w c) (wt : W → ℝ)
    (hwt_nn : ∀ w, 0 ≤ wt w) (hwt_sum : ∑ w : W, wt w ≤ 1)
    (hsupp : ∀ x w c, wt w = 0 → q x w c = 0) :
    (1 / 2 : ℝ) * ∑ w : W, ∑ c : C, (H.card : ℝ)⁻¹ * ∑ h ∈ H, ∑ k : K,
        |(∑ x ∈ Finset.univ.filter (fun x : X ↦ h x = k), q x w c) -
          (∑ x : X, q x w c) / (Fintype.card K : ℝ)| ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card C : ℝ) * (Fintype.card K : ℝ) *
        ∑ w : W, (∑ x : X, (∑ c : C, q x w c) ^ 2) / wt w) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hstep1 : ∀ wc : W × C,
      (H.card : ℝ)⁻¹ * ∑ h ∈ H, ∑ k : K,
        |(∑ x ∈ Finset.univ.filter (fun x : X ↦ h x = k), q x wc.1 wc.2) -
          (∑ x : X, q x wc.1 wc.2) / (Fintype.card K : ℝ)| ≤
      Real.sqrt (wt wc.1) *
        Real.sqrt ((Fintype.card K : ℝ) * (∑ x : X, q x wc.1 wc.2 ^ 2) / wt wc.1) :=
    fun ⟨w, c⟩ ↦ by
      refine (uhf_fiber_l1_le hH (fun x ↦ q x w c) (fun x ↦ hq x w c)).trans (le_of_eq ?_)
      by_cases hw0 : wt w = 0
      · have hq0 : ∀ x, q x w c = 0 := fun x ↦ hsupp x w c hw0
        simp [hw0, hq0]
      · rw [← Real.sqrt_mul (hwt_nn w)]
        exact congrArg Real.sqrt (by field_simp)
  have ha_sq : ∑ wc : W × C, Real.sqrt (wt wc.1) ^ 2 ≤ (Fintype.card C : ℝ) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ w : W, ∑ _ : C, Real.sqrt (wt w) ^ 2 = (Fintype.card C : ℝ) * wt w := fun w ↦ by
      simp [Real.sq_sqrt (hwt_nn w)]
    change ∑ w : W, ∑ _ : C, Real.sqrt (wt w) ^ 2 ≤ _
    simp_rw [h1, ← Finset.mul_sum]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hwt_sum (Nat.cast_nonneg (Fintype.card C))
  have hb_sq : ∑ wc : W × C,
      Real.sqrt ((Fintype.card K : ℝ) * (∑ x : X, q x wc.1 wc.2 ^ 2) / wt wc.1) ^ 2 ≤
      (Fintype.card K : ℝ) * ∑ w : W, (∑ x : X, (∑ c : C, q x w c) ^ 2) / wt w := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hterm : ∀ c : C,
        Real.sqrt ((Fintype.card K : ℝ) * (∑ x : X, q x w c ^ 2) / wt w) ^ 2 =
          (Fintype.card K : ℝ) * (∑ x : X, q x w c ^ 2) / wt w := fun c ↦
      Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hwt_nn w))
    change ∑ c : C, Real.sqrt ((Fintype.card K : ℝ) * (∑ x : X, q x w c ^ 2) / wt w) ^ 2 ≤ _
    simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ?_ (hwt_nn w)) (Nat.cast_nonneg _)
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sum_sq_le_sq_sum_of_nonneg fun c _ ↦ hq x w c
  have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (W × C))
    (fun wc ↦ Real.sqrt (wt wc.1))
    (fun wc ↦ Real.sqrt ((Fintype.card K : ℝ) * (∑ x : X, q x wc.1 wc.2 ^ 2) / wt wc.1))
  refine ((Fintype.sum_prod_type _).symm.trans_le
    ((Finset.sum_le_sum fun wc _ ↦ hstep1 wc).trans hcs)).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt ha_sq) (Real.sqrt_le_sqrt hb_sq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]

private lemma statisticalDistance_realView_idealView_eq {X W C K : Type*}
    [Fintype X] [Fintype W] [Fintype C] [Fintype K] [DecidableEq K]
    (P : PMF (X × W × C)) {H : Finset (X → K)} (hH : HashFamily.IsUniversalHashFamily H) :
    Computability.statisticalDistance
        (privacyAmplificationRealView P hH) (privacyAmplificationIdealView P hH) =
      (1 / 2 : ℝ) * ∑ w : W, ∑ c : C, (H.card : ℝ)⁻¹ * ∑ h ∈ H, ∑ k : K,
        |(∑ x ∈ Finset.univ.filter (fun x : X ↦ h x = k), (P (x, w, c)).toReal) -
          (∑ x : X, (P (x, w, c)).toReal) / (Fintype.card K : ℝ)| := by
  have hH_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH.nonempty.card_pos
  rw [Computability.statisticalDistance_def, Fintype.sum_prod_type_right]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort H]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realView_toReal_apply, idealView_toReal_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hH_pos.le)]

/-- **Finite-Block Conditional Leftover Hash Lemma with Side-Message Leakage**: for any joint
distribution `P : PMF (X × W × C)` on finite alphabets and any $2$-universal hash family
`H : Finset (X → K)`, the statistical distance between the real adversary-key view
$(h(X), (W, C, h))$ and the ideal uniform-key product view $U_K \otimes P_{W, C, H}$ is bounded in
terms of $|C|$, $|K|$, and the conditional collision sum of $(X, W)$. -/
theorem leftoverHash_leakage_statisticalDistance_le {X W C K : Type*}
    [Fintype X] [Fintype W] [Fintype C] [Fintype K] [DecidableEq K]
    (P : PMF (X × W × C)) {H : Finset (X → K)} (hH : HashFamily.IsUniversalHashFamily H) :
    Computability.statisticalDistance
        (privacyAmplificationRealView P hH) (privacyAmplificationIdealView P hH) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card C : ℝ) * (Fintype.card K : ℝ) *
        ∑ w : W, if P.map (fun t ↦ t.2.1) w = 0 then 0 else
          (∑ x : X, ((P.map (fun t ↦ (t.1, t.2.1)) (x, w)).toReal) ^ 2) /
            (P.map (fun t ↦ t.2.1) w).toReal) := by
  classical
  have hmarg_xw : ∀ (x : X) (w : W),
      (P.map (fun t ↦ (t.1, t.2.1)) (x, w)).toReal = ∑ c : C, (P (x, w, c)).toReal :=
    fun x w ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
        split_ifs <;> [exact P.apply_ne_top _; exact ENNReal.zero_ne_top],
        Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
        · simp
        · intro w' _ hw'; refine Finset.sum_eq_zero fun c _ ↦ by simp [hw'.symm]
        · intro hw; exact (hw (Finset.mem_univ _)).elim
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun wc _ ↦ by simp [hx'.symm]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
  have hmarg_w : ∀ w : W,
      (P.map (fun t ↦ t.2.1) w).toReal = ∑ x : X, ∑ c : C, (P (x, w, c)).toReal := fun w ↦ by
    have hcomp : P.map (fun t ↦ t.2.1) = (P.map (fun t ↦ (t.1, t.2.1))).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, PMF.map_snd_apply_fintype,
      ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _]
    exact Finset.sum_congr rfl fun x _ ↦ hmarg_xw x w
  have hsupp : ∀ x w c, (P.map (fun t ↦ t.2.1) w).toReal = 0 → (P (x, w, c)).toReal = 0 :=
    fun x w c hw0 ↦ by
      rw [hmarg_w] at hw0
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hw0 x (Finset.mem_univ x)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
        hx0 c (Finset.mem_univ c)
  have hwt_sum : ∑ w : W, (P.map (fun t : X × W × C ↦ t.2.1) w).toReal ≤ 1 := by
    let P_W : PMF W := P.map fun t : X × W × C ↦ t.2.1
    exact (PMF.sum_toReal_eq_one P_W).le
  rw [statisticalDistance_realView_idealView_eq P hH]
  refine (sum_weighted_fiber_l1_le hH (fun x w c ↦ (P (x, w, c)).toReal)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg) (fun w ↦ (P.map (fun t ↦ t.2.1) w).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) hwt_sum hsupp).trans ?_
  have hsum_eq :
      (∑ w : W, (∑ x : X, (∑ c : C, (P (x, w, c)).toReal) ^ 2) /
        (P.map (fun t ↦ t.2.1) w).toReal) =
      ∑ w : W, if P.map (fun t ↦ t.2.1) w = 0 then 0 else
        (∑ x : X, ((P.map (fun t ↦ (t.1, t.2.1)) (x, w)).toReal) ^ 2) /
          (P.map (fun t ↦ t.2.1) w).toReal := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : P.map (fun t ↦ t.2.1) w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [hmarg_xw]
  rw [hsum_eq]

end FiniteBlockLeftoverHash

section AsymptoticPrivacyAmplification

/-- **Asymptotic i.i.d. Privacy Amplification with Arbitrary Side-Message Channel**: for any
`P₀ : PMF (X × Z)` on finite nonempty alphabets, rate slack `Δ > 0`, and security threshold
`δ > 0`, for sufficiently large blocklength `m : ℕ`, any key length `l : ℕ`, finite leakage
alphabet `C`, side-message rate bound `l + log₂ |C| ≤ m * (H₂(X | Z) - Δ)`, randomized leakage
channel `leak : (Fin m → X) × (Fin m → Z) → PMF C`, and $2$-universal hash family
`H : Finset ((Fin m → X) → (Fin l → Bool))` achieve key-indistinguishability within statistical
distance `δ`. -/
theorem privacyAmplification_iid_le {X Z : Type*} [Fintype X] [Nonempty X]
    [Fintype Z] [Nonempty Z] (P₀ : PMF (X × Z)) {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ (l : ℕ) {C : Type*} [Fintype C],
        (l : ℝ) + Real.logb 2 (Fintype.card C) ≤ (m : ℝ) * (pmfCondEntropy2 P₀ - Δ) →
        ∀ (leak : (Fin m → X) × (Fin m → Z) → PMF C)
          {H : Finset ((Fin m → X) → (Fin l → Bool))}
          (hH : HashFamily.IsUniversalHashFamily H),
          let P_xz : PMF ((Fin m → X) × (Fin m → Z)) :=
            (PMF.pi fun _ : Fin m ↦ P₀).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
          let P_joint : PMF ((Fin m → X) × (Fin m → Z) × C) :=
            P_xz.bind fun xz ↦ (leak xz).map fun c ↦ (xz.1, xz.2, c)
          Computability.statisticalDistance
            (privacyAmplificationRealView P_joint hH)
            (privacyAmplificationIdealView P_joint hH) ≤ δ := by
  -- Step 1: Set rate slack and pass to large blocklengths via Chebyshev & exponential decay.
  let η := Δ / 2; have hη : 0 < η := half_pos hΔ
  let V := ∑ a : X × Z, (P₀ a).toReal * (condSurprisal2 P₀ a - pmfCondEntropy2 P₀) ^ 2
  have hcheb_lim : Filter.Tendsto (fun m : ℕ ↦ V / ((m : ℝ) * η ^ 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (V / η ^ 2) * (1 / (m : ℝ))) Filter.atTop
        (nhds ((V / η ^ 2) * 0)) := tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
    rw [mul_zero] at h1; exact h1.congr fun m ↦ by ring
  have hexp_lim : Filter.Tendsto
      (fun m : ℕ ↦ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (Δ / 4)) ^ m)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity : 0 < Δ / 4)))
  filter_upwards [Filter.eventually_ge_atTop 1, hcheb_lim.eventually (ge_mem_nhds (half_pos hδ)),
    hexp_lim.eventually (ge_mem_nhds (half_pos hδ))] with m hm hV_le hexp_le
  intro l C _ hl leak H hH P_xz P_joint
  classical
  have hH_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH.nonempty.card_pos
  have hK_pos : (0 : ℝ) < Fintype.card (Fin l → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  rcases isEmpty_or_nonempty C with hC_empty | hC_ne
  · obtain ⟨c₀, _⟩ := (leak (Classical.arbitrary _, Classical.arbitrary _)).support_nonempty
    exact (IsEmpty.false c₀).elim
  have hC_pos : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  let tup : (Fin m → X) → (Fin m → Z) → (Fin m → X × Z) := fun xVec zVec i ↦ (xVec i, zVec i)
  have hP_xz_apply : ∀ (xVec : Fin m → X) (zVec : Fin m → Z),
      P_xz (xVec, zVec) = PMF.pi (fun _ : Fin m ↦ P₀) (tup xVec zVec) := fun xVec zVec ↦ by
    dsimp only [P_xz]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (tup xVec zVec)]
    · simp [tup]
    · intro w _ hw
      have hne : ¬ (xVec, zVec) = (fun i ↦ (w i).1, fun i ↦ (w i).2) := fun h ↦ hw <| funext
        fun i ↦ Prod.ext (congrFun (Prod.mk.inj h).1 i).symm (congrFun (Prod.mk.inj h).2 i).symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hP_joint_sum_c : ∀ (xVec : Fin m → X) (zVec : Fin m → Z),
      ∑ c : C, (P_joint (xVec, zVec, c)).toReal =
        (PMF.pi (fun _ : Fin m ↦ P₀) (tup xVec zVec)).toReal := fun xVec zVec ↦ by
    have hpt : ∀ c : C, (P_joint (xVec, zVec, c)).toReal =
        (PMF.pi (fun _ : Fin m ↦ P₀) (tup xVec zVec)).toReal * (leak (xVec, zVec) c).toReal :=
      fun c ↦ by
        dsimp only [P_joint]
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top
            (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Finset.sum_eq_single (xVec, zVec)]
        · rw [hP_xz_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single c]
          · simp [ENNReal.toReal_mul]
          · intro c' _ hc'; simp [hc'.symm]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · rintro ⟨x', z'⟩ _ hne
          have h0 : (leak (x', z')).map (fun c' ↦ (x', z', c')) (xVec, zVec, c) = 0 :=
            pmf_map_apply_eq_zero _ _ fun c' heq ↦ hne <| Prod.ext
              (Prod.mk.inj heq).1.symm (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
          simp [h0]
        · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hpt, ← Finset.mul_sum, (leak (xVec, zVec)).sum_toReal_eq_one, mul_one]
  -- Step 2: Decompose the joint mass into conditionally typical and atypical blocks.
  let Good : (Fin m → X × Z) → Prop := fun w ↦ (∀ i : Fin m, P₀ (w i) ≠ 0) ∧
    |(∑ i : Fin m, condSurprisal2 P₀ (w i)) - (m : ℝ) * pmfCondEntropy2 P₀| ≤ (m : ℝ) * η
  let qGood : (Fin m → X) → (Fin m → Z) → C → ℝ := fun xVec zVec c ↦
    if Good (tup xVec zVec) then (P_joint (xVec, zVec, c)).toReal else 0
  let qBad : (Fin m → X) → (Fin m → Z) → C → ℝ := fun xVec zVec c ↦
    if Good (tup xVec zVec) then 0 else (P_joint (xVec, zVec, c)).toReal
  have hqBad_nn : ∀ xVec zVec c, 0 ≤ qBad xVec zVec c := fun _ _ _ ↦ by
    dsimp [qBad]; split_ifs <;> positivity
  have hq_split : ∀ xVec zVec c, (P_joint (xVec, zVec, c)).toReal =
      qGood xVec zVec c + qBad xVec zVec c := fun _ _ _ ↦ by
    dsimp [qGood, qBad]; split_ifs <;> ring
  -- Step 3: Split statistical distance by the triangle inequality and bound the atypical tail.
  have hstat_split : Computability.statisticalDistance
      (privacyAmplificationRealView P_joint hH)
      (privacyAmplificationIdealView P_joint hH) ≤
      ((1 / 2 : ℝ) * ∑ zVec : Fin m → Z, ∑ c : C, (H.card : ℝ)⁻¹ * ∑ h ∈ H,
        ∑ k : Fin l → Bool,
          |(∑ xVec ∈ Finset.univ.filter (fun xVec ↦ h xVec = k), qGood xVec zVec c) -
            (∑ xVec : Fin m → X, qGood xVec zVec c) / (Fintype.card (Fin l → Bool) : ℝ)|) +
      ∑ zVec : Fin m → Z, ∑ c : C, ∑ xVec : Fin m → X, qBad xVec zVec c := by
    rw [statisticalDistance_realView_idealView_eq P_joint hH]
    have hzc_le : ∀ (zVec : Fin m → Z) (c : C),
        (H.card : ℝ)⁻¹ * ∑ h ∈ H, ∑ k : Fin l → Bool,
          |(∑ xVec ∈ Finset.univ.filter (fun xVec ↦ h xVec = k),
              (P_joint (xVec, zVec, c)).toReal) -
            (∑ xVec : Fin m → X, (P_joint (xVec, zVec, c)).toReal) /
              (Fintype.card (Fin l → Bool) : ℝ)| ≤
        ((H.card : ℝ)⁻¹ * ∑ h ∈ H, ∑ k : Fin l → Bool,
          |(∑ xVec ∈ Finset.univ.filter (fun xVec ↦ h xVec = k), qGood xVec zVec c) -
            (∑ xVec : Fin m → X, qGood xVec zVec c) / (Fintype.card (Fin l → Bool) : ℝ)|) +
        2 * ∑ xVec : Fin m → X, qBad xVec zVec c := fun zVec c ↦ by
      have hh_le : ∀ h : (Fin m → X) → (Fin l → Bool),
          ∑ k : Fin l → Bool,
            |(∑ xVec ∈ Finset.univ.filter (fun xVec ↦ h xVec = k),
                (P_joint (xVec, zVec, c)).toReal) -
              (∑ xVec : Fin m → X, (P_joint (xVec, zVec, c)).toReal) /
                (Fintype.card (Fin l → Bool) : ℝ)| ≤
          (∑ k : Fin l → Bool,
            |(∑ xVec ∈ Finset.univ.filter (fun xVec ↦ h xVec = k), qGood xVec zVec c) -
              (∑ xVec : Fin m → X, qGood xVec zVec c) / (Fintype.card (Fin l → Bool) : ℝ)|) +
          2 * ∑ xVec : Fin m → X, qBad xVec zVec c := fun h ↦ by
        have hk_le : ∀ k : Fin l → Bool,
            |(∑ xVec ∈ Finset.univ.filter (fun xVec ↦ h xVec = k),
                (P_joint (xVec, zVec, c)).toReal) -
              (∑ xVec : Fin m → X, (P_joint (xVec, zVec, c)).toReal) /
                (Fintype.card (Fin l → Bool) : ℝ)| ≤
            |(∑ xVec ∈ Finset.univ.filter (fun xVec ↦ h xVec = k), qGood xVec zVec c) -
              (∑ xVec : Fin m → X, qGood xVec zVec c) / (Fintype.card (Fin l → Bool) : ℝ)| +
            ((∑ xVec ∈ Finset.univ.filter (fun xVec ↦ h xVec = k), qBad xVec zVec c) +
              (∑ xVec : Fin m → X, qBad xVec zVec c) / (Fintype.card (Fin l → Bool) : ℝ)) :=
          fun k ↦ by
            simp_rw [hq_split, Finset.sum_add_distrib, add_div, add_sub_add_comm]
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            exact (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hqBad_nn _ _ _),
                abs_of_nonneg (div_nonneg
                  (Finset.sum_nonneg fun _ _ ↦ hqBad_nn _ _ _) hK_pos.le)])
        refine (Finset.sum_le_sum fun k _ ↦ hk_le k).trans_eq ?_
        rw [Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_add_distrib,
          Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (h x)),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hK_pos.ne']; ring
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ hh_le h)
        (inv_nonneg.mpr hH_pos.le)).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
      congr 1
      have hH_ne : (H.card : ℝ) ≠ 0 := hH_pos.ne'
      field_simp
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun zVec _ ↦ Finset.sum_le_sum fun c _ ↦ hzc_le zVec c)
      (by positivity)).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  let ePair : (Fin m → X × Z) ≃ (Fin m → X) × (Fin m → Z) :=
    { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      invFun := fun xz ↦ tup xz.1 xz.2, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hbad_le : ∑ zVec : Fin m → Z, ∑ c : C, ∑ xVec : Fin m → X, qBad xVec zVec c ≤ δ / 2 := by
    have hsum_c : ∀ (xVec : Fin m → X) (zVec : Fin m → Z), ∑ c : C, qBad xVec zVec c =
        if Good (tup xVec zVec) then 0 else
          (PMF.pi (fun _ : Fin m ↦ P₀) (tup xVec zVec)).toReal := fun xVec zVec ↦ by
      dsimp only [qBad]; split_ifs <;> [simp; exact hP_joint_sum_c xVec zVec]
    have hreidx : ∑ zVec : Fin m → Z, ∑ c : C, ∑ xVec : Fin m → X, qBad xVec zVec c =
        ∑ w : Fin m → X × Z, ({v : Fin m → X × Z | ¬ Good v}).indicator
          (fun v ↦ (PMF.pi (fun _ : Fin m ↦ P₀) v).toReal) w := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C)), hsum_c]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun xz : (Fin m → X) × (Fin m → Z) ↦
        if Good (tup xz.1 xz.2) then 0 else
          (PMF.pi (fun _ : Fin m ↦ P₀) (tup xz.1 xz.2)).toReal), ← ePair.sum_comp]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change (if Good w then 0 else (PMF.pi (fun _ : Fin m ↦ P₀) w).toReal) = _
      by_cases hw : Good w <;> simp [Set.indicator, hw]
    rw [hreidx]; exact (prob_pi_atyp_condSurprisal2_le P₀ hη hm).trans hV_le
  -- Step 4: Bound the typical-set collision sum via the marginal product weight.
  let wt : (Fin m → Z) → ℝ := fun zVec ↦ ∏ i : Fin m, (P₀.map Prod.snd (zVec i)).toReal
  have hwt_nn : ∀ zVec, 0 ≤ wt zVec := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hwt_sum : ∑ zVec : Fin m → Z, wt zVec = 1 := by
    dsimp only [wt]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (z : Z) ↦ (P₀.map Prod.snd z).toReal)]
    exact Finset.prod_eq_one fun _ _ ↦ (P₀.map Prod.snd).sum_toReal_eq_one
  have hz_pos_of_good : ∀ (xVec : Fin m → X) (zVec : Fin m → Z), Good (tup xVec zVec) →
      ∀ i : Fin m, 0 < (P₀.map Prod.snd (zVec i)).toReal := fun xVec zVec hg i ↦
    (ENNReal.toReal_pos (hg.1 i) (P₀.apply_ne_top _)).trans_le (by
      rw [P₀.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ P₀.apply_ne_top _]
      exact Finset.single_le_sum (f := fun a : X ↦ (P₀ (a, zVec i)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (xVec i)))
  have hqGood_supp : ∀ xVec zVec c, wt zVec = 0 → qGood xVec zVec c = 0 :=
    fun xVec zVec c hwt0 ↦ by
      dsimp only [qGood]; split_ifs with hg
      · have hpos : 0 < wt zVec := Finset.prod_pos fun i _ ↦ hz_pos_of_good xVec zVec hg i
        linarith
      · rfl
  have hratio_good : ∀ (xVec : Fin m → X) (zVec : Fin m → Z), Good (tup xVec zVec) →
      (PMF.pi (fun _ : Fin m ↦ P₀) (tup xVec zVec)).toReal / wt zVec ≤
        (2 : ℝ) ^ (-((m : ℝ) * (pmfCondEntropy2 P₀ - η))) := fun xVec zVec hg ↦ by
    have hprod_div : (PMF.pi (fun _ : Fin m ↦ P₀) (tup xVec zVec)).toReal / wt zVec =
        ∏ i : Fin m, ((P₀ (xVec i, zVec i)).toReal / (P₀.map Prod.snd (zVec i)).toReal) := by
      rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_div_distrib]
    have hstep : ∀ s : Finset (Fin m),
        (∏ i ∈ s, ((P₀ (xVec i, zVec i)).toReal / (P₀.map Prod.snd (zVec i)).toReal)) =
          (2 : ℝ) ^ (∑ i ∈ s, -condSurprisal2 P₀ (xVec i, zVec i)) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s _ ih =>
        rw [Finset.prod_cons, Finset.sum_cons, Real.rpow_add (by norm_num), ← ih]; congr 1
        have hp_pos : 0 < (P₀ (xVec i, zVec i)).toReal :=
          ENNReal.toReal_pos (hg.1 i) (P₀.apply_ne_top _)
        rw [condSurprisal2_apply, Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num)
          (by norm_num) (div_pos (hz_pos_of_good xVec zVec hg i) hp_pos), inv_div]
    rw [hprod_div, hstep Finset.univ, Finset.sum_neg_distrib]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
    have hlow := (abs_le.mp hg.2).1; dsimp only [tup] at hlow; linarith
  have hcoll_sum_le :
      (∑ zVec : Fin m → Z, (∑ xVec : Fin m → X, (∑ c : C, qGood xVec zVec c) ^ 2) / wt zVec) ≤
      (2 : ℝ) ^ (-((m : ℝ) * (pmfCondEntropy2 P₀ - η))) := by
    have hsum_c_good : ∀ (xVec : Fin m → X) (zVec : Fin m → Z), ∑ c : C, qGood xVec zVec c =
        if Good (tup xVec zVec) then
          (PMF.pi (fun _ : Fin m ↦ P₀) (tup xVec zVec)).toReal else 0 := fun xVec zVec ↦ by
      dsimp only [qGood]; split_ifs <;> [exact hP_joint_sum_c xVec zVec; simp]
    have hfiber : ∀ zVec : Fin m → Z,
        (∑ xVec : Fin m → X, (∑ c : C, qGood xVec zVec c) ^ 2) / wt zVec ≤
        ∑ xVec : Fin m → X, (PMF.pi (fun _ : Fin m ↦ P₀) (tup xVec zVec)).toReal *
          (2 : ℝ) ^ (-((m : ℝ) * (pmfCondEntropy2 P₀ - η))) := fun zVec ↦ by
      rw [Finset.sum_div]; refine Finset.sum_le_sum fun xVec _ ↦ ?_
      rw [hsum_c_good]; split_ifs with hg
      · rw [sq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hratio_good xVec zVec hg) ENNReal.toReal_nonneg
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
        exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
    refine (Finset.sum_le_sum fun zVec _ ↦ hfiber zVec).trans_eq ?_
    simp_rw [← Finset.sum_mul]
    have htot : ∑ zVec : Fin m → Z, ∑ xVec : Fin m → X,
        (PMF.pi (fun _ : Fin m ↦ P₀) (tup xVec zVec)).toReal = 1 := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun xz : (Fin m → X) × (Fin m → Z) ↦
        (PMF.pi (fun _ : Fin m ↦ P₀) (tup xz.1 xz.2)).toReal), ← ePair.sum_comp]
      exact (PMF.pi fun _ : Fin m ↦ P₀).sum_toReal_eq_one
    rw [htot, one_mul]
  -- Step 5: Combine the typical leftover-hash bound and atypical tail bound.
  have hprod_bound : (Fintype.card C : ℝ) * (Fintype.card (Fin l → Bool) : ℝ) *
      (2 : ℝ) ^ (-((m : ℝ) * (pmfCondEntropy2 P₀ - η))) ≤
      (2 : ℝ) ^ (-((m : ℝ) * (Δ / 2))) := by
    have hcardK : (Fintype.card (Fin l → Bool) : ℝ) = (2 : ℝ) ^ (l : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Real.rpow_natCast]
    have hcardC : (Fintype.card C : ℝ) = (2 : ℝ) ^ (Real.logb 2 (Fintype.card C)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hC_pos).symm
    rw [hcardK, hcardC, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η]; linarith)
  have hsqrt_le : (1 / 2 : ℝ) * Real.sqrt ((Fintype.card C : ℝ) *
      (Fintype.card (Fin l → Bool) : ℝ) *
      ∑ zVec : Fin m → Z,
        (∑ xVec : Fin m → X, (∑ c : C, qGood xVec zVec c) ^ 2) / wt zVec) ≤ δ / 2 := by
    have h1 : (Fintype.card C : ℝ) * (Fintype.card (Fin l → Bool) : ℝ) *
        (∑ zVec : Fin m → Z,
          (∑ xVec : Fin m → X, (∑ c : C, qGood xVec zVec c) ^ 2) / wt zVec) ≤
        (((1 / 2 : ℝ) ^ (Δ / 4)) ^ m) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hcoll_sum_le (by positivity)).trans
        (hprod_bound.trans_eq ?_)
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (Δ / 4)) m, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; push_cast; ring
    have h2 := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hexp_le
  have hgood_le := (sum_weighted_fiber_l1_le hH qGood
    (fun _ _ _ ↦ by dsimp [qGood]; split_ifs <;> positivity) wt hwt_nn hwt_sum.le
    hqGood_supp).trans hsqrt_le
  exact (hstat_split.trans (add_le_add hgood_le hbad_le)).trans_eq (add_halves δ)

/- Non-vacuity witness on `Bool × Bool`: for uniform input across $\mathrm{BSC}(1 / 4)$, there
exist concrete parameters $m \ge 1$, key length $l \ge 1$, nontrivial side-message alphabet `Bool`
($|C| = 2$), randomized side-message channel `leak`, and $2$-universal hash family `H` achieving
statistical distance at most $1 / 16$ from a uniform $l$-bit key independent of the adversary's
view. -/
example :
    ∃ (P₀ : PMF (Bool × Bool)) (m l : ℕ)
      (leak : (Fin m → Bool) × (Fin m → Bool) → PMF Bool)
      (H : Finset ((Fin m → Bool) → (Fin l → Bool)))
      (hH : HashFamily.IsUniversalHashFamily H),
      0 < pmfCondEntropy2 P₀ ∧ pmfCondEntropy2 P₀ < 1 ∧ 1 ≤ m ∧ 1 ≤ l ∧
        let P_xz : PMF ((Fin m → Bool) × (Fin m → Bool)) :=
          (PMF.pi fun _ : Fin m ↦ P₀).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
        let P_joint : PMF ((Fin m → Bool) × (Fin m → Bool) × Bool) :=
          P_xz.bind fun xz ↦ (leak xz).map fun c ↦ (xz.1, xz.2, c)
        Computability.statisticalDistance
          (privacyAmplificationRealView P_joint hH)
          (privacyAmplificationIdealView P_joint hH) ≤ 1 / 16 := by
  let P₀ : PMF (Bool × Bool) := channelJointPMF (PMF.uniformFintype Bool)
    (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num))
  have hH_eq : pmfCondEntropy2 P₀ = Real.qaryEntropyBase 2 (1 / 4) := by
    rw [← channelCondEntropy2_def]
    exact channelCondEntropy2_uniform_binarySymmetricChannel (q := 1 / 4)
      (by norm_num) (by norm_num)
  have hH_lt : pmfCondEntropy2 P₀ < 1 := hH_eq ▸
    Real.qaryEntropyBase_lt_one (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hH_pos : 0 < pmfCondEntropy2 P₀ := by
    rw [hH_eq, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
    exact div_pos (Real.binEntropy_pos (by norm_num) (by norm_num))
      (Real.log_pos (by norm_num))
  let Δ := pmfCondEntropy2 P₀ / 2
  have hΔ : 0 < Δ := half_pos hH_pos
  have hgap : 0 < pmfCondEntropy2 P₀ - Δ := by dsimp [Δ]; linarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / (pmfCondEntropy2 P₀ - Δ))
  have hlarge : ∀ᶠ m : ℕ in Filter.atTop,
      1 ≤ m ∧ (2 : ℝ) ≤ (m : ℝ) * (pmfCondEntropy2 P₀ - Δ) := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 m₀)] with m hm
    refine ⟨le_trans (le_max_left _ _) hm, ?_⟩
    have hm_gt : 2 / (pmfCondEntropy2 P₀ - Δ) < (m : ℝ) :=
      hm₀.trans_le (by exact_mod_cast le_trans (le_max_right 1 m₀) hm)
    exact ((div_lt_iff₀ hgap).mp hm_gt).le
  obtain ⟨m, hpa, hm1, hrate⟩ :=
    ((privacyAmplification_iid_le P₀ hΔ (δ := 1 / 16) (by norm_num)).and hlarge).exists
  let leak : (Fin m → Bool) × (Fin m → Bool) → PMF Bool :=
    fun xz ↦ PMF.pure (xz.1 ⟨0, hm1⟩)
  let H := finiteBitUniversalHashFamily (Fin m → Bool) 1
  have hH : HashFamily.IsUniversalHashFamily H :=
    isUniversalHashFamily_finiteBitUniversalHashFamily (Fin m → Bool) 1
  have hl : ((1 : ℕ) : ℝ) + Real.logb 2 (Fintype.card Bool) ≤
      (m : ℝ) * (pmfCondEntropy2 P₀ - Δ) := by
    have hlog2 : Real.logb 2 (Fintype.card Bool) = 1 := by
      rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    rw [Nat.cast_one, hlog2]; linarith
  exact ⟨P₀, m, 1, leak, H, hH, hH_pos, hH_lt, hm1, le_rfl, hpa 1 hl leak hH⟩

end AsymptoticPrivacyAmplification

end PaperLib.InformationTheory

end
