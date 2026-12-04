module

public import PaperLib.Analysis.BoundedVariation.TwoValued.PhaseDichotomy

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.BoundedVariation
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Higher-Order Modica--Mortola Compactness and Witnesses

This module establishes the higher-order (`n ≥ 1`) Modica--Mortola compactness theorem on a bounded
open interval `(a, b) ⊆ ℝ` for the unsigned `n`-th order energy `higherOrderModicaMortolaEnergy`,
together with active positive witnesses for `quarticDoubleWell` at `n = 2` and sharpness
counterexamples for `zeroPlateauWell` and `decayingDoubleWell`.

## Main declarations

* `TwoValuedBV.exists_subseq_tendstoInMeasure_memTwoValuedBV_of_higherOrderEnergy`,
  `TwoValuedBV.exists_subseq_tendsto_ae_memTwoValuedBV_of_higherOrderEnergy`: higher-order
  Modica--Mortola compactness extracting subsequences converging in measure and almost everywhere on
  `(a, b)` to a two-valued BV function `u₀ ∈ BV((a, b); {-1, 1})`.
* `TwoValuedBV.higherOrderTransitionCost_pos_quarticDoubleWell`, `TwoValuedBV.quarticHigherSeq`,
  `TwoValuedBV.quarticHigherSeq_spec`, `TwoValuedBV.quarticHigherSeq_nonconst_and_energy_le`,
  `TwoValuedBV.higherOrderTransitionCost_zeroPlateauWell`,
  `TwoValuedBV.not_unitInterval_phase_dichotomy_zeroPlateauWell`,
  `TwoValuedBV.exists_const_bounded_higherEnergy_no_tendstoInMeasure_decayingDoubleWell`:
  active positive witnesses for `quarticDoubleWell` at `n = 2` and sharpness counterexamples
  for `zeroPlateauWell` and `decayingDoubleWell`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open OneDimensionalSobolev TauCeti
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace TwoValuedBV

/-! ### 1. Higher-order Modica--Mortola compactness on `(a, b)` -/

section Compactness

private lemma eVariationOn_nat_Icc_le {m : ℕ} (c : ℕ → ℝ) :
    eVariationOn c (Icc 0 m) ≤ ∑ i ∈ Finset.range m, edist (c i) (c (i + 1)) := by
  let u : ℕ → ℕ := fun k ↦ min k m
  have hu : Monotone u := fun _ _ h ↦ min_le_min_right m h
  have himg : u '' Iic m = Icc 0 m := by
    ext k; simp only [mem_image, mem_Iic, mem_Icc, zero_le, true_and]
    exact ⟨fun ⟨j, _, hjk⟩ ↦ hjk ▸ min_le_right j m, fun hk ↦ ⟨k, hk, min_eq_left hk⟩⟩
  rw [← himg, eVariationOn.image_range_of_monotone c hu m]
  exact le_of_eq (Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.mem_range] at hi; dsimp only [u]; rw [min_eq_left hi.le, min_eq_left hi])

private lemma memBV_of_boundedVariationOn_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Icc a b)) : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ f := by
  let fExt : ℝ → ℝ := IccExtend hab.le (f ∘ Subtype.val)
  have hfExt_bv : BoundedVariationOn fExt Set.univ := hf.IccExtend hab.le
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  refine (memBV_congr_ae ?_).mp
    (memBV_iff.mpr ⟨hfExt_bv.integrable, hfExt_bv.totalVariationOn_lt_top _⟩)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  dsimp only [fExt]; rw [IccExtend_of_mem hab.le (f ∘ Subtype.val) (Ioo_subset_Icc_self hx)]; rfl

private lemma cantor_diagonalize {a b : ℝ} {P : ℕ → (ℝ → ℝ) → Prop}
    (w : ℕ → ℕ → ℝ → ℝ)
    (hstep : ∀ m (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (χ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono χ ∧ P m g ∧
        ∀ x ∈ Icc a b, Tendsto (fun j ↦ w m (ψ (χ j)) x) atTop (𝓝 (g x))) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → ℝ → ℝ), StrictMono φ ∧ (∀ m, P m (g m)) ∧
      ∀ m, ∀ x ∈ Icc a b, Tendsto (fun j ↦ w m (φ j) x) atTop (𝓝 (g m x)) := by
  classical
  let nextSub (m : ℕ) (s : { f : ℕ → ℕ // StrictMono f }) :
      Σ' (s' : { f : ℕ → ℕ // StrictMono f }) (τ : ℕ → ℕ) (g : ℝ → ℝ),
        StrictMono τ ∧ s'.1 = s.1 ∘ τ ∧ P m g ∧
          ∀ x ∈ Icc a b, Tendsto (fun j ↦ w m (s'.1 j) x) atTop (𝓝 (g x)) :=
    let ex := hstep m s.1 s.2
    ⟨⟨s.1 ∘ ex.choose, s.2.comp ex.choose_spec.choose_spec.1⟩, ex.choose, ex.choose_spec.choose,
      ex.choose_spec.choose_spec.1, rfl, ex.choose_spec.choose_spec.2.1,
      ex.choose_spec.choose_spec.2.2⟩
  let chain : (m : ℕ) →
      Σ' (s : { f : ℕ → ℕ // StrictMono f }) (g : ℝ → ℝ),
        P m g ∧ ∀ x ∈ Icc a b, Tendsto (fun j ↦ w m (s.1 j) x) atTop (𝓝 (g x)) :=
    Nat.rec
      (let r := nextSub 0 ⟨id, strictMono_id⟩; ⟨r.1, r.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2⟩)
      (fun m ih ↦ let r := nextSub (m + 1) ih.1; ⟨r.1, r.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2⟩)
  have hlink : ∀ m, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (chain (m + 1)).1.1 = (chain m).1.1 ∘ τ :=
    fun m ↦ ⟨(nextSub (m + 1) (chain m).1).2.1, (nextSub (m + 1) (chain m).1).2.2.2.1,
      (nextSub (m + 1) (chain m).1).2.2.2.2.1⟩
  have hsub_gen : ∀ m d : ℕ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (chain (m + d)).1.1 = (chain m).1.1 ∘ σ := by
    intro m d; induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
        obtain ⟨σ, hσ, hcomp⟩ := ih; obtain ⟨τ, hτ, hstep_eq⟩ := hlink (m + d)
        exact ⟨σ ∘ τ, hσ.comp hτ, by rw [← add_assoc, hstep_eq, hcomp, Function.comp_assoc]⟩
  let φ : ℕ → ℕ := fun j ↦ (chain j).1.1 j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    obtain ⟨τ, hτ, hcomp⟩ := hlink j; dsimp only [φ]; rw [hcomp, Function.comp_apply]
    exact (chain j).1.2 (lt_of_lt_of_le (Nat.lt_succ_self j) (hτ.id_le (j + 1)))
  refine ⟨φ, fun m ↦ (chain m).2.1, hφ_mono, fun m ↦ (chain m).2.2.1, fun m x hx ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((chain m).2.2.2 x hx) ε hε
  refine ⟨max m N, fun j hj ↦ ?_⟩
  obtain ⟨σ, hσ, hcomp⟩ := hsub_gen m (j - m)
  have hφj : φ j = (chain m).1.1 (σ j) := by
    dsimp only [φ]; rw [← Nat.add_sub_of_le ((le_max_left m N).trans hj), hcomp,
      Function.comp_apply, Nat.add_sub_of_le ((le_max_left m N).trans hj)]
  rw [hφj]; exact hN (σ j) ((le_max_right m N).trans hj |>.trans (hσ.id_le j))

private def approxCell (a ℓ : ℝ) (i : ℕ) : Set ℝ :=
  Ioo (a + (i : ℝ) * ℓ) (a + ((i : ℝ) + 1) * ℓ)

private lemma not_both_good_adjacent {a ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : η < 1 / 2) {f : ℝ → ℝ}
    (hf : Continuous f) (j : ℕ) (h1 : ∀ x ∈ approxCell a ℓ j, |f x + 1| < η) :
    ¬ ∀ x ∈ approxCell a ℓ (j + 1), |f x - 1| < η := by
  intro h2
  let t : ℝ := a + ((j : ℝ) + 1) * ℓ
  have hneg_t : |f t + 1| ≤ η :=
    (isClosed_Iic.preimage (hf.add continuous_const).abs).closure_subset_iff.mpr
      (fun x hx ↦ (h1 x hx).le) (by
        rw [approxCell, closure_Ioo (by linarith : a + (j : ℝ) * ℓ ≠ t)]
        exact right_mem_Icc.mpr (by dsimp [t]; linarith))
  have hpos_t : |f t - 1| ≤ η := by
    have hlt : a + ((j + 1 : ℕ) : ℝ) * ℓ < a + (((j + 1 : ℕ) : ℝ) + 1) * ℓ := by linarith
    refine (isClosed_Iic.preimage (hf.sub continuous_const).abs).closure_subset_iff.mpr
      (fun x hx ↦ (h2 x hx).le) ?_
    rw [approxCell, closure_Ioo hlt.ne, show t = a + ((j + 1 : ℕ) : ℝ) * ℓ by push_cast; rfl]
    exact left_mem_Icc.mpr hlt.le
  have htri : (2 : ℝ) ≤ |f t + 1| + |f t - 1| := by
    have h := abs_sub_le (1 : ℝ) (-(f t)) (-1)
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, abs_of_pos zero_lt_two,
      show (1 : ℝ) - -f t = f t + 1 by ring, show -f t - -1 = -(f t - 1) by ring, abs_neg] at h
    exact h
  linarith

private lemma not_both_good_adjacent_symm {a ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : η < 1 / 2) {f : ℝ → ℝ}
    (hf : Continuous f) (j : ℕ) (h1 : ∀ x ∈ approxCell a ℓ j, |f x - 1| < η) :
    ¬ ∀ x ∈ approxCell a ℓ (j + 1), |f x + 1| < η := fun h2 ↦
  not_both_good_adjacent (a := a) hℓ hη hf.neg j
    (fun _ hx ↦ by
      dsimp only [Pi.neg_apply]; rw [show -f _ + 1 = -(f _ - 1) by ring, abs_neg]; exact h1 _ hx)
    (fun _ hx ↦ by
      dsimp only [Pi.neg_apply]; rw [show -f _ - 1 = -(f _ + 1) by ring, abs_neg]; exact h2 _ hx)

private lemma approxGrid_bounds {a b ε : ℝ} (hab : a < b) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (b - a) / 2) :
    let N : ℕ := Nat.ceil ((b - a) / ε); let ℓ : ℝ := (b - a) / (N : ℝ)
    0 < N ∧ 0 < ℓ ∧ ℓ ≤ ε ∧ ε / 2 ≤ ℓ ∧ (N : ℝ) * ℓ = b - a := by
  intro N ℓ
  have hN_ge2 : 2 ≤ N :=
    Nat.cast_le.mp ((show (2 : ℝ) ≤ (b - a) / ε from
      (le_div_iff₀ hε_pos).mpr (by linarith)).trans (Nat.le_ceil _))
  have hN_pos : 0 < N := by omega
  have hℓ_pos : 0 < ℓ := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN_pos)
  have hℓ_le : ℓ ≤ ε := by
    have h1 := div_le_div_of_nonneg_left (sub_pos.mpr hab).le
      (div_pos (sub_pos.mpr hab) hε_pos) (Nat.le_ceil ((b - a) / ε))
    rwa [div_div_cancel₀ (sub_pos.mpr hab).ne'] at h1
  have hℓ_ge : ε / 2 ≤ ℓ := by
    have hNk_lt := Nat.ceil_lt_add_one (div_nonneg (sub_pos.mpr hab).le hε_pos.le)
    have h1_le : 1 ≤ (b - a) / ε := (one_le_div hε_pos).mpr (by linarith)
    have h1 := div_le_div_of_nonneg_left (sub_pos.mpr hab).le (Nat.cast_pos.mpr hN_pos)
      (by linarith : (N : ℝ) ≤ 2 * ((b - a) / ε))
    rwa [show (b - a) / (2 * ((b - a) / ε)) = ε / 2 by
      field_simp [(sub_pos.mpr hab).ne', hε_pos.ne']] at h1
  exact ⟨hN_pos, hℓ_pos, hℓ_le, hℓ_ge,
    by dsimp only [ℓ]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']⟩

private lemma approxCell_subset_Ioo {a b ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ}
    (hNℓ : (N : ℝ) * ℓ = b - a) {i : ℕ} (hi : i < N) : approxCell a ℓ i ⊆ Ioo a b := by
  intro _ hx
  have h0 : a ≤ a + (i : ℝ) * ℓ := by linarith [mul_nonneg (Nat.cast_nonneg i) hℓ.le]
  have h1 : a + ((i : ℝ) + 1) * ℓ ≤ b := by
    linarith [mul_le_mul_of_nonneg_right (show (i : ℝ) + 1 ≤ N by exact_mod_cast hi) hℓ.le]
  exact ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩

private lemma approxCell_pairwise_disjoint (a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    Pairwise (fun i j : Fin N ↦ Disjoint (approxCell a ℓ i.1) (approxCell a ℓ j.1)) := by
  intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : a + ((i.1 : ℝ) + 1) * ℓ ≤ a + (j.1 : ℝ) * ℓ := by
      nlinarith [show (i.1 : ℝ) + 1 ≤ j.1 by exact_mod_cast Fin.lt_def.mp hlt]
    linarith [hxi.2, hxj.1]
  · have : a + ((j.1 : ℝ) + 1) * ℓ ≤ a + (i.1 : ℝ) * ℓ := by
      nlinarith [show (j.1 : ℝ) + 1 ≤ i.1 by exact_mod_cast Fin.lt_def.mp hgt]
    linarith [hxi.1, hxj.2]

private lemma approxCell_energy_bound {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {W : ℝ → ℝ} (hW : IsDoubleWellOn W) {η c₀ : ℝ}
    (hc₀_bd : ∀ (v : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 n) (g : ℝ → ℝ),
      ContinuousOn g (Ioo (-1 : ℝ) 1) →
      g =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] Wkp.value n v →
      (∃ x ∈ Ioo (-1 : ℝ) 1, η ≤ |g x - 1|) → (∃ x ∈ Ioo (-1 : ℝ) 1, η ≤ |g x + 1|) →
      c₀ ≤ ∫ y in Ioo (-1 : ℝ) 1, W (Wkp.value n v y) + (partialIter n n le_rfl v y) ^ 2)
    {ε ℓ : ℝ} (hε_pos : 0 < ε) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ ε) (hℓ_ge : ε / 2 ≤ ℓ)
    {N : ℕ} (hNℓ : (N : ℝ) * ℓ = b - a) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n)
    (i : Fin N) :
    ∃ Eᵢ : ℝ, 0 ≤ Eᵢ ∧
      ((¬ (∀ x ∈ approxCell a ℓ i.1, |contDiffRepresentative hab hn u x - 1| < η) ∧
        ¬ (∀ x ∈ approxCell a ℓ i.1, |contDiffRepresentative hab hn u x + 1| < η)) →
          c₀ ≤ Eᵢ) ∧
      Eᵢ ≤ 4 * ∫ x in approxCell a ℓ i.1,
        (1 / ε) * W (Wkp.value n u x) + ε ^ (2 * n - 1) * (partialIter n n le_rfl u x) ^ 2 := by
  let g := contDiffRepresentative hab hn u
  have hg_cont : Continuous g := (contDiff_contDiffRepresentative hab hn u).continuous
  have hg_ae : (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g := by
    simpa only [iteratedDeriv_zero, partialIter_zero] using
      (iteratedDeriv_contDiffRepresentative_ae hab hn u 0 hn).symm
  let a' : ℝ := a + (i.1 : ℝ) * ℓ
  let b' : ℝ := a + ((i.1 : ℝ) + 1) * ℓ
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hsub : Ioo a' b' ⊆ Ioo a b := approxCell_subset_Ioo hℓ_pos hNℓ i.2
  obtain ⟨v, hvg, hE_eq⟩ := exists_wkp_affine_pullback_Ioo (by norm_num : (-1 : ℝ) < 1) ha'b'
    hsub hn hW.continuous u hg_ae
  let s : ℝ := ℓ / 2
  let c : ℝ := (a' * 1 - b' * (-1 : ℝ)) / (1 - (-1 : ℝ))
  have hs_eq : (b' - a') / (1 - (-1 : ℝ)) = s := by dsimp [a', b', s]; ring
  rw [hs_eq] at hvg hE_eq
  let Eᵢ : ℝ := ∫ y in Ioo (-1 : ℝ) 1,
    W (Wkp.value n v y) + (partialIter n n le_rfl v y) ^ 2
  refine ⟨Eᵢ, setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ add_nonneg (hW.nonneg _) (sq_nonneg _),
    ?_, ?_⟩
  · rintro ⟨hnpos, hnneg⟩
    push Not at hnpos hnneg
    obtain ⟨x₁, hx₁, hx₁_dev⟩ := hnpos; obtain ⟨x₂, hx₂, hx₂_dev⟩ := hnneg
    have hs_pos : 0 < s := half_pos hℓ_pos
    have ha'_id : s * (-1 : ℝ) + c = a' := by dsimp [c]; rw [← hs_eq]; ring
    have hb'_id : s * (1 : ℝ) + c = b' := by dsimp [c]; rw [← hs_eq]; ring
    refine hc₀_bd v (fun y ↦ g (s * y + c))
      (hg_cont.comp ((continuous_const_mul s).add continuous_const)).continuousOn hvg.symm
      ⟨s⁻¹ * (x₁ - c), ⟨by nlinarith [hx₁.1, ha'_id, inv_mul_cancel₀ hs_pos.ne'],
        by nlinarith [hx₁.2, hb'_id, inv_mul_cancel₀ hs_pos.ne']⟩,
        by rwa [show s * (s⁻¹ * (x₁ - c)) + c = x₁ by
          rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, sub_add_cancel]]⟩
      ⟨s⁻¹ * (x₂ - c), ⟨by nlinarith [hx₂.1, ha'_id, inv_mul_cancel₀ hs_pos.ne'],
        by nlinarith [hx₂.2, hb'_id, inv_mul_cancel₀ hs_pos.ne']⟩,
        by rwa [show s * (s⁻¹ * (x₂ - c)) + c = x₂ by
          rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, sub_add_cancel]]⟩
  · have hs_inv : s⁻¹ ≤ 4 * (1 / ε) := by
      dsimp only [s]; rw [inv_div, mul_one_div, div_le_div_iff₀ hℓ_pos hε_pos]; linarith
    have hs_pow : s ^ (2 * n - 1) ≤ 4 * ε ^ (2 * n - 1) := by
      have hs_le : s ≤ ε := by dsimp only [s]; linarith
      have h1 : s ^ (2 * n - 1) ≤ ε ^ (2 * n - 1) := pow_le_pow_left₀ (half_pos hℓ_pos).le hs_le _
      linarith [pow_nonneg hε_pos.le (2 * n - 1)]
    have hfE_split : ∫ x in approxCell a ℓ i.1,
        (1 / ε) * W (Wkp.value n u x) + ε ^ (2 * n - 1) * (partialIter n n le_rfl u x) ^ 2 =
        (1 / ε) * (∫ x in Ioo a' b', W (Wkp.value n u x)) +
          ε ^ (2 * n - 1) * (∫ x in Ioo a' b', (partialIter n n le_rfl u x) ^ 2) := by
      change ∫ x in Ioo a' b', (1 / ε) * W (Wkp.value n u x) +
        ε ^ (2 * n - 1) * (partialIter n n le_rfl u x) ^ 2 = _
      rw [integral_add (((integrableOn_W_value_wkp hab hW.continuous hn u).mono_set
        hsub).const_mul _) (((integrableOn_partialIter_sq u).mono_set hsub).const_mul _),
        integral_const_mul, integral_const_mul]
    dsimp only [Eᵢ]; rw [hE_eq, hfE_split]
    have hW_nn : 0 ≤ ∫ x in Ioo a' b', W (Wkp.value n u x) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hW.nonneg _
    have hD_nn : 0 ≤ ∫ x in Ioo a' b', (partialIter n n le_rfl u x) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    nlinarith

private lemma approx_bad_cell_card_le {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {W : ℝ → ℝ} (hW : IsDoubleWellOn W) {η c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀_bd : ∀ (v : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 n) (g : ℝ → ℝ),
      ContinuousOn g (Ioo (-1 : ℝ) 1) →
      g =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] Wkp.value n v →
      (∃ x ∈ Ioo (-1 : ℝ) 1, η ≤ |g x - 1|) → (∃ x ∈ Ioo (-1 : ℝ) 1, η ≤ |g x + 1|) →
      c₀ ≤ ∫ y in Ioo (-1 : ℝ) 1, W (Wkp.value n v y) + (partialIter n n le_rfl v y) ^ 2)
    {ε ℓ M : ℝ} (hε_pos : 0 < ε) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ ε) (hℓ_ge : ε / 2 ≤ ℓ)
    {N : ℕ} (hNℓ : (N : ℝ) * ℓ = b - a) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n)
    (hM : higherOrderModicaMortolaEnergy ε W n a b u ≤ M) :
    ∃ badFin : Finset (Fin N),
      (∀ i : Fin N, i ∈ badFin ↔
        ¬ (∀ x ∈ approxCell a ℓ i.1, |contDiffRepresentative hab hn u x - 1| < η) ∧
        ¬ (∀ x ∈ approxCell a ℓ i.1, |contDiffRepresentative hab hn u x + 1| < η)) ∧
      badFin.card ≤ Nat.floor (4 * M / c₀) := by
  classical
  let badFin : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦
    ¬ (∀ x ∈ approxCell a ℓ i.1, |contDiffRepresentative hab hn u x - 1| < η) ∧
    ¬ (∀ x ∈ approxCell a ℓ i.1, |contDiffRepresentative hab hn u x + 1| < η)
  let fE : ℝ → ℝ := fun x ↦
    (1 / ε) * W (Wkp.value n u x) + ε ^ (2 * n - 1) * (partialIter n n le_rfl u x) ^ 2
  have hterm : ∀ i : Fin N, ∃ Eᵢ : ℝ, 0 ≤ Eᵢ ∧
      (i ∈ badFin → c₀ ≤ Eᵢ) ∧ Eᵢ ≤ 4 * ∫ x in approxCell a ℓ i.1, fE x := fun i ↦ by
    simpa only [badFin, Finset.mem_filter, Finset.mem_univ, true_and] using
      approxCell_energy_bound hab hn hW hc₀_bd hε_pos hℓ_pos hℓ_le hℓ_ge hNℓ u i
  choose E hE_nn hE_bad hE_ub using hterm
  have hsum_bad : (badFin.card : ℝ) * c₀ ≤ ∑ i : Fin N, E i :=
    (by simp : (badFin.card : ℝ) * c₀ = ∑ _i ∈ badFin, c₀).trans_le
      ((Finset.sum_le_sum fun i hi ↦ hE_bad i hi).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hE_nn i))
  have hfE_int := integrableOn_higherOrderModicaMortolaEnergy ε hW.continuous hn a b u
  have hsum_int : ∑ i : Fin N, ∫ x in approxCell a ℓ i.1, fE x =
      ∫ x in ⋃ i : Fin N, approxCell a ℓ i.1, fE x := by
    have hbi := integral_biUnion_finset (Finset.univ : Finset (Fin N))
      (fun _ _ ↦ measurableSet_Ioo) (fun i _ j _ hij ↦ approxCell_pairwise_disjoint a hℓ_pos N hij)
      fun i _ ↦ hfE_int.mono_set (approxCell_subset_Ioo hℓ_pos hNℓ i.2)
    simpa only [fE, approxCell, Finset.mem_univ, iUnion_true] using hbi.symm
  have hmono_set : ∫ x in ⋃ i : Fin N, approxCell a ℓ i.1, fE x ≤ ∫ x in Ioo a b, fE x :=
    setIntegral_mono_set hfE_int (Eventually.of_forall fun x ↦ add_nonneg
      (mul_nonneg (one_div_nonneg.mpr hε_pos.le) (hW.nonneg _))
      (mul_nonneg (pow_nonneg hε_pos.le _) (sq_nonneg _)))
      (Eventually.of_forall fun x hx ↦
        let ⟨i, hi⟩ := mem_iUnion.mp hx; approxCell_subset_Ioo hℓ_pos hNℓ i.2 hi)
  have hsum_ub : ∑ i : Fin N, E i ≤ 4 * M := calc
    ∑ i : Fin N, E i ≤ 4 * ∑ i : Fin N, ∫ x in approxCell a ℓ i.1, fE x := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hE_ub i
    _ ≤ 4 * M := mul_le_mul_of_nonneg_left (hsum_int ▸ hmono_set.trans
        (by simpa only [higherOrderModicaMortolaEnergy_def] using hM)) (by norm_num)
  exact ⟨badFin, fun i ↦ by simp [badFin],
    Nat.le_floor ((le_div_iff₀ hc₀_pos).mpr (hsum_bad.trans hsum_ub))⟩

private lemma approx_piecewise_variation_le {a b ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : η < 1 / 2)
    {N : ℕ} (g : ℝ → ℝ) (hg : Continuous g) (badFin : Finset (Fin N))
    (hbad_spec : ∀ i : Fin N, i ∈ badFin ↔
      ¬ (∀ x ∈ approxCell a ℓ i.1, |g x - 1| < η) ∧
      ¬ (∀ x ∈ approxCell a ℓ i.1, |g x + 1| < η))
    (coeff : ℕ → ℝ) (hcoeff_two : ∀ i, coeff i = -1 ∨ coeff i = 1)
    (hcoeff_neg_iff : ∀ i, coeff i = -1 ↔ ∀ x ∈ approxCell a ℓ i, |g x + 1| < η) :
    eVariationOn (fun x ↦ coeff (min (Nat.floor ((x - a) / ℓ)) (N - 1))) (Icc a b) ≤
      ((4 * badFin.card : ℕ) : ℝ≥0∞) := by
  let cellIdx : ℝ → ℕ := fun x ↦ min (Nat.floor ((x - a) / ℓ)) (N - 1)
  have hcell_mono : MonotoneOn cellIdx (Icc a b) := fun x _ y _ hxy ↦
    min_le_min_right _ (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hℓ.le))
  have hvar1 : eVariationOn (fun x ↦ coeff (cellIdx x)) (Icc a b) ≤
      ∑ i ∈ Finset.range (N - 1), edist (coeff i) (coeff (i + 1)) :=
    (eVariationOn.comp_le_of_monotoneOn coeff (s := Icc 0 (N - 1)) cellIdx hcell_mono
      fun _ _ ↦ ⟨Nat.zero_le _, min_le_right _ _⟩).trans (eVariationOn_nat_Icc_le coeff)
  let jumpSet : Finset ℕ := badFin.image Fin.val ∪ badFin.image (fun i : Fin N ↦ i.1 - 1)
  have hadj_bad : ∀ (i : ℕ) (hi : i + 1 < N), coeff i ≠ coeff (i + 1) →
      ⟨i, by omega⟩ ∈ badFin ∨ ⟨i + 1, hi⟩ ∈ badFin := fun i hi hne ↦ by
    rcases hcoeff_two i with hci | hci <;> rcases hcoeff_two (i + 1) with hc1 | hc1
    · exact False.elim (hne (hci.trans hc1.symm))
    · have h1 : ∀ x ∈ approxCell a ℓ i, |g x + 1| < η := (hcoeff_neg_iff i).mp hci
      have h2 : ¬ ∀ x ∈ approxCell a ℓ (i + 1), |g x + 1| < η := fun h ↦ by
        have := (hcoeff_neg_iff (i + 1)).mpr h; linarith
      exact Or.inr ((hbad_spec ⟨i + 1, hi⟩).mpr ⟨not_both_good_adjacent hℓ hη hg i h1, h2⟩)
    · have h1 : ¬ ∀ x ∈ approxCell a ℓ i, |g x + 1| < η := fun h ↦ by
        have := (hcoeff_neg_iff i).mpr h; linarith
      have h2 : ∀ x ∈ approxCell a ℓ (i + 1), |g x + 1| < η := (hcoeff_neg_iff (i + 1)).mp hc1
      exact Or.inl ((hbad_spec ⟨i, by omega⟩).mpr
        ⟨fun hp ↦ not_both_good_adjacent_symm hℓ hη hg i hp h2, h1⟩)
    · exact False.elim (hne (hci.trans hc1.symm))
  have hjump_sub : (Finset.range (N - 1)).filter (fun i ↦ coeff i ≠ coeff (i + 1)) ⊆ jumpSet := by
    intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi
    rcases hadj_bad i (by omega) hi.2 with hb | hb
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, by omega⟩, hb, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i + 1, by omega⟩, hb, by simp⟩)
  let S := (Finset.range (N - 1)).filter (fun i ↦ coeff i ≠ coeff (i + 1))
  have hsum_le : ∑ i ∈ Finset.range (N - 1), edist (coeff i) (coeff (i + 1)) ≤
      S.card * (2 : ℝ≥0∞) := by
    calc ∑ i ∈ Finset.range (N - 1), edist (coeff i) (coeff (i + 1))
        = ∑ i ∈ S, edist (coeff i) (coeff (i + 1)) :=
          (Finset.sum_filter_of_ne (f := fun i ↦ edist (coeff i) (coeff (i + 1)))
            (p := fun i ↦ coeff i ≠ coeff (i + 1))
            fun i _ hne heq ↦ hne (edist_eq_zero.mpr heq)).symm
      _ ≤ ∑ _i ∈ S, (2 : ℝ≥0∞) := Finset.sum_le_sum fun i _ ↦ by
          rw [edist_dist, Real.dist_eq]
          rcases hcoeff_two i with hci | hci <;> rcases hcoeff_two (i + 1) with hc1 | hc1 <;>
            rw [hci, hc1] <;> norm_num
      _ = S.card * (2 : ℝ≥0∞) := by simp
  have hcard_le : S.card ≤ 2 * badFin.card :=
    (Finset.card_le_card hjump_sub).trans ((Finset.card_union_le _ _).trans
      (by linarith [Finset.card_image_le (f := Fin.val) (s := badFin),
        Finset.card_image_le (f := fun i : Fin N ↦ i.1 - 1) (s := badFin)]))
  refine hvar1.trans (hsum_le.trans ?_)
  calc (S.card : ℝ≥0∞) * 2 ≤ ((2 * badFin.card : ℕ) : ℝ≥0∞) * 2 := by gcongr
    _ = ((4 * badFin.card : ℕ) : ℝ≥0∞) := by push_cast; ring

private lemma approx_error_measure_le {a b ℓ η : ℝ} (hℓ : 0 < ℓ) {N : ℕ}
    (hNℓ : (N : ℝ) * ℓ = b - a) (g : ℝ → ℝ) (hg : Continuous g) (badFin : Finset (Fin N))
    (hbad_spec : ∀ i : Fin N, i ∈ badFin ↔
      ¬ (∀ x ∈ approxCell a ℓ i.1, |g x - 1| < η) ∧
      ¬ (∀ x ∈ approxCell a ℓ i.1, |g x + 1| < η))
    (coeff : ℕ → ℝ) (hcoeff_two : ∀ i, coeff i = -1 ∨ coeff i = 1)
    (hcoeff_neg_iff : ∀ i, coeff i = -1 ↔ ∀ x ∈ approxCell a ℓ i, |g x + 1| < η) :
    volume.restrict (Ioo a b)
      {x | η ≤ |g x - coeff (min (Nat.floor ((x - a) / ℓ)) (N - 1))|} ≤
      ENNReal.ofReal ((badFin.card : ℝ) * ℓ) := by
  let cellIdx : ℝ → ℕ := fun x ↦ min (Nat.floor ((x - a) / ℓ)) (N - 1)
  let pts : Set ℝ := Set.range (fun i : Fin N ↦ a + (i.1 : ℝ) * ℓ)
  have hsub_err : {x ∈ Ioo a b | η ≤ |g x - coeff (cellIdx x)|} ⊆
      (⋃ i ∈ badFin, approxCell a ℓ i.1) ∪ pts := by
    rintro x ⟨hxI, hxerr⟩
    set i : ℕ := Nat.floor ((x - a) / ℓ) with hi_eq
    have hdiv_pos : 0 < (x - a) / ℓ := div_pos (sub_pos.mpr hxI.1) hℓ
    have hi_lt : i < N := (Nat.floor_lt hdiv_pos.le).mpr
      (by exact_mod_cast (div_lt_iff₀ hℓ).mpr (by linarith [hxI.2]))
    have hx_ge : a + (i : ℝ) * ℓ ≤ x := by
      linarith [(le_div_iff₀ hℓ).mp (Nat.floor_le hdiv_pos.le)]
    have hx_lt : x < a + ((i : ℝ) + 1) * ℓ := by
      linarith [(div_lt_iff₀ hℓ).mp (Nat.lt_floor_add_one ((x - a) / ℓ))]
    rcases hx_ge.eq_or_lt with hxeq | hx_gt
    · exact Or.inr ⟨⟨i, hi_lt⟩, hxeq⟩
    · have hxJ : x ∈ approxCell a ℓ i := ⟨hx_gt, hx_lt⟩
      have hw_eq : cellIdx x = i := by dsimp only [cellIdx]; rw [← hi_eq, min_eq_left (by omega)]
      rw [hw_eq] at hxerr
      have hbad_i : ⟨i, hi_lt⟩ ∈ badFin := by
        rw [hbad_spec]; rcases hcoeff_two i with hcm1 | hc1
        · have hng := (hcoeff_neg_iff i).mp hcm1
          rw [hcm1, sub_neg_eq_add] at hxerr; exact False.elim (by linarith [hng x hxJ])
        · exact ⟨fun h ↦ by rw [hc1] at hxerr; linarith [h x hxJ],
            fun h ↦ by have := (hcoeff_neg_iff i).mpr h; linarith⟩
      exact Or.inl (mem_biUnion hbad_i hxJ)
  have hcell_mono : Monotone cellIdx := fun x y hxy ↦
    min_le_min_right _ (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hℓ.le))
  have hmeas_err : MeasurableSet {x | η ≤ |g x - coeff (cellIdx x)|} :=
    (continuous_abs.measurable.comp (hg.measurable.sub
      (Measurable.of_discrete.comp hcell_mono.measurable))) measurableSet_Ici
  calc volume.restrict (Ioo a b) {x | η ≤ |g x - coeff (cellIdx x)|}
      = volume {x ∈ Ioo a b | η ≤ |g x - coeff (cellIdx x)|} := by
        rw [Measure.restrict_apply hmeas_err]; congr 1; ext x; simp [and_comm]
    _ ≤ volume ((⋃ i ∈ badFin, approxCell a ℓ i.1) ∪ pts) := measure_mono hsub_err
    _ ≤ volume (⋃ i ∈ badFin, approxCell a ℓ i.1) + volume pts := measure_union_le _ _
    _ = volume (⋃ i ∈ badFin, approxCell a ℓ i.1) := by
        rw [(Set.finite_range _).measure_zero volume, add_zero]
    _ ≤ ∑ i ∈ badFin, volume (approxCell a ℓ i.1) := measure_biUnion_finset_le _ _
    _ = badFin.card * ENNReal.ofReal ℓ := by
        have hvol : ∀ i ∈ badFin, volume (approxCell a ℓ i.1) = ENNReal.ofReal ℓ := fun i _ ↦ by
          dsimp only [approxCell]; rw [Real.volume_Ioo]; congr 1; ring
        rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((badFin.card : ℝ) * ℓ) := by
        rw [← ENNReal.ofReal_natCast badFin.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private lemma higherOrder_subinterval_approx {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {W : ℝ → ℝ} (hW : IsDoubleWellOn W) (hW_tail : HasTailLowerBound W)
    {ε' : ℕ → ℝ} (hε'_pos : ∀ k, 0 < ε' k) (hε'_le : ∀ k, ε' k ≤ (b - a) / 2)
    (u' : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) {M : ℝ}
    (hM : ∀ k, higherOrderModicaMortolaEnergy (ε' k) W n a b (u' k) ≤ M)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 2) :
    ∃ (B : ℕ) (w : ℕ → ℝ → ℝ),
      (∀ k x, w k x = -1 ∨ w k x = 1) ∧
      (∀ k, eVariationOn (w k) (Icc a b) ≤ ((4 * B : ℕ) : ℝ≥0∞)) ∧
      (∀ k, volume.restrict (Ioo a b)
        {x | η ≤ |contDiffRepresentative hab hn (u' k) x - w k x|} ≤
        ENNReal.ofReal ((B : ℝ) * ε' k)) := by
  obtain ⟨c₀, hc₀_pos, hc₀_bd⟩ :=
    unitInterval_phase_dichotomy hn hW hW_tail hη₀ (hη₁.trans (by norm_num))
  let B : ℕ := Nat.floor (4 * M / c₀)
  have hsingle : ∀ k : ℕ, ∃ wk : ℝ → ℝ,
      (∀ x, wk x = -1 ∨ wk x = 1) ∧ eVariationOn wk (Icc a b) ≤ ((4 * B : ℕ) : ℝ≥0∞) ∧
      volume.restrict (Ioo a b) {x | η ≤ |contDiffRepresentative hab hn (u' k) x - wk x|} ≤
        ENNReal.ofReal ((B : ℝ) * ε' k) := fun k ↦ by
    classical
    obtain ⟨-, hℓ_pos, hℓ_le, hℓ_ge, hNℓ⟩ := approxGrid_bounds hab (hε'_pos k) (hε'_le k)
    set N : ℕ := Nat.ceil ((b - a) / ε' k); set ℓ : ℝ := (b - a) / (N : ℝ)
    let g := contDiffRepresentative hab hn (u' k)
    have hg_cont : Continuous g := (contDiff_contDiffRepresentative hab hn (u' k)).continuous
    obtain ⟨badFin, hbad_spec, hbad_card⟩ := approx_bad_cell_card_le hab hn hW hc₀_pos hc₀_bd
      (hε'_pos k) hℓ_pos hℓ_le hℓ_ge hNℓ (u' k) (hM k)
    let coeff : ℕ → ℝ := fun i ↦ if (∀ x ∈ approxCell a ℓ i, |g x + 1| < η) then (-1 : ℝ) else 1
    have hcoeff_two : ∀ i, coeff i = -1 ∨ coeff i = 1 := fun i ↦ by
      dsimp only [coeff]; split_ifs <;> simp
    have hcoeff_neg_iff : ∀ i, coeff i = -1 ↔ ∀ x ∈ approxCell a ℓ i, |g x + 1| < η := fun i ↦ by
      dsimp only [coeff]; constructor
      · intro h; by_contra hnng; rw [ite_eq_right hnng] at h; norm_num at h
      · intro h; exact ite_eq_left h
    let wk : ℝ → ℝ := fun x ↦ coeff (min (Nat.floor ((x - a) / ℓ)) (N - 1))
    refine ⟨wk, fun x ↦ hcoeff_two _,
      (approx_piecewise_variation_le hℓ_pos hη₁ g hg_cont badFin hbad_spec coeff hcoeff_two
        hcoeff_neg_iff).trans (by exact_mod_cast Nat.mul_le_mul_left 4 hbad_card),
      (approx_error_measure_le hℓ_pos hNℓ g hg_cont badFin hbad_spec coeff hcoeff_two
        hcoeff_neg_iff).trans (ENNReal.ofReal_le_ofReal (mul_le_mul (by exact_mod_cast hbad_card)
          hℓ_le hℓ_pos.le (Nat.cast_nonneg B)))⟩
  choose w hw_two hw_var hw_err using hsingle
  exact ⟨B, w, hw_two, hw_var, hw_err⟩

/-- **Higher-Order Modica--Mortola Compactness in Measure on `(a, b)`
(`thm:higher-modica-mortola-compactness`).** For `a < b`, `1 ≤ n`, a double-well potential `W`
with `HasTailLowerBound W`, `ε_k > 0` converging to `0`, and `u_k ∈ W^{n,2}(a, b)` with uniformly
bounded energy `higherOrderModicaMortolaEnergy (ε k) W n a b (u k) ≤ M`, there exist a strictly
increasing subsequence `φ : ℕ → ℕ` and `u₀ : ℝ → ℝ` satisfying `MemTwoValuedBV a b (-1) 1 u₀` such
that `Wkp.value n (u (φ j)) → u₀` in measure on `(a, b)`. -/
theorem exists_subseq_tendstoInMeasure_memTwoValuedBV_of_higherOrderEnergy
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) {M : ℝ}
    (hM : ∀ k, higherOrderModicaMortolaEnergy (ε k) W n a b (u k) ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : ℝ → ℝ),
      StrictMono φ ∧
      MemTwoValuedBV a b (-1) 1 u₀ ∧
      TendstoInMeasure (volume.restrict (Ioo a b))
        (fun j ↦ (Wkp.value n (u (φ j)) : ℝ → ℝ)) atTop u₀ := by
  obtain ⟨K₀, hK₀⟩ := ((tendsto_order.1 hε_lim).2 ((b - a) / 2)
    (half_pos (sub_pos.mpr hab))).exists_forall_of_atTop
  let ε' : ℕ → ℝ := fun k ↦ ε (k + K₀)
  let u' : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n := fun k ↦ u (k + K₀)
  have hε'_lim : Tendsto ε' atTop (𝓝 0) := hε_lim.comp (tendsto_add_atTop_nat K₀)
  let η : ℕ → ℝ := fun m ↦ 1 / (2 : ℝ) ^ (m + 2)
  have hη_le_quarter : ∀ m, η m ≤ 1 / 4 := fun m ↦ by
    dsimp only [η]; rw [one_div_le_one_div (by positivity) (by positivity)]
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ m + 2)]
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have hp : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m + 2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 2)
    simpa only [η, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hp
  choose B w hw_two hw_var hw_err using fun m : ℕ ↦
    higherOrder_subinterval_approx hab hn hW hW_tail (fun k ↦ hε_pos (k + K₀))
      (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).le) u' (fun k ↦ hM (k + K₀))
      (by positivity : 0 < η m) (lt_of_le_of_lt (hη_le_quarter m) (by norm_num))
  have hstep : ∀ m (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (χ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono χ ∧
        (BoundedVariationOn g (Icc a b) ∧ ∀ x ∈ Icc a b, g x = -1 ∨ g x = 1) ∧
        ∀ x ∈ Icc a b, Tendsto (fun j ↦ w m (ψ (χ j)) x) atTop (𝓝 (g x)) := fun m ψ _ ↦ by
    have hbd : ∀ k, ‖w m (ψ k) a‖ ≤ 1 := fun k ↦ by
      rw [Real.norm_eq_abs]; rcases hw_two m (ψ k) a with h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
    obtain ⟨χ, g, hχ, hg_bv, hg_conv, -, -⟩ := BoundedVariationOn.exists_subseq_tendsto_Icc
      (f := fun k ↦ w m (ψ k)) hbd (fun k ↦ hw_var m (ψ k))
    exact ⟨χ, g, hχ, ⟨hg_bv, fun x hx ↦ ({(-1 : ℝ), 1} : Set ℝ).toFinite.isClosed.mem_of_tendsto
      (hg_conv x hx) (Eventually.of_forall fun j ↦ hw_two m (ψ (χ j)) x)⟩, hg_conv⟩
  obtain ⟨ψ, uLim, hψ_mono, huLim_prop, huLim_conv⟩ := cantor_diagonalize w hstep
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have hw_tendsto_meas : ∀ m, TendstoInMeasure (volume.restrict (Ioo a b))
      (fun j ↦ w m (ψ j)) atTop (uLim m) := fun m ↦
    tendstoInMeasure_of_tendsto_ae (fun j ↦
      (memBV_of_boundedVariationOn_Icc hab
        ((hw_var m (ψ j)).trans_lt ENNReal.coe_lt_top).ne).integrableOn.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact huLim_conv m x (Ioo_subset_Icc_self hx))
  have herr_tendsto : ∀ m, Tendsto (fun j ↦ volume.restrict (Ioo a b)
      {x | η m ≤ |contDiffRepresentative hab hn (u' (ψ j)) x - w m (ψ j) x|})
      atTop (𝓝 0) := fun m ↦ by
    have hlim : Tendsto (fun j ↦ ENNReal.ofReal ((B m : ℝ) * ε' (ψ j))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (by
        simpa only [mul_zero, Function.comp_apply] using
          ((hε'_lim.comp hψ_mono.tendsto_atTop).const_mul (B m : ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) (fun j ↦ hw_err m (ψ j))
  have huLim_eq_zero : ∀ m, uLim m =ᵐ[volume.restrict (Ioo a b)] uLim 0 := fun m ↦ by
    let S₁ : ℕ → Set ℝ := fun j ↦ {x | (1 / 4 : ℝ) ≤ dist (w m (ψ j) x) (uLim m x)}
    let S₂ : ℕ → Set ℝ := fun j ↦
      {x | η m ≤ |contDiffRepresentative hab hn (u' (ψ j)) x - w m (ψ j) x|}
    let S₃ : ℕ → Set ℝ := fun j ↦
      {x | η 0 ≤ |contDiffRepresentative hab hn (u' (ψ j)) x - w 0 (ψ j) x|}
    let S₄ : ℕ → Set ℝ := fun j ↦ {x | (1 / 4 : ℝ) ≤ dist (w 0 (ψ j) x) (uLim 0 x)}
    have hlim_sum : Tendsto (fun j ↦ volume.restrict (Ioo a b) (S₁ j) +
        volume.restrict (Ioo a b) (S₂ j) + volume.restrict (Ioo a b) (S₃ j) +
        volume.restrict (Ioo a b) (S₄ j)) atTop (𝓝 0) := by
      have ht1 := (tendstoInMeasure_iff_dist.mp (hw_tendsto_meas m)) (1 / 4) (by norm_num)
      have ht4 := (tendstoInMeasure_iff_dist.mp (hw_tendsto_meas 0)) (1 / 4) (by norm_num)
      simpa only [add_zero] using ((ht1.add (herr_tendsto m)).add (herr_tendsto 0)).add ht4
    refine ae_iff.mpr (le_bot_iff.mp (ge_of_tendsto hlim_sum (Eventually.of_forall fun j ↦ ?_)))
    have hae_sub : ∀ᵐ x ∂volume.restrict (Ioo a b),
        x ∈ {x | uLim m x ≠ uLim 0 x} → x ∈ S₁ j ∪ S₂ j ∪ S₃ j ∪ S₄ j := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx hne
      by_contra hnot; simp only [mem_union, not_or] at hnot
      have hn1 : |w m (ψ j) x - uLim m x| < 1 / 4 := by
        simpa only [S₁, mem_ofPred_eq, not_le, Real.dist_eq] using hnot.1.1.1
      have hn2 : |contDiffRepresentative hab hn (u' (ψ j)) x - w m (ψ j) x| < η m := by
        simpa only [S₂, mem_ofPred_eq, not_le] using hnot.1.1.2
      have hn3 : |contDiffRepresentative hab hn (u' (ψ j)) x - w 0 (ψ j) x| < η 0 := by
        simpa only [S₃, mem_ofPred_eq, not_le] using hnot.1.2
      have hn4 : |w 0 (ψ j) x - uLim 0 x| < 1 / 4 := by
        simpa only [S₄, mem_ofPred_eq, not_le, Real.dist_eq] using hnot.2
      let gm := contDiffRepresentative hab hn (u' (ψ j)) x
      have htri : |uLim m x - uLim 0 x| ≤
          |w m (ψ j) x - uLim m x| + |gm - w m (ψ j) x| +
            |gm - w 0 (ψ j) x| + |w 0 (ψ j) x - uLim 0 x| := by
        calc |uLim m x - uLim 0 x|
            ≤ |uLim m x - w m (ψ j) x| + |w m (ψ j) x - uLim 0 x| := abs_sub_le _ _ _
          _ ≤ |w m (ψ j) x - uLim m x| + (|w m (ψ j) x - gm| + |gm - uLim 0 x|) := by
              rw [abs_sub_comm (uLim m x)]; gcongr; exact abs_sub_le _ _ _
          _ ≤ _ := by
              rw [abs_sub_comm (w m (ψ j) x) gm]
              have h := abs_sub_le gm (w 0 (ψ j) x) (uLim 0 x); linarith
      have hsum_lt : |w m (ψ j) x - uLim m x| + |gm - w m (ψ j) x| +
          |gm - w 0 (ψ j) x| + |w 0 (ψ j) x - uLim 0 x| < 1 := by
        linarith [hn1, lt_of_lt_of_le hn2 (hη_le_quarter m),
          lt_of_lt_of_le hn3 (hη_le_quarter 0), hn4]
      rcases (huLim_prop m).2 x (Ioo_subset_Icc_self hx) with hm1 | hm1 <;>
        rcases (huLim_prop 0).2 x (Ioo_subset_Icc_self hx) with h01 | h01
      · exact hne (hm1.trans h01.symm)
      · rw [hm1, h01] at htri hsum_lt; norm_num at htri hsum_lt; linarith
      · rw [hm1, h01] at htri hsum_lt; norm_num at htri hsum_lt; linarith
      · exact hne (hm1.trans h01.symm)
    exact (measure_mono_ae hae_sub).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  have hu₀_memTwo : MemTwoValuedBV a b (-1) 1 (uLim 0) :=
    (memTwoValuedBV_def _ _ _ _ _).mpr ⟨memBV_of_boundedVariationOn_Icc hab (huLim_prop 0).1,
      by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
         exact (huLim_prop 0).2 x (Ioo_subset_Icc_self hx)⟩
  have htendsto : TendstoInMeasure (volume.restrict (Ioo a b))
      (fun j ↦ (Wkp.value n (u' (ψ j)) : ℝ → ℝ)) atTop (uLim 0) := by
    rw [tendstoInMeasure_iff_dist]; intro δ hδ
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hη_lim).2 (δ / 2) (half_pos hδ)).exists
    have hval_ae : ∀ j, (Wkp.value n (u' (ψ j)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        contDiffRepresentative hab hn (u' (ψ j)) := fun j ↦ by
      simpa only [iteratedDeriv_zero, partialIter_zero] using
        (iteratedDeriv_contDiffRepresentative_ae hab hn (u' (ψ j)) 0 hn).symm
    have hsum_lim : Tendsto (fun j ↦ volume.restrict (Ioo a b)
        {x | η m ≤ |contDiffRepresentative hab hn (u' (ψ j)) x - w m (ψ j) x|} +
        volume.restrict (Ioo a b) {x | δ / 2 ≤ dist (w m (ψ j) x) (uLim m x)}) atTop (𝓝 0) := by
      simpa only [add_zero] using
        (herr_tendsto m).add
          ((tendstoInMeasure_iff_dist.mp (hw_tendsto_meas m)) (δ / 2) (half_pos hδ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) fun j ↦ ?_
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hval_ae j, huLim_eq_zero m] with x hxv hxu hxδ
    change δ ≤ dist (Wkp.value n (u' (ψ j)) x) (uLim 0 x) at hxδ
    rw [hxv, ← hxu, Real.dist_eq] at hxδ; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.dist_eq] at hnot
    linarith [abs_sub_le (contDiffRepresentative hab hn (u' (ψ j)) x) (w m (ψ j) x) (uLim m x),
      hm, hnot.1, hnot.2]
  exact ⟨fun j ↦ ψ j + K₀, uLim 0, fun _ _ hij ↦ Nat.add_lt_add_right (hψ_mono hij) K₀,
    hu₀_memTwo, htendsto⟩

/-- **Higher-Order Modica--Mortola Compactness Almost Everywhere on `(a, b)`
(`thm:higher-modica-mortola-compactness`).** Extracts a further strictly increasing subsequence
converging Lebesgue-almost everywhere (and in measure) on `(a, b)` to a two-valued BV function
`u₀ ∈ BV((a, b); {-1, 1})`. -/
theorem exists_subseq_tendsto_ae_memTwoValuedBV_of_higherOrderEnergy
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n) {M : ℝ}
    (hM : ∀ k, higherOrderModicaMortolaEnergy (ε k) W n a b (u k) ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : ℝ → ℝ),
      StrictMono φ ∧
      MemTwoValuedBV a b (-1) 1 u₀ ∧
      (∀ᵐ x ∂volume.restrict (Ioo a b),
        Tendsto (fun j ↦ Wkp.value n (u (φ j)) x) atTop (𝓝 (u₀ x))) ∧
      TendstoInMeasure (volume.restrict (Ioo a b))
        (fun j ↦ (Wkp.value n (u (φ j)) : ℝ → ℝ)) atTop u₀ := by
  obtain ⟨φ₁, u₀, hφ₁, hu₀, hmeas⟩ :=
    exists_subseq_tendstoInMeasure_memTwoValuedBV_of_higherOrderEnergy hab hn hW hW_tail hε_pos
      hε_lim u hM
  obtain ⟨ψ, hψ, hae⟩ := hmeas.exists_seq_tendsto_ae
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  exact ⟨φ₁ ∘ ψ, u₀, hφ₁.comp hψ, hu₀, hae,
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ Lp.aestronglyMeasurable _) hae⟩

end Compactness

/-! ### 2. Active positive and negative witnesses -/

section Witnesses

private lemma contDiff_smoothPhaseTransition_rescaled (c : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ smoothPhaseTransition (c * x)) :=
  contDiff_smoothPhaseTransition.comp (contDiff_const.mul contDiff_id)

private lemma smoothPhaseTransition_rescaled_of_pos_le {c x : ℝ} (hc : 0 < c) (hx : c⁻¹ ≤ x) :
    smoothPhaseTransition (c * x) = 1 :=
  smoothPhaseTransition_of_one_le
    (by calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * x := mul_le_mul_of_nonneg_left hx hc.le)

private lemma smoothPhaseTransition_rescaled_of_le_neg {c x : ℝ} (hc : 0 < c) (hx : x ≤ -c⁻¹) :
    smoothPhaseTransition (c * x) = -1 :=
  smoothPhaseTransition_of_le_neg_one
    (by calc c * x ≤ c * (-c⁻¹) := mul_le_mul_of_nonneg_left hx hc.le
      _ = -1 := by field_simp [hc.ne'])

private lemma iteratedDeriv_two_smoothPhaseTransition_rescaled (c x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ smoothPhaseTransition (c * y)) x =
      (c ^ 2 / 2) * deriv (deriv Real.smoothTransition) ((c * x + 1) / 2) := by
  have h1 : deriv (fun y : ℝ ↦ smoothPhaseTransition (c * y)) =
      fun y ↦ c * deriv Real.smoothTransition ((c * y + 1) / 2) := by
    ext y
    have hinner : HasDerivAt (fun z : ℝ ↦ (c * z + 1) / 2) (c / 2) y :=
      (((hasDerivAt_id y).const_mul c).add_const 1).div_const 2 |>.congr_deriv (by ring)
    have hfull := ((hinner.smoothTransition).const_mul 2).sub_const 1
    rw [show (fun z : ℝ ↦ smoothPhaseTransition (c * z)) =
        fun z ↦ 2 * Real.smoothTransition ((c * z + 1) / 2) - 1 from
        funext fun z ↦ smoothPhaseTransition_apply (c * z), hfull.deriv]; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ c * deriv Real.smoothTransition ((c * y + 1) / 2))
      (c * (deriv (deriv Real.smoothTransition) ((c * x + 1) / 2) * (c / 2))) x := by
    have hinner : HasDerivAt (fun z : ℝ ↦ (c * z + 1) / 2) (c / 2) x :=
      (((hasDerivAt_id x).const_mul c).add_const 1).div_const 2 |>.congr_deriv (by ring)
    have hds : DifferentiableAt ℝ (deriv Real.smoothTransition) ((c * x + 1) / 2) :=
      ((Real.smoothTransition.contDiff (n := ⊤)).iterate_deriv 1).differentiable (by simp) _
    exact (hds.hasDerivAt.comp x hinner).const_mul c
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2.deriv]; ring

private lemma iteratedDeriv_two_smoothPhaseTransition_rescaled_eq_zero {c x : ℝ} (hc : 0 < c)
    (hx : x ∉ Icc (-c⁻¹) c⁻¹) :
    iteratedDeriv 2 (fun y : ℝ ↦ smoothPhaseTransition (c * y)) x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · have hev : (fun y : ℝ ↦ smoothPhaseTransition (c * y)) =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) :=
      eventually_of_mem (eventually_lt_nhds hx) fun _ hy ↦
        smoothPhaseTransition_rescaled_of_le_neg hc hy.le
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const, ite_eq_right (by omega)]
  · have hev : (fun y : ℝ ↦ smoothPhaseTransition (c * y)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      eventually_of_mem (eventually_gt_nhds hx) fun _ hy ↦
        smoothPhaseTransition_rescaled_of_pos_le hc hy.le
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const, ite_eq_right (by omega)]

private lemma iteratedDeriv_two_smoothPhaseTransition_rescaled_sq_le {c L : ℝ}
    (hL : ∀ τ : ℝ, ‖deriv (deriv Real.smoothTransition) τ‖ ≤ L) (x : ℝ) :
    (iteratedDeriv 2 (fun y : ℝ ↦ smoothPhaseTransition (c * y)) x) ^ 2 ≤ (c ^ 2 / 2 * L) ^ 2 := by
  rw [iteratedDeriv_two_smoothPhaseTransition_rescaled, ← sq_abs, abs_mul,
    abs_of_nonneg (div_nonneg (sq_nonneg c) zero_le_two)]
  have hL' : |deriv (deriv Real.smoothTransition) ((c * x + 1) / 2)| ≤ L := by
    simpa only [Real.norm_eq_abs] using hL ((c * x + 1) / 2)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL' (by positivity)) 2

/-- Active positive witness: `quarticDoubleWell` has strictly positive second-order transition cost
`0 < higherOrderTransitionCost quarticDoubleWell 2`. -/
theorem higherOrderTransitionCost_pos_quarticDoubleWell :
    0 < higherOrderTransitionCost quarticDoubleWell 2 :=
  higherOrderTransitionCost_pos (by omega) isDoubleWellOn_quarticDoubleWell
    hasTailLowerBound_quarticDoubleWell

/-- Active non-constant `W^{2,2}(-1, 1)` transition sequence `(u_k)` for `quarticDoubleWell`
corresponding to `ε_k = 1 / (k + 2)`. -/
def quarticHigherSeq (k : ℕ) : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2 :=
  ((memWkpLoc_def 2 2 _).mp (memWkpLoc_of_contDiff
    ((contDiff_smoothPhaseTransition_rescaled ((k : ℝ) + 2)).of_le (by simp)))
    (-1) 1 (by norm_num)).choose

/-- Value and second-derivative specifications for `quarticHigherSeq k` on `(-1, 1)`. -/
theorem quarticHigherSeq_spec (k : ℕ) :
    (Wkp.value 2 (quarticHigherSeq k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      (fun x : ℝ ↦ smoothPhaseTransition (((k : ℝ) + 2) * x)) ∧
    (partialIter 2 2 le_rfl (quarticHigherSeq k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      iteratedDeriv 2 (fun x : ℝ ↦ smoothPhaseTransition (((k : ℝ) + 2) * x)) := by
  let f : ℝ → ℝ := fun x ↦ smoothPhaseTransition (((k : ℝ) + 2) * x)
  have hf_cd : ContDiff ℝ (2 : ℕ) f :=
    (contDiff_smoothPhaseTransition_rescaled ((k : ℝ) + 2)).of_le (by simp)
  have hval : (Wkp.value 2 (quarticHigherSeq k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] f :=
    ((memWkpLoc_def 2 2 _).mp
      (memWkpLoc_of_contDiff hf_cd) (-1) 1 (by norm_num)).choose_spec
  have hweak := weakDerivLoc_ae_eq_partialIter (memWkpLoc_of_contDiff hf_cd) le_rfl
    (by norm_num : (-1 : ℝ) < 1) (quarticHigherSeq k) hval
  have hderiv : weakDerivLoc 2 2 2 f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] iteratedDeriv 2 f :=
    ae_restrict_of_ae (weakDerivLoc_of_contDiff (p := 2) hf_cd le_rfl)
  exact ⟨hval, hweak.symm.trans hderiv⟩

/-- Each member `quarticHigherSeq k` is non-constant almost everywhere on `(-1, 1)`, and the
second-order Modica--Mortola energy of `quarticHigherSeq k` with `ε_k = 1 / (k + 2)` is uniformly
bounded in `k`. -/
theorem quarticHigherSeq_nonconst_and_energy_le :
    (∀ k : ℕ, ∀ a₀ : ℝ,
      ¬ ((Wkp.value 2 (quarticHigherSeq k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun _ ↦ a₀)) ∧
    ∃ M : ℝ, ∀ k : ℕ,
      higherOrderModicaMortolaEnergy (1 / ((k : ℝ) + 2)) quarticDoubleWell 2 (-1) 1
        (quarticHigherSeq k) ≤ M := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  refine ⟨fun k a₀ hae ↦ ?_, 2 * (1 + L ^ 2 / 4), fun k ↦ ?_⟩
  · let c : ℝ := (k : ℝ) + 2
    have hc_pos : 0 < c := by positivity
    have hc_inv : c⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by dsimp [c]; linarith)
    have hae_f := (quarticHigherSeq_spec k).1.symm.trans hae
    have hpos1 : volume (Ioo (-1 : ℝ) (-1 / 2)) ≠ 0 :=
      (isOpen_Ioo.measure_pos volume ⟨-3 / 4, by norm_num, by norm_num⟩).ne'
    have hpos2 : volume (Ioo (1 / 2 : ℝ) 1) ≠ 0 :=
      (isOpen_Ioo.measure_pos volume ⟨3 / 4, by norm_num, by norm_num⟩).ne'
    obtain ⟨x₁, hx₁, hfx₁⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos1
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by norm_num)) hae_f)
    obtain ⟨x₂, hx₂, hfx₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos2
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by norm_num)) hae_f)
    have hl := smoothPhaseTransition_rescaled_of_le_neg (x := x₁) hc_pos
      (by linarith [hx₁.2, hc_inv])
    have hr := smoothPhaseTransition_rescaled_of_pos_le (x := x₂) hc_pos
      (by linarith [hx₂.1, hc_inv])
    linarith
  · let c : ℝ := (k : ℝ) + 2
    have hc_pos : 0 < c := by positivity
    have hc_inv : c⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by dsimp [c]; linarith)
    let f : ℝ → ℝ := fun x ↦ smoothPhaseTransition (c * x)
    have hsub : Icc (-c⁻¹) c⁻¹ ⊆ Ioo (-1) 1 := Icc_subset_Ioo (by linarith) (by linarith)
    have hspec := quarticHigherSeq_spec k
    have h_pt : ∀ x : ℝ, (x ∉ Icc (-c⁻¹) c⁻¹ →
        (1 / (1 / c)) * quarticDoubleWell (f x) +
          (1 / c) ^ (2 * 2 - 1) * (iteratedDeriv 2 f x) ^ 2 = 0) ∧
        (1 / (1 / c)) * quarticDoubleWell (f x) +
          (1 / c) ^ (2 * 2 - 1) * (iteratedDeriv 2 f x) ^ 2 ≤ c * (1 + L ^ 2 / 4) := fun x ↦ by
      have hf_mem := smoothPhaseTransition_mem_Icc (c * x)
      have hsq : f x ^ 2 ≤ 1 := by nlinarith [hf_mem.1, hf_mem.2]
      have hW_le : quarticDoubleWell (f x) ≤ 1 := by rw [quarticDoubleWell_apply]; nlinarith
      have hd_sq : (iteratedDeriv 2 f x) ^ 2 ≤ c ^ 4 * L ^ 2 / 4 :=
        (iteratedDeriv_two_smoothPhaseTransition_rescaled_sq_le hL x).trans_eq (by ring)
      refine ⟨fun hx ↦ ?_, ?_⟩
      · rcases not_and_or.mp (mem_Icc.not.mp hx) with hx_lt | hx_gt
        · rw [show f x = -1 from
              smoothPhaseTransition_rescaled_of_le_neg hc_pos (by linarith [not_le.mp hx_lt]),
            iteratedDeriv_two_smoothPhaseTransition_rescaled_eq_zero hc_pos hx,
            quarticDoubleWell_apply]; norm_num
        · rw [show f x = 1 from
              smoothPhaseTransition_rescaled_of_pos_le hc_pos (by linarith [not_le.mp hx_gt]),
            iteratedDeriv_two_smoothPhaseTransition_rescaled_eq_zero hc_pos hx,
            quarticDoubleWell_apply]; norm_num
      · have h1 : (1 / (1 / c)) * quarticDoubleWell (f x) ≤ c := by
          rw [one_div_one_div]
          exact (mul_le_mul_of_nonneg_left hW_le hc_pos.le).trans_eq (mul_one c)
        have h2 : (1 / c) ^ (2 * 2 - 1) * (iteratedDeriv 2 f x) ^ 2 ≤ c * (L ^ 2 / 4) :=
          (mul_le_mul_of_nonneg_left hd_sq (by positivity)).trans_eq (by
            rw [show 2 * 2 - 1 = 3 by norm_num]; field_simp [hc_pos.ne'])
        linarith
    have hE_int : IntegrableOn (fun x ↦ (1 / (1 / c)) * quarticDoubleWell (f x) +
        (1 / c) ^ (2 * 2 - 1) * (iteratedDeriv 2 f x) ^ 2) (Ioo (-1) 1) volume :=
      (integrableOn_higherOrderModicaMortolaEnergy (1 / c)
        isDoubleWellOn_quarticDoubleWell.continuous (by omega) (-1) 1
        (quarticHigherSeq k)).congr_fun_ae
        ((hspec.1.and hspec.2).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
    rw [higherOrderModicaMortolaEnergy_def]
    calc ∫ x in Ioo (-1) 1, (1 / (1 / c)) * quarticDoubleWell (Wkp.value 2 (quarticHigherSeq k) x) +
          (1 / c) ^ (2 * 2 - 1) * (partialIter 2 2 le_rfl (quarticHigherSeq k) x) ^ 2
        = ∫ x in Ioo (-1) 1, (1 / (1 / c)) * quarticDoubleWell (f x) +
            (1 / c) ^ (2 * 2 - 1) * (iteratedDeriv 2 f x) ^ 2 := by
          refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
          filter_upwards [hspec.1, hspec.2] with x h1 h2; rw [h1, h2]
      _ = ∫ x in Ioo (-1) 1, (Icc (-c⁻¹) c⁻¹).indicator
            (fun x ↦ (1 / (1 / c)) * quarticDoubleWell (f x) +
              (1 / c) ^ (2 * 2 - 1) * (iteratedDeriv 2 f x) ^ 2) x := by
          refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
          by_cases hx : x ∈ Icc (-c⁻¹) c⁻¹
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx, (h_pt x).1 hx]
      _ = ∫ x in Icc (-c⁻¹) c⁻¹, (1 / (1 / c)) * quarticDoubleWell (f x) +
            (1 / c) ^ (2 * 2 - 1) * (iteratedDeriv 2 f x) ^ 2 := by
          rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
      _ ≤ ∫ _x in Icc (-c⁻¹) c⁻¹, c * (1 + L ^ 2 / 4) :=
          setIntegral_mono_on (hE_int.mono_set hsub) (integrableOn_const (by simp))
            isClosed_Icc.measurableSet fun x _ ↦ (h_pt x).2
      _ = 2 * (1 + L ^ 2 / 4) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hc_pos]), mul_comm]
          field_simp [hc_pos.ne']; ring

/-- Negative double-well witness: `zeroPlateauWell` omits `IsDoubleWellOn` and has
`higherOrderTransitionCost zeroPlateauWell 2 = 0`, violating `higherOrderTransitionCost_pos`. -/
theorem higherOrderTransitionCost_zeroPlateauWell :
    higherOrderTransitionCost zeroPlateauWell 2 = 0 := by
  have hnn : 0 ≤ higherOrderTransitionCost zeroPlateauWell 2 :=
    higherOrderTransitionCost_nonneg continuous_nonneg_hasTailLowerBound_zeroPlateauWell.2.1 2
  refine le_antisymm ?_ hnn
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  have hle_eps : ∀ R : ℝ, 1 ≤ R →
      higherOrderTransitionCost zeroPlateauWell 2 ≤ (L ^ 2 / 2) / R ^ 3 := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    let c : ℝ := R⁻¹; have hc_pos : 0 < c := inv_pos.mpr hR_pos
    let f : ℝ → ℝ := fun x ↦ smoothPhaseTransition (c * x)
    have hf_cd : ContDiff ℝ (2 : ℕ) f := (contDiff_smoothPhaseTransition_rescaled c).of_le (by simp)
    have hf_mem : f ∈ higherOrderAdmissibleSet 2 :=
      mem_higherOrderAdmissibleSet.mpr ⟨memWkpLoc_of_contDiff hf_cd, R, hR_pos,
        fun _ hx ↦ smoothPhaseTransition_rescaled_of_pos_le hc_pos
          (by dsimp [c]; rw [inv_inv]; exact hx.le),
        fun _ hx ↦ smoothPhaseTransition_rescaled_of_le_neg hc_pos
          (by dsimp [c]; rw [inv_inv]; exact hx.le)⟩
    have hint_ae : higherOrderTransitionIntegrand zeroPlateauWell 2 f =ᵐ[volume]
        fun x ↦ (iteratedDeriv 2 f x) ^ 2 := by
      filter_upwards [weakDerivLoc_of_contDiff (p := 2) hf_cd le_rfl] with x hx
      have hW0 : zeroPlateauWell (f x) = 0 := by
        rw [zeroPlateauWell_apply, max_eq_right]
        linarith [abs_le.mpr (smoothPhaseTransition_mem_Icc (c * x))]
      rw [higherOrderTransitionIntegrand_apply, hW0, zero_add, hx]
    have h_out : ∀ x ∉ Icc (-R) R, (iteratedDeriv 2 f x) ^ 2 = 0 := fun x hx ↦ by
      have hx' : x ∉ Icc (-c⁻¹) c⁻¹ := by dsimp [c]; rwa [inv_inv]
      rw [iteratedDeriv_two_smoothPhaseTransition_rescaled_eq_zero hc_pos hx', zero_pow two_ne_zero]
    have hcs := csInf_le (bddBelow_higherOrderTransitionCost_image
      continuous_nonneg_hasTailLowerBound_zeroPlateauWell.2.1 2) ⟨f, hf_mem, rfl⟩
    rw [← higherOrderTransitionCost_def] at hcs
    refine hcs.trans ?_; dsimp only
    rw [integral_congr_ae hint_ae, ← setIntegral_eq_integral_of_forall_compl_eq_zero h_out]
    calc ∫ x in Icc (-R) R, (iteratedDeriv 2 f x) ^ 2
        ≤ ∫ _x in Icc (-R) R, (c ^ 2 / 2 * L) ^ 2 :=
          setIntegral_mono_on
            (((hf_cd.continuous_iteratedDeriv 2 le_rfl).pow 2).continuousOn.integrableOn_Icc)
            (integrableOn_const (by simp)) isClosed_Icc.measurableSet
            fun x _ ↦ iteratedDeriv_two_smoothPhaseTransition_rescaled_sq_le hL x
      _ = (L ^ 2 / 2) / R ^ 3 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), mul_comm]
          dsimp [c]; field_simp [hR_pos.ne']; ring
  by_contra hc_pos; push Not at hc_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((L ^ 2 / 2) / higherOrderTransitionCost zeroPlateauWell 2 + 1)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h1 := hle_eps ((N : ℝ) + 1) hN1
  have hgt : (L ^ 2 / 2) / ((N : ℝ) + 1) ^ 3 < higherOrderTransitionCost zeroPlateauWell 2 := by
    have h1' : (L ^ 2 / 2) / ((N : ℝ) + 1) < higherOrderTransitionCost zeroPlateauWell 2 :=
      (div_lt_iff₀ (by linarith)).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hc_pos).mp (by linarith))
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_self_pow₀ hN1 (by norm_num))).trans_lt h1'
  linarith

/-- Negative dichotomy witness: `zeroPlateauWell` fails `unitInterval_phase_dichotomy` at `n = 2`
and `η = 1 / 2`, as witnessed by `0 ∈ W^{2,2}(-1, 1)`. -/
theorem not_unitInterval_phase_dichotomy_zeroPlateauWell :
    ¬ ∃ c₀ > (0 : ℝ), ∀ (v : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2) (g : ℝ → ℝ),
      ContinuousOn g (Ioo (-1 : ℝ) 1) →
      g =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] Wkp.value 2 v →
      (∃ x ∈ Ioo (-1 : ℝ) 1, (1 / 2 : ℝ) ≤ |g x - 1|) →
      (∃ x ∈ Ioo (-1 : ℝ) 1, (1 / 2 : ℝ) ≤ |g x + 1|) →
      c₀ ≤ ∫ y in Ioo (-1 : ℝ) 1,
        zeroPlateauWell (Wkp.value 2 v y) + (partialIter 2 2 le_rfl v y) ^ 2 := by
  rintro ⟨c₀, hc₀, hdic⟩
  have h0_val : (0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      Wkp.value 2 (0 : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2) := by
    rw [← Wkp.valueL_apply, map_zero]; exact (Lp.coeFn_zero ℝ 2 _).symm
  have h0_der : (partialIter 2 2 le_rfl
      (0 : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1) 1)]
      (0 : ℝ → ℝ) := by
    rw [← partialIterL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  have hbound := hdic 0 0 continuousOn_const h0_val
    ⟨0, by norm_num, by norm_num⟩ ⟨0, by norm_num, by norm_num⟩
  have hcongr : ∫ y in Ioo (-1 : ℝ) 1,
      zeroPlateauWell (Wkp.value 2 (0 : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2) y) +
      (partialIter 2 2 le_rfl (0 : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2) y) ^ 2 =
      ∫ _y in Ioo (-1 : ℝ) 1, (0 : ℝ) := by
    refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
    filter_upwards [h0_val, h0_der] with y hy1 hy2; rw [← hy1, hy2]; simp [zeroPlateauWell_apply]
  rw [hcongr, integral_zero] at hbound; linarith

/-- Negative compactness witness: `decayingDoubleWell` satisfies `IsDoubleWellOn` yet omits
`HasTailLowerBound`, and the constant sequence `u_k ≡ k + 1` in `W^{2,2}(0, 1)` with
`ε_k = 1 / (k + 1)` has uniformly bounded energy `≤ 1`, yet admits no subsequence converging in
measure on `(0, 1)`. -/
theorem exists_const_bounded_higherEnergy_no_tendstoInMeasure_decayingDoubleWell :
    ∃ (ε : ℕ → ℝ) (u : ℕ → Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2),
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, higherOrderModicaMortolaEnergy (ε k) decayingDoubleWell 2 0 1 (u k) ≤ 1) ∧
      ¬ ∃ (φ : ℕ → ℕ) (u₀ : ℝ → ℝ), StrictMono φ ∧
        TendstoInMeasure (volume.restrict (Ioo (0 : ℝ) 1))
          (fun j ↦ (Wkp.value 2 (u (φ j)) : ℝ → ℝ)) atTop u₀ := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hex : ∀ k : ℕ, ∃ w : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (k : ℝ) + 1 := fun k ↦
    (memWkpLoc_def 2 2 _).mp
      (memWkpLoc_of_contDiff (k := 2) (p := 2) (contDiff_const (c := (k : ℝ) + 1))) 0 1
      zero_lt_one
  let u : ℕ → Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 := fun k ↦ (hex k).choose
  have hval : ∀ k, (Wkp.value 2 (u k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun _ ↦ (k : ℝ) + 1 := fun k ↦ (hex k).choose_spec
  have hder : ∀ k, (partialIter 2 2 le_rfl (u k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun _ ↦ (0 : ℝ) := fun k ↦ by
    have hf_cd : ContDiff ℝ (2 : ℕ) (fun _ : ℝ ↦ (k : ℝ) + 1) := contDiff_const
    have hweak := weakDerivLoc_ae_eq_partialIter (memWkpLoc_of_contDiff hf_cd) le_rfl
      zero_lt_one (u k) (hval k)
    have hcd : weakDerivLoc 2 2 2 (fun _ : ℝ ↦ (k : ℝ) + 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        iteratedDeriv 2 (fun _ : ℝ ↦ (k : ℝ) + 1) :=
      ae_restrict_of_ae (weakDerivLoc_of_contDiff (p := 2) hf_cd le_rfl)
    refine hweak.symm.trans (hcd.trans (EventuallyEq.of_eq ?_))
    ext x; rw [iteratedDeriv_const, ite_eq_right (by omega)]
  refine ⟨ε, u, fun k ↦ by positivity, tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), fun k ↦ ?_, ?_⟩
  · rw [higherOrderModicaMortolaEnergy_def]
    have h1 : ∫ x in Ioo (0 : ℝ) 1,
        (1 / ε k) * decayingDoubleWell (Wkp.value 2 (u k) x) +
        (ε k) ^ (2 * 2 - 1) * (partialIter 2 2 le_rfl (u k) x) ^ 2 =
        ∫ _x in Ioo (0 : ℝ) 1, ((k : ℝ) + 1) * decayingDoubleWell ((k : ℝ) + 1) := by
      refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
      filter_upwards [hval k, hder k] with x hv hd
      dsimp only [ε]; rw [hv, hd, one_div_one_div, zero_pow two_ne_zero, mul_zero, add_zero]
    rw [h1, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]; norm_num
    set t : ℝ := (k : ℝ) + 1
    have ht1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht_pos : 0 < t := by positivity
    have hden : (0 : ℝ) < (1 + t ^ 2) ^ 2 := by positivity
    calc t * ((t ^ 2 - 1) ^ 2 / (1 + t ^ 2) ^ 4)
        ≤ t * ((1 + t ^ 2) ^ 2 / (1 + t ^ 2) ^ 4) := by gcongr <;> nlinarith
      _ = t / (1 + t ^ 2) ^ 2 := by
          rw [show (1 + t ^ 2) ^ 4 = (1 + t ^ 2) ^ 2 * (1 + t ^ 2) ^ 2 by ring,
            div_mul_cancel_left₀ hden.ne', ← div_eq_mul_inv]
      _ ≤ t / t ^ 4 := div_le_div_of_nonneg_left ht_pos.le (pow_pos ht_pos 4) (by
          rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ (sq_nonneg t) (by linarith) 2)
      _ ≤ 1 := (div_le_one (pow_pos ht_pos 4)).mpr (le_self_pow₀ ht1 (by norm_num))
  · rintro ⟨φ, u₀, hφ, hmeas⟩
    obtain ⟨ψ, hψ, hconv⟩ := hmeas.exists_seq_tendsto_ae
    have hval_all : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        ∀ j, Wkp.value 2 (u (φ (ψ j))) x = (φ (ψ j) : ℝ) + 1 :=
      ae_all_iff.mpr fun j ↦ hval (φ (ψ j))
    have hpos : volume (Ioo (0 : ℝ) 1) ≠ 0 :=
      (isOpen_Ioo.measure_pos volume ⟨1 / 2, by norm_num, by norm_num⟩).ne'
    obtain ⟨x, _, hcon, hvals⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hpos (hconv.and hval_all)
    exact not_tendsto_atTop_of_tendsto_nhds (hcon.congr fun j ↦ hvals j)
      ((tendsto_natCast_atTop_atTop.comp (hφ.comp hψ).tendsto_atTop).atTop_add tendsto_const_nhds)

end Witnesses

end TwoValuedBV

end
