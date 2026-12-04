/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.DiniSparseDomination
public import PaperLib.Analysis.HarmonicAnalysis.RealIntervalSparse

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# One-Dimensional Bilinear Sparse Domination for Dini Operators

This module transfers the uniform shifted-dyadic sparse domination theorem
(`MeasureTheory.exists_dini_sparse_domination_on_cube`) from `Fin 1 → ℝ` to `ℝ`, proving
`MeasureTheory.exists_dini_bilinear_sparse_domination` under standard Lean axioms: for fixed real
normed spaces `H, G`, constants `C₁, A_T : ℝ≥0`, and a Dini modulus `ω`, there exist a uniform
constant `C : ℝ≥0` and sparsity parameter `η ∈ (0, 1)` depending only on `C₁`, `diniIntegral ω`,
and `A_T` such that for every `L²`-bounded linear operator `T' : L²(ℝ; H) →L[ℝ] L²(ℝ; G)` of weak
type `(1, 1)` with constant `A_T` and a Dini Calderón–Zygmund kernel `K'`, every compactly
supported `f ∈ L²(ℝ; H)`, and every compactly supported a.e.-measurable `u : ℝ → ℝ≥0∞`, there
exists a countable `η`-sparse family `𝒮` of bounded positive-measure intervals in `ℝ` satisfying
`∫⁻ x, ‖T' f x‖ₑ * u x ≤ C * ∑' I : 𝒮, (⨍⁻ y in I, ‖f y‖ₑ) * (⨍⁻ y in I, u y) * volume I`.

## Main definitions

* None (transfers sparse domination to `ℝ` using existing carriers).

## Main results

* `MeasureTheory.exists_dini_bilinear_sparse_domination`.

## References

* F. Ballesta–Yagüe, J. M. Conde–Alonso, *Sparse domination via the Calderón–Zygmund
  decomposition: the example of Dini-smooth kernels*, J. Geom. Anal. **35** (2025), Article 348.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Grad. Texts in Math. **249**, Springer,
  New York, 2014, doi:10.1007/978-1-4939-1194-3.
* A. K. Lerner, *On pointwise estimates involving sparse operators*, New York J. Math. **22**
  (2016), 341–349.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section BilinearReal

private noncomputable def coord1D : (Fin 1 → ℝ) ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

private lemma measurePreserving_coord1D :
    MeasurePreserving coord1D (volume : Measure (Fin 1 → ℝ)) volume :=
  MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ

private lemma continuous_coord1D : Continuous coord1D :=
  continuous_apply (0 : Fin 1)

private lemma dist_coord1D (x y : Fin 1 → ℝ) : dist x y = dist (coord1D x) (coord1D y) :=
  ((IsometryEquiv.funUnique (Fin 1) ℝ).dist_eq x y).symm

private noncomputable def lpCoord1D (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp E 2 (volume : Measure (Fin 1 → ℝ)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_coord1D
    (measurePreserving_coord1D.symm coord1D) (.of_forall coord1D.apply_symm_apply)

private lemma coeFn_lpCoord1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E 2 (volume : Measure ℝ)) :
    (lpCoord1D E f : (Fin 1 → ℝ) → E) =ᵐ[volume] f ∘ coord1D :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ..

private lemma coeFn_lpCoord1D_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E 2 (volume : Measure (Fin 1 → ℝ))) :
    ((lpCoord1D E).symm f : ℝ → E) =ᵐ[volume] f ∘ coord1D.symm :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ..

private lemma ae_eq_comp_lpCoord1D_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Lp E 2 (volume : Measure (Fin 1 → ℝ))) :
    (((lpCoord1D E).symm φ : ℝ → E) ∘ coord1D) =ᵐ[volume] φ := by
  filter_upwards [measurePreserving_coord1D.quasiMeasurePreserving.ae_eq_comp
    (coeFn_lpCoord1D_symm φ)] with z hz
  simpa using hz

private lemma lpCoord1D_comp_symm {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T' : Lp H 2 (volume : Measure ℝ) →L[ℝ] Lp G 2 (volume : Measure ℝ))
    (f : Lp H 2 (volume : Measure ℝ)) :
    ((lpCoord1D G).toContinuousLinearEquiv.toContinuousLinearMap ∘L T' ∘L
      (lpCoord1D H).symm.toContinuousLinearEquiv.toContinuousLinearMap) (lpCoord1D H f) =
      lpCoord1D G (T' f) := by
  change lpCoord1D G (T' ((lpCoord1D H).symm (lpCoord1D H f))) = lpCoord1D G (T' f)
  rw [(lpCoord1D H).symm_apply_apply]

private lemma lpCoord1D_rep {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T' : Lp H 2 (volume : Measure ℝ) →L[ℝ] Lp G 2 (volume : Measure ℝ))
    (K' : ℝ → ℝ → H →L[ℝ] G)
    (hrep : ∀ (f : Lp H 2 (volume : Measure ℝ)) (s : Set ℝ), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y))
    (φ : Lp H 2 (volume : Measure (Fin 1 → ℝ))) (s : Set (Fin 1 → ℝ))
    (hs : IsCompact s) (hφ : ∀ᵐ y, y ∉ s → φ y = 0) :
    ∀ᵐ ξ, ξ ∉ s →
      ((lpCoord1D G).toContinuousLinearEquiv.toContinuousLinearMap ∘L T' ∘L
        (lpCoord1D H).symm.toContinuousLinearEquiv.toContinuousLinearMap) φ ξ =
        ∫ y, K' (coord1D ξ) (coord1D y) (φ y) := by
  let φ_r : Lp H 2 (volume : Measure ℝ) := (lpCoord1D H).symm φ
  have hs_r : IsCompact (coord1D '' s) := hs.image continuous_coord1D
  have hφ_r : ∀ᵐ y, y ∉ coord1D '' s → φ_r y = 0 := by
    filter_upwards [coeFn_lpCoord1D_symm φ,
      (measurePreserving_coord1D.symm coord1D).quasiMeasurePreserving.ae hφ] with y hy hφy hnot
    rw [hy]
    exact hφy fun hmem ↦ hnot ⟨coord1D.symm y, hmem, coord1D.apply_symm_apply y⟩
  have hφ_comp : (φ_r : ℝ → H) ∘ coord1D =ᵐ[volume] φ := ae_eq_comp_lpCoord1D_symm φ
  have hT_eq : ((lpCoord1D G).toContinuousLinearEquiv.toContinuousLinearMap ∘L T' ∘L
      (lpCoord1D H).symm.toContinuousLinearEquiv.toContinuousLinearMap) φ =
      lpCoord1D G (T' φ_r) := rfl
  filter_upwards [coeFn_lpCoord1D (T' φ_r),
    measurePreserving_coord1D.quasiMeasurePreserving.ae (hrep φ_r _ hs_r hφ_r)]
    with ξ hξ hrepξ hξs
  rw [hT_eq, hξ, Function.comp_apply,
    hrepξ fun ⟨z, hz, hzξ⟩ ↦ hξs (coord1D.injective hzξ ▸ hz),
    ← measurePreserving_coord1D.integral_comp' (fun y ↦ K' (coord1D ξ) y (φ_r y))]
  exact integral_congr_ae (hφ_comp.mono fun y hy ↦ congrArg (K' (coord1D ξ) (coord1D y)) hy)

private lemma lpCoord1D_weakType {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A_T : ℝ≥0}
    (T' : Lp H 2 (volume : Measure ℝ) →L[ℝ] Lp G 2 (volume : Measure ℝ))
    (hweak : ∀ (f : Lp H 2 (volume : Measure ℝ)) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ)
    (φ : Lp H 2 (volume : Measure (Fin 1 → ℝ))) (t : ℝ≥0∞) :
    t * volume {x | t < ‖((lpCoord1D G).toContinuousLinearEquiv.toContinuousLinearMap ∘L T' ∘L
      (lpCoord1D H).symm.toContinuousLinearEquiv.toContinuousLinearMap) φ x‖ₑ} ≤
      A_T * ∫⁻ x, ‖φ x‖ₑ := by
  let φ_r : Lp H 2 (volume : Measure ℝ) := (lpCoord1D H).symm φ
  have hφ_comp : (φ_r : ℝ → H) ∘ coord1D =ᵐ[volume] φ := ae_eq_comp_lpCoord1D_symm φ
  have hT_comp : (((lpCoord1D G).toContinuousLinearEquiv.toContinuousLinearMap ∘L T' ∘L
      (lpCoord1D H).symm.toContinuousLinearEquiv.toContinuousLinearMap) φ : (Fin 1 → ℝ) → G) =ᵐ[
      volume] (T' φ_r : ℝ → G) ∘ coord1D :=
    coeFn_lpCoord1D (T' φ_r)
  have hmeas_eq : volume {x | t < ‖((lpCoord1D G).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      T' ∘L (lpCoord1D H).symm.toContinuousLinearEquiv.toContinuousLinearMap) φ x‖ₑ} =
      volume {y | t < ‖T' φ_r y‖ₑ} := by
    let fT := (Lp.aestronglyMeasurable (T' φ_r)).eNorm.mk
    have hfT_ae : (fun y ↦ ‖T' φ_r y‖ₑ) =ᵐ[volume] fT :=
      (Lp.aestronglyMeasurable (T' φ_r)).eNorm.ae_eq_mk
    have hfT_meas : Measurable fT := (Lp.aestronglyMeasurable (T' φ_r)).eNorm.measurable_mk
    have hset_L : ({x | t < ‖((lpCoord1D G).toContinuousLinearEquiv.toContinuousLinearMap ∘L T' ∘L
        (lpCoord1D H).symm.toContinuousLinearEquiv.toContinuousLinearMap) φ x‖ₑ} :
        Set (Fin 1 → ℝ)) =ᵐ[volume] coord1D ⁻¹' {y | t < fT y} := by
      filter_upwards [hT_comp, measurePreserving_coord1D.quasiMeasurePreserving.ae hfT_ae]
        with z hz hfz
      simp only [mem_ofPred_eq, mem_preimage]
      rw [hz, Function.comp_apply, hfz]
    have hset_R : ({y | t < ‖T' φ_r y‖ₑ} : Set ℝ) =ᵐ[volume] {y | t < fT y} :=
      hfT_ae.mono fun y (hfy : ‖T' φ_r y‖ₑ = fT y) ↦ by
        change (t < ‖T' φ_r y‖ₑ) ↔ (t < fT y)
        rw [hfy]
    rw [measure_congr hset_L, measure_congr hset_R]
    exact measurePreserving_coord1D.measure_preimage
      (measurableSet_lt measurable_const hfT_meas).nullMeasurableSet
  have hL1_eq : ∫⁻ x, ‖φ x‖ₑ = ∫⁻ y, ‖φ_r y‖ₑ := by
    calc ∫⁻ x, ‖φ x‖ₑ = ∫⁻ x, ‖φ_r (coord1D x)‖ₑ :=
          lintegral_congr_ae (hφ_comp.symm.mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
      _ = ∫⁻ y, ‖φ_r y‖ₑ :=
          measurePreserving_coord1D.lintegral_comp_emb coord1D.measurableEmbedding
            (fun y ↦ ‖φ_r y‖ₑ)
  rw [hmeas_eq, hL1_eq]
  exact hweak φ_r t

/-- **Bilinear Dini sparse domination on `ℝ`**: given `C₁, A_T : ℝ≥0` and a Dini modulus `ω`,
there exist a uniform constant `C : ℝ≥0` and sparsity parameter `η ∈ (0, 1)` depending only on
`C₁`, `diniIntegral ω`, and `A_T` such that for every `L²`-bounded linear operator `T'` on
`L²(ℝ; H)` of weak type `(1, 1)` with constant `A_T` and a Dini Calderón–Zygmund kernel `K'`,
every compactly supported `f ∈ L²(ℝ; H)`, and every compactly supported measurable `u : ℝ → ℝ≥0∞`,
there exists a countable `η`-sparse family `𝒮` of bounded real intervals satisfying
`∫⁻ x, ‖T' f x‖ₑ * u x ≤ C * ∑' I : 𝒮, (⨍⁻ y in I, ‖f y‖ₑ) * (⨍⁻ y in I, u y) * volume I`. -/
theorem exists_dini_bilinear_sparse_domination
    {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {C₁ A_T : ℝ≥0} {ω : ℝ → ℝ} (hω : IsDiniModulus ω) :
    ∃ (C : ℝ≥0) (η : ℝ), 0 < η ∧ η < 1 ∧ ∀ {C₀ : ℝ≥0}
      (T' : Lp H 2 (volume : Measure ℝ) →L[ℝ] Lp G 2 (volume : Measure ℝ))
      {K' : ℝ → ℝ → H →L[ℝ] G},
      StronglyMeasurable (Function.uncurry K') →
      (∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-1 : ℝ)) →
      (∀ x x' y, 2 * dist x x' < dist x' y →
        ‖K' x y - K' x' y‖ ≤ C₁ * (ω (dist x x' / dist x' y) * dist x' y ^ (-1 : ℝ))) →
      (∀ (f : Lp H 2 (volume : Measure ℝ)) (s : Set ℝ), IsCompact s →
        (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y)) →
      (∀ (f : Lp H 2 (volume : Measure ℝ)) (t : ℝ≥0∞),
        t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ) →
      ∀ (f : Lp H 2 (volume : Measure ℝ)) {K_f : Set ℝ},
        IsCompact K_f → (∀ᵐ y, y ∉ K_f → f y = 0) →
        ∀ {u : ℝ → ℝ≥0∞} {K_g : Set ℝ}, AEMeasurable u volume →
        IsCompact K_g → (∀ᵐ y, y ∉ K_g → u y = 0) →
        ∃ (𝒮 : Set (Set ℝ)) (E : Set ℝ → Set ℝ),
          𝒮.Countable ∧
          (∀ I ∈ 𝒮, I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞) ∧
          (∀ I ∈ 𝒮, MeasurableSet (E I) ∧ E I ⊆ I) ∧
          𝒮.PairwiseDisjoint E ∧
          (∀ I ∈ 𝒮, ENNReal.ofReal η * volume I ≤ volume (E I)) ∧
          ∫⁻ x, ‖T' f x‖ₑ * u x ≤
            (C : ℝ≥0∞) * ∑' I : 𝒮,
              (⨍⁻ y in I.1, ‖f y‖ₑ ∂volume) * (⨍⁻ y in I.1, u y ∂volume) * volume I.1 := by
  classical
  -- Step 1: Pull `T'` and `K'` back from `ℝ` to `Fin 1 → ℝ` via `coord1D`.
  obtain ⟨C_pi, h_pi⟩ :=
    exists_dini_sparse_domination_on_cube (ι := Fin 1) (H := H) (G := G) hω
  obtain ⟨η, hη₀, hη₁, h_union⟩ :=
    exists_sparse_iUnion_intervals (ι := Fin 1 → Fin 3) (η := (1 : ℝ) / 32)
      (by norm_num) (by norm_num)
  refine ⟨3 * C_pi, η, hη₀, hη₁,
    fun {C₀} T' {K'} hK'_meas hsize hsmooth₁ hrep hweak f {K_f} hKf hf_supp
      {u} {K_g} hu_meas hKg hu_supp ↦ ?_⟩
  let T_pi : Lp H 2 (volume : Measure (Fin 1 → ℝ)) →L[ℝ]
      Lp G 2 (volume : Measure (Fin 1 → ℝ)) :=
    (lpCoord1D G).toContinuousLinearEquiv.toContinuousLinearMap ∘L T' ∘L
      (lpCoord1D H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K_pi : (Fin 1 → ℝ) → (Fin 1 → ℝ) → H →L[ℝ] G := fun x y ↦ K' (coord1D x) (coord1D y)
  have hK_pi_meas : StronglyMeasurable (Function.uncurry K_pi) :=
    hK'_meas.comp_measurable (coord1D.measurable.prodMap coord1D.measurable)
  have hsize_pi : ∀ x y : Fin 1 → ℝ, x ≠ y →
      ‖K_pi x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card (Fin 1) : ℝ)) := fun x y hne ↦ by
    rw [Fintype.card_fin, Nat.cast_one, dist_coord1D]
    exact hsize (coord1D x) (coord1D y) fun heq ↦ hne (coord1D.injective heq)
  have hsmooth_pi : ∀ x x' y : Fin 1 → ℝ, 2 * dist x x' < dist x' y →
      ‖K_pi x y - K_pi x' y‖ ≤
        C₁ * (ω (dist x x' / dist x' y) * dist x' y ^ (-(Fintype.card (Fin 1) : ℝ))) :=
    fun x x' y hcond ↦ by
      rw [Fintype.card_fin, Nat.cast_one, dist_coord1D, dist_coord1D]
      rw [dist_coord1D, dist_coord1D] at hcond
      exact hsmooth₁ (coord1D x) (coord1D x') (coord1D y) hcond
  have hrep_pi : ∀ (φ : Lp H 2 (volume : Measure (Fin 1 → ℝ))) (s : Set (Fin 1 → ℝ)),
      IsCompact s → (∀ᵐ y, y ∉ s → φ y = 0) →
      ∀ᵐ ξ, ξ ∉ s → T_pi φ ξ = ∫ y, K_pi ξ y (φ y) :=
    lpCoord1D_rep T' K' hrep
  have hweak_pi : ∀ (φ : Lp H 2 (volume : Measure (Fin 1 → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T_pi φ x‖ₑ} ≤ A_T * ∫⁻ x, ‖φ x‖ₑ :=
    lpCoord1D_weakType T' hweak
  -- Step 2: Enclose `K_f ∪ K_g` in a shifted dyadic cube `Q₀` and invoke cube sparse domination.
  obtain ⟨r₀, hr₀⟩ := (hKf.union hKg).isBounded.subset_closedBall 0
  set R : ℝ := max r₀ 0
  have hKfg_Icc : K_f ∪ K_g ⊆ Icc (-R) R := fun y hy ↦ by
    have hmem := hr₀.trans (closedBall_subset_closedBall (le_max_left r₀ 0)) hy
    rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * R + 1)
  have hk₀_cond : R - (-R) < (2 : ℝ) ^ (N : ℤ) / 3 := by
    have h2N : (N : ℝ) < (2 : ℝ) ^ (N : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
    linarith
  obtain ⟨ω₀, m₀, hcov⟩ := exists_shiftedDyadicCube_superset_pi_Icc (ι := Fin 1)
    (k := (N : ℤ)) (a := fun _ ↦ -R) (b := fun _ ↦ R)
    (fun _ ↦ by linarith [le_max_right r₀ 0]) (fun _ ↦ hk₀_cond)
  let Q₀ : Set (Fin 1 → ℝ) := shiftedDyadicCube ω₀ (N : ℤ) m₀
  have hKf_sub_Q₀ : K_f ⊆ coord1D '' Q₀ := fun y hy ↦
    ⟨coord1D.symm y, hcov fun _ _ ↦ hKfg_Icc (Or.inl hy), coord1D.apply_symm_apply y⟩
  have hKg_sub_Q₀ : K_g ⊆ coord1D '' Q₀ := fun y hy ↦
    ⟨coord1D.symm y, hcov fun _ _ ↦ hKfg_Icc (Or.inr hy), coord1D.apply_symm_apply y⟩
  let f_pi : Lp H 2 (volume : Measure (Fin 1 → ℝ)) := lpCoord1D H f
  obtain ⟨𝒮_pi, E_pi, hE_meas, hE_sub, hE_disj, hE_vol, hdom_pi⟩ :=
    h_pi T_pi hK_pi_meas hsize_pi hsmooth_pi hrep_pi hweak_pi ω₀ (N, m₀) f_pi
  have hfive_eq : lpIndicator (fiveCube ω₀ (N : ℤ) m₀)
      (measurableSet_fiveCube ω₀ (N : ℤ) m₀) f_pi = f_pi := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [coeFn_lpIndicator (fiveCube ω₀ (N : ℤ) m₀)
        (measurableSet_fiveCube ω₀ (N : ℤ) m₀) f_pi,
      coeFn_lpCoord1D f, measurePreserving_coord1D.quasiMeasurePreserving.ae hf_supp]
      with z h1 h2 hsupp
    rw [h1]
    by_cases hz : z ∈ fiveCube ω₀ (N : ℤ) m₀
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hnot_Kf : coord1D z ∉ K_f := fun hmem ↦ by
        obtain ⟨w, hwQ₀, hwz⟩ := hKf_sub_Q₀ hmem
        rw [coord1D.injective hwz] at hwQ₀
        exact hz (shiftedDyadicCube_subset_fiveCube ω₀ (N : ℤ) m₀ hwQ₀)
      symm
      exact h2.trans (hsupp hnot_Kf)
  rw [hfive_eq] at hdom_pi
  -- Step 3: Transport the `3` shifted-dyadic families to `ℝ` and merge via sparsity closure.
  have hpieces : ∀ ω' : Fin 1 → Fin 3, ∃ E_r : Set ℝ → Set ℝ,
      (∀ I ∈ shiftedDyadicCubeImage ω' '' 𝒮_pi ω', MeasurableSet (E_r I) ∧ E_r I ⊆ I) ∧
      (shiftedDyadicCubeImage ω' '' 𝒮_pi ω').PairwiseDisjoint E_r ∧
      (∀ I ∈ shiftedDyadicCubeImage ω' '' 𝒮_pi ω',
        ENNReal.ofReal ((1 : ℝ) / 32) * volume I ≤ volume (E_r I)) := fun ω' ↦ by
    have hvol32 : ∀ r ∈ 𝒮_pi ω',
        volume (shiftedDyadicCube ω' r.1 r.2) ≤ ENNReal.ofReal 32 * volume (E_pi ω' r) := by
      intro r hr
      calc volume (shiftedDyadicCube ω' r.1 r.2)
          ≤ 2 * (16 : ℝ≥0∞) ^ Fintype.card (Fin 1) * volume (E_pi ω' r) := hE_vol ω' r hr
        _ = ENNReal.ofReal 32 * volume (E_pi ω' r) := by
            rw [Fintype.card_fin, pow_one, ENNReal.ofReal_ofNat]; norm_num
    simpa only [one_div] using exists_shiftedDyadicCubeImage_sparse_pieces ω' (𝒮_pi ω')
      (M := 32) (by norm_num) (fun r hr ↦ hE_meas ω' r hr) (fun r hr ↦ hE_sub ω' r hr)
      (hE_disj ω') hvol32
  choose E_real hE_real_sub hE_real_disj hE_real_vol using hpieces
  let 𝒮_real : (Fin 1 → Fin 3) → Set (Set ℝ) := fun ω' ↦ shiftedDyadicCubeImage ω' '' 𝒮_pi ω'
  obtain ⟨E_tot, hE_tot_sub, hE_tot_disj, hE_tot_vol⟩ := h_union
    (𝒮 := 𝒮_real) (E := E_real)
    (fun ω' ↦ (to_countable (𝒮_pi ω')).image (shiftedDyadicCubeImage ω'))
    (fun ω' _ ⟨r, _, hrI⟩ ↦ hrI ▸ isRealInterval_shiftedDyadicCubeImage ω' r)
    hE_real_sub hE_real_disj hE_real_vol
  let 𝒮_tot : Set (Set ℝ) := ⋃ ω' : Fin 1 → Fin 3, 𝒮_real ω'
  refine ⟨𝒮_tot, E_tot, countable_iUnion fun ω' ↦ (to_countable (𝒮_pi ω')).image _,
    fun I hI ↦ by
      rw [mem_iUnion] at hI
      obtain ⟨ω', r, _, rfl⟩ := hI
      exact isRealInterval_shiftedDyadicCubeImage ω' r,
    hE_tot_sub, hE_tot_disj, hE_tot_vol, ?_⟩
  -- Step 4: Pair pointwise domination against `u ∘ coord1D` and integrate over `ℝ`.
  have hT_comp : (T_pi f_pi : (Fin 1 → ℝ) → G) =ᵐ[volume] (T' f : ℝ → G) ∘ coord1D := by
    have heq : T_pi f_pi = lpCoord1D G (T' f) := lpCoord1D_comp_symm T' f
    rw [heq]
    exact coeFn_lpCoord1D (T' f)
  have hu_pi_supp : ∀ᵐ z : Fin 1 → ℝ, z ∉ Q₀ → u (coord1D z) = 0 := by
    filter_upwards [measurePreserving_coord1D.quasiMeasurePreserving.ae hu_supp] with z hzu hzQ
    refine hzu fun hmem ↦ ?_
    obtain ⟨w, hwQ, hwz⟩ := hKg_sub_Q₀ hmem
    rw [coord1D.injective hwz] at hwQ
    exact hzQ hwQ
  have hf_pi_norm : ∀ᵐ z : Fin 1 → ℝ, ‖f_pi z‖ₑ = ‖f (coord1D z)‖ₑ :=
    (coeFn_lpCoord1D f).mono fun z hz ↦ by dsimp only [f_pi] at hz ⊢; rw [hz]; rfl
  have hLHS : ∫⁻ x, ‖T' f x‖ₑ * u x = ∫⁻ z in Q₀, ‖T_pi f_pi z‖ₑ * u (coord1D z) := by
    rw [← measurePreserving_coord1D.lintegral_comp_emb coord1D.measurableEmbedding
      (fun x ↦ ‖T' f x‖ₑ * u x)]
    calc ∫⁻ z, ‖T' f (coord1D z)‖ₑ * u (coord1D z)
        = ∫⁻ z, ‖T_pi f_pi z‖ₑ * u (coord1D z) :=
          lintegral_congr_ae (hT_comp.symm.mono fun z hz ↦ by
            dsimp only [Function.comp_apply] at hz
            dsimp only
            rw [hz])
      _ = ∫⁻ z in Q₀, ‖T_pi f_pi z‖ₑ * u (coord1D z) := by
          rw [← lintegral_indicator (measurableSet_shiftedDyadicCube ω₀ (N : ℤ) m₀)]
          refine lintegral_congr_ae (hu_pi_supp.mono fun z hzu ↦ ?_)
          by_cases hz : z ∈ Q₀
          · rw [indicator_of_mem hz]
          · dsimp only
            rw [indicator_of_notMem hz, hzu hz, mul_zero]
  have hsparse_congr : ∀ ω' : Fin 1 → Fin 3, ∀ z : Fin 1 → ℝ,
      sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f_pi y‖ₑ) z =
        sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z := fun ω' z ↦ by
    rw [sparseOp_def, sparseOp_def]
    refine tsum_congr fun r ↦ ?_
    have havg : ⨍⁻ y in shiftedDyadicCube ω' r.1.1 r.1.2, ‖f_pi y‖ₑ ∂volume =
        ⨍⁻ y in shiftedDyadicCube ω' r.1.1 r.1.2, ‖f (coord1D y)‖ₑ ∂volume := by
      rw [setLAverage_eq, setLAverage_eq]
      exact congrArg (· / volume (shiftedDyadicCube ω' r.1.1 r.1.2))
        (lintegral_congr_ae (ae_restrict_of_ae hf_pi_norm))
    rw [havg]
  have hsum_bd : ∑ ω' : Fin 1 → Fin 3,
      ∫⁻ z, sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z * u (coord1D z) ≤
      3 * ∑' I : 𝒮_tot,
        (⨍⁻ y in I.1, ‖f y‖ₑ ∂volume) * (⨍⁻ y in I.1, u y ∂volume) * volume I.1 := by
    have hterm : ∀ ω' : Fin 1 → Fin 3,
        ∫⁻ z, sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z * u (coord1D z) ≤
          ∑' I : 𝒮_tot,
            (⨍⁻ y in I.1, ‖f y‖ₑ ∂volume) * (⨍⁻ y in I.1, u y ∂volume) * volume I.1 := by
      intro ω'
      dsimp only [coord1D]
      rw [lintegral_sparseOp_mul_eq_tsum_shiftedDyadicCubeImage ω' (𝒮_pi ω')
        (f_real := fun x ↦ ‖f x‖ₑ) hu_meas]
      exact Summable.tsum_le_tsum_of_inj (Set.inclusion (subset_iUnion 𝒮_real ω'))
        (Set.inclusion_injective (subset_iUnion 𝒮_real ω'))
        (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl) CompleteLattice.summable CompleteLattice.summable
    calc ∑ ω' : Fin 1 → Fin 3,
          ∫⁻ z, sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z * u (coord1D z)
        ≤ ∑ _ω' : Fin 1 → Fin 3, ∑' I : 𝒮_tot,
            (⨍⁻ y in I.1, ‖f y‖ₑ ∂volume) * (⨍⁻ y in I.1, u y ∂volume) * volume I.1 :=
          Finset.sum_le_sum fun ω' _ ↦ hterm ω'
      _ = 3 * ∑' I : 𝒮_tot,
            (⨍⁻ y in I.1, ‖f y‖ₑ ∂volume) * (⨍⁻ y in I.1, u y ∂volume) * volume I.1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, pow_one, nsmul_eq_mul]
          norm_num
  have hmeas_sum : AEMeasurable
      (fun z ↦ ∑ ω' : Fin 1 → Fin 3, sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z *
        u (coord1D z)) volume :=
    Finset.aemeasurable_fun_sum Finset.univ fun ω' _ ↦
      (measurable_sparseOp ω' (𝒮_pi ω') _).aemeasurable.mul
        (hu_meas.comp_quasiMeasurePreserving measurePreserving_coord1D.quasiMeasurePreserving)
  calc ∫⁻ x, ‖T' f x‖ₑ * u x
      = ∫⁻ z in Q₀, ‖T_pi f_pi z‖ₑ * u (coord1D z) := hLHS
    _ ≤ ∫⁻ z in Q₀, (C_pi : ℝ≥0∞) *
          ∑ ω' : Fin 1 → Fin 3, sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z *
            u (coord1D z) := by
        refine lintegral_mono_ae (hdom_pi.mono fun z hz ↦ ?_)
        calc ‖T_pi f_pi z‖ₑ * u (coord1D z)
            ≤ ((C_pi : ℝ≥0∞) * ∑ ω' : Fin 1 → Fin 3,
                sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f_pi y‖ₑ) z) * u (coord1D z) :=
              mul_le_mul_left hz _
          _ = (C_pi : ℝ≥0∞) * ∑ ω' : Fin 1 → Fin 3,
                sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z * u (coord1D z) := by
              simp_rw [hsparse_congr]
              rw [mul_assoc, Finset.sum_mul]
    _ ≤ ∫⁻ z, (C_pi : ℝ≥0∞) *
          ∑ ω' : Fin 1 → Fin 3, sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z *
            u (coord1D z) := setLIntegral_le_lintegral Q₀ _
    _ = (C_pi : ℝ≥0∞) * ∑ ω' : Fin 1 → Fin 3,
          ∫⁻ z, sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z * u (coord1D z) := by
        rw [lintegral_const_mul'' _ hmeas_sum,
          lintegral_finsetSum' (f := fun ω' z ↦
            sparseOp ω' (𝒮_pi ω') (fun y ↦ ‖f (coord1D y)‖ₑ) z * u (coord1D z))
            Finset.univ fun ω' _ ↦
              (measurable_sparseOp ω' (𝒮_pi ω') _).aemeasurable.mul
                (hu_meas.comp_quasiMeasurePreserving
                  measurePreserving_coord1D.quasiMeasurePreserving)]
    _ ≤ (C_pi : ℝ≥0∞) * (3 * ∑' I : 𝒮_tot,
          (⨍⁻ y in I.1, ‖f y‖ₑ ∂volume) * (⨍⁻ y in I.1, u y ∂volume) * volume I.1) :=
        mul_le_mul_right hsum_bd _
    _ = ((3 * C_pi : ℝ≥0) : ℝ≥0∞) * ∑' I : 𝒮_tot,
          (⨍⁻ y in I.1, ‖f y‖ₑ ∂volume) * (⨍⁻ y in I.1, u y ∂volume) * volume I.1 := by
        push_cast; ring

end BilinearReal

end MeasureTheory
