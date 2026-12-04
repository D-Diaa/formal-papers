module

public import PaperLib.Dynamics.NilfactorGowers.FurstenbergMixing
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Probability.Ergodic.ErgodicDecomposition
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Zorn

/-!
# Furstenberg Structure Theorem, Natural Extension, and Multiple Recurrence

This module completes Steps 5 and 6 of the Furstenberg–Katznelson–Ornstein proof of
Furstenberg's multiple recurrence theorem:
1. Closure of `IsInvSubSigma` and `IsSZFactor` under directed chains (`isInvSubSigma_sSup`,
   `isSZFactor_sSup_of_chain`), and Zorn's lemma assembly
   (`furstenberg_multiple_recurrence_ergodic`) for ergodic invertible probability-preserving
   systems on standard Borel spaces.
2. Passage from an arbitrary (possibly non-invertible, non-ergodic, non-standard-Borel)
   probability-preserving system `(X, μ, T)` to an invertible bilateral shift on `ℤ → Bool` via
   Prokhorov compactness, followed by ergodic decomposition (`ergodicComponentKernel`) and Fatou's
   lemma (`lintegral_liminf_le`) to establish `furstenberg_multiple_recurrence_proof`.

## Main declarations
- `MeasureTheory.isInvSubSigma_sSup`: closure of `IsInvSubSigma` under arbitrary suprema.
- `MeasureTheory.isSZFactor_sSup_of_chain`: closure of `IsSZFactor` under nonempty chains.
- `MeasureTheory.furstenberg_multiple_recurrence_ergodic`: `IsSZFactor m₀ μ T` for ergodic
  invertible probability-preserving systems on standard Borel spaces.
- `MeasureTheory.furstenberg_multiple_recurrence_proof`: full Furstenberg multiple recurrence
  theorem for arbitrary probability-preserving systems.
-/

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

/-! ### 1. Directed-Chain Closure and Zorn Assembly -/

section DirectedUnionAndZorn

private lemma pos_liminf_of_approx_szFactor
    {Ω : Type*} {m' : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω ≃ᵐ Ω}
    (hT : MeasurePreserving T μ μ) (hm' : IsInvSubSigma m' T) (hm'_sz : IsSZFactor m' μ T)
    {A B : Set Ω} (hA : MeasurableSet A) (hA_pos : 0 < μ A)
    (hB_m' : MeasurableSet[m'] B) {d : ℕ}
    (hBA : μ.real (symmDiff B A) ≤ μ.real A / (8 * ((d + 2 : ℕ) : ℝ))) :
    0 < Filter.liminf (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin (d + 2), T^[i.1 * n] ⁻¹' A)) / (N : ℝ))
      atTop := by
  let k' : ℕ := d + 2
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by positivity
  have hB_m₀ : MeasurableSet B := hm'.le B hB_m'
  let a : ℝ := μ.real A
  have ha_pos : 0 < a := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
  let δ : ℝ := a / (8 * (k' : ℝ))
  have hδ_pos : 0 < δ := div_pos ha_pos (by positivity)
  have hBA_le : μ.real (symmDiff B A) ≤ δ := hBA
  let fA : Ω → ℝ := A.indicator (1 : Ω → ℝ)
  have hfA_int : Integrable fA μ := (integrable_const (1 : ℝ)).indicator hA
  let g : Ω → ℝ := fun x ↦ max 0 (min 1 (μ[fA | m'] x))
  have hg_m' : Measurable[m'] g :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hg_ae : g =ᵐ[μ] μ[fA | m'] := by
    have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fA | m'] :=
      condExp_nonneg
        (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have h1 : μ[fA | m'] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      have hle := condExp_mono (m := m') hfA_int (integrable_const (1 : ℝ))
        (Eventually.of_forall fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
      rwa [condExp_const hm'.le (1 : ℝ)] at hle
    filter_upwards [h0, h1] with x hx0 hx1
    change (0 : ℝ) ≤ μ[fA | m'] x at hx0
    change max 0 (min 1 (μ[fA | m'] x)) = μ[fA | m'] x
    rw [min_eq_right hx1, max_eq_right hx0]
  have hg_01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_int : Integrable g μ :=
    Integrable.of_bound (hg_m'.mono hm'.le le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_01 x).1]; exact (hg_01 x).2)
  let ε : ℝ := 1 / (2 * (k' : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp only [ε]
    have hk2 : (2 : ℝ) ≤ (k' : ℝ) := by
      have : 2 ≤ k' := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let E : Set Ω := {x | 1 - ε ≤ g x}
  have hE_m' : MeasurableSet[m'] E := measurableSet_le measurable_const hg_m'
  have hE_pos : 0 < μ E := by
    by_contra hnot
    have hE_zero : μ E = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hAB_eq : μ.real (A ∩ B) = ∫ x in B, g x ∂μ := by
      calc μ.real (A ∩ B)
          = ∫ x in B, fA x ∂μ := by
              rw [setIntegral_indicator hA]
              simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
        _ = ∫ x in B, μ[fA | m'] x ∂μ := (setIntegral_condExp hm'.le hfA_int hB_m').symm
        _ = ∫ x in B, g x ∂μ :=
            setIntegral_congr_ae hB_m₀ (hg_ae.symm.mono fun _ hx _ ↦ hx)
    have hA_split : a = μ.real (A \ B) + μ.real (A ∩ B) := by
      have hunion : (A \ B) ∪ (A ∩ B) = A := Set.sdiff_union_inter A B
      calc a = μ.real ((A \ B) ∪ (A ∩ B)) := by rw [hunion]
        _ = μ.real (A \ B) + μ.real (A ∩ B) :=
            measureReal_union Set.disjoint_sdiff_inter (hA.inter hB_m₀)
    have hAdiffB : μ.real (A \ B) ≤ δ :=
      (measureReal_mono fun x hx ↦ Or.inr hx).trans hBA_le
    have hB_split : μ.real B = μ.real (B \ A) + μ.real (B ∩ A) := by
      have hunion : (B \ A) ∪ (B ∩ A) = B := Set.sdiff_union_inter B A
      calc μ.real B = μ.real ((B \ A) ∪ (B ∩ A)) := by rw [hunion]
        _ = μ.real (B \ A) + μ.real (B ∩ A) :=
            measureReal_union Set.disjoint_sdiff_inter (hB_m₀.inter hA)
    have hBdiffA : μ.real (B \ A) ≤ δ :=
      (measureReal_mono fun x hx ↦ Or.inl hx).trans hBA_le
    have hBle : μ.real B ≤ a + δ := by
      have hinter : μ.real (B ∩ A) ≤ a := measureReal_mono Set.inter_subset_right
      linarith
    have hgle : ∀ᵐ x ∂μ, g x ≤ 1 - ε := by
      have hne : ∀ᵐ x ∂μ, x ∉ E := ae_iff.mpr (by simpa using hE_zero)
      exact hne.mono fun x hx ↦ le_of_not_ge hx
    have hint_le : ∫ x in B, g x ∂μ ≤ (1 - ε) * μ.real B := by
      calc ∫ x in B, g x ∂μ
          ≤ ∫ _x in B, (1 - ε : ℝ) ∂μ :=
            setIntegral_mono_ae_restrict hg_int.integrableOn integrableOn_const
              (ae_restrict_of_ae hgle)
        _ = (1 - ε) * μ.real B := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hcomb : a - δ ≤ (1 - ε) * (a + δ) := by
      have h1 : (1 - ε) * μ.real B ≤ (1 - ε) * (a + δ) :=
        mul_le_mul_of_nonneg_left hBle (by linarith)
      linarith
    have hεa : ε * a ≤ 2 * δ := by nlinarith
    have h4a : 4 * a ≤ 2 * a := by
      have hmul := mul_le_mul_of_nonneg_left hεa (show (0 : ℝ) ≤ 8 * (k' : ℝ) by positivity)
      have hlhs : 8 * (k' : ℝ) * (ε * a) = 4 * a := by
        dsimp only [ε]; field_simp [hk'_pos.ne']; ring
      have hrhs : 8 * (k' : ℝ) * (2 * δ) = 2 * a := by
        dsimp only [δ]; field_simp [hk'_pos.ne']
      linarith
    linarith
  have hret_le : ∀ n : ℕ,
      (1 / 2 : ℝ) * μ.real (⋂ i : Fin k', T^[i.1 * n] ⁻¹' E) ≤
        μ.real (⋂ i : Fin k', T^[i.1 * n] ⁻¹' A) := by
    intro n
    let Sn : Set Ω := ⋂ i : Fin k', T^[i.1 * n] ⁻¹' E
    have hSn_m' : MeasurableSet[m'] Sn :=
      MeasurableSet.iInter fun i ↦ hm'.measurable_iterate (i.1 * n) hE_m'
    have hSn_m₀ : MeasurableSet Sn := hm'.le Sn hSn_m'
    have hdiff_i : ∀ i : Fin k', μ.real (Sn \ T^[i.1 * n] ⁻¹' A) ≤ ε * μ.real Sn := by
      intro i
      let Ai : Set Ω := T^[i.1 * n] ⁻¹' A
      have hAi : MeasurableSet Ai := (hT.measurable.iterate (i.1 * n)) hA
      have hfAi_eq : (fun x ↦ fA (T^[i.1 * n] x)) = Ai.indicator (1 : Ω → ℝ) := by
        ext x; by_cases hx : T^[i.1 * n] x ∈ A <;> simp [fA, Ai, Set.indicator, hx]
      have hfAi_int : Integrable (fun x ↦ fA (T^[i.1 * n] x)) μ :=
        (hT.iterate (i.1 * n)).integrable_comp_of_integrable hfA_int
      have hce_ae :
          μ[fun x ↦ fA (T^[i.1 * n] x) | m'] =ᵐ[μ] fun x ↦ g (T^[i.1 * n] x) := by
        have h1 := (condExp_comp_iterate_real_ae_eq hT hm' hfA_int (i.1 * n)).symm
        have h2 := (hT.iterate (i.1 * n)).quasiMeasurePreserving.ae_eq_comp hg_ae.symm
        exact h1.trans h2
      have hg_iter_int : Integrable (fun x ↦ g (T^[i.1 * n] x)) μ :=
        (hT.iterate (i.1 * n)).integrable_comp_of_integrable hg_int
      have hSnAi : μ.real (Sn ∩ Ai) = ∫ x in Sn, g (T^[i.1 * n] x) ∂μ := by
        calc μ.real (Sn ∩ Ai)
            = ∫ x in Sn, Ai.indicator (1 : Ω → ℝ) x ∂μ := by
                rw [setIntegral_indicator hAi]
                simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
          _ = ∫ x in Sn, fA (T^[i.1 * n] x) ∂μ := by rw [← hfAi_eq]
          _ = ∫ x in Sn, μ[fun y ↦ fA (T^[i.1 * n] y) | m'] x ∂μ :=
                (setIntegral_condExp hm'.le hfAi_int hSn_m').symm
          _ = ∫ x in Sn, g (T^[i.1 * n] x) ∂μ :=
                setIntegral_congr_ae hSn_m₀ (hce_ae.mono fun _ hx _ ↦ hx)
      have hlow : (1 - ε) * μ.real Sn ≤ μ.real (Sn ∩ Ai) := by
        rw [hSnAi]
        calc (1 - ε) * μ.real Sn
            = ∫ _x in Sn, (1 - ε : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in Sn, g (T^[i.1 * n] x) ∂μ := by
              refine setIntegral_mono_on integrableOn_const hg_iter_int.integrableOn hSn_m₀
                fun x hx ↦ ?_
              exact Set.mem_iInter.mp hx i
      have hSn_split : μ.real Sn = μ.real (Sn \ Ai) + μ.real (Sn ∩ Ai) := by
        have hunion : (Sn \ Ai) ∪ (Sn ∩ Ai) = Sn := Set.sdiff_union_inter Sn Ai
        calc μ.real Sn = μ.real ((Sn \ Ai) ∪ (Sn ∩ Ai)) := by rw [hunion]
          _ = μ.real (Sn \ Ai) + μ.real (Sn ∩ Ai) :=
              measureReal_union Set.disjoint_sdiff_inter (hSn_m₀.inter hAi)
      linarith
    let An : Set Ω := ⋂ i : Fin k', T^[i.1 * n] ⁻¹' A
    have hAn_m₀ : MeasurableSet An :=
      MeasurableSet.iInter fun i ↦ (hT.measurable.iterate (i.1 * n)) hA
    have hsub : Sn \ An ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin k')), (Sn \ T^[i.1 * n] ⁻¹' A) := by
      intro x ⟨hxSn, hxNot⟩
      have hex : ∃ i : Fin k', x ∉ T^[i.1 * n] ⁻¹' A := by
        by_contra hnot; push Not at hnot; exact hxNot (Set.mem_iInter.mpr hnot)
      obtain ⟨i, hi⟩ := hex
      exact Set.mem_biUnion (Finset.mem_univ i) ⟨hxSn, hi⟩
    have hdiff_all : μ.real (Sn \ An) ≤ (1 / 2 : ℝ) * μ.real Sn := by
      calc μ.real (Sn \ An)
          ≤ μ.real (⋃ i ∈ (Finset.univ : Finset (Fin k')), (Sn \ T^[i.1 * n] ⁻¹' A)) :=
            measureReal_mono hsub (measure_ne_top μ _)
        _ ≤ ∑ i : Fin k', μ.real (Sn \ T^[i.1 * n] ⁻¹' A) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _i : Fin k', (ε * μ.real Sn) := Finset.sum_le_sum fun i _ ↦ hdiff_i i
        _ = (k' : ℝ) * ε * μ.real Sn := by simp [mul_assoc]
        _ = (1 / 2 : ℝ) * μ.real Sn := by
            congr 1; dsimp only [ε]; field_simp [hk'_pos.ne']
    have hSn_split : μ.real Sn = μ.real (Sn \ An) + μ.real (Sn ∩ An) := by
      have hunion : (Sn \ An) ∪ (Sn ∩ An) = Sn := Set.sdiff_union_inter Sn An
      calc μ.real Sn = μ.real ((Sn \ An) ∪ (Sn ∩ An)) := by rw [hunion]
        _ = μ.real (Sn \ An) + μ.real (Sn ∩ An) :=
            measureReal_union Set.disjoint_sdiff_inter (hSn_m₀.inter hAn_m₀)
    have hinter_le : μ.real (Sn ∩ An) ≤ μ.real An := measureReal_mono Set.inter_subset_right
    linarith
  have hE_lim := (isSZFactor_iff m' μ T).mp hm'_sz E hE_m' hE_pos k'
  let avgE : ℕ → ℝ := fun N ↦
    (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k', T^[i.1 * n] ⁻¹' E)) / (N : ℝ)
  let avgA : ℕ → ℝ := fun N ↦
    (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k', T^[i.1 * n] ⁻¹' A)) / (N : ℝ)
  have havg_le : ∀ N : ℕ, (1 / 2 : ℝ) * avgE N ≤ avgA N := fun N ↦ by
    dsimp only [avgE, avgA]
    rw [mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ hret_le n) (Nat.cast_nonneg N)
  have hcE_pos : 0 < Filter.liminf avgE atTop := hE_lim
  have hevE : ∀ᶠ N : ℕ in atTop, Filter.liminf avgE atTop / 2 < avgE N :=
    Filter.eventually_lt_of_lt_liminf (half_lt_self hcE_pos)
      (Filter.isBoundedUnder_of ⟨0, fun N ↦
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg N)⟩)
  have hevA : ∀ᶠ N : ℕ in atTop, Filter.liminf avgE atTop / 4 ≤ avgA N :=
    hevE.mono fun N hN ↦ by linarith [havg_le N]
  have hcobA : Filter.IsCoboundedUnder (· ≥ ·) atTop avgA :=
    Filter.isCoboundedUnder_ge_of_le (x := 1) atTop fun N ↦ by
      dsimp only [avgA]
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        calc ∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k', T^[i.1 * n] ⁻¹' A)
            ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
          _ = (N : ℝ) := by simp [Nat.card_Icc]
  exact lt_of_lt_of_le (by positivity) (Filter.le_liminf_of_le hcobA hevA)

private lemma isSZFactor_top_of_maximal_sz
    {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω ≃ᵐ Ω} (herg : Ergodic T μ)
    (hm_max : Maximal
      (fun m' : MeasurableSpace Ω ↦
        @IsInvSubSigma Ω m' m₀ T ∧ @IsSZFactor Ω m' m₀ μ T) m) :
    IsSZFactor m₀ μ T := by
  have hm_inv : IsInvSubSigma m T := hm_max.prop.1
  have hm_sz : IsSZFactor m μ T := hm_max.prop.2
  by_cases hrel : Ergodic (Prod.map T T) (relProdMeasure μ hm_inv.le)
  · exact isSZFactor_top_of_ergodic_relProdMeasure herg.toMeasurePreserving hm_inv hm_sz hrel
  · obtain ⟨B⟩ := exists_compactModuleBasis_of_not_ergodic_relProdMeasure herg hm_inv hrel
    have hmem :
        @IsInvSubSigma Ω (compactExtSigma m B) m₀ T ∧
          @IsSZFactor Ω (compactExtSigma m B) m₀ μ T :=
      ⟨isInvSubSigma_compactExtSigma hm_inv B,
        isSZFactor_compactExtSigma herg.toMeasurePreserving hm_inv hm_sz B⟩
    have hle : compactExtSigma m B ≤ m := hm_max.le_of_ge hmem (le_compactExtSigma B)
    exact absurd (lt_compactExtSigma hm_inv B) (not_lt_of_ge hle)

public section

/-- An arbitrary supremum of $T$-invariant sub-$\sigma$-algebras is $T$-invariant. -/
theorem isInvSubSigma_sSup {Ω : Type*} [m₀ : MeasurableSpace Ω] {T : Ω ≃ᵐ Ω}
    {c : Set (MeasurableSpace Ω)} (hc : ∀ m ∈ c, @IsInvSubSigma Ω m m₀ T) :
    IsInvSubSigma (sSup c) T := by
  rw [isInvSubSigma_iff]
  refine ⟨sSup_le fun m hm ↦ @IsInvSubSigma.le Ω m m₀ T (hc m hm), ?_⟩
  have h1 : (sSup c).comap T ≤ sSup c := by
    rw [MeasurableSpace.comap_le_iff_le_map]
    refine sSup_le fun m hm ↦ ?_
    rw [← MeasurableSpace.comap_le_iff_le_map, @IsInvSubSigma.comap_eq Ω m m₀ T (hc m hm)]
    exact le_sSup hm
  have h2 : sSup c ≤ (sSup c).comap T := by
    refine sSup_le fun m hm ↦ ?_
    rw [← @IsInvSubSigma.comap_eq Ω m m₀ T (hc m hm)]
    exact MeasurableSpace.comap_mono (le_sSup hm)
  exact le_antisymm h1 h2

/-- **Directed-union closure of Szemerédi factors**: the supremum of any nonempty chain of
$T$-invariant `IsSZFactor` sub-$\sigma$-algebras satisfies `IsSZFactor`. -/
theorem isSZFactor_sSup_of_chain
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ)
    {c : Set (MeasurableSpace Ω)} (hc_ne : c.Nonempty) (hchain : IsChain (· ≤ ·) c)
    (hc_inv : ∀ m ∈ c, @IsInvSubSigma Ω m m₀ T)
    (hc_sz : ∀ m ∈ c, @IsSZFactor Ω m m₀ μ T) :
    IsSZFactor (sSup c) μ T := by
  have hsSup_inv : IsInvSubSigma (sSup c) T := isInvSubSigma_sSup hc_inv
  rw [isSZFactor_iff]
  intro A hA hA_pos k
  rcases k with _ | _ | d
  · have hconst : ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin 0, T^[i.1 * n] ⁻¹' A)) / (N : ℝ) =
          1 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp only [Set.iInter_of_empty, probReal_univ, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      exact div_self (Nat.cast_pos (α := ℝ).mpr hN).ne'
    rw [Filter.liminf_congr hconst, liminf_const]; exact zero_lt_one
  · have hA_real : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
    have hconst : ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin 1, T^[i.1 * n] ⁻¹' A)) / (N : ℝ) =
          μ.real A := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hterm : ∀ n : ℕ, (⋂ i : Fin 1, T^[i.1 * n] ⁻¹' A) = A := fun n ↦ by
        ext x; simp
      simp only [hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_div_cancel_left₀ (μ.real A) (Nat.cast_pos (α := ℝ).mpr hN).ne'
    rw [Filter.liminf_congr hconst, liminf_const]; exact hA_real
  · have hA_m₀ : MeasurableSet A := hsSup_inv.le A hA
    have ha_pos : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
    let 𝒜 : Set (Set Ω) := ⋃ m ∈ c, {S : Set Ω | MeasurableSet[m] S}
    have h𝒜_ring : IsSetRing 𝒜 := by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hc_ne
        exact Set.mem_biUnion hm (@MeasurableSet.empty Ω m)
      · intro s t hs ht
        obtain ⟨m₁, hm₁, hsm₁⟩ := Set.mem_iUnion₂.mp hs
        obtain ⟨m₂, hm₂, htm₂⟩ := Set.mem_iUnion₂.mp ht
        rcases hchain.total hm₁ hm₂ with h12 | h21
        · exact Set.mem_biUnion hm₂ ((h12 s hsm₁).union htm₂)
        · exact Set.mem_biUnion hm₁ (hsm₁.union (h21 t htm₂))
      · intro s t hs ht
        obtain ⟨m₁, hm₁, hsm₁⟩ := Set.mem_iUnion₂.mp hs
        obtain ⟨m₂, hm₂, htm₂⟩ := Set.mem_iUnion₂.mp ht
        rcases hchain.total hm₁ hm₂ with h12 | h21
        · exact Set.mem_biUnion hm₂ ((h12 s hsm₁).diff htm₂)
        · exact Set.mem_biUnion hm₁ (hsm₁.diff (h21 t htm₂))
    have h𝒜_gen : sSup c = MeasurableSpace.generateFrom 𝒜 := by
      refine le_antisymm ?_ ?_
      · refine sSup_le fun m hm s hs ↦ ?_
        exact MeasurableSpace.measurableSet_generateFrom (Set.mem_biUnion hm hs)
      · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
        obtain ⟨m, hm, hsm⟩ := Set.mem_iUnion₂.mp hs
        exact le_sSup hm s hsm
    have h𝒜_univ : Set.univ ∈ 𝒜 := by
      obtain ⟨m, hm⟩ := hc_ne
      exact Set.mem_biUnion hm (@MeasurableSet.univ Ω m)
    have h𝒜_cov :
        ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧
          (μ.trim hsSup_inv.le) (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr h𝒜_univ, by simp⟩
    let δ : ℝ := μ.real A / (8 * ((d + 2 : ℕ) : ℝ))
    have hδ_pos : 0 < δ := div_pos ha_pos (by positivity)
    obtain ⟨B, hB_mem, hB_lt⟩ :=
      @exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω (sSup c) (μ.trim hsSup_inv.le)
        (isFiniteMeasure_trim hsSup_inv.le) 𝒜 h𝒜_ring h𝒜_cov h𝒜_gen A hA
        (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
    have hB_sSup : MeasurableSet[sSup c] B := by
      rw [h𝒜_gen]; exact MeasurableSpace.measurableSet_generateFrom hB_mem
    have hBA_sSup : MeasurableSet[sSup c] (symmDiff B A) := by
      rw [symmDiff_def]; exact (hB_sSup.diff hA).union (hA.diff hB_sSup)
    have hBA_lt : μ (symmDiff B A) < ENNReal.ofReal δ := by
      rwa [trim_measurableSet_eq hsSup_inv.le hBA_sSup] at hB_lt
    have hBA_real : μ.real (symmDiff B A) ≤ δ := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBA_lt.le).trans_eq
        (ENNReal.toReal_ofReal hδ_pos.le)
    obtain ⟨m', hm'_c, hB_m'⟩ := Set.mem_iUnion₂.mp hB_mem
    exact pos_liminf_of_approx_szFactor (m' := m') (m₀ := m₀) hT
      (hc_inv m' hm'_c) (hc_sz m' hm'_c) hA_m₀ hA_pos hB_m' hBA_real

/-- **Furstenberg multiple recurrence for ergodic invertible standard Borel systems** (Zorn's
lemma assembly of compact extensions, relative weak mixing, and directed unions). -/
theorem furstenberg_multiple_recurrence_ergodic
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} (herg : Ergodic T μ) :
    IsSZFactor m₀ μ T := by
  let 𝒮 : Set (MeasurableSpace Ω) :=
    {m | @IsInvSubSigma Ω m m₀ T ∧ @IsSZFactor Ω m m₀ μ T}
  have hbot : (⊥ : MeasurableSpace Ω) ∈ 𝒮 :=
    ⟨isInvSubSigma_bot T, isSZFactor_bot μ T⟩
  have hchain :
      ∀ c ⊆ 𝒮, IsChain (· ≤ ·) c →
        ∀ y ∈ c, ∃ ub ∈ 𝒮, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    refine ⟨sSup c, ⟨isInvSubSigma_sSup (m₀ := m₀) fun m hm ↦ (hcs hm).1,
      @isSZFactor_sSup_of_chain Ω m₀ μ _ T herg.toMeasurePreserving c ⟨y, hy⟩ hc
        (fun m hm ↦ (hcs hm).1) (fun m hm ↦ (hcs hm).2)⟩, fun z hz ↦ le_sSup hz⟩
  obtain ⟨m, _, hm_max⟩ := zorn_le_nonempty₀ 𝒮 hchain ⊥ hbot
  exact isSZFactor_top_of_maximal_sz (m := m) (m₀ := m₀) herg hm_max

end

end DirectedUnionAndZorn

/-! ### 2. Bilateral Shift Natural Extension and Ergodic Decomposition -/

section NaturalExtensionAndDecomposition

private lemma continuous_bilatShiftFun :
    Continuous (fun (ω : ℤ → Bool) (z : ℤ) ↦ ω (z + 1)) :=
  continuous_pi fun z ↦ continuous_apply (z + 1)

private def bilatShift : (ℤ → Bool) ≃ᵐ (ℤ → Bool) where
  toFun ω z := ω (z + 1)
  invFun ω z := ω (z - 1)
  left_inv ω := by ext z; simp
  right_inv ω := by ext z; simp
  measurable_toFun := continuous_bilatShiftFun.measurable
  measurable_invFun := (continuous_pi fun z ↦ continuous_apply (z - 1)).measurable

private lemma continuous_bilatShift : Continuous (bilatShift : (ℤ → Bool) → (ℤ → Bool)) :=
  continuous_bilatShiftFun

private lemma iterate_bilatShift (n : ℕ) (ω : ℤ → Bool) (z : ℤ) :
    bilatShift^[n] ω z = ω (z + n) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih]
      change ω (z + (n : ℤ) + 1) = ω (z + ((n + 1 : ℕ) : ℤ))
      congr 1; push_cast; ring

private noncomputable def clopenIndBCF {C : Set (ℤ → Bool)} (hC : IsClopen C) :
    BoundedContinuousFunction (ℤ → Bool) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨C.indicator (1 : (ℤ → Bool) → ℝ),
      continuous_indicator (by rw [hC.frontier_eq]; simp) continuous_const.continuousOn⟩
    1 fun x y ↦ by
      rw [Real.dist_eq]; by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy]

private lemma integral_clopenIndBCF {C : Set (ℤ → Bool)} (hC : IsClopen C)
    (ν : Measure (ℤ → Bool)) :
    ∫ ω, clopenIndBCF hC ω ∂ν = ν.real C :=
  integral_indicator_one hC.isOpen.measurableSet

private def cylSet (F : Finset ℤ) (g : ℤ → Bool) : Set (ℤ → Bool) :=
  {ω | ∀ z ∈ F, ω z = g z}

private lemma isClopen_cylSet (F : Finset ℤ) (g : ℤ → Bool) : IsClopen (cylSet F g) := by
  have heq : cylSet F g = ⋂ z ∈ F, (fun ω : ℤ → Bool ↦ ω z) ⁻¹' {g z} := by
    ext ω; simp [cylSet]
  rw [heq]
  exact isClopen_biInter_finset fun z _ ↦ (isClopen_discrete {g z}).preimage (continuous_apply z)

private def cylPiSystem : Set (Set (ℤ → Bool)) :=
  {∅} ∪ {S | ∃ F : Finset ℤ, ∃ g : ℤ → Bool, S = cylSet F g}

private lemma isPiSystem_cylPiSystem : IsPiSystem cylPiSystem := by
  classical
  rintro S₁ (rfl | ⟨F₁, g₁, rfl⟩) S₂ (rfl | ⟨F₂, g₂, rfl⟩) hne
  · simp at hne
  · simp at hne
  · simp at hne
  · right
    refine ⟨F₁ ∪ F₂, fun z ↦ if z ∈ F₁ then g₁ z else g₂ z, ?_⟩
    obtain ⟨ω₀, hω₁, hω₂⟩ := hne
    ext ω
    simp only [Set.mem_inter_iff, cylSet, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ z (hz1 | hz2)
      · simp [hz1, h1 z hz1]
      · by_cases h : z ∈ F₁
        · simp [h, h1 z h]
        · simp [h, h2 z hz2]
    · intro hall
      refine ⟨fun z hz1 ↦ ?_, fun z hz2 ↦ ?_⟩
      · simpa [hz1] using hall z (Or.inl hz1)
      · have h := hall z (Or.inr hz2)
        by_cases hz1 : z ∈ F₁
        · simp only [hz1, ↓reduceIte] at h
          have hag : g₁ z = g₂ z := (hω₁ z hz1).symm.trans (hω₂ z hz2)
          exact h.trans hag
        · simpa [hz1] using h

private lemma measurableSpace_pi_eq_generateFrom_cylPiSystem :
    (inferInstance : MeasurableSpace (ℤ → Bool)) =
      MeasurableSpace.generateFrom cylPiSystem := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun z ↦ ?_
    rintro _ ⟨s, -, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · right
      refine ⟨∅, fun _ ↦ true, ?_⟩
      ext ω
      simp only [Set.mem_preimage, cylSet, Set.mem_ofPred_eq, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, iff_true]
      rcases Bool.eq_false_or_eq_true (ω z) with h | h <;> rw [h]
      · exact ht
      · exact hf
    · right
      refine ⟨{z}, fun _ ↦ true, ?_⟩
      ext ω
      simp only [Set.mem_preimage, cylSet, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
      rcases Bool.eq_false_or_eq_true (ω z) with h | h <;> rw [h]
      · simpa using ht
      · simpa using hf
    · right
      refine ⟨{z}, fun _ ↦ false, ?_⟩
      ext ω
      simp only [Set.mem_preimage, cylSet, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
      rcases Bool.eq_false_or_eq_true (ω z) with h | h <;> rw [h]
      · simpa using ht
      · simpa using hf
    · left
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rcases Bool.eq_false_or_eq_true (ω z) with h | h <;> rw [h]
      · exact ht
      · exact hf
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S (rfl | ⟨F, g, rfl⟩)
    · exact MeasurableSet.empty
    · exact (isClopen_cylSet F g).isOpen.measurableSet

private lemma eq_of_mapClusterPt_of_tendsto {α : Type*} {F : Filter α} {u : α → ℝ}
    {x y : ℝ} (hcl : MapClusterPt x F u) (ht : Filter.Tendsto u F (𝓝 y)) : x = y :=
  eq_of_nhds_neBot (ClusterPt.mono hcl ht)

private lemma ofReal_div_nat_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    (hf : ∀ i ∈ s, f i ≠ ∞) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ≥0∞)⁻¹ * ∑ i ∈ s, f i =
      ENNReal.ofReal ((∑ i ∈ s, (f i).toReal) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le),
    ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (ENNReal.ofReal_toReal (hf i hi)).symm

public section

/-- **Furstenberg Multiple Recurrence Theorem** (pure-proof under standard Lean axioms via the
Furstenberg–Katznelson–Ornstein structure theorem, bilateral shift natural extension, and
ergodic decomposition). -/
theorem furstenberg_multiple_recurrence_proof
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) (k : ℕ) :
    0 < Filter.liminf (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A)) / (N : ℝ))
      atTop := by
  classical
  -- Step 1: Construct a bilateral-shift-invariant Borel probability measure `ν` on `ℤ → Bool`
  -- with the exact same `k`-fold return measures as `(X, μ, T, A)`.
  let Φ : ℕ → X → (ℤ → Bool) := fun M x z ↦
    if 0 ≤ z + (M : ℤ) ∧ T^[(z + (M : ℤ)).toNat] x ∈ A then true else false
  have hΦ_meas : ∀ M : ℕ, Measurable (Φ M) := fun M ↦ by
    rw [measurable_pi_iff]
    intro z
    by_cases hz : 0 ≤ z + (M : ℤ)
    · have hfn : (fun x ↦ Φ M x z) =
          fun x ↦ if T^[(z + (M : ℤ)).toNat] x ∈ A then true else false := by
        ext x; simp [Φ, hz]
      rw [hfn]
      exact Measurable.ite ((hT.measurable.iterate _) hA) measurable_const measurable_const
    · have hfn : (fun x ↦ Φ M x z) = fun _ ↦ false := by ext x; simp [Φ, hz]
      rw [hfn]; exact measurable_const
  let p : ℕ → ProbabilityMeasure (ℤ → Bool) := fun M ↦
    ⟨μ.map (Φ M),
      (Measure.isProbabilityMeasure_map_iff (hΦ_meas M).aemeasurable).mpr inferInstance⟩
  obtain ⟨νP, _, hcl⟩ :=
    isCompact_univ.exists_mapClusterPt (f := atTop) (u := p) (by simp)
  let ν : Measure (ℤ → Bool) := (νP : Measure (ℤ → Bool))
  have hν_prob : IsProbabilityMeasure ν := νP.prop
  have hcl_int (f : BoundedContinuousFunction (ℤ → Bool) ℝ) :
      MapClusterPt (∫ ω, f ω ∂ν) atTop (fun M ↦ ∫ ω, f ω ∂(μ.map (Φ M))) :=
    hcl.continuousAt_comp
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt
  have hν_mp : MeasurePreserving bilatShift ν ν := by
    refine ⟨bilatShift.measurable, ?_⟩
    have hmap_fin : IsFiniteMeasure (ν.map bilatShift) := Measure.isFiniteMeasure_map ν bilatShift
    refine MeasureTheory.ext_of_generate_finite cylPiSystem
      measurableSpace_pi_eq_generateFrom_cylPiSystem isPiSystem_cylPiSystem ?_ ?_
    · rintro S (rfl | ⟨F, g, rfl⟩)
      · simp
      · have hC : IsClopen (cylSet F g) := isClopen_cylSet F g
        have hCs : IsClopen (bilatShift ⁻¹' cylSet F g) := hC.preimage continuous_bilatShift
        let f : BoundedContinuousFunction (ℤ → Bool) ℝ := clopenIndBCF hCs - clopenIndBCF hC
        have hf_int : ∀ ρ : Measure (ℤ → Bool), [IsProbabilityMeasure ρ] →
            ∫ ω, f ω ∂ρ = ρ.real (bilatShift ⁻¹' cylSet F g) - ρ.real (cylSet F g) := by
          intro ρ _
          have hsub : ∫ ω, f ω ∂ρ =
              (∫ ω, clopenIndBCF hCs ω ∂ρ) - ∫ ω, clopenIndBCF hC ω ∂ρ :=
            integral_sub ((clopenIndBCF hCs).integrable ρ) ((clopenIndBCF hC).integrable ρ)
          rw [hsub, integral_clopenIndBCF hCs ρ, integral_clopenIndBCF hC ρ]
        have hev0 : ∀ᶠ M : ℕ in atTop, ∫ ω, f ω ∂(μ.map (Φ M)) = 0 := by
          filter_upwards [eventually_ge_atTop (F.sup fun z ↦ z.natAbs)] with M hM
          have hprobM : IsProbabilityMeasure (μ.map (Φ M)) :=
            (Measure.isProbabilityMeasure_map_iff (hΦ_meas M).aemeasurable).mpr inferInstance
          rw [hf_int (μ.map (Φ M)), measureReal_def, measureReal_def,
            Measure.map_apply (hΦ_meas M) hCs.isOpen.measurableSet,
            Measure.map_apply (hΦ_meas M) hC.isOpen.measurableSet,
            ← measureReal_def, ← measureReal_def]
          have hpre_eq :
              Φ M ⁻¹' (bilatShift ⁻¹' cylSet F g) = T ⁻¹' (Φ M ⁻¹' cylSet F g) := by
            ext x
            simp only [Set.mem_preimage, cylSet, Set.mem_ofPred_eq]
            refine forall₂_congr fun z hz ↦ ?_
            have hle : z.natAbs ≤ M := (Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hz).trans hM
            have hnn : 0 ≤ z + (M : ℤ) := by omega
            have hnn1 : 0 ≤ z + 1 + (M : ℤ) := by omega
            have htoNat : (z + 1 + (M : ℤ)).toNat = (z + (M : ℤ)).toNat + 1 := by omega
            have hstep : bilatShift (Φ M x) z = Φ M (T x) z := by
              change Φ M x (z + 1) = Φ M (T x) z
              dsimp only [Φ]
              rw [htoNat, Function.iterate_succ_apply]
              simp [hnn, hnn1]
            rw [hstep]
          rw [hpre_eq,
            hT.measureReal_preimage ((hΦ_meas M) hC.isOpen.measurableSet).nullMeasurableSet,
            sub_self]
        have hf0 : ∫ ω, f ω ∂ν = 0 :=
          eq_of_mapClusterPt_of_tendsto (hcl_int f)
            (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
        rw [hf_int ν] at hf0
        have hreal_eq : ν.real (bilatShift ⁻¹' cylSet F g) = ν.real (cylSet F g) :=
          sub_eq_zero.mp hf0
        rw [Measure.map_apply bilatShift.measurable hC.isOpen.measurableSet,
          ← ofReal_measureReal (measure_ne_top ν _),
          ← ofReal_measureReal (measure_ne_top ν _), hreal_eq]
    · rw [Measure.map_apply bilatShift.measurable MeasurableSet.univ, Set.preimage_univ]
  -- Step 2: Match all `k`-fold return measures of `E` under `ν` with `A` under `μ`.
  let E : Set (ℤ → Bool) := {ω | ω 0 = true}
  have hE_clopen : IsClopen E := (isClopen_discrete {true}).preimage (continuous_apply 0)
  have hE_meas : MeasurableSet E := hE_clopen.isOpen.measurableSet
  have hret_eq : ∀ (m n : ℕ),
      ν.real (⋂ i : Fin m, bilatShift^[i.1 * n] ⁻¹' E) =
        μ.real (⋂ i : Fin m, T^[i.1 * n] ⁻¹' A) := by
    intro m n
    let C : Set (ℤ → Bool) := ⋂ i : Fin m, bilatShift^[i.1 * n] ⁻¹' E
    have hC_clopen : IsClopen C :=
      isClopen_iInter_of_finite fun i ↦ hE_clopen.preimage (continuous_bilatShift.iterate _)
    have hclC := hcl_int (clopenIndBCF hC_clopen)
    rw [integral_clopenIndBCF hC_clopen ν] at hclC
    have hconst : ∀ M : ℕ,
        ∫ ω, clopenIndBCF hC_clopen ω ∂(μ.map (Φ M)) =
          μ.real (⋂ i : Fin m, T^[i.1 * n] ⁻¹' A) := fun M ↦ by
      rw [integral_clopenIndBCF hC_clopen (μ.map (Φ M)), measureReal_def,
        Measure.map_apply (hΦ_meas M) hC_clopen.isOpen.measurableSet, ← measureReal_def]
      have hpre : Φ M ⁻¹' C = T^[M] ⁻¹' (⋂ i : Fin m, T^[i.1 * n] ⁻¹' A) := by
        ext x
        simp only [C, Set.mem_preimage, Set.mem_iInter, E, Set.mem_ofPred_eq, iterate_bilatShift]
        refine forall_congr' fun i ↦ ?_
        have htoNat :
            ((0 : ℤ) + ((i.1 * n : ℕ) : ℤ) + (M : ℤ)).toNat = i.1 * n + M := by omega
        dsimp only [Φ]
        rw [htoNat, Function.iterate_add_apply]
        simp [show (0 : ℤ) ≤ (i.1 : ℤ) * (n : ℤ) + (M : ℤ) by positivity]
      rw [hpre]
      have hAm : MeasurableSet (⋂ i : Fin m, T^[i.1 * n] ⁻¹' A) :=
        MeasurableSet.iInter fun i ↦ (hT.measurable.iterate _) hA
      exact (hT.iterate M).measureReal_preimage hAm.nullMeasurableSet
    exact eq_of_mapClusterPt_of_tendsto hclC (by simp [hconst])
  have hE_pos : 0 < ν E := by
    have h1 := hret_eq 1 0
    have hE1 : (⋂ i : Fin 1, bilatShift^[i.1 * 0] ⁻¹' E) = E := by ext ω; simp
    have hA1 : (⋂ i : Fin 1, T^[i.1 * 0] ⁻¹' A) = A := by ext x; simp
    rw [hE1, hA1] at h1
    have hreal_pos : 0 < ν.real E := h1 ▸ ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hreal_pos)
      (ofReal_measureReal (measure_ne_top ν E)).le
  -- Step 3: Disintegrate `ν` into ergodic components and apply Fatou's lemma.
  let κ : Kernel (ℤ → Bool) (ℤ → Bool) := ergodicComponentKernel ν bilatShift
  have herg_ae : ∀ᵐ ω ∂ν, Ergodic bilatShift (κ ω) :=
    ae_ergodic_ergodicComponentKernel hν_mp
  let Cn : ℕ → Set (ℤ → Bool) := fun n ↦ ⋂ i : Fin k, bilatShift^[i.1 * n] ⁻¹' E
  have hCn_meas : ∀ n, MeasurableSet (Cn n) := fun n ↦
    MeasurableSet.iInter fun i ↦ (bilatShift.measurable.iterate _) hE_meas
  let u : ℕ → (ℤ → Bool) → ℝ≥0∞ := fun N ω ↦
    (N : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.Icc 1 N, κ ω (Cn n)
  have hu_meas : ∀ N, Measurable (u N) := fun N ↦
    measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ κ.measurable_coe (hCn_meas n))
  let avgν : ℕ → ℝ := fun N ↦ (∑ n ∈ Finset.Icc 1 N, ν.real (Cn n)) / (N : ℝ)
  have hint_u : ∀ N : ℕ, 1 ≤ N →
      ∫⁻ ω, u N ω ∂ν = ENNReal.ofReal (avgν N) := fun N hN ↦ by
    dsimp only [u, avgν]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun n _ ↦ κ.measurable_coe (hCn_meas n)),
      lintegral_finsetSum _ fun n _ ↦ κ.measurable_coe (hCn_meas n)]
    have hsum : ∑ n ∈ Finset.Icc 1 N, ∫⁻ ω, κ ω (Cn n) ∂ν =
        ∑ n ∈ Finset.Icc 1 N, ν (Cn n) :=
      Finset.sum_congr rfl fun n _ ↦
        lintegral_ergodicComponentKernel_apply ν bilatShift (hCn_meas n)
    rw [hsum]
    simpa [measureReal_def] using
      ofReal_div_nat_sum (Finset.Icc 1 N) (fun n ↦ ν (Cn n)) (fun n _ ↦ measure_ne_top ν _) hN
  let P : Set (ℤ → Bool) := {ω | 0 < κ ω E}
  have hP_pos : 0 < ν P := by
    by_contra hnot
    have hP0 : ν P = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hκ0 : (fun ω ↦ κ ω E) =ᵐ[ν] fun _ ↦ 0 := by
      have hnotP : ∀ᵐ ω ∂ν, ω ∉ P := ae_iff.mpr (by simpa using hP0)
      exact hnotP.mono fun ω hω ↦ nonpos_iff_eq_zero.mp (not_lt.mp hω)
    have hνE0 : ν E = 0 := by
      rw [← lintegral_ergodicComponentKernel_apply ν bilatShift hE_meas,
        lintegral_congr_ae hκ0, lintegral_zero]
    exact hE_pos.ne' hνE0
  have hlim_pos_ae : ∀ᵐ ω ∂ν, ω ∈ P → 0 < Filter.liminf (fun N ↦ u N ω) atTop := by
    refine herg_ae.mono fun ω hergω hωP ↦ ?_
    have hszω := (isSZFactor_iff _ _ _).mp
      (furstenberg_multiple_recurrence_ergodic hergω) E hE_meas hωP k
    let avgω : ℕ → ℝ := fun N ↦ (∑ n ∈ Finset.Icc 1 N, (κ ω).real (Cn n)) / (N : ℝ)
    have hc_pos : 0 < Filter.liminf avgω atTop := hszω
    have hevω : ∀ᶠ N : ℕ in atTop, Filter.liminf avgω atTop / 2 < avgω N :=
      Filter.eventually_lt_of_lt_liminf (half_lt_self hc_pos)
        (Filter.isBoundedUnder_of ⟨0, fun N ↦
          div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg N)⟩)
    have hev_u : ∀ᶠ N : ℕ in atTop,
        ENNReal.ofReal (Filter.liminf avgω atTop / 2) ≤ u N ω := by
      filter_upwards [hevω, eventually_ge_atTop 1] with N hN hN1
      have hu_eq : u N ω = ENNReal.ofReal (avgω N) := by
        simpa [u, avgω, measureReal_def] using
          ofReal_div_nat_sum (Finset.Icc 1 N) (fun n ↦ κ ω (Cn n))
            (fun n _ ↦ measure_ne_top (κ ω) _) hN1
      rw [hu_eq]
      exact ENNReal.ofReal_le_ofReal hN.le
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (half_pos hc_pos))
      (Filter.le_liminf_of_le (by isBoundedDefault) hev_u)
  have hlint_pos : 0 < ∫⁻ ω, Filter.liminf (fun N ↦ u N ω) atTop ∂ν := by
    by_contra hnot
    have hzero : ∫⁻ ω, Filter.liminf (fun N ↦ u N ω) atTop ∂ν = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hae0 : (fun ω ↦ Filter.liminf (fun N ↦ u N ω) atTop) =ᵐ[ν] 0 :=
      (lintegral_eq_zero_iff (Measurable.liminf hu_meas)).mp hzero
    have hnotP : ∀ᵐ ω ∂ν, ω ∉ P := by
      filter_upwards [hlim_pos_ae, hae0] with ω hpos h0 hmem
      exact (hpos hmem).ne' h0
    have hP0 : ν P = 0 := by
      have : ν {ω | ¬ (ω ∉ P)} = 0 := ae_iff.mp hnotP
      simpa using this
    exact hP_pos.ne' hP0
  have hfatou : 0 < Filter.liminf (fun N ↦ ENNReal.ofReal (avgν N)) atTop := by
    have h1 := lt_of_lt_of_le hlint_pos (MeasureTheory.lintegral_liminf_le hu_meas)
    have hcongr : ∀ᶠ N : ℕ in atTop, ∫⁻ ω, u N ω ∂ν = ENNReal.ofReal (avgν N) := by
      filter_upwards [eventually_ge_atTop 1] with N hN using hint_u N hN
    rwa [Filter.liminf_congr hcongr] at h1
  let L : ℝ≥0∞ := Filter.liminf (fun N ↦ ENNReal.ofReal (avgν N)) atTop
  have hmin_pos : 0 < min L 1 := lt_min hfatou zero_lt_one
  have hmin_ne : min L 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let t : ℝ := (min L 1).toReal / 2
  have ht_pos : 0 < t := half_pos (ENNReal.toReal_pos hmin_pos.ne' hmin_ne)
  have ht_lt : ENNReal.ofReal t < L := by
    calc ENNReal.ofReal t
        < ENNReal.ofReal (min L 1).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hmin_pos.ne' hmin_ne)).mpr
            (half_lt_self (ENNReal.toReal_pos hmin_pos.ne' hmin_ne))
      _ = min L 1 := ENNReal.ofReal_toReal hmin_ne
      _ ≤ L := min_le_left _ _
  have hev_t : ∀ᶠ N : ℕ in atTop, t ≤ avgν N := by
    have hev := Filter.eventually_lt_of_lt_liminf ht_lt (by isBoundedDefault)
    refine hev.mono fun N hN ↦ ?_
    by_contra hlt
    exact not_le_of_gt hN (ENNReal.ofReal_le_ofReal (not_le.mp hlt).le)
  have havg_eq : (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A)) / (N : ℝ)) =
        avgν := by
    ext N; dsimp only [avgν, Cn]; simp_rw [hret_eq]
  rw [havg_eq]
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop avgν :=
    Filter.isCoboundedUnder_ge_of_le (x := 1) atTop fun N ↦ by
      dsimp only [avgν]
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        calc ∑ n ∈ Finset.Icc 1 N, ν.real (Cn n)
            ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
          _ = (N : ℝ) := by simp [Nat.card_Icc]
  exact lt_of_lt_of_le ht_pos (Filter.le_liminf_of_le hcob hev_t)

end

end NaturalExtensionAndDecomposition

end MeasureTheory
