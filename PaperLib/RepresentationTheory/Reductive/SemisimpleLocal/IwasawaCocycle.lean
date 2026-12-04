/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Iwasawa Quotient Measures and Continuous Radon--Nikodym Cocycles

This module constructs, under standard Lean axioms, the unique `K`-invariant regular Borel
probability measure on a compact Iwasawa homogeneous space `G ⧸ P` and an explicit continuous,
strictly positive, `K`-invariant strict cocycle `c₀ : G × (G ⧸ P) → ℝ` whose square is the exact
Radon--Nikodym density of `(g⁻¹ • ·)_* ν` with respect to `ν`.

## Main results

* `PaperLib.RepresentationTheory.SemisimpleLocal.exists_unique_kInvariant_measure_of_iwasawa`:
  existence, uniqueness, regularity, and `G`-quasi-invariance of the `K`-invariant Borel
  probability measure on `G ⧸ P` for an Iwasawa factorization `G = K · P` of a locally compact,
  second-countable topological group `G`.
* `exists_continuous_strictCocycle_withDensity_of_iwasawa` (in
  `PaperLib.RepresentationTheory.SemisimpleLocal`): construction of a continuous, strictly
  positive, `K`-invariant strict cocycle `c₀ : G × (G ⧸ P) → ℝ` with
  `ν.map (g⁻¹ • ·) = ν.withDensity (fun x ↦ ENNReal.ofReal (c₀ (g, x) ^ 2))`
  from the modular character quotient on `P` via Tonelli's theorem.

## References

* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs, vol. 11, Cambridge University Press, 2008, §B.1, Theorem B.1.4 and Proposition
  B.1.6, doi:10.1017/cbo9780511542749, ISBN 978-0-521-88720-5.
* N. Bourbaki, *Integration II*, Chapters 7--9, Springer-Verlag, 2004, Chapter 7, §2, no. 5,
  Theorem 3, doi:10.1007/978-3-642-59312-3.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015, §2.6,
  Theorem 2.56, doi:10.1201/b19172, ISBN 978-1-4987-2713-6.

## Tags

Iwasawa decomposition, homogeneous space, modular character, Radon-Nikodym cocycle,
quasi-invariant measure, Haar measure
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

namespace PaperLib.RepresentationTheory.SemisimpleLocal

private lemma compactSpace_quotient_of_iwasawa_aux {G : Type*} [Group G] [TopologicalSpace G]
    (K P : Subgroup G) (hK : IsCompact (K : Set G))
    (hiw : ∀ g : G, ∃ k ∈ K, ∃ p ∈ P, g = k * p) :
    CompactSpace (G ⧸ P) := by
  rw [← isCompact_univ_iff]
  have hsurj : (QuotientGroup.mk : G → G ⧸ P) '' (K : Set G) = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine QuotientGroup.induction_on q fun g ↦ ?_
    obtain ⟨k, hk, p, hp, rfl⟩ := hiw g
    exact ⟨k, hk, QuotientGroup.eq.mpr (by simpa [mul_inv_rev] using P.inv_mem hp)⟩
  rw [← hsurj]
  exact hK.image continuous_quot_mk

private lemma secondCountableTopology_quotient_aux {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] (P : Subgroup G) :
    SecondCountableTopology (G ⧸ P) := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis G
  let mk : G → G ⧸ P := QuotientGroup.mk
  have hbasis : TopologicalSpace.IsTopologicalBasis ((fun U : Set G ↦ mk '' U) '' B) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact QuotientGroup.isOpenMap_coe _ (hB_basis.isOpen hU)
    · intro q V hqV hV
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨U, hUB, hxU, hUV⟩ :=
        hB_basis.exists_subset_of_mem_open hqV (hV.preimage continuous_quot_mk)
      exact ⟨mk '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, Set.image_subset_iff.mpr hUV⟩
  exact ⟨⟨_, hB_count.image _, hbasis.eq_generateFrom⟩⟩

private lemma isMulRightInvariant_haarMeasure_univ_aux {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] :
    (Measure.haarMeasure
      (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ :
        TopologicalSpace.PositiveCompacts K)).IsMulRightInvariant := by
  let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let mK : Measure K := Measure.haarMeasure K₀
  have : mK.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₀
  have : IsProbabilityMeasure mK := ⟨Measure.haarMeasure_self⟩
  refine ⟨fun k₀ ↦ ?_⟩
  let m' : Measure K := mK.map (· * k₀)
  have hm'_univ : m' Set.univ = 1 := by
    rw [Measure.map_apply (continuous_mul_const k₀).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have : IsProbabilityMeasure m' := ⟨hm'_univ⟩
  have : m'.IsMulLeftInvariant := ⟨fun g ↦ by
    change Measure.map (g * ·) (mK.map (· * k₀)) = mK.map (· * k₀)
    rw [Measure.map_map (continuous_const_mul g).measurable (continuous_mul_const k₀).measurable,
      show (g * ·) ∘ (· * k₀) = (· * k₀) ∘ (g * ·) from funext fun x ↦ (mul_assoc g x k₀).symm,
      ← Measure.map_map (continuous_mul_const k₀).measurable (continuous_const_mul g).measurable,
      map_mul_left_eq_self]⟩
  have huniq := Measure.haarMeasure_unique m' K₀
  simpa [m', K₀, hm'_univ] using huniq

/-- **Unique $K$-invariant regular Borel probability measure on a compact Iwasawa quotient**
(N. Bourbaki, *Integration II*, Springer, 2004, Ch. 7, §2, no. 5, Theorem 3; G. B. Folland,
*A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015, §2.6, Theorem 2.56;
B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, Cambridge Univ. Press, 2008,
§B.1, Theorem B.1.4):

For any locally compact, second-countable topological group `G`, compact subgroup `K`,
and closed subgroup `P` satisfying the Iwasawa factorization `G = K · P`, the compact homogeneous
space `G ⧸ P` carries a unique `K`-invariant Borel probability measure `ν`, which is regular and
quasi-invariant under the full action of `G`. -/
theorem exists_unique_kInvariant_measure_of_iwasawa
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    (K P : Subgroup G) (hK : IsCompact (K : Set G)) (hP : IsClosed (P : Set G))
    (hiw : ∀ g : G, ∃ k ∈ K, ∃ p ∈ P, g = k * p)
    [mQ : MeasurableSpace (G ⧸ P)] [hBQ : BorelSpace (G ⧸ P)] :
    ∃ ν : Measure (G ⧸ P),
      IsProbabilityMeasure ν ∧ ν.Regular ∧
      (∀ k : K, MeasurePreserving (k • ·) ν ν) ∧
      (∀ ν' : Measure (G ⧸ P),
        IsProbabilityMeasure ν' →
        (∀ k : K, MeasurePreserving (k • ·) ν' ν') → ν' = ν) ∧
      (∀ g : G, QuasiMeasurePreserving (g • ·) ν ν) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : IsClosed (P : Set G) := hP
  have : T2Space (G ⧸ P) := QuotientGroup.instT2Space
  have : CompactSpace (G ⧸ P) := compactSpace_quotient_of_iwasawa_aux K P hK hiw
  have : SecondCountableTopology (G ⧸ P) := secondCountableTopology_quotient_aux P
  let mK_ms : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let mG : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let mK : Measure K := Measure.haarMeasure K₀
  have : mK.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₀
  have : IsProbabilityMeasure mK := ⟨Measure.haarMeasure_self⟩
  have : mK.IsMulRightInvariant := isMulRightInvariant_haarMeasure_univ_aux
  let q : K → G ⧸ P := fun k ↦ QuotientGroup.mk (k : G)
  have hq_cont : Continuous q := continuous_quot_mk.comp continuous_subtype_val
  have hq_meas : @Measurable K (G ⧸ P) mK_ms mQ q := hq_cont.measurable
  have hmk_meas : @Measurable G (G ⧸ P) mG mQ QuotientGroup.mk := by
    rw [hBQ.measurable_eq]; exact continuous_quot_mk.borel_measurable
  let ν : Measure (G ⧸ P) := mK.map q
  have hProb : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hq_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hReg : ν.Regular := inferInstance
  have hKinv : ∀ k : K, MeasurePreserving (k • ·) ν ν := fun k ↦ by
    refine ⟨(continuous_const_smul k).measurable, ?_⟩
    rw [Measure.map_map (continuous_const_smul k).measurable hq_meas,
      show (k • ·) ∘ q = q ∘ (k * ·) from funext fun _ ↦ rfl,
      ← Measure.map_map hq_meas (continuous_const_mul k).measurable, map_mul_left_eq_self]
  have hinner : ∀ (A : Set (G ⧸ P)), MeasurableSet A → ∀ x : G ⧸ P,
      ∫⁻ k : K, A.indicator 1 (k • x) ∂mK = ν A := fun A hA x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k₀, hk₀, p₀, hp₀, rfl⟩ := hiw g
    have hmk : (QuotientGroup.mk (k₀ * p₀) : G ⧸ P) = q ⟨k₀, hk₀⟩ :=
      QuotientGroup.eq.mpr (by simpa [mul_inv_rev] using P.inv_mem hp₀)
    have hind : (fun k : K ↦ A.indicator (1 : G ⧸ P → ℝ≥0∞)
        (k • (QuotientGroup.mk (k₀ * p₀) : G ⧸ P))) =
        ((· * ⟨k₀, hk₀⟩) ⁻¹' (q ⁻¹' A)).indicator 1 := by
      ext k; simp only [hmk]; rfl
    rw [hind, lintegral_indicator_one
      ((continuous_mul_const (⟨k₀, hk₀⟩ : K)).measurable (hq_meas hA)),
      ← Measure.map_apply (continuous_mul_const (⟨k₀, hk₀⟩ : K)).measurable (hq_meas hA),
      map_mul_right_eq_self, ← Measure.map_apply hq_meas hA]
  have hUniq : ∀ ν' : Measure (G ⧸ P), IsProbabilityMeasure ν' →
      (∀ k : K, MeasurePreserving (k • ·) ν' ν') → ν' = ν := fun ν' hProb' hKinv' ↦ by
    have : IsProbabilityMeasure ν' := hProb'
    refine Measure.ext fun A hA ↦ ?_
    have hact_meas : Measurable (fun p : K × (G ⧸ P) ↦ p.1 • p.2) :=
      ((continuous_subtype_val.comp continuous_fst).smul continuous_snd).measurable
    have hswap := lintegral_lintegral_swap (μ := mK) (ν := ν')
      (f := fun (k : K) (x : G ⧸ P) ↦ A.indicator (1 : G ⧸ P → ℝ≥0∞) (k • x))
      ((measurable_one.indicator hA).comp hact_meas).aemeasurable
    have hlhs : ∫⁻ k : K, ∫⁻ x : G ⧸ P, A.indicator (1 : G ⧸ P → ℝ≥0∞) (k • x) ∂ν' ∂mK = ν' A := by
      have hconst : ∀ k : K,
          ∫⁻ x : G ⧸ P, A.indicator (1 : G ⧸ P → ℝ≥0∞) (k • x) ∂ν' = ν' A := fun k ↦ by
        rw [show (fun x : G ⧸ P ↦ A.indicator (1 : G ⧸ P → ℝ≥0∞) (k • x)) =
            ((k • ·) ⁻¹' A).indicator 1 from funext fun _ ↦ rfl,
          lintegral_indicator_one ((continuous_const_smul k).measurable hA),
          ← Measure.map_apply (continuous_const_smul k).measurable hA, (hKinv' k).map_eq]
      simp_rw [hconst, lintegral_const, measure_univ, mul_one]
    have hrhs : ∫⁻ x : G ⧸ P, ∫⁻ k : K, A.indicator (1 : G ⧸ P → ℝ≥0∞) (k • x) ∂mK ∂ν' = ν A := by
      simp_rw [hinner A hA, lintegral_const, measure_univ, mul_one]
    exact hlhs.symm.trans (hswap.trans hrhs)
  have hQMP : ∀ g : G, QuasiMeasurePreserving (g • ·) ν ν := by
    let μG : Measure G := Measure.haar
    have hscale : ∀ A : Set (G ⧸ P), MeasurableSet A →
        μG (QuotientGroup.mk ⁻¹' A) = ν A * μG Set.univ := fun A hA ↦ by
      let B : Set G := QuotientGroup.mk ⁻¹' A
      have hB : MeasurableSet B := hmk_meas hA
      have hmul_meas : Measurable (fun p : K × G ↦ (p.1 : G) * p.2) :=
        ((continuous_subtype_val.comp continuous_fst).mul continuous_snd).measurable
      have hswap := lintegral_lintegral_swap (μ := mK) (ν := μG)
        (f := fun (k : K) (h : G) ↦ B.indicator (1 : G → ℝ≥0∞) ((k : G) * h))
        ((measurable_one.indicator hB).comp hmul_meas).aemeasurable
      have hlhs : ∫⁻ k : K, ∫⁻ h : G, B.indicator (1 : G → ℝ≥0∞) ((k : G) * h) ∂μG ∂mK = μG B := by
        have hconst : ∀ k : K,
            ∫⁻ h : G, B.indicator (1 : G → ℝ≥0∞) ((k : G) * h) ∂μG = μG B := fun k ↦ by
          rw [show (fun h : G ↦ B.indicator (1 : G → ℝ≥0∞) ((k : G) * h)) =
              (((k : G) * ·) ⁻¹' B).indicator 1 from funext fun _ ↦ rfl,
            lintegral_indicator_one ((continuous_const_mul (k : G)).measurable hB),
            ← Measure.map_apply (continuous_const_mul (k : G)).measurable hB, map_mul_left_eq_self]
        simp_rw [hconst, lintegral_const, measure_univ, mul_one]
      have hrhs : ∫⁻ h : G, ∫⁻ k : K, B.indicator (1 : G → ℝ≥0∞) ((k : G) * h) ∂mK ∂μG =
          ν A * μG Set.univ := by
        have hpt : ∀ h : G, ∫⁻ k : K, B.indicator (1 : G → ℝ≥0∞) ((k : G) * h) ∂mK = ν A :=
          fun h ↦ by
            rw [show (fun k : K ↦ B.indicator (1 : G → ℝ≥0∞) ((k : G) * h)) =
                (fun k : K ↦ A.indicator (1 : G ⧸ P → ℝ≥0∞) (k • (QuotientGroup.mk h : G ⧸ P)))
                from funext fun _ ↦ rfl]
            exact hinner A hA (QuotientGroup.mk h)
        simp_rw [hpt, lintegral_const]
      exact hlhs.symm.trans (hswap.trans hrhs)
    have hμG_ne : μG Set.univ ≠ 0 := (isOpen_univ.measure_pos μG Set.univ_nonempty).ne'
    intro g
    refine ⟨(continuous_const_smul g).aemeasurable,
      Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_⟩
    rw [Measure.map_apply (continuous_const_smul g).measurable hA]
    have hpre : QuotientGroup.mk ⁻¹' ((g • ·) ⁻¹' A) = (g * ·) ⁻¹' (QuotientGroup.mk ⁻¹' A) := rfl
    have hzero : ν ((g • ·) ⁻¹' A) * μG Set.univ = 0 := by
      rw [← hscale _ ((continuous_const_smul g).measurable hA), hpre,
        ← Measure.map_apply (continuous_const_mul g).measurable (hmk_meas hA),
        map_mul_left_eq_self, hscale A hA, hνA, zero_mul]
    exact (mul_eq_zero.mp hzero).resolve_right hμG_ne
  exact ⟨ν, hProb, hReg, hKinv, hUniq, hQMP⟩

private lemma eq_one_of_continuous_monoidHom_nnreal_compact {H : Type*} [Group H]
    [TopologicalSpace H] [CompactSpace H] (φ : H →* ℝ≥0) (hcont : Continuous φ)
    (hpos : ∀ h : H, 0 < φ h) (h : H) : φ h = 1 := by
  have hbdd : BddAbove (Set.range fun x : H ↦ (φ x : ℝ)) := by
    obtain ⟨M, hM⟩ := (isCompact_univ.image (NNReal.continuous_coe.comp hcont)).bddAbove
    exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM ⟨x, Set.mem_univ x, rfl⟩⟩
  have hle_one : ∀ x : H, (φ x : ℝ) ≤ 1 := fun x ↦ by
    by_contra hgt
    push Not at hgt
    obtain ⟨M, hM⟩ := hbdd
    have htend : Tendsto (fun n : ℕ ↦ (φ x : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop M).exists
    have hle : (φ x : ℝ) ^ n ≤ M := by
      have hpow : (φ x : ℝ) ^ n = (φ (x ^ n) : ℝ) := by
        rw [map_pow, NNReal.coe_pow]
      rw [hpow]
      exact hM ⟨x ^ n, rfl⟩
    exact hn.not_ge hle
  have h1 : (φ h : ℝ) ≤ 1 := hle_one h
  have h2 : (φ h⁻¹ : ℝ) ≤ 1 := hle_one h⁻¹
  have hmul : (φ h : ℝ) * (φ h⁻¹ : ℝ) = 1 := by
    rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one]
  have hpos' : (0 : ℝ) < (φ h : ℝ) := NNReal.coe_pos.mpr (hpos h)
  have hge1 : 1 ≤ (φ h : ℝ) := by nlinarith
  exact NNReal.coe_injective (le_antisymm h1 hge1)

private lemma isQuotientMap_iwasawaMul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K P : Subgroup G)
    (hK : IsCompact (K : Set G)) (hP : IsClosed (P : Set G))
    (hiw : ∀ g : G, ∃ k ∈ K, ∃ p ∈ P, g = k * p) :
    Topology.IsQuotientMap (fun x : K × P ↦ (x.1 : G) * (x.2 : G)) := by
  let μKP : K × P → G := fun x ↦ (x.1 : G) * (x.2 : G)
  have hcont : Continuous μKP :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hsurj : Function.Surjective μKP := fun g ↦ by
    obtain ⟨k, hk, p, hp, rfl⟩ := hiw g
    exact ⟨(⟨k, hk⟩, ⟨p, hp⟩), rfl⟩
  have hproper : IsProperMap μKP := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    rw [isProperMap_iff_ultrafilter]
    refine ⟨hcont, fun u g hlim ↦ ?_⟩
    obtain ⟨k, -, hk⟩ := isCompact_univ.ultrafilter_le_nhds (u.map Prod.fst) (by simp)
    have hk' : Tendsto Prod.fst (u : Filter (K × P)) (𝓝 k) := hk
    have hlim1 : Tendsto (fun x : K × P ↦ (x.1 : G)) (u : Filter (K × P)) (𝓝 (k : G)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hk'
    have hlim2G : Tendsto (fun x : K × P ↦ (x.2 : G)) (u : Filter (K × P))
        (𝓝 ((k : G)⁻¹ * g)) := by
      have hprod := hlim1.inv.mul hlim
      refine hprod.congr fun x ↦ ?_
      simp [μKP]
    have hp_mem : (k : G)⁻¹ * g ∈ (P : Set G) :=
      hP.mem_of_tendsto hlim2G (Eventually.of_forall fun x ↦ x.2.2)
    let p : P := ⟨(k : G)⁻¹ * g, hp_mem⟩
    have hlim2 : Tendsto Prod.snd (u : Filter (K × P)) (𝓝 p) :=
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hlim2G
    refine ⟨(k, p), ?_, hk'.prodMk_nhds hlim2⟩
    change (k : G) * ((k : G)⁻¹ * g) = g
    simp
  exact hproper.isClosedMap.isQuotientMap hcont hsurj

/-- **Continuous strictly positive Radon--Nikodym cocycle for an Iwasawa quotient**
(N. Bourbaki, *Integration II*, Springer, 2004, Ch. 7, §2, no. 5, Theorem 3; G. B. Folland,
*A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015, §2.6, Theorem 2.56;
B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, Cambridge Univ. Press, 2008,
§B.1, Proposition B.1.6):

Given a locally compact, second-countable Hausdorff topological group `G`, a compact subgroup `K`,
a closed subgroup `P` satisfying `G = K · P`, and a `K`-invariant Borel probability measure `ν` on
`G ⧸ P`, there exists a continuous strictly positive `K`-invariant strict cocycle
`c₀ : G × (G ⧸ P) → ℝ` such that
`ν.map (g⁻¹ • ·) = ν.withDensity (fun x ↦ ENNReal.ofReal (c₀ (g, x) ^ 2))` for every `g : G`.
Proved directly under standard Lean axioms from the modular character ratio `Δ_P / Δ_G` and
Tonelli's theorem. -/
theorem exists_continuous_strictCocycle_withDensity_of_iwasawa
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (K P : Subgroup G) (hK : IsCompact (K : Set G)) (hP : IsClosed (P : Set G))
    (hiw : ∀ g : G, ∃ k ∈ K, ∃ p ∈ P, g = k * p)
    [mQ : MeasurableSpace (G ⧸ P)] [hBQ : BorelSpace (G ⧸ P)]
    (ν : Measure (G ⧸ P)) [IsProbabilityMeasure ν]
    (hKinv : ∀ k : K, MeasurePreserving (k • ·) ν ν) :
    ∃ c₀ : G × (G ⧸ P) → ℝ,
      Continuous c₀ ∧ (∀ p, 0 < c₀ p) ∧ (∀ x, c₀ (1, x) = 1) ∧
      (∀ g h x, c₀ (g * h, x) = c₀ (g, h • x) * c₀ (h, x)) ∧
      (∀ k ∈ K, ∀ x, c₀ (k, x) = 1) ∧
      (∀ g : G, ν.map (g⁻¹ • ·) = ν.withDensity (fun x ↦ ENNReal.ofReal ((c₀ (g, x)) ^ 2))) := by
  have : LocallyCompactSpace P := hP.locallyCompactSpace
  have : SecondCountableTopology P := Topology.IsInducing.subtypeVal.secondCountableTopology
  let χ : P →* ℝ≥0 :=
    { toFun := fun p ↦ Measure.modularCharacter p / Measure.modularCharacter (p : G)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Subgroup.coe_mul, map_mul, mul_div_mul_comm] }
  have hχ_cont : Continuous χ :=
    TauCeti.continuous_modularCharacter.div
      (TauCeti.continuous_modularCharacter.comp continuous_subtype_val)
      fun p ↦ (Measure.modularCharacterFun_pos (p : G)).ne'
  have hχ_pos : ∀ p : P, 0 < χ p := fun p ↦
    div_pos (Measure.modularCharacterFun_pos p) (Measure.modularCharacterFun_pos (p : G))
  have hχ_inter : ∀ (u : G) (huK : u ∈ K) (huP : u ∈ P), χ ⟨u, huP⟩ = 1 := fun u huK huP ↦ by
    have hKP_comp : IsCompact ((K ⊓ P : Subgroup G) : Set G) := hK.inter_right hP
    have : CompactSpace (K ⊓ P : Subgroup G) := isCompact_iff_compactSpace.mp hKP_comp
    let φG : (K ⊓ P : Subgroup G) →* ℝ≥0 :=
      Measure.modularCharacter.comp (K ⊓ P).subtype
    have hφG : φG ⟨u, ⟨huK, huP⟩⟩ = 1 :=
      eq_one_of_continuous_monoidHom_nnreal_compact φG
        (TauCeti.continuous_modularCharacter.comp continuous_subtype_val)
        (fun x ↦ Measure.modularCharacterFun_pos (x : G)) ⟨u, ⟨huK, huP⟩⟩
    let inclP : (K ⊓ P : Subgroup G) →* P := Subgroup.inclusion inf_le_right
    have hinclP_cont : Continuous inclP :=
      continuous_subtype_val.subtype_mk fun x ↦ x.2.2
    let φP : (K ⊓ P : Subgroup G) →* ℝ≥0 := Measure.modularCharacter.comp inclP
    have hφP : φP ⟨u, ⟨huK, huP⟩⟩ = 1 :=
      eq_one_of_continuous_monoidHom_nnreal_compact φP
        (TauCeti.continuous_modularCharacter.comp hinclP_cont)
        (fun x ↦ Measure.modularCharacterFun_pos (inclP x)) ⟨u, ⟨huK, huP⟩⟩
    change Measure.modularCharacter (⟨u, huP⟩ : P) / Measure.modularCharacter u = 1
    have h1 : Measure.modularCharacter (⟨u, huP⟩ : P) = 1 := hφP
    have h2 : Measure.modularCharacter u = 1 := hφG
    rw [h1, h2, div_one]
  let ρ : G → ℝ≥0 := fun g ↦
    χ ⟨(hiw g).choose_spec.2.choose, (hiw g).choose_spec.2.choose_spec.1⟩
  have hρ_mul : ∀ (k : G) (_ : k ∈ K) (p : P), ρ (k * (p : G)) = χ p := fun k hk p ↦ by
    dsimp only [ρ]
    set k' := (hiw (k * (p : G))).choose
    set hk' := (hiw (k * (p : G))).choose_spec.1
    set p' := (hiw (k * (p : G))).choose_spec.2.choose
    set hp' := (hiw (k * (p : G))).choose_spec.2.choose_spec.1
    have heq : k * (p : G) = k' * p' := (hiw (k * (p : G))).choose_spec.2.choose_spec.2
    have hu_eq : p' * (p : G)⁻¹ = k'⁻¹ * k := by
      calc
        p' * (p : G)⁻¹ = k'⁻¹ * (k' * p') * (p : G)⁻¹ := by simp
        _ = k'⁻¹ * (k * (p : G)) * (p : G)⁻¹ := by rw [← heq]
        _ = k'⁻¹ * k := by simp [mul_assoc]
    have huK : p' * (p : G)⁻¹ ∈ K := by
      rw [hu_eq]; exact K.mul_mem (K.inv_mem hk') hk
    have huP : p' * (p : G)⁻¹ ∈ P := P.mul_mem hp' (P.inv_mem p.2)
    have h1 : χ ⟨p' * (p : G)⁻¹, huP⟩ = 1 := hχ_inter _ huK huP
    have hsub : (⟨p', hp'⟩ : P) = ⟨p' * (p : G)⁻¹, huP⟩ * p := by
      apply Subtype.ext; simp
    rw [hsub, map_mul, h1, one_mul]
  have hρ_pos : ∀ g : G, 0 < ρ g := fun g ↦ by
    obtain ⟨k, hk, p, hp, rfl⟩ := hiw g
    rw [hρ_mul k hk ⟨p, hp⟩]
    exact hχ_pos ⟨p, hp⟩
  have hρ_Kinv : ∀ (k : G), k ∈ K → ∀ g : G, ρ (k * g) = ρ g := fun k hk g ↦ by
    obtain ⟨k₁, hk₁, p₁, hp₁, rfl⟩ := hiw g
    rw [← mul_assoc, hρ_mul (k * k₁) (K.mul_mem hk hk₁) ⟨p₁, hp₁⟩,
      hρ_mul k₁ hk₁ ⟨p₁, hp₁⟩]
  have hρ_rightP : ∀ (g : G) (p : P), ρ (g * (p : G)) = ρ g * χ p := fun g p ↦ by
    obtain ⟨k₁, hk₁, p₁, hp₁, rfl⟩ := hiw g
    have h1 : k₁ * p₁ * (p : G) = k₁ * ((⟨p₁, hp₁⟩ * p : P) : G) := by
      simp [mul_assoc]
    rw [h1, hρ_mul k₁ hk₁ (⟨p₁, hp₁⟩ * p), map_mul, hρ_mul k₁ hk₁ ⟨p₁, hp₁⟩]
  have hρ_cont : Continuous ρ := by
    refine (isQuotientMap_iwasawaMul K P hK hP hiw).continuous_iff.mpr ?_
    have hcomp : ρ ∘ (fun x : K × P ↦ (x.1 : G) * (x.2 : G)) = fun x : K × P ↦ χ x.2 :=
      funext fun x ↦ hρ_mul x.1 x.1.2 x.2
    rw [hcomp]
    exact hχ_cont.comp continuous_snd
  let cSq : G × (G ⧸ P) → ℝ≥0 := fun p ↦
    Quotient.liftOn' p.2 (fun h : G ↦ ρ h / ρ (p.1 * h)) fun h₁ h₂ hrel ↦ by
      have hp : h₁⁻¹ * h₂ ∈ P := QuotientGroup.leftRel_apply.mp hrel
      obtain ⟨u, hu⟩ : ∃ u : P, h₂ = h₁ * (u : G) := ⟨⟨h₁⁻¹ * h₂, hp⟩, by simp⟩
      subst hu
      rw [← mul_assoc, hρ_rightP h₁ u, hρ_rightP (p.1 * h₁) u]
      exact (mul_div_mul_right _ _ (hχ_pos u).ne').symm
  have hcSq_mk : ∀ g h : G, cSq (g, (QuotientGroup.mk h : G ⧸ P)) = ρ h / ρ (g * h) :=
    fun _ _ ↦ rfl
  have hcSq_cont : Continuous cSq := by
    let qProd : G × G → G × (G ⧸ P) := Prod.map id QuotientGroup.mk
    have hqOpen : IsOpenMap qProd :=
      IsOpenMap.id.prodMap fun U hU ↦ QuotientGroup.isOpenMap_coe (N := P) U hU
    have hqCont : Continuous qProd := continuous_id.prodMap continuous_quot_mk
    have hqSurj : Function.Surjective qProd :=
      Function.surjective_id.prodMap QuotientGroup.mk_surjective
    refine (hqOpen.isQuotientMap hqCont hqSurj).continuous_iff.mpr ?_
    exact (hρ_cont.comp continuous_snd).div
      (hρ_cont.comp (continuous_fst.mul continuous_snd)) fun p ↦ (hρ_pos (p.1 * p.2)).ne'
  have hcSq_pos : ∀ p : G × (G ⧸ P), 0 < cSq p := fun ⟨g, x⟩ ↦
    QuotientGroup.induction_on x fun h ↦ by
      rw [hcSq_mk]
      exact div_pos (hρ_pos h) (hρ_pos (g * h))
  let c₀ : G × (G ⧸ P) → ℝ := fun p ↦ Real.sqrt (cSq p : ℝ)
  have hc₀_cont : Continuous c₀ := (NNReal.continuous_coe.comp hcSq_cont).sqrt
  have hc₀_pos : ∀ p, 0 < c₀ p := fun p ↦ Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hcSq_pos p))
  have hc₀_one : ∀ x, c₀ (1, x) = 1 := fun x ↦
    QuotientGroup.induction_on x fun h ↦ by
      change Real.sqrt ((cSq (1, (QuotientGroup.mk h : G ⧸ P)) : ℝ≥0) : ℝ) = 1
      rw [hcSq_mk, one_mul, div_self (hρ_pos h).ne', NNReal.coe_one, Real.sqrt_one]
  have hc₀_cocycle : ∀ g₁ g₂ x, c₀ (g₁ * g₂, x) = c₀ (g₁, g₂ • x) * c₀ (g₂, x) :=
    fun g₁ g₂ x ↦ QuotientGroup.induction_on x fun h ↦ by
      have hsq : cSq (g₁ * g₂, (QuotientGroup.mk h : G ⧸ P)) =
          cSq (g₁, g₂ • (QuotientGroup.mk h : G ⧸ P)) * cSq (g₂, (QuotientGroup.mk h : G ⧸ P)) := by
        change cSq (g₁ * g₂, QuotientGroup.mk h) =
          cSq (g₁, QuotientGroup.mk (g₂ * h)) * cSq (g₂, QuotientGroup.mk h)
        rw [hcSq_mk, hcSq_mk, hcSq_mk, mul_assoc]
        have hne : ρ (g₂ * h) ≠ 0 := (hρ_pos _).ne'
        rw [div_mul_div_comm, mul_comm (ρ (g₂ * h)) (ρ h), mul_div_mul_right _ _ hne]
      dsimp only [c₀]
      rw [hsq, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _)]
  have hc₀_K : ∀ k ∈ K, ∀ x, c₀ (k, x) = 1 := fun k hk x ↦
    QuotientGroup.induction_on x fun h ↦ by
      dsimp only [c₀]
      rw [hcSq_mk, hρ_Kinv k hk h, div_self (hρ_pos h).ne', NNReal.coe_one, Real.sqrt_one]
  -- Measure-theoretic verification via Tonelli's theorem on `G × P`.
  let mG : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let mP : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  let μG : Measure G := Measure.haar
  let μP : Measure P := Measure.haar
  have hmk_meas : @Measurable G (G ⧸ P) mG mQ QuotientGroup.mk := by
    rw [hBQ.measurable_eq]; exact continuous_quot_mk.borel_measurable
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let W : Set G := (K : Set G) * V
  have hW_comp : IsCompact W := hK.mul hV_comp
  have hW_meas : MeasurableSet W := hW_comp.isClosed.measurableSet
  have hW_nhds : W ∈ 𝓝 (1 : G) :=
    Filter.mem_of_superset hV_nhds fun v hv ↦ ⟨1, K.one_mem, v, hv, one_mul v⟩
  have hW_Kinv : ∀ k ∈ K, ∀ g : G, k * g ∈ W ↔ g ∈ W := fun k hk g ↦ by
    constructor
    · rintro ⟨k', hk', v, hv, hkg⟩
      dsimp only at hkg
      refine ⟨k⁻¹ * k', K.mul_mem (K.inv_mem hk) hk', v, hv, ?_⟩
      change k⁻¹ * k' * v = g
      rw [mul_assoc, hkg, inv_mul_cancel_left]
    · rintro ⟨k', hk', v, hv, rfl⟩
      exact ⟨k * k', K.mul_mem hk hk', v, hv, by change k * k' * v = k * (k' * v); rw [mul_assoc]⟩
  let h : G → ℝ≥0∞ := W.indicator 1
  have hh_meas : Measurable h := measurable_one.indicator hW_meas
  have hh_Kinv : ∀ k ∈ K, ∀ g : G, h (k * g) = h g := fun k hk g ↦ by
    by_cases hg : g ∈ W
    · simp [h, hg, (hW_Kinv k hk g).mpr hg]
    · simp [h, hg, mt (hW_Kinv k hk g).mp hg]
  let WP : Set P := (Subtype.val : P → G) ⁻¹' W
  have hWP_comp : IsCompact WP :=
    hP.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hW_comp
  have hWP_meas : MeasurableSet WP := hWP_comp.isClosed.measurableSet
  have hWP_nhds : WP ∈ 𝓝 (1 : P) := continuous_subtype_val.continuousAt hW_nhds
  let CP : ℝ≥0∞ := μP WP
  have hCP_pos : 0 < CP :=
    Measure.measure_pos_of_nonempty_interior μP ⟨1, mem_interior_iff_mem_nhds.mpr hWP_nhds⟩
  have hCP_lt : CP < ⊤ := hWP_comp.measure_lt_top
  have hP_int : ∀ g : G, ∫⁻ p : P, h (g * (p : G)) ∂μP = CP := fun g ↦ by
    obtain ⟨k, hk, p₀, hp₀, rfl⟩ := hiw g
    have hfun : (fun p : P ↦ h (k * p₀ * (p : G))) =
        fun p : P ↦ WP.indicator (1 : P → ℝ≥0∞) (⟨p₀, hp₀⟩ * p) := by
      ext p
      rw [mul_assoc, hh_Kinv k hk (p₀ * (p : G))]
      by_cases hp : p₀ * (p : G) ∈ W
      · have hp' : (⟨p₀, hp₀⟩ : P) * p ∈ WP := hp
        simp [h, hp, hp']
      · have hp' : (⟨p₀, hp₀⟩ : P) * p ∉ WP := hp
        simp [h, hp, hp']
    rw [hfun, lintegral_mul_left_eq_self (μ := μP) (WP.indicator (1 : P → ℝ≥0∞)) ⟨p₀, hp₀⟩,
      lintegral_indicator_one hWP_meas]
  let w : G → ℝ≥0∞ := fun g ↦ h g * ((ρ g : ℝ≥0∞)⁻¹)
  have hw_meas : Measurable w :=
    hh_meas.mul (measurable_coe_nnreal_ennreal.comp hρ_cont.measurable).inv
  have hw_Kinv : ∀ k ∈ K, ∀ g : G, w (k * g) = w g := fun k hk g ↦ by
    simp [w, hh_Kinv k hk g, hρ_Kinv k hk g]
  let μW : Measure G := μG.withDensity w
  let ν₀ : Measure (G ⧸ P) := μW.map QuotientGroup.mk
  have hCG_eq : ν₀ Set.univ = ∫⁻ g : G, w g ∂μG := by
    rw [Measure.map_apply hmk_meas MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hCG_pos : 0 < ν₀ Set.univ := by
    rw [hCG_eq]
    obtain ⟨M, hM⟩ := (hW_comp.image hρ_cont).bddAbove
    have hM_pos : 0 < M := lt_of_lt_of_le (hρ_pos 1) (hM ⟨1, mem_of_mem_nhds hW_nhds, rfl⟩)
    have hle : ((M : ℝ≥0∞)⁻¹) * μG W ≤ ∫⁻ g : G, w g ∂μG := by
      rw [← lintegral_indicator_one hW_meas, ← lintegral_const_mul _ hh_meas]
      refine lintegral_mono fun g ↦ ?_
      by_cases hg : g ∈ W
      · simp only [w, h, Set.indicator_of_mem hg, Pi.one_apply, mul_one, one_mul]
        exact ENNReal.inv_le_inv.mpr (ENNReal.coe_le_coe.mpr (hM ⟨g, hg, rfl⟩))
      · simp [w, h, hg]
    have hμW_pos : 0 < μG W :=
      Measure.measure_pos_of_nonempty_interior μG ⟨1, mem_interior_iff_mem_nhds.mpr hW_nhds⟩
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
      hμW_pos.ne') hle
  have hCG_lt : ν₀ Set.univ < ⊤ := by
    rw [hCG_eq]
    obtain ⟨B, hB⟩ := (hW_comp.image (hρ_cont.inv₀ fun g ↦ (hρ_pos g).ne')).bddAbove
    have hle : ∫⁻ g : G, w g ∂μG ≤ (B : ℝ≥0∞) * μG W := by
      rw [← lintegral_indicator_one hW_meas, ← lintegral_const_mul _ hh_meas]
      refine lintegral_mono fun g ↦ ?_
      by_cases hg : g ∈ W
      · simp only [w, h, Set.indicator_of_mem hg, Pi.one_apply, one_mul, mul_one]
        have hBg : (ρ g)⁻¹ ≤ B := hB ⟨g, hg, rfl⟩
        rw [← ENNReal.coe_inv (hρ_pos g).ne']
        exact ENNReal.coe_le_coe.mpr hBg
      · simp [w, h, hg]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top hW_comp.measure_lt_top)
  let CG : ℝ≥0∞ := ν₀ Set.univ
  have hν₀_Kinv : ∀ k : K, MeasurePreserving (k • ·) ν₀ ν₀ := fun k ↦ by
    refine ⟨(continuous_const_smul k).measurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply (continuous_const_smul k).measurable hA,
      Measure.map_apply hmk_meas ((continuous_const_smul k).measurable hA),
      Measure.map_apply hmk_meas hA,
      withDensity_apply _ (hmk_meas ((continuous_const_smul k).measurable hA)),
      withDensity_apply _ (hmk_meas hA)]
    have hpre : QuotientGroup.mk ⁻¹' ((k • ·) ⁻¹' A) =
        ((k : G) * ·) ⁻¹' (QuotientGroup.mk ⁻¹' A) := rfl
    rw [hpre, ← lintegral_indicator ((continuous_const_mul (k : G)).measurable (hmk_meas hA)),
      ← lintegral_indicator (hmk_meas hA)]
    have hshift : (((k : G) * ·) ⁻¹' (QuotientGroup.mk ⁻¹' A)).indicator w =
        fun g : G ↦ (QuotientGroup.mk ⁻¹' A).indicator w ((k : G) * g) := by
      ext g
      by_cases hg : (k : G) * g ∈ QuotientGroup.mk ⁻¹' A
      · simp [hg, hw_Kinv k k.2 g]
      · simp [hg]
    rw [hshift, lintegral_mul_left_eq_self (μ := μG)
      ((QuotientGroup.mk ⁻¹' A).indicator w) (k : G)]
  let ν₁ : Measure (G ⧸ P) := CG⁻¹ • ν₀
  have hν₁_prob : IsProbabilityMeasure ν₁ :=
    ⟨by simp [ν₁, CG, ENNReal.inv_mul_cancel hCG_pos.ne' hCG_lt.ne]⟩
  have hν₁_Kinv : ∀ k : K, MeasurePreserving (k • ·) ν₁ ν₁ := fun k ↦
    ⟨(continuous_const_smul k).measurable, Measure.ext fun A hA ↦ by
      rw [Measure.map_apply (continuous_const_smul k).measurable hA]
      dsimp only [ν₁]
      rw [smul_apply, smul_apply,
        ← Measure.map_apply (continuous_const_smul k).measurable hA,
        (hν₀_Kinv k).map_eq]⟩
  obtain ⟨ν_can, _, _, _, hUniq, _⟩ :=
    exists_unique_kInvariant_measure_of_iwasawa K P hK hP hiw
  have hν₁_eq_ν : ν₁ = ν := (hUniq ν₁ hν₁_prob hν₁_Kinv).trans (hUniq ν inferInstance hKinv).symm
  have hν₀_eq : ν₀ = CG • ν := by
    rw [← hν₁_eq_ν, smul_smul, ENNReal.mul_inv_cancel hCG_pos.ne' hCG_lt.ne, one_smul]
  -- Now prove the exact density identity for each `g₀ : G`.
  refine ⟨c₀, hc₀_cont, hc₀_pos, hc₀_one, hc₀_cocycle, hc₀_K, fun g₀ ↦ ?_⟩
  refine Measure.ext fun A hA ↦ ?_
  let B : Set G := QuotientGroup.mk ⁻¹' A
  have hB : MeasurableSet B := hmk_meas hA
  let F : G → ℝ≥0∞ := fun y ↦ B.indicator 1 y * ((ρ (g₀ * y) : ℝ≥0∞)⁻¹)
  have hF_meas : Measurable F :=
    (measurable_one.indicator hB).mul
      (measurable_coe_nnreal_ennreal.comp
        (hρ_cont.comp (continuous_const_mul g₀)).measurable).inv
  have hF_rightP : ∀ (z : G) (p : P), F (z * (p : G)⁻¹) = F z * (χ p : ℝ≥0∞) := fun z p ↦ by
    have hmem : z * (p : G)⁻¹ ∈ B ↔ z ∈ B := by
      change (QuotientGroup.mk (z * (p : G)⁻¹) : G ⧸ P) ∈ A ↔ (QuotientGroup.mk z : G ⧸ P) ∈ A
      have hq : (QuotientGroup.mk (z * (p : G)⁻¹) : G ⧸ P) = QuotientGroup.mk z :=
        QuotientGroup.eq.mpr (by simp [mul_assoc])
      rw [hq]
    have hind : B.indicator (1 : G → ℝ≥0∞) (z * (p : G)⁻¹) = B.indicator 1 z := by
      by_cases hz : z ∈ B
      · simp [hz, hmem.mpr hz]
      · simp [hz, mt hmem.mp hz]
    have hρinv : ((ρ (g₀ * (z * (p : G)⁻¹)) : ℝ≥0∞)⁻¹) =
        ((ρ (g₀ * z) : ℝ≥0∞)⁻¹) * (χ p : ℝ≥0∞) := by
      have hmulP : ρ (g₀ * (z * (p : G)⁻¹)) = ρ (g₀ * z) * (χ p)⁻¹ := by
        rw [← mul_assoc, show (p : G)⁻¹ = ((p⁻¹ : P) : G) from rfl, hρ_rightP (g₀ * z) p⁻¹,
          map_inv]
      rw [hmulP, ENNReal.coe_mul, ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr (hρ_pos _).ne'))
        (Or.inl ENNReal.coe_ne_top), ENNReal.coe_inv (hχ_pos p).ne', inv_inv]
    simp only [F, hind, hρinv, mul_assoc]
  have hM_way1 :
      ∫⁻ y : G, ∫⁻ p : P, F y * h (g₀ * y) * h (y * (p : G)) ∂μP ∂μG =
        (CP * CG) * (ν.map (g₀⁻¹ • ·) A) := by
    have hinner1 : ∀ y : G,
        ∫⁻ p : P, F y * h (g₀ * y) * h (y * (p : G)) ∂μP = F y * h (g₀ * y) * CP := fun y ↦ by
      have hm : Measurable (fun p : P ↦ h (y * (p : G))) :=
        hh_meas.comp (measurable_const.mul continuous_subtype_val.measurable)
      rw [lintegral_const_mul _ hm, hP_int y]
    have hFh_meas : Measurable (fun y : G ↦ F y * h (g₀ * y)) :=
      hF_meas.mul (hh_meas.comp (measurable_const_mul g₀))
    simp_rw [hinner1]
    rw [lintegral_mul_const _ hFh_meas]
    have hstep : ∫⁻ y : G, F y * h (g₀ * y) ∂μG = ν₀ ((g₀⁻¹ • ·) ⁻¹' A) := by
      rw [Measure.map_apply hmk_meas ((continuous_const_smul g₀⁻¹).measurable hA),
        withDensity_apply _ (hmk_meas ((continuous_const_smul g₀⁻¹).measurable hA)),
        ← lintegral_indicator (hmk_meas ((continuous_const_smul g₀⁻¹).measurable hA))]
      rw [← lintegral_mul_left_eq_self (μ := μG)
        ((QuotientGroup.mk ⁻¹' ((g₀⁻¹ • ·) ⁻¹' A)).indicator w) g₀]
      refine lintegral_congr fun y ↦ ?_
      have hmem : g₀ * y ∈ QuotientGroup.mk ⁻¹' ((g₀⁻¹ • ·) ⁻¹' A) ↔ y ∈ B := by
        change (g₀⁻¹ • (QuotientGroup.mk (g₀ * y) : G ⧸ P)) ∈ A ↔ (QuotientGroup.mk y : G ⧸ P) ∈ A
        have hact : g₀⁻¹ • (QuotientGroup.mk (g₀ * y) : G ⧸ P) = QuotientGroup.mk y := by
          change (QuotientGroup.mk (g₀⁻¹ * (g₀ * y)) : G ⧸ P) = QuotientGroup.mk y
          simp
        rw [hact]
      by_cases hy : y ∈ B
      · simp only [F, w, Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy),
          Pi.one_apply, one_mul, mul_comm]
      · simp [F, hy, mt hmem.mp hy]
    rw [hstep, hν₀_eq, smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_const_smul g₀⁻¹).measurable hA]
    ring
  have hM_way2 :
      ∫⁻ y : G, ∫⁻ p : P, F y * h (g₀ * y) * h (y * (p : G)) ∂μP ∂μG =
        (CP * CG) * ∫⁻ x in A, (cSq (g₀, x) : ℝ≥0∞) ∂ν := by
    have hmeas_prod : Measurable (fun yp : G × P ↦
        F yp.1 * h (g₀ * yp.1) * h (yp.1 * (yp.2 : G))) :=
      ((hF_meas.comp measurable_fst).mul
        (hh_meas.comp ((measurable_const_mul g₀).comp measurable_fst))).mul
        (hh_meas.comp (measurable_fst.mul (continuous_subtype_val.measurable.comp measurable_snd)))
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner_G : ∀ p : P,
        ∫⁻ y : G, F y * h (g₀ * y) * h (y * (p : G)) ∂μG =
          ∫⁻ z : G, F z * h z *
            ((Measure.modularCharacter p : ℝ≥0∞) * h (g₀ * z * (p : G)⁻¹)) ∂μG := fun p ↦ by
      let f : G → ℝ≥0∞ := fun z ↦ F (z * (p : G)⁻¹) * h (g₀ * (z * (p : G)⁻¹)) * h z
      have hEq : (fun y : G ↦ F y * h (g₀ * y) * h (y * (p : G))) =
          fun y : G ↦ f (y * (p : G)) := by
        ext y; simp [f]
      rw [hEq, TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular (μ := μG) f (p : G),
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_congr fun z ↦ ?_
      have hmod : (Measure.modularCharacter (p : G) : ℝ≥0∞) * (χ p : ℝ≥0∞) =
          (Measure.modularCharacter p : ℝ≥0∞) := by
        rw [← ENNReal.coe_mul]
        congr 1
        exact mul_div_cancel₀ _ (Measure.modularCharacterFun_pos (p : G)).ne'
      dsimp only [f]
      rw [hF_rightP z p]
      calc
        (Measure.modularCharacter (p : G) : ℝ≥0∞) *
            (F z * (χ p : ℝ≥0∞) * h (g₀ * (z * (p : G)⁻¹)) * h z)
            = F z * h z *
                (((Measure.modularCharacter (p : G) : ℝ≥0∞) * (χ p : ℝ≥0∞)) *
                  h (g₀ * (z * (p : G)⁻¹))) := by ring
        _ = F z * h z * ((Measure.modularCharacter p : ℝ≥0∞) * h (g₀ * z * (p : G)⁻¹)) := by
          rw [hmod, mul_assoc g₀ z (p : G)⁻¹]
    simp_rw [hinner_G]
    have hmeas_prod2 : Measurable (fun pz : P × G ↦
        F pz.2 * h pz.2 *
          ((Measure.modularCharacter pz.1 : ℝ≥0∞) * h (g₀ * pz.2 * (pz.1 : G)⁻¹))) :=
      ((hF_meas.comp measurable_snd).mul (hh_meas.comp measurable_snd)).mul
        ((measurable_coe_nnreal_ennreal.comp
          (TauCeti.continuous_modularCharacter.measurable.comp measurable_fst)).mul
          (hh_meas.comp (((measurable_const_mul g₀).comp measurable_snd).mul
            (measurable_inv.comp (continuous_subtype_val.measurable.comp measurable_fst)))))
    rw [lintegral_lintegral_swap hmeas_prod2.aemeasurable]
    have hinner_P : ∀ z : G,
        ∫⁻ p : P, F z * h z *
            ((Measure.modularCharacter p : ℝ≥0∞) * h (g₀ * z * (p : G)⁻¹)) ∂μP =
          F z * h z * CP := fun z ↦ by
      have hm : Measurable (fun p : P ↦
          (Measure.modularCharacter p : ℝ≥0∞) * h (g₀ * z * (p : G)⁻¹)) :=
        (measurable_coe_nnreal_ennreal.comp
          TauCeti.continuous_modularCharacter.measurable).mul
          (hh_meas.comp (measurable_const.mul
            (measurable_inv.comp continuous_subtype_val.measurable)))
      rw [lintegral_const_mul _ hm]
      have hinv :=
        (TauCeti.lintegral_inv_eq_lintegral_modularCharacter_mul_of_regular (μ := μP)
          (fun p : P ↦ h (g₀ * z * (p : G)⁻¹))).symm
      have hinv_simp : (fun p : P ↦ h (g₀ * z * ((p⁻¹ : P) : G)⁻¹)) =
          fun p : P ↦ h (g₀ * z * (p : G)) := by
        ext p; simp
      rw [hinv_simp, hP_int (g₀ * z)] at hinv
      rw [hinv]
    simp_rw [hinner_P]
    have hFh_meas2 : Measurable (fun y : G ↦ F y * h y) := hF_meas.mul hh_meas
    rw [lintegral_mul_const _ hFh_meas2]
    have hstep2 : ∫⁻ z : G, F z * h z ∂μG = ∫⁻ x in A, (cSq (g₀, x) : ℝ≥0∞) ∂ν₀ := by
      have hpsi : Measurable (fun x : G ⧸ P ↦ (cSq (g₀, x) : ℝ≥0∞)) :=
        measurable_coe_nnreal_ennreal.comp
          (hcSq_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have hpsiG : Measurable (fun a : G ↦
          A.indicator (fun x ↦ (cSq (g₀, x) : ℝ≥0∞)) (QuotientGroup.mk a)) :=
        (hpsi.indicator hA).comp hmk_meas
      rw [← lintegral_indicator hA,
        lintegral_map (hpsi.indicator hA) hmk_meas,
        lintegral_withDensity_eq_lintegral_mul _ hw_meas hpsiG]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ B
      · have hzA : (QuotientGroup.mk z : G ⧸ P) ∈ A := hz
        simp only [F, w, Pi.mul_apply, Set.indicator_of_mem hz, Set.indicator_of_mem hzA,
          Pi.one_apply, one_mul, hcSq_mk]
        rw [ENNReal.coe_div (hρ_pos (g₀ * z)).ne', div_eq_mul_inv]
        have hcancel : (ρ z : ℝ≥0∞)⁻¹ * (ρ z : ℝ≥0∞) = 1 :=
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr (hρ_pos z).ne') ENNReal.coe_ne_top
        calc
          (ρ (g₀ * z) : ℝ≥0∞)⁻¹ * h z
              = (h z * ((ρ z : ℝ≥0∞)⁻¹ * (ρ z : ℝ≥0∞))) * (ρ (g₀ * z) : ℝ≥0∞)⁻¹ := by
                rw [hcancel, mul_one, mul_comm]
          _ = h z * (ρ z : ℝ≥0∞)⁻¹ * ((ρ z : ℝ≥0∞) * (ρ (g₀ * z) : ℝ≥0∞)⁻¹) := by ring
      · have hzA : (QuotientGroup.mk z : G ⧸ P) ∉ A := hz
        simp [F, hz, hzA]
    rw [hstep2, hν₀_eq, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    ring
  have hprod_ne0 : CP * CG ≠ 0 := mul_ne_zero hCP_pos.ne' hCG_pos.ne'
  have hprod_neTop : CP * CG ≠ ⊤ := (ENNReal.mul_lt_top hCP_lt hCG_lt).ne
  have heq : ν.map (g₀⁻¹ • ·) A = ∫⁻ x in A, (cSq (g₀, x) : ℝ≥0∞) ∂ν :=
    (ENNReal.mul_right_inj hprod_ne0 hprod_neTop).mp (hM_way1.symm.trans hM_way2)
  rw [heq, withDensity_apply _ hA]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  dsimp only [c₀]
  rw [Real.sq_sqrt (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

end PaperLib.RepresentationTheory.SemisimpleLocal
