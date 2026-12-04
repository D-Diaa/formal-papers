module

public import PaperLib.Dynamics.NilfactorGowers.AnisoDyadicBox
public import PaperLib.Dynamics.NilfactorGowers.VariationOscillation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Anisotropic Dyadic Martingale Oscillation and $\\lambda$-Jump Inequalities on $\\mathbb{R}^d$

This module completes the $L^p(\\mathbb{R}^d)$ anisotropic dyadic martingale oscillation,
$\\lambda$-jump, and maximal inequalities across the full range $1 < p < \\infty$, lifting the
$2 \\le p < \\infty$ estimates of `AnisoDyadicBox` to $1 < p < 2$ via an anisotropic
Calderón–Zygmund decomposition and Marcinkiewicz interpolation.

## Main declarations
- `MeasureTheory.ContinuousPolyVar.oscillationOperator_add_le`,
  `MeasureTheory.ContinuousPolyVar.jumpCountingFunction_two_mul_add_le`:
  subadditivity of the oscillation operator and $\\lambda$-jump counting function.
- `MeasureTheory.ContinuousPolyVar.exists_anisoDyadicAvg_oscillation_jump_le`:
  uniform $L^p(\\mathbb{R}^d)$ oscillation, $\\lambda$-jump, and maximal bounds for
  $(E_k f)_{k \\in \\mathbb{N}}$ for all $1 < p < \\infty$ and $d \\ge 1$.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace MeasureTheory.ContinuousPolyVar

/-! ### 3. Anisotropic Calderón–Zygmund Decomposition and $1 < p < 2$ Interpolation -/

section AnisoCZ

/-- Maximal anisotropic dyadic boxes of level $k \ge 0$ where $\fint_Q \|f\| > t$. -/
private def anisoCZBoxes (d : ℕ) (f : (Fin d → ℝ) → ℂ) (t : ℝ) : Set (ℕ × (Fin d → ℤ)) :=
  {q | ENNReal.ofReal t < ⨍⁻ x in anisoBox d q.1 q.2, ‖f x‖ₑ ∂volume ∧
    ∀ k m, q.1 < k → anisoBox d q.1 q.2 ⊆ anisoBox d k m →
      ⨍⁻ x in anisoBox d k m, ‖f x‖ₑ ∂volume ≤ ENNReal.ofReal t}

private lemma pairwiseDisjoint_anisoCZBoxes (d : ℕ) (f : (Fin d → ℝ) → ℂ) (t : ℝ) :
    (anisoCZBoxes d f t).PairwiseDisjoint (fun q => anisoBox d q.1 q.2) := by
  intro q₁ hq₁ q₂ hq₂ hne
  rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq | hgt
  · rcases anisoBox_subset_or_disjoint hlt.le q₁.2 q₂.2 with hsub | hdisj
    · exact absurd (hq₂.1.trans_le (hq₁.2 q₂.1 q₂.2 hlt hsub)) (lt_irrefl _)
    · exact hdisj
  · have hm : q₁.2 ≠ q₂.2 := fun h => hne (Prod.ext heq h)
    change Disjoint (anisoBox d q₁.1 q₁.2) (anisoBox d q₂.1 q₂.2)
    rw [heq]
    exact pairwiseDisjoint_anisoBox d q₂.1 hm
  · rcases anisoBox_subset_or_disjoint hgt.le q₂.2 q₁.2 with hsub | hdisj
    · exact absurd (hq₁.1.trans_le (hq₂.2 q₁.1 q₁.2 hgt hsub)) (lt_irrefl _)
    · exact hdisj.symm

private lemma exists_mem_anisoCZBoxes {d : ℕ} (hd : 1 ≤ d) {f : (Fin d → ℝ) → ℂ}
    (hf1 : ∫⁻ x, ‖f x‖ₑ ≠ ⊤) {t : ℝ} (ht : 0 < t) {k : ℕ} {m : Fin d → ℤ}
    (havg : ENNReal.ofReal t < ⨍⁻ x in anisoBox d k m, ‖f x‖ₑ ∂volume) :
    ∃ q ∈ anisoCZBoxes d f t, anisoBox d k m ⊆ anisoBox d q.1 q.2 := by
  classical
  -- Pick a point `x₀ ∈ anisoBox d k m`.
  have hne : (anisoBox d k m).Nonempty :=
    MeasureTheory.nonempty_of_measure_ne_zero (volume_anisoBox_pos d k m).ne'
  obtain ⟨x₀, hx₀⟩ := hne
  -- For sufficiently large `N`, the average over `anisoBox d N (anisoBoxIndex d N x₀)` is `≤ t`.
  have hbound : ∃ N : ℕ, ∀ k' ≥ N,
      ⨍⁻ x in anisoBox d k' (anisoBoxIndex d k' x₀), ‖f x‖ₑ ∂volume ≤ ENNReal.ofReal t := by
    have hD : 1 ≤ anisoDim d := anisoDim_pos hd
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫⁻ x, ‖f x‖ₑ).toReal / t)
    refine ⟨N, fun k' hk' => ?_⟩
    rw [setLAverage_eq, volume_anisoBox]
    refine ENNReal.div_le_of_le_mul ?_
    have hle_tot : ∫⁻ x in anisoBox d k' (anisoBoxIndex d k' x₀), ‖f x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ :=
      setLIntegral_le_lintegral _ _
    refine hle_tot.trans ?_
    rw [← ENNReal.ofReal_toReal hf1, ← ENNReal.ofReal_mul ht.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2pow : (N : ℝ) ≤ (2 : ℝ) ^ (anisoDim d * k') := by
      have h1 : (N : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr hk'
      have h2 : (k' : ℝ) ≤ (anisoDim d * k' : ℕ) := by
        exact_mod_cast Nat.le_mul_of_pos_left k' (anisoDim_pos hd)
      have h3 : ((anisoDim d * k' : ℕ) : ℝ) < (2 : ℝ) ^ (anisoDim d * k') := by
        exact_mod_cast Nat.lt_two_pow_self
      linarith
    have hdiv : (∫⁻ x, ‖f x‖ₑ).toReal < t * (N : ℝ) := by
      rwa [div_lt_iff₀ ht, mul_comm] at hN
    nlinarith
  obtain ⟨N, hN⟩ := hbound
  let S : Finset ℕ := (Finset.range (max (k + 1) N)).filter fun k' =>
    ENNReal.ofReal t < ⨍⁻ x in anisoBox d k' (anisoBoxIndex d k' x₀), ‖f x‖ₑ ∂volume
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by rwa [mem_anisoBox_iff.mp hx₀]⟩
  let kMax := S.max' ⟨k, hkS⟩
  have hkMax_mem := Finset.max'_mem S ⟨k, hkS⟩
  have hkMax_gt := (Finset.mem_filter.mp hkMax_mem).2
  have hk_le : k ≤ kMax := Finset.le_max' S k hkS
  refine ⟨(kMax, anisoBoxIndex d kMax x₀), ⟨hkMax_gt, fun k' m' hk' hsub => ?_⟩,
    anisoBox_subset_of_le hk_le hx₀ (mem_anisoBox_self d kMax x₀)⟩
  have hx₀' : x₀ ∈ anisoBox d k' m' := hsub (mem_anisoBox_self d kMax x₀)
  rw [← mem_anisoBox_iff.mp hx₀']
  by_contra hgt
  push Not at hgt
  have hk'ltN : k' < N := by
    by_contra hge
    exact (not_le_of_gt hgt) (hN k' (le_of_not_gt hge))
  have hk'S : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
  have := Finset.le_max' S k' hk'S
  omega

/-- Anisotropic level-$k \ge 0$ Calderón–Zygmund good-part theorem: for integrable $f$ and $t > 0$,
there exist a measurable set $\Omega$ and a measurable integrable function $g_0$ (constant on
unit cubes) with `t * volume Ω ≤ ∫⁻ ‖f‖ₑ`, `‖g_0 x‖ ≤ 2^(anisoDim d) * t` everywhere,
`∫⁻ ‖g_0‖ₑ ≤ ∫⁻ ‖f‖ₑ`, and `anisoDyadicAvg d k g_0 x = anisoDyadicAvg d k f x` for all
$x \notin \Omega$ and all $k \in \mathbb{N}$. -/
private lemma exists_anisoCZ_good {d : ℕ} (hd : 1 ≤ d) {f : (Fin d → ℝ) → ℂ}
    (hf_meas : Measurable f) (hf1 : Integrable f volume) {t : ℝ} (ht : 0 < t) :
    ∃ (Ω : Set (Fin d → ℝ)) (g₀ : (Fin d → ℝ) → ℂ),
      MeasurableSet Ω ∧ Measurable g₀ ∧
      ENNReal.ofReal t * volume Ω ≤ ∫⁻ x, ‖f x‖ₑ ∧
      (∀ x, ‖g₀ x‖ ≤ (2 : ℝ) ^ anisoDim d * t) ∧
      ∫⁻ x, ‖g₀ x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∧
      (∀ K m, IntegrableOn g₀ (anisoBox d K m) volume) ∧
      (∀ x ∉ Ω, ∀ k : ℕ, anisoDyadicAvg d k g₀ x = anisoDyadicAvg d k f x) := by
  classical
  let 𝒞 := anisoCZBoxes d f t
  let Ω : Set (Fin d → ℝ) := ⋃ q ∈ 𝒞, anisoBox d q.1 q.2
  have hΩ_meas : MeasurableSet Ω :=
    MeasurableSet.biUnion (Set.to_countable 𝒞) fun q _ => measurableSet_anisoBox d q.1 q.2
  -- Measure bound on `Ω`.
  have hΩ_vol : ENNReal.ofReal t * volume Ω ≤ ∫⁻ x, ‖f x‖ₑ := by
    rw [measure_biUnion (Set.to_countable 𝒞) (pairwiseDisjoint_anisoCZBoxes d f t)
      (fun q _ => measurableSet_anisoBox d q.1 q.2), ← ENNReal.tsum_mul_left]
    calc ∑' q : 𝒞, ENNReal.ofReal t * volume (anisoBox d q.1.1 q.1.2)
        ≤ ∑' q : 𝒞, ∫⁻ x in anisoBox d q.1.1 q.1.2, ‖f x‖ₑ := by
          refine tsum_le_tsum fun q => ?_
          have hlt := q.2.1
          rw [setLAverage_eq] at hlt
          exact (ENNReal.lt_div_iff_mul_lt (.inl (volume_anisoBox_pos _ _ _).ne')
            (.inl (volume_anisoBox_ne_top _ _ _))).mp hlt |>.le
      _ = ∫⁻ x in Ω, ‖f x‖ₑ := by
          rw [lintegral_biUnion (Set.to_countable 𝒞) (fun q _ => measurableSet_anisoBox d q.1 q.2)
            (pairwiseDisjoint_anisoCZBoxes d f t)]
      _ ≤ ∫⁻ x, ‖f x‖ₑ := setLIntegral_le_lintegral _ _
  -- Define `g` equal to `⨍_{Q_q} f` on each `Q_q` (`q ∈ 𝒞`) and `f` off `Ω`.
  -- Then set `g₀ := anisoDyadicAvg d 0 g`.
  let g : (Fin d → ℝ) → ℂ := fun x =>
    if h : ∃ q ∈ 𝒞, x ∈ anisoBox d q.1 q.2 then
      ⨍ y in anisoBox d (Classical.choose h).1 (Classical.choose h).2, f y
    else f x
  have hg_on_Q : ∀ q ∈ 𝒞, ∀ x ∈ anisoBox d q.1 q.2, g x = ⨍ y in anisoBox d q.1 q.2, f y := by
    intro q hq x hx
    have hex : ∃ q' ∈ 𝒞, x ∈ anisoBox d q'.1 q'.2 := ⟨q, hq, hx⟩
    simp only [g, hex, ↓reduceDIte]
    obtain ⟨hq', hx'⟩ := Classical.choose_spec hex
    have hEq : Classical.choose hex = q := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_anisoCZBoxes d f t hq' hq hne) hx' hx
    rw [hEq]
  have hg_off : ∀ x ∉ Ω, g x = f x := fun x hx => by
    have hno : ¬ ∃ q ∈ 𝒞, x ∈ anisoBox d q.1 q.2 := fun ⟨q, hq, hxq⟩ =>
      hx (Set.mem_biUnion hq hxq)
    simp only [g, hno, ↓reduceDIte]
  have hg_meas : Measurable g := by
    intro S hS
    have hpre : g ⁻¹' S =
        (Ωᶜ ∩ f ⁻¹' S) ∪
          ⋃ q ∈ 𝒞, if (⨍ y in anisoBox d q.1 q.2, f y) ∈ S then anisoBox d q.1 q.2 else ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iUnion, exists_prop]
      by_cases hx : x ∈ Ω
      · obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
        rw [hg_on_Q q hq x hxq]
        constructor
        · intro hmem
          exact Or.inr ⟨q, hq, by simpa only [hmem, ↓reduceIte] using hxq⟩
        · rintro (⟨hno, _⟩ | ⟨q', hq', hxq'⟩)
          · exact (hno hx).elim
          · split_ifs at hxq' with hmem
            · have hEq : q' = q := by
                by_contra hne
                exact Set.disjoint_left.mp (pairwiseDisjoint_anisoCZBoxes d f t hq' hq hne) hxq' hxq
              rwa [← hEq]
            · exact hxq'.elim
      · rw [hg_off x hx]
        constructor
        · intro hmem; exact Or.inl ⟨hx, hmem⟩
        · rintro (⟨_, hmem⟩ | ⟨q', hq', hxq'⟩)
          · exact hmem
          · split_ifs at hxq' with _
            · exact (hx (Set.mem_biUnion hq' hxq')).elim
            · exact hxq'.elim
    rw [hpre]
    refine (hΩ_meas.compl.inter (hf_meas hS)).union
      (MeasurableSet.biUnion (Set.to_countable 𝒞) fun q _ => ?_)
    split_ifs
    · exact measurableSet_anisoBox d q.1 q.2
    · exact MeasurableSet.empty
  -- `L¹` bound for `g`: `∫⁻ ‖g‖ₑ ≤ ∫⁻ ‖f‖ₑ`.
  have hg_l1 : ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
    have hsplit_g : ∫⁻ x, ‖g x‖ₑ = (∫⁻ x in Ω, ‖g x‖ₑ) + ∫⁻ x in Ωᶜ, ‖g x‖ₑ :=
      (lintegral_add_compl _ hΩ_meas).symm
    have hsplit_f : ∫⁻ x, ‖f x‖ₑ = (∫⁻ x in Ω, ‖f x‖ₑ) + ∫⁻ x in Ωᶜ, ‖f x‖ₑ :=
      (lintegral_add_compl _ hΩ_meas).symm
    rw [hsplit_g, hsplit_f]
    refine add_le_add ?_ ?_
    · rw [lintegral_biUnion (Set.to_countable 𝒞) (fun q _ => measurableSet_anisoBox d q.1 q.2)
        (pairwiseDisjoint_anisoCZBoxes d f t),
        lintegral_biUnion (Set.to_countable 𝒞) (fun q _ => measurableSet_anisoBox d q.1 q.2)
        (pairwiseDisjoint_anisoCZBoxes d f t)]
      refine tsum_le_tsum fun q => ?_
      rw [setLIntegral_congr_fun (measurableSet_anisoBox d q.1.1 q.1.2) (fun x hx => by
        rw [hg_on_Q q.1 q.2 x hx]), setLIntegral_const]
      have havg_le : ‖⨍ y in anisoBox d q.1.1 q.1.2, f y‖ₑ ≤
          ⨍⁻ y in anisoBox d q.1.1 q.1.2, ‖f y‖ₑ ∂volume := by
        rw [setAverage_eq, setLAverage_eq, eNorm_smul, Measure.real_def,
          Real.eNorm_eq_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg),
          ENNReal.ofReal_inv_of_pos
            (ENNReal.toReal_pos (volume_anisoBox_pos _ _ _).ne' (volume_anisoBox_ne_top _ _ _)),
          ENNReal.ofReal_toReal (volume_anisoBox_ne_top _ _ _), ENNReal.div_eq_inv_mul]
        exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
      calc ‖⨍ y in anisoBox d q.1.1 q.1.2, f y‖ₑ * volume (anisoBox d q.1.1 q.1.2)
          ≤ (⨍⁻ y in anisoBox d q.1.1 q.1.2, ‖f y‖ₑ ∂volume) * volume (anisoBox d q.1.1 q.1.2) :=
            mul_le_mul_left havg_le _
        _ = ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖f y‖ₑ := by
            rw [setLAverage_eq, ENNReal.div_mul_cancel (volume_anisoBox_pos _ _ _).ne'
              (volume_anisoBox_ne_top _ _ _)]
    · exact le_of_eq (setLIntegral_congr_fun hΩ_meas.compl fun x hx => by rw [hg_off x hx])
  have hg_int : Integrable g volume :=
    ⟨hg_meas.aestronglyMeasurable, hg_l1.trans_lt hf1.2⟩
  -- Define `g₀ := anisoDyadicAvg d 0 g`.
  let g₀ := anisoDyadicAvg d 0 g
  have hg₀_meas : Measurable g₀ := measurable_anisoDyadicAvg d 0 g
  have havg_enorm : ∀ (k : ℕ) (m : Fin d → ℤ),
      ‖⨍ y in anisoBox d k m, f y‖ₑ ≤ ⨍⁻ y in anisoBox d k m, ‖f y‖ₑ ∂volume := fun k m => by
    rw [setAverage_eq, setLAverage_eq, eNorm_smul, Measure.real_def,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos
        (ENNReal.toReal_pos (volume_anisoBox_pos _ _ _).ne' (volume_anisoBox_ne_top _ _ _)),
      ENNReal.ofReal_toReal (volume_anisoBox_ne_top _ _ _), ENNReal.div_eq_inv_mul]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
  -- Bound on `‖g₀ x‖`: `≤ 2^(anisoDim d) * t` everywhere!
  have hg₀_bound : ∀ x, ‖g₀ x‖ ≤ (2 : ℝ) ^ anisoDim d * t := by
    intro x
    by_cases hx : x ∈ Ω
    · obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
      have hsub0 : anisoBox d 0 (anisoBoxIndex d 0 x) ⊆ anisoBox d q.1 q.2 :=
        anisoBox_subset_of_le (Nat.zero_le q.1) (mem_anisoBox_self d 0 x) hxq
      have hg₀_eq : g₀ x = ⨍ y in anisoBox d q.1 q.2, f y := by
        rw [show g₀ x = ⨍ y in anisoBox d 0 (anisoBoxIndex d 0 x), g y from rfl,
          setAverage_congr_fun (measurableSet_anisoBox d 0 _)
            (Filter.Eventually.of_forall fun y hy => hg_on_Q q hq y (hsub0 hy)),
          setAverage_const (volume_anisoBox_pos d 0 _).ne' (volume_anisoBox_ne_top d 0 _)]
      rw [hg₀_eq]
      have hparent_sub : anisoBox d q.1 q.2 ⊆
          anisoBox d (q.1 + 1) (anisoBoxIndex d (q.1 + 1) x) :=
        anisoBox_subset_of_le (Nat.le_succ q.1) hxq (mem_anisoBox_self d (q.1 + 1) x)
      have hparent_le :=
        hq.2 (q.1 + 1) (anisoBoxIndex d (q.1 + 1) x) (Nat.lt_succ_self q.1) hparent_sub
      have hvol_ratio : volume (anisoBox d (q.1 + 1) (anisoBoxIndex d (q.1 + 1) x)) =
          ENNReal.ofReal ((2 : ℝ) ^ anisoDim d) * volume (anisoBox d q.1 q.2) := by
        rw [volume_anisoBox, volume_anisoBox, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [mul_add, mul_one, pow_add, mul_comm]
      have havg_q : ⨍⁻ y in anisoBox d q.1 q.2, ‖f y‖ₑ ∂volume ≤
          ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) := by
        rw [setLAverage_eq]
        refine ENNReal.div_le_of_le_mul ?_
        calc ∫⁻ y in anisoBox d q.1 q.2, ‖f y‖ₑ
            ≤ ∫⁻ y in anisoBox d (q.1 + 1) (anisoBoxIndex d (q.1 + 1) x), ‖f y‖ₑ :=
              lintegral_mono_set hparent_sub
          _ = (⨍⁻ y in anisoBox d (q.1 + 1) (anisoBoxIndex d (q.1 + 1) x), ‖f y‖ₑ ∂volume) *
                volume (anisoBox d (q.1 + 1) (anisoBoxIndex d (q.1 + 1) x)) := by
              rw [setLAverage_eq, ENNReal.div_mul_cancel (volume_anisoBox_pos _ _ _).ne'
                (volume_anisoBox_ne_top _ _ _)]
          _ ≤ ENNReal.ofReal t * volume (anisoBox d (q.1 + 1) (anisoBoxIndex d (q.1 + 1) x)) :=
              mul_le_mul_left hparent_le _
          _ = ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * volume (anisoBox d q.1 q.2) := by
              rw [hvol_ratio, ENNReal.ofReal_mul (by positivity)]; ring
      have hen : ‖⨍ y in anisoBox d q.1 q.2, f y‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) :=
        (havg_enorm q.1 q.2).trans havg_q
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hen
      exact hen
    · -- `x ∉ Ω`: the unit box `Q₀(x)` is disjoint from `Ω` and has average `≤ t`.
      have hdisj : Disjoint (anisoBox d 0 (anisoBoxIndex d 0 x)) Ω := by
        rw [Set.disjoint_left]
        intro y hy hyΩ
        obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hyΩ
        have hsub0 : anisoBox d 0 (anisoBoxIndex d 0 x) ⊆ anisoBox d q.1 q.2 :=
          anisoBox_subset_of_le (Nat.zero_le q.1) hy hyq
        exact hx (Set.mem_biUnion hq (hsub0 (mem_anisoBox_self d 0 x)))
      have hg₀_eq : g₀ x = ⨍ y in anisoBox d 0 (anisoBoxIndex d 0 x), f y :=
        setAverage_congr_fun (measurableSet_anisoBox d 0 _)
          (Filter.Eventually.of_forall fun y hy => hg_off y (Set.disjoint_left.mp hdisj hy))
      rw [hg₀_eq]
      have havg0 : ⨍⁻ y in anisoBox d 0 (anisoBoxIndex d 0 x), ‖f y‖ₑ ∂volume ≤
          ENNReal.ofReal t := by
        by_contra hgt
        push Not at hgt
        obtain ⟨q, hq, hsub⟩ := exists_mem_anisoCZBoxes hd hf1.2.ne ht hgt
        exact hx (Set.mem_biUnion hq (hsub (mem_anisoBox_self d 0 x)))
      have hen : ‖⨍ y in anisoBox d 0 (anisoBoxIndex d 0 x), f y‖ₑ ≤ ENNReal.ofReal t :=
        (havg_enorm 0 (anisoBoxIndex d 0 x)).trans havg0
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ht.le] at hen
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ anisoDim d := one_le_pow₀ (by norm_num)
      nlinarith
  -- `L¹` bound for `g₀`: `∫⁻ ‖g₀‖ₑ ≤ ∫⁻ ‖g‖ₑ ≤ ∫⁻ ‖f‖ₑ`.
  have hg₀_l1 : ∫⁻ x, ‖g₀ x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
    refine le_trans ?_ hg_l1
    rw [← setLIntegral_univ, ← iUnion_anisoBox d 0,
      lintegral_iUnion (measurableSet_anisoBox d 0) (pairwiseDisjoint_anisoBox d 0),
      ← setLIntegral_univ (f := fun x => ‖g x‖ₑ), ← iUnion_anisoBox d 0,
      lintegral_iUnion (measurableSet_anisoBox d 0) (pairwiseDisjoint_anisoBox d 0)]
    refine tsum_le_tsum fun m => ?_
    have hconst : ∀ x ∈ anisoBox d 0 m, ‖g₀ x‖ₑ = ‖∫ y in anisoBox d 0 m, g y‖ₑ := fun x hx => by
      rw [show g₀ x = ⨍ y in anisoBox d 0 (anisoBoxIndex d 0 x), g y from rfl,
        mem_anisoBox_iff.mp hx, setAverage_eq, Measure.real_def, volume_anisoBox, mul_zero,
        pow_zero, ENNReal.ofReal_one, ENNReal.toReal_one, inv_one, one_smul]
    rw [setLIntegral_congr_fun (measurableSet_anisoBox d 0 m) hconst, setLIntegral_const,
      volume_anisoBox, mul_zero, pow_zero, ENNReal.ofReal_one, mul_one]
    exact eNorm_integral_le_lintegral_eNorm _
  have hg₀_int : Integrable g₀ volume :=
    ⟨hg₀_meas.aestronglyMeasurable, hg₀_l1.trans_lt hf1.2⟩
  -- Agreement `E_k g₀ x = E_k f x` for all `x ∉ Ω` and all `k : ℕ`.
  have hagree : ∀ x ∉ Ω, ∀ k : ℕ, anisoDyadicAvg d k g₀ x = anisoDyadicAvg d k f x := by
    intro x hx k
    rw [anisoDyadicAvg_anisoDyadicAvg_zero (fun _ => hg_int.integrableOn)]
    let Q := anisoBox d k (anisoBoxIndex d k x)
    rw [anisoDyadicAvg_def, anisoDyadicAvg_def, setAverage_eq, setAverage_eq]
    congr 1
    -- Split `Q` into `(Q \ Ω)` and `Q ∩ Ω = ⋃_{q ∈ 𝒞, Q_q ⊆ Q} Q_q`.
    let 𝒞_Q : Set (ℕ × (Fin d → ℤ)) := {q ∈ 𝒞 | anisoBox d q.1 q.2 ⊆ Q}
    have hQΩ : Q ∩ Ω = ⋃ q ∈ 𝒞_Q, anisoBox d q.1 q.2 := by
      apply Set.Subset.antisymm
      · rintro y ⟨hyQ, hyΩ⟩
        obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hyΩ
        have hsub : anisoBox d q.1 q.2 ⊆ Q := by
          rcases le_or_gt q.1 k with hle | hgt
          · exact anisoBox_subset_of_le hle hyq hyQ
          · have hQsub : Q ⊆ anisoBox d q.1 q.2 := anisoBox_subset_of_le hgt.le hyQ hyq
            exact (hx (Set.mem_biUnion hq (hQsub (mem_anisoBox_self d k x)))).elim
        exact Set.mem_biUnion ⟨hq, hsub⟩ hyq
      · refine Set.iUnion₂_subset fun q ⟨hq, hsub⟩ =>
          Set.subset_inter hsub
            (Set.subset_biUnion_of_mem (u := fun q : ℕ × (Fin d → ℤ) => anisoBox d q.1 q.2) hq)
    have hQ_union : Q = (Q \ Ω) ∪ (Q ∩ Ω) := (Set.sdiff_union_inter Q Ω).symm
    have hdisj_Q : Disjoint (Q \ Ω) (Q ∩ Ω) := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    have hmeas1 : MeasurableSet (Q \ Ω) := (measurableSet_anisoBox d k _).diff hΩ_meas
    have hmeas2 : MeasurableSet (Q ∩ Ω) := (measurableSet_anisoBox d k _).inter hΩ_meas
    change ∫ y in Q, g y = ∫ y in Q, f y
    rw [hQ_union,
      setIntegral_union hdisj_Q hmeas2 hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hdisj_Q hmeas2 hf1.integrableOn hf1.integrableOn]
    congr 1
    · exact setIntegral_congr_fun hmeas1 fun y hy => hg_off y hy.2
    · have hdisj_CQ : Pairwise (Function.onFun Disjoint fun q : 𝒞_Q => anisoBox d q.1.1 q.1.2) :=
        fun q₁ q₂ hne =>
          pairwiseDisjoint_anisoCZBoxes d f t q₁.2.1 q₂.2.1 (Subtype.coe_ne_coe.mpr hne)
      rw [hQΩ, Set.biUnion_eq_iUnion,
        integral_iUnion (fun q : 𝒞_Q => measurableSet_anisoBox d q.1.1 q.1.2) hdisj_CQ
          hg_int.integrableOn,
        integral_iUnion (fun q : 𝒞_Q => measurableSet_anisoBox d q.1.1 q.1.2) hdisj_CQ
          hf1.integrableOn]
      refine tsum_congr fun ⟨q, hq⟩ => ?_
      rw [setIntegral_congr_fun (measurableSet_anisoBox d q.1 q.2) (hg_on_Q q hq.1),
        setIntegral_const, setAverage_eq, Measure.real_def,
        smul_smul, mul_inv_cancel₀
          (ENNReal.toReal_pos (volume_anisoBox_pos _ _ _).ne' (volume_anisoBox_ne_top _ _ _)).ne',
        one_smul]
  exact ⟨Ω, g₀, hΩ_meas, hg₀_meas, hΩ_vol, hg₀_bound, hg₀_l1,
    fun _ _ => hg₀_int.integrableOn, hagree⟩

private lemma ennreal_le_of_mul_le_mul_left {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := mul_le_mul_right h c⁻¹
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul, one_mul] at h1

private lemma mul_meas_lt_rpow_two_le {d : ℕ} {g : (Fin d → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (s : ℝ) :
    ENNReal.ofReal s ^ (2 : ℝ) * volume {x | ENNReal.ofReal s < g x} ≤ ∫⁻ x, g x ^ (2 : ℝ) := by
  have hsub : {x | ENNReal.ofReal s < g x} ⊆ {x | ENNReal.ofReal s ^ (2 : ℝ) ≤ g x ^ (2 : ℝ)} :=
    fun _ hx => ENNReal.rpow_le_rpow hx.le (by norm_num)
  exact (mul_le_mul_right (measure_mono hsub) _).trans
    (mul_meas_ge_le_lintegral₀ (hg.pow_const 2).aemeasurable _)

private lemma measurable_jump_enorm (d : ℕ) (lam : ℝ) (f : (Fin d → ℝ) → ℂ) :
    Measurable fun x => ENNReal.ofReal lam *
      ((jumpCountingFunctional Set.univ lam
        (fun k => anisoDyadicAvg d k f) x).toENNReal) ^ (1 / 2 : ℝ) :=
  ((((measurable_of_countable ENat.toENNReal).comp (measurable_jumpCountingFunctional Set.univ lam
    (fun k _ => measurable_anisoDyadicAvg d k f))).pow_const _).const_mul _)

/-- Weak-type $(1, 1)$ bound for anisotropic dyadic martingale oscillation. -/
private lemma weak_one_oscillation_anisoDyadicAvg {d : ℕ} (hd : 1 ≤ d)
    {J : ℕ} {seq : Fin (J + 1) → ℕ} (hseq : StrictMono seq)
    {f : (Fin d → ℝ) → ℂ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        volume {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
          (fun k => anisoDyadicAvg d k f) x} ≤
      ENNReal.ofReal (1 + 80 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ := by
  obtain ⟨Ω, g₀, hΩ_meas, hg₀_meas, hΩ_vol, hg₀_bd, hg₀_l1, hg₀_loc, hagree⟩ :=
    exists_anisoCZ_good hd hf_meas hf1 ht
  have hsub : {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
        (fun k => anisoDyadicAvg d k f) x} ⊆
      Ω ∪ {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
        (fun k => anisoDyadicAvg d k g₀) x} := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · right
      have heq : oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k g₀) x =
          oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x := by
        simp only [oscillationFunctional_apply, oscillationOperator_def]
        congr 1
        refine Finset.sum_congr rfl fun j _ => iSup_congr fun N => iSup_congr fun _ => ?_
        rw [hagree x hxΩ N, hagree x hxΩ (seq j.castSucc)]
      change ENNReal.ofReal t < oscillationFunctional Set.univ J seq
        (fun k => anisoDyadicAvg d k g₀) x
      rwa [heq]
  have hmeas_g₀ : Measurable (oscillationFunctional Set.univ J seq
      (fun k => anisoDyadicAvg d k g₀)) :=
    measurable_oscillationFunctional Set.univ J seq fun k => measurable_anisoDyadicAvg d k g₀
  have hcheb := mul_meas_lt_rpow_two_le hmeas_g₀ t
  have hl2 := lintegral_oscillation_anisoDyadicAvg_rpow_le_of_two_le (p := 2) le_rfl hseq
    hg₀_meas hg₀_loc
  have hconst2 : (8 * (2 : ℝ) * (1 + 2 * ((2 : ℝ) / (2 - 1)))) ^ (2 : ℝ) = (80 : ℝ) ^ 2 := by
    norm_num
  rw [hconst2] at hl2
  have hg₀_l2 : ∫⁻ x, ‖g₀ x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖f x‖ₑ := by
    calc ∫⁻ x, ‖g₀ x‖ₑ ^ (2 : ℝ)
        = ∫⁻ x, ‖g₀ x‖ₑ * ‖g₀ x‖ₑ := by
          refine lintegral_congr fun x => by rw [ENNReal.rpow_two, sq]
      _ ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ‖g₀ x‖ₑ := by
          refine lintegral_mono fun x => mul_le_mul_left ?_ _
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hg₀_bd x)
      _ = ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖g₀ x‖ₑ :=
          lintegral_const_mul _ hg₀_meas.eNorm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖f x‖ₑ :=
          mul_le_mul_right hg₀_l1 _
  have hg₀_tail : ENNReal.ofReal t *
      volume {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
        (fun k => anisoDyadicAvg d k g₀) x} ≤
      ENNReal.ofReal (80 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ := by
    have hmul : ENNReal.ofReal t * (ENNReal.ofReal t *
        volume {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
          (fun k => anisoDyadicAvg d k g₀) x}) ≤
        ENNReal.ofReal t * (ENNReal.ofReal (80 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ) := by
      calc ENNReal.ofReal t * (ENNReal.ofReal t *
              volume {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
                (fun k => anisoDyadicAvg d k g₀) x})
          = ENNReal.ofReal t ^ (2 : ℝ) *
              volume {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
                (fun k => anisoDyadicAvg d k g₀) x} := by
            rw [← mul_assoc, ← sq, ENNReal.rpow_two]
        _ ≤ ENNReal.ofReal ((80 : ℝ) ^ 2) * ∫⁻ x, ‖g₀ x‖ₑ ^ (2 : ℝ) := hcheb.trans hl2
        _ ≤ ENNReal.ofReal ((80 : ℝ) ^ 2) *
              (ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖f x‖ₑ) :=
            mul_le_mul_right hg₀_l2 _
        _ = ENNReal.ofReal t *
              (ENNReal.ofReal (80 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
    exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top hmul
  calc ENNReal.ofReal t *
          volume {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
            (fun k => anisoDyadicAvg d k f) x}
      ≤ ENNReal.ofReal t * (volume Ω + volume {x | ENNReal.ofReal t <
          oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k g₀) x}) :=
        mul_le_mul_right ((measure_mono hsub).trans (measure_union_le _ _)) _
    _ = ENNReal.ofReal t * volume Ω + ENNReal.ofReal t *
          volume {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
            (fun k => anisoDyadicAvg d k g₀) x} := mul_add _ _ _
    _ ≤ (∫⁻ x, ‖f x‖ₑ) + ENNReal.ofReal (80 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ :=
        add_le_add hΩ_vol hg₀_tail
    _ = ENNReal.ofReal (1 + 80 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

/-- Weak-type $(1, 1)$ bound for anisotropic dyadic martingale $\lambda$-jumps, uniform in
$\lambda > 0$. -/
private lemma weak_one_jump_anisoDyadicAvg {d : ℕ} (hd : 1 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) {f : (Fin d → ℝ) → ℂ}
    (hf_meas : Measurable f) (hf1 : Integrable f volume) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        volume {x | ENNReal.ofReal t < ENNReal.ofReal lam *
          ((jumpCountingFunctional Set.univ lam (fun k => anisoDyadicAvg d k f) x).toENNReal) ^
            (1 / 2 : ℝ)} ≤
      ENNReal.ofReal (1 + 20 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ := by
  obtain ⟨Ω, g₀, hΩ_meas, hg₀_meas, hΩ_vol, hg₀_bd, hg₀_l1, hg₀_loc, hagree⟩ :=
    exists_anisoCZ_good hd hf_meas hf1 ht
  let U := fun (h : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) =>
    ENNReal.ofReal lam *
      ((jumpCountingFunctional Set.univ lam (fun k => anisoDyadicAvg d k h) x).toENNReal) ^
        (1 / 2 : ℝ)
  have hsub : {x | ENNReal.ofReal t < U f x} ⊆ Ω ∪ {x | ENNReal.ofReal t < U g₀ x} := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · right
      have heq : jumpCountingFunctional Set.univ lam (fun k => anisoDyadicAvg d k g₀) x =
          jumpCountingFunctional Set.univ lam (fun k => anisoDyadicAvg d k f) x := by
        refine congrFun (jumpCountingFunctional_eq_of_eqOn fun k _ _ => hagree x hxΩ k) ()
      change ENNReal.ofReal t < U f x at hx
      change ENNReal.ofReal t < U g₀ x
      dsimp only [U] at hx ⊢
      rwa [heq]
  have hmeas_g₀ : Measurable (U g₀) := measurable_jump_enorm d lam g₀
  have hcheb := mul_meas_lt_rpow_two_le hmeas_g₀ t
  have hl2 := lintegral_jump_anisoDyadicAvg_rpow_le_of_two_le (p := 2) le_rfl hlam hg₀_meas hg₀_loc
  have hconst2 : (2 * (2 : ℝ) * (1 + 2 * ((2 : ℝ) / (2 - 1)))) ^ (2 : ℝ) = (20 : ℝ) ^ 2 := by
    norm_num
  rw [hconst2] at hl2
  have hg₀_l2 : ∫⁻ x, ‖g₀ x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖f x‖ₑ := by
    calc ∫⁻ x, ‖g₀ x‖ₑ ^ (2 : ℝ)
        = ∫⁻ x, ‖g₀ x‖ₑ * ‖g₀ x‖ₑ := lintegral_congr fun x => by rw [ENNReal.rpow_two, sq]
      _ ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ‖g₀ x‖ₑ :=
          lintegral_mono fun x => mul_le_mul_left (by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hg₀_bd x)) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖g₀ x‖ₑ :=
          lintegral_const_mul _ hg₀_meas.eNorm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖f x‖ₑ :=
          mul_le_mul_right hg₀_l1 _
  have hg₀_tail : ENNReal.ofReal t * volume {x | ENNReal.ofReal t < U g₀ x} ≤
      ENNReal.ofReal (20 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ := by
    have hmul : ENNReal.ofReal t * (ENNReal.ofReal t * volume {x | ENNReal.ofReal t < U g₀ x}) ≤
        ENNReal.ofReal t * (ENNReal.ofReal (20 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ) := by
      calc ENNReal.ofReal t * (ENNReal.ofReal t * volume {x | ENNReal.ofReal t < U g₀ x})
          = ENNReal.ofReal t ^ (2 : ℝ) * volume {x | ENNReal.ofReal t < U g₀ x} := by
            rw [← mul_assoc, ← sq, ENNReal.rpow_two]
        _ ≤ ENNReal.ofReal ((20 : ℝ) ^ 2) * ∫⁻ x, ‖g₀ x‖ₑ ^ (2 : ℝ) := hcheb.trans hl2
        _ ≤ ENNReal.ofReal ((20 : ℝ) ^ 2) *
              (ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖f x‖ₑ) :=
            mul_le_mul_right hg₀_l2 _
        _ = ENNReal.ofReal t *
              (ENNReal.ofReal (20 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
    exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top hmul
  calc ENNReal.ofReal t * volume {x | ENNReal.ofReal t < U f x}
      ≤ ENNReal.ofReal t * (volume Ω + volume {x | ENNReal.ofReal t < U g₀ x}) :=
        mul_le_mul_right ((measure_mono hsub).trans (measure_union_le _ _)) _
    _ = ENNReal.ofReal t * volume Ω + ENNReal.ofReal t * volume {x | ENNReal.ofReal t < U g₀ x} :=
        mul_add _ _ _
    _ ≤ (∫⁻ x, ‖f x‖ₑ) + ENNReal.ofReal (20 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ :=
        add_le_add hΩ_vol hg₀_tail
    _ = ENNReal.ofReal (1 + 20 ^ 2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

/-- Subadditivity of `oscillationOperator` for sequences. -/
public theorem oscillationOperator_add_le (Idx : Set ℕ) (J : ℕ) (seq : Fin (J + 1) → ℕ)
    (a b : ℕ → ℂ) :
    oscillationOperator Idx J seq (a + b) ≤
      oscillationOperator Idx J seq a + oscillationOperator Idx J seq b := by
  let u : Fin J → ℝ≥0∞ := fun j =>
    ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
      ENNReal.ofReal ‖a N - a (seq j.castSucc)‖
  let v : Fin J → ℝ≥0∞ := fun j =>
    ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
      ENNReal.ofReal ‖b N - b (seq j.castSucc)‖
  let w : Fin J → ℝ≥0∞ := fun j =>
    ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
      ENNReal.ofReal ‖(a + b) N - (a + b) (seq j.castSucc)‖
  have hsq : ∀ (c : ℕ → ℂ) (j : Fin J),
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖c N - c (seq j.castSucc)‖ ^ (2 : ℝ)) =
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖c N - c (seq j.castSucc)‖) ^ (2 : ℝ) := fun c j => by
    rw [ENNReal.iSup_rpow_of_nonneg (by norm_num)]
    refine iSup_congr fun N => ?_
    by_cases hN : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx
    · simp only [ciSup_pos hN]
    · simp [hN, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hw_le : ∀ j : Fin J, w j ≤ u j + v j := fun j => by
    refine iSup_le fun N => iSup_le fun hN => ?_
    have htri : ‖(a + b) N - (a + b) (seq j.castSucc)‖ ≤
        ‖a N - a (seq j.castSucc)‖ + ‖b N - b (seq j.castSucc)‖ := by
      calc ‖(a N + b N) - (a (seq j.castSucc) + b (seq j.castSucc))‖
          = ‖(a N - a (seq j.castSucc)) + (b N - b (seq j.castSucc))‖ := by ring_nf
        _ ≤ ‖a N - a (seq j.castSucc)‖ + ‖b N - b (seq j.castSucc)‖ := norm_add_le _ _
    calc ENNReal.ofReal ‖(a + b) N - (a + b) (seq j.castSucc)‖
        ≤ ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ +
            ENNReal.ofReal ‖b N - b (seq j.castSucc)‖ := by
          rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal htri
      _ ≤ u j + v j := add_le_add (le_iSup_of_le N (le_iSup_of_le hN le_rfl))
          (le_iSup_of_le N (le_iSup_of_le hN le_rfl))
  rw [oscillationOperator_def, oscillationOperator_def, oscillationOperator_def]
  simp_rw [hsq]
  calc (∑ j : Fin J, w j ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∑ j : Fin J, (u j + v j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ =>
          ENNReal.rpow_le_rpow (hw_le j) (by norm_num)) (by norm_num)
    _ ≤ (∑ j : Fin J, u j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑ j : Fin J, v j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.Lp_add_le Finset.univ u v one_le_two

/-- Quasi-subadditivity of the $\lambda$-jump counting function:
$N_{2\lambda}(a + b) \le N_\lambda(a) + N_\lambda(b)$. -/
public theorem jumpCountingFunction_two_mul_add_le (Idx : Set ℕ) (lam : ℝ) (a b : ℕ → ℂ) :
    jumpCountingFunction Idx (2 * lam) (a + b) ≤
      jumpCountingFunction Idx lam a + jumpCountingFunction Idx lam b := by
  classical
  rw [jumpCountingFunction_def]
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun s => iSup_le fun t => iSup_le fun hc => ?_
  let A : Finset (Fin J) := Finset.univ.filter fun j => lam < ‖a (t j) - a (s j)‖
  let B : Finset (Fin J) := Finset.univ.filter fun j => lam < ‖b (t j) - b (s j)‖
  have hcov : Finset.univ ⊆ A ∪ B := by
    intro j _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hno
    push Not at hno
    have htri : ‖(a + b) (t j) - (a + b) (s j)‖ ≤ ‖a (t j) - a (s j)‖ + ‖b (t j) - b (s j)‖ := by
      calc ‖(a (t j) + b (t j)) - (a (s j) + b (s j))‖
          = ‖(a (t j) - a (s j)) + (b (t j) - b (s j))‖ := by ring_nf
        _ ≤ ‖a (t j) - a (s j)‖ + ‖b (t j) - b (s j)‖ := norm_add_le _ _
    linarith [hc.2.2.2 j, hno.1 (Finset.mem_univ j), hno.2 (Finset.mem_univ j)]
  have hcard : J ≤ A.card + B.card := by
    have h1 : (Finset.univ : Finset (Fin J)).card ≤ (A ∪ B).card := Finset.card_le_card hcov
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (Finset.card_union_le A B)
  have hsub_chain : ∀ (S : Finset (Fin J)) (c : ℕ → ℂ),
      (∀ j ∈ S, lam < ‖c (t j) - c (s j)‖) →
      (S.card : ℕ∞) ≤ jumpCountingFunction Idx lam c := by
    intro S c hSc
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]; simp
    · let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
      let s' : Fin S.card → ℕ := fun i => s (e i).1
      let t' : Fin S.card → ℕ := fun i => t (e i).1
      rw [jumpCountingFunction_def]
      refine le_iSup_of_le S.card (le_iSup_of_le hpos (le_iSup_of_le s' (le_iSup_of_le t'
        (le_iSup_of_le ?_ le_rfl))))
      exact ⟨fun i => hc.1 (e i).1, fun i => hc.2.1 (e i).1,
        fun i₁ i₂ hlt => hc.2.2.1 (e i₁).1 (e i₂).1 (e.strictMono hlt),
        fun i => hSc (e i).1 (e i).2⟩
  calc (J : ℕ∞) ≤ ((A.card + B.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard
    _ = (A.card : ℕ∞) + (B.card : ℕ∞) := Nat.cast_add _ _
    _ ≤ jumpCountingFunction Idx lam a + jumpCountingFunction Idx lam b :=
        add_le_add (hsub_chain A a fun j hj => (Finset.mem_filter.mp hj).2)
          (hsub_chain B b fun j hj => (Finset.mem_filter.mp hj).2)

/-- Truncation split `f = f₁ + f₂` at height `t > 0` for Marcinkiewicz interpolation
(`1 < p < 2`). -/
private lemma exists_marcinkiewicz_split {d : ℕ} {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f : (Fin d → ℝ) → ℂ} (hf_meas : Measurable f)
    (hfLp : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) :
    ∃ (f₁ f₂ : (Fin d → ℝ) → ℂ),
      Measurable f₁ ∧ Measurable f₂ ∧
      Integrable f₁ volume ∧ MemLp f₂ 2 volume ∧
      (∀ k x, anisoDyadicAvg d k f x =
        anisoDyadicAvg d k f₁ x + anisoDyadicAvg d k f₂ x) ∧
      (∫⁻ x, ‖f₁ x‖ₑ = ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ)) ∧
      (∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) =
        ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  let S : Set (Fin d → ℝ) := {x | ENNReal.ofReal t < ‖f x‖ₑ}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf_meas.eNorm
  let f₁ : (Fin d → ℝ) → ℂ := S.indicator f
  let f₂ : (Fin d → ℝ) → ℂ := Sᶜ.indicator f
  have hf₁_meas : Measurable f₁ := hf_meas.indicator hS
  have hf₂_meas : Measurable f₂ := hf_meas.indicator hS.compl
  have hfLp_lt : ∫⁻ x, ‖f x‖ₑ ^ p < ⊤ := by
    have hlt := hfLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).mp hlt
  have hf₁_norm : ∫⁻ x, ‖f₁ x‖ₑ =
      ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ) := by
    simp only [one_mul, ENNReal.rpow_one]
    rw [← lintegral_indicator hS]
    exact lintegral_congr fun x => by by_cases hx : x ∈ S <;> simp [f₁, hx]
  have hf₂_norm : ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) =
      ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ) := by
    have hSc : Sᶜ = {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)} := by ext x; simp [S]
    rw [← hSc, ← lintegral_indicator hS.compl]
    exact lintegral_congr fun x => by
      by_cases hx : x ∈ Sᶜ
      · simp [f₂, hx]
      · simp [f₂, hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hf₁_int : Integrable f₁ volume := by
    refine ⟨hf₁_meas.aestronglyMeasurable, ?_⟩
    have hle : ∫⁻ x, ‖f₁ x‖ₑ ≤ ENNReal.ofReal (t ^ (1 - p)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
      calc ∫⁻ x, ‖f₁ x‖ₑ
          = ∫⁻ x in S, ‖f x‖ₑ := by simpa only [one_mul, ENNReal.rpow_one] using hf₁_norm
        _ ≤ ∫⁻ x in S, ENNReal.ofReal (t ^ (1 - p)) * ‖f x‖ₑ ^ p := by
            refine setLIntegral_mono' hS fun x hx => ?_
            have htx : ENNReal.ofReal t ≤ ‖f x‖ₑ := hx.le
            have hp1' : 0 < p - 1 := by linarith
            calc ‖f x‖ₑ = ‖f x‖ₑ ^ (1 - p) * ‖f x‖ₑ ^ p := by
                  rw [← ENNReal.rpow_add_of_add_pos eNorm_ne_top (1 - p) p (by linarith)]
                  simp
              _ ≤ ENNReal.ofReal t ^ (1 - p) * ‖f x‖ₑ ^ p := by
                  refine mul_le_mul_left ?_ _
                  rw [show (1 : ℝ) - p = -(p - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
                  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow htx hp1'.le)
              _ = ENNReal.ofReal (t ^ (1 - p)) * ‖f x‖ₑ ^ p := by
                  rw [ENNReal.ofReal_rpow_of_pos ht]
        _ = ENNReal.ofReal (t ^ (1 - p)) * ∫⁻ x in S, ‖f x‖ₑ ^ p :=
            lintegral_const_mul _ (hf_meas.eNorm.pow_const p)
        _ ≤ ENNReal.ofReal (t ^ (1 - p)) * ∫⁻ x, ‖f x‖ₑ ^ p :=
            mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfLp_lt)
  have hf₂_l2 : ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) < ⊤ := by
    have hle : ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (t ^ (2 - p)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
      have hSc : Sᶜ = {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)} := by ext x; simp [S]
      calc ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ)
          = ∫⁻ x in Sᶜ, ‖f x‖ₑ ^ (2 : ℝ) := by rw [hf₂_norm, hSc]
        _ ≤ ∫⁻ x in Sᶜ, ENNReal.ofReal (t ^ (2 - p)) * ‖f x‖ₑ ^ p := by
            refine setLIntegral_mono' hS.compl fun x hx => ?_
            have hxt : ‖f x‖ₑ ≤ ENNReal.ofReal t := not_lt.mp hx
            calc ‖f x‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ (2 - p) * ‖f x‖ₑ ^ p := by
                  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hp0.le]; ring_nf
              _ ≤ ENNReal.ofReal t ^ (2 - p) * ‖f x‖ₑ ^ p :=
                  mul_le_mul_left (ENNReal.rpow_le_rpow hxt (by linarith)) _
              _ = ENNReal.ofReal (t ^ (2 - p)) * ‖f x‖ₑ ^ p := by
                  rw [ENNReal.ofReal_rpow_of_pos ht]
        _ = ENNReal.ofReal (t ^ (2 - p)) * ∫⁻ x in Sᶜ, ‖f x‖ₑ ^ p :=
            lintegral_const_mul _ (hf_meas.eNorm.pow_const p)
        _ ≤ ENNReal.ofReal (t ^ (2 - p)) * ∫⁻ x, ‖f x‖ₑ ^ p :=
            mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfLp_lt)
  have hf₂_mem2 : MemLp f₂ 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf₂_meas.aestronglyMeasurable]
    simpa using ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf₂_l2.ne
  have hf_eq : f = f₁ + f₂ := funext fun x => by by_cases hx : x ∈ S <;> simp [f₁, f₂, hx]
  have havg_add : ∀ k x, anisoDyadicAvg d k f x =
      anisoDyadicAvg d k f₁ x + anisoDyadicAvg d k f₂ x := fun k x => by
    rw [hf_eq]
    exact anisoDyadicAvg_add (fun _ => hf₁_int.integrableOn)
      (fun m => integrableOn_anisoBox_of_memLp m one_le_two hf₂_mem2) x
  exact ⟨f₁, f₂, hf₁_meas, hf₂_meas, hf₁_int, hf₂_mem2, havg_add, hf₁_norm, hf₂_norm⟩

/-- Marcinkiewicz interpolation ($1 < p < 2$) for anisotropic dyadic oscillation. -/
private lemma lintegral_oscillation_anisoDyadicAvg_rpow_le_of_lt_two {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {J : ℕ} {seq : Fin (J + 1) → ℕ} (hseq : StrictMono seq)
    {f : (Fin d → ℝ) → ℂ} (hf_meas : Measurable f)
    (hfLp : MemLp f (ENNReal.ofReal p) volume) :
    let A₀ : ℝ := 2 * (1 + 80 ^ 2 * (2 : ℝ) ^ anisoDim d)
    let A₁ : ℝ := 4 * (80 : ℝ) ^ 2
    ∫⁻ x, oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x ^ p ≤
      ENNReal.ofReal (p / (p - 1) * A₀ + p / (2 - p) * A₁) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  intro A₀ A₁
  have hp0 : 0 < p := by linarith
  have hmeas_u : Measurable (oscillationFunctional Set.univ J seq
      (fun k => anisoDyadicAvg d k f)) :=
    measurable_oscillationFunctional Set.univ J seq fun k => measurable_anisoDyadicAvg d k f
  have hsplit : ∀ t : ℝ, 0 < t →
      volume {x | ENNReal.ofReal t <
          oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x} ≤
        (ENNReal.ofReal A₀ * ENNReal.ofReal (t ^ (-(1 : ℝ))) *
            ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ)) +
          ENNReal.ofReal A₁ * ENNReal.ofReal (t ^ (-(2 : ℝ))) *
            ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ) := by
    intro t ht
    obtain ⟨f₁, f₂, hf₁_meas, hf₂_meas, hf₁_int, hf₂_mem2, havg_add, hf₁_norm, hf₂_norm⟩ :=
      exists_marcinkiewicz_split hp1 hp2 hf_meas hfLp ht
    have hsub : {x | ENNReal.ofReal t < oscillationFunctional Set.univ J seq
          (fun k => anisoDyadicAvg d k f) x} ⊆
        {x | ENNReal.ofReal (t / 2) < oscillationFunctional Set.univ J seq
          (fun k => anisoDyadicAvg d k f₁) x} ∪
        {x | ENNReal.ofReal (t / 2) < oscillationFunctional Set.univ J seq
          (fun k => anisoDyadicAvg d k f₂) x} := by
      intro x hx
      by_contra hno
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hno hx
      have htri : oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x ≤
          oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f₁) x +
          oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f₂) x := by
        simp only [oscillationFunctional_apply]
        have hfun_eq : (fun k => anisoDyadicAvg d k f x) =
            (fun k => anisoDyadicAvg d k f₁ x) + (fun k => anisoDyadicAvg d k f₂ x) :=
          funext fun k => havg_add k x
        rw [hfun_eq]
        exact oscillationOperator_add_le Set.univ J seq _ _
      have hle : oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x ≤
          ENNReal.ofReal t := by
        calc _ ≤ oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f₁) x +
                oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f₂) x := htri
          _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add hno.1 hno.2
          _ = ENNReal.ofReal t := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      exact (not_le_of_gt hx) hle
    have hw1 : volume {x | ENNReal.ofReal (t / 2) < oscillationFunctional Set.univ J seq
          (fun k => anisoDyadicAvg d k f₁) x} ≤
        ENNReal.ofReal A₀ * ENNReal.ofReal (t ^ (-(1 : ℝ))) *
          ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ) := by
      have h1 := weak_one_oscillation_anisoDyadicAvg hd hseq hf₁_meas hf₁_int (half_pos ht)
      rw [hf₁_norm] at h1
      have hmul : ENNReal.ofReal (t / 2) * volume {x | ENNReal.ofReal (t / 2) <
            oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f₁) x} ≤
          ENNReal.ofReal (t / 2) * (ENNReal.ofReal A₀ * ENNReal.ofReal (t ^ (-(1 : ℝ))) *
            ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ)) := by
        refine h1.trans_eq ?_
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [A₀]; rw [Real.rpow_neg_one]; field_simp [ht.ne']
      exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (half_pos ht)).ne'
        ENNReal.ofReal_ne_top hmul
    have hw2 : volume {x | ENNReal.ofReal (t / 2) < oscillationFunctional Set.univ J seq
          (fun k => anisoDyadicAvg d k f₂) x} ≤
        ENNReal.ofReal A₁ * ENNReal.ofReal (t ^ (-(2 : ℝ))) *
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ) := by
      have hmeas2 := measurable_oscillationFunctional Set.univ J seq
        (fun k => measurable_anisoDyadicAvg d k f₂)
      have hcheb := mul_meas_lt_rpow_two_le hmeas2 (t / 2)
      have hl2 := lintegral_oscillation_anisoDyadicAvg_rpow_le_of_two_le (p := 2) le_rfl hseq
        hf₂_meas (fun _ m => integrableOn_anisoBox_of_memLp m one_le_two hf₂_mem2)
      have hconst2 : (8 * (2 : ℝ) * (1 + 2 * ((2 : ℝ) / (2 - 1)))) ^ (2 : ℝ) = (80 : ℝ) ^ 2 := by
        norm_num
      rw [hconst2, hf₂_norm] at hl2
      have hmul : ENNReal.ofReal ((t / 2) ^ (2 : ℝ)) *
          volume {x | ENNReal.ofReal (t / 2) < oscillationFunctional Set.univ J seq
            (fun k => anisoDyadicAvg d k f₂) x} ≤
          ENNReal.ofReal ((t / 2) ^ (2 : ℝ)) *
            (ENNReal.ofReal A₁ * ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_pos (half_pos ht)]
        refine (hcheb.trans hl2).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (half_pos ht), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [A₁]; rw [Real.rpow_neg ht.le, Real.rpow_two, Real.rpow_two]
        field_simp [ht.ne']; ring
      exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top hmul
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add hw1 hw2)
  have hmarc := TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le
    (μ := volume) (ν := volume) (f := fun x => ‖f x‖ₑ)
    (u := oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f))
    (p₀ := 1) (p := p) (p₁ := 2) (c := 1)
    (A₀ := ENNReal.ofReal A₀) (A₁ := ENNReal.ofReal A₁)
    hf_meas.eNorm.aemeasurable hmeas_u.aemeasurable zero_lt_one hp1 hp2 one_pos hsplit
  simp only [Real.one_rpow, mul_one] at hmarc
  refine hmarc.trans_eq ?_
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Marcinkiewicz interpolation ($1 < p < 2$) for anisotropic dyadic $\lambda$-jumps, uniform in
$\lambda > 0$. -/
private lemma lintegral_jump_anisoDyadicAvg_rpow_le_of_lt_two {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {lam : ℝ} (hlam : 0 < lam)
    {f : (Fin d → ℝ) → ℂ} (hf_meas : Measurable f)
    (hfLp : MemLp f (ENNReal.ofReal p) volume) :
    let A₀ : ℝ := 4 * (1 + 20 ^ 2 * (2 : ℝ) ^ anisoDim d)
    let A₁ : ℝ := 16 * (20 : ℝ) ^ 2
    ∫⁻ x, (ENNReal.ofReal lam *
        ((jumpCountingFunctional Set.univ lam
          (fun k => anisoDyadicAvg d k f) x).toENNReal) ^ (1 / 2 : ℝ)) ^ p ≤
      ENNReal.ofReal (p / (p - 1) * A₀ + p / (2 - p) * A₁) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  intro A₀ A₁
  have hp0 : 0 < p := by linarith
  let U := fun (μ : ℝ) (h : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) =>
    ENNReal.ofReal μ *
      ((jumpCountingFunctional Set.univ μ (fun k => anisoDyadicAvg d k h) x).toENNReal) ^
        (1 / 2 : ℝ)
  have hmeas_u : Measurable (U lam f) := measurable_jump_enorm d lam f
  have hsplit : ∀ t : ℝ, 0 < t →
      volume {x | ENNReal.ofReal t < U lam f x} ≤
        (ENNReal.ofReal A₀ * ENNReal.ofReal (t ^ (-(1 : ℝ))) *
            ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ)) +
          ENNReal.ofReal A₁ * ENNReal.ofReal (t ^ (-(2 : ℝ))) *
            ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ) := by
    intro t ht
    obtain ⟨f₁, f₂, hf₁_meas, hf₂_meas, hf₁_int, hf₂_mem2, havg_add, hf₁_norm, hf₂_norm⟩ :=
      exists_marcinkiewicz_split hp1 hp2 hf_meas hfLp ht
    have hsqrt_add : ∀ a b : ℝ≥0∞, (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
      intro a b
      have hsq : ((a + b) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
          (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.rpow_two]
        calc a + b = (a ^ (1 / 2 : ℝ)) ^ 2 + (b ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
                show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
          _ ≤ (a ^ (1 / 2 : ℝ)) ^ 2 + (b ^ (1 / 2 : ℝ)) ^ 2 +
                2 * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := le_self_add
          _ = (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ 2 := by ring
      calc (a + b) ^ (1 / 2 : ℝ)
          = (((a + b) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
        _ ≤ ((a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsq (by norm_num)
        _ = a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul]; norm_num
    have hqsub : ∀ x, U lam f x ≤ 2 * U (lam / 2) f₁ x + 2 * U (lam / 2) f₂ x := by
      intro x
      have hfun_eq : (fun k => anisoDyadicAvg d k f x) =
          (fun k => anisoDyadicAvg d k f₁ x) + (fun k => anisoDyadicAvg d k f₂ x) :=
        funext fun k => havg_add k x
      have hN := jumpCountingFunction_two_mul_add_le Set.univ (lam / 2)
        (fun k => anisoDyadicAvg d k f₁ x) (fun k => anisoDyadicAvg d k f₂ x)
      rw [show 2 * (lam / 2) = lam by ring] at hN
      have hlam2 : ENNReal.ofReal lam = 2 * ENNReal.ofReal (lam / 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two]; ring_nf
      dsimp only [U]
      rw [jumpCountingFunctional_apply, hfun_eq, hlam2]
      calc 2 * ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ lam ((fun k => anisoDyadicAvg d k f₁ x) +
                (fun k => anisoDyadicAvg d k f₂ x))).toENNReal) ^ (1 / 2 : ℝ)
          ≤ 2 * ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ (lam / 2)
                  (fun k => anisoDyadicAvg d k f₁ x)).toENNReal +
                (jumpCountingFunction Set.univ (lam / 2)
                  (fun k => anisoDyadicAvg d k f₂ x)).toENNReal) ^ (1 / 2 : ℝ) := by
            gcongr; rw [← ENat.toENNReal_add]; exact ENat.toENNReal_mono hN
        _ ≤ 2 * ENNReal.ofReal (lam / 2) *
              (((jumpCountingFunction Set.univ (lam / 2)
                  (fun k => anisoDyadicAvg d k f₁ x)).toENNReal) ^ (1 / 2 : ℝ) +
                ((jumpCountingFunction Set.univ (lam / 2)
                  (fun k => anisoDyadicAvg d k f₂ x)).toENNReal) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_right (hsqrt_add _ _) _
        _ = 2 * (ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunctional Set.univ (lam / 2)
                  (fun k => anisoDyadicAvg d k f₁) x).toENNReal) ^ (1 / 2 : ℝ)) +
            2 * (ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunctional Set.univ (lam / 2)
                  (fun k => anisoDyadicAvg d k f₂) x).toENNReal) ^ (1 / 2 : ℝ)) := by
            simp only [jumpCountingFunctional_apply]; ring
    have hsub : {x | ENNReal.ofReal t < U lam f x} ⊆
        {x | ENNReal.ofReal (t / 4) < U (lam / 2) f₁ x} ∪
        {x | ENNReal.ofReal (t / 4) < U (lam / 2) f₂ x} := by
      intro x hx
      by_contra hno
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hno hx
      have hle : U lam f x ≤ ENNReal.ofReal t := by
        calc U lam f x ≤ 2 * U (lam / 2) f₁ x + 2 * U (lam / 2) f₂ x := hqsub x
          _ ≤ 2 * ENNReal.ofReal (t / 4) + 2 * ENNReal.ofReal (t / 4) :=
              add_le_add (mul_le_mul_right hno.1 _) (mul_le_mul_right hno.2 _)
          _ = ENNReal.ofReal t := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              ring_nf
      exact (not_le_of_gt hx) hle
    have hw1 : volume {x | ENNReal.ofReal (t / 4) < U (lam / 2) f₁ x} ≤
        ENNReal.ofReal A₀ * ENNReal.ofReal (t ^ (-(1 : ℝ))) *
          ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ) := by
      have h1 := weak_one_jump_anisoDyadicAvg hd (half_pos hlam) hf₁_meas hf₁_int
        (by positivity : 0 < t / 4)
      rw [hf₁_norm] at h1
      have hmul : ENNReal.ofReal (t / 4) * volume {x | ENNReal.ofReal (t / 4) < U (lam / 2) f₁ x} ≤
          ENNReal.ofReal (t / 4) * (ENNReal.ofReal A₀ * ENNReal.ofReal (t ^ (-(1 : ℝ))) *
            ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ)) := by
        refine h1.trans_eq ?_
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [A₀]; rw [Real.rpow_neg_one]; field_simp [ht.ne']
      exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top hmul
    have hw2 : volume {x | ENNReal.ofReal (t / 4) < U (lam / 2) f₂ x} ≤
        ENNReal.ofReal A₁ * ENNReal.ofReal (t ^ (-(2 : ℝ))) *
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ) := by
      have hmeas2 : Measurable (U (lam / 2) f₂) := measurable_jump_enorm d (lam / 2) f₂
      have hcheb := mul_meas_lt_rpow_two_le hmeas2 (t / 4)
      have hl2 := lintegral_jump_anisoDyadicAvg_rpow_le_of_two_le (p := 2) le_rfl (half_pos hlam)
        hf₂_meas (fun _ m => integrableOn_anisoBox_of_memLp m one_le_two hf₂_mem2)
      have hconst2 : (2 * (2 : ℝ) * (1 + 2 * ((2 : ℝ) / (2 - 1)))) ^ (2 : ℝ) = (20 : ℝ) ^ 2 := by
        norm_num
      rw [hconst2, hf₂_norm] at hl2
      have hmul : ENNReal.ofReal ((t / 4) ^ (2 : ℝ)) *
          volume {x | ENNReal.ofReal (t / 4) < U (lam / 2) f₂ x} ≤
          ENNReal.ofReal ((t / 4) ^ (2 : ℝ)) *
            (ENNReal.ofReal A₁ * ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
        refine (hcheb.trans hl2).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [A₁]; rw [Real.rpow_neg ht.le, Real.rpow_two, Real.rpow_two]
        field_simp [ht.ne']; ring
      exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top hmul
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add hw1 hw2)
  have hmarc := TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le
    (μ := volume) (ν := volume) (f := fun x => ‖f x‖ₑ) (u := U lam f)
    (p₀ := 1) (p := p) (p₁ := 2) (c := 1)
    (A₀ := ENNReal.ofReal A₀) (A₁ := ENNReal.ofReal A₁)
    hf_meas.eNorm.aemeasurable hmeas_u.aemeasurable zero_lt_one hp1 hp2 one_pos hsplit
  simp only [Real.one_rpow, mul_one] at hmarc
  refine hmarc.trans_eq ?_
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

end AnisoCZ

/-! ### 4. Main Anisotropic Dyadic Martingale Oscillation and $\lambda$-Jump Theorem -/

public section

/-- Uniform $L^p(\mathbb{R}^d)$ oscillation, $\lambda$-jump, and maximal bounds for the
anisotropic dyadic conditional expectations $(E_k f)_{k \in \mathbb{N}}$, for all
$1 < p < \infty$ and $d \ge 1$. -/
theorem exists_anisoDyadicAvg_oscillation_jump_le
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ≥0, ∀ (f : (Fin d → ℝ) → ℂ), Measurable f → MemLp f p volume →
      (∀ (J : ℕ) (seq : Fin (J + 1) → ℕ), StrictMono seq →
        eLpNorm (oscillationFunctional Set.univ J seq (fun k ↦ anisoDyadicAvg d k f)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm f p volume) ∧
      (∀ (lam : ℝ), 0 < lam →
        eLpNorm (fun x ↦ ENNReal.ofReal lam *
          ((jumpCountingFunctional Set.univ lam
            (fun k ↦ anisoDyadicAvg d k f) x).toENNReal) ^ (1 / 2 : ℝ)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm f p volume) ∧
      eLpNorm (maximalSupFunctional Set.univ (fun k ↦ anisoDyadicAvg d k f)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set pr : ℝ := p.toReal
  have hpr1 : 1 < pr := by
    simpa [pr] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < pr := by linarith
  have hp_eq : p = ENNReal.ofReal pr := (ENNReal.ofReal_toReal hpt).symm
  have hto_eLp : ∀ (u : (Fin d → ℝ) → ℝ≥0∞) (K : ℝ), 0 ≤ K → Measurable u →
      ∀ (f : (Fin d → ℝ) → ℂ), Measurable f →
        (∫⁻ x, u x ^ pr ≤ ENNReal.ofReal K * ∫⁻ x, ‖f x‖ₑ ^ pr) →
        eLpNorm u p volume ≤ ENNReal.ofReal (K ^ (1 / pr)) * eLpNorm f p volume := by
    intro u K hK hu f hf hle
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hu.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable,
      ← ENNReal.ofReal_rpow_of_nonneg (x := K) (p := 1 / pr) hK (by positivity),
      show p.toReal = pr from rfl,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow (by simpa only [eNorm_eq_self] using hle) (by positivity)
  rcases le_or_gt 2 pr with hge2 | hlt2
  · let C_r : ℝ := 8 * pr * (1 + 2 * (pr / (pr - 1)))
    have hCr_nn : 0 ≤ C_r := by dsimp [C_r]; positivity
    let Cnn : ℝ≥0 := ⟨C_r, hCr_nn⟩
    refine ⟨Cnn, fun f hf_meas hfLp => ?_⟩
    have hfloc : ∀ K m, IntegrableOn f (anisoBox d K m) volume :=
      fun _ m => integrableOn_anisoBox_of_memLp m hp.le hfLp
    refine ⟨fun J seq hseq => ?_, fun lam hlam => ?_, ?_⟩
    · have hmeas := measurable_oscillationFunctional Set.univ J seq
        (fun k => measurable_anisoDyadicAvg d k f)
      have hbase := lintegral_oscillation_anisoDyadicAvg_rpow_le_of_two_le hge2 hseq hf_meas hfloc
      have h1 := hto_eLp _ (C_r ^ pr) (by positivity) hmeas f hf_meas hbase
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hpr0.ne', Real.rpow_one] at h1
      exact h1.trans (mul_le_mul_left (by rw [← ENNReal.ofReal_coe_nnreal]; exact le_rfl) _)
    · have hmeas := measurable_jump_enorm d lam f
      have hbase := lintegral_jump_anisoDyadicAvg_rpow_le_of_two_le hge2 hlam hf_meas hfloc
      have hC_le : 2 * pr * (1 + 2 * (pr / (pr - 1))) ≤ C_r := by
        dsimp [C_r]; nlinarith [div_nonneg hpr0.le (sub_pos.mpr hpr1).le]
      have h1 := hto_eLp _ ((2 * pr * (1 + 2 * (pr / (pr - 1)))) ^ pr) (by positivity)
        hmeas f hf_meas hbase
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hpr0.ne', Real.rpow_one] at h1
      exact h1.trans (mul_le_mul_left (by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hC_le) _)
    · have hmeas := measurable_maximalSupFunctional Set.univ
        (fun k _ => measurable_anisoDyadicAvg d k f)
      have hbase := lintegral_maximalSup_anisoDyadicAvg_rpow_le hpr1 hf_meas hfloc
      have hC_le : pr / (pr - 1) ≤ C_r := by
        dsimp [C_r]; nlinarith [div_nonneg hpr0.le (sub_pos.mpr hpr1).le]
      have h1 := hto_eLp _ ((pr / (pr - 1)) ^ pr) (by positivity) hmeas f hf_meas hbase
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hpr0.ne', Real.rpow_one] at h1
      exact h1.trans (mul_le_mul_left (by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hC_le) _)
  · let K₁ : ℝ := pr / (pr - 1) * (2 * (1 + 80 ^ 2 * (2 : ℝ) ^ anisoDim d)) +
        pr / (2 - pr) * (4 * (80 : ℝ) ^ 2)
    let K₂ : ℝ := pr / (pr - 1) * (4 * (1 + 20 ^ 2 * (2 : ℝ) ^ anisoDim d)) +
        pr / (2 - pr) * (16 * (20 : ℝ) ^ 2)
    let C_r : ℝ := max (max (K₁ ^ (1 / pr)) (K₂ ^ (1 / pr))) (pr / (pr - 1))
    have hK₁0 : 0 ≤ K₁ := by dsimp [K₁]; positivity
    have hK₂0 : 0 ≤ K₂ := by dsimp [K₂]; positivity
    have hCr_nn : 0 ≤ C_r := le_trans (by positivity) (le_max_right _ _)
    let Cnn : ℝ≥0 := ⟨C_r, hCr_nn⟩
    refine ⟨Cnn, fun f hf_meas hfLp => ?_⟩
    have hfLp' : MemLp f (ENNReal.ofReal pr) volume := hp_eq ▸ hfLp
    have hfloc : ∀ K m, IntegrableOn f (anisoBox d K m) volume :=
      fun _ m => integrableOn_anisoBox_of_memLp m hp.le hfLp
    refine ⟨fun J seq hseq => ?_, fun lam hlam => ?_, ?_⟩
    · have hmeas := measurable_oscillationFunctional Set.univ J seq
        (fun k => measurable_anisoDyadicAvg d k f)
      have hbase := lintegral_oscillation_anisoDyadicAvg_rpow_le_of_lt_two hd hpr1 hlt2
        hseq hf_meas hfLp'
      have h1 := hto_eLp _ K₁ hK₁0 hmeas f hf_meas hbase
      exact h1.trans (mul_le_mul_left (by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _))) _)
    · have hmeas := measurable_jump_enorm d lam f
      have hbase := lintegral_jump_anisoDyadicAvg_rpow_le_of_lt_two hd hpr1 hlt2
        hlam hf_meas hfLp'
      have h1 := hto_eLp _ K₂ hK₂0 hmeas f hf_meas hbase
      exact h1.trans (mul_le_mul_left (by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_left _ _))) _)
    · have hmeas := measurable_maximalSupFunctional Set.univ
        (fun k _ => measurable_anisoDyadicAvg d k f)
      have hbase := lintegral_maximalSup_anisoDyadicAvg_rpow_le hpr1 hf_meas hfloc
      have h1 := hto_eLp _ ((pr / (pr - 1)) ^ pr) (by positivity) hmeas f hf_meas hbase
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hpr0.ne', Real.rpow_one] at h1
      exact h1.trans (mul_le_mul_left (by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

end

end MeasureTheory.ContinuousPolyVar
