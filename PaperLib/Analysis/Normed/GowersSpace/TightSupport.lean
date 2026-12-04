module

public import PaperLib.Analysis.Normed.GowersSpace.SpecialSeq

import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonTightness
import TauCeti.Analysis.Normed.Module.Bases.Perturbation.Ambient

/-!
# Disjoint Step-Generator Contradiction and Tightness by Support of `gowersBasis`

This module establishes the master disjoint step-generator contradiction and proves that the
canonical normalized unconditional Schauder basis `gowersBasis 𝕜` of `GowersSpace 𝕜` is tight by
support:

1. **Master disjoint step-generator contradiction**
   (`PaperLib.GowersTight.not_exists_disjoint_stepGenerator`): no bounded linear operator
   `T : Y →L[𝕜] GowersSpace 𝕜` from a submodule `Y ≤ GowersSpace 𝕜` can map normalized `ℓ₁^N`-block
   averages `v` onto vectors normed uniformly (`≥ c₀ > 0`) by valid functionals `φ` supported
   disjointly from `v` on successive intervals.
2. **Tail-vanishing block combinations and gliding-hump extraction**
   (`PaperLib.GowersTight.exists_tail_vanishing_combination`,
   `PaperLib.GowersTight.exists_tail_coordProj_lt`,
   `PaperLib.GowersTight.gliding_gowers_block_step`): finite-codimensional kernel extraction
   killing initial coordinates `< p₀` of `L u`, tail coordinate decay, and support-preserving block
   perturbation in infinite-dimensional subspaces.
3. **Tightness by support of `gowersBasis 𝕜`**
   (`PaperLib.GowersTight.isTightBySupport_gowersBasis`): disjoint coordinate subspaces
   `(gowersBasis 𝕜).basisSpan A` and `(gowersBasis 𝕜).basisSpan B` are totally incomparable.

## Main results

- `PaperLib.GowersTight.not_exists_disjoint_stepGenerator`: master contradiction ruling out
  disjointly supported step-generators for bounded linear operators on `GowersSpace 𝕜`.
- `PaperLib.GowersTight.exists_tail_vanishing_combination`,
  `PaperLib.GowersTight.exists_tail_coordProj_lt`,
  `PaperLib.GowersTight.gliding_gowers_block_step`: finite-codimensional tail vanishing and
  gliding-hump block perturbation.
- `PaperLib.GowersTight.isTightBySupport_gowersBasis`: tightness by support of `gowersBasis 𝕜`.

## References

* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523–530, doi:10.1112/blms/26.6.523.
-/

public section

noncomputable section

open Finset Filter Function Metric Set Topology
open scoped BigOperators

open NormedSpace

namespace PaperLib.GowersTight

section TightSupportProofs

/-! ### Section 1: Master Disjoint Step-Generator Contradiction -/

private theorem two_pow_200_le_of_mem_jSet {M : ℕ} (hM : M ∈ JSet) : 2 ^ 200 ≤ M := by
  rcases mem_jSet_iff.mp hM with hinit | hstep
  · obtain ⟨a, rfl⟩ := mem_jInit_iff.mp hinit
    exact two_pow_200_le_lacunarySeq (3 * a + 1)
  · obtain ⟨a, rfl⟩ := mem_jStep_iff.mp hstep
    exact two_pow_200_le_lacunarySeq (3 * a + 2)

private theorem exists_nat_weight_ge (M prev : ℕ) (B : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ M ≤ N ∧ prev < N ∧ B ≤ schlumprechtWeight N := by
  let k : ℕ := Nat.ceil (max B 0) + 1
  let N : ℕ := max (max 1 M) (max (prev + 1) (2 ^ k))
  have h1 : 1 ≤ N := le_trans (le_max_left 1 M) (le_max_left _ _)
  have hM : M ≤ N := le_trans (le_max_right 1 M) (le_max_left _ _)
  have hprev : prev < N :=
    lt_of_lt_of_le (Nat.lt_succ_self prev)
      (le_trans (le_max_left (prev + 1) (2 ^ k)) (le_max_right _ _))
  have h2k : 2 ^ k ≤ N := le_trans (le_max_right (prev + 1) (2 ^ k)) (le_max_right _ _)
  have hB_le : B ≤ schlumprechtWeight N := by
    have hceil : B ≤ (k : ℝ) := by
      have h0 : B ≤ max B 0 := le_max_left B 0
      have hc : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
      have hk_cast : (k : ℝ) = (Nat.ceil (max B 0) : ℝ) + 1 := by
        dsimp [k]
        push_cast
        rfl
      linarith
    exact hceil.trans
      ((lt_schlumprechtWeight_two_pow k).le.trans (schlumprechtWeight_mono h2k))
  exact ⟨N, h1, hM, hprev, hB_le⟩

private theorem norm_boolSign_scalar {𝕜 : Type*} [RCLike 𝕜] (b : Bool) :
    ‖(if b then (1 : 𝕜) else -1)‖ = 1 := by
  cases b
  · simp
  · simp

private theorem exists_ris_block_step {𝕜 : Type*} [RCLike 𝕜]
    {Y : Submodule 𝕜 (GowersSpace 𝕜)} {T : Y →L[𝕜] GowersSpace 𝕜} {c₀ : ℝ}
    (hstep : ∀ (p₀ N : ℕ), 1 ≤ N →
      ∃ (p q r_end : ℕ) (v : Y) (φ : PreFunc),
        (p₀ ≤ p ∧ p ≤ q ∧ q ≤ r_end) ∧
        (IsL1Avg N (v : GowersSpace 𝕜) ∧ IsValidFunc φ ∧ suppFunc φ ⊆ Finset.Icc p r_end) ∧
        ((∀ n : ℕ, n ∉ Finset.Icc p q → seqVal (v : GowersSpace 𝕜) n = 0) ∧
          (∀ n ∈ suppFunc φ, seqVal (v : GowersSpace 𝕜) n = 0) ∧
          c₀ ≤ pairFunc φ (T v)))
    {M : ℕ} (hM : M ∈ JSet) (P₀ : ℕ) {L_prev : ℝ} :
    ∃ (P Q R_end : ℕ) (u_Y : Y) (g : PreFunc),
      (P₀ ≤ P ∧ P ≤ Q ∧ Q ≤ R_end) ∧
      (IsValidFunc g ∧ IsAvgRoot M g ∧ suppFunc g ⊆ Finset.Icc P R_end ∧ c₀ ≤ pairFunc g (T u_Y)) ∧
      (∃ (N_ris p_ris q_ris : Fin M → ℕ) (v_ris : Fin M → GowersSpace 𝕜),
        IsRIS N_ris p_ris q_ris v_ris ∧
        (u_Y : GowersSpace 𝕜) = exactPairVec v_ris ∧
        (∀ (r : Fin M) (n : ℕ), n ∉ Finset.Icc P Q → seqVal (v_ris r) n = 0) ∧
        (∀ r : Fin M, L_prev ^ (2 : ℕ) ≤ schlumprechtWeight (N_ris r)) ∧
        (∀ (r : Fin M) (n : ℕ), n ∈ suppFunc g → seqVal (v_ris r) n = 0)) := by
  classical
  have hM200 : 2 ^ 200 ≤ M := two_pow_200_le_of_mem_jSet hM
  have hM2 : 2 ≤ M := le_trans (by norm_num) hM200
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfM_pos : 0 < schlumprechtWeight M := schlumprechtWeight_pos hM1
  let nextInner (p_min prevN : ℕ) (acc : ℝ) :
      ℕ × ℕ × ℕ × ℕ × Y × PreFunc :=
    let hN := exists_nat_weight_ge M prevN (max (L_prev ^ (2 : ℕ)) (acc ^ (2 : ℕ)))
    let N_r := hN.choose
    let hN1 : 1 ≤ N_r := hN.choose_spec.1
    let hs := hstep p_min N_r hN1
    let p_r := hs.choose
    let q_r := hs.choose_spec.choose
    let rend_r := hs.choose_spec.choose_spec.choose
    let v_r := hs.choose_spec.choose_spec.choose_spec.choose
    let φ_r := hs.choose_spec.choose_spec.choose_spec.choose_spec.choose
    (N_r, p_r, q_r, rend_r, v_r, φ_r)
  let recState : ℕ → (ℕ × ℕ × ℝ) :=
    Nat.rec (P₀, 0, 0) fun _ st ↦
      let cur := nextInner st.1 st.2.1 st.2.2
      (cur.2.2.2.1 + 1, cur.1,
        st.2.2 + ∑ n ∈ Finset.Icc cur.2.1 cur.2.2.1, ‖seqVal (cur.2.2.2.2.1 : GowersSpace 𝕜) n‖)
  let item (r : ℕ) := nextInner (recState r).1 (recState r).2.1 (recState r).2.2
  let N_seq (r : ℕ) : ℕ := (item r).1
  let p_seq (r : ℕ) : ℕ := (item r).2.1
  let q_seq (r : ℕ) : ℕ := (item r).2.2.1
  let rend_seq (r : ℕ) : ℕ := (item r).2.2.2.1
  let vY_seq (r : ℕ) : Y := (item r).2.2.2.2.1
  let φ_seq (r : ℕ) : PreFunc := (item r).2.2.2.2.2
  have hN_spec (r : ℕ) :
      1 ≤ N_seq r ∧ M ≤ N_seq r ∧ (recState r).2.1 < N_seq r ∧
        max (L_prev ^ (2 : ℕ)) (((recState r).2.2) ^ (2 : ℕ)) ≤ schlumprechtWeight (N_seq r) :=
    (exists_nat_weight_ge M (recState r).2.1
      (max (L_prev ^ (2 : ℕ)) (((recState r).2.2) ^ (2 : ℕ)))).choose_spec
  have hitem_spec (r : ℕ) :=
    let hs := hstep (recState r).1 (N_seq r) (hN_spec r).1
    hs.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hp_ge (r : ℕ) : (recState r).1 ≤ p_seq r := (hitem_spec r).1.1
  have hpq_seq (r : ℕ) : p_seq r ≤ q_seq r := (hitem_spec r).1.2.1
  have hqrend_seq (r : ℕ) : q_seq r ≤ rend_seq r := (hitem_spec r).1.2.2
  have hsucc_rend (r : ℕ) : rend_seq r < p_seq (r + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (hp_ge (r + 1))
  have hsucc_N (r : ℕ) : N_seq r < N_seq (r + 1) := (hN_spec (r + 1)).2.2.1
  have hp_mono : StrictMono p_seq :=
    strictMono_nat_of_lt_succ fun r ↦
      lt_of_le_of_lt (hpq_seq r) (lt_of_le_of_lt (hqrend_seq r) (hsucc_rend r))
  have hrend_mono : StrictMono rend_seq :=
    strictMono_nat_of_lt_succ fun r ↦
      lt_of_lt_of_le (hsucc_rend r) (le_trans (hpq_seq (r + 1)) (hqrend_seq (r + 1)))
  have hN_mono : StrictMono N_seq := strictMono_nat_of_lt_succ hsucc_N
  have hacc_eq : ∀ r : ℕ, (recState r).2.2 =
      ∑ s ∈ Finset.range r,
        ∑ n ∈ Finset.Icc (p_seq s) (q_seq s), ‖seqVal (vY_seq s : GowersSpace 𝕜) n‖ := by
    intro r
    induction r with
    | zero => simp [recState]
    | succ m ih =>
      change (recState m).2.2 +
        ∑ n ∈ Finset.Icc (p_seq m) (q_seq m), ‖seqVal (vY_seq m : GowersSpace 𝕜) n‖ = _
      rw [Finset.sum_range_succ, ih]
  let N_ris : Fin M → ℕ := fun r ↦ N_seq r.1
  let p_ris : Fin M → ℕ := fun r ↦ p_seq r.1
  let q_ris : Fin M → ℕ := fun r ↦ q_seq r.1
  let cs : Fin M → PreFunc := fun r ↦ φ_seq r.1
  obtain ⟨η, hη⟩ := exists_signs_sum_pairFunc_ge cs (fun r : Fin M ↦ T (vY_seq r.1))
  let sgn : Fin M → 𝕜 := fun r ↦ if η r then 1 else -1
  let v_ris : Fin M → GowersSpace 𝕜 := fun r ↦ sgn r • (vY_seq r.1 : GowersSpace 𝕜)
  let u_Y : Y :=
    algebraMap ℝ 𝕜 (schlumprechtWeight M / (M : ℝ)) • ∑ r : Fin M, sgn r • vY_seq r.1
  let P : ℕ := p_seq 0
  let Q : ℕ := q_seq (M - 1)
  let R_end : ℕ := rend_seq (M - 1)
  let g : PreFunc := .avg M cs
  have hP0 : P₀ ≤ P := hp_ge 0
  have hPQ : P ≤ Q :=
    le_trans (hp_mono.monotone (Nat.zero_le (M - 1))) (hpq_seq (M - 1))
  have hQR : Q ≤ R_end := hqrend_seq (M - 1)
  have hsupp_φ (r : ℕ) : suppFunc (φ_seq r) ⊆ Finset.Icc (p_seq r) (rend_seq r) :=
    (hitem_spec r).2.1.2.2
  have hv_supp_raw (r : ℕ) :
      ∀ n : ℕ, n ∉ Finset.Icc (p_seq r) (q_seq r) → seqVal (vY_seq r : GowersSpace 𝕜) n = 0 :=
    (hitem_spec r).2.2.1
  have hv_disj_φ (r : ℕ) :
      ∀ n ∈ suppFunc (φ_seq r), seqVal (vY_seq r : GowersSpace 𝕜) n = 0 :=
    (hitem_spec r).2.2.2.1
  have hpair_raw (r : ℕ) : c₀ ≤ pairFunc (φ_seq r) (T (vY_seq r)) :=
    (hitem_spec r).2.2.2.2
  have hblk_cs : PairwiseBlockLt cs := by
    rw [pairwiseBlockLt_iff]
    intro i j hij a ha b hb
    have ha_icc := Finset.mem_Icc.mp (hsupp_φ i.1 ha)
    have hb_icc := Finset.mem_Icc.mp (hsupp_φ j.1 hb)
    have hlt_rp : rend_seq i.1 < p_seq j.1 :=
      lt_of_lt_of_le (hsucc_rend i.1) (hp_mono.monotone (Nat.succ_le_of_lt hij))
    omega
  have hg_val : IsValidFunc g :=
    IsValidFunc.avg M cs hM2 (fun r ↦ (hitem_spec r.1).2.1.2.1) hblk_cs
  have hg_supp : suppFunc g ⊆ Finset.Icc P R_end := by
    intro n hn
    rw [mem_suppFunc_iff] at hn
    dsimp only [g] at hn
    rw [evalFunc_avg] at hn
    have hex : ∃ r : Fin M, evalFunc (cs r) n ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [Finset.sum_eq_zero fun r _ ↦ hno r, mul_zero] at hn
      exact hn rfl
    obtain ⟨r, hr⟩ := hex
    have hmem_r := Finset.mem_Icc.mp (hsupp_φ r.1 (mem_suppFunc_iff.mpr hr))
    have hle1 : P ≤ p_seq r.1 := hp_mono.monotone (Nat.zero_le r.1)
    have hle2 : rend_seq r.1 ≤ R_end := hrend_mono.monotone (by omega)
    exact Finset.mem_Icc.mpr ⟨le_trans hle1 hmem_r.1, le_trans hmem_r.2 hle2⟩
  have hpair_ge : c₀ ≤ pairFunc g (T u_Y) := by
    have hTu : T u_Y =
        algebraMap ℝ 𝕜 (schlumprechtWeight M / (M : ℝ)) •
          ∑ j : Fin M, sgn j • T (vY_seq j.1) := by
      dsimp [u_Y]
      rw [map_smul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ map_smul T (sgn j) (vY_seq j.1)
    have hsum_c0 : (M : ℝ) * c₀ ≤ ∑ r : Fin M, pairFunc (cs r) (T (vY_seq r.1)) := by
      calc (M : ℝ) * c₀ = ∑ _r : Fin M, c₀ := by simp
        _ ≤ ∑ r : Fin M, pairFunc (cs r) (T (vY_seq r.1)) :=
            Finset.sum_le_sum fun r _ ↦ hpair_raw r.1
    rw [hTu, pairFunc_smul, norm_algebraMap', Real.norm_eq_abs,
      abs_of_pos (div_pos hfM_pos hM_pos), pairFunc_avg (by omega : 1 ≤ M)]
    calc c₀ = (schlumprechtWeight M / (M : ℝ)) * ((1 / schlumprechtWeight M) * ((M : ℝ) * c₀)) := by
          field_simp [hfM_pos.ne', hM_pos.ne']
      _ ≤ (schlumprechtWeight M / (M : ℝ)) *
            ((1 / schlumprechtWeight M) *
              ∑ r : Fin M, pairFunc (cs r) (∑ j : Fin M, sgn j • T (vY_seq j.1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsum_c0.trans hη) (by positivity)) (by positivity)
  have hv_raw : IsRIS N_ris p_ris q_ris (fun r : Fin M ↦ (vY_seq r.1 : GowersSpace 𝕜)) := by
    refine IsRIS.of_parts
      (fun r ↦ ⟨(hN_spec r.1).2.1, (hitem_spec r.1).2.1.1⟩)
      (fun r ↦ hpq_seq r.1)
      (fun r₁ r₂ hlt ↦ ⟨lt_of_le_of_lt (hqrend_seq r₁.1)
        (lt_of_lt_of_le (hsucc_rend r₁.1) (hp_mono.monotone (Nat.succ_le_of_lt hlt))),
        hN_mono hlt⟩)
      (fun r n hn ↦ (hitem_spec r.1).2.2.1 n hn)
      (fun r ↦ ?_)
    have hsum_eq :
        (∑ s ∈ Finset.univ.filter (· < r),
          ∑ n ∈ Finset.Icc (p_ris s) (q_ris s), ‖seqVal (vY_seq s.1 : GowersSpace 𝕜) n‖) =
        (recState r.1).2.2 := by
      rw [hacc_eq r.1]
      refine Finset.sum_bij (fun s _ ↦ s.1) ?_ ?_ ?_ ?_
      · intro s hs
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      · intro s₁ _ s₂ _ heq
        exact Fin.ext heq
      · intro m hm
        have hmr : m < r.1 := Finset.mem_range.mp hm
        exact ⟨⟨m, Nat.lt_trans hmr r.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmr⟩, rfl⟩
      · intro _ _
        rfl
    rw [hsum_eq]
    exact (le_max_right _ _).trans (hN_spec r.1).2.2.2
  have hv_ris : IsRIS N_ris p_ris q_ris v_ris :=
    hv_raw.smul_of_norm_eq_one fun r ↦ norm_boolSign_scalar (η r)
  have hu_eq : (u_Y : GowersSpace 𝕜) = exactPairVec v_ris := by
    dsimp only [u_Y, v_ris]
    rw [exactPairVec_def, Submodule.coe_smul_of_tower]
    congr 1
    exact map_sum Y.subtype _ Finset.univ
  have hv_supp_PQ : ∀ (r : Fin M) (n : ℕ), n ∉ Finset.Icc P Q → seqVal (v_ris r) n = 0 := by
    intro r n hn
    have hnot_r : n ∉ Finset.Icc (p_ris r) (q_ris r) := by
      intro hmem
      apply hn
      have hm := Finset.mem_Icc.mp hmem
      have h1 : P ≤ p_seq r.1 := hp_mono.monotone (Nat.zero_le r.1)
      have h2 : q_seq r.1 ≤ Q := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt r.2) with heq | hlt
        · exact heq ▸ le_rfl
        · exact le_trans (hqrend_seq r.1)
            (le_trans (hsucc_rend r.1).le
              (le_trans (hp_mono.monotone (Nat.succ_le_of_lt hlt)) (hpq_seq (M - 1))))
      exact Finset.mem_Icc.mpr ⟨le_trans h1 hm.1, le_trans hm.2 h2⟩
    dsimp [v_ris]
    rw [seqVal_smul, (hitem_spec r.1).2.2.1 n hnot_r, mul_zero]
  have hv_disj_g : ∀ (r : Fin M) (n : ℕ), n ∈ suppFunc g → seqVal (v_ris r) n = 0 := by
    intro r n hn
    rw [mem_suppFunc_iff] at hn
    dsimp only [g] at hn
    rw [evalFunc_avg] at hn
    have hex : ∃ s : Fin M, evalFunc (cs s) n ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [Finset.sum_eq_zero fun s _ ↦ hno s, mul_zero] at hn
      exact hn rfl
    obtain ⟨s, hs⟩ := hex
    have hns : n ∈ suppFunc (cs s) := mem_suppFunc_iff.mpr hs
    dsimp [v_ris]
    rw [seqVal_smul]
    by_cases hrs : r = s
    · subst hrs
      rw [hv_disj_φ r.1 n hns, mul_zero]
    · have hns_icc := Finset.mem_Icc.mp (hsupp_φ s.1 hns)
      have hnot_r : n ∉ Finset.Icc (p_seq r.1) (q_seq r.1) := by
        intro hmem
        have hnr := Finset.mem_Icc.mp hmem
        rcases lt_or_gt_of_ne hrs with hlt | hgt
        · have hlt_rp : rend_seq r.1 < p_seq s.1 :=
            lt_of_lt_of_le (hsucc_rend r.1) (hp_mono.monotone (Nat.succ_le_of_lt hlt))
          have := hqrend_seq r.1
          omega
        · have hlt_sp : rend_seq s.1 < p_seq r.1 :=
            lt_of_lt_of_le (hsucc_rend s.1) (hp_mono.monotone (Nat.succ_le_of_lt hgt))
          omega
      rw [hv_supp_raw r.1 n hnot_r, mul_zero]
  exact ⟨P, Q, R_end, u_Y, g, ⟨hP0, hPQ, hQR⟩,
    ⟨hg_val, isAvgRoot_avg M cs, hg_supp, hpair_ge⟩,
    ⟨N_ris, p_ris, q_ris, v_ris, hv_ris, hu_eq, hv_supp_PQ,
      fun r ↦ (le_max_left _ _).trans (hN_spec r.1).2.2.2, hv_disj_g⟩⟩

private def nextOuterLen (a : ℕ) : ∀ s : ℕ, (Fin s → PreFunc) → ℕ
  | 0, _ => lacunarySeq (3 * a + 1)
  | t + 1, gp => sigma ⟨t + 1, gp⟩

private theorem nextOuterLen_mem_jSet (a s : ℕ) (gp : Fin s → PreFunc) :
    nextOuterLen a s gp ∈ JSet := by
  cases s with
  | zero => exact mem_jSet_of_mem_jInit (lacunarySeq_mem_jInit a)
  | succ t => exact mem_jSet_of_mem_jStep (sigma_mem_jStep ⟨t + 1, gp⟩)

/-- Master disjoint step-generator contradiction: for any submodule `Y ≤ GowersSpace 𝕜`, bounded
linear map `T : Y →L[𝕜] GowersSpace 𝕜`, and `c₀ > 0`, `T` cannot uniformly pair (`≥ c₀`) against
disjointly supported valid functionals on normalized `ℓ₁^N`-block averages at arbitrarily high
initial coordinates `p₀` and block lengths `N`. -/
theorem not_exists_disjoint_stepGenerator {𝕜 : Type*} [RCLike 𝕜]
    {Y : Submodule 𝕜 (GowersSpace 𝕜)} (T : Y →L[𝕜] GowersSpace 𝕜) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ¬ ∀ (p₀ N : ℕ), 1 ≤ N →
      ∃ (p q r_end : ℕ) (v : Y) (φ : PreFunc),
        (p₀ ≤ p ∧ p ≤ q ∧ q ≤ r_end) ∧
        (IsL1Avg N (v : GowersSpace 𝕜) ∧ IsValidFunc φ ∧ suppFunc φ ⊆ Finset.Icc p r_end) ∧
        ((∀ n : ℕ, n ∉ Finset.Icc p q → seqVal (v : GowersSpace 𝕜) n = 0) ∧
          (∀ n ∈ suppFunc φ, seqVal (v : GowersSpace 𝕜) n = 0) ∧
          c₀ ≤ pairFunc φ (T v)) := by
  classical
  intro hstep
  let a : ℕ := max 1 (Nat.ceil (90601 * (‖T‖ + 1) / c₀) + 1)
  have ha : 1 ≤ a := le_max_left _ _
  let k : ℕ := lacunarySeq (3 * a)
  have hk_mem : k ∈ KSet := lacunarySeq_mem_kSet a
  have hk_ge200 : 2 ^ 200 ≤ k := two_pow_200_le_lacunarySeq (3 * a)
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk_ge200
  have hk1 : 1 ≤ k := hk0
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfk_pos : 0 < schlumprechtWeight k := schlumprechtWeight_pos hk1
  have hsqrt_gt : 90601 * (‖T‖ + 1) < c₀ * Real.sqrt (schlumprechtWeight k) := by
    have ha_gt : 90601 * (‖T‖ + 1) / c₀ < (a : ℝ) := by
      have h1 : 90601 * (‖T‖ + 1) / c₀ ≤ (Nat.ceil (90601 * (‖T‖ + 1) / c₀) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (90601 * (‖T‖ + 1) / c₀) + 1 ≤ a := le_max_right _ _
      have h2r : (Nat.ceil (90601 * (‖T‖ + 1) / c₀) : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h2
      linarith
    have ha_lt_sqrt : (a : ℝ) < Real.sqrt (schlumprechtWeight k) := by
      have hidx : 3 * a = (3 * a - 1) + 1 := by omega
      have hpow8 : ((lacunarySeq (3 * a - 1) : ℝ) + 1) ^ (8 : ℕ) < schlumprechtWeight k := by
        dsimp [k]
        rw [hidx]
        exact schlumprechtWeight_lacunarySeq_succ_gt (3 * a - 1)
      have ha_le_lac : a ≤ lacunarySeq (3 * a - 1) :=
        le_trans (by omega : a ≤ 3 * a - 1) (lt_lacunarySeq (3 * a - 1)).le
      have ha_cast : (a : ℝ) < (lacunarySeq (3 * a - 1) : ℝ) + 1 := by
        have hle : (a : ℝ) ≤ (lacunarySeq (3 * a - 1) : ℝ) := Nat.cast_le.mpr ha_le_lac
        linarith
      rw [Real.lt_sqrt (by positivity)]
      have hsq : (a : ℝ) ^ (2 : ℕ) < ((lacunarySeq (3 * a - 1) : ℝ) + 1) ^ (8 : ℕ) := by
        have h1 : (a : ℝ) ^ (2 : ℕ) < ((lacunarySeq (3 * a - 1) : ℝ) + 1) ^ (2 : ℕ) :=
          pow_lt_pow_left₀ ha_cast (by positivity) (by norm_num)
        exact h1.trans_le
          (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num))
      exact hsq.trans hpow8
    exact (div_lt_iff₀ hc₀).mp (ha_gt.trans ha_lt_sqrt) |> fun h ↦ by linarith
  let stepChoice (M : ℕ) (hM : M ∈ JSet) (P₀ : ℕ) (L_prev : ℝ) :
      ℕ × ℕ × ℕ × Y × PreFunc :=
    let ex := exists_ris_block_step hstep hM P₀ (L_prev := L_prev)
    (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose,
      ex.choose_spec.choose_spec.choose_spec.choose,
      ex.choose_spec.choose_spec.choose_spec.choose_spec.choose)
  let outerRec : ∀ s : ℕ, (Fin s → (ℕ × ℕ × ℕ × Y × PreFunc)) × ℕ × ℝ :=
    Nat.rec (Fin.elim0, 0, 0) fun s st ↦
      let gp : Fin s → PreFunc := fun r ↦ (st.1 r).2.2.2.2
      let M_s : ℕ := nextOuterLen a s gp
      let cur := stepChoice M_s (nextOuterLen_mem_jSet a s gp) st.2.1 st.2.2
      (fun i : Fin (s + 1) ↦ if h : i.1 < s then st.1 ⟨i.1, h⟩ else cur,
        cur.2.2.1 + 1,
        st.2.2 + ∑ n ∈ Finset.Icc cur.1 cur.2.1, ‖seqVal (cur.2.2.2.1 : GowersSpace 𝕜) n‖)
  have hprefix_agree : ∀ {s d : ℕ} (hsd : s ≤ d) (r : Fin s),
      (outerRec d).1 ⟨r.1, Nat.lt_of_lt_of_le r.2 hsd⟩ = (outerRec s).1 r := by
    intro s d hsd
    induction d, hsd using Nat.le_induction with
    | base =>
      intro r
      rfl
    | succ m hsm ih =>
      intro r
      have hlt : r.1 < m := Nat.lt_of_lt_of_le r.2 hsm
      change (if h : r.1 < m then (outerRec m).1 ⟨r.1, h⟩ else _) = _
      simp only [hlt, ↓reduceDIte]
      exact ih r
  let gp_at (s : ℕ) : Fin s → PreFunc := fun r ↦ ((outerRec s).1 r).2.2.2.2
  let M_seq (s : ℕ) : ℕ := nextOuterLen a s (gp_at s)
  let item_out (s : ℕ) :=
    stepChoice (M_seq s) (nextOuterLen_mem_jSet a s (gp_at s)) (outerRec s).2.1 (outerRec s).2.2
  have hlast_eq : ∀ s : ℕ, (outerRec (s + 1)).1 ⟨s, Nat.lt_succ_self s⟩ = item_out s := by
    intro s
    change (if h : s < s then (outerRec s).1 ⟨s, h⟩ else item_out s) = item_out s
    simp only [Nat.lt_irrefl, ↓reduceDIte]
  have hout_eq : ∀ {s d : ℕ} (hs : s < d), (outerRec d).1 ⟨s, hs⟩ = item_out s := by
    intro s d hs
    rw [← hlast_eq s]
    exact hprefix_agree (Nat.succ_le_of_lt hs) ⟨s, Nat.lt_succ_self s⟩
  have hstep_spec (s : ℕ) :=
    let ex := exists_ris_block_step hstep (nextOuterLen_mem_jSet a s (gp_at s)) (outerRec s).2.1
      (L_prev := (outerRec s).2.2)
    ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let M : Fin k → ℕ := fun i ↦ M_seq i.1
  let P : Fin k → ℕ := fun i ↦ (item_out i.1).1
  let Q : Fin k → ℕ := fun i ↦ (item_out i.1).2.1
  let R_end : Fin k → ℕ := fun i ↦ (item_out i.1).2.2.1
  let u_Y : Fin k → Y := fun i ↦ (item_out i.1).2.2.2.1
  let g : Fin k → PreFunc := fun i ↦ (item_out i.1).2.2.2.2
  have hP_ge (s : ℕ) : (outerRec s).2.1 ≤ (item_out s).1 := (hstep_spec s).1.1
  have hPQ_s (s : ℕ) : (item_out s).1 ≤ (item_out s).2.1 := (hstep_spec s).1.2.1
  have hQR_s (s : ℕ) : (item_out s).2.1 ≤ (item_out s).2.2.1 := (hstep_spec s).1.2.2
  have hsucc_RP (s : ℕ) : (item_out s).2.2.1 < (item_out (s + 1)).1 :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (hP_ge (s + 1))
  have hP_mono : StrictMono (fun s ↦ (item_out s).1) :=
    strictMono_nat_of_lt_succ fun s ↦
      lt_of_le_of_lt (hPQ_s s) (lt_of_le_of_lt (hQR_s s) (hsucc_RP s))
  have hPQ : ∀ i : Fin k, P i ≤ Q i := fun i ↦ hPQ_s i.1
  have hPQ_succ : ∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → Q i₁ < P i₂ := by
    intro i₁ i₂ hlt
    exact lt_of_le_of_lt (hQR_s i₁.1)
      (lt_of_lt_of_le (hsucc_RP i₁.1) (hP_mono.monotone (Nat.succ_le_of_lt hlt)))
  have hPR_succ : ∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → R_end i₁ < P i₂ := by
    intro i₁ i₂ hlt
    exact lt_of_lt_of_le (hsucc_RP i₁.1) (hP_mono.monotone (Nat.succ_le_of_lt hlt))
  have hM0 : ∀ h0 : 0 < k, M ⟨0, h0⟩ = lacunarySeq (3 * a + 1) := fun _ ↦ rfl
  have hgp_eq : ∀ (s : ℕ) (hs : s < k),
      gp_at s = fun r : Fin s ↦ g ⟨r.1, Nat.lt_trans r.2 hs⟩ := by
    intro s hs
    ext r
    dsimp [gp_at, g]
    rw [hout_eq r.2]
  have hM_step : ∀ (s : ℕ) (hs : s + 1 < k),
      M ⟨s + 1, hs⟩ = sigma ⟨s + 1, fun r : Fin (s + 1) ↦ g ⟨r.1, Nat.lt_trans r.2 hs⟩⟩ := by
    intro s hs
    dsimp [M, M_seq, nextOuterLen]
    rw [hgp_eq (s + 1) hs]
  have hg_root : ∀ i : Fin k, IsAvgRoot (M i) (g i) := fun i ↦ (hstep_spec i.1).2.1.2.1
  have hg_val : ∀ i : Fin k, IsValidFunc (g i) := fun i ↦ (hstep_spec i.1).2.1.1
  have hg_supp : ∀ i : Fin k, suppFunc (g i) ⊆ Finset.Icc (P i) (R_end i) :=
    fun i ↦ (hstep_spec i.1).2.1.2.2.1
  have hg_pair : ∀ i : Fin k, c₀ ≤ pairFunc (g i) (T (u_Y i)) :=
    fun i ↦ (hstep_spec i.1).2.1.2.2.2
  choose N_ris p_ris q_ris v_ris hv_ris hu_eq hv_supp hl1_prev hv_disj_self using
    fun i : Fin k ↦ (hstep_spec i.1).2.2
  have hL_acc : ∀ s : ℕ, (outerRec s).2.2 =
      ∑ t ∈ Finset.range s,
        ∑ n ∈ Finset.Icc (item_out t).1 (item_out t).2.1,
          ‖seqVal ((item_out t).2.2.2.1 : GowersSpace 𝕜) n‖ := by
    intro s
    induction s with
    | zero => simp [outerRec]
    | succ m ih =>
      change (outerRec m).2.2 +
        ∑ n ∈ Finset.Icc (item_out m).1 (item_out m).2.1,
          ‖seqVal ((item_out m).2.2.2.1 : GowersSpace 𝕜) n‖ = _
      rw [Finset.sum_range_succ, ih]
  have hl1_outer : ∀ (i : Fin k) (r : Fin (M i)),
      (∑ s ∈ Finset.univ.filter (· < i),
        ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (exactPairVec (v_ris s)) n‖) ^ (2 : ℕ) ≤
      schlumprechtWeight (N_ris i r) := by
    intro i r
    have hsum_eq :
        (∑ s ∈ Finset.univ.filter (· < i),
          ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (exactPairVec (v_ris s)) n‖) =
        (outerRec i.1).2.2 := by
      rw [hL_acc i.1]
      refine Finset.sum_bij (fun s _ ↦ s.1) ?_ ?_ ?_ ?_
      · intro s hs
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      · intro s₁ _ s₂ _ heq
        exact Fin.ext heq
      · intro m hm
        have hmi : m < i.1 := Finset.mem_range.mp hm
        exact ⟨⟨m, Nat.lt_trans hmi i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩, rfl⟩
      · intro s _
        rw [← hu_eq s]
    rw [hsum_eq]
    exact hl1_prev i r
  have hdisj_g : ∀ (s j : Fin k) (n : ℕ),
      n ∈ suppFunc (g s) → seqVal (exactPairVec (v_ris j)) n = 0 := by
    intro s j n hn
    rw [exactPairVec_def, seqVal_smul, seqVal_finset_sum]
    suffices hz : ∑ r : Fin (M j), seqVal (v_ris j r) n = 0 by
      rw [hz, mul_zero]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hsj : j = s
    · subst hsj
      exact hv_disj_self j r n hn
    · have hns : n ∈ Finset.Icc (P s) (R_end s) := hg_supp s hn
      have hnot_j : n ∉ Finset.Icc (P j) (Q j) := by
        intro hnj
        have h1 := Finset.mem_Icc.mp hns
        have h2 := Finset.mem_Icc.mp hnj
        rcases lt_or_gt_of_ne hsj with hlt | hgt
        · have := hPQ_succ hlt
          omega
        · have := hPR_succ hgt
          omega
      exact hv_supp j r n hnot_j
  have hnorm_sum_le :
      ‖∑ i : Fin k, exactPairVec (v_ris i)‖ ≤ 90601 * ((k : ℝ) / schlumprechtWeight k) :=
    specialFamily_norm_sum_le ha rfl M g hM0 hM_step hg_root P Q hPQ hPQ_succ
      N_ris p_ris q_ris v_ris hv_ris hv_supp hl1_outer hdisj_g
  have hblk_g : PairwiseBlockLt g := by
    rw [pairwiseBlockLt_iff]
    intro i₁ i₂ hlt x hx y hy
    have hx' := Finset.mem_Icc.mp (hg_supp i₁ hx)
    have hy' := Finset.mem_Icc.mp (hg_supp i₂ hy)
    have hRP := hPR_succ hlt
    omega
  have hspec_valid : IsValidFunc (.special k g) :=
    IsValidFunc.special k g hk_mem hg_val
      (fun h0 ↦ ⟨lacunarySeq (3 * a + 1), lacunarySeq_mem_jInit a,
        lacunarySeq_strictMono (by omega), hM0 h0 ▸ hg_root ⟨0, h0⟩⟩)
      (fun s hs ↦ hM_step s hs ▸ hg_root ⟨s + 1, hs⟩)
      hblk_g
  obtain ⟨ε, hε⟩ := exists_signs_sum_pairFunc_ge g (fun i : Fin k ↦ T (u_Y i))
  let sgn_out : Fin k → 𝕜 := fun j ↦ if ε j then 1 else -1
  let z_Y : Y := ∑ j : Fin k, sgn_out j • u_Y j
  have hdisj_PQ : Pairwise fun i j : Fin k ↦
      Disjoint (Finset.Icc (P i) (Q i)) (Finset.Icc (P j) (Q j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro n hni hnj
    have h1 := Finset.mem_Icc.mp hni
    have h2 := Finset.mem_Icc.mp hnj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hPQ_succ hlt
      omega
    · have := hPQ_succ hgt
      omega
  have hz_norm : ‖z_Y‖ ≤ 90601 * ((k : ℝ) / schlumprechtWeight k) := by
    have hcoe_z : (z_Y : GowersSpace 𝕜) = ∑ j : Fin k, sgn_out j • exactPairVec (v_ris j) := by
      change Y.subtype (∑ j : Fin k, sgn_out j • u_Y j) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change sgn_out j • (u_Y j : GowersSpace 𝕜) = _
        rw [hu_eq j]
    have hsupp_U : ∀ (j : Fin k) (n : ℕ),
        n ∉ Finset.Icc (P j) (Q j) → seqVal (exactPairVec (v_ris j)) n = 0 := by
      intro j n hn
      rw [exactPairVec_def, seqVal_smul, seqVal_finset_sum,
        Finset.sum_eq_zero fun r _ ↦ hv_supp j r n hn, mul_zero]
    change ‖(z_Y : GowersSpace 𝕜)‖ ≤ _
    rw [hcoe_z, norm_sum_signs_eq_of_disjoint hdisj_PQ hsupp_U ε]
    exact hnorm_sum_le
  have hTz_upper : ‖T z_Y‖ ≤ (‖T‖ + 1) * (90601 * ((k : ℝ) / schlumprechtWeight k)) := by
    calc ‖T z_Y‖ ≤ ‖T‖ * ‖z_Y‖ := T.le_opNorm z_Y
      _ ≤ (‖T‖ + 1) * ‖z_Y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (‖T‖ + 1) * (90601 * ((k : ℝ) / schlumprechtWeight k)) :=
          mul_le_mul_of_nonneg_left hz_norm (by positivity)
  have hTz_lower : c₀ * ((k : ℝ) / Real.sqrt (schlumprechtWeight k)) ≤ ‖T z_Y‖ := by
    have hTz_eq : T z_Y = ∑ j : Fin k, sgn_out j • T (u_Y j) := by
      dsimp [z_Y]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul T (sgn_out j) (u_Y j)
    have hsum_c0 : (k : ℝ) * c₀ ≤ ∑ i : Fin k, pairFunc (g i) (T (u_Y i)) := by
      calc (k : ℝ) * c₀ = ∑ _i : Fin k, c₀ := by simp
        _ ≤ ∑ i : Fin k, pairFunc (g i) (T (u_Y i)) := Finset.sum_le_sum fun i _ ↦ hg_pair i
    calc c₀ * ((k : ℝ) / Real.sqrt (schlumprechtWeight k))
        = (1 / Real.sqrt (schlumprechtWeight k)) * ((k : ℝ) * c₀) := by ring
      _ ≤ (1 / Real.sqrt (schlumprechtWeight k)) *
            ∑ i : Fin k, pairFunc (g i) (∑ j : Fin k, sgn_out j • T (u_Y j)) :=
          mul_le_mul_of_nonneg_left (hsum_c0.trans hε) (by positivity)
      _ = pairFunc (.special k g) (T z_Y) := by
          rw [hTz_eq, pairFunc_special hk_mem]
      _ ≤ ‖T z_Y‖ := pairFunc_le_norm hspec_valid (T z_Y)
  have hcomb : c₀ * ((k : ℝ) / Real.sqrt (schlumprechtWeight k)) ≤
      90601 * (‖T‖ + 1) * ((k : ℝ) / schlumprechtWeight k) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (div_nonneg hfk_pos.le hk_real_pos.le : 0 ≤ schlumprechtWeight k / (k : ℝ))
  have hsqrt_pos : 0 < Real.sqrt (schlumprechtWeight k) := Real.sqrt_pos.mpr hfk_pos
  have hlhs_simp : c₀ * ((k : ℝ) / Real.sqrt (schlumprechtWeight k)) *
      (schlumprechtWeight k / (k : ℝ)) = c₀ * Real.sqrt (schlumprechtWeight k) := by
    have hsq : Real.sqrt (schlumprechtWeight k) * Real.sqrt (schlumprechtWeight k) =
        schlumprechtWeight k := Real.mul_self_sqrt hfk_pos.le
    calc c₀ * ((k : ℝ) / Real.sqrt (schlumprechtWeight k)) * (schlumprechtWeight k / (k : ℝ))
        = c₀ * ((Real.sqrt (schlumprechtWeight k) * Real.sqrt (schlumprechtWeight k)) /
            Real.sqrt (schlumprechtWeight k)) * ((k : ℝ) / (k : ℝ)) := by
          rw [hsq]
          ring
      _ = c₀ * Real.sqrt (schlumprechtWeight k) := by
          rw [mul_div_cancel_right₀ _ hsqrt_pos.ne', div_self hk_real_pos.ne', mul_one]
  have hrhs_simp : 90601 * (‖T‖ + 1) * ((k : ℝ) / schlumprechtWeight k) *
      (schlumprechtWeight k / (k : ℝ)) = 90601 * (‖T‖ + 1) := by
    field_simp [hfk_pos.ne', hk_real_pos.ne']
  rw [hlhs_simp, hrhs_simp] at hmul
  linarith

/-! ### Section 2: Tail-Vanishing Block Chunks and Subspace Block Extraction -/

/-- Given `p₀ + 1` normalized disjointly supported block vectors `w t ∈ Y`, there exists a
normalized linear combination `u ∈ span(w)` supported in `[p 0, q p₀]` whose image `L u` vanishes
on all coordinates `< p₀`. -/
theorem exists_tail_vanishing_combination {𝕜 : Type*} [RCLike 𝕜]
    {Y : Submodule 𝕜 (GowersSpace 𝕜)} (L : Y →L[𝕜] GowersSpace 𝕜) (p₀ : ℕ)
    {p q : Fin (p₀ + 1) → ℕ} (hpq : ∀ t, p t ≤ q t)
    (hsucc : ∀ ⦃t₁ t₂ : Fin (p₀ + 1)⦄, t₁ < t₂ → q t₁ < p t₂)
    (w : Fin (p₀ + 1) → Y)
    (hnorm : ∀ t, ‖(w t : GowersSpace 𝕜)‖ = 1)
    (hsupp : ∀ (t : Fin (p₀ + 1)) (n : ℕ),
      n ∉ Finset.Icc (p t) (q t) → seqVal (w t : GowersSpace 𝕜) n = 0) :
    ∃ u ∈ Submodule.span 𝕜 (Set.range w),
      ‖(u : GowersSpace 𝕜)‖ = 1 ∧
      (∀ n : ℕ, n ∉ Finset.Icc (p ⟨0, Nat.zero_lt_succ p₀⟩)
        (q ⟨p₀, Nat.lt_succ_self p₀⟩) → seqVal (u : GowersSpace 𝕜) n = 0) ∧
      (∀ n < p₀, seqVal (L u) n = 0) := by
  let ev : (Fin (p₀ + 1) → 𝕜) →ₗ[𝕜] (Fin p₀ → 𝕜) :=
    { toFun := fun c j ↦ seqVal (L (∑ t : Fin (p₀ + 1), c t • w t)) j.1
      map_add' := fun c₁ c₂ ↦ by
        ext j
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, seqVal_add]
      map_smul' := fun a c ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_smul]
        rw [← Finset.smul_sum, map_smul, seqVal_smul] }
  have hnot_inj : ¬ Function.Injective ev := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  have hker_ne : LinearMap.ker ev ≠ ⊥ := fun hbot ↦ hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hex_t : ∃ t₀ : Fin (p₀ + 1), c t₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hc_ne (funext hno)
  obtain ⟨t₀, ht₀⟩ := hex_t
  let s : Y := ∑ t : Fin (p₀ + 1), c t • w t
  have hs_coe : (s : GowersSpace 𝕜) = ∑ t : Fin (p₀ + 1), c t • (w t : GowersSpace 𝕜) :=
    map_sum Y.subtype (fun t ↦ c t • w t) Finset.univ
  have hs_mem : s ∈ Submodule.span 𝕜 (Set.range w) :=
    Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hs_pos : 0 < ‖(s : GowersSpace 𝕜)‖ := by
    let J := Finset.Icc (p t₀) (q t₀)
    have hproj : coordProj (J : Set ℕ) (s : GowersSpace 𝕜) =
        c t₀ • (w t₀ : GowersSpace 𝕜) := by
      ext n
      classical
      rw [hs_coe, seqVal_coordProj, seqRestrict_apply, seqVal_finset_sum]
      by_cases hnJ : n ∈ (J : Set ℕ)
      · have hnJ' : n ∈ J := Finset.mem_coe.mp hnJ
        simp only [hnJ, ↓reduceIte]
        rw [Finset.sum_eq_single t₀]
        · intro t _ htt₀
          rw [seqVal_smul, hsupp t n ?_, mul_zero]
          intro hnt
          have h1 := Finset.mem_Icc.mp hnJ'
          have h2 := Finset.mem_Icc.mp hnt
          rcases lt_or_gt_of_ne htt₀ with hlt | hgt
          · have := hsucc hlt
            omega
          · have := hsucc hgt
            omega
        · intro hnot
          exact absurd (Finset.mem_univ t₀) hnot
      · simp only [hnJ, ↓reduceIte]
        rw [seqVal_smul, hsupp t₀ n (fun h ↦ hnJ (Finset.mem_coe.mpr h)), mul_zero]
    have h1 : ‖c t₀‖ ≤ ‖(s : GowersSpace 𝕜)‖ := by
      calc ‖c t₀‖ = ‖c t₀ • (w t₀ : GowersSpace 𝕜)‖ := by
            rw [norm_smul, hnorm t₀, mul_one]
        _ = ‖coordProj (J : Set ℕ) (s : GowersSpace 𝕜)‖ := by rw [← hproj]
        _ ≤ ‖(s : GowersSpace 𝕜)‖ := norm_coordProj_le _ _
    exact lt_of_lt_of_le (norm_pos_iff.mpr ht₀) h1
  let u : Y := algebraMap ℝ 𝕜 ((‖(s : GowersSpace 𝕜)‖)⁻¹) • s
  refine ⟨u, Submodule.smul_mem _ _ hs_mem, ?_, ?_, ?_⟩
  · change ‖algebraMap ℝ 𝕜 ((‖(s : GowersSpace 𝕜)‖)⁻¹) • (s : GowersSpace 𝕜)‖ = 1
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs_pos.ne']
  · intro n hn
    change seqVal (algebraMap ℝ 𝕜 ((‖(s : GowersSpace 𝕜)‖)⁻¹) • (s : GowersSpace 𝕜)) n = 0
    rw [seqVal_smul, hs_coe, seqVal_finset_sum]
    suffices hz : ∑ t : Fin (p₀ + 1), seqVal (c t • w t : GowersSpace 𝕜) n = 0 by
      rw [hz, mul_zero]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [seqVal_smul, hsupp t n ?_, mul_zero]
    intro hmem
    apply hn
    have hm := Finset.mem_Icc.mp hmem
    have hlow : p ⟨0, Nat.zero_lt_succ p₀⟩ ≤ p t := by
      rcases eq_or_lt_of_le (Nat.zero_le t.1) with h0 | hpos
      · have hteq : t = ⟨0, Nat.zero_lt_succ p₀⟩ := Fin.ext h0.symm
        exact hteq ▸ le_rfl
      · exact le_trans (hpq ⟨0, Nat.zero_lt_succ p₀⟩)
          (hsucc (Fin.mk_lt_mk.mpr hpos)).le
    have hhigh : q t ≤ q ⟨p₀, Nat.lt_succ_self p₀⟩ := by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ t.2) with heq | hlt
      · have hteq : t = ⟨p₀, Nat.lt_succ_self p₀⟩ := Fin.ext heq
        exact hteq ▸ le_rfl
      · exact le_trans (hsucc (Fin.mk_lt_mk.mpr hlt)).le (hpq ⟨p₀, Nat.lt_succ_self p₀⟩)
    exact Finset.mem_Icc.mpr ⟨le_trans hlow hm.1, le_trans hm.2 hhigh⟩
  · intro n hn
    dsimp [u]
    rw [map_smul, seqVal_smul]
    have hev0 : ev c ⟨n, hn⟩ = 0 := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨n, hn⟩
    dsimp [ev] at hev0
    rw [hev0, mul_zero]

/-- Tail coordinate decay on `GowersSpace 𝕜`: for every `z` and `ε > 0`, some cutoff `Q` satisfies
`‖coordProj (Set.Ici Q) z‖ < ε`. -/
theorem exists_tail_coordProj_lt {𝕜 : Type*} [RCLike 𝕜] (z : GowersSpace 𝕜)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ‖coordProj (Set.Ici Q) z‖ < ε := by
  have htend : Tendsto (fun Q : ℕ ↦ coordProj (Finset.range Q : Set ℕ) z) atTop (𝓝 z) := by
    have h1 := ((gowersBasis 𝕜).expansion z).tendsto_sum_nat
    refine h1.congr fun Q ↦ ?_
    rw [← GeneralSchauderBasis.proj_apply, gowersBasis_proj_eq_coordProj]
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨Q, ?_⟩
  have hdiff : z - coordProj (Finset.range Q : Set ℕ) z = coordProj (Set.Ici Q) z := by
    ext n
    classical
    rw [seqVal_sub, seqVal_coordProj, seqVal_coordProj, seqRestrict_apply, seqRestrict_apply]
    by_cases hn : n < Q
    · have h1 : n ∈ (Finset.range Q : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_range.mpr hn)
      have h2 : n ∉ Set.Ici Q := not_le.mpr hn
      simp only [h1, h2, ↓reduceIte, sub_self]
    · have h1 : n ∉ (Finset.range Q : Set ℕ) :=
        fun h ↦ hn (Finset.mem_range.mp (Finset.mem_coe.mp h))
      have h2 : n ∈ Set.Ici Q := le_of_not_gt hn
      simp only [h1, h2, ↓reduceIte, sub_zero]
  rw [← hdiff, ← dist_eq_norm, dist_comm]
  exact hQ Q le_rfl

/-- Single gliding-hump block step in an infinite-dimensional submodule `M ≤ GowersSpace 𝕜`,
preserving support inside `S` whenever `M ≤ (gowersBasis 𝕜).basisSpan S`. -/
theorem gliding_gowers_block_step {𝕜 : Type*} [RCLike 𝕜]
    {M : Submodule 𝕜 (GowersSpace 𝕜)} (hM_inf : ¬ Module.Finite 𝕜 M)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (x y : GowersSpace 𝕜),
      (n < m ∧ x ∈ M ∧ ‖y‖ = 1) ∧
      (coordProj (Finset.Ico n m : Set ℕ) y = y ∧ ‖x - y‖ < ε) ∧
      (∀ S : Set ℕ, M ≤ (gowersBasis 𝕜).basisSpan S → coordProj S y = y) := by
  let f : M →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun u i ↦ seqVal (u : GowersSpace 𝕜) i.1
      map_add' := fun _ _ ↦ by
        ext i
        simp
      map_smul' := fun _ _ ↦ by
        ext i
        simp }
  have hker_ne : LinearMap.ker f ≠ ⊥ := fun hbot ↦
    hM_inf (Module.Finite.of_injective f (LinearMap.ker_eq_bot.mp hbot))
  obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hu₀_pos : 0 < ‖(u₀ : GowersSpace 𝕜)‖ :=
    norm_pos_iff.mpr fun h ↦ hu₀_ne (Subtype.ext h)
  let x₀ : GowersSpace 𝕜 := algebraMap ℝ 𝕜 ((‖(u₀ : GowersSpace 𝕜)‖)⁻¹) • (u₀ : GowersSpace 𝕜)
  have hx₀M : x₀ ∈ M := M.smul_mem _ u₀.2
  have hx₀_norm : ‖x₀‖ = 1 := by
    dsimp [x₀]
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₀_pos),
      inv_mul_cancel₀ hu₀_pos.ne']
  have hx₀_lt : ∀ i < n, seqVal x₀ i = 0 := by
    intro i hi
    have hf0 : seqVal (u₀ : GowersSpace 𝕜) i = 0 :=
      congrFun (LinearMap.mem_ker.mp hu₀_ker) ⟨i, hi⟩
    dsimp [x₀]
    rw [seqVal_smul, hf0, mul_zero]
  have htol_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  obtain ⟨Q, hQ⟩ := exists_tail_coordProj_lt x₀ htol_pos
  let m : ℕ := max (n + 1) Q
  let z : GowersSpace 𝕜 := coordProj (Finset.Ico n m : Set ℕ) x₀
  have hdiff_eq : x₀ - z = coordProj (Set.Ici m) x₀ := by
    ext i
    classical
    dsimp [z]
    rw [seqVal_sub, seqVal_coordProj, seqVal_coordProj, seqRestrict_apply, seqRestrict_apply]
    by_cases hin : i < n
    · have h1 : i ∉ (Finset.Ico n m : Set ℕ) :=
        fun h ↦ (Finset.mem_Ico.mp (Finset.mem_coe.mp h)).1.not_gt hin
      have h2 : i ∉ Set.Ici m :=
        not_le.mpr (lt_trans hin (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)))
      simp only [h1, h2, ↓reduceIte, sub_zero]
      exact hx₀_lt i hin
    · by_cases him : i < m
      · have h1 : i ∈ (Finset.Ico n m : Set ℕ) :=
          Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_of_not_gt hin, him⟩)
        have h2 : i ∉ Set.Ici m := not_le.mpr him
        simp only [h1, h2, ↓reduceIte, sub_self]
      · have h1 : i ∉ (Finset.Ico n m : Set ℕ) :=
          fun h ↦ him (Finset.mem_Ico.mp (Finset.mem_coe.mp h)).2
        have h2 : i ∈ Set.Ici m := le_of_not_gt him
        simp only [h1, h2, ↓reduceIte, sub_zero]
  have hdist : ‖x₀ - z‖ < min (ε / 2) (1 / 2) := by
    rw [hdiff_eq]
    have hsub_le : ‖coordProj (Set.Ici m) x₀‖ ≤ ‖coordProj (Set.Ici Q) x₀‖ := by
      have hinter : Set.Ici m ∩ Set.Ici Q = Set.Ici m :=
        Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr (le_max_right (n + 1) Q))
      rw [← hinter, ← coordProj_coordProj]
      exact norm_coordProj_le _ _
    exact lt_of_le_of_lt hsub_le hQ
  have hz_ge : 1 / 2 ≤ ‖z‖ := by
    have htri := norm_le_norm_sub_add x₀ z
    have hle : ‖x₀ - z‖ ≤ 1 / 2 := hdist.le.trans (min_le_right _ _)
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  let c : 𝕜 := algebraMap ℝ 𝕜 ((‖z‖)⁻¹)
  let x : GowersSpace 𝕜 := c • x₀
  let y : GowersSpace 𝕜 := c • z
  have hy_norm : ‖y‖ = 1 := by
    dsimp [y, c]
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
      inv_mul_cancel₀ hz_pos.ne']
  have hy_proj : coordProj (Finset.Ico n m : Set ℕ) y = y := by
    dsimp [y, z]
    rw [map_smul, coordProj_coordProj, Set.inter_self]
  have hxy : ‖x - y‖ < ε := by
    have hsub : x - y = c • (x₀ - z) := (smul_sub c x₀ z).symm
    rw [hsub, norm_smul]
    have hc_norm : ‖c‖ = (‖z‖)⁻¹ := by
      dsimp [c]
      rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos)]
    rw [hc_norm]
    have hxz : ‖x₀ - z‖ < ε / 2 := hdist.trans_le (min_le_left _ _)
    calc (‖z‖)⁻¹ * ‖x₀ - z‖
        ≤ 2 * ‖x₀ - z‖ :=
          mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hz_pos).mpr (by linarith))
            (norm_nonneg _)
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hxz (by norm_num)
      _ = ε := by ring
  refine ⟨m, x, y, ⟨lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), M.smul_mem c hx₀M,
    hy_norm⟩, ⟨hy_proj, hxy⟩, fun S hMS ↦ ?_⟩
  have hx₀S : coordProj S x₀ = x₀ := (mem_basisSpan_iff_coordProj_eq S x₀).mp (hMS hx₀M)
  dsimp [y, z]
  rw [map_smul, coordProj_coordProj, Set.inter_comm, ← coordProj_coordProj, hx₀S]

private theorem exists_block_equiv_in_submodule {𝕜 : Type*} [RCLike 𝕜]
    {M : Submodule 𝕜 (GowersSpace 𝕜)} (hM_closed : IsClosed (M : Set (GowersSpace 𝕜)))
    (hM_inf : ¬ Module.Finite 𝕜 M) :
    ∃ (pMin qMax : ℕ → ℕ) (y : ℕ → GowersSpace 𝕜) (N : Submodule 𝕜 (GowersSpace 𝕜)),
      (∀ r, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1)) ∧
      ((∀ r, ‖y r‖ = 1) ∧
        ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → seqVal (y r) n = 0) ∧
      (∀ S : Set ℕ, M ≤ (gowersBasis 𝕜).basisSpan S →
        (Submodule.span 𝕜 (Set.range y)).topologicalClosure ≤ (gowersBasis 𝕜).basisSpan S) ∧
      (N ≤ M ∧ Nonempty ((Submodule.span 𝕜 (Set.range y)).topologicalClosure ≃L[𝕜] N)) := by
  classical
  let b := gowersBasis 𝕜
  have hKpos : (0 : ℝ) < (b.nnNormProjBound : ℝ) + 1 := by positivity
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3) / ((b.nnNormProjBound : ℝ) + 1)
  let step (k n : ℕ) :=
    let hex := gliding_gowers_block_step hM_inf n (div_pos (by positivity) hKpos : 0 < ε k)
    (hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose)
  let m : ℕ → ℕ := Nat.rec 0 fun k p ↦ (step k p).1
  let x : ℕ → GowersSpace 𝕜 := fun k ↦ (step k (m k)).2.1
  let y : ℕ → GowersSpace 𝕜 := fun k ↦ (step k (m k)).2.2
  have hspec (k : ℕ) :=
    (gliding_gowers_block_step hM_inf (m k)
      (div_pos (by positivity) hKpos : 0 < ε k)).choose_spec.choose_spec.choose_spec
  have hm_lt : ∀ k, m k < m (k + 1) := fun k ↦ (hspec k).1.1
  have hx_M : ∀ k, x k ∈ M := fun k ↦ (hspec k).1.2.1
  have hy_norm : ∀ k, ‖y k‖ = 1 := fun k ↦ (hspec k).1.2.2
  have hy_proj : ∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (y k) = y k := by
    intro k
    dsimp [b]
    rw [gowersBasis_proj_eq_coordProj]
    exact (hspec k).2.1.1
  obtain ⟨by_, hby_coe, hby_coord⟩ :=
    b.exists_block hm_lt hy_proj zero_lt_one fun k ↦ (hy_norm k).ge
  let Z : Submodule 𝕜 (GowersSpace 𝕜) := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  have : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let jZ : Z →ₗᵢ[𝕜] GowersSpace 𝕜 := Z.subtypeₗᵢ
  have hterm_le : ∀ k : ℕ, ‖by_.coord k‖ * ‖x k - jZ (by_ k)‖ ≤ (1 / 2 : ℝ) ^ (k + 3) := by
    intro k
    have hjZ : jZ (by_ k) = y k := hby_coe k
    rw [hjZ]
    have hcoord : ‖by_.coord k‖ ≤ (b.nnNormProjBound : ℝ) := by
      simpa only [inv_one, one_mul] using hby_coord k
    have hxy_le : ‖x k - y k‖ ≤ ε k := (hspec k).2.1.2.le
    calc ‖by_.coord k‖ * ‖x k - y k‖
        ≤ ((b.nnNormProjBound : ℝ) + 1) * ε k :=
          mul_le_mul (hcoord.trans (by linarith)) hxy_le (norm_nonneg _) hKpos.le
      _ = (1 / 2 : ℝ) ^ (k + 3) := mul_div_cancel₀ _ hKpos.ne'
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) (1 / 4 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
      ((1 / 2 : ℝ) ^ (3 : ℕ)) using 1
    · ext k
      ring
    · norm_num
  have hs : Summable (fun k ↦ ‖by_.coord k‖ * ‖x k - jZ (by_ k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom.summable
  have hθ : (∑' k, ‖by_.coord k‖ * ‖x k - jZ (by_ k)‖) < 1 :=
    lt_of_le_of_lt (hs.tsum_le_tsum hterm_le hgeom.summable) (by
      rw [hgeom.tsum_eq]
      norm_num)
  let N : Submodule 𝕜 (GowersSpace 𝕜) := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have hNM : N ≤ M := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact hx_M k)) hM_closed
  let pMin : ℕ → ℕ := m
  let qMax : ℕ → ℕ := fun k ↦ m (k + 1) - 1
  have hpq : ∀ r, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1) := by
    intro r
    have hlt := hm_lt r
    dsimp [pMin, qMax]
    omega
  have hy_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → seqVal (y r) n = 0 := by
    intro r n hn
    have hnot_ico : n ∉ (Finset.Ico (m r) (m (r + 1)) : Set ℕ) := by
      intro hmem
      have hm' := Finset.mem_Ico.mp (Finset.mem_coe.mp hmem)
      apply hn
      dsimp [pMin, qMax]
      exact Finset.mem_Icc.mpr ⟨hm'.1, by omega⟩
    have hy_ico : coordProj (Finset.Ico (m r) (m (r + 1)) : Set ℕ) (y r) = y r :=
      (hspec r).2.1.1
    rw [← hy_ico, seqVal_coordProj, seqRestrict_apply]
    simp only [hnot_ico, ↓reduceIte]
  refine ⟨pMin, qMax, y, N, hpq, ⟨hy_norm, hy_supp⟩, fun S hMS ↦ ?_,
    ⟨hNM, ⟨by_.ambientSmallPerturbationEquiv jZ x hs hθ⟩⟩⟩
  refine Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr ?_) ((gowersBasis 𝕜).isClosed_basisSpan S)
  rintro _ ⟨k, rfl⟩
  exact (mem_basisSpan_iff_coordProj_eq S (y k)).mpr ((hspec k).2.2 S hMS)

/-! ### Section 3: Tightness by Support of `gowersBasis 𝕜` -/

/-- The canonical unconditional basis `gowersBasis 𝕜` of `GowersSpace 𝕜` is tight by support:
for any disjoint subsets `A, B ⊆ ℕ`, `(gowersBasis 𝕜).basisSpan A` and
`(gowersBasis 𝕜).basisSpan B` are totally incomparable. -/
theorem isTightBySupport_gowersBasis {𝕜 : Type*} [RCLike 𝕜] :
    (gowersBasis 𝕜).IsTightBySupport := by
  rw [UnconditionalSchauderBasis.isTightBySupport_def]
  intro A B hAB
  rw [NormedSpace.totallyIncomparable_def]
  intro V hV_closed hV_inf hemb
  rw [NormedSpace.embedsInto_def] at hemb
  obtain ⟨W, ⟨eVW⟩⟩ := hemb
  let SA := (gowersBasis 𝕜).basisSpan A
  let SB := (gowersBasis 𝕜).basisSpan B
  let M : Submodule 𝕜 (GowersSpace 𝕜) := V.map SA.subtype
  have hMA : M ≤ SA := by
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  have hM_closed : IsClosed (M : Set (GowersSpace 𝕜)) :=
    ((gowersBasis 𝕜).isClosed_basisSpan A).isClosedEmbedding_subtypeVal.isClosedMap
      (V : Set SA) hV_closed
  have hmemV : ∀ m : M, (⟨m.1, hMA m.2⟩ : SA) ∈ V := by
    intro m
    obtain ⟨v, hv, heq⟩ := m.2
    have hv_eq : (⟨m.1, hMA m.2⟩ : SA) = v := Subtype.ext heq.symm
    exact hv_eq ▸ hv
  let eMV : M ≃L[𝕜] V :=
    { toLinearEquiv :=
        { toFun := fun m ↦ ⟨⟨m.1, hMA m.2⟩, hmemV m⟩
          invFun := fun v ↦ ⟨v.1.1, v.1, v.2, rfl⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk hmemV
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hM_inf : ¬ Module.Finite 𝕜 M := fun _ ↦ hV_inf (Module.Finite.equiv eMV.toLinearEquiv)
  obtain ⟨pMin, qMax, y, N_sub, hpq, ⟨hy_norm, hy_supp⟩, hy_span, ⟨hNM, ⟨eYN⟩⟩⟩ :=
    exists_block_equiv_in_submodule hM_closed hM_inf
  let Y : Submodule 𝕜 (GowersSpace 𝕜) := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  have hYA : Y ≤ SA := hy_span A hMA
  let inclNM : N_sub →L[𝕜] M :=
    { toLinearMap := Submodule.inclusion hNM
      cont := continuous_subtype_val.subtype_mk _ }
  let T : Y →L[𝕜] GowersSpace 𝕜 :=
    SB.subtypeL.comp (W.subtypeL.comp ((eVW : V →L[𝕜] W).comp ((eMV : M →L[𝕜] V).comp
      (inclNM.comp (eYN : Y →L[𝕜] N_sub)))))
  have hT_memB : ∀ z : Y, T z ∈ SB := fun z ↦
    (W.subtypeL ((eVW : V →L[𝕜] W) ((eMV : M →L[𝕜] V) (inclNM ((eYN : Y →L[𝕜] N_sub) z))))).2
  let c₁ : ℝ :=
    ((‖(eYN.symm : N_sub →L[𝕜] Y)‖ + 1) * (‖(eVW.symm : W →L[𝕜] V)‖ + 1))⁻¹
  have hc₁ : 0 < c₁ := by positivity
  have hT_low : ∀ z : Y, c₁ * ‖z‖ ≤ ‖T z‖ := by
    intro z
    let w : W := (eVW : V →L[𝕜] W) ((eMV : M →L[𝕜] V) (inclNM ((eYN : Y →L[𝕜] N_sub) z)))
    have hTz_norm : ‖T z‖ = ‖w‖ := rfl
    have heMV_norm : ‖eVW.symm w‖ = ‖(eYN : Y →L[𝕜] N_sub) z‖ := by
      have hw_eq : eVW.symm w = (eMV : M →L[𝕜] V) (inclNM ((eYN : Y →L[𝕜] N_sub) z)) :=
        eVW.symm_apply_apply _
      rw [hw_eq]
      rfl
    have h1 : ‖z‖ ≤ (‖(eYN.symm : N_sub →L[𝕜] Y)‖ + 1) * ‖(eYN : Y →L[𝕜] N_sub) z‖ := by
      calc ‖z‖ = ‖eYN.symm (eYN z)‖ := by rw [eYN.symm_apply_apply]
        _ ≤ ‖(eYN.symm : N_sub →L[𝕜] Y)‖ * ‖(eYN : Y →L[𝕜] N_sub) z‖ :=
            (eYN.symm : N_sub →L[𝕜] Y).le_opNorm _
        _ ≤ (‖(eYN.symm : N_sub →L[𝕜] Y)‖ + 1) * ‖(eYN : Y →L[𝕜] N_sub) z‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : ‖(eYN : Y →L[𝕜] N_sub) z‖ ≤ (‖(eVW.symm : W →L[𝕜] V)‖ + 1) * ‖T z‖ := by
      rw [← heMV_norm, hTz_norm]
      exact ((eVW.symm : W →L[𝕜] V).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have h3 : ‖z‖ ≤ ((‖(eYN.symm : N_sub →L[𝕜] Y)‖ + 1) * (‖(eVW.symm : W →L[𝕜] V)‖ + 1)) *
        ‖T z‖ := by
      calc ‖z‖ ≤ (‖(eYN.symm : N_sub →L[𝕜] Y)‖ + 1) *
              ((‖(eVW.symm : W →L[𝕜] V)‖ + 1) * ‖T z‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = ((‖(eYN.symm : N_sub →L[𝕜] Y)‖ + 1) * (‖(eVW.symm : W →L[𝕜] V)‖ + 1)) * ‖T z‖ := by
            ring
    dsimp [c₁]
    rwa [inv_mul_le_iff₀ (by positivity)]
  refine not_exists_disjoint_stepGenerator T (half_pos hc₁) fun p₀ N hN ↦ ?_
  have hp_mono : StrictMono pMin :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2
  let yY : ℕ → Y := fun r ↦
    ⟨y r, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, rfl⟩)⟩
  let a_chunk : ℕ → ℕ := fun k ↦ pMin (p₀ + (p₀ + 1) * k)
  let b_chunk : ℕ → ℕ := fun k ↦ qMax (p₀ + (p₀ + 1) * k + p₀)
  have hchunk : ∀ k : ℕ, ∃ u : Y,
      ‖(u : GowersSpace 𝕜)‖ = 1 ∧
      (∀ n : ℕ, n ∉ Finset.Icc (a_chunk k) (b_chunk k) → seqVal (u : GowersSpace 𝕜) n = 0) ∧
      (∀ n < p₀, seqVal (T u) n = 0) := by
    intro k
    obtain ⟨u, _, hu_norm, hu_supp, hu_tail⟩ :=
      exists_tail_vanishing_combination T p₀
        (p := fun t : Fin (p₀ + 1) ↦ pMin (p₀ + (p₀ + 1) * k + t.1))
        (q := fun t : Fin (p₀ + 1) ↦ qMax (p₀ + (p₀ + 1) * k + t.1))
        (fun t ↦ (hpq _).1)
        (fun t₁ t₂ hlt ↦ lt_of_lt_of_le (hpq _).2
          (hp_mono.monotone (by omega)))
        (fun t ↦ yY (p₀ + (p₀ + 1) * k + t.1))
        (fun t ↦ hy_norm _)
        (fun t n hn ↦ hy_supp _ n hn)
    refine ⟨u, hu_norm, ?_, hu_tail⟩
    have ha_eq : pMin (p₀ + (p₀ + 1) * k + 0) = a_chunk k := by simp [a_chunk]
    simpa only [ha_eq] using hu_supp
  choose u hu_norm hu_supp hu_tail using hchunk
  have hab_chunk : ∀ k, a_chunk k ≤ b_chunk k := fun k ↦
    le_trans (hp_mono.monotone (by omega)) (hpq _).1
  have hsucc_chunk : ∀ k, b_chunk k < a_chunk (k + 1) := fun k ↦ by
    dsimp [a_chunk, b_chunk]
    have hidx : p₀ + (p₀ + 1) * k + p₀ + 1 = p₀ + (p₀ + 1) * (k + 1) := by ring
    rw [← hidx]
    exact (hpq _).2
  obtain ⟨R, v_sp, hv_span, hv_avg, hv_norm, hv_supp⟩ :=
    exists_l1_avg_in_block_span N hN a_chunk b_chunk hab_chunk hsucc_chunk
      (fun k ↦ (u k : GowersSpace 𝕜)) hu_norm hu_supp
  have hv_memY_and_tail : ∀ z ∈ Submodule.span 𝕜 (Set.range fun k ↦ (u k : GowersSpace 𝕜)),
      ∃ zY : Y, (zY : GowersSpace 𝕜) = z ∧ ∀ n < p₀, seqVal (T zY) n = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨u k, rfl, hu_tail k⟩
    | zero =>
      refine ⟨0, rfl, fun n _ ↦ ?_⟩
      rw [map_zero, seqVal_zero]
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨z₁, rfl, h₁⟩ := ih₁
      obtain ⟨z₂, rfl, h₂⟩ := ih₂
      refine ⟨z₁ + z₂, rfl, fun n hn ↦ ?_⟩
      rw [map_add, seqVal_add, h₁ n hn, h₂ n hn, add_zero]
    | smul c x _ ih =>
      obtain ⟨z₀, rfl, h₀⟩ := ih
      refine ⟨c • z₀, rfl, fun n hn ↦ ?_⟩
      rw [map_smul, seqVal_smul, h₀ n hn, mul_zero]
  obtain ⟨v, hv_coe, hv_tail⟩ := hv_memY_and_tail v_sp hv_span
  have hTv_ge : c₁ ≤ ‖T v‖ := by
    have hv1 : ‖v‖ = 1 := by
      change ‖(v : GowersSpace 𝕜)‖ = 1
      rw [hv_coe]
      exact hv_norm
    have hlow := hT_low v
    rwa [hv1, mul_one] at hlow
  obtain ⟨φ₀, hφ₀, hpair_gt⟩ :=
    exists_validFunc_pairFunc_gt (T v) (lt_of_lt_of_le (half_lt_self hc₁) hTv_ge)
  classical
  let q : ℕ := b_chunk R
  let r_end : ℕ := max q ((suppFunc φ₀).sup id)
  let F_B : Finset ℕ := (Finset.Icc p₀ r_end).filter (· ∈ B)
  let φ : PreFunc := .restrict F_B φ₀
  have hp₀_le_a0 : p₀ ≤ a_chunk 0 := by
    dsimp [a_chunk]
    simpa using hp_mono.id_le p₀
  have hp₀_le_q : p₀ ≤ q :=
    le_trans hp₀_le_a0 (le_trans (hp_mono.monotone (by omega)) (hpq _).1)
  have hFB_sub : F_B ⊆ Finset.Icc p₀ r_end := Finset.filter_subset _ _
  have hpair_eq : pairFunc φ (T v) = pairFunc φ₀ (T v) := by
    dsimp [φ]
    rw [pairFunc_restrict, pairFunc_def, pairFunc_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    congr 2
    rw [seqVal_coordProj, seqRestrict_apply]
    by_cases hnFB : n ∈ (F_B : Set ℕ)
    · simp only [hnFB, ↓reduceIte]
    · simp only [hnFB, ↓reduceIte]
      by_cases hnB : n ∈ B
      · by_cases hlt_p : n < p₀
        · exact (hv_tail n hlt_p).symm
        · exfalso
          have hle_r : n ≤ r_end :=
            le_trans (Finset.le_sup (f := id) hn) (le_max_right _ _)
          exact hnFB (Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_of_not_gt hlt_p, hle_r⟩, hnB⟩))
      · have hTvB : coordProj B (T v) = T v :=
          (mem_basisSpan_iff_coordProj_eq B (T v)).mp (hT_memB v)
        rw [← hTvB, seqVal_coordProj, seqRestrict_apply]
        simp only [hnB, ↓reduceIte]
  refine ⟨p₀, q, r_end, v, φ, ⟨le_rfl, hp₀_le_q, le_max_left _ _⟩,
    ⟨hv_coe ▸ hv_avg, IsValidFunc.restrict F_B φ₀ hφ₀,
      (suppFunc_restrict_subset F_B φ₀).trans hFB_sub⟩,
    ⟨?_, ?_, hpair_eq ▸ hpair_gt.le⟩⟩
  · intro n hn
    rw [hv_coe]
    refine hv_supp n fun hm ↦ hn ?_
    have hm' := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨le_trans hp₀_le_a0 hm'.1, hm'.2⟩
  · intro n hn
    have hnB : n ∈ B := (Finset.mem_filter.mp (suppFunc_restrict_subset F_B φ₀ hn)).2
    have hnA : n ∉ A := Set.disjoint_right.mp hAB hnB
    have hvA : coordProj A (v : GowersSpace 𝕜) = (v : GowersSpace 𝕜) :=
      (mem_basisSpan_iff_coordProj_eq A (v : GowersSpace 𝕜)).mp (hYA v.2)
    rw [← hvA, seqVal_coordProj, seqRestrict_apply]
    simp only [hnA, ↓reduceIte]

end TightSupportProofs

end PaperLib.GowersTight
