module

public import PaperLib.Probability.Decision.BlackwellComparison
public import PaperLib.Probability.Decision.TradeOff.Canonical

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Finite-Space Blackwell Dichotomy via Concave Bayes-Risk Decomposition

This module establishes the finite-space Blackwell–Le Cam–Torgersen equivalence between pointwise
hypothesis-testing trade-off domination and Markov kernel garbling via piecewise-linear concave
decomposition of finite-action Bayes risks into hockey-stick divergences:

1. **Piecewise-linear concave decomposition (`concave_piecewise_linear_decomp`)**:
   every finite pointwise minimum `z ↦ a z * u + b z * v` with nonnegative slopes decomposes as a
   nonnegative linear term plus a finite nonnegative weighted sum of `min (k j * u) v` terms.
2. **Bayes-risk and hockey-stick reductions (`bayesRisk_bool_eq_ofReal_sum_inf`,
   `sum_inf_eq_hockeyStickDiv`)**:
   binary-hypothesis Bayes risks over bounded losses reduce to nonnegative combinations of
   hockey-stick divergences `hockeyStickDiv`.
3. **Finite-space Blackwell dichotomy (`exists_markovKernel_comp_eq_of_tradeOff_le_finite`)**:
   combining the hockey-stick trade-off representation with the finite Blackwell–Sherman–Stein
   theorem yields `(∀ α ∈ [0, 1], tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α) ↔
   ∃ R : Kernel X Y, IsMarkovKernel R ∧ R ∘ₘ P₀ = Q₀ ∧ R ∘ₘ P₁ = Q₁` on finite discrete spaces
   with `Y` nonempty.

## Main declarations

- `ProbabilityTheory.exists_markovKernel_comp_eq_of_tradeOff_le_finite`: finite-space Blackwell
  dichotomy between pointwise trade-off domination and Markov kernel garbling.
-/

public section

open MeasureTheory Set Filter Function TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Finite-space Blackwell dichotomy via piecewise-linear concave decomposition -/

section FiniteBlackwellDichotomy

private lemma fin_telescope_prefix {m : ℕ} (g : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    g 0 + ∑ j : Fin m, (if (j : ℕ) < r.1 then g j.succ - g (Fin.castSucc j) else 0) =
      g r := by
  let g0 : ℕ → ℝ := fun n ↦ if hn : n < m + 1 then g ⟨n, hn⟩ else 0
  have hg0 : ∀ (n : ℕ) (hn : n < m + 1), g0 n = g ⟨n, hn⟩ := fun n hn ↦ by
    dsimp [g0]; rw [dite_eq_left hn]
  have hsum : ∀ k, ∑ j ∈ Finset.range k, (g0 (j + 1) - g0 j) = g0 k - g0 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hreidx :
      (∑ j : Fin m, (if (j : ℕ) < r.1 then g j.succ - g (Fin.castSucc j) else 0)) =
        ∑ j ∈ Finset.range r.1, (g0 (j + 1) - g0 j) := by
    calc (∑ j : Fin m, (if (j : ℕ) < r.1 then g j.succ - g (Fin.castSucc j) else 0))
        = ∑ j : Fin m, (if (j : ℕ) < r.1 then g0 (j.1 + 1) - g0 j.1 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hg0 (j.1 + 1) (Nat.succ_lt_succ j.isLt), hg0 j.1 (Nat.lt_succ_of_lt j.isLt)]
              rfl
      _ = ∑ j ∈ Finset.range r.1, (g0 (j + 1) - g0 j) := by
            rw [Fin.sum_univ_eq_sum_range
              (fun j ↦ if j < r.1 then g0 (j + 1) - g0 j else 0) m, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            have := r.isLt
            omega
  have hr_eq : g0 r.1 = g r := hg0 r.1 r.isLt
  have h0_eq : g0 0 = g 0 := by rw [hg0 0 (Nat.zero_lt_succ m)]; rfl
  linarith [hsum r.1]

private lemma fin_telescope_suffix {m : ℕ} (g : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    g ⟨m, Nat.lt_succ_self m⟩ +
      ∑ j : Fin m, (if r.1 ≤ (j : ℕ) then g (Fin.castSucc j) - g j.succ else 0) = g r := by
  let g' : Fin (m + 1) → ℝ := fun k ↦ g ⟨m - k.1, by have := k.isLt; omega⟩
  have hpre := fin_telescope_prefix g' ⟨m - r.1, by have := r.isLt; omega⟩
  have hreidx :
      (∑ j : Fin m, (if (j : ℕ) < m - r.1 then g' j.succ - g' (Fin.castSucc j) else 0)) =
        ∑ j : Fin m, (if r.1 ≤ (j : ℕ) then g (Fin.castSucc j) - g j.succ else 0) := by
    refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin m)) _ _ fun j ↦ ?_
    have hj_lt : j.1 < m := j.isLt
    have hrev : (Fin.revPerm j).1 = m - (j.1 + 1) := Fin.val_rev j
    dsimp [g']
    split_ifs with h1 h2 h2
    · have ha1 : (⟨m - (j.1 + 1), by omega⟩ : Fin (m + 1)) = (Fin.revPerm j).castSucc :=
        Fin.ext (by dsimp; omega)
      have ha2 : (⟨m - j.1, by omega⟩ : Fin (m + 1)) = (Fin.revPerm j).succ :=
        Fin.ext (by dsimp; omega)
      rw [ha1, ha2]
    · omega
    · omega
    · rfl
  have h0 : g' 0 = g ⟨m, Nat.lt_succ_self m⟩ := by simp [g']
  have hr : g' ⟨m - r.1, by have := r.isLt; omega⟩ = g r := by
    dsimp [g']; congr 1; ext; dsimp; have := r.isLt; omega
  linarith

private lemma concave_piecewise_linear_decomp {Z : Type*} [Fintype Z] [Nonempty Z]
    (a b : Z → ℝ) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) :
    ∃ (c₀ c₁ : ℝ) (m : ℕ) (w k : Fin m → ℝ),
      0 ≤ c₀ ∧ 0 ≤ c₁ ∧ (∀ j, 0 ≤ w j) ∧ (∀ j, 0 ≤ k j) ∧
      ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v →
        Finset.univ.inf' Finset.univ_nonempty (fun z ↦ a z * u + b z * v) =
          c₀ * u + c₁ * v + ∑ j : Fin m, w j * min (k j * u) v := by
  classical
  let S_pts : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image fun p : Z × Z ↦ (a p.1 - a p.2) / (b p.2 - b p.1)
  let T₀ : Finset ℝ := insert 0 (S_pts.filter fun r ↦ 0 ≤ r)
  let t : List ℝ := T₀.sort (· ≤ ·)
  have ht_sorted : t.SortedLT := T₀.sortedLT_sort
  have ht_mem : ∀ r, r ∈ t ↔ r ∈ T₀ := fun r ↦ T₀.mem_sort _
  have h0_mem : (0 : ℝ) ∈ t := (ht_mem 0).2 (Finset.mem_insert_self 0 _)
  have ht_pos : 0 < t.length := List.length_pos_of_mem h0_mem
  let m : ℕ := t.length - 1
  have hm_len : t.length = m + 1 := (Nat.sub_add_cancel ht_pos).symm
  let tp : Fin (m + 1) → ℝ := fun j ↦ t[j.1]'(by omega)
  have htp_strict : StrictMono tp := fun i j hij ↦
    (List.pairwise_iff_getElem.mp ht_sorted.pairwise) i.1 j.1 (by omega) (by omega) hij
  have htp_nonneg : ∀ j : Fin (m + 1), 0 ≤ tp j := fun j ↦ by
    rcases Finset.mem_insert.mp ((ht_mem _).1 (List.getElem_mem _)) with h0 | hfil
    · exact h0.ge
    · exact (Finset.mem_filter.mp hfil).2
  have htp_zero : tp 0 = 0 := by
    obtain ⟨i, hi, hit⟩ := List.mem_iff_getElem.mp h0_mem
    have hi_le : tp 0 ≤ tp ⟨i, by omega⟩ := htp_strict.monotone (Fin.zero_le _)
    linarith [htp_nonneg 0, (hit : tp ⟨i, by omega⟩ = 0)]
  let mid : Fin (m + 1) → ℝ := fun j ↦
    if hj : j.1 < m then (tp j + tp ⟨j.1 + 1, by omega⟩) / 2
    else tp ⟨m, Nat.lt_succ_self m⟩ + 1
  have htp_lt_mid : ∀ j : Fin (m + 1), tp j < mid j := fun j ↦ by
    have hj_lt := j.isLt; dsimp [mid]; split_ifs with hj
    · linarith [htp_strict
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1) : j < ⟨j.1 + 1, by omega⟩)]
    · rw [show j = ⟨m, Nat.lt_succ_self m⟩ by ext; dsimp; omega]; linarith
  have hmid_lt_tp : ∀ (j : Fin (m + 1)) (hj : j.1 < m), mid j < tp ⟨j.1 + 1, by omega⟩ :=
    fun j hj ↦ by
      dsimp [mid]; rw [dite_eq_left hj]
      linarith [htp_strict
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1) : j < ⟨j.1 + 1, by omega⟩)]
  have hmin_exists : ∀ j : Fin (m + 1),
      ∃ z ∈ (Finset.univ : Finset Z),
        ∀ z' ∈ (Finset.univ : Finset Z), a z + b z * mid j ≤ a z' + b z' * mid j :=
    fun j ↦ Finset.exists_min_image Finset.univ
      (fun z ↦ a z + b z * mid j) Finset.univ_nonempty
  choose zStar hzStar_mem hzStar_min using hmin_exists
  let inSeg (j : Fin (m + 1)) (x : ℝ) : Prop :=
    tp j ≤ x ∧ ∀ hj : j.1 < m, x ≤ tp ⟨j.1 + 1, by omega⟩
  have hseg_min : ∀ (j : Fin (m + 1)) (x : ℝ), inSeg j x →
      ∀ z : Z, a (zStar j) + b (zStar j) * x ≤ a z + b z * x := by
    intro j x hx z
    by_contra hlt; push Not at hlt
    have hmid := hzStar_min j z (Finset.mem_univ z)
    set d : ℝ := b (zStar j) - b z
    have hmul_neg : d * (mid j - x) < 0 := by nlinarith
    have hd_ne : d ≠ 0 := by intro hd0; simp [hd0] at hmul_neg
    let r : ℝ := (a z - a (zStar j)) / d
    have hr_mem_S : r ∈ S_pts := Finset.mem_image.mpr
      ⟨(z, zStar j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    have hdr : d * r = a z - a (zStar j) := mul_div_cancel₀ _ hd_ne
    have hr_gt_tp : tp j < r := by
      rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
      · exact hx.1.trans_lt (by nlinarith)
      · exact (htp_lt_mid j).trans_le (by nlinarith)
    have hr_mem_t : r ∈ t := (ht_mem r).2 (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨hr_mem_S, ((htp_nonneg j).trans_lt hr_gt_tp).le⟩))
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hr_mem_t
    let ii : Fin (m + 1) := ⟨i, by omega⟩
    have hii : tp ii = r := hi_eq
    have hj_lt_i : j < ii := htp_strict.lt_iff_lt.mp (hii ▸ hr_gt_tp)
    by_cases hj : j.1 < m
    · have hr_lt_next : r < tp ⟨j.1 + 1, by omega⟩ := by
        rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
        · exact (by nlinarith : r ≤ mid j).trans_lt (hmid_lt_tp j hj)
        · exact (by nlinarith : r < x).trans_le (hx.2 hj)
      have hi_lt_next : ii < ⟨j.1 + 1, by omega⟩ :=
        htp_strict.lt_iff_lt.mp (hii ▸ hr_lt_next)
      change ii.1 < j.1 + 1 at hi_lt_next; change j.1 < ii.1 at hj_lt_i; omega
    · change j.1 < ii.1 at hj_lt_i; have := ii.isLt; omega
  have hknot_eq : ∀ j : Fin m,
      a (zStar (Fin.castSucc j)) + b (zStar (Fin.castSucc j)) * tp j.succ =
        a (zStar j.succ) + b (zStar j.succ) * tp j.succ := fun j ↦
    le_antisymm
      (hseg_min _ _
        ⟨htp_strict.monotone (Fin.castSucc_le_succ j), fun _ ↦ le_rfl⟩ _)
      (hseg_min _ _
        ⟨le_rfl, fun hjm ↦ htp_strict.monotone (Fin.mk_le_mk.mpr (Nat.le_succ _))⟩ _)
  have hb_anti : ∀ j : Fin m, b (zStar j.succ) ≤ b (zStar (Fin.castSucc j)) := fun j ↦ by
    have hmid := hzStar_min j.succ (zStar (Fin.castSucc j)) (Finset.mem_univ _)
    have htp := hknot_eq j
    have hpos : 0 < mid j.succ - tp j.succ := sub_pos.mpr (htp_lt_mid j.succ)
    nlinarith
  have hb_last_le : ∀ z : Z, b (zStar ⟨m, Nat.lt_succ_self m⟩) ≤ b z := by
    intro z; by_contra hlt; push Not at hlt
    let x : ℝ := max (tp ⟨m, Nat.lt_succ_self m⟩)
      ((a z - a (zStar ⟨m, Nat.lt_succ_self m⟩) + 1) /
        (b (zStar ⟨m, Nat.lt_succ_self m⟩) - b z))
    have hmin := hseg_min ⟨m, Nat.lt_succ_self m⟩ x
      ⟨le_max_left _ _, fun hm ↦ absurd hm (lt_irrefl m)⟩ z
    have hpos : 0 < b (zStar ⟨m, Nat.lt_succ_self m⟩) - b z := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_left (le_max_right _ _ : _ ≤ x) hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hmul; linarith
  let w : Fin m → ℝ := fun j ↦ b (zStar (Fin.castSucc j)) - b (zStar j.succ)
  let k : Fin m → ℝ := fun j ↦ tp j.succ
  refine ⟨a (zStar 0), b (zStar ⟨m, Nat.lt_succ_self m⟩), m, w, k, ha _, hb _,
    fun j ↦ sub_nonneg.mpr (hb_anti j), fun j ↦ htp_nonneg j.succ, fun u v hu hv ↦ ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [mul_zero, zero_add]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [min_eq_left hv, mul_zero], add_zero]
    exact le_antisymm
      (Finset.inf'_le _ (Finset.mem_univ (zStar ⟨m, Nat.lt_succ_self m⟩)))
      (Finset.le_inf' _ _ fun z _ ↦ mul_le_mul_of_nonneg_right (hb_last_le z) hv)
  · let x : ℝ := v / u
    have hx_nn : 0 ≤ x := div_nonneg hv hu_pos.le
    let S_idx : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ tp i ≤ x
    have hS_ne : S_idx.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, htp_zero ▸ hx_nn⟩⟩
    let r : Fin (m + 1) := S_idx.max' hS_ne
    have hr_seg : inSeg r x := ⟨(Finset.mem_filter.mp (Finset.max'_mem S_idx hS_ne)).2,
      fun hrm ↦ by
        by_contra hx_lt; push Not at hx_lt
        have hmax := Finset.le_max' S_idx ⟨r.1 + 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt.le⟩)
        change r.1 + 1 ≤ r.1 at hmax; omega⟩
    have hmin_eq : Finset.univ.inf' Finset.univ_nonempty (fun z ↦ a z * u + b z * v) =
        a (zStar r) * u + b (zStar r) * v := by
      refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ (zStar r)))
        (Finset.le_inf' _ _ fun z _ ↦ ?_)
      have hmul := mul_le_mul_of_nonneg_right (hseg_min r x hr_seg z) hu_pos.le
      have hv_eq : x * u = v := div_mul_cancel₀ v hu_pos.ne'
      rw [add_mul, add_mul] at hmul; simp_rw [mul_assoc, hv_eq] at hmul; linarith
    have hsum_split : ∑ j : Fin m, w j * min (k j * u) v =
        (∑ j : Fin m, (if (j : ℕ) < r.1 then
          a (zStar j.succ) - a (zStar (Fin.castSucc j)) else 0)) * u +
        (∑ j : Fin m, (if r.1 ≤ (j : ℕ) then
          b (zStar (Fin.castSucc j)) - b (zStar j.succ) else 0)) * v := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < r.1
      · have hku_le : k j * u ≤ v := by
          have := mul_le_mul_of_nonneg_right
            ((htp_strict.monotone (Fin.mk_le_mk.mpr hj : j.succ ≤ r)).trans hr_seg.1) hu_pos.le
          rwa [div_mul_cancel₀ _ hu_pos.ne'] at this
        have hsub : b (zStar (Fin.castSucc j)) * tp j.succ - b (zStar j.succ) * tp j.succ =
            a (zStar j.succ) - a (zStar (Fin.castSucc j)) := by linarith [hknot_eq j]
        rw [ite_eq_left hj, ite_eq_right (not_le.mpr hj), zero_mul, add_zero, min_eq_left hku_le]
        dsimp [w, k]; rw [← hsub]; ring
      · have hr_le_j : r.1 ≤ (j : ℕ) := not_lt.mp hj
        have hv_le_ku : v ≤ k j * u := by
          have hfin :
              (⟨r.1 + 1, Nat.succ_lt_succ (lt_of_le_of_lt hr_le_j j.isLt)⟩ : Fin (m + 1)) ≤
                j.succ :=
            Fin.mk_le_mk.mpr (Nat.succ_le_succ hr_le_j)
          have := mul_le_mul_of_nonneg_right
            ((hr_seg.2 (lt_of_le_of_lt hr_le_j j.isLt)).trans (htp_strict.monotone hfin))
            hu_pos.le
          rwa [div_mul_cancel₀ _ hu_pos.ne'] at this
        rw [ite_eq_right hj, ite_eq_left hr_le_j, zero_mul, zero_add, min_eq_right hv_le_ku]
    have hta := fin_telescope_prefix (fun i ↦ a (zStar i)) r
    have htb := fin_telescope_suffix (fun i ↦ b (zStar i)) r
    rw [hmin_eq, hsum_split]
    linear_combination -u * hta - v * htb

private lemma rnDeriv_add_mul_measureReal_singleton {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (x : X) :
    (P₀.rnDeriv (P₀ + P₁) x).toReal * (P₀ + P₁).real {x} = P₀.real {x} := by
  let μ : Measure X := P₀ + P₁
  by_cases hμ : μ {x} = 0
  · have h0 : P₀ {x} = 0 :=
      le_antisymm (le_trans (Measure.le_add_right le_rfl {x}) hμ.le) bot_le
    simp [μ, Measure.real, hμ, h0]
  · have hwith : P₀ {x} = ∫⁻ y in {x}, P₀.rnDeriv μ y ∂μ := by
      have h := Measure.withDensity_rnDeriv_eq P₀ μ
        (Measure.le_add_right le_rfl).absolutelyContinuous
      conv_lhs => rw [← h]
      rw [withDensity_apply _ (measurableSet_singleton x)]
    rw [Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (Measure.measurable_rnDeriv P₀ μ), smul_eq_mul, mul_comm] at hwith
    have hne_top : P₀.rnDeriv μ x ≠ ⊤ := fun htop ↦ by
      rw [htop, ENNReal.top_mul hμ] at hwith
      exact absurd hwith (measure_ne_top P₀ _)
    have hreal := congr_arg ENNReal.toReal hwith
    rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def] at hreal
    exact hreal.symm

private lemma sum_min_eq_one_sub_hockeyStickDiv {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Fintype X]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {k : ℝ} (_hk : 0 ≤ k) :
    ∑ x : X, min (k * P₀.real {x}) (P₁.real {x}) = 1 - hockeyStickDiv P₁ P₀ k := by
  have hP0 := rnDeriv_add_mul_measureReal_singleton P₀ P₁
  have hP1 := fun x : X ↦ by
    simpa [add_comm] using rnDeriv_add_mul_measureReal_singleton P₁ P₀ x
  have hhs : hockeyStickDiv P₁ P₀ k = ∑ x : X, max (P₁.real {x} - k * P₀.real {x}) 0 := by
    rw [hockeyStickDiv_def, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm, max_mul_of_nonneg _ _ measureReal_nonneg, zero_mul]
    congr 2; rw [sub_mul, hP1 x, mul_assoc, hP0 x]
  have hsum1 : ∑ x : X, P₁.real {x} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hmin : ∀ x : X, min (k * P₀.real {x}) (P₁.real {x}) =
      P₁.real {x} - max (P₁.real {x} - k * P₀.real {x}) 0 := fun x ↦ by
    rcases le_total (k * P₀.real {x}) (P₁.real {x}) with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle)]; ring
  simp_rw [hmin, Finset.sum_sub_distrib, hsum1, hhs]

private lemma bayesRisk_bool_eq_ofReal_sum_inf {X Z : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z] [Fintype Z] [Nonempty Z]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (P : Kernel Bool X) (hP0 : P false = P₀) (hP1 : P true = P₁)
    (ℓ : Bool → Z → ℝ≥0∞) {C : ℝ≥0} (hℓC : ∀ θ z, ℓ θ z ≤ C)
    (prior : Measure Bool) [IsProbabilityMeasure prior] :
    bayesRisk ℓ P prior =
      ENNReal.ofReal (∑ x : X, Finset.univ.inf' Finset.univ_nonempty
        (fun z ↦ (prior.real {false} * (ℓ false z).toReal) * P₀.real {x} +
          (prior.real {true} * (ℓ true z).toReal) * P₁.real {x})) := by
  let a : Z → ℝ := fun z ↦ prior.real {false} * (ℓ false z).toReal
  let b : Z → ℝ := fun z ↦ prior.real {true} * (ℓ true z).toReal
  have hℓ_ne_top : ∀ θ z, ℓ θ z ≠ ⊤ := fun θ z ↦ ((hℓC θ z).trans_lt ENNReal.coe_lt_top).ne
  have hP_prob : ∀ θ : Bool, IsProbabilityMeasure (P θ) := fun θ ↦ by
    cases θ <;> simp only [hP0, hP1] <;> infer_instance
  have havg : ∀ (κ : Kernel X Z) [IsMarkovKernel κ],
      avgRisk ℓ P κ prior = ENNReal.ofReal (∑ x : X, ∑ z : Z, (κ x).real {z} *
        (a z * P₀.real {x} + b z * P₁.real {x})) := fun κ _ ↦ by
    have hnn : ∀ θ x z, (prior {θ} * (P θ) {x} * (κ x) {z} * ℓ θ z) =
        ENNReal.ofReal
          ((κ x).real {z} * (prior.real {θ} * (ℓ θ z).toReal * (P θ).real {x})) := by
      intro θ x z; have : IsProbabilityMeasure (P θ) := hP_prob θ
      conv_lhs =>
        rw [← ofReal_measureReal (μ := prior), ← ofReal_measureReal (μ := P θ),
          ← ofReal_measureReal (μ := κ x), ← ENNReal.ofReal_toReal (hℓ_ne_top θ z)]
        repeat rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have h1 : avgRisk ℓ P κ prior =
        ∑ θ : Bool, prior {θ} * ∑ x : X, (P θ) {x} * ∑ z : Z, (κ x) {z} * ℓ θ z := by
      rw [avgRisk, lintegral_fintype]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [mul_comm]; congr 1
      rw [Kernel.comp_apply, Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop),
        lintegral_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_comm]; congr 1; rw [lintegral_fintype]
      exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
    rw [h1]; simp_rw [Finset.mul_sum, ← mul_assoc, hnn]
    have hsum_x : ∀ θ : Bool,
        ∑ x : X, ∑ z : Z, ENNReal.ofReal
          ((κ x).real {z} * (prior.real {θ} * (ℓ θ z).toReal * (P θ).real {x})) =
        ENNReal.ofReal (∑ x : X, ∑ z : Z,
          (κ x).real {z} * (prior.real {θ} * (ℓ θ z).toReal * (P θ).real {x})) := fun θ ↦ by
      have hinner (x : X) : ∑ z : Z, ENNReal.ofReal
            ((κ x).real {z} * (prior.real {θ} * (ℓ θ z).toReal * (P θ).real {x})) =
          ENNReal.ofReal (∑ z : Z,
            (κ x).real {z} * (prior.real {θ} * (ℓ θ z).toReal * (P θ).real {x})) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      simp_rw [hinner]
      exact (ENNReal.ofReal_sum_of_nonneg
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity).symm
    simp_rw [hsum_x, Fintype.sum_bool]
    rw [← ENNReal.ofReal_add
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hP0, hP1]; dsimp [a, b]; ring
  refine le_antisymm ?_ ?_
  · choose zOpt _ hzOpt using fun x : X ↦ Finset.exists_min_image Finset.univ
      (fun z ↦ a z * P₀.real {x} + b z * P₁.real {x}) Finset.univ_nonempty
    let κ : Kernel X Z := Kernel.deterministic zOpt Measurable.of_discrete
    have hκ : IsMarkovKernel κ := inferInstance
    refine (iInf₂_le κ hκ).trans_eq ?_
    rw [havg κ]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (zOpt x)
      (fun z _ hz ↦ by simp [κ, Kernel.deterministic_apply, Measure.real,
        Measure.dirac_apply' _ (measurableSet_singleton z), hz.symm]) (by simp)]
    have hκ_one : (κ x).real {zOpt x} = 1 := by
      simp [κ, Kernel.deterministic_apply, Measure.real]
    rw [hκ_one, one_mul]
    exact le_antisymm (Finset.le_inf' _ _ fun z _ ↦ hzOpt x z (Finset.mem_univ z))
      (Finset.inf'_le _ (Finset.mem_univ _))
  · refine le_iInf₂ fun κ hκ ↦ ?_
    rw [havg κ]; refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun x _ ↦ ?_)
    have hsum1 : ∑ z : Z, (κ x).real {z} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    calc Finset.univ.inf' Finset.univ_nonempty (fun z ↦ a z * P₀.real {x} + b z * P₁.real {x})
        = ∑ z : Z, (κ x).real {z} * Finset.univ.inf' Finset.univ_nonempty
            (fun z' ↦ a z' * P₀.real {x} + b z' * P₁.real {x}) := by
              rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ z : Z, (κ x).real {z} * (a z * P₀.real {x} + b z * P₁.real {x}) :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ z)) measureReal_nonneg

private lemma sum_inf_eq_hockeyStickDiv {W Z : Type*} [MeasurableSpace W]
    [DiscreteMeasurableSpace W] [Fintype W] [Fintype Z] [Nonempty Z]
    (M₀ M₁ : Measure W) [IsProbabilityMeasure M₀] [IsProbabilityMeasure M₁]
    (a b : Z → ℝ) (c₀ c₁ : ℝ) (m : ℕ) (w k : Fin m → ℝ) (hk_nn : ∀ j, 0 ≤ k j)
    (hdecomp : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      Finset.univ.inf' Finset.univ_nonempty (fun z ↦ a z * u + b z * v) =
        c₀ * u + c₁ * v + ∑ j : Fin m, w j * min (k j * u) v) :
    ∑ x : W, Finset.univ.inf' Finset.univ_nonempty
      (fun z ↦ a z * M₀.real {x} + b z * M₁.real {x}) =
      c₀ + c₁ + ∑ j : Fin m, w j * (1 - hockeyStickDiv M₁ M₀ (k j)) := by
  simp_rw [hdecomp _ _ measureReal_nonneg measureReal_nonneg, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, mul_one]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_min_eq_one_sub_hockeyStickDiv M₀ M₁ (hk_nn _)]

/-- **Finite-space Blackwell dichotomy**: on finite discrete spaces with `Y` nonempty, pointwise
trade-off dominance `∀ α ∈ [0, 1], tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α` holds if and only if
there exists a Markov kernel `R : Kernel X Y` such that `R ∘ₘ P₀ = Q₀` and `R ∘ₘ P₁ = Q₁`. -/
theorem exists_markovKernel_comp_eq_of_tradeOff_le_finite {X Y : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] :
    (∀ α ∈ Icc (0 : ℝ) 1, tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α) ↔
      ∃ R : Kernel X Y, IsMarkovKernel R ∧ R ∘ₘ P₀ = Q₀ ∧ R ∘ₘ P₁ = Q₁ := by
  have : Fintype X := Fintype.ofFinite X; have : Fintype Y := Fintype.ofFinite Y
  constructor
  · intro hdom
    let P : Kernel Bool X := ⟨fun b ↦ if b then P₁ else P₀, Measurable.of_discrete⟩
    let Q : Kernel Bool Y := ⟨fun b ↦ if b then Q₁ else Q₀, Measurable.of_discrete⟩
    have : IsMarkovKernel P := ⟨fun b ↦ by cases b <;> dsimp [P] <;> infer_instance⟩
    have : IsMarkovKernel Q := ⟨fun b ↦ by cases b <;> dsimp [Q] <;> infer_instance⟩
    have hrisk : ∀ (ℓ : Bool → Y → ℝ≥0∞), (∃ C : ℝ≥0, ∀ θ y, ℓ θ y ≤ C) →
        ∀ (prior : Measure Bool) [IsProbabilityMeasure prior],
          bayesRisk ℓ P prior ≤ bayesRisk ℓ Q prior := by
      intro ℓ ⟨C, hℓC⟩ prior _
      rw [bayesRisk_bool_eq_ofReal_sum_inf P₀ P₁ P rfl rfl ℓ hℓC prior,
        bayesRisk_bool_eq_ofReal_sum_inf Q₀ Q₁ Q rfl rfl ℓ hℓC prior]
      obtain ⟨c₀, c₁, m, w, k, _, _, hw_nn, hk_nn, hdecomp⟩ :=
        concave_piecewise_linear_decomp
          (fun z ↦ prior.real {false} * (ℓ false z).toReal)
          (fun z ↦ prior.real {true} * (ℓ true z).toReal)
          (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      rw [sum_inf_eq_hockeyStickDiv P₀ P₁ _ _ c₀ c₁ m w k hk_nn hdecomp,
        sum_inf_eq_hockeyStickDiv Q₀ Q₁ _ _ c₀ c₁ m w k hk_nn hdecomp]
      refine ENNReal.ofReal_le_ofReal (add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _)
      refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (hw_nn j)
      rw [hockeyStickDiv_eq_sSup_tradeOff P₀ P₁ (hk_nn j),
        hockeyStickDiv_eq_sSup_tradeOff Q₀ Q₁ (hk_nn j)]
      refine csSup_le ⟨1 - k j * 0 - tradeOff Q₀ Q₁ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨α, hα, rfl⟩
      have hbdd : BddAbove ((fun a ↦ 1 - k j * a - tradeOff P₀ P₁ a) '' Icc 0 1) := by
        refine ⟨1, ?_⟩; rintro _ ⟨a, ha, rfl⟩
        linarith [mul_nonneg (hk_nn j) ha.1, tradeOff_nonneg P₀ P₁ a]
      exact (sub_le_sub_left (hdom α hα) _).trans (le_csSup hbdd ⟨α, hα, rfl⟩)
    obtain ⟨R, hR, hcomp⟩ := isBlackwellSufficient_iff.mp
      ((isBlackwellSufficient_iff_bayesRisk_le_finite P Q).mpr hrisk)
    exact ⟨R, hR, (Kernel.ext_iff.mp hcomp false).symm, (Kernel.ext_iff.mp hcomp true).symm⟩
  · rintro ⟨R, _, rfl, rfl⟩ α _; exact tradeOff_le_tradeOff_comp P₀ P₁ R α

end FiniteBlackwellDichotomy

end ProbabilityTheory
