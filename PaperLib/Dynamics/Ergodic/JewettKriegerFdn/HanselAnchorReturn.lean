module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birkhoff Subword-Frequency, Anchor-Recurrence, and Finite-GCD Helpers

This module provides four foundational lemmas used in the inductive stage construction for
Hansel's strictly uniform model theorem (Hansel 1974, Theorem 1):
1. `tendsto_subwordFreq_of_tendsto_birkhoffAverage`: relates Birkhoff averages of word cylinders
   to finite-window subword frequencies.
2. `exists_pos_anc_birkhoff_limit`: guarantees a strictly positive anchor Birkhoff limit on every
   cell of an `HTowerStage` via bounded return heights.
3. `exists_exact_firstReturn_of_forward_recurrent`: builds an exact measurable first-return time
   covering a two-sided invariant set a.e. via a wandering-set argument.
4. `exists_finset_gcd_threshold`: extracts a finite truncation threshold realizing the full `gcd`
   of a nonempty lower-bounded set of positive integers.

## References
* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselAnchorReturn

open Filter Function MeasureTheory Set Finset
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord subwordFreq)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore


section Helpers

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_iterate_eqv (e : X ≃ᵐ X) : ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by rw [Function.iterate_succ]; exact (measurable_iterate_eqv e k).comp e.measurable

omit [MeasurableSpace X] in
private lemma mapsTo_iterate {f : X → X} {s : Set X} (hf : MapsTo f s s) :
    ∀ k : ℕ, MapsTo (f^[k]) s s
  | 0 => mapsTo_id s
  | k + 1 => by rw [Function.iterate_succ]; exact (mapsTo_iterate hf k).comp hf

private lemma iterate_symm_left (e : X ≃ᵐ X) :
    ∀ (k : ℕ) (x : X), (e.symm : X → X)^[k] ((e : X → X)^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, iterate_symm_left e k,
      e.symm_apply_apply]

private lemma iterate_symm_right (e : X ≃ᵐ X) :
    ∀ (k : ℕ) (x : X), (e : X → X)^[k] ((e.symm : X → X)^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, iterate_symm_right e k,
      e.apply_symm_apply]

private lemma measurable_itineraryWord {α : Type*} [MeasurableSpace α]
    (e : X ≃ᵐ X) {π : X → α} (hπ : Measurable π) (W : ℕ) :
    Measurable (fun x => itineraryWord e π W x) :=
  measurable_pi_iff.mpr fun i => hπ.comp (measurable_iterate_eqv e i.1)

/-- Convergence of the Birkhoff average of a word cylinder `{y | itineraryWord e π L y = w}`
implies convergence of `subwordFreq (itineraryWord e π W x) w` to the same limit. -/
theorem tendsto_subwordFreq_of_tendsto_birkhoffAverage {α : Type*} [DecidableEq α]
    (e : X ≃ᵐ X) (π : X → α) {L : ℕ} (w : Fin L → α) {x : X} {c : ℝ}
    (hba : Tendsto (fun W => birkhoffAverage ℝ (e : X → X)
      (({y : X | itineraryWord e π L y = w}).indicator fun _ => (1 : ℝ)) W x) atTop (𝓝 c)) :
    Tendsto (fun W => subwordFreq (itineraryWord e π W x) w) atTop (𝓝 c) := by
  classical
  have hdiff_bound : ∀ W : ℕ, 1 ≤ W →
      |subwordFreq (itineraryWord e π W x) w -
        birkhoffAverage ℝ (e : X → X)
          (({y : X | itineraryWord e π L y = w}).indicator fun _ => (1 : ℝ)) W x| ≤
      (L : ℝ) / (W : ℝ) := by
    intro W hW
    have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
    let A : Finset ℕ := (Finset.range W).filter fun k =>
      k + L ≤ W ∧ itineraryWord e π L (e^[k] x) = w
    let B : Finset ℕ := (Finset.range W).filter fun k => itineraryWord e π L (e^[k] x) = w
    have hsub_eq : subwordFreq (itineraryWord e π W x) w = (A.card : ℝ) / (W : ℝ) := by
      have hsf : subwordFreq (itineraryWord e π W x) w =
          (((Finset.univ : Finset (Fin W)).filter fun k =>
            ∃ h : k.1 + L ≤ W, ∀ i : Fin L,
              itineraryWord e π W x ⟨k.1 + i.1, by omega⟩ = w i).card : ℝ) / (W : ℝ) := rfl
      rw [hsf]
      congr 1
      norm_cast
      refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, A] at hk ⊢
        rcases hk with ⟨hkL, hkw⟩
        refine ⟨k.2, hkL, funext fun j => ?_⟩
        rw [← hkw j]
        change π (e^[j.1] (e^[k.1] x)) = π (e^[k.1 + j.1] x)
        rw [← Function.iterate_add_apply, add_comm]
      · intro k₁ _ k₂ _ heq; exact Fin.ext heq
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range, A] at hk
        rcases hk with ⟨hkW, hkL, hkw⟩
        refine ⟨⟨k, hkW⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hkL, fun j => ?_⟩
        rw [← congrFun hkw j]
        change π (e^[k + j.1] x) = π (e^[j.1] (e^[k] x))
        rw [← Function.iterate_add_apply, add_comm]
    have hba_eq : birkhoffAverage ℝ (e : X → X)
        (({y : X | itineraryWord e π L y = w}).indicator fun _ => (1 : ℝ)) W x =
        (B.card : ℝ) / (W : ℝ) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
      congr 1
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : itineraryWord e π L (e^[k] x) = w
      · simp only [Set.indicator_of_mem (show e^[k] x ∈ {y | itineraryWord e π L y = w} from hk),
          hk, ↓reduceIte]
      · simp only [Set.indicator_of_notMem
          (show e^[k] x ∉ {y | itineraryWord e π L y = w} from hk), hk, ↓reduceIte]
    have hA_sub_B : A ⊆ B := fun k hk => by
      simp only [A, B, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.2⟩
    have hdiff_sub : B \ A ⊆ Finset.Ico (W - L) W := by
      intro k hk
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Ico] at hk ⊢
      have hnot : ¬ k + L ≤ W := fun hle => hk.2 ⟨hk.1.1, hle, hk.1.2⟩
      omega
    have hcard_le : (B \ A).card ≤ L := by
      calc (B \ A).card ≤ (Finset.Ico (W - L) W).card := Finset.card_le_card hdiff_sub
        _ = W - (W - L) := Nat.card_Ico _ _
        _ ≤ L := by omega
    have hcard_BA : B.card = A.card + (B \ A).card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hA_sub_B]
    rw [hsub_eq, hba_eq, ← sub_div, abs_div, abs_of_pos hW_pos]
    refine div_le_div_of_nonneg_right ?_ hW_pos.le
    have hA_le_B : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hA_sub_B
    rw [abs_of_nonpos (sub_nonpos.mpr hA_le_B), neg_sub]
    have : (B.card : ℝ) - (A.card : ℝ) = ((B \ A).card : ℝ) := by
      have hcast : (B.card : ℝ) = (A.card : ℝ) + ((B \ A).card : ℝ) := by exact_mod_cast hcard_BA
      linarith
    rw [this]
    exact_mod_cast hcard_le
  have hzero : Tendsto (fun W : ℕ => (L : ℝ) / (W : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (L : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hdiff_zero : Tendsto (fun W : ℕ => subwordFreq (itineraryWord e π W x) w -
      birkhoffAverage ℝ (e : X → X)
        (({y : X | itineraryWord e π L y = w}).indicator fun _ => (1 : ℝ)) W x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with W hW
    simpa [Real.norm_eq_abs] using hdiff_bound W hW
  simpa using hdiff_zero.add hba

/-- On any cell `S.cell c` of an `HTowerStage`, if `S.base c` is partitioned into finitely many
sets `U i` with Birkhoff limits `f i` at `x ∈ S.cell c`, then some `f i` is strictly positive. -/
theorem exists_pos_anc_birkhoff_limit {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells) {x : X} (hx : x ∈ S.cell c)
    {ι : Type*} [Finite ι] (U : ι → Set X)
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hcov : ⋃ i : ι, U i = S.base c)
    (f : ι → ℝ)
    (hf : ∀ i, Tendsto (fun W => birkhoffAverage ℝ (e : X → X)
      ((U i).indicator fun _ => (1 : ℝ)) W x) atTop (𝓝 (f i))) :
    ∃ i : ι, 0 < f i := by
  classical
  rcases nonempty_fintype ι with ⟨_⟩
  have hsum_tendsto : Tendsto (fun W => ∑ i : ι, birkhoffAverage ℝ (e : X → X)
      ((U i).indicator fun _ => (1 : ℝ)) W x) atTop (𝓝 (∑ i : ι, f i)) := by
    have hgen : ∀ s : Finset ι, Tendsto (fun W => ∑ i ∈ s, birkhoffAverage ℝ (e : X → X)
        ((U i).indicator fun _ => (1 : ℝ)) W x) atTop (𝓝 (∑ i ∈ s, f i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a).add ih
    exact hgen Finset.univ
  have hind_sum : ∀ y : X, ∑ i : ι, (U i).indicator (fun _ => (1 : ℝ)) y =
      (S.base c).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ S.base c
    · rw [Set.indicator_of_mem hy]
      rw [← hcov] at hy
      rcases mem_iUnion.mp hy with ⟨i₀, hi₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp only [Set.indicator_of_mem hi₀]
      · intro j _ hj
        have hnot : y ∉ U j := Set.disjoint_left.mp (hdisj hj.symm) hi₀
        simp only [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · rw [Set.indicator_of_notMem hy]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : y ∉ U i := fun hi => hy (hcov ▸ mem_iUnion.mpr ⟨i, hi⟩)
      simp only [Set.indicator_of_notMem hnot]
  have hba_sum_eq : ∀ W : ℕ, ∑ i : ι, birkhoffAverage ℝ (e : X → X)
      ((U i).indicator fun _ => (1 : ℝ)) W x =
      birkhoffAverage ℝ (e : X → X) ((S.base c).indicator fun _ => (1 : ℝ)) W x := fun W => by
    simp only [birkhoffAverage, birkhoffSum, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hind_sum (e^[k] x)
  have hH_pos : 0 < S.hMax := lt_of_lt_of_le S.hMin_pos S.hMin_le_hMax
  have hvisit : ∀ k : ℕ, ∃ t : ℕ, k ≤ t ∧ t < k + S.hMax ∧ e^[t] x ∈ S.base c := by
    intro k
    have hkx : e^[k] x ∈ S.cell c := mapsTo_iterate (S.mapsTo_cell c) k hx
    rcases S.cell_covered c (e^[k] x) hkx with ⟨b, hb, j, hj, hjb⟩
    have hret_le : S.ret c b ≤ S.hMax := (S.ret_bounds c b hb).2
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨k, le_rfl, by omega, ?_⟩
      simpa using hjb.symm ▸ hb
    · refine ⟨k + (S.ret c b - j), by omega, by omega, ?_⟩
      rw [add_comm, Function.iterate_add_apply, ← hjb, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (le_of_lt hj)]
      exact (S.ret_spec c b hb).1
  have hlower : ∀ W : ℕ, S.hMax ≤ W →
      1 / (2 * (S.hMax : ℝ)) ≤
        birkhoffAverage ℝ (e : X → X) ((S.base c).indicator fun _ => (1 : ℝ)) W x := by
    intro W hW
    have hW_pos : (0 : ℝ) < (W : ℝ) := by
      have : 0 < W := lt_of_lt_of_le hH_pos hW
      positivity
    let q : ℕ := W / S.hMax
    have hq_pos : 1 ≤ q := Nat.div_pos hW hH_pos
    have hcard_ge : q ≤ ((Finset.range W).filter fun t => e^[t] x ∈ S.base c).card := by
      let f_hit : ℕ → ℕ := fun m => (hvisit (m * S.hMax)).choose
      have hf_spec : ∀ m, m * S.hMax ≤ f_hit m ∧ f_hit m < m * S.hMax + S.hMax ∧
          e^[f_hit m] x ∈ S.base c := fun m => (hvisit (m * S.hMax)).choose_spec
      rw [← Finset.card_range q]
      refine Finset.card_le_card_of_injOn f_hit ?_ ?_
      · intro m hm
        have hm_lt : m < q := Finset.mem_range.mp hm
        have hspec := hf_spec m
        have hlt_W : f_hit m < W := by
          have h1 : (m + 1) * S.hMax ≤ q * S.hMax := Nat.mul_le_mul_right S.hMax hm_lt
          have h2 : q * S.hMax ≤ W := Nat.div_mul_le_self W S.hMax
          nlinarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_W, hspec.2.2⟩
      · intro m₁ _ m₂ _ heq
        have h1 := hf_spec m₁
        have h2 := hf_spec m₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m₁ + 1) * S.hMax ≤ m₂ * S.hMax := Nat.mul_le_mul_right S.hMax hlt
          nlinarith
        · have : (m₂ + 1) * S.hMax ≤ m₁ * S.hMax := Nat.mul_le_mul_right S.hMax hgt
          nlinarith
    have hba_eq : birkhoffAverage ℝ (e : X → X) ((S.base c).indicator fun _ => (1 : ℝ)) W x =
        (((Finset.range W).filter fun t => e^[t] x ∈ S.base c).card : ℝ) / (W : ℝ) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
      congr 1
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : e^[t] x ∈ S.base c
      · simp only [Set.indicator_of_mem ht, ht, ↓reduceIte]
      · simp only [Set.indicator_of_notMem ht, ht, ↓reduceIte]
    rw [hba_eq]
    have hW_le : W ≤ 2 * q * S.hMax := by
      have hdiv : S.hMax * q + W % S.hMax = W := Nat.div_add_mod W S.hMax
      have hmod := Nat.mod_lt W hH_pos
      nlinarith
    have hH_posR : (0 : ℝ) < (S.hMax : ℝ) := Nat.cast_pos.mpr hH_pos
    rw [div_le_div_iff₀ (by positivity) hW_pos]
    have h1 : (W : ℝ) ≤ (2 * (S.hMax : ℝ)) * (q : ℝ) := by
      have : (W : ℝ) ≤ (2 * q * S.hMax : ℕ) := by exact_mod_cast hW_le
      push_cast at this
      linarith
    have h2 : (q : ℝ) ≤ (((Finset.range W).filter fun t => e^[t] x ∈ S.base c).card : ℝ) := by
      exact_mod_cast hcard_ge
    nlinarith
  have hsum_ge : 1 / (2 * (S.hMax : ℝ)) ≤ ∑ i : ι, f i := by
    refine ge_of_tendsto hsum_tendsto ?_
    filter_upwards [eventually_ge_atTop S.hMax] with W hW
    rw [hba_sum_eq W]
    exact hlower W hW
  have hsum_pos : 0 < ∑ i : ι, f i := lt_of_lt_of_le (by positivity) hsum_ge
  by_contra hnot
  push Not at hnot
  have hle0 : ∑ i : ι, f i ≤ 0 := Finset.sum_nonpos fun i _ => hnot i
  linarith

/-- Exact measurable first-return time to `U₀ ⊆ D` with a.e. covering of `D`, assuming every point
of the two-sided invariant set `D` eventually enters `U₀` under positive iterates of `e`. -/
theorem exists_exact_firstReturn_of_forward_recurrent
    (e : X ≃ᵐ X) (μ : Measure X) [IsFiniteMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    {D U₀ : Set X} (_hD_fwd : MapsTo e D D) (_hD_bwd : MapsTo e.symm D D)
    (hU₀_m : MeasurableSet U₀) (hU₀_sub : U₀ ⊆ D)
    (hrec : ∀ x ∈ D, ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ U₀) :
    ∃ R_U : X → ℕ,
      Measurable R_U ∧
      (∀ u ∈ U₀, 1 ≤ R_U u) ∧
      (∀ u ∈ U₀, e^[R_U u] u ∈ U₀ ∧ ∀ k, 0 < k → k < R_U u → e^[k] u ∉ U₀) ∧
      μ (D \ ⋃ u ∈ U₀, ⋃ k ∈ Finset.range (R_U u), {(e : X → X)^[k] u}) = 0 := by
  classical
  let R_U : X → ℕ := fun x => if h : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ U₀ then Nat.find h else 1
  have hR_m : Measurable R_U := by
    refine measurable_to_countable' fun r => ?_
    rcases r with _ | r'
    · have hemp : R_U ⁻¹' {0} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h0
        dsimp only [R_U] at h0
        split_ifs at h0 with h
        · have := (Nat.find_spec h).1; omega
      rw [hemp]; exact MeasurableSet.empty
    · rcases r' with _ | r''
      · have heq : R_U ⁻¹' {1} =
            ((e : X → X)^[1] ⁻¹' U₀) ∪ (⋃ k : ℕ, (e : X → X)^[k + 1] ⁻¹' U₀)ᶜ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
            Set.mem_iUnion]
          dsimp only [R_U]
          constructor
          · intro hx
            by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ U₀
            · simp only [hex, ↓reduceDIte] at hx
              left
              have hsp := (Nat.find_spec hex).2
              rwa [hx] at hsp
            · right; push Not at hex ⊢
              intro k; exact hex (k + 1) (Nat.succ_pos k)
          · rintro (h1 | hnone)
            · have hex : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ U₀ := ⟨1, le_rfl, h1⟩
              simp only [hex, ↓reduceDIte]
              have hle : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨le_rfl, h1⟩
              have hge : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
              omega
            · have hnot : ¬ ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ U₀ := by
                rintro ⟨k, hk1, hkx⟩
                obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
                exact hnone ⟨k', hkx⟩
              simp only [hnot, ↓reduceDIte]
        rw [heq]
        exact (measurable_iterate_eqv e 1 hU₀_m).union
          (MeasurableSet.iUnion fun k => measurable_iterate_eqv e (k + 1) hU₀_m).compl
      · let r : ℕ := r'' + 2
        have heq : R_U ⁻¹' {r} =
            ((e : X → X)^[r] ⁻¹' U₀) ∩ ⋂ k ∈ Finset.Ico 1 r, ((e : X → X)^[k] ⁻¹' U₀)ᶜ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
            Finset.mem_Ico, Set.mem_compl_iff]
          dsimp only [R_U]
          constructor
          · intro hx
            have hex : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ U₀ := by
              by_contra hnot
              simp only [hnot, ↓reduceDIte] at hx
              omega
            simp only [hex, ↓reduceDIte] at hx
            refine ⟨by rw [← hx]; exact (Nat.find_spec hex).2, fun k ⟨hk1, hkr⟩ hmem => ?_⟩
            have hle : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk1, hmem⟩
            omega
          · rintro ⟨hr_mem, hnone⟩
            have hex : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ U₀ := ⟨r, by omega, hr_mem⟩
            simp only [hex, ↓reduceDIte]
            have hle : Nat.find hex ≤ r := Nat.find_min' hex ⟨by omega, hr_mem⟩
            have hsp := Nat.find_spec hex
            by_contra hne
            have hlt : Nat.find hex < r := by omega
            exact hnone (Nat.find hex) ⟨hsp.1, hlt⟩ hsp.2
        rw [heq]
        exact (measurable_iterate_eqv e r hU₀_m).inter
          (Finset.measurableSet_biInter (Finset.Ico 1 r) fun k _ =>
            (measurable_iterate_eqv e k hU₀_m).compl)
  have hR_pos : ∀ u ∈ U₀, 1 ≤ R_U u := fun u hu => by
    have hex := hrec u (hU₀_sub hu)
    simp only [R_U, hex, ↓reduceDIte]
    exact (Nat.find_spec hex).1
  have hR_spec : ∀ u ∈ U₀,
      e^[R_U u] u ∈ U₀ ∧ ∀ k, 0 < k → k < R_U u → e^[k] u ∉ U₀ := fun u hu => by
    have hex := hrec u (hU₀_sub hu)
    simp only [R_U, hex, ↓reduceDIte]
    refine ⟨(Nat.find_spec hex).2, fun k hk1 hk2 hmem => ?_⟩
    exact Nat.find_min hex hk2 ⟨hk1, hmem⟩
  -- Prove a.e. covering via wandering set `F₀ := U₀ ∩ ⋂ j ≥ 1, (e.symm)^[j] ⁻¹' U₀ᶜ`
  have hcov0 : μ (D \ ⋃ u ∈ U₀, ⋃ k ∈ Finset.range (R_U u), {(e : X → X)^[k] u}) = 0 := by
    let F₀ : Set X := U₀ ∩ ⋂ j : ℕ, ((e.symm : X → X)^[j + 1] ⁻¹' U₀)ᶜ
    have hF₀_m : MeasurableSet F₀ := hU₀_m.inter
      (MeasurableSet.iInter fun j => (measurable_iterate_eqv e.symm (j + 1) hU₀_m).compl)
    have hF₀_disj : Pairwise fun m n : ℕ =>
        Disjoint ((e : X → X)^[m] '' F₀) ((e : X → X)^[n] '' F₀) := by
      intro m n hne
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hback : (e.symm : X → X)^[n - m] u₁ = u₂ := by
          apply e.injective.iterate n
          have h1 : (e : X → X)^[m + (n - m)] ((e.symm : X → X)^[n - m] u₁) =
              (e : X → X)^[m] u₁ := by
            rw [Function.iterate_add_apply, iterate_symm_right e (n - m) u₁]
          rw [Nat.add_sub_of_le (le_of_lt hlt)] at h1
          exact h1.trans hEq.symm
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - m ≠ 0)
        rw [Nat.succ_eq_add_one] at hd
        have hnot := mem_iInter.mp hu₁.2 d
        rw [Set.mem_compl_iff, Set.mem_preimage, ← hd, hback] at hnot
        exact hnot hu₂.1
      · have hback : (e.symm : X → X)^[m - n] u₂ = u₁ := by
          apply e.injective.iterate m
          have h1 : (e : X → X)^[n + (m - n)] ((e.symm : X → X)^[m - n] u₂) =
              (e : X → X)^[n] u₂ := by
            rw [Function.iterate_add_apply, iterate_symm_right e (m - n) u₂]
          rw [Nat.add_sub_of_le (le_of_lt hgt)] at h1
          exact h1.trans hEq
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - n ≠ 0)
        rw [Nat.succ_eq_add_one] at hd
        have hnot := mem_iInter.mp hu₂.2 d
        rw [Set.mem_compl_iff, Set.mem_preimage, ← hd, hback] at hnot
        exact hnot hu₁.1
    have hF₀_zero : μ F₀ = 0 := by
      have himg : ∀ n : ℕ, (e : X → X)^[n] '' F₀ = (e.symm : X → X)^[n] ⁻¹' F₀ := fun n => by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; rwa [iterate_symm_left e n u]
        · intro hy; exact ⟨(e.symm : X → X)^[n] y, hy, iterate_symm_right e n y⟩
      have hmeas_eq : ∀ n : ℕ, μ ((e : X → X)^[n] '' F₀) = μ F₀ := fun n => by
        rw [himg n]
        exact (hmp.symm.iterate n).measure_preimage hF₀_m.nullMeasurableSet
      have htsum : ∑' n : ℕ, μ ((e : X → X)^[n] '' F₀) ≤ μ Set.univ := by
        rw [← measure_iUnion hF₀_disj fun n => by
          rw [himg n]; exact measurable_iterate_eqv e.symm n hF₀_m]
        exact measure_mono (subset_univ _)
      simp_rw [hmeas_eq] at htsum
      by_contra hpos
      have htop : (∑' _ : ℕ, μ F₀) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hpos
      rw [htop] at htsum
      exact measure_ne_top μ Set.univ (top_le_iff.mp htsum)
    have hsub : D \ (⋃ u ∈ U₀, ⋃ k ∈ Finset.range (R_U u), {(e : X → X)^[k] u}) ⊆
        ⋃ k : ℕ, (e : X → X)^[k + 1] ⁻¹' F₀ := by
      intro x ⟨hxD, hxNot⟩
      have hno_past : ∀ j : ℕ, (e.symm : X → X)^[j] x ∉ U₀ := by
        intro j hj
        have hex : ∃ m : ℕ, (e.symm : X → X)^[m] x ∈ U₀ := ⟨j, hj⟩
        let m₀ : ℕ := Nat.find hex
        have hm₀_mem : (e.symm : X → X)^[m₀] x ∈ U₀ := Nat.find_spec hex
        apply hxNot
        refine mem_iUnion.mpr ⟨(e.symm : X → X)^[m₀] x, mem_iUnion.mpr ⟨hm₀_mem,
          mem_iUnion.mpr ⟨m₀, mem_iUnion.mpr ⟨Finset.mem_range.mpr ?_,
            Set.mem_singleton_iff.mpr (iterate_symm_right e m₀ x).symm⟩⟩⟩⟩
        rcases Nat.eq_zero_or_pos m₀ with hm0 | hm_pos
        · rw [hm0] at hm₀_mem ⊢; exact hR_pos _ hm₀_mem
        · by_contra hge
          push Not at hge
          have hret := (hR_spec _ hm₀_mem).1
          have hpos_r := hR_pos _ hm₀_mem
          have hlt_m : m₀ - R_U ((e.symm : X → X)^[m₀] x) < m₀ := by omega
          have hmem' : (e.symm : X → X)^[m₀ - R_U ((e.symm : X → X)^[m₀] x)] x ∈ U₀ := by
            have heq : (e.symm : X → X)^[m₀ - R_U ((e.symm : X → X)^[m₀] x)] x =
                e^[R_U ((e.symm : X → X)^[m₀] x)] ((e.symm : X → X)^[m₀] x) := by
              apply e.injective.iterate (m₀ - R_U ((e.symm : X → X)^[m₀] x))
              rw [iterate_symm_right e, ← Function.iterate_add_apply, Nat.sub_add_cancel hge,
                iterate_symm_right e]
            rwa [heq]
          exact Nat.find_min hex hlt_m hmem'
      have hex_fwd := hrec x hxD
      let k₀ : ℕ := Nat.find hex_fwd
      have hk₀_pos : 1 ≤ k₀ := (Nat.find_spec hex_fwd).1
      have hk₀_mem : e^[k₀] x ∈ U₀ := (Nat.find_spec hex_fwd).2
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
      rw [Nat.succ_eq_add_one] at hk'
      refine mem_iUnion.mpr ⟨k', ?_⟩
      rw [Set.mem_preimage, ← hk']
      refine ⟨hk₀_mem, mem_iInter.mpr fun j => ?_⟩
      rw [Set.mem_compl_iff, Set.mem_preimage]
      by_cases hjlt : j + 1 < k₀
      · have heq : (e.symm : X → X)^[j + 1] (e^[k₀] x) = e^[k₀ - (j + 1)] x := by
          apply e.injective.iterate (j + 1)
          rw [iterate_symm_right e, ← Function.iterate_add_apply, add_comm,
            Nat.sub_add_cancel (le_of_lt hjlt)]
        rw [heq]
        intro hmem
        exact Nat.find_min hex_fwd (show k₀ - (j + 1) < k₀ by omega) ⟨by omega, hmem⟩
      · have heq : (e.symm : X → X)^[j + 1] (e^[k₀] x) = (e.symm : X → X)^[j + 1 - k₀] x := by
          have hadd : j + 1 = (j + 1 - k₀) + k₀ := by omega
          conv_lhs => rw [hadd, Function.iterate_add_apply, iterate_symm_left e k₀ x]
        rw [heq]
        exact hno_past (j + 1 - k₀)
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    rw [(hmp.iterate (k + 1)).measure_preimage hF₀_m.nullMeasurableSet]
    exact hF₀_zero
  exact ⟨R_U, hR_m, hR_pos, hR_spec, hcov0⟩

/-- Any nonempty set `S ⊆ ℕ` bounded below by `K ≥ 1` has a threshold `N` such that the `gcd` of
`S ∩ [K, N]` divides every element of `S`. -/
theorem exists_finset_gcd_threshold {K : ℕ} (hK : 1 ≤ K) {S : Set ℕ} [DecidablePred (· ∈ S)]
    (hS_ne : S.Nonempty) (hS_min : ∀ r ∈ S, K ≤ r) :
    ∃ N : ℕ, (∃ r ∈ Finset.Icc K N, r ∈ S) ∧
      ∀ r ∈ S, ((Finset.Icc K N).filter fun s => s ∈ S).gcd id ∣ r := by
  classical
  have hex_g : ∃ g : ℕ, ∃ F : Finset ℕ, F.Nonempty ∧ (∀ r ∈ F, r ∈ S) ∧ F.gcd id = g := by
    rcases hS_ne with ⟨r₀, hr₀⟩
    exact ⟨r₀, {r₀}, Finset.singleton_nonempty r₀, by simpa using hr₀, by simp⟩
  let g : ℕ := Nat.find hex_g
  rcases Nat.find_spec hex_g with ⟨F, hF_ne, hF_sub, hF_gcd_raw⟩
  have hF_gcd : F.gcd id = g := hF_gcd_raw
  have hg_pos : 0 < g := by
    rcases hF_ne with ⟨r₀, hr₀⟩
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by omega) (hS_min r₀ (hF_sub r₀ hr₀))
    exact Nat.pos_of_ne_zero fun hg0 => by
      have hd : F.gcd id ∣ r₀ := Finset.gcd_dvd (f := id) hr₀
      rw [hF_gcd, hg0, zero_dvd_iff] at hd
      exact hr₀_pos.ne' hd
  have hg_dvd : ∀ r ∈ S, g ∣ r := by
    intro r hr
    let F' : Finset ℕ := insert r F
    have hF'_ne : F'.Nonempty := Finset.insert_nonempty r F
    have hF'_sub : ∀ s ∈ F', s ∈ S := fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hsF
      · exact hr
      · exact hF_sub s hsF
    have hgcd_le : F'.gcd id ≤ g := by
      rw [← hF_gcd]
      have hd : F'.gcd id ∣ F.gcd id := Finset.dvd_gcd fun s hs =>
        Finset.gcd_dvd (Finset.mem_insert_of_mem hs)
      exact Nat.le_of_dvd (hF_gcd ▸ hg_pos) hd
    have hgcd_ge : g ≤ F'.gcd id := Nat.find_min' hex_g ⟨F', hF'_ne, hF'_sub, rfl⟩
    have hgcd_eq : F'.gcd id = g := le_antisymm hgcd_le hgcd_ge
    rw [← hgcd_eq]
    exact Finset.gcd_dvd (f := id) (Finset.mem_insert_self r F)
  let N : ℕ := F.sup id
  have hF_sub_Icc : F ⊆ (Finset.Icc K N).filter fun s => s ∈ S := fun s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS_min s (hF_sub s hs), Finset.le_sup (f := id) hs⟩,
      hF_sub s hs⟩
  refine ⟨N, ?_, fun r hr => ?_⟩
  · rcases hF_ne with ⟨r₀, hr₀⟩
    exact ⟨r₀, (Finset.mem_filter.mp (hF_sub_Icc hr₀)).1, hF_sub r₀ hr₀⟩
  · have hd1 : ((Finset.Icc K N).filter fun s => s ∈ S).gcd id ∣ g := by
      rw [← hF_gcd]
      exact Finset.dvd_gcd fun s hs => Finset.gcd_dvd (hF_sub_Icc hs)
    exact dvd_trans hd1 (hg_dvd r hr)

end Helpers

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselAnchorReturn
