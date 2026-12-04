module

public import PaperLib.Dynamics.ConformalIFS.GibbsMultifractalInterior

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.MeasureTheory.Geometric.MeasureDimension
import Mathlib.Probability.ProductMeasure

/-!
# Endpoint Multifractal Lower Bounds for Gibbs Pushforwards on 1D Conformal IFSs

This module establishes the non-degenerate endpoint lower bounds (`α = birkhoffRatioLower φ ψ` or
`α = birkhoffRatioUpper φ ψ` when `α₋ < α₊`) for the Jaerisch–Sumi multifractal formalism on
1D conformal IFSs.

## Main ideas

Given an endpoint `α ∈ {α₋, α₊}` with `α₋ < α₊`:
1. Select interior target slopes `α_k ∈ (α₋, α₊)` converging to `α`, together with equilibrium
   measures `μ_{q_k}` (`-β'(q_k) = α_k`, `(∫ η_k dμ_{q_k}) / (∫ φ dμ_{q_k}) = β*(α_k)`).
2. Fix an interior-mapped length-2 word `w₀` and extract, for each stage `k`, a large block length
   `L_k` and finite nonempty family `G_k ⊆ (Fin L_k → ι)` of blocks prefixed by `w₀` on which
   Birkhoff sums of `φ`, `ψ`, and log-normalized `μ_{q_k}`-probabilities stay uniformly `ε_k`-close
   to their ergodic expectations (`GoodStageData`).
3. Concatenate blocks according to a rapidly growing repetition schedule `R_k` and form the
   non-stationary product probability measure `P_prod = Measure.infinitePi P_blk` on
   `∀ m, Fin (L m) → ι` and its pushforward `ν_star` onto `ℝ`. By equal-length cylinder
   disjointness (`wordMap_image_Ioo_disjoint_image_Icc`), `le_lowerPointwiseDim_of_ball_hitSeq`, and
   `lowerPointwiseDim_map_codingMap_eq_of_hitSeq`, `ν_star`-almost every point lies in
   `lowerPointwiseDimLevelSet ν α` with `lowerPointwiseDim ν_star x ≥ ENNReal.ofReal (β*(α))`.

## Main declarations

- `Dynamics.le_dimH_lowerPointwiseDimLevelSet_map_codingMap_endpoints`
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace Dynamics

/-! ### 1. Disjointness of Open and Closed Equal-Length Cylinders -/

section CylinderDisjointness

private lemma wordMap_image_Ioo_disjoint_image_Icc {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ}
    {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) {u v : Word ι} (hlen : u.length = v.length)
    (hne : u ≠ v) :
    Disjoint (wordMap Φ u '' Ioo a b) (wordMap Φ v '' Icc a b) := by
  have hu_nopref : ¬ u <+: v := by
    rintro ⟨w, hw⟩
    have hwl : w.length = 0 := by
      have := congrArg List.length hw
      simp only [List.length_append] at this; omega
    exact hne (by rw [← hw, List.length_eq_zero_iff.mp hwl, List.append_nil])
  have hv_nopref : ¬ v <+: u := by
    rintro ⟨w, hw⟩
    have hwl : w.length = 0 := by
      have := congrArg List.length hw
      simp only [List.length_append] at this; omega
    exact hne (Eq.symm (by rw [← hw, List.length_eq_zero_iff.mp hwl, List.append_nil]))
  have hdisj_Ioo : Disjoint (wordMap Φ u '' Ioo a b) (wordMap Φ v '' Ioo a b) := by
    rw [← interior_Icc]
    exact h.wordMap_osc_pairwise ⟨hu_nopref, hv_nopref⟩
  have hopen_u : IsOpen (wordMap Φ u '' Ioo a b) := by
    rw [h.wordMap_image_Ioo_eq_Ioo u]; exact isOpen_Ioo
  have hcl_v : closure (wordMap Φ v '' Ioo a b) = wordMap Φ v '' Icc a b := by
    rw [h.wordMap_image_Ioo_eq_Ioo v, h.wordMap_image_Icc_eq_Icc v,
      closure_Ioo (min_lt_max.mpr (h.wordMap_endpoints_ne v)).ne]
  rw [← hcl_v]
  exact hdisj_Ioo.closure_right hopen_u

end CylinderDisjointness

/-! ### 2. Variable-Length Block Concatenation, Schedule Arithmetic, and Block Ratio Limit -/

section BlockConcatenation

private lemma seqRestrict_eq_list_ofFn {ι : Type*} (f : ℕ → ι) (n : ℕ) :
    seqRestrict f n = List.ofFn fun j : Fin n ↦ f j.1 := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih => rw [seqRestrict_succ, List.ofFn_succ]; congr 1; exact ih _

private def blockStart (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => blockStart L m + L m

private lemma blockStart_strictMono {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m) :
    StrictMono (blockStart L) :=
  strictMono_nat_of_lt_succ fun m ↦ by have := hL m; simp only [blockStart]; omega

private lemma exists_lt_blockStart_succ {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m) (n : ℕ) :
    ∃ m : ℕ, n < blockStart L (m + 1) :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) ((blockStart_strictMono hL).id_le (n + 1))⟩

private noncomputable def blockOf (L : ℕ → ℕ) (hL : ∀ m : ℕ, 1 ≤ L m) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_lt_blockStart_succ hL n)

private lemma lt_blockStart_blockOf_succ {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m) (n : ℕ) :
    n < blockStart L (blockOf L hL n + 1) := by
  classical
  exact Nat.find_spec (exists_lt_blockStart_succ hL n)

private lemma blockStart_blockOf_le {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m) (n : ℕ) :
    blockStart L (blockOf L hL n) ≤ n := by
  classical
  cases hb : blockOf L hL n with
  | zero => simp [blockStart]
  | succ m =>
    have hm_lt : m < blockOf L hL n := by omega
    have hnot := Nat.find_min (exists_lt_blockStart_succ hL n) hm_lt
    exact Nat.le_of_not_lt (by simpa [hb] using hnot)

private lemma blockOf_eq_of_mem {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m) {m n : ℕ}
    (hlo : blockStart L m ≤ n) (hhi : n < blockStart L (m + 1)) :
    blockOf L hL n = m := by
  have hmono := (blockStart_strictMono hL).monotone
  have h1 := blockStart_blockOf_le hL n
  have h2 := lt_blockStart_blockOf_succ hL n
  rcases lt_trichotomy (blockOf L hL n) m with hlt | rfl | hgt
  · have := hmono (show blockOf L hL n + 1 ≤ m by omega); omega
  · rfl
  · have := hmono (show m + 1 ≤ blockOf L hL n by omega); omega

private lemma blockOf_blockStart_add {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m) (m r : ℕ)
    (hr : r < L m) : blockOf L hL (blockStart L m + r) = m :=
  blockOf_eq_of_mem hL (Nat.le_add_right _ _) (by simp [blockStart]; omega)

private noncomputable def concatSeq {ι : Type*} {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m)
    (v : ∀ m : ℕ, Fin (L m) → ι) (n : ℕ) : ι :=
  v (blockOf L hL n) ⟨n - blockStart L (blockOf L hL n), by
    have h1 := blockStart_blockOf_le hL n
    have h2 := lt_blockStart_blockOf_succ hL n
    simp only [blockStart] at h2; omega⟩

private lemma concatSeq_blockStart_add {ι : Type*} {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m)
    (v : ∀ m : ℕ, Fin (L m) → ι) (m r : ℕ) (hr : r < L m) :
    concatSeq hL v (blockStart L m + r) = v m ⟨r, hr⟩ := by
  have hbo := blockOf_blockStart_add hL m r hr
  simp only [concatSeq]
  congr 1
  exact (Fin.heq_ext_iff (by rw [hbo])).mpr (by simp [hbo])

private lemma seqRestrict_concatSeq_eq_iff {ι : Type*} {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m)
    (u v : ∀ m : ℕ, Fin (L m) → ι) (j : ℕ) :
    seqRestrict (concatSeq hL u) (blockStart L j) =
      seqRestrict (concatSeq hL v) (blockStart L j) ↔ ∀ m < j, u m = v m := by
  constructor
  · intro heq m hm
    ext r
    have hlt_M : blockStart L m + r.1 < blockStart L j := by
      have h1 : blockStart L m + r.1 < blockStart L (m + 1) := by
        simp only [blockStart]; have := r.2; omega
      exact h1.trans_le ((blockStart_strictMono hL).monotone (by omega))
    rw [seqRestrict_eq_list_ofFn, seqRestrict_eq_list_ofFn] at heq
    have hcongr := congrArg (fun w : Word ι ↦ w[blockStart L m + r.1]?) heq
    simp only [List.getElem?_ofFn, hlt_M, ↓reduceDIte, Option.some.injEq] at hcongr
    rwa [concatSeq_blockStart_add hL u m r.1 r.2, concatSeq_blockStart_add hL v m r.1 r.2] at hcongr
  · intro huv
    rw [seqRestrict_eq_list_ofFn, seqRestrict_eq_list_ofFn]
    refine List.ext_getElem (by simp) fun n hn _ ↦ ?_
    simp only [List.length_ofFn] at hn
    simp only [List.getElem_ofFn]
    have hbo_lt : blockOf L hL n < j := by
      by_contra hge; push Not at hge
      have h1 := (blockStart_strictMono hL).monotone hge
      have h2 := blockStart_blockOf_le hL n
      omega
    simp only [concatSeq, huv _ hbo_lt]

private lemma measurable_concatFull {ι : Type*} [MeasurableSpace ι] {L : ℕ → ℕ}
    (hL : ∀ m : ℕ, 1 ≤ L m) :
    Measurable (fun v : ∀ m : ℕ, Fin (L m) → ι ↦
      (⟨concatSeq hL v, fun _ ↦ trivial⟩ : OneSidedMarkovSpace (FullRel ι))) := by
  refine Measurable.subtype_mk ?_
  rw [measurable_pi_iff]
  intro n
  have hpi : (fun v : ∀ m : ℕ, Fin (L m) → ι ↦ concatSeq hL v n) =
      (fun w : Fin (L (blockOf L hL n)) → ι ↦
        w ⟨n - blockStart L (blockOf L hL n), by
          have h1 := blockStart_blockOf_le hL n
          have h2 := lt_blockStart_blockOf_succ hL n
          simp only [blockStart] at h2; omega⟩) ∘
        Function.eval (blockOf L hL n) := rfl
  rw [hpi]
  exact (measurable_pi_apply _).comp (measurable_pi_apply (blockOf L hL n))

private noncomputable def stageCounts (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => Nat.ceil ((2 : ℝ) * (L 1 : ℝ)) + 1
  | k + 1 =>
    ((k + 2) * ((∑ i : Fin (k + 1), stageCounts L i.1 * L i.1) + L (k + 2))) + 1

private lemma stageCounts_zero (L : ℕ → ℕ) :
    stageCounts L 0 = Nat.ceil ((2 : ℝ) * (L 1 : ℝ)) + 1 := by
  rw [stageCounts]

private lemma stageCounts_succ (L : ℕ → ℕ) (k : ℕ) :
    stageCounts L (k + 1) =
      ((k + 2) * ((∑ i ∈ Finset.range (k + 1), stageCounts L i * L i) + L (k + 2))) + 1 := by
  rw [stageCounts]
  congr 3
  exact Fin.sum_univ_eq_sum_range (fun i ↦ stageCounts L i * L i) (k + 1)

private lemma stageCounts_pos (L : ℕ → ℕ) (k : ℕ) : 1 ≤ stageCounts L k := by
  cases k with
  | zero => rw [stageCounts_zero]; omega
  | succ k => rw [stageCounts_succ]; omega

private lemma stageCounts_mul_ge (L : ℕ → ℕ) (hL : ∀ m : ℕ, 1 ≤ L m) (k : ℕ) :
    (k + 1) * ((∑ i ∈ Finset.range k, stageCounts L i * L i) + L (k + 1)) ≤
      stageCounts L k * L k := by
  cases k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add, zero_add, one_mul, stageCounts_zero]
    have hL0 : 1 ≤ L 0 := hL 0
    have h1 : L 1 ≤ Nat.ceil ((2 : ℝ) * (L 1 : ℝ)) + 1 := by
      have hceil : (L 1 : ℝ) ≤ (Nat.ceil ((2 : ℝ) * (L 1 : ℝ)) : ℝ) := by
        have h2 : (L 1 : ℝ) ≤ 2 * (L 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (L 1)]
        exact h2.trans (Nat.le_ceil _)
      have hnat : L 1 ≤ Nat.ceil ((2 : ℝ) * (L 1 : ℝ)) := by exact_mod_cast hceil
      omega
    calc L 1 ≤ Nat.ceil ((2 : ℝ) * (L 1 : ℝ)) + 1 := h1
      _ = (Nat.ceil ((2 : ℝ) * (L 1 : ℝ)) + 1) * 1 := (mul_one _).symm
      _ ≤ (Nat.ceil ((2 : ℝ) * (L 1 : ℝ)) + 1) * L 0 := Nat.mul_le_mul_left _ hL0
  | succ k =>
    have hLk : 1 ≤ L (k + 1) := hL (k + 1)
    rw [stageCounts_succ]
    calc (k + 1 + 1) * ((∑ i ∈ Finset.range (k + 1), stageCounts L i * L i) + L (k + 1 + 1))
        ≤ ((k + 2) * ((∑ i ∈ Finset.range (k + 1), stageCounts L i * L i) +
            L (k + 2))) + 1 := Nat.le_succ _
      _ = (((k + 2) * ((∑ i ∈ Finset.range (k + 1), stageCounts L i * L i) +
            L (k + 2))) + 1) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hLk

private def stageStart (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => stageStart R k + R k

private lemma stageStart_strictMono {R : ℕ → ℕ} (hR : ∀ k : ℕ, 1 ≤ R k) :
    StrictMono (stageStart R) :=
  strictMono_nat_of_lt_succ fun k ↦ by have := hR k; simp only [stageStart]; omega

private noncomputable def stageOf (R : ℕ → ℕ) (hR : ∀ k : ℕ, 1 ≤ R k) (m : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m)
    ((stageStart_strictMono hR).id_le (m + 1))⟩ : ∃ k : ℕ, m < stageStart R (k + 1))

private lemma stageOf_spec {R : ℕ → ℕ} (hR : ∀ k : ℕ, 1 ≤ R k) (m : ℕ) :
    stageStart R (stageOf R hR m) ≤ m ∧ m < stageStart R (stageOf R hR m + 1) := by
  classical
  have hex : ∃ k : ℕ, m < stageStart R (k + 1) :=
    ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) ((stageStart_strictMono hR).id_le (m + 1))⟩
  have h2 : m < stageStart R (stageOf R hR m + 1) := Nat.find_spec hex
  have h1 : stageStart R (stageOf R hR m) ≤ m := by
    cases hk : stageOf R hR m with
    | zero => simp [stageStart]
    | succ p =>
      exact Nat.le_of_not_lt (by
        have := Nat.find_min hex (show p < stageOf R hR m by omega)
        simpa [hk] using this)
  exact ⟨h1, h2⟩

private lemma stageOf_monotone {R : ℕ → ℕ} (hR : ∀ k : ℕ, 1 ≤ R k) :
    Monotone (stageOf R hR) := fun m n hmn ↦ by
  by_contra hlt; push Not at hlt
  have hm := (stageOf_spec hR m).1
  have hn := (stageOf_spec hR n).2
  have hmono := (stageStart_strictMono hR).monotone (show stageOf R hR n + 1 ≤ stageOf R hR m by
    omega)
  omega

private lemma stageOf_eq_of_mem {R : ℕ → ℕ} (hR : ∀ k : ℕ, 1 ≤ R k) {k m : ℕ}
    (h1 : stageStart R k ≤ m) (h2 : m < stageStart R (k + 1)) : stageOf R hR m = k := by
  have hm := stageOf_spec hR m
  have hmono := (stageStart_strictMono hR).monotone
  rcases lt_trichotomy (stageOf R hR m) k with hlt | rfl | hgt
  · have := hmono (show stageOf R hR m + 1 ≤ k by omega); omega
  · rfl
  · have := hmono (show k + 1 ≤ stageOf R hR m by omega); omega

private lemma blockStart_stageStart {L R : ℕ → ℕ} (hR : ∀ k : ℕ, 1 ≤ R k) (k : ℕ) :
    blockStart (fun m ↦ L (stageOf R hR m)) (stageStart R k) =
      ∑ i ∈ Finset.range k, R i * L i := by
  induction k with
  | zero => simp [stageStart, blockStart]
  | succ k ih =>
    have hstep : ∀ t ≤ R k,
        blockStart (fun m ↦ L (stageOf R hR m)) (stageStart R k + t) =
          blockStart (fun m ↦ L (stageOf R hR m)) (stageStart R k) + t * L k := by
      intro t ht; induction t with
      | zero => simp
      | succ t iht =>
        have hst : stageOf R hR (stageStart R k + t) = k :=
          stageOf_eq_of_mem hR (Nat.le_add_right _ _) (by simp [stageStart]; omega)
        calc blockStart (fun m ↦ L (stageOf R hR m)) (stageStart R k + (t + 1))
            = blockStart (fun m ↦ L (stageOf R hR m)) (stageStart R k + t) +
                L (stageOf R hR (stageStart R k + t)) := by
              rw [← add_assoc]; rfl
          _ = (blockStart (fun m ↦ L (stageOf R hR m)) (stageStart R k) + t * L k) + L k := by
              rw [iht (by omega), hst]
          _ = blockStart (fun m ↦ L (stageOf R hR m)) (stageStart R k) + (t + 1) * L k := by
              ring
    rw [stageStart, hstep (R k) le_rfl, ih, Finset.sum_range_succ]

private lemma block_ratio_tendsto_of_dev
    {L : ℕ → ℕ} (hL : ∀ m : ℕ, 1 ≤ L m)
    {R : ℕ → ℕ} (hR : ∀ k : ℕ, 1 ≤ R k)
    {f_blk S_blk : ℕ → ℝ} {c_k I_k ε_k : ℕ → ℝ} {c Mφ C_all δφ : ℝ}
    (hc_tend : Tendsto c_k atTop (𝓝 c))
    (hε_pos : ∀ k : ℕ, 0 < ε_k k) (hε_anti : Antitone ε_k) (hε_tend : Tendsto ε_k atTop (𝓝 0))
    (hMφ_nn : 0 ≤ Mφ) (hC_all_nn : 0 ≤ C_all) (hδφ_pos : 0 < δφ)
    (hI_abs : ∀ k : ℕ, |I_k k| ≤ Mφ)
    (hf_dev : ∀ m : ℕ, |f_blk m - (L m : ℝ) * (c_k (stageOf R hR m) * I_k (stageOf R hR m))| ≤
      (L m : ℝ) * (ε_k (stageOf R hR m) / 2))
    (hS_dev : ∀ m : ℕ, |S_blk m - (L m : ℝ) * I_k (stageOf R hR m)| ≤
      (L m : ℝ) * (ε_k (stageOf R hR m) / 2))
    (hterm_all : ∀ m : ℕ, |f_blk m - c * S_blk m| ≤ C_all * (L m : ℝ))
    (hden_ge : ∀ j : ℕ, (blockStart L j : ℝ) * δφ ≤ -(∑ m ∈ Finset.range j, S_blk m))
    (hpref_frac : ∀ k ≥ 2, ∀ j : ℕ, stageStart R k ≤ j → j < stageStart R (k + 1) →
      (blockStart L (stageStart R (k - 1)) : ℝ) ≤ (blockStart L j : ℝ) / ((k : ℝ) - 1)) :
    Tendsto (fun j : ℕ ↦ (∑ m ∈ Finset.range j, f_blk m) / (∑ m ∈ Finset.range j, S_blk m))
      atTop (𝓝 c) := by
  let stage := stageOf R hR
  let M := blockStart L
  have hM_strictMono : StrictMono M := blockStart_strictMono hL
  have hM_sum : ∀ j : ℕ, (M j : ℝ) = ∑ m ∈ Finset.range j, (L m : ℝ) := fun j ↦ by
    induction j with
    | zero => simp [M, blockStart]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih]
      change (blockStart L j + L j : ℕ) = (blockStart L j : ℝ) + (L j : ℝ)
      simp
  have herr_bd : Tendsto (fun k : ℕ ↦
      (C_all / ((k : ℝ) - 1) + (1 + |c|) * (ε_k (k - 1) / 2) +
        max |c_k (k - 1) - c| |c_k k - c| * Mφ) / δφ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ C_all / ((k : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hε1 : Tendsto (fun k : ℕ ↦ (1 + |c|) * (ε_k (k - 1) / 2)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun k : ℕ ↦ ε_k (k - 1)) atTop (𝓝 0) :=
        hε_tend.comp (tendsto_sub_atTop_nat 1)
      simpa [mul_zero] using (tendsto_const_nhds (x := 1 + |c|)).mul (hcomp.div_const 2)
    have hc1 : Tendsto (fun k : ℕ ↦ |c_k (k - 1) - c|) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun k : ℕ ↦ c_k (k - 1)) atTop (𝓝 c) :=
        hc_tend.comp (tendsto_sub_atTop_nat 1)
      simpa [sub_self, abs_zero] using (hcomp.sub (tendsto_const_nhds (x := c))).abs
    have hc2 : Tendsto (fun k : ℕ ↦ |c_k k - c|) atTop (𝓝 0) := by
      simpa [sub_self, abs_zero] using (hc_tend.sub (tendsto_const_nhds (x := c))).abs
    have hmax : Tendsto (fun k : ℕ ↦ max |c_k (k - 1) - c| |c_k k - c| * Mφ)
        atTop (𝓝 0) := by
      simpa [max_self, zero_mul] using (hc1.max hc2).mul_const Mφ
    simpa [add_zero, zero_div] using ((hinv.add hε1).add hmax).div_const δφ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp herr_bd) ε hε
  let K' := max K 2
  refine ⟨stageStart R K', fun j hj ↦ ?_⟩
  let k := stage j
  have hk_ge : K' ≤ k := by
    have hsp_lt : j < stageStart R (stage j + 1) := (stageOf_spec hR j).2
    by_contra hlt'; push Not at hlt'
    have hle_st : stageStart R (stage j + 1) ≤ stageStart R K' :=
      (stageStart_strictMono hR).monotone (Nat.succ_le_of_lt hlt')
    exact not_lt_of_ge (hle_st.trans hj) hsp_lt
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk_ge
  have hkK : K ≤ k := (le_max_left K 2).trans hk_ge
  have hsp := stageOf_spec hR j
  have hMj_pos : 0 < (M j : ℝ) := by
    have hK'_pos : 1 ≤ K' := le_trans (by omega) (le_max_right K 2)
    have h1 : 1 ≤ M j := hK'_pos.trans
      (((stageStart_strictMono hR).id_le K').trans (hj.trans (hM_strictMono.id_le j)))
    exact_mod_cast h1
  have hSsum_neg : ∑ m ∈ Finset.range j, S_blk m < 0 := by
    linarith [hden_ge j, mul_pos hMj_pos hδφ_pos]
  have hnum_split :
      (∑ m ∈ Finset.range j, f_blk m) - c * (∑ m ∈ Finset.range j, S_blk m) =
        ∑ m ∈ Finset.range j, (f_blk m - c * S_blk m) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsplit_idx : Finset.range j =
      Finset.range (stageStart R (k - 1)) ∪ Finset.Ico (stageStart R (k - 1)) j := by
    have hpre : stageStart R (k - 1) ≤ j :=
      ((stageStart_strictMono hR).monotone (Nat.sub_le k 1)).trans hsp.1
    ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj_idx : Disjoint (Finset.range (stageStart R (k - 1)))
      (Finset.Ico (stageStart R (k - 1)) j) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2; omega
  have hterm_tail : ∀ m ∈ Finset.Ico (stageStart R (k - 1)) j,
      |f_blk m - c * S_blk m| ≤
        ((1 + |c|) * (ε_k (k - 1) / 2) +
          max |c_k (k - 1) - c| |c_k k - c| * Mφ) * (L m : ℝ) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hsm_ge : k - 1 ≤ stage m := by
      have hm_lt : m < stageStart R (stage m + 1) := (stageOf_spec hR m).2
      by_contra hlt'; push Not at hlt'
      have hle_st : stageStart R (stage m + 1) ≤ stageStart R (k - 1) :=
        (stageStart_strictMono hR).monotone (Nat.succ_le_of_lt hlt')
      exact not_lt_of_ge (hle_st.trans hm.1) hm_lt
    have hsm_le : stage m ≤ k := stageOf_monotone hR hm.2.le
    have hε_le : ε_k (stage m) ≤ ε_k (k - 1) := hε_anti hsm_ge
    have hc_diff : |c_k (stage m) - c| ≤ max |c_k (k - 1) - c| |c_k k - c| := by
      have hcases : stage m = k - 1 ∨ stage m = k := by omega
      rcases hcases with h1 | h2
      · rw [h1]; exact le_max_left _ _
      · rw [h2]; exact le_max_right _ _
    have hid : f_blk m - c * S_blk m =
        (f_blk m - (L m : ℝ) * (c_k (stage m) * I_k (stage m))) -
          c * (S_blk m - (L m : ℝ) * I_k (stage m)) +
          (L m : ℝ) * ((c_k (stage m) - c) * I_k (stage m)) := by ring
    have hLm_nn : 0 ≤ (L m : ℝ) := Nat.cast_nonneg _
    calc |f_blk m - c * S_blk m|
        ≤ |f_blk m - (L m : ℝ) * (c_k (stage m) * I_k (stage m))| +
            |c| * |S_blk m - (L m : ℝ) * I_k (stage m)| +
            (L m : ℝ) * (|c_k (stage m) - c| * |I_k (stage m)|) := by
          rw [hid]
          calc |f_blk m - (L m : ℝ) * (c_k (stage m) * I_k (stage m)) -
                  c * (S_blk m - (L m : ℝ) * I_k (stage m)) +
                  (L m : ℝ) * ((c_k (stage m) - c) * I_k (stage m))|
              ≤ |f_blk m - (L m : ℝ) * (c_k (stage m) * I_k (stage m)) -
                  c * (S_blk m - (L m : ℝ) * I_k (stage m))| +
                  |(L m : ℝ) * ((c_k (stage m) - c) * I_k (stage m))| := abs_add_le _ _
            _ ≤ (|f_blk m - (L m : ℝ) * (c_k (stage m) * I_k (stage m))| +
                  |c * (S_blk m - (L m : ℝ) * I_k (stage m))|) +
                  |(L m : ℝ) * ((c_k (stage m) - c) * I_k (stage m))| :=
                add_le_add (abs_sub _ _) le_rfl
            _ = _ := by simp only [abs_mul, abs_of_nonneg hLm_nn]
      _ ≤ (L m : ℝ) * (ε_k (stage m) / 2) + |c| * ((L m : ℝ) * (ε_k (stage m) / 2)) +
            (L m : ℝ) * (max |c_k (k - 1) - c| |c_k k - c| * Mφ) := by
          refine add_le_add (add_le_add (hf_dev m)
            (mul_le_mul_of_nonneg_left (hS_dev m) (abs_nonneg c)))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hc_diff (hI_abs (stage m)) (abs_nonneg _) (by positivity)) hLm_nn)
      _ ≤ (L m : ℝ) * (ε_k (k - 1) / 2) + |c| * ((L m : ℝ) * (ε_k (k - 1) / 2)) +
            (L m : ℝ) * (max |c_k (k - 1) - c| |c_k k - c| * Mφ) := by gcongr
      _ = ((1 + |c|) * (ε_k (k - 1) / 2) +
            max |c_k (k - 1) - c| |c_k k - c| * Mφ) * (L m : ℝ) := by ring
  have hnum_le :
      |(∑ m ∈ Finset.range j, f_blk m) - c * (∑ m ∈ Finset.range j, S_blk m)| ≤
        C_all * ((M j : ℝ) / ((k : ℝ) - 1)) +
          ((1 + |c|) * (ε_k (k - 1) / 2) +
            max |c_k (k - 1) - c| |c_k k - c| * Mφ) * (M j : ℝ) := by
    rw [hnum_split]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hsplit_idx, Finset.sum_union hdisj_idx]
    have hS1 : ∑ m ∈ Finset.range (stageStart R (k - 1)), |f_blk m - c * S_blk m| ≤
        C_all * ((M j : ℝ) / ((k : ℝ) - 1)) := by
      refine (Finset.sum_le_sum fun m _ ↦ hterm_all m).trans ?_
      rw [← Finset.mul_sum, ← hM_sum (stageStart R (k - 1))]
      exact mul_le_mul_of_nonneg_left (hpref_frac k hk2 j hsp.1 hsp.2) hC_all_nn
    have hS2 : ∑ m ∈ Finset.Ico (stageStart R (k - 1)) j, |f_blk m - c * S_blk m| ≤
        ((1 + |c|) * (ε_k (k - 1) / 2) +
          max |c_k (k - 1) - c| |c_k k - c| * Mφ) * (M j : ℝ) := by
      refine (Finset.sum_le_sum hterm_tail).trans ?_
      rw [← Finset.mul_sum]
      have hsub_sum : ∑ m ∈ Finset.Ico (stageStart R (k - 1)) j, (L m : ℝ) ≤ (M j : ℝ) := by
        rw [hM_sum j]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
          fun _ _ _ ↦ Nat.cast_nonneg _
      have hcoef_nn : 0 ≤ (1 + |c|) * (ε_k (k - 1) / 2) +
          max |c_k (k - 1) - c| |c_k k - c| * Mφ :=
        add_nonneg (mul_nonneg (add_nonneg zero_le_one (abs_nonneg _))
          (div_nonneg (hε_pos (k - 1)).le zero_le_two))
          (mul_nonneg (le_max_of_le_left (abs_nonneg _)) hMφ_nn)
      exact mul_le_mul_of_nonneg_left hsub_sum hcoef_nn
    exact add_le_add hS1 hS2
  have hden_abs_ge : (M j : ℝ) * δφ ≤ |∑ m ∈ Finset.range j, S_blk m| := by
    rw [abs_of_neg hSsum_neg]; exact hden_ge j
  have hdist_eq : dist ((∑ m ∈ Finset.range j, f_blk m) / (∑ m ∈ Finset.range j, S_blk m)) c =
      |(∑ m ∈ Finset.range j, f_blk m) - c * (∑ m ∈ Finset.range j, S_blk m)| /
        |∑ m ∈ Finset.range j, S_blk m| := by
    rw [Real.dist_eq, div_sub' hSsum_neg.ne, abs_div, mul_comm _ c]
  rw [hdist_eq]
  have hksub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hε_km1 := hε_pos (k - 1)
  have hrhs_nn : 0 ≤ C_all * ((M j : ℝ) / ((k : ℝ) - 1)) +
      ((1 + |c|) * (ε_k (k - 1) / 2) + max |c_k (k - 1) - c| |c_k k - c| * Mφ) * (M j : ℝ) := by
    positivity
  have hfrac_le :
      |(∑ m ∈ Finset.range j, f_blk m) - c * (∑ m ∈ Finset.range j, S_blk m)| /
          |∑ m ∈ Finset.range j, S_blk m| ≤
        (C_all / ((k : ℝ) - 1) + (1 + |c|) * (ε_k (k - 1) / 2) +
          max |c_k (k - 1) - c| |c_k k - c| * Mφ) / δφ := by
    calc |(∑ m ∈ Finset.range j, f_blk m) - c * (∑ m ∈ Finset.range j, S_blk m)| /
          |∑ m ∈ Finset.range j, S_blk m|
        ≤ (C_all * ((M j : ℝ) / ((k : ℝ) - 1)) +
            ((1 + |c|) * (ε_k (k - 1) / 2) +
              max |c_k (k - 1) - c| |c_k k - c| * Mφ) * (M j : ℝ)) / ((M j : ℝ) * δφ) :=
          div_le_div₀ hrhs_nn hnum_le (mul_pos hMj_pos hδφ_pos) hden_abs_ge
      _ = (C_all / ((k : ℝ) - 1) + (1 + |c|) * (ε_k (k - 1) / 2) +
            max |c_k (k - 1) - c| |c_k k - c| * Mφ) / δφ := by
          field_simp [hMj_pos.ne', hδφ_pos.ne', hksub_pos.ne']
          ring
  have hKk := hK k hkK
  have hnonneg_err : 0 ≤ (C_all / ((k : ℝ) - 1) + (1 + |c|) * (ε_k (k - 1) / 2) +
      max |c_k (k - 1) - c| |c_k k - c| * Mφ) / δφ := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_err] at hKk
  exact hfrac_le.trans_lt hKk

end BlockConcatenation

/-! ### 3. Good Interior-Prefix Block Construction and Endpoint Lower Bound -/

section EndpointLowerBound

private lemma measure_finset_sum_apply {α κ : Type*} [MeasurableSpace α]
    (s : Finset κ) (μ : κ → Measure α) {A : Set α} (_hA : MeasurableSet A) :
    (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, add_apply, ih]

private structure GoodStageData {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (ψ : OneSidedMarkovSpace (FullRel ι) → ℝ)
    (w₀ : Word ι) (hw₀ : w₀.length = 2) (α' ε' : ℝ) where
  q : ℝ
  μq : Measure (OneSidedMarkovSpace (FullRel ι))
  hprob : IsProbabilityMeasure μq
  Iφ : ℝ
  Iφ_neg : Iφ < 0
  Iφ_abs_le : |Iφ| ≤ oneSidedSupNorm (oneDimGeometricPotential h)
  Iψ_eq : ∫ y, ψ y ∂μq = α' * Iφ
  Iη_eq : ∫ y, (sftSlopeBeta (FullRel ι) (oneDimGeometricPotential h) ψ q •
    oneDimGeometricPotential h + q • ψ) y ∂μq =
    sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α' * Iφ
  L : ℕ
  hL_ge2 : 2 ≤ L
  G : Finset (Fin L → ι)
  G_nonempty : G.Nonempty
  Z : ℝ≥0∞
  hZ_eq : Z = ∑ w ∈ G, μq (oneSidedCylinder (FullRel ι) w)
  hZ_pos : 0 < Z
  hZ_le_one : Z ≤ 1
  hw₀_mem : ∀ w ∈ G, ∀ (j : Fin 2),
    w ⟨j.1, lt_of_lt_of_le j.2 hL_ge2⟩ = w₀[j.1]'(by rw [hw₀]; exact j.2)
  hφ_dev : ∀ w ∈ G, ∀ ω ∈ oneSidedCylinder (FullRel ι) w,
    |birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) L ω -
      (L : ℝ) * Iφ| ≤ (L : ℝ) * (ε' / 2)
  hψ_dev : ∀ w ∈ G, ∀ ω ∈ oneSidedCylinder (FullRel ι) w,
    |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ L ω -
      (L : ℝ) * (α' * Iφ)| ≤ (L : ℝ) * (ε' / 2)
  hprob_pos : ∀ w ∈ G, 0 < μq (oneSidedCylinder (FullRel ι) w)
  hlog_dev : ∀ w ∈ G,
    |Real.log ((μq (oneSidedCylinder (FullRel ι) w) / Z).toReal) -
      (L : ℝ) * (sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α' * Iφ)| ≤
      (L : ℝ) * (ε' / 2)

private lemma exists_goodStageData {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) {w₀ : Word ι} (hw₀ : w₀.length = 2)
    {α' ε' : ℝ}
    (hα' : α' ∈ Ioo (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ))
    (hε' : 0 < ε') :
    Nonempty (GoodStageData h ψ w₀ hw₀ α' ε') := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let φ := oneDimGeometricPotential h
  let σ := oneSidedMarkovShift (FullRel ι)
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨_, _, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let ρm := max ρφ ρ
  have hρm0 : 0 < ρm := lt_of_lt_of_le hρφ.1 (le_max_left _ _)
  have hρm1 : ρm < 1 := max_lt hρφ.2 hρ.2
  have hφm : IsOneSidedHolder ρm φ := hφ_hol.mono (le_max_left _ _)
  have hψm : IsOneSidedHolder ρm ψ := hψ.mono (le_max_right _ _)
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hinf_eq := invRatioInf_fullRel_eq_birkhoffRatioLower hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  have hsup_eq := invRatioSup_fullRel_eq_birkhoffRatioUpper hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  obtain ⟨q, hq_deriv, hstar_eq⟩ := exists_neg_deriv_sftSlopeBeta_eq_and_sftBetaStar_eq
    hprim hρm0 hρm1 hφm hψm (fun y ↦ (hφ_neg y).2) ⟨hinf_eq.symm ▸ hα'.1, hsup_eq.symm ▸ hα'.2⟩
  obtain ⟨ρm', μq, hρm', hφm', hψm', hηm', hprob_q, _, herg_q, hgibbs_q, hderiv_q, hIφ_neg⟩ :=
    exists_gibbsMeasure_slopeBeta h hψ hρ q
  let η := sftSlopeBeta (FullRel ι) φ ψ q • φ + q • ψ
  have hIψ_eq : ∫ y, ψ y ∂μq = α' * ∫ y, φ y ∂μq := by
    have h1 : (-∫ y, ψ y ∂μq) / (∫ y, φ y ∂μq) = deriv (sftSlopeBeta (FullRel ι) φ ψ) q :=
      hderiv_q.symm
    rw [neg_div] at h1
    have hrat : (∫ y, ψ y ∂μq) / (∫ y, φ y ∂μq) = α' := by linarith [h1, hq_deriv]
    exact (div_eq_iff hIφ_neg.ne).mp hrat
  have hIη_eq : ∫ y, η y ∂μq = sftBetaStar (FullRel ι) φ ψ α' * ∫ y, φ y ∂μq := by
    have hlin : ∫ y, η y ∂μq =
        sftSlopeBeta (FullRel ι) φ ψ q * ∫ y, φ y ∂μq + q * ∫ y, ψ y ∂μq := by
      simp only [η, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add ((hφm'.integrable hρm'.2 μq).const_mul _)
        ((hψm'.integrable hρm'.2 μq).const_mul _), integral_const_mul, integral_const_mul]
    rw [hlin, hIψ_eq, ← mul_assoc, mul_comm q α', ← add_mul, ← hstar_eq]
  let cyl0 : Set (OneSidedMarkovSpace (FullRel ι)) :=
    oneSidedCylinder (FullRel ι) (wordToFin w₀)
  let ω₀ := periodicOneSidedSeq (by omega : 0 < w₀.length)
  have hcyl_eq : cyl0 = oneSidedCylinder (FullRel ι) (fun j : Fin w₀.length ↦ ω₀.1 j.1) := by
    ext y; simp only [cyl0, mem_oneSidedCylinder_iff]
    exact forall_congr' fun j ↦ by
      rw [periodicOneSidedSeq_mem_oneSidedCylinder (by omega : 0 < w₀.length) j]
  have hcyl0_real_pos : 0 < μq.real cyl0 := by
    rw [hcyl_eq]; exact hgibbs_q.cylinder_measureReal_pos ω₀ w₀.length
  have hcyl0_pos : 0 < μq cyl0 := (ENNReal.toReal_pos_iff.mp hcyl0_real_pos).1
  have hcyl0_lt_top : μq cyl0 < ⊤ := measure_lt_top μq _
  obtain ⟨c₁, hc₁, c₂, hc₂, hb⟩ := hgibbs_q.exists_pos_mul_bounds
  let Cφ : ℝ := oneSidedHolderSeminorm ρm' φ * (ρm' / (1 - ρm'))
  let Cψ : ℝ := oneSidedHolderSeminorm ρm' ψ * (ρm' / (1 - ρm'))
  let Cη : ℝ := oneSidedHolderSeminorm ρm' η * (ρm' / (1 - ρm'))
  let Btot : ℝ := |Real.log c₁| + |Real.log c₂| + |Real.log ((1 / 2 : ℝ) * μq.real cyl0)| +
    Cφ + Cψ + Cη + 1
  have hCφ_nn : 0 ≤ Cφ := mul_nonneg (oneSidedHolderSeminorm_nonneg hρm'.1 φ)
    (div_nonneg hρm'.1.le (sub_nonneg.mpr hρm'.2.le))
  have hCψ_nn : 0 ≤ Cψ := mul_nonneg (oneSidedHolderSeminorm_nonneg hρm'.1 ψ)
    (div_nonneg hρm'.1.le (sub_nonneg.mpr hρm'.2.le))
  have hCη_nn : 0 ≤ Cη := mul_nonneg (oneSidedHolderSeminorm_nonneg hρm'.1 η)
    (div_nonneg hρm'.1.le (sub_nonneg.mpr hρm'.2.le))
  let goodTail : ℕ → Set (OneSidedMarkovSpace (FullRel ι)) := fun N ↦
    cyl0 ∩ ⋂ L ≥ N, {ω | |birkhoffAverage ℝ σ φ L ω - ∫ y, φ y ∂μq| ≤ ε' / 4 ∧
      |birkhoffAverage ℝ σ ψ L ω - ∫ y, ψ y ∂μq| ≤ ε' / 4 ∧
      |birkhoffAverage ℝ σ η L ω - ∫ y, η y ∂μq| ≤ ε' / 4}
  have hmono_tail : Monotone goodTail := fun N₁ N₂ hN ω ⟨h0, h1⟩ ↦
    ⟨h0, mem_iInter₂.mpr fun L hL ↦ mem_iInter₂.mp h1 L (hN.trans hL)⟩
  have hae_φ := herg_q.ae_tendsto_birkhoffAverage_integral (hφm'.integrable hρm'.2 μq)
  have hae_ψ := herg_q.ae_tendsto_birkhoffAverage_integral (hψm'.integrable hρm'.2 μq)
  have hae_η := herg_q.ae_tendsto_birkhoffAverage_integral (hηm'.integrable hρm'.2 μq)
  have hae_tail : ∀ᵐ ω ∂μq, ω ∈ cyl0 → ω ∈ ⋃ N : ℕ, goodTail N := by
    filter_upwards [hae_φ, hae_ψ, hae_η] with ω hφt hψt hηt hcyl
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hφt) (ε' / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hψt) (ε' / 4) (by linarith)
    obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hηt) (ε' / 4) (by linarith)
    refine mem_iUnion.mpr ⟨max N₁ (max N₂ N₃), hcyl, mem_iInter₂.mpr fun L hL ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (Real.dist_eq _ _ ▸ hN₁ L ((le_max_left _ _).trans hL)).le
    · exact (Real.dist_eq _ _ ▸ hN₂ L (((le_max_left _ _).trans (le_max_right _ _)).trans hL)).le
    · exact (Real.dist_eq _ _ ▸ hN₃ L (((le_max_right _ _).trans (le_max_right _ _)).trans hL)).le
  have hUnion_meas : μq (⋃ N : ℕ, goodTail N) = μq cyl0 := by
    refine le_antisymm (measure_mono (iUnion_subset fun N ↦ inter_subset_left)) ?_
    have hdiff0 : μq (cyl0 \ ⋃ N : ℕ, goodTail N) = 0 := by
      refine measure_mono_null (fun ω ⟨hc, hnot⟩ ↦ ?_) (ae_iff.mp hae_tail)
      exact fun imp ↦ hnot (imp hc)
    calc μq cyl0 ≤ μq ((⋃ N : ℕ, goodTail N) ∪ (cyl0 \ ⋃ N : ℕ, goodTail N)) :=
          measure_mono fun ω hω ↦ by
            by_cases hm : ω ∈ ⋃ N : ℕ, goodTail N
            · exact Or.inl hm
            · exact Or.inr ⟨hω, hm⟩
      _ ≤ μq (⋃ N : ℕ, goodTail N) + μq (cyl0 \ ⋃ N : ℕ, goodTail N) := measure_union_le _ _
      _ = μq (⋃ N : ℕ, goodTail N) := by rw [hdiff0, add_zero]
  have htend_tail : Tendsto (fun N : ℕ ↦ μq (goodTail N)) atTop (𝓝 (μq cyl0)) := by
    have h1 := tendsto_measure_iUnion_atTop hmono_tail (μ := μq)
    dsimp only [Function.comp_def] at h1
    rwa [hUnion_meas] at h1
  have hhalf_lt : ENNReal.ofReal ((1 / 2 : ℝ) * μq.real cyl0) < μq cyl0 := by
    have hlt_real : (1 / 2 : ℝ) * μq.real cyl0 < (μq cyl0).toReal := by
      have hr := hcyl0_real_pos
      rw [Measure.real_def] at hr ⊢
      linarith
    conv_rhs => rw [← ENNReal.ofReal_toReal hcyl0_lt_top.ne]
    have hr := hcyl0_real_pos
    rw [Measure.real_def] at hr
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hlt_real
  obtain ⟨N₀, hN₀⟩ := (htend_tail.eventually (Ioi_mem_nhds hhalf_lt)).exists
  let Lmin : ℕ := max 2 (max N₀ (Nat.ceil (Btot / (ε' / 4)) + 1))
  let goodSet : Set (OneSidedMarkovSpace (FullRel ι)) :=
    cyl0 ∩ {ω | |birkhoffAverage ℝ σ φ Lmin ω - ∫ y, φ y ∂μq| ≤ ε' / 4 ∧
      |birkhoffAverage ℝ σ ψ Lmin ω - ∫ y, ψ y ∂μq| ≤ ε' / 4 ∧
      |birkhoffAverage ℝ σ η Lmin ω - ∫ y, η y ∂μq| ≤ ε' / 4}
  have htail_sub : goodTail N₀ ⊆ goodSet := fun ω ⟨hc, hi⟩ ↦
    ⟨hc, mem_iInter₂.mp hi Lmin ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hgoodSet_meas : ENNReal.ofReal ((1 / 2 : ℝ) * μq.real cyl0) ≤ μq goodSet :=
    (le_of_lt hN₀).trans (measure_mono htail_sub)
  have hL_ge2 : 2 ≤ Lmin := le_max_left _ _
  have hLB : Btot ≤ (Lmin : ℝ) * (ε' / 4) := by
    have hceil : Btot / (ε' / 4) ≤ (Lmin : ℝ) := by
      have h1 : Btot / (ε' / 4) ≤ (Nat.ceil (Btot / (ε' / 4)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (Btot / (ε' / 4)) ≤ Lmin :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact h1.trans (Nat.cast_le.mpr h2)
    have he4 : 0 < ε' / 4 := by linarith
    exact (div_le_iff₀ he4).mp hceil
  let G : Finset (Fin Lmin → ι) :=
    Finset.univ.filter fun w : Fin Lmin → ι ↦
      (oneSidedCylinder (FullRel ι) w ∩ goodSet).Nonempty
  have hcov_G : goodSet ⊆ ⋃ w ∈ G, oneSidedCylinder (FullRel ι) w := fun ω hω ↦ by
    refine mem_iUnion₂.mpr ⟨fun j : Fin Lmin ↦ ω.1 j.1, ?_, by simp [mem_oneSidedCylinder_iff]⟩
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ω, by simp [mem_oneSidedCylinder_iff], hω⟩
  have hdisj_G : (G : Set (Fin Lmin → ι)).PairwiseDisjoint (oneSidedCylinder (FullRel ι)) := by
    intro w₁ _ w₂ _ hne
    change Disjoint (oneSidedCylinder (FullRel ι) w₁) (oneSidedCylinder (FullRel ι) w₂)
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne; ext j
    rw [mem_oneSidedCylinder_iff] at h1 h2
    exact (h1 j).symm.trans (h2 j)
  let Z : ℝ≥0∞ := ∑ w ∈ G, μq (oneSidedCylinder (FullRel ι) w)
  have hZ_ge : ENNReal.ofReal ((1 / 2 : ℝ) * μq.real cyl0) ≤ Z := by
    refine hgoodSet_meas.trans ((measure_mono hcov_G).trans ?_)
    exact (measure_biUnion_finset_le G (oneSidedCylinder (FullRel ι))).trans le_rfl
  have hZ_le_one : Z ≤ 1 := by
    have hunion : μq (⋃ w ∈ G, oneSidedCylinder (FullRel ι) w) = Z :=
      measure_biUnion_finset hdisj_G fun _ _ ↦ measurableSet_oneSidedCylinder _ _
    rw [← hunion]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hZ_pos : 0 < Z := (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hZ_ge
  have hZ_ne_top : Z ≠ ⊤ := (hZ_le_one.trans_lt ENNReal.one_lt_top).ne
  have hG_ne : G.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [Z, hemp] at hZ_pos
  have hwitness : ∀ w ∈ G, ∃ ω ∈ oneSidedCylinder (FullRel ι) w, ω ∈ goodSet := fun w hw ↦ by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw
  have hw₀_mem : ∀ w ∈ G, ∀ j : Fin 2,
      w ⟨j.1, lt_of_lt_of_le j.2 hL_ge2⟩ = w₀[j.1]'(by rw [hw₀]; exact j.2) := fun w hw j ↦ by
    obtain ⟨ω, hω_cyl, hω_good⟩ := hwitness w hw
    have h1 := mem_oneSidedCylinder_iff.mp hω_cyl ⟨j.1, lt_of_lt_of_le j.2 hL_ge2⟩
    have hlt_w₀ : j.1 < w₀.length := by rw [hw₀]; exact j.2
    have h2 := mem_oneSidedCylinder_iff.mp hω_good.1 ⟨j.1, hlt_w₀⟩
    simpa [wordToFin_apply] using h1.symm.trans h2
  have hLpos : (0 : ℝ) < (Lmin : ℝ) := by exact_mod_cast (by omega : 0 < Lmin)
  have hφ_dev : ∀ w ∈ G, ∀ ω ∈ oneSidedCylinder (FullRel ι) w,
      |birkhoffSum σ φ Lmin ω - (Lmin : ℝ) * ∫ y, φ y ∂μq| ≤ (Lmin : ℝ) * (ε' / 2) := by
    intro w hw ω hω_cyl
    obtain ⟨ω_w, hωw_cyl, hωw_good⟩ := hwitness w hw
    have hagr : OneSidedAgreesUpTo Lmin ω ω_w := fun j hj ↦ by
      have h1 := mem_oneSidedCylinder_iff.mp hω_cyl ⟨j, hj⟩
      have h2 := mem_oneSidedCylinder_iff.mp hωw_cyl ⟨j, hj⟩
      exact h1.trans h2.symm
    have hdist := abs_birkhoffSum_sub_le_of_agrees hρm'.1 hρm'.2 hφm' hagr
    have havg : |birkhoffSum σ φ Lmin ω_w - (Lmin : ℝ) * ∫ y, φ y ∂μq| ≤
        (Lmin : ℝ) * (ε' / 4) := by
      have h1 := hωw_good.2.1
      simp only [birkhoffAverage, smul_eq_mul] at h1
      have heq : birkhoffSum σ φ Lmin ω_w - (Lmin : ℝ) * ∫ y, φ y ∂μq =
          (Lmin : ℝ) * ((Lmin : ℝ)⁻¹ * birkhoffSum σ φ Lmin ω_w - ∫ y, φ y ∂μq) := by
        field_simp [hLpos.ne']
      rw [heq, abs_mul, abs_of_pos hLpos]
      exact mul_le_mul_of_nonneg_left h1 hLpos.le
    calc |birkhoffSum σ φ Lmin ω - (Lmin : ℝ) * ∫ y, φ y ∂μq|
        ≤ |birkhoffSum σ φ Lmin ω - birkhoffSum σ φ Lmin ω_w| +
            |birkhoffSum σ φ Lmin ω_w - (Lmin : ℝ) * ∫ y, φ y ∂μq| := abs_sub_le _ _ _
      _ ≤ Cφ + (Lmin : ℝ) * (ε' / 4) := add_le_add hdist havg
      _ ≤ (Lmin : ℝ) * (ε' / 4) + (Lmin : ℝ) * (ε' / 4) := by
          have hCφ_le : Cφ ≤ Btot := by
            dsimp [Btot]
            linarith [abs_nonneg (Real.log c₁), abs_nonneg (Real.log c₂),
              abs_nonneg (Real.log ((1 / 2 : ℝ) * μq.real cyl0))]
          exact add_le_add (hCφ_le.trans hLB) le_rfl
      _ = (Lmin : ℝ) * (ε' / 2) := by ring
  have hψ_dev : ∀ w ∈ G, ∀ ω ∈ oneSidedCylinder (FullRel ι) w,
      |birkhoffSum σ ψ Lmin ω - (Lmin : ℝ) * (α' * ∫ y, φ y ∂μq)| ≤
        (Lmin : ℝ) * (ε' / 2) := by
    intro w hw ω hω_cyl
    rw [← hIψ_eq]
    obtain ⟨ω_w, hωw_cyl, hωw_good⟩ := hwitness w hw
    have hagr : OneSidedAgreesUpTo Lmin ω ω_w := fun j hj ↦ by
      have h1 := mem_oneSidedCylinder_iff.mp hω_cyl ⟨j, hj⟩
      have h2 := mem_oneSidedCylinder_iff.mp hωw_cyl ⟨j, hj⟩
      exact h1.trans h2.symm
    have hdist := abs_birkhoffSum_sub_le_of_agrees hρm'.1 hρm'.2 hψm' hagr
    have havg : |birkhoffSum σ ψ Lmin ω_w - (Lmin : ℝ) * ∫ y, ψ y ∂μq| ≤
        (Lmin : ℝ) * (ε' / 4) := by
      have h1 := hωw_good.2.2.1
      simp only [birkhoffAverage, smul_eq_mul] at h1
      have heq : birkhoffSum σ ψ Lmin ω_w - (Lmin : ℝ) * ∫ y, ψ y ∂μq =
          (Lmin : ℝ) * ((Lmin : ℝ)⁻¹ * birkhoffSum σ ψ Lmin ω_w - ∫ y, ψ y ∂μq) := by
        field_simp [hLpos.ne']
      rw [heq, abs_mul, abs_of_pos hLpos]
      exact mul_le_mul_of_nonneg_left h1 hLpos.le
    calc |birkhoffSum σ ψ Lmin ω - (Lmin : ℝ) * ∫ y, ψ y ∂μq|
        ≤ |birkhoffSum σ ψ Lmin ω - birkhoffSum σ ψ Lmin ω_w| +
            |birkhoffSum σ ψ Lmin ω_w - (Lmin : ℝ) * ∫ y, ψ y ∂μq| := abs_sub_le _ _ _
      _ ≤ Cψ + (Lmin : ℝ) * (ε' / 4) := add_le_add hdist havg
      _ ≤ (Lmin : ℝ) * (ε' / 4) + (Lmin : ℝ) * (ε' / 4) := by
          have hCψ_le : Cψ ≤ Btot := by
            dsimp [Btot]
            linarith [abs_nonneg (Real.log c₁), abs_nonneg (Real.log c₂),
              abs_nonneg (Real.log ((1 / 2 : ℝ) * μq.real cyl0))]
          exact add_le_add (hCψ_le.trans hLB) le_rfl
      _ = (Lmin : ℝ) * (ε' / 2) := by ring
  have hprob_pos : ∀ w ∈ G, 0 < μq (oneSidedCylinder (FullRel ι) w) := fun w hw ↦ by
    obtain ⟨ω_w, hωw_cyl, _⟩ := hwitness w hw
    have hcyl_eq : oneSidedCylinder (FullRel ι) w =
        oneSidedCylinder (FullRel ι) (fun j : Fin Lmin ↦ ω_w.1 j.1) := by
      ext y; simp only [mem_oneSidedCylinder_iff]
      exact forall_congr' fun j ↦ by rw [mem_oneSidedCylinder_iff.mp hωw_cyl j]
    rw [hcyl_eq]
    exact (ENNReal.toReal_pos_iff.mp (hgibbs_q.cylinder_measureReal_pos ω_w Lmin)).1
  have hlog_dev : ∀ w ∈ G,
      |Real.log ((μq (oneSidedCylinder (FullRel ι) w) / Z).toReal) -
        (Lmin : ℝ) * (sftBetaStar (FullRel ι) φ ψ α' * ∫ y, φ y ∂μq)| ≤
        (Lmin : ℝ) * (ε' / 2) := fun w hw ↦ by
    rw [← hIη_eq]
    obtain ⟨ω_w, hωw_cyl, hωw_good⟩ := hwitness w hw
    have hcyl_eq : oneSidedCylinder (FullRel ι) w =
        oneSidedCylinder (FullRel ι) (fun j : Fin Lmin ↦ ω_w.1 j.1) := by
      ext y; simp only [mem_oneSidedCylinder_iff]
      exact forall_congr' fun j ↦ by rw [mem_oneSidedCylinder_iff.mp hωw_cyl j]
    have hbd := hb Lmin ω_w
    rw [neg_zero, zero_mul, zero_add, ← hcyl_eq] at hbd
    have hμw_real_pos : 0 < μq.real (oneSidedCylinder (FullRel ι) w) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (hprob_pos w hw).ne' (measure_ne_top μq _)
    have hZ_real_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ_pos.ne' hZ_ne_top
    have hZ_real_ge : (1 / 2 : ℝ) * μq.real cyl0 ≤ Z.toReal := by
      have hZ_toReal := ENNReal.toReal_mono hZ_ne_top hZ_ge
      rwa [ENNReal.toReal_ofReal (by positivity)] at hZ_toReal
    have hZ_real_le1 : Z.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hZ_le_one
    have hdiv_toReal : (μq (oneSidedCylinder (FullRel ι) w) / Z).toReal =
        μq.real (oneSidedCylinder (FullRel ι) w) / Z.toReal := by
      rw [ENNReal.toReal_div, Measure.real_def]
    rw [hdiv_toReal, Real.log_div hμw_real_pos.ne' hZ_real_pos.ne']
    have hlog_c1 : Real.log c₁ + birkhoffSum σ η Lmin ω_w ≤
        Real.log (μq.real (oneSidedCylinder (FullRel ι) w)) := by
      have := Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) hbd.1
      rwa [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have hlog_c2 : Real.log (μq.real (oneSidedCylinder (FullRel ι) w)) ≤
        Real.log c₂ + birkhoffSum σ η Lmin ω_w := by
      have := Real.log_le_log hμw_real_pos hbd.2
      rwa [Real.log_mul hc₂.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have hlog_Z1 : Real.log ((1 / 2 : ℝ) * μq.real cyl0) ≤ Real.log Z.toReal :=
      Real.log_le_log (by positivity) hZ_real_ge
    have hlog_Z2 : Real.log Z.toReal ≤ 0 :=
      (Real.log_le_log hZ_real_pos hZ_real_le1).trans_eq Real.log_one
    have havg : |birkhoffSum σ η Lmin ω_w - (Lmin : ℝ) * ∫ y, η y ∂μq| ≤
        (Lmin : ℝ) * (ε' / 4) := by
      have h1 := hωw_good.2.2.2
      simp only [birkhoffAverage, smul_eq_mul] at h1
      have heq : birkhoffSum σ η Lmin ω_w - (Lmin : ℝ) * ∫ y, η y ∂μq =
          (Lmin : ℝ) * ((Lmin : ℝ)⁻¹ * birkhoffSum σ η Lmin ω_w - ∫ y, η y ∂μq) := by
        field_simp [hLpos.ne']
      rw [heq, abs_mul, abs_of_pos hLpos]
      exact mul_le_mul_of_nonneg_left h1 hLpos.le
    have hrem_bd : |Real.log (μq.real (oneSidedCylinder (FullRel ι) w)) - Real.log Z.toReal -
        birkhoffSum σ η Lmin ω_w| ≤ (Lmin : ℝ) * (ε' / 4) := by
      have habs : |Real.log (μq.real (oneSidedCylinder (FullRel ι) w)) - Real.log Z.toReal -
          birkhoffSum σ η Lmin ω_w| ≤
          |Real.log c₁| + |Real.log c₂| + |Real.log ((1 / 2 : ℝ) * μq.real cyl0)| := by
        rw [abs_le]; constructor <;>
          linarith [neg_abs_le (Real.log c₁), le_abs_self (Real.log c₁),
            neg_abs_le (Real.log c₂), le_abs_self (Real.log c₂),
            neg_abs_le (Real.log ((1 / 2 : ℝ) * μq.real cyl0)),
            le_abs_self (Real.log ((1 / 2 : ℝ) * μq.real cyl0))]
      have : |Real.log c₁| + |Real.log c₂| + |Real.log ((1 / 2 : ℝ) * μq.real cyl0)| ≤ Btot := by
        dsimp [Btot]; linarith
      exact habs.trans (this.trans hLB)
    calc |Real.log (μq.real (oneSidedCylinder (FullRel ι) w)) - Real.log Z.toReal -
          (Lmin : ℝ) * ∫ y, η y ∂μq|
        ≤ |Real.log (μq.real (oneSidedCylinder (FullRel ι) w)) - Real.log Z.toReal -
            birkhoffSum σ η Lmin ω_w| +
            |birkhoffSum σ η Lmin ω_w - (Lmin : ℝ) * ∫ y, η y ∂μq| := by
          have := abs_add_le
            (Real.log (μq.real (oneSidedCylinder (FullRel ι) w)) - Real.log Z.toReal -
              birkhoffSum σ η Lmin ω_w)
            (birkhoffSum σ η Lmin ω_w - (Lmin : ℝ) * ∫ y, η y ∂μq)
          rwa [sub_add_sub_cancel] at this
      _ ≤ (Lmin : ℝ) * (ε' / 4) + (Lmin : ℝ) * (ε' / 4) := add_le_add hrem_bd havg
      _ = (Lmin : ℝ) * (ε' / 2) := by ring
  have hIφ_abs_le : |∫ y, φ y ∂μq| ≤ oneSidedSupNorm φ := by
    have h1 := abs_integral_le_integral_abs (f := φ) (μ := μq)
    have h2 : ∫ y, |φ y| ∂μq ≤ oneSidedSupNorm φ := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun y ↦ abs_nonneg _)
        (integrable_const (oneSidedSupNorm φ))
        (ae_of_all _ fun y ↦ abs_apply_le_oneSidedSupNorm hφm' y)).trans_eq ?_
      simp
    exact h1.trans h2
  exact ⟨⟨q, μq, hprob_q, ∫ y, φ y ∂μq, hIφ_neg, hIφ_abs_le, hIψ_eq, hIη_eq, Lmin, hL_ge2, G,
    hG_ne, Z, rfl, hZ_pos, hZ_le_one, hw₀_mem, hφ_dev, hψ_dev, hprob_pos, hlog_dev⟩⟩

/-- **Non-degenerate endpoint multifractal lower bound**: when
`birkhoffRatioLower φ ψ < birkhoffRatioUpper φ ψ` and `α = birkhoffRatioLower φ ψ` or
`α = birkhoffRatioUpper φ ψ`,
`ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α) ≤ dimH (lowerPointwiseDimLevelSet ν α)`. -/
theorem le_dimH_lowerPointwiseDimLevelSet_map_codingMap_endpoints {ι : Type*} [Fintype ι]
    [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (hψ : IsOneSidedHolder ρ ψ)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hlt : birkhoffRatioLower (oneDimGeometricPotential h) ψ <
      birkhoffRatioUpper (oneDimGeometricPotential h) ψ)
    {α : ℝ} (hα_end : α = birkhoffRatioLower (oneDimGeometricPotential h) ψ ∨
      α = birkhoffRatioUpper (oneDimGeometricPotential h) ψ) :
    ENNReal.ofReal (sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α) ≤
      dimH (lowerPointwiseDimLevelSet
        (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) α) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let φ := oneDimGeometricPotential h
  let σ := oneSidedMarkovShift (FullRel ι)
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
  let ν := μ.map π
  let α_lo := birkhoffRatioLower φ ψ
  let α_hi := birkhoffRatioUpper φ ψ
  have hα_Icc : α ∈ Icc α_lo α_hi := by
    rcases hα_end with rfl | rfl
    · exact ⟨le_rfl, hlt.le⟩
    · exact ⟨hlt.le, le_rfl⟩
  have hα_pos : 0 < α :=
    (birkhoffRatioLower_pos_of_gibbs h hμ hψ hρ).trans_le hα_Icc.1
  have hs_nn : 0 ≤ sftBetaStar (FullRel ι) φ ψ α :=
    sftBetaStar_nonneg_of_mem_Icc h hψ hρ hα_Icc
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨ξ, hξ, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let ρm := max ρφ ρ
  have hρm0 : 0 < ρm := lt_of_lt_of_le hρφ.1 (le_max_left _ _)
  have hρm1 : ρm < 1 := max_lt hρφ.2 hρ.2
  have hφm : IsOneSidedHolder ρm φ := hφ_hol.mono (le_max_left _ _)
  have hψm : IsOneSidedHolder ρm ψ := hψ.mono (le_max_right _ _)
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hinf_eq := invRatioInf_fullRel_eq_birkhoffRatioLower hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  have hsup_eq := invRatioSup_fullRel_eq_birkhoffRatioUpper hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  let α_seq : ℕ → ℝ := fun k ↦
    if α = α_lo then α_lo + (α_hi - α_lo) / ((k : ℝ) + 2) else α_hi - (α_hi - α_lo) / ((k : ℝ) + 2)
  have hα_seq_mem : ∀ k : ℕ, α_seq k ∈ Ioo α_lo α_hi := fun k ↦ by
    have hpos : 0 < (α_hi - α_lo) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hlt) (by positivity)
    have hlt_diff : (α_hi - α_lo) / ((k : ℝ) + 2) < α_hi - α_lo := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      nlinarith [sub_pos.mpr hlt, (Nat.cast_nonneg (α := ℝ) k)]
    dsimp [α_seq]; split_ifs <;> constructor <;> linarith
  have hα_seq_tend : Tendsto α_seq atTop (𝓝 α) := by
    have hdiv0 : Tendsto (fun k : ℕ ↦ (α_hi - α_lo) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rcases hα_end with hαl | hαu
    · have h1 := (tendsto_const_nhds (x := α_lo)).add hdiv0
      rw [add_zero] at h1
      dsimp only [α_seq]; rw [hαl]; split_ifs with hc
      · exact h1
      · exact (hc rfl).elim
    · have hne : α ≠ α_lo := by rw [hαu]; exact hlt.ne'
      have h1 := (tendsto_const_nhds (x := α_hi)).sub hdiv0
      rw [sub_zero] at h1
      dsimp only [α_seq]; split_ifs with hc
      · exact (hne hc).elim
      · rw [hαu]; exact h1
  have hstar_cont : ContinuousOn (sftBetaStar (FullRel ι) φ ψ) (Icc α_lo α_hi) := by
    dsimp only [α_lo, α_hi]
    rw [← hinf_eq, ← hsup_eq]
    exact continuousOn_sftBetaStar hprim hρm0 hρm1 hφm hψm (fun y ↦ (hφ_neg y).2)
  have hβ_seq_tend : Tendsto (fun k : ℕ ↦ sftBetaStar (FullRel ι) φ ψ (α_seq k))
      atTop (𝓝 (sftBetaStar (FullRel ι) φ ψ α)) :=
    (hstar_cont.continuousWithinAt hα_Icc).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_seq_tend
        (Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hα_seq_mem k)))
  let ε_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hε_pos : ∀ k : ℕ, 0 < ε_seq k := fun k ↦ by dsimp [ε_seq]; positivity
  have hε_anti : Antitone ε_seq := fun m n hmn ↦ by
    dsimp [ε_seq]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) := by
    simpa [ε_seq] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨c₀, hc₀, w₀, hw₀_len, hball_raw⟩ := h.exists_ball_subset_wordMap_Ioo_of_shift_mem
  let data : ∀ k : ℕ, GoodStageData h ψ w₀ hw₀_len (α_seq k) (ε_seq k) := fun k ↦
    Classical.choice (exists_goodStageData h hψ hρ hw₀_len (hα_seq_mem k) (hε_pos k))
  let L_k : ℕ → ℕ := fun k ↦ (data k).L
  let R : ℕ → ℕ := stageCounts L_k
  have hR_pos : ∀ k : ℕ, 1 ≤ R k := stageCounts_pos L_k
  let stage : ℕ → ℕ := stageOf R hR_pos
  let L : ℕ → ℕ := fun m ↦ L_k (stage m)
  have hL_ge2 : ∀ m : ℕ, 2 ≤ L m := fun m ↦ (data (stage m)).hL_ge2
  have hL_ge1 : ∀ m : ℕ, 1 ≤ L m := fun m ↦ le_trans (by omega) (hL_ge2 m)
  let M : ℕ → ℕ := blockStart L
  have hM_strictMono : StrictMono M := blockStart_strictMono hL_ge1
  let P_blk : ∀ m : ℕ, Measure (Fin (L m) → ι) := fun m ↦
    (data (stage m)).Z⁻¹ • ∑ w ∈ (data (stage m)).G,
      (data (stage m)).μq (oneSidedCylinder (FullRel ι) w) • Measure.dirac w
  have hP_eval : ∀ (m : ℕ) (s : Set (Fin (L m) → ι)), MeasurableSet s →
      P_blk m s = (data (stage m)).Z⁻¹ * ∑ w ∈ (data (stage m)).G,
        (data (stage m)).μq (oneSidedCylinder (FullRel ι) w) * Measure.dirac w s := by
    intro m s hs
    dsimp only [P_blk]
    rw [smul_apply, smul_eq_mul, measure_finset_sum_apply _ _ hs]
    refine congrArg ((data (stage m)).Z⁻¹ * ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
    rw [smul_apply, smul_eq_mul]
  have hP_prob : ∀ m : ℕ, IsProbabilityMeasure (P_blk m) := fun m ↦ by
    constructor
    have hZ_ne0 : (data (stage m)).Z ≠ 0 := (data (stage m)).hZ_pos.ne'
    have hZ_ne_top : (data (stage m)).Z ≠ ⊤ :=
      ((data (stage m)).hZ_le_one.trans_lt ENNReal.one_lt_top).ne
    rw [hP_eval m Set.univ MeasurableSet.univ]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one, ← (data (stage m)).hZ_eq]
    exact ENNReal.inv_mul_cancel hZ_ne0 hZ_ne_top
  let P_prod : Measure (∀ m : ℕ, Fin (L m) → ι) := Measure.infinitePi P_blk
  let goodProd : Set (∀ m : ℕ, Fin (L m) → ι) :=
    {v | ∀ m : ℕ, v m ∈ (data (stage m)).G}
  have hgood_null : P_prod goodProdᶜ = 0 := by
    have hcov : goodProdᶜ ⊆ ⋃ m : ℕ,
        (Function.eval m) ⁻¹' (((data (stage m)).G : Set (Fin (L m) → ι))ᶜ) := by
      intro v hv
      simp only [goodProd, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hv
      obtain ⟨m, hm⟩ := hv
      exact Set.mem_iUnion.mpr ⟨m, hm⟩
    refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
    have hmeas_compl : MeasurableSet (((data (stage m)).G : Set (Fin (L m) → ι))ᶜ) :=
      (Finset.finite_toSet _).measurableSet.compl
    rw [← Measure.map_apply (measurable_pi_apply m) hmeas_compl,
      Measure.infinitePi_map_eval, hP_eval m _ hmeas_compl]
    have hsum0 : ∑ w ∈ (data (stage m)).G,
        (data (stage m)).μq (oneSidedCylinder (FullRel ι) w) *
          Measure.dirac w (((data (stage m)).G : Set (Fin (L m) → ι))ᶜ) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hnot : w ∉ (((data (stage m)).G : Set (Fin (L m) → ι))ᶜ) :=
        Set.notMem_compl_iff.mpr hw
      simp [Measure.dirac_apply' _ hmeas_compl, Set.indicator_of_notMem hnot]
    rw [hsum0, mul_zero]
  have hgood_one : P_prod goodProd = 1 := by
    have hgood_eq : goodProd =
        ⋂ m : ℕ, (Function.eval m) ⁻¹' ((data (stage m)).G : Set (Fin (L m) → ι)) := by
      ext v; simp [goodProd]
    have hgood_meas : MeasurableSet goodProd :=
      hgood_eq ▸ MeasurableSet.iInter fun m ↦
        ((Finset.finite_toSet _).measurableSet.preimage (measurable_pi_apply m))
    have hcompl := measure_add_measure_compl (μ := P_prod) (s := goodProd) hgood_meas
    rw [hgood_null, add_zero, measure_univ] at hcompl
    exact hcompl
  let concatFull : (∀ m : ℕ, Fin (L m) → ι) → OneSidedMarkovSpace (FullRel ι) :=
    fun v ↦ ⟨concatSeq hL_ge1 v, fun _ ↦ trivial⟩
  let π_blk : (∀ m : ℕ, Fin (L m) → ι) → ℝ := π ∘ concatFull
  have hπ_blk_meas : Measurable π_blk :=
    (measurable_codingMap_oneSided h).comp (measurable_concatFull hL_ge1)
  let ν_star : Measure ℝ := P_prod.map π_blk
  have hP_blk_singleton : ∀ (m : ℕ) (w : Fin (L m) → ι), w ∈ (data (stage m)).G →
      P_blk m {w} = (data (stage m)).μq (oneSidedCylinder (FullRel ι) w) / (data (stage m)).Z := by
    intro m w hw
    rw [hP_eval m {w} (MeasurableSet.singleton w)]
    simp only [Measure.dirac_apply' _ (MeasurableSet.singleton w)]
    have hsum : ∑ x ∈ (data (stage m)).G,
        (data (stage m)).μq (oneSidedCylinder (FullRel ι) x) * ({w} : Set _).indicator 1 x =
        (data (stage m)).μq (oneSidedCylinder (FullRel ι) w) := by
      rw [← Finset.sum_filter_add_sum_filter_not (data (stage m)).G (· = w)]
      have h1 : ∑ x ∈ (data (stage m)).G.filter (· = w),
          (data (stage m)).μq (oneSidedCylinder (FullRel ι) x) * ({w} : Set _).indicator 1 x =
          (data (stage m)).μq (oneSidedCylinder (FullRel ι) w) := by
        have hfilt : (data (stage m)).G.filter (· = w) = {w} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hx ▸ hw, hx⟩⟩
        rw [hfilt, Finset.sum_singleton, Set.indicator_of_mem (Set.mem_singleton w),
          Pi.one_apply, mul_one]
      have h2 : ∑ x ∈ (data (stage m)).G.filter (fun x ↦ ¬ x = w),
          (data (stage m)).μq (oneSidedCylinder (FullRel ι) x) *
            ({w} : Set _).indicator 1 x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        have hnot : x ∉ ({w} : Set (Fin (L m) → ι)) := by simpa using hx.2
        simp [Set.indicator_of_notMem hnot]
      rw [h1, h2, add_zero]
    rw [hsum, ENNReal.div_eq_inv_mul]
  have hM_rat : Tendsto (fun j : ℕ ↦ (M (j + 1) : ℝ) / (M j : ℝ)) atTop (𝓝 1) := by
    have hL_div_le : ∀ k ≥ 1, ∀ j : ℕ, stageStart R k ≤ j → j < stageStart R (k + 1) →
        (L j : ℝ) / (M j : ℝ) ≤ 1 / (k : ℝ) := fun k hk j hj1 hj2 ↦ by
      have hst_j : stage j = k := stageOf_eq_of_mem hR_pos hj1 hj2
      have hMj_ge : M (stageStart R k) ≤ M j := hM_strictMono.monotone hj1
      have hge := stageCounts_mul_ge L_k (fun i ↦ le_trans (by omega) (data i).hL_ge2) (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hge
      have hLk_mul : k * L_k k ≤ M (stageStart R k) := by
        have hbs := blockStart_stageStart (L := L_k) hR_pos k
        change M (stageStart R k) = ∑ i ∈ Finset.range k, R i * L_k i at hbs
        rw [hbs]
        have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        have hsingle : R (k - 1) * L_k (k - 1) ≤ ∑ i ∈ Finset.range k, R i * L_k i :=
          Finset.single_le_sum (f := fun i ↦ R i * L_k i) (fun _ _ ↦ Nat.zero_le _) hmem
        exact ((Nat.mul_le_mul_left k (Nat.le_add_left _ _)).trans hge).trans hsingle
      have hMj_pos : (0 : ℝ) < (M j : ℝ) := by
        have hpos : 1 ≤ k * L_k k := Nat.mul_pos hk ((data k).hL_ge2.trans' (by omega))
        exact_mod_cast hpos.trans (hLk_mul.trans hMj_ge)
      have hmul_real : (k : ℝ) * (L j : ℝ) ≤ (M j : ℝ) := by
        rw [show L j = L_k k by simp [L, hst_j]]
        exact_mod_cast hLk_mul.trans hMj_ge
      rw [div_le_div_iff₀ hMj_pos (by exact_mod_cast hk), one_mul, mul_comm]
      exact hmul_real
    have h0 : Tendsto (fun j : ℕ ↦ (L j : ℝ) / (M j : ℝ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨stageStart R (K + 1), fun j hj ↦ ?_⟩
      have hst_ge : K + 1 ≤ stage j := by
        have hsp_lt : j < stageStart R (stage j + 1) := (stageOf_spec hR_pos j).2
        by_contra hlt'; push Not at hlt'
        have hle_st := (stageStart_strictMono hR_pos).monotone (Nat.succ_le_of_lt hlt')
        exact not_lt_of_ge (hle_st.trans hj) hsp_lt
      have hbd := hL_div_le (stage j) (by omega) j (stageOf_spec hR_pos j).1
        (stageOf_spec hR_pos j).2
      have hnonneg : 0 ≤ (L j : ℝ) / (M j : ℝ) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      have hinv_le : 1 / ((stage j : ℝ)) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hst_ge)
      exact (hbd.trans hinv_le).trans_lt hK
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add h0
    rw [add_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun j hj ↦ ?_⟩)
    have hMj_pos : (0 : ℝ) < (M j : ℝ) := by
      have : 1 ≤ M j := hj.trans (hM_strictMono.id_le j)
      exact_mod_cast this
    have hsucc : (M (j + 1) : ℝ) = (M j : ℝ) + (L j : ℝ) := by
      change (blockStart L (j + 1) : ℝ) = (blockStart L j : ℝ) + (L j : ℝ)
      simp only [blockStart, Nat.cast_add]
    dsimp only
    rw [hsucc, add_div, div_self hMj_pos.ne']
  let Mφ : ℝ := oneSidedSupNorm φ
  let Mψ : ℝ := oneSidedSupNorm ψ
  obtain ⟨β₀, hβ₀_spec⟩ := (isCompact_Icc.image_of_continuousOn hstar_cont).bddAbove
  have hβ_le_β₀ : ∀ k : ℕ, sftBetaStar (FullRel ι) φ ψ (α_seq k) ≤ β₀ := fun k ↦
    hβ₀_spec ⟨α_seq k, Ioo_subset_Icc_self (hα_seq_mem k), rfl⟩
  have hβ_nn : ∀ k : ℕ, 0 ≤ sftBetaStar (FullRel ι) φ ψ (α_seq k) := fun k ↦
    sftBetaStar_nonneg_of_mem_Icc h hψ hρ (Ioo_subset_Icc_self (hα_seq_mem k))
  have hIφ_abs_le : ∀ k : ℕ, |(data k).Iφ| ≤ Mφ := fun k ↦ (data k).Iφ_abs_le
  have hδφ_pos : 0 < -Real.log ξ := neg_pos.mpr (Real.log_neg hξ.1 hξ.2)
  have hSφ_neg_ge : ∀ (ω : OneSidedMarkovSpace (FullRel ι)) (n : ℕ),
      (n : ℝ) * (-Real.log ξ) ≤ -birkhoffSum σ φ n ω := fun ω n ↦ by
    rw [birkhoffSum, ← Finset.sum_neg_distrib]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ ↦ neg_le_neg (hφ_neg _).1.le)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpref_frac_le : ∀ k ≥ 2, ∀ j : ℕ, stageStart R k ≤ j → j < stageStart R (k + 1) →
      (M (stageStart R (k - 1)) : ℝ) ≤ (M j : ℝ) / ((k : ℝ) - 1) := fun k hk j hj1 hj2 ↦ by
    have hge := stageCounts_mul_ge L_k (fun i ↦ le_trans (by omega) (data i).hL_ge2) (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1] at hge
    have hRk1_eq : (∑ i ∈ Finset.range k, R i * L_k i) =
        (∑ i ∈ Finset.range (k - 1), R i * L_k i) + R (k - 1) * L_k (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, Finset.sum_range_succ]
    have hMj_ge : M (stageStart R k) ≤ M j := hM_strictMono.monotone hj1
    have hMsk_eq : M (stageStart R k) = ∑ i ∈ Finset.range k, R i * L_k i :=
      blockStart_stageStart hR_pos k
    have hmul_nat : (k - 1) * M (stageStart R (k - 1)) ≤ M j := by
      have h1 : (k - 1) * (∑ i ∈ Finset.range (k - 1), R i * L_k i) ≤ R (k - 1) * L_k (k - 1) := by
        calc (k - 1) * (∑ i ∈ Finset.range (k - 1), R i * L_k i)
            ≤ k * ((∑ i ∈ Finset.range (k - 1), R i * L_k i) + L_k k) :=
              Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
          _ ≤ R (k - 1) * L_k (k - 1) := hge
      have h2 : M (stageStart R (k - 1)) = ∑ i ∈ Finset.range (k - 1), R i * L_k i :=
        blockStart_stageStart hR_pos (k - 1)
      rw [h2]
      calc (k - 1) * (∑ i ∈ Finset.range (k - 1), R i * L_k i)
          ≤ R (k - 1) * L_k (k - 1) := h1
        _ ≤ M (stageStart R k) := by rw [hMsk_eq, hRk1_eq]; exact Nat.le_add_left _ _
        _ ≤ M j := hMj_ge
    have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [le_div_iff₀ hk_sub, mul_comm]
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 :=
      (Nat.cast_sub (show 1 ≤ k by omega)).trans (by simp)
    rw [← hcast]
    exact_mod_cast hmul_nat
  have hconv_u : ∀ u ∈ goodProd,
      (Tendsto (fun j : ℕ ↦ birkhoffSum σ ψ (M j) (concatFull u) /
          birkhoffSum σ φ (M j) (concatFull u)) atTop (𝓝 α)) ∧
        (Tendsto (fun j : ℕ ↦
          Real.log (∏ m ∈ Finset.range j, (P_blk m {u m}).toReal) /
            birkhoffSum σ φ (M j) (concatFull u)) atTop
            (𝓝 (sftBetaStar (FullRel ι) φ ψ α))) := by
    intro u hu
    have hcyl_mem : ∀ m : ℕ,
        σ^[M m] (concatFull u) ∈ oneSidedCylinder (FullRel ι) (u m) := fun m ↦ by
      rw [mem_oneSidedCylinder_iff]
      intro r
      dsimp only [σ, concatFull]
      rw [oneSidedMarkovShift_iterate_val_apply, add_comm]
      exact concatSeq_blockStart_add hL_ge1 u m r.1 r.2
    have hsum_split : ∀ (f : OneSidedMarkovSpace (FullRel ι) → ℝ) (j : ℕ),
        birkhoffSum σ f (M j) (concatFull u) =
          ∑ m ∈ Finset.range j, birkhoffSum σ f (L m) (σ^[M m] (concatFull u)) := by
      intro f j; induction j with
      | zero => simp [M, blockStart, birkhoffSum]
      | succ j ih =>
        rw [Finset.sum_range_succ, ← ih]
        change birkhoffSum σ f (blockStart L j + L j) (concatFull u) =
          birkhoffSum σ f (blockStart L j) (concatFull u) +
            birkhoffSum σ f (L j) (σ^[blockStart L j] (concatFull u))
        exact birkhoffSum_add_right_apply σ f (blockStart L j) (L j) (concatFull u)
    let S_blk : ℕ → ℝ := fun m ↦ birkhoffSum σ φ (L m) (σ^[M m] (concatFull u))
    have hS_dev : ∀ m : ℕ, |S_blk m - (L m : ℝ) * (data (stage m)).Iφ| ≤
        (L m : ℝ) * (ε_seq (stage m) / 2) := fun m ↦
      (data (stage m)).hφ_dev (u m) (hu m) _ (hcyl_mem m)
    have hS_abs : ∀ m : ℕ, |S_blk m| ≤ (L m : ℝ) * Mφ := fun m ↦ by
      dsimp [S_blk]; rw [birkhoffSum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun t _ ↦ abs_apply_le_oneSidedSupNorm hφ_hol _).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hden : ∀ j : ℕ, (M j : ℝ) * (-Real.log ξ) ≤ -(∑ m ∈ Finset.range j, S_blk m) :=
      fun j ↦ by rw [← hsum_split φ j]; exact hSφ_neg_ge (concatFull u) (M j)
    constructor
    · let f_ψ : ℕ → ℝ := fun m ↦ birkhoffSum σ ψ (L m) (σ^[M m] (concatFull u))
      have hf_ψ : ∀ m : ℕ, |f_ψ m - (L m : ℝ) * (α_seq (stage m) * (data (stage m)).Iφ)| ≤
          (L m : ℝ) * (ε_seq (stage m) / 2) := fun m ↦
        (data (stage m)).hψ_dev (u m) (hu m) _ (hcyl_mem m)
      have hall_ψ : ∀ m : ℕ, |f_ψ m - α * S_blk m| ≤ (Mψ + |α| * Mφ) * (L m : ℝ) := fun m ↦ by
        have hbψ : |f_ψ m| ≤ (L m : ℝ) * Mψ := by
          dsimp [f_ψ]; rw [birkhoffSum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun t _ ↦ abs_apply_le_oneSidedSupNorm hψ _).trans_eq ?_)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc |f_ψ m - α * S_blk m|
            ≤ |f_ψ m| + |α| * |S_blk m| := (abs_sub _ _).trans_eq (by rw [abs_mul])
          _ ≤ (L m : ℝ) * Mψ + |α| * ((L m : ℝ) * Mφ) :=
              add_le_add hbψ (mul_le_mul_of_nonneg_left (hS_abs m) (abs_nonneg α))
          _ = (Mψ + |α| * Mφ) * (L m : ℝ) := by ring
      have ht := block_ratio_tendsto_of_dev hL_ge1 hR_pos hα_seq_tend hε_pos hε_anti hε_tend
        (oneSidedSupNorm_nonneg φ)
        (add_nonneg (oneSidedSupNorm_nonneg ψ)
          (mul_nonneg (abs_nonneg _) (oneSidedSupNorm_nonneg φ)))
        hδφ_pos hIφ_abs_le hf_ψ hS_dev hall_ψ hden hpref_frac_le
      refine ht.congr fun j ↦ ?_
      rw [← hsum_split ψ j, ← hsum_split φ j]
    · let f_p : ℕ → ℝ := fun m ↦ Real.log ((P_blk m {u m}).toReal)
      have hf_p : ∀ m : ℕ, |f_p m - (L m : ℝ) *
          (sftBetaStar (FullRel ι) φ ψ (α_seq (stage m)) * (data (stage m)).Iφ)| ≤
          (L m : ℝ) * (ε_seq (stage m) / 2) := fun m ↦ by
        dsimp [f_p]; rw [hP_blk_singleton m (u m) (hu m)]
        exact (data (stage m)).hlog_dev (u m) (hu m)
      have hall_p : ∀ m : ℕ,
          |f_p m - sftBetaStar (FullRel ι) φ ψ α * S_blk m| ≤
            (β₀ * Mφ + 1 + sftBetaStar (FullRel ι) φ ψ α * Mφ) * (L m : ℝ) := fun m ↦ by
        have hLm_nn : 0 ≤ (L m : ℝ) := Nat.cast_nonneg _
        have hlog_m : |f_p m| ≤ (β₀ * Mφ + 1) * (L m : ℝ) := by
          have h2 : |(L m : ℝ) * (sftBetaStar (FullRel ι) φ ψ (α_seq (stage m)) *
              (data (stage m)).Iφ)| ≤ (β₀ * Mφ) * (L m : ℝ) := by
            rw [abs_mul, abs_of_nonneg hLm_nn, abs_mul, abs_of_nonneg (hβ_nn (stage m))]
            have hm1 := mul_le_mul (hβ_le_β₀ (stage m)) (hIφ_abs_le (stage m)) (abs_nonneg _)
              (by linarith [hβ_nn (stage m), hβ_le_β₀ (stage m)])
            calc (L m : ℝ) * (sftBetaStar (FullRel ι) φ ψ (α_seq (stage m)) *
                  |(data (stage m)).Iφ|)
                ≤ (L m : ℝ) * (β₀ * Mφ) := mul_le_mul_of_nonneg_left hm1 hLm_nn
              _ = (β₀ * Mφ) * (L m : ℝ) := by ring
          have hε_le1 : ε_seq (stage m) / 2 ≤ 1 := by
            have := hε_anti (Nat.zero_le (stage m)); dsimp [ε_seq] at this; linarith
          have h3 : (L m : ℝ) * (ε_seq (stage m) / 2) ≤ 1 * (L m : ℝ) := by
            rw [mul_comm (L m : ℝ)]; exact mul_le_mul_of_nonneg_right hε_le1 hLm_nn
          calc |f_p m|
              ≤ |f_p m - (L m : ℝ) * (sftBetaStar (FullRel ι) φ ψ (α_seq (stage m)) *
                    (data (stage m)).Iφ)| +
                  |(L m : ℝ) * (sftBetaStar (FullRel ι) φ ψ (α_seq (stage m)) *
                    (data (stage m)).Iφ)| := by
                have := abs_add_le
                  (f_p m - (L m : ℝ) * (sftBetaStar (FullRel ι) φ ψ (α_seq (stage m)) *
                    (data (stage m)).Iφ))
                  ((L m : ℝ) * (sftBetaStar (FullRel ι) φ ψ (α_seq (stage m)) *
                    (data (stage m)).Iφ))
                simpa [sub_add_cancel] using this
            _ ≤ (L m : ℝ) * (ε_seq (stage m) / 2) + (β₀ * Mφ) * (L m : ℝ) :=
                add_le_add (hf_p m) h2
            _ ≤ 1 * (L m : ℝ) + (β₀ * Mφ) * (L m : ℝ) := add_le_add h3 le_rfl
            _ = (β₀ * Mφ + 1) * (L m : ℝ) := by ring
        calc |f_p m - sftBetaStar (FullRel ι) φ ψ α * S_blk m|
            ≤ |f_p m| + sftBetaStar (FullRel ι) φ ψ α * |S_blk m| :=
              (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hs_nn])
          _ ≤ (β₀ * Mφ + 1) * (L m : ℝ) + sftBetaStar (FullRel ι) φ ψ α * ((L m : ℝ) * Mφ) :=
              add_le_add hlog_m (mul_le_mul_of_nonneg_left (hS_abs m) hs_nn)
          _ = (β₀ * Mφ + 1 + sftBetaStar (FullRel ι) φ ψ α * Mφ) * (L m : ℝ) := by ring
      have hC_nn : 0 ≤ β₀ * Mφ + 1 + sftBetaStar (FullRel ι) φ ψ α * Mφ := by
        have := (hβ_nn 0).trans (hβ_le_β₀ 0)
        have := oneSidedSupNorm_nonneg φ
        positivity
      have ht := block_ratio_tendsto_of_dev hL_ge1 hR_pos hβ_seq_tend hε_pos hε_anti hε_tend
        (oneSidedSupNorm_nonneg φ) hC_nn hδφ_pos hIφ_abs_le hf_p hS_dev hall_p hden hpref_frac_le
      refine ht.congr fun j ↦ ?_
      have hlog_prod :
          Real.log (∏ m ∈ Finset.range j, (P_blk m {u m}).toReal) =
            ∑ m ∈ Finset.range j, f_p m := by
        refine Real.log_prod fun m _ ↦ ?_
        rw [hP_blk_singleton m (u m) (hu m)]
        have hpos_m := (data (stage m)).hprob_pos (u m) (hu m)
        have hZ_ne_top : (data (stage m)).Z ≠ ⊤ :=
          ((data (stage m)).hZ_le_one.trans_lt ENNReal.one_lt_top).ne
        have : IsProbabilityMeasure (data (stage m)).μq := (data (stage m)).hprob
        have hμ_ne_top : (data (stage m)).μq (oneSidedCylinder (FullRel ι) (u m)) ≠ ⊤ :=
          measure_ne_top _ _
        exact (ENNReal.toReal_pos
          (ENNReal.div_pos hpos_m.ne' hZ_ne_top).ne'
          (ENNReal.div_ne_top hμ_ne_top (data (stage m)).hZ_pos.ne')).ne'
      rw [hlog_prod, ← hsum_split φ j]
  have hball_in : ∀ (ω : OneSidedMarkovSpace (FullRel ι)) (m : ℕ),
      σ^[m] ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w₀) →
      ball (h.codingMap ω.1) (c₀ * diam (wordMap Φ (seqRestrict ω.1 m) '' Icc a b)) ⊆
        wordMap Φ (seqRestrict ω.1 m) '' Ioo a b := fun ω m hω ↦ by
    rw [seqRestrict_eq_list_ofFn]; exact hball_raw m ω hω
  have hm_hit_good : ∀ u ∈ goodProd, ∀ j : ℕ,
      σ^[M j] (concatFull u) ∈ oneSidedCylinder (FullRel ι) (wordToFin w₀) := fun u hu j ↦ by
    rw [mem_oneSidedCylinder_iff]
    intro i
    dsimp only [σ, concatFull]
    rw [oneSidedMarkovShift_iterate_val_apply, wordToFin_apply, add_comm]
    have hi2 : i.1 < 2 := by rw [← hw₀_len]; exact i.2
    have hi_lt : i.1 < L j := lt_of_lt_of_le hi2 (hL_ge2 j)
    change concatSeq hL_ge1 u (blockStart L j + i.1) = w₀[i.1]
    rw [concatSeq_blockStart_add hL_ge1 u j i.1 hi_lt]
    exact (data (stage j)).hw₀_mem (u j) (hu j) ⟨i.1, hi2⟩
  let F : Set ℝ := lowerPointwiseDimLevelSet ν α ∩
    {x : ℝ | ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α) ≤ lowerPointwiseDim ν_star x}
  have hF_meas : MeasurableSet F :=
    (measurableSet_lowerPointwiseDimLevelSet ν α).inter
      (measurable_lowerPointwiseDim ν_star measurableSet_Ici)
  have hgood_sub : π_blk '' goodProd ⊆ F := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := hconv_u u hu
    have hpt1 := (lowerPointwiseDim_map_codingMap_eq_of_hitSeq h hμ hψ hρ hc₀
      hball_in hM_strictMono (hm_hit_good u hu) hM_rat h1).2
    let p_u : ℕ → ℝ := fun j ↦ ∏ m ∈ Finset.range j, (P_blk m {u m}).toReal
    have hp_pos : ∀ j : ℕ, 0 < p_u j := fun j ↦
      Finset.prod_pos fun m _ ↦ by
        rw [hP_blk_singleton m (u m) (hu m)]
        have hpos_m := (data (stage m)).hprob_pos (u m) (hu m)
        have hZ_ne_top : (data (stage m)).Z ≠ ⊤ :=
          ((data (stage m)).hZ_le_one.trans_lt ENNReal.one_lt_top).ne
        have : IsProbabilityMeasure (data (stage m)).μq := (data (stage m)).hprob
        have hμ_ne_top : (data (stage m)).μq (oneSidedCylinder (FullRel ι) (u m)) ≠ ⊤ :=
          measure_ne_top _ _
        exact ENNReal.toReal_pos
          (ENNReal.div_pos hpos_m.ne' hZ_ne_top).ne'
          (ENNReal.div_ne_top hμ_ne_top (data (stage m)).hZ_pos.ne')
    have hν_le : ∀ j : ℕ, ν_star (ball (h.codingMap (concatFull u).1)
        (c₀ * diam (wordMap Φ (seqRestrict (concatFull u).1 (M j)) '' Icc a b))) ≤
        ENNReal.ofReal (p_u j) := fun j ↦ by
      have hsub_ball : ball (h.codingMap (concatFull u).1)
          (c₀ * diam (wordMap Φ (seqRestrict (concatFull u).1 (M j)) '' Icc a b)) ⊆
          wordMap Φ (seqRestrict (concatFull u).1 (M j)) '' Ioo a b :=
        hball_in (concatFull u) (M j) (hm_hit_good u hu j)
      have hpre_sub : π_blk ⁻¹' (wordMap Φ (seqRestrict (concatFull u).1 (M j)) '' Ioo a b) ∩
          goodProd ⊆ Set.pi (Finset.range j : Set ℕ) (fun m ↦ {u m}) := by
        intro v ⟨hv_img, _⟩ m hm
        have heq_w : seqRestrict (concatFull v).1 (M j) = seqRestrict (concatFull u).1 (M j) := by
          by_contra hne
          have hlen : (seqRestrict (concatFull u).1 (M j)).length =
              (seqRestrict (concatFull v).1 (M j)).length := by simp [length_seqRestrict]
          have hdisj := wordMap_image_Ioo_disjoint_image_Icc h hlen (Ne.symm hne)
          exact (Set.disjoint_left.mp hdisj) hv_img
            (h.codingMap_mem_wordMap_image (concatFull v).1 (M j))
        exact Set.mem_singleton_iff.mpr
          (((seqRestrict_concatSeq_eq_iff hL_ge1 v u j).mp heq_w) m
            (Finset.mem_range.mp (Finset.mem_coe.mp hm)))
      have hmeas_ball : ν_star (ball (h.codingMap (concatFull u).1)
          (c₀ * diam (wordMap Φ (seqRestrict (concatFull u).1 (M j)) '' Icc a b))) ≤
          P_prod (Set.pi (Finset.range j : Set ℕ) (fun m ↦ {u m})) := by
        calc ν_star (ball (h.codingMap (concatFull u).1)
              (c₀ * diam (wordMap Φ (seqRestrict (concatFull u).1 (M j)) '' Icc a b)))
            ≤ ν_star (wordMap Φ (seqRestrict (concatFull u).1 (M j)) '' Ioo a b) :=
              measure_mono hsub_ball
          _ = P_prod (π_blk ⁻¹' (wordMap Φ (seqRestrict (concatFull u).1 (M j)) '' Ioo a b)) :=
              Measure.map_apply hπ_blk_meas
                (by rw [h.wordMap_image_Ioo_eq_Ioo]; exact isOpen_Ioo.measurableSet)
          _ ≤ P_prod (Set.pi (Finset.range j : Set ℕ) (fun m ↦ {u m}) ∪ goodProdᶜ) :=
              measure_mono fun v hv ↦ by
                by_cases hvg : v ∈ goodProd
                · exact Or.inl (hpre_sub ⟨hv, hvg⟩)
                · exact Or.inr hvg
          _ ≤ P_prod (Set.pi (Finset.range j : Set ℕ) (fun m ↦ {u m})) + P_prod goodProdᶜ :=
              measure_union_le _ _
          _ = P_prod (Set.pi (Finset.range j : Set ℕ) (fun m ↦ {u m})) := by
              rw [hgood_null, add_zero]
      refine hmeas_ball.trans ?_
      rw [Measure.infinitePi_pi _ (fun m _ ↦ MeasurableSet.singleton _)]
      have hprod_eq : ∏ m ∈ Finset.range j, P_blk m {u m} = ENNReal.ofReal (p_u j) := by
        dsimp [p_u]
        rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        refine Finset.prod_congr rfl fun m _ ↦ (ENNReal.ofReal_toReal ?_).symm
        have : IsProbabilityMeasure (P_blk m) := hP_prob m
        exact measure_ne_top _ _
      exact hprod_eq.le
    have hpt2 := le_lowerPointwiseDim_of_ball_hitSeq h hc₀ hM_strictMono hM_rat hp_pos hν_le h2
    exact ⟨(mem_lowerPointwiseDimLevelSet_iff_of_nonneg hα_pos.le).mpr hpt1, hpt2⟩
  have hν_star_pos : 0 < ν_star F := by
    have h1 : (1 : ℝ≥0∞) ≤ ν_star F := by
      rw [Measure.map_apply hπ_blk_meas hF_meas, ← hgood_one]
      exact measure_mono ((subset_preimage_image π_blk goodProd).trans (preimage_mono hgood_sub))
    exact zero_lt_one.trans_le h1
  exact (ofReal_le_dimH_of_forall_le_lowerPointwiseDim hν_star_pos fun _ hx ↦ hx.2).trans
    (dimH_mono inter_subset_left)

end EndpointLowerBound

end Dynamics
