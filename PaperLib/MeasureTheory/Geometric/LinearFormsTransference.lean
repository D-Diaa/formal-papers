module

public import PaperLib.MeasureTheory.Geometric.LinearFormsPacking

public import PaperLib.MeasureTheory.Covering.LocalDoublingDensity

import PaperLib.MeasureTheory.Geometric.MassTransferenceTree
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Allen--Beresnevich Mass Transference Principle for Systems of Linear Forms

Full formalization under standard Lean axioms of the Allen--Beresnevich (2018) Mass Transference
Principle for
systems of linear forms on the unit cube $[0, 1]^{nm}$ in $\mathbb{R}^{nm}$:
- Multi-round Vitali packing of affine resonant plane grids and the divergent-ratio transference
  theorem (`gaugeHausdorffMeasure_linFormLimsupSet_eq_top_of_tendsto_div_atTop`,
  `gaugeHausdorffMeasure_linFormLimsupSet_eq_of_tendsto_div_atTop`).
- Lebesgue torus-ball scaling (`volume_linFormLimsupSet_eq_one_of_le_mul`) and the unified
  monotonic-ratio transference theorem across $L = 0$, $0 < L < \infty$, and $L = \infty$
  (`gaugeHausdorffMeasure_linFormLimsupSet_eq_of_monotoneOn_or_antitoneOn`,
  `gaugeHausdorffMeasure_linFormLimsupSet_eq_of_monotoneOn_or_antitoneOn_raw`).
- Convergent Hausdorff-series nullity
  (`gaugeHausdorffMeasure_linFormLimsupSet_eq_zero_of_summable`).
- Power-gauge specialization and concrete non-vacuity and sharpness witnesses.

## Main declarations

- `MeasureTheory.gaugeHausdorffMeasure_linFormLimsupSet_eq_top_of_tendsto_div_atTop`,
  `MeasureTheory.gaugeHausdorffMeasure_linFormLimsupSet_eq_of_tendsto_div_atTop`
- `MeasureTheory.isLocallyDoublingOn_volume_pi_Icc`,
  `MeasureTheory.volume_linFormLimsupSet_eq_one_of_le_mul`,
  `MeasureTheory.gaugeHausdorffMeasure_linFormLimsupSet_eq_of_monotoneOn_or_antitoneOn`,
  `MeasureTheory.gaugeHausdorffMeasure_linFormLimsupSet_eq_of_monotoneOn_or_antitoneOn_raw`
- `MeasureTheory.gaugeHausdorffMeasure_linFormLimsupSet_eq_zero_of_summable`
- `MeasureTheory.gaugeHausdorffMeasure_linFormLimsupSet_rpow_eq_top`,
  `MeasureTheory.gaugeHausdorffMeasure_linFormLimsupSet_explicit_witness_top`,
  `MeasureTheory.gaugeHausdorffMeasure_linFormLimsupSet_explicit_witness_zero`,
  `MeasureTheory.not_isDimensionFunction_linFormDimGauge_endpoint`
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Multi-Round Vitali Packing and Divergent-Ratio Mass Transference -/

section DivergentRatioMTP

private lemma volume_pi_ball_nm' {n m : ℕ} (x : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal ((2 * r) ^ (n * m)) := by
  rw [Real.volume_pi_ball x hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma volume_pi_closedBall_nm' {n m : ℕ} (x : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal ((2 * r) ^ (n * m)) := by
  rw [Real.volume_pi_closedBall x hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma list_sum_flatMap_lf {α : Type*} (l : List α) (g : α → List ℝ) :
    (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_map_flatten_lf {α : Type*} (rounds : List (List α)) (f : α → ℝ) :
    (rounds.flatten.map f).sum = (rounds.map fun l ↦ (l.map f).sum).sum := by
  induction rounds with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]

private lemma list_sum_map_mul_right_lf {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a ↦ f a * c).sum = (l.map f).sum * c := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, add_mul]

private lemma list_sum_map_mul_left_lf {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a ↦ c * f a).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, mul_add]

private lemma list_sum_map_add_lf {α : Type*} (l : List α) (f₁ f₂ : α → ℝ) :
    (l.map fun a ↦ f₁ a + f₂ a).sum = (l.map f₁).sum + (l.map f₂).sum := by
  induction l with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma rounds_sum_ge_lf {α : Type*} (rounds : List (List α)) (F : α → ℝ) (B : ℝ)
    (hB : ∀ (u : ℕ) (hu : u < rounds.length), B ≤ ((rounds[u]'hu).map F).sum) :
    (rounds.length : ℝ) * B ≤ (rounds.flatten.map F).sum := by
  rw [list_sum_map_flatten_lf]; induction rounds with
  | nil => simp
  | cons a tl ih =>
    have h0 := hB 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, List.map_cons,
      List.sum_cons]
    linarith [ih fun u hu ↦ hB (u + 1) (Nat.succ_lt_succ hu)]

private lemma rounds_sum_le_lf {α : Type*} (rounds : List (List α)) (F : α → ℝ) (B : ℝ)
    (hB : ∀ (u : ℕ) (hu : u < rounds.length), ((rounds[u]'hu).map F).sum ≤ B) :
    (rounds.flatten.map F).sum ≤ (rounds.length : ℝ) * B := by
  rw [list_sum_map_flatten_lf]; induction rounds with
  | nil => simp
  | cons a tl ih =>
    have h0 := hB 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, List.map_cons,
      List.sum_cons]
    linarith [ih fun u hu ↦ hB (u + 1) (Nat.succ_lt_succ hu)]

private lemma list_sublist_filter_lf {α : Type*} {p : α → Bool} {s l : List α}
    (hs : s.Sublist l) (hp : ∀ a ∈ s, p a = true) : s.Sublist (l.filter p) := by
  induction hs with
  | slnil => exact .slnil
  | cons a _ ih =>
    rw [List.filter_cons]; split_ifs
    · exact .cons a (ih hp)
    · exact ih hp
  | cons_cons a _ ih =>
    simp only [List.filter_cons, hp a (List.mem_cons_self ..), ↓reduceIte]
    exact .cons_cons a (ih fun b hb ↦ hp b (List.mem_cons_of_mem a hb))

private lemma list_sum_map_le_sublist_lf {α : Type*} {w : α → ℝ} {s l : List α}
    (hs : s.Sublist l) (hw : ∀ a ∈ l, 0 ≤ w a) : (s.map w).sum ≤ (l.map w).sum := by
  induction hs with
  | slnil => simp
  | cons a _ ih =>
    have ha := hw a (List.mem_cons_self ..)
    have hr := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]; linarith
  | cons_cons a _ ih =>
    have hr := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_sum_ite_le_of_atMostOne {α : Type*} (l : List α) (p : α → Bool) (w : α → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hw : ∀ a ∈ l, p a = true → w a ≤ M)
    (huniq : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      p (l[i]'hi) = true → p (l[j]'hj) = true → i = j) :
    (l.map fun a ↦ if p a then w a else 0).sum ≤ M := by
  induction l with
  | nil => simpa using hM
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hhd : p hd = true
    · have hzero : (tl.map fun a ↦ if p a then w a else 0).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          have hne : p (tl[j]'hj) ≠ true := fun hpt ↦ by
            have := huniq 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) hhd hpt
            omega
          simp [hne]
      simp only [hhd, ↓reduceIte, hzero, add_zero]
      exact hw hd (List.mem_cons_self ..) hhd
    · simp only [hhd, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih (fun a ha ↦ hw a (List.mem_cons_of_mem hd ha)) fun i j hi hj hpi hpj ↦ by
        have := huniq (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hpi hpj
        omega

private lemma flatten_getElem_decomp {α : Type*} (rounds : List (List α))
    (k : ℕ) (hk : k < rounds.flatten.length) :
    ∃ (u : ℕ) (hu : u < rounds.length) (j : ℕ) (hj : j < (rounds[u]'hu).length),
      rounds.flatten[k] = (rounds[u]'hu)[j]'hj ∧
      k = ((rounds.take u).map List.length).sum + j := by
  induction rounds generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    simp only [List.flatten_cons, List.length_append] at hk
    by_cases hkhd : k < hd.length
    · refine ⟨0, Nat.zero_lt_succ _, k, hkhd, ?_, by simp⟩
      simp only [List.flatten_cons]; exact List.getElem_append_left hkhd
    · push Not at hkhd
      obtain ⟨u, hu, j, hj, hget, keq⟩ := ih (k - hd.length) (by omega)
      refine ⟨u + 1, Nat.succ_lt_succ hu, j, hj, ?_, ?_⟩
      · simp only [List.flatten_cons]; rw [List.getElem_append_right hkhd, hget]; rfl
      · rw [List.take_succ_cons, List.map_cons, List.sum_cons]; omega

private lemma take_length_sum_mono_lt {α : Type*} (rounds : List (List α))
    {u₂ u₁ : ℕ} (hu₂ : u₂ < rounds.length) (hlt : u₂ < u₁) :
    ((rounds.take u₂).map List.length).sum + (rounds[u₂]'hu₂).length ≤
      ((rounds.take u₁).map List.length).sum := by
  obtain ⟨d, hd⟩ : ∃ d, u₁ = (u₂ + 1) + d := ⟨u₁ - (u₂ + 1), by omega⟩
  have hsplit : rounds.take u₁ = rounds.take (u₂ + 1) ++ (rounds.drop (u₂ + 1)).take d := by
    rw [hd, List.take_add]
  rw [hsplit, List.take_succ_eq_append_getElem hu₂, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnn : 0 ≤ (((rounds.drop (u₂ + 1)).take d).map List.length).sum :=
    List.sum_nonneg fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨_, -, rfl⟩; exact Nat.zero_le _
  omega

private lemma LinFormDivCtx.rounds_disj_three {n m : ℕ} (ctx : LinFormDivCtx n m)
    {c' : Fin n × Fin m → ℝ} {r_L η_rad : ℝ} {Q_min : ℕ}
    {rounds : List (List (LinFormVitaliBall n m))}
    (hrounds : ∀ (u : ℕ) (hu : u < rounds.length),
      let U_u := Metric.ball c' (r_L / 8) \ linFormRoundExclusion rounds u
      (rounds[u]'hu).Pairwise (fun b₁ b₂ ↦
        Disjoint (Metric.closedBall b₁.w (4 * b₁.δg)) (Metric.closedBall b₂.w (4 * b₂.δg))) ∧
      (∀ b ∈ rounds[u]'hu, LinFormVitaliBallOk ctx U_u Q_min η_rad b) ∧
      ctx.cRound * r_L ^ (n * m) ≤ ((rounds[u]'hu).map fun b ↦ b.δg ^ (n * m)).sum) :
    (rounds.flatten.flatMap fun b ↦ b.points.map fun z ↦ (z, b.ρc)).Pairwise
      (fun p₁ p₂ ↦ Disjoint (Metric.closedBall p₁.1 (3 * p₁.2))
        (Metric.closedBall p₂.1 (3 * p₂.2))) := by
  have hflat_pw : rounds.flatten.Pairwise (fun b₁ b₂ ↦
      ∀ z₁ ∈ b₁.points, ∀ z₂ ∈ b₂.points,
        Disjoint (Metric.closedBall z₁ (3 * b₁.ρc)) (Metric.closedBall z₂ (3 * b₂.ρc))) := by
    rw [List.pairwise_iff_getElem]; intro k₁ k₂ hk₁ hk₂ hlt
    obtain ⟨u₁, hu₁, j₁, hj₁, hb₁, hk₁_eq⟩ := flatten_getElem_decomp rounds k₁ hk₁
    obtain ⟨u₂, hu₂, j₂, hj₂, hb₂, hk₂_eq⟩ := flatten_getElem_decomp rounds k₂ hk₂
    rw [hb₁, hb₂]; intro z₁ hz₁ z₂ hz₂
    have hok₁ := (hrounds u₁ hu₁).2.1 _ (List.getElem_mem hj₁)
    have hok₂ := (hrounds u₂ hu₂).2.1 _ (List.getElem_mem hj₂)
    rcases lt_trichotomy u₁ u₂ with hu_lt | rfl | hu_gt
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (hok₂.hU ((hok₂.hpts_mem z₂ hz₂).2.2.1 hx₂)).2 ?_
      refine mem_linFormRoundExclusion_iff.mpr
        ⟨_, List.mem_flatten.mpr ⟨rounds[u₁]'hu₁, ?_, List.getElem_mem hj₁⟩, z₁, hz₁, hx₁⟩
      rw [List.mem_take_iff_getElem]; exact ⟨u₁, by omega, rfl⟩
    · exact (List.pairwise_iff_getElem.mp (hrounds u₁ hu₁).1 j₁ j₂ hj₁ hj₂ (by omega)).mono
        (hok₁.hpts_mem z₁ hz₁).2.2.1 (hok₂.hpts_mem z₂ hz₂).2.2.1
    · exact absurd (take_length_sum_mono_lt rounds hu₂ hu_gt) (by omega)
  rw [List.pairwise_flatMap]; refine ⟨fun b hb ↦ ?_, ?_⟩
  · rcases List.mem_flatten.mp hb with ⟨l, hl, hbl⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hl
    rw [List.pairwise_map]; exact ((hrounds u hu).2.1 b hbl).hpts_pw
  · refine hflat_pw.imp fun {b₁ b₂} h p₁ hp₁ p₂ hp₂ ↦ ?_
    rcases List.mem_map.mp hp₁ with ⟨z₁, hz₁, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨z₂, hz₂, rfl⟩
    exact h z₁ hz₁ z₂ hz₂

private lemma LinFormDivCtx.rounds_big_uniq {n m : ℕ} (ctx : LinFormDivCtx n m)
    {c' y : Fin n × Fin m → ℝ} {r_L η_rad ρ : ℝ} {Q_min : ℕ}
    {rounds : List (List (LinFormVitaliBall n m))}
    (hrounds : ∀ (u : ℕ) (hu : u < rounds.length),
      let U_u := Metric.ball c' (r_L / 8) \ linFormRoundExclusion rounds u
      (rounds[u]'hu).Pairwise (fun b₁ b₂ ↦
        Disjoint (Metric.closedBall b₁.w (4 * b₁.δg)) (Metric.closedBall b₂.w (4 * b₂.δg))) ∧
      (∀ b ∈ rounds[u]'hu, LinFormVitaliBallOk ctx U_u Q_min η_rad b) ∧
      ctx.cRound * r_L ^ (n * m) ≤ ((rounds[u]'hu).map fun b ↦ b.δg ^ (n * m)).sum)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < rounds.flatten.length) (hk₂ : k₂ < rounds.flatten.length)
    (hhit₁ : ∃ z ∈ rounds.flatten[k₁].points,
      (Metric.closedBall z rounds.flatten[k₁].ρc ∩ Metric.ball y ρ).Nonempty)
    (hhit₂ : ∃ z ∈ rounds.flatten[k₂].points,
      (Metric.closedBall z rounds.flatten[k₂].ρc ∩ Metric.ball y ρ).Nonempty)
    (hρ₁ : rounds.flatten[k₁].ρc ≤ ρ) (hρ₂ : rounds.flatten[k₂].ρc ≤ ρ)
    (hbig₁ : ρ < rounds.flatten[k₁].δg) (hbig₂ : ρ < rounds.flatten[k₂].δg) :
    k₁ = k₂ := by
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hk₂ hk₁ hhit₂ hhit₁ hρ₂ hρ₁ hbig₂ hbig₁ (Ne.symm hne) (by omega)
  obtain ⟨u₁, hu₁, j₁, hj₁, hget₁, hk₁_eq⟩ := flatten_getElem_decomp rounds k₁ hk₁
  obtain ⟨u₂, hu₂, j₂, hj₂, hget₂, hk₂_eq⟩ := flatten_getElem_decomp rounds k₂ hk₂
  let b₁ := rounds.flatten[k₁]; let b₂ := rounds.flatten[k₂]
  have hb₁_mem : b₁ ∈ rounds[u₁]'hu₁ := by dsimp only [b₁]; rw [hget₁]; exact List.getElem_mem hj₁
  have hb₂_mem : b₂ ∈ rounds[u₂]'hu₂ := by dsimp only [b₂]; rw [hget₂]; exact List.getElem_mem hj₂
  have hok₁ := (hrounds u₁ hu₁).2.1 b₁ hb₁_mem
  have hok₂ := (hrounds u₂ hu₂).2.1 b₂ hb₂_mem
  obtain ⟨z₁, hz₁, v₁, hv₁B, hv₁V⟩ := hhit₁
  obtain ⟨z₂, hz₂, v₂, hv₂B, hv₂V⟩ := hhit₂
  have hdz₁ : dist z₁ b₁.w ≤ b₁.δg / 2 := Metric.mem_closedBall.mp (hok₁.hpts_mem z₁ hz₁).1
  have hdz₂ : dist z₂ b₂.w ≤ b₂.δg / 2 := Metric.mem_closedBall.mp (hok₂.hpts_mem z₂ hz₂).1
  have hdist_z₁y : dist z₁ y < b₁.ρc + ρ := by
    rw [Metric.mem_closedBall] at hv₁B; rw [Metric.mem_ball] at hv₁V
    linarith [dist_triangle z₁ v₁ y, dist_comm z₁ v₁]
  have hdist_z₂y : dist y z₂ < ρ + b₂.ρc := by
    rw [Metric.mem_closedBall] at hv₂B; rw [Metric.mem_ball] at hv₂V
    linarith [dist_triangle y v₂ z₂, dist_comm y v₂]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ctx.hn
  have hρc1_ub : b₁.ρc ≤ b₁.δg / 14 := by nlinarith [hok₁.hρc_le_δg, hok₁.hρc_pos]
  have hρc2_ub : b₂.ρc ≤ b₂.δg / 14 := by nlinarith [hok₂.hρc_le_δg, hok₂.hρc_pos]
  rcases lt_trichotomy u₁ u₂ with hu_lt | rfl | hu_gt
  · have hz₁_in : z₁ ∈ Metric.closedBall b₂.w (4 * b₂.δg) := Metric.mem_closedBall.mpr <| by
      linarith [dist_triangle z₁ y b₂.w, dist_triangle y z₂ b₂.w]
    have hz₁_excl : z₁ ∈ linFormRoundExclusion rounds u₂ := by
      refine mem_linFormRoundExclusion_iff.mpr
        ⟨b₁, List.mem_flatten.mpr ⟨rounds[u₁]'hu₁, ?_, hb₁_mem⟩,
          z₁, hz₁, Metric.mem_closedBall_self (by linarith [hok₁.hρc_pos])⟩
      rw [List.mem_take_iff_getElem]; exact ⟨u₁, by omega, rfl⟩
    exact (hok₂.hU hz₁_in).2 hz₁_excl
  · have hdisj_w := List.pairwise_iff_getElem.mp (hrounds u₁ hu₁).1 j₁ j₂ hj₁ hj₂ (by omega)
    have hdisj_b : Disjoint (Metric.closedBall b₁.w (4 * b₁.δg))
        (Metric.closedBall b₂.w (4 * b₂.δg)) := by
      dsimp only [b₁, b₂]; rwa [hget₁, hget₂]
    have hdist_w : dist b₁.w b₂.w < 4 * max b₁.δg b₂.δg := by
      have hm1 : b₁.δg ≤ max b₁.δg b₂.δg := le_max_left _ _
      have hm2 : b₂.δg ≤ max b₁.δg b₂.δg := le_max_right _ _
      linarith [dist_triangle b₁.w z₁ b₂.w, dist_triangle z₁ y b₂.w,
        dist_triangle y z₂ b₂.w, dist_comm b₁.w z₁]
    rcases le_total b₁.δg b₂.δg with hle | hge
    · exact Set.disjoint_left.mp hdisj_b (Metric.mem_closedBall_self (by linarith [hok₁.hδg_pos]))
        (Metric.mem_closedBall.mpr (by simpa [max_eq_right hle] using hdist_w.le))
    · exact Set.disjoint_left.mp hdisj_b
        (Metric.mem_closedBall.mpr (by rw [dist_comm]; simpa [max_eq_left hge] using hdist_w.le))
        (Metric.mem_closedBall_self (by linarith [hok₂.hδg_pos]))
  · exact absurd (take_length_sum_mono_lt rounds hu₂ hu_gt) (by omega)

private lemma LinFormDivCtx.rounds_small_round {n m : ℕ} (ctx : LinFormDivCtx n m)
    {U_u : Set (Fin n × Fin m → ℝ)} {y : Fin n × Fin m → ℝ} {η_rad ρ : ℝ} (hρ : 0 < ρ)
    {Q_min : ℕ} {lu : List (LinFormVitaliBall n m)}
    (pts_hit : LinFormVitaliBall n m → List (Fin n × Fin m → ℝ))
    (hpts_sub : ∀ b ∈ lu, (pts_hit b).Sublist b.points)
    (hpts_hit : ∀ b ∈ lu, ∀ z ∈ pts_hit b, (Metric.closedBall z b.ρc ∩ Metric.ball y ρ).Nonempty)
    (hpw_u : lu.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.w (4 * b₁.δg)) (Metric.closedBall b₂.w (4 * b₂.δg))))
    (hok_u : ∀ b ∈ lu, LinFormVitaliBallOk ctx U_u Q_min η_rad b)
    (hhit_ρc : ∀ b ∈ lu,
      (∃ z ∈ b.points, (Metric.closedBall z b.ρc ∩ Metric.ball y ρ).Nonempty) → b.ρc ≤ ρ) :
    (lu.map fun b ↦
      if (!(pts_hit b).isEmpty && decide (b.δg ≤ ρ)) then
        (((pts_hit b).length : ℝ) * ctx.f b.ρc)
      else 0).sum ≤ (2 : ℝ) ^ (n * m) * ρ ^ (n * m) := by
  classical
  let isSmall (b : LinFormVitaliBall n m) : Bool := !(pts_hit b).isEmpty && decide (b.δg ≤ ρ)
  let w_hit (b : LinFormVitaliBall n m) : ℝ := ((pts_hit b).length : ℝ) * ctx.f b.ρc
  let S_idx : Finset (Fin lu.length) := Finset.univ.filter fun j ↦ isSmall (lu[j.1]'j.2)
  have hsum_idx : (lu.map fun b ↦ if isSmall b then w_hit b else 0).sum ≤
      ∑ j ∈ S_idx, (lu[j.1]'j.2).δg ^ (n * m) := by
    let val (b : LinFormVitaliBall n m) : ℝ := if isSmall b then w_hit b else 0
    have h1 : ∀ (l : List (LinFormVitaliBall n m)),
        (l.map val).sum = ∑ j : Fin l.length, val (l[j.1]'j.2) := fun l ↦ by
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, ih]
        exact ((Fin.sum_univ_succ fun j : Fin (tl.length + 1) ↦ val ((a :: tl)[j.1]'j.2)).trans
          (by simp)).symm
    change (lu.map val).sum ≤ _; rw [h1 lu]; dsimp only [val]; rw [← Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmem_j := List.getElem_mem j.2
    have hbok := hok_u _ hmem_j
    exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (hpts_sub _ hmem_j).length_le)
      (ctx.hf.pos hbok.hρc_pos).le).trans hbok.hpts_ub
  have hvol_idx : ENNReal.ofReal (∑ j ∈ S_idx, (8 * (lu[j.1]'j.2).δg) ^ (n * m)) ≤
      ENNReal.ofReal ((16 * ρ) ^ (n * m)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      pow_nonneg (by linarith [(hok_u _ (List.getElem_mem j.2)).hδg_pos]) _]
    have hdisj_S : (S_idx : Set (Fin lu.length)).PairwiseDisjoint
        (fun j ↦ Metric.closedBall (lu[j.1]'j.2).w (4 * (lu[j.1]'j.2).δg)) := fun j₁ _ j₂ _ h ↦
      (lt_trichotomy j₁.1 j₂.1).elim (List.pairwise_iff_getElem.mp hpw_u j₁.1 j₂.1 j₁.2 j₂.2)
        fun h2 ↦ h2.elim (fun heq ↦ absurd (Fin.ext heq) h)
          fun hgt ↦ (List.pairwise_iff_getElem.mp hpw_u j₂.1 j₁.1 j₂.2 j₁.2 hgt).symm
    calc ∑ j ∈ S_idx, ENNReal.ofReal ((8 * (lu[j.1]'j.2).δg) ^ (n * m))
        = ∑ j ∈ S_idx, volume (Metric.closedBall (lu[j.1]'j.2).w (4 * (lu[j.1]'j.2).δg)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hp := (hok_u _ (List.getElem_mem j.2)).hδg_pos
            rw [volume_pi_closedBall_nm' _ (by linarith),
              show 2 * (4 * (lu[j.1]'j.2).δg) = 8 * (lu[j.1]'j.2).δg by ring]
      _ = volume (⋃ j ∈ S_idx, Metric.closedBall (lu[j.1]'j.2).w (4 * (lu[j.1]'j.2).δg)) :=
          (measure_biUnion_finset hdisj_S fun _ _ ↦ measurableSet_closedBall).symm
      _ ≤ ENNReal.ofReal ((16 * ρ) ^ (n * m)) := by
          have hsub_y : (⋃ j ∈ S_idx, Metric.closedBall (lu[j.1]'j.2).w (4 * (lu[j.1]'j.2).δg)) ⊆
              Metric.closedBall y (8 * ρ) := iUnion₂_subset fun j hj ↦ by
            have hmem_j := List.getElem_mem j.2
            have hsm := (Finset.mem_filter.mp hj).2
            have hh : !(pts_hit (lu[j.1]'j.2)).isEmpty = true := ((Bool.and_eq_true _ _).mp hsm).1
            have hδg_le : (lu[j.1]'j.2).δg ≤ ρ :=
              of_decide_eq_true ((Bool.and_eq_true _ _).mp hsm).2
            obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (pts_hit (lu[j.1]'j.2))
              (by simpa [List.isEmpty_iff] using hh)
            have hzp : z ∈ (lu[j.1]'j.2).points := (hpts_sub _ hmem_j).subset hz
            obtain ⟨v, hvB, hvV⟩ := hpts_hit _ hmem_j z hz
            have hρc_le : (lu[j.1]'j.2).ρc ≤ ρ := hhit_ρc _ hmem_j ⟨z, hzp, v, hvB, hvV⟩
            have hbok := hok_u _ hmem_j
            have hdz : dist z (lu[j.1]'j.2).w ≤ (lu[j.1]'j.2).δg / 2 :=
              Metric.mem_closedBall.mp (hbok.hpts_mem z hzp).1
            intro x hx; rw [Metric.mem_closedBall] at hx hvB ⊢; rw [Metric.mem_ball] at hvV
            linarith [dist_triangle x (lu[j.1]'j.2).w y, dist_triangle (lu[j.1]'j.2).w z y,
              dist_triangle z v y, dist_comm (lu[j.1]'j.2).w z, dist_comm z v]
          exact (measure_mono hsub_y).trans_eq
            (by rw [volume_pi_closedBall_nm' y (by positivity), show 2 * (8 * ρ) = 16 * ρ by ring])
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_idx
  have h8 : (8 : ℝ) ^ (n * m) * ∑ j ∈ S_idx, (lu[j.1]'j.2).δg ^ (n * m) ≤
      (8 : ℝ) ^ (n * m) * ((2 : ℝ) ^ (n * m) * ρ ^ (n * m)) := by
    rw [Finset.mul_sum]; simp only [← mul_pow]
    exact hreal.trans_eq (by rw [show (16 * ρ : ℝ) = 8 * (2 * ρ) by ring, mul_pow, mul_pow])
  exact hsum_idx.trans (le_of_mul_le_mul_left h8 (by positivity))

private lemma LinFormDivCtx.exists_ballBranching {n m : ℕ} (ctx : LinFormDivCtx n m) :
    ∃ ρmax > 0, ∀ (c_L : Fin n × Fin m → ℝ) (r_L w : ℝ) (Q_min : ℕ),
      c_L ∈ Set.Icc 0 1 → 0 < r_L → r_L ≤ ρmax → 0 < w →
      ∀ {A : ℝ}, 0 < A → w ≤ A * ctx.f r_L →
      ∃ children : List ((Fin n × Fin m → ℝ) × ℝ × ℝ),
        children ≠ [] ∧
        (∀ ch ∈ children, ch.1 ∈ Set.Icc 0 1 ∧ 0 < ch.2.1 ∧ ch.2.1 ≤ r_L / 4 ∧
          0 < ch.2.2 ∧ ch.2.2 ≤ A * ctx.f ch.2.1 ∧
          Metric.closedBall ch.1 ch.2.1 ⊆ Metric.closedBall c_L r_L ∧
          Metric.closedBall ch.1 ch.2.1 ⊆
            ⋃ (q : Fin n → ℤ) (_ : max 1 Q_min ≤ linFormSupNorm q),
              linFormResonantSet n m q
                (Metric.ball (ctx.c (linFormSupNorm q)) (ctx.r (linFormSupNorm q)))) ∧
        (children.map fun ch ↦ ch.2.2).sum = w ∧
        (∀ (y : Fin n × Fin m → ℝ) (ρ : ℝ) (S : List ((Fin n × Fin m → ℝ) × ℝ × ℝ)),
          0 < ρ → ρ < r_L → S.Sublist children → 2 ≤ S.length →
          (∀ ch ∈ S, (Metric.closedBall ch.1 ch.2.1 ∩ Metric.ball y ρ).Nonempty) →
          (S.map fun ch ↦ ch.2.2).sum ≤ A * ctx.cBall * ctx.f ρ) := by
  classical
  have hc_pos : 0 < ctx.cR := ctx.cR_pos
  obtain ⟨r_div, hr_div, hdiv_big⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ctx.hdiv.eventually
      (Filter.eventually_ge_atTop (ctx.cR / (4 : ℝ) ^ (n * m)))))
  let ρmax := min 1 (r_div / 2)
  refine ⟨ρmax, lt_min zero_lt_one (half_pos hr_div),
    fun c_L r_L w Q_min hc_L hr_L hr_le hw {A} hA hw_le ↦ ?_⟩
  obtain ⟨c', hc'_Icc, hc'_sub⟩ :=
    exists_shifted_ball_subset_Icc hc_L hr_L (hr_le.trans (min_le_left _ _))
  let r_L' := r_L / 4; have hr_L' : 0 < r_L' := by positivity
  let X_ratio := (4 : ℝ) ^ (n * m) * (ctx.f r_L / r_L ^ (n * m)) / ctx.cR
  have hX_ge1 : 1 ≤ X_ratio := by
    have h1 : ctx.cR / (4 : ℝ) ^ (n * m) ≤ ctx.f r_L / r_L ^ ((n * m : ℕ) : ℝ) :=
      hdiv_big (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr_L]
        linarith [hr_le.trans (min_le_right _ _)]) (mem_Ioi.mpr hr_L)
    simp only [Real.rpow_natCast] at h1; dsimp only [X_ratio]; rw [le_div_iff₀ hc_pos]
    simpa [mul_div_cancel₀ _ (by positivity : (4 : ℝ) ^ (n * m) ≠ 0)] using
      mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (n * m))
  let T : ℕ := Nat.ceil X_ratio; have hT : 1 ≤ T := Nat.ceil_pos.mpr (by linarith)
  have hT_ub : (T : ℝ) ≤ 2 * X_ratio := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X_ratio)]
  obtain ⟨rounds, hlen, hrounds, -⟩ :=
    ctx.multi_rounds hr_L' hc'_Icc Q_min hr_L' T hT T le_rfl
  let S_tot : ℝ := (rounds.flatten.map fun b ↦ (b.points.length : ℝ) * ctx.f b.ρc).sum
  have hS_ge : ctx.f r_L ≤ S_tot := by
    have hround_lb : ∀ (u : ℕ) (hu : u < rounds.length),
        ctx.cR * r_L' ^ (n * m) ≤
          ((rounds[u]'hu).map fun b ↦ (b.points.length : ℝ) * ctx.f b.ρc).sum := fun u hu ↦ by
      have hmap_le : ∀ (l : List (LinFormVitaliBall n m)),
          (∀ b ∈ l, ctx.cGrid * b.δg ^ (n * m) ≤ (b.points.length : ℝ) * ctx.f b.ρc) →
          ctx.cGrid * (l.map fun b ↦ b.δg ^ (n * m)).sum ≤
            (l.map fun b ↦ (b.points.length : ℝ) * ctx.f b.ρc).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          linarith [hl a (List.mem_cons_self ..), ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)]
      calc ctx.cR * r_L' ^ (n * m)
          = ctx.cGrid * (ctx.cRound * r_L' ^ (n * m)) := by rw [ctx.cR_def]; ring
        _ ≤ ctx.cGrid * ((rounds[u]'hu).map fun b ↦ b.δg ^ (n * m)).sum :=
          mul_le_mul_of_nonneg_left (hrounds u hu).2.2 ctx.cGrid_pos.le
        _ ≤ ((rounds[u]'hu).map fun b ↦ (b.points.length : ℝ) * ctx.f b.ρc).sum :=
          hmap_le _ fun b hb ↦ ((hrounds u hu).2.1 b hb).hpts_lb
    have hsum_rounds : (T : ℝ) * (ctx.cR * r_L' ^ (n * m)) ≤ S_tot := by
      simpa only [hlen] using rounds_sum_ge_lf rounds _ _ hround_lb
    have heq : X_ratio * (ctx.cR * r_L' ^ (n * m)) = ctx.f r_L := by
      dsimp only [X_ratio, r_L']; rw [div_pow]
      have hrp : r_L ^ (n * m) ≠ 0 := (pow_pos hr_L _).ne'
      have h4p : (4 : ℝ) ^ (n * m) ≠ 0 := by positivity
      field_simp [hc_pos.ne', hrp, h4p]
    exact (heq ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)).trans hsum_rounds
  have hS_pos : 0 < S_tot := (ctx.hf.pos hr_L).trans_le hS_ge
  let mkCh (b : LinFormVitaliBall n m) (z : Fin n × Fin m → ℝ) :
      (Fin n × Fin m → ℝ) × ℝ × ℝ := (z, b.ρc, ctx.f b.ρc / S_tot * w)
  let children := rounds.flatten.flatMap fun b ↦ b.points.map (mkCh b)
  have hok_all : ∀ b ∈ rounds.flatten, ∃ U_u ⊆ Metric.ball c' (r_L' / 8),
      LinFormVitaliBallOk ctx U_u Q_min r_L' b := fun b hb ↦ by
    rcases List.mem_flatten.mp hb with ⟨l, hl, hbl⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hl
    exact ⟨_, Set.sdiff_subset, (hrounds u hu).2.1 b hbl⟩
  have hratio_A : w / S_tot ≤ A :=
    (div_le_iff₀ hS_pos).mpr (hw_le.trans (mul_le_mul_of_nonneg_left hS_ge hA.le))
  refine ⟨children, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 < rounds.length := hlen ▸ hT
    have hpos_sum := (mul_pos ctx.cRound_pos (pow_pos hr_L' _)).trans_le (hrounds 0 h0).2.2
    obtain ⟨b₀, hb₀⟩ : ∃ b, b ∈ rounds[0]'h0 := by
      cases h : rounds[0]'h0 with | nil => simp [h] at hpos_sum | cons b _ => exact ⟨b, by simp⟩
    obtain ⟨z₀, hz₀⟩ := List.exists_mem_of_ne_nil b₀.points ((hrounds 0 h0).2.1 b₀ hb₀).hpts_ne
    intro hemp
    have hmem_ch : mkCh b₀ z₀ ∈ children := List.mem_flatMap.mpr
      ⟨b₀, List.mem_flatten.mpr ⟨rounds[0]'h0, List.getElem_mem h0, hb₀⟩,
        List.mem_map.mpr ⟨z₀, hz₀, rfl⟩⟩
    rw [hemp] at hmem_ch; exact List.not_mem_nil hmem_ch
  · intro ch hch
    rcases List.mem_flatMap.mp hch with ⟨b, hb_flat, hch_pts⟩
    rcases List.mem_map.mp hch_pts with ⟨z, hz_pts, rfl⟩
    obtain ⟨U_u, hUu_sub, hbok⟩ := hok_all b hb_flat
    obtain ⟨-, hsub1, -, hres⟩ := hbok.hpts_mem z hz_pts
    have hsub_c' : Metric.closedBall z b.ρc ⊆ Metric.closedBall c' r_L' :=
      hsub1.trans (hbok.hU.trans (hUu_sub.trans
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)))))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ctx.hn
    have hρc_le : b.ρc ≤ r_L / 4 :=
      (by nlinarith [hbok.hρc_le_δg, hbok.hρc_pos] : b.ρc ≤ b.δg).trans hbok.hδg_le
    refine ⟨hc'_Icc (hsub_c' (Metric.mem_closedBall_self hbok.hρc_pos.le)), hbok.hρc_pos, hρc_le,
      mul_pos (div_pos (ctx.hf.pos hbok.hρc_pos) hS_pos) hw, ?_,
      hsub_c'.trans (hc'_sub.trans (Metric.closedBall_subset_closedBall (by linarith))),
      hres.trans (subset_iUnion₂_of_subset b.q hbok.hq_min Subset.rfl)⟩
    dsimp only [mkCh]
    rw [show ctx.f b.ρc / S_tot * w = (w / S_tot) * ctx.f b.ρc by ring]
    exact mul_le_mul_of_nonneg_right hratio_A (ctx.hf.pos hbok.hρc_pos).le
  · dsimp only [children, mkCh]; rw [List.map_flatMap, list_sum_flatMap_lf]
    have hcongr : (rounds.flatten.map fun b ↦
        ((b.points.map fun z ↦ (z, b.ρc, ctx.f b.ρc / S_tot * w)).map fun ch ↦ ch.2.2).sum) =
        rounds.flatten.map fun b ↦ ((b.points.length : ℝ) * ctx.f b.ρc) * (w / S_tot) :=
      List.map_congr_left fun b _ ↦ by
        have hm : ((b.points.map fun z ↦ (z, b.ρc, ctx.f b.ρc / S_tot * w)).map
            fun ch ↦ ch.2.2) = List.replicate b.points.length (ctx.f b.ρc / S_tot * w) :=
          List.ext_getElem (by simp) fun _ _ _ ↦ by simp
        rw [hm, List.sum_replicate, nsmul_eq_mul]; ring
    rw [hcongr, list_sum_map_mul_right_lf]; change S_tot * (w / S_tot) = w; field_simp [hS_pos.ne']
  · intro y ρ S hρ hρ_lt hS_sub hS_len hS_meet
    let p_meet : ((Fin n × Fin m → ℝ) × ℝ × ℝ) → Bool := fun ch ↦
      decide ((Metric.closedBall ch.1 ch.2.1 ∩ Metric.ball y ρ).Nonempty)
    let filt := children.filter p_meet
    have hS_filt : S.Sublist filt :=
      list_sublist_filter_lf hS_sub fun ch hch ↦ decide_eq_true (hS_meet ch hch)
    have hlen2 : 2 ≤ filt.length := hS_len.trans hS_filt.length_le
    have hpw3 : children.Pairwise (fun c₁ c₂ ↦
        Disjoint (Metric.closedBall c₁.1 (3 * c₁.2.1)) (Metric.closedBall c₂.1 (3 * c₂.2.1))) := by
      have hmap_eq : (children.map fun ch ↦ (ch.1, ch.2.1)) =
          rounds.flatten.flatMap fun b ↦ b.points.map fun z ↦ (z, b.ρc) := by
        simp [children, List.map_flatMap, List.map_map, Function.comp_def, mkCh]
      have hp := ctx.rounds_disj_three hrounds; rw [← hmap_eq, List.pairwise_map] at hp; exact hp
    have hrad_le_ρ : ∀ ch ∈ filt, ch.2.1 ≤ ρ := fun ch hch ↦ by
      by_contra hgt; push Not at hgt
      obtain ⟨v, hvB, hvV⟩ := of_decide_eq_true (List.mem_filter.mp hch).2
      have hV_sub : Metric.ball y ρ ⊆ Metric.closedBall ch.1 (3 * ch.2.1) := fun x hx ↦
        Metric.mem_closedBall.mpr <| by
          rw [Metric.mem_ball] at hx hvV; rw [Metric.mem_closedBall] at hvB
          linarith [dist_triangle x y ch.1, dist_triangle y v ch.1, dist_comm y v]
      have hpw_f := hpw3.filter p_meet
      change filt.Pairwise _ at hpw_f
      cases hf : filt with
      | nil => simp [hf] at hlen2
      | cons c₁ rest =>
        cases rest with
        | nil => simp [hf] at hlen2
        | cons c₂ _ =>
          rw [hf] at hpw_f hch
          have hpos_rad : ∀ c ∈ children, 0 < c.2.1 := fun c hc ↦ by
            rcases List.mem_flatMap.mp hc with ⟨b, hbf, hcp⟩
            rcases List.mem_map.mp hcp with ⟨_, -, rfl⟩
            obtain ⟨_, -, hbok⟩ := hok_all b hbf; exact hbok.hρc_pos
          rcases List.mem_cons.mp hch with rfl | hrest
          · have hc2_filt : c₂ ∈ filt := by
              rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            obtain ⟨x₂, hx₂B, hx₂V⟩ := of_decide_eq_true (List.mem_filter.mp hc2_filt).2
            have hr2 := hpos_rad c₂ (List.mem_of_mem_filter hc2_filt)
            exact Set.disjoint_left.mp ((List.pairwise_cons.mp hpw_f).1 c₂ (List.mem_cons_self ..))
              (hV_sub hx₂V) (Metric.closedBall_subset_closedBall (by linarith) hx₂B)
          · have hc1_filt : c₁ ∈ filt := by rw [hf]; exact List.mem_cons_self ..
            obtain ⟨x₁, hx₁B, hx₁V⟩ := of_decide_eq_true (List.mem_filter.mp hc1_filt).2
            have hr1 := hpos_rad c₁ (List.mem_of_mem_filter hc1_filt)
            exact Set.disjoint_left.mp ((List.pairwise_cons.mp hpw_f).1 ch hrest)
              (Metric.closedBall_subset_closedBall (by linarith) hx₁B) (hV_sub hx₁V)
    refine (list_sum_map_le_sublist_lf hS_filt fun ch hch ↦ by
      rcases List.mem_flatMap.mp (List.mem_of_mem_filter hch) with ⟨b, hbf, hcp⟩
      rcases List.mem_map.mp hcp with ⟨_, -, rfl⟩
      obtain ⟨_, -, hbok⟩ := hok_all b hbf
      exact (mul_pos (div_pos (ctx.hf.pos hbok.hρc_pos) hS_pos) hw).le).trans ?_
    let pts_hit (b : LinFormVitaliBall n m) :=
      b.points.filter fun z ↦ decide ((Metric.closedBall z b.ρc ∩ Metric.ball y ρ).Nonempty)
    let hit_b (b : LinFormVitaliBall n m) : Bool := !(pts_hit b).isEmpty
    let w_hit (b : LinFormVitaliBall n m) : ℝ := ((pts_hit b).length : ℝ) * ctx.f b.ρc
    let isBig (b : LinFormVitaliBall n m) : Bool := hit_b b && decide (ρ < b.δg)
    let isSmall (b : LinFormVitaliBall n m) : Bool := hit_b b && decide (b.δg ≤ ρ)
    have hhit_ρc : ∀ b ∈ rounds.flatten, hit_b b = true → b.ρc ≤ ρ := fun b hb hhit ↦ by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (pts_hit b)
        (by simpa [hit_b, List.isEmpty_iff] using hhit)
      exact hrad_le_ρ (mkCh b z) (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨z, List.mem_of_mem_filter hz, rfl⟩⟩,
          (List.mem_filter.mp hz).2⟩)
    have hfilt_eq : (filt.map fun ch ↦ ch.2.2).sum =
        (w / S_tot) * (rounds.flatten.map w_hit).sum := by
      dsimp only [filt, children, w_hit]
      rw [List.filter_flatMap, List.map_flatMap, list_sum_flatMap_lf]
      have h1 : (rounds.flatten.map fun b ↦
          (((b.points.map (mkCh b)).filter p_meet).map fun ch ↦ ch.2.2).sum) =
          rounds.flatten.map fun b ↦ ((w / S_tot) * (((pts_hit b).length : ℝ) * ctx.f b.ρc)) :=
        List.map_congr_left fun b _ ↦ by
          have hfm : (b.points.map (mkCh b)).filter p_meet = (pts_hit b).map (mkCh b) := by
            rw [List.filter_map]; rfl
          have hm : ((pts_hit b).map (mkCh b)).map (fun ch ↦ ch.2.2) =
              List.replicate (pts_hit b).length (ctx.f b.ρc / S_tot * w) :=
            List.ext_getElem (by simp) fun _ _ _ ↦ by simp [mkCh]
          rw [hfm, hm, List.sum_replicate, nsmul_eq_mul]; ring
      rw [h1, list_sum_map_mul_left_lf]
    have hbig_le : (rounds.flatten.map fun b ↦ if isBig b then w_hit b else 0).sum ≤
        (2 : ℝ) ^ (m * (n - 1)) * ctx.f ρ := by
      refine list_sum_ite_le_of_atMostOne rounds.flatten isBig w_hit
        (mul_nonneg (by positivity) (ctx.hf.pos hρ).le) (fun b hb hbig ↦ ?_)
        fun k₁ k₂ hk₁ hk₂ hb₁ hb₂ ↦ ?_
      · obtain ⟨_, -, hbok⟩ := hok_all b hb
        have hρc_le : b.ρc ≤ ρ := hhit_ρc b hb ((Bool.and_eq_true _ _).mp hbig).1
        have hcard := hbok.hpts_meet y ρ (pts_hit b) hρc_le List.filter_sublist
          fun z hz ↦ of_decide_eq_true (List.mem_filter.mp hz).2
        have hg_mono := ctx.hg.monotoneOn (mem_Ioi.mpr hbok.hρc_pos) (mem_Ioi.mpr hρ) hρc_le
        have hp : b.ρc ^ (m * (n - 1)) ≠ 0 := (pow_pos hbok.hρc_pos _).ne'
        calc ((pts_hit b).length : ℝ) * ctx.f b.ρc
            ≤ (2 * ρ / b.ρc) ^ (m * (n - 1)) * (b.ρc ^ (m * (n - 1)) * ctx.g b.ρc) := by
              rw [← hbok.hfg_eq]
              exact mul_le_mul_of_nonneg_right hcard (ctx.hf.pos hbok.hρc_pos).le
          _ = (2 : ℝ) ^ (m * (n - 1)) * (ρ ^ (m * (n - 1)) * ctx.g b.ρc) := by
              rw [div_pow, mul_pow]; field_simp [hp]
          _ ≤ (2 : ℝ) ^ (m * (n - 1)) * (ρ ^ (m * (n - 1)) * ctx.g ρ) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hg_mono (pow_pos hρ _).le) (by positivity)
          _ = (2 : ℝ) ^ (m * (n - 1)) * ctx.f ρ := by rw [← ctx.f_eq_pow_mul_g hρ]
      · have hh₁ := (Bool.and_eq_true _ _).mp hb₁
        have hh₂ := (Bool.and_eq_true _ _).mp hb₂
        obtain ⟨z₁, hz₁⟩ := List.exists_mem_of_ne_nil (pts_hit (rounds.flatten[k₁]'hk₁))
          (by simpa [hit_b, List.isEmpty_iff] using hh₁.1)
        obtain ⟨z₂, hz₂⟩ := List.exists_mem_of_ne_nil (pts_hit (rounds.flatten[k₂]'hk₂))
          (by simpa [hit_b, List.isEmpty_iff] using hh₂.1)
        exact ctx.rounds_big_uniq hrounds hk₁ hk₂
          ⟨z₁, List.mem_of_mem_filter hz₁, of_decide_eq_true (List.mem_filter.mp hz₁).2⟩
          ⟨z₂, List.mem_of_mem_filter hz₂, of_decide_eq_true (List.mem_filter.mp hz₂).2⟩
          (hhit_ρc _ (List.getElem_mem hk₁) hh₁.1) (hhit_ρc _ (List.getElem_mem hk₂) hh₂.1)
          (of_decide_eq_true hh₁.2) (of_decide_eq_true hh₂.2)
    have hsmall_le : (rounds.flatten.map fun b ↦ if isSmall b then w_hit b else 0).sum ≤
        (2 * (8 : ℝ) ^ (n * m) / ctx.cR) * ctx.f ρ := by
      have hub_all : (rounds.flatten.map fun b ↦ if isSmall b then w_hit b else 0).sum ≤
          (T : ℝ) * ((2 : ℝ) ^ (n * m) * ρ ^ (n * m)) := by
        simpa only [hlen] using rounds_sum_le_lf rounds _ _ fun u hu ↦
          ctx.rounds_small_round hρ pts_hit (fun _ _ ↦ List.filter_sublist)
            (fun _ _ _ hz ↦ of_decide_eq_true (List.mem_filter.mp hz).2)
            (hrounds u hu).1 (hrounds u hu).2.1 fun b hb ⟨z, hz, hne_z⟩ ↦ hhit_ρc b
              (List.mem_flatten.mpr ⟨rounds[u]'hu, List.getElem_mem hu, hb⟩) (by
                simp only [hit_b, Bool.not_eq_true', List.isEmpty_eq_false_iff]
                exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hz, decide_eq_true hne_z⟩))
      have hanti_step : (ctx.f r_L / r_L ^ (n * m)) * ρ ^ (n * m) ≤ ctx.f ρ := by
        have h := ctx.hanti (mem_Ioi.mpr hρ) (mem_Ioi.mpr hr_L) hρ_lt.le
        simp only [Real.rpow_natCast] at h
        simpa [div_mul_cancel₀ _ (pow_pos hρ _).ne'] using
          mul_le_mul_of_nonneg_right h (pow_pos hρ (n * m)).le
      refine hub_all.trans ?_
      calc (T : ℝ) * ((2 : ℝ) ^ (n * m) * ρ ^ (n * m))
          ≤ (2 * X_ratio) * ((2 : ℝ) ^ (n * m) * ρ ^ (n * m)) :=
            mul_le_mul_of_nonneg_right hT_ub (by positivity)
        _ = (2 * (8 : ℝ) ^ (n * m) / ctx.cR) * ((ctx.f r_L / r_L ^ (n * m)) * ρ ^ (n * m)) := by
            dsimp only [X_ratio]
            rw [show (8 : ℝ) ^ (n * m) = (4 : ℝ) ^ (n * m) * (2 : ℝ) ^ (n * m) by
              rw [← mul_pow]; norm_num]; ring
        _ ≤ (2 * (8 : ℝ) ^ (n * m) / ctx.cR) * ctx.f ρ :=
            mul_le_mul_of_nonneg_left hanti_step (div_nonneg (by positivity) hc_pos.le)
    have hsp_sum : (rounds.flatten.map w_hit).sum =
        (rounds.flatten.map fun b ↦ if isBig b then w_hit b else 0).sum +
        (rounds.flatten.map fun b ↦ if isSmall b then w_hit b else 0).sum := by
      have hw_sp : ∀ b ∈ rounds.flatten,
          w_hit b = (if isBig b then w_hit b else 0) + (if isSmall b then w_hit b else 0) :=
          fun b _ ↦ by
        by_cases hh : hit_b b = true
        · by_cases hlt : ρ < b.δg
          · simp [isBig, isSmall, hh, hlt, not_le.mpr hlt]
          · simp [isBig, isSmall, hh, hlt, not_lt.mp hlt]
        · have hemp : pts_hit b = [] := by
            simpa [hit_b, List.isEmpty_iff] using Bool.eq_false_iff.mpr hh
          simp [isBig, isSmall, hh, w_hit, hemp]
      rw [List.map_congr_left hw_sp, list_sum_map_add_lf]
    have htot_le : (rounds.flatten.map w_hit).sum ≤ ctx.cBall * ctx.f ρ := by
      rw [hsp_sum, ctx.cBall_def]; linarith
    rw [hfilt_eq]
    calc (w / S_tot) * (rounds.flatten.map w_hit).sum
        ≤ (w / S_tot) * (ctx.cBall * ctx.f ρ) :=
          mul_le_mul_of_nonneg_left htot_le (div_pos hw hS_pos).le
      _ ≤ A * (ctx.cBall * ctx.f ρ) :=
          mul_le_mul_of_nonneg_right hratio_A
            (mul_pos (zero_lt_one.trans_le ctx.one_le_cBall) (ctx.hf.pos hρ)).le
      _ = A * ctx.cBall * ctx.f ρ := by ring

/-- **Allen--Beresnevich Mass Transference Principle for Systems of Linear Forms (divergent-ratio
regime)**: if $f$ and $g(r) = r^{-m(n-1)} f(r)$ are dimension functions with $r \mapsto f(r)/r^{nm}$
antitone and diverging to $+\infty$ as $r \to 0^+$, and the transformed linear-form $\limsup$ set on
$[0, 1]^{nm}$ has full Lebesgue measure $1$, then the original linear-form $\limsup$ set has
infinite $\mathcal{H}^f$-measure. -/
theorem gaugeHausdorffMeasure_linFormLimsupSet_eq_top_of_tendsto_div_atTop {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hg : IsDimensionFunction (fun r : ℝ ↦ r ^ (-((m * (n - 1) : ℕ) : ℝ)) * f r))
    (hanti : AntitoneOn (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0))
    (hdiv : Filter.Tendsto (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (𝓝[>] 0) Filter.atTop)
    (c : ℕ → Fin m → UnitAddCircle) {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hfull : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q)
      (if r q = 0 then 0 else
        (q : ℝ) * ((min (r q) (1 / 2) / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) *
          f (min (r q) (1 / 2) / q)) ^ ((1 : ℝ) / m))) = 1) :
    gaugeHausdorffMeasure f
      (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r q)) = ⊤ := by
  classical
  let g : ℝ → ℝ := fun t ↦ t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t
  let c_hat : ℕ → Fin m → ℝ := fun q j ↦ Classical.choose (exists_real_abs_le_half_coe_eq (c q j))
  have hc_hat : ∀ q j, (c_hat q j : UnitAddCircle) = c q j := fun q j ↦
    (Classical.choose_spec (exists_real_abs_le_half_coe_eq (c q j))).2
  let ctx : LinFormDivCtx n m :=
    { hn, hm, f, g, hf, hg, hg_eq := fun _ _ ↦ rfl, hanti, hdiv, c, r, hr,
      cHat := c_hat, hc_hat, hfull }
  have hf_doub := ctx.isDoublingDimensionFunction_f
  obtain ⟨Cf, hCf, r_f, hr_f, hf_scale⟩ := hf_doub.scale_le (k := 4) (by norm_num)
  obtain ⟨ρmax, hρmax, hbranch⟩ := ctx.exists_ballBranching
  let K : Set (Fin n × Fin m → ℝ) := Set.Icc 0 1
  have hK_comp : IsCompact K := isCompact_Icc
  let W := linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r q)
  have hW_meas : MeasurableSet W :=
    measurableSet_linFormLimsupSet fun _ ↦ Metric.isOpen_ball.measurableSet
  have hge_all : ∀ M : ℝ, 0 < M → ENNReal.ofReal M ≤ gaugeHausdorffMeasure f W := by
    intro M hM
    let K_target : ℝ := 2 * M * ctx.cBall * Cf * (8 : ℝ) ^ (n * m)
    obtain ⟨δ_d, hδ_d, hdiv_big⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hdiv.eventually (Filter.eventually_ge_atTop K_target)))
    let ρ : ℝ := min (1 / 8) (min ρmax (min r_f (δ_d / 2)))
    have hρ_pos : 0 < ρ :=
      lt_min (by norm_num) (lt_min hρmax (lt_min hr_f (half_pos hδ_d)))
    have hρ_18 : ρ ≤ 1 / 8 := min_le_left _ _
    have hρ_max : ρ ≤ ρmax := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_rf : ρ ≤ r_f := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_δ : ρ ≤ δ_d / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrat_big : K_target ≤ f ρ / ρ ^ (n * m) := by
      rw [← Real.rpow_natCast ρ (n * m)]
      exact hdiv_big (by rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]; linarith)
        (mem_Ioi.mpr hρ_pos)
    let Kg : ℕ := Nat.floor (1 / (4 * ρ))
    have hKg_lb : 1 / (8 * ρ) ≤ (Kg : ℝ) := by
      have hlt : 1 / (4 * ρ) - 1 < (Kg : ℝ) :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      have h1 : 1 ≤ 1 / (8 * ρ) := (one_le_div (by positivity)).mpr (by linarith)
      linarith [show (1 / (4 * ρ) : ℝ) = 2 * (1 / (8 * ρ)) by ring]
    let center (a : Fin n × Fin m → Fin Kg) : Fin n × Fin m → ℝ :=
      fun idx ↦ (4 * (a idx : ℝ) + 2) * ρ
    have hball_Icc : ∀ a, Metric.closedBall (center a) ρ ⊆ K := fun a x hx ↦ by
      have hxi := (dist_pi_le_iff hρ_pos.le).mp (Metric.mem_closedBall.mp hx)
      have hKg_ub : (Kg : ℝ) * (4 * ρ) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
          (div_mul_cancel₀ 1 (by positivity))
      refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;> simp only [Pi.zero_apply, Pi.one_apply]
      · have hd := (abs_le.mp (by simpa [Real.dist_eq] using hxi idx)).1
        have ha0 : (0 : ℝ) ≤ a idx := Nat.cast_nonneg _
        dsimp only [center] at hd; nlinarith
      · have hd := (abs_le.mp (by simpa [Real.dist_eq] using hxi idx)).2
        have ha1 : ((a idx : ℕ) + 1 : ℝ) ≤ Kg := by exact_mod_cast (a idx).isLt
        dsimp only [center] at hd; nlinarith
    have hdisj_grid :
        (((Finset.univ : Finset (Fin n × Fin m → Fin Kg)) : Set _)).PairwiseDisjoint
          (fun a ↦ Metric.closedBall (center a) ρ ∩ K ∩ W) := fun a₁ _ a₂ _ hne ↦ by
      obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hne
      refine Set.disjoint_left.mpr fun x ⟨⟨hx₁, _⟩, _⟩ ⟨⟨hx₂, _⟩, _⟩ ↦ ?_
      have h1 := abs_le.mp (by simpa [Real.dist_eq] using
        (dist_pi_le_iff hρ_pos.le).mp (Metric.mem_closedBall.mp hx₁) idx)
      have h2 := abs_le.mp (by simpa [Real.dist_eq] using
        (dist_pi_le_iff hρ_pos.le).mp (Metric.mem_closedBall.mp hx₂) idx)
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hidx (Fin.ext h)) with hlt | hgt
      · have : ((a₁ idx : ℕ) + 1 : ℝ) ≤ a₂ idx := by exact_mod_cast hlt
        dsimp only [center] at h1 h2; nlinarith
      · have : ((a₂ idx : ℕ) + 1 : ℝ) ≤ a₁ idx := by exact_mod_cast hgt
        dsimp only [center] at h1 h2; nlinarith
    have hpiece : ∀ a : Fin n × Fin m → Fin Kg,
        ENNReal.ofReal (f ρ / (ctx.cBall * Cf)) ≤
          gaugeHausdorffMeasure f (Metric.closedBall (center a) ρ ∩ K ∩ W) := fun a ↦
      le_gaugeHausdorffMeasure_of_weightedBallBranching hf_doub hCf hf_scale
        (hball_Icc a (Metric.mem_closedBall_self hρ_pos.le)) hρ_pos hρ_rf ctx.one_le_cBall
        (hK_comp.inter_right Metric.isClosed_closedBall)
        fun c_L r_L w Q_min hc_L hr_L hr_le hw hw_le ↦
          hbranch c_L r_L w Q_min hc_L hr_L (hr_le.trans hρ_max) hw
            (inv_pos.mpr (hf.pos hρ_pos)) hw_le
    have hM_le : M ≤ (Kg : ℝ) ^ (n * m) * (f ρ / (ctx.cBall * Cf)) := by
      have hCb_pos : 0 < ctx.cBall := zero_lt_one.trans_le ctx.one_le_cBall
      have hC_pos : 0 < ctx.cBall * Cf := mul_pos hCb_pos hCf
      have h8 : (8 : ℝ) ^ (n * m) ≠ 0 := by positivity
      have hρp : ρ ^ (n * m) ≠ 0 := (pow_pos hρ_pos _).ne'
      calc M ≤ (1 / ((8 : ℝ) ^ (n * m) * ctx.cBall * Cf)) * K_target := by
            dsimp only [K_target]
            rw [show (1 / ((8 : ℝ) ^ (n * m) * ctx.cBall * Cf)) *
              (2 * M * ctx.cBall * Cf * (8 : ℝ) ^ (n * m)) = 2 * M by
              field_simp [h8, hCb_pos.ne', hCf.ne']]; linarith
        _ ≤ (1 / ((8 : ℝ) ^ (n * m) * ctx.cBall * Cf)) * (f ρ / ρ ^ (n * m)) := by gcongr
        _ = (1 / (8 * ρ)) ^ (n * m) * (f ρ / (ctx.cBall * Cf)) := by
            rw [div_pow, mul_pow, one_pow]; field_simp [h8, hρp, hCb_pos.ne', hCf.ne']
        _ ≤ (Kg : ℝ) ^ (n * m) * (f ρ / (ctx.cBall * Cf)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKg_lb _)
              (div_pos (hf.pos hρ_pos) hC_pos).le
    have hcard_grid : ((Finset.univ : Finset (Fin n × Fin m → Fin Kg)).card : ℝ) =
        (Kg : ℝ) ^ (n * m) := by simp [Finset.card_univ, Fintype.card_prod, Nat.cast_pow]
    calc ENNReal.ofReal M
        ≤ ENNReal.ofReal (((Finset.univ : Finset (Fin n × Fin m → Fin Kg)).card : ℝ) *
            (f ρ / (ctx.cBall * Cf))) := ENNReal.ofReal_le_ofReal (hcard_grid ▸ hM_le)
      _ = ∑ _a : Fin n × Fin m → Fin Kg, ENNReal.ofReal (f ρ / (ctx.cBall * Cf)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ a : Fin n × Fin m → Fin Kg,
            gaugeHausdorffMeasure f (Metric.closedBall (center a) ρ ∩ K ∩ W) :=
          Finset.sum_le_sum fun a _ ↦ hpiece a
      _ = gaugeHausdorffMeasure f (⋃ a ∈ (Finset.univ : Finset (Fin n × Fin m → Fin Kg)),
            Metric.closedBall (center a) ρ ∩ K ∩ W) :=
          (measure_biUnion_finset hdisj_grid fun _ _ ↦
            (measurableSet_closedBall.inter hK_comp.isClosed.measurableSet).inter hW_meas).symm
      _ ≤ gaugeHausdorffMeasure f W := measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)
  by_contra hne
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne).mp
    (hge_all ((gaugeHausdorffMeasure f W).toReal + 1) (by positivity))
  linarith [ENNReal.toReal_nonneg (a := gaugeHausdorffMeasure f W)]

/-- Full-measure corollary of `gaugeHausdorffMeasure_linFormLimsupSet_eq_top_of_tendsto_div_atTop`
equating $\mathcal{H}^f(W)$ with $\mathcal{H}^f([0, 1]^{nm}) = \infty$. -/
theorem gaugeHausdorffMeasure_linFormLimsupSet_eq_of_tendsto_div_atTop {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hg : IsDimensionFunction (fun r : ℝ ↦ r ^ (-((m * (n - 1) : ℕ) : ℝ)) * f r))
    (hanti : AntitoneOn (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0))
    (hdiv : Filter.Tendsto (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (𝓝[>] 0) Filter.atTop)
    (c : ℕ → Fin m → UnitAddCircle) {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hfull : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q)
      (if r q = 0 then 0 else
        (q : ℝ) * ((min (r q) (1 / 2) / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) *
          f (min (r q) (1 / 2) / q)) ^ ((1 : ℝ) / m))) = 1) :
    gaugeHausdorffMeasure f
        (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r q)) =
      gaugeHausdorffMeasure f (Set.Icc (0 : Fin n × Fin m → ℝ) 1) := by
  have htop := gaugeHausdorffMeasure_linFormLimsupSet_eq_top_of_tendsto_div_atTop
    hn hm hf hg hanti hdiv c hr hfull
  exact le_antisymm (measure_mono (linFormLimsupSet_subset_Icc n m _)) (htop ▸ le_top)

end DivergentRatioMTP

/-! ### Monotonic-Ratio Unified Allen--Beresnevich Transference -/

section MonotoneRatioUnified

/-- Lebesgue measure restricted to `[0, 1]^{nm}` is locally doubling on `[0, 1]^{nm}`. -/
theorem isLocallyDoublingOn_volume_pi_Icc {n m : ℕ} :
    IsLocallyDoublingOn
      ((volume : Measure (Fin n × Fin m → ℝ)).restrict (Set.Icc 0 1)) (Set.Icc 0 1) := by
  refine ⟨(8 : ℝ) ^ (n * m), by positivity, fun x hx ↦ ⟨1, zero_lt_one, fun r hr hle ↦ ?_⟩⟩
  let μ := (volume : Measure (Fin n × Fin m → ℝ)).restrict (Set.Icc 0 1)
  have hup : μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal ((4 * r) ^ (n * m)) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact (measure_mono inter_subset_left).trans_eq
      (by rw [volume_pi_ball_nm' x (by positivity), show 2 * (2 * r) = 4 * r by ring])
  obtain ⟨c', hc'_Icc, hc'_sub⟩ := exists_shifted_ball_subset_Icc hx hr hle
  have hlow : ENNReal.ofReal ((r / 2) ^ (n * m)) ≤ μ (Metric.ball x r) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    have hsub : Metric.closedBall c' (r / 4) ⊆ Metric.ball x r ∩ Set.Icc 0 1 := fun y hy ↦
      ⟨Metric.closedBall_subset_ball (by linarith) (hc'_sub hy), hc'_Icc hy⟩
    exact (by rw [volume_pi_closedBall_nm' c' (by positivity), show 2 * (r / 4) = r / 2 by ring] :
      ENNReal.ofReal ((r / 2) ^ (n * m)) = volume (Metric.closedBall c' (r / 4))).trans_le
        (measure_mono hsub)
  calc μ (Metric.ball x (2 * r))
      ≤ ENNReal.ofReal ((4 * r) ^ (n * m)) := hup
    _ = ENNReal.ofReal ((8 : ℝ) ^ (n * m)) * ENNReal.ofReal ((r / 2) ^ (n * m)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]; congr 1; ring
    _ ≤ ENNReal.ofReal ((8 : ℝ) ^ (n * m)) * μ (Metric.ball x r) := by gcongr

/-- **Lebesgue scaling invariance for linear-form $\limsup$ sets**: if $0 < \kappa \le 1$ and
$\kappa \min(r_1(Q), 1/2) \le r_2(Q)$ for all sufficiently large $Q$, then full Lebesgue measure of
the $r_1$-torus-ball $\limsup$ set implies full Lebesgue measure of the $r_2$-torus-ball $\limsup$
set on $[0, 1]^{nm}$. -/
theorem volume_linFormLimsupSet_eq_one_of_le_mul {n m : ℕ} (hn : 1 ≤ n)
    (c : ℕ → Fin m → UnitAddCircle) {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ q : ℕ, 0 ≤ r₁ q)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1) {Q₀ : ℕ}
    (hle : ∀ Q : ℕ, Q₀ ≤ Q → κ * min (r₁ Q) (1 / 2) ≤ r₂ Q)
    (hfull : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r₁ q)) = 1) :
    volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r₂ q)) = 1 := by
  classical
  let K : Set (Fin n × Fin m → ℝ) := Set.Icc 0 1
  let μ : Measure (Fin n × Fin m → ℝ) := volume.restrict K
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, K, volume_Icc_zero_one]⟩
  have hKc : μ Kᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  let W₁ := linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r₁ q)
  have hnull₁ : volume (K \ W₁) = 0 := by
    have hmeas₁ := measurableSet_linFormLimsupSet (n := n)
      fun q ↦ (Metric.isOpen_ball : IsOpen (Metric.ball (c q) (r₁ q))).measurableSet
    rw [measure_sdiff (linFormLimsupSet_subset_Icc n m _) hmeas₁.nullMeasurableSet
      (by rw [hfull]; exact ENNReal.one_ne_top), volume_Icc_zero_one, hfull, tsub_self]
  let c_hat : ℕ → Fin m → ℝ := fun q j ↦ Classical.choose (exists_real_abs_le_half_coe_eq (c q j))
  have hc_hat : ∀ q j, (c_hat q j : UnitAddCircle) = c q j := fun q j ↦
    (Classical.choose_spec (exists_real_abs_le_half_coe_eq (c q j))).2
  let δ₁ (Q : ℕ) : ℝ := min (r₁ Q) (1 / 2) / Q
  let E_tail (Q_min : ℕ) : Set (Fin n × Fin m → ℝ) :=
    ⋃ (q : Fin n → ℤ) (_ : max 1 Q_min ≤ linFormSupNorm q),
      linFormResonantSet n m q (Metric.ball (c (linFormSupNorm q)) (r₂ (linFormSupNorm q)))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let c_dens : ℝ := (1 / 2 : ℝ) * (κ / (320 * (n : ℝ))) ^ (n * m)
  have htail_one : ∀ Q_min : ℕ, μ (E_tail Q_min) = 1 := fun Q_min ↦ by
    have hE_meas : MeasurableSet (E_tail Q_min) :=
      MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦
        measurableSet_linFormResonantSet q Metric.isOpen_ball.measurableSet
    refine measure_eq_one_of_forall_pos_density_of_measurableSet (μ := μ) hKc
      isLocallyDoublingOn_volume_pi_Icc hE_meas (c := c_dens) (by positivity) fun x₀ hx₀ ↦
      ⟨1, zero_lt_one, fun ρ hρ hρ_le ↦ ?_⟩
    obtain ⟨c', hc'_Icc, hc'_sub⟩ := exists_shifted_ball_subset_Icc hx₀ hρ hρ_le
    let U := Metric.ball c' (ρ / 8)
    have hU_sub_ball : U ⊆ Metric.ball x₀ ρ := fun y hy ↦
      Metric.closedBall_subset_ball (by linarith)
        (hc'_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy)))
    have hU_Icc : U ⊆ K := fun y hy ↦
      hc'_Icc (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy))
    let Q_cut : ℕ := max (max 1 Q_min) Q₀
    let I : Set (LinFormVitaliIdx n m) := {idx |
      Q_cut ≤ linFormSupNorm idx.1 ∧ 0 < r₁ (linFormSupNorm idx.1) ∧
      (∀ j, linFormMul idx.1 idx.2.2 j = c_hat (linFormSupNorm idx.1) j + idx.2.1 j) ∧
      Metric.closedBall idx.2.2 (4 * δ₁ (linFormSupNorm idx.1)) ⊆ U}
    have hδ₁_pos : ∀ idx ∈ I, 0 < δ₁ (linFormSupNorm idx.1) := fun idx hidx ↦ by
      have hQp : (0 : ℝ) < linFormSupNorm idx.1 := by
        exact_mod_cast (le_max_left 1 Q_min).trans ((le_max_left _ Q₀).trans hidx.1)
      have := hidx.2.1; dsimp only [δ₁]; positivity
    obtain ⟨J, hJI, hJ_disj, hJ_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        I (fun idx ↦ idx.2.2) (fun idx ↦ 4 * δ₁ (linFormSupNorm idx.1)) 2 (fun idx hidx ↦ by
          have hQp : (1 : ℝ) ≤ linFormSupNorm idx.1 := by
            exact_mod_cast (le_max_left 1 Q_min).trans ((le_max_left _ Q₀).trans hidx.1)
          have hr1p := hidx.2.1
          have hle1 : δ₁ (linFormSupNorm idx.1) ≤ 1 / 2 :=
            (div_le_self (by positivity) hQp).trans (min_le_right _ _)
          linarith) 5 (by norm_num)
    have hcov_UW : U ∩ W₁ ⊆ ⋃ idx ∈ J, Metric.closedBall idx.2.2 (20 * δ₁ (linFormSupNorm idx.1)) :=
        fun x ⟨hxU, hxW⟩ ↦ by
      obtain ⟨ε_x, hε_x, hx_ball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hxU
      let Q_x : ℕ := Nat.ceil (5 / ε_x) + 1
      rcases mem_iUnion₂.mp (mem_iInter.mp hxW (max Q_cut Q_x)) with ⟨q, hq_ge, hxq_res⟩
      let Q := linFormSupNorm q
      have hq_cut : Q_cut ≤ Q := (le_max_left Q_cut Q_x).trans ((le_max_right 1 _).trans hq_ge)
      have hq_x : Q_x ≤ Q := (le_max_right Q_cut Q_x).trans ((le_max_right 1 _).trans hq_ge)
      have hQ : 1 ≤ Q := (le_max_left 1 Q_min).trans ((le_max_left _ Q₀).trans hq_cut)
      have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
      have hr_pos : 0 < r₁ Q := (hr₁ Q).eq_or_lt.resolve_left fun h0 ↦ by
        have hball := (mem_linFormResonantSet_iff.mp hxq_res).2; simp [Q, ← h0] at hball
      have h_p : ∀ j : Fin m, ∃ p_j : ℤ,
          |linFormMul q x j - (c_hat Q j + p_j)| ≤ min (r₁ Q) (1 / 2) := fun j ↦ by
        have h1 := (dist_pi_lt_iff hr_pos).mp
          (Metric.mem_ball.mp (mem_linFormResonantSet_iff.mp hxq_res).2) j
        rw [linFormTorusProj_apply, ← hc_hat Q j, dist_eq_norm, ← AddCircle.coe_sub,
          UnitAddCircle.norm_eq] at h1
        refine ⟨round (linFormMul q x j - c_hat Q j), ?_⟩
        rw [show linFormMul q x j - (c_hat Q j + (round (linFormMul q x j - c_hat Q j) : ℝ)) =
          (linFormMul q x j - c_hat Q j) - round (linFormMul q x j - c_hat Q j) by ring]
        exact le_min h1.le (abs_sub_round _)
      let p : Fin m → ℤ := fun j ↦ Classical.choose (h_p j)
      obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm hn q
      let w := linFormPlaneLift q i₀ (c_hat Q) p x
      have hqne : q i₀ ≠ 0 := by intro h0; rw [h0, Int.natAbs_zero] at hi₀; omega
      have hdw : dist x w ≤ δ₁ Q := by
        have hqi₀ : |(q i₀ : ℝ)| = Q := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, hi₀]; norm_cast
        have hqR : (q i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hqne
        rw [dist_pi_le_iff (by dsimp only [δ₁]; positivity)]; rintro ⟨i, j⟩
        by_cases hi : i = i₀
        · subst hi; rw [Real.dist_eq]; dsimp only [w]; rw [linFormPlaneLift_apply_of_eq]
          have hnum : x (i, j) - (c_hat Q j + (p j : ℝ) -
              ∑ i' ∈ Finset.univ.erase i, (q i' : ℝ) * x (i', j)) / (q i : ℝ) =
              (linFormMul q x j - (c_hat Q j + p j)) / (q i : ℝ) := by
            rw [linFormMul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            field_simp [hqR]; ring
          rw [hnum, abs_div, hqi₀]
          exact div_le_div_of_nonneg_right (Classical.choose_spec (h_p j)) hQpos.le
        · rw [Real.dist_eq]; dsimp only [w]
          rw [linFormPlaneLift_apply_of_ne _ _ _ _ _ hi, sub_self, abs_zero]
          dsimp only [δ₁]; positivity
      have hδ₁_le : δ₁ Q < ε_x / 5 := by
        have h1 : δ₁ Q ≤ 1 / (Q : ℝ) :=
          div_le_div_of_nonneg_right ((min_le_right _ _).trans (by norm_num)) hQpos.le
        have h2 : 5 / ε_x < (Q : ℝ) :=
          (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (5 / ε_x) < Q))
        exact h1.trans_lt ((div_lt_iff₀ hQpos).mpr
          (by nlinarith [(div_lt_iff₀ hε_x).mp h2]))
      have hwU : Metric.closedBall w (4 * δ₁ Q) ⊆ U := fun y hy ↦ hx_ball <| by
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy
        linarith [dist_triangle y w x, dist_comm w x]
      have hwI : (q, p, w) ∈ I :=
        ⟨hq_cut, hr_pos, fun j ↦ linFormMul_linFormPlaneLift hqne (c_hat Q) p x j, hwU⟩
      obtain ⟨idx', hidx'J, hsub⟩ := hJ_cov (q, p, w) hwI
      have hδ_pos := hδ₁_pos (q, p, w) hwI
      dsimp only at hsub hδ_pos ⊢
      refine mem_iUnion₂.mpr ⟨idx', hidx'J, Metric.mem_closedBall.mpr ?_⟩
      exact (Metric.mem_closedBall.mp (hsub (Metric.mem_closedBall.mpr (by linarith)))).trans_eq
        (by ring)
    have hJ_count : J.Countable :=
      Set.PairwiseDisjoint.countable_of_isOpen (ι := LinFormVitaliIdx n m)
        (fun _ ha _ hb hab ↦
          (hJ_disj ha hb hab).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
        (fun idx _ ↦ (Metric.isOpen_ball : IsOpen
          (Metric.ball idx.2.2 (4 * δ₁ (linFormSupNorm idx.1)))))
        fun idx hidx ↦
          ⟨idx.2.2, Metric.mem_ball_self (mul_pos (by norm_num) (hδ₁_pos idx (hJI hidx)))⟩
    have hUW_vol : volume (U ∩ W₁) = ENNReal.ofReal ((ρ / 4) ^ (n * m)) := by
      have hsub_u : U ⊆ (U ∩ W₁) ∪ (K \ W₁) := fun x hx ↦ by
        by_cases h : x ∈ W₁; · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hU_Icc hx, h⟩
      have heq : volume (U ∩ W₁) = volume U := le_antisymm (measure_mono inter_subset_left)
        ((measure_mono hsub_u).trans ((measure_union_le _ _).trans_eq (by rw [hnull₁, add_zero])))
      rw [heq, volume_pi_ball_nm' c' (by positivity), show 2 * (ρ / 8) = ρ / 4 by ring]
    have hlt_tsum : ENNReal.ofReal ((1 / 2 : ℝ) * (ρ / 4) ^ (n * m)) <
        ∑' idx : J, ENNReal.ofReal ((40 * δ₁ (linFormSupNorm idx.1.1)) ^ (n * m)) := by
      have hC : Countable J := hJ_count.to_subtype
      have hlt1 : ENNReal.ofReal ((1 / 2 : ℝ) * (ρ / 4) ^ (n * m)) <
          ENNReal.ofReal ((ρ / 4) ^ (n * m)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by linarith [show (0 : ℝ) < (ρ / 4) ^ (n * m) by positivity])
      refine hlt1.trans_le ((hUW_vol.symm.le).trans ((measure_mono hcov_UW).trans ?_))
      rw [Set.biUnion_eq_iUnion]
      refine (measure_iUnion_le _).trans_eq (tsum_congr fun idx ↦ ?_)
      have hp : 0 ≤ 20 * δ₁ (linFormSupNorm idx.1.1) := by
        linarith [hδ₁_pos idx.1 (hJI idx.2)]
      rw [volume_pi_closedBall_nm' _ hp,
        show 2 * (20 * δ₁ (linFormSupNorm idx.1.1)) = 40 * δ₁ (linFormSupNorm idx.1.1) by ring]
    rw [tsum_eq_iSup_sum] at hlt_tsum; obtain ⟨G, hG_gt⟩ := lt_iSup_iff.mp hlt_tsum
    let rad_sub (idx : LinFormVitaliIdx n m) : ℝ :=
      κ / (2 * n) * δ₁ (linFormSupNorm idx.1)
    have hsub_le_4 : ∀ idx : J, rad_sub idx.1 ≤ 4 * δ₁ (linFormSupNorm idx.1.1) := fun idx ↦ by
      have hp := hδ₁_pos idx.1 (hJI idx.2)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hκ_div : κ / (2 * (n : ℝ)) ≤ 4 :=
        (div_le_one_of_le₀ (by linarith) (by positivity)).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right hκ_div hp.le
    have hdisj_sub : (G : Set J).PairwiseDisjoint
        (fun idx ↦ Metric.closedBall idx.1.2.2 (rad_sub idx.1)) := fun a _ b _ hab ↦
      (hJ_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)).mono
        (Metric.closedBall_subset_closedBall (hsub_le_4 a))
        (Metric.closedBall_subset_closedBall (hsub_le_4 b))
    have hsub_in : ∀ idx ∈ G,
        Metric.closedBall idx.1.2.2 (rad_sub idx.1) ⊆
          (E_tail Q_min ∩ Metric.ball x₀ ρ) ∩ K := fun idx _ ↦ by
      have hI := hJI idx.2
      have hsub_U : Metric.closedBall idx.1.2.2 (rad_sub idx.1) ⊆ U :=
        (Metric.closedBall_subset_closedBall (hsub_le_4 idx)).trans hI.2.2.2
      let Q := linFormSupNorm idx.1.1
      have hQ_min : max 1 Q_min ≤ Q := (le_max_left _ Q₀).trans hI.1
      have hQ₀ : Q₀ ≤ Q := (le_max_right _ Q₀).trans hI.1
      have hQ1 : 1 ≤ Q := (le_max_left 1 Q_min).trans hQ_min
      have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
      have hr2_ge : κ * min (r₁ Q) (1 / 2) ≤ r₂ Q := hle Q hQ₀
      have hr1_pos : 0 < min (r₁ Q) (1 / 2) := lt_min hI.2.1 (by norm_num)
      have hr2_pos : 0 < r₂ Q := (mul_pos hκ_pos hr1_pos).trans_le hr2_ge
      have hbd : (n : ℝ) * Q * rad_sub idx.1 < r₂ Q := by
        have hQne : (Q : ℝ) ≠ 0 := hQpos.ne'
        have heq : (n : ℝ) * Q * rad_sub idx.1 = (κ / 2) * min (r₁ Q) (1 / 2) := by
          change (n : ℝ) * Q * (κ / (2 * n) * (min (r₁ Q) (1 / 2) / Q)) =
            (κ / 2) * min (r₁ Q) (1 / 2)
          field_simp [hn_pos.ne', hQne]
        rw [heq]; linarith [mul_pos hκ_pos hr1_pos]
      have hres := closedBall_subset_linFormResonantSet_ball hQ1 rfl (hc_hat Q) hI.2.2.1
        (by have := hδ₁_pos idx.1 hI; dsimp only [rad_sub]; positivity) hr2_pos hbd
        (hsub_U.trans hU_Icc)
      intro y hy
      exact ⟨⟨mem_iUnion₂.mpr ⟨idx.1.1, hQ_min, hres hy⟩, hU_sub_ball (hsub_U hy)⟩,
        hU_Icc (hsub_U hy)⟩
    have hG_sum : (1 / 2 : ℝ) * (ρ / 4) ^ (n * m) ≤
        ∑ idx ∈ G, (40 * δ₁ (linFormSupNorm idx.1.1)) ^ (n * m) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun idx _ ↦
        pow_nonneg (by linarith [hδ₁_pos idx.1 (hJI idx.2)]) _] at hG_gt
      exact le_of_not_ge fun hnot ↦ hG_gt.not_ge (ENNReal.ofReal_le_ofReal hnot)
    have hμ_ub : μ (Metric.ball x₀ ρ) ≤ ENNReal.ofReal ((2 * ρ) ^ (n * m)) := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      exact (measure_mono inter_subset_left).trans_eq (volume_pi_ball_nm' x₀ hρ)
    have hsum_sub : c_dens * (2 * ρ) ^ (n * m) ≤
        ∑ idx ∈ G, (2 * rad_sub idx.1) ^ (n * m) := by
      have hterm : ∀ idx : J,
          (κ / (40 * (n : ℝ))) ^ (n * m) * (40 * δ₁ (linFormSupNorm idx.1.1)) ^ (n * m) =
            (2 * rad_sub idx.1) ^ (n * m) := fun idx ↦ by
        rw [← mul_pow]; congr 1; dsimp only [rad_sub]; field_simp [hn_pos.ne']
      have heq_c : c_dens * (2 * ρ) ^ (n * m) =
          (κ / (40 * (n : ℝ))) ^ (n * m) * ((1 / 2 : ℝ) * (ρ / 4) ^ (n * m)) := by
        dsimp only [c_dens]; rw [mul_assoc, ← mul_pow, mul_left_comm _ (1 / 2 : ℝ), ← mul_pow]
        congr 2; field_simp [hn_pos.ne']; ring
      rw [heq_c]
      refine (mul_le_mul_of_nonneg_left hG_sum (by positivity)).trans_eq ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx _ ↦ hterm idx
    calc ENNReal.ofReal c_dens * μ (Metric.ball x₀ ρ)
        ≤ ENNReal.ofReal c_dens * ENNReal.ofReal ((2 * ρ) ^ (n * m)) := by gcongr
      _ = ENNReal.ofReal (c_dens * (2 * ρ) ^ (n * m)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (∑ idx ∈ G, (2 * rad_sub idx.1) ^ (n * m)) :=
          ENNReal.ofReal_le_ofReal hsum_sub
      _ = ∑ idx ∈ G, volume (Metric.closedBall idx.1.2.2 (rad_sub idx.1)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun idx _ ↦ by
            have := hδ₁_pos idx.1 (hJI idx.2); dsimp only [rad_sub]; positivity]
          exact Finset.sum_congr rfl fun idx _ ↦ (volume_pi_closedBall_nm' _ (by
            have := hδ₁_pos idx.1 (hJI idx.2); dsimp only [rad_sub]; positivity)).symm
      _ = volume (⋃ idx ∈ G, Metric.closedBall idx.1.2.2 (rad_sub idx.1)) :=
          (measure_biUnion_finset hdisj_sub fun _ _ ↦ measurableSet_closedBall).symm
      _ ≤ μ (E_tail Q_min ∩ Metric.ball x₀ ρ) := by
          rw [Measure.restrict_apply (hE_meas.inter Metric.isOpen_ball.measurableSet)]
          exact measure_mono (iUnion₂_subset hsub_in)
  let W₂ := linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r₂ q)
  have hW₂_eq : W₂ = ⋂ Q_min : ℕ, E_tail Q_min := rfl
  have hμ_W₂ : μ W₂ = 1 := by
    have hcompl_zero : μ W₂ᶜ = 0 := by
      rw [hW₂_eq, compl_iInter]
      exact measure_iUnion_null_iff.mpr fun Q_min ↦
        (prob_compl_eq_zero_iff (MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦
          measurableSet_linFormResonantSet q Metric.isOpen_ball.measurableSet)).mpr
          (htail_one Q_min)
    exact (prob_compl_eq_zero_iff (measurableSet_linFormLimsupSet
      fun _ ↦ Metric.isOpen_ball.measurableSet)).mp hcompl_zero
  have hW₂_meas := measurableSet_linFormLimsupSet (n := n)
    fun q ↦ (Metric.isOpen_ball : IsOpen (Metric.ball (c q) (r₂ q))).measurableSet
  rw [Measure.restrict_apply hW₂_meas,
    inter_eq_self_of_subset_left (linFormLimsupSet_subset_Icc n m _)] at hμ_W₂
  exact hμ_W₂

private lemma volume_linFormLimsupSet_eq_one_of_f_le_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    {C : ℝ} (hC : 0 < C) (hf_le : ∀ t : ℝ, 0 < t → t ≤ 1 → f t ≤ C * t ^ ((n * m : ℕ) : ℝ))
    (c : ℕ → Fin m → UnitAddCircle) {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hfull : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q)
      (if r q = 0 then 0 else
        (q : ℝ) * ((min (r q) (1 / 2) / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) *
          f (min (r q) (1 / 2) / q)) ^ ((1 : ℝ) / m))) = 1) :
    volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r q)) = 1 := by
  let g (t : ℝ) : ℝ := t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t
  let rTrans (q : ℕ) : ℝ := if r q = 0 then 0 else
    (q : ℝ) * (g (min (r q) (1 / 2) / q)) ^ ((1 : ℝ) / m)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrT_nn : ∀ q : ℕ, 0 ≤ rTrans q := fun q ↦ by
    dsimp only [rTrans]; split_ifs with h0; · exact le_rfl
    rcases (Nat.eq_zero_or_pos q) with rfl | hq
    · simp
    · have hqp : (0 : ℝ) < q := by exact_mod_cast hq
      have hrp : 0 < r q := (hr q).lt_of_ne' h0
      have hδp : 0 < min (r q) (1 / 2) / q := by positivity
      have hgp : 0 < g (min (r q) (1 / 2) / q) :=
        mul_pos (Real.rpow_pos_of_pos hδp _) (hf.pos hδp)
      exact (mul_pos hqp (Real.rpow_pos_of_pos hgp _)).le
  let κ : ℝ := min 1 (C ^ (-(1 : ℝ) / m))
  have hκ_pos : 0 < κ := lt_min zero_lt_one (Real.rpow_pos_of_pos hC _)
  refine volume_linFormLimsupSet_eq_one_of_le_mul hn c hrT_nn hκ_pos (min_le_left _ _)
    (Q₀ := 1) (fun Q hQ ↦ ?_) hfull
  by_cases hr0 : r Q = 0
  · simp [rTrans, hr0]
  have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQp1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hrp : 0 < r Q := (hr Q).lt_of_ne' hr0
  let δ_rad := min (r Q) (1 / 2) / Q
  have hδ_pos : 0 < δ_rad := by dsimp only [δ_rad]; positivity
  have hδ_le1 : δ_rad ≤ 1 :=
    (div_le_self (by positivity) hQp1).trans ((min_le_right _ _).trans (by norm_num))
  have hg_le : g δ_rad ≤ C * δ_rad ^ m := by
    have hexp : -((m * (n - 1) : ℕ) : ℝ) + ((n * m : ℕ) : ℝ) = (m : ℝ) := by
      have h1 : ((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) = ((n * m : ℕ) : ℝ) := by
        exact_mod_cast show m * (n - 1) + m = n * m by
          rw [show m * (n - 1) + m = m * (n - 1 + 1) by ring, Nat.sub_add_cancel hn, mul_comm]
      linarith
    calc g δ_rad ≤ δ_rad ^ (-((m * (n - 1) : ℕ) : ℝ)) * (C * δ_rad ^ ((n * m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf_le δ_rad hδ_pos hδ_le1) (Real.rpow_pos_of_pos hδ_pos _).le
      _ = C * δ_rad ^ m := by
          rw [mul_left_comm, ← Real.rpow_add hδ_pos, hexp, Real.rpow_natCast]
  have hgp : 0 < g δ_rad := mul_pos (Real.rpow_pos_of_pos hδ_pos _) (hf.pos hδ_pos)
  have hrT_ub : rTrans Q ≤ C ^ ((1 : ℝ) / m) * min (r Q) (1 / 2) := by
    dsimp only [rTrans]; simp only [hr0, ↓reduceIte]
    have hpow := Real.rpow_le_rpow hgp.le hg_le (by positivity : (0 : ℝ) ≤ 1 / m)
    rw [Real.mul_rpow hC.le (pow_nonneg hδ_pos.le m), ← Real.rpow_natCast δ_rad m,
      ← Real.rpow_mul hδ_pos.le, mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hpow
    calc (Q : ℝ) * (g δ_rad) ^ ((1 : ℝ) / m)
        ≤ (Q : ℝ) * (C ^ ((1 : ℝ) / m) * δ_rad) := mul_le_mul_of_nonneg_left hpow hQp.le
      _ = C ^ ((1 : ℝ) / m) * min (r Q) (1 / 2) := by dsimp only [δ_rad]; field_simp [hQp.ne']
  have hκ_C : κ * C ^ ((1 : ℝ) / m) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hC _).le).trans_eq
      (by rw [← Real.rpow_add hC, neg_div, neg_add_cancel, Real.rpow_zero])
  calc κ * min (rTrans Q) (1 / 2)
      ≤ κ * rTrans Q := mul_le_mul_of_nonneg_left (min_le_left _ _) hκ_pos.le
    _ ≤ (κ * C ^ ((1 : ℝ) / m)) * min (r Q) (1 / 2) :=
        (mul_le_mul_of_nonneg_left hrT_ub hκ_pos.le).trans_eq (by ring)
    _ ≤ 1 * min (r Q) (1 / 2) := mul_le_mul_of_nonneg_right hκ_C (by positivity)
    _ ≤ r Q := by rw [one_mul]; exact min_le_left _ _

/-- **Allen--Beresnevich Mass Transference Principle for Systems of Linear Forms (unified
monotonic-ratio theorem)**: if $f$ and $g(r) = r^{-m(n-1)} f(r)$ are dimension functions such that
$r \mapsto f(r)/r^{nm}$ is either monotone or antitone on $(0, \infty)$, and the transformed
linear-form $\limsup$ set on $[0, 1]^{nm}$ has full Lebesgue measure $1$, then the original
linear-form $\limsup$ set has full $\mathcal{H}^f$-measure equal to $\mathcal{H}^f([0, 1]^{nm})$. -/
theorem gaugeHausdorffMeasure_linFormLimsupSet_eq_of_monotoneOn_or_antitoneOn {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hg : IsDimensionFunction (fun r : ℝ ↦ r ^ (-((m * (n - 1) : ℕ) : ℝ)) * f r))
    (hmono_or_anti : MonotoneOn (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0) ∨
      AntitoneOn (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0))
    (c : ℕ → Fin m → UnitAddCircle) {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hfull : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q)
      (if r q = 0 then 0 else
        (q : ℝ) * ((min (r q) (1 / 2) / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) *
          f (min (r q) (1 / 2) / q)) ^ ((1 : ℝ) / m))) = 1) :
    gaugeHausdorffMeasure f
        (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r q)) =
      gaugeHausdorffMeasure f (Set.Icc (0 : Fin n × Fin m → ℝ) 1) := by
  let s : ℝ := ((n * m : ℕ) : ℝ)
  have hs_pos : 0 < s := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  let h_dim : ℝ → ℝ := fun t ↦ t ^ s
  have hh_dim : IsDimensionFunction h_dim := isDimensionFunction_rpow hs_pos
  have hh_eq_vol : (gaugeHausdorffMeasure h_dim : Measure (Fin n × Fin m → ℝ)) = volume := by
    rw [gaugeHausdorffMeasure_rpow hs_pos,
      show s = (Fintype.card (Fin n × Fin m) : ℝ) by simp [s, Fintype.card_prod, Fintype.card_fin],
      hausdorffMeasure_pi_real]
  let K : Set (Fin n × Fin m → ℝ) := Set.Icc 0 1
  let W := linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r q)
  have hWK : W ⊆ K := linFormLimsupSet_subset_Icc n m _
  rcases hmono_or_anti with hmono | hanti
  · have hf_le : ∀ t : ℝ, 0 < t → t ≤ 1 → f t ≤ f 1 * t ^ s := fun t ht htle ↦ by
      have h1 : f t / t ^ s ≤ f 1 / (1 : ℝ) ^ s :=
        hmono (mem_Ioi.mpr ht) (mem_Ioi.mpr zero_lt_one) htle
      rw [Real.one_rpow, div_one] at h1
      exact (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).mp h1
    have hvol_W : volume W = 1 :=
      volume_linFormLimsupSet_eq_one_of_f_le_mul hn hm hf (hf.pos zero_lt_one) hf_le c hr hfull
    have hdiff_zero : gaugeHausdorffMeasure h_dim (K \ W) = 0 := by
      rw [hh_eq_vol, measure_sdiff hWK
        (measurableSet_linFormLimsupSet fun _ ↦ Metric.isOpen_ball.measurableSet).nullMeasurableSet
        (by rw [hvol_W]; exact ENNReal.one_ne_top), volume_Icc_zero_one, hvol_W, tsub_self]
    exact gaugeHausdorffMeasure_eq_of_diff_eq_zero_of_monotoneOn_div hf hh_dim hmono hWK hdiff_zero
  · by_cases hbdd : BddAbove ((fun t : ℝ ↦ f t / t ^ s) '' Set.Ioi 0)
    · let S := (fun t : ℝ ↦ f t / t ^ s) '' Set.Ioi 0
      have hSne : S.Nonempty := ⟨f 1 / 1 ^ s, 1, zero_lt_one, rfl⟩
      let L : ℝ := sSup S
      have hL_pos : 0 < L :=
        (div_pos (hf.pos zero_lt_one) (Real.rpow_pos_of_pos zero_lt_one s)).trans_le
          (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩)
      have htend : Filter.Tendsto (fun t : ℝ ↦ f t / h_dim t) (𝓝[>] 0) (𝓝 L) := by
        refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_gt⟩ := (lt_csSup_iff hbdd hSne).mp ha
          filter_upwards [Ioo_mem_nhdsGT hr₀] with t ht
          exact hr₀_gt.trans_le (hanti ht.1 hr₀ ht.2.le)
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hb
      have hf_le : ∀ t : ℝ, 0 < t → t ≤ 1 → f t ≤ L * t ^ s := fun t ht _ ↦
        (div_le_iff₀ (Real.rpow_pos_of_pos ht s)).mp (le_csSup hbdd ⟨t, ht, rfl⟩)
      have hvol_W : volume W = 1 :=
        volume_linFormLimsupSet_eq_one_of_f_le_mul hn hm hf hL_pos hf_le c hr hfull
      have hsmul : (gaugeHausdorffMeasure f : Measure (Fin n × Fin m → ℝ)) =
          ENNReal.ofReal L • volume := by
        rw [← hh_eq_vol]
        exact gaugeHausdorffMeasure_eq_smul_of_tendsto_div hL_pos
          (by filter_upwards [self_mem_nhdsWithin] with t ht using hh_dim.pos ht) htend
      rw [hsmul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hvol_W, volume_Icc_zero_one]
    · have hdiv : Filter.Tendsto (fun t : ℝ ↦ f t / t ^ s) (𝓝[>] 0) Filter.atTop := by
        rw [Filter.tendsto_atTop]
        intro B
        obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_gt⟩ := not_bddAbove_iff.mp hbdd B
        filter_upwards [Ioo_mem_nhdsGT hr₀] with t ht
        exact hr₀_gt.le.trans (hanti ht.1 hr₀ ht.2.le)
      exact gaugeHausdorffMeasure_linFormLimsupSet_eq_of_tendsto_div_atTop
        hn hm hf hg hanti hdiv c hr hfull

private lemma dist_unitAddCircle_le_half (u v : UnitAddCircle) : dist u v ≤ 1 / 2 := by
  rcases QuotientAddGroup.mk_surjective (u - v) with ⟨t, ht⟩
  rw [dist_eq_norm, ← ht, UnitAddCircle.norm_eq]; exact abs_sub_round t

private lemma linFormLimsupSet_eq_of_eventually_eq {n m : ℕ}
    {Ψ₁ Ψ₂ : ℕ → Set (Fin m → UnitAddCircle)} (hΨ : ∀ᶠ k in Filter.atTop, Ψ₁ k = Ψ₂ k) :
    linFormLimsupSet n m Ψ₁ = linFormLimsupSet n m Ψ₂ := by
  ext x; simp only [mem_linFormLimsupSet_iff_frequently]
  exact Filter.frequently_congr (hΨ.mono fun k hk ↦ by simp only [hk])

private lemma linFormLimsupSet_eq_Icc_of_frequently_half_lt {n m : ℕ} (hn : 1 ≤ n)
    (c : ℕ → Fin m → UnitAddCircle) {r : ℕ → ℝ}
    (hinf : ∃ᶠ k in Filter.atTop, (1 / 2 : ℝ) < r k) :
    linFormLimsupSet n m (fun q ↦ Metric.ball (c q) (r q)) =
      Set.Icc (0 : Fin n × Fin m → ℝ) 1 := by
  refine le_antisymm (linFormLimsupSet_subset_Icc n m _) fun x hx ↦ ?_
  rw [mem_linFormLimsupSet_iff_frequently, Filter.frequently_atTop]; intro Q
  obtain ⟨k, hkQ, hkr⟩ := (Filter.frequently_atTop.mp hinf) (max 1 Q)
  let i₀ : Fin n := ⟨0, hn⟩
  let q : Fin n → ℤ := fun i ↦ if i = i₀ then (k : ℤ) else 0
  have hsup : linFormSupNorm q = k := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · dsimp only [q]; split_ifs <;> simp
    · simpa [q] using natAbs_le_linFormSupNorm q i₀
  refine ⟨k, (le_max_right 1 Q).trans hkQ, q, hsup, hx, ?_⟩
  rw [Set.mem_preimage, Metric.mem_ball, dist_pi_lt_iff (by linarith)]
  exact fun j ↦ (dist_unitAddCircle_le_half _ _).trans_lt hkr

/-- **Allen--Beresnevich Mass Transference Principle for Systems of Linear Forms (raw radius
form)**: version of `gaugeHausdorffMeasure_linFormLimsupSet_eq_of_monotoneOn_or_antitoneOn`
using the unclipped thickness $r(q)/q$ directly inside the reduced gauge. -/
theorem gaugeHausdorffMeasure_linFormLimsupSet_eq_of_monotoneOn_or_antitoneOn_raw {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hg : IsDimensionFunction (fun r : ℝ ↦ r ^ (-((m * (n - 1) : ℕ) : ℝ)) * f r))
    (hmono_or_anti : MonotoneOn (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0) ∨
      AntitoneOn (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0))
    (c : ℕ → Fin m → UnitAddCircle) {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hfull : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q)
      (if r q = 0 then 0 else
        (q : ℝ) * ((r q / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) *
          f (r q / q)) ^ ((1 : ℝ) / m))) = 1) :
    gaugeHausdorffMeasure f
        (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r q)) =
      gaugeHausdorffMeasure f (Set.Icc (0 : Fin n × Fin m → ℝ) 1) := by
  by_cases hinf : ∃ᶠ q in Filter.atTop, (1 / 2 : ℝ) < r q
  · rw [linFormLimsupSet_eq_Icc_of_frequently_half_lt hn c hinf]
  · have hev : ∀ᶠ q in Filter.atTop, r q ≤ 1 / 2 := by
      simpa [Filter.not_frequently] using hinf
    have hfull' : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q)
        (if r q = 0 then 0 else
          (q : ℝ) * ((min (r q) (1 / 2) / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) *
            f (min (r q) (1 / 2) / q)) ^ ((1 : ℝ) / m))) = 1 := by
      rw [← hfull]; congr 1
      exact linFormLimsupSet_eq_of_eventually_eq
        (hev.mono fun q hq ↦ by rw [min_eq_left hq])
    exact gaugeHausdorffMeasure_linFormLimsupSet_eq_of_monotoneOn_or_antitoneOn
      hn hm hf hg hmono_or_anti c hr hfull'

end MonotoneRatioUnified

/-! ### Convergent Hausdorff-Series Nullity, Power Gauges, and Witnesses -/

section ConvergentNullityAndWitnesses

/-- **Convergent Hausdorff-series nullity for systems of linear forms**: if $f$ is a dimension
function on $(0, \infty)$ and
$\sum_{q=1}^\infty q^{m+n-1} (\delta_q)^{-m(n-1)} f(\delta_q) < \infty$ with
$\delta_q = \min(r(q), 1/2) / q$ (guarded by `gaugeAtZero` when $r(q) \le 0$ or $q = 0$), then the
linear-form $\limsup$ set has $\mathcal{H}^f$-measure zero. -/
theorem gaugeHausdorffMeasure_linFormLimsupSet_eq_zero_of_summable {n m : ℕ}
    (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (c : ℕ → Fin m → UnitAddCircle) (r : ℕ → ℝ)
    (hsum : Summable fun q : ℕ ↦
      (q : ℝ) ^ (m + n - 1) *
        gaugeAtZero (fun t : ℝ ↦ t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t)
          (min (r q) (1 / 2) / q)) :
    gaugeHausdorffMeasure f
      (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r q)) = 0 := by
  obtain ⟨ι, I, U, C, hC, hpos, hdiam, hshell, hcard⟩ := exists_linFormShell_cover hn c r
  let ρ (k : ℕ) : ℝ := min (r k) (1 / 2) / k
  have hcov : linFormLimsupSet n m (fun q ↦ Metric.ball (c q) (r q)) ⊆
      Filter.limsup (fun k ↦ ⋃ idx ∈ I k, U k idx) Filter.atTop := fun x hx ↦ by
    rw [Filter.mem_limsup_iff_frequently_mem]
    refine ((mem_linFormLimsupSet_iff_frequently.mp hx).and_eventually
      (Filter.eventually_ge_atTop 1)).mono fun k ⟨⟨q, hsup, hxq⟩, hk1⟩ ↦
        hshell k hk1 (mem_iUnion₂.mpr ⟨q, hsup, hxq⟩)
  have hsum_cov : Summable fun k : ℕ ↦ ∑ _idx ∈ I k, f (ρ k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun idx hidx ↦
      (hf.pos (hpos k idx hidx).2.2).le) (fun k ↦ ?_) (hsum.mul_left C)
    by_cases hk : 1 ≤ k ∧ 0 < r k
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk.1
      have hρk : 0 < ρ k := by dsimp only [ρ]; have := hk.2; positivity
      rw [Finset.sum_const, nsmul_eq_mul, gaugeAtZero_of_pos _ hρk]
      have hc := hcard k; simp only [hk, and_self, ↓reduceIte] at hc
      exact (mul_le_mul_of_nonneg_right hc (hf.pos hρk).le).trans_eq (by ring)
    · have hI0 : I k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun idx hidx ↦
        hk ⟨(hpos k idx hidx).1, (hpos k idx hidx).2.1⟩
      rw [hI0, Finset.sum_empty]
      have hgz_nn : 0 ≤ gaugeAtZero (fun t : ℝ ↦ t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t) (ρ k) := by
        rw [gaugeAtZero_def]; split_ifs with hp
        exacts [mul_nonneg (Real.rpow_pos_of_pos hp _).le (hf.pos hp).le, le_rfl]
      exact mul_nonneg hC (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hgz_nn)
  exact measure_mono_null hcov
    (gaugeHausdorffMeasure_limsup_eq_zero_of_summable hf.monotoneOn (fun _ ht ↦ hf.pos ht)
      I U (fun k _ ↦ ρ k) (fun k idx hidx ↦ (hpos k idx hidx).2.2) hdiam hsum_cov)

/-- **Power-gauge Allen--Beresnevich Mass Transference Principle for Systems of Linear Forms**:
for $m(n - 1) < s < nm$, full Lebesgue measure of the transformed linear-form $\limsup$ set with
radius $q (r(q)/q)^{(s - m(n-1))/m}$ implies $\mathcal{H}^s(W) = \infty$. -/
theorem gaugeHausdorffMeasure_linFormLimsupSet_rpow_eq_top {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {s : ℝ}
    (hs_lo : ((m * (n - 1) : ℕ) : ℝ) < s) (hs_hi : s < ((n * m : ℕ) : ℝ))
    (c : ℕ → Fin m → UnitAddCircle) {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hfull : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q)
      (if r q = 0 then 0 else
        (q : ℝ) * (r q / q) ^ ((s - ((m * (n - 1) : ℕ) : ℝ)) / m))) = 1) :
    gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ s)
      (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (r q)) = ⊤ := by
  have hs_pos : 0 < s := (Nat.cast_nonneg _).trans_lt hs_lo
  have hsm_pos : 0 < s - ((m * (n - 1) : ℕ) : ℝ) := sub_pos.mpr hs_lo
  have hg : IsDimensionFunction (fun t : ℝ ↦ t ^ (-((m * (n - 1) : ℕ) : ℝ)) * t ^ s) := by
    have heq : ∀ t : ℝ, 0 < t →
        t ^ (-((m * (n - 1) : ℕ) : ℝ)) * t ^ s = t ^ (s - ((m * (n - 1) : ℕ) : ℝ)) := fun t ht ↦ by
      rw [← Real.rpow_add ht, neg_add_eq_sub]
    have hg0 := isDimensionFunction_rpow hsm_pos
    refine ⟨fun a ha b hb hab ↦ ?_, hg0.continuousOn.congr fun t ht ↦ heq t ht,
      fun t ht ↦ by dsimp only; rw [heq t ht]; exact hg0.pos ht,
      hg0.tendsto_zero.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht using (heq t ht).symm)⟩
    dsimp only; rw [heq a ha, heq b hb]; exact hg0.monotoneOn ha hb hab
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ s / t ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0) :=
      fun a ha b hb hab ↦ by
    dsimp only; rw [← Real.rpow_sub ha, ← Real.rpow_sub hb]
    exact Real.rpow_le_rpow_of_nonpos ha hab (sub_nonpos.mpr hs_hi.le)
  have hfull' : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q)
      (if r q = 0 then 0 else
        (q : ℝ) * ((r q / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) *
          (r q / q) ^ s) ^ ((1 : ℝ) / m))) = 1 := by
    refine (congrArg volume (linFormLimsupSet_eq_of_eventually_eq ?_)).trans hfull
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    by_cases hr0 : r q = 0
    · simp [hr0]
    · have hqp : (0 : ℝ) < q := by exact_mod_cast hq
      have hδp : 0 < r q / q := div_pos ((hr q).lt_of_ne' hr0) hqp
      simp only [hr0, ↓reduceIte]
      rw [← Real.rpow_add hδp, neg_add_eq_sub, ← Real.rpow_mul hδp.le, mul_one_div]
  rw [gaugeHausdorffMeasure_linFormLimsupSet_eq_of_monotoneOn_or_antitoneOn_raw
    hn hm (isDimensionFunction_rpow hs_pos) hg (Or.inr hanti) c hr hfull']
  by_contra hne
  have htend : Filter.Tendsto (fun t : ℝ ↦ t ^ ((n * m : ℕ) : ℝ) / t ^ s) (𝓝[>] 0) (𝓝 0) := by
    refine (isDimensionFunction_rpow (sub_pos.mpr hs_hi)).tendsto_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using Real.rpow_sub ht _ _
  have hzero := gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero
    (by filter_upwards [self_mem_nhdsWithin] with t ht using Real.rpow_pos_of_pos ht s)
    htend (lt_top_iff_ne_top.mpr hne)
  rw [gaugeHausdorffMeasure_rpow_dim_Icc hn hm] at hzero
  exact one_ne_zero hzero

/-- Concrete non-vacuity witness for the Allen--Beresnevich theorem: for any $n, m \ge 1$ and
arbitrary torus centers $c$, taking shrinking radii $r(q) = 1/q$ and intermediate exponent
$s = m(n - 1) + m/2 \in (m(n - 1), nm)$ yields $\mathcal{H}^s(W) = \infty$. -/
theorem gaugeHausdorffMeasure_linFormLimsupSet_explicit_witness_top {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (c : ℕ → Fin m → UnitAddCircle) :
    gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ (((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) / 2))
      (linFormLimsupSet n m fun q ↦ Metric.ball (c q) (1 / (q : ℝ))) = ⊤ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo : ((m * (n - 1) : ℕ) : ℝ) < ((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) / 2 := by linarith
  have hhi : ((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) / 2 < ((n * m : ℕ) : ℝ) := by
    have h1 : ((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) = ((n * m : ℕ) : ℝ) := by
      exact_mod_cast show m * (n - 1) + m = n * m by
        rw [show m * (n - 1) + m = m * (n - 1 + 1) by ring, Nat.sub_add_cancel hn, mul_comm]
    linarith
  refine gaugeHausdorffMeasure_linFormLimsupSet_rpow_eq_top hn hm hlo hhi c
    (fun _ ↦ by positivity) ?_
  have hinf : ∃ᶠ q : ℕ in Filter.atTop, (1 / 2 : ℝ) <
      (if (1 / (q : ℝ)) = 0 then 0 else
        (q : ℝ) * ((1 / (q : ℝ)) / q) ^
          ((((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) / 2 - ((m * (n - 1) : ℕ) : ℝ)) / m)) := by
    refine (Filter.eventually_ge_atTop 1).frequently.mono fun q hq ↦ ?_
    have hqp : (0 : ℝ) < q := by exact_mod_cast hq
    have hne : (1 / (q : ℝ)) ≠ 0 := by positivity
    simp only [hne, ↓reduceIte]
    have hexp : ((((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) / 2 - ((m * (n - 1) : ℕ) : ℝ)) / m) =
        (1 / 2 : ℝ) := by field_simp [hm_pos.ne']; ring
    rw [hexp, show (1 / (q : ℝ)) / q = (1 / (q : ℝ)) ^ 2 by ring,
      ← Real.rpow_natCast (1 / (q : ℝ)) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, mul_one_div_cancel hqp.ne']
    norm_num
  rw [linFormLimsupSet_eq_Icc_of_frequently_half_lt hn c hinf, volume_Icc_zero_one]

/-- Concrete convergent-series witness: for any $n, m \ge 1$ and arbitrary torus centers $c$,
taking $r(q) = 1 / q^{2(m+n+1)+1}$ and $s = m(n - 1) + m/2$ yields $\mathcal{H}^s(W) = 0$. -/
theorem gaugeHausdorffMeasure_linFormLimsupSet_explicit_witness_zero {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (c : ℕ → Fin m → UnitAddCircle) :
    gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ (((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) / 2))
      (linFormLimsupSet n m fun q ↦
        Metric.ball (c q) (1 / (q : ℝ) ^ (2 * (m + n + 1) + 1))) = 0 := by
  have hs_pos : 0 < ((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) / 2 := by positivity
  refine gaugeHausdorffMeasure_linFormLimsupSet_eq_zero_of_summable hn
    (isDimensionFunction_rpow hs_pos) c _ ?_
  refine Summable.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_)
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
  · refine mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ?_
    rw [gaugeAtZero_def]; split_ifs with hp
    · exact mul_nonneg (Real.rpow_pos_of_pos hp _).le (Real.rpow_pos_of_pos hp _).le
    · exact le_rfl
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have hqp : (0 : ℝ) < q := by exact_mod_cast hq
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      let δ_q := min (1 / (q : ℝ) ^ (2 * (m + n + 1) + 1)) (1 / 2) / q
      have hδp : 0 < δ_q := by dsimp only [δ_q]; positivity
      have hδ_le : δ_q ≤ (1 / (q : ℝ) ^ (m + n + 2)) ^ 2 :=
        (div_le_div_of_nonneg_right (min_le_left _ _) hqp.le).trans_eq <| by
          rw [div_pow, one_pow, ← pow_mul, div_div, ← pow_succ]; congr 2; omega
      have hval : gaugeAtZero (fun t : ℝ ↦ t ^ (-((m * (n - 1) : ℕ) : ℝ)) *
          t ^ (((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) / 2)) δ_q = δ_q ^ ((m : ℝ) / 2) := by
        rw [gaugeAtZero_of_pos _ hδp, ← Real.rpow_add hδp]; congr 1; ring
      have hpow_le : δ_q ^ ((m : ℝ) / 2) ≤ 1 / (q : ℝ) ^ (m + n + 2) :=
        calc δ_q ^ ((m : ℝ) / 2)
            ≤ ((1 / (q : ℝ) ^ (m + n + 2)) ^ 2) ^ ((m : ℝ) / 2) :=
              Real.rpow_le_rpow hδp.le hδ_le (by positivity)
          _ = (1 / (q : ℝ) ^ (m + n + 2)) ^ m := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
                Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
          _ ≤ 1 / (q : ℝ) ^ (m + n + 2) := by
              simpa using pow_le_pow_of_le_one (by positivity)
                (div_le_one_of_le₀ (one_le_pow₀ hq1) (by positivity)) hm
      change (q : ℝ) ^ (m + n - 1) * gaugeAtZero _ δ_q ≤ _
      rw [hval]
      calc (q : ℝ) ^ (m + n - 1) * δ_q ^ ((m : ℝ) / 2)
          ≤ (q : ℝ) ^ (m + n - 1) * (1 / (q : ℝ) ^ (m + n + 2)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 1 / (q : ℝ) ^ 3 := by
            have h3 : m + n - 1 + 3 = m + n + 2 := by omega
            rw [← h3, pow_add]; field_simp [(pow_pos hqp _).ne']
        _ ≤ 1 / (q : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq1 (by norm_num))

/-- Endpoint sharpness of the Allen--Beresnevich dimension-function condition: at the lower
exponent $s = m(n - 1)$, the reduced gauge $r \mapsto r^{-m(n-1)} r^{m(n-1)}$ equals $1$ on
$(0, \infty)$ and therefore fails `IsDimensionFunction`. -/
theorem not_isDimensionFunction_linFormDimGauge_endpoint (n m : ℕ) :
    ¬ IsDimensionFunction
      (fun r : ℝ ↦ r ^ (-((m * (n - 1) : ℕ) : ℝ)) * r ^ ((m * (n - 1) : ℕ) : ℝ)) := fun h ↦ by
  have h1 : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    h.tendsto_zero.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at h01

end ConvergentNullityAndWitnesses

end MeasureTheory
