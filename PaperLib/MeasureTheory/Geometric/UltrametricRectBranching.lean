module

public import PaperLib.MeasureTheory.Geometric.UltrametricRectPacking

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Ultrametric Product Cantor-Tree Branching and Scale Advancement

Single-ball ubiquitous packing and scale-advancement rounds for finite products of compact
ultrametric spaces carrying $\delta_i$-Ahlfors regular Borel probability measures. Together these
results construct finite pairwise-disjoint Cantor branching layers inside any ball of a lower
regularity cover while controlling both the large-scale (`δ_curr ≤ ρ_test`) and fine-scale
(`ρ_test < δ_curr`) overlap weights by the weighted Wang--Wu dimension exponent.

## Main declarations

- `MeasureTheory.ultrametric_single_ball_step`
- `MeasureTheory.ultrametric_round_advance`
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace MeasureTheory

section BranchingListAndMeasureHelpers

private noncomputable def propBool (P : Prop) : Bool :=
  @ite Bool P (Classical.propDecidable P) true false

private lemma propBool_eq_true {P : Prop} : propBool P = true ↔ P := by
  dsimp only [propBool]; split_ifs with h <;> simp [h]

private lemma of_propBool_eq_true {P : Prop} (h : propBool P = true) : P :=
  propBool_eq_true.mp h

private lemma list_sum_filter {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map fun x ↦ if p x = true then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : p a <;> simp [h, ih]

private lemma list_sum_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma finset_sum_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s]; simp

private lemma list_sum_map_le_of_sublist {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂)
    {f : α → ℝ} (hf : ∀ x ∈ l₂, 0 ≤ f x) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : 0 ≤ f a := hf a (List.mem_cons_self ..)
    linarith [ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)]
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)]

private lemma list_pairwise_map_of_nodup {α β : Type*} {l : List α} (hl : l.Nodup)
    (f : α → β) {R : β → β → Prop}
    (hR : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R (f a) (f b)) : (l.map f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, ih hl.2 fun x hx y hy hne ↦
      hR x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact hR a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) (fun h ↦ hl.1 (h ▸ hb))

private lemma list_pairwise_flatMap_of_nodup {α β : Type*} {l : List α} (hl : l.Nodup)
    (f : α → List β) {R : β → β → Prop} (hf : ∀ a ∈ l, (f a).Pairwise R)
    (hcross : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, R b₁ b₂) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.pairwise_append]
    exact ⟨hf a (List.mem_cons_self ..), ih hl.2
      (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
      (fun x hx y hy hne ↦
        hcross x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
      fun b₁ hb₁ b₂ hb₂ ↦
        let ⟨x, hx, hbx⟩ := List.mem_flatMap.mp hb₂
        hcross a (List.mem_cons_self ..) x (List.mem_cons_of_mem a hx)
          (fun h ↦ hl.1 (h ▸ hx)) b₁ hb₁ b₂ hbx⟩

private lemma pi_rect_toReal_le {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {m : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (m i)]
    {δ : Fin d → ℝ} (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (z : ∀ i, X i) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    (Measure.pi m (Set.univ.pi fun i ↦ Metric.ball (z i) (r i))).toReal ≤
      piUpConst m δ hreg * ∏ i : Fin d, (r i) ^ (δ i) := by
  have hup := ENNReal.toReal_mono ENNReal.ofReal_ne_top (pi_rect_measure_le hreg z hr)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (piUpConst_pos m δ hreg).le
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hr i).le _))] at hup

private lemma pi_rect_le_toReal {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {m : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (m i)]
    {δ : Fin d → ℝ} (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (z : ∀ i, X i) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    (hdiam : ∀ i, ENNReal.ofReal (r i) < Metric.ediam (Set.univ : Set (X i))) :
    piLowConst m δ hreg * ∏ i : Fin d, (r i) ^ (δ i) ≤
      (Measure.pi m (Set.univ.pi fun i ↦ Metric.ball (z i) (r i))).toReal := by
  have hlow := ENNReal.toReal_mono (measure_ne_top (Measure.pi m) _)
    (pi_rect_le_measure hreg z hr hdiam)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (piLowConst_pos m δ hreg).le
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hr i).le _))] at hlow

private lemma pi_ball_toReal_le {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {m : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (m i)]
    {δ : Fin d → ℝ} (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (z : ∀ i, X i) {r : ℝ} (hr : 0 < r) :
    (Measure.pi m (Metric.ball z r)).toReal ≤ piUpConst m δ hreg * r ^ (∑ i : Fin d, δ i) := by
  rw [ball_pi_eq_univ_pi z hr, Real.rpow_sum_of_pos hr]
  exact pi_rect_toReal_le hreg z (fun _ ↦ hr)

private lemma coord_ball_toReal_le {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {m : Measure Y} {δ : ℝ} (hδ : 0 < δ) (hreg : IsAhlforsRegular δ m)
    (y : Y) {r : ℝ} (hr : 0 < r) :
    (m (Metric.ball y r)).toReal ≤ (upperAhlforsRegularConstant δ m : ℝ) * r ^ δ := by
  have hne : (upperAhlforsRegularConstant δ m : ℝ≥0∞) * ENNReal.ofReal r ^ δ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hδ.le ENNReal.ofReal_ne_top)
  have hup := ENNReal.toReal_mono hne
    ((isUpperAhlforsRegularWith_upperAhlforsRegularConstant δ m).measure_ball_le y hr)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.ofReal_rpow_of_pos hr,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)] at hup

private lemma two_rpow_le_piCoordConst {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {m : ∀ i, Measure (X i)} {δ : Fin d → ℝ}
    (hδ : ∀ i, 0 < δ i) (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (i : Fin d) (z : X i) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal r < Metric.ediam (Set.univ : Set (X i))) :
    (2 : ℝ) ^ (δ i) ≤ piCoordConst m δ hreg i := by
  let c₁ : ℝ := lowerAhlforsRegularConstant (δ i) (m i)
  let c₂ : ℝ := upperAhlforsRegularConstant (δ i) (m i)
  have hc₁_pos : 0 < c₁ := lowerAhlforsRegularConstant_pos (δ i) (m i)
  have hne : (upperAhlforsRegularConstant (δ i) (m i) : ℝ≥0∞) *
      ENNReal.ofReal (r / 2) ^ (δ i) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (hδ i).le ENNReal.ofReal_ne_top)
  have hlow := (isLowerAhlforsRegularWith_lowerAhlforsRegularConstant (δ i) (m i)).2 z
    (half_pos hr) ((ENNReal.ofReal_le_ofReal (half_le_self hr.le)).trans_lt hdiam)
  have hup :=
    (isUpperAhlforsRegularWith_upperAhlforsRegularConstant (δ i) (m i)).2 z (half_pos hr)
  have hle := ENNReal.toReal_mono hne (hlow.trans hup)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.ofReal_rpow_of_pos (half_pos hr),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (half_pos hr).le _)] at hle
  have hc₁_le : c₁ ≤ c₂ := le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos (half_pos hr) _)
  rw [piCoordConst_apply]
  calc (2 : ℝ) ^ (δ i) = 1 * (2 : ℝ) ^ (δ i) := (one_mul _).symm
    _ ≤ (c₂ / c₁) * (2 : ℝ) ^ (δ i) := by gcongr; exact (one_le_div hc₁_pos).mpr hc₁_le
    _ = c₂ * (2 : ℝ) ^ (δ i) / c₁ := by ring
    _ ≤ max 1 (c₂ * (2 : ℝ) ^ (δ i) / c₁) := le_max_right _ _

end BranchingListAndMeasureHelpers

section UltrametricRectBranching

/-- Single-ball ubiquitous selection and rectangle-packing step inside `Metric.ball v δ_prev`:
extracts a scale `k` (`l k ≥ n`, `ρ (u k) < 1 / 2`) and pairwise-disjoint outer rectangles `Q_w`
with shrinking inner rectangles `Q'_w ⊆ Q_w` capturing at least `c / 2` of the outer rectangles'
measure, total `Q'_w` measure at most `η * m(B(v, δ_prev))`, and overlap weights bounded by the
weighted Wang--Wu dimension exponent `s ≤ weightedWangWuDim δ a t`. -/
theorem ultrametric_single_ball_step {d : ℕ} (hd : 1 ≤ d) {X : Fin d → Type u} {ι : Type v}
    [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {m : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (m i)] {δ a t : Fin d → ℝ} (hδ : ∀ i, 0 < δ i)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (hdiam : ∀ i, 0 < Metric.ediam (Set.univ : Set (X i))) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, 0 ≤ t i) (ht_pos : ∃ i, 0 < t i) {R : ∀ i : Fin d, ι → Set (X i)} {β : ι → ℝ}
    {l u : ℕ → ℝ} {ρ : ℝ → ℝ} (hl_pos : ∀ k : ℕ, 0 < l k) (hl_le : ∀ k, l k ≤ u k)
    (hl_tend : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hρ_pos : ∀ r, 0 < r → 0 < ρ r) (hρ_anti : AntitoneOn ρ (Set.Ioi 0))
    (hρ_tend : Filter.Tendsto ρ Filter.atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ (x : ∀ i, X i) {r : ℝ}, 0 < r → ENNReal.ofReal c * Measure.pi m (Metric.ball x r) ≤
      Filter.limsup (fun k : ℕ ↦ Measure.pi m (Metric.ball x r ∩
        ⋃ α ∈ {α : ι | l k ≤ β α ∧ β α ≤ u k},
          Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (u k) ^ (a i)))) Filter.atTop)
    (n : ℕ) (v : ∀ i, X i) {δ_prev r_cap η : ℝ}
    (hδ_prev : 0 < δ_prev) (hr_cap : 0 < r_cap) (hη : 0 < η) :
    ∃ (k : ℕ) (P_in : Finset (∀ i, X i)) (y_w : (∀ i, X i) → (∀ i, X i)),
      let r_k := ρ (u k)
      let R_k : Fin d → ℝ := fun i ↦ r_k ^ (a i)
      let R'_k : Fin d → ℝ := fun i ↦ r_k ^ (a i + t i)
      let Q_w : (∀ i, X i) → Set (∀ i, X i) :=
        fun w ↦ Set.univ.pi fun i ↦ Metric.ball (w i) (R_k i)
      let Q'_w : (∀ i, X i) → Set (∀ i, X i) :=
        fun w ↦ Set.univ.pi fun i ↦ Metric.ball (y_w w i) (R'_k i)
      0 < r_k ∧ r_k < 1 / 2 ∧
      (∀ i, R_k i ≤ δ_prev) ∧ (∀ i, R'_k i ≤ r_cap) ∧ (∀ i, R'_k i ≤ R_k i) ∧
      (∀ i, 0 < R'_k i) ∧ P_in.Nonempty ∧
      (P_in : Set (∀ i, X i)).PairwiseDisjoint Q_w ∧
      (∀ w ∈ P_in, Q_w w ⊆ Metric.ball v δ_prev) ∧
      (∀ w ∈ P_in, Q'_w w ⊆ Q_w w) ∧
      (∀ w ∈ P_in, Q'_w w ⊆ ⋃ α ∈ {α : ι | (n : ℝ) ≤ β α},
        Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (β α) ^ (a i + t i))) ∧
      (∑ w ∈ P_in, (Measure.pi m (Q'_w w)).toReal ≤
        η * (Measure.pi m (Metric.ball v δ_prev)).toReal) ∧
      ((c / 2) * (piLowConst m δ hreg / piUpConst m δ hreg) * r_k ^ (∑ i : Fin d, t i * δ i) *
          (Measure.pi m (Metric.ball v δ_prev)).toReal ≤
        ∑ w ∈ P_in, (Measure.pi m (Q'_w w)).toReal) ∧
      (∀ (s : ℝ) (_ : s ≤ weightedWangWuDim δ a t) (y : ∀ i, X i) {ρ_test : ℝ}
        (_ : 0 < ρ_test) (_ : ρ_test < 1) (P_hit : Finset (∀ i, X i)),
        P_hit ⊆ P_in → (∀ w ∈ P_hit, (Q'_w w ∩ Metric.ball y ρ_test).Nonempty) →
        ∑ w ∈ P_hit, (Measure.pi m (Q'_w w ∩ Metric.ball y ρ_test)).toReal /
            (∑ w' ∈ P_in, (Measure.pi m (Q'_w w')).toReal) ≤
          ((piUpConst m δ hreg) ^ 2 / (piLowConst m δ hreg * (c / 2))) *
            (∏ i : Fin d, piCoordConst m δ hreg i) *
            ρ_test ^ s / (Measure.pi m (Metric.ball v δ_prev)).toReal) := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hne := pi_nonempty_of_ediam_pos hdiam
  let mProd : Measure (∀ i, X i) := Measure.pi m
  let C_low := piLowConst m δ hreg
  let C_up := piUpConst m δ hreg
  have hC_low : 0 < C_low := piLowConst_pos m δ hreg
  have hC_up : 0 < C_up := piUpConst_pos m δ hreg
  let t_sum : ℝ := ∑ i : Fin d, t i * δ i
  have ht_sum_pos : 0 < t_sum := by
    obtain ⟨i₀, hi₀⟩ := ht_pos
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (ht i) (hδ i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hδ i₀)⟩
  have hed_ne_top : ∀ i, Metric.ediam (Set.univ : Set (X i)) ≠ ⊤ := fun i ↦
    Metric.isBounded_iff_ediam_ne_top.mp isCompact_univ.isBounded
  let f_diam : Fin d → ℝ := fun i ↦ (Metric.ediam (Set.univ : Set (X i))).toReal
  have hed_pos : ∀ i, 0 < f_diam i := fun i ↦ ENNReal.toReal_pos (hdiam i).ne' (hed_ne_top i)
  let d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty f_diam / 2
  have hd_min : 0 < d_min := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun i _ ↦ hed_pos i)
  let eps_a : Fin d → ℝ := fun i ↦ (min δ_prev d_min) ^ (1 / a i)
  let eps_at : Fin d → ℝ := fun i ↦ (min r_cap d_min) ^ (1 / (a i + t i))
  let eps_η : ℝ := (η * C_low / C_up) ^ (1 / t_sum)
  let eps : ℝ := min (1 / 2) (min eps_η (min (Finset.univ.inf' Finset.univ_nonempty eps_a)
    (Finset.univ.inf' Finset.univ_nonempty eps_at)))
  have heps : 0 < eps := lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (lt_min ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
        Real.rpow_pos_of_pos (lt_min hδ_prev hd_min) _)
      ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
        Real.rpow_pos_of_pos (lt_min hr_cap hd_min) _)))
  have hρu_tend : Filter.Tendsto (fun k ↦ ρ (u k)) Filter.atTop (𝓝 0) :=
    hρ_tend.comp (Filter.tendsto_atTop_mono hl_le hl_tend)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hl_tend.eventually_ge_atTop (n : ℝ)).and (hρu_tend.eventually (Iio_mem_nhds heps)))
  obtain ⟨k, hkN₀, hk_meas⟩ := frequently_ge_of_limsup_ge hd hreg hdiam hc hubiq v hδ_prev N₀
  obtain ⟨hn_lk, hrk_lt_eps⟩ := hN₀ k hkN₀
  have hu_pos : 0 < u k := (hl_pos k).trans_le (hl_le k)
  let r_k : ℝ := ρ (u k)
  have hrk_pos : 0 < r_k := hρ_pos (u k) hu_pos
  have hrk_half : r_k < 1 / 2 := hrk_lt_eps.trans_le (min_le_left _ _)
  let R_k : Fin d → ℝ := fun i ↦ r_k ^ (a i)
  let R'_k : Fin d → ℝ := fun i ↦ r_k ^ (a i + t i)
  have hRk_pos : ∀ i, 0 < R_k i := fun i ↦ Real.rpow_pos_of_pos hrk_pos _
  have hR'k_pos : ∀ i, 0 < R'_k i := fun i ↦ Real.rpow_pos_of_pos hrk_pos _
  have hpow_le : ∀ {p b : ℝ}, 0 < p → 0 < b → r_k ≤ b ^ (1 / p) → r_k ^ p ≤ b :=
    fun {p b} hp hb hle ↦ by
      calc r_k ^ p ≤ (b ^ (1 / p)) ^ p := Real.rpow_le_rpow hrk_pos.le hle hp.le
        _ = b := by rw [← Real.rpow_mul hb.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hRk_min : ∀ i, R_k i ≤ min δ_prev d_min := fun i ↦ hpow_le (ha i) (lt_min hδ_prev hd_min)
    (hrk_lt_eps.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))))))
  have hR'k_min : ∀ i, R'_k i ≤ min r_cap d_min := fun i ↦
    hpow_le (by linarith [ha i, ht i]) (lt_min hr_cap hd_min)
      (hrk_lt_eps.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))))))
  have hRk_δ : ∀ i, R_k i ≤ δ_prev := fun i ↦ (hRk_min i).trans (min_le_left _ _)
  have hR'k_cap : ∀ i, R'_k i ≤ r_cap := fun i ↦ (hR'k_min i).trans (min_le_left _ _)
  have hR'k_le : ∀ i, R'_k i ≤ R_k i := fun i ↦
    Real.rpow_le_rpow_of_exponent_ge hrk_pos (by linarith) (by linarith [ht i])
  have hRk_diam : ∀ i, ENNReal.ofReal (R_k i) < Metric.ediam (Set.univ : Set (X i)) := fun i ↦ by
    have hlt : R_k i < f_diam i := ((hRk_min i).trans (min_le_right _ _)).trans_lt
      ((div_le_div_of_nonneg_right (Finset.inf'_le f_diam (Finset.mem_univ i))
        zero_le_two).trans_lt (half_lt_self (hed_pos i)))
    calc ENNReal.ofReal (R_k i) < ENNReal.ofReal (f_diam i) :=
          (ENNReal.ofReal_lt_ofReal_iff (hed_pos i)).mpr hlt
      _ = Metric.ediam (Set.univ : Set (X i)) := ENNReal.ofReal_toReal (hed_ne_top i)
  have hR'k_diam : ∀ i, ENNReal.ofReal (R'_k i) < Metric.ediam (Set.univ : Set (X i)) := fun i ↦
    (ENNReal.ofReal_le_ofReal (hR'k_le i)).trans_lt (hRk_diam i)
  have ht_η : (C_up / C_low) * r_k ^ t_sum ≤ η := by
    have h1 := hpow_le ht_sum_pos (by positivity)
      (hrk_lt_eps.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc (C_up / C_low) * r_k ^ t_sum ≤ (C_up / C_low) * (η * C_low / C_up) := by gcongr
      _ = η := by field_simp
  choose F_coord hF_sub hF_disj hF_cov using
    fun i ↦ exists_ultrametric_subball_partition (v i) (hRk_pos i) (hRk_δ i)
  let P_all : Finset (∀ i, X i) := Fintype.piFinset F_coord
  let Q_w : (∀ i, X i) → Set (∀ i, X i) := fun w ↦ Set.univ.pi fun i ↦ Metric.ball (w i) (R_k i)
  have hP_disj : (P_all : Set (∀ i, X i)).PairwiseDisjoint Q_w := by
    intro w₁ hw₁ w₂ hw₂ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hdisj := hF_disj i (Fintype.mem_piFinset.mp hw₁ i) (Fintype.mem_piFinset.mp hw₂ i) hi
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp hdisj (hx₁ i (Set.mem_univ i)) (hx₂ i (Set.mem_univ i))
  have hP_cov : (⋃ w ∈ P_all, Q_w w) = Metric.ball v δ_prev := by
    rw [ball_pi_eq_univ_pi v hδ_prev]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun w hw x hx i _ ↦
        (hF_sub i (w i) (Fintype.mem_piFinset.mp hw i)).2 (hx i (Set.mem_univ i)))
      fun x hx ↦ ?_
    have hex : ∀ i : Fin d, ∃ z_i ∈ F_coord i, x i ∈ Metric.ball z_i (R_k i) := fun i ↦ by
      have hxi : x i ∈ Metric.ball (v i) δ_prev := hx i (Set.mem_univ i)
      rw [← hF_cov i] at hxi
      let ⟨z_i, hz_i, hxz⟩ := Set.mem_iUnion₂.mp hxi
      exact ⟨z_i, hz_i, hxz⟩
    choose z hzF hxz using hex
    exact Set.mem_iUnion₂.mpr ⟨z, Fintype.mem_piFinset.mpr hzF, fun i _ ↦ hxz i⟩
  let U_k : Set (∀ i, X i) := ⋃ α ∈ {α : ι | l k ≤ β α ∧ β α ≤ u k},
    Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (R_k i)
  let P_in : Finset (∀ i, X i) := P_all.filter fun w ↦ (Q_w w ∩ U_k).Nonempty
  have hP_in_sub : (P_in : Set (∀ i, X i)) ⊆ (P_all : Set (∀ i, X i)) :=
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hU_inter_cov : Metric.ball v δ_prev ∩ U_k ⊆ ⋃ w ∈ P_in, Q_w w := fun x ⟨hxv, hxU⟩ ↦ by
    rcases Set.mem_iUnion₂.mp (hP_cov ▸ hxv) with ⟨w, hwP, hxw⟩
    exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hwP, ⟨x, hxw, hxU⟩⟩, hxw⟩
  have hspec_w : ∀ w : ∀ i, X i, ∃ y : ∀ i, X i,
      w ∈ P_in → (Set.univ.pi fun i ↦ Metric.ball (y i) (R'_k i)) ⊆ Q_w w ∧
        (Set.univ.pi fun i ↦ Metric.ball (y i) (R'_k i)) ⊆
          ⋃ α ∈ {α : ι | (n : ℝ) ≤ β α},
            Set.univ.pi fun i ↦ ⋃ y' ∈ R i α, Metric.ball y' (ρ (β α) ^ (a i + t i)) := by
    intro w
    by_cases hw : w ∈ P_in
    · obtain ⟨x, hxw, hxU⟩ := (Finset.mem_filter.mp hw).2
      rcases Set.mem_iUnion₂.mp hxU with ⟨α, ⟨hlα, hαu⟩, hxα⟩
      have hex : ∀ i, ∃ y_i ∈ R i α, x i ∈ Metric.ball y_i (R_k i) := fun i ↦ by
        have hxi : x i ∈ ⋃ y_i ∈ R i α, Metric.ball y_i (R_k i) := hxα i (Set.mem_univ i)
        let ⟨y_i, hy_i, hxy⟩ := Set.mem_iUnion₂.mp hxi
        exact ⟨y_i, hy_i, hxy⟩
      choose y hyR hxy using hex
      refine ⟨y, fun _ ↦ ⟨fun z hz i _ ↦ ?_, fun z hz ↦ Set.mem_iUnion₂.mpr ⟨α, hn_lk.trans hlα,
          fun i _ ↦ Set.mem_iUnion₂.mpr ⟨y i, hyR i, Metric.ball_subset_ball ?_
            (hz i (Set.mem_univ i))⟩⟩⟩⟩
      · dsimp only
        rw [ultrametric_ball_eq_of_nonempty_inter ⟨x i, hxw i (Set.mem_univ i), hxy i⟩]
        exact Metric.ball_subset_ball (hR'k_le i) (hz i (Set.mem_univ i))
      · exact Real.rpow_le_rpow hrk_pos.le
          (hρ_anti ((hl_pos k).trans_le hlα) ((hl_pos k).trans_le (hlα.trans hαu)) hαu)
          (by linarith [ha i, ht i])
    · exact ⟨v, fun h ↦ absurd h hw⟩
  choose y_w hy_w using hspec_w
  let Q'_w : (∀ i, X i) → Set (∀ i, X i) :=
    fun w ↦ Set.univ.pi fun i ↦ Metric.ball (y_w w i) (R'_k i)
  have hQ_meas : ∀ w, MeasurableSet (Q_w w) := fun w ↦
    (isOpen_set_pi Set.finite_univ fun i _ ↦ Metric.isOpen_ball).measurableSet
  have hQ_sum_ge : (c / 2) * (mProd (Metric.ball v δ_prev)).toReal ≤
      ∑ w ∈ P_in, (mProd (Q_w w)).toReal := by
    have hle1 : ENNReal.ofReal (c / 2) * mProd (Metric.ball v δ_prev) ≤
        ∑ w ∈ P_in, mProd (Q_w w) := by
      rw [← measure_biUnion_finset (hP_disj.subset hP_in_sub) fun w _ ↦ hQ_meas w]
      exact hk_meas.trans (measure_mono hU_inter_cov)
    have hle2 := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun w _ ↦
      measure_lt_top mProd _).ne hle1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_sum fun w _ ↦ measure_ne_top mProd _] at hle2
  have hQ_sum_le :
      ∑ w ∈ P_in, (mProd (Q_w w)).toReal ≤ (mProd (Metric.ball v δ_prev)).toReal := by
    have h1 : ∑ w ∈ P_in, mProd (Q_w w) ≤ mProd (Metric.ball v δ_prev) := by
      rw [← measure_biUnion_finset (hP_disj.subset hP_in_sub) fun w _ ↦ hQ_meas w]
      exact measure_mono (Set.iUnion₂_subset fun w hw ↦
        hP_cov ▸ Set.subset_iUnion₂ (s := fun w _ ↦ Q_w w) w (Finset.filter_subset _ _ hw))
    have h2 := ENNReal.toReal_mono (measure_ne_top mProd _) h1
    rwa [ENNReal.toReal_sum fun w _ ↦ measure_ne_top mProd _] at h2
  have hP_ne : P_in.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hpos := ENNReal.toReal_pos (pi_ball_measure_pos hd hreg hdiam v hδ_prev).ne'
      (measure_ne_top mProd _)
    rw [hemp, Finset.sum_empty] at hQ_sum_ge; nlinarith
  have hR'k_prod : (∏ i : Fin d, (R'_k i) ^ (δ i)) =
      r_k ^ t_sum * ∏ i : Fin d, (R_k i) ^ (δ i) := by
    simp only [R'_k, R_k, t_sum]
    calc ∏ i : Fin d, (r_k ^ (a i + t i)) ^ (δ i)
        = ∏ i : Fin d, (r_k ^ (t i * δ i) * (r_k ^ (a i)) ^ (δ i)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [← Real.rpow_mul hrk_pos.le, ← Real.rpow_mul hrk_pos.le, ← Real.rpow_add hrk_pos]
            congr 1; ring
      _ = r_k ^ (∑ i : Fin d, t i * δ i) * ∏ i : Fin d, (r_k ^ (a i)) ^ (δ i) := by
          rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos hrk_pos]
  have hQ'_le_Q : ∀ w ∈ P_in,
      (mProd (Q'_w w)).toReal ≤ (C_up / C_low) * r_k ^ t_sum * (mProd (Q_w w)).toReal :=
    fun w _ ↦ by
      have hup := pi_rect_toReal_le hreg (y_w w) hR'k_pos
      have hlow := pi_rect_le_toReal hreg w hRk_pos hRk_diam
      have hden_pos : 0 < C_low * ∏ i : Fin d, (R_k i) ^ (δ i) :=
        mul_pos hC_low (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hRk_pos i) _)
      calc (mProd (Q'_w w)).toReal
          ≤ C_up * (r_k ^ t_sum * ∏ i : Fin d, (R_k i) ^ (δ i)) := hR'k_prod ▸ hup
        _ = (C_up / C_low) * r_k ^ t_sum * (C_low * ∏ i : Fin d, (R_k i) ^ (δ i)) := by
            field_simp
        _ ≤ (C_up / C_low) * r_k ^ t_sum * (mProd (Q_w w)).toReal := by gcongr
  have hQ_le_Q' : ∀ w ∈ P_in,
      (C_low / C_up) * r_k ^ t_sum * (mProd (Q_w w)).toReal ≤ (mProd (Q'_w w)).toReal :=
    fun w _ ↦ by
      have hlow := pi_rect_le_toReal hreg (y_w w) hR'k_pos hR'k_diam
      have hup := pi_rect_toReal_le hreg w hRk_pos
      calc (C_low / C_up) * r_k ^ t_sum * (mProd (Q_w w)).toReal
          ≤ (C_low / C_up) * r_k ^ t_sum * (C_up * ∏ i : Fin d, (R_k i) ^ (δ i)) := by gcongr
        _ = C_low * (r_k ^ t_sum * ∏ i : Fin d, (R_k i) ^ (δ i)) := by field_simp
        _ ≤ (mProd (Q'_w w)).toReal := hR'k_prod ▸ hlow
  have hsum_Q'_le : ∑ w ∈ P_in, (mProd (Q'_w w)).toReal ≤
      η * (mProd (Metric.ball v δ_prev)).toReal :=
    ((Finset.sum_le_sum hQ'_le_Q).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul ht_η hQ_sum_le (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hη.le)
  have hsum_Q'_ge : (c / 2) * (C_low / C_up) * r_k ^ t_sum *
      (mProd (Metric.ball v δ_prev)).toReal ≤ ∑ w ∈ P_in, (mProd (Q'_w w)).toReal :=
    ((mul_le_mul_of_nonneg_left hQ_sum_ge (by positivity)).trans_eq' (by ring)).trans
      ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum hQ_le_Q'))
  refine ⟨k, P_in, y_w, hrk_pos, hrk_half, hRk_δ, hR'k_cap, hR'k_le, hR'k_pos, hP_ne,
    hP_disj.subset hP_in_sub,
    fun w hw ↦ hP_cov ▸ Set.subset_iUnion₂ (s := fun w _ ↦ Q_w w) w (hP_in_sub hw),
    fun w hw ↦ (hy_w w hw).1, fun w hw ↦ (hy_w w hw).2, hsum_Q'_le, hsum_Q'_ge, ?_⟩
  intro s hs y ρ_test hρ_test hρ_lt1 P_hit hP_hit hhit
  have hmB_pos : 0 < (mProd (Metric.ball v δ_prev)).toReal :=
    ENNReal.toReal_pos (pi_ball_measure_pos hd hreg hdiam v hδ_prev).ne' (measure_ne_top mProd _)
  have hden_pos : 0 < ∑ w' ∈ P_in, (mProd (Q'_w w')).toReal :=
    lt_of_lt_of_le (by positivity) hsum_Q'_ge
  rcases P_hit.eq_empty_or_nonempty with rfl | _
  · have hcoord_nn := piCoordConst_prod_nonneg m δ hreg
    simp only [Finset.sum_empty]; positivity
  let C_coord : Fin d → ℝ := piCoordConst m δ hreg
  have hC_ge1 : ∀ i, 1 ≤ C_coord i := one_le_piCoordConst m δ hreg
  have hC_pos : ∀ i, 0 < C_coord i := fun i ↦ lt_of_lt_of_le zero_lt_one (hC_ge1 i)
  let F_hit : ∀ i : Fin d, Finset (X i) := fun i ↦
    (F_coord i).filter fun z ↦ (Metric.ball z (R_k i) ∩ Metric.ball (y i) ρ_test).Nonempty
  have hP_hit_pi : P_hit ⊆ Fintype.piFinset F_hit := fun w hw ↦ by
    obtain ⟨x, hxQ', hxy⟩ := hhit w hw
    have hxQ := (hy_w w (hP_hit hw)).1 hxQ'
    rw [ball_pi_eq_univ_pi y hρ_test] at hxy
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mp (hP_in_sub (hP_hit hw)) i,
        ⟨x i, hxQ i (Set.mem_univ i), hxy i (Set.mem_univ i)⟩⟩
  have hcard_le : (P_hit.card : ℝ) ≤ ∏ i : Fin d, ((F_hit i).card : ℝ) := by
    have h1 := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hP_hit_pi)
    simpa [Fintype.card_piFinset] using h1
  have hn_bd : ∀ i, (ρ_test < R_k i → ((F_hit i).card : ℝ) ≤ 1) ∧
      (R_k i ≤ ρ_test → ((F_hit i).card : ℝ) ≤ C_coord i * (ρ_test / R_k i) ^ (δ i)) := by
    intro i; refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · have hsub1 : (F_hit i).card ≤ 1 := Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ by
        by_contra hne
        have hy1 : y i ∈ Metric.ball z₁ (R_k i) :=
          ultrametric_ball_subset_of_nonempty_inter hlt.le
            (Set.inter_comm _ _ ▸ (Finset.mem_filter.mp hz₁).2) (Metric.mem_ball_self hρ_test)
        have hy2 : y i ∈ Metric.ball z₂ (R_k i) :=
          ultrametric_ball_subset_of_nonempty_inter hlt.le
            (Set.inter_comm _ _ ▸ (Finset.mem_filter.mp hz₂).2) (Metric.mem_ball_self hρ_test)
        exact Set.disjoint_left.mp (hF_disj i (Finset.mem_filter.mp hz₁).1
          (Finset.mem_filter.mp hz₂).1 hne) hy1 hy2
      exact (Nat.cast_le (α := ℝ).mpr hsub1).trans_eq Nat.cast_one
    · let c₁i : ℝ := lowerAhlforsRegularConstant (δ i) (m i)
      let c₂i : ℝ := upperAhlforsRegularConstant (δ i) (m i)
      have hc₁i_pos : 0 < c₁i := lowerAhlforsRegularConstant_pos (δ i) (m i)
      have hsub_y : (⋃ z ∈ F_hit i, Metric.ball z (R_k i)) ⊆ Metric.ball (y i) ρ_test :=
        Set.iUnion₂_subset fun z hz ↦
          ultrametric_ball_subset_of_nonempty_inter hle (Finset.mem_filter.mp hz).2
      have hlow_z : ∀ z ∈ F_hit i,
          ENNReal.ofReal (c₁i * (2 : ℝ) ^ (-δ i) * (R_k i) ^ (δ i)) ≤
            m i (Metric.ball z (R_k i)) :=
        fun z _ ↦ by
          have hr2_pos : 0 < R_k i / 2 := half_pos (hRk_pos i)
          have hlow := (isLowerAhlforsRegularWith_lowerAhlforsRegularConstant (δ i) (m i)).2 z
            hr2_pos
            ((ENNReal.ofReal_le_ofReal (half_le_self (hRk_pos i).le)).trans_lt (hRk_diam i))
          have halg : c₁i * (2 : ℝ) ^ (-δ i) * (R_k i) ^ (δ i) = c₁i * (R_k i / 2) ^ (δ i) := by
            rw [Real.div_rpow (hRk_pos i).le zero_le_two, Real.rpow_neg zero_le_two,
              div_eq_mul_inv]; ring
          rw [halg, ENNReal.ofReal_mul hc₁i_pos.le, ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_rpow_of_pos hr2_pos]
          exact hlow.trans
            (measure_mono (Metric.closedBall_subset_ball (half_lt_self (hRk_pos i))))
      have hmeas_F : (F_hit i).card • ENNReal.ofReal (c₁i * (2 : ℝ) ^ (-δ i) * (R_k i) ^ (δ i)) ≤
          m i (Metric.ball (y i) ρ_test) := by
        calc (F_hit i).card • ENNReal.ofReal (c₁i * (2 : ℝ) ^ (-δ i) * (R_k i) ^ (δ i))
            = ∑ _z ∈ F_hit i, ENNReal.ofReal (c₁i * (2 : ℝ) ^ (-δ i) * (R_k i) ^ (δ i)) := by
              rw [Finset.sum_const]
          _ ≤ ∑ z ∈ F_hit i, m i (Metric.ball z (R_k i)) := Finset.sum_le_sum hlow_z
          _ = m i (⋃ z ∈ F_hit i, Metric.ball z (R_k i)) :=
              (measure_biUnion_finset (hF_disj i |>.subset (Finset.filter_subset _ _))
                fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
          _ ≤ m i (Metric.ball (y i) ρ_test) := measure_mono hsub_y
      have hreal := ENNReal.toReal_mono (measure_ne_top (m i) _) hmeas_F
      rw [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at hreal
      have hreal' := hreal.trans (coord_ball_toReal_le (hδ i) (hreg i) (y i) hρ_test)
      have hden_i : 0 < c₁i * (2 : ℝ) ^ (-δ i) * (R_k i) ^ (δ i) := by positivity
      calc ((F_hit i).card : ℝ)
          ≤ c₂i * ρ_test ^ (δ i) / (c₁i * (2 : ℝ) ^ (-δ i) * (R_k i) ^ (δ i)) :=
            (le_div_iff₀ hden_i).mpr hreal'
        _ = (c₂i * (2 : ℝ) ^ (δ i) / c₁i) * (ρ_test / R_k i) ^ (δ i) := by
            rw [Real.div_rpow hρ_test.le (hRk_pos i).le, Real.rpow_neg zero_le_two]
            have h2d : (2 : ℝ) ^ (δ i) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
            have hc1ne : c₁i ≠ 0 := hc₁i_pos.ne'
            have hrne : (R_k i) ^ (δ i) ≠ 0 := (Real.rpow_pos_of_pos (hRk_pos i) _).ne'
            field_simp
        _ ≤ C_coord i * (ρ_test / R_k i) ^ (δ i) := by
            gcongr; dsimp only [C_coord]; rw [piCoordConst_apply]; exact le_max_right _ _
  let g_frac : Fin d → ℝ := fun i ↦
    if ρ_test ≤ R'_k i then min 1 (C_coord i * (ρ_test / R'_k i) ^ (δ i)) else 1
  have hg_nn : ∀ i, 0 ≤ g_frac i := fun i ↦ by
    dsimp only [g_frac]
    split_ifs
    · exact le_min zero_le_one (mul_nonneg (hC_pos i).le (by positivity))
    · exact zero_le_one
  have hg_le1 : ∀ i, g_frac i ≤ 1 := fun i ↦ by
    dsimp only [g_frac]
    split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hg_bd : ∀ i, ρ_test ≤ R'_k i → g_frac i ≤ C_coord i * (ρ_test / R'_k i) ^ (δ i) :=
    fun i hle ↦ by simp only [g_frac, hle, ↓reduceIte, min_le_right]
  have hhit_meas : ∀ w ∈ P_hit, (mProd (Q'_w w ∩ Metric.ball y ρ_test)).toReal ≤
      C_up * (∏ i : Fin d, (R'_k i) ^ (δ i)) * ∏ i : Fin d, g_frac i := by
    intro w hw
    have hinter_eq : Q'_w w ∩ Metric.ball y ρ_test =
        Set.univ.pi fun i ↦ Metric.ball (y_w w i) (R'_k i) ∩ Metric.ball (y i) ρ_test := by
      rw [ball_pi_eq_univ_pi y hρ_test]; ext z
      simp only [Q'_w, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact forall_and.symm
    rw [hinter_eq, show mProd (Set.univ.pi fun i ↦ Metric.ball (y_w w i) (R'_k i) ∩
        Metric.ball (y i) ρ_test) = ∏ i : Fin d, m i (Metric.ball (y_w w i) (R'_k i) ∩
        Metric.ball (y i) ρ_test) from Measure.pi_pi _ _, ENNReal.toReal_prod]
    have hcoord_le : ∀ i : Fin d,
        (m i (Metric.ball (y_w w i) (R'_k i) ∩ Metric.ball (y i) ρ_test)).toReal ≤
          (upperAhlforsRegularConstant (δ i) (m i) : ℝ) * (R'_k i) ^ (δ i) * g_frac i := by
      intro i
      by_cases hle : ρ_test ≤ R'_k i
      · obtain ⟨x, hxQ', hxy⟩ := hhit w hw
        rw [ball_pi_eq_univ_pi y hρ_test] at hxy
        have hsub : Metric.ball (y i) ρ_test ⊆ Metric.ball (y_w w i) (R'_k i) :=
          ultrametric_ball_subset_of_nonempty_inter hle
            ⟨x i, hxy i (Set.mem_univ i), hxQ' i (Set.mem_univ i)⟩
        rw [Set.inter_eq_right.mpr hsub]
        have h1 : (m i (Metric.ball (y i) ρ_test)).toReal ≤
            (upperAhlforsRegularConstant (δ i) (m i) : ℝ) * (R'_k i) ^ (δ i) * 1 := by
          rw [mul_one]
          exact (ENNReal.toReal_mono (measure_ne_top (m i) _) (measure_mono hsub)).trans
            (coord_ball_toReal_le (hδ i) (hreg i) (y_w w i) (hR'k_pos i))
        have h2 : (m i (Metric.ball (y i) ρ_test)).toReal ≤
            (upperAhlforsRegularConstant (δ i) (m i) : ℝ) * (R'_k i) ^ (δ i) *
              (C_coord i * (ρ_test / R'_k i) ^ (δ i)) := by
          have hC_ge := two_rpow_le_piCoordConst hδ hreg i (y_w w i) (hR'k_pos i) (hR'k_diam i)
          have h2ge : 1 ≤ (2 : ℝ) ^ (δ i) := Real.one_le_rpow one_le_two (hδ i).le
          have hr_ne : (R'_k i) ^ (δ i) ≠ 0 := (Real.rpow_pos_of_pos (hR'k_pos i) _).ne'
          calc (m i (Metric.ball (y i) ρ_test)).toReal
              ≤ (upperAhlforsRegularConstant (δ i) (m i) : ℝ) * ρ_test ^ (δ i) :=
                coord_ball_toReal_le (hδ i) (hreg i) (y i) hρ_test
            _ = (upperAhlforsRegularConstant (δ i) (m i) : ℝ) * (R'_k i) ^ (δ i) *
                  (1 * (ρ_test / R'_k i) ^ (δ i)) := by
                rw [Real.div_rpow hρ_test.le (hR'k_pos i).le]; field_simp
            _ ≤ (upperAhlforsRegularConstant (δ i) (m i) : ℝ) * (R'_k i) ^ (δ i) *
                  (C_coord i * (ρ_test / R'_k i) ^ (δ i)) := by gcongr; exact h2ge.trans hC_ge
        simp only [g_frac, hle, ↓reduceIte]
        rw [mul_min_of_nonneg _ _ (mul_nonneg
          (upperAhlforsRegularConstant (δ i) (m i)).coe_nonneg
          (Real.rpow_nonneg (hR'k_pos i).le _))]
        exact le_min h1 h2
      · simp only [g_frac, hle, ↓reduceIte, mul_one]
        exact (ENNReal.toReal_mono (measure_ne_top (m i) _)
          (measure_mono Set.inter_subset_left)).trans
          (coord_ball_toReal_le (hδ i) (hreg i) (y_w w i) (hR'k_pos i))
    calc ∏ i : Fin d, (m i (Metric.ball (y_w w i) (R'_k i) ∩ Metric.ball (y i) ρ_test)).toReal
        ≤ ∏ i : Fin d, ((upperAhlforsRegularConstant (δ i) (m i) : ℝ) *
            (R'_k i) ^ (δ i) * g_frac i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ hcoord_le i)
      _ = C_up * (∏ i : Fin d, (R'_k i) ^ (δ i)) * ∏ i : Fin d, g_frac i := by
          simp_rw [Finset.prod_mul_distrib, C_up, piUpConst_def]
  have hg_prod_nn : 0 ≤ ∏ i : Fin d, g_frac i := Finset.prod_nonneg fun i _ ↦ hg_nn i
  have hcount := weightedWangWu_coord_count_bound hδ ha ht hs hrk_pos (by linarith) hρ_test hρ_lt1
    hC_ge1 (fun _ ↦ Nat.cast_nonneg _) hg_nn hg_le1 hn_bd hg_bd
  calc ∑ w ∈ P_hit, (mProd (Q'_w w ∩ Metric.ball y ρ_test)).toReal /
        (∑ w' ∈ P_in, (mProd (Q'_w w')).toReal)
      ≤ ∑ _w ∈ P_hit, (C_up * (∏ i : Fin d, (R'_k i) ^ (δ i)) * ∏ i : Fin d, g_frac i) /
          (∑ w' ∈ P_in, (mProd (Q'_w w')).toReal) :=
        Finset.sum_le_sum fun w hw ↦ div_le_div_of_nonneg_right (hhit_meas w hw) hden_pos.le
    _ = ((P_hit.card : ℝ) * C_up * (r_k ^ t_sum * ∏ i : Fin d, r_k ^ (a i * δ i)) *
          ∏ i : Fin d, g_frac i) / (∑ w' ∈ P_in, (mProd (Q'_w w')).toReal) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]; congr 1
        simp_rw [R'_k] at hR'k_prod
        rw [hR'k_prod, show (∏ i : Fin d, (R_k i) ^ (δ i)) = ∏ i : Fin d, r_k ^ (a i * δ i) from
          Finset.prod_congr rfl fun i _ ↦ (Real.rpow_mul hrk_pos.le _ _).symm]; ring
    _ ≤ ((P_hit.card : ℝ) * C_up * (r_k ^ t_sum * ∏ i : Fin d, r_k ^ (a i * δ i)) *
          ∏ i : Fin d, g_frac i) /
          ((c / 2) * (C_low / C_up) * r_k ^ t_sum * (mProd (Metric.ball v δ_prev)).toReal) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsum_Q'_ge
    _ = (C_up ^ 2 / (C_low * (c / 2))) *
          ((P_hit.card : ℝ) * (∏ i : Fin d, r_k ^ (a i * δ i)) * ∏ i : Fin d, g_frac i) /
          (mProd (Metric.ball v δ_prev)).toReal := by
        have h1 : r_k ^ t_sum ≠ 0 := (Real.rpow_pos_of_pos hrk_pos _).ne'
        have h2 : C_up ≠ 0 := hC_up.ne'
        have h3 : C_low ≠ 0 := hC_low.ne'
        have h4 : c ≠ 0 := hc.ne'
        field_simp
    _ ≤ (C_up ^ 2 / (C_low * (c / 2))) *
          ((∏ i : Fin d, ((F_hit i).card : ℝ)) * (∏ i : Fin d, r_k ^ (a i * δ i)) *
            ∏ i : Fin d, g_frac i) / (mProd (Metric.ball v δ_prev)).toReal := by gcongr
    _ ≤ (C_up ^ 2 / (C_low * (c / 2))) * ((∏ i : Fin d, C_coord i) * ρ_test ^ s) /
          (mProd (Metric.ball v δ_prev)).toReal := by gcongr
    _ = (C_up ^ 2 / (C_low * (c / 2))) * (∏ i : Fin d, C_coord i) * ρ_test ^ s /
          (mProd (Metric.ball v δ_prev)).toReal := by ring

/-- One global scale-advancement round across an open cover `P_curr` of balls of radius
`δ_curr` inside `Metric.ball c_root (r_L / 2)`: produces a smaller common scale `δ_next < δ_curr`,
a refined unallocated cover `P_next`, and a pairwise `2 * b.2.1`-disjoint child ball list `rc` of
total weight `w / T` whose overlap weight inside `Metric.ball y ρ_test` obeys both the
coarse-scale (`δ_curr ≤ ρ_test`) and fine-scale (`ρ_test < δ_curr`) bounds. -/
theorem ultrametric_round_advance {d : ℕ} (hd : 1 ≤ d) {X : Fin d → Type u} {ι : Type v}
    [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {m : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (m i)] {δ a t : Fin d → ℝ} (hδ : ∀ i, 0 < δ i)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (hdiam : ∀ i, 0 < Metric.ediam (Set.univ : Set (X i))) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, 0 ≤ t i) (ht_pos : ∃ i, 0 < t i) {s : ℝ} (hs : s ≤ weightedWangWuDim δ a t)
    (hs_lt : s < ∑ i : Fin d, δ i) {R : ∀ i : Fin d, ι → Set (X i)} {β : ι → ℝ}
    {l u : ℕ → ℝ} {ρ : ℝ → ℝ} (hl_pos : ∀ k : ℕ, 0 < l k) (hl_le : ∀ k, l k ≤ u k)
    (hl_tend : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hρ_pos : ∀ r, 0 < r → 0 < ρ r) (hρ_anti : AntitoneOn ρ (Set.Ioi 0))
    (hρ_tend : Filter.Tendsto ρ Filter.atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ (x : ∀ i, X i) {r : ℝ}, 0 < r → ENNReal.ofReal c * Measure.pi m (Metric.ball x r) ≤
      Filter.limsup (fun k : ℕ ↦ Measure.pi m (Metric.ball x r ∩
        ⋃ α ∈ {α : ι | l k ≤ β α ∧ β α ≤ u k},
          Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (u k) ^ (a i)))) Filter.atTop)
    {c_root : ∀ i, X i} {r_L A w : ℝ} (hr_L : 0 < r_L) (hA : 0 < A) (hw : 0 < w)
    {n T m_step : ℕ} (hT : 1 ≤ T) (hm : m_step < T)
    (hA_T : 2 * w / (T : ℝ) ≤ A * (Measure.pi m (Metric.ball c_root (r_L / 2))).toReal)
    (δ_curr : ℝ) (hδ_curr : 0 < δ_curr) (hδ_le : δ_curr ≤ r_L / 2)
    (P_curr : Finset (∀ i, X i))
    (hP_sub : ∀ v ∈ P_curr, Metric.ball v δ_curr ⊆ Metric.ball c_root (r_L / 2))
    (hP_disj : (P_curr : Set (∀ i, X i)).PairwiseDisjoint fun v ↦ Metric.ball v δ_curr)
    (hP_meas :
      (1 - (m_step : ℝ) / (2 * T)) * (Measure.pi m (Metric.ball c_root (r_L / 2))).toReal ≤
        ∑ v ∈ P_curr, (Measure.pi m (Metric.ball v δ_curr)).toReal) :
    ∃ (δ_next : ℝ) (P_next : Finset (∀ i, X i)) (rc : List ((∀ i, X i) × ℝ × ℝ)),
      0 < δ_next ∧ δ_next < δ_curr ∧ δ_next ≤ r_L / 2 ∧ rc ≠ [] ∧
      (∀ b ∈ rc, b.2.1 = δ_next / 2 ∧ 0 < b.2.2 ∧ b.2.2 ≤ A * b.2.1 ^ s ∧
        Metric.closedBall b.1 b.2.1 ⊆ (⋃ v ∈ P_curr, Metric.ball v δ_curr) ∧
        Metric.ball b.1 (2 * b.2.1) ⊆ (⋃ v ∈ P_curr, Metric.ball v δ_curr) ∧
        Metric.closedBall b.1 b.2.1 ⊆ ⋃ α ∈ {α : ι | (n : ℝ) ≤ β α},
          Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (β α) ^ (a i + t i))) ∧
      rc.Pairwise (fun b₁ b₂ ↦
        Disjoint (Metric.ball b₁.1 (2 * b₁.2.1)) (Metric.ball b₂.1 (2 * b₂.2.1))) ∧
      (∀ b ∈ rc, Disjoint (Metric.ball b.1 (2 * b.2.1)) (⋃ v ∈ P_next, Metric.ball v δ_next)) ∧
      (rc.map (·.2.2)).sum = w / (T : ℝ) ∧
      (∀ v ∈ P_next, Metric.ball v δ_next ⊆ Metric.ball c_root (r_L / 2)) ∧
      ((⋃ v ∈ P_next, Metric.ball v δ_next) ⊆ ⋃ v ∈ P_curr, Metric.ball v δ_curr) ∧
      (P_next : Set (∀ i, X i)).PairwiseDisjoint (fun v ↦ Metric.ball v δ_next) ∧
      ((1 - ((m_step + 1 : ℕ) : ℝ) / (2 * T)) *
          (Measure.pi m (Metric.ball c_root (r_L / 2))).toReal ≤
        ∑ v ∈ P_next, (Measure.pi m (Metric.ball v δ_next)).toReal) ∧
      (∀ (y : ∀ i, X i) {ρ_test : ℝ} (S : List ((∀ i, X i) × ℝ × ℝ)),
        0 < ρ_test → ρ_test < 1 → S.Sublist rc →
        (∀ b ∈ S, 2 * b.2.1 < ρ_test ∧
          (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ_test).Nonempty) →
        (δ_curr ≤ ρ_test → (S.map (·.2.2)).sum ≤
          (2 * w / (T : ℝ)) * piUpConst m δ hreg * ρ_test ^ (∑ i : Fin d, δ i) /
            (Measure.pi m (Metric.ball c_root (r_L / 2))).toReal) ∧
        (ρ_test < δ_curr → (S.map (·.2.2)).sum ≤
          A * ((piUpConst m δ hreg) ^ 2 / (piLowConst m δ hreg * (c / 2))) *
            (∏ i : Fin d, piCoordConst m δ hreg i) * ρ_test ^ s)) := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hcoord_nn : 0 ≤ ∏ i : Fin d, piCoordConst m δ hreg i := piCoordConst_prod_nonneg m δ hreg
  let mProd : Measure (∀ i, X i) := Measure.pi m
  let B₀ : Set (∀ i, X i) := Metric.ball c_root (r_L / 2)
  have hmB₀_pos : 0 < (mProd B₀).toReal :=
    ENNReal.toReal_pos (pi_ball_measure_pos hd hreg hdiam c_root (half_pos hr_L)).ne'
      (measure_ne_top mProd _)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hm_frac : (1 : ℝ) / 2 < 1 - (m_step : ℝ) / (2 * T) := by
    have h1 : (m_step : ℝ) + 1 ≤ T := by exact_mod_cast hm
    have : (m_step : ℝ) / (2 * T) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  have hP_ne : P_curr.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hP_meas; nlinarith
  let C_low := piLowConst m δ hreg
  let C_up := piUpConst m δ hreg
  have hC_low : 0 < C_low := piLowConst_pos m δ hreg
  have hC_up : 0 < C_up := piUpConst_pos m δ hreg
  let D : ℝ := ∑ i : Fin d, δ i
  have hD_sub_pos : 0 < D - s := sub_pos.mpr hs_lt
  have hstep : ∀ v : ∀ i, X i, ∃ (k : ℕ) (P_in : Finset (∀ i, X i))
      (y_w : (∀ i, X i) → (∀ i, X i)), _ := fun v ↦
    ultrametric_single_ball_step hd hδ hreg hdiam ha ht ht_pos hl_pos hl_le hl_tend hρ_pos hρ_anti
      hρ_tend hc hubiq n v hδ_curr (half_pos hr_L) (div_pos one_pos (mul_pos two_pos hT_pos))
  choose k_v P_in_v y_v hspec_v using hstep
  let r_k_v : (∀ i, X i) → ℝ := fun v ↦ ρ (u (k_v v))
  let R'_v : (∀ i, X i) → Fin d → ℝ := fun v i ↦ (r_k_v v) ^ (a i + t i)
  let Q_v : (∀ i, X i) → (∀ i, X i) → Set (∀ i, X i) :=
    fun v w ↦ Set.univ.pi fun i ↦ Metric.ball (w i) ((r_k_v v) ^ (a i))
  let Q'_v : (∀ i, X i) → (∀ i, X i) → Set (∀ i, X i) :=
    fun v w ↦ Set.univ.pi fun i ↦ Metric.ball (y_v v w i) (R'_v v i)
  let t_sum : ℝ := ∑ i : Fin d, t i * δ i
  let K_w_v : (∀ i, X i) → ℝ := fun v ↦
    ((2 : ℝ) ^ s * C_up / ((c / 2) * (C_low / C_up) * (r_k_v v) ^ t_sum)) ^ (1 / (D - s))
  have hK_pos : ∀ v, 0 < K_w_v v := fun v ↦ by
    have hrk := (hspec_v v).1
    exact Real.rpow_pos_of_pos (div_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two s) hC_up)
      (mul_pos (mul_pos (half_pos hc) (div_pos hC_low hC_up))
        (Real.rpow_pos_of_pos hrk _))) _
  let min_R' : ℝ := P_curr.inf' hP_ne fun v ↦ Finset.univ.inf' Finset.univ_nonempty (R'_v v)
  have hmin_R' : 0 < min_R' := (Finset.lt_inf'_iff hP_ne).mpr fun v _ ↦
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hspec_v v).2.2.2.2.2.1 i
  let min_K : ℝ := P_curr.inf' hP_ne fun v ↦ (K_w_v v)⁻¹
  have hmin_K : 0 < min_K := (Finset.lt_inf'_iff hP_ne).mpr fun v _ ↦ inv_pos.mpr (hK_pos v)
  let δ_next : ℝ := min (δ_curr / 2) (min min_R' min_K)
  have hδ_next_pos : 0 < δ_next := lt_min (half_pos hδ_curr) (lt_min hmin_R' hmin_K)
  have hδ_next_lt : δ_next < δ_curr := (min_le_left _ _).trans_lt (half_lt_self hδ_curr)
  have hδ_next_le_rL : δ_next ≤ r_L / 2 := hδ_next_lt.le.trans hδ_le
  have hδ_next_R' : ∀ v ∈ P_curr, ∀ i : Fin d, δ_next ≤ R'_v v i := fun v hv i ↦
    (min_le_right _ _).trans ((min_le_left _ _).trans
      ((Finset.inf'_le (fun v ↦ Finset.univ.inf' Finset.univ_nonempty (R'_v v)) hv).trans
        (Finset.inf'_le (R'_v v) (Finset.mem_univ i))))
  have hδ_next_K : ∀ v ∈ P_curr, δ_next ≤ (K_w_v v)⁻¹ := fun v hv ↦
    (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ hv))
  obtain ⟨U_next, hU_disj, hU_cov⟩ :=
    exists_ultrametric_rect_partition (X := X) (r := fun _ ↦ δ_next) (fun _ ↦ hδ_next_pos)
  have hU_cov_ball : (⋃ z ∈ U_next, Metric.ball z δ_next) = Set.univ := by
    simpa [ball_pi_eq_univ_pi _ hδ_next_pos] using hU_cov
  have hU_disj_ball :
      (U_next : Set (∀ i, X i)).PairwiseDisjoint (fun z ↦ Metric.ball z δ_next) := by
    intro z₁ hz₁ z₂ hz₂ hne
    simpa [ball_pi_eq_univ_pi _ hδ_next_pos] using hU_disj hz₁ hz₂ hne
  let S_curr : ℝ := ∑ v ∈ P_curr, (mProd (Metric.ball v δ_curr)).toReal
  have hS_curr_ge : (1 / 2) * (mProd B₀).toReal ≤ S_curr :=
    (mul_le_mul_of_nonneg_right hm_frac.le hmB₀_pos.le).trans hP_meas
  have hS_curr_le : S_curr ≤ (mProd B₀).toReal := by
    have h1 : ∑ v ∈ P_curr, mProd (Metric.ball v δ_curr) ≤ mProd B₀ := by
      rw [← measure_biUnion_finset hP_disj fun _ _ ↦ Metric.isOpen_ball.measurableSet]
      exact measure_mono (Set.iUnion₂_subset hP_sub)
    have h2 := ENNReal.toReal_mono (measure_ne_top mProd _) h1
    rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top mProd _] at h2
  have hS_curr_pos : 0 < S_curr := lt_of_lt_of_le (by positivity) hS_curr_ge
  let w_v : (∀ i, X i) → ℝ := fun v ↦
    (w / (T : ℝ)) * (mProd (Metric.ball v δ_curr)).toReal / S_curr
  have hw_v_le_A : ∀ v, w_v v ≤ A * (mProd (Metric.ball v δ_curr)).toReal := fun v ↦ by
    have h2 : (w / (T : ℝ)) / S_curr ≤ A := by
      rw [div_le_iff₀ hS_curr_pos]
      calc w / (T : ℝ) = (2 * w / (T : ℝ)) / 2 := by ring
        _ ≤ (A * (mProd B₀).toReal) / 2 := div_le_div_of_nonneg_right hA_T zero_le_two
        _ = A * ((1 / 2) * (mProd B₀).toReal) := by ring
        _ ≤ A * S_curr := mul_le_mul_of_nonneg_left hS_curr_ge hA.le
    calc w_v v = ((w / (T : ℝ)) / S_curr) * (mProd (Metric.ball v δ_curr)).toReal := by ring
      _ ≤ A * (mProd (Metric.ball v δ_curr)).toReal :=
          mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg
  let G_vw : (∀ i, X i) → (∀ i, X i) → Finset (∀ i, X i) :=
    fun v w' ↦ U_next.filter fun z ↦ z ∈ Q'_v v w'
  have hG_eq : ∀ v ∈ P_curr, ∀ w' ∈ P_in_v v,
      (⋃ z ∈ G_vw v w', Metric.ball z δ_next) = Q'_v v w' := fun v hv w' hw' ↦ by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun z hz x hx i _ ↦ ?_) fun x hx ↦ ?_
    · rw [ball_pi_eq_univ_pi z hδ_next_pos] at hx
      exact ultrametric_ball_subset_of_nonempty_inter (hδ_next_R' v hv i)
        ⟨z i, Metric.mem_ball_self hδ_next_pos, (Finset.mem_filter.mp hz).2 i (Set.mem_univ i)⟩
        (hx i (Set.mem_univ i))
    · have hxU : x ∈ ⋃ z ∈ U_next, Metric.ball z δ_next := hU_cov_ball ▸ Set.mem_univ x
      rcases Set.mem_iUnion₂.mp hxU with ⟨z, hzU, hxz⟩
      have hzQ : z ∈ Q'_v v w' := fun i _ ↦ by
        rw [ball_pi_eq_univ_pi z hδ_next_pos] at hxz
        exact ultrametric_ball_subset_of_nonempty_inter (hδ_next_R' v hv i)
          ⟨x i, hxz i (Set.mem_univ i), hx i (Set.mem_univ i)⟩ (Metric.mem_ball_self hδ_next_pos)
      exact Set.mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hzU, hzQ⟩, hxz⟩
  have hG_ball_sub_Q' : ∀ v ∈ P_curr, ∀ w' ∈ P_in_v v, ∀ z ∈ G_vw v w',
      Metric.ball z δ_next ⊆ Q'_v v w' := fun v hv w' hw' z hz ↦
    (hG_eq v hv w' hw') ▸ Set.subset_iUnion₂ (s := fun z _ ↦ Metric.ball z δ_next) z hz
  have hQ'_sub_ball : ∀ v, ∀ w' ∈ P_in_v v, Q'_v v w' ⊆ Metric.ball v δ_curr :=
    fun v w' hw' ↦ ((hspec_v v).2.2.2.2.2.2.2.2.2.1 w' hw').trans
      ((hspec_v v).2.2.2.2.2.2.2.2.1 w' hw')
  have hG_sub_ball : ∀ v ∈ P_curr, ∀ w' ∈ P_in_v v, ∀ z ∈ G_vw v w',
      Metric.ball z δ_next ⊆ Metric.ball v δ_curr := fun v hv w' hw' z hz ↦
    (hG_ball_sub_Q' v hv w' hw' z hz).trans (hQ'_sub_ball v w' hw')
  let denom_v : (∀ i, X i) → ℝ := fun v ↦ ∑ w' ∈ P_in_v v, (mProd (Q'_v v w')).toReal
  have hdenom_pos : ∀ v, 0 < denom_v v := fun v ↦ by
    have hlow := (hspec_v v).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hball_pos : 0 < (mProd (Metric.ball v δ_curr)).toReal :=
      ENNReal.toReal_pos (pi_ball_measure_pos hd hreg hdiam v hδ_curr).ne'
        (measure_ne_top mProd _)
    have hrk := (hspec_v v).1
    exact lt_of_lt_of_le (by positivity) hlow
  let w_child : (∀ i, X i) → (∀ i, X i) → ℝ :=
    fun v z ↦ w_v v * (mProd (Metric.ball z δ_next)).toReal / denom_v v
  let rc_v : (∀ i, X i) → List ((∀ i, X i) × ℝ × ℝ) := fun v ↦
    (P_in_v v).toList.flatMap fun w' ↦
      (G_vw v w').toList.map fun z ↦ (z, δ_next / 2, w_child v z)
  let rc : List ((∀ i, X i) × ℝ × ℝ) := P_curr.toList.flatMap rc_v
  have hG_ne : ∀ v ∈ P_curr, ∀ w' ∈ P_in_v v, (G_vw v w').Nonempty := fun v hv w' hw' ↦ by
    have hy_in : y_v v w' ∈ Q'_v v w' :=
      fun i _ ↦ Metric.mem_ball_self ((hspec_v v).2.2.2.2.2.1 i)
    rw [← hG_eq v hv w' hw'] at hy_in
    exact let ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp hy_in; ⟨z, hz⟩
  have hrc_ne : rc ≠ [] := by
    obtain ⟨v₀, hv₀⟩ := hP_ne
    obtain ⟨w₀, hw₀⟩ := (hspec_v v₀).2.2.2.2.2.2.1
    obtain ⟨z₀, hz₀⟩ := hG_ne v₀ hv₀ w₀ hw₀
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨v₀, Finset.mem_toList.mpr hv₀,
      List.mem_flatMap.mpr ⟨w₀, Finset.mem_toList.mpr hw₀,
        List.mem_map.mpr ⟨z₀, Finset.mem_toList.mpr hz₀, rfl⟩⟩⟩)
  have hrc_mem_iff : ∀ b, b ∈ rc ↔ ∃ v ∈ P_curr, ∃ w' ∈ P_in_v v, ∃ z ∈ G_vw v w',
      b = (z, δ_next / 2, w_child v z) := fun b ↦ by
    simp only [rc, rc_v, List.mem_flatMap, List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨v, hv, w', hw', z, hz, h⟩ ↦ ⟨v, hv, w', hw', z, hz, h.symm⟩,
      fun ⟨v, hv, w', hw', z, hz, h⟩ ↦ ⟨v, hv, w', hw', z, hz, h.symm⟩⟩
  have hG_sum : ∀ v ∈ P_curr, ∀ w' ∈ P_in_v v,
      ∑ z ∈ G_vw v w', (mProd (Metric.ball z δ_next)).toReal = (mProd (Q'_v v w')).toReal :=
    fun v hv w' hw' ↦ by
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top mProd _,
        ← measure_biUnion_finset (hU_disj_ball.subset (Finset.filter_subset _ _))
          fun _ _ ↦ Metric.isOpen_ball.measurableSet, hG_eq v hv w' hw']
  have hchild_sum_v : ∀ v ∈ P_curr,
      ∑ w' ∈ P_in_v v, ∑ z ∈ G_vw v w', w_child v z = w_v v := fun v hv ↦ by
    have hc_sum : ∑ w' ∈ P_in_v v, ∑ z ∈ G_vw v w', w_child v z =
        ∑ w' ∈ P_in_v v, w_v v * ((mProd (Q'_v v w')).toReal / denom_v v) :=
      Finset.sum_congr rfl fun w' hw' ↦ by
        simp only [w_child, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hG_sum v hv w' hw']
    rw [hc_sum, ← Finset.mul_sum, ← Finset.sum_div, div_self (hdenom_pos v).ne', mul_one]
  have hrc_sum : (rc.map (·.2.2)).sum = w / (T : ℝ) := by
    rw [list_sum_flatMap, finset_sum_toList]
    have hstep_v : ∀ v ∈ P_curr, ((rc_v v).map (·.2.2)).sum = w_v v := fun v hv ↦ by
      simp only [rc_v, list_sum_flatMap, List.map_map, Function.comp_def, finset_sum_toList]
      exact hchild_sum_v v hv
    rw [Finset.sum_congr rfl hstep_v]
    simp only [w_v, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
    rw [show ∑ x ∈ P_curr, (mProd (Metric.ball x δ_curr)).toReal = S_curr from rfl,
      div_self hS_curr_pos.ne', mul_one]
  have hrc_prop : ∀ b ∈ rc, b.2.1 = δ_next / 2 ∧ 0 < b.2.2 ∧ b.2.2 ≤ A * b.2.1 ^ s ∧
      Metric.closedBall b.1 b.2.1 ⊆ (⋃ v ∈ P_curr, Metric.ball v δ_curr) ∧
      Metric.ball b.1 (2 * b.2.1) ⊆ (⋃ v ∈ P_curr, Metric.ball v δ_curr) ∧
      Metric.closedBall b.1 b.2.1 ⊆ ⋃ α ∈ {α : ι | (n : ℝ) ≤ β α},
        Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (β α) ^ (a i + t i)) := by
    intro b hb
    obtain ⟨v, hv, w', hw', z, hz, rfl⟩ := (hrc_mem_iff b).mp hb
    have hball_Q' := hG_ball_sub_Q' v hv w' hw' z hz
    have hcb_ball : Metric.closedBall z (δ_next / 2) ⊆ Metric.ball z δ_next :=
      Metric.closedBall_subset_ball (half_lt_self hδ_next_pos)
    have hz_pos : 0 < (mProd (Metric.ball z δ_next)).toReal :=
      ENNReal.toReal_pos (pi_ball_measure_pos hd hreg hdiam z hδ_next_pos).ne'
        (measure_ne_top mProd _)
    have hball_v_pos : 0 < (mProd (Metric.ball v δ_curr)).toReal :=
      ENNReal.toReal_pos (pi_ball_measure_pos hd hreg hdiam v hδ_curr).ne'
        (measure_ne_top mProd _)
    have hw_v_pos : 0 < w_v v :=
      div_pos (mul_pos (div_pos hw hT_pos) hball_v_pos) hS_curr_pos
    have hw_le_b : w_child v z ≤ A * (δ_next / 2) ^ s := by
      have hz_up := pi_ball_toReal_le hreg z hδ_next_pos
      have hden_ge : (c / 2) * (C_low / C_up) * (r_k_v v) ^ t_sum *
          (mProd (Metric.ball v δ_curr)).toReal ≤ denom_v v :=
        (hspec_v v).2.2.2.2.2.2.2.2.2.2.2.2.1
      have hfactor_pos : 0 < (c / 2) * (C_low / C_up) * (r_k_v v) ^ t_sum :=
        mul_pos (mul_pos (half_pos hc) (div_pos hC_low hC_up))
          (Real.rpow_pos_of_pos (hspec_v v).1 _)
      have hK_le : ((2 : ℝ) ^ s * C_up / ((c / 2) * (C_low / C_up) * (r_k_v v) ^ t_sum)) *
          δ_next ^ (D - s) ≤ 1 := by
        have h1 : δ_next ^ (D - s) ≤ ((K_w_v v)⁻¹) ^ (D - s) :=
          Real.rpow_le_rpow hδ_next_pos.le (hδ_next_K v hv) hD_sub_pos.le
        have h2 : ((K_w_v v)⁻¹) ^ (D - s) =
            ((2 : ℝ) ^ s * C_up / ((c / 2) * (C_low / C_up) * (r_k_v v) ^ t_sum))⁻¹ := by
          rw [Real.inv_rpow (hK_pos v).le]; congr 1; dsimp only [K_w_v]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hD_sub_pos.ne', Real.rpow_one]
        exact (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)).trans_eq
          (mul_inv_cancel₀ (div_ne_zero (mul_pos (Real.rpow_pos_of_pos zero_lt_two s)
            hC_up).ne' hfactor_pos.ne'))
      calc w_child v z
          ≤ (A * (mProd (Metric.ball v δ_curr)).toReal) * (C_up * δ_next ^ D) /
              ((c / 2) * (C_low / C_up) * (r_k_v v) ^ t_sum *
                (mProd (Metric.ball v δ_curr)).toReal) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (hw_v_le_A v) hz_up ENNReal.toReal_nonneg (by positivity))
              (by positivity) hden_ge
        _ = A * (δ_next / 2) ^ s *
              (((2 : ℝ) ^ s * C_up / ((c / 2) * (C_low / C_up) * (r_k_v v) ^ t_sum)) *
                δ_next ^ (D - s)) := by
            rw [Real.div_rpow hδ_next_pos.le zero_le_two,
              show δ_next ^ D = δ_next ^ s * δ_next ^ (D - s) by
                rw [← Real.rpow_add hδ_next_pos]; congr 1; ring]
            have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two s).ne'
            have hmv : (mProd (Metric.ball v δ_curr)).toReal ≠ 0 := hball_v_pos.ne'
            have hf : (c / 2) * (C_low / C_up) * (r_k_v v) ^ t_sum ≠ 0 := hfactor_pos.ne'
            field_simp
        _ ≤ A * (δ_next / 2) ^ s := by simpa using mul_le_mul_of_nonneg_left hK_le (by positivity)
    have hball_2 : Metric.ball z (2 * (δ_next / 2)) ⊆ ⋃ v ∈ P_curr, Metric.ball v δ_curr := by
      rw [show 2 * (δ_next / 2) = δ_next by ring]
      exact (hG_sub_ball v hv w' hw' z hz).trans
        (Set.subset_iUnion₂ (s := fun v _ ↦ Metric.ball v δ_curr) v hv)
    exact ⟨rfl, div_pos (mul_pos hw_v_pos hz_pos) (hdenom_pos v), hw_le_b,
      hcb_ball.trans ((hG_sub_ball v hv w' hw' z hz).trans
        (Set.subset_iUnion₂ (s := fun v _ ↦ Metric.ball v δ_curr) v hv)),
      hball_2, hcb_ball.trans (hball_Q'.trans ((hspec_v v).2.2.2.2.2.2.2.2.2.2.1 w' hw'))⟩
  have hrc_pair : rc.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.ball b₁.1 (2 * b₁.2.1)) (Metric.ball b₂.1 (2 * b₂.2.1))) := by
    refine list_pairwise_flatMap_of_nodup (Finset.nodup_toList _) rc_v (fun v hv ↦ ?_)
      fun v₁ hv₁ v₂ hv₂ hne b₁ hb₁ b₂ hb₂ ↦ ?_
    · rw [Finset.mem_toList] at hv
      refine list_pairwise_flatMap_of_nodup (Finset.nodup_toList _)
        (fun w' ↦ (G_vw v w').toList.map fun z ↦ (z, δ_next / 2, w_child v z))
        (fun w' _ ↦ list_pairwise_map_of_nodup (Finset.nodup_toList _) _ fun z₁ hz₁ z₂ hz₂ hne ↦
          by rw [Finset.mem_toList] at hz₁ hz₂; rw [show 2 * (δ_next / 2) = δ_next by ring]
             exact hU_disj_ball (Finset.filter_subset _ _ hz₁) (Finset.filter_subset _ _ hz₂) hne)
        fun w₁ hw₁ w₂ hw₂ hne b₁ hb₁ b₂ hb₂ ↦ by
          rw [Finset.mem_toList] at hw₁ hw₂
          obtain ⟨z₁, hz₁, rfl⟩ := List.mem_map.mp hb₁
          obtain ⟨z₂, hz₂, rfl⟩ := List.mem_map.mp hb₂
          rw [Finset.mem_toList] at hz₁ hz₂; rw [show 2 * (δ_next / 2) = δ_next by ring]
          exact ((hspec_v v).2.2.2.2.2.2.2.1 hw₁ hw₂ hne).mono
            ((hG_ball_sub_Q' v hv w₁ hw₁ z₁ hz₁).trans ((hspec_v v).2.2.2.2.2.2.2.2.2.1 w₁ hw₁))
            ((hG_ball_sub_Q' v hv w₂ hw₂ z₂ hz₂).trans ((hspec_v v).2.2.2.2.2.2.2.2.2.1 w₂ hw₂))
    · rw [Finset.mem_toList] at hv₁ hv₂
      obtain ⟨w₁, hw₁, hb₁'⟩ := List.mem_flatMap.mp hb₁
      obtain ⟨z₁, hz₁, rfl⟩ := List.mem_map.mp hb₁'
      obtain ⟨w₂, hw₂, hb₂'⟩ := List.mem_flatMap.mp hb₂
      obtain ⟨z₂, hz₂, rfl⟩ := List.mem_map.mp hb₂'
      rw [Finset.mem_toList] at hw₁ hw₂ hz₁ hz₂; rw [show 2 * (δ_next / 2) = δ_next by ring]
      exact (hP_disj hv₁ hv₂ hne).mono (hG_sub_ball v₁ hv₁ w₁ hw₁ z₁ hz₁)
        (hG_sub_ball v₂ hv₂ w₂ hw₂ z₂ hz₂)
  let Rem_v : (∀ i, X i) → Finset (∀ i, X i) := fun v ↦
    U_next.filter fun z ↦ z ∈ Metric.ball v δ_curr ∧ ∀ w' ∈ P_in_v v, z ∉ Q'_v v w'
  let P_next : Finset (∀ i, X i) := P_curr.biUnion Rem_v
  have hRem_sub_ball : ∀ v ∈ P_curr, ∀ z ∈ Rem_v v, Metric.ball z δ_next ⊆ Metric.ball v δ_curr :=
    fun v _ z hz ↦ ultrametric_ball_subset_of_nonempty_inter hδ_next_lt.le
      ⟨z, Metric.mem_ball_self hδ_next_pos, (Finset.mem_filter.mp hz).2.1⟩
  have hRem_disj_Q' : ∀ v ∈ P_curr, ∀ z ∈ Rem_v v, ∀ w' ∈ P_in_v v,
      Disjoint (Metric.ball z δ_next) (Q'_v v w') := fun v hv z hz w' _ ↦
    Set.disjoint_left.mpr fun x hxz hxQ ↦ (Finset.mem_filter.mp hz).2.2 w' ‹_› fun i _ ↦ by
      rw [ball_pi_eq_univ_pi z hδ_next_pos] at hxz
      exact ultrametric_ball_subset_of_nonempty_inter (hδ_next_R' v hv i)
        ⟨x i, hxz i (Set.mem_univ i), hxQ i (Set.mem_univ i)⟩ (Metric.mem_ball_self hδ_next_pos)
  have hP_next_sub : ∀ z ∈ P_next, Metric.ball z δ_next ⊆ B₀ := fun z hz ↦
    let ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp hz
    (hRem_sub_ball v hv z hzv).trans (hP_sub v hv)
  have hP_next_sub_curr :
      (⋃ z ∈ P_next, Metric.ball z δ_next) ⊆ ⋃ v ∈ P_curr, Metric.ball v δ_curr :=
    Set.iUnion₂_subset fun _ hz ↦
      let ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp hz
      (hRem_sub_ball v hv _ hzv).trans
        (Set.subset_iUnion₂ (s := fun v _ ↦ Metric.ball v δ_curr) v hv)
  have hP_next_disj : (P_next : Set (∀ i, X i)).PairwiseDisjoint (fun z ↦ Metric.ball z δ_next) :=
    hU_disj_ball.subset (Finset.coe_subset.mpr (Finset.biUnion_subset.mpr
      fun v _ ↦ Finset.filter_subset _ _))
  have hrc_disj_next : ∀ b ∈ rc,
      Disjoint (Metric.ball b.1 (2 * b.2.1)) (⋃ z ∈ P_next, Metric.ball z δ_next) := fun b hb ↦ by
    obtain ⟨v, hv, w', hw', z, hz, rfl⟩ := (hrc_mem_iff b).mp hb
    rw [show 2 * (δ_next / 2) = δ_next by ring]
    refine Set.disjoint_iUnion₂_right.mpr fun z' hz' ↦ ?_
    rcases Finset.mem_biUnion.mp hz' with ⟨v', hv', hz'v⟩
    rcases eq_or_ne v' v with rfl | hvv'
    · exact ((hRem_disj_Q' v' hv' z' hz'v w' hw').mono_right
        (hG_ball_sub_Q' v' hv' w' hw' z hz)).symm
    · exact (hP_disj hv hv' (Ne.symm hvv')).mono (hG_sub_ball v hv w' hw' z hz)
        (hRem_sub_ball v' hv' z' hz'v)
  have hRem_disj_idx : (P_curr : Set (∀ i, X i)).PairwiseDisjoint Rem_v := fun v₁ hv₁ v₂ hv₂ hne ↦
    Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ Set.disjoint_left.mp (hP_disj hv₁ hv₂ hne)
      (Finset.mem_filter.mp hz₁).2.1 (Finset.mem_filter.mp hz₂).2.1
  have hP_next_meas : (1 - ((m_step + 1 : ℕ) : ℝ) / (2 * T)) * (mProd B₀).toReal ≤
      ∑ z ∈ P_next, (mProd (Metric.ball z δ_next)).toReal := by
    have hcov_v : ∀ v ∈ P_curr, Metric.ball v δ_curr ⊆
        (⋃ z ∈ Rem_v v, Metric.ball z δ_next) ∪ (⋃ w' ∈ P_in_v v, Q'_v v w') := fun v hv x hx ↦ by
      rcases Set.mem_iUnion₂.mp (hU_cov_ball ▸ Set.mem_univ x) with ⟨z, hzU, hxz⟩
      have hzv : z ∈ Metric.ball v δ_curr :=
        ultrametric_ball_subset_of_nonempty_inter hδ_next_lt.le ⟨x, hxz, hx⟩
          (Metric.mem_ball_self hδ_next_pos)
      by_cases hex : ∃ w' ∈ P_in_v v, z ∈ Q'_v v w'
      · obtain ⟨w', hw', hzw⟩ := hex
        exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨w', hw',
          hG_ball_sub_Q' v hv w' hw' z (Finset.mem_filter.mpr ⟨hzU, hzw⟩) hxz⟩)
      · push Not at hex
        exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr
          ⟨z, Finset.mem_filter.mpr ⟨hzU, hzv, hex⟩, hxz⟩)
    have hrem_ge : ∀ v ∈ P_curr, (1 - 1 / (2 * (T : ℝ))) * (mProd (Metric.ball v δ_curr)).toReal ≤
        ∑ z ∈ Rem_v v, (mProd (Metric.ball z δ_next)).toReal := fun v hv ↦ by
      have hne_top : (∑ z ∈ Rem_v v, mProd (Metric.ball z δ_next)) ≠ ⊤ ∧
          (∑ w' ∈ P_in_v v, mProd (Q'_v v w')) ≠ ⊤ :=
        ⟨(ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top mProd _).ne,
         (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top mProd _).ne⟩
      have hm1 : mProd (Metric.ball v δ_curr) ≤
          (∑ z ∈ Rem_v v, mProd (Metric.ball z δ_next)) + ∑ w' ∈ P_in_v v, mProd (Q'_v v w') :=
        (measure_mono (hcov_v v hv)).trans ((measure_union_le _ _).trans
          (add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)))
      have hm2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr hne_top) hm1
      rw [ENNReal.toReal_add hne_top.1 hne_top.2,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top mProd _,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top mProd _] at hm2
      linarith [(hspec_v v).2.2.2.2.2.2.2.2.2.2.2.1]
    calc (1 - ((m_step + 1 : ℕ) : ℝ) / (2 * T)) * (mProd B₀).toReal
        = (1 - (m_step : ℝ) / (2 * T)) * (mProd B₀).toReal -
            (1 / (2 * (T : ℝ))) * (mProd B₀).toReal := by push_cast; ring
      _ ≤ S_curr - (1 / (2 * (T : ℝ))) * S_curr := by gcongr
      _ = (1 - 1 / (2 * (T : ℝ))) * S_curr := by ring
      _ = ∑ v ∈ P_curr, (1 - 1 / (2 * (T : ℝ))) * (mProd (Metric.ball v δ_curr)).toReal := by
          dsimp only [S_curr]; rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ P_curr, ∑ z ∈ Rem_v v, (mProd (Metric.ball z δ_next)).toReal :=
          Finset.sum_le_sum hrem_ge
      _ = ∑ z ∈ P_next, (mProd (Metric.ball z δ_next)).toReal :=
          (Finset.sum_biUnion hRem_disj_idx).symm
  refine ⟨δ_next, P_next, rc, hδ_next_pos, hδ_next_lt, hδ_next_le_rL, hrc_ne, hrc_prop,
    hrc_pair, hrc_disj_next, hrc_sum, hP_next_sub, hP_next_sub_curr, hP_next_disj,
    hP_next_meas, ?_⟩
  intro y ρ_test S hρ_test hρ_lt1 hS_sub hS_ok
  set p_ok : ((∀ i, X i) × ℝ × ℝ) → Bool := fun b ↦
    propBool (2 * b.2.1 < ρ_test ∧ (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ_test).Nonempty)
  have hS_sum_le : (S.map (·.2.2)).sum ≤ ((rc.filter p_ok).map (·.2.2)).sum := by
    have h1 := hS_sub.filter p_ok
    rw [List.filter_eq_self.mpr fun b hb ↦ propBool_eq_true.mpr (hS_ok b hb)] at h1
    exact list_sum_map_le_of_sublist (α := (∀ i, X i) × ℝ × ℝ) h1
      fun b hb ↦ (hrc_prop b (List.mem_filter.mp hb).1).2.1.le
  have hsum_rc : ((rc.filter p_ok).map (·.2.2)).sum =
      ∑ v ∈ P_curr, ∑ w' ∈ P_in_v v, ∑ z ∈ G_vw v w',
        if p_ok (z, δ_next / 2, w_child v z) = true then w_child v z else 0 := by
    rw [list_sum_filter, list_sum_flatMap, finset_sum_toList]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [rc_v, list_sum_flatMap, List.map_map, Function.comp_def, finset_sum_toList]
  refine ⟨fun hδ_le_ρ ↦ hS_sum_le.trans ?_, fun hρ_lt_δ ↦ hS_sum_le.trans ?_⟩
  · let P_hit_v : Finset (∀ i, X i) :=
      P_curr.filter fun v ↦ (Metric.ball v δ_curr ∩ Metric.ball y ρ_test).Nonempty
    have hle_v : ∀ v ∈ P_hit_v, ∑ w' ∈ P_in_v v, ∑ z ∈ G_vw v w',
        (if p_ok (z, δ_next / 2, w_child v z) = true then w_child v z else 0) ≤ w_v v :=
      fun v hv ↦ (Finset.sum_le_sum fun w' hw' ↦ Finset.sum_le_sum fun z hz ↦ by
        split_ifs
        · exact le_rfl
        · exact (hrc_prop _ ((hrc_mem_iff _).mpr
            ⟨v, (Finset.mem_filter.mp hv).1, w', hw', z, hz, rfl⟩)).2.1.le).trans_eq
        (hchild_sum_v v (Finset.mem_filter.mp hv).1)
    have hm_hit : ∑ v ∈ P_hit_v, (mProd (Metric.ball v δ_curr)).toReal ≤ C_up * ρ_test ^ D := by
      have h1 : ∑ v ∈ P_hit_v, mProd (Metric.ball v δ_curr) ≤ mProd (Metric.ball y ρ_test) := by
        rw [← measure_biUnion_finset (hP_disj.subset (Finset.filter_subset _ _))
          fun _ _ ↦ Metric.isOpen_ball.measurableSet]
        exact measure_mono (Set.iUnion₂_subset fun v hv ↦
          ultrametric_ball_subset_of_nonempty_inter hδ_le_ρ (Finset.mem_filter.mp hv).2)
      have h2 := (ENNReal.toReal_mono (measure_ne_top mProd _) h1).trans
        (pi_ball_toReal_le hreg y hρ_test)
      rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top mProd _] at h2
    have hsum_hit_v : ((rc.filter p_ok).map (·.2.2)).sum =
        ∑ v ∈ P_hit_v, ∑ w' ∈ P_in_v v, ∑ z ∈ G_vw v w',
          (if p_ok (z, δ_next / 2, w_child v z) = true then w_child v z else 0) := by
      rw [hsum_rc]
      exact (Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnv ↦
        Finset.sum_eq_zero fun w' hw' ↦ Finset.sum_eq_zero fun z hz ↦ by
          split_ifs with hpk
          · obtain ⟨x, hxcb, hxy⟩ := (of_propBool_eq_true hpk).2
            exact absurd ⟨x, hG_sub_ball v hv w' hw' z hz
              (Metric.closedBall_subset_ball (half_lt_self hδ_next_pos) hxcb), hxy⟩
              fun h ↦ hnv (Finset.mem_filter.mpr ⟨hv, h⟩)
          · rfl).symm
    calc ((rc.filter p_ok).map (·.2.2)).sum
        ≤ ∑ v ∈ P_hit_v, w_v v := hsum_hit_v ▸ Finset.sum_le_sum hle_v
      _ = ((w / (T : ℝ)) / S_curr) * ∑ v ∈ P_hit_v, (mProd (Metric.ball v δ_curr)).toReal := by
          simp only [w_v, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]; ring
      _ ≤ ((w / (T : ℝ)) / ((1 / 2) * (mProd B₀).toReal)) * (C_up * ρ_test ^ D) :=
          mul_le_mul (div_le_div_of_nonneg_left (div_nonneg hw.le hT_pos.le) (by positivity)
            hS_curr_ge) hm_hit (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (by positivity)
      _ = (2 * w / (T : ℝ)) * C_up * ρ_test ^ D / (mProd B₀).toReal := by ring
  · by_cases hex : ∃ v ∈ P_curr, ∃ w' ∈ P_in_v v, ∃ z ∈ G_vw v w',
        p_ok (z, δ_next / 2, w_child v z) = true
    · obtain ⟨v₀, hv₀, w₀, hw₀, z₀, hz₀, hp₀⟩ := hex
      have h_in_ball : ∀ v ∈ P_curr, ∀ w' ∈ P_in_v v, ∀ z ∈ G_vw v w',
          p_ok (z, δ_next / 2, w_child v z) = true → y ∈ Metric.ball v δ_curr :=
        fun v hv w' hw' z hz hp ↦ by
          obtain ⟨x, hxcb, hxy⟩ := (of_propBool_eq_true hp).2
          exact ultrametric_ball_subset_of_nonempty_inter hρ_lt_δ.le
            (Set.inter_comm _ _ ▸ ⟨x, hG_sub_ball v hv w' hw' z hz
              (Metric.closedBall_subset_ball (half_lt_self hδ_next_pos) hxcb), hxy⟩)
            (Metric.mem_ball_self hρ_test)
      have hy_in : y ∈ Metric.ball v₀ δ_curr := h_in_ball v₀ hv₀ w₀ hw₀ z₀ hz₀ hp₀
      have hsum_single : ((rc.filter p_ok).map (·.2.2)).sum =
          ∑ w' ∈ P_in_v v₀, ∑ z ∈ G_vw v₀ w',
            (if p_ok (z, δ_next / 2, w_child v₀ z) = true then w_child v₀ z else 0) := by
        rw [hsum_rc, Finset.sum_eq_single v₀ (fun v hv hne ↦
          Finset.sum_eq_zero fun w' hw' ↦ Finset.sum_eq_zero fun z hz ↦ by
            split_ifs with hp
            · exact absurd hy_in
                (Set.disjoint_left.mp (hP_disj hv hv₀ hne) (h_in_ball v hv w' hw' z hz hp))
            · rfl) (fun h ↦ absurd hv₀ h)]
      let P_hit : Finset (∀ i, X i) :=
        (P_in_v v₀).filter fun w' ↦ (Q'_v v₀ w' ∩ Metric.ball y ρ_test).Nonempty
      have hle_w : ∀ w' ∈ P_hit,
          ∑ z ∈ G_vw v₀ w',
            (if p_ok (z, δ_next / 2, w_child v₀ z) = true then w_child v₀ z else 0) ≤
            w_v v₀ * (mProd (Q'_v v₀ w' ∩ Metric.ball y ρ_test)).toReal / denom_v v₀ := by
        intro w' hw'
        have hw'_in := (Finset.mem_filter.mp hw').1
        let G_hit := (G_vw v₀ w').filter fun z ↦ p_ok (z, δ_next / 2, w_child v₀ z) = true
        have hsub_inter : (⋃ z ∈ G_hit, Metric.ball z δ_next) ⊆
            Q'_v v₀ w' ∩ Metric.ball y ρ_test :=
          Set.iUnion₂_subset fun z hz ↦ Set.subset_inter
            (hG_ball_sub_Q' v₀ hv₀ w' hw'_in z (Finset.filter_subset _ _ hz)) (by
              have hp := of_propBool_eq_true (Finset.mem_filter.mp hz).2
              have hδ_lt_ρ : δ_next ≤ ρ_test := by have := hp.1; dsimp only at this; linarith
              obtain ⟨x, hxcb, hxy⟩ := hp.2
              exact ultrametric_ball_subset_of_nonempty_inter hδ_lt_ρ
                ⟨x, Metric.closedBall_subset_ball (half_lt_self hδ_next_pos) hxcb, hxy⟩)
        have hsum_z : ∑ z ∈ G_hit, (mProd (Metric.ball z δ_next)).toReal ≤
            (mProd (Q'_v v₀ w' ∩ Metric.ball y ρ_test)).toReal := by
          have h1 : ∑ z ∈ G_hit, mProd (Metric.ball z δ_next) ≤
              mProd (Q'_v v₀ w' ∩ Metric.ball y ρ_test) := by
            rw [← measure_biUnion_finset (hU_disj_ball.subset (Finset.coe_subset.mpr
                ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))
              fun _ _ ↦ Metric.isOpen_ball.measurableSet]
            exact measure_mono hsub_inter
          have h2 := ENNReal.toReal_mono (measure_ne_top mProd _) h1
          rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top mProd _] at h2
        calc ∑ z ∈ G_vw v₀ w',
              (if p_ok (z, δ_next / 2, w_child v₀ z) = true then w_child v₀ z else 0)
            = ∑ z ∈ G_hit, w_child v₀ z := (Finset.sum_filter _ _).symm
          _ = (w_v v₀ / denom_v v₀) * ∑ z ∈ G_hit, (mProd (Metric.ball z δ_next)).toReal := by
              simp only [w_child, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]; ring
          _ ≤ (w_v v₀ / denom_v v₀) * (mProd (Q'_v v₀ w' ∩ Metric.ball y ρ_test)).toReal := by
              gcongr
          _ = w_v v₀ * (mProd (Q'_v v₀ w' ∩ Metric.ball y ρ_test)).toReal / denom_v v₀ := by ring
      have hsingle_bd := (hspec_v v₀).2.2.2.2.2.2.2.2.2.2.2.2.2 s hs y hρ_test hρ_lt1 P_hit
        (Finset.filter_subset _ _) fun w' hw' ↦ (Finset.mem_filter.mp hw').2
      have hm_v₀_pos : 0 < (mProd (Metric.ball v₀ δ_curr)).toReal :=
        ENNReal.toReal_pos (pi_ball_measure_pos hd hreg hdiam v₀ hδ_curr).ne'
          (measure_ne_top mProd _)
      have hsum_hit_w : ((rc.filter p_ok).map (·.2.2)).sum = ∑ w' ∈ P_hit, ∑ z ∈ G_vw v₀ w',
          (if p_ok (z, δ_next / 2, w_child v₀ z) = true then w_child v₀ z else 0) := by
        rw [hsum_single]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun w' hw' hnw ↦
          Finset.sum_eq_zero fun z hz ↦ by
            split_ifs with hp
            · obtain ⟨x, hxcb, hxy⟩ := (of_propBool_eq_true hp).2
              exact absurd ⟨x, hG_ball_sub_Q' v₀ hv₀ w' hw' z hz
                (Metric.closedBall_subset_ball (half_lt_self hδ_next_pos) hxcb), hxy⟩
                fun h ↦ hnw (Finset.mem_filter.mpr ⟨hw', h⟩)
            · rfl).symm
      calc ((rc.filter p_ok).map (·.2.2)).sum
          ≤ ∑ w' ∈ P_hit,
              w_v v₀ * (mProd (Q'_v v₀ w' ∩ Metric.ball y ρ_test)).toReal / denom_v v₀ :=
            hsum_hit_w ▸ Finset.sum_le_sum hle_w
        _ = w_v v₀ *
              ∑ w' ∈ P_hit, (mProd (Q'_v v₀ w' ∩ Metric.ball y ρ_test)).toReal / denom_v v₀ := by
            simp only [mul_div_assoc, ← Finset.mul_sum]
        _ ≤ (A * (mProd (Metric.ball v₀ δ_curr)).toReal) *
              (C_up ^ 2 / (C_low * (c / 2)) * (∏ i : Fin d, piCoordConst m δ hreg i) *
                ρ_test ^ s / (mProd (Metric.ball v₀ δ_curr)).toReal) :=
            mul_le_mul (hw_v_le_A v₀) hsingle_bd (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = A * (C_up ^ 2 / (C_low * (c / 2))) * (∏ i : Fin d, piCoordConst m δ hreg i) *
              ρ_test ^ s := by
            have hmv : (mProd (Metric.ball v₀ δ_curr)).toReal ≠ 0 := hm_v₀_pos.ne'
            field_simp
    · push Not at hex
      rw [List.filter_eq_nil_iff.mpr fun b hb ↦ by
          obtain ⟨v, hv, w', hw', z, hz, rfl⟩ := (hrc_mem_iff b).mp hb
          cases hpk : p_ok (z, δ_next / 2, w_child v z)
          · exact Bool.false_ne_true
          · exact absurd hpk (hex v hv w' hw' z hz),
        List.map_nil, List.sum_nil]
      positivity

end UltrametricRectBranching

end MeasureTheory
