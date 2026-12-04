module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.TreeProjection

/-!
# Mass Tree Selection Lemma

This module defines disjoint tree decompositions (`SelectedTree`, `unionTiles`,
`IsDisjointTreeDecomp`) and proves the greedy mass tree-selection lemma
`exists_mass_decomposition`: for any decay exponent `M ≥ 3`, measurable frequency
function `N`, measurable set `G'` of finite measure, and threshold `μ > 0`, any finite
tile collection `P` decomposes into a remainder `P_rem` with `HasMassBound M N G' P_rem μ`
and a disjoint list of trees whose top lengths sum to at most `64 * μ⁻¹ * volume.real G'`.
-/


public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Disjoint Tree Partitions and Elementary Summation Bounds -/

lemma dyadicInt_subset_of_inter {k₁ k₂ n₁ n₂ : ℤ} (hk : k₁ ≤ k₂)
    (hne : (dyadicInt k₁ n₁ ∩ dyadicInt k₂ n₂).Nonempty) :
    dyadicInt k₁ n₁ ⊆ dyadicInt k₂ n₂ :=
  dyadicInt_subset_of_not_disjoint hk (Set.not_disjoint_iff.mpr hne)

lemma pairwise_forall_of_symm {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => by simp at ha
  | x :: xs, hpw, a, ha, b, hb, hne => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hne rfl).elim
      · exact hpw.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hR _ _ (hpw.1 a ha')
      · exact pairwise_forall_of_symm hR hpw.2 a ha' b hb' hne

/-- A selected tree of tiles together with its top `(kTop, nTop, ξTop)`. -/
structure SelectedTree where
  /-- The finite collection of tiles belonging to the tree. -/
  tiles : Finset Tile
  /-- The top spatial scale of the tree. -/
  kTop : ℤ
  /-- The top spatial dyadic index of the tree. -/
  nTop : ℤ
  /-- The top frequency of the tree. -/
  ξTop : ℝ

/-- The union of all tiles occurring in a list of selected trees. -/
@[expose] def unionTiles (trees : List SelectedTree) : Finset Tile :=
  trees.foldr (fun t acc => t.tiles ∪ acc) ∅

@[simp]
lemma unionTiles_nil : unionTiles [] = ∅ := rfl

@[simp]
lemma unionTiles_cons (t : SelectedTree) (ts : List SelectedTree) :
    unionTiles (t :: ts) = t.tiles ∪ unionTiles ts := rfl

lemma mem_unionTiles_iff {trees : List SelectedTree} {P : Tile} :
    P ∈ unionTiles trees ↔ ∃ t ∈ trees, P ∈ t.tiles := by
  induction trees with
  | nil => simp
  | cons t ts ih =>
    simp only [unionTiles_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

lemma subset_unionTiles_of_mem {trees : List SelectedTree} {t : SelectedTree} (ht : t ∈ trees) :
    t.tiles ⊆ unionTiles trees := fun _ hP => mem_unionTiles_iff.mpr ⟨t, ht, hP⟩

/-- `P` is the pairwise-disjoint union of `P_rem` and the trees in `trees`, each of which is a
valid tree with its recorded top. -/
@[expose] def IsDisjointTreeDecomp (P P_rem : Finset Tile) (trees : List SelectedTree) : Prop :=
  Disjoint P_rem (unionTiles trees) ∧
  P = P_rem ∪ unionTiles trees ∧
  trees.Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles) ∧
  ∀ t ∈ trees, IsTree t.tiles t.kTop t.nTop t.ξTop

lemma carlesonForm_unionTiles {N : ℝ → ℝ} (hN : Measurable N)
    {trees : List SelectedTree} (hpw : trees.Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles))
    (f g : ℝ → ℂ) (hg_meas : Measurable g) (hg_norm : ∀ x, ‖g x‖ ≤ 1) :
    carlesonForm N (unionTiles trees) f g =
      (trees.map (fun t => carlesonForm N t.tiles f g)).sum := by
  induction trees with
  | nil => simp
  | cons t ts ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint t.tiles (unionTiles ts) := by
      rw [Finset.disjoint_left]
      intro P hPt hPts
      rcases mem_unionTiles_iff.mp hPts with ⟨t', ht', hPt'⟩
      exact Finset.disjoint_left.mp (hpw.1 t' ht') hPt hPt'
    rw [unionTiles_cons, carlesonForm_union_disjoint hN hdisj f g hg_meas hg_norm,
      List.map_cons, List.sum_cons, ih hpw.2]

lemma carlesonForm_of_isDisjointTreeDecomp {N : ℝ → ℝ} (hN : Measurable N)
    {P P_rem : Finset Tile} {trees : List SelectedTree}
    (hdec : IsDisjointTreeDecomp P P_rem trees)
    (f g : ℝ → ℂ) (hg_meas : Measurable g) (hg_norm : ∀ x, ‖g x‖ ≤ 1) :
    carlesonForm N P f g =
      carlesonForm N P_rem f g + (trees.map (fun t => carlesonForm N t.tiles f g)).sum := by
  rw [hdec.2.1, carlesonForm_union_disjoint hN hdec.1 f g hg_meas hg_norm,
    carlesonForm_unionTiles hN hdec.2.2.1 f g hg_meas hg_norm]

/-- Finite geometric series bound `∑ d ∈ D, (1/2)^d ≤ 2`. -/
lemma sum_inv_two_pow_le (D : Finset ℕ) :
    ∑ d ∈ D, (2 : ℝ)⁻¹ ^ d ≤ 2 := by
  let K := D.sup id + 1
  have hsub : D ⊆ Finset.range K := fun d hd =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hd))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ K := by positivity
  have hden : ((2 : ℝ)⁻¹ - 1) = -(1 / 2 : ℝ) := by norm_num
  rw [hden]
  linarith

/-- Telescoping bound `∑ r ∈ Finset.range n, 1 / (r + 1)^2 ≤ 2`. -/
private lemma sum_inv_sq_succ_le (n : ℕ) :
    ∑ r ∈ Finset.range n, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 2 := by
  have htel : ∀ m : ℕ, ∑ r ∈ Finset.range m, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤
      if m = 0 then 0 else 2 - 1 / (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      cases m with
      | zero => simp; norm_num
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep : (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
          have hsub : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
              1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            rw [div_sub_div _ _ hk1.ne' hk2.ne']; ring
          rw [hsub]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        push_cast at ih ⊢
        have hk2eq : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
        rw [hk2eq]
        linarith
  have h := htel n
  split_ifs at h with hn
  · linarith
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    linarith [one_div_pos.mpr hnpos]

/-! ### 2. The Mass Tree Selection Lemma -/

private lemma integral_weight_le_volume_real {M : ℕ} (hM : 2 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G') (hG'_fin : volume G' ≠ ⊤) (P : Tile) :
    ∫ x in tileFullSet N P ∩ G', P.weight M x ≤ volume.real G' := by
  have hint1 : IntegrableOn (P.weight M) (tileFullSet N P ∩ G') volume := by
    have hbw : Integrable (fun x => P.weight M x) volume := by
      simp_rw [Tile.weight_eq]
      exact integrable_bumpWeight hM P.k P.spatialCenter
    exact hbw.integrableOn
  have hsub : tileFullSet N P ∩ G' ⊆ G' := Set.inter_subset_right
  have hintG : IntegrableOn (fun _ : ℝ => (1 : ℝ)) G' volume := integrableOn_const hG'_fin
  calc ∫ x in tileFullSet N P ∩ G', P.weight M x
      ≤ ∫ x in tileFullSet N P ∩ G', (1 : ℝ) :=
        setIntegral_mono_on hint1 (hintG.mono_set hsub)
          ((measurableSet_tileFullSet hN P).inter hG') fun x _ => by
            rw [Tile.weight_eq]; exact bumpWeight_le_one M P.k P.spatialCenter x
    _ ≤ ∫ x in G', (1 : ℝ) :=
        setIntegral_mono_set hintG (.of_forall fun _ => by norm_num) hsub.eventuallySubset
    _ = volume.real G' := by simp

/-- Dyadic shell witnessing lemma: if a tile has mass strictly above `μ`, some dyadic shell `d`
captures measure at least `(1/2) * 2^((M - 1) * d) * μ * 2^{P.k}`. -/
private lemma exists_mass_shell {M : ℕ} (hM : 3 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G') (hG'_fin : volume G' ≠ ⊤)
    {μ : ℝ} (hμ : 0 < μ) {P : Tile}
    (hmass : μ * P.spatialLen < ∫ x in tileFullSet N P ∩ G', P.weight M x) :
    ∃ d : ℕ,
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((M - 1) * d) * μ * (2 : ℝ) ^ P.k ≤
        volume.real (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
          (tileFullSet N P ∩ G')) := by
  have hS_meas : MeasurableSet (tileFullSet N P ∩ G') :=
    (measurableSet_tileFullSet hN P).inter hG'
  have hS_fin : ∀ d : ℕ,
      volume (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
        (tileFullSet N P ∩ G')) ≠ ⊤ := fun d =>
    ne_top_of_le_ne_top hG'_fin (measure_mono (Set.inter_subset_right.trans Set.inter_subset_right))
  have hpt : ∀ x : ℝ, ENNReal.ofReal (P.weight M x) ≤
      ∑' d : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * d)) *
        (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k)).indicator (fun _ => (1 : ℝ≥0∞))
          x := fun x => by
    by_cases hnear : |x - P.spatialCenter| < 2 * (2 : ℝ) ^ P.k
    · have hmem : x ∈ ball P.spatialCenter ((2 : ℝ) ^ (0 + 1) * (2 : ℝ) ^ P.k) := by
        rw [Metric.mem_ball, Real.dist_eq]; simpa using hnear
      have hw1 : ENNReal.ofReal (P.weight M x) ≤ 1 := by
        rw [Tile.weight_eq]; exact ENNReal.ofReal_le_one.mpr (bumpWeight_le_one M _ _ _)
      have h0 : ENNReal.ofReal (P.weight M x) ≤
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * 0)) *
            (ball P.spatialCenter ((2 : ℝ) ^ (0 + 1) * (2 : ℝ) ^ P.k)).indicator
              (fun _ => (1 : ℝ≥0∞)) x := by
        rw [Set.indicator_of_mem hmem]; simpa using hw1
      exact h0.trans (le_tsum (f := fun d : ℕ => ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * d)) *
        (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k)).indicator (fun _ => (1 : ℝ≥0∞))
          x) 0)
    · push Not at hnear
      have h2k : 0 < (2 : ℝ) ^ P.k := two_zpow_pos P.k
      have hratio : 2 ≤ |x - P.spatialCenter| / (2 : ℝ) ^ P.k :=
        (le_div_iff₀ h2k).mpr hnear
      classical
      have hex : ∃ k : ℕ, |x - P.spatialCenter| / (2 : ℝ) ^ P.k < (2 : ℝ) ^ k := by
        obtain ⟨k, hk⟩ := exists_nat_gt (|x - P.spatialCenter| / (2 : ℝ) ^ P.k)
        exact ⟨k, hk.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
      let k := Nat.find hex
      have hk_lt : |x - P.spatialCenter| / (2 : ℝ) ^ P.k < (2 : ℝ) ^ k := Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, pow_zero] at hk_lt; linarith
      let d := k - 1
      have hd_le : (2 : ℝ) ^ d ≤ |x - P.spatialCenter| / (2 : ℝ) ^ P.k := by
        have hmin := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
        push Not at hmin; exact hmin
      have hd_lt : |x - P.spatialCenter| / (2 : ℝ) ^ P.k < (2 : ℝ) ^ (d + 1) := by
        rwa [Nat.sub_add_cancel hk_pos]
      have hmem : x ∈ ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (div_lt_iff₀ h2k).mp hd_lt
      have hw : P.weight M x ≤ (2 : ℝ)⁻¹ ^ (M * d) := by
        rw [Tile.weight_eq, bumpWeight_def, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hbase : (2 : ℝ) ^ d ≤ 1 + |x - P.spatialCenter| / (2 : ℝ) ^ P.k := by linarith
        have hpow : ((2 : ℝ) ^ d) ^ M ≤ (1 + |x - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ M :=
          pow_le_pow_left₀ (by positivity) hbase M
        refine (inv_anti₀ (by positivity) hpow).trans_eq ?_
        rw [← pow_mul, mul_comm d M, inv_pow]
      have hd_term : ENNReal.ofReal (P.weight M x) ≤
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * d)) *
            (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k)).indicator
              (fun _ => (1 : ℝ≥0∞)) x := by
        rw [Set.indicator_of_mem hmem, mul_one]
        exact ENNReal.ofReal_le_ofReal hw
      exact hd_term.trans (le_tsum (f := fun d : ℕ => ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * d)) *
        (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k)).indicator (fun _ => (1 : ℝ≥0∞))
          x) d)
  have hint_w : IntegrableOn (P.weight M) (tileFullSet N P ∩ G') volume := by
    have hbw : Integrable (fun x => P.weight M x) volume := by
      simp_rw [Tile.weight_eq]; exact integrable_bumpWeight (by omega) P.k P.spatialCenter
    exact hbw.integrableOn
  have hlhs : ENNReal.ofReal (μ * (2 : ℝ) ^ P.k) <
      ∑' d : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * d)) *
        volume (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
          (tileFullSet N P ∩ G')) := by
    have hstrict : ENNReal.ofReal (μ * (2 : ℝ) ^ P.k) <
        ENNReal.ofReal (∫ x in tileFullSet N P ∩ G', P.weight M x) := by
      rw [Tile.spatialLen_eq] at hmass
      have hpos_int : 0 < ∫ x in tileFullSet N P ∩ G', P.weight M x :=
        lt_trans (by positivity) hmass
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_int).mpr hmass
    refine hstrict.trans_le ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_w
      (.of_forall fun x => by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le)]
    refine (setLIntegral_mono' hS_meas fun x _ => hpt x).trans_eq ?_
    have htsum_eq :
        ∫⁻ x in tileFullSet N P ∩ G',
            ∑' d : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * d)) *
              (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k)).indicator
                (fun _ => (1 : ℝ≥0∞)) x =
        ∑' d : ℕ, ∫⁻ x in tileFullSet N P ∩ G',
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * d)) *
              (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k)).indicator
                (fun _ => (1 : ℝ≥0∞)) x :=
      lintegral_tsum fun d =>
        (measurable_const.mul (measurable_const.indicator measurableSet_ball)).aemeasurable
    rw [htsum_eq]
    refine tsum_congr fun d => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball,
      setLIntegral_const, one_mul, Measure.restrict_apply measurableSet_ball]
  by_contra hnone
  push Not at hnone
  have hterm_le : ∀ d : ℕ,
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * d)) *
        volume (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
          (tileFullSet N P ∩ G')) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d * (μ * (2 : ℝ) ^ P.k)) := fun d => by
    have hlt := hnone d
    have hv : volume (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
        (tileFullSet N P ∩ G')) =
      ENNReal.ofReal (volume.real (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
        (tileFullSet N P ∩ G'))) := (ENNReal.ofReal_toReal (hS_fin d)).symm
    rw [hv, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_mul : (2 : ℝ)⁻¹ ^ (M * d) * (2 : ℝ) ^ ((M - 1) * d) = (2 : ℝ)⁻¹ ^ d := by
      have hMd : M * d = (M - 1) * d + d := by
        cases M with
        | zero => omega
        | succ m => simp [Nat.succ_mul, add_comm]
      rw [hMd, pow_add, mul_comm ((2 : ℝ)⁻¹ ^ ((M - 1) * d)), mul_assoc, ← mul_pow]
      norm_num
    calc (2 : ℝ)⁻¹ ^ (M * d) *
            volume.real (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
              (tileFullSet N P ∩ G'))
        ≤ (2 : ℝ)⁻¹ ^ (M * d) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((M - 1) * d) * μ * (2 : ℝ) ^ P.k) :=
          mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ = (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ (M * d) * (2 : ℝ) ^ ((M - 1) * d)) *
            (μ * (2 : ℝ) ^ P.k) := by ring
      _ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d * (μ * (2 : ℝ) ^ P.k) := by rw [hpow_mul]
  have hsum_le :
      ∑' d : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M * d)) *
        volume (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
          (tileFullSet N P ∩ G')) ≤
      ENNReal.ofReal (μ * (2 : ℝ) ^ P.k) := by
    refine (tsum_le_tsum hterm_le).trans_eq ?_
    have hgeom : HasSum (fun d : ℕ => ((1 / 2 : ℝ) * (μ * (2 : ℝ) ^ P.k)) * (2 : ℝ)⁻¹ ^ d)
        (((1 / 2 : ℝ) * (μ * (2 : ℝ) ^ P.k)) * (1 - (2 : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have heq : ∀ d : ℕ, (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d * (μ * (2 : ℝ) ^ P.k) =
        ((1 / 2 : ℝ) * (μ * (2 : ℝ) ^ P.k)) * (2 : ℝ)⁻¹ ^ d := fun d => by ring
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) hgeom.summable, hgeom.tsum_eq]
    congr 1; ring
  exact not_lt_of_ge hsum_le hlhs

/-- Phase-space Vitali greedy selector at shell `d`. -/
private def vitaliSelect (d : ℕ) : List Tile → List Tile → List Tile
  | [], acc => acc
  | P :: rest, acc =>
      @ite _ (∃ Q ∈ acc,
          (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
            ball Q.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ Q.k)).Nonempty ∧
          (P.freqInt ∩ Q.freqInt).Nonempty)
        (Classical.propDecidable _)
        (vitaliSelect d rest acc)
        (vitaliSelect d rest (P :: acc))

private lemma vitaliSelect_mem (d : ℕ) :
    ∀ (L acc : List Tile) (Q : Tile), Q ∈ vitaliSelect d L acc → Q ∈ L ∨ Q ∈ acc
  | [], acc, Q, hQ => Or.inr hQ
  | P :: rest, acc, Q, hQ => by
    simp only [vitaliSelect] at hQ
    split_ifs at hQ with h
    · rcases vitaliSelect_mem d rest acc Q hQ with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem P h1)
      · exact Or.inr h2
    · rcases vitaliSelect_mem d rest (P :: acc) Q hQ with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem P h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl (List.mem_cons_self)
        · exact Or.inr h3

private lemma vitaliSelect_subset_acc (d : ℕ) :
    ∀ (L acc : List Tile) (Q : Tile), Q ∈ acc → Q ∈ vitaliSelect d L acc
  | [], acc, Q, hQ => hQ
  | P :: rest, acc, Q, hQ => by
    simp only [vitaliSelect]
    split_ifs
    · exact vitaliSelect_subset_acc d rest acc Q hQ
    · exact vitaliSelect_subset_acc d rest (P :: acc) Q (List.mem_cons_of_mem P hQ)

private lemma vitaliSelect_covers (d : ℕ) :
    ∀ (L acc : List Tile),
      L.Pairwise (fun P Q => Q.k ≤ P.k) →
      (∀ Q ∈ acc, ∀ P ∈ L, P.k ≤ Q.k) →
      ∀ P ∈ L, ∃ Q ∈ vitaliSelect d L acc,
        P.k ≤ Q.k ∧
        (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
          ball Q.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ Q.k)).Nonempty ∧
        (P.freqInt ∩ Q.freqInt).Nonempty
  | [], _, _, _, _, hP => by simp at hP
  | P :: rest, acc, hpw, hacc, R, hR => by
    rw [List.pairwise_cons] at hpw
    simp only [vitaliSelect]
    split_ifs with hex
    · rcases List.mem_cons.mp hR with rfl | hR'
      · rcases hex with ⟨Q, hQacc, hB, hF⟩
        exact ⟨Q, vitaliSelect_subset_acc d rest acc Q hQacc,
          hacc Q hQacc R List.mem_cons_self, hB, hF⟩
      · exact vitaliSelect_covers d rest acc hpw.2
          (fun Q hQ P' hP' => hacc Q hQ P' (List.mem_cons_of_mem P hP')) R hR'
    · rcases List.mem_cons.mp hR with rfl | hR'
      · refine ⟨R, vitaliSelect_subset_acc d rest (R :: acc) R List.mem_cons_self, le_rfl, ?_, ?_⟩
        · exact ⟨R.spatialCenter, Metric.mem_ball_self (by positivity),
            Metric.mem_ball_self (by positivity)⟩
        · refine ⟨dyadicCenter (-R.k) R.m, ?_, ?_⟩ <;>
            · rw [Tile.freqInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
      · refine vitaliSelect_covers d rest (P :: acc) hpw.2 ?_ R hR'
        intro Q hQ P' hP'
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact hpw.1 P' hP'
        · exact hacc Q hQ' P' (List.mem_cons_of_mem P hP')

private lemma vitaliSelect_pairwise (d : ℕ) :
    ∀ (L acc : List Tile),
      acc.Pairwise (fun P Q =>
        Disjoint (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ×ˢ P.freqInt)
          (ball Q.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ Q.k) ×ˢ Q.freqInt)) →
      (vitaliSelect d L acc).Pairwise (fun P Q =>
        Disjoint (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ×ˢ P.freqInt)
          (ball Q.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ Q.k) ×ˢ Q.freqInt))
  | [], acc, hacc => hacc
  | P :: rest, acc, hacc => by
    simp only [vitaliSelect]
    split_ifs with hex
    · exact vitaliSelect_pairwise d rest acc hacc
    · refine vitaliSelect_pairwise d rest (P :: acc) (List.pairwise_cons.mpr ⟨?_, hacc⟩)
      intro Q hQ
      rw [Set.disjoint_left]
      rintro ⟨x, ξ⟩ ⟨hxP, hξP⟩ ⟨hxQ, hξQ⟩
      exact hex ⟨Q, hQ, ⟨x, hxP, hxQ⟩, ⟨ξ, hξP, hξQ⟩⟩

/-- Covering bound at a single shell `d` for a scale-decreasing list of pairwise-disjoint tiles. -/
private lemma sum_shell_vitali_le {M : ℕ} (hM : 3 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G') (hG'_fin : volume G' ≠ ⊤)
    {μ : ℝ} (hμ : 0 < μ) (d : ℕ) (L : List Tile)
    (hsort : L.Pairwise (fun P Q => Q.k ≤ P.k))
    (hdisj_rect : L.Pairwise (fun P Q =>
      Disjoint (P.spatialInt ×ˢ P.freqInt) (Q.spatialInt ×ˢ Q.freqInt)))
    (hshell : ∀ P ∈ L, (1 / 2 : ℝ) * (2 : ℝ) ^ ((M - 1) * d) * μ * (2 : ℝ) ^ P.k ≤
      volume.real (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
        (tileFullSet N P ∩ G'))) :
    (L.map (fun P => (2 : ℝ) ^ P.k)).sum ≤
      32 * (2 : ℝ)⁻¹ ^ ((M - 2) * d) * μ⁻¹ * volume.real G' := by
  classical
  let B := vitaliSelect d L []
  have hB_sub : ∀ Q ∈ B, Q ∈ L := fun Q hQ => by
    rcases vitaliSelect_mem d L [] Q hQ with h | h
    · exact h
    · simp at h
  have hB_pw := vitaliSelect_pairwise d L [] List.Pairwise.nil
  have hB_nodup : B.Nodup := hB_pw.imp fun {P Q} hdisj hEq => by
    subst hEq
    have hx : P.spatialCenter ∈ ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) :=
      Metric.mem_ball_self (by positivity)
    have hξ : dyadicCenter (-P.k) P.m ∈ P.freqInt := by
      rw [Tile.freqInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
    exact Set.disjoint_left.mp hdisj (Set.mk_mem_prod hx hξ) (Set.mk_mem_prod hx hξ)
  have hL_nodup : L.Nodup := hdisj_rect.imp fun {P Q} hdisj hEq => by
    subst hEq
    have hx : P.spatialCenter ∈ P.spatialInt := by
      rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
    have hξ : dyadicCenter (-P.k) P.m ∈ P.freqInt := by
      rw [Tile.freqInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
    exact Set.disjoint_left.mp hdisj (Set.mk_mem_prod hx hξ) (Set.mk_mem_prod hx hξ)
  let Bfin : Finset Tile := B.toFinset
  let Lfin : Finset Tile := L.toFinset
  have hB_vol : ∑ Q ∈ Bfin, (2 : ℝ) ^ Q.k ≤
      2 * (2 : ℝ)⁻¹ ^ ((M - 1) * d) * μ⁻¹ * volume.real G' := by
    let E : Tile → Set ℝ := fun Q =>
      ball Q.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ Q.k) ∩ (tileFullSet N Q ∩ G')
    have hE_meas : ∀ Q ∈ Bfin, MeasurableSet (E Q) := fun Q _ =>
      measurableSet_ball.inter ((measurableSet_tileFullSet hN Q).inter hG')
    have hE_disj : (Bfin : Set Tile).PairwiseDisjoint E := by
      intro Q₁ hQ₁ Q₂ hQ₂ hne
      have h1 : Q₁ ∈ B := List.mem_toFinset.mp hQ₁
      have h2 : Q₂ ∈ B := List.mem_toFinset.mp hQ₂
      have hpw_or : Disjoint
          (ball Q₁.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ Q₁.k) ×ˢ Q₁.freqInt)
          (ball Q₂.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ Q₂.k) ×ˢ Q₂.freqInt) :=
        pairwise_forall_of_symm (fun _ _ h => h.symm) hB_pw Q₁ h1 Q₂ h2 hne
      change Disjoint (E Q₁) (E Q₂)
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hpw_or (Set.mk_mem_prod hx1.1 hx1.2.1)
        (Set.mk_mem_prod hx2.1 hx2.2.1)
    have hsum_meas : ∑ Q ∈ Bfin, volume (E Q) ≤ volume G' := by
      rw [← measure_biUnion_finset hE_disj hE_meas]
      refine measure_mono fun x hx => ?_
      rcases Set.mem_iUnion₂.mp hx with ⟨_, _, hxE⟩
      exact hxE.2.2
    have hsum_real : ∑ Q ∈ Bfin, volume.real (E Q) ≤ volume.real G' := by
      have hfin : ∀ Q ∈ Bfin, volume (E Q) ≠ ⊤ := fun Q _ =>
        ne_top_of_le_ne_top hG'_fin (measure_mono fun _ hx => hx.2.2)
      simp only [Measure.real_def]
      rw [← ENNReal.toReal_sum hfin]
      exact ENNReal.toReal_mono hG'_fin hsum_meas
    have hlow : ((1 / 2 : ℝ) * (2 : ℝ) ^ ((M - 1) * d) * μ) * ∑ Q ∈ Bfin, (2 : ℝ) ^ Q.k ≤
        volume.real G' := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun Q hQ => ?_).trans hsum_real
      have hsq := hshell Q (hB_sub Q (List.mem_toFinset.mp hQ))
      simpa only [E, mul_assoc] using hsq
    have hcpos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ ((M - 1) * d) * μ := by positivity
    calc ∑ Q ∈ Bfin, (2 : ℝ) ^ Q.k
        ≤ volume.real G' / ((1 / 2 : ℝ) * (2 : ℝ) ^ ((M - 1) * d) * μ) :=
          (le_div_iff₀' hcpos).mpr hlow
      _ = 2 * (2 : ℝ)⁻¹ ^ ((M - 1) * d) * μ⁻¹ * volume.real G' := by
          rw [inv_pow]; field_simp [hcpos.ne']
  have hcov : ∀ P ∈ Lfin, ∃ Q ∈ Bfin,
      P.k ≤ Q.k ∧
      (ball P.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P.k) ∩
        ball Q.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ Q.k)).Nonempty ∧
      (P.freqInt ∩ Q.freqInt).Nonempty := fun P hP => by
    obtain ⟨Q, hQB, hk, hB, hF⟩ :=
      vitaliSelect_covers d L [] hsort (by simp) P (List.mem_toFinset.mp hP)
    exact ⟨Q, List.mem_toFinset.mpr hQB, hk, hB, hF⟩
  choose ψ hψ_mem hψ_k hψ_ball hψ_freq using hcov
  have hL_sum : (L.map (fun P => (2 : ℝ) ^ P.k)).sum = ∑ P ∈ Lfin, (2 : ℝ) ^ P.k := by
    rw [← List.sum_toFinset _ hL_nodup]
  rw [hL_sum]
  let ψ' : Tile → Tile := fun P => if h : P ∈ Lfin then ψ P h else P
  have hmaps : ∀ P ∈ Lfin, ψ' P ∈ Bfin := fun P hP => by
    simp only [ψ', hP, ↓reduceDIte]; exact hψ_mem P hP
  rw [← Finset.sum_fiberwise_of_maps_to (g := ψ') (t := Bfin) hmaps]
  have hfib : ∀ Q ∈ Bfin,
      ∑ P ∈ Lfin.filter (fun P => ψ' P = Q), (2 : ℝ) ^ P.k ≤
        (2 : ℝ) ^ (d + 4) * (2 : ℝ) ^ Q.k := fun Q _ => by
    let F := Lfin.filter (fun P => ψ' P = Q)
    have hξQ : ∀ P ∈ F, dyadicCenter (-Q.k) Q.m ∈ P.freqInt := fun P hP => by
      have hPL : P ∈ Lfin := (Finset.mem_filter.mp hP).1
      have hψeq : ψ P hPL = Q := by
        have := (Finset.mem_filter.mp hP).2
        simpa only [ψ', hPL, ↓reduceDIte] using this
      have hk : P.k ≤ Q.k := hψeq ▸ hψ_k P hPL
      have hne : (P.freqInt ∩ Q.freqInt).Nonempty := hψeq ▸ hψ_freq P hPL
      rcases hne with ⟨ξ, hξP, hξQ'⟩
      have hsub : Q.freqInt ⊆ P.freqInt := by
        rw [Tile.freqInt_eq] at hξP hξQ' ⊢
        rw [Tile.freqInt_eq]
        exact dyadicInt_subset_of_inter (by omega : -Q.k ≤ -P.k) ⟨ξ, hξQ', hξP⟩
      exact hsub (by rw [Tile.freqInt_eq]; exact dyadicCenter_mem_dyadicInt _ _)
    have hF_disj : (F : Set Tile).PairwiseDisjoint (fun P => P.spatialInt) := by
      intro P₁ hP₁ P₂ hP₂ hne
      have h1 : P₁ ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hP₁).1
      have h2 : P₂ ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hP₂).1
      have hrect : Disjoint (P₁.spatialInt ×ˢ P₁.freqInt) (P₂.spatialInt ×ˢ P₂.freqInt) :=
        pairwise_forall_of_symm (fun _ _ h => h.symm) hdisj_rect P₁ h1 P₂ h2 hne
      change Disjoint P₁.spatialInt P₂.spatialInt
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hrect (Set.mk_mem_prod hx1 (hξQ P₁ hP₁))
        (Set.mk_mem_prod hx2 (hξQ P₂ hP₂))
    have hF_sub : ∀ P ∈ F, P.spatialInt ⊆
        ball Q.spatialCenter ((2 : ℝ) ^ (d + 3) * (2 : ℝ) ^ Q.k) := fun P hP x hx => by
      have hPL : P ∈ Lfin := (Finset.mem_filter.mp hP).1
      have hψeq : ψ P hPL = Q := by
        have := (Finset.mem_filter.mp hP).2
        simpa only [ψ', hPL, ↓reduceDIte] using this
      have hk : P.k ≤ Q.k := hψeq ▸ hψ_k P hPL
      have h2le : (2 : ℝ) ^ P.k ≤ (2 : ℝ) ^ Q.k := zpow_le_zpow_right₀ (by norm_num) hk
      rcases hψeq ▸ hψ_ball P hPL with ⟨z, hzP, hzQ⟩
      rw [Metric.mem_ball, Real.dist_eq] at hzP hzQ ⊢
      have hxP : |x - P.spatialCenter| ≤ (2 : ℝ) ^ P.k := by
        rw [Tile.spatialInt_eq, dyadicInt_def, Set.mem_Ico] at hx
        rw [Tile.spatialCenter_eq, dyadicCenter_def, abs_le]
        constructor <;> nlinarith [two_zpow_pos P.k]
      have htri : |x - Q.spatialCenter| ≤
          |x - P.spatialCenter| + |P.spatialCenter - z| + |z - Q.spatialCenter| := by
        calc |x - Q.spatialCenter|
            = |(x - P.spatialCenter) + (P.spatialCenter - z) + (z - Q.spatialCenter)| := by
              congr 1; ring
          _ ≤ |(x - P.spatialCenter) + (P.spatialCenter - z)| + |z - Q.spatialCenter| :=
              abs_add_le _ _
          _ ≤ |x - P.spatialCenter| + |P.spatialCenter - z| + |z - Q.spatialCenter| := by
              gcongr; exact abs_add_le _ _
      rw [abs_sub_comm P.spatialCenter z] at htri
      have hpow : (2 : ℝ) ^ (d + 3) = 4 * (2 : ℝ) ^ (d + 1) := by
        rw [show d + 3 = (d + 1) + 2 by omega, pow_add]; norm_num; ring
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
      have h2Q : 0 < (2 : ℝ) ^ Q.k := two_zpow_pos Q.k
      nlinarith
    have hvol_sum : ∑ P ∈ F, volume P.spatialInt ≤
        volume (ball Q.spatialCenter ((2 : ℝ) ^ (d + 3) * (2 : ℝ) ^ Q.k)) := by
      rw [← measure_biUnion_finset hF_disj (fun P _ => by
        rw [Tile.spatialInt_eq]; exact measurableSet_dyadicInt _ _)]
      refine measure_mono fun x hx => ?_
      rcases Set.mem_iUnion₂.mp hx with ⟨P, hPF, hxP⟩
      exact hF_sub P hPF hxP
    have hlhs_vol : ∑ P ∈ F, volume P.spatialInt = ENNReal.ofReal (∑ P ∈ F, (2 : ℝ) ^ P.k) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun P _ => (two_zpow_pos P.k).le)]
      refine Finset.sum_congr rfl fun P _ => by rw [Tile.spatialInt_eq, volume_dyadicInt]
    have hrhs_vol : volume (ball Q.spatialCenter ((2 : ℝ) ^ (d + 3) * (2 : ℝ) ^ Q.k)) =
        ENNReal.ofReal ((2 : ℝ) ^ (d + 4) * (2 : ℝ) ^ Q.k) := by
      rw [Real.volume_ball]
      congr 1
      rw [show d + 4 = (d + 3) + 1 by omega, pow_succ]; ring
    rw [hlhs_vol, hrhs_vol] at hvol_sum
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_sum
  calc ∑ Q ∈ Bfin, ∑ P ∈ Lfin.filter (fun P => ψ' P = Q), (2 : ℝ) ^ P.k
      ≤ ∑ Q ∈ Bfin, (2 : ℝ) ^ (d + 4) * (2 : ℝ) ^ Q.k := Finset.sum_le_sum hfib
    _ = (2 : ℝ) ^ (d + 4) * ∑ Q ∈ Bfin, (2 : ℝ) ^ Q.k := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (d + 4) * (2 * (2 : ℝ)⁻¹ ^ ((M - 1) * d) * μ⁻¹ * volume.real G') :=
        mul_le_mul_of_nonneg_left hB_vol (by positivity)
    _ = 32 * (2 : ℝ)⁻¹ ^ ((M - 2) * d) * μ⁻¹ * volume.real G' := by
        have hpow : (2 : ℝ) ^ (d + 4) * (2 * (2 : ℝ)⁻¹ ^ ((M - 1) * d)) =
            32 * (2 : ℝ)⁻¹ ^ ((M - 2) * d) := by
          have hsub : (M - 1) * d = (M - 2) * d + d := by
            have : M - 1 = (M - 2) + 1 := by omega
            rw [this, Nat.add_mul, one_mul]
          rw [hsub, pow_add, pow_add]
          calc (2 : ℝ) ^ d * (2 : ℝ) ^ 4 * (2 * ((2 : ℝ)⁻¹ ^ ((M - 2) * d) * (2 : ℝ)⁻¹ ^ d))
              = 32 * (2 : ℝ)⁻¹ ^ ((M - 2) * d) * ((2 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ d) := by
                norm_num; ring
            _ = 32 * (2 : ℝ)⁻¹ ^ ((M - 2) * d) := by
                rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ (d + 4) * (2 * (2 : ℝ)⁻¹ ^ ((M - 1) * d) * μ⁻¹ * volume.real G')
            = ((2 : ℝ) ^ (d + 4) * (2 * (2 : ℝ)⁻¹ ^ ((M - 1) * d))) * μ⁻¹ * volume.real G' := by
              ring
          _ = 32 * (2 : ℝ)⁻¹ ^ ((M - 2) * d) * μ⁻¹ * volume.real G' := by rw [hpow]

/-- Finite candidate top tiles `P₀ ≥ Q` (`Q ∈ P`) with `P₀.k ≤ kMax`. -/
private def massCandidates (P : Finset Tile) (kMax : ℤ) : Finset Tile :=
  P.biUnion fun Q =>
    (Finset.Icc Q.k kMax).biUnion fun k =>
      let d := (k - Q.k).toNat
      let n' := dyadicAncestorIdx Q.k k Q.n
      (Finset.Ico (Q.m * (2 : ℤ) ^ d) ((Q.m + 1) * (2 : ℤ) ^ d)).image fun m' =>
        Tile.mk k n' m'

private lemma mem_massCandidates {P : Finset Tile} {kMax : ℤ} {Q P₀ : Tile}
    (hQ : Q ∈ P) (hle : Q ≤ P₀) (hk : P₀.k ≤ kMax) :
    P₀ ∈ massCandidates P kMax := by
  have hdef := (Tile.le_def Q P₀).mp hle
  have hkQ : Q.k ≤ P₀.k := by
    have hvol : volume Q.spatialInt ≤ volume P₀.spatialInt := measure_mono hdef.1
    rw [Tile.spatialInt_eq, Tile.spatialInt_eq, volume_dyadicInt, volume_dyadicInt] at hvol
    have hle' : (2 : ℝ) ^ Q.k ≤ (2 : ℝ) ^ P₀.k :=
      (ENNReal.ofReal_le_ofReal_iff (two_zpow_pos P₀.k).le).mp hvol
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hle' (zpow_lt_zpow_right₀ (by norm_num) hlt)
  have hn' : P₀.n = dyadicAncestorIdx Q.k P₀.k Q.n := by
    have h1 : Q.spatialCenter ∈ dyadicInt P₀.k P₀.n := by
      have h0 : Q.spatialCenter ∈ Q.spatialInt := by
        rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
      simpa [Tile.spatialInt_eq] using hdef.1 h0
    have h2 : Q.spatialCenter ∈ dyadicInt P₀.k (dyadicAncestorIdx Q.k P₀.k Q.n) := by
      rw [Tile.spatialCenter_eq]
      exact dyadicInt_subset_ancestor hkQ (dyadicCenter_mem_dyadicInt _ _)
    exact (existsUnique_mem_dyadicInt P₀.k Q.spatialCenter).unique h1 h2
  have hm' : Q.m * (2 : ℤ) ^ (P₀.k - Q.k).toNat ≤ P₀.m ∧
      P₀.m < (Q.m + 1) * (2 : ℤ) ^ (P₀.k - Q.k).toNat := by
    let d := (P₀.k - Q.k).toNat
    have hmem : dyadicCenter (-P₀.k) P₀.m ∈ dyadicInt (-Q.k) Q.m := by
      have h0 : dyadicCenter (-P₀.k) P₀.m ∈ P₀.freqInt := by
        rw [Tile.freqInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
      simpa [Tile.freqInt_eq] using hdef.2 h0
    rw [dyadicInt_def, dyadicCenter_def, Set.mem_Ico] at hmem
    have hpow : (2 : ℝ) ^ (-Q.k) = (2 : ℝ) ^ d * (2 : ℝ) ^ (-P₀.k) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ P₀.k - Q.k),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-P₀.k) := two_zpow_pos (-P₀.k)
    rw [hpow] at hmem
    have hlo : ((Q.m * (2 : ℤ) ^ d : ℤ) : ℝ) < (P₀.m : ℝ) + 1 := by
      push_cast; nlinarith
    have hhi : (P₀.m : ℝ) < (((Q.m + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
      push_cast; nlinarith
    have hloZ : Q.m * (2 : ℤ) ^ d < P₀.m + 1 := by exact_mod_cast hlo
    have hhiZ : P₀.m < (Q.m + 1) * (2 : ℤ) ^ d := by exact_mod_cast hhi
    exact ⟨by dsimp only [d] at hloZ; omega, by dsimp only [d] at hhiZ; omega⟩
  simp only [massCandidates, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
  refine ⟨Q, hQ, P₀.k, ⟨hkQ, hk⟩, P₀.m, hm', ?_⟩
  cases P₀
  simp only [Tile.mk.injEq, true_and, and_true] at hn' ⊢
  exact hn'.symm

/-- **Mass Tree Selection Lemma**: given a finite tile collection `P`, decay exponent `M ≥ 3`,
measurable `N`, measurable `G'` of finite measure, and `μ > 0`, decomposes `P` into a remainder
`P_rem` with `HasMassBound M N G' P_rem μ` and a pairwise-disjoint list of trees whose top lengths
sum to at most `64 * μ⁻¹ * volume.real G'`. -/
theorem exists_mass_decomposition {M : ℕ} (hM : 3 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G') (hG'_fin : volume G' ≠ ⊤)
    (P : Finset Tile) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (P_rem : Finset Tile) (trees : List SelectedTree),
      IsDisjointTreeDecomp P P_rem trees ∧
      HasMassBound M N G' P_rem μ ∧
      (trees.map (fun t => (2 : ℝ) ^ t.kTop)).sum ≤ 64 * μ⁻¹ * volume.real G' := by
  classical
  obtain ⟨kMaxNat, hkMax⟩ := exists_nat_gt (volume.real G' / μ)
  let kMax : ℤ := kMaxNat
  have hkMax_bound : ∀ P₀ : Tile,
      μ * P₀.spatialLen < ∫ x in tileFullSet N P₀ ∩ G', P₀.weight M x → P₀.k ≤ kMax := by
    intro P₀ hmass
    have hle := integral_weight_le_volume_real (M := M) (by omega) hN hG' hG'_fin P₀
    have hlt : (2 : ℝ) ^ P₀.k < volume.real G' / μ := by
      rw [Tile.spatialLen_eq] at hmass
      exact (lt_div_iff₀' hμ).mpr (hmass.trans_le hle)
    have hlt2 : (2 : ℝ) ^ P₀.k < (2 : ℝ) ^ kMax := by
      have h1 : (kMaxNat : ℝ) < (2 : ℝ) ^ kMaxNat := by exact_mod_cast Nat.lt_two_pow_self
      simpa [kMax] using hlt.trans (hkMax.trans h1)
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge (zpow_le_zpow_right₀ (by norm_num) hgt.le) hlt2
  let C := massCandidates P kMax
  let heavy : Tile → Prop := fun P₀ =>
    μ * P₀.spatialLen < ∫ x in tileFullSet N P₀ ∩ G', P₀.weight M x
  have hloop : ∀ (n : ℕ) (S : Finset Tile), S ⊆ P → S.card ≤ n →
      ∃ (P_rem : Finset Tile) (tops : List Tile) (trees : List SelectedTree),
        IsDisjointTreeDecomp S P_rem trees ∧
        HasMassBound M N G' P_rem μ ∧
        (∃ hlen : trees.length = tops.length,
          ∀ i : ℕ, (hi : i < trees.length) → (trees[i]'hi).kTop = (tops[i]'(hlen ▸ hi)).k) ∧
        (∀ P₀ ∈ tops, heavy P₀ ∧ ∃ Q ∈ S, Q ≤ P₀) ∧
        tops.Pairwise (fun P₁ P₂ => P₂.k ≤ P₁.k ∧ ¬ (P₂ ≤ P₁)) := by
    intro n
    induction n with
    | zero =>
      intro S _ hcard
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hS0
      refine ⟨∅, [], [], ⟨by simp, by simp, List.Pairwise.nil, by simp⟩,
        ⟨hμ.le, by simp⟩, ⟨rfl, by simp⟩, by simp, List.Pairwise.nil⟩
    | succ n ih =>
      intro S hSP hcard
      let cand := C.filter (fun P₀ => (∃ Q ∈ S, Q ≤ P₀) ∧ heavy P₀)
      by_cases hne : cand.Nonempty
      · obtain ⟨P₀, hP₀_cand, hP₀_max⟩ := Finset.exists_max_image cand (fun Q => Q.k) hne
        have hP₀_ex : ∃ Q ∈ S, Q ≤ P₀ := (Finset.mem_filter.mp hP₀_cand).2.1
        have hP₀_heavy : heavy P₀ := (Finset.mem_filter.mp hP₀_cand).2.2
        let T := S.filter (fun Q => Q ≤ P₀)
        have hT_ne : T.Nonempty := by
          rcases hP₀_ex with ⟨Q, hQS, hQle⟩
          exact ⟨Q, Finset.mem_filter.mpr ⟨hQS, hQle⟩⟩
        let S' := S \ T
        have hS'_sub : S' ⊆ S := Finset.sdiff_subset
        have hS'_card : S'.card ≤ n := by
          have hT_sub : T ⊆ S := Finset.filter_subset _ _
          have h1 : S'.card + T.card = S.card := by
            rw [Finset.card_sdiff_add_card_eq_card hT_sub]
          have h2 : 0 < T.card := Finset.card_pos.mpr hT_ne
          omega
        obtain ⟨P_rem, tops, trees, hdec', hmass', ⟨hlen', hkEq'⟩, htops', hpw'⟩ :=
          ih S' (hS'_sub.trans hSP) hS'_card
        let t₀ : SelectedTree := ⟨T, P₀.k, P₀.n, dyadicCenter (-P₀.k) P₀.m⟩
        have ht₀_tree : IsTree T P₀.k P₀.n (dyadicCenter (-P₀.k) P₀.m) := fun Q hQT => by
          have hQle : Q ≤ P₀ := (Finset.mem_filter.mp hQT).2
          have hdef := (Tile.le_def Q P₀).mp hQle
          refine ⟨by simpa [Tile.spatialInt_eq] using hdef.1, hdef.2 ?_⟩
          rw [Tile.freqInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
        have hT_disj_S' : Disjoint T S' := Finset.disjoint_sdiff
        have hdec : IsDisjointTreeDecomp S P_rem (t₀ :: trees) := by
          have hPrem_sub : P_rem ⊆ S' := by rw [hdec'.2.1]; exact Finset.subset_union_left
          have hU_sub : unionTiles trees ⊆ S' := by rw [hdec'.2.1]; exact Finset.subset_union_right
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [unionTiles_cons, Finset.disjoint_union_right]
            exact ⟨(hT_disj_S'.mono_right hPrem_sub).symm, hdec'.1⟩
          · rw [unionTiles_cons]
            have hSU : S = T ∪ S' := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
            rw [hdec'.2.1] at hSU
            rw [hSU, Finset.union_left_comm]
          · refine List.pairwise_cons.mpr ⟨fun t ht => ?_, hdec'.2.2.1⟩
            exact hT_disj_S'.mono_right ((subset_unionTiles_of_mem ht).trans hU_sub)
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact ht₀_tree
            · exact hdec'.2.2.2 t ht'
        refine ⟨P_rem, P₀ :: tops, t₀ :: trees, hdec, hmass', ⟨by simp [hlen'], ?_⟩, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => rfl
          | succ j => exact hkEq' j (by simpa using hi)
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact ⟨hP₀_heavy, hP₀_ex⟩
          · rcases htops' Q hQ' with ⟨h1, ⟨R, hRS', hRle⟩⟩
            exact ⟨h1, ⟨R, hS'_sub hRS', hRle⟩⟩
        · refine List.pairwise_cons.mpr ⟨fun P₂ hP₂ => ?_, hpw'⟩
          rcases htops' P₂ hP₂ with ⟨hP₂_heavy, ⟨Q, hQS', hQle⟩⟩
          have hP₂_cand : P₂ ∈ cand := by
            refine Finset.mem_filter.mpr ⟨mem_massCandidates (hSP (hS'_sub hQS')) hQle
              (hkMax_bound P₂ hP₂_heavy), ⟨Q, hS'_sub hQS', hQle⟩, hP₂_heavy⟩
          refine ⟨hP₀_max P₂ hP₂_cand, fun hle => ?_⟩
          have hQT : Q ∈ T := Finset.mem_filter.mpr ⟨hS'_sub hQS', hQle.trans hle⟩
          exact (Finset.mem_sdiff.mp hQS').2 hQT
      · refine ⟨S, [], [], ⟨by simp, by simp, List.Pairwise.nil, by simp⟩,
          ⟨hμ.le, ?_⟩, ⟨rfl, by simp⟩, by simp, List.Pairwise.nil⟩
        intro Q hQS P₀ hQle
        by_contra hgt
        push Not at hgt
        have hP₀_cand : P₀ ∈ cand :=
          Finset.mem_filter.mpr ⟨mem_massCandidates (hSP hQS) hQle (hkMax_bound P₀ hgt),
            ⟨Q, hQS, hQle⟩, hgt⟩
        exact hne ⟨P₀, hP₀_cand⟩
  obtain ⟨P_rem, tops, trees, hdec, hmass, ⟨hlen, hkEq⟩, htops, hpw⟩ :=
    hloop P.card P Subset.rfl le_rfl
  refine ⟨P_rem, trees, hdec, hmass, ?_⟩
  have hsum_eq : (trees.map (fun t => (2 : ℝ) ^ t.kTop)).sum =
      (tops.map (fun P₀ => (2 : ℝ) ^ P₀.k)).sum := by
    have hmap : trees.map (fun t => (2 : ℝ) ^ t.kTop) = tops.map (fun P₀ => (2 : ℝ) ^ P₀.k) :=
      List.ext_get (by simp [hlen]) fun i hi1 hi2 => by
        simp only [List.get_eq_getElem, List.getElem_map]
        rw [hkEq i (by simpa using hi1)]
    rw [hmap]
  rw [hsum_eq]
  have hdisj_rect : tops.Pairwise (fun P₁ P₂ =>
      Disjoint (P₁.spatialInt ×ˢ P₁.freqInt) (P₂.spatialInt ×ˢ P₂.freqInt)) :=
    hpw.imp fun {P₁ P₂} ⟨hk, hnle⟩ => by
      rw [Set.disjoint_left]
      rintro ⟨x, ξ⟩ ⟨hx1, hξ1⟩ ⟨hx2, hξ2⟩
      have hsp : P₂.spatialInt ⊆ P₁.spatialInt := by
        rw [Tile.spatialInt_eq] at hx1 hx2 ⊢
        rw [Tile.spatialInt_eq]
        exact dyadicInt_subset_of_inter hk ⟨x, hx2, hx1⟩
      have hfr : P₁.freqInt ⊆ P₂.freqInt := by
        rw [Tile.freqInt_eq] at hξ1 hξ2 ⊢
        rw [Tile.freqInt_eq]
        exact dyadicInt_subset_of_inter (by omega : -P₁.k ≤ -P₂.k) ⟨ξ, hξ1, hξ2⟩
      exact hnle ((Tile.le_def P₂ P₁).mpr ⟨hsp, hfr⟩)
  have hshell_ex : ∀ P₀ ∈ tops, ∃ d : ℕ,
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((M - 1) * d) * μ * (2 : ℝ) ^ P₀.k ≤
        volume.real (ball P₀.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P₀.k) ∩
          (tileFullSet N P₀ ∩ G')) := fun P₀ hP₀ =>
    exists_mass_shell hM hN hG' hG'_fin hμ (htops P₀ hP₀).1
  let dOf : Tile → ℕ := fun P₀ =>
    if h : P₀ ∈ tops then Classical.choose (hshell_ex P₀ h) else 0
  let D : Finset ℕ := tops.toFinset.image dOf
  have hpart : (tops.map (fun P₀ => (2 : ℝ) ^ P₀.k)).sum =
      ∑ d ∈ D, ((tops.filter (fun P₀ => decide (dOf P₀ = d))).map
        (fun P₀ => (2 : ℝ) ^ P₀.k)).sum := by
    have hnodup : tops.Nodup := hdisj_rect.imp fun {P₁ P₂} hd hEq => by
      subst hEq
      have hx1 : dyadicCenter P₁.k P₁.n ∈ P₁.spatialInt := by
        rw [Tile.spatialInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
      have hξ1 : dyadicCenter (-P₁.k) P₁.m ∈ P₁.freqInt := by
        rw [Tile.freqInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
      exact Set.disjoint_left.mp hd (Set.mk_mem_prod hx1 hξ1) (Set.mk_mem_prod hx1 hξ1)
    rw [← List.sum_toFinset _ hnodup,
      ← Finset.sum_fiberwise_of_maps_to (g := dOf) (t := D)
        (fun P₀ hP₀ => Finset.mem_image_of_mem _ hP₀)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hfn : (tops.filter (fun P₀ => decide (dOf P₀ = d))).Nodup := hnodup.filter _
    rw [← List.sum_toFinset _ hfn]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext P₀; simp
  rw [hpart]
  have hd_bound : ∀ d ∈ D,
      ((tops.filter (fun P₀ => decide (dOf P₀ = d))).map (fun P₀ => (2 : ℝ) ^ P₀.k)).sum ≤
        32 * (2 : ℝ)⁻¹ ^ d * μ⁻¹ * volume.real G' := fun d _ => by
    let Ld := tops.filter (fun P₀ => decide (dOf P₀ = d))
    have hLd_sort : Ld.Pairwise (fun P₁ P₂ => P₂.k ≤ P₁.k) := (hpw.imp fun h => h.1).filter _
    have hLd_disj : Ld.Pairwise (fun P₁ P₂ =>
        Disjoint (P₁.spatialInt ×ˢ P₁.freqInt) (P₂.spatialInt ×ˢ P₂.freqInt)) :=
      hdisj_rect.filter _
    have hLd_shell : ∀ P₀ ∈ Ld,
        (1 / 2 : ℝ) * (2 : ℝ) ^ ((M - 1) * d) * μ * (2 : ℝ) ^ P₀.k ≤
          volume.real (ball P₀.spatialCenter ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ P₀.k) ∩
            (tileFullSet N P₀ ∩ G')) := fun P₀ hP₀ => by
      have hmem : P₀ ∈ tops := (List.mem_filter.mp hP₀).1
      have hdeq : dOf P₀ = d := of_decide_eq_true (List.mem_filter.mp hP₀).2
      rw [← hdeq]
      simp only [dOf, hmem, ↓reduceDIte]
      exact Classical.choose_spec (hshell_ex P₀ hmem)
    refine (sum_shell_vitali_le hM hN hG' hG'_fin hμ d Ld hLd_sort hLd_disj hLd_shell).trans ?_
    have hpow_le : (2 : ℝ)⁻¹ ^ ((M - 2) * d) ≤ (2 : ℝ)⁻¹ ^ d := by
      have hle : d ≤ (M - 2) * d := Nat.le_mul_of_pos_left d (by omega)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have hvol0 : 0 ≤ volume.real G' := ENNReal.toReal_nonneg
    gcongr
  calc ∑ d ∈ D, ((tops.filter (fun P₀ => decide (dOf P₀ = d))).map (fun P₀ => (2 : ℝ) ^ P₀.k)).sum
      ≤ ∑ d ∈ D, 32 * (2 : ℝ)⁻¹ ^ d * μ⁻¹ * volume.real G' := Finset.sum_le_sum hd_bound
    _ = (32 * μ⁻¹ * volume.real G') * ∑ d ∈ D, (2 : ℝ)⁻¹ ^ d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (32 * μ⁻¹ * volume.real G') * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_two_pow_le D)
          (by positivity [ENNReal.toReal_nonneg (a := volume G')])
    _ = 64 * μ⁻¹ * volume.real G' := by ring


end CarlesonHunt

end
