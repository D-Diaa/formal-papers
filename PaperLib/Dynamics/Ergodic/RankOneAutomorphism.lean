module

public import PaperLib.Dynamics.Ergodic.RankOneTower
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Rank-One Cutting-and-Stacking Automorphisms on `[0, ∞)`

Stagewise vertical translations on a rank-one tower, their global measurable limit on `[0, ∞)`
when total tower measures diverge to `+∞`, restriction away from the countable forward orbit of
`0` to a strict Borel automorphism `RankOne.Tower.aut` preserving `RankOne.halfLineVolume`,
almost-everywhere level shift identities, ergodicity (`RankOne.Tower.ergodic_aut`), and the
concrete ergodic witness `RankOne.ergodic_exampleTower_aut`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace RankOne

/-- Lebesgue measure restricted to the closed nonnegative half-line `[0, ∞)`. -/
noncomputable def halfLineVolume : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))

lemma halfLineVolume_def : halfLineVolume = volume.restrict (Set.Ici (0 : ℝ)) := by rfl

private lemma ae_eq_inter_left {μ : Measure ℝ} {A B C : Set ℝ} (h : B =ᵐ[μ] C) :
    (A ∩ B : Set ℝ) =ᵐ[μ] (A ∩ C : Set ℝ) := by
  filter_upwards [h] with x hx; exact and_congr_right fun _ ↦ hx

private noncomputable def piecewiseShift (S : ℕ → Set ℝ) (δ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => by classical exact if x ∈ S k then x + δ k else piecewiseShift S δ k x

private lemma measurable_piecewiseShift {S : ℕ → Set ℝ} (hS : ∀ k, MeasurableSet (S k))
    (δ : ℕ → ℝ) : ∀ k, Measurable (piecewiseShift S δ k)
  | 0 => measurable_id
  | k + 1 => by
    classical
    exact Measurable.ite (hS k) (measurable_id.add_const _) (measurable_piecewiseShift hS δ k)

private lemma piecewiseShift_apply {S : ℕ → Set ℝ} (δ : ℕ → ℝ) {l n : ℕ} {x : ℝ}
    (hdis : (Finset.range n : Set ℕ).PairwiseDisjoint S) (hl : l < n) (hx : x ∈ S l) :
    ∀ k, l < k → k ≤ n → piecewiseShift S δ k x = x + δ l
  | 0, hlk, _ => by omega
  | k + 1, hlk, hk => by
    classical simp only [piecewiseShift]
    by_cases heq : l = k
    · subst heq; simp [hx]
    · have hnot : x ∉ S k := fun hxk ↦ Set.disjoint_left.mp
        (hdis (Finset.mem_coe.mpr (Finset.mem_range.mpr hl))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) heq) hx hxk
      simp only [hnot, ↓reduceIte]
      exact piecewiseShift_apply δ hdis hl hx k (by omega) (by omega)

private lemma measurable_of_cover {U : ℕ → Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hUm : ∀ j, MeasurableSet (U j)) (hfm : ∀ j, Measurable (f j))
    (hfg : ∀ j x, x ∈ U j → g x = f j x) (hrest : ∀ x, x ∉ ⋃ j, U j → g x = x) :
    Measurable g := fun s hs ↦ by
  have hpre : g ⁻¹' s = ((⋃ j, U j)ᶜ ∩ s) ∪ ⋃ j : ℕ, (U j ∩ f j ⁻¹' s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_iUnion]
    by_cases hx : ∃ j, x ∈ U j
    · obtain ⟨j, hj⟩ := hx
      exact ⟨fun h ↦ Or.inr ⟨j, hj, by rwa [← hfg j x hj]⟩, fun h ↦ h.elim
        (fun ⟨hno, _⟩ ↦ absurd ⟨j, hj⟩ hno) (fun ⟨k, hk, hms⟩ ↦ by rwa [hfg k x hk])⟩
    · exact ⟨fun h ↦ Or.inl ⟨hx, by rwa [hrest x (by simpa using hx)] at h⟩, fun h ↦ h.elim
        (fun ⟨_, hxs⟩ ↦ by rwa [hrest x (by simpa using hx)])
        (fun ⟨j, hj, _⟩ ↦ absurd ⟨j, hj⟩ hx)⟩
  rw [hpre]
  exact ((MeasurableSet.iUnion hUm).compl.inter hs).union
    (MeasurableSet.iUnion fun j ↦ (hUm j).inter (hfm j hs))

namespace Tower

/-- Every stage-`j` level `l < T.height j` has `halfLineVolume` `ENNReal.ofReal (T.width j)`. -/
theorem halfLineVolume_level (T : Tower) {j l : ℕ} (hl : l < T.height j) :
    halfLineVolume (T.level j l) = ENNReal.ofReal (T.width j) := by
  have hsub : T.level j l ⊆ Set.Ici (0 : ℝ) :=
    (T.level_subset_towerSet hl).trans fun x hx ↦ ((T.mem_towerSet_iff j x).mp hx).1
  rw [halfLineVolume_def, Measure.restrict_apply (T.measurableSet_level j l),
    Set.inter_eq_left.mpr hsub, T.volume_level j l]

/-- The stage-`j` base has `halfLineVolume` equal to `ENNReal.ofReal (T.width j)`. -/
theorem halfLineVolume_base (T : Tower) (j : ℕ) :
    halfLineVolume (T.base j) = ENNReal.ofReal (T.width j) := by
  rw [T.base_def]; exact T.halfLineVolume_level (T.height_pos j)

/-- Stage-`j` vertical translation sending each non-top level `T.level j l` (`l + 1 < T.height j`)
onto `T.level j (l + 1)` and fixing all other points. -/
noncomputable def stageMap (T : Tower) (j : ℕ) (x : ℝ) : ℝ :=
  piecewiseShift (T.level j) (fun l ↦ T.levelLeft j (l + 1) - T.levelLeft j l) (T.height j - 1) x

lemma measurable_stageMap (T : Tower) (j : ℕ) : Measurable (T.stageMap j) :=
  measurable_piecewiseShift (T.measurableSet_level j) _ (T.height j - 1)

/-- Explicit translation formula for `T.stageMap j` on non-top levels. -/
theorem stageMap_apply_of_mem (T : Tower) {j l : ℕ} {x : ℝ}
    (hl : l + 1 < T.height j) (hx : x ∈ T.level j l) :
    T.stageMap j x = x + (T.levelLeft j (l + 1) - T.levelLeft j l) :=
  piecewiseShift_apply _ ((T.pairwiseDisjoint_level j).subset
    (Finset.coe_subset.mpr (Finset.range_mono (Nat.sub_le _ _))))
    (by omega) hx _ (by omega) le_rfl

private lemma stageMap_mem_level_succ (T : Tower) {j l : ℕ} {x : ℝ}
    (hl : l + 1 < T.height j) (hx : x ∈ T.level j l) : T.stageMap j x ∈ T.level j (l + 1) := by
  rw [T.stageMap_apply_of_mem hl hx, level_def]; rw [level_def] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Stagewise consistency: on any non-top level of stage `j`, `T.stageMap (j + 1)` agrees with
`T.stageMap j`. -/
theorem stageMap_succ_eq (T : Tower) {j l : ℕ} {x : ℝ}
    (hl : l + 1 < T.height j) (hx : x ∈ T.level j l) :
    T.stageMap (j + 1) x = T.stageMap j x := by
  have hl' : l < T.height j := Nat.lt_of_succ_lt hl
  have hsplit := hx; rw [T.level_split hl', Set.mem_iUnion] at hsplit; rcases hsplit with ⟨i, hxi⟩
  have := T.colOffset_add_height_lt_succ i.isLt; have := T.colOffset_succ_le_height i.isLt
  rw [T.stageMap_apply_of_mem (by omega) hxi, T.stageMap_apply_of_mem hl hx,
    add_assoc, T.levelLeft_succ_col i.isLt hl, T.levelLeft_succ_col i.isLt hl']; ring

/-- Coverage: because every subcolumn receives at least one spacer, every point of `T.towerSet j`
lies in a non-top level of stage `j + 1`. -/
theorem mem_level_succ_of_mem_towerSet (T : Tower) {j : ℕ} {x : ℝ} (hx : x ∈ T.towerSet j) :
    ∃ l, l + 1 < T.height (j + 1) ∧ x ∈ T.level (j + 1) l := by
  rw [← T.biUnion_level_eq_towerSet j, Set.mem_iUnion₂] at hx; rcases hx with ⟨r, hr, hxr⟩
  rw [Finset.mem_range] at hr; rw [T.level_split hr, Set.mem_iUnion] at hxr
  rcases hxr with ⟨i, hxi⟩
  have := T.colOffset_add_height_lt_succ i.isLt; have := T.colOffset_succ_le_height i.isLt
  exact ⟨T.colOffset j i + r, by omega, hxi⟩

private lemma stageMap_eq_of_le (T : Tower) {j k l : ℕ} {x : ℝ}
    (hl : l + 1 < T.height j) (hx : x ∈ T.level j l) (hjk : j ≤ k) :
    T.stageMap k x = T.stageMap j x := by
  suffices ∃ l', l' + 1 < T.height k ∧ x ∈ T.level k l' ∧ T.stageMap k x = T.stageMap j x from
    this.choose_spec.2.2
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨l, hl, hx, rfl⟩
  | succ k _ ih =>
    rcases ih with ⟨l', hl', hxl', hmap⟩
    have hsplit := hxl'; rw [T.level_split (Nat.lt_of_succ_lt hl'), Set.mem_iUnion] at hsplit
    rcases hsplit with ⟨i, hxi⟩
    have := T.colOffset_add_height_lt_succ i.isLt; have := T.colOffset_succ_le_height i.isLt
    exact ⟨T.colOffset k i + l', by omega, hxi, by rw [T.stageMap_succ_eq hl' hxl', hmap]⟩

private noncomputable def stageInv (T : Tower) (j : ℕ) (y : ℝ) : ℝ :=
  piecewiseShift (fun l ↦ T.level j (l + 1))
    (fun l ↦ T.levelLeft j l - T.levelLeft j (l + 1)) (T.height j - 1) y

private lemma measurable_stageInv (T : Tower) (j : ℕ) : Measurable (T.stageInv j) :=
  measurable_piecewiseShift (fun l ↦ T.measurableSet_level j (l + 1)) _ (T.height j - 1)

private lemma stageInv_apply_of_mem (T : Tower) {j l : ℕ} {y : ℝ}
    (hl : l + 1 < T.height j) (hy : y ∈ T.level j (l + 1)) :
    T.stageInv j y = y + (T.levelLeft j l - T.levelLeft j (l + 1)) :=
  piecewiseShift_apply (S := fun l ↦ T.level j (l + 1)) _ (fun _ h₁ _ h₂ hne ↦ by
    rw [Finset.coe_range, Set.mem_Iio] at h₁ h₂
    exact T.disjoint_level (by omega) (by omega) (by omega)) (by omega) hy _ (by omega) le_rfl

private lemma stageInv_mem_level (T : Tower) {j l : ℕ} {y : ℝ}
    (hl : l + 1 < T.height j) (hy : y ∈ T.level j (l + 1)) : T.stageInv j y ∈ T.level j l := by
  rw [T.stageInv_apply_of_mem hl hy, level_def]; rw [level_def] at hy
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma stageInv_eq_of_le (T : Tower) {j k l : ℕ} {y : ℝ}
    (hl : l + 1 < T.height j) (hy : y ∈ T.level j (l + 1)) (hjk : j ≤ k) :
    T.stageInv k y = T.stageInv j y := by
  suffices ∃ l', l' + 1 < T.height k ∧ y ∈ T.level k (l' + 1) ∧ T.stageInv k y = T.stageInv j y
    from this.choose_spec.2.2
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨l, hl, hy, rfl⟩
  | succ k _ ih =>
    rcases ih with ⟨l', hl', hyl', hmap⟩
    have hsplit := hyl'; rw [T.level_split hl', Set.mem_iUnion] at hsplit
    rcases hsplit with ⟨i, hyi⟩
    have := T.colOffset_add_height_lt_succ i.isLt; have := T.colOffset_succ_le_height i.isLt
    have hyi' : y ∈ T.level (k + 1) (T.colOffset k i + l' + 1) := by simpa [add_assoc] using hyi
    refine ⟨T.colOffset k i + l', by omega, hyi', ?_⟩
    rw [T.stageInv_apply_of_mem (by omega) hyi', ← hmap, T.stageInv_apply_of_mem hl' hyl',
      add_assoc, T.levelLeft_succ_col i.isLt hl',
      T.levelLeft_succ_col i.isLt (Nat.lt_of_succ_lt hl')]; ring

private lemma notMem_base_of_mem_level_succ (T : Tower) {j l : ℕ} {y : ℝ}
    (hl : l + 1 < T.height j) (hy : y ∈ T.level j (l + 1)) : y ∉ T.base j := fun hyb ↦ by
  rw [T.base_def] at hyb
  exact Set.disjoint_left.mp (T.disjoint_level hl (T.height_pos j) (Nat.succ_ne_zero l)) hy hyb

private lemma exists_level_succ_of_mem_diff_base (T : Tower) {j : ℕ} {y : ℝ}
    (hy : y ∈ T.towerSet j \ T.base j) : ∃ l, l + 1 < T.height j ∧ y ∈ T.level j (l + 1) := by
  have hmem := hy.1; rw [← T.biUnion_level_eq_towerSet j, Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨m, hm, hym⟩; rw [Finset.mem_range] at hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ hy.2 (by rwa [base_def, ← h]))
  exact ⟨l, hm, hym⟩

private lemma exists_mem_towerSet (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) : ∃ j, x ∈ T.towerSet j := by
  obtain ⟨j, hj⟩ := (tendsto_atTop.mp hInf (x + 1)).exists
  exact ⟨j, (T.mem_towerSet_iff j x).mpr ⟨hx, by linarith⟩⟩

private lemma exists_mem_towerSet_diff_base (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {y : ℝ} (hy : 0 < y) :
    ∃ j, y ∈ T.towerSet j \ T.base j := by
  obtain ⟨j₁, hj₁⟩ := (tendsto_atTop.mp hInf (y + 1)).exists
  obtain ⟨j₂, hj₂⟩ := (T.tendsto_width_zero.eventually (Iio_mem_nhds hy)).exists
  refine ⟨max j₁ j₂, (T.mem_towerSet_iff _ y).mpr ⟨hy.le, lt_of_lt_of_le (by linarith)
    (hj₁.trans (T.strictMono_towerMeasure.monotone (le_max_left j₁ j₂)))⟩, fun hyb ↦ ?_⟩
  rw [T.base_eq_Ico] at hyb
  exact not_lt.mpr ((T.width_antitone (le_max_right j₁ j₂)).trans hj₂.le) hyb.2

/-- Global cutting-and-stacking map on `ℝ` for an infinite-measure tower: for `x ≥ 0`, it picks
the least stage `j` with `x ∈ T.towerSet j` and applies `T.stageMap (j + 1) x`; for `x < 0`, it
is the identity. -/
noncomputable def rawMap (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) (x : ℝ) : ℝ := by
  classical
  exact if hx : 0 ≤ x then T.stageMap (Nat.find (T.exists_mem_towerSet hInf hx) + 1) x else x

/-- On any non-top level `T.level j l`, `T.rawMap hInf` agrees with `T.stageMap j`. -/
theorem rawMap_eq_stageMap_of_mem_level (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {j l : ℕ} {x : ℝ} (hl : l + 1 < T.height j) (hx : x ∈ T.level j l) :
    T.rawMap hInf x = T.stageMap j x := by
  classical
  have hxt := T.level_subset_towerSet (Nat.lt_of_succ_lt hl) hx
  have hx0 := ((T.mem_towerSet_iff j x).mp hxt).1
  simp only [rawMap, hx0, ↓reduceDIte]
  obtain ⟨_, hl₀, hxl₀⟩ := T.mem_level_succ_of_mem_towerSet
    (Nat.find_spec (T.exists_mem_towerSet hInf hx0))
  rcases (Nat.find_min' (T.exists_mem_towerSet hInf hx0) hxt).eq_or_lt with heq | hlt
  · rw [heq]; exact T.stageMap_succ_eq hl hx
  · exact (T.stageMap_eq_of_le hl₀ hxl₀ (Nat.add_one_le_iff.mpr hlt)).symm

/-- On every stage tower set `T.towerSet j`, `T.rawMap hInf` agrees with `T.stageMap (j + 1)`. -/
theorem rawMap_eq_stageMap_succ_of_mem_towerSet (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {j : ℕ} {x : ℝ} (hx : x ∈ T.towerSet j) :
    T.rawMap hInf x = T.stageMap (j + 1) x := by
  obtain ⟨_, hl, hxl⟩ := T.mem_level_succ_of_mem_towerSet hx
  exact T.rawMap_eq_stageMap_of_mem_level hInf hl hxl

/-- The global map `T.rawMap hInf` is Borel measurable. -/
theorem measurable_rawMap (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    Measurable (T.rawMap hInf) :=
  measurable_of_cover T.measurableSet_towerSet (fun j ↦ T.measurable_stageMap (j + 1))
    (fun _ _ hx ↦ T.rawMap_eq_stageMap_succ_of_mem_towerSet hInf hx) fun x hx ↦ by
      classical
      have hneg : ¬ 0 ≤ x := fun h0 ↦ hx (Set.mem_iUnion.mpr (T.exists_mem_towerSet hInf h0))
      simp [rawMap, hneg]

private noncomputable def rawInv (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    (y : ℝ) : ℝ := by
  classical
  exact if hy : 0 < y then
    T.stageInv (Nat.find (T.exists_mem_towerSet_diff_base hInf hy)) y
  else y

private lemma rawInv_eq_stageInv_of_mem_level_succ (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {j l : ℕ} {y : ℝ}
    (hl : l + 1 < T.height j) (hy : y ∈ T.level j (l + 1)) :
    T.rawInv hInf y = T.stageInv j y := by
  classical
  have hyt := T.level_subset_towerSet hl hy; have hynot := T.notMem_base_of_mem_level_succ hl hy
  have hy0 := ((T.mem_towerSet_iff j y).mp hyt).1
  have hypos : 0 < y := lt_of_le_of_ne hy0 fun h ↦
    hynot (by rw [T.base_eq_Ico, ← h]; exact ⟨le_rfl, T.width_pos j⟩)
  simp only [rawInv, hypos, ↓reduceDIte]
  obtain ⟨_, hl₀, hyl₀⟩ := T.exists_level_succ_of_mem_diff_base
    (Nat.find_spec (T.exists_mem_towerSet_diff_base hInf hypos))
  exact (T.stageInv_eq_of_le hl₀ hyl₀ (Nat.find_min' _ ⟨hyt, hynot⟩)).symm

private lemma measurable_rawInv (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    Measurable (T.rawInv hInf) :=
  measurable_of_cover (fun j ↦ (T.measurableSet_towerSet j).diff (T.measurableSet_base j))
    T.measurable_stageInv (fun _ _ hy ↦ by
      obtain ⟨_, hl, hyl⟩ := T.exists_level_succ_of_mem_diff_base hy
      exact T.rawInv_eq_stageInv_of_mem_level_succ hInf hl hyl) fun y hy ↦ by
      classical
      have hle : ¬ 0 < y := fun hp ↦
        hy (Set.mem_iUnion.mpr (T.exists_mem_towerSet_diff_base hInf hp))
      simp [rawInv, hle]

private lemma rawMap_mem_Ioi (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) : 0 < T.rawMap hInf x := by
  obtain ⟨j, hxt⟩ := T.exists_mem_towerSet hInf hx
  obtain ⟨_, hl, hxl⟩ := T.mem_level_succ_of_mem_towerSet hxt
  rw [T.rawMap_eq_stageMap_of_mem_level hInf hl hxl]; have hy := T.stageMap_mem_level_succ hl hxl
  have hy0 := ((T.mem_towerSet_iff (j + 1) _).mp (T.level_subset_towerSet hl hy)).1
  exact lt_of_le_of_ne hy0 fun h ↦
    T.notMem_base_of_mem_level_succ hl hy
      (by rw [T.base_eq_Ico, ← h]; exact ⟨le_rfl, T.width_pos (j + 1)⟩)

private lemma rawInv_rawMap_of_nonneg (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) : T.rawInv hInf (T.rawMap hInf x) = x := by
  obtain ⟨_, hxt⟩ := T.exists_mem_towerSet hInf hx
  obtain ⟨_, hl, hxl⟩ := T.mem_level_succ_of_mem_towerSet hxt
  rw [T.rawMap_eq_stageMap_of_mem_level hInf hl hxl]; have hy := T.stageMap_mem_level_succ hl hxl
  rw [T.rawInv_eq_stageInv_of_mem_level_succ hInf hl hy,
    T.stageInv_apply_of_mem hl hy, T.stageMap_apply_of_mem hl hxl]; ring

private lemma rawInv_mem_Ici (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {y : ℝ} (hy : 0 < y) : 0 ≤ T.rawInv hInf y := by
  obtain ⟨_, hj⟩ := T.exists_mem_towerSet_diff_base hInf hy
  obtain ⟨_, hl, hyl⟩ := T.exists_level_succ_of_mem_diff_base hj
  rw [T.rawInv_eq_stageInv_of_mem_level_succ hInf hl hyl]
  exact ((T.mem_towerSet_iff _ _).mp
    (T.level_subset_towerSet (Nat.lt_of_succ_lt hl) (T.stageInv_mem_level hl hyl))).1

private lemma rawMap_rawInv_of_pos (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {y : ℝ} (hy : 0 < y) : T.rawMap hInf (T.rawInv hInf y) = y := by
  obtain ⟨_, hj⟩ := T.exists_mem_towerSet_diff_base hInf hy
  obtain ⟨_, hl, hyl⟩ := T.exists_level_succ_of_mem_diff_base hj
  rw [T.rawInv_eq_stageInv_of_mem_level_succ hInf hl hyl]; have hx := T.stageInv_mem_level hl hyl
  rw [T.rawMap_eq_stageMap_of_mem_level hInf hl hx,
    T.stageMap_apply_of_mem hl hx, T.stageInv_apply_of_mem hl hyl]; ring

/-- The map `T.rawMap hInf` restricts to a bijection from `[0, ∞)` onto `(0, ∞)`. -/
theorem rawMap_bijOn_Ici_Ioi (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    Set.BijOn (T.rawMap hInf) (Set.Ici 0) (Set.Ioi 0) :=
  ⟨fun _ hx ↦ T.rawMap_mem_Ioi hInf hx, fun _ hx₁ _ hx₂ heq ↦ by
      rw [← T.rawInv_rawMap_of_nonneg hInf hx₁, ← T.rawInv_rawMap_of_nonneg hInf hx₂, heq],
   fun y hy ↦ ⟨T.rawInv hInf y, T.rawInv_mem_Ici hInf hy, T.rawMap_rawInv_of_pos hInf hy⟩⟩

/-- The map `T.rawMap hInf` preserves `halfLineVolume`. -/
theorem measurePreserving_rawMap (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    MeasurePreserving (T.rawMap hInf) halfLineVolume halfLineVolume := by
  refine ⟨T.measurable_rawMap hInf, ?_⟩
  ext s hs; rw [Measure.map_apply (T.measurable_rawMap hInf) hs]
  let B : ℕ → Set ℝ := fun j ↦ T.towerSet j \ T.base j
  have hB_mono : Monotone B := fun _ _ hle x hy ↦ by
    have hx := (T.mem_towerSet_iff _ x).mp hy.1
    refine ⟨(T.mem_towerSet_iff _ x).mpr
      ⟨hx.1, lt_of_lt_of_le hx.2 (T.strictMono_towerMeasure.monotone hle)⟩, fun hyb ↦ hy.2 ?_⟩
    rw [T.base_eq_Ico] at hyb ⊢; exact ⟨hyb.1, lt_of_lt_of_le hyb.2 (T.width_antitone hle)⟩
  have hB_union : (⋃ j : ℕ, B j) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_iUnion, Set.mem_Ioi]
    exact ⟨fun ⟨j, hy⟩ ↦ lt_of_le_of_ne ((T.mem_towerSet_iff j y).mp hy.1).1 fun h ↦
        hy.2 (by rw [T.base_eq_Ico, ← h]; exact ⟨le_rfl, T.width_pos j⟩),
      T.exists_mem_towerSet_diff_base hInf⟩
  have hstep : ∀ j, halfLineVolume (T.rawMap hInf ⁻¹' (s ∩ B j)) = volume (s ∩ B j) := fun j ↦ by
    have hB_eq : B j = ⋃ l ∈ Finset.range (T.height j - 1), T.level j (l + 1) := by
      ext y; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun hy ↦ by obtain ⟨l, hl, hyl⟩ := T.exists_level_succ_of_mem_diff_base hy
                         exact ⟨l, by omega, hyl⟩,
        fun ⟨l, hl, hyl⟩ ↦ ⟨T.level_subset_towerSet (by omega) hyl,
          T.notMem_base_of_mem_level_succ (by omega) hyl⟩⟩
    have hsh_sub : ∀ l, (fun x ↦ x + (T.levelLeft j (l + 1) - T.levelLeft j l)) ⁻¹'
        (s ∩ T.level j (l + 1)) ⊆ T.level j l := fun _ _ hx ↦ by
      rw [Set.mem_preimage, Set.mem_inter_iff, level_def] at hx; rw [level_def]
      exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hpre_eq : T.rawMap hInf ⁻¹' (s ∩ B j) ∩ Set.Ici 0 =
        ⋃ l ∈ Finset.range (T.height j - 1),
          (fun x ↦ x + (T.levelLeft j (l + 1) - T.levelLeft j l)) ⁻¹'
            (s ∩ T.level j (l + 1)) := by
      ext x; simp only [hB_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
        Finset.mem_range, Set.mem_Ici, exists_prop]
      refine ⟨fun ⟨⟨hxs, l, hl, hxl⟩, hx0⟩ ↦ ?_, fun ⟨l, hl, hxs, hxl⟩ ↦ ?_⟩
      · have hl' : l + 1 < T.height j := by omega
        have hxmem : x ∈ T.level j l := by
          have := T.stageInv_mem_level hl' hxl
          rwa [← T.rawInv_eq_stageInv_of_mem_level_succ hInf hl' hxl,
            T.rawInv_rawMap_of_nonneg hInf hx0] at this
        have hm := (T.rawMap_eq_stageMap_of_mem_level hInf hl' hxmem).trans
          (T.stageMap_apply_of_mem hl' hxmem)
        exact ⟨l, hl, by rwa [← hm], by rwa [← hm]⟩
      · have hl' : l + 1 < T.height j := by omega
        have hxmem : x ∈ T.level j l := hsh_sub l ⟨hxs, hxl⟩
        have hm := (T.rawMap_eq_stageMap_of_mem_level hInf hl' hxmem).trans
          (T.stageMap_apply_of_mem hl' hxmem)
        exact ⟨⟨by rwa [hm], l, hl, by rwa [hm]⟩,
          ((T.mem_towerSet_iff j x).mp
            (T.level_subset_towerSet (Nat.lt_of_succ_lt hl') hxmem)).1⟩
    rw [halfLineVolume_def, Measure.restrict_apply
      (T.measurable_rawMap hInf (hs.inter ((T.measurableSet_towerSet j).diff
        (T.measurableSet_base j)))), hpre_eq, hB_eq, Set.inter_iUnion₂,
      measure_biUnion_finset (fun l₁ h₁ l₂ h₂ hne ↦ by
        rw [Finset.coe_range, Set.mem_Iio] at h₁ h₂
        exact (T.disjoint_level (by omega) (by omega) hne).mono (hsh_sub l₁) (hsh_sub l₂))
        (fun l _ ↦ measurable_add_const _ (hs.inter (T.measurableSet_level j (l + 1)))),
      measure_biUnion_finset (fun _ h₁ _ h₂ hne ↦ by
        rw [Finset.coe_range, Set.mem_Iio] at h₁ h₂
        exact (T.disjoint_level (by omega) (by omega) (by omega)).mono
          Set.inter_subset_right Set.inter_subset_right)
        (fun l _ ↦ hs.inter (T.measurableSet_level j (l + 1)))]
    exact Finset.sum_congr rfl fun l _ ↦ (measurePreserving_add_right volume _).measure_preimage
      (hs.inter (T.measurableSet_level j (l + 1))).nullMeasurableSet
  have h1 := tendsto_measure_iUnion_atTop (μ := halfLineVolume)
    (s := fun j ↦ T.rawMap hInf ⁻¹' (s ∩ B j))
    (fun _ _ hle ↦ Set.preimage_mono (Set.inter_subset_inter_right s (hB_mono hle)))
  simp only [Function.comp_def, hstep] at h1
  have heq := tendsto_nhds_unique h1 (tendsto_measure_iUnion_atTop (μ := volume)
    (s := fun j ↦ s ∩ B j) (fun _ _ hle ↦ Set.inter_subset_inter_right s (hB_mono hle)))
  rw [← Set.preimage_iUnion, ← Set.inter_iUnion, hB_union] at heq
  have hlhs : halfLineVolume (T.rawMap hInf ⁻¹' (s ∩ Set.Ioi 0)) =
      halfLineVolume (T.rawMap hInf ⁻¹' s) := by
    rw [halfLineVolume_def, Measure.restrict_apply (T.measurable_rawMap hInf
      (hs.inter measurableSet_Ioi)), Measure.restrict_apply (T.measurable_rawMap hInf hs)]
    congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Ioi]
    exact ⟨fun ⟨⟨h, _⟩, h0⟩ ↦ ⟨h, h0⟩, fun ⟨h, h0⟩ ↦ ⟨⟨h, T.rawMap_mem_Ioi hInf h0⟩, h0⟩⟩
  have hrhs : volume (s ∩ Set.Ioi 0) = halfLineVolume s := by
    rw [halfLineVolume_def, Measure.restrict_apply hs]
    exact measure_eq_measure_of_null_sdiff
      (Set.inter_subset_inter_right s Set.Ioi_subset_Ici_self)
      (measure_mono_null (fun _ hx ↦ Set.mem_singleton_iff.mpr
        (le_antisymm (not_lt.mp fun h ↦ hx.2 ⟨hx.1.1, h⟩) hx.1.2)) Real.volume_singleton)
  rw [← hlhs, heq, hrhs]

/-- Forward orbit of `0` under `T.rawMap hInf`. -/
noncomputable def orbitZero (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) : Set ℝ :=
  Set.range fun k : ℕ ↦ (T.rawMap hInf)^[k] 0

lemma orbitZero_def (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    T.orbitZero hInf = Set.range fun k : ℕ ↦ (T.rawMap hInf)^[k] 0 := by rfl

/-- Zero belongs to `T.orbitZero hInf`. -/
@[simp] theorem zero_mem_orbitZero (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    (0 : ℝ) ∈ T.orbitZero hInf := ⟨0, rfl⟩

theorem countable_orbitZero (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    (T.orbitZero hInf).Countable := Set.countable_range _

lemma measurableSet_orbitZero (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    MeasurableSet (T.orbitZero hInf) := (T.countable_orbitZero hInf).measurableSet

theorem volume_orbitZero (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    volume (T.orbitZero hInf) = 0 := (T.countable_orbitZero hInf).measure_zero volume

theorem halfLineVolume_orbitZero (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    halfLineVolume (T.orbitZero hInf) = 0 := by
  rw [halfLineVolume_def, Measure.restrict_apply (T.measurableSet_orbitZero hInf)]
  exact measure_mono_null Set.inter_subset_left (T.volume_orbitZero hInf)

private lemma iterate_rawMap_zero_nonneg (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    ∀ k : ℕ, 0 ≤ (T.rawMap hInf)^[k] 0
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (T.rawMap_mem_Ioi hInf (T.iterate_rawMap_zero_nonneg hInf k)).le

private lemma rawMap_mem_goodSet (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf) :
    T.rawMap hInf x ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf := by
  refine ⟨(T.rawMap_mem_Ioi hInf hx.1).le, ?_⟩
  rintro ⟨k, hk⟩; cases k with
  | zero => exact (T.rawMap_mem_Ioi hInf hx.1).ne' hk.symm
  | succ k =>
    dsimp only at hk; rw [Function.iterate_succ_apply'] at hk
    exact hx.2 ⟨k, (T.rawMap_bijOn_Ici_Ioi hInf).injOn
      (T.iterate_rawMap_zero_nonneg hInf k) hx.1 hk⟩

private lemma rawInv_mem_goodSet (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf) :
    T.rawInv hInf y ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf := by
  have hypos : 0 < y := lt_of_le_of_ne hy.1 fun h ↦ hy.2 ⟨0, h⟩
  refine ⟨T.rawInv_mem_Ici hInf hypos, ?_⟩
  rintro ⟨k, hk⟩; refine hy.2 ⟨k + 1, ?_⟩
  dsimp only at hk ⊢; rw [Function.iterate_succ_apply', hk, T.rawMap_rawInv_of_pos hInf hypos]

/-- Strict Borel automorphism on `ℝ` realizing the cutting-and-stacking transformation: it equals
`T.rawMap hInf` on `[0, ∞) \ T.orbitZero hInf` and the identity elsewhere. -/
noncomputable def aut (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) : ℝ ≃ᵐ ℝ where
  toFun x := by
    classical exact if x ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf then T.rawMap hInf x else x
  invFun y := by
    classical exact if y ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf then T.rawInv hInf y else y
  left_inv x := by
    classical by_cases hx : x ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf
    · simp only [hx, T.rawMap_mem_goodSet hInf hx, ↓reduceIte,
        T.rawInv_rawMap_of_nonneg hInf hx.1]
    · simp [hx]
  right_inv y := by
    classical by_cases hy : y ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf
    · have hypos : 0 < y := lt_of_le_of_ne hy.1 fun h ↦ hy.2 ⟨0, h⟩
      simp only [hy, T.rawInv_mem_goodSet hInf hy, ↓reduceIte, T.rawMap_rawInv_of_pos hInf hypos]
    · simp [hy]
  measurable_toFun := by
    classical
    exact Measurable.ite (p := fun x ↦ x ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf)
      (measurableSet_Ici.diff (T.measurableSet_orbitZero hInf))
      (T.measurable_rawMap hInf) measurable_id
  measurable_invFun := by
    classical
    exact Measurable.ite (p := fun y ↦ y ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf)
      (measurableSet_Ici.diff (T.measurableSet_orbitZero hInf))
      (T.measurable_rawInv hInf) measurable_id

lemma aut_apply_of_mem (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∉ T.orbitZero hInf) : T.aut hInf x = T.rawMap hInf x := by
  classical
  have h : x ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf := ⟨hx0, hx⟩
  change (if x ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf then T.rawMap hInf x else x) = _; simp [h]

lemma aut_apply_of_notMem (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {x : ℝ} (hx : x ∉ Set.Ici (0 : ℝ) \ T.orbitZero hInf) : T.aut hInf x = x := by
  classical
  change (if x ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf then T.rawMap hInf x else x) = _; simp [hx]

private lemma aut_symm_apply_of_mem (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf) :
    (T.aut hInf).symm y = T.rawInv hInf y := by
  classical
  change (if y ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf then T.rawInv hInf y else y) = _; simp [hy]

private lemma aut_symm_apply_of_notMem (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {y : ℝ} (hy : y ∉ Set.Ici (0 : ℝ) \ T.orbitZero hInf) : (T.aut hInf).symm y = y := by
  classical
  change (if y ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf then T.rawInv hInf y else y) = _; simp [hy]

/-- The automorphism `T.aut hInf` fixes `0`. -/
@[simp] theorem aut_zero (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    T.aut hInf 0 = 0 :=
  T.aut_apply_of_notMem hInf fun h ↦ h.2 (T.zero_mem_orbitZero hInf)

/-- The automorphism `T.aut hInf` preserves nonnegativity. -/
theorem aut_nonneg (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T.aut hInf x := by
  by_cases h : x ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf
  · rw [T.aut_apply_of_mem hInf h.1 h.2]; exact (T.rawMap_mem_Ioi hInf h.1).le
  · rw [T.aut_apply_of_notMem hInf h]; exact hx

/-- The inverse automorphism `(T.aut hInf).symm` preserves nonnegativity. -/
theorem aut_symm_nonneg (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ (T.aut hInf).symm y := by
  by_cases h : y ∈ Set.Ici (0 : ℝ) \ T.orbitZero hInf
  · rw [T.aut_symm_apply_of_mem hInf h]; exact (T.rawInv_mem_goodSet hInf h).1
  · rw [T.aut_symm_apply_of_notMem hInf h]; exact hy

/-- The automorphism `T.aut hInf` agrees `halfLineVolume`-a.e. with `T.rawMap hInf`. -/
theorem aut_ae_eq_rawMap (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    (T.aut hInf : ℝ → ℝ) =ᵐ[halfLineVolume] T.rawMap hInf := by
  have h1 : ∀ᵐ x ∂halfLineVolume, 0 ≤ x := by
    rw [halfLineVolume_def, ae_restrict_iff' measurableSet_Ici]
    exact Eventually.of_forall fun _ hx ↦ hx
  filter_upwards [h1, compl_mem_ae_iff.mpr (T.halfLineVolume_orbitZero hInf)] with _ hx0 hx using
    T.aut_apply_of_mem hInf hx0 hx

/-- The automorphism `T.aut hInf` preserves `halfLineVolume`. -/
theorem measurePreserving_aut (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    MeasurePreserving (T.aut hInf) halfLineVolume halfLineVolume :=
  ⟨(T.aut hInf).measurable, by
    rw [Measure.map_congr (T.aut_ae_eq_rawMap hInf), (T.measurePreserving_rawMap hInf).map_eq]⟩

/-- The inverse automorphism `(T.aut hInf).symm` preserves `halfLineVolume`. -/
theorem measurePreserving_aut_symm (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    MeasurePreserving (T.aut hInf).symm halfLineVolume halfLineVolume :=
  (T.measurePreserving_aut hInf).symm

/-- For any measurable equivalence iterate, forward image equals preimage under the inverse
iterate. -/
theorem aut_iterate_image_eq_preimage (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (k : ℕ) (s : Set ℝ) :
    ((T.aut hInf)^[k]) '' s = ((T.aut hInf).symm^[k]) ⁻¹' s := by
  have hL := Function.LeftInverse.iterate (T.aut hInf).symm_apply_apply k
  have hR := Function.RightInverse.iterate (T.aut hInf).apply_symm_apply k
  ext y; exact ⟨fun ⟨x, hxs, hxy⟩ ↦ by rw [Set.mem_preimage, ← hxy, hL x]; exact hxs,
    fun hy ↦ ⟨((T.aut hInf).symm^[k]) y, hy, hR y⟩⟩

/-- Exact one-step action of `T.aut hInf` on non-top levels away from `T.orbitZero hInf`. -/
theorem aut_image_level_diff_orbitZero (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {j l : ℕ} (hl : l + 1 < T.height j) :
    (T.aut hInf) '' (T.level j l \ T.orbitZero hInf) = T.level j (l + 1) \ T.orbitZero hInf := by
  ext y; refine ⟨fun ⟨x, ⟨hxl, hxnot⟩, hxy⟩ ↦ ?_, fun ⟨hyl, hynot⟩ ↦ ?_⟩
  · subst hxy
    have hx0 := ((T.mem_towerSet_iff j x).mp
      (T.level_subset_towerSet (Nat.lt_of_succ_lt hl) hxl)).1
    rw [T.aut_apply_of_mem hInf hx0 hxnot]
    exact ⟨by rw [T.rawMap_eq_stageMap_of_mem_level hInf hl hxl]
              exact T.stageMap_mem_level_succ hl hxl,
      (T.rawMap_mem_goodSet hInf ⟨hx0, hxnot⟩).2⟩
  · have hy0 := ((T.mem_towerSet_iff j y).mp (T.level_subset_towerSet hl hyl)).1
    refine ⟨(T.aut hInf).symm y, ⟨?_, ?_⟩, (T.aut hInf).apply_symm_apply y⟩
    · rw [T.aut_symm_apply_of_mem hInf ⟨hy0, hynot⟩,
        T.rawInv_eq_stageInv_of_mem_level_succ hInf hl hyl]
      exact T.stageInv_mem_level hl hyl
    · rw [T.aut_symm_apply_of_mem hInf ⟨hy0, hynot⟩]
      exact (T.rawInv_mem_goodSet hInf ⟨hy0, hynot⟩).2

/-- Exact `k`-step action of `T.aut hInf` on levels away from `T.orbitZero hInf`. -/
theorem aut_iterate_image_level_diff_orbitZero (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {j l k : ℕ} (hlk : l + k < T.height j) :
    ((T.aut hInf)^[k]) '' (T.level j l \ T.orbitZero hInf) =
      T.level j (l + k) \ T.orbitZero hInf := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Set.image_comp, ih (by omega),
      T.aut_image_level_diff_orbitZero hInf (by omega), add_assoc]

/-- Almost-everywhere `k`-step image of a tower level under `T.aut hInf`. -/
theorem aut_iterate_level_ae (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {j l k : ℕ} (hlk : l + k < T.height j) :
    (((T.aut hInf)^[k]) '' T.level j l : Set ℝ) =ᵐ[halfLineVolume] T.level j (l + k) := by
  rw [ae_eq_set]; have hdiff := T.aut_iterate_image_level_diff_orbitZero hInf hlk
  have hnull₁ : halfLineVolume (((T.aut hInf)^[k]) '' T.orbitZero hInf) = 0 := by
    rw [T.aut_iterate_image_eq_preimage hInf k]
    exact ((T.measurePreserving_aut_symm hInf).iterate k).quasiMeasurePreserving.preimage_null
      (T.halfLineVolume_orbitZero hInf)
  refine ⟨measure_mono_null (fun _ hy ↦ ?_) hnull₁,
    measure_mono_null (fun y hy ↦ ?_) (T.halfLineVolume_orbitZero hInf)⟩
  · rcases hy.1 with ⟨x, hxl, rfl⟩; by_contra hnot
    exact hy.2 (show ((T.aut hInf)^[k]) x ∈ T.level j (l + k) \ T.orbitZero hInf from
      hdiff ▸ ⟨x, ⟨hxl, fun h ↦ hnot ⟨x, h, rfl⟩⟩, rfl⟩).1
  · by_contra hnot
    rcases (show y ∈ ((T.aut hInf)^[k]) '' (T.level j l \ T.orbitZero hInf) from
      hdiff.symm ▸ ⟨hy.1, hnot⟩) with ⟨x, hxl, rfl⟩
    exact hy.2 ⟨x, hxl.1, rfl⟩

/-- Almost-everywhere one-step image of a non-top tower level under `T.aut hInf`. -/
theorem aut_image_level_ae (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop)
    {j l : ℕ} (hl : l + 1 < T.height j) :
    ((T.aut hInf) '' T.level j l : Set ℝ) =ᵐ[halfLineVolume] T.level j (l + 1) := by
  simpa using T.aut_iterate_level_ae hInf (k := 1) hl

private lemma measure_inter_level_eq_const_mul (T : Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) {A : Set ℝ}
    (hAm : MeasurableSet A) (hAinv : (T.aut hInf) ⁻¹' A = A) :
    ∀ j l, l < T.height j →
      halfLineVolume (A ∩ T.level j l) =
        halfLineVolume (A ∩ T.base 0) * ENNReal.ofReal (T.width j) := by
  have hAinv' : (T.aut hInf).symm ⁻¹' A = A := by
    ext y; conv_lhs => rw [Set.mem_preimage, ← hAinv]
    rw [Set.mem_preimage, (T.aut hInf).apply_symm_apply]
  have hinv_symm : ∀ k, ((T.aut hInf).symm^[k]) ⁻¹' A = A := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ', Set.preimage_comp, hAinv', ih]
  have hlevel_eq_base : ∀ j l, l < T.height j →
      halfLineVolume (A ∩ T.level j l) = halfLineVolume (A ∩ T.base j) := fun j l hl ↦ by
    have hae := T.aut_iterate_level_ae hInf (j := j) (l := 0) (k := l) (by simpa using hl)
    rw [zero_add, ← base_def] at hae; rw [← measure_congr (ae_eq_inter_left (A := A) hae),
      T.aut_iterate_image_eq_preimage hInf l]
    conv_lhs => rw [← hinv_symm l, ← Set.preimage_inter]
    exact ((T.measurePreserving_aut_symm hInf).iterate l).measure_preimage
      (hAm.inter (T.measurableSet_base j)).nullMeasurableSet
  have hbase_eq : ∀ j, halfLineVolume (A ∩ T.base j) =
      halfLineVolume (A ∩ T.base 0) * ENNReal.ofReal (T.width j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : ∀ i : Fin (T.cuts j), T.colOffset j i < T.height (j + 1) := fun i ↦ by
        rw [← T.colOffset_cuts j]; exact T.strictMono_colOffset j i.isLt
      have hsum : halfLineVolume (A ∩ T.base j) =
          (T.cuts j : ℝ≥0∞) * halfLineVolume (A ∩ T.base (j + 1)) := by
        rw [base_def, T.level_split (T.height_pos j), Set.inter_iUnion]
        simp only [add_zero]
        rw [measure_iUnion (fun i₁ i₂ hne ↦ (T.disjoint_level (hlt i₁) (hlt i₂)
            ((T.strictMono_colOffset j).injective.ne (Fin.val_ne_of_ne hne))).mono
            Set.inter_subset_right Set.inter_subset_right)
            fun _ ↦ hAm.inter (T.measurableSet_level _ _), tsum_fintype]
        simp [fun i : Fin (T.cuts j) ↦ hlevel_eq_base (j + 1) _ (hlt i)]
      have hw : ENNReal.ofReal (T.width j) =
          (T.cuts j : ℝ≥0∞) * ENNReal.ofReal (T.width (j + 1)) := by
        rw [← T.cuts_mul_width_succ j, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      have hc0 : (T.cuts j : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := T.two_le_cuts j; omega)
      exact (ENNReal.mul_right_inj hc0 (ENNReal.natCast_ne_top _)).mp
        (by rw [← hsum, ih, hw]; ring)
  intro j l hl; rw [hlevel_eq_base j l hl, hbase_eq j]

/-- Ergodicity of the rank-one cutting-and-stacking automorphism `T.aut hInf` with respect to
`halfLineVolume`. -/
theorem ergodic_aut (T : Tower) (hInf : Tendsto T.towerMeasure atTop atTop) :
    Ergodic (T.aut hInf) halfLineVolume := by
  refine Ergodic.of_preimage_eq (T.measurePreserving_aut hInf) fun A hAm hAinv ↦ ?_
  set c : ℝ≥0∞ := halfLineVolume (A ∩ T.base 0)
  have hc_le : c ≤ 1 := (measure_mono Set.inter_subset_right).trans
    (by rw [T.halfLineVolume_base 0, T.width_zero, ENNReal.ofReal_one])
  have hlevels := T.measure_inter_level_eq_const_mul hInf hAm hAinv
  have hIco_nonneg : ∀ a b : ℝ, 0 ≤ a → a < b →
      (halfLineVolume.restrict A) (Set.Ico a b) = (c • halfLineVolume) (Set.Ico a b) := by
    intro a b ha hab
    have h2w : Tendsto (fun j ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (T.width j)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal T.tendsto_width_zero)
        (a := (2 : ℝ≥0∞)) (Or.inr ENNReal.ofNat_ne_top)
    have hbound : ∀ j, b ≤ T.towerMeasure j →
        (halfLineVolume.restrict A) (Set.Ico a b) ≤
          (c • halfLineVolume) (Set.Ico a b) + 2 * ENNReal.ofReal (T.width j) ∧
        (c • halfLineVolume) (Set.Ico a b) ≤
          (halfLineVolume.restrict A) (Set.Ico a b) + 2 * ENNReal.ofReal (T.width j) := by
      intro j hbj; classical
      let I := (Finset.range (T.height j)).filter fun l ↦ T.level j l ⊆ Set.Ico a b
      let O := (Finset.range (T.height j)).filter fun l ↦ (T.level j l ∩ Set.Ico a b).Nonempty
      have hU_sub : (⋃ l ∈ I, T.level j l) ⊆ Set.Ico a b :=
        Set.iUnion₂_subset fun _ hl ↦ (Finset.mem_filter.mp hl).2
      have hIco_sub_V : Set.Ico a b ⊆ ⋃ l ∈ O, T.level j l := fun x hx ↦ by
        have hxt : x ∈ T.towerSet j :=
          (T.mem_towerSet_iff j x).mpr ⟨le_trans ha hx.1, lt_of_lt_of_le hx.2 hbj⟩
        rw [← T.biUnion_level_eq_towerSet j, Set.mem_iUnion₂] at hxt; rcases hxt with ⟨l, hl, hxl⟩
        exact Set.mem_iUnion₂.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, ⟨x, hxl, hx⟩⟩, hxl⟩
      have hI_sub_O : I ⊆ O := fun l hl ↦ by
        rw [Finset.mem_filter] at hl ⊢
        refine ⟨hl.1, T.levelLeft j l, ?_, hl.2 ?_⟩ <;>
          exact (T.level_def j l ▸ ⟨le_rfl, lt_add_of_pos_right _ (T.width_pos j)⟩)
      have hcard_sdiff : (O \ I).card ≤ 2 := by
        have hle1 : ∀ p : ℝ, ((O \ I).filter fun l ↦ p ∈ T.level j l).card ≤ 1 := fun p ↦
          Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦ by
            by_contra hne; rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter] at h₁ h₂
            exact Set.disjoint_left.mp (T.pairwiseDisjoint_level j (Finset.mem_coe.mpr h₁.1.1.1)
              (Finset.mem_coe.mpr h₂.1.1.1) hne) h₁.2 h₂.2
        have hunion : O \ I ⊆ ((O \ I).filter fun l ↦ a ∈ T.level j l) ∪
            ((O \ I).filter fun l ↦ b ∈ T.level j l) := fun l hl ↦ by
          have hl' := hl; rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hl'
          rcases hl'.1.2 with ⟨x, hxl, hxa, hxb⟩
          rcases Set.not_subset.mp (fun h ↦ hl'.2 ⟨hl'.1.1, h⟩) with ⟨y, hyl, hyab⟩
          rw [level_def] at hxl hyl; rw [Set.mem_Ico, not_and_or] at hyab
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          exact hyab.elim (fun h ↦ Or.inl ⟨hl, by
              rw [level_def]; exact ⟨by linarith [hyl.1, not_le.mp h], by linarith [hxa, hxl.2]⟩⟩)
            (fun h ↦ Or.inr ⟨hl, by
              rw [level_def]; exact ⟨by linarith [hxl.1, hxb], by linarith [hyl.2, not_lt.mp h]⟩⟩)
        exact (Finset.card_le_card hunion).trans
          ((Finset.card_union_le _ _).trans (add_le_add (hle1 a) (hle1 b)))
      have hmeas_sum : ∀ S : Finset ℕ, S ⊆ Finset.range (T.height j) →
          (halfLineVolume.restrict A) (⋃ l ∈ S, T.level j l) =
            c * (S.card : ℝ≥0∞) * ENNReal.ofReal (T.width j) ∧
          (c • halfLineVolume) (⋃ l ∈ S, T.level j l) =
            c * (S.card : ℝ≥0∞) * ENNReal.ofReal (T.width j) := fun S hS ↦ by
        have hdis := (T.pairwiseDisjoint_level j).subset (Finset.coe_subset.mpr hS)
        have hUm : MeasurableSet (⋃ l ∈ S, T.level j l) :=
          MeasurableSet.biUnion S.countable_toSet fun l _ ↦ T.measurableSet_level j l
        have hvol : halfLineVolume (⋃ l ∈ S, T.level j l) =
            (S.card : ℝ≥0∞) * ENNReal.ofReal (T.width j) := by
          rw [measure_biUnion_finset hdis (fun l _ ↦ T.measurableSet_level j l),
            Finset.sum_congr rfl fun l hl ↦ T.halfLineVolume_level (Finset.mem_range.mp (hS hl)),
            Finset.sum_const, nsmul_eq_mul]
        refine ⟨?_, by simp only [smul_apply, smul_eq_mul, hvol]; ring⟩
        rw [Measure.restrict_apply hUm, Set.iUnion₂_inter, measure_biUnion_finset
          (fun _ h₁ _ h₂ hne ↦ (hdis h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun l _ ↦ (T.measurableSet_level j l).inter hAm),
          Finset.sum_congr rfl fun l hl ↦ (Set.inter_comm _ _ ▸
            hlevels j l (Finset.mem_range.mp (hS hl))), Finset.sum_const, nsmul_eq_mul]; ring
      obtain ⟨hU_A, hU_c⟩ := hmeas_sum I (Finset.filter_subset _ _)
      obtain ⟨hV_A, hV_c⟩ := hmeas_sum O (Finset.filter_subset _ _)
      have hVU : c * (O.card : ℝ≥0∞) * ENNReal.ofReal (T.width j) ≤
          c * (I.card : ℝ≥0∞) * ENNReal.ofReal (T.width j) + 2 * ENNReal.ofReal (T.width j) := by
        have hO : (O.card : ℝ≥0∞) = (I.card : ℝ≥0∞) + ((O \ I).card : ℝ≥0∞) := by
          rw [add_comm]; exact_mod_cast (Finset.card_sdiff_add_card_eq_card hI_sub_O).symm
        rw [hO, mul_add, add_mul]; gcongr
        calc c * ((O \ I).card : ℝ≥0∞) ≤ 1 * 2 := by gcongr; exact_mod_cast hcard_sdiff
          _ = 2 := one_mul 2
      exact ⟨(measure_mono hIco_sub_V).trans (by rw [hV_A]; exact hVU.trans (by
          rw [← hU_c]; exact add_le_add (measure_mono hU_sub) le_rfl)),
        (measure_mono hIco_sub_V).trans (by rw [hV_c]; exact hVU.trans (by
          rw [← hU_A]; exact add_le_add (measure_mono hU_sub) le_rfl))⟩
    refine le_antisymm
      (ge_of_tendsto (by simpa only [add_zero] using tendsto_const_nhds.add h2w)
        (by filter_upwards [tendsto_atTop.mp hInf b] with j hbj using (hbound j hbj).1))
      (ge_of_tendsto (by simpa only [add_zero] using tendsto_const_nhds.add h2w)
        (by filter_upwards [tendsto_atTop.mp hInf b] with j hbj using (hbound j hbj).2))
  have hmeas_eq : halfLineVolume.restrict A = c • halfLineVolume := by
    refine Measure.ext_of_Ico' _ _ (fun a b _ ↦ by
      rw [Measure.restrict_apply measurableSet_Ico, halfLineVolume_def,
        Measure.restrict_apply (measurableSet_Ico.inter hAm)]
      exact ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        (measure_mono fun _ hx ↦ hx.1.1)) fun a b _ ↦ ?_
    have hcut :
        Set.Ico a b ∩ Set.Ici (0 : ℝ) = Set.Ico (max a 0) (max b 0) ∩ Set.Ici (0 : ℝ) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ici, max_le_iff, lt_max_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨⟨h1, h3⟩, Or.inl h2⟩, h3⟩,
        fun ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ ↦ ⟨⟨h1, h2.elim id fun h ↦ by linarith⟩, h3⟩⟩
    have hcutA : Set.Ico a b ∩ A ∩ Set.Ici (0 : ℝ) =
        Set.Ico (max a 0) (max b 0) ∩ A ∩ Set.Ici (0 : ℝ) := by
      simpa only [Set.inter_right_comm _ A] using congrArg (· ∩ A) hcut
    simp only [Measure.restrict_apply measurableSet_Ico, halfLineVolume_def,
      Measure.restrict_apply (measurableSet_Ico.inter hAm), smul_apply, smul_eq_mul, hcutA, hcut]
    rcases lt_or_ge (max a 0) (max b 0) with hlt | hge
    · simpa only [Measure.restrict_apply measurableSet_Ico, halfLineVolume_def,
        Measure.restrict_apply (measurableSet_Ico.inter hAm), smul_apply, smul_eq_mul] using
        hIco_nonneg (max a 0) (max b 0) (le_max_right a 0) hlt
    · simp [Set.Ico_eq_empty_of_le hge]
  have hcompl : c * halfLineVolume Aᶜ = 0 := by
    have h := congr_arg (fun μ : Measure ℝ ↦ μ Aᶜ) hmeas_eq
    simp only [Measure.restrict_apply hAm.compl, Set.compl_inter_self, measure_empty,
      smul_apply, smul_eq_mul] at h; exact h.symm
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  rcases mul_eq_zero.mp hcompl with hc0 | hAc0
  · have h := congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) hmeas_eq
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_apply, smul_eq_mul, hc0,
      zero_mul] at h
    exact Or.inl h
  · exact Or.inr hAc0

end Tower

/-- Concrete ergodic witness: `exampleTower.aut` is ergodic with respect to `halfLineVolume`. -/
theorem ergodic_exampleTower_aut :
    Ergodic (exampleTower.aut tendsto_exampleTower_towerMeasure) halfLineVolume :=
  exampleTower.ergodic_aut tendsto_exampleTower_towerMeasure

end RankOne
