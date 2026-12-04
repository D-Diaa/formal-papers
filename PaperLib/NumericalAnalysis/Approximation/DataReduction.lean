module

public import PaperLib.Geometry.Euclidean.PointCloudMetric
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Data.Finset.Max

/-!
# Metric Data Reduction: Farthest Point Sampling and Reference-Grid Nearest-Point Selection

This module develops kernel-independent geometric **data reduction** operators on finite point sets
in `PseudoMetricSpace` and `EuclideanSpace ℝ (Fin d)` inside `namespace Metric`, building directly
on `Metric.fillDistance` and `Metric.separationRadius` from
`PaperLib.NumericalAnalysis.Approximation.Kernel` and
`PaperLib.NumericalAnalysis.Approximation.Multiquadric` as well as
`Metric.exists_mem_dist_eq_infDist` from `PaperLib.Geometry.Euclidean.PointCloudMetric`:

1. **Finite-set distance bounds and general data-reduction interface (`Metric.IsDataReduction`)**:
   - Lower and fill-distance bounds for `Metric.infDist x (S : Set E)` on finite sets
     `S : Finset E`.
   - `IsDataReduction (reduce : Finset E → ℕ → Finset E)`: subset inclusion `reduce X k ⊆ X` and
     budget bound `(reduce X k).card ≤ k`.
2. **Farthest Point Sampling (`Metric.fpsSet`, Gonzalez $2$-approximation and quasi-uniformity)**:
   - Sequential greedy construction `fpsStep` / `fpsSet X k` selecting at each step a point in
     `X \ S` maximizing `Metric.infDist · (S : Set E)`.
   - Exact subset inclusion, monotonicity in `k`, exact cardinality `card_fpsSet_eq_min`,
     `IsDataReduction fpsSet`, and antitone decay of covering radii.
   - **Quasi-uniformity & separation-covering inequality**:
     for every `k ≥ 2` and `k ≤ X.card`,
     `fillDistance (fpsSet X k : Set E) (X : Set E) ≤ 2 * separationRadius (fpsSet X k : Set E)`.
   - **Gonzalez $2$-optimality theorem**: for every `k ≥ 1` and every nonempty `T : Finset E`
     with `T.card ≤ k`,
     `fillDistance (fpsSet X k : Set E) (X : Set E) ≤ 2 * fillDistance (T : Set E) (X : Set E)`.
3. **Reference-grid nearest-point reduction (`Metric.refGridReduction`, `Metric.uniformBoxGrid`)**:
   - Selecting for each reference point `q ∈ Q` a nearest point in `X` (`refGridReduction X Q`),
     proving `refGridReduction X Q ⊆ X`, `(refGridReduction X Q).card ≤ Q.card`, and the
     **$2\times$ fill-distance transfer bound**
     `fillDistance (refGridReduction X Q : Set E) (X : Set E) ≤ 2 * fillDistance (Q : Set E) X`.
   - Explicit multidimensional tensor grid `uniformBoxGrid` in `EuclideanSpace ℝ (Fin d)` over a
     coordinate bounding box `Π i, Set.Icc (a i) (b i)` with explicit covering-radius bound
     `fillDistance (uniformBoxGrid a b N : Set _) B ≤ (√d / (2 * N)) * max_i (b i - a i)`.
4. **Concrete witnesses on `ℝ`**:
   - Positive FPS witness on `{0, 1, 3, 10} ⊂ ℝ` and sharpness witness showing the factor `2` in
     the reference-grid transfer bound cannot be improved.

## Main declarations

- `Metric.le_infDist_finset`, `Metric.infDist_le_fillDistance_finset`, `Metric.IsDataReduction`,
  `Metric.IsDataReduction.card_le_min`.
- `Metric.fpsStep`, `Metric.fpsSet`, `Metric.fpsSet_zero`, `Metric.fpsSet_empty`,
  `Metric.fpsSet_subset`, `Metric.fpsSet_mono`, `Metric.card_fpsSet_eq_min`,
  `Metric.isDataReduction_fpsSet`, `Metric.fillDistance_fpsSet_anti`,
  `Metric.fillDistance_fpsSet_le_two_mul_separationRadius`,
  `Metric.fillDistance_fpsSet_le_two_mul`.
- `Metric.nearestPoint`, `Metric.refGridReduction`, `Metric.refGridReduction_subset`,
  `Metric.card_refGridReduction_le`, `Metric.fillDistance_refGridReduction_le`,
  `Metric.uniformBoxGrid`, `Metric.fillDistance_uniformBoxGrid_le`.
- `Metric.exists_fpsSet_witness_real`, `Metric.exists_refGridReduction_factor_two_sharp_witness`.
-/

public section

namespace Metric

/-! ### 1. Finite-set distance bounds and data-reduction interface -/

section Core

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- If every point of `S` has distance at least `r` from `x` (`S.Nonempty`), then
`r ≤ Metric.infDist x (S : Set E)`. -/
theorem le_infDist_finset {x : E} {S : Finset E} (hS : S.Nonempty) {r : ℝ}
    (hr : ∀ s ∈ S, r ≤ dist x s) : r ≤ Metric.infDist x (S : Set E) :=
  (Metric.le_infDist (Finset.coe_nonempty.mpr hS)).mpr fun y hy ↦ hr y hy

/-- Whenever `S ⊆ X` and `S` is nonempty, `Metric.fillDistance (S : Set E) (X : Set E)` is
attained at some `x ∈ X` if `X` is nonempty, and bounds `Metric.infDist x S` for all `x ∈ X`. -/
theorem infDist_le_fillDistance_finset {S X : Finset E} {x : E} (hx : x ∈ X) :
    Metric.infDist x (S : Set E) ≤ fillDistance (S : Set E) (X : Set E) :=
  le_fillDistance_of_mem X.finite_toSet.isBounded hx

end PseudoMetric

section Interface

variable {E : Type*}

/-- A map `reduce : Finset E → ℕ → Finset E` is a *data reduction operator* if for every finite
dataset `X` and target size `k`, `reduce X k` is a subset of `X` of cardinality at most `k`. -/
def IsDataReduction (reduce : Finset E → ℕ → Finset E) : Prop :=
  ∀ (X : Finset E) (k : ℕ), reduce X k ⊆ X ∧ (reduce X k).card ≤ k

/-- Definitional unfolding of `Metric.IsDataReduction`. -/
theorem isDataReduction_def (reduce : Finset E → ℕ → Finset E) :
    IsDataReduction reduce ↔ ∀ (X : Finset E) (k : ℕ), reduce X k ⊆ X ∧ (reduce X k).card ≤ k :=
  Iff.rfl

/-- Simplification characterization of `Metric.IsDataReduction`. -/
@[simp, grind =]
theorem isDataReduction_iff {reduce : Finset E → ℕ → Finset E} :
    IsDataReduction reduce ↔ ∀ (X : Finset E) (k : ℕ), reduce X k ⊆ X ∧ (reduce X k).card ≤ k :=
  Iff.rfl

/-- Any data reduction operator satisfies `(reduce X k).card ≤ min k X.card`. -/
theorem IsDataReduction.card_le_min {reduce : Finset E → ℕ → Finset E}
    (h : IsDataReduction reduce) (X : Finset E) (k : ℕ) :
    (reduce X k).card ≤ min k X.card :=
  le_min (h X k).2 (Finset.card_le_card (h X k).1)

end Interface

end Core

/-! ### 2. Farthest Point Sampling (FPS) and Gonzalez $2$-optimality -/

section FPS

variable {E : Type*} [PseudoMetricSpace E]

/-- Next point selected by Farthest Point Sampling from `X` given current sample `S`:
if `S = ∅` and `X.Nonempty`, returns `X.Nonempty.choose`; if `(X \ S).Nonempty` and `S.Nonempty`,
returns a point in `X \ S` maximizing `Metric.infDist · (S : Set E)`. -/
noncomputable def fpsChoice [DecidableEq E] (X S : Finset E)
    (hXS : (X \ S).Nonempty) : E :=
  if _ : S.Nonempty then
    (Finset.exists_max_image (X \ S) (fun x ↦ Metric.infDist x (S : Set E)) hXS).choose
  else
    hXS.choose

/-- Single Farthest Point Sampling step inserting one farthest point of `X \ S` into `S` when
`X \ S` is nonempty. -/
noncomputable def fpsStep [DecidableEq E] (X S : Finset E) : Finset E :=
  if hXS : (X \ S).Nonempty then insert (fpsChoice X S hXS) S else S

/-- Definitional expansion of `Metric.fpsStep`. -/
theorem fpsStep_def [DecidableEq E] (X S : Finset E) :
    fpsStep X S = if hXS : (X \ S).Nonempty then insert (fpsChoice X S hXS) S else S := by
  rw [fpsStep]

private lemma fpsChoice_mem_sdiff [DecidableEq E] (X S : Finset E) (hXS : (X \ S).Nonempty) :
    fpsChoice X S hXS ∈ X \ S := by
  rw [fpsChoice]
  split_ifs with hS
  · exact (Finset.exists_max_image (X \ S) (fun x ↦ Metric.infDist x (S : Set E)) hXS).choose_spec.1
  · exact hXS.choose_spec

private lemma fpsChoice_spec [DecidableEq E] {X S : Finset E} (hS : S.Nonempty)
    (hXS : (X \ S).Nonempty) :
    ∀ y ∈ X \ S,
      Metric.infDist y (S : Set E) ≤ Metric.infDist (fpsChoice X S hXS) (S : Set E) := by
  rw [fpsChoice]
  split_ifs
  exact (Finset.exists_max_image (X \ S) (fun x ↦ Metric.infDist x (S : Set E)) hXS).choose_spec.2

private lemma infDist_le_fpsChoice [DecidableEq E] {X S : Finset E} (hS : S.Nonempty)
    (hXS : (X \ S).Nonempty) {y : E} (hy : y ∈ X) :
    Metric.infDist y (S : Set E) ≤ Metric.infDist (fpsChoice X S hXS) (S : Set E) := by
  by_cases hyS : y ∈ S
  · rw [Metric.infDist_zero_of_mem (Finset.mem_coe.mpr hyS)]
    exact Metric.infDist_nonneg
  · exact fpsChoice_spec hS hXS y (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)

/-- `fpsSet X k` selects up to `k` points from `X` via `k` iterations of Farthest Point
Sampling starting from `∅`. -/
noncomputable def fpsSet [DecidableEq E] (X : Finset E) : ℕ → Finset E
  | 0 => ∅
  | k + 1 => fpsStep X (fpsSet X k)

/-- Definitional base case `fpsSet X 0 = ∅`. -/
@[simp, grind =]
theorem fpsSet_zero [DecidableEq E] (X : Finset E) : fpsSet X 0 = ∅ := by
  rw [fpsSet.eq_1]

/-- Recursive unfolding `fpsSet X (k + 1) = fpsStep X (fpsSet X k)`. -/
theorem fpsSet_succ [DecidableEq E] (X : Finset E) (k : ℕ) :
    fpsSet X (k + 1) = fpsStep X (fpsSet X k) := by
  rw [fpsSet.eq_2]

/-- Farthest Point Sampling on the empty dataset returns `∅`. -/
@[simp, grind =]
theorem fpsSet_empty [DecidableEq E] (k : ℕ) : fpsSet (∅ : Finset E) k = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [fpsSet_succ, ih, fpsStep_def]
      simp

/-- Every `fpsSet X k` is a subset of `X`. -/
theorem fpsSet_subset [DecidableEq E] (X : Finset E) (k : ℕ) : fpsSet X k ⊆ X := by
  induction k with
  | zero => exact Finset.empty_subset X
  | succ k ih =>
      rw [fpsSet_succ, fpsStep_def]
      split_ifs with hXS
      · exact Finset.insert_subset (Finset.sdiff_subset (fpsChoice_mem_sdiff X (fpsSet X k) hXS)) ih
      · exact ih

/-- `fpsSet X k` is monotone (nested) in `k`. -/
theorem fpsSet_mono [DecidableEq E] (X : Finset E) {m n : ℕ} (hmn : m ≤ n) :
    fpsSet X m ⊆ fpsSet X n := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | @step n _ ih =>
      refine ih.trans ?_
      rw [fpsSet_succ, fpsStep_def]
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl

/-- Exact cardinality formula: `(fpsSet X k).card = min k X.card`. -/
theorem card_fpsSet_eq_min [DecidableEq E] (X : Finset E) (k : ℕ) :
    (fpsSet X k).card = min k X.card := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [fpsSet_succ, fpsStep_def]
      split_ifs with hXS
      · have hnot : fpsChoice X (fpsSet X k) hXS ∉ fpsSet X k :=
          (Finset.mem_sdiff.mp (fpsChoice_mem_sdiff X (fpsSet X k) hXS)).2
        have hlt : (fpsSet X k).card < X.card := by
          by_contra hge
          have hsub : fpsSet X k = X :=
            Finset.eq_of_subset_of_card_le (fpsSet_subset X k) (Nat.le_of_not_lt hge)
          rw [hsub, Finset.sdiff_self] at hXS
          exact Finset.not_nonempty_empty hXS
        rw [Finset.card_insert_of_notMem hnot, ih]
        omega
      · have hsub : X ⊆ fpsSet X k := Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.not_nonempty_iff_eq_empty.mp hXS)
        have heq : fpsSet X k = X := Finset.Subset.antisymm (fpsSet_subset X k) hsub
        rw [heq] at ih ⊢
        omega

/-- Upper cardinality bound `(fpsSet X k).card ≤ min k X.card`. -/
theorem card_fpsSet_le [DecidableEq E] (X : Finset E) (k : ℕ) :
    (fpsSet X k).card ≤ min k X.card :=
  (card_fpsSet_eq_min X k).le

/-- `Metric.fpsSet` is a valid `Metric.IsDataReduction`. -/
theorem isDataReduction_fpsSet [DecidableEq E] : IsDataReduction (fpsSet (E := E)) :=
  fun X k ↦ ⟨fpsSet_subset X k, (card_fpsSet_le X k).trans (min_le_left _ _)⟩

/-- Whenever `1 ≤ k` and `X.Nonempty`, `fpsSet X k` is nonempty. -/
theorem fpsSet_nonempty [DecidableEq E] {X : Finset E} (hX : X.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    (fpsSet X k).Nonempty := by
  rw [← Finset.card_pos, card_fpsSet_eq_min]
  exact lt_min hk (Finset.card_pos.mpr hX)

/-- Enlarging the sample index `k` decreases the fill distance of `fpsSet X k` in `X` (for
`1 ≤ k₁ ≤ k₂`). -/
theorem fillDistance_fpsSet_anti [DecidableEq E] (X : Finset E) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (h12 : k₁ ≤ k₂) :
    fillDistance (fpsSet X k₂ : Set E) (X : Set E) ≤
      fillDistance (fpsSet X k₁ : Set E) (X : Set E) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · exact fillDistance_anti_left (Finset.coe_nonempty.mpr (fpsSet_nonempty hX hk₁))
      (Finset.coe_subset.mpr (fpsSet_mono X h12)) X.finite_toSet.isBounded

/-- Every newly added FPS point at step `j < k` (`j ≥ 1`) lies at distance at least
`fillDistance (fpsSet X k) X` from all earlier points in `fpsSet X j`. -/
private lemma infDist_fpsChoice_ge_fillDistance [DecidableEq E] {X : Finset E}
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hX : X.Nonempty)
    (hXS : (X \ fpsSet X j).Nonempty) :
    fillDistance (fpsSet X k : Set E) (X : Set E) ≤
      Metric.infDist (fpsChoice X (fpsSet X j) hXS) (fpsSet X j : Set E) := by
  have hne : (X : Set E).Nonempty := Finset.coe_nonempty.mpr hX
  rw [fillDistance_le_iff hne X.finite_toSet.isBounded]
  intro y hy
  have h1 := Metric.infDist_le_infDist_of_subset
    (Finset.coe_subset.mpr (fpsSet_mono X hjk))
    (Finset.coe_nonempty.mpr (fpsSet_nonempty hX hj)) (x := y)
  exact h1.trans (infDist_le_fpsChoice (fpsSet_nonempty hX hj) hXS hy)

private lemma exists_first_fpsStep [DecidableEq E] {X : Finset E} {k : ℕ} {a : E}
    (ha : a ∈ fpsSet X k) :
    ∃ j < k, a ∉ fpsSet X j ∧ a ∈ fpsSet X (j + 1) := by
  classical
  let S := (Finset.range k).filter fun j ↦ a ∈ fpsSet X (j + 1)
  have hSne : S.Nonempty := by
    cases k with
    | zero => simp at ha
    | succ k' => exact ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k'), ha⟩⟩
  obtain ⟨j₁, hj₁_mem, hj₁_min⟩ := S.exists_min_image id hSne
  have hj₁_lt : j₁ < k := Finset.mem_range.mp (Finset.mem_filter.mp hj₁_mem).1
  have hj₁_in : a ∈ fpsSet X (j₁ + 1) := (Finset.mem_filter.mp hj₁_mem).2
  refine ⟨j₁, hj₁_lt, ?_, hj₁_in⟩
  cases h : j₁ with
  | zero => simp
  | succ m =>
      intro hm
      have hj₁_lt' : m + 1 < k := h ▸ hj₁_lt
      have hmemS : m ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_trans (Nat.lt_succ_self m) hj₁_lt'), hm⟩
      have hle : id j₁ ≤ id m := hj₁_min m hmemS
      change j₁ ≤ m at hle
      omega

/-- Every two distinct points in `fpsSet X k` are separated by at least
`fillDistance (fpsSet X k) X`. -/
theorem fillDistance_fpsSet_le_dist_of_ne [DecidableEq E] {X : Finset E} {k : ℕ}
    {a b : E} (ha : a ∈ fpsSet X k) (hb : b ∈ fpsSet X k) (hab : a ≠ b) :
    fillDistance (fpsSet X k : Set E) (X : Set E) ≤ dist a b := by
  obtain ⟨j₁, hj₁_lt, ha_not, ha_in⟩ := exists_first_fpsStep ha
  obtain ⟨j₂, hj₂_lt, hb_not, hb_in⟩ := exists_first_fpsStep hb
  have hj_ne : j₁ ≠ j₂ := by
    intro heq
    subst heq
    have hX1 : (X \ fpsSet X j₁).Nonempty := by
      rw [fpsSet_succ, fpsStep_def] at ha_in
      split_ifs at ha_in with hXS
      · exact hXS
      · exact absurd ha_in ha_not
    have ha_eq : a = fpsChoice X (fpsSet X j₁) hX1 := by
      rw [fpsSet_succ, fpsStep_def] at ha_in
      split_ifs at ha_in
      exact (Finset.mem_insert.mp ha_in).resolve_right ha_not
    have hb_eq : b = fpsChoice X (fpsSet X j₁) hX1 := by
      rw [fpsSet_succ, fpsStep_def] at hb_in
      split_ifs at hb_in
      exact (Finset.mem_insert.mp hb_in).resolve_right hb_not
    exact hab (ha_eq.trans hb_eq.symm)
  have hXne : X.Nonempty := ⟨a, fpsSet_subset X k ha⟩
  rcases lt_or_gt_of_ne hj_ne with hlt | hlt
  · have hb_mem : a ∈ fpsSet X j₂ := fpsSet_mono X hlt ha_in
    have hXS : (X \ fpsSet X j₂).Nonempty := by
      rw [fpsSet_succ, fpsStep_def] at hb_in
      split_ifs at hb_in with hXS'
      · exact hXS'
      · exact absurd hb_in hb_not
    have hb_eq : b = fpsChoice X (fpsSet X j₂) hXS := by
      rw [fpsSet_succ, fpsStep_def] at hb_in
      split_ifs at hb_in
      exact (Finset.mem_insert.mp hb_in).resolve_right hb_not
    have hj₂_ge : 1 ≤ j₂ := Nat.succ_le_of_lt (Nat.zero_le j₁ |>.trans_lt hlt)
    have hinf := infDist_fpsChoice_ge_fillDistance hj₂_ge hj₂_lt.le hXne hXS
    rw [← hb_eq] at hinf
    exact hinf.trans ((Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hb_mem)).trans
      (by rw [dist_comm]))
  · have ha_mem : b ∈ fpsSet X j₁ := fpsSet_mono X hlt hb_in
    have hXS : (X \ fpsSet X j₁).Nonempty := by
      rw [fpsSet_succ, fpsStep_def] at ha_in
      split_ifs at ha_in with hXS'
      · exact hXS'
      · exact absurd ha_in ha_not
    have ha_eq : a = fpsChoice X (fpsSet X j₁) hXS := by
      rw [fpsSet_succ, fpsStep_def] at ha_in
      split_ifs at ha_in
      exact (Finset.mem_insert.mp ha_in).resolve_right ha_not
    have hj₁_ge : 1 ≤ j₁ := Nat.succ_le_of_lt (Nat.zero_le j₂ |>.trans_lt hlt)
    have hinf := infDist_fpsChoice_ge_fillDistance hj₁_ge hj₁_lt.le hXne hXS
    rw [← ha_eq] at hinf
    exact hinf.trans (Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr ha_mem))

/-- **Quasi-uniformity of Farthest Point Sampling**: whenever `2 ≤ k` and `k ≤ X.card` in a
metric space,
`fillDistance (fpsSet X k : Set E) (X : Set E) ≤ 2 * separationRadius (fpsSet X k : Set E)`. -/
theorem fillDistance_fpsSet_le_two_mul_separationRadius [DecidableEq E] {X : Finset E} {k : ℕ}
    (hk2 : 2 ≤ k) (hkX : k ≤ X.card) :
    fillDistance (fpsSet X k : Set E) (X : Set E) ≤
      2 * separationRadius (fpsSet X k : Set E) := by
  have hcard : (fpsSet X k).card = k := by rw [card_fpsSet_eq_min, min_eq_left hkX]
  have h1lt : 1 < (fpsSet X k).card := by rw [hcard]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  rw [separationRadius_def, ← mul_assoc]
  norm_num
  let Sset : Set E := (fpsSet X k : Set E)
  let D : Set ℝ :=
    (fun p : Sset × Sset ↦ dist p.1.1 p.2.1) '' {p : Sset × Sset | p.1 ≠ p.2}
  have hDne : D.Nonempty := ⟨dist a b, (⟨a, ha⟩, ⟨b, hb⟩),
    fun h ↦ hab (congrArg Subtype.val h), rfl⟩
  refine le_csInf hDne ?_
  rintro _ ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huv, rfl⟩
  exact fillDistance_fpsSet_le_dist_of_ne (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv)
    fun h ↦ huv (Subtype.ext h)

/-- **Gonzalez $2$-approximation optimality theorem**: for every dataset `X : Finset E`, budget
`k ≥ 1`, and any nonempty finite set `T : Finset E` with `T.card ≤ k`, the Farthest Point
Sampling set `fpsSet X k` satisfies
`fillDistance (fpsSet X k : Set E) (X : Set E) ≤ 2 * fillDistance (T : Set E) (X : Set E)`. -/
theorem fillDistance_fpsSet_le_two_mul [DecidableEq E] {X T : Finset E} {k : ℕ}
    (hk : 1 ≤ k) (hTne : T.Nonempty) (hTk : T.card ≤ k) :
    fillDistance (fpsSet X k : Set E) (X : Set E) ≤
      2 * fillDistance (T : Set E) (X : Set E) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · by_cases hkX : X.card ≤ k
    · have heq : fpsSet X k = X :=
        Finset.eq_of_subset_of_card_le (fpsSet_subset X k)
          (by rw [card_fpsSet_eq_min, min_eq_right hkX])
      rw [heq]
      have hfd0 : fillDistance (X : Set E) (X : Set E) = 0 := by
        refine le_antisymm ?_ (fillDistance_nonneg _ _)
        rw [fillDistance_le_iff (Finset.coe_nonempty.mpr hX) X.finite_toSet.isBounded]
        intro y hy
        rw [Metric.infDist_zero_of_mem hy]
      rw [hfd0]
      exact mul_nonneg two_pos.le (fillDistance_nonneg _ _)
    · have hlt : k < X.card := Nat.lt_of_not_le hkX
      have hXS : (X \ fpsSet X k).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (fpsSet_subset X k),
          card_fpsSet_eq_min, min_eq_left hlt.le]
        omega
      let xNext := fpsChoice X (fpsSet X k) hXS
      have hxNext_mem : xNext ∈ X := (Finset.mem_sdiff.mp (fpsChoice_mem_sdiff X _ hXS)).1
      have hxNext_not : xNext ∉ fpsSet X k := (Finset.mem_sdiff.mp (fpsChoice_mem_sdiff X _ hXS)).2
      let Splus := insert xNext (fpsSet X k)
      have hSplus_card : Splus.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hxNext_not, card_fpsSet_eq_min, min_eq_left hlt.le]
      have hSplus_sub : Splus ⊆ X := Finset.insert_subset hxNext_mem (fpsSet_subset X k)
      have hnearest : ∀ s : Splus, ∃ t : T, dist s.1 t.1 = Metric.infDist s.1 (T : Set E) :=
        fun s ↦ by
          obtain ⟨t, ht, hdt⟩ := exists_mem_dist_eq_infDist hTne s.1
          exact ⟨⟨t, ht⟩, hdt⟩
      let assign : Splus → T := fun s ↦ (hnearest s).choose
      have hcard_lt : Fintype.card T < Fintype.card Splus := by
        simp only [Fintype.card_coe, hSplus_card]
        omega
      obtain ⟨s₁, s₂, hs_ne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt assign hcard_lt
      have hs₁₂ : s₁.1 ≠ s₂.1 := fun h ↦ hs_ne (Subtype.ext h)
      let t := assign s₁
      have hd1 : dist s₁.1 t.1 ≤ fillDistance (T : Set E) (X : Set E) := by
        have hspec := (hnearest s₁).choose_spec
        change dist s₁.1 t.1 = Metric.infDist s₁.1 (T : Set E) at hspec
        rw [hspec]
        exact infDist_le_fillDistance_finset (hSplus_sub s₁.2)
      have hd2 : dist s₂.1 t.1 ≤ fillDistance (T : Set E) (X : Set E) := by
        have hspec := (hnearest s₂).choose_spec
        change dist s₂.1 (assign s₂).1 = Metric.infDist s₂.1 (T : Set E) at hspec
        rw [← heq] at hspec
        change dist s₂.1 t.1 = Metric.infDist s₂.1 (T : Set E) at hspec
        rw [hspec]
        exact infDist_le_fillDistance_finset (hSplus_sub s₂.2)
      have htri : dist s₁.1 s₂.1 ≤ 2 * fillDistance (T : Set E) (X : Set E) := by
        calc dist s₁.1 s₂.1 ≤ dist s₁.1 t.1 + dist t.1 s₂.1 := dist_triangle _ _ _
          _ = dist s₁.1 t.1 + dist s₂.1 t.1 := by rw [dist_comm t.1 s₂.1]
          _ ≤ 2 * fillDistance (T : Set E) (X : Set E) := by linarith
      have hcov : fillDistance (fpsSet X k : Set E) (X : Set E) ≤ dist s₁.1 s₂.1 := by
        have hfd : fillDistance (fpsSet X k : Set E) (X : Set E) ≤
            Metric.infDist xNext (fpsSet X k : Set E) := by
          rw [fillDistance_le_iff (Finset.coe_nonempty.mpr hX) X.finite_toSet.isBounded]
          intro y hy
          exact infDist_le_fpsChoice (fpsSet_nonempty hX hk) hXS hy
        rcases Finset.mem_insert.mp s₁.2 with h1 | h1 <;>
          rcases Finset.mem_insert.mp s₂.2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hs₁₂
        · rw [h1]
          exact hfd.trans (Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr h2))
        · rw [h2]
          exact hfd.trans ((Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr h1)).trans
            (by rw [dist_comm]))
        · exact fillDistance_fpsSet_le_dist_of_ne h1 h2 hs₁₂
      exact hcov.trans htri

end FPS

/-! ### 3. Reference-grid nearest-point reduction and tensor-grid bounds -/

section RefGrid

variable {E : Type*} [PseudoMetricSpace E]

/-- Nearest point in a nonempty dataset `X : Finset E` to a reference point `q : E`, satisfying
`nearestPoint X hX q ∈ X` and `dist q (nearestPoint X hX q) = Metric.infDist q (X : Set E)`. -/
noncomputable def nearestPoint (X : Finset E) (hX : X.Nonempty) (q : E) : E :=
  (exists_mem_dist_eq_infDist hX q).choose

/-- Membership of `Metric.nearestPoint X hX q` in `X`. -/
theorem nearestPoint_mem (X : Finset E) (hX : X.Nonempty) (q : E) :
    nearestPoint X hX q ∈ X :=
  (exists_mem_dist_eq_infDist hX q).choose_spec.1

/-- Distance minimality of `Metric.nearestPoint X hX q`:
`dist q (nearestPoint X hX q) = Metric.infDist q (X : Set E)`. -/
@[simp, grind =]
theorem dist_nearestPoint (X : Finset E) (hX : X.Nonempty) (q : E) :
    dist q (nearestPoint X hX q) = Metric.infDist q (X : Set E) :=
  (exists_mem_dist_eq_infDist hX q).choose_spec.2

/-- Reference-grid nearest-point data reduction: maps a finite dataset `X` and finite reference set
`Q` to `{nearestPoint X hX q | q ∈ Q}` (returning `∅` when `X = ∅`). -/
noncomputable def refGridReduction [DecidableEq E] (X Q : Finset E) : Finset E :=
  if hX : X.Nonempty then Q.image (nearestPoint X hX) else ∅

/-- Definitional expansion of `Metric.refGridReduction`. -/
theorem refGridReduction_def [DecidableEq E] (X Q : Finset E) :
    refGridReduction X Q = if hX : X.Nonempty then Q.image (nearestPoint X hX) else ∅ := by
  rw [refGridReduction]

/-- Reference-grid reduction of the empty dataset returns `∅`. -/
@[simp, grind =]
theorem refGridReduction_empty_left [DecidableEq E] (Q : Finset E) :
    refGridReduction (∅ : Finset E) Q = ∅ := by
  simp [refGridReduction_def]

/-- Reference-grid reduction against the empty reference set returns `∅`. -/
@[simp, grind =]
theorem refGridReduction_empty_right [DecidableEq E] (X : Finset E) :
    refGridReduction X (∅ : Finset E) = ∅ := by
  simp [refGridReduction_def]

/-- `refGridReduction X Q` is always a subset of `X`. -/
theorem refGridReduction_subset [DecidableEq E] (X Q : Finset E) :
    refGridReduction X Q ⊆ X := by
  rw [refGridReduction_def]
  split_ifs with hX
  · intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
    exact nearestPoint_mem X hX q
  · exact Finset.empty_subset X

/-- Cardinality bound `(refGridReduction X Q).card ≤ Q.card`. -/
theorem card_refGridReduction_le [DecidableEq E] (X Q : Finset E) :
    (refGridReduction X Q).card ≤ Q.card := by
  rw [refGridReduction_def]
  split_ifs with hX
  · exact Finset.card_image_le
  · simp

/-- **`2 ×` Pointwise distance transfer bound for `Metric.refGridReduction`**: for every `x ∈ X`,
`Metric.infDist x (refGridReduction X Q : Set E) ≤ 2 * Metric.infDist x (Q : Set E)`. -/
theorem infDist_refGridReduction_le [DecidableEq E] {X Q : Finset E} {x : E} (hx : x ∈ X) :
    Metric.infDist x (refGridReduction X Q : Set E) ≤ 2 * Metric.infDist x (Q : Set E) := by
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp
  · have hX : X.Nonempty := ⟨x, hx⟩
    obtain ⟨q, hqQ, hqd⟩ := exists_mem_dist_eq_infDist hQ x
    let s := nearestPoint X hX q
    have hs_mem : s ∈ refGridReduction X Q := by
      rw [refGridReduction_def]
      split_ifs
      exact Finset.mem_image_of_mem _ hqQ
    have hqs : dist q s ≤ dist q x := by
      rw [dist_nearestPoint]
      exact Metric.infDist_le_dist_of_mem hx
    have hxs : dist x s ≤ 2 * dist x q := by
      calc dist x s ≤ dist x q + dist q s := dist_triangle _ _ _
        _ ≤ dist x q + dist q x := add_le_add_right hqs _
        _ = 2 * dist x q := by rw [dist_comm q x]; ring
    calc Metric.infDist x (refGridReduction X Q : Set E)
        ≤ dist x s := Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hs_mem)
      _ ≤ 2 * dist x q := hxs
      _ = 2 * Metric.infDist x (Q : Set E) := by rw [hqd]

/-- **`2 ×` Fill-distance transfer bound for `Metric.refGridReduction`**: for any finite dataset `X`
and reference set `Q`,
`fillDistance (refGridReduction X Q : Set E) (X : Set E) ≤ 2 * fillDistance (Q : Set E) X`. -/
theorem fillDistance_refGridReduction_le [DecidableEq E] (X Q : Finset E) :
    fillDistance (refGridReduction X Q : Set E) (X : Set E) ≤
      2 * fillDistance (Q : Set E) (X : Set E) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · rw [fillDistance_le_iff (Finset.coe_nonempty.mpr hX) X.finite_toSet.isBounded]
    intro x hx
    exact (infDist_refGridReduction_le hx).trans
      (mul_le_mul_of_nonneg_left (infDist_le_fillDistance_finset hx) two_pos.le)

/-- Uniform `(N + 1)^d`-point tensor grid inside the `d`-dimensional coordinate box
`Π i, Set.Icc (a i) (b i)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uniformBoxGrid {d : ℕ} (a b : Fin d → ℝ) (N : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.univ : Finset (Fin d → Fin (N + 1))).image fun idx ↦
    WithLp.toLp 2 fun i ↦
      if N = 0 then (a i + b i) / 2
      else a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (N : ℝ)

/-- Definitional expansion of `Metric.uniformBoxGrid`. -/
theorem uniformBoxGrid_def {d : ℕ} (a b : Fin d → ℝ) (N : ℕ) :
    uniformBoxGrid a b N =
      (Finset.univ : Finset (Fin d → Fin (N + 1))).image fun idx ↦
        WithLp.toLp 2 fun i ↦
          if N = 0 then (a i + b i) / 2
          else a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (N : ℝ) := by
  rw [uniformBoxGrid]

/-- Membership characterization for `Metric.uniformBoxGrid`. -/
@[simp, grind =]
theorem mem_uniformBoxGrid_iff {d : ℕ} {a b : Fin d → ℝ} {N : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ uniformBoxGrid a b N ↔ ∃ idx : Fin d → Fin (N + 1),
      p = WithLp.toLp 2 fun i ↦
        if N = 0 then (a i + b i) / 2
        else a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (N : ℝ) := by
  simp [uniformBoxGrid_def, eq_comm]

/-- `Metric.uniformBoxGrid` is always nonempty. -/
theorem uniformBoxGrid_nonempty {d : ℕ} (a b : Fin d → ℝ) (N : ℕ) :
    (uniformBoxGrid a b N).Nonempty :=
  Finset.Nonempty.image Finset.univ_nonempty _

/-- Every point of `uniformBoxGrid a b N` lies inside `Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)`
whenever `∀ i, a i ≤ b i`. -/
theorem uniformBoxGrid_mem_box {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (N : ℕ)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ uniformBoxGrid a b N) :
    ∀ i : Fin d, p i ∈ Set.Icc (a i) (b i) := by
  obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hp
  intro i
  change (if N = 0 then (a i + b i) / 2 else a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (N : ℝ)) ∈
    Set.Icc (a i) (b i)
  by_cases hN : N = 0
  · subst hN
    simp only [↓reduceIte, Set.mem_Icc]
    constructor <;> linarith [hab i]
  · simp only [hN, ↓reduceIte, Set.mem_Icc]
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hi_nonneg : (0 : ℝ) ≤ ((idx i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hi_le : ((idx i : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (idx i).isLt
    have hdiff : 0 ≤ b i - a i := sub_nonneg.mpr (hab i)
    constructor
    · have : 0 ≤ ((idx i : ℕ) : ℝ) * (b i - a i) / (N : ℝ) := by positivity
      linarith
    · have hfrac : ((idx i : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNp).mpr hi_le
      calc a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (N : ℝ)
          = a i + (((idx i : ℕ) : ℝ) / (N : ℝ)) * (b i - a i) := by ring
        _ ≤ a i + 1 * (b i - a i) :=
            add_le_add_right (mul_le_mul_of_nonneg_right hfrac hdiff) _
        _ = b i := by ring

/-- Cardinality bound `(uniformBoxGrid a b N).card ≤ (N + 1) ^ d`. -/
theorem card_uniformBoxGrid_le {d : ℕ} (a b : Fin d → ℝ) (N : ℕ) :
    (uniformBoxGrid a b N).card ≤ (N + 1) ^ d := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  simp

/-- **Multidimensional tensor-grid fill-distance bound**: on a box
`B = {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Icc (a i) (b i)}` with `∀ i, a i ≤ b i`,
`N ≥ 1`, and side lengths `b i - a i ≤ L`, the uniform `(N + 1)^d` grid has fill distance at most
`√d * (L / (2 * N))`. -/
theorem fillDistance_uniformBoxGrid_le {d : ℕ} {a b : Fin d → ℝ} {N : ℕ} {L : ℝ}
    (hab : ∀ i, a i ≤ b i) (hN : 0 < N) (hL : ∀ i, b i - a i ≤ L) :
    fillDistance (uniformBoxGrid a b N : Set (EuclideanSpace ℝ (Fin d)))
        {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Icc (a i) (b i)} ≤
      Real.sqrt (d : ℝ) * (L / (2 * (N : ℝ))) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ Set.Icc (a i) (b i)}
  have hBne : B.Nonempty := ⟨WithLp.toLp 2 a, fun i ↦ Set.left_mem_Icc.mpr (hab i)⟩
  have hBdd : Bornology.IsBounded B := by
    let R : ℝ := ‖WithLp.toLp 2 a‖ + √(∑ i : Fin d, (b i - a i) ^ 2)
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun y hy ↦ ?_⟩
    have hdiff : ‖y - WithLp.toLp 2 a‖ ≤ √(∑ i : Fin d, (b i - a i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      have hyi : (y - WithLp.toLp 2 a) i = y i - a i := rfl
      rw [hyi, Real.norm_eq_abs, sq_abs]
      have h0 : 0 ≤ y i - a i := sub_nonneg.mpr (hy i).1
      have h1 : y i - a i ≤ b i - a i := sub_le_sub_right (hy i).2 (a i)
      exact pow_le_pow_left₀ h0 h1 2
    calc ‖y‖ = ‖(y - WithLp.toLp 2 a) + WithLp.toLp 2 a‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - WithLp.toLp 2 a‖ + ‖WithLp.toLp 2 a‖ := norm_add_le _ _
      _ ≤ R := by linarith
  rw [fillDistance_le_iff hBne hBdd]
  intro y hy
  have hcoord : ∀ i : Fin d, ∃ k : Fin (N + 1),
      |y i - (a i + ((k : ℕ) : ℝ) * (b i - a i) / (N : ℝ))| ≤ L / (2 * (N : ℝ)) := by
    intro i
    rcases eq_or_lt_of_le (hab i) with heq | hlt
    · refine ⟨0, ?_⟩
      have hyi : y i = a i := le_antisymm ((hy i).2.trans heq.symm.le) (hy i).1
      have hLi : 0 ≤ L := by linarith [hL i, hab i]
      rw [hyi, heq]
      simp only [Nat.cast_zero, Fin.val_zero, sub_self, zero_mul, zero_div, add_zero, abs_zero]
      positivity
    · let g : Fin (N + 1) → ℝ := fun k ↦ a i + (k : ℝ) * (b i - a i) / (N : ℝ)
      have h1d := fillDistance_Icc_uniformGrid_le hlt hN
      have hy_mem : y i ∈ Set.Icc (a i) (b i) := hy i
      have hinf : Metric.infDist (y i) (Set.range g) ≤ (b i - a i) / (2 * (N : ℝ)) :=
        (le_fillDistance_of_mem (Metric.isBounded_Icc (a i) (b i)) hy_mem).trans h1d
      obtain ⟨q, hq_mem, hq_dist⟩ :=
        exists_mem_dist_eq_infDist (Finset.univ_nonempty.image g) (y i)
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq_mem
      refine ⟨k, ?_⟩
      have hset : ((Finset.univ.image g : Finset ℝ) : Set ℝ) = Set.range g := by
        ext z; simp
      rw [hset] at hq_dist
      rw [← Real.dist_eq, hq_dist]
      refine hinf.trans ?_
      exact div_le_div_of_nonneg_right (hL i) (by positivity)
  let idx : Fin d → Fin (N + 1) := fun i ↦ (hcoord i).choose
  let q : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ if N = 0 then (a i + b i) / 2 else
      a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (N : ℝ)
  have hq_mem : q ∈ uniformBoxGrid a b N := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
  refine (Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hq_mem)).trans ?_
  rw [EuclideanSpace.dist_eq]
  have hNne : N ≠ 0 := hN.ne'
  have hsum : ∑ i : Fin d, dist (y i) (q i) ^ 2 ≤
      (d : ℝ) * (L / (2 * (N : ℝ))) ^ 2 := by
    calc ∑ i : Fin d, dist (y i) (q i) ^ 2
        ≤ ∑ _i : Fin d, (L / (2 * (N : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hci := (hcoord i).choose_spec
            have hqi : q i = a i + ((idx i : ℕ) : ℝ) * (b i - a i) / (N : ℝ) := by
              simp [q, hNne]
            rw [hqi, Real.dist_eq]
            exact pow_le_pow_left₀ (abs_nonneg _) hci 2
      _ = (d : ℝ) * (L / (2 * (N : ℝ))) ^ 2 := by simp
  refine (Real.sqrt_le_sqrt hsum).trans ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hL_nonneg : 0 ≤ L := by linarith [hL ⟨0, hd⟩, hab ⟨0, hd⟩]
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]

end RefGrid

/-! ### 4. Nontrivial positive and sharpness witnesses -/

section Witnesses

/-- **Positive FPS witness on `{0, 1, 3, 10} ⊂ ℝ`**: `fpsSet X 2` has exact cardinality `2`, is a
subset of `X`, satisfies `IsDataReduction fpsSet`, and achieves
`fillDistance (fpsSet X 2) X ≤ 6`. -/
theorem exists_fpsSet_witness_real :
    let X : Finset ℝ := {0, 1, 3, 10}
    (fpsSet X 2).card = 2 ∧ fpsSet X 2 ⊆ X ∧
      IsDataReduction (fpsSet (E := ℝ)) ∧
      fillDistance (fpsSet X 2 : Set ℝ) (X : Set ℝ) ≤ 6 := by
  intro X
  have hXcard : X.card = 4 := by
    have h01310 : (0 : ℝ) ∉ ({1, 3, 10} : Finset ℝ) := by simp
    have h1310 : (1 : ℝ) ∉ ({3, 10} : Finset ℝ) := by simp
    have h310 : (3 : ℝ) ∉ ({10} : Finset ℝ) := by simp
    simp only [X]
    rw [Finset.card_insert_of_notMem h01310, Finset.card_insert_of_notMem h1310,
      Finset.card_insert_of_notMem h310, Finset.card_singleton]
  have hcard : (fpsSet X 2).card = 2 := by
    rw [card_fpsSet_eq_min, hXcard]
    norm_num
  have hT_ne : ({0, 10} : Finset ℝ).Nonempty := ⟨0, by simp⟩
  have hT_card : ({0, 10} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  have hT_fd : fillDistance (({0, 10} : Finset ℝ) : Set ℝ) (X : Set ℝ) ≤ 3 := by
    rw [fillDistance_le_iff (Finset.coe_nonempty.mpr ⟨0, by simp [X]⟩) X.finite_toSet.isBounded]
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, X] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rw [Metric.infDist_zero_of_mem (by simp)]; norm_num
    · exact (Metric.infDist_le_dist_of_mem (x := (1 : ℝ)) (y := (0 : ℝ)) (by simp)).trans
        (by rw [Real.dist_eq]; norm_num)
    · exact (Metric.infDist_le_dist_of_mem (x := (3 : ℝ)) (y := (0 : ℝ)) (by simp)).trans
        (by rw [Real.dist_eq]; norm_num)
    · rw [Metric.infDist_zero_of_mem (by simp)]; norm_num
  refine ⟨hcard, fpsSet_subset X 2, isDataReduction_fpsSet, ?_⟩
  exact (fillDistance_fpsSet_le_two_mul (by norm_num) hT_ne hT_card).trans (by linarith)

/-- **Sharpness witness for the factor `2` in `fillDistance_refGridReduction_le`**: on
`X = {0, 2} ⊂ ℝ` and `Q = {1}`, `fillDistance Q X = 1`, while `refGridReduction X Q` is a
singleton `{s}` with `s ∈ {0, 2}`, forcing `fillDistance (refGridReduction X Q) X = 2 = 2 * 1`. -/
theorem exists_refGridReduction_factor_two_sharp_witness :
    let X : Finset ℝ := {0, 2}
    let Q : Finset ℝ := {1}
    fillDistance (Q : Set ℝ) (X : Set ℝ) = 1 ∧
      fillDistance (refGridReduction X Q : Set ℝ) (X : Set ℝ) =
        2 * fillDistance (Q : Set ℝ) (X : Set ℝ) := by
  intro X Q
  have hXne : (X : Set ℝ).Nonempty := ⟨0, by simp [X]⟩
  have hQ_le : fillDistance (Q : Set ℝ) (X : Set ℝ) ≤ 1 := by
    rw [fillDistance_le_iff hXne X.finite_toSet.isBounded]
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, X] at hy
    rcases hy with rfl | rfl <;>
      exact (Metric.infDist_le_dist_of_mem (y := (1 : ℝ)) (by simp [Q])).trans
        (by rw [Real.dist_eq]; norm_num)
  have hQ_ge : 1 ≤ fillDistance (Q : Set ℝ) (X : Set ℝ) := by
    have h0 := le_fillDistance_of_mem (X := (Q : Set ℝ)) X.finite_toSet.isBounded (y := (0 : ℝ))
      (by simp [X])
    have hinf : Metric.infDist (0 : ℝ) (Q : Set ℝ) = 1 := by
      simp [Q, Metric.infDist_singleton, Real.dist_eq]
    linarith
  have hQ_eq : fillDistance (Q : Set ℝ) (X : Set ℝ) = 1 := le_antisymm hQ_le hQ_ge
  have hX_ne' : X.Nonempty := ⟨0, by simp [X]⟩
  have hred : refGridReduction X Q = {nearestPoint X hX_ne' 1} := by
    rw [refGridReduction_def]
    split_ifs
    simp [Q]
  have hmem := nearestPoint_mem X hX_ne' 1
  simp only [Finset.mem_insert, Finset.mem_singleton, X] at hmem
  have hred_ge : 2 ≤ fillDistance (refGridReduction X Q : Set ℝ) (X : Set ℝ) := by
    rw [hred]
    rcases hmem with hs | hs <;> rw [hs]
    · have h2 := le_fillDistance_of_mem (X := ({(0 : ℝ)} : Set ℝ)) X.finite_toSet.isBounded
        (y := (2 : ℝ)) (by simp [X])
      have hinf : Metric.infDist (2 : ℝ) ({(0 : ℝ)} : Set ℝ) = 2 := by
        simp [Metric.infDist_singleton]
      simpa [Finset.coe_singleton] using hinf.symm.le.trans h2
    · have h0 := le_fillDistance_of_mem (X := ({(2 : ℝ)} : Set ℝ)) X.finite_toSet.isBounded
        (y := (0 : ℝ)) (by simp [X])
      have hinf : Metric.infDist (0 : ℝ) ({(2 : ℝ)} : Set ℝ) = 2 := by
        simp [Metric.infDist_singleton]
      simpa [Finset.coe_singleton] using hinf.symm.le.trans h0
  refine ⟨hQ_eq, le_antisymm ?_ ?_⟩
  · exact fillDistance_refGridReduction_le X Q
  · linarith [hQ_eq, hred_ge]

end Witnesses

end Metric
