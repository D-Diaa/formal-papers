module

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicityConst
public import PaperLib.Analysis.MetricGraph.RealTree
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Sharp Four-Point and Rips Hyperbolicity Constants of $\ell_1$-Products

This module develops the metric, variational, geodesic, and sharp Gromov/Rips hyperbolicity theory
of finite $\ell_1$-products `PiLp 1 Y`:

- **$\ell_1$-product distances, diameters, and total variation**:
  `PiLp.edist_one_eq_sum`, `PiLp.dist_one_eq_sum`, `PiLp.ediam_one_eq_sum`,
  `PiLp.isBounded_univ_one_iff`, `PiLp.diam_one_eq_sum`, `Metric.eVariationOn_piLp_one_eq_sum`.
- **Sequential geodesics and tree-projection rigidity**:
  `PiLp.sequentialGeodesic`, `PiLp.sequentialGeodesic_def`, `PiLp.sequentialGeodesic_apply`,
  `PiLp.sequentialGeodesic_apply_eq_left`, `PiLp.sequentialGeodesic_apply_eq_right`,
  `PiLp.isGeodesicSegment_sequentialGeodesic`, `PiLp.isGeodesicSpace_one`,
  `PiLp.isGeodesicSegment_one_proj_monotone`.
- **Sharp four-point constant of $\ell_1$-products**:
  `Metric.piLpOneExtremalQuadruple`, `Metric.fourPointDefect_extremalQuadruple`,
  `Metric.fourPointConst_piLp_one_eq`, `Metric.exists_fourPointDefect_eq_piLp_one`.
- **Sharp Rips constant of $\ell_1$-products of compact $\mathbb{R}$-trees & witnesses**:
  `Metric.ripsConst_piLp_one_le_sum_sub`, `Metric.ripsConst_piLp_one_of_isRealTree`,
  `Metric.fourPointConst_piLp_one_unitCube_fin_three`,
  `Metric.ripsConst_piLp_one_unitCube_fin_three`,
  `Metric.fourPointConst_piLp_one_dominantRect`, `Metric.ripsConst_piLp_one_dominantRect`.
-/

@[expose] public section

open Set
open scoped ENNReal

/-! ### Section 1: $\ell_1$-Product Distances, Diameters, and Total Variation -/

namespace PiLp

section L1Metric

variable {ι : Type*} [Fintype ι] {Y : ι → Type*}

/-- Extended distance in `PiLp 1 Y` is the sum of coordinate extended distances. -/
@[simp, grind =]
theorem edist_one_eq_sum [∀ i, PseudoEMetricSpace (Y i)] (x y : PiLp 1 Y) :
    edist x y = ∑ i : ι, edist (x i) (y i) := by
  rw [PiLp.edist_eq_sum (p := 1) (by simp)]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]

/-- Distance in `PiLp 1 Y` is the sum of coordinate distances. -/
@[simp, grind =]
theorem dist_one_eq_sum [∀ i, PseudoMetricSpace (Y i)] (x y : PiLp 1 Y) :
    dist x y = ∑ i : ι, dist (x i) (y i) := by
  rw [PiLp.dist_eq_sum (p := 1) (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]

private lemma ennreal_exists_lt_add {c a b : ℝ≥0∞} (h : c < a + b) :
    ∃ c₁ c₂ : ℝ≥0∞, c₁ ≤ a ∧ c₂ ≤ b ∧
      (a ≠ 0 → c₁ < a) ∧ (b ≠ 0 → c₂ < b) ∧ c ≤ c₁ + c₂ := by
  by_cases ha : a = 0
  · subst ha; rw [zero_add] at h
    exact ⟨0, c, le_rfl, h.le, fun h0 ↦ absurd rfl h0, fun _ ↦ h, by simp⟩
  by_cases hb : b = 0
  · subst hb; rw [add_zero] at h
    exact ⟨c, 0, h.le, le_rfl, fun _ ↦ h, fun h0 ↦ absurd rfl h0, by simp⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hle⟩ := ENNReal.exists_lt_add_of_lt_add h ha hb
  exact ⟨c₁, c₂, hc₁.le, hc₂.le, fun _ ↦ hc₁, fun _ ↦ hc₂, hle.le⟩

private lemma ennreal_sum_approx {ι : Type*} [DecidableEq ι] (f : ι → ℝ≥0∞)
    (P : Finset ι → ℝ≥0∞ → Prop) (h0 : ∀ s, P s 0)
    (hmono : ∀ s c₁ c₂, c₁ ≤ c₂ → P s c₂ → P s c₁)
    (hstep : ∀ a s, a ∉ s → ∀ c₁ c₂,
      (f a ≠ 0 → c₁ < f a) → c₁ ≤ f a → P s c₂ → P (insert a s) (c₁ + c₂)) :
    ∀ (s : Finset ι) (c : ℝ≥0∞), c ≤ ∑ i ∈ s, f i →
      (∑ i ∈ s, f i ≠ 0 → c < ∑ i ∈ s, f i) → P s c := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c hc _; simp only [Finset.sum_empty, nonpos_iff_eq_zero] at hc; subst hc; exact h0 ∅
  | @insert a s ha ih =>
    intro c hc hlt
    by_cases hsum0 : ∑ i ∈ insert a s, f i = 0
    · rw [hsum0, nonpos_iff_eq_zero] at hc; subst hc; exact h0 _
    have hc_lt := hlt hsum0; rw [Finset.sum_insert ha] at hc_lt
    obtain ⟨c₁, c₂, hc₁, hc₂, hlt₁, hlt₂, hcle⟩ := ennreal_exists_lt_add hc_lt
    exact hmono _ _ _ hcle (hstep a s ha c₁ c₂ hlt₁ hc₁ (ih c₂ hc₂ hlt₂))

/-- Extended diameter of `PiLp 1 Y` equals the sum of the factor extended diameters. -/
theorem ediam_one_eq_sum [∀ i, PseudoEMetricSpace (Y i)] [∀ i, Nonempty (Y i)] :
    Metric.ediam (Set.univ : Set (PiLp 1 Y)) = ∑ i : ι, Metric.ediam (Set.univ : Set (Y i)) := by
  refine le_antisymm (Metric.ediam_le fun x _ y _ ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
  · rw [PiLp.edist_one_eq_sum]
    exact Finset.sum_le_sum fun i _ ↦ Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
  · classical
    obtain ⟨u, v, huv⟩ := ennreal_sum_approx (fun i ↦ Metric.ediam (Set.univ : Set (Y i)))
      (fun s c ↦ ∃ u v : ∀ i, Y i, c ≤ ∑ i ∈ s, edist (u i) (v i))
      (fun _ ↦ ⟨fun i ↦ Classical.arbitrary _, fun i ↦ Classical.arbitrary _, zero_le⟩)
      (fun _ _ _ hle ⟨u, v, huv⟩ ↦ ⟨u, v, hle.trans huv⟩)
      (fun a s ha c₁ c₂ hc₁_lt hc₁_le ⟨u, v, huv⟩ ↦ by
        have hxa_ex : ∃ xa ya : Y a, c₁ ≤ edist xa ya := by
          by_cases ha0 : Metric.ediam (Set.univ : Set (Y a)) = 0
          · rw [ha0, nonpos_iff_eq_zero] at hc₁_le; subst hc₁_le
            exact ⟨Classical.arbitrary _, Classical.arbitrary _, zero_le⟩
          · by_contra hno; push Not at hno
            exact not_le_of_gt (hc₁_lt ha0) (Metric.ediam_le fun x _ y _ ↦ (hno x y).le)
        obtain ⟨xa, ya, hxa⟩ := hxa_ex
        refine ⟨Function.update u a xa, Function.update v a ya, ?_⟩
        have hrest : ∑ i ∈ s, edist (Function.update u a xa i) (Function.update v a ya i) =
            ∑ i ∈ s, edist (u i) (v i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hia : i ≠ a := fun h ↦ ha (h ▸ hi); simp [hia]
        rw [Finset.sum_insert ha, Function.update_self, Function.update_self, hrest]
        exact add_le_add hxa huv)
      Finset.univ r hr.le fun _ ↦ hr
    exact huv.trans <| (PiLp.edist_one_eq_sum (WithLp.toLp 1 u) (WithLp.toLp 1 v)).symm ▸
      Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)

/-- Finite diameter of `PiLp 1 Y` equals the sum of factor diameters when every factor is bounded.
-/
theorem diam_one_eq_sum [∀ i, PseudoMetricSpace (Y i)] [∀ i, Nonempty (Y i)]
    (hbdd : ∀ i : ι, Bornology.IsBounded (Set.univ : Set (Y i))) :
    Metric.diam (Set.univ : Set (PiLp 1 Y)) = ∑ i : ι, Metric.diam (Set.univ : Set (Y i)) := by
  simp only [Metric.diam, PiLp.ediam_one_eq_sum]
  exact ENNReal.toReal_sum fun i _ ↦ (hbdd i).ediam_ne_top

end L1Metric

/-- `Set.univ : Set (PiLp 1 Y)` is bounded iff every factor `Y i` is bounded. -/
theorem isBounded_univ_one_iff {ι : Type*} [Finite ι] {Y : ι → Type*}
    [∀ i, PseudoMetricSpace (Y i)] [∀ i, Nonempty (Y i)] :
    Bornology.IsBounded (Set.univ : Set (PiLp 1 Y)) ↔
      ∀ i : ι, Bornology.IsBounded (Set.univ : Set (Y i)) := by
  cases nonempty_fintype ι
  simp only [Metric.isBounded_iff_ediam_ne_top, PiLp.ediam_one_eq_sum, ENNReal.sum_ne_top,
    Finset.mem_univ, forall_true_left]

end PiLp

namespace Metric

section EVariationOnPiLpOne

variable {α ι : Type*} [LinearOrder α] [Fintype ι] {Y : ι → Type*}
  [∀ i, PseudoEMetricSpace (Y i)]

private lemma eVariationOn_eq_iSup_finset {E : Type*} [PseudoEMetricSpace E]
    (f : α → E) (s : Set α) :
    eVariationOn f s =
      ⨆ (A : Finset α) (_ : (A : Set α) ⊆ s), eVariationOn f (A : Set α) := by
  refine le_antisymm (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_)
    (iSup₂_le fun A hA ↦ eVariationOn.mono f hA)
  classical
  let A : Finset α := (Finset.range (n + 1)).image u
  have hAs : (A : Set α) ⊆ s := by
    intro x hx; simp only [A, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio] at hx
    rcases hx with ⟨k, -, rfl⟩; exact hus k
  have hAimg : u '' Iic n = (A : Set α) := by
    ext x; simp only [A, Finset.coe_image, Finset.coe_range, mem_image, mem_Iic, mem_Iio]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, Nat.lt_succ_of_le hk, h⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k, Nat.lt_succ_iff.mp hk, h⟩⟩
  refine le_iSup₂_of_le A hAs ?_
  rw [← hAimg, eVariationOn.image_range_of_monotone f hu n]
  exact (Finset.sum_congr rfl fun _ _ ↦ edist_comm _ _).le

private lemma eVariationOn_piLp_one_finset (γ : α → PiLp 1 Y) (A : Finset α) :
    eVariationOn γ (A : Set α) = ∑ i : ι, eVariationOn (fun t ↦ γ t i) (A : Set α) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  let u : ℕ → α := fun k ↦ A.orderEmbOfFin rfl ⟨min k (A.card - 1), by
    have := A.card_pos.mpr hAne; omega⟩
  have hu : Monotone u := fun _ _ hab ↦
    (A.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (min_le_min_right _ hab))
  have hAimg : (A : Set α) = u '' Iic (A.card - 1) := by
    ext x; simp only [← A.range_orderEmbOfFin rfl, mem_image, mem_Iic, mem_range, u]
    have hpos := A.card_pos.mpr hAne
    exact ⟨fun ⟨k, hk⟩ ↦
        ⟨k.1, by omega, by simpa [Nat.min_eq_left (by omega : k.1 ≤ A.card - 1)] using hk⟩,
      fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k, by omega⟩, by simpa [Nat.min_eq_left hk] using hkx⟩⟩
  rw [hAimg, eVariationOn.image_range_of_monotone γ hu (A.card - 1)]
  simp_rw [eVariationOn.image_range_of_monotone (fun t ↦ γ t _) hu (A.card - 1),
    PiLp.edist_one_eq_sum]
  exact Finset.sum_comm

/-- Exact coordinate additivity of total variation for curves in `PiLp 1 Y` on any subset `s` of a
linear order (in particular any closed interval `Set.Icc a b`):
`eVariationOn γ s = ∑ i, eVariationOn (fun t ↦ γ t i) s`. -/
theorem eVariationOn_piLp_one_eq_sum (γ : α → PiLp 1 Y) (s : Set α) :
    eVariationOn γ s = ∑ i : ι, eVariationOn (fun t ↦ γ t i) s := by
  refine le_antisymm ?_ (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
  · rw [eVariationOn_eq_iSup_finset γ s]
    refine iSup₂_le fun A hAs ↦ ?_
    rw [eVariationOn_piLp_one_finset γ A]
    exact Finset.sum_le_sum fun i _ ↦ eVariationOn.mono (fun t ↦ γ t i) hAs
  · classical
    obtain ⟨A, hAs, hA⟩ := PiLp.ennreal_sum_approx (fun i ↦ eVariationOn (fun t ↦ γ t i) s)
      (fun S c ↦ ∃ A : Finset α, (A : Set α) ⊆ s ∧
        c ≤ ∑ i ∈ S, eVariationOn (fun t ↦ γ t i) (A : Set α))
      (fun _ ↦ ⟨∅, by simp, zero_le⟩)
      (fun _ _ _ hle ⟨A, hAs, hA⟩ ↦ ⟨A, hAs, hle.trans hA⟩)
      (fun a S ha c₁ c₂ hc₁_lt hc₁_le ⟨A₂, hA₂s, hA₂⟩ ↦ by
        have hA₁_ex : ∃ A₁ : Finset α, (A₁ : Set α) ⊆ s ∧
            c₁ ≤ eVariationOn (fun t ↦ γ t a) (A₁ : Set α) := by
          by_cases ha0 : eVariationOn (fun t ↦ γ t a) s = 0
          · rw [ha0, nonpos_iff_eq_zero] at hc₁_le; subst hc₁_le
            exact ⟨∅, by simp, zero_le⟩
          · have h1 := hc₁_lt ha0
            rw [eVariationOn_eq_iSup_finset] at h1; simp only [lt_iSup_iff] at h1
            obtain ⟨A₁, hA₁s, hA₁⟩ := h1; exact ⟨A₁, hA₁s, hA₁.le⟩
        obtain ⟨A₁, hA₁s, hA₁⟩ := hA₁_ex
        refine ⟨A₁ ∪ A₂, by rw [Finset.coe_union]; exact union_subset hA₁s hA₂s, ?_⟩
        rw [Finset.sum_insert ha]
        exact add_le_add
          (hA₁.trans (eVariationOn.mono _ (Finset.coe_subset.mpr Finset.subset_union_left)))
          (hA₂.trans (Finset.sum_le_sum fun _ _ ↦
            eVariationOn.mono _ (Finset.coe_subset.mpr Finset.subset_union_right))))
      Finset.univ r hr.le fun _ ↦ hr
    exact hA.trans <| (eVariationOn_piLp_one_finset γ A).symm ▸ eVariationOn.mono γ hAs

end EVariationOnPiLpOne

end Metric

/-! ### Section 2: Sequential Geodesics and Monotone Tree Projections in `PiLp 1 Y` -/

namespace PiLp

section SequentialGeodesic

variable {ι : Type*} {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)]

private lemma sum_ite_lt_succ {k : ℕ} (f : Fin k → ℝ) {m : ℕ} (hm : m < k) :
    (∑ j : Fin k, if j.1 < m + 1 then f j else 0) =
      (∑ j : Fin k, if j.1 < m then f j else 0) + f ⟨m, hm⟩ := by
  have hsplit : ∀ j : Fin k, (if j.1 < m + 1 then f j else 0) =
      (if j.1 < m then f j else 0) + (if j = ⟨m, hm⟩ then f j else 0) := fun j ↦ by
    by_cases hlt : j.1 < m
    · have hne : j ≠ ⟨m, hm⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : j = ⟨m, hm⟩
      · subst heq; simp
      · have hnot : ¬ j.1 < m + 1 := fun h ↦ heq (Fin.ext (by dsimp; omega))
        simp [hlt, heq, hnot]
  simp_rw [hsplit]; simp [Finset.sum_add_distrib]

/-- Cumulative length of the first `m` factors along an ordering `e : Fin k ≃ ι`. -/
def prefixDist {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) (m : ℕ) : ℝ :=
  ∑ j : Fin k, if j.1 < m then dist (a (e j)) (b (e j)) else 0

lemma prefixDist_def {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) (m : ℕ) :
    prefixDist e a b m = ∑ j : Fin k, if j.1 < m then dist (a (e j)) (b (e j)) else 0 := rfl

@[simp, grind =]
lemma prefixDist_zero {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) :
    prefixDist e a b 0 = 0 := by simp [prefixDist_def]

/-- Step recurrence for `PiLp.prefixDist`. -/
lemma prefixDist_succ {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) {m : ℕ} (hm : m < k) :
    prefixDist e a b (m + 1) = prefixDist e a b m + dist (a (e ⟨m, hm⟩)) (b (e ⟨m, hm⟩)) :=
  sum_ite_lt_succ (fun j ↦ dist (a (e j)) (b (e j))) hm

/-- Total prefix length across all `k` coordinates equals the $\ell_1$-distance `dist a b`. -/
lemma prefixDist_end [Fintype ι] {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) :
    prefixDist e a b k = dist a b := by
  rw [prefixDist_def, PiLp.dist_one_eq_sum]
  exact (Finset.sum_congr rfl fun j _ ↦ by simp [j.2]).trans
    (Fintype.sum_equiv e _ _ fun _ ↦ rfl)

/-- `PiLp.prefixDist` is monotone in the stage index `m`. -/
lemma prefixDist_mono {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) :
    Monotone (prefixDist e a b) := fun _ _ h ↦
  Finset.sum_le_sum fun _ _ ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 h) h2
    · exact dist_nonneg
    · exact le_rfl

/-- `PiLp.prefixDist` is nonnegative. -/
lemma prefixDist_nonneg {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) (m : ℕ) :
    0 ≤ prefixDist e a b m :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact dist_nonneg; exact le_rfl]

private lemma prefixDist_succ_symm {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) (i : ι) :
    prefixDist e a b ((e.symm i).1 + 1) = prefixDist e a b (e.symm i).1 + dist (a i) (b i) := by
  have h := prefixDist_succ e a b (e.symm i).2
  rwa [show e ⟨(e.symm i).1, (e.symm i).2⟩ = i by rw [Fin.eta]; exact e.apply_symm_apply i] at h

variable [Fintype ι]

/-- Sequential arclength-proportional coordinate parameter for coordinate `i` along the ordering
`e : Fin k ≃ ι` at global parameter `t ∈ [0, 1]`. -/
noncomputable def sequentialParam {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y)
    (t : ℝ) (i : ι) : ℝ :=
  if dist (a i) (b i) = 0 then (if t ≤ 0 then 0 else 1)
  else max 0 (min 1 ((t * dist a b - prefixDist e a b (e.symm i).1) / dist (a i) (b i)))

lemma sequentialParam_def {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) (t : ℝ) (i : ι) :
    sequentialParam e a b t i =
      if dist (a i) (b i) = 0 then (if t ≤ 0 then 0 else 1)
      else max 0 (min 1 ((t * dist a b - prefixDist e a b (e.symm i).1) / dist (a i) (b i))) := rfl

/-- Sequential geodesic concatenation in `PiLp 1 Y`: given an ordering `e : Fin k ≃ ι` and
coordinate curves `α i : ℝ → Y i`, traverses `e 0`, …, `e (k - 1)` at constant global speed
`dist a b` over `t ∈ [0, 1]`. -/
noncomputable def sequentialGeodesic {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y)
    (α : ∀ i, ℝ → Y i) (t : ℝ) : PiLp 1 Y :=
  WithLp.toLp 1 fun i ↦ α i (sequentialParam e a b t i)

lemma sequentialGeodesic_def {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y)
    (α : ∀ i, ℝ → Y i) (t : ℝ) :
    sequentialGeodesic e a b α t = WithLp.toLp 1 fun i ↦ α i (sequentialParam e a b t i) := rfl

@[simp, grind =]
lemma sequentialGeodesic_apply {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y)
    (α : ∀ i, ℝ → Y i) (t : ℝ) (i : ι) :
    sequentialGeodesic e a b α t i = α i (sequentialParam e a b t i) := rfl

private lemma sequentialParam_mem_Icc {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y)
    (t : ℝ) (i : ι) : sequentialParam e a b t i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sequentialParam_def]; split_ifs <;> simp [max_le, zero_le_one]

/-- When `t * dist a b ≤ prefixDist e a b (e.symm i).1` and `dist (a i) (b i) > 0`, coordinate `i`
has not started moving yet (`sequentialParam = 0`). -/
theorem sequentialParam_eq_zero_of_le {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y)
    {t : ℝ} {i : ι} (hd : 0 < dist (a i) (b i))
    (ht : t * dist a b ≤ prefixDist e a b (e.symm i).1) :
    sequentialParam e a b t i = 0 := by
  rw [sequentialParam_def]; simp only [hd.ne', ↓reduceIte]
  have hle : (t * dist a b - prefixDist e a b (e.symm i).1) / dist (a i) (b i) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

/-- When `prefixDist e a b ((e.symm i).1 + 1) ≤ t * dist a b` and `dist (a i) (b i) > 0`,
coordinate `i` has already arrived at `b i` (`sequentialParam = 1`). -/
theorem sequentialParam_eq_one_of_ge {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y)
    {t : ℝ} {i : ι} (hd : 0 < dist (a i) (b i))
    (ht : prefixDist e a b ((e.symm i).1 + 1) ≤ t * dist a b) :
    sequentialParam e a b t i = 1 := by
  rw [sequentialParam_def]; simp only [hd.ne', ↓reduceIte]
  have hps := prefixDist_succ_symm e a b i
  have hge : 1 ≤ (t * dist a b - prefixDist e a b (e.symm i).1) / dist (a i) (b i) := by
    rw [le_div_iff₀ hd, one_mul]; linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

/-- When `t * dist a b` lies inside stage `[prefixDist m, prefixDist (m + 1)]` of coordinate `i`
with `dist (a i) (b i) > 0`, `sequentialParam` is the exact affine fraction. -/
theorem sequentialParam_eq_div_of_mem {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y)
    {t : ℝ} {i : ι} (hd : 0 < dist (a i) (b i))
    (hlo : prefixDist e a b (e.symm i).1 ≤ t * dist a b)
    (hhi : t * dist a b ≤ prefixDist e a b ((e.symm i).1 + 1)) :
    sequentialParam e a b t i =
      (t * dist a b - prefixDist e a b (e.symm i).1) / dist (a i) (b i) := by
  rw [sequentialParam_def]; simp only [hd.ne', ↓reduceIte]
  have hps := prefixDist_succ_symm e a b i
  rw [min_eq_right ((div_le_one hd).mpr (by linarith)),
    max_eq_right (div_nonneg (sub_nonneg.mpr hlo) hd.le)]

/-- Coordinate evaluation of `PiLp.sequentialGeodesic` before stage `e.symm i` begins. -/
theorem sequentialGeodesic_apply_eq_left {k : ℕ} (e : Fin k ≃ ι) {a b : PiLp 1 Y}
    {α : ∀ i, ℝ → Y i} (hα : ∀ i, TauCeti.IsGeodesicSegment (α i) (a i) (b i))
    {t : ℝ} {i : ι} (hd : 0 < dist (a i) (b i))
    (ht : t * dist a b ≤ prefixDist e a b (e.symm i).1) :
    sequentialGeodesic e a b α t i = a i := by
  rw [sequentialGeodesic_apply, sequentialParam_eq_zero_of_le e a b hd ht, (hα i).source]

/-- Coordinate evaluation of `PiLp.sequentialGeodesic` after stage `e.symm i` finishes. -/
theorem sequentialGeodesic_apply_eq_right {k : ℕ} (e : Fin k ≃ ι) {a b : PiLp 1 Y}
    {α : ∀ i, ℝ → Y i} (hα : ∀ i, TauCeti.IsGeodesicSegment (α i) (a i) (b i))
    {t : ℝ} {i : ι} (hd : 0 < dist (a i) (b i))
    (ht : prefixDist e a b ((e.symm i).1 + 1) ≤ t * dist a b) :
    sequentialGeodesic e a b α t i = b i := by
  rw [sequentialGeodesic_apply, sequentialParam_eq_one_of_ge e a b hd ht, (hα i).target]

private lemma sequentialParam_mul_dist_eq {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) (t : ℝ)
    (i : ι) :
    sequentialParam e a b t i * dist (a i) (b i) =
      max 0 (min (dist (a i) (b i)) (t * dist a b - prefixDist e a b (e.symm i).1)) := by
  rw [sequentialParam_def]
  by_cases hd : dist (a i) (b i) = 0
  · rw [hd, mul_zero]
    rcases le_or_gt (t * dist a b - prefixDist e a b (e.symm i).1) 0 with h | h
    · rw [min_eq_right h, max_eq_left h]
    · rw [min_eq_left h.le, max_self]
  · simp only [hd, ↓reduceIte]
    rw [max_mul_of_nonneg _ _ dist_nonneg, zero_mul, min_mul_of_nonneg _ _ dist_nonneg, one_mul,
      div_mul_cancel₀ _ hd]

private lemma sum_clamp_eq_interval {k : ℕ} (e : Fin k ≃ ι) (a b : PiLp 1 Y) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ dist a b) :
    ∑ j : Fin k, max 0 (min (dist (a (e j)) (b (e j))) (u - prefixDist e a b j.1)) = u := by
  suffices h : ∀ m ≤ k,
      ∑ j : Fin k, (if j.1 < m then
        max 0 (min (dist (a (e j)) (b (e j))) (u - prefixDist e a b j.1)) else 0) =
      min u (prefixDist e a b m) by
    have hk := h k le_rfl; rw [prefixDist_end e a b, min_eq_left hu1] at hk
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [j.2]).trans hk
  intro m hm
  induction m with
  | zero => simp [hu0]
  | succ m ih =>
    have hmk : m < k := Nat.lt_of_succ_le hm
    rw [sum_ite_lt_succ
      (fun j ↦ max 0 (min (dist (a (e j)) (b (e j))) (u - prefixDist e a b j.1))) hmk,
      ih hmk.le, prefixDist_succ e a b hmk]
    set P := prefixDist e a b m; set d := dist (a (e ⟨m, hmk⟩)) (b (e ⟨m, hmk⟩))
    have hd : 0 ≤ d := dist_nonneg
    rcases le_total u P with huP | hPu
    · rw [min_eq_left huP, min_eq_left (by linarith : u ≤ P + d),
        min_eq_right (by linarith : u - P ≤ d), max_eq_left (by linarith : u - P ≤ 0), add_zero]
    · rw [min_eq_right hPu]
      rcases le_total u (P + d) with huPd | hPdu
      · rw [min_eq_left huPd, min_eq_right (by linarith : u - P ≤ d),
          max_eq_right (by linarith : 0 ≤ u - P)]; ring
      · rw [min_eq_right hPdu, min_eq_left (by linarith : d ≤ u - P), max_eq_right hd]

/-- For any ordering `e : Fin k ≃ ι` and coordinate geodesic segments `α i` from `a i` to `b i`,
`PiLp.sequentialGeodesic e a b α` is a `TauCeti.IsGeodesicSegment` from `a` to `b` in `PiLp 1 Y`.
-/
theorem isGeodesicSegment_sequentialGeodesic {k : ℕ} (e : Fin k ≃ ι) {a b : PiLp 1 Y}
    {α : ∀ i, ℝ → Y i} (hα : ∀ i, TauCeti.IsGeodesicSegment (α i) (a i) (b i)) :
    TauCeti.IsGeodesicSegment (sequentialGeodesic e a b α) a b := by
  have h0 : ∀ i : ι, sequentialParam e a b 0 i = 0 := fun i ↦ by
    by_cases hd : dist (a i) (b i) = 0
    · rw [sequentialParam_def]; simp [hd]
    · exact sequentialParam_eq_zero_of_le e a b (lt_of_le_of_ne dist_nonneg (Ne.symm hd))
        (by rw [zero_mul]; exact prefixDist_nonneg e a b _)
  have h1 : ∀ i : ι, sequentialParam e a b 1 i = 1 := fun i ↦ by
    by_cases hd : dist (a i) (b i) = 0
    · rw [sequentialParam_def]; simp [hd]
    · refine sequentialParam_eq_one_of_ge e a b (lt_of_le_of_ne dist_nonneg (Ne.symm hd)) ?_
      rw [one_mul, ← prefixDist_end e a b]
      exact prefixDist_mono e a b (Nat.succ_le_of_lt (e.symm i).2)
  refine TauCeti.isGeodesicSegment_of_dist_le
    (PiLp.ext fun i ↦ by rw [sequentialGeodesic_apply, h0 i, (hα i).source])
    (PiLp.ext fun i ↦ by rw [sequentialGeodesic_apply, h1 i, (hα i).target])
    fun s hs t ht hst ↦ ?_
  rw [PiLp.dist_one_eq_sum]
  have hterm : ∀ i, dist (sequentialGeodesic e a b α s i) (sequentialGeodesic e a b α t i) =
      sequentialParam e a b t i * dist (a i) (b i) -
        sequentialParam e a b s i * dist (a i) (b i) := fun i ↦ by
    rw [sequentialGeodesic_apply, sequentialGeodesic_apply,
      (hα i).dist_eq _ (sequentialParam_mem_Icc e a b s i) _ (sequentialParam_mem_Icc e a b t i)]
    have hmono : sequentialParam e a b s i * dist (a i) (b i) ≤
        sequentialParam e a b t i * dist (a i) (b i) := by
      rw [sequentialParam_mul_dist_eq, sequentialParam_mul_dist_eq]
      exact max_le_max le_rfl (min_le_min le_rfl
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hst dist_nonneg) _))
    calc |sequentialParam e a b s i - sequentialParam e a b t i| * dist (a i) (b i)
        = |(sequentialParam e a b s i - sequentialParam e a b t i) * dist (a i) (b i)| := by
          rw [abs_mul, abs_of_nonneg dist_nonneg]
      _ = sequentialParam e a b t i * dist (a i) (b i) -
            sequentialParam e a b s i * dist (a i) (b i) := by
          rw [sub_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
  simp_rw [hterm, Finset.sum_sub_distrib, sequentialParam_mul_dist_eq]
  have hsum_clamp : ∀ u : ℝ, 0 ≤ u → u ≤ dist a b →
      ∑ i : ι, max 0 (min (dist (a i) (b i)) (u - prefixDist e a b (e.symm i).1)) = u :=
    fun u hu0 hu1 ↦ by
      rw [Fintype.sum_equiv e.symm _ (fun j : Fin k ↦
        max 0 (min (dist (a (e j)) (b (e j))) (u - prefixDist e a b j.1)))
        (fun i ↦ by rw [e.apply_symm_apply])]
      exact sum_clamp_eq_interval e a b hu0 hu1
  rw [hsum_clamp _ (mul_nonneg hs.1 dist_nonneg) (mul_le_of_le_one_left dist_nonneg hs.2),
    hsum_clamp _ (mul_nonneg ht.1 dist_nonneg) (mul_le_of_le_one_left dist_nonneg ht.2), sub_mul]

/-- A finite $\ell_1$-product `PiLp 1 Y` of geodesic pseudometric spaces is a geodesic space. -/
instance isGeodesicSpace_one [∀ i, TauCeti.IsGeodesicSpace (Y i)] :
    TauCeti.IsGeodesicSpace (PiLp 1 Y) where
  exists_isGeodesicSegment a b := by
    classical
    obtain ⟨e⟩ := Fintype.truncEquivFin ι
    choose α hα using fun i ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (a i) (b i)
    exact ⟨sequentialGeodesic e.symm a b α, isGeodesicSegment_sequentialGeodesic e.symm hα⟩

end SequentialGeodesic

section GeodesicProjections

variable {ι : Type*} [Fintype ι] {Y : ι → Type*}

/-- Coordinate projection rigidity for geodesics in $\ell_1$-products of metric trees:
if `γ : ℝ → PiLp 1 Y` is a geodesic segment from `a` to `b` and each `Y i` is an `IsRealTree`,
then for every coordinate `i`:
1. `eVariationOn (fun t ↦ γ t i) (Set.Icc 0 1) = edist (a i) (b i)`,
2. `(fun t ↦ γ t i) '' Set.Icc 0 1 = Metric.metricSegment (Y i) (a i) (b i)`,
3. `dist (a i) (γ s i) ≤ dist (a i) (γ t i)` for all `0 ≤ s ≤ t ≤ 1`. -/
theorem isGeodesicSegment_one_proj_monotone [∀ i, MetricSpace (Y i)]
    [∀ i, Metric.IsRealTree (Y i)] {γ : ℝ → PiLp 1 Y} {a b : PiLp 1 Y}
    (hγ : TauCeti.IsGeodesicSegment γ a b) (i : ι) :
    eVariationOn (fun t ↦ γ t i) (Set.Icc 0 1) = edist (a i) (b i) ∧
    (fun t ↦ γ t i) '' Set.Icc (0 : ℝ) 1 = Metric.metricSegment (Y i) (a i) (b i) ∧
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → s ≤ t →
      dist (a i) (γ s i) ≤ dist (a i) (γ t i) := by
  have hle : ∀ j, edist (a j) (b j) ≤ eVariationOn (fun t ↦ γ t j) (Icc 0 1) := fun j ↦ by
    simpa only [hγ.source, hγ.target] using eVariationOn.edist_le (fun t ↦ γ t j)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hsum : ∑ j, eVariationOn (fun t ↦ γ t j) (Icc 0 1) = ∑ j, edist (a j) (b j) := by
    rw [← Metric.eVariationOn_piLp_one_eq_sum γ (Icc 0 1), hγ.eVariationOn_eq,
      PiLp.edist_one_eq_sum]
  have hvar : eVariationOn (fun t ↦ γ t i) (Icc 0 1) = edist (a i) (b i) := by
    classical
    have hfin : ∑ j ∈ Finset.univ.erase i, edist (a j) (b j) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun j _ ↦ edist_ne_top (a j) (b j)
    refine le_antisymm ((ENNReal.add_le_add_iff_right hfin).mp ?_) (hle i)
    calc eVariationOn (fun t ↦ γ t i) (Icc 0 1) + ∑ j ∈ Finset.univ.erase i, edist (a j) (b j)
        ≤ eVariationOn (fun t ↦ γ t i) (Icc 0 1) +
            ∑ j ∈ Finset.univ.erase i, eVariationOn (fun t ↦ γ t j) (Icc 0 1) :=
          add_le_add_right (Finset.sum_le_sum fun j _ ↦ hle j) _
      _ = edist (a i) (b i) + ∑ j ∈ Finset.univ.erase i, edist (a j) (b j) := by
          rw [Finset.add_sum_erase Finset.univ (fun j ↦ eVariationOn (fun t ↦ γ t j) (Icc 0 1))
            (Finset.mem_univ i), hsum,
            ← Finset.add_sum_erase Finset.univ (fun j ↦ edist (a j) (b j)) (Finset.mem_univ i)]
  have hvar_sub : ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
      dist (a i) (γ s i) + dist (γ s i) (γ t i) + dist (γ t i) (b i) = dist (a i) (b i) := by
    intro s t hs ht hst
    have h1 : edist (a i) (γ s i) + edist (γ s i) (γ t i) + edist (γ t i) (b i) ≤
        edist (a i) (b i) := by
      have hs1 : eVariationOn (fun u ↦ γ u i) (Icc 0 s) +
          eVariationOn (fun u ↦ γ u i) (Icc s t) = eVariationOn (fun u ↦ γ u i) (Icc 0 t) := by
        simpa [univ_inter] using
          eVariationOn.Icc_add_Icc (fun u ↦ γ u i) (s := univ) hs.1 hst (mem_univ s)
      have hs2 : eVariationOn (fun u ↦ γ u i) (Icc 0 t) +
          eVariationOn (fun u ↦ γ u i) (Icc t 1) = eVariationOn (fun u ↦ γ u i) (Icc 0 1) := by
        simpa [univ_inter] using
          eVariationOn.Icc_add_Icc (fun u ↦ γ u i) (s := univ) ht.1 ht.2 (mem_univ t)
      have h0s : edist (a i) (γ s i) ≤ eVariationOn (fun u ↦ γ u i) (Icc 0 s) := by
        simpa only [hγ.source] using
          eVariationOn.edist_le (fun u ↦ γ u i) (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
      have hst' : edist (γ s i) (γ t i) ≤ eVariationOn (fun u ↦ γ u i) (Icc s t) :=
        eVariationOn.edist_le (fun u ↦ γ u i) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
      have ht1 : edist (γ t i) (b i) ≤ eVariationOn (fun u ↦ γ u i) (Icc t 1) := by
        simpa only [hγ.target] using
          eVariationOn.edist_le (fun u ↦ γ u i) (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
      calc edist (a i) (γ s i) + edist (γ s i) (γ t i) + edist (γ t i) (b i)
          ≤ eVariationOn (fun u ↦ γ u i) (Icc 0 s) + eVariationOn (fun u ↦ γ u i) (Icc s t) +
            eVariationOn (fun u ↦ γ u i) (Icc t 1) := add_le_add (add_le_add h0s hst') ht1
        _ = edist (a i) (b i) := by rw [hs1, hs2, hvar]
    simp only [edist_dist] at h1
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg] at h1
    exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h1)
      (dist_triangle4 (a i) (γ s i) (γ t i) (b i))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t i ∈ Metric.metricSegment (Y i) (a i) (b i) :=
    fun t ht ↦ Metric.mem_metricSegment_iff.mpr (by simpa [dist_self] using hvar_sub ht ht le_rfl)
  refine ⟨hvar, Subset.antisymm (fun y ⟨t, ht, hty⟩ ↦ hty ▸ hmem t ht) fun y hy ↦ ?_,
    fun s t hs ht hst ↦ ?_⟩
  · have hcont : ContinuousOn (fun t ↦ dist (a i) (γ t i)) (Icc 0 1) :=
      (continuous_const.dist continuous_id).comp_continuousOn
        ((PiLp.continuous_apply 1 Y i).comp_continuousOn hγ.continuousOn)
    have h0val : dist (a i) (γ 0 i) = 0 := by rw [hγ.source, dist_self]
    have h1val : dist (a i) (γ 1 i) = dist (a i) (b i) := by rw [hγ.target]
    have hy_le : dist (a i) y ≤ dist (a i) (b i) := by
      linarith [Metric.mem_metricSegment_iff.mp hy, dist_nonneg (x := y) (y := b i)]
    obtain ⟨t, ht, hdt⟩ := intermediate_value_Icc zero_le_one hcont
      ⟨h0val.symm ▸ dist_nonneg, h1val.symm ▸ hy_le⟩
    exact ⟨t, ht, Metric.IsRealTree.eq_of_mem_metricSegment_of_dist_eq (hmem t ht) hy hdt⟩
  · linarith [hvar_sub hs ht hst, Metric.mem_metricSegment_iff.mp (hmem t ht),
      dist_nonneg (x := γ s i) (y := γ t i)]

end GeodesicProjections

end PiLp

/-! ### Section 3: Four-Point Hyperbolicity Constant of $\ell_1$-Products -/

namespace Metric

section FourPointPiLpOne

variable {ι : Type*} [DecidableEq ι] {Y : ι → Type*}

/-- Explicit extremal quadruple `(x, y, z, w)` in `PiLp 1 Y` associated with a subset `E : Finset ι`
and coordinate pairs `a b : ∀ i, Y i`:
`(x i, y i, z i, w i) = (a i, a i, b i, b i)` for `i ∈ E` and `(a i, b i, a i, b i)` for `i ∉ E`.
-/
def piLpOneExtremalQuadruple (E : Finset ι) (a b : ∀ i, Y i) :
    PiLp 1 Y × PiLp 1 Y × PiLp 1 Y × PiLp 1 Y :=
  (WithLp.toLp 1 a,
   WithLp.toLp 1 fun i ↦ if i ∈ E then a i else b i,
   WithLp.toLp 1 fun i ↦ if i ∈ E then b i else a i,
   WithLp.toLp 1 b)

lemma piLpOneExtremalQuadruple_def (E : Finset ι) (a b : ∀ i, Y i) :
    piLpOneExtremalQuadruple E a b =
      (WithLp.toLp 1 a,
       WithLp.toLp 1 fun i ↦ if i ∈ E then a i else b i,
       WithLp.toLp 1 fun i ↦ if i ∈ E then b i else a i,
       WithLp.toLp 1 b) := rfl

variable [Fintype ι]

/-- Exact four-point defect of `Metric.piLpOneExtremalQuadruple E a b`:
it equals `min (∑ i ∈ E, dist (a i) (b i)) (∑ i ∈ Eᶜ, dist (a i) (b i))`. -/
theorem fourPointDefect_extremalQuadruple [∀ i, PseudoMetricSpace (Y i)]
    (E : Finset ι) (a b : ∀ i, Y i) :
    let q := piLpOneExtremalQuadruple E a b
    fourPointDefect q.1 q.2.1 q.2.2.1 q.2.2.2 =
      min (∑ i ∈ E, dist (a i) (b i)) (∑ i ∈ Eᶜ, dist (a i) (b i)) := by
  dsimp only [piLpOneExtremalQuadruple]
  set DE : ℝ := ∑ i ∈ E, dist (a i) (b i)
  set DEc : ℝ := ∑ i ∈ Eᶜ, dist (a i) (b i)
  have hDE_nn : 0 ≤ DE := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hDEc_nn : 0 ≤ DEc := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hsum_ite : ∀ (S : Finset ι) (f : ι → ℝ), (∀ i, f i = if i ∈ S then dist (a i) (b i) else 0) →
      ∑ i : ι, f i = ∑ i ∈ S, dist (a i) (b i) := fun S f hf ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ hf i, Finset.sum_ite_mem, Finset.univ_inter]
  have hxy : dist (WithLp.toLp 1 a) (WithLp.toLp 1 fun i ↦ if i ∈ E then a i else b i) = DEc :=
    (PiLp.dist_one_eq_sum _ _).trans <| hsum_ite Eᶜ _ fun i ↦ by by_cases hi : i ∈ E <;> simp [hi]
  have hzw : dist (WithLp.toLp 1 fun i ↦ if i ∈ E then b i else a i) (WithLp.toLp 1 b) = DEc :=
    (PiLp.dist_one_eq_sum _ _).trans <| hsum_ite Eᶜ _ fun i ↦ by by_cases hi : i ∈ E <;> simp [hi]
  have hxz : dist (WithLp.toLp 1 a) (WithLp.toLp 1 fun i ↦ if i ∈ E then b i else a i) = DE :=
    (PiLp.dist_one_eq_sum _ _).trans <| hsum_ite E _ fun i ↦ by by_cases hi : i ∈ E <;> simp [hi]
  have hyw : dist (WithLp.toLp 1 fun i ↦ if i ∈ E then a i else b i) (WithLp.toLp 1 b) = DE :=
    (PiLp.dist_one_eq_sum _ _).trans <| hsum_ite E _ fun i ↦ by by_cases hi : i ∈ E <;> simp [hi]
  have hxw : dist (WithLp.toLp 1 a) (WithLp.toLp 1 b) = DE + DEc := by
    rw [PiLp.dist_one_eq_sum, ← Finset.sum_add_sum_compl E]
  have hyz : dist (WithLp.toLp 1 fun i ↦ if i ∈ E then a i else b i)
      (WithLp.toLp 1 fun i ↦ if i ∈ E then b i else a i) = DE + DEc := by
    rw [PiLp.dist_one_eq_sum, ← Finset.sum_add_sum_compl E]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ by simp [hi])
      (Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi, dist_comm])
  rw [fourPointDefect_def, hxy, hzw, hxz, hyw, hxw, hyz,
    max_eq_right (by linarith : DE + DE ≤ DE + DEc + (DE + DEc)),
    max_eq_right (by linarith : DEc + DEc ≤ DE + DEc + (DE + DEc))]
  rcases le_total DE DEc with h | h
  · rw [min_eq_left h, max_eq_left (by linarith : DE + DE ≤ DEc + DEc),
      max_eq_right (by linarith : DE + DE - (DE + DEc + (DE + DEc)) ≤
        DE + DEc + (DE + DEc) - (DEc + DEc)),
      max_eq_right (by linarith : DEc + DEc - (DE + DEc + (DE + DEc)) ≤
        DE + DEc + (DE + DEc) - (DEc + DEc))]; ring
  · rw [min_eq_right h, max_eq_right (by linarith : DEc + DEc ≤ DE + DE),
      max_eq_right (by linarith : DE + DE - (DE + DEc + (DE + DEc)) ≤
        DE + DEc + (DE + DEc) - (DE + DE)),
      max_eq_right (by linarith : DEc + DEc - (DE + DEc + (DE + DEc)) ≤
        DE + DEc + (DE + DEc) - (DE + DE))]; ring

private lemma fourPointDefect_piLp_one_le_partMax [∀ i, PseudoMetricSpace (Y i)]
    (hzero : ∀ i, fourPointConst (Y i) = 0)
    (hbdd : ∀ i, Bornology.IsBounded (Set.univ : Set (Y i))) (x y z w : PiLp 1 Y) :
    fourPointDefect x y z w ≤
      Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset ι ↦
        min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
          (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i))) := by
  have hex : ∀ i : ι, ∃ (lam ε : ℝ) (r : Fin 3), 0 ≤ lam ∧ 0 ≤ ε ∧
      fourPointSum (x i) (y i) (z i) (w i) r = lam - 2 * ε ∧
      (∀ t : Fin 3, t ≠ r → fourPointSum (x i) (y i) (z i) (w i) t = lam) ∧
      ε ≤ Metric.diam (Set.univ : Set (Y i)) := fun i ↦ by
    obtain ⟨lam, ε, r, hlam, hε, hr, hother, -, hD⟩ :=
      exists_deficit_of_fourPointConst_eq_zero (hzero i) (x i) (y i) (z i) (w i)
    exact ⟨lam, ε, r, hlam, hε, hr, hother,
      hD _ fun a b ↦ Metric.dist_le_diam_of_mem (hbdd i) (mem_univ a) (mem_univ b)⟩
  choose lam ε r hlam hε hr hother hεD using hex
  set L : ℝ := ∑ i : ι, lam i
  let e : Fin 3 → ℝ := fun k ↦ ∑ i : ι, if r i = k then ε i else 0
  have he_nn : ∀ k : Fin 3, 0 ≤ e k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hε i; exact le_rfl]
  have hsum_k : ∀ k : Fin 3, fourPointSum x y z w k = L - 2 * e k := fun k ↦ by
    have hcoord : fourPointSum x y z w k = ∑ i : ι, fourPointSum (x i) (y i) (z i) (w i) k := by
      fin_cases k
      · simp only [Fin.zero_eta, fourPointSum_zero, PiLp.dist_one_eq_sum, Finset.sum_add_distrib]
      · simp only [Fin.mk_one, fourPointSum_one, PiLp.dist_one_eq_sum, Finset.sum_add_distrib]
      · simp only [Fin.reduceFinMk, fourPointSum_two, PiLp.dist_one_eq_sum, Finset.sum_add_distrib]
    rw [hcoord]
    have hpt : ∀ i : ι, fourPointSum (x i) (y i) (z i) (w i) k =
        lam i - 2 * (if r i = k then ε i else 0) := fun i ↦ by
      by_cases hri : r i = k
      · subst hri; simp [hr i]
      · simp [hri, hother i k (Ne.symm hri)]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hbound_pair : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ →
      min (e k₁) (e k₂) ≤ Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset ι ↦
        min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
          (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i))) := fun k₁ k₂ hne ↦ by
    let E : Finset ι := Finset.univ.filter fun i ↦ r i = k₁
    have h1 : e k₁ ≤ ∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)) := by
      dsimp only [e]; rw [← Finset.sum_filter]; exact Finset.sum_le_sum fun i _ ↦ hεD i
    have h2 : e k₂ ≤ ∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i)) := by
      dsimp only [e]; rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum fun i _ ↦ hεD i).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ Metric.diam_nonneg)
      rw [Finset.mem_filter] at hi; rw [Finset.mem_compl, Finset.mem_filter]
      exact fun h ↦ hne (h.2.symm.trans hi.2)
    exact (min_le_min h1 h2).trans (Finset.le_sup' (f := fun E : Finset ι ↦
      min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
        (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i)))) (Finset.mem_univ E))
  have hs0 := hsum_k 0; have hs1 := hsum_k 1; have hs2 := hsum_k 2
  simp only [fourPointSum_zero, fourPointSum_one, fourPointSum_two] at hs0 hs1 hs2
  set P := Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset ι ↦
    min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
      (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i)))
  rw [fourPointDefect_def, hs0, hs1, hs2, div_le_iff₀ zero_lt_two, max_le_iff, max_le_iff]
  have hbranch : ∀ a b c : ℝ, 0 ≤ a → min b c ≤ P →
      (L - 2 * a) - max (L - 2 * b) (L - 2 * c) ≤ P * 2 := fun a b c ha hbc ↦ by
    have hmax : L - 2 * min b c ≤ max (L - 2 * b) (L - 2 * c) := by
      rcases le_total b c with h | h
      · rw [min_eq_left h]; exact le_max_left _ _
      · rw [min_eq_right h]; exact le_max_right _ _
    linarith
  exact ⟨hbranch _ _ _ (he_nn 0) (hbound_pair 1 2 (by decide)),
    hbranch _ _ _ (he_nn 1) (hbound_pair 0 2 (by decide)),
    hbranch _ _ _ (he_nn 2) (hbound_pair 0 1 (by decide))⟩

/-- Sharp Gromov four-point hyperbolicity constant of a finite $\ell_1$-product of bounded
$0$-hyperbolic metric spaces: it equals the best two-way partition value of the factor diameters.
-/
theorem fourPointConst_piLp_one_eq [∀ i, MetricSpace (Y i)] [∀ i, Nonempty (Y i)]
    (hzero : ∀ i, fourPointConst (Y i) = 0)
    (hbdd : ∀ i, Bornology.IsBounded (Set.univ : Set (Y i))) :
    fourPointConst (PiLp 1 Y) =
      ENNReal.ofReal (Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset ι ↦
        min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
          (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i)))) := by
  have hupper : fourPointConst (PiLp 1 Y) ≤ ENNReal.ofReal
      (Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset ι ↦
        min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
          (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i)))) :=
    fourPointConst_le_iff.mpr fun x y z w ↦
      ENNReal.ofReal_le_ofReal (fourPointDefect_piLp_one_le_partMax hzero hbdd x y z w)
  refine le_antisymm hupper ?_
  have htop : fourPointConst (PiLp 1 Y) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  obtain ⟨E, -, hEP⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ ∅⟩
    (fun E : Finset ι ↦ min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
      (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i))))
  rw [hEP, ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex : ∀ i : ι, ∃ a b : Y i,
      Metric.diam (Set.univ : Set (Y i)) - ε / (Fintype.card ι + 1) ≤ dist a b := fun i ↦ by
    have hstep : 0 < ε / (Fintype.card ι + 1) := by positivity
    by_cases hd0 : Metric.diam (Set.univ : Set (Y i)) = 0
    · obtain ⟨x₀⟩ := (inferInstance : Nonempty (Y i))
      exact ⟨x₀, x₀, by rw [hd0, dist_self]; linarith⟩
    · have hlt : ENNReal.ofReal (Metric.diam (Set.univ : Set (Y i)) -
          ε / (Fintype.card ι + 1)) < Metric.ediam (Set.univ : Set (Y i)) := by
        rw [← ENNReal.ofReal_toReal (hbdd i).ediam_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hd0))).mpr (by linarith)
      by_contra hno; push Not at hno
      refine not_le_of_gt hlt (Metric.ediam_le fun a _ b _ ↦ ?_)
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hno a b).le
  choose a b hab using hex
  have hle_const : min (∑ i ∈ E, dist (a i) (b i)) (∑ i ∈ Eᶜ, dist (a i) (b i)) ≤
      (fourPointConst (PiLp 1 Y)).toReal := by
    rw [← fourPointDefect_extremalQuadruple E a b]
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (fourPointDefect_le_fourPointConst _ _ _ _)
  have hsum_le : ∀ S : Finset ι,
      ∑ i ∈ S, Metric.diam (Set.univ : Set (Y i)) - ε ≤ ∑ i ∈ S, dist (a i) (b i) := fun S ↦ by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ S) ↦ hab i
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have hSc : (S.card : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_univ S).trans (Nat.le_succ _)
    have hcard : (S.card : ℝ) * (ε / (Fintype.card ι + 1)) ≤ ε :=
      (mul_le_mul_of_nonneg_right hSc (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))
    linarith
  have hmin_le : min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
      (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i))) - ε ≤
      min (∑ i ∈ E, dist (a i) (b i)) (∑ i ∈ Eᶜ, dist (a i) (b i)) :=
    le_min ((sub_le_sub_right (min_le_left _ _) _).trans (hsum_le E))
      ((sub_le_sub_right (min_le_right _ _) _).trans (hsum_le Eᶜ))
  linarith

end FourPointPiLpOne

/-- Attainment of the four-point constant of `PiLp 1 Y`: whenever every factor diameter is attained
by a pair `(a i, b i)`, there exists an explicit quadruple `piLpOneExtremalQuadruple E a b`
realizing `fourPointConst (PiLp 1 Y)`. -/
theorem exists_fourPointDefect_eq_piLp_one {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, Nonempty (Y i)]
    (hzero : ∀ i, fourPointConst (Y i) = 0)
    (hbdd : ∀ i, Bornology.IsBounded (Set.univ : Set (Y i)))
    (hatt : ∀ i, ∃ a b : Y i, dist a b = Metric.diam (Set.univ : Set (Y i))) :
    ∃ x y z w : PiLp 1 Y, ENNReal.ofReal (fourPointDefect x y z w) = fourPointConst (PiLp 1 Y) := by
  classical
  choose a b hab using hatt
  obtain ⟨E, -, hEP⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ ∅⟩
    (fun E : Finset ι ↦ min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
      (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i))))
  set q := piLpOneExtremalQuadruple E a b
  refine ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, ?_⟩
  rw [fourPointConst_piLp_one_eq hzero hbdd, hEP, fourPointDefect_extremalQuadruple]
  congr 1; simp_rw [hab]

/-! ### Section 4: Sharp Rips Constant of $\ell_1$-Products of Compact $\mathbb{R}$-Trees -/

section RipsPiLpOne

variable {ι : Type*} [Fintype ι] {Y : ι → Type*}

private lemma exists_dist_eq_diam_of_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] : ∃ a b : X, dist a b = Metric.diam (Set.univ : Set X) := by
  obtain ⟨⟨a, b⟩, -, hmax⟩ := (isCompact_univ (X := X × X)).exists_isMaxOn
    Set.univ_nonempty (continuous_dist (α := X)).continuousOn
  exact ⟨a, b, le_antisymm
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ a) (mem_univ b))
    (Metric.diam_le_of_forall_dist_le dist_nonneg fun x _ y _ ↦ hmax (mem_univ (x, y)))⟩

/-- Coordinatewise projection upper bound on the Rips constant of an $\ell_1$-product of bounded
metric trees: for every coordinate `j`, `ripsConst (PiLp 1 Y) ≤ ∑ i ≠ j, diam (Y i)`. -/
theorem ripsConst_piLp_one_le_sum_sub [∀ i, MetricSpace (Y i)] [∀ i, IsRealTree (Y i)]
    (hbdd : ∀ i, Bornology.IsBounded (Set.univ : Set (Y i))) (j : ι) :
    ripsConst (PiLp 1 Y) ≤
      ENNReal.ofReal ((∑ i : ι, Metric.diam (Set.univ : Set (Y i))) -
        Metric.diam (Set.univ : Set (Y j))) := by
  classical
  set Rj : ℝ := (∑ i : ι, Metric.diam (Set.univ : Set (Y i))) - Metric.diam (Set.univ : Set (Y j))
  have hRj_eq : Rj = ∑ i ∈ Finset.univ.erase j, Metric.diam (Set.univ : Set (Y i)) := by
    dsimp only [Rj]
    linarith [Finset.add_sum_erase Finset.univ (fun i ↦ Metric.diam (Set.univ : Set (Y i)))
      (Finset.mem_univ j)]
  have hRj_nn : 0 ≤ Rj := hRj_eq ▸ Finset.sum_nonneg fun _ _ ↦ Metric.diam_nonneg
  refine ripsConst_le_of_isRipsHyperbolic (isRipsHyperbolic_iff.mpr ⟨hRj_nn, ?_⟩)
  have hedge : ∀ (x y z : PiLp 1 Y) (γxy γyz γxz : ℝ → PiLp 1 Y),
      TauCeti.IsGeodesicSegment γxy x y → TauCeti.IsGeodesicSegment γyz y z →
      TauCeti.IsGeodesicSegment γxz x z →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ q ∈ γxz '' Set.Icc 0 1 ∪ γyz '' Set.Icc 0 1, dist (γxy t) q ≤ Rj := by
    intro x y z γxy γyz γxz hxy hyz hxz t ht
    have hp_mem : γxy t j ∈ metricSegment (Y j) (x j) (y j) :=
      (PiLp.isGeodesicSegment_one_proj_monotone hxy j).2.1 ▸ ⟨t, ht, rfl⟩
    have hcoord_eq : ∃ q ∈ γxz '' Set.Icc 0 1 ∪ γyz '' Set.Icc 0 1, q j = γxy t j := by
      rcases IsRealTree.metricSegment_subset_union (x j) (z j) (y j) hp_mem with h1 | h2
      · rw [← (PiLp.isGeodesicSegment_one_proj_monotone hxz j).2.1] at h1
        obtain ⟨s, hs, hsq⟩ := h1; exact ⟨γxz s, Or.inl ⟨s, hs, rfl⟩, hsq⟩
      · rw [metricSegment_comm, ← (PiLp.isGeodesicSegment_one_proj_monotone hyz j).2.1] at h2
        obtain ⟨s, hs, hsq⟩ := h2; exact ⟨γyz s, Or.inr ⟨s, hs, rfl⟩, hsq⟩
    obtain ⟨q, hq, hqj⟩ := hcoord_eq
    refine ⟨q, hq, ?_⟩
    rw [PiLp.dist_one_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hqj, dist_self,
      zero_add, hRj_eq]
    exact Finset.sum_le_sum fun i _ ↦ Metric.dist_le_diam_of_mem (hbdd i) (mem_univ _) (mem_univ _)
  intro x y z γxy γyz γxz hxy hyz hxz
  rw [isSlimGeodesicTriangle_iff]
  refine ⟨hRj_nn, hedge x y z γxy γyz γxz hxy hyz hxz, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hd⟩ :=
      hedge y z x γyz (fun s ↦ γxz (1 - s)) (fun s ↦ γxy (1 - s)) hyz hxz.reverse hxy.reverse t ht
    · exact ⟨γxy (1 - s), Or.inl ⟨1 - s, ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, rfl⟩, hd⟩
    · exact ⟨γxz (1 - s), Or.inr ⟨1 - s, ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, rfl⟩, hd⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hd⟩ :=
      hedge x z y γxz (fun s ↦ γyz (1 - s)) γxy hxz hyz.reverse hxy t ht
    · exact ⟨γxy s, Or.inl ⟨s, hs, rfl⟩, hd⟩
    · exact ⟨γyz (1 - s), Or.inr ⟨1 - s, ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, rfl⟩, hd⟩

private lemma exists_prefixDist_interval {k : ℕ} (e : Fin k ≃ ι)
    [∀ i, PseudoMetricSpace (Y i)] (a b : PiLp 1 Y) (hSpos : 0 < dist a b) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ dist a b) :
    ∃ j : Fin k, PiLp.prefixDist e a b j.1 ≤ u ∧ u ≤ PiLp.prefixDist e a b (j.1 + 1) := by
  have hprefix_end : PiLp.prefixDist e a b k = dist a b := PiLp.prefixDist_end e a b
  have hk_pos : 0 < k := by
    by_contra hk0; have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0; subst hk0'
    rw [PiLp.prefixDist_zero] at hprefix_end; exact hSpos.ne hprefix_end
  by_cases hu : u = 0
  · exact ⟨⟨0, hk_pos⟩, by rw [hu, PiLp.prefixDist_zero], hu ▸ PiLp.prefixDist_nonneg e a b 1⟩
  · have hex_m : ∃ m : ℕ, m ≤ k ∧ u ≤ PiLp.prefixDist e a b m :=
      ⟨k, le_rfl, hprefix_end.symm ▸ hu1⟩
    classical
    set m := Nat.find hex_m with hm_def
    have hm_spec : m ≤ k ∧ u ≤ PiLp.prefixDist e a b m := Nat.find_spec hex_m
    have hm_pos : 0 < m := by
      by_contra hm0; have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
      rw [hm0', PiLp.prefixDist_zero] at hm_spec; exact hu (le_antisymm hm_spec.2 hu0)
    refine ⟨⟨m - 1, by omega⟩, ?_, by simpa [Nat.sub_add_cancel hm_pos] using hm_spec.2⟩
    have hmin := Nat.find_min hex_m (show m - 1 < m by omega)
    push Not at hmin; exact (hmin (by omega)).le

private lemma balanced_bigon_lower_bound {k : ℕ} (e : Fin k ≃ ι)
    [∀ i, MetricSpace (Y i)] [∀ i, TauCeti.IsGeodesicSpace (Y i)]
    (a b : PiLp 1 Y) (hbal : ∀ i : ι, 2 * dist (a i) (b i) ≤ dist a b) :
    ENNReal.ofReal (dist a b / 2) ≤ ripsConst (PiLp 1 Y) := by
  by_cases hS0 : dist a b = 0
  · rw [hS0, zero_div, ENNReal.ofReal_zero]; exact zero_le
  have hSpos : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm hS0)
  choose α hα using fun i ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (a i) (b i)
  let eRev : Fin k ≃ ι := (Fin.revPerm).trans e
  refine le_ripsConst_of_bigon (PiLp.isGeodesicSegment_sequentialGeodesic e hα)
    (PiLp.isGeodesicSegment_sequentialGeodesic eRev hα)
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩ fun s hs ↦ ?_
  obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ :=
    exists_prefixDist_interval e a b hSpos (by positivity) (by linarith : dist a b / 2 ≤ dist a b)
  obtain ⟨l₀, hl₀_lo, hl₀_hi⟩ := exists_prefixDist_interval eRev a b hSpos
    (mul_nonneg hs.1 hSpos.le) (mul_le_of_le_one_left hSpos.le hs.2)
  let p := PiLp.sequentialGeodesic e a b α (1 / 2)
  let q := PiLp.sequentialGeodesic eRev a b α s
  let r₀ : Fin k := l₀.rev
  let d : Fin k → ℝ := fun j ↦ dist (a (e j)) (b (e j))
  have hdist_c : ∀ j : Fin k, dist (p (e j)) (q (e j)) =
      |PiLp.sequentialParam e a b (1 / 2) (e j) * d j -
        PiLp.sequentialParam eRev a b s (e j) * d j| := fun j ↦ by
    simp only [p, q, d, PiLp.sequentialGeodesic_apply]
    rw [(hα (e j)).dist_eq _ (PiLp.sequentialParam_mem_Icc e a b (1 / 2) (e j))
      _ (PiLp.sequentialParam_mem_Icc eRev a b s (e j)), ← sub_mul, abs_mul,
      abs_of_nonneg dist_nonneg]
  have hp_lt : ∀ j : Fin k, j.1 < j₀.1 →
      PiLp.sequentialParam e a b (1 / 2) (e j) * d j = d j := fun j hj ↦ by
    rw [PiLp.sequentialParam_mul_dist_eq]; simp only [Equiv.symm_apply_apply]
    have := (PiLp.prefixDist_mono e a b (Nat.succ_le_of_lt hj)).trans
      (by linarith : PiLp.prefixDist e a b j₀.1 ≤ (1 / 2) * dist a b)
    have := PiLp.prefixDist_succ e a b j.2
    rw [min_eq_left (by linarith), max_eq_right dist_nonneg]
  have hp_gt : ∀ j : Fin k, j₀.1 < j.1 →
      PiLp.sequentialParam e a b (1 / 2) (e j) * d j = 0 := fun j hj ↦ by
    rw [PiLp.sequentialParam_mul_dist_eq]; simp only [Equiv.symm_apply_apply]
    have := (by linarith : (1 / 2) * dist a b ≤ PiLp.prefixDist e a b (j₀.1 + 1)).trans
      (PiLp.prefixDist_mono e a b (Nat.succ_le_of_lt hj))
    rw [min_eq_right (by linarith [dist_nonneg (x := a (e j)) (y := b (e j))]),
      max_eq_left (by linarith)]
  have hp_eq : PiLp.sequentialParam e a b (1 / 2) (e j₀) * d j₀ =
      dist a b / 2 - PiLp.prefixDist e a b j₀.1 := by
    rw [PiLp.sequentialParam_mul_dist_eq]; simp only [Equiv.symm_apply_apply]
    have := PiLp.prefixDist_succ e a b j₀.2
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have hq_lt : ∀ j : Fin k, j.1 < r₀.1 →
      PiLp.sequentialParam eRev a b s (e j) * d j = 0 := fun j hj ↦ by
    rw [PiLp.sequentialParam_mul_dist_eq, show eRev.symm (e j) = j.rev by simp [eRev]]
    have hrev : l₀.1 < j.rev.1 := by simp only [r₀, Fin.val_rev] at hj ⊢; omega
    have := hl₀_hi.trans (PiLp.prefixDist_mono eRev a b (Nat.succ_le_of_lt hrev))
    rw [min_eq_right (by linarith [dist_nonneg (x := a (e j)) (y := b (e j))]),
      max_eq_left (by linarith)]
  have hq_gt : ∀ j : Fin k, r₀.1 < j.1 →
      PiLp.sequentialParam eRev a b s (e j) * d j = d j := fun j hj ↦ by
    rw [PiLp.sequentialParam_mul_dist_eq, show eRev.symm (e j) = j.rev by simp [eRev]]
    have hrev : j.rev.1 < l₀.1 := by simp only [r₀, Fin.val_rev] at hj ⊢; omega
    have := (PiLp.prefixDist_mono eRev a b (Nat.succ_le_of_lt hrev)).trans hl₀_lo
    have hps := PiLp.prefixDist_succ eRev a b j.rev.2
    rw [show eRev ⟨j.rev.1, j.rev.2⟩ = e j by rw [Fin.eta]; simp [eRev]] at hps
    rw [min_eq_left (by linarith), max_eq_right dist_nonneg]
  have htot : dist a b = ∑ j : Fin k, d j :=
    (PiLp.dist_one_eq_sum a b).trans (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  change dist a b / 2 ≤ dist p q
  rw [show dist p q = ∑ j : Fin k, dist (p (e j)) (q (e j)) from
    (PiLp.dist_one_eq_sum p q).trans (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm]
  have hsum_sub : ∀ (P : Fin k → Prop) [DecidablePred P],
      ¬ P j₀ → (∀ j, P j → dist (p (e j)) (q (e j)) = d j) →
      (∑ j : Fin k, if P j then d j else 0) + dist (p (e j₀)) (q (e j₀)) ≤
        ∑ j : Fin k, dist (p (e j)) (q (e j)) := fun P _ hPj₀ hagree ↦ by
    have h1 : (∑ j : Fin k, if P j then d j else 0) + dist (p (e j₀)) (q (e j₀)) =
        ∑ j : Fin k, ((if P j then d j else 0) +
          (if j = j₀ then dist (p (e j)) (q (e j)) else 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    rw [h1]; refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hPj : P j
    · have hne : j ≠ j₀ := fun h ↦ hPj₀ (h ▸ hPj); simp [hPj, hne, hagree j hPj]
    · by_cases heqj : j = j₀
      · subst heqj; simp [hPj]
      · simp [hPj, heqj, dist_nonneg]
  rcases lt_trichotomy j₀.1 r₀.1 with hlt | heq | hgt
  · have h2 : dist (p (e j₀)) (q (e j₀)) = dist a b / 2 - PiLp.prefixDist e a b j₀.1 := by
      rw [hdist_c, hp_eq, hq_lt j₀ hlt, sub_zero, abs_of_nonneg (by linarith)]
    calc dist a b / 2
        = (∑ j : Fin k, if j.1 < j₀.1 then d j else 0) + dist (p (e j₀)) (q (e j₀)) := by
          rw [← PiLp.prefixDist_def, h2]; ring
      _ ≤ ∑ j : Fin k, dist (p (e j)) (q (e j)) :=
          hsum_sub (fun j ↦ j.1 < j₀.1) (lt_irrefl _) fun j hj ↦ by
            rw [hdist_c, hp_lt j hj, hq_lt j (hj.trans hlt), sub_zero, abs_of_nonneg dist_nonneg]
  · have hsum_ne : dist a b - d j₀ = ∑ j : Fin k, if j ≠ j₀ then d j else 0 := by
      rw [htot, ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ j₀), add_sub_cancel_left,
        ← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    refine (by linarith [hbal (e j₀)] : dist a b / 2 ≤ dist a b - d j₀).trans
      (hsum_ne.trans_le (Finset.sum_le_sum fun j _ ↦ ?_))
    split_ifs with hne
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hj | hj
      · rw [hdist_c, hp_lt j hj, hq_lt j (heq ▸ hj), sub_zero, abs_of_nonneg dist_nonneg]
      · rw [hdist_c, hp_gt j hj, hq_gt j (heq ▸ hj), zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    · exact dist_nonneg
  · have hQ : dist a b - PiLp.prefixDist e a b (j₀.1 + 1) =
        ∑ j : Fin k, if j₀.1 < j.1 then d j else 0 := by
      rw [htot, PiLp.prefixDist_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j.1 < j₀.1 + 1
        · simp [d, hj, show ¬ j₀.1 < j.1 by omega]
        · simp [hj, show j₀.1 < j.1 by omega]
    have hps := PiLp.prefixDist_succ e a b j₀.2
    have h2 : dist (p (e j₀)) (q (e j₀)) = PiLp.prefixDist e a b (j₀.1 + 1) - dist a b / 2 := by
      rw [hdist_c, hp_eq, hq_gt j₀ hgt,
        show dist a b / 2 - PiLp.prefixDist e a b j₀.1 - d j₀ =
          -(PiLp.prefixDist e a b (j₀.1 + 1) - dist a b / 2) by linarith,
        abs_neg, abs_of_nonneg (by linarith)]
    calc dist a b / 2
        = (∑ j : Fin k, if j₀.1 < j.1 then d j else 0) + dist (p (e j₀)) (q (e j₀)) := by
          rw [← hQ, h2]; ring
      _ ≤ ∑ j : Fin k, dist (p (e j)) (q (e j)) :=
          hsum_sub (fun j ↦ j₀.1 < j.1) (lt_irrefl _) fun j hj ↦ by
            rw [hdist_c, hp_gt j hj, hq_gt j (hgt.trans hj), zero_sub, abs_neg,
              abs_of_nonneg dist_nonneg]

private lemma dominant_bigon_lower_bound [∀ i, MetricSpace (Y i)]
    [∀ i, TauCeti.IsGeodesicSpace (Y i)] (a b : PiLp 1 Y) (i₀ : ι)
    (hdom : dist a b - dist (a i₀) (b i₀) < dist (a i₀) (b i₀)) :
    ENNReal.ofReal (dist a b - dist (a i₀) (b i₀)) ≤ ripsConst (PiLp 1 Y) := by
  classical
  set R : ℝ := dist a b - dist (a i₀) (b i₀); set M : ℝ := dist (a i₀) (b i₀)
  have hR_eq : R = ∑ i ∈ Finset.univ.erase i₀, dist (a i) (b i) := by
    dsimp only [R]; rw [PiLp.dist_one_eq_sum]
    linarith [Finset.add_sum_erase Finset.univ (fun i ↦ dist (a i) (b i)) (Finset.mem_univ i₀)]
  have hR_nn : 0 ≤ R := hR_eq ▸ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hMpos : 0 < M := lt_of_le_of_lt hR_nn hdom
  have hSpos : 0 < dist a b := by linarith
  obtain ⟨eRest⟩ := Fintype.truncEquivFin {i : ι // i ≠ i₀}
  let m : ℕ := Fintype.card {i : ι // i ≠ i₀}
  let e₁ : Fin (m + 1) ≃ ι :=
    { toFun := fun j ↦ if hj : j.1 = 0 then i₀ else (eRest.symm ⟨j.1 - 1, by omega⟩).1
      invFun := fun i ↦ if hi : i = i₀ then ⟨0, Nat.zero_lt_succ m⟩
        else ⟨(eRest ⟨i, hi⟩).1 + 1, Nat.succ_lt_succ (eRest ⟨i, hi⟩).2⟩
      left_inv := fun j ↦ by
        by_cases hj : j.1 = 0
        · simp [hj, Fin.ext_iff]
        · have hne := (eRest.symm ⟨j.1 - 1, by omega⟩).2
          simp only [hj, ↓reduceDIte, hne, Subtype.coe_eta, Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun i ↦ by by_cases hi : i = i₀ <;> simp [hi] }
  let e₂ : Fin (m + 1) ≃ ι := (Fin.revPerm).trans e₁
  choose α hα using fun i ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (a i) (b i)
  have ht₀ : M / dist a b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hMpos.le hSpos.le, (div_le_one hSpos).mpr (by linarith)⟩
  refine le_ripsConst_of_bigon (PiLp.isGeodesicSegment_sequentialGeodesic e₁ hα)
    (PiLp.isGeodesicSegment_sequentialGeodesic e₂ hα) ht₀ fun s hs ↦ ?_
  have he₁_0 : e₁ ⟨0, Nat.zero_lt_succ m⟩ = i₀ := by simp [e₁]
  have he₁_symm : e₁.symm i₀ = ⟨0, Nat.zero_lt_succ m⟩ := by simp [e₁]
  have he₂_m : e₂ ⟨m, Nat.lt_succ_self m⟩ = i₀ := by
    have hrev : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).rev = ⟨0, Nat.zero_lt_succ m⟩ :=
      Fin.ext (by simp [Fin.val_rev])
    change e₁ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).rev = i₀
    rw [hrev, he₁_0]
  have he₂_symm : e₂.symm i₀ = ⟨m, Nat.lt_succ_self m⟩ := by
    apply e₂.injective; rw [e₂.apply_symm_apply, he₂_m]
  have hp_i₀ : PiLp.sequentialGeodesic e₁ a b α (M / dist a b) i₀ = b i₀ := by
    refine PiLp.sequentialGeodesic_apply_eq_right e₁ hα hMpos ?_
    rw [he₁_symm, PiLp.prefixDist_succ e₁ a b (Nat.zero_lt_succ m), PiLp.prefixDist_zero,
      zero_add, div_mul_cancel₀ _ hSpos.ne', he₁_0]
  have hp_other : ∀ i, i ≠ i₀ →
      dist (a i) (PiLp.sequentialGeodesic e₁ a b α (M / dist a b) i) = 0 := fun i hi ↦ by
    rw [PiLp.sequentialGeodesic_apply,
      (hα i).dist_source_apply (PiLp.sequentialParam_mem_Icc _ _ _ _ _),
      PiLp.sequentialParam_mul_dist_eq]
    have h01 := PiLp.prefixDist_succ e₁ a b (Nat.zero_lt_succ m)
    rw [he₁_0, PiLp.prefixDist_zero] at h01
    have hp1 : M ≤ PiLp.prefixDist e₁ a b (e₁.symm i).1 :=
      (by linarith : M = PiLp.prefixDist e₁ a b 1).trans_le
        (PiLp.prefixDist_mono e₁ a b (by simp [e₁, hi]))
    rw [div_mul_cancel₀ _ hSpos.ne',
      min_eq_right (by linarith [dist_nonneg (x := a i) (y := b i)]), max_eq_left (by linarith)]
  have hp_e₂_m : PiLp.prefixDist e₂ a b m = R := by
    have hps := PiLp.prefixDist_succ e₂ a b (Nat.lt_succ_self m)
    rw [PiLp.prefixDist_end e₂ a b, he₂_m] at hps; linarith
  rcases le_or_gt (s * dist a b) R with hsR | hRs
  · have hq_i₀ : PiLp.sequentialGeodesic e₂ a b α s i₀ = a i₀ :=
      PiLp.sequentialGeodesic_apply_eq_left e₂ hα hMpos (by rw [he₂_symm, hp_e₂_m]; exact hsR)
    calc R ≤ M := hdom.le
      _ = dist (b i₀) (a i₀) := dist_comm _ _
      _ = dist (PiLp.sequentialGeodesic e₁ a b α (M / dist a b) i₀)
            (PiLp.sequentialGeodesic e₂ a b α s i₀) := by rw [hp_i₀, hq_i₀]
      _ ≤ _ := PiLp.dist_apply_le _ _ i₀
  · have hq_other : ∀ i, i ≠ i₀ →
        dist (PiLp.sequentialGeodesic e₂ a b α s i) (b i) = 0 := fun i hi ↦ by
      rw [PiLp.sequentialGeodesic_apply,
        (hα i).dist_apply_target (PiLp.sequentialParam_mem_Icc _ _ _ _ _),
        sub_mul, one_mul, PiLp.sequentialParam_mul_dist_eq]
      have hne : e₂.symm i ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h ↦
        hi (by have := congrArg e₂ h; rwa [e₂.apply_symm_apply, he₂_m] at this)
      have hlt : (e₂.symm i).1 < m := by
        have hlt' := (e₂.symm i).2; have hval := Fin.val_ne_of_ne hne; dsimp at hval; omega
      have := ((PiLp.prefixDist_mono e₂ a b (Nat.succ_le_of_lt hlt)).trans_eq hp_e₂_m).trans hRs.le
      have := PiLp.prefixDist_succ_symm e₂ a b i
      rw [min_eq_left (by linarith), max_eq_right dist_nonneg, sub_self]
    rw [PiLp.dist_one_eq_sum]
    calc R = ∑ i ∈ Finset.univ.erase i₀, dist (a i) (b i) := hR_eq
      _ = ∑ i ∈ Finset.univ.erase i₀,
            dist (PiLp.sequentialGeodesic e₁ a b α (M / dist a b) i)
              (PiLp.sequentialGeodesic e₂ a b α s i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne := (Finset.mem_erase.mp hi).1
            rw [dist_eq_zero.mp (hp_other i hne), dist_eq_zero.mp (hq_other i hne)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
          dist_nonneg

/-- Sharp Rips thin-triangle constant of a finite $\ell_1$-product of compact nonempty
$\mathbb{R}$-trees: `ripsConst (PiLp 1 Y) = ENNReal.ofReal (min (S / 2) (S - M))`,
where `S = ∑ i, Metric.diam (Set.univ : Set (Y i))` and `M = max_i Metric.diam (Set.univ)`. -/
theorem ripsConst_piLp_one_of_isRealTree (hne : (Finset.univ : Finset ι).Nonempty)
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, Nonempty (Y i)]
    [∀ i, IsRealTree (Y i)] :
    ripsConst (PiLp 1 Y) =
      ENNReal.ofReal (min ((∑ i : ι, Metric.diam (Set.univ : Set (Y i))) / 2)
        ((∑ i : ι, Metric.diam (Set.univ : Set (Y i))) -
          Finset.univ.sup' hne fun i ↦ Metric.diam (Set.univ : Set (Y i)))) := by
  classical
  set S : ℝ := ∑ i : ι, Metric.diam (Set.univ : Set (Y i))
  set M : ℝ := Finset.univ.sup' hne fun i ↦ Metric.diam (Set.univ : Set (Y i))
  have hbdd : ∀ i, Bornology.IsBounded (Set.univ : Set (Y i)) := fun _ ↦ isCompact_univ.isBounded
  obtain ⟨i₀, -, hM_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun i : ι ↦ Metric.diam (Set.univ : Set (Y i)))
  have hupper : ripsConst (PiLp 1 Y) ≤ ENNReal.ofReal (min (S / 2) (S - M)) := by
    rw [ENNReal.ofReal_min]
    refine le_min ?_ ?_
    · have h := ripsConst_le_half_diam (PiLp.isBounded_univ_one_iff.mpr hbdd)
      rwa [PiLp.diam_one_eq_sum hbdd] at h
    · have h := ripsConst_piLp_one_le_sum_sub hbdd i₀; rwa [← hM_eq] at h
  refine le_antisymm hupper ?_
  choose a b hab using fun i : ι ↦ exists_dist_eq_diam_of_compact (X := Y i)
  let aL : PiLp 1 Y := WithLp.toLp 1 a; let bL : PiLp 1 Y := WithLp.toLp 1 b
  have hdab : dist aL bL = S :=
    (PiLp.dist_one_eq_sum aL bL).trans (Finset.sum_congr rfl fun i _ ↦ hab i)
  rcases le_or_gt M (S - M) with hbal | hdom
  · rw [min_eq_left (by linarith), ← hdab]
    obtain ⟨e⟩ := Fintype.truncEquivFin ι
    refine balanced_bigon_lower_bound e.symm aL bL fun i ↦ ?_
    have hleM : dist (aL i) (bL i) ≤ M := by
      change dist (a i) (b i) ≤ M; rw [hab i]
      exact Finset.le_sup' (f := fun j ↦ Metric.diam (Set.univ : Set (Y j))) (Finset.mem_univ i)
    linarith
  · rw [min_eq_right (by linarith)]
    have hMab : dist (aL i₀) (bL i₀) = M := (hab i₀).trans hM_eq.symm
    have hlb := dominant_bigon_lower_bound aL bL i₀ (by rwa [hdab, hMab])
    rwa [hdab, hMab] at hlb

end RipsPiLpOne

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma diam_Icc_zero (L : ℝ) (hL : 0 ≤ L) :
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) L)) = L := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le hL fun x _ y _ ↦
      abs_le.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩) ?_
  have h := Metric.dist_le_diam_of_mem (isCompact_univ (X := Set.Icc (0 : ℝ) L)).isBounded
    (mem_univ (⟨0, le_rfl, hL⟩ : Set.Icc (0 : ℝ) L))
    (mem_univ (⟨L, hL, le_rfl⟩ : Set.Icc (0 : ℝ) L))
  change |0 - L| ≤ _ at h; rwa [zero_sub, abs_neg, abs_of_nonneg hL] at h

/-- Balanced witness: `[0, 1]^3` (`PiLp 1 (fun _ : Fin 3 ↦ Icc 0 1)`) has `fourPointConst = 1`. -/
theorem fourPointConst_piLp_one_unitCube_fin_three :
    fourPointConst (PiLp 1 (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [fourPointConst_piLp_one_eq (fun _ ↦ IsRealTree.fourPointConst_eq_zero)
    (fun _ ↦ isCompact_univ.isBounded)]
  have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := diam_Icc_zero 1 zero_le_one
  have hsup : (Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset (Fin 3) ↦
      min (∑ _i ∈ E, Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)))
        (∑ _i ∈ Eᶜ, Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)))) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun E _ ↦ ?_) ?_
    · simp only [Finset.sum_const, nsmul_eq_mul, hdiam, mul_one]
      have : E.card + Eᶜ.card = 3 := by simp
      rcases le_or_gt E.card 1 with h | h
      · exact (min_le_left _ _).trans (by exact_mod_cast h)
      · exact (min_le_right _ _).trans (by exact_mod_cast (by omega : Eᶜ.card ≤ 1))
    · have hle := Finset.le_sup' (f := fun E : Finset (Fin 3) ↦
        min (∑ _i ∈ E, Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)))
          (∑ _i ∈ Eᶜ, Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1))))
        (Finset.mem_univ ({0} : Finset (Fin 3)))
      have hc : ({0}ᶜ : Finset (Fin 3)).card = 2 := by decide
      have hval : min (∑ _i ∈ ({0} : Finset (Fin 3)),
            Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)))
          (∑ _i ∈ ({0}ᶜ : Finset (Fin 3)),
            Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1))) = 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hdiam, mul_one, Finset.card_singleton, hc]
        norm_num
      exact hval.symm.trans_le hle
  rw [hsup, ENNReal.ofReal_one]

/-- Balanced witness: `[0, 1]^3` has `ripsConst = 3 / 2`, strictly exceeding `fourPointConst`. -/
theorem ripsConst_piLp_one_unitCube_fin_three :
    ripsConst (PiLp 1 (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)) = ENNReal.ofReal (3 / 2) := by
  rw [ripsConst_piLp_one_of_isRealTree (hne := ⟨0, Finset.mem_univ 0⟩)]
  have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := diam_Icc_zero 1 zero_le_one
  have hsum : (∑ _i : Fin 3, Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1))) = 3 := by
    simp [hdiam]
  have hsup : Finset.univ.sup' ⟨(0 : Fin 3), Finset.mem_univ 0⟩
      (fun _ : Fin 3 ↦ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1))) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ hdiam.le) (hdiam.symm.trans_le <| Finset.le_sup'
      (f := fun _ : Fin 3 ↦ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1))) (Finset.mem_univ 0))
  rw [hsum, hsup]; congr 1; norm_num

/-- Dominant witness: `[0, 3] × [0, 1]` has `fourPointConst = 1`. -/
theorem fourPointConst_piLp_one_dominantRect :
    fourPointConst (PiLp 1 (fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (if i = 0 then 3 else 1))) = 1 := by
  let Y : Fin 2 → Type := fun i ↦ Set.Icc (0 : ℝ) (if i = 0 then 3 else 1)
  have : ∀ i : Fin 2, Nonempty (Y i) := fun i ↦ ⟨⟨0, le_rfl, by split_ifs <;> norm_num⟩⟩
  have h0 : Metric.diam (Set.univ : Set (Y 0)) = 3 := diam_Icc_zero 3 (by norm_num)
  have h1 : Metric.diam (Set.univ : Set (Y 1)) = 1 := diam_Icc_zero 1 zero_le_one
  change fourPointConst (PiLp 1 Y) = 1
  rw [fourPointConst_piLp_one_eq (fun _ ↦ IsRealTree.fourPointConst_eq_zero)
    (fun _ ↦ isCompact_univ.isBounded)]
  have hsup : (Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset (Fin 2) ↦
      min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
        (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i)))) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun E _ ↦ ?_) ?_
    · have hle1 : ∀ S : Finset (Fin 2), (0 : Fin 2) ∉ S →
          ∑ i ∈ S, Metric.diam (Set.univ : Set (Y i)) ≤ 1 := fun S h0S ↦
        (Finset.sum_le_sum_of_subset_of_nonneg (t := {1})
          (fun i hi ↦ by fin_cases i <;> simp_all)
          fun _ _ _ ↦ Metric.diam_nonneg).trans (by simp [h1])
      by_cases h0E : (0 : Fin 2) ∈ E
      · exact (min_le_right _ _).trans (hle1 Eᶜ (by simp [h0E]))
      · exact (min_le_left _ _).trans (hle1 E h0E)
    · have hle := Finset.le_sup' (f := fun E : Finset (Fin 2) ↦
        min (∑ i ∈ E, Metric.diam (Set.univ : Set (Y i)))
          (∑ i ∈ Eᶜ, Metric.diam (Set.univ : Set (Y i))))
        (Finset.mem_univ ({0} : Finset (Fin 2)))
      have hc : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
      rw [hc, Finset.sum_singleton, Finset.sum_singleton, h0, h1] at hle; norm_num at hle; exact hle
  rw [hsup, ENNReal.ofReal_one]

/-- Dominant witness: `[0, 3] × [0, 1]` has `ripsConst = 1`, matching `fourPointConst = 1`. -/
theorem ripsConst_piLp_one_dominantRect :
    ripsConst (PiLp 1 (fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (if i = 0 then 3 else 1))) = 1 := by
  let Y : Fin 2 → Type := fun i ↦ Set.Icc (0 : ℝ) (if i = 0 then 3 else 1)
  have : ∀ i : Fin 2, Nonempty (Y i) := fun i ↦ ⟨⟨0, le_rfl, by split_ifs <;> norm_num⟩⟩
  have h0 : Metric.diam (Set.univ : Set (Y 0)) = 3 := diam_Icc_zero 3 (by norm_num)
  have h1 : Metric.diam (Set.univ : Set (Y 1)) = 1 := diam_Icc_zero 1 zero_le_one
  change ripsConst (PiLp 1 Y) = 1
  rw [ripsConst_piLp_one_of_isRealTree (hne := ⟨0, Finset.mem_univ 0⟩)]
  have hsum : (∑ i : Fin 2, Metric.diam (Set.univ : Set (Y i))) = 4 := by
    rw [Fin.sum_univ_two, h0, h1]; norm_num
  have hsup : Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ 0⟩
      (fun i : Fin 2 ↦ Metric.diam (Set.univ : Set (Y i))) = 3 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> [exact h0.le; linarith])
      (h0.symm.trans_le <| Finset.le_sup'
        (f := fun i : Fin 2 ↦ Metric.diam (Set.univ : Set (Y i))) (Finset.mem_univ 0))
  rw [hsum, hsup, show min ((4 : ℝ) / 2) (4 - 3) = 1 by norm_num, ENNReal.ofReal_one]

end Witnesses

end Metric
