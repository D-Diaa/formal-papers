module

public import PaperLib.Geometry.MetricMagnitude.Compact
public import PaperLib.Geometry.MetricMagnitude.HeineBorel

import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Metric Magnitude on the Real Line, Closed Intervals, and Subspaces

This module develops the exact Leinster--Willerton compact magnitude formulas on `ℝ`, the
thickening growth bound for finite subsets of `ℝ`, Lipschitz continuity of magnitude on bounded
closed intervals, the failure of uniform continuity on `[0, ∞)` (and its isometric copies), and
the uniform continuity and non-Lipschitzness of magnitude on `ℕ ⊆ ℝ`.

## Main declarations

* `Metric.hasFiniteMag_Icc`, `Metric.compactMag_Icc`, `Metric.hasFiniteMag_of_isBounded_real`:
  exact Leinster--Willerton formula $\mathrm{Mag}([a, b]) = 1 + (b - a)/2$ and finiteness of
  magnitude for every bounded subset of `ℝ`.
* `Metric.finiteMag_union_of_max_le_min`, `Metric.hasFiniteMag_union_of_le`,
  `Metric.compactMag_union_of_le`, `Metric.hasFiniteMag_iUnion_Icc`,
  `Metric.compactMag_iUnion_Icc`: separated-union additivity on `ℝ` and the exact formula for
  finite unions of disjoint closed bounded intervals.
* `Metric.cthickening_finset_real_eq_biUnion`, `Metric.hasFiniteMag_cthickening_finset_real`,
  `Metric.compactMag_cthickening_finset_real_sub_le`: explicit description of closed thickenings
  of finite subsets of `ℝ` and the thickening magnitude growth bound.
* `Metric.uniformContinuous_compactMag_of_uniformContinuous_finiteMag`,
  `Metric.lipschitzWith_compactMag_of_lipschitzWith_finiteMag`,
  `Metric.lipschitzWith_finiteMag_Icc`, `Metric.lipschitzWith_compactMag_Icc`: extension of
  uniform continuity and Lipschitz bounds from nonempty finite subsets to nonempty compact subsets,
  and Lipschitz continuity with constant $1 + (b - a)/2$ on `[a, b]`.
* `Metric.not_uniformContinuous_compactMag_Ici_zero`,
  `Metric.not_uniformContinuous_finiteMag_Ici_zero`,
  `Metric.not_uniformContinuous_compactMag_of_isometry_Ici_zero`,
  `Metric.not_uniformContinuous_finiteMag_of_isometry_Ici_zero`: failure of uniform continuity of
  finite and compact magnitude on `[0, ∞)` and on any metric space containing an isometric copy of
  `[0, ∞)`.
* `Metric.two_mul_tanh_half_sub_tanh_one_pos`, `Metric.uniformContinuous_compactMag_natReal`,
  `Metric.uniformContinuous_finiteMag_natReal`, `Metric.not_lipschitzWith_finiteMag_natReal`,
  `Metric.not_exists_lipschitzWith_finiteMag_natReal`,
  `Metric.not_lipschitzWith_compactMag_natReal`,
  `Metric.not_exists_lipschitzWith_compactMag_natReal`: uniform continuity and non-Lipschitzness of
  magnitude on `ℕ ⊆ ℝ`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Metric

/-! ### Auxiliary sorted-Finset, arithmetic progression, and `Real.tanh` helpers -/

private lemma image_orderEmbOfFin {F : Finset ℝ} {n : ℕ} (hn : F.card = n) :
    Finset.image (F.orderEmbOfFin hn) Finset.univ = F := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem F hn i, fun hx ↦ ?_⟩
  have hmem : x ∈ Set.range (F.orderEmbOfFin hn) := by rw [Finset.range_orderEmbOfFin]; exact hx
  exact hmem

private lemma orderEmbOfFin_last_eq_max' {F : Finset ℝ} (hF : F.Nonempty) {m : ℕ}
    (hm : F.card = m + 1) : F.orderEmbOfFin hm ⟨m, Nat.lt_succ_self m⟩ = F.max' hF := by
  refine le_antisymm (Finset.le_max' F _ (Finset.orderEmbOfFin_mem F hm _))
    (Finset.max'_le F _ _ fun x hx ↦ ?_)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ((image_orderEmbOfFin hm).symm ▸ hx)
  exact (F.orderEmbOfFin hm).monotone (Fin.le_last i)

private lemma sum_adjacent_sub {m : ℕ} (a : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) =
      a ⟨m, Nat.lt_succ_self m⟩ - a ⟨0, Nat.succ_pos m⟩ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun j : Fin (k + 1) ↦ a ⟨j.1, by omega⟩)
    have heq : ∑ i : Fin k, (a ⟨(i.castSucc : Fin (k + 1)).1 + 1, by omega⟩ -
          a ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩) =
        ∑ i : Fin k, (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_castSucc]
    rw [heq, hstep]; simp only [Fin.val_last]; ring

private lemma finiteMag_arithProg_real {n : ℕ} (hn : 0 < n) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    finiteMag (Finset.image (fun i : Fin n ↦ c + (i : ℝ) * d) Finset.univ) =
      1 + ((n - 1 : ℕ) : ℝ) * Real.tanh (d / 2) := by
  have hmono : StrictMono (fun i : Fin n ↦ c + (i : ℝ) * d) := fun i j hij ↦ by
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; nlinarith
  rw [finiteMag_image_strictMono_real hn hmono]
  have hterm : ∀ i : Fin (n - 1),
      Real.tanh ((c + ((i.1 + 1 : ℕ) : ℝ) * d - (c + (i.1 : ℝ) * d)) / 2) =
        Real.tanh (d / 2) := fun i ↦ by congr 1; push_cast; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ s - Real.tanh s)
    (fun t ↦ 1 - 1 / Real.cosh t ^ 2) hx
    (continuous_id.sub Real.continuous_tanh).continuousOn
    (fun t _ ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_tanh t))
  have hcosh_gt : 1 < Real.cosh c := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hpos : 0 < Real.exp c := Real.exp_pos c
    have hsq : 0 < (Real.exp c - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc_mem.1))
    field_simp [hpos.ne']; nlinarith
  have hslope_pos : 0 < 1 - 1 / Real.cosh c ^ 2 := by
    rw [sub_pos, div_lt_one (pow_pos (Real.cosh_pos c) 2)]; nlinarith
  rw [hc, sub_zero, Real.tanh_zero, sub_zero, sub_zero, div_pos_iff_of_pos_right hx] at hslope_pos
  linarith

private lemma erase_max'_lt_and_min' {F : Finset ℝ} (hF : F.Nonempty) {k : ℕ}
    (hcard : F.card = k + 2) :
    let y := F.max' hF
    let F' := F.erase y
    ∃ (hF' : F'.Nonempty), F'.card = k + 1 ∧ insert y F' = F ∧
      F'.max' hF' < y ∧ F'.min' hF' = F.min' hF := by
  classical
  intro y F'
  have hy : y ∈ F := Finset.max'_mem F hF
  have hcard' : F'.card = k + 1 := by rw [Finset.card_erase_of_mem hy, hcard]; simp
  have hF' : F'.Nonempty := Finset.card_pos.mp (by omega)
  have hm_lt : F'.max' hF' < y := by
    have hm := Finset.max'_mem F' hF'
    exact lt_of_le_of_ne (Finset.le_max' F _ (Finset.mem_erase.mp hm).2) (Finset.mem_erase.mp hm).1
  have hmin_eq : F'.min' hF' = F.min' hF := by
    refine le_antisymm ?_ (Finset.min'_le F _ (Finset.mem_erase.mp (Finset.min'_mem F' hF')).2)
    have hne : F.min' hF ≠ y := by
      have hle : F.min' hF ≤ F'.max' hF' :=
        Finset.min'_le F _ (Finset.mem_erase.mp (Finset.max'_mem F' hF')).2
      linarith
    exact Finset.min'_le F' _ (Finset.mem_erase.mpr ⟨hne, Finset.min'_mem F hF⟩)
  exact ⟨hF', hcard', Finset.insert_erase hy, hm_lt, hmin_eq⟩

/-! ### Leinster--Willerton formula for closed bounded intervals -/

section ClosedInterval

private lemma finiteMag_subset_Icc_le {a b : ℝ} (hab : a ≤ b) {F : Finset ℝ}
    (hF : (F : Set ℝ) ⊆ Set.Icc a b) : finiteMag F ≤ 1 + (b - a) / 2 := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [finiteMag_empty]; linarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hFne.card_pos.ne'
    let x : Fin (m + 1) → ℝ := F.orderEmbOfFin hm
    have hx : StrictMono x := (F.orderEmbOfFin hm).strictMono
    have hform : finiteMag F =
        1 + ∑ i : Fin m, Real.tanh ((x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) / 2) := by
      rw [← image_orderEmbOfFin hm, finiteMag_image_strictMono_real (Nat.succ_pos m) hx]; rfl
    have hle_tanh : ∑ i : Fin m,
          Real.tanh ((x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) / 2) ≤
        ∑ i : Fin m, (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) / 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Real.tanh_le_self ?_
      have hdiff : 0 ≤ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ :=
        sub_nonneg.mpr (hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))).le
      linarith
    have htele : ∑ i : Fin m, (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) / 2 =
        (x ⟨m, Nat.lt_succ_self m⟩ - x ⟨0, Nat.succ_pos m⟩) / 2 := by
      rw [← Finset.sum_div, sum_adjacent_sub x]
    have ha0 : a ≤ x ⟨0, Nat.succ_pos m⟩ :=
      (hF (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem F hm ⟨0, Nat.succ_pos m⟩))).1
    have hbm : x ⟨m, Nat.lt_succ_self m⟩ ≤ b :=
      (hF (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem F hm ⟨m, Nat.lt_succ_self m⟩))).2
    linarith

/-- Every closed bounded interval `[a, b] ⊆ ℝ` (`a ≤ b`) has finite magnitude. -/
theorem hasFiniteMag_Icc {a b : ℝ} (hab : a ≤ b) : HasFiniteMag (Set.Icc a b) :=
  (hasFiniteMagAt_iff (Set.Icc a b) 1).mpr
    ⟨1 + (b - a) / 2, fun _ hF ↦ finiteMag_subset_Icc_le hab hF⟩

/-- Exact Leinster--Willerton magnitude formula for a closed bounded interval `[a, b] ⊆ ℝ`:
`compactMag [a, b] = 1 + (b - a) / 2`. -/
theorem compactMag_Icc {a b : ℝ} (hab : a ≤ b) :
    compactMag (Set.Icc a b) = 1 + (b - a) / 2 := by
  refine le_antisymm
    (compactMagAt_le_of_forall fun _ hF ↦ finiteMag_subset_Icc_le hab hF) ?_
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Set.Icc_self]
  · set L : ℝ := b - a
    have hL : 0 < L := sub_pos.mpr hlt
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (L ^ 3 / (8 * ε)))
    have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < N := by linarith
    let x : Fin (N + 1) → ℝ := fun i ↦ a + (i : ℝ) * (L / (N : ℝ))
    have hx_sub : (Finset.image x Finset.univ : Set ℝ) ⊆ Set.Icc a b := by
      rintro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hi_le : (i : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hle : (i : ℝ) * (L / (N : ℝ)) ≤ L := by
        rw [mul_div_assoc', div_le_iff₀ hN_pos]; nlinarith
      exact ⟨by dsimp only [x]; linarith [show 0 ≤ (i : ℝ) * (L / N) by positivity],
        by dsimp only [x]; linarith⟩
    have hmag : finiteMag (Finset.image x Finset.univ) =
        1 + (N : ℝ) * Real.tanh (L / (2 * N)) := by
      simpa only [x, Nat.succ_sub_one, div_div, mul_comm (N : ℝ) 2] using
        finiteMag_arithProg_real (Nat.succ_pos N) a (d := L / (N : ℝ)) (by positivity)
    set u : ℝ := L / (2 * N)
    have hu : 0 < u := by positivity
    have htsq : Real.tanh u ^ 2 ≤ u ^ 2 := by
      nlinarith [Real.tanh_nonneg hu.le, Real.tanh_le_self hu.le]
    have hu_lb : (1 - u ^ 2) * u ≤ Real.tanh u :=
      (le_div_iff₀ hu).mp (by linarith [Real.tanh_div_ge_one_sub_tanh_sq hu])
    have hN_lb : (L / 2) * (1 - u ^ 2) ≤ (N : ℝ) * Real.tanh u := by
      have hmul := mul_le_mul_of_nonneg_left hu_lb hN_pos.le
      have hNu : (N : ℝ) * ((1 - u ^ 2) * u) = (L / 2) * (1 - u ^ 2) := by
        dsimp only [u]; field_simp [hN_pos.ne']
      linarith
    have herr : (L / 2) * u ^ 2 < ε := by
      have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have hnum : L ^ 3 < (N : ℝ) * (8 * ε) :=
        (div_lt_iff₀ (by positivity)).mp (lt_of_le_of_lt (le_max_right _ _) hN)
      rw [show (L / 2) * u ^ 2 = L ^ 3 / (8 * (N : ℝ) ^ 2) by dsimp only [u]; ring,
        div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [finiteMag_le_compactMag (hasFiniteMag_Icc hab) hx_sub]

/-- Every bounded subset of `ℝ` has finite magnitude. -/
theorem hasFiniteMag_of_isBounded_real {K : Set ℝ} (hK : Bornology.IsBounded K) :
    HasFiniteMag K := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  have hsub : K ⊆ Set.Icc (-max R 0) (max R 0) := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.mp (by simpa [Real.dist_eq] using hR hx : |x| ≤ R)
    exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  exact hasFiniteMag_mono hsub (hasFiniteMag_Icc (by linarith [le_max_right R 0]))

end ClosedInterval

/-! ### Separated-union additivity and finite unions of closed intervals -/

section SeparatedUnions

private lemma finiteMag_insert_of_max_lt {F : Finset ℝ} (hF : F.Nonempty) {y : ℝ}
    (hy : F.max' hF < y) :
    finiteMag (insert y F) = finiteMag F + Real.tanh ((y - F.max' hF) / 2) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hF.card_pos.ne'
  let a : Fin (m + 1) → ℝ := F.orderEmbOfFin hm
  have ha : StrictMono a := (F.orderEmbOfFin hm).strictMono
  have ha_img : Finset.image a Finset.univ = F := image_orderEmbOfFin hm
  have ha_max : a ⟨m, Nat.lt_succ_self m⟩ = F.max' hF := orderEmbOfFin_last_eq_max' hF hm
  let c : Fin (m + 2) → ℝ := Fin.snoc a y
  have hc : StrictMono c := by
    intro i j hij
    refine Fin.lastCases ?_ (fun j' hij' ↦ ?_) j hij
    · intro hij'
      rw [show i = Fin.castSucc ⟨i.1, hij'⟩ from Fin.ext rfl]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last]
      have hle := ha.monotone (show (⟨i.1, hij'⟩ : Fin (m + 1)) ≤ ⟨m, Nat.lt_succ_self m⟩ from
        Fin.mk_le_mk.mpr (by omega))
      linarith
    · rw [show i = Fin.castSucc ⟨i.1, lt_trans hij' j'.isLt⟩ from Fin.ext rfl]
      simp only [c, Fin.snoc_castSucc]; exact ha (Fin.mk_lt_mk.mpr hij')
  have hc_img : Finset.image c Finset.univ = insert y F := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases (Or.inl (by simp [c])) (fun j ↦ Or.inr ?_) i
      simp only [c, Fin.snoc_castSucc]; exact Finset.orderEmbOfFin_mem F hm j
    · rintro (hx | hx)
      · exact ⟨Fin.last (m + 1), by simp [c, hx]⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (ha_img.symm ▸ hx)
        exact ⟨j.castSucc, by simp [c]⟩
  have hmag_a : finiteMag F =
      1 + ∑ i : Fin m, Real.tanh ((a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2) := by
    rw [← ha_img, finiteMag_image_strictMono_real (Nat.succ_pos m) ha]; rfl
  have hmag_c : finiteMag (insert y F) =
      1 + ∑ i : Fin (m + 1), Real.tanh ((c ⟨i.1 + 1, by omega⟩ - c ⟨i.1, by omega⟩) / 2) := by
    rw [← hc_img, finiteMag_image_strictMono_real (Nat.succ_pos _) hc]; rfl
  rw [hmag_c, Fin.sum_univ_castSucc, hmag_a]
  have hsum : ∑ i : Fin m,
        Real.tanh ((c ⟨(i.castSucc : Fin (m + 1)).1 + 1, by omega⟩ -
          c ⟨(i.castSucc : Fin (m + 1)).1, by omega⟩) / 2) =
      ∑ i : Fin m, Real.tanh ((a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (⟨(i.castSucc : Fin (m + 1)).1 + 1, by omega⟩ : Fin (m + 2)) =
            Fin.castSucc ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [Fin.val_castSucc]),
          show (⟨(i.castSucc : Fin (m + 1)).1, by omega⟩ : Fin (m + 2)) =
            Fin.castSucc ⟨i.1, by omega⟩ from Fin.ext (by simp [Fin.val_castSucc])]
      dsimp only [c]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hlast : Real.tanh ((c ⟨(Fin.last m : Fin (m + 1)).1 + 1, by omega⟩ -
        c ⟨(Fin.last m : Fin (m + 1)).1, by omega⟩) / 2) =
      Real.tanh ((y - F.max' hF) / 2) := by
    rw [show (⟨(Fin.last m : Fin (m + 1)).1 + 1, by omega⟩ : Fin (m + 2)) =
          Fin.last (m + 1) from Fin.ext (by simp [Fin.last]),
        show (⟨(Fin.last m : Fin (m + 1)).1, by omega⟩ : Fin (m + 2)) =
          Fin.castSucc ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp [Fin.last])]
    dsimp only [c]; rw [Fin.snoc_last, Fin.snoc_castSucc, ha_max]
  rw [hsum, hlast]; ring

/-- Additivity of unit-scale finite magnitude on `ℝ` for two nonempty finite subsets with
`max F₁ ≤ min F₂`. -/
theorem finiteMag_union_of_max_le_min {F₁ F₂ : Finset ℝ} (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty)
    (hle : F₁.max' h₁ ≤ F₂.min' h₂) :
    finiteMag (F₁ ∪ F₂) =
      finiteMag F₁ + finiteMag F₂ - 1 + Real.tanh ((F₂.min' h₂ - F₁.max' h₁) / 2) := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h₂.card_pos.ne'
  induction n generalizing F₂ with
  | zero =>
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hn
    simp only [Finset.min'_singleton, finiteMag_singleton, Finset.union_singleton] at hle ⊢
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [finiteMag_insert_of_max_lt h₁ hlt]; ring
    · rw [← heq, Finset.insert_eq_of_mem (Finset.max'_mem F₁ h₁), sub_self, zero_div,
        Real.tanh_zero]
      ring
  | succ k ih =>
    obtain ⟨h₂', hcard', hF₂_eq, hm_lt, hmin_eq⟩ := erase_max'_lt_and_min' h₂ hn
    set y : ℝ := F₂.max' h₂
    let F₂' : Finset ℝ := F₂.erase y
    have hu_ne : (F₁ ∪ F₂').Nonempty := h₁.mono Finset.subset_union_left
    have hu_max : (F₁ ∪ F₂').max' hu_ne = F₂'.max' h₂' := by
      refine le_antisymm (Finset.max'_le _ hu_ne _ fun x hx ↦ ?_)
        (Finset.le_max' _ _ (Finset.mem_union_right F₁ (Finset.max'_mem F₂' h₂')))
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · have h1 := Finset.le_max' F₁ x hx1
        have h2 := Finset.min'_le F₂' (F₂'.max' h₂') (Finset.max'_mem F₂' h₂')
        linarith
      · exact Finset.le_max' F₂' x hx2
    have hstep1 := finiteMag_insert_of_max_lt hu_ne (hu_max.symm ▸ hm_lt)
    rw [show insert y (F₁ ∪ F₂') = F₁ ∪ F₂ by rw [← hF₂_eq, Finset.union_insert], hu_max] at hstep1
    have hstep2 := finiteMag_insert_of_max_lt h₂' hm_lt
    rw [hF₂_eq] at hstep2
    have hih := ih h₂' (by rwa [hmin_eq]) hcard'
    rw [hmin_eq] at hih
    linarith

private lemma max'_insert_of_le [DecidableEq ℝ] {F : Finset ℝ} {b : ℝ}
    (hb : ∀ x ∈ insert b F, x ≤ b) : (insert b F).max' (Finset.insert_nonempty b F) = b :=
  le_antisymm (Finset.max'_le _ _ b hb) (Finset.le_max' _ b (Finset.mem_insert_self b F))

private lemma min'_insert_of_le [DecidableEq ℝ] {F : Finset ℝ} {a : ℝ}
    (ha : ∀ y ∈ insert a F, a ≤ y) : (insert a F).min' (Finset.insert_nonempty a F) = a :=
  le_antisymm (Finset.min'_le _ a (Finset.mem_insert_self a F)) (Finset.le_min' _ _ a ha)

private lemma finiteMag_subset_union_of_le_bound {K₁ K₂ : Set ℝ} {b₁ a₂ : ℝ}
    (hb₁_mem : b₁ ∈ K₁) (ha₂_mem : a₂ ∈ K₂)
    (hb₁_le : ∀ x ∈ K₁, x ≤ b₁) (ha₂_le : ∀ y ∈ K₂, a₂ ≤ y)
    (hgap : b₁ ≤ a₂) (hK₁ : HasFiniteMag K₁) (hK₂ : HasFiniteMag K₂)
    {F : Finset ℝ} (hF : (F : Set ℝ) ⊆ K₁ ∪ K₂) :
    finiteMag F ≤ compactMag K₁ + compactMag K₂ - 1 + Real.tanh ((a₂ - b₁) / 2) := by
  classical
  let F₁ : Finset ℝ := insert b₁ (F.filter (· ≤ b₁))
  let F₂ : Finset ℝ := insert a₂ (F.filter (a₂ ≤ ·))
  have hF₁_sub : (F₁ : Set ℝ) ⊆ K₁ := fun x hx ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
    · exact hb₁_mem
    · obtain ⟨hxF, hxb⟩ := Finset.mem_filter.mp hx'
      exact (hF hxF).elim id fun hx2 ↦ by rwa [le_antisymm hxb (hgap.trans (ha₂_le x hx2))]
  have hF₂_sub : (F₂ : Set ℝ) ⊆ K₂ := fun y hy ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
    · exact ha₂_mem
    · obtain ⟨hyF, hay⟩ := Finset.mem_filter.mp hy'
      exact (hF hyF).elim (fun hy1 ↦ by rwa [le_antisymm ((hb₁_le y hy1).trans hgap) hay]) id
  have hF_sub : F ⊆ F₁ ∪ F₂ := fun x hx ↦ Finset.mem_union.mpr <|
    (hF hx).imp (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hb₁_le x h⟩))
      (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, ha₂_le x h⟩))
  have hmax := max'_insert_of_le (F := F.filter (· ≤ b₁)) fun x hx ↦ hb₁_le x (hF₁_sub hx)
  have hmin := min'_insert_of_le (F := F.filter (a₂ ≤ ·)) fun y hy ↦ ha₂_le y (hF₂_sub hy)
  have hmono := finiteMag_mono_of_isPosDef isPosDef_real hF_sub
  have hunion := finiteMag_union_of_max_le_min (Finset.insert_nonempty _ _)
    (Finset.insert_nonempty _ _) (by rwa [hmax, hmin])
  rw [hmax, hmin] at hunion
  linarith [finiteMag_le_compactMag hK₁ hF₁_sub, finiteMag_le_compactMag hK₂ hF₂_sub]

/-- If `K₁, K₂ ⊆ ℝ` have finite magnitude and `max K₁ = b₁ ≤ a₂ = min K₂`, then `K₁ ∪ K₂` has
finite magnitude. -/
theorem hasFiniteMag_union_of_le {K₁ K₂ : Set ℝ} {b₁ a₂ : ℝ}
    (hb₁_mem : b₁ ∈ K₁) (ha₂_mem : a₂ ∈ K₂)
    (hb₁_le : ∀ x ∈ K₁, x ≤ b₁) (ha₂_le : ∀ y ∈ K₂, a₂ ≤ y)
    (hgap : b₁ ≤ a₂) (hK₁ : HasFiniteMag K₁) (hK₂ : HasFiniteMag K₂) :
    HasFiniteMag (K₁ ∪ K₂) :=
  (hasFiniteMagAt_iff (K₁ ∪ K₂) 1).mpr
    ⟨compactMag K₁ + compactMag K₂ - 1 + Real.tanh ((a₂ - b₁) / 2), fun _ hF ↦
      finiteMag_subset_union_of_le_bound hb₁_mem ha₂_mem hb₁_le ha₂_le hgap hK₁ hK₂ hF⟩

/-- Exact separated-union formula for `compactMag` on `ℝ`: when `K₁, K₂ ⊆ ℝ` have finite
magnitude with `b₁ = max K₁ ≤ a₂ = min K₂`,
`compactMag (K₁ ∪ K₂) = compactMag K₁ + compactMag K₂ - 1 + Real.tanh ((a₂ - b₁) / 2)`. -/
theorem compactMag_union_of_le {K₁ K₂ : Set ℝ} {b₁ a₂ : ℝ}
    (hb₁_mem : b₁ ∈ K₁) (ha₂_mem : a₂ ∈ K₂)
    (hb₁_le : ∀ x ∈ K₁, x ≤ b₁) (ha₂_le : ∀ y ∈ K₂, a₂ ≤ y)
    (hgap : b₁ ≤ a₂) (hK₁ : HasFiniteMag K₁) (hK₂ : HasFiniteMag K₂) :
    compactMag (K₁ ∪ K₂) =
      compactMag K₁ + compactMag K₂ - 1 + Real.tanh ((a₂ - b₁) / 2) := by
  classical
  have hfin := hasFiniteMag_union_of_le hb₁_mem ha₂_mem hb₁_le ha₂_le hgap hK₁ hK₂
  refine le_antisymm
    (compactMagAt_le_of_forall fun _ hF ↦
      finiteMag_subset_union_of_le_bound hb₁_mem ha₂_mem hb₁_le ha₂_le hgap hK₁ hK₂ hF) ?_
  have hpair : ∀ (F₁ F₂ : Finset ℝ), (F₁ : Set ℝ) ⊆ K₁ → (F₂ : Set ℝ) ⊆ K₂ →
      finiteMag F₁ + finiteMag F₂ - 1 + Real.tanh ((a₂ - b₁) / 2) ≤ compactMag (K₁ ∪ K₂) := by
    intro F₁ F₂ hF₁ hF₂
    have hF₁'_sub : ((insert b₁ F₁ : Finset ℝ) : Set ℝ) ⊆ K₁ := by
      rw [Finset.coe_insert]; exact Set.insert_subset hb₁_mem hF₁
    have hF₂'_sub : ((insert a₂ F₂ : Finset ℝ) : Set ℝ) ⊆ K₂ := by
      rw [Finset.coe_insert]; exact Set.insert_subset ha₂_mem hF₂
    have hmax := max'_insert_of_le (F := F₁) fun x hx ↦ hb₁_le x (hF₁'_sub hx)
    have hmin := min'_insert_of_le (F := F₂) fun y hy ↦ ha₂_le y (hF₂'_sub hy)
    have h1 := finiteMag_mono_of_isPosDef isPosDef_real (Finset.subset_insert b₁ F₁)
    have h2 := finiteMag_mono_of_isPosDef isPosDef_real (Finset.subset_insert a₂ F₂)
    have hunion := finiteMag_union_of_max_le_min (Finset.insert_nonempty _ _)
      (Finset.insert_nonempty _ _) (by rwa [hmax, hmin])
    rw [hmax, hmin] at hunion
    have hle_sup := finiteMag_le_compactMag hfin
      (Finset.coe_union (insert b₁ F₁) (insert a₂ F₂) ▸
        Set.union_subset_union hF₁'_sub hF₂'_sub)
    linarith
  have hstep1 : ∀ F₂ : Finset ℝ, (F₂ : Set ℝ) ⊆ K₂ →
      compactMag K₁ ≤
        compactMag (K₁ ∪ K₂) - finiteMag F₂ + 1 - Real.tanh ((a₂ - b₁) / 2) := fun F₂ hF₂ ↦
    compactMagAt_le_of_forall fun F₁ hF₁ ↦ by
      rw [← finiteMag_eq_finiteMagAt_one]; linarith [hpair F₁ F₂ hF₁ hF₂]
  have hstep2 : compactMag K₂ ≤
      compactMag (K₁ ∪ K₂) - compactMag K₁ + 1 - Real.tanh ((a₂ - b₁) / 2) :=
    compactMagAt_le_of_forall fun F₂ hF₂ ↦ by
      rw [← finiteMag_eq_finiteMagAt_one]; linarith [hstep1 F₂ hF₂]
  linarith

/-- Every finite union of closed bounded intervals in `ℝ` has finite magnitude. -/
theorem hasFiniteMag_iUnion_Icc {n : ℕ} (a b : Fin n → ℝ) :
    HasFiniteMag (⋃ i : Fin n, Set.Icc (a i) (b i)) :=
  hasFiniteMag_of_isBounded_real (isCompact_iUnion fun _ ↦ isCompact_Icc).isBounded

private lemma monotone_right_endpoint {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    (hgap : ∀ i : Fin (n - 1), b ⟨i.1, by omega⟩ ≤ a ⟨i.1 + 1, by omega⟩) :
    Monotone b := by
  intro i j hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  have hstep : ∀ d : ℕ, (hd : i.1 + d < n) → b i ≤ b ⟨i.1 + d, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd; exact ((ih (by omega)).trans (hgap ⟨i.1 + d, by omega⟩)).trans (hab ⟨_, hd⟩)
  simpa only [show (⟨i.1 + k, by omega⟩ : Fin n) = j from Fin.ext hk.symm] using hstep k (by omega)

/-- Exact Leinster--Willerton magnitude formula for a finite ordered union of closed bounded
intervals in `ℝ`. -/
theorem compactMag_iUnion_Icc {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ}
    (hab : ∀ i, a i ≤ b i)
    (hgap : ∀ i : Fin (n - 1), b ⟨i.1, by omega⟩ ≤ a ⟨i.1 + 1, by omega⟩) :
    compactMag (⋃ i : Fin n, Set.Icc (a i) (b i)) =
      1 + (∑ i : Fin n, (b i - a i) / 2) +
        ∑ i : Fin (n - 1),
          Real.tanh ((a ⟨i.1 + 1, by omega⟩ - b ⟨i.1, by omega⟩) / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero =>
    have hunion : (⋃ i : Fin 1, Set.Icc (a i) (b i)) = Set.Icc (a 0) (b 0) := by ext x; simp
    rw [hunion, compactMag_Icc (hab 0)]; simp
  | succ k ih =>
    let a' : Fin (k + 1) → ℝ := fun i ↦ a i.castSucc
    let b' : Fin (k + 1) → ℝ := fun i ↦ b i.castSucc
    have hab' : ∀ i, a' i ≤ b' i := fun i ↦ hab i.castSucc
    have hgap' : ∀ i : Fin k, b' ⟨i.1, by omega⟩ ≤ a' ⟨i.1 + 1, by omega⟩ := fun i ↦ by
      simpa only [a', b', Fin.castSucc_mk] using hgap ⟨i.1, by omega⟩
    have hunion : (⋃ i : Fin (k + 2), Set.Icc (a i) (b i)) =
        (⋃ i : Fin (k + 1), Set.Icc (a' i) (b' i)) ∪
          Set.Icc (a (Fin.last (k + 1))) (b (Fin.last (k + 1))) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩)
        (fun hlast ↦ ⟨Fin.last (k + 1), hlast⟩)⟩
      by_cases hlast : i = Fin.last (k + 1)
      · exact Or.inr (hlast ▸ hi)
      · have hi_lt : i.1 < k + 1 := by
          have := i.isLt; have : i.1 ≠ k + 1 := fun h ↦ hlast (Fin.ext h); omega
        exact Or.inl ⟨⟨i.1, hi_lt⟩, hi⟩
    have hb_mem : b' ⟨k, Nat.lt_succ_self k⟩ ∈ ⋃ i : Fin (k + 1), Set.Icc (a' i) (b' i) :=
      Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_self k⟩, hab' _, le_rfl⟩
    have hb_le : ∀ x ∈ ⋃ i : Fin (k + 1), Set.Icc (a' i) (b' i),
        x ≤ b' ⟨k, Nat.lt_succ_self k⟩ := fun x hx ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hi.2.trans (monotone_right_endpoint hab' hgap' (Fin.le_last i))
    rw [hunion, compactMag_union_of_le (K₂ := Set.Icc (a (Fin.last (k + 1))) (b (Fin.last (k + 1))))
      hb_mem ⟨le_rfl, hab (Fin.last (k + 1))⟩ hb_le (fun _ hy ↦ hy.1)
      (hgap ⟨k, Nat.lt_succ_self k⟩) (hasFiniteMag_iUnion_Icc a' b')
      (hasFiniteMag_Icc (hab (Fin.last (k + 1)))),
      ih (Nat.succ_pos k) hab' hgap', compactMag_Icc (hab (Fin.last (k + 1)))]
    have hsum1 : ∑ i : Fin (k + 2), (b i - a i) / 2 =
        ∑ i : Fin (k + 1), (b' i - a' i) / 2 +
          (b (Fin.last (k + 1)) - a (Fin.last (k + 1))) / 2 :=
      Fin.sum_univ_castSucc _
    have hsum2 : ∑ i : Fin ((k + 1).succ - 1),
          Real.tanh ((a ⟨i.1 + 1, by omega⟩ - b ⟨i.1, by omega⟩) / 2) =
        ∑ i : Fin (k.succ - 1),
          Real.tanh ((a' ⟨i.1 + 1, by omega⟩ - b' ⟨i.1, by omega⟩) / 2) +
          Real.tanh ((a (Fin.last (k + 1)) - b' ⟨k, Nat.lt_succ_self k⟩) / 2) := by
      simpa [a', b', Fin.val_castSucc, Fin.last] using
        Fin.sum_univ_castSucc (f := fun i : Fin (k + 1) ↦
          Real.tanh ((a ⟨i.1 + 1, by omega⟩ - b ⟨i.1, by omega⟩) / 2))
    rw [hsum1, hsum2]; ring

end SeparatedUnions

/-! ### Thickening magnitude growth bound on `ℝ` -/

section ThickeningGrowth

/-- For `r ≥ 0` and any finite subset `F ⊆ ℝ`, the closed `r`-thickening of `F` is the union of
the closed intervals `[x - r, x + r]` for `x ∈ F`. -/
theorem cthickening_finset_real_eq_biUnion (F : Finset ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.cthickening r (F : Set ℝ) = ⋃ x ∈ F, Set.Icc (x - r) (x + r) := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · ext y
    simp only [Finset.coe_empty, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.mem_empty_iff_false, iff_false]
    rw [Metric.mem_cthickening_iff, Metric.infEDist_empty]
    exact not_le_of_gt ENNReal.ofReal_lt_top
  · ext y
    rw [mem_cthickening_iff_infDist_le (Finset.coe_nonempty.mpr hF) hr]
    simp only [Set.mem_iUnion, Set.mem_Icc]
    constructor
    · intro hle
      obtain ⟨x, hxF, hx_eq⟩ := F.finite_toSet.isCompact.exists_infDist_eq_dist
        (Finset.coe_nonempty.mpr hF) y
      have hdist : |y - x| ≤ r := by rw [← Real.dist_eq, ← hx_eq]; exact hle
      obtain ⟨h1, h2⟩ := abs_le.mp hdist
      exact ⟨x, Finset.mem_coe.mp hxF, by linarith, by linarith⟩
    · rintro ⟨x, hxF, h1, h2⟩
      refine (Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hxF)).trans ?_
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Every closed `r`-thickening (`r ≥ 0`) of a finite subset of `ℝ` has finite magnitude. -/
theorem hasFiniteMag_cthickening_finset_real (F : Finset ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasFiniteMag (Metric.cthickening r (F : Set ℝ)) := by
  rw [cthickening_finset_real_eq_biUnion F hr]
  exact hasFiniteMag_of_isBounded_real
    (F.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc).isBounded

private lemma compactMag_cthickening_insert_max {F : Finset ℝ} (hF : F.Nonempty) {y r : ℝ}
    (hy : F.max' hF < y) (hr : 0 ≤ r) :
    compactMag (Metric.cthickening r ((insert y F : Finset ℝ) : Set ℝ)) -
        compactMag (Metric.cthickening r (F : Set ℝ)) =
      if r ≤ (y - F.max' hF) / 2 then r + Real.tanh ((y - F.max' hF) / 2 - r)
      else (y - F.max' hF) / 2 := by
  set m : ℝ := F.max' hF
  have hK₁_eq := cthickening_finset_real_eq_biUnion F hr
  have hK₁_fin := hasFiniteMag_cthickening_finset_real F hr
  have hK₁_mem : m + r ∈ Metric.cthickening r (F : Set ℝ) := by
    rw [hK₁_eq]; exact Set.mem_biUnion (Finset.max'_mem F hF) ⟨by linarith, le_rfl⟩
  have hK₁_le : ∀ z ∈ Metric.cthickening r (F : Set ℝ), z ≤ m + r := fun z hz ↦ by
    rw [hK₁_eq] at hz
    obtain ⟨x, hxF, _, hzx⟩ := Set.mem_iUnion₂.mp hz
    linarith [Finset.le_max' F x hxF]
  have hunion : Metric.cthickening r ((insert y F : Finset ℝ) : Set ℝ) =
      Metric.cthickening r (F : Set ℝ) ∪ Set.Icc (y - r) (y + r) := by
    rw [cthickening_finset_real_eq_biUnion (insert y F) hr, hK₁_eq]
    ext z; simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
    exact ⟨fun ⟨x, hx, hz⟩ ↦ hx.elim (fun h ↦ Or.inr (h ▸ hz)) (fun h ↦ Or.inl ⟨x, h, hz⟩),
      fun h ↦ h.elim (fun ⟨x, hx, hz⟩ ↦ ⟨x, Or.inr hx, hz⟩) (fun hz ↦ ⟨y, Or.inl rfl, hz⟩)⟩
  split_ifs with hru
  · have hy_mem : y - r ∈ Set.Icc (y - r) (y + r) := ⟨le_rfl, by linarith⟩
    rw [hunion, compactMag_union_of_le hK₁_mem hy_mem hK₁_le (fun _ hz ↦ hz.1) (by linarith)
      hK₁_fin (hasFiniteMag_Icc (by linarith)), compactMag_Icc (by linarith),
      show (y - r - (m + r)) / 2 = (y - m) / 2 - r by ring]
    ring
  · have hmerge : Metric.cthickening r (F : Set ℝ) ∪ Set.Icc (y - r) (y + r) =
        Metric.cthickening r (F : Set ℝ) ∪ Set.Icc (m + r) (y + r) := by
      ext z; simp only [Set.mem_union, Set.mem_Icc]
      refine ⟨fun h ↦ h.elim Or.inl fun ⟨hz1, hz2⟩ ↦ ?_,
        fun h ↦ h.elim Or.inl fun ⟨hz1, hz2⟩ ↦ Or.inr ⟨by linarith, hz2⟩⟩
      by_cases hzm : z ≤ m + r
      · left; rw [hK₁_eq]; exact Set.mem_biUnion (Finset.max'_mem F hF) ⟨by linarith, hzm⟩
      · exact Or.inr ⟨le_of_not_ge hzm, hz2⟩
    have hmy : m + r ≤ y + r := by linarith
    have hy_mem : m + r ∈ Set.Icc (m + r) (y + r) := ⟨le_rfl, hmy⟩
    rw [hunion, hmerge, compactMag_union_of_le hK₁_mem hy_mem hK₁_le (fun _ hz ↦ hz.1) le_rfl
      hK₁_fin (hasFiniteMag_Icc hmy), compactMag_Icc hmy, sub_self, zero_div, Real.tanh_zero]
    ring

private lemma thickening_step_le {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    (if r ≤ u then r + Real.tanh (u - r) else u) - Real.tanh u ≤ r * u := by
  have htsq_le : Real.tanh u ^ 2 ≤ u :=
    (Real.tanh_sq_le_tanh hu.le).trans (Real.tanh_le_self hu.le)
  split_ifs with hru
  · have hmul : (1 - Real.tanh u ^ 2) * r ≤ Real.tanh u - Real.tanh (u - r) :=
      (le_div_iff₀ hr).mp (Real.one_sub_tanh_sq_le_secant hr hru)
    nlinarith
  · have hmul : (1 - Real.tanh u ^ 2) * u ≤ Real.tanh u :=
      (le_div_iff₀ hu).mp (Real.tanh_div_ge_one_sub_tanh_sq hu)
    have hur : u ≤ r := le_of_not_ge hru
    have hnn : 0 ≤ Real.tanh u ^ 2 := sq_nonneg _
    nlinarith

/-- Growth bound for the magnitude of the closed `r`-thickening of a nonempty finite subset
`F ⊆ ℝ`: `compactMag (cthickening r F) - finiteMag F ≤ r * (1 + (max F - min F) / 2)`. -/
theorem compactMag_cthickening_finset_real_sub_le (F : Finset ℝ) (hF : F.Nonempty) {r : ℝ}
    (hr : 0 ≤ r) :
    compactMag (Metric.cthickening r (F : Set ℝ)) - finiteMag F ≤
      r * (1 + (F.max' hF - F.min' hF) / 2) := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [Metric.cthickening_zero, F.finite_toSet.isClosed.closure_eq,
      (compactMag_finset isPosDef_real F).2]
    simp
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hF.card_pos.ne'
    induction n generalizing F with
    | zero =>
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hn
      have hcth : Metric.cthickening r (({x} : Finset ℝ) : Set ℝ) = Set.Icc (x - r) (x + r) := by
        rw [cthickening_finset_real_eq_biUnion {x} hr]; simp
      rw [hcth, compactMag_Icc (by linarith), finiteMag_singleton]
      simp only [Finset.max'_singleton, Finset.min'_singleton, sub_self, zero_div]
      ring_nf; exact le_rfl
    | succ k ih =>
      obtain ⟨hF', hcard', hF_eq, hm_lt, hmin_eq⟩ := erase_max'_lt_and_min' hF hn
      set y : ℝ := F.max' hF
      let F' : Finset ℝ := F.erase y
      have hih := ih F' hF' hcard'; rw [hmin_eq] at hih
      have hcth_step := compactMag_cthickening_insert_max hF' hm_lt hr; rw [hF_eq] at hcth_step
      have hfin_step := finiteMag_insert_of_max_lt hF' hm_lt; rw [hF_eq] at hfin_step
      have hbound := thickening_step_le hr_pos (show 0 < (y - F'.max' hF') / 2 by linarith)
      linarith

end ThickeningGrowth

/-! ### Continuous/Lipschitz extension and Lipschitz continuity on intervals -/

section LipschitzOnIntervals

/-- On a positive definite metric space `M`, uniform continuity of `Metric.finiteMag` on
`NonemptyFinset M` implies uniform continuity of `Metric.compactMag` on
`TopologicalSpace.NonemptyCompacts M`. -/
theorem uniformContinuous_compactMag_of_uniformContinuous_finiteMag {M : Type*} [MetricSpace M]
    (hpd : IsPosDef M)
    (huc : UniformContinuous (fun F : NonemptyFinset M ↦ finiteMag F.1)) :
    UniformContinuous (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)) := by
  have hui := isometry_toNonemptyCompacts (M := M) |>.isUniformInducing
  have hd := denseRange_toNonemptyCompacts (M := M)
  let g := (hui.isDenseInducing hd).extend (fun F ↦ finiteMag F.1)
  have hg_uc : UniformContinuous g := uniformContinuous_uniformly_extend hui hd huc
  have hcoinc : g = fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M) :=
    funext fun K ↦ (forall_hasFiniteMag_and_eq_compactMag_of_continuous hpd hg_uc.continuous
      ((hui.isDenseInducing hd).extend_eq huc.continuous) K).2
  rwa [← hcoinc]

/-- On a positive definite metric space `M`, if `Metric.finiteMag` is `C`-Lipschitz on
`NonemptyFinset M`, then `Metric.compactMag` is `C`-Lipschitz on
`TopologicalSpace.NonemptyCompacts M`. -/
theorem lipschitzWith_compactMag_of_lipschitzWith_finiteMag {M : Type*} [MetricSpace M]
    (hpd : IsPosDef M) {C : NNReal}
    (hLip : LipschitzWith C (fun F : NonemptyFinset M ↦ finiteMag F.1)) :
    LipschitzWith C (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)) := by
  have hcont := (uniformContinuous_compactMag_of_uniformContinuous_finiteMag hpd
    hLip.uniformContinuous).continuous
  refine LipschitzWith.of_dist_le_mul fun K L ↦ ?_
  let f : TopologicalSpace.NonemptyCompacts M → ℝ := fun X ↦ compactMag (X : Set M)
  let S : Set (TopologicalSpace.NonemptyCompacts M × TopologicalSpace.NonemptyCompacts M) :=
    {p | dist (f p.1) (f p.2) ≤ (C : ℝ) * dist p.1 p.2}
  have hclosed : IsClosed S :=
    isClosed_le ((hcont.comp continuous_fst).dist (hcont.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))
  have hdense := denseRange_toNonemptyCompacts (M := M) |>.prodMap
    (denseRange_toNonemptyCompacts (M := M))
  have hsub : Set.range (Prod.map (NonemptyFinset.toNonemptyCompacts (M := M))
      (NonemptyFinset.toNonemptyCompacts (M := M))) ⊆ S := by
    rintro _ ⟨⟨F, G⟩, rfl⟩
    change dist (compactMag (F.toNonemptyCompacts : Set M))
      (compactMag (G.toNonemptyCompacts : Set M)) ≤
      (C : ℝ) * dist F.toNonemptyCompacts G.toNonemptyCompacts
    rw [NonemptyFinset.toNonemptyCompacts_coe, NonemptyFinset.toNonemptyCompacts_coe,
      (compactMag_finset hpd F.1).2, (compactMag_finset hpd G.1).2,
      isometry_toNonemptyCompacts.dist_eq]
    exact hLip.dist_le_mul F G
  exact (hdense.closure_eq ▸ hclosed.closure_subset_iff.mpr hsub) (Set.mem_univ (K, L))

/-- `Metric.finiteMag` on nonempty finite subsets of `[a, b]` (`a ≤ b`) is Lipschitz with
constant `1 + (b - a) / 2`. -/
theorem lipschitzWith_finiteMag_Icc {a b : ℝ} (hab : a ≤ b) :
    LipschitzWith ⟨1 + (b - a) / 2, by linarith⟩
      (fun F : NonemptyFinset (Set.Icc a b) ↦ finiteMag F.1) := by
  have hone : ∀ F G : NonemptyFinset (Set.Icc a b),
      finiteMag G.1 - finiteMag F.1 ≤ (1 + (b - a) / 2) * dist F G := fun F G ↦ by
    let F' : Finset ℝ := F.1.map ⟨Subtype.val, Subtype.val_injective⟩
    let G' : Finset ℝ := G.1.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF'_ne : F'.Nonempty := F.2.map
    have hG'_ne : G'.Nonempty := G.2.map
    have hF_mag := isometry_subtype_coe.finiteMag_map Subtype.val_injective F.1
    have hG_mag := isometry_subtype_coe.finiteMag_map Subtype.val_injective G.1
    have hhd : hausdorffDist (G' : Set ℝ) (F' : Set ℝ) = dist F G := by
      rw [Finset.coe_map, Finset.coe_map, Metric.hausdorffDist_image isometry_subtype_coe,
        hausdorffDist_comm]
      exact (nonemptyFinset_dist_eq F G).symm
    have hG'_sub : (G' : Set ℝ) ⊆ Metric.cthickening (dist F G) (F' : Set ℝ) :=
      subset_cthickening_of_hausdorffDist_le (Finset.coe_nonempty.mpr hG'_ne)
        (Finset.coe_nonempty.mpr hF'_ne) G'.finite_toSet.isBounded F'.finite_toSet.isBounded
        hhd.le
    have hdn : 0 ≤ dist F G := dist_nonneg
    have hle1 := finiteMag_le_compactMag (hasFiniteMag_cthickening_finset_real F' hdn) hG'_sub
    have hle2 := compactMag_cthickening_finset_real_sub_le F' hF'_ne hdn
    have hmin_ge : a ≤ F'.min' hF'_ne := by
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (Finset.min'_mem F' hF'_ne); exact hx ▸ x.2.1
    have hmax_le : F'.max' hF'_ne ≤ b := by
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (Finset.max'_mem F' hF'_ne); exact hx ▸ x.2.2
    nlinarith
  refine LipschitzWith.of_dist_le_mul fun F G ↦ ?_
  change dist (finiteMag F.1) (finiteMag G.1) ≤ (1 + (b - a) / 2) * dist F G
  rw [Real.dist_eq, abs_le]
  have h1 := hone G F; rw [dist_comm G F] at h1
  exact ⟨by linarith [hone F G], by linarith⟩

/-- `Metric.compactMag` on nonempty compact subsets of `[a, b]` (`a ≤ b`) is Lipschitz with
constant `1 + (b - a) / 2`. -/
theorem lipschitzWith_compactMag_Icc {a b : ℝ} (hab : a ≤ b) :
    LipschitzWith ⟨1 + (b - a) / 2, by linarith⟩
      (fun K : TopologicalSpace.NonemptyCompacts (Set.Icc a b) ↦
        compactMag (K : Set (Set.Icc a b))) :=
  lipschitzWith_compactMag_of_lipschitzWith_finiteMag (isPosDef_real.subtype _)
    (lipschitzWith_finiteMag_Icc hab)

end LipschitzOnIntervals

/-! ### Non-uniform continuity on `[0, ∞)` and its isometric copies -/

section NonUniformIci

/-- `Metric.compactMag` is not uniformly continuous on
`TopologicalSpace.NonemptyCompacts (Set.Ici (0 : ℝ))`. -/
theorem not_uniformContinuous_compactMag_Ici_zero :
    ¬ UniformContinuous
      (fun K : TopologicalSpace.NonemptyCompacts (Set.Ici (0 : ℝ)) ↦
        compactMag (K : Set (Set.Ici (0 : ℝ)))) := by
  intro huc
  obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.uniformContinuous_iff.mp huc 1 one_pos
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  have hgap_pos : 0 < δ - Real.tanh δ := sub_pos.mpr (tanh_lt_self_of_pos hδ)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (1 / (δ - Real.tanh δ)))
  have hn_pos : 0 < n := by
    have : (2 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
    exact_mod_cast (by linarith : (0 : ℝ) < n)
  let pt : Fin n → ↥(Set.Ici (0 : ℝ)) := fun k ↦
    ⟨δ + (k : ℝ) * (2 * δ), show 0 ≤ δ + (k : ℝ) * (2 * δ) by positivity⟩
  let A : TopologicalSpace.NonemptyCompacts (Set.Ici (0 : ℝ)) :=
    NonemptyFinset.toNonemptyCompacts ⟨Finset.image pt Finset.univ,
      ⟨pt ⟨0, hn_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  let Bset : Set ↥(Set.Ici (0 : ℝ)) :=
    ((↑) : ↥(Set.Ici (0 : ℝ)) → ℝ) ⁻¹' Set.Icc 0 (2 * (n : ℝ) * δ)
  have hB_img : ((↑) : ↥(Set.Ici (0 : ℝ)) → ℝ) '' Bset = Set.Icc 0 (2 * (n : ℝ) * δ) := by
    ext x; simp only [Set.mem_image, Bset, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ hy, fun ⟨hx0, hx1⟩ ↦ ⟨⟨x, hx0⟩, ⟨hx0, hx1⟩, rfl⟩⟩
  let B : TopologicalSpace.NonemptyCompacts (Set.Ici (0 : ℝ)) :=
    ⟨⟨Bset, by rw [Topology.IsInducing.subtypeVal.isCompact_iff, hB_img]; exact isCompact_Icc⟩,
      ⟨⟨0, le_rfl⟩, ⟨le_rfl, by positivity⟩⟩⟩
  have hdist_le : dist A B ≤ δ := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist hδ.le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      exact ⟨pt k, ⟨by dsimp [pt]; positivity, by dsimp [pt]; nlinarith⟩,
        by rw [dist_self]; exact hδ.le⟩
    · have hx0 : 0 ≤ (x : ℝ) := hx.1
      have hx1 : (x : ℝ) ≤ 2 * (n : ℝ) * δ := hx.2
      let idx : ℕ := min ⌊(x : ℝ) / (2 * δ)⌋₊ (n - 1)
      have hidx_lt : idx < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn_pos one_pos)
      refine ⟨pt ⟨idx, hidx_lt⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem pt (Finset.mem_univ _)), ?_⟩
      change |(x : ℝ) - (δ + (idx : ℝ) * (2 * δ))| ≤ δ; rw [abs_le]
      by_cases hfl : ⌊(x : ℝ) / (2 * δ)⌋₊ ≤ n - 1
      · rw [show idx = ⌊(x : ℝ) / (2 * δ)⌋₊ from min_eq_left hfl]
        have h1 : (⌊(x : ℝ) / (2 * δ)⌋₊ : ℝ) * (2 * δ) ≤ (x : ℝ) :=
          (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
        have h2 : (x : ℝ) < ((⌊(x : ℝ) / (2 * δ)⌋₊ : ℝ) + 1) * (2 * δ) :=
          (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
        exact ⟨by linarith, by linarith⟩
      · rw [show idx = n - 1 from min_eq_right (le_of_not_ge hfl), Nat.cast_sub hn_pos,
          Nat.cast_one]
        have hcast : ((n - 1 : ℕ) : ℝ) ≤ (⌊(x : ℝ) / (2 * δ)⌋₊ : ℝ) := by
          exact_mod_cast (lt_of_not_ge hfl).le
        rw [Nat.cast_sub hn_pos, Nat.cast_one] at hcast
        have h1 : ((n : ℝ) - 1) * (2 * δ) ≤ (x : ℝ) :=
          (le_div_iff₀ (by positivity)).mp (hcast.trans (Nat.floor_le (by positivity)))
        exact ⟨by linarith, by linarith⟩
  have hA_mag : compactMag (A : Set (Set.Ici (0 : ℝ))) = 1 + ((n : ℝ) - 1) * Real.tanh δ := by
    have hA_img : ((↑) : ↥(Set.Ici (0 : ℝ)) → ℝ) '' (A : Set (Set.Ici (0 : ℝ))) =
        (Finset.image (fun k : Fin n ↦ δ + (k : ℝ) * (2 * δ)) Finset.univ : Set ℝ) := by
      ext y; simp [A, pt]
    rw [← isometry_subtype_coe.compactMag_image, hA_img, (compactMag_finset isPosDef_real _).2,
      finiteMag_arithProg_real hn_pos δ (d := 2 * δ) (by positivity), Nat.cast_sub hn_pos,
      Nat.cast_one, show 2 * δ / 2 = δ by ring]
  have hB_mag : compactMag (B : Set (Set.Ici (0 : ℝ))) = 1 + (n : ℝ) * δ := by
    rw [← isometry_subtype_coe.compactMag_image]
    change compactMag (((↑) : ↥(Set.Ici (0 : ℝ)) → ℝ) '' Bset) = _
    rw [hB_img, compactMag_Icc (by positivity)]; ring
  have hlt := hclose (hdist_le.trans_lt (by dsimp only [δ]; linarith))
  rw [hA_mag, hB_mag, Real.dist_eq] at hlt
  have hprod : 1 < (n : ℝ) * (δ - Real.tanh δ) :=
    (div_lt_iff₀ hgap_pos).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have htanh_nn : 0 ≤ Real.tanh δ := Real.tanh_nonneg hδ.le
  rw [abs_sub_comm, abs_of_pos (by nlinarith)] at hlt
  nlinarith

/-- `Metric.finiteMag` is not uniformly continuous on `NonemptyFinset (Set.Ici (0 : ℝ))`. -/
theorem not_uniformContinuous_finiteMag_Ici_zero :
    ¬ UniformContinuous (fun F : NonemptyFinset (Set.Ici (0 : ℝ)) ↦ finiteMag F.1) :=
  fun huc ↦ not_uniformContinuous_compactMag_Ici_zero
    (uniformContinuous_compactMag_of_uniformContinuous_finiteMag (isPosDef_real.subtype _) huc)

/-- If a metric space `M` contains an isometric copy of `[0, ∞)`, then `Metric.finiteMag` is not
uniformly continuous on `NonemptyFinset M`. -/
theorem not_uniformContinuous_finiteMag_of_isometry_Ici_zero {M : Type*} [MetricSpace M]
    {f : ↥(Set.Ici (0 : ℝ)) → M} (hf : Isometry f) :
    ¬ UniformContinuous (fun F : NonemptyFinset M ↦ finiteMag F.1) := fun huc ↦ by
  let φ : NonemptyFinset (Set.Ici (0 : ℝ)) → NonemptyFinset M :=
    fun F ↦ ⟨F.1.map ⟨f, hf.injective⟩, F.2.map⟩
  have hφ : Isometry φ := Isometry.of_dist_eq fun F G ↦ by
    change hausdorffDist ((F.1.map ⟨f, hf.injective⟩ : Finset M) : Set M)
        ((G.1.map ⟨f, hf.injective⟩ : Finset M) : Set M) =
      hausdorffDist (F.1 : Set ↥(Set.Ici (0 : ℝ))) (G.1 : Set ↥(Set.Ici (0 : ℝ)))
    rw [Finset.coe_map, Finset.coe_map]; exact Metric.hausdorffDist_image hf
  have h1 := huc.comp hφ.uniformContinuous
  rw [show ((fun F : NonemptyFinset M ↦ finiteMag F.1) ∘ φ) =
      fun F : NonemptyFinset (Set.Ici (0 : ℝ)) ↦ finiteMag F.1 from
    funext fun F ↦ hf.finiteMag_map hf.injective F.1] at h1
  exact not_uniformContinuous_finiteMag_Ici_zero h1

/-- If a metric space `M` contains an isometric copy of `[0, ∞)`, then `Metric.compactMag` is not
uniformly continuous on `TopologicalSpace.NonemptyCompacts M`. -/
theorem not_uniformContinuous_compactMag_of_isometry_Ici_zero {M : Type*} [MetricSpace M]
    {f : ↥(Set.Ici (0 : ℝ)) → M} (hf : Isometry f) :
    ¬ UniformContinuous
      (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)) := fun huc ↦ by
  let ψ : TopologicalSpace.NonemptyCompacts (Set.Ici (0 : ℝ)) →
      TopologicalSpace.NonemptyCompacts M := fun K ↦ K.map f hf.continuous
  have hψ : Isometry ψ := Isometry.of_dist_eq fun K L ↦ by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, TopologicalSpace.NonemptyCompacts.dist_eq]
    exact Metric.hausdorffDist_image hf
  have h1 := huc.comp hψ.uniformContinuous
  rw [show ((fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)) ∘ ψ) =
      fun K : TopologicalSpace.NonemptyCompacts (Set.Ici (0 : ℝ)) ↦
        compactMag (K : Set (Set.Ici (0 : ℝ))) from
    funext fun K ↦ hf.compactMag_image (K : Set (Set.Ici (0 : ℝ)))] at h1
  exact not_uniformContinuous_compactMag_Ici_zero h1

end NonUniformIci

/-! ### Uniform continuity and non-Lipschitzness of magnitude on `ℕ ⊆ ℝ` -/

section NaturalNumbers

private lemma one_le_dist_natReal {x y : ↥(Set.range ((↑) : ℕ → ℝ))} (hxy : x ≠ y) :
    1 ≤ dist x y := by
  obtain ⟨m, hm⟩ := x.2; obtain ⟨k, hk⟩ := y.2
  have hmk : m ≠ k := fun h ↦ hxy (Subtype.ext (by rw [← hm, ← hk, h]))
  change |(x : ℝ) - (y : ℝ)| ≥ 1; rw [← hm, ← hk]
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

private lemma one_le_dist_nonemptyCompacts_natReal
    {K L : TopologicalSpace.NonemptyCompacts ↥(Set.range ((↑) : ℕ → ℝ))} (hKL : K ≠ L) :
    1 ≤ dist K L := by
  have hmem : (∃ x ∈ K, x ∉ L) ∨ (∃ y ∈ L, y ∉ K) := by
    by_contra h; push Not at h
    exact hKL (SetLike.ext fun x ↦ ⟨fun hx ↦ h.1 x hx, fun hx ↦ h.2 x hx⟩)
  have hhalf : ∀ {A B : TopologicalSpace.NonemptyCompacts ↥(Set.range ((↑) : ℕ → ℝ))},
      (∃ x ∈ A, x ∉ B) → 1 ≤ dist A B := fun {A B} ⟨x, hxA, hxB⟩ ↦ by
    have hinf : 1 ≤ Metric.infDist x (B : Set _) := by
      obtain ⟨y, hyB, hy_eq⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
      rw [hy_eq]; exact one_le_dist_natReal fun hxy ↦ hxB (hxy ▸ hyB)
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.isCompact.isBounded B.isCompact.isBounded
    exact hinf.trans (ENNReal.toReal_mono hfin (Metric.infEDist_le_hausdorffEDist_of_mem hxA))
  exact hmem.elim hhalf fun h2 ↦ by rw [dist_comm]; exact hhalf h2

/-- `Metric.compactMag` is uniformly continuous on `TopologicalSpace.NonemptyCompacts (ℕ ⊆ ℝ)`
because distinct nonempty compact subsets of `ℕ` have Hausdorff distance at least `1`. -/
theorem uniformContinuous_compactMag_natReal :
    UniformContinuous
      (fun K : TopologicalSpace.NonemptyCompacts (Set.range ((↑) : ℕ → ℝ)) ↦
        compactMag (K : Set (Set.range ((↑) : ℕ → ℝ)))) := by
  rw [Metric.uniformContinuous_iff]
  refine fun ε hε ↦ ⟨1 / 2, by norm_num, fun {K L} hKL ↦ ?_⟩
  have heq : K = L := by by_contra hne; linarith [one_le_dist_nonemptyCompacts_natReal hne]
  subst heq; simpa using hε

/-- `Metric.finiteMag` is uniformly continuous on `NonemptyFinset (ℕ ⊆ ℝ)`. -/
theorem uniformContinuous_finiteMag_natReal :
    UniformContinuous
      (fun F : NonemptyFinset (Set.range ((↑) : ℕ → ℝ)) ↦ finiteMag F.1) := by
  have hcomp := uniformContinuous_compactMag_natReal.comp
    isometry_toNonemptyCompacts.uniformContinuous
  rw [Function.comp_def, show (fun F : NonemptyFinset (Set.range ((↑) : ℕ → ℝ)) ↦
      compactMag (F.toNonemptyCompacts : Set (Set.range ((↑) : ℕ → ℝ)))) =
      fun F ↦ finiteMag F.1 from
    funext fun F ↦ (compactMag_finset (isPosDef_real.subtype _) F.1).2] at hcomp
  exact hcomp

/-- Strict positivity `0 < 2 * Real.tanh (1 / 2) - Real.tanh 1`. -/
theorem two_mul_tanh_half_sub_tanh_one_pos : 0 < 2 * Real.tanh (1 / 2) - Real.tanh 1 := by
  have ht_pos : 0 < Real.tanh (1 / 2) := by
    rw [← Real.tanh_zero]; exact Real.tanh_strictMono (by norm_num)
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.tanh_add]
  have hden : 1 < 1 + Real.tanh (1 / 2) * Real.tanh (1 / 2) := by nlinarith
  have hlt : (Real.tanh (1 / 2) + Real.tanh (1 / 2)) /
      (1 + Real.tanh (1 / 2) * Real.tanh (1 / 2)) < 2 * Real.tanh (1 / 2) := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-- For every `C : NNReal`, `Metric.finiteMag` on `NonemptyFinset (ℕ ⊆ ℝ)` is not
`C`-Lipschitz. -/
theorem not_lipschitzWith_finiteMag_natReal (C : NNReal) :
    ¬ LipschitzWith C
      (fun F : NonemptyFinset (Set.range ((↑) : ℕ → ℝ)) ↦ finiteMag F.1) := fun hLip ↦ by
  have hpos := two_mul_tanh_half_sub_tanh_one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((C : ℝ) / (2 * Real.tanh (1 / 2) - Real.tanh 1)))
  let mkNat : ℕ → ↥(Set.range ((↑) : ℕ → ℝ)) := fun k ↦ ⟨(k : ℝ), ⟨k, rfl⟩⟩
  let a : Fin (N + 1) → ↥(Set.range ((↑) : ℕ → ℝ)) := fun k ↦ mkNat (2 * k.1)
  let b : Fin (2 * N + 1) → ↥(Set.range ((↑) : ℕ → ℝ)) := fun k ↦ mkNat k.1
  let A : NonemptyFinset (Set.range ((↑) : ℕ → ℝ)) :=
    ⟨Finset.image a Finset.univ, ⟨a 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  let B : NonemptyFinset (Set.range ((↑) : ℕ → ℝ)) :=
    ⟨Finset.image b Finset.univ, ⟨b 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  have hdist : dist A B ≤ 1 := by
    rw [nonemptyFinset_dist_eq]
    refine hausdorffDist_le_of_mem_dist zero_le_one (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      refine ⟨b ⟨2 * k.1, by omega⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ _)), ?_⟩
      change dist (a k) (b ⟨2 * k.1, by omega⟩) ≤ 1
      rw [show a k = b ⟨2 * k.1, by omega⟩ from rfl, dist_self]; exact zero_le_one
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      refine ⟨a ⟨k.1 / 2, by omega⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_univ _)), ?_⟩
      change |((k.1 : ℝ)) - ((2 * (k.1 / 2) : ℕ) : ℝ)| ≤ 1; rw [abs_le]
      have h1r : ((2 * (k.1 / 2) : ℕ) : ℝ) ≤ (k.1 : ℝ) := by
        exact_mod_cast Nat.mul_div_le k.1 2
      have h2r : (k.1 : ℝ) ≤ ((2 * (k.1 / 2) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : k.1 ≤ 2 * (k.1 / 2) + 1)
      exact ⟨by linarith, by linarith⟩
  have hA_mag : finiteMag A.1 = 1 + (N : ℝ) * Real.tanh 1 := by
    have hmap : A.1.map ⟨Subtype.val, Subtype.val_injective⟩ =
        Finset.image (fun k : Fin (N + 1) ↦ (0 : ℝ) + (k.1 : ℝ) * 2) Finset.univ := by
      rw [Finset.map_eq_image]; dsimp only [A]; rw [Finset.image_image]
      refine Finset.image_congr fun k _ ↦ ?_; dsimp [a, mkNat]; push_cast; ring
    rw [← isometry_subtype_coe.finiteMag_map Subtype.val_injective A.1, hmap,
      finiteMag_arithProg_real (Nat.succ_pos N) 0 (d := 2) (by norm_num)]; norm_num
  have hB_mag : finiteMag B.1 = 1 + (2 * (N : ℝ)) * Real.tanh (1 / 2) := by
    have hmap : B.1.map ⟨Subtype.val, Subtype.val_injective⟩ =
        Finset.image (fun k : Fin (2 * N + 1) ↦ (0 : ℝ) + (k.1 : ℝ) * 1) Finset.univ := by
      rw [Finset.map_eq_image]; dsimp only [B]; rw [Finset.image_image]
      refine Finset.image_congr fun k _ ↦ ?_; dsimp [b, mkNat]; ring
    rw [← isometry_subtype_coe.finiteMag_map Subtype.val_injective B.1, hmap,
      finiteMag_arithProg_real (Nat.succ_pos _) 0 (d := 1) one_pos, Nat.succ_sub_one]
    push_cast; rfl
  have hlip := hLip.dist_le_mul A B
  rw [Real.dist_eq, hA_mag, hB_mag, abs_sub_comm,
    show (1 + (2 * (N : ℝ)) * Real.tanh (1 / 2)) - (1 + (N : ℝ) * Real.tanh 1) =
      (N : ℝ) * (2 * Real.tanh (1 / 2) - Real.tanh 1) by ring,
    abs_of_nonneg (by positivity)] at hlip
  have hgt : (C : ℝ) < (N : ℝ) * (2 * Real.tanh (1 / 2) - Real.tanh 1) :=
    (div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_right _ _) hN)
  nlinarith [C.coe_nonneg]

/-- `Metric.finiteMag` on `NonemptyFinset (ℕ ⊆ ℝ)` is not Lipschitz for any constant. -/
theorem not_exists_lipschitzWith_finiteMag_natReal :
    ¬ ∃ C : NNReal, LipschitzWith C
      (fun F : NonemptyFinset (Set.range ((↑) : ℕ → ℝ)) ↦ finiteMag F.1) :=
  fun ⟨C, hC⟩ ↦ not_lipschitzWith_finiteMag_natReal C hC

/-- For every `C : NNReal`, `Metric.compactMag` on
`TopologicalSpace.NonemptyCompacts (ℕ ⊆ ℝ)` is not `C`-Lipschitz. -/
theorem not_lipschitzWith_compactMag_natReal (C : NNReal) :
    ¬ LipschitzWith C
      (fun K : TopologicalSpace.NonemptyCompacts (Set.range ((↑) : ℕ → ℝ)) ↦
        compactMag (K : Set (Set.range ((↑) : ℕ → ℝ)))) := fun hLip ↦
  not_lipschitzWith_finiteMag_natReal C <| LipschitzWith.of_dist_le_mul fun F G ↦ by
    have h := hLip.dist_le_mul F.toNonemptyCompacts G.toNonemptyCompacts
    rwa [NonemptyFinset.toNonemptyCompacts_coe, NonemptyFinset.toNonemptyCompacts_coe,
      (compactMag_finset (isPosDef_real.subtype _) F.1).2,
      (compactMag_finset (isPosDef_real.subtype _) G.1).2,
      isometry_toNonemptyCompacts.dist_eq] at h

/-- `Metric.compactMag` on `TopologicalSpace.NonemptyCompacts (ℕ ⊆ ℝ)` is not Lipschitz for any
constant. -/
theorem not_exists_lipschitzWith_compactMag_natReal :
    ¬ ∃ C : NNReal, LipschitzWith C
      (fun K : TopologicalSpace.NonemptyCompacts (Set.range ((↑) : ℕ → ℝ)) ↦
        compactMag (K : Set (Set.range ((↑) : ℕ → ℝ)))) :=
  fun ⟨C, hC⟩ ↦ not_lipschitzWith_compactMag_natReal C hC

end NaturalNumbers

end Metric
