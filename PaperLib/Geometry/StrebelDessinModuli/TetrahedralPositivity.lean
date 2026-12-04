module

public import PaperLib.Geometry.StrebelDessinModuli.TetrahedralLimit

import PaperLib.Geometry.StrebelDessinModuli.ComplexCompactness
import PaperLib.Geometry.StrebelDessinModuli.FlatChartOps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Positive Edge-Length Limit for Tetrahedral Strebel Surfaces

Proves that along any sequence of Legendre four-pole quadratic differentials converging to a
simple-zero Legendre differential `(w₀, μ₀)` (`w₀ ∉ {0, 1}`, `fourPoleNumerator w₀ μ₀` separable),
the corresponding tetrahedral Strebel edge lengths cannot degenerate to zero:

* `pos_limit_edge_of_tendsto_legendre`: if `(x n).1 → x₀` in `Fin 3 → ℝ`, `(w n, μ n) → (w₀, μ₀)`
  with `w₀ ∉ {0, 1}` and `fourPoleNumerator w₀ μ₀` separable, and
  `e n : GluedSurface (tetraGluedRibbon (x n)) ≃ₘ OnePoint ℂ` pulls back
  `fourPoleQuadDiff (w n) (μ n)` to `gluedStrebelDiff`, then `∀ i : Fin 3, 0 < x₀ i`.
-/

public noncomputable section

open Complex Filter IsManifold Metric OnePoint Polynomial Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

open GluedSurface

section Helpers

private theorem mem_affineChart_source_iff {p : OnePoint ℂ} :
    p ∈ (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source ↔ p ≠ (∞ : OnePoint ℂ) := by
  rw [OnePoint.affineChart_source]; rfl

private theorem exists_crossing_Icc {f : ℝ → ℝ} {L r₁ r₂ : ℝ}
    (hL : 0 < L) (hr : r₁ < r₂)
    (hf : ContinuousOn f (Set.Icc 0 L))
    (h0 : f 0 < r₁) (h1 : r₂ < f L) :
    ∃ s₁ s₂, 0 < s₁ ∧ s₁ < s₂ ∧ s₂ < L ∧
      f s₁ = r₁ ∧ f s₂ = r₂ ∧ ∀ t ∈ Set.Icc s₁ s₂, r₁ ≤ f t ∧ f t ≤ r₂ := by
  let S₂ : Set ℝ := {t ∈ Set.Icc 0 L | r₂ ≤ f t}
  have hS₂_ne : S₂.Nonempty := ⟨L, ⟨hL.le, le_rfl⟩, h1.le⟩
  have hS₂_cl : IsClosed S₂ :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun t ht ↦ ht.1.1⟩
  let s₂ : ℝ := sInf S₂
  have hs₂_mem : s₂ ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne hS₂_bdd
  have hs₂_pos : 0 < s₂ := lt_of_le_of_ne hs₂_mem.1.1 fun h ↦ by
    have := hs₂_mem.2; rw [← h] at this; linarith
  have hs₂_lt_r₂ : ∀ t ∈ Set.Ico 0 s₂, f t < r₂ := fun t ht ↦ by
    by_contra hge
    exact not_lt_of_ge
      (csInf_le hS₂_bdd ⟨⟨ht.1, ht.2.le.trans hs₂_mem.1.2⟩, not_lt.mp hge⟩) ht.2
  have hfs₂ : f s₂ = r₂ := by
    refine le_antisymm ?_ hs₂_mem.2
    have hcont : ContinuousWithinAt f (Set.Icc 0 L) s₂ := hf s₂ hs₂_mem.1
    have htend : Tendsto (fun k : ℕ ↦ s₂ - s₂ / (k + 2 : ℝ)) atTop (𝓝[Set.Icc 0 L] s₂) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · have h0' : Tendsto (fun k : ℕ ↦ s₂ / (k + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0'
      · have hpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
        have hlt : s₂ / (k + 2 : ℝ) < s₂ :=
          div_lt_self hs₂_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact ⟨by linarith, by linarith [hs₂_mem.1.2, div_pos hs₂_pos hpos]⟩
    have hlim : Tendsto (fun k : ℕ ↦ f (s₂ - s₂ / (k + 2 : ℝ))) atTop (𝓝 (f s₂)) :=
      hcont.tendsto.comp htend
    exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ by
      have hpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hlt : s₂ / (k + 2 : ℝ) < s₂ :=
        div_lt_self hs₂_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact (hs₂_lt_r₂ _ ⟨by linarith, by linarith [div_pos hs₂_pos hpos]⟩).le)
  have hs₂_lt_L : s₂ < L := lt_of_le_of_ne hs₂_mem.1.2 fun h ↦ by
    rw [h] at hfs₂; linarith
  let S₁ : Set ℝ := {t ∈ Set.Icc 0 s₂ | f t ≤ r₁}
  have hS₁_ne : S₁.Nonempty := ⟨0, ⟨le_rfl, hs₂_pos.le⟩, h0.le⟩
  have hS₁_cl : IsClosed S₁ :=
    (hf.mono (Set.Icc_subset_Icc_right hs₂_mem.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS₁_bdd : BddAbove S₁ := ⟨s₂, fun t ht ↦ ht.1.2⟩
  let s₁ : ℝ := sSup S₁
  have hs₁_mem : s₁ ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne hS₁_bdd
  have hs₁_lt_s₂ : s₁ < s₂ := lt_of_le_of_ne hs₁_mem.1.2 fun h ↦ by
    have := hs₁_mem.2; rw [h, hfs₂] at this; linarith
  have hs₁_gt_r₁ : ∀ t ∈ Set.Ioc s₁ s₂, r₁ < f t := fun t ht ↦ by
    by_contra hle
    exact not_lt_of_ge
      (le_csSup hS₁_bdd ⟨⟨hs₁_mem.1.1.trans ht.1.le, ht.2⟩, not_lt.mp hle⟩) ht.1
  have hfs₁ : f s₁ = r₁ := by
    refine le_antisymm hs₁_mem.2 ?_
    have hcont : ContinuousWithinAt f (Set.Icc 0 L) s₁ :=
      hf s₁ ⟨hs₁_mem.1.1, hs₁_mem.1.2.trans hs₂_mem.1.2⟩
    have htend :
        Tendsto (fun k : ℕ ↦ s₁ + (s₂ - s₁) / (k + 2 : ℝ)) atTop (𝓝[Set.Icc 0 L] s₁) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · have h0' : Tendsto (fun k : ℕ ↦ (s₂ - s₁) / (k + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h0'
      · have hpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
        have hlt : (s₂ - s₁) / (k + 2 : ℝ) < s₂ - s₁ :=
          div_lt_self (sub_pos.mpr hs₁_lt_s₂) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact ⟨by linarith [hs₁_mem.1.1, div_pos (sub_pos.mpr hs₁_lt_s₂) hpos],
          by linarith [hs₂_mem.1.2]⟩
    have hlim : Tendsto (fun k : ℕ ↦ f (s₁ + (s₂ - s₁) / (k + 2 : ℝ))) atTop (𝓝 (f s₁)) :=
      hcont.tendsto.comp htend
    exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ by
      have hpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hlt : (s₂ - s₁) / (k + 2 : ℝ) < s₂ - s₁ :=
        div_lt_self (sub_pos.mpr hs₁_lt_s₂) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact (hs₁_gt_r₁ _ ⟨by linarith [div_pos (sub_pos.mpr hs₁_lt_s₂) hpos], by linarith⟩).le)
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun h ↦ by
    rw [← h] at hfs₁; linarith
  refine ⟨s₁, s₂, hs₁_pos, hs₁_lt_s₂, hs₂_lt_L, hfs₁, hfs₂, fun t ht ↦ ?_⟩
  constructor
  · rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact hfs₁.ge
    · exact (hs₁_gt_r₁ t ⟨hlt, ht.2⟩).le
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hfs₂.le
    · exact (hs₂_lt_r₂ t ⟨hs₁_pos.le.trans ht.1, hlt⟩).le

private theorem tetrahedral_edgeRev_vertexOf_ne (d : tetrahedralRibbonGraph.D) :
    tetrahedralRibbonGraph.vertexOf (tetrahedralRibbonGraph.edgeRev d) ≠
      tetrahedralRibbonGraph.vertexOf d := by
  intro h
  have hsc : tetrahedralRibbonGraph.rot.SameCycle d (tetrahedralRibbonGraph.edgeRev d) :=
    (tetrahedralRibbonGraph.vertexOf_eq_vertexOf_iff.mp h).symm
  obtain ⟨k, hk⟩ := hsc
  have hrot3 : tetrahedralRibbonGraph.rot ^ (3 : ℤ) = 1 := by
    ext x; fin_cases x <;> rfl
  have hk_eq : tetrahedralRibbonGraph.rot ^ k = tetrahedralRibbonGraph.rot ^ (k % 3) := by
    have hdiv : k = 3 * (k / 3) + k % 3 := by omega
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, hrot3, one_zpow, one_mul]
  rw [hk_eq] at hk
  have hall : ∀ x : Fin 12,
      tetrahedralRibbonGraph.edgeRev x ≠ x ∧
      tetrahedralRibbonGraph.edgeRev x ≠ tetrahedralRibbonGraph.rot x ∧
      tetrahedralRibbonGraph.edgeRev x ≠
        tetrahedralRibbonGraph.rot (tetrahedralRibbonGraph.rot x) := by
    intro x; fin_cases x <;> refine ⟨?_, ?_, ?_⟩ <;> (intro h; cases h)
  have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  · rw [h0, zpow_zero] at hk; exact (hall d).1 hk.symm
  · rw [h1, zpow_one] at hk; exact (hall d).2.1 hk.symm
  · rw [h2] at hk; exact (hall d).2.2 hk.symm

private theorem edge_congr (D : GluedRibbon) {e₁ e₂ : D.G.Edge} {t₁ t₂ : ℝ}
    {ht₁ : 0 < t₁ ∧ t₁ < D.w e₁} {ht₂ : 0 < t₂ ∧ t₂ < D.w e₂}
    (he : e₁ = e₂) (ht : t₁ = t₂) :
    GluedSurface.edge e₁ t₁ ht₁ = GluedSurface.edge e₂ t₂ ht₂ := by
  subst he; subst ht; rfl

end Helpers

section PositiveLimitEdge

/-- **Non-degeneration of tetrahedral edge lengths**: if `(w n, μ n) → (w₀, μ₀)` with
`w₀ ∉ {0, 1}` and `fourPoleNumerator w₀ μ₀` separable, and
`e n : GluedSurface (tetraGluedRibbon (x n)) ≃ₘ OnePoint ℂ` pulls back
`fourPoleQuadDiff (w n) (μ n)` to `gluedStrebelDiff`, then any limit `x₀ : Fin 3 → ℝ` of
`(x n).1` has strictly positive coordinates. -/
theorem pos_limit_edge_of_tendsto_legendre
    {x : ℕ → openSimplex3} {x₀ : Fin 3 → ℝ}
    (hx : Tendsto (fun n ↦ (x n).1) atTop (𝓝 x₀))
    {w μ : ℕ → ℂ} {w₀ μ₀ : ℂ}
    (hw0 : ∀ n, w n ≠ 0) (hw1 : ∀ n, w n ≠ 1)
    (hw₀0 : w₀ ≠ 0) (hw₀1 : w₀ ≠ 1)
    (hsep : (fourPoleNumerator w₀ μ₀).Separable)
    (hw : Tendsto w atTop (𝓝 w₀)) (hμ : Tendsto μ atTop (𝓝 μ₀))
    (e : ∀ n, GluedSurface (tetraGluedRibbon (x n)) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he : ∀ n, (fourPoleQuadDiff (w n) (μ n)).pullback (e n) =
      gluedStrebelDiff (tetraGluedRibbon (x n))) :
    ∀ i : Fin 3, 0 < x₀ i := by
  classical
  -- Step 1: Extract the 4 distinct roots `R₀` of `fourPoleNumerator w₀ μ₀` avoiding `{0, 1, w₀}`.
  let P₀ : Polynomial ℂ := fourPoleNumerator w₀ μ₀
  let P : ℕ → Polynomial ℂ := fun n ↦ fourPoleNumerator (w n) (μ n)
  let R₀ : Finset ℂ := P₀.roots.toFinset
  have hP₀_ne0 : P₀ ≠ 0 := (monic_fourPoleNumerator w₀ μ₀).ne_zero
  have hR₀_card : R₀.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P₀),
      natDegree_fourPoleNumerator]
  have hR₀_mem : ∀ a : ℂ, a ∈ R₀ ↔ P₀.eval a = 0 := fun a ↦ by
    simp [R₀, Polynomial.mem_roots hP₀_ne0, Polynomial.IsRoot.def]
  have hR₀_avoid : ∀ a ∈ R₀, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ w₀ := by
    intro a ha
    have hev : P₀.eval a = 0 := (hR₀_mem a).mp ha
    have hval : ∀ z : ℂ, P₀.eval z =
        (z - 1) ^ 2 * (z - w₀) ^ 2 + z ^ 2 * (z - w₀) ^ 2 + z ^ 2 * (z - 1) ^ 2 +
          (μ₀ - 2 * z) * z * (z - 1) * (z - w₀) := fun z ↦ by
      simp [P₀, fourPoleNumerator_def]
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun hzw ↦ ?_⟩
    · rw [h0, hval] at hev; simp [pow_eq_zero_iff, hw₀0] at hev
    · rw [h1, hval] at hev; simp [sub_eq_zero, hw₀1.symm] at hev
    · rw [hzw, hval] at hev; simp [hw₀0, sub_eq_zero, hw₀1] at hev
  -- Step 2: Choose separation radius `δ > 0` separating all pairs in `R₀ ∪ {0, 1, w₀}`.
  let S_all : Finset ℂ := R₀ ∪ {0, 1, w₀}
  let pairs : Finset (ℂ × ℂ) := (S_all ×ˢ S_all).filter (fun p ↦ p.1 ≠ p.2)
  have hpairs_ne : pairs.Nonempty := ⟨(0, 1), by simp [pairs, S_all]⟩
  let dmin : ℝ := pairs.inf' hpairs_ne (fun p ↦ ‖p.1 - p.2‖)
  have hdmin_pos : 0 < dmin := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  let δ : ℝ := dmin / 4
  have hδ_pos : 0 < δ := by positivity
  have hsep_pair : ∀ {a b : ℂ}, a ∈ S_all → b ∈ S_all → a ≠ b → 4 * δ ≤ ‖a - b‖ := by
    intro a b ha hb hne
    have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩
    have hle := Finset.inf'_le (f := fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) hmem
    dsimp only [δ, dmin] at hle ⊢; linarith
  -- Step 3: Locally uniform convergence of `P n` to `P₀` on `ℂ`, hence Hurwitz locates each of
  -- the 4 roots of `P n` uniquely inside `ball a (δ / 2)` for `a ∈ R₀`.
  have hP_unif : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n z ↦ (P n).eval z) (fun z ↦ P₀.eval z) atTop K := by
    intro K hK
    have hterm : ∀ (f : ℕ → ℂ) (c : ℂ) (k : ℕ), Tendsto f atTop (𝓝 c) →
        TendstoUniformlyOn (fun n z ↦ f n * z ^ k) (fun z ↦ c * z ^ k) atTop K := by
      intro f c k hf
      obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hBpow : 0 < (max B 1) ^ k := pow_pos (by positivity) k
      filter_upwards [Metric.tendsto_nhds.mp hf (ε / (max B 1) ^ k) (div_pos hε hBpow)]
        with n hn z hz
      rw [dist_eq_norm, ← sub_mul, norm_mul, norm_pow]
      have hzB : ‖z‖ ≤ max B 1 := (mem_closedBall_zero_iff.mp (hB hz)).trans (le_max_left _ _)
      have hpow_le : ‖z‖ ^ k ≤ (max B 1) ^ k := pow_le_pow_left₀ (norm_nonneg z) hzB k
      calc ‖c - f n‖ * ‖z‖ ^ k
          ≤ ‖c - f n‖ * (max B 1) ^ k := mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ < (ε / (max B 1) ^ k) * (max B 1) ^ k := by
            gcongr; rw [← dist_eq_norm, dist_comm]; exact hn
        _ = ε := div_mul_cancel₀ ε hBpow.ne'
    have hpoly_exp : ∀ (w' μ' z : ℂ), (fourPoleNumerator w' μ').eval z =
        (1 : ℂ) * z ^ 4 + (μ' - 2 * w' - 2) * z ^ 3 +
          (2 * w' ^ 2 + 2 * w' + 2 - μ' * w' - μ') * z ^ 2 +
          (w' * (μ' - 2 * w' - 2)) * z ^ 1 + (w' ^ 2) * z ^ 0 := fun w' μ' z ↦ by
      simp only [fourPoleNumerator_def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_ofNat]; ring
    simp_rw [P, P₀, hpoly_exp]
    have hc4 : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
    have hc3 : Tendsto (fun n ↦ μ n - 2 * w n - 2) atTop (𝓝 (μ₀ - 2 * w₀ - 2)) :=
      (hμ.sub (tendsto_const_nhds.mul hw)).sub tendsto_const_nhds
    have hc2 : Tendsto (fun n ↦ 2 * w n ^ 2 + 2 * w n + 2 - μ n * w n - μ n) atTop
        (𝓝 (2 * w₀ ^ 2 + 2 * w₀ + 2 - μ₀ * w₀ - μ₀)) :=
      ((((tendsto_const_nhds.mul (hw.pow 2)).add (tendsto_const_nhds.mul hw)).add
        tendsto_const_nhds).sub (hμ.mul hw)).sub hμ
    have hc1 : Tendsto (fun n ↦ w n * (μ n - 2 * w n - 2)) atTop (𝓝 (w₀ * (μ₀ - 2 * w₀ - 2))) :=
      hw.mul hc3
    have hc0 : Tendsto (fun n ↦ w n ^ 2) atTop (𝓝 (w₀ ^ 2)) := hw.pow 2
    exact ((((hterm _ _ 4 hc4).add (hterm _ _ 3 hc3)).add (hterm _ _ 2 hc2)).add
      (hterm _ _ 1 hc1)).add (hterm _ _ 0 hc0)
  have hP_loc :
      TendstoLocallyUniformlyOn (fun n z ↦ (P n).eval z) (fun z ↦ P₀.eval z) atTop univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr fun K _ hK ↦ hP_unif K hK
  have hroots_loc : ∀ᶠ n in atTop,
      (∀ z : ℂ, (P n).eval z = 0 → ∃ a ∈ R₀, z ∈ Metric.ball a (δ / 2)) ∧
      (∀ a ∈ R₀, ∀ z₁ ∈ Metric.ball a (δ / 2), ∀ z₂ ∈ Metric.ball a (δ / 2),
        (P n).eval z₁ = 0 → (P n).eval z₂ = 0 → z₁ = z₂) := by
    have heach : ∀ a ∈ R₀, ∀ᶠ n in atTop, ∃ z ∈ Metric.ball a (δ / 2), (P n).eval z = 0 := by
      intro a ha
      have hne_top : analyticOrderAt (fun z ↦ P₀.eval z) a ≠ ⊤ := by
        intro htop
        have h0_eq : ∀ᶠ z in 𝓝 a, P₀.eval z = 0 := analyticOrderAt_eq_top.mp htop
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h0_eq
        let seq : ℕ → ℂ := fun m ↦ a + ((ε / (m + 2 : ℝ) : ℝ) : ℂ)
        have hseq_inj : Function.Injective seq := by
          intro m₁ m₂ heq
          have hre := congrArg (fun u : ℂ ↦ (u - a).re) heq
          simp only [seq, add_sub_cancel_left, Complex.ofReal_re] at hre
          have hpos1 : (0 : ℝ) < (m₁ + 2 : ℝ) := by positivity
          have hpos2 : (0 : ℝ) < (m₂ + 2 : ℝ) := by positivity
          have hmul : (m₁ + 2 : ℝ) = (m₂ + 2 : ℝ) := by
            have := (div_eq_div_iff hpos1.ne' hpos2.ne').mp hre
            nlinarith
          exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
        have hinf_roots : {z : ℂ | P₀.eval z = 0}.Infinite := by
          refine (Set.infinite_range_of_injective hseq_inj).mono ?_
          rintro _ ⟨m, rfl⟩
          refine hball ?_
          have hpos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
          have hdist : dist (seq m) a = ε / (m + 2 : ℝ) := by
            rw [dist_eq_norm]
            simp only [seq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (div_pos hε hpos)]
          rw [hdist]
          exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hfin_roots : {z : ℂ | P₀.eval z = 0}.Finite :=
          (P₀.roots.toFinset.finite_toSet).subset fun z (hz : P₀.eval z = 0) ↦ by
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP₀_ne0,
              Polynomial.IsRoot.def]
            exact hz
        exact hinf_roots hfin_roots
      exact hurwitz_exists_root_of_tendstoLocallyUniformlyOn isOpen_univ (mem_univ a)
        (half_pos hδ_pos) (fun n ↦ (P n).differentiable.differentiableOn) hP_loc
        ((hR₀_mem a).mp ha) hne_top
    filter_upwards [(Filter.eventually_all_finset R₀).mpr heach] with n hall
    choose rn hrn_ball hrn_root using fun a (ha : a ∈ R₀) ↦ hall a ha
    have hball_disj : ∀ {a b z : ℂ}, a ∈ R₀ → b ∈ R₀ →
        z ∈ Metric.ball a (δ / 2) → z ∈ Metric.ball b (δ / 2) → a = b := by
      intro a b z ha hb hza hzb
      by_contra hne
      have hdist := hsep_pair (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) hne
      have htri : dist a b < δ / 2 + δ / 2 := by
        calc dist a b ≤ dist a z + dist z b := dist_triangle _ _ _
          _ = dist z a + dist z b := by rw [dist_comm a z]
          _ < δ / 2 + δ / 2 := add_lt_add hza hzb
      rw [dist_eq_norm] at htri; linarith
    let img : Finset ℂ := R₀.attach.image fun a ↦ rn a.1 a.2
    have hinj_rn : ∀ a₁ a₂ : {a // a ∈ R₀}, rn a₁.1 a₁.2 = rn a₂.1 a₂.2 → a₁ = a₂ := by
      intro a₁ a₂ heq
      exact Subtype.ext (hball_disj a₁.2 a₂.2 (hrn_ball a₁.1 a₁.2) (heq ▸ hrn_ball a₂.1 a₂.2))
    have himg_card : img.card = 4 := by
      rw [Finset.card_image_of_injective _ hinj_rn, Finset.card_attach, hR₀_card]
    have himg_sub : img ⊆ (P n).roots.toFinset := by
      intro z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (monic_fourPoleNumerator _ _).ne_zero,
        Polynomial.IsRoot.def]
      exact hrn_root a.1 a.2
    have hcard_le : (P n).roots.toFinset.card ≤ 4 :=
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' (P n)).trans (natDegree_fourPoleNumerator _ _).le)
    have heq_roots : img = (P n).roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by linarith)
    have hroot_eq_rn : ∀ z : ℂ, (P n).eval z = 0 → ∃ a : {a // a ∈ R₀}, rn a.1 a.2 = z := by
      intro z hz
      have hz_mem : z ∈ img := by
        rw [heq_roots, Multiset.mem_toFinset,
          Polynomial.mem_roots (monic_fourPoleNumerator _ _).ne_zero, Polynomial.IsRoot.def]
        exact hz
      obtain ⟨a, _, haz⟩ := Finset.mem_image.mp hz_mem
      exact ⟨a, haz⟩
    refine ⟨fun z hz ↦ ?_, fun a ha z₁ hz₁ z₂ hz₂ hr₁ hr₂ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hroot_eq_rn z hz
      exact ⟨a.1, a.2, hrn_ball a.1 a.2⟩
    · obtain ⟨b₁, hb₁⟩ := hroot_eq_rn z₁ hr₁
      obtain ⟨b₂, hb₂⟩ := hroot_eq_rn z₂ hr₂
      have heq1 : a = b₁.1 := hball_disj ha b₁.2 hz₁ (hb₁ ▸ hrn_ball b₁.1 b₁.2)
      have heq2 : a = b₂.1 := hball_disj ha b₂.2 hz₂ (hb₂ ▸ hrn_ball b₂.1 b₂.2)
      have hb_eq : b₁ = b₂ := Subtype.ext (heq1.symm.trans heq2)
      rw [← hb₁, ← hb₂, hb_eq]
  -- Step 4: Uniform lower bound `‖coeff (fourPoleQuadDiff (w n) (μ n)) affineChart z‖ ≥ c > 0`
  -- on the compact union of closed annuli `K = ⋃ a ∈ R₀, (closedBall a δ \ ball a (δ / 2))`.
  let K : Set ℂ := ⋃ a ∈ R₀, (Metric.closedBall a δ \ Metric.ball a (δ / 2))
  have hK_comp : IsCompact K :=
    R₀.finite_toSet.isCompact_biUnion fun a _ ↦ (isCompact_closedBall a δ).diff Metric.isOpen_ball
  have hK_ne : K.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hR₀_card]; decide : 0 < R₀.card)
    refine ⟨a + ((3 * δ / 4 : ℝ) : ℂ), Set.mem_biUnion ha ⟨?_, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
  have hK_avoid : ∀ z ∈ K,
      δ ≤ ‖z‖ ∧ δ ≤ ‖z - 1‖ ∧ δ ≤ ‖z - w₀‖ ∧ P₀.eval z ≠ 0 := by
    intro z hz
    obtain ⟨a, ha, hcl, hnb⟩ := Set.mem_iUnion₂.mp hz
    have hza : ‖z - a‖ ≤ δ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hcl
    have hza_ge : δ / 2 ≤ ‖z - a‖ := not_lt.mp (by rwa [Metric.mem_ball, dist_eq_norm] at hnb)
    have hdist_S : ∀ b ∈ ({0, 1, w₀} : Finset ℂ), 3 * δ ≤ ‖z - b‖ := fun b hb ↦ by
      have hab_ne : a ≠ b := by
        have hav := hR₀_avoid a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> [exact hav.1; exact hav.2.1; exact hav.2.2]
      have hab := hsep_pair (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb) hab_ne
      have htri : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
        calc ‖a - b‖ = ‖(a - z) + (z - b)‖ := by ring_nf
          _ ≤ ‖a - z‖ + ‖z - b‖ := norm_add_le _ _
          _ = ‖z - a‖ + ‖z - b‖ := by rw [norm_sub_rev]
      linarith
    refine ⟨by simpa using (by linarith [hdist_S 0 (by simp)] : δ ≤ ‖z - 0‖),
      by linarith [hdist_S 1 (by simp)], by linarith [hdist_S w₀ (by simp)], ?_⟩
    intro h0
    have hzR : z ∈ R₀ := (hR₀_mem z).mpr h0
    by_cases hza_eq : z = a
    · rw [hza_eq, sub_self, norm_zero] at hza_ge; linarith
    · have := hsep_pair (Finset.mem_union_left _ hzR) (Finset.mem_union_left _ ha) hza_eq
      linarith
  let g₀ : ℂ → ℝ := fun z ↦ ‖(fourPoleQuadDiff w₀ μ₀).coeff affineChart z‖
  have hg₀_cont : ContinuousOn g₀ K := by
    refine ContinuousOn.norm ?_
    intro z hz
    have hav := hK_avoid z hz
    have hden_ne : z ^ 2 * (z - 1) ^ 2 * (z - w₀) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (norm_pos_iff.mp (hδ_pos.trans_le hav.1)))
        (pow_ne_zero 2 (norm_pos_iff.mp (hδ_pos.trans_le hav.2.1))))
        (pow_ne_zero 2 (norm_pos_iff.mp (hδ_pos.trans_le hav.2.2.1)))
    have heq : (fourPoleQuadDiff w₀ μ₀).coeff affineChart =
        fun u ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) * P₀.eval u /
          (u ^ 2 * (u - 1) ^ 2 * (u - w₀) ^ 2) :=
      funext fun u ↦ coeff_fourPoleQuadDiff_affineChart w₀ μ₀ u
    rw [heq]
    exact ((continuousAt_const.mul P₀.continuous.continuousAt).div
      (((continuousAt_id.pow 2).mul ((continuousAt_id.sub continuousAt_const).pow 2)).mul
        ((continuousAt_id.sub continuousAt_const).pow 2)) hden_ne).continuousWithinAt
  obtain ⟨zmin, hzmin_K, hzmin_min⟩ := hK_comp.exists_isMinOn hK_ne hg₀_cont
  let c : ℝ := g₀ zmin / 2
  have hg₀_pos : 0 < g₀ zmin := by
    have hav := hK_avoid zmin hzmin_K
    dsimp only [g₀]
    rw [coeff_fourPoleQuadDiff_affineChart, norm_div, norm_mul, norm_neg]
    refine div_pos (mul_pos ?_ (norm_pos_iff.mpr hav.2.2.2)) ?_
    · rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      positivity
    · rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      exact mul_pos (mul_pos (pow_pos (hδ_pos.trans_le hav.1) 2)
        (pow_pos (hδ_pos.trans_le hav.2.1) 2)) (pow_pos (hδ_pos.trans_le hav.2.2.1) 2)
  have hc_pos : 0 < c := half_pos hg₀_pos
  have hcoeff_lb : ∀ᶠ n in atTop,
      ∀ z ∈ K, c ≤ ‖(fourPoleQuadDiff (w n) (μ n)).coeff affineChart z‖ := by
    have hden_unif : TendstoUniformlyOn
        (fun n z ↦ z ^ 2 * (z - 1) ^ 2 * (z - w n) ^ 2)
        (fun z ↦ z ^ 2 * (z - 1) ^ 2 * (z - w₀) ^ 2) atTop K := by
      obtain ⟨B, hB⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
      let B' := max B 1
      have hB'_pos : 0 < B' := by positivity
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hM_pos : 0 < B' ^ 2 * (B' + 1) ^ 2 * (2 * B' + 2 * ‖w₀‖ + 1) := by positivity
      filter_upwards [Metric.tendsto_nhds.mp hw (min 1 (ε / (B' ^ 2 * (B' + 1) ^ 2 *
        (2 * B' + 2 * ‖w₀‖ + 1)))) (lt_min one_pos (div_pos hε hM_pos))] with n hn z hz
      have hzw_lt1 : ‖w n - w₀‖ < 1 := by
        rw [← dist_eq_norm]; exact hn.trans_le (min_le_left _ _)
      have hzw_lt : ‖w n - w₀‖ < ε / (B' ^ 2 * (B' + 1) ^ 2 * (2 * B' + 2 * ‖w₀‖ + 1)) := by
        rw [← dist_eq_norm]; exact hn.trans_le (min_le_right _ _)
      have hzB : ‖z‖ ≤ B' := (mem_closedBall_zero_iff.mp (hB hz)).trans (le_max_left _ _)
      have hz1 : ‖z - 1‖ ≤ B' + 1 := (norm_sub_le z 1).trans (by rw [norm_one]; linarith)
      have hfact : z ^ 2 * (z - 1) ^ 2 * (z - w₀) ^ 2 - z ^ 2 * (z - 1) ^ 2 * (z - w n) ^ 2 =
          z ^ 2 * (z - 1) ^ 2 * ((2 * z - w₀ - w n) * (w n - w₀)) := by ring
      rw [dist_eq_norm, hfact, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have hmid : ‖2 * z - w₀ - w n‖ ≤ 2 * B' + 2 * ‖w₀‖ + 1 := by
        have hwn : ‖w n‖ ≤ ‖w₀‖ + 1 := by have := norm_sub_norm_le (w n) w₀; linarith
        calc ‖2 * z - w₀ - w n‖ ≤ ‖2 * z - w₀‖ + ‖w n‖ := norm_sub_le _ _
          _ ≤ ‖2 * z‖ + ‖w₀‖ + ‖w n‖ := by linarith [norm_sub_le (2 * z) w₀]
          _ = 2 * ‖z‖ + ‖w₀‖ + ‖w n‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * B' + 2 * ‖w₀‖ + 1 := by linarith
      calc ‖z‖ ^ 2 * ‖z - 1‖ ^ 2 * (‖2 * z - w₀ - w n‖ * ‖w n - w₀‖)
          ≤ B' ^ 2 * (B' + 1) ^ 2 * ((2 * B' + 2 * ‖w₀‖ + 1) * ‖w n - w₀‖) := by gcongr
        _ = (B' ^ 2 * (B' + 1) ^ 2 * (2 * B' + 2 * ‖w₀‖ + 1)) * ‖w n - w₀‖ := by ring
        _ < (B' ^ 2 * (B' + 1) ^ 2 * (2 * B' + 2 * ‖w₀‖ + 1)) *
              (ε / (B' ^ 2 * (B' + 1) ^ 2 * (2 * B' + 2 * ‖w₀‖ + 1))) := by gcongr
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    have hcoeff_unif : TendstoUniformlyOn
        (fun n z ↦ (fourPoleQuadDiff (w n) (μ n)).coeff affineChart z)
        (fun z ↦ (fourPoleQuadDiff w₀ μ₀).coeff affineChart z) atTop K := by
      have hK_den_lb : ∀ z ∈ K, δ ^ 6 ≤ ‖z ^ 2 * (z - 1) ^ 2 * (z - w₀) ^ 2‖ := fun z hz ↦ by
        have hav := hK_avoid z hz
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
        calc δ ^ 6 = δ ^ 2 * δ ^ 2 * δ ^ 2 := by ring
          _ ≤ ‖z‖ ^ 2 * ‖z - 1‖ ^ 2 * ‖z - w₀‖ ^ 2 := by
              gcongr
              · exact hav.1
              · exact hav.2.1
              · exact hav.2.2.1
      obtain ⟨M_P, hM_P⟩ :=
        (hK_comp.image P₀.continuous).isBounded.subset_closedBall (0 : ℂ)
      let M_P' := max M_P 1
      have hM_P'_pos : 0 < M_P' := by positivity
      have hP_bd : ∀ z ∈ K, ‖P₀.eval z‖ ≤ M_P' := fun z hz ↦
        (mem_closedBall_zero_iff.mp (hM_P ⟨z, hz, rfl⟩)).trans (le_max_left _ _)
      let κ : ℝ := 1 / (4 * Real.pi ^ 2)
      have hκ_pos : 0 < κ := by positivity
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hδ6 : 0 < δ ^ 6 := pow_pos hδ_pos 6
      have hden_ev := Metric.tendstoUniformlyOn_iff.mp hden_unif (δ ^ 6 / 2) (half_pos hδ6)
      have hnum_ev := Metric.tendstoUniformlyOn_iff.mp (hP_unif K hK_comp)
        (ε * (δ ^ 6 / 2) / (2 * κ)) (by positivity)
      have hden_ev2 := Metric.tendstoUniformlyOn_iff.mp hden_unif
        (ε * (δ ^ 6 * (δ ^ 6 / 2)) / (2 * κ * M_P')) (by positivity)
      filter_upwards [hden_ev, hnum_ev, hden_ev2] with n hd1 hnum hd2 z hz
      rw [dist_eq_norm, coeff_fourPoleQuadDiff_affineChart, coeff_fourPoleQuadDiff_affineChart]
      set d₀ := z ^ 2 * (z - 1) ^ 2 * (z - w₀) ^ 2
      set dn := z ^ 2 * (z - 1) ^ 2 * (z - w n) ^ 2
      have hd₀_ge : δ ^ 6 ≤ ‖d₀‖ := hK_den_lb z hz
      have hdn_ge : δ ^ 6 / 2 ≤ ‖dn‖ := by
        have hlt : ‖d₀ - dn‖ < δ ^ 6 / 2 := by rw [← dist_eq_norm]; exact hd1 z hz
        have := norm_sub_norm_le d₀ dn; linarith
      have hd₀_ne : d₀ ≠ 0 := norm_pos_iff.mp (hδ6.trans_le hd₀_ge)
      have hdn_ne : dn ≠ 0 := norm_pos_iff.mp ((half_pos hδ6).trans_le hdn_ge)
      have hκ_norm : ‖-(1 / (4 * (Real.pi : ℂ) ^ 2))‖ = κ := by
        rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hsplit : -(1 / (4 * (Real.pi : ℂ) ^ 2)) * P₀.eval z / d₀ -
          -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (P n).eval z / dn =
          -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
            ((P₀.eval z - (P n).eval z) / dn + P₀.eval z * (dn - d₀) / (d₀ * dn)) := by
        field_simp [hd₀_ne, hdn_ne]; ring
      rw [hsplit, norm_mul, hκ_norm]
      have hterm1 : κ * ‖(P₀.eval z - (P n).eval z) / dn‖ < ε / 2 := by
        rw [norm_div]
        have h1 : ‖P₀.eval z - (P n).eval z‖ < ε * (δ ^ 6 / 2) / (2 * κ) := by
          rw [← dist_eq_norm]; exact hnum z hz
        calc κ * (‖P₀.eval z - (P n).eval z‖ / ‖dn‖)
            ≤ κ * (‖P₀.eval z - (P n).eval z‖ / (δ ^ 6 / 2)) := by gcongr
          _ < κ * ((ε * (δ ^ 6 / 2) / (2 * κ)) / (δ ^ 6 / 2)) := by gcongr
          _ = ε / 2 := by field_simp [hκ_pos.ne', (half_pos hδ6).ne']
      have hterm2 : κ * ‖P₀.eval z * (dn - d₀) / (d₀ * dn)‖ < ε / 2 := by
        rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
        have h2 : ‖d₀ - dn‖ < ε * (δ ^ 6 * (δ ^ 6 / 2)) / (2 * κ * M_P') := by
          rw [← dist_eq_norm]; exact hd2 z hz
        have hden_prod : δ ^ 6 * (δ ^ 6 / 2) ≤ ‖d₀‖ * ‖dn‖ :=
          mul_le_mul hd₀_ge hdn_ge (half_pos hδ6).le (norm_nonneg _)
        calc κ * (‖P₀.eval z‖ * ‖d₀ - dn‖ / (‖d₀‖ * ‖dn‖))
            ≤ κ * (M_P' * ‖d₀ - dn‖ / (δ ^ 6 * (δ ^ 6 / 2))) := by
              gcongr; exact hP_bd z hz
          _ < κ * (M_P' * (ε * (δ ^ 6 * (δ ^ 6 / 2)) / (2 * κ * M_P')) /
                (δ ^ 6 * (δ ^ 6 / 2))) := by gcongr
          _ = ε / 2 := by field_simp [hκ_pos.ne', hM_P'_pos.ne', hδ6.ne']
      calc κ * ‖(P₀.eval z - (P n).eval z) / dn + P₀.eval z * (dn - d₀) / (d₀ * dn)‖
          ≤ κ * (‖(P₀.eval z - (P n).eval z) / dn‖ +
              ‖P₀.eval z * (dn - d₀) / (d₀ * dn)‖) := by gcongr; exact norm_add_le _ _
        _ = κ * ‖(P₀.eval z - (P n).eval z) / dn‖ +
              κ * ‖P₀.eval z * (dn - d₀) / (d₀ * dn)‖ := mul_add _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
        _ = ε := add_halves ε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcoeff_unif c hc_pos] with n hn z hz
    have hge_min : g₀ zmin ≤ g₀ z := hzmin_min hz
    have hdiff : ‖(fourPoleQuadDiff w₀ μ₀).coeff affineChart z -
        (fourPoleQuadDiff (w n) (μ n)).coeff affineChart z‖ < c := by
      rw [← dist_eq_norm]; exact hn z hz
    have htri := norm_sub_norm_le ((fourPoleQuadDiff w₀ μ₀).coeff affineChart z)
      ((fourPoleQuadDiff (w n) (μ n)).coeff affineChart z)
    dsimp only [g₀, c] at hge_min hdiff htri ⊢
    linarith
  -- Step 5: For each `i : Fin 3`, integrate along the edge of class `i` to prove
  -- `(δ / 2) * √c ≤ (x n).1 i`.
  intro i
  let d_i : Fin 12 := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 2
  let ed : tetrahedralRibbonGraph.Edge := tetrahedralRibbonGraph.edgeOf d_i
  have hw_ed : ∀ n, (tetraGluedRibbon (x n)).w ed = (x n).1 i := fun n ↦ by
    change openSimplex3Weight (x n) (tetrahedralRibbonGraph.edgeOf d_i) = (x n).1 i
    rw [openSimplex3Weight_def, tetrahedralWeight_edgeOf]
    fin_cases i <;> rfl
  have htriv : ∀ v : tetrahedralRibbonGraph.Vertex, tetrahedralRibbonGraph.vertexDegree v = 3 :=
    tetrahedralRibbonGraph.isTrivalent_iff.mp isTrivalent_tetrahedralRibbonGraph
  have hlower : ∀ᶠ n in atTop, (δ / 2) * Real.sqrt c ≤ (x n).1 i := by
    filter_upwards [hroots_loc, hcoeff_lb] with n hroots hclb
    let Dn := tetraGluedRibbon (x n)
    let L := Dn.w ed
    have hL_pos : 0 < L := Dn.w_pos ed
    have hL_eq : L = (x n).1 i := hw_ed n
    let d := Dn.edgeCanonDart ed
    let v₁ := tetrahedralRibbonGraph.vertexOf d
    let v₂ := tetrahedralRibbonGraph.vertexOf (tetrahedralRibbonGraph.edgeRev d)
    have hv_ne : v₁ ≠ v₂ := (tetrahedral_edgeRev_vertexOf_ne d).symm
    have hv_root : ∀ v : tetrahedralRibbonGraph.Vertex,
        e n (GluedSurface.vertex v) ≠ (∞ : OnePoint ℂ) ∧
        (P n).eval (affineChart (e n (GluedSurface.vertex v))) = 0 := by
      intro v
      have hne_pole : e n (GluedSurface.vertex v) ∉ fourPoleSet (w n) := fun hp ↦ by
        have hmem := (poles_iff_pullback_fourPole Dn (hw0 n) (hw1 n) (e n) (he n) _).mp hp
        obtain ⟨f, hf⟩ := (GluedSurface.mem_polesFinset_iff Dn).mp hmem
        cases hf
      have hne_inf : e n (GluedSurface.vertex v) ≠ (∞ : OnePoint ℂ) :=
        fun h ↦ hne_pole (by rw [h]; simp)
      refine ⟨hne_inf, ?_⟩
      set u := affineChart (e n (GluedSurface.vertex v))
      have hu_coe : (u : OnePoint ℂ) = e n (GluedSurface.vertex v) := by
        rw [← OnePoint.affineChart_symm_apply,
          affineChart.left_inv (mem_affineChart_source_iff.mpr hne_inf)]
      have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e n) := (e n).contMDiff.mdifferentiable (by simp)
      have he_ev : ∀ᶠ y in 𝓝 (GluedSurface.vertex v : GluedSurface Dn),
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n) y := Eventually.of_forall he_md
      have hm : localMultiplicity (e n) (GluedSurface.vertex v) = 1 :=
        (localMultiplicity_eq_one_iff he_ev).mpr ⟨univ, univ_mem, (e n).injective.injOn⟩
      have hnc : ¬ EventuallyConst (e n) (𝓝 (GluedSurface.vertex v)) :=
        (localMultiplicity_pos_iff he_ev).mp (by rw [hm]; exact Nat.one_pos)
      have hord_v : (gluedStrebelDiff Dn).order (GluedSurface.vertex v) = (1 : ℤ) := by
        rw [GluedSurface.order_gluedStrebelDiff_vertex Dn v]
        have hdeg : Dn.G.vertexDegree v = 3 := htriv v
        rw [hdeg]; rfl
      have hord_pb := QuadraticDifferential.order_pullback
        (q := fourPoleQuadDiff (w n) (μ n))
        (meromorphicAt_fourPoleQuadDiff (w n) (μ n) _) he_ev hnc
      rw [he n, hm, hord_v] at hord_pb
      simp only [one_nsmul, Nat.cast_one, mul_one, sub_self, WithTop.coe_zero, add_zero] at hord_pb
      rw [← hu_coe,
        order_fourPoleQuadDiff_coe_of_notMem (w n) (μ n) (hu_coe.symm ▸ hne_pole)] at hord_pb
      have hmult : (P n).rootMultiplicity u = 1 := by
        have h1 : (1 : ℤ) = ((P n).rootMultiplicity u : ℤ) := WithTop.coe_injective hord_pb
        omega
      exact (Polynomial.rootMultiplicity_pos (monic_fourPoleNumerator _ _).ne_zero).mp
        (hmult ▸ Nat.one_pos)
    let u₁ := affineChart (e n (GluedSurface.vertex v₁))
    let u₂ := affineChart (e n (GluedSurface.vertex v₂))
    obtain ⟨a₁, ha₁_R, hu₁_ball⟩ := hroots.1 u₁ (hv_root v₁).2
    obtain ⟨a₂, ha₂_R, hu₂_ball⟩ := hroots.1 u₂ (hv_root v₂).2
    have hu_ne : u₁ ≠ u₂ := fun hEq ↦ by
      have h1 := congrArg affineChart.symm hEq
      rw [affineChart.left_inv (mem_affineChart_source_iff.mpr (hv_root v₁).1),
        affineChart.left_inv (mem_affineChart_source_iff.mpr (hv_root v₂).1)] at h1
      exact hv_ne (GluedSurface.vertex.inj ((e n).injective h1))
    have ha_ne : a₁ ≠ a₂ := fun h ↦
      hu_ne (hroots.2 a₁ ha₁_R u₁ hu₁_ball u₂ (h ▸ hu₂_ball) (hv_root v₁).2 (hv_root v₂).2)
    -- Define the closed edge curve `Γ : [0, L] → GluedSurface Dn` from `v₁` to `v₂`.
    let Γ : ℝ → GluedSurface Dn := fun t ↦
      if ht : 0 < t ∧ t < L then GluedSurface.edge ed t ht
      else if t ≤ 0 then GluedSurface.vertex v₁
      else GluedSurface.vertex v₂
    have hΓ_0 : Γ 0 = GluedSurface.vertex v₁ := by
      simp [Γ]
    have hΓ_L : Γ L = GluedSurface.vertex v₂ := by
      have h2 : ¬ (L ≤ 0) := not_le.mpr hL_pos
      simp [Γ, h2]
    have hΓ_edge : ∀ {t : ℝ} (ht : 0 < t ∧ t < L),
        Γ t = (gluedChart Dn (.edge ed)).symm (t : ℂ) := by
      intro t ht
      have ht_dom : (t : ℂ) ∈ chartDom Dn (.edge ed) := by
        change 0 < (t : ℂ).re ∧ (t : ℂ).re < L
        simpa using ht
      simp only [Γ, ht]
      rw [GluedSurface.gluedChart_symm_apply Dn (.edge ed) ht_dom,
        GluedSurface.gluedEmbed_edge,
        GluedSurface.edgeEmbed_of_im_zero Dn ed ⟨(t : ℂ), ht_dom⟩ (Complex.ofReal_im t)]
      rfl
    have hΓ_no_inf : ∀ t ∈ Set.Icc 0 L, e n (Γ t) ≠ (∞ : OnePoint ℂ) := by
      intro t _ hinf
      have hmem := (poles_iff_pullback_fourPole Dn (hw0 n) (hw1 n) (e n) (he n) (Γ t)).mp
        (by rw [hinf]; simp)
      obtain ⟨f, hf⟩ := (GluedSurface.mem_polesFinset_iff Dn).mp hmem
      dsimp only [Γ] at hf
      split_ifs at hf <;> cases hf
    have hΓ_cont : ContinuousOn Γ (Set.Icc 0 L) := by
      intro t ht
      have hρ_pos : 0 < Dn.flatRad := Dn.flatRad_pos
      have hρ_lt : Dn.flatRad < L := by linarith [Dn.four_mul_flatRad_le ed]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · -- Continuity at `t = 0` via the vertex chart at `v₁`.
        obtain ⟨j, hj, _⟩ := Dn.existsUnique_vertDart d
        let k := tetrahedralRibbonGraph.vertexDegree v₁
        let phase : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ))
        let φ : ℝ → ℂ := fun s ↦ ((s ^ ((2 : ℝ) / (k : ℝ)) : ℝ) : ℂ) * phase
        have hφ_cont : Continuous φ := by
          have hk_pos : (0 : ℝ) < (2 : ℝ) / (k : ℝ) := by rw [show k = 3 from htriv v₁]; positivity
          exact (Complex.continuous_ofReal.comp
            (Real.continuous_rpow_const hk_pos.le)).mul continuous_const
        have hφ_0 : φ 0 = 0 := by
          have hk_ne : (2 : ℝ) / (k : ℝ) ≠ 0 := by rw [show k = 3 from htriv v₁]; positivity
          simp [φ, Real.zero_rpow hk_ne]
        have h0_tgt : φ 0 ∈ (gluedChart Dn (.vert v₁)).target := by
          rw [hφ_0, GluedSurface.gluedChart_vert_target]
          exact Metric.mem_ball_self (Dn.vertRad_pos v₁)
        have hcomp_cont : ContinuousAt (fun s ↦ (gluedChart Dn (.vert v₁)).symm (φ s)) 0 :=
          ((gluedChart Dn (.vert v₁)).continuousOn_symm.continuousAt
            ((gluedChart Dn (.vert v₁)).open_target.mem_nhds h0_tgt)).comp hφ_cont.continuousAt
        have hev_nhds : Set.Ico 0 Dn.flatRad ∈ 𝓝[Set.Icc 0 L] 0 := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Set.Iio Dn.flatRad, Iio_mem_nhds hρ_pos, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1⟩⟩
        refine hcomp_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hev_nhds] with s hs
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · rw [hΓ_0, hφ_0, GluedSurface.gluedChart_symm_apply Dn (.vert v₁)
              (Metric.mem_ball_self (Dn.vertRad_pos v₁)), GluedSurface.gluedEmbed_vert,
              GluedSurface.vertEmbed_zero]
          · have hφ_eq : φ s = sectorCoord k j (s : ℂ) := (sectorCoord_ofReal_pos j hs0).symm
            have hφ_dom : φ s ∈ chartDom Dn (.vert v₁) := by
              rw [hφ_eq, GluedSurface.mem_chartDom_vert, mem_ball_zero_iff,
                norm_sectorCoord_of_slitPlane j
                  (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hs0))),
                Complex.norm_real, Real.norm_of_nonneg hs0.le, GluedSurface.vertRad_eq]
              have hdeg : Dn.G.vertexDegree v₁ = 3 := htriv v₁
              exact Real.rpow_lt_rpow hs0.le hs.2 (by rw [hdeg]; positivity)
            rw [GluedSurface.gluedChart_symm_apply Dn (.vert v₁) hφ_dom,
              GluedSurface.gluedEmbed_vert]
            have hsub : (⟨φ s, hφ_dom⟩ : chartDom Dn (.vert v₁)) =
                ⟨sectorCoord k j (s : ℂ), hφ_eq ▸ hφ_dom⟩ := Subtype.ext hφ_eq
            have hs_edge : 0 < s ∧ s < L := ⟨hs0, hs.2.trans hρ_lt⟩
            rw [hsub, GluedSurface.vertEmbed_ray Dn v₁ j ⟨hs0, hs.2⟩ (hφ_eq ▸ hφ_dom), hj,
              GluedSurface.dartEdgePoint_of_eq Dn (by rw [Dn.edgeOf_edgeCanonDart])]
            simp only [Γ, hs_edge]
            exact (edge_congr Dn (Dn.edgeOf_edgeCanonDart ed) rfl).symm
        · rw [hΓ_0, hφ_0, GluedSurface.gluedChart_symm_apply Dn (.vert v₁)
            (Metric.mem_ball_self (Dn.vertRad_pos v₁)), GluedSurface.gluedEmbed_vert,
            GluedSurface.vertEmbed_zero]
      · rcases eq_or_lt_of_le ht.2 with rfl | htL
        · -- Continuity at `t = L` via the vertex chart at `v₂`.
          let d' := tetrahedralRibbonGraph.edgeRev d
          obtain ⟨j, hj, _⟩ := Dn.existsUnique_vertDart d'
          let k := tetrahedralRibbonGraph.vertexDegree v₂
          let phase : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ))
          let φ : ℝ → ℂ := fun s ↦ (((L - s) ^ ((2 : ℝ) / (k : ℝ)) : ℝ) : ℂ) * phase
          have hφ_cont : Continuous φ := by
            have hk_pos : (0 : ℝ) < (2 : ℝ) / (k : ℝ) := by
              rw [show k = 3 from htriv v₂]; positivity
            exact (Complex.continuous_ofReal.comp
              ((Real.continuous_rpow_const hk_pos.le).comp
                (continuous_const.sub continuous_id))).mul continuous_const
          have hφ_L : φ L = 0 := by
            have hk_ne : (2 : ℝ) / (k : ℝ) ≠ 0 := by rw [show k = 3 from htriv v₂]; positivity
            simp [φ, Real.zero_rpow hk_ne]
          have hL_tgt : φ L ∈ (gluedChart Dn (.vert v₂)).target := by
            rw [hφ_L, GluedSurface.gluedChart_vert_target]
            exact Metric.mem_ball_self (Dn.vertRad_pos v₂)
          have hcomp_cont : ContinuousAt (fun s ↦ (gluedChart Dn (.vert v₂)).symm (φ s)) L :=
            ((gluedChart Dn (.vert v₂)).continuousOn_symm.continuousAt
              ((gluedChart Dn (.vert v₂)).open_target.mem_nhds hL_tgt)).comp hφ_cont.continuousAt
          have hev_nhds : Set.Ioc (L - Dn.flatRad) L ∈ 𝓝[Set.Icc 0 L] L := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Set.Ioi (L - Dn.flatRad), Ioi_mem_nhds (by linarith),
              fun s ⟨hs1, hs2⟩ ↦ ⟨hs1, hs2.2⟩⟩
          have hd'_ed : tetrahedralRibbonGraph.edgeOf d' = ed := by
            rw [tetrahedralRibbonGraph.edgeOf_edgeRev, Dn.edgeOf_edgeCanonDart]
          have hd'_ne : d' ≠ Dn.edgeCanonDart (tetrahedralRibbonGraph.edgeOf d') := by
            rw [hd'_ed]; exact tetrahedralRibbonGraph.edgeRev_ne d
          refine hcomp_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [hev_nhds] with s hs
            rcases eq_or_lt_of_le hs.2 with rfl | hsL
            · rw [hΓ_L, hφ_L, GluedSurface.gluedChart_symm_apply Dn (.vert v₂)
                (Metric.mem_ball_self (Dn.vertRad_pos v₂)), GluedSurface.gluedEmbed_vert,
                GluedSurface.vertEmbed_zero]
            · have hrs_pos : 0 < L - s := sub_pos.mpr hsL
              have hrs_lt : L - s < Dn.flatRad := by linarith [hs.1]
              have hφ_eq : φ s = sectorCoord k j ((L - s : ℝ) : ℂ) :=
                (sectorCoord_ofReal_pos j hrs_pos).symm
              have hφ_dom : φ s ∈ chartDom Dn (.vert v₂) := by
                rw [hφ_eq, GluedSurface.mem_chartDom_vert, mem_ball_zero_iff,
                  norm_sectorCoord_of_slitPlane j
                    (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hrs_pos))),
                  Complex.norm_real, Real.norm_of_nonneg hrs_pos.le, GluedSurface.vertRad_eq]
                have hdeg : Dn.G.vertexDegree v₂ = 3 := htriv v₂
                exact Real.rpow_lt_rpow hrs_pos.le hrs_lt (by rw [hdeg]; positivity)
              rw [GluedSurface.gluedChart_symm_apply Dn (.vert v₂) hφ_dom,
                GluedSurface.gluedEmbed_vert]
              have hsub : (⟨φ s, hφ_dom⟩ : chartDom Dn (.vert v₂)) =
                  ⟨sectorCoord k j ((L - s : ℝ) : ℂ), hφ_eq ▸ hφ_dom⟩ := Subtype.ext hφ_eq
              have hs_edge : 0 < s ∧ s < L := ⟨by linarith [hs.1, hρ_lt], hsL⟩
              rw [hsub, GluedSurface.vertEmbed_ray Dn v₂ j ⟨hrs_pos, hrs_lt⟩ (hφ_eq ▸ hφ_dom), hj,
                GluedSurface.dartEdgePoint_of_ne Dn hd'_ne]
              simp only [Γ, hs_edge]
              exact (edge_congr Dn hd'_ed (by rw [hd'_ed]; dsimp only [L]; ring)).symm
          · rw [hΓ_L, hφ_L, GluedSurface.gluedChart_symm_apply Dn (.vert v₂)
              (Metric.mem_ball_self (Dn.vertRad_pos v₂)), GluedSurface.gluedEmbed_vert,
              GluedSurface.vertEmbed_zero]
        · -- Continuity on the interior `(0, L)` via the edge chart.
          have ht_tgt : (t : ℂ) ∈ (gluedChart Dn (.edge ed)).target := by
            rw [GluedSurface.gluedChart_target]
            change 0 < (t : ℂ).re ∧ (t : ℂ).re < L; simpa using ⟨ht0, htL⟩
          have hcont_at : ContinuousAt (fun s : ℝ ↦ (gluedChart Dn (.edge ed)).symm (s : ℂ)) t :=
            ((gluedChart Dn (.edge ed)).continuousOn_symm.continuousAt
              ((gluedChart Dn (.edge ed)).open_target.mem_nhds ht_tgt)).comp
              Complex.continuous_ofReal.continuousAt
          have hev_nhds : Set.Ioo 0 L ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht0, htL⟩
          exact (hcont_at.congr (Filter.Eventually.mono hev_nhds fun s hs ↦
            (hΓ_edge hs).symm)).continuousWithinAt
    -- Project to `ℂ` via `affineChart` and find an annulus crossing `[s₁, s₂] ⊆ (0, L)`.
    let γ : ℝ → ℂ := fun t ↦ affineChart (e n (Γ t))
    have hγ_cont : ContinuousOn γ (Set.Icc 0 L) := fun t ht ↦
      ((affineChart.continuousOn.continuousAt
        (affineChart.open_source.mem_nhds (mem_affineChart_source_iff.mpr (hΓ_no_inf t ht)))).comp
        ((e n).continuous.continuousAt)).comp_continuousWithinAt (hΓ_cont t ht)
    let f_dist : ℝ → ℝ := fun t ↦ ‖γ t - a₁‖
    have hf_cont : ContinuousOn f_dist (Set.Icc 0 L) :=
      (hγ_cont.sub continuousOn_const).norm
    have hf0 : f_dist 0 < δ / 2 := by
      dsimp only [f_dist, γ]; rw [hΓ_0]; exact mem_ball_iff_norm.mp hu₁_ball
    have hfL : δ < f_dist L := by
      dsimp only [f_dist, γ]; rw [hΓ_L]
      have h12 : 4 * δ ≤ ‖a₁ - a₂‖ :=
        hsep_pair (Finset.mem_union_left _ ha₁_R) (Finset.mem_union_left _ ha₂_R) ha_ne
      have hu2 : ‖u₂ - a₂‖ < δ / 2 := mem_ball_iff_norm.mp hu₂_ball
      have htri : ‖a₁ - a₂‖ ≤ ‖u₂ - a₁‖ + ‖u₂ - a₂‖ := by
        calc ‖a₁ - a₂‖ = ‖(a₁ - u₂) + (u₂ - a₂)‖ := by ring_nf
          _ ≤ ‖a₁ - u₂‖ + ‖u₂ - a₂‖ := norm_add_le _ _
          _ = ‖u₂ - a₁‖ + ‖u₂ - a₂‖ := by rw [norm_sub_rev]
      linarith
    obtain ⟨s₁, s₂, hs₁_pos, hs₁_lt_s₂, hs₂_lt_L, hfs₁, hfs₂, hcross⟩ :=
      exists_crossing_Icc hL_pos (by linarith : δ / 2 < δ) hf_cont hf0 hfL
    have hdist_ge : δ / 2 ≤ ‖γ s₂ - γ s₁‖ := by
      have htri : ‖γ s₂ - a₁‖ ≤ ‖γ s₂ - γ s₁‖ + ‖γ s₁ - a₁‖ := by
        calc ‖γ s₂ - a₁‖ = ‖(γ s₂ - γ s₁) + (γ s₁ - a₁)‖ := by ring_nf
          _ ≤ ‖γ s₂ - γ s₁‖ + ‖γ s₁ - a₁‖ := norm_add_le _ _
      dsimp only [f_dist] at hfs₁ hfs₂
      linarith
    -- On `[s₁, s₂] ⊆ (0, L)`, `γ` is differentiable with `‖γ'(t)‖ ≤ 1 / √c`.
    let ψ : ℂ → ℂ := fun ζ ↦ affineChart (e n ((gluedChart Dn (.edge ed)).symm ζ))
    have hderiv_le : ∀ t ∈ Set.Icc s₁ s₂,
        HasDerivWithinAt γ (deriv ψ (t : ℂ)) (Set.Icc s₁ s₂) t ∧
        ‖deriv ψ (t : ℂ)‖ ≤ 1 / Real.sqrt c := by
      intro t ht
      have ht_ioo : 0 < t ∧ t < L := ⟨hs₁_pos.trans_le ht.1, ht.2.trans_lt hs₂_lt_L⟩
      have ht_icc : t ∈ Set.Icc 0 L := ⟨ht_ioo.1.le, ht_ioo.2.le⟩
      have ht_dom : (t : ℂ) ∈ chartDom Dn (.edge ed) := by
        change 0 < (t : ℂ).re ∧ (t : ℂ).re < L; simpa using ht_ioo
      have ht_tgt : (t : ℂ) ∈ (gluedChart Dn (.edge ed)).target := by
        rw [GluedSurface.gluedChart_target]; exact ht_dom
      have hne_inf : e n ((gluedChart Dn (.edge ed)).symm (t : ℂ)) ≠ (∞ : OnePoint ℂ) := by
        rw [← hΓ_edge ht_ioo]; exact hΓ_no_inf t ht_icc
      have hψ_diff : DifferentiableAt ℂ ψ (t : ℂ) := by
        have h1 := mdifferentiableAt_symm_of_mem_maximalAtlas
          (GluedSurface.gluedChart_mem_maximalAtlas Dn (.edge ed)) ht_tgt
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((e n) ∘ (gluedChart Dn (.edge ed)).symm) (t : ℂ) :=
          ((e n).contMDiff.mdifferentiable (by simp) _).comp (t : ℂ) h1
        have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (affineChart : OnePoint ℂ → ℂ)
            (e n ((gluedChart Dn (.edge ed)).symm (t : ℂ))) :=
          mdifferentiableAt_atlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl))
            (mem_affineChart_source_iff.mpr hne_inf)
        exact (h3.comp (t : ℂ) h2).differentiableAt
      have hγ_hasDeriv : HasDerivAt γ (deriv ψ (t : ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ ψ (s : ℂ)) (deriv ψ (t : ℂ)) t :=
          hψ_diff.hasDerivAt.comp_ofReal
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with s hs
        dsimp only [γ, ψ]; rw [hΓ_edge hs]
      refine ⟨hγ_hasDeriv.hasDerivWithinAt, ?_⟩
      have hpb := (fourPoleQuadDiff (w n) (μ n)).coeff_pullback
        (GluedSurface.gluedChart_mem_maximalAtlas Dn (.edge ed))
        (subset_maximalAtlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl)))
        ((gluedChart Dn (.edge ed)).map_target ht_tgt)
        (mem_affineChart_source_iff.mpr hne_inf)
        ((e n).contMDiff.mdifferentiable (by simp) _)
      rw [he n, (gluedChart Dn (.edge ed)).right_inv ht_tgt,
        GluedSurface.coeff_gluedStrebelDiff_edge Dn ed ht_dom] at hpb
      have hfun : (affineChart ∘ ⇑(e n)) ∘ (gluedChart Dn (.edge ed)).symm = ψ := rfl
      rw [hfun] at hpb
      have hγt_eq : ψ (t : ℂ) = γ t := by dsimp only [γ, ψ]; rw [hΓ_edge ht_ioo]
      have hnorm_pb : 1 = ‖(fourPoleQuadDiff (w n) (μ n)).coeff affineChart (γ t)‖ *
          ‖deriv ψ (t : ℂ)‖ ^ 2 := by
        have h1 := congrArg norm hpb
        rw [norm_one, norm_mul, norm_pow] at h1
        change 1 = ‖(fourPoleQuadDiff (w n) (μ n)).coeff affineChart (ψ (t : ℂ))‖ *
          ‖deriv ψ (t : ℂ)‖ ^ 2 at h1
        rwa [hγt_eq] at h1
      have hγt_K : γ t ∈ K := by
        refine Set.mem_biUnion ha₁_R ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]; exact (hcross t ht).2
        · rw [Metric.mem_ball, dist_eq_norm, not_lt]; exact (hcross t ht).1
      have hc_le : c ≤ ‖(fourPoleQuadDiff (w n) (μ n)).coeff affineChart (γ t)‖ := hclb (γ t) hγt_K
      have hsq : ‖deriv ψ (t : ℂ)‖ ^ 2 ≤ (1 / Real.sqrt c) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hc_pos.le]
        have hmul : c * ‖deriv ψ (t : ℂ)‖ ^ 2 ≤ 1 := by
          calc c * ‖deriv ψ (t : ℂ)‖ ^ 2
              ≤ ‖(fourPoleQuadDiff (w n) (μ n)).coeff affineChart (γ t)‖ *
                  ‖deriv ψ (t : ℂ)‖ ^ 2 := mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
            _ = 1 := hnorm_pb.symm
        exact (le_div_iff₀ hc_pos).mpr (by linarith)
      exact le_of_sq_le_sq hsq (by positivity)
    -- Apply the mean value theorem on `[s₁, s₂]`.
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hderiv_le t ht).1) (fun t ht ↦ (hderiv_le t ht).2)
      (convex_Icc s₁ s₂) ⟨le_rfl, hs₁_lt_s₂.le⟩ ⟨hs₁_lt_s₂.le, le_rfl⟩
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hs₁_lt_s₂.le)] at hmvt
    have hL_ge : δ / 2 ≤ (1 / Real.sqrt c) * L :=
      calc δ / 2 ≤ ‖γ s₂ - γ s₁‖ := hdist_ge
        _ ≤ (1 / Real.sqrt c) * (s₂ - s₁) := hmvt
        _ ≤ (1 / Real.sqrt c) * L :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← hL_eq]
    have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    calc (δ / 2) * Real.sqrt c
        ≤ ((1 / Real.sqrt c) * L) * Real.sqrt c :=
          mul_le_mul_of_nonneg_right hL_ge hsqrt_pos.le
      _ = L := by field_simp [hsqrt_pos.ne']
  exact lt_of_lt_of_le (mul_pos (half_pos hδ_pos) (Real.sqrt_pos.mpr hc_pos))
    (ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hx) hlower)

end PositiveLimitEdge

end TauCeti.RiemannSurface
