module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyContinuum
import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesLocalizationProof.ChordArcGrid
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Bounded Cauchy Jump Representation on Compact Subsets of Chord-Arc Curves

This module proves the (under standard Lean axioms) bounded Cauchy jump representation theorem
(`Complex.exists_bounded_cauchy_rep_chordArc`) for bounded holomorphic functions vanishing at
infinity on the complement of a compact subset $E$ of an $L$-chord-arc curve $\gamma(\mathbb{R})$
that is Ahlfors–David $1$-regular with constant $D$.

## Proof outline

1. **Empty set**: By Liouville's theorem and vanishing at infinity, $G \equiv 0$, so $\varphi = 0$.
2. **Dyadic grid telescoping** (`ChordArcGrid.lean`): At scale $\delta_n = 2^{-n}$,
   `Complex.cauchy_eq_grid_boundary_sum` expresses $G(w)$ as a Cauchy integral over the surviving
   oriented boundary edges separating bad squares (intersecting $E$) from good squares.
3. **16-coloring Carleson length bound**: Partitioning bad squares modulo $4$ in both coordinates
   makes $3\delta \times 3\delta$ enlargements pairwise disjoint within each class. Each bad square
   captures an arc of $\gamma$ of $\mathcal{H}^1$-measure at least $\delta / (2 L^2)$, so
   Ahlfors–David regularity bounds the total surviving edge length in every ball $B(z, r)$ by
   $O(D L^2 r)$ uniformly for $\delta \le r / 4$.
4. **Prokhorov weak-\* compactness**: Splitting the complex edge density $G(\zeta)\,d\zeta$ into
   four nonnegative finite measures supported on a fixed compact ball and taking a Prokhorov
   cluster point yields four finite Borel measures $\nu_0, \dots, \nu_3$ supported on $E$ satisfying
   the same Carleson ball bound and reproducing $G(w)$ on $E^c$.
5. **Hausdorff domination and Radon–Nikodym**: The Carleson ball bound implies
   $\nu_k \le C(D, L) \|G\|_\infty \cdot \mathcal{H}^1 \llcorner_E$ via
   `MeasureTheory.Measure.le_hausdorffMeasure`, and Radon–Nikodym differentiation produces
   $\varphi \in L^\infty(\sigma_E)$ with $\|\varphi\|_\infty \le C_D(D, L) \|G\|_\infty$ and
   $G = \mathcal{C}_E \varphi$ on $E^c$.

## Main declarations

- `Complex.exists_bounded_cauchy_rep_chordArc`: proved under standard Lean axioms, bounded Cauchy
  jump representation on
  compact subsets of Ahlfors–David regular chord-arc curves with constant depending only on
  $(D, L)$.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 1. Sixteen-coloring Carleson count bound on chord-arc curves -/

section CarlesonCountBound

private lemma biLipschitz_hausdorff_lower {L : ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordArcCurveParam L γ) {a b : ℝ} :
    ENNReal.ofReal ((b - a) / L) ≤ (μH[1] : Measure ℂ) (γ '' Set.Icc a b) := by
  have hL : 0 < L := zero_lt_one.trans_le hγ.1
  have hanti : AntilipschitzWith L.toNNReal γ :=
    AntilipschitzWith.of_le_mul_dist fun s t ↦ by
      rw [Real.coe_toNNReal L hL.le, Real.dist_eq, dist_eq_norm]
      exact (inv_mul_le_iff₀ hL).mp (hγ.2.1 s t).1
  let ψ : ℂ → ℝ := Function.invFun γ
  have hψ_left : ∀ t : ℝ, ψ (γ t) = t := Function.leftInverse_invFun hanti.injective
  have hψ_lip : LipschitzOnWith L.toNNReal ψ (Set.range γ) :=
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
      rcases hz₁ with ⟨s, rfl⟩
      rcases hz₂ with ⟨t, rfl⟩
      rw [hψ_left s, hψ_left t, Real.coe_toNNReal L hL.le, Real.dist_eq, dist_eq_norm]
      exact (inv_mul_le_iff₀ hL).mp (hγ.2.1 s t).1
  have hcomp : ψ '' (γ '' Set.Icc a b) = Set.Icc a b := by
    ext t
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hψ_left],
      fun ht ↦ ⟨γ t, ⟨t, ht, rfl⟩, hψ_left t⟩⟩
  have hle := (hψ_lip.mono (Set.image_subset_range γ (Set.Icc a b))).hausdorffMeasure_image_le
    zero_le_one
  rw [hcomp, hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal L hL.le] at hle
  have hL_ne0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.mpr hL).ne'
  calc ENNReal.ofReal ((b - a) / L)
      = (ENNReal.ofReal L)⁻¹ * ENNReal.ofReal (b - a) := by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), ENNReal.ofReal_inv_of_pos hL]
    _ ≤ (ENNReal.ofReal L)⁻¹ * (ENNReal.ofReal L * (μH[1] : Measure ℂ) (γ '' Set.Icc a b)) :=
        mul_le_mul_right hle _
    _ = (μH[1] : Measure ℂ) (γ '' Set.Icc a b) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hL_ne0 ENNReal.ofReal_ne_top, one_mul]

private lemma card_bad_in_ball_le {D L : ℝ} (hD : 1 ≤ D) (hL : 1 ≤ L) {γ : ℝ → ℂ}
    (hγ : IsChordArcCurveParam L γ) (hAD : IsAhlforsDavidOneRegularSet D (Set.range γ))
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hδr : δ ≤ r / 4) {z : ℂ}
    (F : Finset (ℤ × ℤ))
    (hF_curve : ∀ p ∈ F, (gridSq δ p.1 p.2 ∩ Set.range γ).Nonempty)
    (hF_ball : ∀ p ∈ F, (gridSq δ p.1 p.2 ∩ Metric.ball z r).Nonempty) :
    (F.card : ℝ) * δ ≤ 4096 * D * L ^ 2 * r := by
  classical
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  have hδL_pos : 0 < δ / (2 * L) := by positivity
  have hγ_cont : Continuous γ :=
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun s t ↦ by
      rw [Real.coe_toNNReal L hL_pos.le, dist_eq_norm, Real.dist_eq]
      exact (hγ.2.1 s t).2).continuous
  let u : ℤ × ℤ → ℝ := fun p ↦
    if h : ∃ t : ℝ, γ t ∈ gridSq δ p.1 p.2 then Classical.choose h else 0
  have hu_mem : ∀ p ∈ F, γ (u p) ∈ gridSq δ p.1 p.2 := fun p hp ↦ by
    rcases hF_curve p hp with ⟨_, hsq, t, rfl⟩
    have hex : ∃ s : ℝ, γ s ∈ gridSq δ p.1 p.2 := ⟨t, hsq⟩
    have hu_eq : u p = Classical.choose hex := dite_eq_left hex
    rw [hu_eq]
    exact Classical.choose_spec hex
  let arc : ℤ × ℤ → Set ℂ := fun p ↦ γ '' Set.Icc (u p) (u p + δ / (2 * L))
  have harc_meas : ∀ p, MeasurableSet (arc p) := fun p ↦
    (isCompact_Icc.image hγ_cont).isClosed.measurableSet
  have harc_box : ∀ p ∈ F, ∀ w ∈ arc p,
      ((p.1 : ℝ) - 1) * δ < w.re ∧ w.re < ((p.1 : ℝ) + 2) * δ ∧
      ((p.2 : ℝ) - 1) * δ < w.im ∧ w.im < ((p.2 : ℝ) + 2) * δ := by
    intro p hp w hw
    rcases hw with ⟨t, ht, rfl⟩
    have hdist : ‖γ t - γ (u p)‖ ≤ δ / 2 := by
      have h1 : |t - u p| ≤ δ / (2 * L) :=
        abs_le.mpr ⟨by linarith [ht.1, hδL_pos], by linarith [ht.2]⟩
      calc ‖γ t - γ (u p)‖ ≤ L * |t - u p| := (hγ.2.1 t (u p)).2
        _ ≤ L * (δ / (2 * L)) := mul_le_mul_of_nonneg_left h1 hL_pos.le
        _ = δ / 2 := by field_simp [hL_pos.ne']
    have hre : |(γ t - γ (u p)).re| ≤ δ / 2 := (Complex.abs_re_le_norm _).trans hdist
    have him : |(γ t - γ (u p)).im| ≤ δ / 2 := (Complex.abs_im_le_norm _).trans hdist
    have hsq := hu_mem p hp
    have hstep1 : (((p.1 + 1 : ℤ) : ℝ) * δ) = (p.1 : ℝ) * δ + δ := by push_cast; ring
    have hstep2 : (((p.2 + 1 : ℤ) : ℝ) * δ) = (p.2 : ℝ) * δ + δ := by push_cast; ring
    rw [Complex.sub_re, abs_le] at hre
    rw [Complex.sub_im, abs_le] at him
    exact ⟨by linarith [hsq.1.1, hre.1], by linarith [hsq.1.2, hre.2, hstep1],
      by linarith [hsq.2.1, him.1], by linarith [hsq.2.2, him.2, hstep2]⟩
  have harc_ball : ∀ p ∈ F, arc p ⊆ Metric.ball z (2 * r) := by
    intro p hp w hw
    rcases hw with ⟨t, ht, rfl⟩
    obtain ⟨y, hysq, hyB⟩ := hF_ball p hp
    have h1 : dist (γ t) (γ (u p)) ≤ δ / 2 := by
      rw [dist_eq_norm]
      have habs : |t - u p| ≤ δ / (2 * L) :=
        abs_le.mpr ⟨by linarith [ht.1, hδL_pos], by linarith [ht.2]⟩
      calc ‖γ t - γ (u p)‖ ≤ L * |t - u p| := (hγ.2.1 t (u p)).2
        _ ≤ L * (δ / (2 * L)) := mul_le_mul_of_nonneg_left habs hL_pos.le
        _ = δ / 2 := by field_simp [hL_pos.ne']
    have h2 : dist (γ (u p)) y ≤ 2 * δ := gridSq_diam_le (hu_mem p hp) hysq
    have h3 : dist y z < r := Metric.mem_ball.mp hyB
    rw [Metric.mem_ball]
    calc dist (γ t) z ≤ dist (γ t) (γ (u p)) + dist (γ (u p)) z := dist_triangle _ _ _
      _ ≤ dist (γ t) (γ (u p)) + (dist (γ (u p)) y + dist y z) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < δ / 2 + (2 * δ + r) := by linarith
      _ < 2 * r := by linarith
  have harc_low : ∀ p ∈ F,
      ENNReal.ofReal (δ / (2 * L ^ 2)) ≤ curveArcLengthMeasure (Set.range γ) (arc p) := by
    intro p _
    rw [curveArcLengthMeasure_def, Measure.restrict_apply (harc_meas p),
      Set.inter_eq_left.mpr (Set.image_subset_range γ _)]
    have hlow := biLipschitz_hausdorff_lower hγ (a := u p) (b := u p + δ / (2 * L))
    convert hlow using 2
    field_simp [hL_pos.ne']
    ring
  let colors : Finset (ℤ × ℤ) :=
    ({0, 1, 2, 3} : Finset ℤ) ×ˢ ({0, 1, 2, 3} : Finset ℤ)
  have hcol_card : colors.card = 16 := by decide
  have hcol_bound : ∀ c ∈ colors,
      ((F.filter (fun p ↦ (p.1 % 4, p.2 % 4) = c)).card : ℝ) * δ ≤ 256 * D * L ^ 2 * r := by
    intro c _
    set Fc := F.filter (fun p ↦ (p.1 % 4, p.2 % 4) = c)
    have hdisj : Set.PairwiseDisjoint (Fc : Set (ℤ × ℤ)) arc := by
      intro p hp q hq hpq
      change Disjoint (arc p) (arc q)
      rw [Set.disjoint_left]
      intro w hwp hwq
      have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
      have hqF : q ∈ F := (Finset.mem_filter.mp hq).1
      have hpc : (p.1 % 4, p.2 % 4) = c := (Finset.mem_filter.mp hp).2
      have hqc : (q.1 % 4, q.2 % 4) = c := (Finset.mem_filter.mp hq).2
      have hmod1 : p.1 % 4 = q.1 % 4 := congrArg Prod.fst (hpc.trans hqc.symm)
      have hmod2 : p.2 % 4 = q.2 % 4 := congrArg Prod.snd (hpc.trans hqc.symm)
      have hbp := harc_box p hpF w hwp
      have hbq := harc_box q hqF w hwq
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        have hgap : p.2 + 4 ≤ q.2 ∨ q.2 + 4 ≤ p.2 := by omega
        rcases hgap with hlt | hlt
        · have : ((p.2 : ℝ) + 2) * δ < ((q.2 : ℝ) - 1) * δ :=
            mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : p.2 + 2 < q.2 - 1)) hδ
          linarith [hbp.2.2.2, hbq.2.2.1]
        · have : ((q.2 : ℝ) + 2) * δ < ((p.2 : ℝ) - 1) * δ :=
            mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : q.2 + 2 < p.2 - 1)) hδ
          linarith [hbq.2.2.2, hbp.2.2.1]
      · have hgap : p.1 + 4 ≤ q.1 ∨ q.1 + 4 ≤ p.1 := by omega
        rcases hgap with hlt | hlt
        · have : ((p.1 : ℝ) + 2) * δ < ((q.1 : ℝ) - 1) * δ :=
            mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : p.1 + 2 < q.1 - 1)) hδ
          linarith [hbp.2.1, hbq.1]
        · have : ((q.1 : ℝ) + 2) * δ < ((p.1 : ℝ) - 1) * δ :=
            mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : q.1 + 2 < p.1 - 1)) hδ
          linarith [hbq.2.1, hbp.1]
    have hunion_sub : (⋃ p ∈ Fc, arc p) ⊆ Metric.ball z (2 * r) :=
      Set.iUnion₂_subset fun p hp ↦ harc_ball p (Finset.mem_filter.mp hp).1
    have hsum_le : (Fc.card : ℝ≥0∞) * ENNReal.ofReal (δ / (2 * L ^ 2)) ≤
        ENNReal.ofReal (128 * D * r) := by
      calc (Fc.card : ℝ≥0∞) * ENNReal.ofReal (δ / (2 * L ^ 2))
          = ∑ _p ∈ Fc, ENNReal.ofReal (δ / (2 * L ^ 2)) := by simp
        _ ≤ ∑ p ∈ Fc, curveArcLengthMeasure (Set.range γ) (arc p) :=
            Finset.sum_le_sum fun p hp ↦ harc_low p (Finset.mem_filter.mp hp).1
        _ = curveArcLengthMeasure (Set.range γ) (⋃ p ∈ Fc, arc p) :=
            (measure_biUnion_finset hdisj (fun p _ ↦ harc_meas p)).symm
        _ ≤ curveArcLengthMeasure (Set.range γ) (Metric.ball z (2 * r)) := measure_mono hunion_sub
        _ ≤ ENNReal.ofReal (64 * D * (2 * r)) := curveArcLengthMeasure_ball_le hAD z (by positivity)
        _ = ENNReal.ofReal (128 * D * r) := by ring_nf
    have hmul_eq : (Fc.card : ℝ≥0∞) * ENNReal.ofReal (δ / (2 * L ^ 2)) =
        ENNReal.ofReal ((Fc.card : ℝ) * (δ / (2 * L ^ 2))) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hmul_eq] at hsum_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 128 * D * r)).mp hsum_le
    have h2L2 : (0 : ℝ) < 2 * L ^ 2 := by positivity
    have hmul : (Fc.card : ℝ) * δ ≤ (128 * D * r) * (2 * L ^ 2) := by
      have : (Fc.card : ℝ) * δ / (2 * L ^ 2) ≤ 128 * D * r := by
        simpa [mul_div_assoc] using hreal
      exact (div_le_iff₀ h2L2).mp this
    linarith
  have hcard_eq : F.card = ∑ c ∈ colors, (F.filter (fun p ↦ (p.1 % 4, p.2 % 4) = c)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, colors, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        refine ⟨(p.1 % 4, p.2 % 4), ⟨?_, ?_⟩, hp, rfl⟩ <;> omega
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro c₁ _ c₂ _ hne
      change Disjoint (F.filter (fun p ↦ (p.1 % 4, p.2 % 4) = c₁))
        (F.filter (fun p ↦ (p.1 % 4, p.2 % 4) = c₂))
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  calc (F.card : ℝ) * δ
      = (∑ c ∈ colors, ((F.filter (fun p ↦ (p.1 % 4, p.2 % 4) = c)).card : ℝ)) * δ := by
        rw [hcard_eq, Nat.cast_sum]
    _ = ∑ c ∈ colors, ((F.filter (fun p ↦ (p.1 % 4, p.2 % 4) = c)).card : ℝ) * δ :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _c ∈ colors, (256 * D * L ^ 2 * r) := Finset.sum_le_sum hcol_bound
    _ = 4096 * D * L ^ 2 * r := by rw [Finset.sum_const, hcol_card]; norm_num; ring

end CarlesonCountBound

/-! ### 2. Edge measures, Prokhorov weak-\* compactness, and limit measure properties -/

section EdgeMeasuresAndProkhorov

private noncomputable def comp4 (k : Fin 4) (z : ℂ) : ℝ :=
  match k with
  | 0 => max z.re 0
  | 1 => max (-z.re) 0
  | 2 => max z.im 0
  | 3 => max (-z.im) 0

private def coeff4 (k : Fin 4) : ℂ :=
  match k with
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | 3 => -Complex.I

private lemma comp4_nonneg (k : Fin 4) (z : ℂ) : 0 ≤ comp4 k z := by
  fin_cases k <;> simp [comp4]

private lemma comp4_le_norm (k : Fin 4) (z : ℂ) : comp4 k z ≤ ‖z‖ := by
  fin_cases k <;> simp only [comp4, max_le_iff, norm_nonneg, and_true]
  · exact (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  · exact (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
  · exact (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
  · exact (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)

private lemma continuous_comp4 (k : Fin 4) : Continuous (comp4 k) := by
  fin_cases k
  · exact Complex.continuous_re.max continuous_const
  · exact Complex.continuous_re.neg.max continuous_const
  · exact Complex.continuous_im.max continuous_const
  · exact Complex.continuous_im.neg.max continuous_const

private lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma sum_coeff4_comp4 (z : ℂ) :
    ∑ k : Fin 4, coeff4 k * (comp4 k z : ℂ) = z := by
  rw [Fin.sum_univ_four]
  simp only [coeff4, comp4]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, one_mul,
      neg_one_mul, sub_zero, add_zero]
    linarith [max_sub_max_neg z.re]
  · simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, neg_one_mul, zero_add]
    linarith [max_sub_max_neg z.im]

private noncomputable def edgeMeasure (G : ℂ → ℂ) (δ : ℝ) (z₀ u s : ℂ) (k : Fin 4) :
    Measure ℂ :=
  Measure.map (fun t : ℝ ↦ z₀ + (t : ℂ) * u)
    ((volume.restrict (Set.Icc 0 δ)).withDensity
      (fun t ↦ ENNReal.ofReal (comp4 k (s * G (z₀ + (t : ℂ) * u)))))

private lemma edgeMeasure_le {G : ℂ → ℂ} {E : Set ℂ} {M δ : ℝ} (hM : 0 ≤ M)
    (hGM : ∀ w ∈ Eᶜ, ‖G w‖ ≤ M) {z₀ u s : ℂ} (hs : ‖s‖ = 1)
    (hedge : ∀ t ∈ Set.Icc 0 δ, z₀ + (t : ℂ) * u ∈ Eᶜ) (k : Fin 4) (A : Set ℂ) :
    edgeMeasure G δ z₀ u s k A ≤ ENNReal.ofReal (M * δ) := by
  have hcont_seg : Continuous (fun t : ℝ ↦ z₀ + (t : ℂ) * u) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  calc edgeMeasure G δ z₀ u s k A
      ≤ edgeMeasure G δ z₀ u s k Set.univ := measure_mono (Set.subset_univ A)
    _ = ((volume.restrict (Set.Icc 0 δ)).withDensity
          (fun t ↦ ENNReal.ofReal (comp4 k (s * G (z₀ + (t : ℂ) * u))))) Set.univ := by
        rw [edgeMeasure, Measure.map_apply hcont_seg.measurable MeasurableSet.univ,
          Set.preimage_univ]
    _ = ∫⁻ t in Set.Icc 0 δ, ENNReal.ofReal (comp4 k (s * G (z₀ + (t : ℂ) * u))) ∂volume := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ ≤ ∫⁻ _t in Set.Icc 0 δ, ENNReal.ofReal M ∂volume := by
        refine setLIntegral_mono_ae' isClosed_Icc.measurableSet (Filter.Eventually.of_forall ?_)
        intro t ht
        refine ENNReal.ofReal_le_ofReal ?_
        calc comp4 k (s * G (z₀ + (t : ℂ) * u))
            ≤ ‖s * G (z₀ + (t : ℂ) * u)‖ := comp4_le_norm k _
          _ = ‖G (z₀ + (t : ℂ) * u)‖ := by rw [norm_mul, hs, one_mul]
          _ ≤ M := hGM _ (hedge t ht)
    _ = ENNReal.ofReal M * volume (Set.Icc 0 δ) := setLIntegral_const _ _
    _ = ENNReal.ofReal (M * δ) := by
        rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_mul hM]

private lemma edgeMeasure_eq_zero_of_disjoint (G : ℂ → ℂ) {δ : ℝ} (z₀ u s : ℂ) (k : Fin 4)
    {A : Set ℂ} (hA : MeasurableSet A)
    (hdisj : ∀ t ∈ Set.Icc 0 δ, z₀ + (t : ℂ) * u ∉ A) :
    edgeMeasure G δ z₀ u s k A = 0 := by
  have hcont_seg : Continuous (fun t : ℝ ↦ z₀ + (t : ℂ) * u) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  rw [edgeMeasure, Measure.map_apply hcont_seg.measurable hA,
    withDensity_apply _ (hcont_seg.measurable hA)]
  have hempty : (fun t : ℝ ↦ z₀ + (t : ℂ) * u) ⁻¹' A ∩ Set.Icc 0 δ = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 ↦ hdisj t h2 h1
  rw [Measure.restrict_restrict (hcont_seg.measurable hA), hempty, Measure.restrict_empty,
    lintegral_zero_measure]

private lemma integrable_edgeMeasure_of_continuousOn {G : ℂ → ℂ} {E : Set ℂ} {M δ : ℝ}
    (hM : 0 ≤ M) (hGM : ∀ w ∈ Eᶜ, ‖G w‖ ≤ M) {z₀ u s : ℂ} (hs : ‖s‖ = 1)
    (hedge : ∀ t ∈ Set.Icc 0 δ, z₀ + (t : ℂ) * u ∈ Eᶜ) (k : Fin 4)
    {f : ℂ → ℂ} (hf : Continuous f) :
    Integrable f (edgeMeasure G δ z₀ u s k) := by
  have hfin : IsFiniteMeasure (edgeMeasure G δ z₀ u s k) :=
    ⟨(edgeMeasure_le hM hGM hs hedge k Set.univ).trans_lt ENNReal.ofReal_lt_top⟩
  have hcont_seg : Continuous (fun t : ℝ ↦ z₀ + (t : ℂ) * u) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcomp : IsCompact ((fun t : ℝ ↦ z₀ + (t : ℂ) * u) '' Set.Icc 0 δ) :=
    isCompact_Icc.image hcont_seg
  obtain ⟨B, hB⟩ := (hcomp.image hf).isBounded.subset_closedBall 0
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  have hnull : edgeMeasure G δ z₀ u s k
      (((fun t : ℝ ↦ z₀ + (t : ℂ) * u) '' Set.Icc 0 δ)ᶜ) = 0 :=
    edgeMeasure_eq_zero_of_disjoint G z₀ u s k hcomp.isClosed.measurableSet.compl
      fun t ht hmem ↦ hmem ⟨t, ht, rfl⟩
  have hae : ∀ᵐ ζ ∂edgeMeasure G δ z₀ u s k, ζ ∈ (fun t : ℝ ↦ z₀ + (t : ℂ) * u) '' Set.Icc 0 δ := by
    rw [ae_iff]; exact hnull
  filter_upwards [hae] with ζ hζ
  simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨ζ, hζ, rfl⟩

private lemma sum_coeff4_integral_edgeMeasure {G : ℂ → ℂ} {E : Set ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hG : IsBoundedHolomorphicOn Eᶜ G)
    {z₀ u s : ℂ} (hedge : ∀ t ∈ Set.Icc 0 δ, z₀ + (t : ℂ) * u ∈ Eᶜ)
    {f : ℂ → ℂ} (hf : Continuous f) :
    (∑ k : Fin 4, coeff4 k * ∫ ζ, f ζ ∂edgeMeasure G δ z₀ u s k) =
      ∫ t in (0 : ℝ)..δ, s * G (z₀ + (t : ℂ) * u) * f (z₀ + (t : ℂ) * u) := by
  have hcont_seg : Continuous (fun t : ℝ ↦ z₀ + (t : ℂ) * u) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hG_seg : ContinuousOn (fun t : ℝ ↦ s * G (z₀ + (t : ℂ) * u)) (Set.Icc 0 δ) :=
    continuousOn_const.mul (hG.differentiableOn.continuousOn.comp hcont_seg.continuousOn hedge)
  have hterm : ∀ k : Fin 4,
      coeff4 k * ∫ ζ, f ζ ∂edgeMeasure G δ z₀ u s k =
        ∫ t in Set.Icc 0 δ,
          (coeff4 k * (comp4 k (s * G (z₀ + (t : ℂ) * u)) : ℂ)) * f (z₀ + (t : ℂ) * u)
            ∂(volume : Measure ℝ) := by
    intro k
    have hμ_cont : ContinuousOn
        (fun t : ℝ ↦ ENNReal.ofReal (comp4 k (s * G (z₀ + (t : ℂ) * u)))) (Set.Icc 0 δ) :=
      (ENNReal.continuous_ofReal.comp (continuous_comp4 k)).comp_continuousOn hG_seg
    have hμ_meas : AEMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal (comp4 k (s * G (z₀ + (t : ℂ) * u))))
        ((volume : Measure ℝ).restrict (Set.Icc 0 δ)) :=
      hμ_cont.aemeasurable (isClosed_Icc (a := (0 : ℝ)) (b := δ)).measurableSet
    have hμ_lt : ∀ᵐ (t : ℝ) ∂((volume : Measure ℝ).restrict (Set.Icc 0 δ)),
        ENNReal.ofReal (comp4 k (s * G (z₀ + (t : ℂ) * u))) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    let μ_seg : Measure ℝ := ((volume : Measure ℝ).restrict (Set.Icc 0 δ)).withDensity
      (fun t ↦ ENNReal.ofReal (comp4 k (s * G (z₀ + (t : ℂ) * u))))
    have hmap_eq : ∫ ζ, f ζ ∂edgeMeasure G δ z₀ u s k =
        ∫ t, f (z₀ + (t : ℂ) * u) ∂μ_seg :=
      integral_map (μ := μ_seg) hcont_seg.measurable.aemeasurable
        hf.aestronglyMeasurable
    rw [hmap_eq, integral_withDensity_eq_integral_toReal_smul₀ hμ_meas hμ_lt,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (comp4_nonneg k _), Complex.real_smul, mul_assoc]
  have hint_k : ∀ k : Fin 4,
      Integrable
        (fun t : ℝ ↦ (coeff4 k * (comp4 k (s * G (z₀ + (t : ℂ) * u)) : ℂ)) * f (z₀ + (t : ℂ) * u))
        ((volume : Measure ℝ).restrict (Set.Icc 0 δ)) := fun k ↦
    ((continuousOn_const.mul
      ((Complex.continuous_ofReal.comp (continuous_comp4 k)).comp_continuousOn hG_seg)).mul
      (hf.comp hcont_seg).continuousOn).integrableOn_Icc
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun k _ ↦ hint_k k)]
  rw [intervalIntegral.integral_of_le hδ, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun isClosed_Icc.measurableSet fun t _ ↦ ?_
  rw [← Finset.sum_mul, sum_coeff4_comp4]

private lemma finset_sum_measure_apply {ι : Type*} (S : Finset ι) (μ : ι → Measure ℂ)
    (A : Set ℂ) : (∑ i ∈ S, μ i) A = ∑ i ∈ S, μ i A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private noncomputable def scaleMeasure (G : ℂ → ℂ) (E : Set ℂ) (R₀ δ : ℝ) (k : Fin 4) :
    Measure ℂ :=
  let B := badCells E R₀ δ
  (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B),
      edgeMeasure G δ (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I) 1 (-1) k) +
  (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B),
      edgeMeasure G δ (((p.1 : ℝ) * δ : ℂ) + (((p.2 + 1 : ℤ) : ℝ) * δ : ℂ) * I) 1 1 k) +
  (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B),
      edgeMeasure G δ ((((p.1 + 1 : ℤ) : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I) I (-I) k) +
  (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B),
      edgeMeasure G δ (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I) I I k)

private lemma edge_mem_gridSq_and_compl {E : Set ℂ} {R₀ δ : ℝ}
    (hER : E ⊆ Metric.closedBall 0 (R₀ / 2)) (hδ : 0 < δ) :
    let B := badCells E R₀ δ
    (∀ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B), ∀ t ∈ Set.Icc 0 δ,
      (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * 1) ∈ gridSq δ p.1 p.2 ∩ Eᶜ) ∧
    (∀ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B), ∀ t ∈ Set.Icc 0 δ,
      (((p.1 : ℝ) * δ : ℂ) + (((p.2 + 1 : ℤ) : ℝ) * δ : ℂ) * I + (t : ℂ) * 1) ∈
        gridSq δ p.1 p.2 ∩ Eᶜ) ∧
    (∀ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B), ∀ t ∈ Set.Icc 0 δ,
      ((((p.1 + 1 : ℤ) : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * I) ∈
        gridSq δ p.1 p.2 ∩ Eᶜ) ∧
    (∀ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B), ∀ t ∈ Set.Icc 0 δ,
      (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * I) ∈ gridSq δ p.1 p.2 ∩ Eᶜ) := by
  intro B
  have hstep : ∀ k : ℤ, ((k + 1 : ℤ) : ℝ) * δ = (k : ℝ) * δ + δ := fun k ↦ by push_cast; ring
  have hstep' : ∀ k : ℤ, ((k - 1 : ℤ) : ℝ) * δ = (k : ℝ) * δ - δ := fun k ↦ by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp t ht
    have hpnb := (Finset.mem_filter.mp hp).2
    set ζ : ℂ := ((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * 1
    have hre : ζ.re = (p.1 : ℝ) * δ + t := by simp [ζ]
    have him : ζ.im = (p.2 : ℝ) * δ := by simp [ζ]
    refine ⟨mem_gridSq_iff.mpr ⟨?_, ?_⟩, fun hE ↦ hpnb <|
      (mem_badCells_iff hδ hER (p.1, p.2 - 1)).mpr ⟨ζ, mem_gridSq_iff.mpr ⟨?_, ?_⟩, hE⟩⟩
    · rw [hre, hstep]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [him, hstep]; exact ⟨le_rfl, by linarith⟩
    · rw [hre, hstep]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [him, sub_add_cancel, hstep']; exact ⟨by linarith, le_rfl⟩
  · intro p hp t ht
    have hpnb := (Finset.mem_filter.mp hp).2
    set ζ : ℂ := ((p.1 : ℝ) * δ : ℂ) + (((p.2 + 1 : ℤ) : ℝ) * δ : ℂ) * I + (t : ℂ) * 1
    have hre : ζ.re = (p.1 : ℝ) * δ + t := by simp [ζ]
    have him : ζ.im = ((p.2 + 1 : ℤ) : ℝ) * δ := by simp [ζ]
    refine ⟨mem_gridSq_iff.mpr ⟨?_, ?_⟩, fun hE ↦ hpnb <|
      (mem_badCells_iff hδ hER (p.1, p.2 + 1)).mpr ⟨ζ, mem_gridSq_iff.mpr ⟨?_, ?_⟩, hE⟩⟩
    · rw [hre, hstep]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [him, hstep]; exact ⟨by linarith, le_rfl⟩
    · rw [hre, hstep]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [him, hstep (p.2 + 1)]; exact ⟨le_rfl, by linarith⟩
  · intro p hp t ht
    have hpnb := (Finset.mem_filter.mp hp).2
    set ζ : ℂ := (((p.1 + 1 : ℤ) : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * I
    have hre : ζ.re = ((p.1 + 1 : ℤ) : ℝ) * δ := by simp [ζ]
    have him : ζ.im = (p.2 : ℝ) * δ + t := by simp [ζ]
    refine ⟨mem_gridSq_iff.mpr ⟨?_, ?_⟩, fun hE ↦ hpnb <|
      (mem_badCells_iff hδ hER (p.1 + 1, p.2)).mpr ⟨ζ, mem_gridSq_iff.mpr ⟨?_, ?_⟩, hE⟩⟩
    · rw [hre, hstep]; exact ⟨by linarith, le_rfl⟩
    · rw [him, hstep]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hre, hstep (p.1 + 1)]; exact ⟨le_rfl, by linarith⟩
    · rw [him, hstep]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro p hp t ht
    have hpnb := (Finset.mem_filter.mp hp).2
    set ζ : ℂ := ((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * I
    have hre : ζ.re = (p.1 : ℝ) * δ := by simp [ζ]
    have him : ζ.im = (p.2 : ℝ) * δ + t := by simp [ζ]
    refine ⟨mem_gridSq_iff.mpr ⟨?_, ?_⟩, fun hE ↦ hpnb <|
      (mem_badCells_iff hδ hER (p.1 - 1, p.2)).mpr ⟨ζ, mem_gridSq_iff.mpr ⟨?_, ?_⟩, hE⟩⟩
    · rw [hre, hstep]; exact ⟨le_rfl, by linarith⟩
    · rw [him, hstep]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hre, sub_add_cancel, hstep']; exact ⟨by linarith, le_rfl⟩
    · rw [him, hstep]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma scaleMeasure_eq_zero_of_disjoint {E : Set ℂ} {R₀ δ : ℝ}
    (hER : E ⊆ Metric.closedBall 0 (R₀ / 2)) (hδ : 0 < δ)
    (G : ℂ → ℂ) (k : Fin 4) {A : Set ℂ} (hA : MeasurableSet A)
    (hdisj : ∀ p ∈ badCells E R₀ δ, Disjoint (gridSq δ p.1 p.2) A) :
    scaleMeasure G E R₀ δ k A = 0 := by
  have ⟨h1, h2, h3, h4⟩ := edge_mem_gridSq_and_compl hER hδ
  have hsum0 : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P] (z₀ : ℤ × ℤ → ℂ) (u s : ℂ),
      (∀ p ∈ (badCells E R₀ δ).filter P, ∀ t ∈ Set.Icc 0 δ,
        z₀ p + (t : ℂ) * u ∈ gridSq δ p.1 p.2) →
      (∑ p ∈ (badCells E R₀ δ).filter P, edgeMeasure G δ (z₀ p) u s k) A = 0 := by
    intro P _ z₀ u s hin
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun p hp ↦ edgeMeasure_eq_zero_of_disjoint G (z₀ p) u s k hA ?_
    intro t ht hmemA
    exact Set.disjoint_left.mp (hdisj p (Finset.mem_filter.mp hp).1) (hin p hp t ht) hmemA
  unfold scaleMeasure
  simp only [add_apply]
  rw [hsum0 _ _ _ _ (fun p hp t ht ↦ (h1 p hp t ht).1),
    hsum0 _ _ _ _ (fun p hp t ht ↦ (h2 p hp t ht).1),
    hsum0 _ _ _ _ (fun p hp t ht ↦ (h3 p hp t ht).1),
    hsum0 _ _ _ _ (fun p hp t ht ↦ (h4 p hp t ht).1)]
  simp

private lemma scaleMeasure_ball_le {D L : ℝ} (hD : 1 ≤ D) (hL : 1 ≤ L) {γ : ℝ → ℂ}
    (hγ : IsChordArcCurveParam L γ) (hAD : IsAhlforsDavidOneRegularSet D (Set.range γ))
    {E : Set ℂ} (hE_sub : E ⊆ Set.range γ)
    {R₀ δ M r : ℝ} (hER : E ⊆ Metric.closedBall 0 (R₀ / 2))
    (hδ : 0 < δ) (hM : 0 ≤ M) (hr : 0 < r) (hδr : δ ≤ r / 4)
    {G : ℂ → ℂ} (hGM : ∀ w ∈ Eᶜ, ‖G w‖ ≤ M) (k : Fin 4) (z : ℂ) :
    scaleMeasure G E R₀ δ k (Metric.ball z r) ≤ ENNReal.ofReal (16384 * D * L ^ 2 * M * r) := by
  classical
  let B := badCells E R₀ δ
  let F := B.filter (fun p ↦ (gridSq δ p.1 p.2 ∩ Metric.ball z r).Nonempty)
  have hF_card : (F.card : ℝ) * δ ≤ 4096 * D * L ^ 2 * r := by
    refine card_bad_in_ball_le hD hL hγ hAD hδ hr hδr (z := z) F
      (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨e, hesq, heE⟩ := (mem_badCells_iff hδ hER p).mp (Finset.mem_filter.mp hp).1
      exact ⟨e, hesq, hE_sub heE⟩
    · exact (Finset.mem_filter.mp hp).2
  have hsum_le_F : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P]
      (z₀ : ℤ × ℤ → ℂ) (u s : ℂ) (hs : ‖s‖ = 1)
      (hin : ∀ p ∈ B.filter P, ∀ t ∈ Set.Icc 0 δ, z₀ p + (t : ℂ) * u ∈ gridSq δ p.1 p.2 ∩ Eᶜ),
      (∑ p ∈ B.filter P, edgeMeasure G δ (z₀ p) u s k) (Metric.ball z r) ≤
        ENNReal.ofReal (4096 * D * L ^ 2 * M * r) := by
    intro P _ z₀ u s hs hin
    set FP := (B.filter P).filter (fun p ↦ (gridSq δ p.1 p.2 ∩ Metric.ball z r).Nonempty)
    have hFP_sub : FP ⊆ F := fun p hp ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩
    rw [finset_sum_measure_apply]
    calc (∑ p ∈ B.filter P, edgeMeasure G δ (z₀ p) u s k (Metric.ball z r))
        = ∑ p ∈ FP, edgeMeasure G δ (z₀ p) u s k (Metric.ball z r) := by
          rw [show FP = (B.filter P).filter (fun p ↦ (gridSq δ p.1 p.2 ∩ Metric.ball z r).Nonempty)
            from rfl,
            Finset.sum_filter (s := B.filter P)
              (p := fun p ↦ (gridSq δ p.1 p.2 ∩ Metric.ball z r).Nonempty)]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          split_ifs with hne
          · rfl
          · exact edgeMeasure_eq_zero_of_disjoint G (z₀ p) u s k measurableSet_ball
              fun t ht hmem ↦ hne ⟨_, (hin p hp t ht).1, hmem⟩
      _ ≤ ∑ _p ∈ FP, ENNReal.ofReal (M * δ) :=
          Finset.sum_le_sum fun p hp ↦
            edgeMeasure_le hM hGM hs (fun t ht ↦ (hin p (Finset.mem_filter.mp hp).1 t ht).2) k _
      _ = (FP.card : ℝ≥0∞) * ENNReal.ofReal (M * δ) := by simp
      _ ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal (M * δ) :=
          mul_le_mul_left (Nat.cast_le.mpr (Finset.card_le_card hFP_sub)) _
      _ = ENNReal.ofReal (M * ((F.card : ℝ) * δ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (M * (4096 * D * L ^ 2 * r)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hF_card hM)
      _ = ENNReal.ofReal (4096 * D * L ^ 2 * M * r) := by congr 1; ring
  have ⟨h1, h2, h3, h4⟩ := edge_mem_gridSq_and_compl hER hδ
  have hD_pos : 0 ≤ D := le_trans zero_le_one hD
  have hL_pos : 0 ≤ L := le_trans zero_le_one hL
  unfold scaleMeasure
  simp only [add_apply]
  have hb1 := hsum_le_F _ _ 1 (-1) (by simp) h1
  have hb2 := hsum_le_F _ _ 1 1 (by simp) h2
  have hb3 := hsum_le_F _ _ I (-I) (by simp) h3
  have hb4 := hsum_le_F _ _ I I (by simp) h4
  calc _ ≤ ENNReal.ofReal (4096 * D * L ^ 2 * M * r) +
        ENNReal.ofReal (4096 * D * L ^ 2 * M * r) +
        ENNReal.ofReal (4096 * D * L ^ 2 * M * r) +
        ENNReal.ofReal (4096 * D * L ^ 2 * M * r) := by gcongr
    _ = ENNReal.ofReal (16384 * D * L ^ 2 * M * r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma scaleMeasure_cauchy {E : Set ℂ} (hE_comp : IsCompact E)
    {R₀ δ M : ℝ} (hER : E ⊆ Metric.closedBall 0 (R₀ / 2))
    (hδ : 0 < δ) (hM : 0 ≤ M)
    {G : ℂ → ℂ} (hG : IsBoundedHolomorphicOn Eᶜ G) (hGM : ∀ w ∈ Eᶜ, ‖G w‖ ≤ M)
    (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    {w : ℂ} {d : ℝ} (hd : 0 < d) (hball : Metric.ball w (2 * d) ⊆ Eᶜ) (hδd : 2 * δ < d)
    {f : ℂ → ℂ} (hf : Continuous f) (hf_eq : ∀ ζ : ℂ, d ≤ dist ζ w → f ζ = (ζ - w)⁻¹) :
    G w = (2 * Real.pi * I)⁻¹ *
      ∑ k : Fin 4, coeff4 k * ∫ ζ, f ζ ∂scaleMeasure G E R₀ δ k := by
  let B := badCells E R₀ δ
  have ⟨h1, h2, h3, h4⟩ := edge_mem_gridSq_and_compl hER hδ
  have hbad_far : ∀ p ∈ B, ∀ ζ ∈ gridSq δ p.1 p.2, d ≤ dist ζ w := by
    intro p hp ζ hζ
    obtain ⟨e, hesq, heE⟩ := (mem_badCells_iff hδ hER p).mp hp
    have hew : 2 * d ≤ dist e w := by
      by_contra hlt; push Not at hlt; exact hball (Metric.mem_ball.mpr hlt) heE
    have hζe : dist ζ e ≤ 2 * δ := gridSq_diam_le hζ hesq
    have htri : dist e w ≤ dist e ζ + dist ζ w := dist_triangle e ζ w
    rw [dist_comm e ζ] at htri
    linarith
  have hpart : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P] (z₀ : ℤ × ℤ → ℂ) (u s : ℂ) (hs : ‖s‖ = 1)
      (hin : ∀ p ∈ B.filter P, ∀ t ∈ Set.Icc 0 δ, z₀ p + (t : ℂ) * u ∈ gridSq δ p.1 p.2 ∩ Eᶜ),
      (∀ k : Fin 4, Integrable f (∑ p ∈ B.filter P, edgeMeasure G δ (z₀ p) u s k)) ∧
      (∑ k : Fin 4, coeff4 k *
        ∫ ζ, f ζ ∂(∑ p ∈ B.filter P, edgeMeasure G δ (z₀ p) u s k)) =
      ∑ p ∈ B.filter P,
        ∫ t in (0 : ℝ)..δ, s * G (z₀ p + (t : ℂ) * u) / (z₀ p + (t : ℂ) * u - w) := by
    intro P _ z₀ u s hs hin
    have hint_p : ∀ (k : Fin 4), ∀ p ∈ B.filter P,
        Integrable f (edgeMeasure G δ (z₀ p) u s k) := fun k p hp ↦
      integrable_edgeMeasure_of_continuousOn hM hGM hs (fun t ht ↦ (hin p hp t ht).2) k hf
    refine ⟨fun k ↦ integrable_finsetSum_measure.mpr (hint_p k), ?_⟩
    have hswap : ∀ k : Fin 4,
        coeff4 k * ∫ ζ, f ζ ∂(∑ p ∈ B.filter P, edgeMeasure G δ (z₀ p) u s k) =
          ∑ p ∈ B.filter P, coeff4 k * ∫ ζ, f ζ ∂edgeMeasure G δ (z₀ p) u s k := fun k ↦ by
      rw [integral_finsetSum_measure (hint_p k), Finset.mul_sum]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [sum_coeff4_integral_edgeMeasure hδ.le hG (fun t ht ↦ (hin p hp t ht).2) hf]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc 0 δ := Set.uIcc_of_le hδ.le ▸ ht
    have hfar := hbad_far p (Finset.mem_filter.mp hp).1 _ (hin p hp t htIcc).1
    rw [hf_eq _ hfar, div_eq_mul_inv]
  have ⟨hi1, hs1⟩ := hpart _ _ 1 (-1) (by simp) h1
  have ⟨hi2, hs2⟩ := hpart _ _ 1 1 (by simp) h2
  have ⟨hi3, hs3⟩ := hpart _ _ I (-I) (by simp) h3
  have ⟨hi4, hs4⟩ := hpart _ _ I I (by simp) h4
  have hsplit_k : ∀ k : Fin 4,
      coeff4 k * ∫ ζ, f ζ ∂scaleMeasure G E R₀ δ k =
      coeff4 k * ∫ ζ, f ζ ∂(∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B),
          edgeMeasure G δ (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I) 1 (-1) k) +
      coeff4 k * ∫ ζ, f ζ ∂(∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B),
          edgeMeasure G δ (((p.1 : ℝ) * δ : ℂ) + (((p.2 + 1 : ℤ) : ℝ) * δ : ℂ) * I) 1 1 k) +
      coeff4 k * ∫ ζ, f ζ ∂(∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B),
          edgeMeasure G δ ((((p.1 + 1 : ℤ) : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I) I (-I) k) +
      coeff4 k * ∫ ζ, f ζ ∂(∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B),
          edgeMeasure G δ (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I) I I k) := by
    intro k
    unfold scaleMeasure
    rw [integral_add_measure ((hi1 k).add_measure (hi2 k) |>.add_measure (hi3 k)) (hi4 k),
      integral_add_measure ((hi1 k).add_measure (hi2 k)) (hi3 k),
      integral_add_measure (hi1 k) (hi2 k)]
    ring
  simp_rw [hsplit_k, Finset.sum_add_distrib]
  rw [hs1, hs2, hs3, hs4]
  have hshiftH : ∀ (a b : ℝ) (c : ℂ),
      (∫ t in (0 : ℝ)..δ, c * G ((a : ℂ) + (b : ℂ) * I + (t : ℂ) * 1) /
          ((a : ℂ) + (b : ℂ) * I + (t : ℂ) * 1 - w)) =
      c * ∫ x in a..(a + δ), G ((x : ℂ) + (b : ℂ) * I) / ((x : ℂ) + (b : ℂ) * I - w) := by
    intro a b c
    have h1' : (∫ t in (0 : ℝ)..δ, c * G ((a : ℂ) + (b : ℂ) * I + (t : ℂ) * 1) /
          ((a : ℂ) + (b : ℂ) * I + (t : ℂ) * 1 - w)) =
        c * ∫ t in (0 : ℝ)..δ,
          G (((a + t : ℝ) : ℂ) + (b : ℂ) * I) / (((a + t : ℝ) : ℂ) + (b : ℂ) * I - w) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have heq : (a : ℂ) + (b : ℂ) * I + (t : ℂ) * 1 = ((a + t : ℝ) : ℂ) + (b : ℂ) * I := by
        push_cast; ring
      rw [heq, mul_div_assoc]
    rw [h1', intervalIntegral.integral_comp_add_left
      (fun x : ℝ ↦ G ((x : ℂ) + (b : ℂ) * I) / ((x : ℂ) + (b : ℂ) * I - w)) a, add_zero]
  have hshiftV : ∀ (a b : ℝ) (c : ℂ),
      (∫ t in (0 : ℝ)..δ, c * G ((a : ℂ) + (b : ℂ) * I + (t : ℂ) * I) /
          ((a : ℂ) + (b : ℂ) * I + (t : ℂ) * I - w)) =
      c * ∫ y in b..(b + δ), G ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - w) := by
    intro a b c
    have h1' : (∫ t in (0 : ℝ)..δ, c * G ((a : ℂ) + (b : ℂ) * I + (t : ℂ) * I) /
          ((a : ℂ) + (b : ℂ) * I + (t : ℂ) * I - w)) =
        c * ∫ t in (0 : ℝ)..δ,
          G ((a : ℂ) + ((b + t : ℝ) : ℂ) * I) / ((a : ℂ) + ((b + t : ℝ) : ℂ) * I - w) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have heq : (a : ℂ) + (b : ℂ) * I + (t : ℂ) * I = (a : ℂ) + ((b + t : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [heq, mul_div_assoc]
    rw [h1', intervalIntegral.integral_comp_add_left
      (fun y : ℝ ↦ G ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - w)) b, add_zero]
  have hstep : ∀ k : ℤ, (k : ℝ) * δ + δ = ((k + 1 : ℤ) : ℝ) * δ := fun k ↦ by push_cast; ring
  have heq1 : (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B),
      ∫ t in (0 : ℝ)..δ, (-1) * G (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * 1) /
        (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * 1 - w)) =
      - ∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B),
        edgeH (fun ζ ↦ G ζ / (ζ - w)) δ p.1 p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simpa [edgeH_def, hstep] using hshiftH ((p.1 : ℝ) * δ) ((p.2 : ℝ) * δ) (-1)
  have heq2 : (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B),
      ∫ t in (0 : ℝ)..δ,
        1 * G (((p.1 : ℝ) * δ : ℂ) + (((p.2 + 1 : ℤ) : ℝ) * δ : ℂ) * I + (t : ℂ) * 1) /
          (((p.1 : ℝ) * δ : ℂ) + (((p.2 + 1 : ℤ) : ℝ) * δ : ℂ) * I + (t : ℂ) * 1 - w)) =
      ∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B),
        edgeH (fun ζ ↦ G ζ / (ζ - w)) δ p.1 (p.2 + 1) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simpa [edgeH_def, hstep] using hshiftH ((p.1 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ) 1
  have heq3 : (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B),
      ∫ t in (0 : ℝ)..δ,
        (-I) * G ((((p.1 + 1 : ℤ) : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * I) /
          ((((p.1 + 1 : ℤ) : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * I - w)) =
      - ∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B),
        edgeV (fun ζ ↦ G ζ / (ζ - w)) δ (p.1 + 1) p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simpa [edgeV_def, hstep, neg_mul] using hshiftV (((p.1 + 1 : ℤ) : ℝ) * δ) ((p.2 : ℝ) * δ) (-I)
  have heq4 : (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B),
      ∫ t in (0 : ℝ)..δ, I * G (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * I) /
        (((p.1 : ℝ) * δ : ℂ) + ((p.2 : ℝ) * δ : ℂ) * I + (t : ℂ) * I - w)) =
      ∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B),
        edgeV (fun ζ ↦ G ζ / (ζ - w)) δ p.1 p.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simpa [edgeV_def, hstep] using hshiftV ((p.1 : ℝ) * δ) ((p.2 : ℝ) * δ) I
  rw [heq1, heq2, heq3, heq4]
  have hmain := cauchy_eq_grid_boundary_sum hE_comp hER hδ hG hG0 hd hball hδd
  rw [hmain]
  ring

end EdgeMeasuresAndProkhorov

/-! ### 3. Hausdorff domination, Radon–Nikodym density, and main theorem -/

section HausdorffAndMainTheorem

private lemma measure_le_hausdorffMeasure_one_of_ball_le (ν : Measure ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hball : ∀ (z : ℂ) (r : ℝ), 0 < r → ν (Metric.ball z r) ≤ ENNReal.ofReal (C * r)) :
    ν ≤ ENNReal.ofReal C • (μH[1] : Measure ℂ) := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · intro s
    have hzero : ν Set.univ = 0 := by
      have hcov : (Set.univ : Set ℂ) = ⋃ n : ℕ, Metric.ball (0 : ℂ) ((n : ℝ) + 1) := by
        ext z
        simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, dist_zero_right, true_iff]
        exact ⟨⌊‖z‖⌋₊, by linarith [Nat.lt_floor_add_one ‖z‖]⟩
      rw [hcov]
      exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp
        (by simpa using hball 0 ((n : ℝ) + 1) (by positivity))
    simp [measure_mono_null (Set.subset_univ s) hzero]
  have hinv_le : (ENNReal.ofReal C)⁻¹ • ν ≤ (μH[1] : Measure ℂ) := by
    refine Measure.le_hausdorffMeasure 1 ((ENNReal.ofReal C)⁻¹ • ν) 1 zero_lt_one fun s hs ↦ ?_
    rw [ENNReal.rpow_one, smul_apply, smul_eq_mul]
    rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    have hs_ne_top : Metric.ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
    set d : ℝ := (Metric.ediam s).toReal
    have hd_nonneg : 0 ≤ d := ENNReal.toReal_nonneg
    have hd_eq : ENNReal.ofReal d = Metric.ediam s := ENNReal.ofReal_toReal hs_ne_top
    have hνs_le : ∀ η : ℝ, 0 < η → ν s ≤ ENNReal.ofReal (C * (d + η)) := fun η hη ↦ by
      have hsub : s ⊆ Metric.ball z (d + η) := fun y hy ↦ by
        rw [Metric.mem_ball]
        have h1 : edist y z ≤ Metric.ediam s := Metric.edist_le_ediam_of_mem hy hz
        have h2 : dist y z ≤ d := by
          rw [← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
          exact ENNReal.toReal_mono hs_ne_top h1
        linarith
      exact (measure_mono hsub).trans (hball z (d + η) (by positivity))
    have hνs_ne_top : ν s ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hνs_le 1 zero_lt_one)
    have hνs_real : (ν s).toReal ≤ C * d := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hνs_le (ε / C) (div_pos hε hC_pos))
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      calc (ν s).toReal ≤ C * (d + ε / C) := h1
        _ = C * d + ε := by field_simp [hC_pos.ne']
    have hνs_bd : ν s ≤ ENNReal.ofReal C * Metric.ediam s := by
      rw [← hd_eq, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_toReal hνs_ne_top]
      exact ENNReal.ofReal_le_ofReal hνs_real
    calc (ENNReal.ofReal C)⁻¹ * ν s
        ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * Metric.ediam s) := mul_le_mul_right hνs_bd _
      _ = Metric.ediam s := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC_pos).ne'
            ENNReal.ofReal_ne_top, one_mul]
  intro s
  have h1 := hinv_le s
  rw [smul_apply, smul_eq_mul] at h1
  rw [smul_apply, smul_eq_mul]
  calc ν s = ENNReal.ofReal C * ((ENNReal.ofReal C)⁻¹ * ν s) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal C * (μH[1] : Measure ℂ) s := mul_le_mul_right h1 _

private lemma rnDeriv_ae_le_const {μ σ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {C : ℝ} (hC : 0 ≤ C) (hle : μ ≤ ENNReal.ofReal C • σ) :
    ∀ᵐ ζ ∂σ, μ.rnDeriv σ ζ ≤ ENNReal.ofReal C := by
  have hac : μ ≪ σ := Measure.absolutelyContinuous_of_le_smul hle
  have hstep : ∀ n : ℕ, σ {ζ | ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) ≤ μ.rnDeriv σ ζ} = 0 := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set A : Set ℂ := {ζ | ENNReal.ofReal (C + ε) ≤ μ.rnDeriv σ ζ}
    have hA : MeasurableSet A :=
      measurableSet_le measurable_const (Measure.measurable_rnDeriv μ σ)
    have hlo : ENNReal.ofReal (C + ε) * σ A ≤ μ A := by
      calc ENNReal.ofReal (C + ε) * σ A
          = ∫⁻ _ζ in A, ENNReal.ofReal (C + ε) ∂σ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ ζ in A, μ.rnDeriv σ ζ ∂σ :=
            setLIntegral_mono_ae' hA (Filter.Eventually.of_forall fun _ h ↦ h)
        _ = (σ.withDensity (μ.rnDeriv σ)) A := (withDensity_apply _ hA).symm
        _ = μ A := by rw [Measure.withDensity_rnDeriv_eq μ σ hac]
    have hhi : μ A ≤ ENNReal.ofReal C * σ A := by
      simpa [smul_eq_mul] using hle A
    have hboth : (C + ε) * (σ A).toReal ≤ C * (σ A).toReal := by
      have h1 : ENNReal.ofReal (C + ε) * σ A ≤ ENNReal.ofReal C * σ A := hlo.trans hhi
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top σ A)) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal hC] at h2
      exact h2
    have hzero : (σ A).toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := σ A)]
    exact ((ENNReal.toReal_eq_zero_iff (σ A)).mp hzero).resolve_right (measure_ne_top σ A)
  have hunion : σ (⋃ n : ℕ, {ζ | ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) ≤ μ.rnDeriv σ ζ}) = 0 :=
    measure_iUnion_null hstep
  rw [ae_iff]
  refine measure_mono_null (fun ζ hζ ↦ ?_) hunion
  simp only [not_le] at hζ
  by_cases htop : μ.rnDeriv σ ζ = ⊤
  · exact Set.mem_iUnion.mpr ⟨0, by simp [htop]⟩
  · have hlt : C < (μ.rnDeriv σ ζ).toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hζ
      rwa [ENNReal.toReal_ofReal hC] at this
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    change ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) ≤ μ.rnDeriv σ ζ
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Under standard Lean axioms, bounded Cauchy jump representation on compact subsets of
Ahlfors–David $1$-regular
chord-arc curves: if $\gamma : \mathbb{R} \to \mathbb{C}$ is an $L$-chord-arc parameterization
whose image is Ahlfors–David $1$-regular with constant $D$, and $E \subseteq \mathrm{range}(\gamma)$
is compact, then there exists a constant $C_D > 0$ depending only on $(D, L)$ such that every
bounded holomorphic function $G$ on $E^c$ vanishing at $\infty$ admits a density
$\varphi \in L^\infty(\sigma_E)$ with
$\|\varphi\|_{L^\infty(\sigma_E)} \le C_D \|G\|_{H^\infty(E^c)}$ and
$G(w) = \mathcal{C}_E \varphi(w)$ for all $w \in E^c$. -/
theorem exists_bounded_cauchy_rep_chordArc
    {D L : ℝ} (hD : 1 ≤ D) (hL : 1 ≤ L) {γ : ℝ → ℂ}
    (hγ : IsChordArcCurveParam L γ)
    (hAD : IsAhlforsDavidOneRegularSet D (Set.range γ))
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ Set.range γ) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ G : ℂ → ℂ, IsBoundedHolomorphicOn Eᶜ G →
        Tendsto G (cocompact ℂ) (𝓝 0) →
        ∃ φ : ℂ → ℂ,
          MemLp φ ⊤ (curveArcLengthMeasure E) ∧
          eLpNormEssSup φ (curveArcLengthMeasure E) ≤
            ENNReal.ofReal (C_D * BoundedHolomorphicAlg.supNorm Eᶜ G) ∧
          ∀ w ∈ Eᶜ, G w = offCurveCauchyIntegral E φ w := by
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  let C_car : ℝ := 16384 * D * L ^ 2
  have hC_car_pos : 0 < C_car := by positivity
  refine ⟨2 * C_car, by positivity, fun G hG hG0 ↦ ?_⟩
  let M : ℝ := BoundedHolomorphicAlg.supNorm Eᶜ G
  have hM0 : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg Eᶜ G
  have hGM : ∀ w ∈ Eᶜ, ‖G w‖ ≤ M := fun w hw ↦ BoundedHolomorphicAlg.norm_apply_le_supNorm hG hw
  rcases E.eq_empty_or_nonempty with rfl | _hE_ne
  · refine ⟨0, MemLp.zero, by simp, fun w _ ↦ ?_⟩
    have hdiff : Differentiable ℂ G := differentiableOn_univ.mp (by simpa using hG.differentiableOn)
    rw [offCurveCauchyIntegral_zero]
    exact hdiff.apply_eq_of_tendsto_cocompact w hG0
  obtain ⟨R, hR⟩ := hE_comp.isBounded.subset_closedBall 0
  set R₀ : ℝ := max 2 (2 * R + 2)
  have hER : E ⊆ Metric.closedBall 0 (R₀ / 2) := fun z hz ↦ by
    have h1 := Metric.mem_closedBall.mp (hR hz)
    rw [Metric.mem_closedBall]
    have h2 : R ≤ R₀ / 2 := by
      have : 2 * R + 2 ≤ R₀ := le_max_right 2 _
      linarith
    exact h1.trans h2
  let δ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hδ_le1 : ∀ n : ℕ, δ n ≤ 1 := fun n ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set K₀ : Set ℂ := Metric.closedBall 0 (R₀ / 2 + 4)
  set r_glob : ℝ := max (R₀ / 2 + 5) 4
  have hr_glob : 0 < r_glob := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hK₀_sub : K₀ ⊆ Metric.ball 0 r_glob := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    have : R₀ / 2 + 5 ≤ r_glob := le_max_left _ _
    linarith
  have hsupp_n : ∀ (n : ℕ) (k : Fin 4), scaleMeasure G E R₀ (δ n) k K₀ᶜ = 0 := fun n k ↦ by
    refine scaleMeasure_eq_zero_of_disjoint hER (hδ_pos n) G k
      isClosed_closedBall.measurableSet.compl fun p hp ↦ ?_
    rw [Set.disjoint_compl_right_iff_subset]
    intro ζ hζ
    obtain ⟨e, hesq, heE⟩ := (mem_badCells_iff (hδ_pos n) hER p).mp hp
    have he0 : dist e 0 ≤ R₀ / 2 := Metric.mem_closedBall.mp (hER heE)
    have hζe : dist ζ e ≤ 2 * δ n := gridSq_diam_le hζ hesq
    rw [Metric.mem_closedBall]
    linarith [dist_triangle ζ e 0, hδ_le1 n]
  set C_glob : ℝ := C_car * M * r_glob
  have hC_glob_nonneg : 0 ≤ C_glob := by positivity
  have hmass_n : ∀ (n : ℕ) (k : Fin 4),
      scaleMeasure G E R₀ (δ n) k Set.univ ≤ ENNReal.ofReal C_glob := fun n k ↦ by
    have hδr : δ n ≤ r_glob / 4 := by
      have : (4 : ℝ) ≤ r_glob := le_max_right _ _
      linarith [hδ_le1 n]
    have huniv : scaleMeasure G E R₀ (δ n) k Set.univ = scaleMeasure G E R₀ (δ n) k K₀ := by
      have h1 := measure_add_measure_compl (μ := scaleMeasure G E R₀ (δ n) k) (s := K₀)
        isClosed_closedBall.measurableSet
      rw [hsupp_n n k, add_zero] at h1
      exact h1.symm
    rw [huniv]
    exact (measure_mono hK₀_sub).trans
      (scaleMeasure_ball_le hD hL hγ hAD hE_sub hER (hδ_pos n) hM0 hr_glob hδr hGM k 0)
  have hfin_n : ∀ (n : ℕ) (k : Fin 4), IsFiniteMeasure (scaleMeasure G E R₀ (δ n) k) := fun n k ↦
    ⟨(hmass_n n k).trans_lt ENNReal.ofReal_lt_top⟩
  let μ_fin : ℕ → Fin 4 → FiniteMeasure ℂ := fun n k ↦
    ⟨scaleMeasure G E R₀ (δ n) k, hfin_n n k⟩
  let S_comp : Set (FiniteMeasure ℂ) :=
    {m : FiniteMeasure ℂ | m.mass ≤ C_glob.toNNReal ∧ m K₀ᶜ = 0}
  have hS_comp : IsCompact S_comp :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact C_glob.toNNReal (isCompact_closedBall 0 _)
  let P_comp : Set (Fin 4 → FiniteMeasure ℂ) := Set.pi Set.univ (fun _ ↦ S_comp)
  have hP_comp : IsCompact P_comp := isCompact_univ_pi fun _ ↦ hS_comp
  have hμ_mem : ∀ n : ℕ, μ_fin n ∈ P_comp := fun n k _ ↦ by
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      simpa [μ_fin, ENNReal.ofReal, C_glob] using hmass_n n k
    · exact (FiniteMeasure.null_iff_toMeasure_null (μ_fin n k) K₀ᶜ).mpr (hsupp_n n k)
  have hmap_le : Filter.map μ_fin atTop ≤ 𝓟 P_comp :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hμ_mem))
  obtain ⟨ν, _, hclust⟩ := hP_comp.exists_clusterPt hmap_le
  let F_lim : Filter ℕ := Filter.comap μ_fin (𝓝 ν) ⊓ atTop
  have hF_neBot : F_lim.NeBot := by
    rw [Filter.inf_neBot_iff]
    intro s hs t ht
    rcases Filter.mem_comap.mp hs with ⟨u, hu, hus⟩
    have hne : (u ∩ μ_fin '' t).Nonempty := by
      have hmem : u ∩ μ_fin '' t ∈ 𝓝 ν ⊓ Filter.map μ_fin atTop :=
        Filter.inter_mem_inf hu (Filter.image_mem_map ht)
      exact hclust.nonempty_of_mem hmem
    rcases hne with ⟨_, hyu, n, hnt, rfl⟩
    exact ⟨n, hus hyu, hnt⟩
  have hF_le : F_lim ≤ atTop := inf_le_right
  have hF_tend_prod : Tendsto μ_fin F_lim (𝓝 ν) := tendsto_comap.mono_left inf_le_left
  have hF_tend : ∀ k : Fin 4, Tendsto (fun n ↦ μ_fin n k) F_lim (𝓝 (ν k)) := fun k ↦
    ((continuous_apply k).tendsto ν).comp hF_tend_prod
  let ν_m : Fin 4 → Measure ℂ := fun k ↦ (ν k : Measure ℂ)
  -- Property A: `ν_m k` is supported on `E`
  have hν_supp : ∀ k : Fin 4, ν_m k Eᶜ = 0 := by
    intro k
    have hloc_zero : ∀ z ∈ Eᶜ,
        ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ Eᶜ ∧ ν_m k (Metric.ball z r) = 0 := by
      intro z hz
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hE_comp.isClosed.isOpen_compl z hz
      set r : ℝ := r₂ / 2
      have hr : 0 < r := half_pos hr₂
      have h2r : 2 * r = r₂ := by ring
      have hball2r : Metric.ball z (2 * r) ⊆ Eᶜ := by rwa [h2r]
      refine ⟨r / 2, half_pos hr, (Metric.ball_subset_ball (by linarith)).trans hball2r, ?_⟩
      let g_raw : ℂ → ℝ := fun ζ ↦ max 0 (1 - dist ζ z / r)
      have hg_cont : Continuous g_raw :=
        continuous_const.max
          (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
      have hg_nonneg : ∀ ζ, 0 ≤ g_raw ζ := fun ζ ↦ le_max_left _ _
      have hg_le1 : ∀ ζ, g_raw ζ ≤ 1 := fun ζ ↦
        max_le zero_le_one (sub_le_self 1 (div_nonneg dist_nonneg hr.le))
      let g_bcf : BoundedContinuousFunction ℂ ℝ :=
        BoundedContinuousFunction.mkOfBound ⟨g_raw, hg_cont⟩ 2 fun ζ₁ ζ₂ ↦ by
          change dist (g_raw ζ₁) (g_raw ζ₂) ≤ 2
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [hg_nonneg ζ₁, hg_le1 ζ₂], by linarith [hg_le1 ζ₁, hg_nonneg ζ₂]⟩
      have hev_zero : ∀ᶠ n in F_lim, ∫ ζ, g_bcf ζ ∂(μ_fin n k : Measure ℂ) = 0 := by
        refine hF_le ?_
        filter_upwards [hδ_tend.eventually (gt_mem_nhds (half_pos hr))] with n hδn
        have hball_null : (μ_fin n k : Measure ℂ) (Metric.ball z r) = 0 := by
          refine scaleMeasure_eq_zero_of_disjoint hER (hδ_pos n) G k
            measurableSet_ball fun p hp ↦ ?_
          rw [Set.disjoint_left]
          intro ζ hζ hζB
          obtain ⟨e, hesq, heE⟩ := (mem_badCells_iff (hδ_pos n) hER p).mp hp
          have hez : 2 * r ≤ dist e z := by
            by_contra hlt; push Not at hlt; exact hball2r (Metric.mem_ball.mpr hlt) heE
          have hζe : dist ζ e ≤ 2 * δ n := gridSq_diam_le hζ hesq
          have hζz : dist ζ z < r := Metric.mem_ball.mp hζB
          have htri : dist e z ≤ dist e ζ + dist ζ z := dist_triangle e ζ z
          rw [dist_comm e ζ] at htri
          linarith
        have hae : ∀ᵐ ζ ∂(μ_fin n k : Measure ℂ), ζ ∈ (Metric.ball z r)ᶜ :=
          compl_mem_ae_iff.mpr hball_null
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with ζ hζ
        have hge : r ≤ dist ζ z := not_lt.mp (by simpa [Metric.mem_ball] using hζ)
        have hdiv : 1 ≤ dist ζ z / r := (one_le_div hr).mpr hge
        change max 0 (1 - dist ζ z / r) = 0
        exact max_eq_left (by linarith)
      have htend_g := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hF_tend k)) g_bcf
      have hint_zero : ∫ ζ, g_bcf ζ ∂(ν_m k) = 0 :=
        tendsto_nhds_unique htend_g (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
      have hind_le : ∀ ζ : ℂ,
          (Metric.ball z (r / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) ζ ≤ g_bcf ζ := fun ζ ↦ by
        by_cases hζ : ζ ∈ Metric.ball z (r / 2)
        · rw [Set.indicator_of_mem hζ]
          have h1 : dist ζ z < r / 2 := Metric.mem_ball.mp hζ
          have h2 : dist ζ z / r ≤ 1 / 2 := by
            rw [div_le_iff₀ hr]; linarith
          exact le_max_of_le_right (by linarith)
        · rw [Set.indicator_of_notMem hζ]; exact hg_nonneg ζ
      have hle_zero : (1 / 2 : ℝ) * (ν_m k (Metric.ball z (r / 2))).toReal ≤ 0 := by
        calc (1 / 2 : ℝ) * (ν_m k (Metric.ball z (r / 2))).toReal
            = ∫ ζ, (Metric.ball z (r / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) ζ ∂(ν_m k) := by
              rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
                Measure.real_def, mul_comm]
          _ ≤ ∫ ζ, g_bcf ζ ∂(ν_m k) :=
              integral_mono ((integrable_const _).indicator measurableSet_ball)
                (BoundedContinuousFunction.integrable (ν_m k) g_bcf) hind_le
          _ = 0 := hint_zero
      have htoReal0 : (ν_m k (Metric.ball z (r / 2))).toReal = 0 := by
        linarith [ENNReal.toReal_nonneg (a := ν_m k (Metric.ball z (r / 2)))]
      exact ((ENNReal.toReal_eq_zero_iff _).mp htoReal0).resolve_right (measure_ne_top _ _)
    obtain ⟨𝓑, h𝓑_count, _, h𝓑_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
    let 𝓑' : Set (Set ℂ) := {U ∈ 𝓑 | U ⊆ Eᶜ ∧ ν_m k U = 0}
    have h𝓑'_count : 𝓑'.Countable := h𝓑_count.mono fun _ h ↦ h.1
    have hcov : Eᶜ ⊆ ⋃ U ∈ 𝓑', U := fun z hz ↦ by
      obtain ⟨r, hr, hsub, hnull⟩ := hloc_zero z hz
      obtain ⟨U, hU𝓑, hzU, hUsub⟩ := h𝓑_basis.isOpen_iff.mp isOpen_ball z (Metric.mem_ball_self hr)
      exact Set.mem_biUnion ⟨hU𝓑, hUsub.trans hsub, measure_mono_null hUsub hnull⟩ hzU
    exact measure_mono_null hcov ((measure_biUnion_null_iff h𝓑'_count).mpr fun U hU ↦ hU.2.2)
  -- Property B: Carleson ball bound for `ν_m k`
  have hν_ball : ∀ (k : Fin 4) (z : ℂ) (r : ℝ), 0 < r →
      ν_m k (Metric.ball z r) ≤ ENNReal.ofReal (C_car * M * r) := by
    intro k z r hr
    let g_seq : ℕ → BoundedContinuousFunction ℂ ℝ := fun m ↦
      BoundedContinuousFunction.mkOfBound
        ⟨fun ζ ↦ max 0 (min 1 (((m : ℝ) + 1) * (r - dist ζ z))),
          continuous_const.max (continuous_const.min
            (continuous_const.mul (continuous_const.sub (continuous_id.dist continuous_const))))⟩
        2 fun ζ₁ ζ₂ ↦ by
          have h0 : ∀ ζ, 0 ≤ max (0 : ℝ) (min 1 (((m : ℝ) + 1) * (r - dist ζ z))) :=
            fun _ ↦ le_max_left _ _
          have h1 : ∀ ζ, max (0 : ℝ) (min 1 (((m : ℝ) + 1) * (r - dist ζ z))) ≤ 1 :=
            fun _ ↦ max_le zero_le_one (min_le_left _ _)
          change dist (max 0 (min 1 (((m : ℝ) + 1) * (r - dist ζ₁ z))))
            (max 0 (min 1 (((m : ℝ) + 1) * (r - dist ζ₂ z)))) ≤ 2
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [h0 ζ₁, h1 ζ₂], by linarith [h1 ζ₁, h0 ζ₂]⟩
    have hg_int_le : ∀ m : ℕ, ∫ ζ, g_seq m ζ ∂(ν_m k) ≤ C_car * M * r := by
      intro m
      have htend_m := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hF_tend k)) (g_seq m)
      refine le_of_tendsto htend_m ?_
      refine hF_le ?_
      filter_upwards [hδ_tend.eventually (gt_mem_nhds (show (0 : ℝ) < r / 4 by positivity))] with
        n hδn
      have hle_ind : ∀ ζ : ℂ,
          g_seq m ζ ≤ (Metric.ball z r).indicator (fun _ ↦ (1 : ℝ)) ζ := fun ζ ↦ by
        by_cases hζ : ζ ∈ Metric.ball z r
        · rw [Set.indicator_of_mem hζ]
          exact max_le zero_le_one (min_le_left _ _)
        · rw [Set.indicator_of_notMem hζ]
          have hge : r ≤ dist ζ z := not_lt.mp (by simpa [Metric.mem_ball] using hζ)
          have hnonpos : ((m : ℝ) + 1) * (r - dist ζ z) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          exact max_le le_rfl ((min_le_right _ _).trans hnonpos)
      calc ∫ ζ, g_seq m ζ ∂(μ_fin n k : Measure ℂ)
          ≤ ∫ ζ, (Metric.ball z r).indicator (fun _ ↦ (1 : ℝ)) ζ ∂(μ_fin n k : Measure ℂ) :=
            integral_mono (BoundedContinuousFunction.integrable (μ_fin n k : Measure ℂ) (g_seq m))
              ((integrable_const _).indicator measurableSet_ball) hle_ind
        _ = ((μ_fin n k : Measure ℂ) (Metric.ball z r)).toReal := by
            rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real_def]
        _ ≤ C_car * M * r := by
            have hbd := scaleMeasure_ball_le hD hL hγ hAD hE_sub hER (hδ_pos n) hM0 hr hδn.le
              hGM k z
            have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
            rw [show C_car = 16384 * D * L ^ 2 from rfl,
              ← ENNReal.toReal_ofReal (show 0 ≤ 16384 * D * L ^ 2 * M * r by positivity)]
            exact htr
    have hg_pt : ∀ ζ : ℂ, Tendsto (fun m : ℕ ↦ g_seq m ζ) atTop
        (𝓝 ((Metric.ball z r).indicator (fun _ ↦ (1 : ℝ)) ζ)) := fun ζ ↦ by
      by_cases hζ : ζ ∈ Metric.ball z r
      · rw [Set.indicator_of_mem hζ]
        have hpos : 0 < r - dist ζ z := sub_pos.mpr (Metric.mem_ball.mp hζ)
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - dist ζ z))
        filter_upwards [Filter.Ici_mem_atTop N] with m hm
        have hm' : 1 / (r - dist ζ z) < (m : ℝ) + 1 := by
          have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hge1 : 1 ≤ ((m : ℝ) + 1) * (r - dist ζ z) := by
          have := (div_lt_iff₀ hpos).mp hm'
          linarith
        change (1 : ℝ) = max 0 (min 1 (((m : ℝ) + 1) * (r - dist ζ z)))
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      · rw [Set.indicator_of_notMem hζ]
        have hge : r ≤ dist ζ z := not_lt.mp (by simpa [Metric.mem_ball] using hζ)
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
        change (0 : ℝ) = max 0 (min 1 (((m : ℝ) + 1) * (r - dist ζ z)))
        have hnonpos : ((m : ℝ) + 1) * (r - dist ζ z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        rw [max_eq_left ((min_le_right _ _).trans hnonpos)]
    have htend_ind : Tendsto (fun m : ℕ ↦ ∫ ζ, g_seq m ζ ∂(ν_m k)) atTop
        (𝓝 (∫ ζ, (Metric.ball z r).indicator (fun _ ↦ (1 : ℝ)) ζ ∂(ν_m k))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (g_seq m).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun m ↦ Filter.Eventually.of_forall fun ζ ↦ by
          change ‖max (0 : ℝ) (min 1 (((m : ℝ) + 1) * (r - dist ζ z)))‖ ≤ 1
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _))
        (Filter.Eventually.of_forall hg_pt)
    have htoReal : (ν_m k (Metric.ball z r)).toReal ≤ C_car * M * r := by
      have hlim := le_of_tendsto htend_ind (Filter.Eventually.of_forall hg_int_le)
      rwa [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def] at hlim
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν_m k) _)]
    exact ENNReal.ofReal_le_ofReal htoReal
  -- Property C: Cauchy representation via `ν_m` on `Eᶜ`
  have hν_cauchy : ∀ w ∈ Eᶜ, G w = (2 * Real.pi * I)⁻¹ *
      ∑ k : Fin 4, coeff4 k * ∫ ζ, (ζ - w)⁻¹ ∂(ν_m k) := by
    intro w hw
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hE_comp.isClosed.isOpen_compl w hw
    set d : ℝ := r₂ / 2
    have hd : 0 < d := half_pos hr₂
    have h2d : 2 * d = r₂ := by ring
    have hball2d : Metric.ball w (2 * d) ⊆ Eᶜ := by rwa [h2d]
    let χ : ℂ → ℝ := fun ζ ↦ max 0 (min 1 (2 * dist ζ w / d - 1))
    have hχ_cont : Continuous χ :=
      continuous_const.max (continuous_const.min
        (((continuous_const.mul (continuous_id.dist continuous_const)).div_const d).sub
          continuous_const))
    let f_raw : ℂ → ℂ := fun ζ ↦ (χ ζ : ℂ) * (ζ - w)⁻¹
    have hf_cont : Continuous f_raw := by
      rw [continuous_iff_continuousAt]
      intro ζ₀
      by_cases hlt : dist ζ₀ w < d / 2
      · have hopen : Metric.ball w (d / 2) ∈ 𝓝 ζ₀ := isOpen_ball.mem_nhds hlt
        refine (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) ζ₀).congr ?_
        filter_upwards [hopen] with ζ hζ
        have hneg : 2 * dist ζ w / d - 1 ≤ 0 := by
          have : dist ζ w < d / 2 := Metric.mem_ball.mp hζ
          rw [sub_nonpos, div_le_one hd]; linarith
        have hχ0 : χ ζ = 0 := max_eq_left ((min_le_right _ _).trans hneg)
        simp [f_raw, hχ0]
      · push Not at hlt
        have hne : ζ₀ - w ≠ 0 := by
          intro h0; have : dist ζ₀ w = 0 := by rw [sub_eq_zero.mp h0, dist_self]
          linarith
        exact (Complex.continuous_ofReal.comp hχ_cont).continuousAt.mul
          ((continuousAt_id.sub continuousAt_const).inv₀ hne)
    have hf_norm : ∀ ζ : ℂ, ‖f_raw ζ‖ ≤ 2 / d := fun ζ ↦ by
      by_cases hlt : dist ζ w ≤ d / 2
      · have hneg : 2 * dist ζ w / d - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one hd]; linarith
        have hχ0 : χ ζ = 0 := max_eq_left ((min_le_right _ _).trans hneg)
        simp only [f_raw, hχ0, Complex.ofReal_zero, zero_mul, norm_zero]
        positivity
      · push Not at hlt
        have hχ1 : |χ ζ| ≤ 1 := by
          rw [abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, ← dist_eq_norm]
        calc |χ ζ| * (dist ζ w)⁻¹ ≤ 1 * (d / 2)⁻¹ :=
              mul_le_mul hχ1 (inv_anti₀ (half_pos hd) hlt.le) (inv_nonneg.mpr dist_nonneg)
                zero_le_one
          _ = 2 / d := by field_simp [hd.ne']
    let f_bcf : BoundedContinuousFunction ℂ ℂ :=
      BoundedContinuousFunction.mkOfBound ⟨f_raw, hf_cont⟩ (4 / d) fun ζ₁ ζ₂ ↦ by
        rw [dist_eq_norm]
        calc ‖f_raw ζ₁ - f_raw ζ₂‖ ≤ ‖f_raw ζ₁‖ + ‖f_raw ζ₂‖ := norm_sub_le _ _
          _ ≤ 2 / d + 2 / d := add_le_add (hf_norm ζ₁) (hf_norm ζ₂)
          _ = 4 / d := by ring
    have hf_eq : ∀ ζ : ℂ, d ≤ dist ζ w → f_bcf ζ = (ζ - w)⁻¹ := fun ζ hζ ↦ by
      have hge1 : 1 ≤ 2 * dist ζ w / d - 1 := by
        rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hd]; linarith
      have hχ1 : χ ζ = 1 := by
        change max 0 (min 1 (2 * dist ζ w / d - 1)) = 1
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      change (χ ζ : ℂ) * (ζ - w)⁻¹ = (ζ - w)⁻¹
      rw [hχ1, Complex.ofReal_one, one_mul]
    have htend_sum : Tendsto
        (fun n : ℕ ↦ (2 * Real.pi * I)⁻¹ *
          ∑ k : Fin 4, coeff4 k * ∫ ζ, f_bcf ζ ∂(μ_fin n k : Measure ℂ))
        F_lim
        (𝓝 ((2 * Real.pi * I)⁻¹ * ∑ k : Fin 4, coeff4 k * ∫ ζ, f_bcf ζ ∂(ν_m k))) := by
      refine Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun k _ ↦ ?_)
      exact Tendsto.const_mul _
        ((FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (hF_tend k) f_bcf)
    have hev_eq : ∀ᶠ n in F_lim,
        G w = (2 * Real.pi * I)⁻¹ *
          ∑ k : Fin 4, coeff4 k * ∫ ζ, f_bcf ζ ∂(μ_fin n k : Measure ℂ) := by
      refine hF_le ?_
      filter_upwards [hδ_tend.eventually (gt_mem_nhds (half_pos hd))] with n hδn
      exact scaleMeasure_cauchy hE_comp hER (hδ_pos n) hM0 hG hGM hG0 hd hball2d
        (by linarith) f_bcf.continuous hf_eq
    have hlim_f : G w = (2 * Real.pi * I)⁻¹ *
        ∑ k : Fin 4, coeff4 k * ∫ ζ, f_bcf ζ ∂(ν_m k) :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hev_eq) htend_sum
    rw [hlim_f]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have haeE : ∀ᵐ ζ ∂(ν_m k), ζ ∈ E := by
      rw [ae_iff]; exact hν_supp k
    refine integral_congr_ae ?_
    filter_upwards [haeE] with ζ hζE
    have hdist : d ≤ dist ζ w := by
      by_contra hlt; push Not at hlt
      exact hball2d (Metric.mem_ball.mpr (by linarith)) hζE
    exact hf_eq ζ hdist
  -- Step 5: Hausdorff domination and Radon–Nikodym differentiation
  let σ : Measure ℂ := curveArcLengthMeasure E
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le two_pos (le_max_left 2 _)
  have hσ_fin : IsFiniteMeasure σ := by
    refine ⟨?_⟩
    rw [curveArcLengthMeasure_univ]
    have hsub : E ⊆ Set.range γ ∩ Metric.ball 0 (R₀ / 2 + 1) := fun z hz ↦
      ⟨hE_sub hz, Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp (hER hz))
        (by linarith))⟩
    calc (μH[1] : Measure ℂ) E
        ≤ (μH[1] : Measure ℂ) (Set.range γ ∩ Metric.ball 0 (R₀ / 2 + 1)) := measure_mono hsub
      _ = curveArcLengthMeasure (Set.range γ) (Metric.ball 0 (R₀ / 2 + 1)) := by
          rw [curveArcLengthMeasure_def, Measure.restrict_apply measurableSet_ball, Set.inter_comm]
      _ ≤ ENNReal.ofReal (64 * D * (R₀ / 2 + 1)) :=
          curveArcLengthMeasure_ball_le hAD 0 (by positivity)
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hν_le_σ : ∀ k : Fin 4, ν_m k ≤ ENNReal.ofReal (C_car * M) • σ := by
    intro k
    have hleH := measure_le_hausdorffMeasure_one_of_ball_le (ν_m k) (by positivity) (hν_ball k)
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have hrest : ν_m k s = ν_m k (s ∩ E) := by
      have h1 := measure_inter_add_sdiff (μ := ν_m k) s hE_comp.isClosed.measurableSet
      have h2 : ν_m k (s \ E) = 0 := measure_mono_null (Set.sdiff_subset_compl s E) (hν_supp k)
      rw [h2, add_zero] at h1
      exact h1.symm
    rw [hrest, smul_apply, smul_eq_mul, show σ = curveArcLengthMeasure E from rfl,
      curveArcLengthMeasure_def, Measure.restrict_apply hs]
    simpa [smul_apply, smul_eq_mul] using hleH (s ∩ E)
  have hν_ac : ∀ k : Fin 4, ν_m k ≪ σ := fun k ↦
    Measure.absolutelyContinuous_of_le_smul (hν_le_σ k)
  let g_rn : Fin 4 → ℂ → ℝ := fun k ζ ↦ ((ν_m k).rnDeriv σ ζ).toReal
  have hg_meas : ∀ k : Fin 4, Measurable (g_rn k) := fun k ↦
    (Measure.measurable_rnDeriv (ν_m k) σ).ennreal_toReal
  have hg_ae_le : ∀ k : Fin 4, ∀ᵐ ζ ∂σ, 0 ≤ g_rn k ζ ∧ g_rn k ζ ≤ C_car * M := fun k ↦ by
    filter_upwards [rnDeriv_ae_le_const (by positivity) (hν_le_σ k)] with ζ hζ
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa [g_rn, ENNReal.toReal_ofReal (show 0 ≤ C_car * M by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hζ
  let φ : ℂ → ℂ := fun ζ ↦
    ((g_rn 0 ζ - g_rn 1 ζ : ℝ) : ℂ) + I * ((g_rn 2 ζ - g_rn 3 ζ : ℝ) : ℂ)
  have hφ_meas : Measurable φ :=
    (Complex.continuous_ofReal.measurable.comp ((hg_meas 0).sub (hg_meas 1))).add
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp ((hg_meas 2).sub (hg_meas 3))))
  have hφ_ae_bound : ∀ᵐ ζ ∂σ, ‖φ ζ‖ ≤ 2 * C_car * M := by
    filter_upwards [hg_ae_le 0, hg_ae_le 1, hg_ae_le 2, hg_ae_le 3] with ζ h0 h1 h2 h3
    have habs01 : |g_rn 0 ζ - g_rn 1 ζ| ≤ C_car * M :=
      abs_le.mpr ⟨by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩
    have habs23 : |g_rn 2 ζ - g_rn 3 ζ| ≤ C_car * M :=
      abs_le.mpr ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    calc ‖φ ζ‖
        ≤ ‖((g_rn 0 ζ - g_rn 1 ζ : ℝ) : ℂ)‖ + ‖I * ((g_rn 2 ζ - g_rn 3 ζ : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |g_rn 0 ζ - g_rn 1 ζ| + |g_rn 2 ζ - g_rn 3 ζ| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ C_car * M + C_car * M := add_le_add habs01 habs23
      _ = 2 * C_car * M := by ring
  refine ⟨φ, memLp_top_of_bound hφ_meas.aestronglyMeasurable (2 * C_car * M) hφ_ae_bound,
    eLpNormEssSup_le_of_ae_bound hφ_ae_bound, fun w hw ↦ ?_⟩
  rw [hν_cauchy w hw, offCurveCauchyIntegral_apply]
  congr 1
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hE_comp.isClosed.isOpen_compl w hw
  have hinv_bd : ∀ᵐ ζ ∂σ, ‖(ζ - w)⁻¹‖ ≤ r₀⁻¹ := by
    rw [show σ = (μH[1] : Measure ℂ).restrict E from rfl,
      ae_restrict_iff' hE_comp.isClosed.measurableSet]
    refine Filter.Eventually.of_forall fun ζ hζE ↦ ?_
    have hge : r₀ ≤ ‖ζ - w‖ := by
      by_contra hlt; push Not at hlt
      exact hball₀ (Metric.mem_ball.mpr (by rwa [dist_eq_norm])) hζE
    rw [norm_inv]
    exact inv_anti₀ hr₀ hge
  have hint_rn : ∀ k : Fin 4,
      Integrable (fun ζ : ℂ ↦ coeff4 k * ((g_rn k ζ : ℂ) * (ζ - w)⁻¹)) σ := fun k ↦ by
    have hmeas_k : Measurable (fun ζ : ℂ ↦ coeff4 k * ((g_rn k ζ : ℂ) * (ζ - w)⁻¹)) :=
      measurable_const.mul ((Complex.continuous_ofReal.measurable.comp (hg_meas k)).mul
        ((measurable_id.sub measurable_const).inv))
    refine (integrable_const (C_car * M * r₀⁻¹)).mono' hmeas_k.aestronglyMeasurable ?_
    filter_upwards [hg_ae_le k, hinv_bd] with ζ hk hinv
    have hc4 : ‖coeff4 k‖ = 1 := by fin_cases k <;> simp [coeff4]
    rw [norm_mul, hc4, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk.1]
    exact mul_le_mul hk.2 hinv (norm_nonneg _) (by positivity)
  have hrn_int : ∀ k : Fin 4,
      coeff4 k * ∫ ζ, (ζ - w)⁻¹ ∂(ν_m k) =
        ∫ ζ, coeff4 k * ((g_rn k ζ : ℂ) * (ζ - w)⁻¹) ∂σ := fun k ↦ by
    have hlt_top : ∀ᵐ ζ ∂σ, (ν_m k).rnDeriv σ ζ < ⊤ := Measure.rnDeriv_lt_top (ν_m k) σ
    rw [← Measure.withDensity_rnDeriv_eq (ν_m k) σ (hν_ac k),
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv (ν_m k) σ) hlt_top,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp [g_rn, Complex.real_smul]
  simp_rw [hrn_int]
  rw [← integral_finsetSum Finset.univ (fun k _ ↦ hint_rn k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [Fin.sum_univ_four]
  simp only [coeff4, φ, div_eq_mul_inv]
  push_cast
  ring

end HausdorffAndMainTheorem

end Complex
