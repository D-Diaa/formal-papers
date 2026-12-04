module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial $(C, \alpha)$-Goodness and One-Dimensional Interval Covering

Under standard Lean axioms, real-analytic and polynomial covering foundations for the
one-dimensional
Dani–Margulis / Kleinbock–Margulis quantitative non-divergence theorem:

1. **One-dimensional finite interval subcovering with multiplicity $\le 2$**: any finite family of
   open subintervals of $(u, w)$ admits a subfamily with the same union whose lengths sum to at
   most $2(w - u)$.
2. **Maximal polynomial sublevel intervals**: for a real polynomial $P$ with $P(t) < 0$ at
   $t \in (u, w)$, explicit endpoint formulas via `P.roots` produce the maximal open sublevel
   interval $(L, R) \subseteq (u, w)$ containing $t$, and only finitely many such intervals occur.
3. **Remez / Kleinbock–Margulis $(C, \alpha)$-goodness for real polynomials**: any real polynomial
   $P$ of degree $\le D$ ($D \ge 1$) satisfies the $(C_D, 1/D)$-good bound on every bounded closed
   interval $[a, b]$, proved via Lagrange interpolation at $D + 1$ measure-separated nodes, and
   hence $\sqrt{Q}$ is $(C_D, 2/D)$-good for every nonnegative polynomial $Q$ of degree $\le D$.

## Main declarations

- `Dynamics.exists_interval_subcover_sum_length_le`: finite 1D open-interval covering with
  multiplicity at most $2$.
- `Dynamics.polySublevelLeft`, `Dynamics.polySublevelRight`,
  `Dynamics.polySublevel_spec`, `Dynamics.polySublevel_maximal`,
  `Dynamics.finite_range_polySublevel`: maximal open sublevel intervals of real polynomials.
- `Dynamics.volume_real_poly_lt_le`: $(C_D, 1/D)$-good estimate for real polynomials of degree
  $\le D$.
- `Dynamics.volume_real_sqrt_poly_lt_le`: $(C_D, 2/D)$-good estimate for square roots of
  nonnegative polynomials of degree $\le D$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Polynomial

namespace Dynamics

/-! ### 1. Finite one-dimensional open-interval covering with multiplicity at most 2 -/

section IntervalCovering

private lemma exists_minimal_interval_subcover (I : Finset (ℝ × ℝ)) :
    ∃ I' : Finset (ℝ × ℝ), I' ⊆ I ∧
      (⋃ p ∈ I', Ioo p.1 p.2) = (⋃ p ∈ I, Ioo p.1 p.2) ∧
      ∀ p ∈ I', (⋃ q ∈ I'.erase p, Ioo q.1 q.2) ≠ (⋃ q ∈ I, Ioo q.1 q.2) := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ I' : Finset (ℝ × ℝ), I' ⊆ I ∧ I'.card = k ∧
      (⋃ p ∈ I', Ioo p.1 p.2) = (⋃ p ∈ I, Ioo p.1 p.2)
  have hex : ∃ k, P k := ⟨I.card, I, Finset.Subset.rfl, rfl, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨I', hsub, hcard, hunion⟩ := Nat.find_spec hex
  refine ⟨I', hsub, hunion, fun p hp heq ↦ ?_⟩
  have hlt : (I'.erase p).card < k₀ := by
    rw [Finset.card_erase_of_mem hp, hcard]
    exact Nat.sub_lt (hcard ▸ Finset.card_pos.mpr ⟨p, hp⟩) zero_lt_one
  exact Nat.find_min hex hlt ⟨I'.erase p, (Finset.erase_subset p I').trans hsub, rfl, heq⟩

private lemma card_filter_mem_Ioo_le_two {I' : Finset (ℝ × ℝ)}
    (hmin : ∀ p ∈ I', (⋃ q ∈ I'.erase p, Ioo q.1 q.2) ≠ (⋃ q ∈ I', Ioo q.1 q.2))
    (x : ℝ) :
    (I'.filter fun p ↦ x ∈ Ioo p.1 p.2).card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  let S := I'.filter fun p ↦ x ∈ Ioo p.1 p.2
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by dsimp only [S]; omega)
  obtain ⟨pL, hpL_mem, hpL_min⟩ := S.exists_min_image Prod.fst hS_ne
  obtain ⟨pR, hpR_mem, hpR_max⟩ := S.exists_max_image Prod.snd hS_ne
  have hcard_le : ({pL, pR} : Finset (ℝ × ℝ)).card ≤ 2 := Finset.card_le_two
  have hne_sdiff : (S \ {pL, pR}).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle2 : S.card ≤ 2 := (Finset.card_le_card hemp).trans hcard_le
    dsimp only [S] at hle2
    omega
  obtain ⟨pM, hpM_sdiff⟩ := hne_sdiff
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hpM_sdiff
  obtain ⟨hpM_mem, hpM_neL, hpM_neR⟩ := hpM_sdiff
  have hpL_I : pL ∈ I' := (Finset.mem_filter.mp hpL_mem).1
  have hpR_I : pR ∈ I' := (Finset.mem_filter.mp hpR_mem).1
  have hpM_I : pM ∈ I' := (Finset.mem_filter.mp hpM_mem).1
  have hxL : pL.1 < x ∧ x < pL.2 := (Finset.mem_filter.mp hpL_mem).2
  have hxR : pR.1 < x ∧ x < pR.2 := (Finset.mem_filter.mp hpR_mem).2
  have hL_le : pL.1 ≤ pM.1 := hpL_min pM hpM_mem
  have hM_le : pM.2 ≤ pR.2 := hpR_max pM hpM_mem
  have hsub_M : Ioo pM.1 pM.2 ⊆ Ioo pL.1 pL.2 ∪ Ioo pR.1 pR.2 := fun y hy ↦ by
    rcases le_total y x with hyx | hxy
    · exact Or.inl ⟨lt_of_le_of_lt hL_le hy.1, lt_of_le_of_lt hyx hxL.2⟩
    · exact Or.inr ⟨lt_of_lt_of_le hxR.1 hxy, lt_of_lt_of_le hy.2 hM_le⟩
  refine hmin pM hpM_I (Subset.antisymm
    (biUnion_subset_biUnion_left fun q hq ↦ Finset.mem_of_mem_erase hq) ?_)
  refine iUnion₂_subset fun q hq y hy ↦ ?_
  by_cases hqM : q = pM
  · subst hqM
    rcases hsub_M hy with hyL | hyR
    · exact mem_biUnion (Finset.mem_erase.mpr ⟨Ne.symm hpM_neL, hpL_I⟩) hyL
    · exact mem_biUnion (Finset.mem_erase.mpr ⟨Ne.symm hpM_neR, hpR_I⟩) hyR
  · exact mem_biUnion (Finset.mem_erase.mpr ⟨hqM, hq⟩) hy

/-- Any finite collection of open subintervals of `(u, w)` admits a subcollection with the exact
same union whose lengths sum to at most `2 * (w - u)`. -/
theorem exists_interval_subcover_sum_length_le {u w : ℝ} (huw : u ≤ w) (I : Finset (ℝ × ℝ))
    (hI : ∀ p ∈ I, u ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ w) :
    ∃ I' : Finset (ℝ × ℝ), I' ⊆ I ∧
      (⋃ p ∈ I', Ioo p.1 p.2) = (⋃ p ∈ I, Ioo p.1 p.2) ∧
      ∑ p ∈ I', (p.2 - p.1) ≤ 2 * (w - u) := by
  classical
  obtain ⟨I', hsub, hunion, hmin⟩ := exists_minimal_interval_subcover I
  have hmin' : ∀ p ∈ I', (⋃ q ∈ I'.erase p, Ioo q.1 q.2) ≠ (⋃ q ∈ I', Ioo q.1 q.2) :=
    fun p hp ↦ hunion.symm ▸ hmin p hp
  have hpt (x : ℝ) :
      ∑ p ∈ I', (Ioo p.1 p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤
        (Ioo u w).indicator (fun _ ↦ (2 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ Ioo u w
    · rw [indicator_of_mem hx]
      calc ∑ p ∈ I', (Ioo p.1 p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
          = ∑ p ∈ I'.filter (fun p ↦ x ∈ Ioo p.1 p.2), (1 : ℝ≥0∞) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : x ∈ Ioo p.1 p.2 <;> simp [hp]
        _ = ((I'.filter (fun p ↦ x ∈ Ioo p.1 p.2)).card : ℝ≥0∞) := by simp
        _ ≤ (2 : ℝ≥0∞) := by exact_mod_cast card_filter_mem_Ioo_le_two hmin' x
    · rw [indicator_of_notMem hx]
      have hzero : ∀ p ∈ I', (Ioo p.1 p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := fun p hp ↦ by
        apply indicator_of_notMem
        intro hxp
        have hp' := hI p (hsub hp)
        exact hx ⟨lt_of_le_of_lt hp'.1 hxp.1, lt_of_lt_of_le hxp.2 hp'.2.2⟩
      simp [Finset.sum_eq_zero hzero]
  have hint := lintegral_mono (μ := volume) hpt
  rw [lintegral_finsetSum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioo] at hint
  simp only [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, one_mul] at hint
  have hfin_lhs : ∑ p ∈ I', ENNReal.ofReal (p.2 - p.1) =
      ENNReal.ofReal (∑ p ∈ I', (p.2 - p.1)) :=
    (ENNReal.ofReal_sum_of_nonneg fun p hp ↦ sub_nonneg.mpr (hI p (hsub hp)).2.1).symm
  have hfin_rhs : (2 : ℝ≥0∞) * ENNReal.ofReal (w - u) = ENNReal.ofReal (2 * (w - u)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_mul (by norm_num)]
  rw [hfin_lhs, hfin_rhs] at hint
  refine ⟨I', hsub, hunion, (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hint⟩

end IntervalCovering

/-! ### 2. Maximal open sublevel intervals of real polynomials -/

section PolynomialSublevel

/-- Left endpoint of the maximal open subinterval of `(u, w)` containing `t` on which `P < 0`. -/
noncomputable def polySublevelLeft (P : ℝ[X]) (u t : ℝ) : ℝ :=
  ({u} ∪ P.roots.toFinset.filter fun r ↦ u < r ∧ r < t).max'
    ⟨u, Finset.mem_union_left _ (Finset.mem_singleton_self u)⟩

/-- Right endpoint of the maximal open subinterval of `(u, w)` containing `t` on which `P < 0`. -/
noncomputable def polySublevelRight (P : ℝ[X]) (w t : ℝ) : ℝ :=
  ({w} ∪ P.roots.toFinset.filter fun r ↦ t < r ∧ r < w).min'
    ⟨w, Finset.mem_union_left _ (Finset.mem_singleton_self w)⟩

/-- Structural specification of `(polySublevelLeft P u t, polySublevelRight P w t)`. -/
theorem polySublevel_spec {P : ℝ[X]} {u w t : ℝ} (ht : t ∈ Ioo u w) (hPt : P.eval t < 0) :
    let L := polySublevelLeft P u t
    let R := polySublevelRight P w t
    u ≤ L ∧ L < t ∧ t < R ∧ R ≤ w ∧
      (∀ s ∈ Ioo L R, P.eval s < 0) ∧
      (∀ s ∈ Icc L R, P.eval s ≤ 0) ∧
      (u < L → P.eval L = 0) ∧
      (R < w → P.eval R = 0) := by
  intro L R
  have hPne : P ≠ 0 := fun h0 ↦ by simp [h0] at hPt
  have huL : u ≤ L := Finset.le_max' _ _ (Finset.mem_union_left _ (Finset.mem_singleton_self u))
  have hLt : L < t := (Finset.max'_lt_iff _ _).mpr fun r hr ↦ by
    rcases Finset.mem_union.mp hr with hr | hr
    · rw [Finset.mem_singleton.mp hr]; exact ht.1
    · exact (Finset.mem_filter.mp hr).2.2
  have htR : t < R := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    rcases Finset.mem_union.mp hr with hr | hr
    · rw [Finset.mem_singleton.mp hr]; exact ht.2
    · exact (Finset.mem_filter.mp hr).2.1
  have hRw : R ≤ w := Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_singleton_self w))
  have hno_root : ∀ s ∈ Ioo L R, P.eval s ≠ 0 := fun s hs h0 ↦ by
    have hs_root : s ∈ P.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr h0)
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hle : s ≤ L := Finset.le_max' _ _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hs_root, lt_of_le_of_lt huL hs.1, hst⟩))
      linarith [hs.1]
    · linarith
    · have hge : R ≤ s := Finset.min'_le _ _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hs_root, hts, lt_of_lt_of_le hs.2 hRw⟩))
      linarith [hs.2]
  have hneg : ∀ s ∈ Ioo L R, P.eval s < 0 := fun s hs ↦ by
    by_contra hge
    push Not at hge
    have hpos : 0 < P.eval s := lt_of_le_of_ne hge (hno_root s hs).symm
    rcases le_total s t with hst | hts
    · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc' hst P.continuous.continuousOn
        ⟨hPt.le, hpos.le⟩
      exact hno_root c ⟨lt_of_lt_of_le hs.1 hcI.1, lt_of_le_of_lt hcI.2 htR⟩ hc0
    · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc hts P.continuous.continuousOn
        ⟨hPt.le, hpos.le⟩
      exact hno_root c ⟨lt_of_lt_of_le hLt hcI.1, lt_of_le_of_lt hcI.2 hs.2⟩ hc0
  have hnonpos : ∀ s ∈ Icc L R, P.eval s ≤ 0 := fun s hs ↦ by
    by_cases hs' : s ∈ Ioo L R
    · exact (hneg s hs').le
    · have hclos : s ∈ closure (Ioo L R) := by
        rw [closure_Ioo (lt_trans hLt htR).ne]; exact hs
      exact (isClosed_le P.continuous continuous_const).closure_subset_iff.mpr
        (fun x hx ↦ (hneg x hx).le) hclos
  have hL0 : u < L → P.eval L = 0 := fun huL_lt ↦ by
    have hmem := Finset.max'_mem ({u} ∪ P.roots.toFinset.filter fun r ↦ u < r ∧ r < t)
      ⟨u, Finset.mem_union_left _ (Finset.mem_singleton_self u)⟩
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · exfalso; exact huL_lt.ne' (Finset.mem_singleton.mp hmem)
    · exact (Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hmem).1)
  have hR0 : R < w → P.eval R = 0 := fun hRw_lt ↦ by
    have hmem := Finset.min'_mem ({w} ∪ P.roots.toFinset.filter fun r ↦ t < r ∧ r < w)
      ⟨w, Finset.mem_union_left _ (Finset.mem_singleton_self w)⟩
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · exfalso; exact hRw_lt.ne (Finset.mem_singleton.mp hmem)
    · exact (Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hmem).1)
  exact ⟨huL, hLt, htR, hRw, hneg, hnonpos, hL0, hR0⟩

/-- Any open subinterval `(a', b') ⊆ (u, w)` containing `t` on which `P < 0` is contained in
`(polySublevelLeft P u t, polySublevelRight P w t)`. -/
theorem polySublevel_maximal {P : ℝ[X]} {u w t a' b' : ℝ} (ht : t ∈ Ioo u w) (hPt : P.eval t < 0)
    (hua' : u ≤ a') (hb'w : b' ≤ w) (hta' : a' < t) (htb' : t < b')
    (hneg : ∀ s ∈ Ioo a' b', P.eval s < 0) :
    polySublevelLeft P u t ≤ a' ∧ b' ≤ polySublevelRight P w t := by
  have hspec := polySublevel_spec ht hPt
  refine ⟨?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    have hL0 : P.eval (polySublevelLeft P u t) = 0 := hspec.2.2.2.2.2.2.1 (lt_of_le_of_lt hua' hgt)
    have hLneg : P.eval (polySublevelLeft P u t) < 0 := hneg _ ⟨hgt, lt_trans hspec.2.1 htb'⟩
    linarith
  · by_contra hgt
    push Not at hgt
    have hR0 : P.eval (polySublevelRight P w t) = 0 := hspec.2.2.2.2.2.2.2 (lt_of_lt_of_le hgt hb'w)
    have hRneg : P.eval (polySublevelRight P w t) < 0 := hneg _ ⟨lt_trans hta' hspec.2.2.1, hgt⟩
    linarith

/-- As `t` varies over `{t ∈ Ioo u w | P.eval t < 0}`, only finitely many maximal sublevel
intervals `(polySublevelLeft P u t, polySublevelRight P w t)` arise. -/
theorem finite_range_polySublevel (P : ℝ[X]) (u w : ℝ) :
    ((fun t : ℝ ↦ (polySublevelLeft P u t, polySublevelRight P w t)) ''
      {t ∈ Ioo u w | P.eval t < 0}).Finite := by
  let S₁ : Finset ℝ := insert u P.roots.toFinset
  let S₂ : Finset ℝ := insert w P.roots.toFinset
  refine ((S₁ ×ˢ S₂ : Finset (ℝ × ℝ)).finite_toSet).subset ?_
  rintro _ ⟨t, _, rfl⟩
  simp only [Finset.coe_product, Finset.mem_coe, mem_prod]
  constructor
  · have hmem := Finset.max'_mem ({u} ∪ P.roots.toFinset.filter fun r ↦ u < r ∧ r < t)
      ⟨u, Finset.mem_union_left _ (Finset.mem_singleton_self u)⟩
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · change polySublevelLeft P u t ∈ S₁
      rw [show polySublevelLeft P u t = u from Finset.mem_singleton.mp hmem]
      exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hmem).1
  · have hmem := Finset.min'_mem ({w} ∪ P.roots.toFinset.filter fun r ↦ t < r ∧ r < w)
      ⟨w, Finset.mem_union_left _ (Finset.mem_singleton_self w)⟩
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · change polySublevelRight P w t ∈ S₂
      rw [show polySublevelRight P w t = w from Finset.mem_singleton.mp hmem]
      exact Finset.mem_insert_self w _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hmem).1

end PolynomialSublevel

/-! ### 3. Remez / Kleinbock–Margulis $(C, \alpha)$-goodness for real polynomials -/

section PolynomialGoodness

private lemma exists_well_spaced_nodes {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hE_sub : E ⊆ Icc a b) (hE_meas : MeasurableSet E)
    (hm_pos : 0 < volume.real E) (D : ℕ) :
    ∃ x : Fin (D + 1) → ℝ,
      (∀ k, x k ∈ E) ∧
      ∀ i j : Fin (D + 1), i ≠ j → volume.real E / (2 * (D : ℝ) + 1) ≤ |x i - x j| := by
  let m : ℝ := volume.real E
  let g : ℝ → ℝ := fun t ↦ volume.real (E ∩ Icc a t)
  have hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono hE_sub)
  have hga : g a = 0 := by
    have hsub : E ∩ Icc a a ⊆ {a} := fun t ht ↦ by
      have := ht.2; simp only [Icc_self, mem_singleton_iff] at this; exact this
    have hle : volume (E ∩ Icc a a) ≤ volume ({a} : Set ℝ) := measure_mono hsub
    simp only [Real.volume_singleton, nonpos_iff_eq_zero] at hle
    dsimp only [g]; rw [Measure.real, hle]; simp
  have hgb : g b = m := by
    dsimp only [g, m]; rw [inter_eq_left.mpr hE_sub]
  have hg_diff {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) :
      g y - g x = volume.real (E ∩ Ioc x y) := by
    have hdisj : Disjoint (E ∩ Icc a x) (E ∩ Ioc x y) :=
      Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1)
    have hunion : E ∩ Icc a y = (E ∩ Icc a x) ∪ (E ∩ Ioc x y) := by
      rw [← inter_union_distrib_left, Icc_union_Ioc_eq_Icc hax hxy]
    have hfin1 : volume (E ∩ Icc a x) ≠ ⊤ :=
      ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)
    have hfin2 : volume (E ∩ Ioc x y) ≠ ⊤ :=
      ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)
    have hadd : g y = g x + volume.real (E ∩ Ioc x y) := by
      dsimp only [g]
      rw [hunion, measureReal_union hdisj (hE_meas.inter measurableSet_Ioc) hfin1 hfin2]
    linarith
  have hg_mono {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) : g x ≤ g y := by
    have := hg_diff hax hxy
    linarith [measureReal_nonneg (μ := volume) (s := E ∩ Ioc x y)]
  have hg_lip {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) : g y - g x ≤ y - x := by
    rw [hg_diff hax hxy]
    calc volume.real (E ∩ Ioc x y) ≤ volume.real (Ioc x y) :=
          measureReal_mono inter_subset_right (by simp)
      _ = y - x := Real.volume_real_Ioc_of_le hxy
  let q : ℝ → ℝ := fun y ↦ sInf {x ∈ Icc a b | y ≤ g x}
  have hq_mem {y : ℝ} (hy0 : 0 ≤ y) (hym : y ≤ m) :
      q y ∈ Icc a b ∧ g (q y) = y := by
    let S := {x ∈ Icc a b | y ≤ g x}
    have hbS : b ∈ S := ⟨right_mem_Icc.mpr hab.le, by rwa [hgb]⟩
    have hSne : S.Nonempty := ⟨b, hbS⟩
    have hSbdd : BddBelow S := ⟨a, fun x hx ↦ hx.1.1⟩
    have hqa : a ≤ q y := le_csInf hSne fun x hx ↦ hx.1.1
    have hqb : q y ≤ b := csInf_le hSbdd hbS
    have hge : y ≤ g (q y) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (q y) hε)
      have hqx : q y ≤ x := csInf_le hSbdd hxS
      linarith [hxS.2, hg_lip hqa hqx]
    have hle : g (q y) ≤ y := by
      by_cases hqa_eq : q y = a
      · rw [hqa_eq, hga]; exact hy0
      · have hqa_lt : a < q y := lt_of_le_of_ne hqa (Ne.symm hqa_eq)
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let x := max a (q y - ε)
        have hax : a ≤ x := le_max_left _ _
        have hxq : x < q y := max_lt hqa_lt (by linarith)
        have hgx_lt : g x < y := by
          by_contra hxge; push Not at hxge
          have hxS : x ∈ S := ⟨⟨hax, hxq.le.trans hqb⟩, hxge⟩
          exact not_le_of_gt hxq (csInf_le hSbdd hxS)
        have hqx_le : q y - x ≤ ε := by
          have : q y - ε ≤ x := le_max_right _ _
          linarith
        linarith [hg_lip hax hxq.le]
    exact ⟨⟨hqa, hqb⟩, le_antisymm hle hge⟩
  have hq_mono {y₁ y₂ : ℝ} (h12 : y₁ ≤ y₂) (hy₂m : y₂ ≤ m) : q y₁ ≤ q y₂ := by
    refine csInf_le_csInf ⟨a, fun x hx ↦ hx.1.1⟩
      ⟨b, right_mem_Icc.mpr hab.le, by rwa [hgb]⟩ ?_
    exact fun x hx ↦ ⟨hx.1, h12.trans hx.2⟩
  let denom : ℝ := 2 * (D : ℝ) + 1
  have hdenom_pos : 0 < denom := by positivity
  have hnode : ∀ k : Fin (D + 1),
      ∃ x ∈ E, q ((2 * (k : ℝ)) / denom * m) < x ∧ x ≤ q ((2 * (k : ℝ) + 1) / denom * m) := by
    intro k
    have hk_le : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hy1_nn : 0 ≤ (2 * (k : ℝ)) / denom * m := by positivity
    have hy2_le : (2 * (k : ℝ) + 1) / denom * m ≤ m := by
      have hfrac : (2 * (k : ℝ) + 1) / denom ≤ 1 :=
        (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
      nlinarith [hm_pos]
    have hy1_le : (2 * (k : ℝ)) / denom * m ≤ (2 * (k : ℝ) + 1) / denom * m := by
      gcongr; linarith
    have hq1 := hq_mem hy1_nn (hy1_le.trans hy2_le)
    have hq2 := hq_mem (hy1_nn.trans hy1_le) hy2_le
    have hle12 : q ((2 * (k : ℝ)) / denom * m) ≤ q ((2 * (k : ℝ) + 1) / denom * m) :=
      hq_mono hy1_le hy2_le
    have hvol : volume.real (E ∩ Ioc (q ((2 * (k : ℝ)) / denom * m))
        (q ((2 * (k : ℝ) + 1) / denom * m))) = m / denom := by
      rw [← hg_diff hq1.1.1 hle12, hq1.2, hq2.2]
      field_simp [hdenom_pos.ne']
      ring
    have hne : (E ∩ Ioc (q ((2 * (k : ℝ)) / denom * m))
        (q ((2 * (k : ℝ) + 1) / denom * m))).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measureReal_empty] at hvol
      linarith [div_pos hm_pos hdenom_pos]
    obtain ⟨x, hxE, hxI⟩ := hne
    exact ⟨x, hxE, hxI.1, hxI.2⟩
  choose x hxE hxl hxr using hnode
  refine ⟨x, hxE, fun i j hij ↦ ?_⟩
  have hsep : ∀ {i j : Fin (D + 1)}, i < j → m / denom ≤ x j - x i := fun {i j} hlt ↦ by
    have hij_nat : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
    have hij_real : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij_nat
    have hj_le : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hyi_nn : 0 ≤ (2 * (i : ℝ) + 1) / denom * m := by positivity
    have hyj_le : (2 * (j : ℝ)) / denom * m ≤ m := by
      have hfrac : (2 * (j : ℝ)) / denom ≤ 1 :=
        (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
      nlinarith [hm_pos]
    have hy_le : (2 * (i : ℝ) + 1) / denom * m ≤ (2 * (j : ℝ)) / denom * m := by
      gcongr; linarith
    have hqi := hq_mem hyi_nn (hy_le.trans hyj_le)
    have hqj := hq_mem (hyi_nn.trans hy_le) hyj_le
    have hqij : q ((2 * (i : ℝ) + 1) / denom * m) ≤ q ((2 * (j : ℝ)) / denom * m) :=
      hq_mono hy_le hyj_le
    have hgap : (2 * (j : ℝ) - (2 * (i : ℝ) + 1)) / denom * m ≤
        q ((2 * (j : ℝ)) / denom * m) - q ((2 * (i : ℝ) + 1) / denom * m) := by
      have := hg_lip hqi.1.1 hqij
      rw [hqi.2, hqj.2] at this
      have hsub : (2 * (j : ℝ)) / denom * m - (2 * (i : ℝ) + 1) / denom * m =
          (2 * (j : ℝ) - (2 * (i : ℝ) + 1)) / denom * m := by ring
      linarith
    have hcoeff : 1 ≤ 2 * (j : ℝ) - (2 * (i : ℝ) + 1) := by linarith
    have h1le : m / denom ≤ (2 * (j : ℝ) - (2 * (i : ℝ) + 1)) / denom * m := by
      rw [div_mul_eq_mul_div, mul_comm]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hm_pos.le hcoeff) hdenom_pos.le
    linarith [hxr i, hxl j]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := hsep hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith [div_pos hm_pos hdenom_pos])]
    exact h
  · have h := hsep hgt
    rw [abs_of_nonneg (by linarith [div_pos hm_pos hdenom_pos])]
    exact h

/-- **Remez / Kleinbock–Margulis $(C, \alpha)$-goodness for real polynomials**: any real
polynomial `P` of degree at most `D` (`D ≥ 1`) satisfies the quantitative small-value measure
estimate on every bounded closed interval `[a, b]`. -/
theorem volume_real_poly_lt_le {D : ℕ} (hD : 1 ≤ D) {P : ℝ[X]} (hdeg : P.natDegree ≤ D)
    {a b : ℝ} (hab : a < b) {M δ : ℝ} (hM_pos : 0 < M)
    (hM_le : M ≤ sSup ((fun t : ℝ ↦ |P.eval t|) '' Icc a b)) (hδ : 0 < δ) :
    volume.real {t : ℝ | t ∈ Icc a b ∧ |P.eval t| < δ} ≤
      ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) * (δ / M) ^ ((1 : ℝ) / (D : ℝ)) * (b - a) := by
  let E : Set ℝ := {t : ℝ | t ∈ Icc a b ∧ |P.eval t| < δ}
  let m : ℝ := volume.real E
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hm_nn : 0 ≤ m := measureReal_nonneg
  by_cases hm0 : m = 0
  · change m ≤ _; rw [hm0]; positivity
  have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
  have hE_meas : MeasurableSet E :=
    measurableSet_Icc.inter (isOpen_Iio.preimage P.continuous.abs).measurableSet
  obtain ⟨x, hxE, hx_sep⟩ :=
    exists_well_spaced_nodes (E := E) hab (fun _ ht ↦ ht.1) hE_meas hm_pos D
  let denom : ℝ := 2 * (D : ℝ) + 1
  have hdenom_pos : 0 < denom := by positivity
  have hx_inj : Set.InjOn x (Finset.univ : Finset (Fin (D + 1))) := fun i _ j _ hij ↦ by
    by_contra hne
    have hsep := hx_sep i j hne
    rw [hij, sub_self, abs_zero] at hsep
    linarith [div_pos hm_pos hdenom_pos]
  have hdeg_lt : P.degree < ((Finset.univ : Finset (Fin (D + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hlt_nat : P.natDegree < D + 1 := Nat.lt_succ_of_le hdeg
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlt_nat)
  have hinterp : P = Lagrange.interpolate Finset.univ x (fun k ↦ P.eval (x k)) :=
    Lagrange.eq_interpolate hx_inj hdeg_lt
  let B : ℝ := ((D : ℝ) + 1) * δ * (denom * (b - a) / m) ^ D
  have hpt_le : ∀ t ∈ Icc a b, |P.eval t| ≤ B := fun t ht ↦ by
    have heval : P.eval t =
        ∑ k : Fin (D + 1), P.eval (x k) * (Lagrange.basis Finset.univ x k).eval t := by
      conv_lhs => rw [hinterp]
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [heval]
    have hterm (k : Fin (D + 1)) :
        |P.eval (x k) * (Lagrange.basis Finset.univ x k).eval t| ≤
          δ * (denom * (b - a) / m) ^ D := by
      rw [abs_mul]
      have hbasis_eval : (Lagrange.basis Finset.univ x k).eval t =
          ∏ j ∈ Finset.univ.erase k, (x k - x j)⁻¹ * (t - x j) := by
        rw [Lagrange.basis, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [Lagrange.basisDivisor]
      rw [hbasis_eval, Finset.abs_prod]
      have hprod_le : ∏ j ∈ Finset.univ.erase k, |(x k - x j)⁻¹ * (t - x j)| ≤
          (denom * (b - a) / m) ^ D := by
        have hcard_er : (Finset.univ.erase k : Finset (Fin (D + 1))).card = D := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
          omega
        calc ∏ j ∈ Finset.univ.erase k, |(x k - x j)⁻¹ * (t - x j)|
            ≤ ∏ _j ∈ Finset.univ.erase k, (denom * (b - a) / m) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
              have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
              have hsep := hx_sep k j hkj
              have hxj := (hxE j).1
              have hnum : |t - x j| ≤ b - a := abs_sub_le_iff.mpr
                ⟨by linarith [ht.2, hxj.1], by linarith [ht.1, hxj.2]⟩
              have hden_pos : 0 < m / denom := div_pos hm_pos hdenom_pos
              rw [abs_mul, abs_inv, inv_mul_eq_div]
              calc |t - x j| / |x k - x j| ≤ (b - a) / (m / denom) :=
                    div_le_div₀ (by linarith) hnum hden_pos hsep
                _ = denom * (b - a) / m := by field_simp [hdenom_pos.ne', hm_pos.ne']
          _ = (denom * (b - a) / m) ^ D := by rw [Finset.prod_const, hcard_er]
      exact mul_le_mul (hxE k).2.le hprod_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hδ.le
    calc |∑ k : Fin (D + 1), P.eval (x k) * (Lagrange.basis Finset.univ x k).eval t|
        ≤ ∑ k : Fin (D + 1), |P.eval (x k) * (Lagrange.basis Finset.univ x k).eval t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (D + 1), δ * (denom * (b - a) / m) ^ D :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; dsimp [B]; ring
  have hMB : M ≤ B := hM_le.trans (csSup_le ((nonempty_Icc.mpr hab.le).image _) <| by
    rintro _ ⟨t, ht, rfl⟩; exact hpt_le t ht)
  have hpow_le : (m / (denom * (b - a))) ^ D ≤ ((D : ℝ) + 1) * (δ / M) := by
    have hpos_r : 0 < denom * (b - a) := mul_pos hdenom_pos (sub_pos.mpr hab)
    have hmul : M * (m / (denom * (b - a))) ^ D ≤ ((D : ℝ) + 1) * δ := by
      have h1 : (denom * (b - a) / m) ^ D * (m / (denom * (b - a))) ^ D = 1 := by
        rw [← mul_pow]; field_simp [hpos_r.ne', hm_pos.ne']; simp
      calc M * (m / (denom * (b - a))) ^ D
          ≤ B * (m / (denom * (b - a))) ^ D := by gcongr
        _ = ((D : ℝ) + 1) * δ * ((denom * (b - a) / m) ^ D * (m / (denom * (b - a))) ^ D) := by
            dsimp [B]; ring
        _ = ((D : ℝ) + 1) * δ := by rw [h1, mul_one]
    rw [mul_div_assoc', le_div_iff₀ hM_pos]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (D : ℝ))
  have hlhs : ((m / (denom * (b - a))) ^ D) ^ ((1 : ℝ) / (D : ℝ)) = m / (denom * (b - a)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hD_pos.ne', Real.rpow_one]
  rw [hlhs, Real.mul_rpow (by positivity) (by positivity)] at hrpow
  have hD1_le : ((D : ℝ) + 1) ^ ((1 : ℝ) / (D : ℝ)) ≤ (D : ℝ) + 1 := by
    calc ((D : ℝ) + 1) ^ ((1 : ℝ) / (D : ℝ))
        ≤ ((D : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          ((div_le_one hD_pos).mpr (by exact_mod_cast hD))
      _ = (D : ℝ) + 1 := Real.rpow_one _
  have hstep : m / (denom * (b - a)) ≤ ((D : ℝ) + 1) * (δ / M) ^ ((1 : ℝ) / (D : ℝ)) :=
    hrpow.trans (mul_le_mul_of_nonneg_right hD1_le (by positivity))
  have hpos_r : 0 < denom * (b - a) := mul_pos hdenom_pos (sub_pos.mpr hab)
  have hfinal := (div_le_iff₀ hpos_r).mp hstep
  change m ≤ _
  calc m ≤ ((D : ℝ) + 1) * (δ / M) ^ ((1 : ℝ) / (D : ℝ)) * (denom * (b - a)) := hfinal
    _ = ((D : ℝ) + 1) * denom * (δ / M) ^ ((1 : ℝ) / (D : ℝ)) * (b - a) := by ring

/-- **$(C_D, 2/D)$-goodness for square roots of nonnegative real polynomials**: if `f(t)^2 = Q(t)`
for a polynomial `Q` of degree at most `D` (`D ≥ 1`) with `f ≥ 0` and `ρ ≤ sup_{[a, b]} f`, then
the sublevel set `{t ∈ [a, b] | f t < θ}` satisfies the quantitative power-law bound. -/
theorem volume_real_sqrt_poly_lt_le {D : ℕ} (hD : 1 ≤ D) {Q : ℝ[X]} (hdeg : Q.natDegree ≤ D)
    {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t) (hf_sq : ∀ t, (f t) ^ 2 = Q.eval t)
    {a b : ℝ} (hab : a < b) {ρ θ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ sSup (f '' Icc a b)) (hθ_pos : 0 < θ) :
    volume.real {t : ℝ | t ∈ Icc a b ∧ f t < θ} ≤
      ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) * (θ / ρ) ^ ((2 : ℝ) / (D : ℝ)) * (b - a) := by
  have hQ_nn : ∀ t, 0 ≤ Q.eval t := fun t ↦ by rw [← hf_sq t]; exact sq_nonneg (f t)
  have hset_eq : {t : ℝ | t ∈ Icc a b ∧ f t < θ} = {t : ℝ | t ∈ Icc a b ∧ |Q.eval t| < θ ^ 2} := by
    ext t
    simp only [mem_ofPred_eq]
    rw [abs_of_nonneg (hQ_nn t), ← hf_sq t]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ by nlinarith [hf_nn t], fun h ↦ by nlinarith [hf_nn t, hθ_pos]⟩
  have hf_cont : Continuous f := by
    have hfeq : f = fun t ↦ Real.sqrt (Q.eval t) := funext fun t ↦ by
      rw [← hf_sq t, Real.sqrt_sq (hf_nn t)]
    rw [hfeq]
    exact Real.continuous_sqrt.comp Q.continuous
  have hbdd_Q : BddAbove ((fun t : ℝ ↦ |Q.eval t|) '' Icc a b) :=
    isCompact_Icc.bddAbove_image Q.continuous.abs.continuousOn
  have hM_le : ρ ^ 2 ≤ sSup ((fun t : ℝ ↦ |Q.eval t|) '' Icc a b) := by
    obtain ⟨t₀, ht₀, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    have hsup_eq : sSup (f '' Icc a b) ≤ f t₀ :=
      csSup_le ((nonempty_Icc.mpr hab.le).image _) <| by rintro _ ⟨t, ht, rfl⟩; exact ht₀_max ht
    have hρ_t₀ : ρ ≤ f t₀ := hρ_le.trans hsup_eq
    have hsq_le : ρ ^ 2 ≤ |Q.eval t₀| := by
      rw [abs_of_nonneg (hQ_nn t₀), ← hf_sq t₀]; nlinarith
    exact hsq_le.trans (le_csSup hbdd_Q ⟨t₀, ht₀, rfl⟩)
  have hpoly := volume_real_poly_lt_le hD hdeg hab (sq_pos_of_pos hρ_pos) hM_le
    (sq_pos_of_pos hθ_pos)
  rw [hset_eq]
  have hrpow_eq : (θ ^ 2 / ρ ^ 2) ^ ((1 : ℝ) / (D : ℝ)) = (θ / ρ) ^ ((2 : ℝ) / (D : ℝ)) := by
    rw [← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  rwa [hrpow_eq] at hpoly

end PolynomialGoodness

end Dynamics
