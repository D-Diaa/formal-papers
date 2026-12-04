module

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Total Persistence, Step Persistence Curves, and Exact Interval Integrals

Total persistence, step-interval indicator integrals, Chung–Lawson weighted and Betti curves with
an $L^1$ perturbation bound, Euler characteristic curves across heterogeneous finite index types,
normalized life curves, persistent entropy summaries, and their `PlanarDiagramSpace` descents.

## Main definitions

- `PaperLib.AlgebraicTopology.totalPersistence`: total persistence $L(D) = \sum_i (d_i - b_i)$
  of a finite planar diagram.
- `PaperLib.AlgebraicTopology.weightedBettiCurve`: Chung–Lawson weighted persistence curve
  $\beta_w(D)(t)$.
- `PaperLib.AlgebraicTopology.bettiCurve`: unweighted Betti curve $\beta(D)(t)$.
- `PaperLib.AlgebraicTopology.eulerCharacteristicCurve`: alternating Euler characteristic curve
  $\chi(t)$ across homological degrees.
- `PaperLib.AlgebraicTopology.normalizedLifeCurve`: normalized life curve $sl(D)(t)$.
- `PaperLib.AlgebraicTopology.persistentEntropySummary`: persistent entropy summary $S(D)(t)$.
- `PaperLib.AlgebraicTopology.PlanarDiagramSpace.totalPersistence`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.weightedBettiCurve`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.bettiCurve`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.eulerCharacteristicCurve`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.normalizedLifeCurve`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.persistentEntropySummary`: quotient descents of
  the summary functions to `AlgebraicTopology.PlanarDiagramSpace`.

## Main results

- `PaperLib.AlgebraicTopology.totalPersistence_nonneg`,
  `PaperLib.AlgebraicTopology.totalPersistence_pos_iff`,
  `PaperLib.AlgebraicTopology.totalPersistence_eq_zero_iff`: nonnegativity and strict positivity
  characterizations of total persistence.
- `PaperLib.AlgebraicTopology.intervalIntegrable_indicator_Ico_one`,
  `PaperLib.AlgebraicTopology.intervalIntegrable_indicator_Icc_one`,
  `PaperLib.AlgebraicTopology.intervalIntegral_indicator_Ico_of_le`,
  `PaperLib.AlgebraicTopology.intervalIntegral_indicator_Icc_of_le`: integrability and exact
  closed-form integrals of step-interval indicators.
- `PaperLib.AlgebraicTopology.bettiCurve_eq_card_filter`,
  `PaperLib.AlgebraicTopology.bettiCurve_eq_natCard`,
  `PaperLib.AlgebraicTopology.intervalIntegral_bettiCurve`,
  `PaperLib.AlgebraicTopology.intervalIntegral_bettiCurve_of_subset`,
  `PaperLib.AlgebraicTopology.intervalIntegral_abs_bettiCurve_sub_le`: cardinality formulas,
  closed-form interval integrals, and the $L^1$ perturbation bound for Betti curves.
- `PaperLib.AlgebraicTopology.eulerCharacteristicCurve_one`,
  `PaperLib.AlgebraicTopology.eulerCharacteristicCurve_two`,
  `PaperLib.AlgebraicTopology.intervalIntegral_eulerCharacteristicCurve`,
  `PaperLib.AlgebraicTopology.intervalIntegral_eulerCharacteristicCurve_of_le`,
  `PaperLib.AlgebraicTopology.intervalIntegral_eulerCharacteristicCurve_of_subset`: low-degree
  alternating-sum identities and interval integrals of the Euler characteristic curve.
- `PaperLib.AlgebraicTopology.normalizedLifeCurve_nonneg`,
  `PaperLib.AlgebraicTopology.normalizedLifeCurve_le_one`,
  `PaperLib.AlgebraicTopology.normalizedLifeCurve_eq_one_of_forall_mem`,
  `PaperLib.AlgebraicTopology.intervalIntegral_normalizedLifeCurve`,
  `PaperLib.AlgebraicTopology.intervalIntegral_normalizedLifeCurve_of_subset`: bounds,
  attainment, and interval integrals of the normalized life curve.
- `PaperLib.AlgebraicTopology.persistentEntropySummary_nonneg`,
  `PaperLib.AlgebraicTopology.persistentEntropySummary_pos_of_mem`,
  `PaperLib.AlgebraicTopology.persistentEntropySummary_le_logb_card`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistentEntropySummary`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistentEntropySummary_of_subset`:
  nonnegativity, Shannon $\log_2 |\iota|$ upper bound, and interval integrals of persistent entropy.
- `PaperLib.AlgebraicTopology.PlanarDiagramSpace.exists_ofFamily` and the `*_ofFamily` /
  `intervalIntegrable_*` / `intervalIntegral_*` descent theorems.

## References

- Yu-Min Chung and Austin Lawson, *Persistence Curves: A canonical framework for summarizing
  persistence diagrams*, Advances in Computational Mathematics (2022),
  DOI `10.1007/s10444-021-09893-4`.
- Nieves Atienza, Rocío González-Díaz, and Manuel Soriano-Trigueros, *On the stability of
  persistent entropy and new summary functions for topological data analysis*, Pattern Recognition
  (2020), DOI `10.1016/j.patcog.2020.107509`.
- David Cohen-Steiner, Herbert Edelsbrunner, John Harer, and Yuriy Mileyko, *Lipschitz Functions
  Have $L_p$-Stable Persistence*, Foundations of Computational Mathematics (2010),
  DOI `10.1007/s10208-010-9060-6`.
-/

public section

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology MeasureTheory

section Helpers

private lemma sum_map_filter_eq_sum_map {α M : Type*} [AddCommMonoid M] (m : Multiset α)
    (p : α → Prop) [DecidablePred p] (f : α → M) (hf : ∀ x, ¬ p x → f x = 0) :
    ((m.filter p).map f).sum = (m.map f).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih => by_cases ha : p a <;> simp [ha, ih, hf a]

private lemma sum_map_offDiagMultiset_eq_sum {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (D : ι → ℝ × ℝ) (f : ℝ × ℝ → M) (hf : ∀ p : ℝ × ℝ, p.1 = p.2 → f p = 0) :
    ((offDiagMultiset D).map f).sum = ∑ i : ι, f (D i) := by
  classical
  rw [offDiagMultiset_def, sum_map_filter_eq_sum_map _ _ f (fun p hp ↦ hf p (not_ne_iff.mp hp)),
    Multiset.map_map, Function.comp_def]; rfl

private lemma mem_offDiagMultiset_of_ne {ι : Type*} [Fintype ι] (D : ι → ℝ × ℝ) {i : ι}
    (hne : (D i).1 ≠ (D i).2) : D i ∈ offDiagMultiset D := by
  classical
  rw [offDiagMultiset_def, Multiset.mem_filter, Multiset.mem_map]
  exact ⟨⟨i, Finset.mem_univ i, rfl⟩, hne⟩

/-- Every element of `PlanarDiagramSpace` is represented by a finite family `Fin n → ℝ × ℝ`. -/
theorem PlanarDiagramSpace.exists_ofFamily (P : PlanarDiagramSpace) :
    ∃ (n : ℕ) (D : Fin n → ℝ × ℝ),
      P = _root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily D := by
  obtain ⟨x, hx⟩ := @Quotient.exists_rep RawPlanarDiagram instSetoidRawPlanarDiagram P
  let y : Σ n : ℕ, Fin n → ℝ × ℝ := x
  refine ⟨y.1, y.2, ?_⟩
  rw [← hx, _root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily_def]
  refine @Quotient.sound RawPlanarDiagram instSetoidRawPlanarDiagram _ _ ?_
  refine (rawPlanarDiagram_equiv_iff x
    (⟨Fintype.card (Fin y.1), y.2 ∘ (Fintype.equivFin (Fin y.1)).symm⟩ :
      RawPlanarDiagram)).mpr ?_
  change planarBottleneckDist y.2 (y.2 ∘ (Fintype.equivFin (Fin y.1)).symm) = 0
  exact (planarBottleneckDist_comp_equiv_right y.2 y.2
    (Fintype.equivFin (Fin y.1)).symm).trans (planarBottleneckDist_self y.2)

private lemma forall_isBirthDeathPair_of_offDiagMultiset {ι : Type*} [Fintype ι] (D : ι → ℝ × ℝ)
    (h : ∀ p ∈ _root_.AlgebraicTopology.PlanarDiagramSpace.offDiagMultiset
        (_root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily D),
      IsBirthDeathPair p) : ∀ i : ι, IsBirthDeathPair (D i) := fun i ↦ by
  by_cases heq : (D i).1 = (D i).2
  · rw [isBirthDeathPair_iff, heq]
  · rw [_root_.AlgebraicTopology.PlanarDiagramSpace.offDiagMultiset_ofFamily] at h
    exact h (D i) (mem_offDiagMultiset_of_ne D heq)

end Helpers

/-! ### Total persistence and step-interval indicator integrals -/

section TotalPersistence

variable {ι κ : Type*}

/-- Total persistence $L(D) = \sum_{i \in \iota} (d_i - b_i)$ of a finite planar diagram. -/
def totalPersistence [Fintype ι] (D : ι → ℝ × ℝ) : ℝ := ∑ i, ((D i).2 - (D i).1)

lemma totalPersistence_def [Fintype ι] (D : ι → ℝ × ℝ) :
    totalPersistence D = ∑ i, ((D i).2 - (D i).1) := by rfl

lemma totalPersistence_eq_sum_persistenceLifespan [Fintype ι] (D : ι → ℝ × ℝ) :
    totalPersistence D = ∑ i, persistenceLifespan (D i) := by simp [totalPersistence_def]

@[simp, grind =] lemma totalPersistence_of_isEmpty [Fintype ι] [IsEmpty ι] (D : ι → ℝ × ℝ) :
    totalPersistence D = 0 := by simp [totalPersistence_def]

@[simp, grind =] theorem totalPersistence_comp_equiv [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    (e : κ ≃ ι) : totalPersistence (D ∘ e) = totalPersistence D :=
  Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Disjoint-sum additivity of `totalPersistence` on `Sum.elim D₁ D₂`. -/
theorem totalPersistence_sumElim [Fintype ι] [Fintype κ] (D₁ : ι → ℝ × ℝ) (D₂ : κ → ℝ × ℝ) :
    totalPersistence (Sum.elim D₁ D₂) = totalPersistence D₁ + totalPersistence D₂ := by
  simp only [totalPersistence_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Appending any diagonal family on the right leaves `totalPersistence` unchanged. -/
theorem totalPersistence_sumElim_diagonal_right [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    totalPersistence (Sum.elim D ΔK) = totalPersistence D := by
  rw [totalPersistence_sumElim, totalPersistence_def (D := ΔK),
    Finset.sum_eq_zero fun k _ ↦ sub_eq_zero.mpr (hΔ k).symm, add_zero]

private lemma totalPersistence_eq_sum_offDiagMultiset [Fintype ι] (D : ι → ℝ × ℝ) :
    totalPersistence D = ((offDiagMultiset D).map fun p : ℝ × ℝ ↦ p.2 - p.1).sum :=
  (sum_map_offDiagMultiset_eq_sum D (fun p ↦ p.2 - p.1)
    fun _ hp ↦ sub_eq_zero.mpr hp.symm).symm

/-- Diagrams with equal off-diagonal multisets have equal `totalPersistence`. -/
theorem totalPersistence_eq_of_offDiagMultiset_eq [Fintype ι] [Fintype κ]
    {D₁ : ι → ℝ × ℝ} {D₂ : κ → ℝ × ℝ} (h : offDiagMultiset D₁ = offDiagMultiset D₂) :
    totalPersistence D₁ = totalPersistence D₂ := by
  rw [totalPersistence_eq_sum_offDiagMultiset, h, ← totalPersistence_eq_sum_offDiagMultiset]

/-- Nonnegativity of `totalPersistence` for birth-death diagrams. -/
theorem totalPersistence_nonneg [Fintype ι] {D : ι → ℝ × ℝ} (hD : ∀ i, IsBirthDeathPair (D i)) :
    0 ≤ totalPersistence D := Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hD i)

/-- Strict positivity characterization of `totalPersistence` for birth-death diagrams. -/
theorem totalPersistence_pos_iff [Fintype ι] {D : ι → ℝ × ℝ} (hD : ∀ i, IsBirthDeathPair (D i)) :
    0 < totalPersistence D ↔ ∃ i, (D i).1 < (D i).2 := by
  rw [totalPersistence_def, Finset.sum_pos_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hD i))]
  simp [sub_pos]

/-- Characterization of `totalPersistence D = 0` for birth-death diagrams. -/
theorem totalPersistence_eq_zero_iff [Fintype ι] {D : ι → ℝ × ℝ}
    (hD : ∀ i, IsBirthDeathPair (D i)) : totalPersistence D = 0 ↔ ∀ i, D i ∈ Set.diagonal ℝ := by
  have hne : ¬ 0 < totalPersistence D ↔ totalPersistence D = 0 :=
    ⟨fun h ↦ le_antisymm (not_lt.mp h) (totalPersistence_nonneg hD), fun h ↦ by linarith⟩
  rw [← hne, totalPersistence_pos_iff hD, not_exists]
  exact forall_congr' fun i ↦ by
    rw [not_lt, Set.mem_diagonal_iff]; exact ⟨fun h ↦ le_antisymm (hD i) h, fun h ↦ h.symm.le⟩

end TotalPersistence

section StepIntegrals

private lemma indicator_Ico_ae_eq_Icc (b d c : ℝ) :
    ((Set.Ico b d).indicator fun _ : ℝ ↦ c) =ᵐ[volume]
      ((Set.Icc b d).indicator fun _ : ℝ ↦ c) := by
  filter_upwards [volume.ae_ne d] with t ht
  by_cases hmem : t ∈ Set.Ico b d
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.Ico_subset_Icc_self hmem)]
  · rw [Set.indicator_of_notMem hmem,
      Set.indicator_of_notMem (fun (hc : t ∈ Set.Icc b d) ↦ hmem ⟨hc.1, lt_of_le_of_ne hc.2 ht⟩)]

private lemma intervalIntegrable_indicator_Ico_const (b d c u v : ℝ) :
    IntervalIntegrable ((Set.Ico b d).indicator fun _ : ℝ ↦ c) volume u v :=
  ((integrableOn_const (C := c) measure_Ico_lt_top.ne).integrable_indicator
    measurableSet_Ico).intervalIntegrable

private lemma intervalIntegrable_indicator_Icc_const (b d c u v : ℝ) :
    IntervalIntegrable ((Set.Icc b d).indicator fun _ : ℝ ↦ c) volume u v :=
  ((integrableOn_const (C := c) measure_Icc_lt_top.ne).integrable_indicator
    measurableSet_Icc).intervalIntegrable

/-- The indicator of `[b, d)` with value `1` is interval integrable on `[u, v]`. -/
theorem intervalIntegrable_indicator_Ico_one (b d u v : ℝ) :
    IntervalIntegrable ((Set.Ico b d).indicator fun _ : ℝ ↦ (1 : ℝ)) volume u v :=
  intervalIntegrable_indicator_Ico_const b d 1 u v

/-- The indicator of `[b, d]` with value `1` is interval integrable on `[u, v]`. -/
theorem intervalIntegrable_indicator_Icc_one (b d u v : ℝ) :
    IntervalIntegrable ((Set.Icc b d).indicator fun _ : ℝ ↦ (1 : ℝ)) volume u v :=
  intervalIntegrable_indicator_Icc_const b d 1 u v

private lemma intervalIntegral_indicator_Ico_const_of_le (b d c : ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, (Set.Ico b d).indicator (fun _ : ℝ ↦ c) t = c * max 0 (min v d - max u b) := by
  have heq : (Set.Ico b d).indicator (fun _ : ℝ ↦ c) =
      fun t ↦ c * (Set.Ico b d).indicator (fun _ : ℝ ↦ (1 : ℝ)) t := by
    ext t; by_cases ht : t ∈ Set.Ico b d <;> simp [ht]
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le huv,
    setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
  have h1 : Set.Ioo (max u b) (min v d) ⊆ Set.Ioc u v ∩ Set.Ico b d := fun _ ⟨hlo, hhi⟩ ↦ by
    rw [max_lt_iff] at hlo; rw [lt_min_iff] at hhi; exact ⟨⟨hlo.1, hhi.1.le⟩, hlo.2.le, hhi.2⟩
  have h2 : Set.Ioc u v ∩ Set.Ico b d ⊆ Set.Icc (max u b) (min v d) :=
    fun _ ⟨⟨hu, hv⟩, ⟨hb, hd⟩⟩ ↦ ⟨max_le hu.le hb, le_min hv hd.le⟩
  have hle := measure_mono (μ := volume) h2; have hge := measure_mono (μ := volume) h1
  rw [Real.volume_Ioo] at hge; rw [Real.volume_Icc] at hle
  rw [Measure.real, le_antisymm hle hge, ENNReal.toReal_ofReal', max_comm]

private lemma intervalIntegral_indicator_Icc_const_of_le (b d c : ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, (Set.Icc b d).indicator (fun _ : ℝ ↦ c) t = c * max 0 (min v d - max u b) := by
  rw [intervalIntegral.integral_congr_ae
    ((indicator_Ico_ae_eq_Icc b d c).symm.mono fun _ hx _ ↦ hx)]
  exact intervalIntegral_indicator_Ico_const_of_le b d c huv

/-- Exact closed-form interval integral of the indicator of `[b, d)` on `[u, v]` for `u ≤ v`. -/
theorem intervalIntegral_indicator_Ico_of_le (b d : ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, (Set.Ico b d).indicator (fun _ : ℝ ↦ (1 : ℝ)) t = max 0 (min v d - max u b) := by
  simpa using intervalIntegral_indicator_Ico_const_of_le b d 1 huv

/-- Exact closed-form interval integral of the indicator of `[b, d]` on `[u, v]` for `u ≤ v`. -/
theorem intervalIntegral_indicator_Icc_of_le (b d : ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, (Set.Icc b d).indicator (fun _ : ℝ ↦ (1 : ℝ)) t = max 0 (min v d - max u b) := by
  simpa using intervalIntegral_indicator_Icc_const_of_le b d 1 huv

private lemma intervalIntegrable_sum_indicator_Ico {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (D : ι → ℝ × ℝ) (u v : ℝ) :
    IntervalIntegrable (fun t ↦ ∑ i : ι, (Set.Ico (D i).1 (D i).2).indicator (fun _ ↦ c i) t)
      volume u v := by
  have hsum : (fun t ↦ ∑ i : ι, (Set.Ico (D i).1 (D i).2).indicator (fun _ ↦ c i) t) =
      ∑ i ∈ Finset.univ, fun t ↦ (Set.Ico (D i).1 (D i).2).indicator (fun _ ↦ c i) t := by
    ext t; simp
  rw [hsum]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦
    intervalIntegrable_indicator_Ico_const (D i).1 (D i).2 (c i) u v

private lemma intervalIntegral_sum_indicator_Ico_of_le {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (D : ι → ℝ × ℝ) {u v : ℝ} (huv : u ≤ v) :
    (∫ t in u..v, ∑ i : ι, (Set.Ico (D i).1 (D i).2).indicator (fun _ ↦ c i) t) =
      ∑ i : ι, c i * max 0 (min v (D i).2 - max u (D i).1) := by
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    intervalIntegrable_indicator_Ico_const (D i).1 (D i).2 (c i) u v]
  exact Finset.sum_congr rfl fun i _ ↦
    intervalIntegral_indicator_Ico_const_of_le (D i).1 (D i).2 (c i) huv

private lemma hasCompactSupport_sum_indicator_subset_Icc {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (S : ι → Set ℝ) (D : ι → ℝ × ℝ) (hS : ∀ i, S i ⊆ Set.Icc (D i).1 (D i).2) :
    HasCompactSupport (fun t ↦ ∑ i : ι, (S i).indicator (fun _ ↦ c i) t) := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc
      (a := Finset.univ.inf' hne fun i ↦ (D i).1) (b := Finset.univ.sup' hne fun i ↦ (D i).2))
      fun t ht ↦ ?_
    by_contra hnot; apply ht
    refine Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun hmem ↦ hnot ?_) _
    exact ⟨(Finset.inf'_le (fun j ↦ (D j).1) hi).trans (hS i hmem).1,
      (hS i hmem).2.trans (Finset.le_sup' (fun j ↦ (D j).2) hi)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : (fun t ↦ ∑ i : ι, (S i).indicator (fun _ ↦ c i) t) = 0 := by ext t; simp [hne]
    rw [hzero]; exact HasCompactSupport.zero

end StepIntegrals

/-! ### Chung–Lawson weighted persistence curves and Betti curves -/

section BettiCurve

variable {ι κ : Type*}

/-- Chung–Lawson weighted persistence curve
$\beta_w(D)(t) = \sum_{i \in \iota} w(b_i, d_i)\,\mathbf{1}_{[b_i, d_i)}(t)$. -/
noncomputable def weightedBettiCurve [Fintype ι] (w : ℝ × ℝ → ℝ) (D : ι → ℝ × ℝ) (t : ℝ) : ℝ :=
  ∑ i, (Set.Ico (D i).1 (D i).2).indicator (fun _ ↦ w (D i)) t

lemma weightedBettiCurve_def [Fintype ι] (w : ℝ × ℝ → ℝ) (D : ι → ℝ × ℝ) (t : ℝ) :
    weightedBettiCurve w D t =
      ∑ i, (Set.Ico (D i).1 (D i).2).indicator (fun _ ↦ w (D i)) t := by rfl

@[simp, grind =] lemma weightedBettiCurve_of_isEmpty [Fintype ι] [IsEmpty ι] (w : ℝ × ℝ → ℝ)
    (D : ι → ℝ × ℝ) (t : ℝ) : weightedBettiCurve w D t = 0 := by simp [weightedBettiCurve_def]

@[simp, grind =] theorem weightedBettiCurve_comp_equiv [Fintype ι] [Fintype κ] (w : ℝ × ℝ → ℝ)
    (D : ι → ℝ × ℝ) (e : κ ≃ ι) (t : ℝ) :
    weightedBettiCurve w (D ∘ e) t = weightedBettiCurve w D t :=
  Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Disjoint-sum additivity of `weightedBettiCurve` on `Sum.elim D₁ D₂`. -/
theorem weightedBettiCurve_sumElim [Fintype ι] [Fintype κ] (w : ℝ × ℝ → ℝ)
    (D₁ : ι → ℝ × ℝ) (D₂ : κ → ℝ × ℝ) (t : ℝ) :
    weightedBettiCurve w (Sum.elim D₁ D₂) t =
      weightedBettiCurve w D₁ t + weightedBettiCurve w D₂ t := by
  simp only [weightedBettiCurve_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Unconditional right diagonal invariance of `weightedBettiCurve`. -/
theorem weightedBettiCurve_sumElim_diagonal_right [Fintype ι] [Fintype κ] (w : ℝ × ℝ → ℝ)
    (D : ι → ℝ × ℝ) {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) (t : ℝ) :
    weightedBettiCurve w (Sum.elim D ΔK) t = weightedBettiCurve w D t := by
  rw [weightedBettiCurve_sumElim]
  have hzero : weightedBettiCurve w ΔK t = 0 := Finset.sum_eq_zero fun k _ ↦ by
    have hk : (ΔK k).1 = (ΔK k).2 := hΔ k; rw [hk, Set.Ico_self, Set.indicator_empty]
  rw [hzero, add_zero]

private lemma weightedBettiCurve_eq_sum_offDiagMultiset [Fintype ι] (w : ℝ × ℝ → ℝ)
    (D : ι → ℝ × ℝ) (t : ℝ) :
    weightedBettiCurve w D t = ((offDiagMultiset D).map fun p : ℝ × ℝ ↦
      (Set.Ico p.1 p.2).indicator (fun _ ↦ w p) t).sum := by
  refine (sum_map_offDiagMultiset_eq_sum D
    (fun p ↦ (Set.Ico p.1 p.2).indicator (fun _ ↦ w p) t) fun p hp ↦ ?_).symm
  rw [hp, Set.Ico_self, Set.indicator_empty]

/-- Diagrams with equal off-diagonal multisets have equal `weightedBettiCurve`. -/
theorem weightedBettiCurve_eq_of_offDiagMultiset_eq [Fintype ι] [Fintype κ] (w : ℝ × ℝ → ℝ)
    {D₁ : ι → ℝ × ℝ} {D₂ : κ → ℝ × ℝ} (h : offDiagMultiset D₁ = offDiagMultiset D₂) (t : ℝ) :
    weightedBettiCurve w D₁ t = weightedBettiCurve w D₂ t := by
  rw [weightedBettiCurve_eq_sum_offDiagMultiset, h, ← weightedBettiCurve_eq_sum_offDiagMultiset]

/-- Nonnegativity of `weightedBettiCurve` under nonnegative weights. -/
theorem weightedBettiCurve_nonneg [Fintype ι] {w : ℝ × ℝ → ℝ} {D : ι → ℝ × ℝ}
    (hw : ∀ i, 0 ≤ w (D i)) (t : ℝ) : 0 ≤ weightedBettiCurve w D t :=
  Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hw i) t

/-- Support containment for `weightedBettiCurve`. -/
theorem weightedBettiCurve_eq_zero_of_notMem_Ico [Fintype ι] (w : ℝ × ℝ → ℝ) {D : ι → ℝ × ℝ}
    {u v t : ℝ} (hu : ∀ i, u ≤ (D i).1) (hv : ∀ i, (D i).2 ≤ v) (ht : t ∉ Set.Ico u v) :
    weightedBettiCurve w D t = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
    (fun hmem ↦ ht (Set.Ico_subset_Ico (hu i) (hv i) hmem)) _

/-- Every `weightedBettiCurve` of a finite diagram has compact support. -/
theorem hasCompactSupport_weightedBettiCurve [Fintype ι] (w : ℝ × ℝ → ℝ) (D : ι → ℝ × ℝ) :
    HasCompactSupport (weightedBettiCurve w D) :=
  hasCompactSupport_sum_indicator_subset_Icc (fun i ↦ w (D i))
    (fun i ↦ Set.Ico (D i).1 (D i).2) D (fun _ ↦ Set.Ico_subset_Icc_self)

/-- Every `weightedBettiCurve` of a finite diagram is interval integrable on `[u, v]`. -/
theorem intervalIntegrable_weightedBettiCurve [Fintype ι] (w : ℝ × ℝ → ℝ) (D : ι → ℝ × ℝ)
    (u v : ℝ) : IntervalIntegrable (weightedBettiCurve w D) volume u v :=
  intervalIntegrable_sum_indicator_Ico (fun i ↦ w (D i)) D u v

/-- Closed-form interval integral of `weightedBettiCurve` on `[u, v]` for `u ≤ v`. -/
theorem intervalIntegral_weightedBettiCurve [Fintype ι] (w : ℝ × ℝ → ℝ)
    (D : ι → ℝ × ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, weightedBettiCurve w D t =
      ∑ i, w (D i) * max 0 (min v (D i).2 - max u (D i).1) :=
  intervalIntegral_sum_indicator_Ico_of_le (fun i ↦ w (D i)) D huv

/-- Betti curve $\beta(D)(t) = \sum_{i \in \iota} \mathbf{1}_{[b_i, d_i)}(t)$ of a finite
diagram. -/
noncomputable def bettiCurve [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) : ℝ :=
  weightedBettiCurve (fun _ ↦ 1) D t

lemma bettiCurve_def [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    bettiCurve D t = weightedBettiCurve (fun _ ↦ 1) D t := by rfl

lemma bettiCurve_eq_sum_indicator [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    bettiCurve D t = ∑ i, (Set.Ico (D i).1 (D i).2).indicator (fun _ ↦ (1 : ℝ)) t := by rfl

/-- Cardinality-filter formula for `bettiCurve`. -/
theorem bettiCurve_eq_card_filter [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ)
    [DecidablePred fun i : ι ↦ (D i).1 ≤ t ∧ t < (D i).2] :
    bettiCurve D t = ((Finset.univ.filter fun i : ι ↦ (D i).1 ≤ t ∧ t < (D i).2).card : ℝ) := by
  rw [bettiCurve_eq_sum_indicator, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (D i).1 ≤ t ∧ t < (D i).2
  · have hmem : t ∈ Set.Ico (D i).1 (D i).2 := hi; simp [hi, hmem]
  · have hnmem : t ∉ Set.Ico (D i).1 (D i).2 := hi; simp [hi, hnmem]

/-- Classical-free cardinality formula for `bettiCurve` via `Nat.card`. -/
theorem bettiCurve_eq_natCard [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    bettiCurve D t = (Nat.card {i : ι // (D i).1 ≤ t ∧ t < (D i).2} : ℝ) := by
  classical
  rw [bettiCurve_eq_card_filter,
    Nat.subtype_card (Finset.univ.filter fun i : ι ↦ (D i).1 ≤ t ∧ t < (D i).2) fun i ↦ by simp]

@[simp, grind =] lemma bettiCurve_of_isEmpty [Fintype ι] [IsEmpty ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    bettiCurve D t = 0 := weightedBettiCurve_of_isEmpty (fun _ ↦ 1) D t

@[simp, grind =] theorem bettiCurve_comp_equiv [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    (e : κ ≃ ι) (t : ℝ) : bettiCurve (D ∘ e) t = bettiCurve D t :=
  weightedBettiCurve_comp_equiv (fun _ ↦ 1) D e t

/-- Unconditional right diagonal invariance of `bettiCurve`. -/
theorem bettiCurve_sumElim_diagonal_right [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) (t : ℝ) :
    bettiCurve (Sum.elim D ΔK) t = bettiCurve D t :=
  weightedBettiCurve_sumElim_diagonal_right (fun _ ↦ 1) D hΔ t

/-- Diagrams with equal off-diagonal multisets have equal `bettiCurve`. -/
theorem bettiCurve_eq_of_offDiagMultiset_eq [Fintype ι] [Fintype κ]
    {D₁ : ι → ℝ × ℝ} {D₂ : κ → ℝ × ℝ} (h : offDiagMultiset D₁ = offDiagMultiset D₂) (t : ℝ) :
    bettiCurve D₁ t = bettiCurve D₂ t := weightedBettiCurve_eq_of_offDiagMultiset_eq (fun _ ↦ 1) h t

/-- Nonnegativity of `bettiCurve`. -/
theorem bettiCurve_nonneg [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) : 0 ≤ bettiCurve D t :=
  weightedBettiCurve_nonneg (fun _ ↦ zero_le_one) t

/-- Pointwise upper bound `bettiCurve D t ≤ Fintype.card ι`. -/
theorem bettiCurve_le_card [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    bettiCurve D t ≤ (Fintype.card ι : ℝ) := by
  classical
  rw [bettiCurve_eq_card_filter]; exact Nat.cast_le.mpr (Finset.card_filter_le Finset.univ _)

/-- Support containment for `bettiCurve`. -/
theorem bettiCurve_eq_zero_of_notMem_Ico [Fintype ι] {D : ι → ℝ × ℝ} {u v t : ℝ}
    (hu : ∀ i, u ≤ (D i).1) (hv : ∀ i, (D i).2 ≤ v) (ht : t ∉ Set.Ico u v) :
    bettiCurve D t = 0 := weightedBettiCurve_eq_zero_of_notMem_Ico (fun _ ↦ 1) hu hv ht

/-- Every `bettiCurve` of a finite diagram has compact support. -/
theorem hasCompactSupport_bettiCurve [Fintype ι] (D : ι → ℝ × ℝ) :
    HasCompactSupport (bettiCurve D) := hasCompactSupport_weightedBettiCurve (fun _ ↦ 1) D

/-- Every `bettiCurve` of a finite diagram is interval integrable on `[u, v]`. -/
theorem intervalIntegrable_bettiCurve [Fintype ι] (D : ι → ℝ × ℝ) (u v : ℝ) :
    IntervalIntegrable (bettiCurve D) volume u v :=
  intervalIntegrable_weightedBettiCurve (fun _ ↦ 1) D u v

/-- Closed-form interval integral of `bettiCurve D` on `[u, v]` for `u ≤ v`. -/
theorem intervalIntegral_bettiCurve [Fintype ι] (D : ι → ℝ × ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, bettiCurve D t = ∑ i, max 0 (min v (D i).2 - max u (D i).1) := by
  simp_rw [bettiCurve_def]; simpa using intervalIntegral_weightedBettiCurve (fun _ ↦ 1) D huv

/-- Full-support interval integral of `bettiCurve D`: when $u \le b_i \le d_i \le v$ for every
bar, $\int_u^v \beta(D)(t)\,dt = L(D)$. -/
theorem intervalIntegral_bettiCurve_of_subset [Fintype ι] {D : ι → ℝ × ℝ} {u v : ℝ}
    (hu : ∀ i, u ≤ (D i).1) (hD : ∀ i, IsBirthDeathPair (D i)) (hv : ∀ i, (D i).2 ≤ v) :
    ∫ t in u..v, bettiCurve D t = totalPersistence D := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    rw [intervalIntegral_bettiCurve D ((hu i₀).trans ((hD i₀).trans (hv i₀))), totalPersistence_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [min_eq_right (hv i), max_eq_right (hu i), max_eq_right (sub_nonneg.mpr (hD i))]
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

private lemma one_le_indicator_Ico_add_of_mem_notMem {b₁ d₁ b₂ d₂ t : ℝ}
    (h1 : t ∈ Set.Ico b₁ d₁) (h2 : t ∉ Set.Ico b₂ d₂) :
    (1 : ℝ) ≤ (Set.Ico (min b₁ b₂) (max b₁ b₂)).indicator (fun _ ↦ (1 : ℝ)) t +
      (Set.Ico (min d₁ d₂) (max d₁ d₂)).indicator (fun _ ↦ (1 : ℝ)) t := by
  have hb0 := Set.indicator_nonneg (s := Set.Ico (min b₁ b₂) (max b₁ b₂))
    (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) t
  have hd0 := Set.indicator_nonneg (s := Set.Ico (min d₁ d₂) (max d₁ d₂))
    (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) t
  rw [Set.mem_Ico, not_and, not_lt] at h2
  by_cases hlt : t < b₂
  · rw [Set.indicator_of_mem (Set.mem_Ico.mpr
      ⟨(min_le_left b₁ b₂).trans h1.1, lt_of_lt_of_le hlt (le_max_right b₁ b₂)⟩)]; linarith
  · rw [Set.indicator_of_mem (Set.mem_Ico.mpr
      ⟨(min_le_right d₁ d₂).trans (h2 (not_lt.mp hlt)), lt_of_lt_of_le h1.2 (le_max_left d₁ d₂)⟩)]
    linarith

private lemma abs_indicator_Ico_sub_indicator_Ico_le (b₁ d₁ b₂ d₂ t : ℝ) :
    |(Set.Ico b₁ d₁).indicator (fun _ ↦ (1 : ℝ)) t -
        (Set.Ico b₂ d₂).indicator (fun _ ↦ (1 : ℝ)) t| ≤
      (Set.Ico (min b₁ b₂) (max b₁ b₂)).indicator (fun _ ↦ (1 : ℝ)) t +
        (Set.Ico (min d₁ d₂) (max d₁ d₂)).indicator (fun _ ↦ (1 : ℝ)) t := by
  have hnonneg : 0 ≤ (Set.Ico (min b₁ b₂) (max b₁ b₂)).indicator (fun _ ↦ (1 : ℝ)) t +
      (Set.Ico (min d₁ d₂) (max d₁ d₂)).indicator (fun _ ↦ (1 : ℝ)) t :=
    add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)
  by_cases h1 : t ∈ Set.Ico b₁ d₁ <;> by_cases h2 : t ∈ Set.Ico b₂ d₂
  · simp [h1, h2, hnonneg]
  · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero, abs_one]
    exact one_le_indicator_Ico_add_of_mem_notMem h1 h2
  · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_sub, abs_neg, abs_one]
    rw [min_comm b₁ b₂, max_comm b₁ b₂, min_comm d₁ d₂, max_comm d₁ d₂]
    exact one_le_indicator_Ico_add_of_mem_notMem h2 h1
  · simp [h1, h2, hnonneg]

private lemma max_zero_min_sub_max_le_abs (u v x y : ℝ) :
    max 0 (min v (max x y) - max u (min x y)) ≤ |x - y| := by
  refine max_le (abs_nonneg _) ?_
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), max_eq_right hxy, min_eq_left hxy]
    linarith [min_le_right v y, le_max_right u x]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left hyx, min_eq_right hyx]
    linarith [min_le_right v x, le_max_right u y]

/-- $L^1$ perturbation bound for Betti curves on a shared finite index type $\iota$. -/
theorem intervalIntegral_abs_bettiCurve_sub_le [Fintype ι] (D₁ D₂ : ι → ℝ × ℝ) {u v : ℝ}
    (huv : u ≤ v) :
    ∫ t in u..v, |bettiCurve D₁ t - bettiCurve D₂ t| ≤
      ∑ i, (|(D₁ i).1 - (D₂ i).1| + |(D₁ i).2 - (D₂ i).2|) := by
  let term (i : ι) (t : ℝ) : ℝ :=
    (Set.Ico (min (D₁ i).1 (D₂ i).1) (max (D₁ i).1 (D₂ i).1)).indicator
        (fun _ ↦ (1 : ℝ)) t +
      (Set.Ico (min (D₁ i).2 (D₂ i).2) (max (D₁ i).2 (D₂ i).2)).indicator
        (fun _ ↦ (1 : ℝ)) t
  have hpt : ∀ t : ℝ, |bettiCurve D₁ t - bettiCurve D₂ t| ≤ ∑ i : ι, term i t := fun t ↦ by
    rw [bettiCurve_eq_sum_indicator, bettiCurve_eq_sum_indicator, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      abs_indicator_Ico_sub_indicator_Ico_le (D₁ i).1 (D₁ i).2 (D₂ i).1 (D₂ i).2 t)
  have hIntL := ((intervalIntegrable_bettiCurve D₁ u v).sub
    (intervalIntegrable_bettiCurve D₂ u v)).abs
  have hIntTerm : ∀ i : ι, IntervalIntegrable (term i) volume u v := fun i ↦
    (intervalIntegrable_indicator_Ico_one _ _ u v).add
      (intervalIntegrable_indicator_Ico_one _ _ u v)
  have hIntR : IntervalIntegrable (fun t ↦ ∑ i : ι, term i t) volume u v := by
    have hsum : (fun t ↦ ∑ i : ι, term i t) = ∑ i ∈ Finset.univ, term i := by ext t; simp
    rw [hsum]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hIntTerm i
  calc ∫ t in u..v, |bettiCurve D₁ t - bettiCurve D₂ t|
      ≤ ∫ t in u..v, ∑ i : ι, term i t := intervalIntegral.integral_mono huv hIntL hIntR hpt
    _ = ∑ i : ι, ∫ t in u..v, term i t := intervalIntegral.integral_finsetSum fun i _ ↦ hIntTerm i
    _ ≤ ∑ i : ι, (|(D₁ i).1 - (D₂ i).1| + |(D₁ i).2 - (D₂ i).2|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [intervalIntegral.integral_add (intervalIntegrable_indicator_Ico_one _ _ u v)
          (intervalIntegrable_indicator_Ico_one _ _ u v),
          intervalIntegral_indicator_Ico_of_le _ _ huv,
          intervalIntegral_indicator_Ico_of_le _ _ huv]
        exact add_le_add (max_zero_min_sub_max_le_abs u v _ _)
          (max_zero_min_sub_max_le_abs u v _ _)

end BettiCurve

/-! ### Euler characteristic curve -/

section EulerCharacteristicCurve

/-- Euler characteristic curve $\chi(t) = \sum_{k=0}^d (-1)^k \beta_k(t)$ across homological
degrees $k \in \{0, \dots, d\}$ with heterogeneous finite index types. -/
noncomputable def eulerCharacteristicCurve {d : ℕ} {ι : Fin (d + 1) → Type*}
    [∀ k, Fintype (ι k)] (D : ∀ k : Fin (d + 1), ι k → ℝ × ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), (-1 : ℝ) ^ (k : ℕ) * bettiCurve (D k) t

lemma eulerCharacteristicCurve_def {d : ℕ} {ι : Fin (d + 1) → Type*} [∀ k, Fintype (ι k)]
    (D : ∀ k : Fin (d + 1), ι k → ℝ × ℝ) (t : ℝ) :
    eulerCharacteristicCurve D t = ∑ k : Fin (d + 1), (-1 : ℝ) ^ (k : ℕ) * bettiCurve (D k) t := by
  rfl

/-- Degree-$0$ identity: $\chi(t) = \beta_0(t)$ when $d = 0$. -/
theorem eulerCharacteristicCurve_zero {ι : Fin 1 → Type*} [∀ k, Fintype (ι k)]
    (D : ∀ k : Fin 1, ι k → ℝ × ℝ) (t : ℝ) :
    eulerCharacteristicCurve D t = bettiCurve (D 0) t := by simp [eulerCharacteristicCurve_def]

/-- Degree-$1$ alternating-sum identity: $\chi(t) = \beta_0(t) - \beta_1(t)$ when $d = 1$. -/
theorem eulerCharacteristicCurve_one {ι : Fin 2 → Type*} [∀ k, Fintype (ι k)]
    (D : ∀ k : Fin 2, ι k → ℝ × ℝ) (t : ℝ) :
    eulerCharacteristicCurve D t = bettiCurve (D 0) t - bettiCurve (D 1) t := by
  simp [eulerCharacteristicCurve_def, Fin.sum_univ_two, sub_eq_add_neg]

/-- Degree-$2$ alternating-sum identity: $\chi(t) = \beta_0(t) - \beta_1(t) + \beta_2(t)$. -/
theorem eulerCharacteristicCurve_two {ι : Fin 3 → Type*} [∀ k, Fintype (ι k)]
    (D : ∀ k : Fin 3, ι k → ℝ × ℝ) (t : ℝ) :
    eulerCharacteristicCurve D t =
      bettiCurve (D 0) t - bettiCurve (D 1) t + bettiCurve (D 2) t := by
  simp [eulerCharacteristicCurve_def, Fin.sum_univ_three]; ring

/-- Degree-wise reindexing invariance of `eulerCharacteristicCurve`. -/
theorem eulerCharacteristicCurve_comp_equiv {d : ℕ} {ι κ : Fin (d + 1) → Type*}
    [∀ k, Fintype (ι k)] [∀ k, Fintype (κ k)]
    (D : ∀ k : Fin (d + 1), ι k → ℝ × ℝ) (e : ∀ k : Fin (d + 1), κ k ≃ ι k) (t : ℝ) :
    eulerCharacteristicCurve (fun k ↦ D k ∘ e k) t = eulerCharacteristicCurve D t := by
  simp [eulerCharacteristicCurve_def]

/-- Unconditional degree-wise right diagonal invariance of `eulerCharacteristicCurve`. -/
theorem eulerCharacteristicCurve_sumElim_diagonal_right {d : ℕ} {ι κ : Fin (d + 1) → Type*}
    [∀ k, Fintype (ι k)] [∀ k, Fintype (κ k)]
    (D : ∀ k : Fin (d + 1), ι k → ℝ × ℝ) {ΔK : ∀ k : Fin (d + 1), κ k → ℝ × ℝ}
    (hΔ : ∀ k j, ΔK k j ∈ Set.diagonal ℝ) (t : ℝ) :
    eulerCharacteristicCurve (fun k ↦ Sum.elim (D k) (ΔK k)) t = eulerCharacteristicCurve D t := by
  simp only [eulerCharacteristicCurve_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [bettiCurve_sumElim_diagonal_right (D k) (hΔ k) t]

/-- Every `eulerCharacteristicCurve` is interval integrable on `[u, v]`. -/
theorem intervalIntegrable_eulerCharacteristicCurve {d : ℕ} {ι : Fin (d + 1) → Type*}
    [∀ k, Fintype (ι k)] (D : ∀ k : Fin (d + 1), ι k → ℝ × ℝ) (u v : ℝ) :
    IntervalIntegrable (eulerCharacteristicCurve D) volume u v := by
  have hsum : eulerCharacteristicCurve D =
      ∑ k ∈ (Finset.univ : Finset (Fin (d + 1))),
        fun t ↦ (-1 : ℝ) ^ (k : ℕ) * bettiCurve (D k) t := by
    ext t; simp [eulerCharacteristicCurve_def]
  rw [hsum]; exact IntervalIntegrable.sum Finset.univ fun k _ ↦
    (intervalIntegrable_bettiCurve (D k) u v).const_mul _

/-- Linearity of the interval integral of `eulerCharacteristicCurve` over homological degrees. -/
theorem intervalIntegral_eulerCharacteristicCurve {d : ℕ} {ι : Fin (d + 1) → Type*}
    [∀ k, Fintype (ι k)] (D : ∀ k : Fin (d + 1), ι k → ℝ × ℝ) (u v : ℝ) :
    ∫ t in u..v, eulerCharacteristicCurve D t =
      ∑ k : Fin (d + 1), (-1 : ℝ) ^ (k : ℕ) * ∫ t in u..v, bettiCurve (D k) t := by
  simp_rw [eulerCharacteristicCurve_def]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (intervalIntegrable_bettiCurve (D k) u v).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- Closed-form clamped interval integral of `eulerCharacteristicCurve` on `[u, v]` for `u ≤ v`. -/
theorem intervalIntegral_eulerCharacteristicCurve_of_le {d : ℕ} {ι : Fin (d + 1) → Type*}
    [∀ k, Fintype (ι k)] (D : ∀ k : Fin (d + 1), ι k → ℝ × ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, eulerCharacteristicCurve D t =
      ∑ k : Fin (d + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ i : ι k, max 0 (min v (D k i).2 - max u (D k i).1) := by
  rw [intervalIntegral_eulerCharacteristicCurve]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral_bettiCurve (D k) huv]

/-- Full-support interval integral of `eulerCharacteristicCurve`. -/
theorem intervalIntegral_eulerCharacteristicCurve_of_subset {d : ℕ} {ι : Fin (d + 1) → Type*}
    [∀ k, Fintype (ι k)] {D : ∀ k : Fin (d + 1), ι k → ℝ × ℝ} {u v : ℝ}
    (hu : ∀ k i, u ≤ (D k i).1) (hD : ∀ k i, IsBirthDeathPair (D k i))
    (hv : ∀ k i, (D k i).2 ≤ v) :
    ∫ t in u..v, eulerCharacteristicCurve D t =
      ∑ k : Fin (d + 1), (-1 : ℝ) ^ (k : ℕ) * totalPersistence (D k) := by
  rw [intervalIntegral_eulerCharacteristicCurve]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral_bettiCurve_of_subset (hu k) (hD k) (hv k)]

end EulerCharacteristicCurve

/-! ### Normalized life curve -/

section NormalizedLifeCurve

variable {ι κ : Type*}

/-- Normalized life curve
$sl(D)(t) = \sum_{i \in \iota} \frac{d_i - b_i}{L(D)}\,\mathbf{1}_{[b_i, d_i)}(t)$. -/
noncomputable def normalizedLifeCurve [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) : ℝ :=
  ∑ i, (Set.Ico (D i).1 (D i).2).indicator
    (fun _ ↦ ((D i).2 - (D i).1) / totalPersistence D) t

lemma normalizedLifeCurve_def [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    normalizedLifeCurve D t = ∑ i, (Set.Ico (D i).1 (D i).2).indicator
      (fun _ ↦ ((D i).2 - (D i).1) / totalPersistence D) t := by rfl

/-- Realization of `normalizedLifeCurve` as a `weightedBettiCurve`. -/
theorem normalizedLifeCurve_eq_weightedBettiCurve [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    normalizedLifeCurve D t =
      weightedBettiCurve (fun p ↦ (p.2 - p.1) / totalPersistence D) D t := by rfl

@[simp, grind =] lemma normalizedLifeCurve_of_isEmpty [Fintype ι] [IsEmpty ι] (D : ι → ℝ × ℝ)
    (t : ℝ) : normalizedLifeCurve D t = 0 := by simp [normalizedLifeCurve_def]

/-- When total persistence vanishes, `normalizedLifeCurve` vanishes everywhere. -/
theorem normalizedLifeCurve_of_totalPersistence_eq_zero [Fintype ι] {D : ι → ℝ × ℝ}
    (h0 : totalPersistence D = 0) (t : ℝ) : normalizedLifeCurve D t = 0 := by
  simp [normalizedLifeCurve_def, h0]

@[simp, grind =] theorem normalizedLifeCurve_comp_equiv [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    (e : κ ≃ ι) (t : ℝ) : normalizedLifeCurve (D ∘ e) t = normalizedLifeCurve D t := by
  rw [normalizedLifeCurve_eq_weightedBettiCurve, totalPersistence_comp_equiv,
    weightedBettiCurve_comp_equiv, ← normalizedLifeCurve_eq_weightedBettiCurve]

/-- Unconditional right diagonal invariance of `normalizedLifeCurve`. -/
theorem normalizedLifeCurve_sumElim_diagonal_right [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) (t : ℝ) :
    normalizedLifeCurve (Sum.elim D ΔK) t = normalizedLifeCurve D t := by
  rw [normalizedLifeCurve_eq_weightedBettiCurve, totalPersistence_sumElim_diagonal_right D hΔ,
    weightedBettiCurve_sumElim_diagonal_right _ D hΔ, ← normalizedLifeCurve_eq_weightedBettiCurve]

private lemma normalizedLifeCurve_eq_sum_offDiagMultiset [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    normalizedLifeCurve D t = ((offDiagMultiset D).map fun p : ℝ × ℝ ↦
      (Set.Ico p.1 p.2).indicator (fun _ ↦ (p.2 - p.1) / totalPersistence D) t).sum := by
  rw [normalizedLifeCurve_eq_weightedBettiCurve, weightedBettiCurve_eq_sum_offDiagMultiset]

/-- Diagrams with equal off-diagonal multisets have equal `normalizedLifeCurve`. -/
theorem normalizedLifeCurve_eq_of_offDiagMultiset_eq [Fintype ι] [Fintype κ]
    {D₁ : ι → ℝ × ℝ} {D₂ : κ → ℝ × ℝ} (h : offDiagMultiset D₁ = offDiagMultiset D₂) (t : ℝ) :
    normalizedLifeCurve D₁ t = normalizedLifeCurve D₂ t := by
  have hL : totalPersistence D₁ = totalPersistence D₂ := totalPersistence_eq_of_offDiagMultiset_eq h
  rw [normalizedLifeCurve_eq_sum_offDiagMultiset, h, hL,
    ← normalizedLifeCurve_eq_sum_offDiagMultiset]

/-- Nonnegativity of `normalizedLifeCurve` for birth-death diagrams. -/
theorem normalizedLifeCurve_nonneg [Fintype ι] {D : ι → ℝ × ℝ}
    (hD : ∀ i, IsBirthDeathPair (D i)) (t : ℝ) : 0 ≤ normalizedLifeCurve D t := by
  rw [normalizedLifeCurve_eq_weightedBettiCurve]
  exact weightedBettiCurve_nonneg
    (fun i ↦ div_nonneg (sub_nonneg.mpr (hD i)) (totalPersistence_nonneg hD)) t

/-- Upper bound $sl(D)(t) \le 1$ for birth-death diagrams. -/
theorem normalizedLifeCurve_le_one [Fintype ι] {D : ι → ℝ × ℝ}
    (hD : ∀ i, IsBirthDeathPair (D i)) (t : ℝ) : normalizedLifeCurve D t ≤ 1 := by
  have hL : 0 ≤ totalPersistence D := totalPersistence_nonneg hD
  rw [normalizedLifeCurve_def]
  calc ∑ i, (Set.Ico (D i).1 (D i).2).indicator
          (fun _ ↦ ((D i).2 - (D i).1) / totalPersistence D) t
      ≤ ∑ i, ((D i).2 - (D i).1) / totalPersistence D := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases ht : t ∈ Set.Ico (D i).1 (D i).2
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]; exact div_nonneg (sub_nonneg.mpr (hD i)) hL
    _ = totalPersistence D / totalPersistence D := by rw [← Finset.sum_div, totalPersistence_def]
    _ ≤ 1 := by by_cases h0 : totalPersistence D = 0 <;> simp [h0]

/-- Attainment $sl(D)(t) = 1$ when $0 < L(D)$ and every off-diagonal bar contains $t$. -/
theorem normalizedLifeCurve_eq_one_of_forall_mem [Fintype ι] {D : ι → ℝ × ℝ} {t : ℝ}
    (hD : ∀ i, IsBirthDeathPair (D i)) (hpos : 0 < totalPersistence D)
    (ht : ∀ i, (D i).1 < (D i).2 → t ∈ Set.Ico (D i).1 (D i).2) :
    normalizedLifeCurve D t = 1 := by
  rw [normalizedLifeCurve_def]
  have hsum : (∑ i : ι, (Set.Ico (D i).1 (D i).2).indicator
        (fun _ ↦ ((D i).2 - (D i).1) / totalPersistence D) t) =
      ∑ i : ι, ((D i).2 - (D i).1) / totalPersistence D := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : (D i).1 < (D i).2
    · rw [Set.indicator_of_mem (ht i hlt)]
    · have heq : (D i).1 = (D i).2 := le_antisymm (hD i) (not_lt.mp hlt)
      rw [heq, Set.Ico_self, Set.indicator_empty, sub_self, zero_div]
  rw [hsum, ← Finset.sum_div, ← totalPersistence_def, div_self hpos.ne']

/-- Every `normalizedLifeCurve` has compact support. -/
theorem hasCompactSupport_normalizedLifeCurve [Fintype ι] (D : ι → ℝ × ℝ) :
    HasCompactSupport (normalizedLifeCurve D) := by
  rw [funext (normalizedLifeCurve_eq_weightedBettiCurve D)]
  exact hasCompactSupport_weightedBettiCurve _ D

/-- Every `normalizedLifeCurve` is interval integrable on `[u, v]`. -/
theorem intervalIntegrable_normalizedLifeCurve [Fintype ι] (D : ι → ℝ × ℝ) (u v : ℝ) :
    IntervalIntegrable (normalizedLifeCurve D) volume u v := by
  rw [funext (normalizedLifeCurve_eq_weightedBettiCurve D)]
  exact intervalIntegrable_weightedBettiCurve _ D u v

/-- Closed-form interval integral of `normalizedLifeCurve` on `[u, v]` for `u ≤ v`. -/
theorem intervalIntegral_normalizedLifeCurve [Fintype ι] (D : ι → ℝ × ℝ) {u v : ℝ}
    (huv : u ≤ v) :
    ∫ t in u..v, normalizedLifeCurve D t =
      ∑ i, (((D i).2 - (D i).1) / totalPersistence D) *
        max 0 (min v (D i).2 - max u (D i).1) := by
  simp_rw [normalizedLifeCurve_eq_weightedBettiCurve]
  exact intervalIntegral_weightedBettiCurve _ D huv

/-- Full-support interval integral of `normalizedLifeCurve`. -/
theorem intervalIntegral_normalizedLifeCurve_of_subset [Fintype ι] {D : ι → ℝ × ℝ} {u v : ℝ}
    (hu : ∀ i, u ≤ (D i).1) (hD : ∀ i, IsBirthDeathPair (D i)) (hv : ∀ i, (D i).2 ≤ v) :
    ∫ t in u..v, normalizedLifeCurve D t =
      (∑ i, ((D i).2 - (D i).1) ^ 2) / totalPersistence D := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    rw [intervalIntegral_normalizedLifeCurve D ((hu i₀).trans ((hD i₀).trans (hv i₀))),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [min_eq_right (hv i), max_eq_right (hu i), max_eq_right (sub_nonneg.mpr (hD i))]; ring
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

end NormalizedLifeCurve

/-! ### Persistent entropy summary -/

section PersistentEntropySummary

variable {ι κ : Type*}

/-- Persistent entropy summary function
$S(D)(t) = -\sum_{i \in \iota} \frac{l_i}{L}\log_2\!\left(\frac{l_i}{L}\right)
\mathbf{1}_{[b_i, d_i]}(t)$, where $l_i = d_i - b_i$ and $L = \sum_i l_i$. -/
noncomputable def persistentEntropySummary [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) : ℝ :=
  - ∑ i, (Set.Icc (D i).1 (D i).2).indicator
    (fun _ ↦ (((D i).2 - (D i).1) / totalPersistence D) *
      Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D)) t

lemma persistentEntropySummary_def [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    persistentEntropySummary D t = - ∑ i, (Set.Icc (D i).1 (D i).2).indicator
      (fun _ ↦ (((D i).2 - (D i).1) / totalPersistence D) *
        Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D)) t := by rfl

@[simp, grind =] lemma persistentEntropySummary_of_isEmpty [Fintype ι] [IsEmpty ι]
    (D : ι → ℝ × ℝ) (t : ℝ) : persistentEntropySummary D t = 0 := by
  simp [persistentEntropySummary_def]

/-- When total persistence vanishes, `persistentEntropySummary` vanishes everywhere. -/
theorem persistentEntropySummary_of_totalPersistence_eq_zero [Fintype ι] {D : ι → ℝ × ℝ}
    (h0 : totalPersistence D = 0) (t : ℝ) : persistentEntropySummary D t = 0 := by
  simp [persistentEntropySummary_def, h0]

/-- Diagrams on a subsingleton index type (at most one bar) have zero persistent entropy. -/
theorem persistentEntropySummary_eq_zero_of_subsingleton [Fintype ι] [Subsingleton ι]
    (D : ι → ℝ × ℝ) (t : ℝ) : persistentEntropySummary D t = 0 := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hL : totalPersistence D = (D i₀).2 - (D i₀).1 := Finset.sum_eq_single i₀
      (fun j _ hj ↦ absurd (Subsingleton.elim j i₀) hj) (fun h ↦ absurd (Finset.mem_univ i₀) h)
    rw [persistentEntropySummary_def, Finset.sum_eq_single i₀
      (fun j _ hj ↦ absurd (Subsingleton.elim j i₀) hj) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    by_cases h0 : totalPersistence D = 0
    · simp [h0]
    · have hdiv : ((D i₀).2 - (D i₀).1) / totalPersistence D = 1 := by rw [← hL, div_self h0]
      simp [hdiv]
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

@[simp, grind =] theorem persistentEntropySummary_comp_equiv [Fintype ι] [Fintype κ]
    (D : ι → ℝ × ℝ) (e : κ ≃ ι) (t : ℝ) :
    persistentEntropySummary (D ∘ e) t = persistentEntropySummary D t := by
  rw [persistentEntropySummary_def, persistentEntropySummary_def, totalPersistence_comp_equiv]
  congr 1; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Unconditional right diagonal invariance of `persistentEntropySummary`. -/
theorem persistentEntropySummary_sumElim_diagonal_right [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) (t : ℝ) :
    persistentEntropySummary (Sum.elim D ΔK) t = persistentEntropySummary D t := by
  rw [persistentEntropySummary_def, persistentEntropySummary_def,
    totalPersistence_sumElim_diagonal_right D hΔ, Fintype.sum_sum_type]
  have hzero : (∑ k : κ, (Set.Icc (ΔK k).1 (ΔK k).2).indicator
      (fun _ ↦ (((ΔK k).2 - (ΔK k).1) / totalPersistence D) *
        Real.logb 2 (((ΔK k).2 - (ΔK k).1) / totalPersistence D)) t) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by have hk : (ΔK k).1 = (ΔK k).2 := hΔ k; simp [hk]
  simp [hzero]

private lemma persistentEntropySummary_eq_sum_offDiagMultiset [Fintype ι] (D : ι → ℝ × ℝ)
    (t : ℝ) : persistentEntropySummary D t = - ((offDiagMultiset D).map fun p : ℝ × ℝ ↦
      (Set.Icc p.1 p.2).indicator (fun _ ↦ ((p.2 - p.1) / totalPersistence D) *
        Real.logb 2 ((p.2 - p.1) / totalPersistence D)) t).sum := by
  rw [persistentEntropySummary_def]; congr 1
  exact (sum_map_offDiagMultiset_eq_sum D (fun p ↦ (Set.Icc p.1 p.2).indicator
    (fun _ ↦ ((p.2 - p.1) / totalPersistence D) *
      Real.logb 2 ((p.2 - p.1) / totalPersistence D)) t) fun p hp ↦ by simp [hp]).symm

/-- Diagrams with equal off-diagonal multisets have equal `persistentEntropySummary`. -/
theorem persistentEntropySummary_eq_of_offDiagMultiset_eq [Fintype ι] [Fintype κ]
    {D₁ : ι → ℝ × ℝ} {D₂ : κ → ℝ × ℝ} (h : offDiagMultiset D₁ = offDiagMultiset D₂) (t : ℝ) :
    persistentEntropySummary D₁ t = persistentEntropySummary D₂ t := by
  have hL : totalPersistence D₁ = totalPersistence D₂ := totalPersistence_eq_of_offDiagMultiset_eq h
  rw [persistentEntropySummary_eq_sum_offDiagMultiset, h, hL,
    ← persistentEntropySummary_eq_sum_offDiagMultiset]

private lemma entropyTerm_nonneg_of_isBirthDeathPair [Fintype ι] {D : ι → ℝ × ℝ}
    (hD : ∀ i, IsBirthDeathPair (D i)) (i : ι) :
    0 ≤ - ((((D i).2 - (D i).1) / totalPersistence D) *
      Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D)) := by
  set p := ((D i).2 - (D i).1) / totalPersistence D
  have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr (hD i)) (totalPersistence_nonneg hD)
  have hp1 : p ≤ 1 := by
    by_cases h0 : totalPersistence D = 0
    · simp [p, h0]
    · exact (div_le_one (lt_of_le_of_ne (totalPersistence_nonneg hD) (Ne.symm h0))).mpr
        (Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hD j)) (Finset.mem_univ i))
  rw [neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos hp0
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp0 hp1) (Real.log_pos one_lt_two).le)

/-- Nonnegativity of `persistentEntropySummary` for birth-death diagrams. -/
theorem persistentEntropySummary_nonneg [Fintype ι] {D : ι → ℝ × ℝ}
    (hD : ∀ i, IsBirthDeathPair (D i)) (t : ℝ) : 0 ≤ persistentEntropySummary D t := by
  rw [persistentEntropySummary_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases ht : t ∈ Set.Icc (D i).1 (D i).2
  · simp [ht, entropyTerm_nonneg_of_isBirthDeathPair hD i]
  · simp [ht]

/-- Strict positivity criterion for `persistentEntropySummary`. -/
theorem persistentEntropySummary_pos_of_mem [Fintype ι] {D : ι → ℝ × ℝ} {t : ℝ}
    (hD : ∀ j, IsBirthDeathPair (D j)) {i : ι} (hli : 0 < (D i).2 - (D i).1)
    (hlt : (D i).2 - (D i).1 < totalPersistence D) (ht : t ∈ Set.Icc (D i).1 (D i).2) :
    0 < persistentEntropySummary D t := by
  have hL : 0 < totalPersistence D := hli.trans hlt
  have hp0 : 0 < ((D i).2 - (D i).1) / totalPersistence D := div_pos hli hL
  have hlog : Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D) < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg hp0 ((div_lt_one hL).mpr hlt)) (Real.log_pos one_lt_two)
  have hterm : 0 < - (Set.Icc (D i).1 (D i).2).indicator
      (fun _ ↦ (((D i).2 - (D i).1) / totalPersistence D) *
        Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D)) t := by
    rw [Set.indicator_of_mem ht, neg_pos]; exact mul_neg_of_pos_of_neg hp0 hlog
  rw [persistentEntropySummary_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, hterm⟩
  by_cases htj : t ∈ Set.Icc (D j).1 (D j).2
  · simp [htj, entropyTerm_nonneg_of_isBirthDeathPair hD j]
  · simp [htj]

private lemma sum_neg_mul_log_le_log_card [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i : ι, p i = 1) :
    ∑ i : ι, - (p i * Real.log (p i)) ≤ Real.log (Fintype.card ι) := by
  have hN0 : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : ι, - p i * Real.log (p i) - p i * Real.log (Fintype.card ι) ≤
      1 / (Fintype.card ι : ℝ) - p i := fun i ↦ by
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hneg := Real.negMulLog_le_one_sub_self (mul_nonneg hN0.le (hp0 i))
      rw [Real.negMulLog, Real.log_mul hN0.ne' hpi] at hneg
      have hdiv := div_le_div_of_nonneg_right hneg hN0.le
      have hLhs : (-((Fintype.card ι : ℝ) * p i) *
          (Real.log (Fintype.card ι) + Real.log (p i))) / (Fintype.card ι : ℝ) =
          - p i * Real.log (p i) - p i * Real.log (Fintype.card ι) := by
        field_simp [hN0.ne']; ring
      have hRhs : (1 - (Fintype.card ι : ℝ) * p i) / (Fintype.card ι : ℝ) =
          1 / (Fintype.card ι : ℝ) - p i := by field_simp [hN0.ne']
      linarith
  have hgibbs : (∑ i : ι, (- p i * Real.log (p i) - p i * Real.log (Fintype.card ι))) ≤ 0 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one_div_cancel hN0.ne', hpsum, sub_self])
  have heq : ∑ i : ι, (- p i * Real.log (p i) - p i * Real.log (Fintype.card ι)) =
      (∑ i : ι, - (p i * Real.log (p i))) - Real.log (Fintype.card ι) := by
    rw [Finset.sum_sub_distrib]; simp_rw [neg_mul]; rw [← Finset.sum_mul, hpsum, one_mul]
  linarith

/-- Shannon upper bound: for any nonempty finite birth-death diagram $D$,
$S(D)(t) \le \log_2 |\iota|$. -/
theorem persistentEntropySummary_le_logb_card [Fintype ι] [Nonempty ι] {D : ι → ℝ × ℝ}
    (hD : ∀ i, IsBirthDeathPair (D i)) (t : ℝ) :
    persistentEntropySummary D t ≤ Real.logb 2 (Fintype.card ι) := by
  have hstep1 : persistentEntropySummary D t ≤
      ∑ i : ι, - ((((D i).2 - (D i).1) / totalPersistence D) *
        Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D)) := by
    rw [persistentEntropySummary_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases ht : t ∈ Set.Icc (D i).1 (D i).2
    · simp [ht]
    · simp [ht, entropyTerm_nonneg_of_isBirthDeathPair hD i]
  refine hstep1.trans ?_
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases h0 : totalPersistence D = 0
  · simp only [h0, div_zero, zero_mul, neg_zero, Finset.sum_const_zero]
    exact div_nonneg (Real.log_nonneg hN1) hlog2.le
  · have hL : 0 < totalPersistence D := lt_of_le_of_ne (totalPersistence_nonneg hD) (Ne.symm h0)
    let p : ι → ℝ := fun i ↦ ((D i).2 - (D i).1) / totalPersistence D
    have hpsum : ∑ i : ι, p i = 1 := by
      simp only [p, ← Finset.sum_div, ← totalPersistence_def, div_self hL.ne']
    have hlogsum := sum_neg_mul_log_le_log_card
      (fun i ↦ div_nonneg (sub_nonneg.mpr (hD i)) hL.le) hpsum
    have hlogb : (∑ i : ι, - (p i * Real.logb 2 (p i))) =
        (∑ i : ι, - (p i * Real.log (p i))) / Real.log 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Real.log_div_log]; ring
    rw [← Real.log_div_log]
    change (∑ i : ι, - (p i * Real.logb 2 (p i))) ≤ Real.log (Fintype.card ι) / Real.log 2
    rw [hlogb]; exact div_le_div_of_nonneg_right hlogsum hlog2.le

/-- Every `persistentEntropySummary` has compact support. -/
theorem hasCompactSupport_persistentEntropySummary [Fintype ι] (D : ι → ℝ × ℝ) :
    HasCompactSupport (persistentEntropySummary D) := by
  have hneg : persistentEntropySummary D = - fun t ↦ ∑ i : ι, (Set.Icc (D i).1 (D i).2).indicator
      (fun _ ↦ (((D i).2 - (D i).1) / totalPersistence D) *
        Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D)) t := rfl
  rw [hneg]; exact (hasCompactSupport_sum_indicator_subset_Icc _ _ D fun _ ↦ Set.Subset.rfl).neg

/-- Every `persistentEntropySummary` is interval integrable on `[u, v]`. -/
theorem intervalIntegrable_persistentEntropySummary [Fintype ι] (D : ι → ℝ × ℝ) (u v : ℝ) :
    IntervalIntegrable (persistentEntropySummary D) volume u v := by
  have hsum : persistentEntropySummary D =
      - ∑ i ∈ Finset.univ, fun t ↦ (Set.Icc (D i).1 (D i).2).indicator
        (fun _ ↦ (((D i).2 - (D i).1) / totalPersistence D) *
          Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D)) t := by
    ext t; simp [persistentEntropySummary_def]
  rw [hsum]; exact (IntervalIntegrable.sum Finset.univ fun i _ ↦
    intervalIntegrable_indicator_Icc_const (D i).1 (D i).2 _ u v).neg

/-- Closed-form interval integral of `persistentEntropySummary` on `[u, v]` for `u ≤ v`. -/
theorem intervalIntegral_persistentEntropySummary [Fintype ι] (D : ι → ℝ × ℝ) {u v : ℝ}
    (huv : u ≤ v) :
    ∫ t in u..v, persistentEntropySummary D t =
      - ∑ i, (((D i).2 - (D i).1) / totalPersistence D) *
        Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D) *
        max 0 (min v (D i).2 - max u (D i).1) := by
  simp_rw [persistentEntropySummary_def]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum fun i _ ↦
    intervalIntegrable_indicator_Icc_const (D i).1 (D i).2 _ u v]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦
    intervalIntegral_indicator_Icc_const_of_le (D i).1 (D i).2 _ huv

/-- Full-support interval integral of `persistentEntropySummary`. -/
theorem intervalIntegral_persistentEntropySummary_of_subset [Fintype ι] {D : ι → ℝ × ℝ}
    {u v : ℝ} (hu : ∀ i, u ≤ (D i).1) (hD : ∀ i, IsBirthDeathPair (D i))
    (hv : ∀ i, (D i).2 ≤ v) :
    ∫ t in u..v, persistentEntropySummary D t =
      - ∑ i, (((D i).2 - (D i).1) / totalPersistence D) *
        Real.logb 2 (((D i).2 - (D i).1) / totalPersistence D) * ((D i).2 - (D i).1) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    rw [intervalIntegral_persistentEntropySummary D ((hu i₀).trans ((hD i₀).trans (hv i₀)))]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [min_eq_right (hv i), max_eq_right (hu i), max_eq_right (sub_nonneg.mpr (hD i))]
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

end PersistentEntropySummary

/-! ### Quotient descents to `PlanarDiagramSpace` -/

namespace PlanarDiagramSpace

open _root_.AlgebraicTopology.PlanarDiagramSpace

section Descents

variable {ι : Type*}

/-- Total persistence descended to `PlanarDiagramSpace`. -/
noncomputable def totalPersistence (P : PlanarDiagramSpace) : ℝ :=
  (P.offDiagMultiset.map fun p : ℝ × ℝ ↦ p.2 - p.1).sum

lemma totalPersistence_def (P : PlanarDiagramSpace) :
    totalPersistence P = (P.offDiagMultiset.map fun p : ℝ × ℝ ↦ p.2 - p.1).sum := by rfl

@[simp, grind =] theorem totalPersistence_ofFamily [Fintype ι] (D : ι → ℝ × ℝ) :
    totalPersistence (ofFamily D) = PaperLib.AlgebraicTopology.totalPersistence D := by
  rw [totalPersistence_def, offDiagMultiset_ofFamily, totalPersistence_eq_sum_offDiagMultiset]

/-- Nonnegativity of `PlanarDiagramSpace.totalPersistence` on birth-death classes. -/
theorem totalPersistence_nonneg {P : PlanarDiagramSpace}
    (hP : ∀ p ∈ P.offDiagMultiset, IsBirthDeathPair p) : 0 ≤ totalPersistence P := by
  obtain ⟨n, D, rfl⟩ := exists_ofFamily P; rw [totalPersistence_ofFamily]
  exact PaperLib.AlgebraicTopology.totalPersistence_nonneg
    (forall_isBirthDeathPair_of_offDiagMultiset D hP)

/-- Chung–Lawson weighted persistence curve descended to `PlanarDiagramSpace`. -/
noncomputable def weightedBettiCurve (w : ℝ × ℝ → ℝ) (P : PlanarDiagramSpace) (t : ℝ) : ℝ :=
  (P.offDiagMultiset.map fun p : ℝ × ℝ ↦ (Set.Ico p.1 p.2).indicator (fun _ ↦ w p) t).sum

lemma weightedBettiCurve_def (w : ℝ × ℝ → ℝ) (P : PlanarDiagramSpace) (t : ℝ) :
    weightedBettiCurve w P t = (P.offDiagMultiset.map fun p : ℝ × ℝ ↦
      (Set.Ico p.1 p.2).indicator (fun _ ↦ w p) t).sum := by rfl

@[simp, grind =] theorem weightedBettiCurve_ofFamily [Fintype ι] (w : ℝ × ℝ → ℝ) (D : ι → ℝ × ℝ)
    (t : ℝ) :
    weightedBettiCurve w (ofFamily D) t =
      PaperLib.AlgebraicTopology.weightedBettiCurve w D t := by
  rw [weightedBettiCurve_def, offDiagMultiset_ofFamily,
    weightedBettiCurve_eq_sum_offDiagMultiset]

/-- Betti curve descended to `PlanarDiagramSpace`. -/
noncomputable def bettiCurve (P : PlanarDiagramSpace) (t : ℝ) : ℝ :=
  weightedBettiCurve (fun _ ↦ 1) P t

lemma bettiCurve_def (P : PlanarDiagramSpace) (t : ℝ) :
    bettiCurve P t = weightedBettiCurve (fun _ ↦ 1) P t := by rfl

@[simp, grind =] theorem bettiCurve_ofFamily [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    bettiCurve (ofFamily D) t = PaperLib.AlgebraicTopology.bettiCurve D t := by
  rw [bettiCurve_def, weightedBettiCurve_ofFamily, PaperLib.AlgebraicTopology.bettiCurve_def]

/-- Nonnegativity of `PlanarDiagramSpace.bettiCurve`. -/
theorem bettiCurve_nonneg (P : PlanarDiagramSpace) (t : ℝ) : 0 ≤ bettiCurve P t := by
  obtain ⟨n, D, rfl⟩ := exists_ofFamily P; rw [bettiCurve_ofFamily]
  exact PaperLib.AlgebraicTopology.bettiCurve_nonneg D t

/-- Interval integrability of `PlanarDiagramSpace.bettiCurve`. -/
theorem intervalIntegrable_bettiCurve (P : PlanarDiagramSpace) (u v : ℝ) :
    IntervalIntegrable (bettiCurve P) volume u v := by
  obtain ⟨n, D, rfl⟩ := exists_ofFamily P
  change IntervalIntegrable (fun t ↦ bettiCurve (ofFamily D) t) volume u v
  simp_rw [bettiCurve_ofFamily]
  exact PaperLib.AlgebraicTopology.intervalIntegrable_bettiCurve D u v

/-- Closed-form interval integral of `PlanarDiagramSpace.bettiCurve` on `[u, v]` for `u ≤ v`. -/
theorem intervalIntegral_bettiCurve (P : PlanarDiagramSpace) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, bettiCurve P t =
      (P.offDiagMultiset.map fun p : ℝ × ℝ ↦ max 0 (min v p.2 - max u p.1)).sum := by
  obtain ⟨n, D, rfl⟩ := exists_ofFamily P; simp_rw [bettiCurve_ofFamily]
  rw [PaperLib.AlgebraicTopology.intervalIntegral_bettiCurve D huv, offDiagMultiset_ofFamily]
  symm; refine sum_map_offDiagMultiset_eq_sum D _ fun p hp ↦ ?_
  rw [hp]; exact max_eq_left (by have := min_le_right v p.2; have := le_max_right u p.2; linarith)

/-- Euler characteristic curve descended to `Fin (d + 1) → PlanarDiagramSpace`. -/
noncomputable def eulerCharacteristicCurve {d : ℕ}
    (P : Fin (d + 1) → PlanarDiagramSpace) (t : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), (-1 : ℝ) ^ (k : ℕ) * bettiCurve (P k) t

lemma eulerCharacteristicCurve_def {d : ℕ} (P : Fin (d + 1) → PlanarDiagramSpace) (t : ℝ) :
    eulerCharacteristicCurve P t =
      ∑ k : Fin (d + 1), (-1 : ℝ) ^ (k : ℕ) * bettiCurve (P k) t := by rfl

@[simp] theorem eulerCharacteristicCurve_ofFamily {d : ℕ} {ι : Fin (d + 1) → Type*}
    [∀ k, Fintype (ι k)] (D : ∀ k : Fin (d + 1), ι k → ℝ × ℝ) (t : ℝ) :
    eulerCharacteristicCurve (fun k ↦ ofFamily (D k)) t =
      PaperLib.AlgebraicTopology.eulerCharacteristicCurve D t := by
  simp [eulerCharacteristicCurve_def, PaperLib.AlgebraicTopology.eulerCharacteristicCurve_def]

/-- Interval integrability of `PlanarDiagramSpace.eulerCharacteristicCurve`. -/
theorem intervalIntegrable_eulerCharacteristicCurve {d : ℕ}
    (P : Fin (d + 1) → PlanarDiagramSpace) (u v : ℝ) :
    IntervalIntegrable (eulerCharacteristicCurve P) volume u v := by
  have hsum : eulerCharacteristicCurve P =
      ∑ k ∈ (Finset.univ : Finset (Fin (d + 1))),
        fun t ↦ (-1 : ℝ) ^ (k : ℕ) * bettiCurve (P k) t := by
    ext t; simp [eulerCharacteristicCurve_def]
  rw [hsum]; exact IntervalIntegrable.sum Finset.univ fun k _ ↦
    (intervalIntegrable_bettiCurve (P k) u v).const_mul _

/-- Linearity of the interval integral of `PlanarDiagramSpace.eulerCharacteristicCurve`. -/
theorem intervalIntegral_eulerCharacteristicCurve {d : ℕ}
    (P : Fin (d + 1) → PlanarDiagramSpace) (u v : ℝ) :
    ∫ t in u..v, eulerCharacteristicCurve P t =
      ∑ k : Fin (d + 1), (-1 : ℝ) ^ (k : ℕ) * ∫ t in u..v, bettiCurve (P k) t := by
  simp_rw [eulerCharacteristicCurve_def]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (intervalIntegrable_bettiCurve (P k) u v).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- Normalized life curve descended to `PlanarDiagramSpace`. -/
noncomputable def normalizedLifeCurve (P : PlanarDiagramSpace) (t : ℝ) : ℝ :=
  (P.offDiagMultiset.map fun p : ℝ × ℝ ↦
    (Set.Ico p.1 p.2).indicator (fun _ ↦ (p.2 - p.1) / totalPersistence P) t).sum

lemma normalizedLifeCurve_def (P : PlanarDiagramSpace) (t : ℝ) :
    normalizedLifeCurve P t = (P.offDiagMultiset.map fun p : ℝ × ℝ ↦
      (Set.Ico p.1 p.2).indicator (fun _ ↦ (p.2 - p.1) / totalPersistence P) t).sum := by rfl

@[simp, grind =] theorem normalizedLifeCurve_ofFamily [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    normalizedLifeCurve (ofFamily D) t =
      PaperLib.AlgebraicTopology.normalizedLifeCurve D t := by
  rw [normalizedLifeCurve_def, offDiagMultiset_ofFamily, totalPersistence_ofFamily,
    ← normalizedLifeCurve_eq_sum_offDiagMultiset]

/-- Nonnegativity of `PlanarDiagramSpace.normalizedLifeCurve` on birth-death classes. -/
theorem normalizedLifeCurve_nonneg {P : PlanarDiagramSpace}
    (hP : ∀ p ∈ P.offDiagMultiset, IsBirthDeathPair p) (t : ℝ) :
    0 ≤ normalizedLifeCurve P t := by
  obtain ⟨n, D, rfl⟩ := exists_ofFamily P; rw [normalizedLifeCurve_ofFamily]
  exact PaperLib.AlgebraicTopology.normalizedLifeCurve_nonneg
    (forall_isBirthDeathPair_of_offDiagMultiset D hP) t

/-- Upper bound `normalizedLifeCurve P t ≤ 1` on birth-death classes. -/
theorem normalizedLifeCurve_le_one {P : PlanarDiagramSpace}
    (hP : ∀ p ∈ P.offDiagMultiset, IsBirthDeathPair p) (t : ℝ) :
    normalizedLifeCurve P t ≤ 1 := by
  obtain ⟨n, D, rfl⟩ := exists_ofFamily P; rw [normalizedLifeCurve_ofFamily]
  exact PaperLib.AlgebraicTopology.normalizedLifeCurve_le_one
    (forall_isBirthDeathPair_of_offDiagMultiset D hP) t

/-- Interval integrability of `PlanarDiagramSpace.normalizedLifeCurve`. -/
theorem intervalIntegrable_normalizedLifeCurve (P : PlanarDiagramSpace) (u v : ℝ) :
    IntervalIntegrable (normalizedLifeCurve P) volume u v := by
  obtain ⟨n, D, rfl⟩ := exists_ofFamily P
  change IntervalIntegrable (fun t ↦ normalizedLifeCurve (ofFamily D) t) volume u v
  simp_rw [normalizedLifeCurve_ofFamily]
  exact PaperLib.AlgebraicTopology.intervalIntegrable_normalizedLifeCurve D u v

/-- Persistent entropy summary descended to `PlanarDiagramSpace`. -/
noncomputable def persistentEntropySummary (P : PlanarDiagramSpace) (t : ℝ) : ℝ :=
  - (P.offDiagMultiset.map fun p : ℝ × ℝ ↦ (Set.Icc p.1 p.2).indicator (fun _ ↦
    ((p.2 - p.1) / totalPersistence P) *
      Real.logb 2 ((p.2 - p.1) / totalPersistence P)) t).sum

lemma persistentEntropySummary_def (P : PlanarDiagramSpace) (t : ℝ) :
    persistentEntropySummary P t = - (P.offDiagMultiset.map fun p : ℝ × ℝ ↦
      (Set.Icc p.1 p.2).indicator (fun _ ↦ ((p.2 - p.1) / totalPersistence P) *
        Real.logb 2 ((p.2 - p.1) / totalPersistence P)) t).sum := by rfl

@[simp, grind =] theorem persistentEntropySummary_ofFamily [Fintype ι] (D : ι → ℝ × ℝ)
    (t : ℝ) :
    persistentEntropySummary (ofFamily D) t =
      PaperLib.AlgebraicTopology.persistentEntropySummary D t := by
  rw [persistentEntropySummary_def, offDiagMultiset_ofFamily, totalPersistence_ofFamily,
    ← persistentEntropySummary_eq_sum_offDiagMultiset]

/-- Nonnegativity of `PlanarDiagramSpace.persistentEntropySummary` on birth-death classes. -/
theorem persistentEntropySummary_nonneg {P : PlanarDiagramSpace}
    (hP : ∀ p ∈ P.offDiagMultiset, IsBirthDeathPair p) (t : ℝ) :
    0 ≤ persistentEntropySummary P t := by
  obtain ⟨n, D, rfl⟩ := exists_ofFamily P; rw [persistentEntropySummary_ofFamily]
  exact PaperLib.AlgebraicTopology.persistentEntropySummary_nonneg
    (forall_isBirthDeathPair_of_offDiagMultiset D hP) t

/-- Interval integrability of `PlanarDiagramSpace.persistentEntropySummary`. -/
theorem intervalIntegrable_persistentEntropySummary (P : PlanarDiagramSpace) (u v : ℝ) :
    IntervalIntegrable (persistentEntropySummary P) volume u v := by
  obtain ⟨n, D, rfl⟩ := exists_ofFamily P
  change IntervalIntegrable (fun t ↦ persistentEntropySummary (ofFamily D) t) volume u v
  simp_rw [persistentEntropySummary_ofFamily]
  exact PaperLib.AlgebraicTopology.intervalIntegrable_persistentEntropySummary D u v

end Descents

end PlanarDiagramSpace

/-! ### Concrete benchmark theorems and sharpness counterexamples -/

section Benchmarks

/-- Benchmark: any 1-bar diagram has zero `persistentEntropySummary` everywhere. -/
theorem persistentEntropySummary_fin_one_eq_zero (b d t : ℝ) :
    persistentEntropySummary (fun _ : Fin 1 ↦ (b, d)) t = 0 :=
  persistentEntropySummary_eq_zero_of_subsingleton _ t

/-- Benchmark: the 2-bar diagram `![(0, 2), (1, 3)]` attains `persistentEntropySummary = 1 > 0`
at `t = 3 / 2`, matching the Shannon upper bound `Real.logb 2 2`. -/
theorem persistentEntropySummary_two_bar_benchmark :
    let D : Fin 2 → ℝ × ℝ := ![(0, 2), (1, 3)]
    (∀ i, IsBirthDeathPair (D i)) ∧ persistentEntropySummary D (3 / 2) = 1 ∧
      0 < persistentEntropySummary D (3 / 2) ∧
      persistentEntropySummary D (3 / 2) = Real.logb 2 (Fintype.card (Fin 2)) := by
  intro D
  have hD : ∀ i, IsBirthDeathPair (D i) := fun i ↦ by fin_cases i <;> simp [D, isBirthDeathPair_iff]
  have hL : totalPersistence D = 4 := by simp [D, totalPersistence_def, Fin.sum_univ_two]; norm_num
  have hS : persistentEntropySummary D (3 / 2) = 1 := by
    rw [persistentEntropySummary_def, hL, Fin.sum_univ_two]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply, Set.mem_Icc]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_left ⟨by norm_num, by norm_num⟩]
    have hinv : ((2 : ℝ) - 0) / 4 = (2 : ℝ)⁻¹ := by norm_num
    have hinv' : ((3 : ℝ) - 1) / 4 = (2 : ℝ)⁻¹ := by norm_num
    rw [hinv, hinv', Real.logb_inv, Real.logb_self_eq_one one_lt_two]; norm_num
  refine ⟨hD, hS, by linarith, by simp [hS]⟩

/-- Sharpness counterexample: dropping `IsBirthDeathPair` breaks nonnegativity and upper bounds. -/
example :
    totalPersistence (fun _ : Fin 1 ↦ ((3 : ℝ), 1)) < 0 ∧
      normalizedLifeCurve (![((0 : ℝ), 1), (3, 1)] : Fin 2 → ℝ × ℝ) (1 / 2) < 0 ∧
      1 < normalizedLifeCurve (![((0 : ℝ), 2), (1, 0)] : Fin 2 → ℝ × ℝ) (1 / 2) ∧
      persistentEntropySummary (![((0 : ℝ), 3), (2, 1)] : Fin 2 → ℝ × ℝ) (1 / 2) < 0 ∧
      Real.logb 2 (Fintype.card (Fin 2)) <
        persistentEntropySummary (![((0 : ℝ), 1), (4, 5 / 2)] : Fin 2 → ℝ × ℝ) (1 / 2) := by
  refine ⟨by simp [totalPersistence_def], ?_, ?_, ?_, ?_⟩
  · have hL : totalPersistence (![((0 : ℝ), 1), (3, 1)] : Fin 2 → ℝ × ℝ) = -1 := by
      simp [totalPersistence_def, Fin.sum_univ_two]; norm_num
    rw [normalizedLifeCurve_def, hL, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply, Set.mem_Ico]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_right (by rintro ⟨h, _⟩; linarith)]; norm_num
  · have hL : totalPersistence (![((0 : ℝ), 2), (1, 0)] : Fin 2 → ℝ × ℝ) = 1 := by
      simp [totalPersistence_def, Fin.sum_univ_two]; norm_num
    rw [normalizedLifeCurve_def, hL, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply, Set.mem_Ico]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_right (by rintro ⟨h, _⟩; linarith)]; norm_num
  · have hL : totalPersistence (![((0 : ℝ), 3), (2, 1)] : Fin 2 → ℝ × ℝ) = 2 := by
      simp [totalPersistence_def, Fin.sum_univ_two]; norm_num
    rw [persistentEntropySummary_def, hL, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply, Set.mem_Icc]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_right (by rintro ⟨h, _⟩; linarith)]
    have hlog : 0 < Real.logb 2 (3 / 2) :=
      div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two)
    norm_num; linarith
  · have hL : totalPersistence (![((0 : ℝ), 1), (4, 5 / 2)] : Fin 2 → ℝ × ℝ) = -1 / 2 := by
      simp [totalPersistence_def, Fin.sum_univ_two]; norm_num
    rw [persistentEntropySummary_def, hL, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply, Set.mem_Icc]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_right (by rintro ⟨h, _⟩; linarith)]
    have hratio : ((1 : ℝ) - 0) / (-1 / 2) = -2 := by norm_num
    rw [add_zero, hratio, Real.logb_neg_eq_logb, Real.logb_self_eq_one one_lt_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]; norm_num

example :
    let D : Fin 2 → ℝ × ℝ := ![(0, 2), (1, 3)]
    let E : ∀ k : Fin 2, (fun _ : Fin 2 ↦ Fin 1) k → ℝ × ℝ :=
      fun k ↦ if k = 0 then fun _ ↦ (0, 3) else fun _ ↦ (1, 2)
    bettiCurve D (1 / 2) = 1 ∧ bettiCurve D (3 / 2) = 2 ∧ bettiCurve D 5 = 0 ∧
      ∫ t in (0 : ℝ)..3, bettiCurve D t = 4 ∧ normalizedLifeCurve D (3 / 2) = 1 ∧
      normalizedLifeCurve D (1 / 2) = 1 / 2 ∧ eulerCharacteristicCurve E (1 / 2) = 1 ∧
      eulerCharacteristicCurve E (3 / 2) = 0 ∧
      ∫ t in (0 : ℝ)..3, eulerCharacteristicCurve E t = 2 := by
  intro D E
  have hL : totalPersistence D = 4 := by simp [D, totalPersistence_def, Fin.sum_univ_two]; norm_num
  have hD : ∀ i : Fin 2, IsBirthDeathPair (D i) := fun i ↦ by
    fin_cases i <;> simp [D, isBirthDeathPair_iff]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bettiCurve_eq_sum_indicator, Fin.sum_univ_two]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply, Set.mem_Ico]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_right (by rintro ⟨h, _⟩; linarith)]; norm_num
  · rw [bettiCurve_eq_sum_indicator, Fin.sum_univ_two]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply, Set.mem_Ico]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_left ⟨by norm_num, by norm_num⟩]; norm_num
  · exact bettiCurve_eq_zero_of_notMem_Ico (u := 0) (v := 3)
      (fun i ↦ by fin_cases i <;> dsimp only [D] <;> norm_num)
      (fun i ↦ by fin_cases i <;> dsimp only [D] <;> norm_num) (fun h ↦ by linarith [h.2])
  · rw [intervalIntegral_bettiCurve_of_subset
      (fun i ↦ by fin_cases i <;> dsimp only [D] <;> norm_num) hD
      (fun i ↦ by fin_cases i <;> dsimp only [D] <;> norm_num), hL]
  · refine normalizedLifeCurve_eq_one_of_forall_mem hD (by linarith) fun i _ ↦ ?_
    fin_cases i <;> dsimp only [D] <;> constructor <;> norm_num
  · rw [normalizedLifeCurve_def, hL, Fin.sum_univ_two]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply, Set.mem_Ico]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_right (by rintro ⟨h, _⟩; linarith)]; norm_num
  · rw [eulerCharacteristicCurve_one, bettiCurve_eq_sum_indicator, bettiCurve_eq_sum_indicator]
    simp only [E, ↓reduceIte, hne, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Set.indicator_apply, Set.mem_Ico]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_right (by rintro ⟨h, _⟩; linarith)]; norm_num
  · rw [eulerCharacteristicCurve_one, bettiCurve_eq_sum_indicator, bettiCurve_eq_sum_indicator]
    simp only [E, ↓reduceIte, hne, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Set.indicator_apply, Set.mem_Ico]
    rw [ite_eq_left ⟨by norm_num, by norm_num⟩, ite_eq_left ⟨by norm_num, by norm_num⟩]; norm_num
  · rw [intervalIntegral_eulerCharacteristicCurve_of_le E (by norm_num), Fin.sum_univ_two]
    simp [E]; norm_num

end Benchmarks

end PaperLib.AlgebraicTopology
