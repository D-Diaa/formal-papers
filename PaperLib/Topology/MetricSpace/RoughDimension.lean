/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Rough Packing Numbers and Rough Dimension

This module formalizes rough packing numbers (`Metric.roughPackingNumber`, $\beta_E(r)$) and rough
dimension (`Metric.roughDim`, $\dim_{\mathrm{r}}(E)$) in arbitrary pseudometric spaces, proves the
general comparison $\dim_{\mathrm{H}}(E) \le \dim_{\mathrm{r}}(E)$ against Hausdorff dimension in
metric spaces, develops asymptotic upper-bound criteria suited to multi-scale singular-set
estimates, and establishes exact witness evaluations on $[0, 1]$, $\mathbb{Q} \cap [0, 1]$, and
$\mathbb{R}$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Metric.roughPackingNumber`: maximal cardinality (in $\mathbb{N} \cup \{\infty\}$) of an
  $r$-separated subset of $E$.
* `Metric.roughDim`: rough dimension $\dim_{\mathrm{r}}(E) \in [0, \infty]$, the infimum of
  exponents $\alpha > 0$ for which $r^{\alpha} \beta_E(r) \to 0$ as $r \to 0^+$.

## Main results

* `Metric.IsSeparatedBy.encard_le_roughPackingNumber`,
  `Metric.roughPackingNumber_le_iff_forall_encard_le`,
  `Metric.roughPackingNumber_le_of_forall_finset_card_le`,
  `Metric.roughPackingNumber_le_encard_self`, `Metric.roughPackingNumber_eq_zero`,
  `Metric.roughPackingNumber_pos_iff`, `Metric.roughPackingNumber_singleton`,
  `Metric.roughPackingNumber_mono`, `Metric.roughPackingNumber_anti`,
  `Metric.roughPackingNumber_union_le`, `Metric.roughPackingNumber_finset_biUnion_le`,
  `Metric.roughPackingNumber_closure_le`: complete lattice, monotonicity, subadditivity, and
  closure scale-halving API for $\beta_E(r)$.
* `Metric.roughDim_le_of_tendsto`, `Metric.exists_tendsto_of_roughDim_lt`,
  `Metric.roughDim_mono`, `Metric.roughDim_eq_zero_of_finite`, `Metric.roughDim_union`,
  `Metric.roughDim_closure`: monotonicity, finite stability, and closure invariance of
  $\dim_{\mathrm{r}}(E)$.
* `Metric.roughDim_le_of_eventually_le`, `Metric.roughDim_le_of_eventually_mul_le`,
  `Metric.roughDim_eq_top_of_frequently_roughPackingNumber_eq_top`: power-law asymptotic upper
  bounds and infinite-dimension criteria.
* `Metric.dimH_le_roughDim`: Hausdorff--rough dimension inequality
  $\dim_{\mathrm{H}}(E) \le \dim_{\mathrm{r}}(E)$ in any metric space.
* `Metric.roughPackingNumber_Icc_zero_one_le`, `Metric.roughDim_Icc_zero_one`,
  `Metric.roughPackingNumber_univ_real`, `Metric.roughDim_univ_real`,
  `Metric.dimH_and_roughDim_rat_Icc_zero_one`: nontrivial exact evaluations and strict-inequality
  witnesses on $\mathbb{R}$.

## References

* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics 33, American Mathematical Society, 2001, Section 10.6.4, `doi:10.1090/gsm/033`.
* J. M. Fraser, *Assouad Dimension and Fractal Geometry*, Cambridge University Press, 2020,
  `doi:10.1017/9781108778459`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Metric

/-! ### Rough Packing Number -/

section RoughPackingNumber

variable {X : Type*} [PseudoMetricSpace X]

/-- The $r$-rough packing number $\beta_E(r) \in \mathbb{N} \cup \{\infty\}$ of a subset
$E \subseteq X$ of a pseudometric space is the supremum of cardinalities of non-strict
$r$-separated subsets $S \subseteq E$. -/
@[expose] noncomputable def roughPackingNumber (r : ℝ) (E : Set X) : ℕ∞ :=
  ⨆ (S : Set X) (_ : S ⊆ E) (_ : IsSeparatedBy r S), S.encard

/-- Definitional unfolding of `Metric.roughPackingNumber`. -/
theorem roughPackingNumber_def (r : ℝ) (E : Set X) :
    roughPackingNumber r E =
      ⨆ (S : Set X) (_ : S ⊆ E) (_ : IsSeparatedBy r S), S.encard :=
  rfl

/-- Characterization of an upper bound on `Metric.roughPackingNumber r E` by universal bounds over
all $r$-separated subsets $S \subseteq E$. -/
theorem roughPackingNumber_le_iff_forall_encard_le {r : ℝ} {E : Set X} {m : ℕ∞} :
    roughPackingNumber r E ≤ m ↔
      ∀ S : Set X, S ⊆ E → IsSeparatedBy r S → S.encard ≤ m := by
  simp only [roughPackingNumber, iSup_le_iff]

/-- If every $r$-separated subset $S \subseteq E$ has cardinality at most $m$, then
$\beta_E(r) \le m$. -/
theorem roughPackingNumber_le_of_forall_encard_le {r : ℝ} {E : Set X} {m : ℕ∞}
    (h : ∀ S : Set X, S ⊆ E → IsSeparatedBy r S → S.encard ≤ m) :
    roughPackingNumber r E ≤ m :=
  roughPackingNumber_le_iff_forall_encard_le.mpr h

/-- Every $r$-separated subset $S \subseteq E$ has cardinality at most $\beta_E(r)$. -/
theorem IsSeparatedBy.encard_le_roughPackingNumber {r : ℝ} {S E : Set X}
    (hS : IsSeparatedBy r S) (hSE : S ⊆ E) :
    S.encard ≤ roughPackingNumber r E :=
  le_iSup₂_of_le S hSE (le_iSup_of_le hS le_rfl)

/-- If every finite $r$-separated subset $F \subseteq E$ has cardinality at most $m$, then
$\beta_E(r) \le m$. -/
theorem roughPackingNumber_le_of_forall_finset_card_le {r : ℝ} {E : Set X} {m : ℕ∞}
    (h : ∀ F : Finset X, (F : Set X) ⊆ E → IsSeparatedBy r (F : Set X) → (F.card : ℕ∞) ≤ m) :
    roughPackingNumber r E ≤ m := by
  cases m with
  | top => exact le_top
  | coe k =>
    refine roughPackingNumber_le_of_forall_encard_le fun S hSE hS ↦ ?_
    by_cases hS_fin : S.Finite
    · rw [hS_fin.encard_eq_coe_toFinset_card]
      exact h hS_fin.toFinset (by simpa) (hS.subset (by simp))
    · obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hS_fin (k + 1)
      have hle := h F (hFS.trans hSE) (hS.subset hFS)
      rw [hFcard] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

/-- The $r$-rough packing number of $E$ is at most the cardinality of $E$. -/
theorem roughPackingNumber_le_encard_self (r : ℝ) (E : Set X) :
    roughPackingNumber r E ≤ E.encard :=
  roughPackingNumber_le_of_forall_encard_le fun _ hSE _ ↦ encard_le_encard hSE

/-- The $r$-rough packing number of the empty set is $0$. -/
@[simp, grind =]
theorem roughPackingNumber_empty (r : ℝ) : roughPackingNumber r (∅ : Set X) = 0 := by
  simp [roughPackingNumber]

/-- The $r$-rough packing number of $E$ vanishes if and only if $E = \emptyset$. -/
@[simp]
theorem roughPackingNumber_eq_zero {r : ℝ} {E : Set X} :
    roughPackingNumber r E = 0 ↔ E = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : (1 : ℕ∞) ≤ roughPackingNumber r E := by
    calc
      (1 : ℕ∞) = ({x} : Set X).encard := (encard_singleton x).symm
      _ ≤ roughPackingNumber r E :=
        IsSeparatedBy.singleton.encard_le_roughPackingNumber (singleton_subset_iff.mpr hx)
  simp [h] at h1

/-- The $r$-rough packing number of $E$ is strictly positive if and only if $E$ is nonempty. -/
@[simp]
theorem roughPackingNumber_pos_iff {r : ℝ} {E : Set X} :
    0 < roughPackingNumber r E ↔ E.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, roughPackingNumber_eq_zero, nonempty_iff_ne_empty]

/-- Every singleton set has $r$-rough packing number $1$. -/
@[simp, grind =]
theorem roughPackingNumber_singleton (r : ℝ) (x : X) :
    roughPackingNumber r ({x} : Set X) = 1 := by
  refine le_antisymm
    ((roughPackingNumber_le_encard_self r {x}).trans_eq (encard_singleton x)) ?_
  calc
    (1 : ℕ∞) = ({x} : Set X).encard := (encard_singleton x).symm
    _ ≤ roughPackingNumber r {x} := IsSeparatedBy.singleton.encard_le_roughPackingNumber Subset.rfl

/-- For every positive threshold $0 < r$, every singleton set has $r$-rough packing number $1$. -/
theorem roughPackingNumber_singleton_of_pos {r : ℝ} (hr : 0 < r) (x : X) :
    roughPackingNumber r ({x} : Set X) = 1 := by
  refine le_antisymm
    ((roughPackingNumber_le_encard_self r {x}).trans_eq (encard_singleton x)) ?_
  obtain ⟨B, hBsub, hBsep, _, hBne⟩ := exists_maximal_isSeparatedBy (C := ({x} : Set X)) hr
  exact (Order.one_le_iff_pos.mpr (Set.encard_pos.mpr (hBne (singleton_nonempty x)))).trans
    (hBsep.encard_le_roughPackingNumber hBsub)

/-- Subset monotonicity of `Metric.roughPackingNumber`:
$E \subseteq F \implies \beta_E(r) \le \beta_F(r)$. -/
@[gcongr]
theorem roughPackingNumber_mono {r : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    roughPackingNumber r E ≤ roughPackingNumber r F :=
  roughPackingNumber_le_of_forall_encard_le fun _ hSE hS ↦
    hS.encard_le_roughPackingNumber (hSE.trans hEF)

/-- Antitonicity of `Metric.roughPackingNumber` in the separation scale:
$r_1 \le r_2 \implies \beta_E(r_2) \le \beta_E(r_1)$. -/
@[gcongr]
theorem roughPackingNumber_anti {r₁ r₂ : ℝ} {E : Set X} (hr : r₁ ≤ r₂) :
    roughPackingNumber r₂ E ≤ roughPackingNumber r₁ E :=
  roughPackingNumber_le_of_forall_encard_le fun _ hSE hS ↦
    (hS.anti hr).encard_le_roughPackingNumber hSE

/-- Finite subadditivity of `Metric.roughPackingNumber` for binary unions:
$\beta_{A \cup B}(r) \le \beta_A(r) + \beta_B(r)$. -/
theorem roughPackingNumber_union_le (r : ℝ) (A B : Set X) :
    roughPackingNumber r (A ∪ B) ≤ roughPackingNumber r A + roughPackingNumber r B := by
  refine roughPackingNumber_le_of_forall_encard_le fun S hSAB hS ↦ ?_
  have hS_sub : S ⊆ (S ∩ A) ∪ (S ∩ B) := fun x hx ↦
    (hSAB hx).elim (fun hA ↦ Or.inl ⟨hx, hA⟩) (fun hB ↦ Or.inr ⟨hx, hB⟩)
  calc
    S.encard ≤ ((S ∩ A) ∪ (S ∩ B)).encard := encard_le_encard hS_sub
    _ ≤ (S ∩ A).encard + (S ∩ B).encard := encard_union_le _ _
    _ ≤ roughPackingNumber r A + roughPackingNumber r B :=
      add_le_add
        ((hS.subset inter_subset_left).encard_le_roughPackingNumber inter_subset_right)
        ((hS.subset inter_subset_left).encard_le_roughPackingNumber inter_subset_right)

/-- Finite subadditivity of `Metric.roughPackingNumber` over `Finset`-indexed unions:
$\beta_{\bigcup_{i \in s} E_i}(r) \le \sum_{i \in s} \beta_{E_i}(r)$. -/
theorem roughPackingNumber_finset_biUnion_le {ι : Type*} (r : ℝ) (s : Finset ι)
    (E : ι → Set X) :
    roughPackingNumber r (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, roughPackingNumber r (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (roughPackingNumber_union_le r (E i) (⋃ j ∈ s, E j)).trans
      (add_le_add le_rfl ih)

/-- Passing to the closure halves the separation scale: for any $r > 0$,
$\beta_{\overline{E}}(r) \le \beta_E(r / 2)$. -/
theorem roughPackingNumber_closure_le {r : ℝ} (hr : 0 < r) (E : Set X) :
    roughPackingNumber r (closure E) ≤ roughPackingNumber (r / 2) E := by
  refine roughPackingNumber_le_of_forall_encard_le fun S hScl hSsep ↦ ?_
  -- Step 1: Approximate each point of S by a point in E within r / 4.
  have hex : ∀ x : S, ∃ y ∈ E, dist (x : X) y < r / 4 := fun x ↦
    Metric.mem_closure_iff.mp (hScl x.2) (r / 4) (by linarith)
  choose f hfE hfdist using hex
  -- Step 2: Check injectivity and (r / 2)-separation of the approximated points.
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    have hdist : r ≤ dist (x : X) (y : X) := hSsep x.2 y.2 (Subtype.coe_ne_coe.mpr hne)
    have htri : dist (x : X) (y : X) ≤ dist (x : X) (f x) + dist (y : X) (f y) := by
      rw [← hxy, dist_comm (y : X) (f x)]
      exact dist_triangle _ _ _
    linarith [hfdist x, hfdist y]
  have hS'_sep : IsSeparatedBy (r / 2) (range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    have hxy_ne : (x : X) ≠ (y : X) := fun h ↦ hne (congrArg f (Subtype.ext h))
    have hdist : r ≤ dist (x : X) (y : X) := hSsep x.2 y.2 hxy_ne
    have htri1 : dist (x : X) (y : X) ≤ dist (x : X) (f x) + dist (f x) (y : X) :=
      dist_triangle _ _ _
    have htri2 : dist (f x) (y : X) ≤ dist (f x) (f y) + dist (f y) (y : X) :=
      dist_triangle _ _ _
    have hcomm : dist (f y) (y : X) = dist (y : X) (f y) := dist_comm _ _
    linarith [hfdist x, hfdist y]
  have henc : S.encard = (range f).encard := by
    rw [← image_univ, hf_inj.injOn.encard_image, ← Subtype.val_injective.injOn.encard_image,
      image_univ, Subtype.range_coe]
  rw [henc]
  exact hS'_sep.encard_le_roughPackingNumber (range_subset_iff.mpr hfE)

end RoughPackingNumber

/-! ### Rough Dimension and Foundational Properties -/

section RoughDimension

variable {X : Type*} [PseudoMetricSpace X]

/-- The rough dimension $\dim_{\mathrm{r}}(E) \in [0, \infty]$ of a subset $E \subseteq X$ of a
pseudometric space is the infimum of exponents $\alpha > 0$ for which
$r^{\alpha} \beta_E(r) \to 0$ as $r \to 0^+$. -/
@[expose] noncomputable def roughDim (E : Set X) : ℝ≥0∞ :=
  ⨅ (α : ℝ≥0) (_ : 0 < α)
    (_ : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 0)),
    (α : ℝ≥0∞)

/-- Definitional unfolding of `Metric.roughDim`. -/
theorem roughDim_def (E : Set X) :
    roughDim E =
      ⨅ (α : ℝ≥0) (_ : 0 < α)
        (_ : Tendsto
          (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞))
          (𝓝[>] 0) (𝓝 0)),
        (α : ℝ≥0∞) :=
  rfl

/-- For any positive exponent $\alpha > 0$, $r^{\alpha} \to 0$ as $r \to 0^+$ in $\mathbb{R}$. -/
private lemma tendsto_rpow_nhdsGT_zero {α : ℝ≥0} (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ r ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow (NNReal.coe_pos.mpr hα).ne'] using
    ((Real.continuousAt_rpow_const 0 (α : ℝ)
      (Or.inr (NNReal.coe_nonneg α))).tendsto).mono_left nhdsWithin_le_nhds

/-- For any positive exponent $\alpha > 0$, $\mathrm{ofReal}(r)^{\alpha} \to 0$ as $r \to 0^+$
in $[0, \infty]$. -/
private lemma tendsto_ofReal_rpow_nhdsGT_zero {α : ℝ≥0} (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have heq :
      (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ)) =ᶠ[𝓝[>] 0]
        (fun r : ℝ ↦ ENNReal.ofReal (r ^ (α : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ENNReal.ofReal_rpow_of_pos hr
  refine Tendsto.congr' heq.symm ?_
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_rpow_nhdsGT_zero hα)

/-- Scaling identity $\mathrm{ofReal}(2 r)^{\alpha} = 2^{\alpha} \mathrm{ofReal}(r)^{\alpha}$ in
$[0, \infty]$. -/
private lemma ofReal_two_mul_rpow (α : ℝ≥0) (r : ℝ) :
    ENNReal.ofReal (2 * r) ^ (α : ℝ) = (2 : ℝ≥0∞) ^ (α : ℝ) * ENNReal.ofReal r ^ (α : ℝ) := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.mul_rpow_of_nonneg _ _ α.coe_nonneg]

/-- If $\alpha > 0$ satisfies $r^{\alpha} \beta_E(r) \to 0$ as $r \to 0^+$, then
$\dim_{\mathrm{r}}(E) \le \alpha$. -/
theorem roughDim_le_of_tendsto {E : Set X} {α : ℝ≥0} (hα : 0 < α)
    (hlim : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 0)) :
    roughDim E ≤ (α : ℝ≥0∞) :=
  iInf_le_of_le α (iInf_le_of_le hα (iInf_le_of_le hlim le_rfl))

/-- If $\dim_{\mathrm{r}}(E) < t$, then there exists $\alpha \in \mathbb{R}_{\ge 0}$ with
$0 < \alpha$, $(\alpha : \mathbb{R}_{\ge 0\infty}) < t$, and $r^{\alpha} \beta_E(r) \to 0$ as
$r \to 0^+$. -/
theorem exists_tendsto_of_roughDim_lt {E : Set X} {t : ℝ≥0∞} (ht : roughDim E < t) :
    ∃ α : ℝ≥0, 0 < α ∧ (α : ℝ≥0∞) < t ∧
      Tendsto
        (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞))
        (𝓝[>] 0) (𝓝 0) := by
  simp only [roughDim, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨α, hα_pos, hlim, hαt⟩
  exact ⟨α, hα_pos, hαt, hlim⟩

/-- Subset monotonicity of rough dimension:
$E \subseteq F \implies \dim_{\mathrm{r}}(E) \le \dim_{\mathrm{r}}(F)$. -/
@[gcongr]
theorem roughDim_mono {E F : Set X} (hEF : E ⊆ F) : roughDim E ≤ roughDim F := by
  refine le_iInf₂ fun α hα ↦ le_iInf fun hlim ↦ roughDim_le_of_tendsto hα ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun r ↦ ?_
  exact mul_le_mul_of_nonneg_left (ENat.toENNReal_mono (roughPackingNumber_mono hEF)) zero_le

/-- Every finite subset of a pseudometric space has rough dimension $0$. -/
theorem roughDim_eq_zero_of_finite {E : Set X} (hE : E.Finite) : roughDim E = 0 := by
  refine le_antisymm (le_of_forall_gt fun b hb ↦ ?_) zero_le
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨α, hα_pos, hαb⟩
  have hα_pos' : 0 < α := by exact_mod_cast hα_pos
  have hlim : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto
        (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ) * (hE.toFinset.card : ℝ≥0∞))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const (tendsto_ofReal_rpow_nhdsGT_zero hα_pos')
          (Or.inr (ENNReal.natCast_ne_top _))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ zero_le) fun r ↦ ?_
    have hcard : (roughPackingNumber r E : ℝ≥0∞) ≤ (hE.toFinset.card : ℝ≥0∞) := by
      have hle : roughPackingNumber r E ≤ hE.toFinset.card :=
        (roughPackingNumber_le_encard_self r E).trans_eq hE.encard_eq_coe_toFinset_card
      simpa using ENat.toENNReal_mono hle
    exact mul_le_mul_of_nonneg_left hcard zero_le
  exact (roughDim_le_of_tendsto hα_pos' hlim).trans_lt hαb

/-- The empty set has rough dimension $0$. -/
@[simp, grind =]
theorem roughDim_empty : roughDim (∅ : Set X) = 0 :=
  roughDim_eq_zero_of_finite finite_empty

/-- Every singleton set has rough dimension $0$. -/
@[simp]
theorem roughDim_singleton (x : X) : roughDim ({x} : Set X) = 0 :=
  roughDim_eq_zero_of_finite (finite_singleton x)

/-- Finite stability under binary unions:
$\dim_{\mathrm{r}}(A \cup B) = \max(\dim_{\mathrm{r}}(A), \dim_{\mathrm{r}}(B))$. -/
@[simp]
theorem roughDim_union (A B : Set X) :
    roughDim (A ∪ B) = max (roughDim A) (roughDim B) := by
  refine le_antisymm ?_
    (max_le (roughDim_mono subset_union_left) (roughDim_mono subset_union_right))
  refine le_of_forall_gt fun t ht ↦ ?_
  have htA : roughDim A < t := (le_max_left _ _).trans_lt ht
  have htB : roughDim B < t := (le_max_right _ _).trans_lt ht
  obtain ⟨α₁, hα₁_pos, hα₁_lt, hlimA⟩ := exists_tendsto_of_roughDim_lt htA
  obtain ⟨α₂, _, hα₂_lt, hlimB⟩ := exists_tendsto_of_roughDim_lt htB
  let α : ℝ≥0 := max α₁ α₂
  have hα_pos : 0 < α := lt_of_lt_of_le hα₁_pos (le_max_left _ _)
  have hα_lt : (α : ℝ≥0∞) < t := max_lt hα₁_lt hα₂_lt
  have hlim_sum : Tendsto
      (fun r : ℝ ↦
        ENNReal.ofReal r ^ (α₁ : ℝ) * (roughPackingNumber r A : ℝ≥0∞) +
          ENNReal.ofReal r ^ (α₂ : ℝ) * (roughPackingNumber r B : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using hlimA.add hlimB
  have hle_ev :
      (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r (A ∪ B) : ℝ≥0∞)) ≤ᶠ[𝓝[>] 0]
        (fun r : ℝ ↦
          ENNReal.ofReal r ^ (α₁ : ℝ) * (roughPackingNumber r A : ℝ≥0∞) +
            ENNReal.ofReal r ^ (α₂ : ℝ) * (roughPackingNumber r B : ℝ≥0∞)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hr1 : ENNReal.ofReal r ≤ 1 := ENNReal.ofReal_le_one.mpr hr.2.le
    have hp1 : ENNReal.ofReal r ^ (α : ℝ) ≤ ENNReal.ofReal r ^ (α₁ : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_ge hr1 (by exact_mod_cast le_max_left α₁ α₂)
    have hp2 : ENNReal.ofReal r ^ (α : ℝ) ≤ ENNReal.ofReal r ^ (α₂ : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_ge hr1 (by exact_mod_cast le_max_right α₁ α₂)
    have hpack :
        (roughPackingNumber r (A ∪ B) : ℝ≥0∞) ≤
          (roughPackingNumber r A : ℝ≥0∞) + (roughPackingNumber r B : ℝ≥0∞) := by
      simpa only [ENat.toENNReal_add] using
        ENat.toENNReal_mono (roughPackingNumber_union_le r A B)
    calc
      ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r (A ∪ B) : ℝ≥0∞)
        ≤ ENNReal.ofReal r ^ (α : ℝ) *
            ((roughPackingNumber r A : ℝ≥0∞) + (roughPackingNumber r B : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_left hpack zero_le
      _ = ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r A : ℝ≥0∞) +
            ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r B : ℝ≥0∞) := mul_add _ _ _
      _ ≤ ENNReal.ofReal r ^ (α₁ : ℝ) * (roughPackingNumber r A : ℝ≥0∞) +
            ENNReal.ofReal r ^ (α₂ : ℝ) * (roughPackingNumber r B : ℝ≥0∞) :=
          add_le_add (mul_le_mul_of_nonneg_right hp1 zero_le)
            (mul_le_mul_of_nonneg_right hp2 zero_le)
  have hlimAB : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r (A ∪ B) : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
      (Eventually.of_forall fun _ ↦ zero_le) hle_ev
  exact (roughDim_le_of_tendsto hα_pos hlimAB).trans_lt hα_lt

/-- Closure invariance of rough dimension:
$\dim_{\mathrm{r}}(\overline{E}) = \dim_{\mathrm{r}}(E)$. -/
@[simp]
theorem roughDim_closure (E : Set X) : roughDim (closure E) = roughDim E := by
  refine le_antisymm ?_ (roughDim_mono subset_closure)
  refine le_iInf₂ fun α hα ↦ le_iInf fun hlim ↦ roughDim_le_of_tendsto hα ?_
  have hhalf_tend : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [id_eq, zero_div] using
        ((continuousAt_id (x := (0 : ℝ))).div_const 2).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact half_pos hr
  have hlim_half : Tendsto
      (fun r : ℝ ↦
        (2 : ℝ≥0∞) ^ (α : ℝ) *
          (ENNReal.ofReal (r / 2) ^ (α : ℝ) * (roughPackingNumber (r / 2) E : ℝ≥0∞)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc_ne_top : (2 : ℝ≥0∞) ^ (α : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg ENNReal.ofNat_ne_top
    simpa only [Function.comp_def, mul_zero] using
      ENNReal.Tendsto.const_mul (hlim.comp hhalf_tend) (Or.inr hc_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_half
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := hr
  have hpow : ENNReal.ofReal r ^ (α : ℝ) =
      (2 : ℝ≥0∞) ^ (α : ℝ) * ENNReal.ofReal (r / 2) ^ (α : ℝ) := by
    conv_lhs => rw [show r = 2 * (r / 2) by ring]
    exact ofReal_two_mul_rpow α (r / 2)
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (ENat.toENNReal_mono (roughPackingNumber_closure_le hr_pos E)) zero_le)
    zero_le

/-- Asymptotic power-law upper bound for rough dimension: if
$\beta_E(r) \le C r^{-k}$ for all sufficiently small $r > 0$, then $\dim_{\mathrm{r}}(E) \le k$. -/
theorem roughDim_le_of_eventually_le {E : Set X} {k : ℝ≥0} {C r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ r ∈ Ioo 0 r₀,
      (roughPackingNumber r E : ℝ≥0∞) ≤ ENNReal.ofReal (C * r⁻¹ ^ (k : ℝ))) :
    roughDim E ≤ (k : ℝ≥0∞) := by
  refine le_of_forall_gt fun b hb ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hkt, htb⟩
  have hkt' : k < t := by exact_mod_cast hkt
  let a : ℝ≥0 := t - k
  have ha_pos : 0 < a := tsub_pos_of_lt hkt'
  have hka : k + a = t := add_tsub_cancel_of_le hkt'.le
  have ht_pos : 0 < t := lt_of_le_of_lt k.coe_nonneg hkt'
  let M : ℝ := max C 0
  have hlim_rhs : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (M * r ^ (a : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hreal : Tendsto (fun r : ℝ ↦ M * r ^ (a : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_nhdsGT_zero ha_pos).const_mul M
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hle_ev :
      (fun r : ℝ ↦ ENNReal.ofReal r ^ (t : ℝ) * (roughPackingNumber r E : ℝ≥0∞)) ≤ᶠ[𝓝[>] 0]
        (fun r : ℝ ↦ ENNReal.ofReal (M * r ^ (a : ℝ))) := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hr_pos : 0 < r := hr.1
    have hrk_pos : 0 < r ^ (k : ℝ) := Real.rpow_pos_of_pos hr_pos _
    have hC_le : C * r⁻¹ ^ (k : ℝ) ≤ M * r⁻¹ ^ (k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    calc
      ENNReal.ofReal r ^ (t : ℝ) * (roughPackingNumber r E : ℝ≥0∞)
        ≤ ENNReal.ofReal (r ^ (t : ℝ)) * ENNReal.ofReal (M * r⁻¹ ^ (k : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_pos hr_pos]
          exact mul_le_mul_of_nonneg_left
            ((hbound r hr).trans (ENNReal.ofReal_le_ofReal hC_le)) zero_le
      _ = ENNReal.ofReal (r ^ (t : ℝ) * (M * r⁻¹ ^ (k : ℝ))) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)).symm
      _ = ENNReal.ofReal (M * r ^ (a : ℝ)) := by
          congr 1
          have ht_real : (t : ℝ) = (k : ℝ) + (a : ℝ) := by exact_mod_cast hka.symm
          rw [ht_real, Real.rpow_add hr_pos, Real.inv_rpow hr_pos.le]
          field_simp [hrk_pos.ne']
  have hlim : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal r ^ (t : ℝ) * (roughPackingNumber r E : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ zero_le) hle_ev
  exact (roughDim_le_of_tendsto ht_pos hlim).trans_lt htb

/-- Scaled asymptotic power-law upper bound for rough dimension: if $c > 0$, $r_0 > 0$, and
$\beta_E(c r) \le C r^{-k}$ for all $r \in (0, r_0)$, then $\dim_{\mathrm{r}}(E) \le k$. -/
theorem roughDim_le_of_eventually_mul_le {E : Set X} {k : ℝ≥0} {c C r₀ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀)
    (hbound : ∀ r ∈ Ioo 0 r₀,
      (roughPackingNumber (c * r) E : ℝ≥0∞) ≤ ENNReal.ofReal (C * r⁻¹ ^ (k : ℝ))) :
    roughDim E ≤ (k : ℝ≥0∞) := by
  refine roughDim_le_of_eventually_le (C := C * c ^ (k : ℝ)) (r₀ := c * r₀)
    (mul_pos hc hr₀) fun s hs ↦ ?_
  have hr_mem : c⁻¹ * s ∈ Ioo 0 r₀ := ⟨mul_pos (inv_pos.mpr hc) hs.1, by
    calc
      c⁻¹ * s < c⁻¹ * (c * r₀) := mul_lt_mul_of_pos_left hs.2 (inv_pos.mpr hc)
      _ = r₀ := inv_mul_cancel_left₀ hc.ne' r₀⟩
  have hcs : c * (c⁻¹ * s) = s := mul_inv_cancel_left₀ hc.ne' s
  have hstep := hbound (c⁻¹ * s) hr_mem
  rw [hcs] at hstep
  have hpow : C * (c⁻¹ * s)⁻¹ ^ (k : ℝ) = (C * c ^ (k : ℝ)) * s⁻¹ ^ (k : ℝ) := by
    rw [mul_inv, inv_inv, Real.mul_rpow hc.le (inv_nonneg.mpr hs.1.le), mul_assoc]
  rwa [hpow] at hstep

/-- If $\beta_E(r) = \infty$ for arbitrarily small scales $r > 0$, then
$\dim_{\mathrm{r}}(E) = \infty$. -/
theorem roughDim_eq_top_of_frequently_roughPackingNumber_eq_top {E : Set X}
    (hfreq : ∃ᶠ r in 𝓝[>] 0, roughPackingNumber r E = ⊤) :
    roughDim E = ⊤ := by
  simp only [roughDim_def, iInf_eq_top]
  intro α _ hlim
  exfalso
  have hev : ∀ᶠ r in 𝓝[>] 0,
      ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨r, htop, hr_lt, hr_pos⟩ :=
    (hfreq.and_eventually (hev.and self_mem_nhdsWithin)).exists
  have hpow_pos : 0 < ENNReal.ofReal r ^ (α : ℝ) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr_pos) ENNReal.ofReal_ne_top
  rw [htop, ENat.toENNReal_top, ENNReal.mul_top hpow_pos.ne'] at hr_lt
  exact (not_lt_of_ge (le_top : (1 : ℝ≥0∞) ≤ ⊤)) hr_lt

end RoughDimension

/-! ### Hausdorff vs Rough Dimension Comparison -/

section HausdorffComparison

variable {X : Type*} [MetricSpace X]

/-- In a metric space, the extended diameter of an open ball of radius $r$ is at most
$\mathrm{ENNReal.ofReal}(2r)$. -/
private lemma ediam_ball_le_ofReal_two_mul (x : X) (r : ℝ) :
    ediam (ball x r) ≤ ENNReal.ofReal (2 * r) := by
  refine ediam_le fun a ha b hb ↦ ?_
  rw [mem_ball] at ha hb
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal
    ((dist_triangle a x b).trans (by rw [dist_comm x b]; linarith))

/-- In any metric space, the Hausdorff dimension of any subset is at most its rough dimension:
$\dim_{\mathrm{H}}(E) \le \dim_{\mathrm{r}}(E)$. -/
theorem dimH_le_roughDim (E : Set X) : dimH E ≤ roughDim E := by
  borelize X
  -- Step 1: Reduce to showing μH[α] E = 0 for every admissible exponent α > 0.
  refine le_iInf₂ fun α _ ↦ le_iInf fun hlim ↦ dimH_le_of_hausdorffMeasure_ne_top ?_
  suffices hzero : μH[(α : ℝ)] E = 0 by simp [hzero]
  have hlim2 : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal (2 * r) ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 0) := by
    have hc_ne_top : (2 : ℝ≥0∞) ^ (α : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg ENNReal.ofNat_ne_top
    have hconst : Tendsto
        (fun r : ℝ ↦ (2 : ℝ≥0∞) ^ (α : ℝ) *
          (ENNReal.ofReal r ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr hc_ne_top)
    refine hconst.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    rw [ofReal_two_mul_rpow, mul_assoc]
  -- Step 2: For any δ > 0 and ε > 0, pick r > 0 with 2r ≤ δ and (2r)^α β_E(r) < ε.
  rw [Measure.hausdorffMeasure_apply, ← nonpos_iff_eq_zero, iSup₂_le_iff]
  intro δ hδ
  refine le_of_forall_gt fun ε hε ↦ ?_
  let δ₀ : ℝ := (min δ 1).toReal / 2
  have hmin_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hmin_ne_top : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  have hδ₀_pos : 0 < δ₀ := half_pos (ENNReal.toReal_pos hmin_pos.ne' hmin_ne_top)
  have hev_lt : ∀ᶠ r in 𝓝[>] 0,
      ENNReal.ofReal (2 * r) ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞) < ε :=
    hlim2.eventually (gt_mem_nhds hε)
  obtain ⟨r, ⟨hr_lt, hr_mem⟩⟩ := (hev_lt.and (Ioo_mem_nhdsGT hδ₀_pos)).exists
  have hr_pos : 0 < r := hr_mem.1
  have h2r_le_δ : ENNReal.ofReal (2 * r) ≤ δ := by
    have hlt_δ₀ : r < (min δ 1).toReal / 2 := hr_mem.2
    have h2r_le_min : 2 * r ≤ (min δ 1).toReal := by linarith
    exact (ENNReal.ofReal_le_ofReal h2r_le_min).trans
      ((ENNReal.ofReal_toReal hmin_ne_top).le.trans (min_le_left δ 1))
  have hpow_pos : 0 < ENNReal.ofReal (2 * r) ^ (α : ℝ) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
  have hpack_ne_top : roughPackingNumber r E ≠ ⊤ := by
    intro htop
    rw [htop, ENat.toENNReal_top, ENNReal.mul_top hpow_pos.ne'] at hr_lt
    exact (not_lt_of_ge (le_top : ε ≤ ⊤)) hr_lt
  -- Step 3: Extract a finite maximal r-separated net B ⊆ E covering E by r-balls.
  obtain ⟨B, hBE, hBsep, hBcov, -⟩ := exists_maximal_isSeparatedBy (C := E) hr_pos
  have hB_encard_lt_top : B.encard < ⊤ :=
    (hBsep.encard_le_roughPackingNumber hBE).trans_lt (lt_top_iff_ne_top.mpr hpack_ne_top)
  have hB_fin : B.Finite := Set.encard_lt_top_iff.mp hB_encard_lt_top
  let F : Finset X := hB_fin.toFinset
  have hFB : (F : Set X) = B := hB_fin.coe_toFinset
  let e : Fin F.card ≃ F := (Finset.equivFin F).symm
  -- Step 4: Index the open r-ball cover by ℕ and bound its α-premeasure sum by ε.
  classical
  let t : ℕ → Set X := fun n ↦
    if hn : n < F.card then ball (e ⟨n, hn⟩).val r else ∅
  have hEt : E ⊆ ⋃ n, t n := fun x hxE ↦ by
    rcases mem_iUnion₂.mp (hBcov hxE) with ⟨b, hbB, hxb⟩
    have hbF : b ∈ F := hB_fin.mem_toFinset.mpr hbB
    let idx : Fin F.card := Finset.equivFin F ⟨b, hbF⟩
    refine mem_iUnion.mpr ⟨idx.val, ?_⟩
    have he_eq : (e ⟨idx.val, idx.isLt⟩).val = b := by
      have hsub : e ⟨idx.val, idx.isLt⟩ = ⟨b, hbF⟩ :=
        (Finset.equivFin F).symm_apply_apply ⟨b, hbF⟩
      exact congrArg Subtype.val hsub
    simpa [t, idx.isLt, he_eq] using hxb
  have hdiam_le : ∀ n, ediam (t n) ≤ δ := fun n ↦ by
    dsimp [t]
    split_ifs with hn
    · exact (ediam_ball_le_ofReal_two_mul _ r).trans h2r_le_δ
    · simp
  have hsum_eq :
      (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (α : ℝ)) =
        ∑ n ∈ Finset.range F.card, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (α : ℝ) := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    simp [t, not_lt.mpr hn]
  have hsum_lt : (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (α : ℝ)) < ε := by
    rw [hsum_eq]
    calc
      ∑ n ∈ Finset.range F.card, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (α : ℝ)
        ≤ ∑ _n ∈ Finset.range F.card, ENNReal.ofReal (2 * r) ^ (α : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ iSup_le fun _ ↦ ?_
          have hlt : n < F.card := Finset.mem_range.mp hn
          have htn_eq : t n = ball (e ⟨n, hlt⟩).val r := by simp [t, hlt]
          rw [htn_eq]
          exact ENNReal.rpow_le_rpow (ediam_ball_le_ofReal_two_mul _ r) α.coe_nonneg
      _ = ENNReal.ofReal (2 * r) ^ (α : ℝ) * (F.card : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ ENNReal.ofReal (2 * r) ^ (α : ℝ) * (roughPackingNumber r E : ℝ≥0∞) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hF_le : (F.card : ℕ∞) ≤ roughPackingNumber r E := by
            rw [← Set.encard_coe_eq_coe_finsetCard, hFB]
            exact hBsep.encard_le_roughPackingNumber hBE
          simpa using ENat.toENNReal_mono hF_le
      _ < ε := hr_lt
  exact (iInf₂_le t hEt).trans_lt ((iInf_le _ hdiam_le).trans_lt hsum_lt)

end HausdorffComparison

/-! ### Nontrivial Witnesses and Sharpness -/

section Witnesses

/-- Explicit rough packing upper bound on $[0, 1] \subseteq \mathbb{R}$: for every $r > 0$,
$\beta_{[0, 1]}(r) \le \lfloor 1 / r \rfloor + 1$. -/
theorem roughPackingNumber_Icc_zero_one_le {r : ℝ} (hr : 0 < r) :
    roughPackingNumber r (Icc (0 : ℝ) 1) ≤ (⌊1 / r⌋₊ + 1 : ℕ) := by
  refine roughPackingNumber_le_of_forall_encard_le fun S hSIcc hSsep ↦ ?_
  let f : ℝ → ℕ := fun x ↦ ⌊x / r⌋₊
  have hf_inj : S.InjOn f := fun x hx y hy hxy ↦ by
    by_contra hne
    have hdist : r ≤ dist x y := hSsep hx hy hne
    rw [Real.dist_eq] at hdist
    have hx0 : 0 ≤ x / r := div_nonneg (hSIcc hx).1 hr.le
    have hy0 : 0 ≤ y / r := div_nonneg (hSIcc hy).1 hr.le
    have hx1 : (f x : ℝ) ≤ x / r := Nat.floor_le hx0
    have hx2 : x / r < (f x : ℝ) + 1 := Nat.lt_floor_add_one (x / r)
    have hy1 : (f y : ℝ) ≤ y / r := Nat.floor_le hy0
    have hy2 : y / r < (f y : ℝ) + 1 := Nat.lt_floor_add_one (y / r)
    rw [hxy] at hx1 hx2
    have hx_lo : (f y : ℝ) * r ≤ x := (le_div_iff₀ hr).mp hx1
    have hx_hi : x < ((f y : ℝ) + 1) * r := (div_lt_iff₀ hr).mp hx2
    have hy_lo : (f y : ℝ) * r ≤ y := (le_div_iff₀ hr).mp hy1
    have hy_hi : y < ((f y : ℝ) + 1) * r := (div_lt_iff₀ hr).mp hy2
    have habs : |x - y| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hf_img : f '' S ⊆ (Finset.range (⌊1 / r⌋₊ + 1) : Set ℕ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hSIcc hx).2 hr.le)
  calc
    S.encard = (f '' S).encard := hf_inj.encard_image.symm
    _ ≤ (Finset.range (⌊1 / r⌋₊ + 1) : Set ℕ).encard := encard_le_encard hf_img
    _ = (⌊1 / r⌋₊ + 1 : ℕ) := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- Exact evaluation and sharpness of `Metric.dimH_le_roughDim` on the unit interval:
$\dim_{\mathrm{r}}([0, 1]) = 1$. -/
theorem roughDim_Icc_zero_one : roughDim (Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · refine roughDim_le_of_eventually_le (C := 2) (k := 1) zero_lt_one fun r hr ↦ ?_
    have hpack : (roughPackingNumber r (Icc (0 : ℝ) 1) : ℝ≥0∞) ≤
        ((⌊1 / r⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
      simpa using ENat.toENNReal_mono (roughPackingNumber_Icc_zero_one_le hr.1)
    have hfloor : ((⌊1 / r⌋₊ : ℝ) + 1) ≤ 2 * r⁻¹ ^ ((1 : ℝ≥0) : ℝ) := by
      have hr_pos : 0 < r := hr.1
      have hfl : (⌊1 / r⌋₊ : ℝ) ≤ 1 / r := Nat.floor_le (div_nonneg zero_le_one hr_pos.le)
      have hone_le : (1 : ℝ) ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr.2.le
      rw [NNReal.coe_one, Real.rpow_one, one_div]
      rw [one_div] at hfl
      linarith
    calc
      (roughPackingNumber r (Icc (0 : ℝ) 1) : ℝ≥0∞)
        ≤ ((⌊1 / r⌋₊ + 1 : ℕ) : ℝ≥0∞) := hpack
      _ = ENNReal.ofReal ((⌊1 / r⌋₊ : ℝ) + 1) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      _ ≤ ENNReal.ofReal (2 * r⁻¹ ^ ((1 : ℝ≥0) : ℝ)) := ENNReal.ofReal_le_ofReal hfloor
  · calc
      (1 : ℝ≥0∞) = dimH (segment ℝ (0 : ℝ) 1) := (Real.dimH_segment zero_ne_one).symm
      _ = dimH (Icc (0 : ℝ) 1) := by rw [segment_eq_Icc zero_le_one]
      _ ≤ roughDim (Icc (0 : ℝ) 1) := dimH_le_roughDim _

/-- For every $r > 0$, the $r$-rough packing number of $\mathbb{R}$ is $\infty$. -/
theorem roughPackingNumber_univ_real {r : ℝ} (hr : 0 < r) :
    roughPackingNumber r (Set.univ : Set ℝ) = ⊤ := by
  let f : ℤ → ℝ := fun n ↦ r * (n : ℝ)
  have hf_inj : Function.Injective f := fun m n hmn ↦
    Int.cast_injective (mul_left_cancel₀ hr.ne' hmn)
  have hf_sep : IsSeparatedBy r (range f) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg f h)
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    calc
      r = r * 1 := (mul_one r).symm
      _ ≤ r * |(m : ℝ) - (n : ℝ)| := mul_le_mul_of_nonneg_left h1 hr.le
      _ = |r| * |(m : ℝ) - (n : ℝ)| := by rw [abs_of_pos hr]
      _ = |r * (m : ℝ) - r * (n : ℝ)| := by rw [← abs_mul, mul_sub]
      _ = dist (f m) (f n) := (Real.dist_eq _ _).symm
  have hinf : (range f).Infinite := Set.infinite_range_of_injective hf_inj
  exact top_unique ((hinf.encard_eq ▸ hf_sep.encard_le_roughPackingNumber (subset_univ _)))

/-- The rough dimension of the real line $\mathbb{R}$ is $\infty$. -/
theorem roughDim_univ_real : roughDim (Set.univ : Set ℝ) = ⊤ :=
  roughDim_eq_top_of_frequently_roughPackingNumber_eq_top
    ((Eventually.frequently (Ioo_mem_nhdsGT zero_lt_one)).mono
      fun _ hr ↦ roughPackingNumber_univ_real hr.1)

/-- Strict separation between Hausdorff dimension and rough dimension on
$\mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$:
$\dim_{\mathrm{H}}(\mathbb{Q} \cap [0, 1]) = 0$ whereas
$\dim_{\mathrm{r}}(\mathbb{Q} \cap [0, 1]) = 1$. -/
theorem dimH_and_roughDim_rat_Icc_zero_one :
    dimH {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x} = 0 ∧
      roughDim {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x} = 1 := by
  let Q : Set ℝ := {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x}
  have hQ_cnt : Q.Countable := (countable_range ((↑) : ℚ → ℝ)).mono fun _ hx ↦ hx.2
  have hQ_cl : closure Q = Icc (0 : ℝ) 1 := by
    refine le_antisymm (isClosed_Icc.closure_subset_iff.mpr fun _ hx ↦ hx.1) fun x hx ↦ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact ⟨0, ⟨⟨left_mem_Icc.mpr zero_le_one, 0, Rat.cast_zero⟩, by simpa⟩⟩
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · exact ⟨1, ⟨⟨right_mem_Icc.mpr zero_le_one, 1, Rat.cast_one⟩, by simpa⟩⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hx0 (sub_lt_self x hε))
        have hq_lo : x - ε < (q : ℝ) := (le_max_right (0 : ℝ) (x - ε)).trans_lt hq1
        refine ⟨(q : ℝ), ⟨⟨?_, q, rfl⟩, ?_⟩⟩
        · exact ⟨(le_max_left (0 : ℝ) (x - ε)).trans hq1.le, hq2.le.trans hx1.le⟩
        · rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
  refine ⟨hQ_cnt.dimH_zero, ?_⟩
  rw [← roughDim_closure, hQ_cl, roughDim_Icc_zero_one]

end Witnesses

end Metric

end
