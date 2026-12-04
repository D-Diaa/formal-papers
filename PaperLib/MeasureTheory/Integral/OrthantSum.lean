/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Analysis.SpecialFunctions.PolylogIntegral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Multidimensional Positive-Orthant Integral Reduction and Polylogarithm Evaluations

This module establishes the change-of-variables reduction for functions of the coordinate sum
$\sum_{i=0}^{d-1} k_i$ integrated over the $d$-dimensional positive orthant $(0, \infty)^d$ (and
its closure $[0, \infty)^d$), together with closed-form polylogarithm evaluations of the
multidimensional Bose--Einstein and logarithmic-exponential integrals, all proved unconditionally
under standard Lean axioms.

For every dimension $d \ge 1$ and every function $f : \mathbb{R} \to F$ into a real normed space,
the orthant integral $\int_{(0, \infty)^d} f\bigl(\sum_i k_i\bigr)\,dk$ reduces to the
one-dimensional weighted integral
$$
  \frac{1}{(d - 1)!} \int_0^\infty q^{d - 1} f(q)\,dq,
$$
with an exact equivalence of Lebesgue integrability (`IntegrableOn`) and an underlying `ENNReal`
(`lintegral`) identity. Specializing to $f(q) = (e^{s + q} - 1)^{-1}$ and
$f(q) = -\log(1 - e^{-s - q})$ for $s > 0$ yields the real parts of the polylogarithms
$\mathrm{Li}_d(e^{-s})$ and $\mathrm{Li}_{d + 1}(e^{-s})$.

## Main definitions

* `PaperLib.MeasureTheory.nonnegOrthantOpen`: the open positive orthant `(0, ∞)^d` in
  `Fin d → ℝ`.
* `PaperLib.MeasureTheory.nonnegOrthantClosed`: the closed nonnegative orthant `[0, ∞)^d` in
  `Fin d → ℝ`.

## Main results

* `PaperLib.MeasureTheory.isOpen_nonnegOrthantOpen`,
  `PaperLib.MeasureTheory.isClosed_nonnegOrthantClosed`,
  `PaperLib.MeasureTheory.measurableSet_nonnegOrthantOpen`,
  `PaperLib.MeasureTheory.measurableSet_nonnegOrthantClosed`,
  `PaperLib.MeasureTheory.nonnegOrthantOpen_subset_nonnegOrthantClosed`,
  `PaperLib.MeasureTheory.ae_nonnegOrthantOpen_eq_nonnegOrthantClosed`: topological,
  measurability, and almost-everywhere boundary-nullness properties.
* `PaperLib.MeasureTheory.lintegral_nonnegOrthantOpen_comp_sum`,
  `PaperLib.MeasureTheory.integrableOn_nonnegOrthantOpen_comp_sum_iff`,
  `PaperLib.MeasureTheory.integrableOn_nonnegOrthantClosed_comp_sum_iff`,
  `PaperLib.MeasureTheory.setIntegral_nonnegOrthantOpen_comp_sum`,
  `PaperLib.MeasureTheory.setIntegral_nonnegOrthantClosed_comp_sum`: `ENNReal` (`lintegral`),
  Bochner integrability equivalence, and exact Bochner integral reduction over `(0, ∞)^d` and
  `[0, ∞)^d`.
* `PaperLib.MeasureTheory.integrableOn_nonnegOrthantOpen_inv_exp_sub_one`,
  `PaperLib.MeasureTheory.setIntegral_nonnegOrthantOpen_inv_exp_sub_one`,
  `PaperLib.MeasureTheory.setIntegral_nonnegOrthantClosed_inv_exp_sub_one`: Bose--Einstein orthant
  integrability and evaluation in terms of `Complex.polylog (d : ℂ) (Complex.exp (-s : ℂ))`.
* `PaperLib.MeasureTheory.integrableOn_nonnegOrthantOpen_neg_log_one_sub_exp`,
  `PaperLib.MeasureTheory.setIntegral_nonnegOrthantOpen_neg_log_one_sub_exp`,
  `PaperLib.MeasureTheory.setIntegral_nonnegOrthantClosed_neg_log_one_sub_exp`:
  logarithmic-exponential orthant integrability and evaluation in terms of
  `Complex.polylog ((d + 1 : ℕ) : ℂ) (Complex.exp (-s : ℂ))`.

## References

* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, `ISBN 978-3-540-34513-8`.
* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, Wiley, 1984.

## Tags

positive orthant, Lebesgue integral, Bochner integral, Fubini theorem, polylogarithm,
Bose--Einstein integral
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Open and Closed Positive Orthants and Boundary Nullness -/

/-- The open positive orthant `(0, ∞)^d` in `Fin d → ℝ`. -/
@[expose]
def nonnegOrthantOpen (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.nonnegOrthantOpen`. -/
theorem nonnegOrthantOpen_def (d : ℕ) :
    nonnegOrthantOpen d = Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ) := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.nonnegOrthantOpen`. -/
theorem mem_nonnegOrthantOpen_iff {d : ℕ} {k : Fin d → ℝ} :
    k ∈ nonnegOrthantOpen d ↔ ∀ i, 0 < k i := by
  simp [nonnegOrthantOpen_def]

/-- The closed nonnegative orthant `[0, ∞)^d` in `Fin d → ℝ`. -/
@[expose]
def nonnegOrthantClosed (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.nonnegOrthantClosed`. -/
theorem nonnegOrthantClosed_def (d : ℕ) :
    nonnegOrthantClosed d = Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ) := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.nonnegOrthantClosed`. -/
theorem mem_nonnegOrthantClosed_iff {d : ℕ} {k : Fin d → ℝ} :
    k ∈ nonnegOrthantClosed d ↔ ∀ i, 0 ≤ k i := by
  simp [nonnegOrthantClosed_def, Pi.le_def]

/-- The open positive orthant `nonnegOrthantOpen d` is open in `Fin d → ℝ`. -/
theorem isOpen_nonnegOrthantOpen (d : ℕ) : IsOpen (nonnegOrthantOpen d) := by
  rw [nonnegOrthantOpen_def]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- The closed nonnegative orthant `nonnegOrthantClosed d` is closed in `Fin d → ℝ`. -/
theorem isClosed_nonnegOrthantClosed (d : ℕ) : IsClosed (nonnegOrthantClosed d) := by
  rw [nonnegOrthantClosed_def]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Ici

/-- The open positive orthant `nonnegOrthantOpen d` is measurable. -/
@[measurability]
theorem measurableSet_nonnegOrthantOpen (d : ℕ) : MeasurableSet (nonnegOrthantOpen d) :=
  (isOpen_nonnegOrthantOpen d).measurableSet

/-- The closed nonnegative orthant `nonnegOrthantClosed d` is measurable. -/
@[measurability]
theorem measurableSet_nonnegOrthantClosed (d : ℕ) : MeasurableSet (nonnegOrthantClosed d) :=
  (isClosed_nonnegOrthantClosed d).measurableSet

/-- The open positive orthant is contained in the closed nonnegative orthant. -/
theorem nonnegOrthantOpen_subset_nonnegOrthantClosed (d : ℕ) :
    nonnegOrthantOpen d ⊆ nonnegOrthantClosed d := by
  intro k hk
  rw [mem_nonnegOrthantClosed_iff]
  exact fun i ↦ (mem_nonnegOrthantOpen_iff.mp hk i).le

private lemma volume_coord_eq_zero {d : ℕ} (i : Fin d) :
    volume {k : Fin d → ℝ | k i = 0} = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      have hmp : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      have hpre : {k : Fin (m + 1) → ℝ | k i = 0} = e ⁻¹' ({(0 : ℝ)} ×ˢ Set.univ) := by
        ext k
        simp [e, MeasurableEquiv.piFinSuccAbove_apply]
      rw [hpre, hmp.measure_preimage
          (MeasurableSet.prod (measurableSet_singleton 0) .univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The open and closed nonnegative orthants agree `volume`-almost everywhere in `Fin d → ℝ`. -/
theorem ae_nonnegOrthantOpen_eq_nonnegOrthantClosed (d : ℕ) :
    (nonnegOrthantOpen d : Set (Fin d → ℝ)) =ᵐ[volume] nonnegOrthantClosed d := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hsub : nonnegOrthantOpen d \ nonnegOrthantClosed d = ∅ :=
      Set.sdiff_eq_empty.mpr (nonnegOrthantOpen_subset_nonnegOrthantClosed d)
    simp [hsub]
  · have hsub : nonnegOrthantClosed d \ nonnegOrthantOpen d ⊆
        ⋃ i : Fin d, {k : Fin d → ℝ | k i = 0} := by
      intro k ⟨hc, ho⟩
      rw [mem_nonnegOrthantOpen_iff, not_forall] at ho
      obtain ⟨i, hi⟩ := ho
      exact Set.mem_iUnion.mpr
        ⟨i, le_antisymm (not_lt.mp hi) (mem_nonnegOrthantClosed_iff.mp hc i)⟩
    exact measure_mono_null hsub (measure_iUnion_null volume_coord_eq_zero)

/-! ### `ENNReal` Reduction, Integrability Equivalence, and Bochner Reduction -/

private lemma preimage_piFinSuccAbove_zero_orthant (n : ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0) ⁻¹'
        (Set.Ioi (0 : ℝ) ×ˢ nonnegOrthantOpen (n + 1)) =
      nonnegOrthantOpen (n + 2) := by
  ext k
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, mem_nonnegOrthantOpen_iff,
    MeasurableEquiv.piFinSuccAbove_apply]
  constructor
  · rintro ⟨hk0, hk'⟩ i
    exact Fin.cases hk0 (fun j ↦ hk' j) i
  · intro hk
    exact ⟨hk 0, fun j ↦ hk j.succ⟩

private lemma measurePreserving_piFinSuccAbove_zero_orthant (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0)
      (volume.restrict (nonnegOrthantOpen (n + 2)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (nonnegOrthantOpen (n + 1)))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0
  rw [Measure.volume_eq_prod] at hmp
  have hmeas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ nonnegOrthantOpen (n + 1)) :=
    measurableSet_Ioi.prod (measurableSet_nonnegOrthantOpen (n + 1))
  have hres := hmp.restrict_preimage hmeas
  rw [preimage_piFinSuccAbove_zero_orthant, ← Measure.prod_restrict] at hres
  exact hres

private lemma measurePreserving_funUnique_orthant :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (volume.restrict (nonnegOrthantOpen 1)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let e₁ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e₁ volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : nonnegOrthantOpen 1 = e₁ ⁻¹' Set.Ioi (0 : ℝ) := by
    ext k
    simp only [mem_nonnegOrthantOpen_iff, Set.mem_preimage, Set.mem_Ioi]
    exact Fin.forall_fin_one
  have hres := hmp.restrict_preimage (measurableSet_Ioi (a := (0 : ℝ)))
  rw [← hpre] at hres
  exact hres

private lemma sum_piFinSuccAbove_zero_symm {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    (∑ i : Fin (n + 1),
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p) i) =
      p.1 + ∑ j : Fin n, p.2 j := by
  rw [Fin.sum_univ_succ]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma volume_sum_preimage_eq_zero {n : ℕ} {N : Set ℝ} (hN_meas : MeasurableSet N)
    (hN : volume N = 0) :
    volume {k : Fin (n + 1) → ℝ | ∑ i, k i ∈ N} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  let S : Set (ℝ × (Fin n → ℝ)) := {p | p.1 + ∑ j : Fin n, p.2 j ∈ N}
  have hsum_cont : Continuous fun p : ℝ × (Fin n → ℝ) ↦ p.1 + ∑ j : Fin n, p.2 j := by
    fun_prop
  have hS_meas : MeasurableSet S := hN_meas.preimage hsum_cont.measurable
  have hpre : {k : Fin (n + 1) → ℝ | ∑ i, k i ∈ N} = e ⁻¹' S := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    have hsum := sum_piFinSuccAbove_zero_symm (n := n) (e k)
    rw [e.symm_apply_apply] at hsum
    rw [hsum]
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hS_meas]
  have hzero : ∀ k' : Fin n → ℝ, volume ((fun x : ℝ ↦ (x, k')) ⁻¹' S) = 0 := by
    intro k'
    have hslice : (fun x : ℝ ↦ (x, k')) ⁻¹' S = (fun x : ℝ ↦ x + ∑ j : Fin n, k' j) ⁻¹' N := rfl
    rw [hslice, measure_preimage_add_right]
    exact hN
  simp [hzero]

private lemma ae_comp_sum_eq_of_ae_Ioi {α : Type*} {n : ℕ} {f g : ℝ → α}
    (hae : f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g) :
    (fun k : Fin (n + 1) → ℝ ↦ f (∑ i, k i))
      =ᵐ[volume.restrict (nonnegOrthantOpen (n + 1))] (fun k ↦ g (∑ i, k i)) := by
  let N : Set ℝ := {q ∈ Set.Ioi (0 : ℝ) | f q ≠ g q}
  have hN_null : volume N = 0 := by
    have hne := ae_iff.mp hae
    rw [Measure.restrict_apply' measurableSet_Ioi] at hne
    convert hne using 2
    ext q
    simp [N, and_comm]
  have hpre_null : volume {k : Fin (n + 1) → ℝ | ∑ i, k i ∈ toMeasurable volume N} = 0 :=
    volume_sum_preimage_eq_zero (measurableSet_toMeasurable volume N)
      ((measure_toMeasurable N).trans hN_null)
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' (measurableSet_nonnegOrthantOpen (n + 1))]
  refine measure_mono_null (fun k hk ↦ ?_) hpre_null
  have hk_mem : k ∈ nonnegOrthantOpen (n + 1) := hk.2
  have hsum_pos : 0 < ∑ i : Fin (n + 1), k i :=
    Finset.sum_pos (fun i _ ↦ mem_nonnegOrthantOpen_iff.mp hk_mem i) Finset.univ_nonempty
  exact subset_toMeasurable volume N ⟨hsum_pos, hk.1⟩

private lemma aestronglyMeasurable_nonnegOrthantOpen_comp_sum_iff {d : ℕ} (hd : 0 < d)
    {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) :
    AEStronglyMeasurable (fun k : Fin d → ℝ ↦ f (∑ i, k i))
        (volume.restrict (nonnegOrthantOpen d)) ↔
      AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  constructor
  · intro hF
    cases n with
    | zero =>
        have hcomp := hF.comp_measurePreserving measurePreserving_funUnique_orthant.symm
        refine hcomp.congr (Eventually.of_forall fun q ↦ ?_)
        simp
    | succ m =>
        have hmp := measurePreserving_piFinSuccAbove_zero_orthant m
        have hprod : AEStronglyMeasurable
            (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ f (p.1 + ∑ j, p.2 j))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod
              (volume.restrict (nonnegOrthantOpen (m + 1)))) := by
          refine (hF.comp_measurePreserving hmp.symm).congr (Eventually.of_forall fun p ↦ ?_)
          dsimp
          rw [sum_piFinSuccAbove_zero_symm]
        have hslice : ∀ᵐ k' ∂(volume.restrict (nonnegOrthantOpen (m + 1))),
            AEStronglyMeasurable (fun x : ℝ ↦ f (x + ∑ j, k' j))
              (volume.restrict (Set.Ioi (0 : ℝ))) :=
          hprod.prodMk_right
        have hIoi : Set.Ioi (0 : ℝ) = ⋃ r : ℕ, Set.Ioi ((1 : ℝ) / (r + 1)) := by
          ext q
          simp only [Set.mem_Ioi, Set.mem_iUnion]
          constructor
          · intro hq
            obtain ⟨r, hr⟩ := exists_nat_one_div_lt hq
            exact ⟨r, by simpa using hr⟩
          · rintro ⟨r, hr⟩
            exact lt_trans (by positivity) hr
        rw [hIoi, aestronglyMeasurable_iUnion_iff]
        intro r
        let ε : ℝ := (1 : ℝ) / (r + 1)
        have hε : 0 < ε := by positivity
        let δ : ℝ := ε / (m + 1 : ℝ)
        have hδ : 0 < δ := by positivity
        let B : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) δ
        have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
        have hB_sub : B ⊆ nonnegOrthantOpen (m + 1) := by
          intro k' hk'
          rw [mem_nonnegOrthantOpen_iff]
          intro i
          exact (hk' i (Set.mem_univ i)).1
        have hB_pos : (volume.restrict (nonnegOrthantOpen (m + 1))) B ≠ 0 := by
          rw [Measure.restrict_apply hB_meas, Set.inter_eq_left.mpr hB_sub]
          change Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) B ≠ 0
          rw [Measure.pi_pi]
          simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne'
        have hex : ∃ k' ∈ B, AEStronglyMeasurable (fun x : ℝ ↦ f (x + ∑ j, k' j))
            (volume.restrict (Set.Ioi (0 : ℝ))) := by
          by_contra hno
          push Not at hno
          have hsub_null : B ⊆ {k' | ¬ AEStronglyMeasurable (fun x : ℝ ↦ f (x + ∑ j, k' j))
              (volume.restrict (Set.Ioi (0 : ℝ)))} := fun k' hk' ↦ hno k' hk'
          exact hB_pos (measure_mono_null hsub_null (ae_iff.mp hslice))
        obtain ⟨k', hk'B, hk'meas⟩ := hex
        let s : ℝ := ∑ j : Fin (m + 1), k' j
        have hs_lt : s < ε := by
          have hlt : ∀ j : Fin (m + 1), k' j < δ := fun j ↦ (hk'B j (Set.mem_univ j)).2
          calc s < ∑ _ : Fin (m + 1), δ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
                  fun j _ ↦ hlt j
            _ = (m + 1 : ℝ) * δ := by simp
            _ = ε := by dsimp only [δ]; field_simp
        have hmp_add : MeasurePreserving (MeasurableEquiv.addRight s)
            (volume.restrict (Set.Ioi (0 : ℝ))) (volume.restrict (Set.Ioi s)) := by
          have h1 : MeasurePreserving (MeasurableEquiv.addRight s) volume volume :=
            measurePreserving_add_right volume s
          have h2 := h1.restrict_preimage (measurableSet_Ioi (a := s))
          have hpre : MeasurableEquiv.addRight s ⁻¹' Set.Ioi s = Set.Ioi (0 : ℝ) := by
            ext x
            simp
          rwa [hpre] at h2
        have hf_s : AEStronglyMeasurable f (volume.restrict (Set.Ioi s)) := by
          refine (hk'meas.comp_measurePreserving hmp_add.symm).congr
            (Eventually.of_forall fun q ↦ ?_)
          simp [s]
        exact hf_s.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi hs_lt.le) le_rfl)
  · intro hf
    have hsum_cont : Continuous fun k : Fin (n + 1) → ℝ ↦ ∑ i, k i := by fun_prop
    have hg_meas : StronglyMeasurable fun k : Fin (n + 1) → ℝ ↦ hf.mk f (∑ i, k i) :=
      hf.stronglyMeasurable_mk.comp_measurable hsum_cont.measurable
    exact ⟨_, hg_meas, ae_comp_sum_eq_of_ae_Ioi hf.ae_eq_mk⟩

private lemma aestronglyMeasurable_pow_smul_Ioi_iff {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    AEStronglyMeasurable (fun q : ℝ ↦ q ^ (d - 1) • f q) (volume.restrict (Set.Ioi (0 : ℝ))) ↔
      AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) := by
  constructor
  · intro h
    have hinv : AEStronglyMeasurable (fun q : ℝ ↦ (q ^ (d - 1))⁻¹ • (q ^ (d - 1) • f q))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((continuous_pow (d - 1)).measurable.inv.aestronglyMeasurable).smul h
    refine hinv.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hpow_ne : q ^ (d - 1) ≠ 0 := pow_ne_zero _ (Set.mem_Ioi.mp hq).ne'
    rw [smul_smul, inv_mul_cancel₀ hpow_ne, one_smul]
  · intro hf
    exact ((continuous_pow (d - 1)).aestronglyMeasurable).smul hf

private lemma indicator_Ioi_comp_add {α : Type*} [Zero α] (g : ℝ → α) (c : ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (fun x ↦ g (x + c)) =
      fun x ↦ (Set.Ioi c).indicator g (c + x) := by
  ext x
  by_cases hx : 0 < x
  · have hcx : c + x ∈ Set.Ioi c := by simp [hx]
    simp [Set.indicator_of_mem, hx, hcx, add_comm]
  · have hcx : c + x ∉ Set.Ioi c := by simp [hx]
    simp [Set.indicator_of_notMem, hx, hcx]

private lemma lintegral_Ioi_comp_add (g : ℝ → ℝ≥0∞) (c : ℝ) :
    ∫⁻ x in Set.Ioi (0 : ℝ), g (x + c) = ∫⁻ t in Set.Ioi c, g t := by
  rw [← lintegral_indicator measurableSet_Ioi, indicator_Ioi_comp_add,
    lintegral_add_left_eq_self, lintegral_indicator measurableSet_Ioi]

private lemma integral_Ioi_comp_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (c : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), f (x + c) = ∫ t in Set.Ioi c, f t := by
  rw [← integral_indicator measurableSet_Ioi, indicator_Ioi_comp_add,
    integral_add_left_eq_self, integral_indicator measurableSet_Ioi]

private lemma integral_Ioo_pow (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ q in Set.Ioo (0 : ℝ) t, q ^ n = t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_add, Nat.cast_one]

private lemma lintegral_Ioo_ofReal_pow (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ q in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (q ^ n) =
      ENNReal.ofReal (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  have hint : IntegrableOn (fun q : ℝ ↦ q ^ n) (Set.Ioo (0 : ℝ) t) :=
    (continuous_pow n).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t)] (fun q : ℝ ↦ q ^ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    exact pow_nonneg hq.1.le n
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_Ioo_pow n ht]

private lemma lintegral_nonnegOrthantOpen_comp_sum_measurable :
    ∀ (n : ℕ) {g : ℝ → ℝ≥0∞}, Measurable g →
      ∫⁻ k in nonnegOrthantOpen (n + 1), g (∑ i, k i) =
        ∫⁻ q in Set.Ioi (0 : ℝ), ENNReal.ofReal (q ^ n / (n.factorial : ℝ)) * g q
  | 0, g, _ => by
      have hcomp := measurePreserving_funUnique_orthant.lintegral_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g
      have heq : ∫⁻ k in nonnegOrthantOpen 1, g (∑ i : Fin 1, k i) =
          ∫⁻ q in Set.Ioi (0 : ℝ), g q := by
        simpa [Fin.sum_univ_one] using hcomp
      rw [heq]
      refine setLIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
      simp
  | n + 1, g, hg => by
      -- Step 1: Split `(0, ∞)^(n+2)` as `(0, ∞) × (0, ∞)^(n+1)` and apply the induction hypothesis.
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove_zero_orthant n
      have hsplit : ∫⁻ k in nonnegOrthantOpen (n + 2), g (∑ i, k i) =
          ∫⁻ p, g (p.1 + ∑ j, p.2 j)
            ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
              (volume.restrict (nonnegOrthantOpen (n + 1)))) := by
        have h1 := hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding
          (fun k ↦ g (∑ i, k i))
        simpa [e, sum_piFinSuccAbove_zero_symm] using h1.symm
      let H : ℝ → ℝ≥0∞ := fun q ↦ ∫⁻ t in Set.Ioi q, g t
      have hH_meas : Measurable H := by
        have hker : Measurable fun p : ℝ × ℝ ↦ if p.1 < p.2 then g p.2 else 0 :=
          Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
            (hg.comp measurable_snd) measurable_const
        have hEq : H = fun q ↦ ∫⁻ t, (if q < t then g t else 0) := by
          funext q
          dsimp only [H]
          rw [← lintegral_indicator measurableSet_Ioi]
          congr 1 with t
        rw [hEq]
        exact hker.lintegral_prod_right
      have hsum_cont : Continuous fun p : ℝ × (Fin (n + 1) → ℝ) ↦ p.1 + ∑ j, p.2 j := by
        fun_prop
      have hmeas_prod : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) ↦ g (p.1 + ∑ j, p.2 j) :=
        hg.comp hsum_cont.measurable
      rw [hsplit, lintegral_prod_symm _ hmeas_prod.aemeasurable]
      have hinner : (fun k' : Fin (n + 1) → ℝ ↦ ∫⁻ x in Set.Ioi (0 : ℝ), g (x + ∑ j, k' j)) =
          fun k' ↦ H (∑ j, k' j) := funext fun k' ↦ lintegral_Ioi_comp_add g (∑ j, k' j)
      rw [hinner, lintegral_nonnegOrthantOpen_comp_sum_measurable n hH_meas]
      -- Step 2: Swap the outer `(0, ∞)` and tail integrals via Tonelli's theorem.
      let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 < p.2 then
        ENNReal.ofReal (p.1 ^ n / (n.factorial : ℝ)) * g p.2 else 0
      have hK_meas : Measurable K :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          (((ENNReal.measurable_ofReal.comp
            (((measurable_id.pow_const n).div_const _))).comp measurable_fst).mul
            (hg.comp measurable_snd)) measurable_const
      have hLHS : ∫⁻ q in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (q ^ n / (n.factorial : ℝ)) * H q =
          ∫⁻ q in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), K (q, t) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
        rw [Set.mem_Ioi] at hq
        dsimp only [H]
        rw [← lintegral_const_mul _ hg, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ioi]
        congr 1 with t
        by_cases hqt : q < t
        · have ht0 : 0 < t := hq.trans hqt
          simp [K, hqt, ht0]
        · by_cases ht0 : 0 < t <;> simp [K, hqt, ht0]
      rw [hLHS, ← lintegral_prod _ hK_meas.aemeasurable,
        lintegral_prod_symm _ hK_meas.aemeasurable]
      -- Step 3: Evaluate the inner integral over `0 < q < t` to obtain `t^(n+1) / (n+1)!`.
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [Set.mem_Ioi] at ht
      have hK_eq : ∫⁻ q in Set.Ioi (0 : ℝ), K (q, t) =
          ∫⁻ q in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (q ^ n / (n.factorial : ℝ)) * g t := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        congr 1 with q
        by_cases hq0 : 0 < q <;> by_cases hqt : q < t <;> simp [K, hq0, hqt]
      have hmeas_q : Measurable fun q : ℝ ↦ ENNReal.ofReal (q ^ n / (n.factorial : ℝ)) :=
        ENNReal.measurable_ofReal.comp ((measurable_id.pow_const n).div_const _)
      rw [hK_eq, lintegral_mul_const _ hmeas_q]
      have hfac_pos : 0 ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have hconst : ∫⁻ q in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (q ^ n / (n.factorial : ℝ)) =
          ENNReal.ofReal (t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        have hmul : (fun q : ℝ ↦ ENNReal.ofReal (q ^ n / (n.factorial : ℝ))) =
            fun q ↦ ENNReal.ofReal (q ^ n) * ENNReal.ofReal ((n.factorial : ℝ)⁻¹) := by
          funext q
          rw [div_eq_mul_inv, ENNReal.ofReal_mul' hfac_pos]
        have hmeas_qp : Measurable fun q : ℝ ↦ ENNReal.ofReal (q ^ n) :=
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const n)
        rw [hmul, lintegral_mul_const _ hmeas_qp, lintegral_Ioo_ofReal_pow n ht,
          ← ENNReal.ofReal_mul' hfac_pos]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      rw [hconst]

/-- For `0 < d` and any `AEMeasurable` function `g : ℝ → ℝ≥0∞` on `(0, ∞)`, integrating
`g (∑ i, k i)` over the open positive orthant `(0, ∞)^d` reduces to the one-dimensional weighted
`lintegral` with density `q ^ (d - 1) / (d - 1)!`. -/
theorem lintegral_nonnegOrthantOpen_comp_sum {d : ℕ} (hd : 0 < d) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ∫⁻ k in nonnegOrthantOpen d, g (∑ i, k i) =
      ∫⁻ q in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (q ^ (d - 1) / ((d - 1).factorial : ℝ)) * g q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [Nat.succ_sub_one]
  let g₀ : ℝ → ℝ≥0∞ := hg.mk g
  have hae_comp : (fun k : Fin (n + 1) → ℝ ↦ g (∑ i, k i))
      =ᵐ[volume.restrict (nonnegOrthantOpen (n + 1))] (fun k ↦ g₀ (∑ i, k i)) :=
    ae_comp_sum_eq_of_ae_Ioi hg.ae_eq_mk
  have hae_rhs : (fun q : ℝ ↦ ENNReal.ofReal (q ^ n / (n.factorial : ℝ)) * g q)
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (fun q : ℝ ↦ ENNReal.ofReal (q ^ n / (n.factorial : ℝ)) * g₀ q) :=
    hg.ae_eq_mk.mono fun q hq ↦ by dsimp; rw [hq]
  rw [lintegral_congr_ae hae_comp, lintegral_congr_ae hae_rhs]
  exact lintegral_nonnegOrthantOpen_comp_sum_measurable n hg.measurable_mk

/-- For `0 < d` and any function `f : ℝ → F` into a real normed space, `k ↦ f (∑ i, k i)` is
`IntegrableOn` the open positive orthant `(0, ∞)^d` if and only if `q ↦ q ^ (d - 1) • f q` is
`IntegrableOn` the positive half-line `(0, ∞)`. -/
theorem integrableOn_nonnegOrthantOpen_comp_sum_iff {d : ℕ} (hd : 0 < d)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    IntegrableOn (fun k : Fin d → ℝ ↦ f (∑ i, k i)) (nonnegOrthantOpen d) ↔
      IntegrableOn (fun q : ℝ ↦ q ^ (d - 1) • f q) (Set.Ioi (0 : ℝ)) := by
  have hmeas_iff : AEStronglyMeasurable (fun k : Fin d → ℝ ↦ f (∑ i, k i))
        (volume.restrict (nonnegOrthantOpen d)) ↔
      AEStronglyMeasurable (fun q : ℝ ↦ q ^ (d - 1) • f q)
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (aestronglyMeasurable_nonnegOrthantOpen_comp_sum_iff hd f).trans
      (aestronglyMeasurable_pow_smul_Ioi_iff f).symm
  have hfactor : ∫⁻ q in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (q ^ (d - 1) / ((d - 1).factorial : ℝ)) * ‖f q‖ₑ =
      ENNReal.ofReal (((d - 1).factorial : ℝ)⁻¹) *
        ∫⁻ q in Set.Ioi (0 : ℝ), ‖q ^ (d - 1) • f q‖ₑ := by
    have heq : (fun q : ℝ ↦ ENNReal.ofReal (q ^ (d - 1) / ((d - 1).factorial : ℝ)) * ‖f q‖ₑ)
        =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          (fun q : ℝ ↦ ENNReal.ofReal (((d - 1).factorial : ℝ)⁻¹) * ‖q ^ (d - 1) • f q‖ₑ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      have hq0 : 0 < q := Set.mem_Ioi.mp hq
      calc ENNReal.ofReal (q ^ (d - 1) / ((d - 1).factorial : ℝ)) * ‖f q‖ₑ
          = ENNReal.ofReal (((d - 1).factorial : ℝ)⁻¹ * q ^ (d - 1)) * ‖f q‖ₑ := by
            rw [div_eq_mul_inv, mul_comm (q ^ (d - 1))]
        _ = ENNReal.ofReal (((d - 1).factorial : ℝ)⁻¹) *
              (ENNReal.ofReal (q ^ (d - 1)) * ‖f q‖ₑ) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_assoc]
        _ = ENNReal.ofReal (((d - 1).factorial : ℝ)⁻¹) * ‖q ^ (d - 1) • f q‖ₑ := by
            rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg hq0.le _)]
    rw [lintegral_congr_ae heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · intro hL
    have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (aestronglyMeasurable_nonnegOrthantOpen_comp_sum_iff hd f).mp hL.aestronglyMeasurable
    refine ⟨hmeas_iff.mp hL.aestronglyMeasurable, ?_⟩
    have hlin := lintegral_nonnegOrthantOpen_comp_sum hd hmeas_f.eNorm
    have hc_pos : 0 < ENNReal.ofReal (((d - 1).factorial : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_pos, inv_pos]
      exact Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfin := hL.hasFiniteIntegral
    rw [HasFiniteIntegral, hlin, hfactor, ENNReal.mul_lt_top_iff] at hfin
    rcases hfin with ⟨_, hfin⟩ | hc0 | hzero
    · exact hfin
    · exact absurd hc0 hc_pos.ne'
    · rw [HasFiniteIntegral, hzero]
      exact ENNReal.zero_lt_top
  · intro hR
    have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (aestronglyMeasurable_pow_smul_Ioi_iff f).mp hR.aestronglyMeasurable
    refine ⟨hmeas_iff.mpr hR.aestronglyMeasurable, ?_⟩
    have hlin := lintegral_nonnegOrthantOpen_comp_sum hd hmeas_f.eNorm
    rw [HasFiniteIntegral, hlin, hfactor]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR.hasFiniteIntegral

/-- Closed-orthant integrability equivalence for `k ↦ f (∑ i, k i)` on `[0, ∞)^d`. -/
theorem integrableOn_nonnegOrthantClosed_comp_sum_iff {d : ℕ} (hd : 0 < d)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    IntegrableOn (fun k : Fin d → ℝ ↦ f (∑ i, k i)) (nonnegOrthantClosed d) ↔
      IntegrableOn (fun q : ℝ ↦ q ^ (d - 1) • f q) (Set.Ioi (0 : ℝ)) := by
  rw [IntegrableOn, ← Measure.restrict_congr_set (ae_nonnegOrthantOpen_eq_nonnegOrthantClosed d)]
  exact integrableOn_nonnegOrthantOpen_comp_sum_iff hd f

private lemma setIntegral_nonnegOrthantOpen_comp_sum_succ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] :
    ∀ (n : ℕ) (f : ℝ → F),
      IntegrableOn (fun q : ℝ ↦ q ^ n • f q) (Set.Ioi (0 : ℝ)) →
      ∫ k in nonnegOrthantOpen (n + 1), f (∑ i, k i) =
        ((n.factorial : ℝ)⁻¹) • ∫ q in Set.Ioi (0 : ℝ), q ^ n • f q
  | 0, f, _ => by
      have heq : ∫ k in nonnegOrthantOpen 1, f (∑ i : Fin 1, k i) =
          ∫ q in Set.Ioi (0 : ℝ), f q := by
        have hcomp := measurePreserving_funUnique_orthant.integral_comp' f
        simpa [Fin.sum_univ_one] using hcomp
      rw [heq]
      simp
  | n + 1, f, hf => by
      -- Step 1: Split `(0, ∞)^(n+2)` as `(0, ∞) × (0, ∞)^(n+1)` and apply Fubini's theorem.
      have hF_int : IntegrableOn (fun k : Fin (n + 2) → ℝ ↦ f (∑ i, k i))
          (nonnegOrthantOpen (n + 2)) :=
        (integrableOn_nonnegOrthantOpen_comp_sum_iff (Nat.succ_pos (n + 1)) f).mpr hf
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove_zero_orthant n
      have hprod_int : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ f (p.1 + ∑ j, p.2 j))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (nonnegOrthantOpen (n + 1)))) := by
        refine (hmp.symm.integrable_comp_of_integrable hF_int).congr
          (Eventually.of_forall fun p ↦ ?_)
        dsimp
        rw [sum_piFinSuccAbove_zero_symm]
      have hsplit : ∫ k in nonnegOrthantOpen (n + 2), f (∑ i, k i) =
          ∫ k' in nonnegOrthantOpen (n + 1), ∫ x in Set.Ioi (0 : ℝ), f (x + ∑ j, k' j) := by
        have h1 : ∫ k in nonnegOrthantOpen (n + 2), f (∑ i, k i) =
            ∫ p, f (p.1 + ∑ j, p.2 j)
              ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
                (volume.restrict (nonnegOrthantOpen (n + 1)))) := by
          have hc := hmp.symm.integral_comp' (fun k : Fin (n + 2) → ℝ ↦ f (∑ i, k i))
          simpa [e, sum_piFinSuccAbove_zero_symm] using hc.symm
        rw [h1, integral_prod_symm _ hprod_int]
      let H : ℝ → F := fun q ↦ ∫ t in Set.Ioi q, f t
      have hH_inner : (fun k' : Fin (n + 1) → ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), f (x + ∑ j, k' j)) =
          fun k' ↦ H (∑ j, k' j) := funext fun k' ↦ integral_Ioi_comp_add f (∑ j, k' j)
      have hH_orth_int : IntegrableOn (fun k' : Fin (n + 1) → ℝ ↦ H (∑ j, k' j))
          (nonnegOrthantOpen (n + 1)) := by
        rw [← hH_inner]
        exact hprod_int.integral_prod_right
      have hH_Ioi_int : IntegrableOn (fun q : ℝ ↦ q ^ n • H q) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_nonnegOrthantOpen_comp_sum_iff (Nat.succ_pos n) H).mp hH_orth_int
      rw [hsplit, hH_inner, setIntegral_nonnegOrthantOpen_comp_sum_succ n H hH_Ioi_int]
      -- Step 2: Check Bochner integrability of `K (q, t) = 1_{q < t} q^n f(t)` on `(0, ∞)^2`.
      have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (aestronglyMeasurable_pow_smul_Ioi_iff (d := n + 2) f).mp hf.aestronglyMeasurable
      let K : ℝ × ℝ → F := fun p ↦ if p.1 < p.2 then p.1 ^ n • f p.2 else 0
      have hK_meas : AEStronglyMeasurable K
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        have hbase : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ n • f p.2)
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
          ((continuous_fst.pow n).aestronglyMeasurable).smul hf_meas.comp_snd
        have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
          measurableSet_lt measurable_fst measurable_snd
        refine (hbase.indicator hset).congr (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p.1 < p.2 <;> simp [K, Set.indicator, hp]
      have hK_int : IntegrableOn K (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        refine ⟨hK_meas, ?_⟩
        rw [HasFiniteIntegral, lintegral_prod_symm _ hK_meas.eNorm]
        have hlin_t : ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ q in Set.Ioi (0 : ℝ), ‖K (q, t)‖ₑ =
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) *
              ∫⁻ t in Set.Ioi (0 : ℝ), ‖t ^ (n + 1) • f t‖ₑ := by
          have hinner_t : (fun t : ℝ ↦ ∫⁻ q in Set.Ioi (0 : ℝ), ‖K (q, t)‖ₑ)
              =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
                (fun t : ℝ ↦ ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) * ‖t ^ (n + 1) • f t‖ₑ) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [Set.mem_Ioi] at ht
            have h1 : ∫⁻ q in Set.Ioi (0 : ℝ), ‖K (q, t)‖ₑ =
                ∫⁻ q in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (q ^ n) * ‖f t‖ₑ := by
              rw [← lintegral_indicator measurableSet_Ioi,
                ← lintegral_indicator measurableSet_Ioo]
              congr 1 with q
              by_cases hq0 : 0 < q <;> by_cases hqt : q < t
              · simp [K, hq0, hqt, eNorm_smul, Real.eNorm_eq_ofReal_abs,
                  abs_of_pos hq0, ENNReal.ofReal_pow hq0.le]
              · simp [K, hq0, hqt]
              · simp [K, hq0, hqt]
              · simp [K, hq0, hqt]
            have hmeas_qp : Measurable fun q : ℝ ↦ ENNReal.ofReal (q ^ n) :=
              ENNReal.measurable_ofReal.comp (measurable_id.pow_const n)
            rw [h1]
            calc ∫⁻ q in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (q ^ n) * ‖f t‖ₑ
                = ENNReal.ofReal (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * ‖f t‖ₑ := by
                  rw [lintegral_mul_const _ hmeas_qp, lintegral_Ioo_ofReal_pow n ht]
              _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) *
                    (ENNReal.ofReal (t ^ (n + 1)) * ‖f t‖ₑ) := by
                  rw [div_eq_mul_inv, mul_comm (t ^ (n + 1)),
                    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_assoc]
              _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) * ‖t ^ (n + 1) • f t‖ₑ := by
                  rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg ht.le _)]
          rw [lintegral_congr_ae hinner_t, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [hlin_t]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.hasFiniteIntegral
      -- Step 3: Swap the order of Bochner integration for `K` and combine factorials.
      have hfub : ∫ z in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), K z =
          ∫ q in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), K (q, t) := by
        rw [Measure.volume_eq_prod] at hK_int ⊢
        exact setIntegral_prod K hK_int
      have hfub_symm : ∫ z in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), K z =
          ∫ t in Set.Ioi (0 : ℝ), ∫ q in Set.Ioi (0 : ℝ), K (q, t) := by
        rw [Measure.volume_eq_prod] at hK_int ⊢
        rw [IntegrableOn, ← Measure.prod_restrict] at hK_int
        rw [← Measure.prod_restrict]
        exact integral_prod_symm K hK_int
      have hLHS_fub : ∫ q in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), K (q, t) =
          ∫ q in Set.Ioi (0 : ℝ), q ^ n • H q := by
        refine setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
        rw [Set.mem_Ioi] at hq
        have hslice : ∫ t in Set.Ioi (0 : ℝ), K (q, t) = ∫ t in Set.Ioi q, q ^ n • f t := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
          congr 1 with t
          by_cases hqt : q < t
          · have ht0 : 0 < t := hq.trans hqt
            simp [K, hqt, ht0]
          · by_cases ht0 : 0 < t <;> simp [K, hqt, ht0]
        rw [hslice, integral_smul]
      have hRHS_fub : ∫ t in Set.Ioi (0 : ℝ), ∫ q in Set.Ioi (0 : ℝ), K (q, t) =
          ((n + 1 : ℕ) : ℝ)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), t ^ (n + 1) • f t := by
        have hcongr : ∫ t in Set.Ioi (0 : ℝ), ∫ q in Set.Ioi (0 : ℝ), K (q, t) =
            ∫ t in Set.Ioi (0 : ℝ), ((n + 1 : ℕ) : ℝ)⁻¹ • (t ^ (n + 1) • f t) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          rw [Set.mem_Ioi] at ht
          have hslice : ∫ q in Set.Ioi (0 : ℝ), K (q, t) =
              ∫ q in Set.Ioo (0 : ℝ) t, q ^ n • f t := by
            rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
            congr 1 with q
            by_cases hq0 : 0 < q <;> by_cases hqt : q < t <;> simp [K, hq0, hqt]
          rw [hslice, integral_smul_const, integral_Ioo_pow n ht, div_eq_mul_inv, mul_comm,
            mul_smul]
        rw [hcongr, integral_smul]
      have hswap : ∫ q in Set.Ioi (0 : ℝ), q ^ n • H q =
          ((n + 1 : ℕ) : ℝ)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), t ^ (n + 1) • f t := by
        rw [← hLHS_fub, ← hfub, hfub_symm, hRHS_fub]
      rw [hswap, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
        mul_comm (((n + 1 : ℕ) : ℝ)⁻¹)]

/-- Exact Bochner integral reduction over the open positive orthant `(0, ∞)^d`: for `0 < d` and
any function `f : ℝ → F` into a real normed space, `∫ k in nonnegOrthantOpen d, f (∑ i, k i)`
equals `((d - 1).factorial : ℝ)⁻¹ • ∫ q in Set.Ioi 0, q ^ (d - 1) • f q`. -/
theorem setIntegral_nonnegOrthantOpen_comp_sum {d : ℕ} (hd : 0 < d)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    ∫ k in nonnegOrthantOpen d, f (∑ i, k i) =
      ((d - 1).factorial : ℝ)⁻¹ • ∫ q in Set.Ioi (0 : ℝ), q ^ (d - 1) • f q := by
  by_cases hF : CompleteSpace F
  · by_cases hf : IntegrableOn (fun q : ℝ ↦ q ^ (d - 1) • f q) (Set.Ioi (0 : ℝ))
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      exact setIntegral_nonnegOrthantOpen_comp_sum_succ n f hf
    · have hL : ¬ IntegrableOn (fun k : Fin d → ℝ ↦ f (∑ i, k i)) (nonnegOrthantOpen d) := by
        rwa [integrableOn_nonnegOrthantOpen_comp_sum_iff hd f]
      rw [integral_undef hL, integral_undef hf, smul_zero]
  · simp [integral_of_not_completeSpace hF]

/-- Exact Bochner integral reduction over the closed nonnegative orthant `[0, ∞)^d`. -/
theorem setIntegral_nonnegOrthantClosed_comp_sum {d : ℕ} (hd : 0 < d)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    ∫ k in nonnegOrthantClosed d, f (∑ i, k i) =
      ((d - 1).factorial : ℝ)⁻¹ • ∫ q in Set.Ioi (0 : ℝ), q ^ (d - 1) • f q := by
  rw [setIntegral_congr_set (ae_nonnegOrthantOpen_eq_nonnegOrthantClosed d).symm]
  exact setIntegral_nonnegOrthantOpen_comp_sum hd f

/-! ### Multidimensional Bose--Einstein and Logarithmic Polylogarithm Evaluations -/

private lemma boseEinsteinKernel_eq_inv_exp_sub_one {d : ℕ} (hd : 0 < d) {s q : ℝ}
    (hs : 0 < s) (hq : 0 < q) :
    q ^ ((d : ℝ) - 1) * Real.exp (-s) / (Real.exp q - Real.exp (-s)) =
      q ^ (d - 1) * (Real.exp (s + q) - 1)⁻¹ := by
  have hpow : q ^ ((d : ℝ) - 1) = q ^ (d - 1) := by
    rw [← Real.rpow_natCast q (d - 1), Nat.cast_sub hd, Nat.cast_one]
  have hden1 : Real.exp q - Real.exp (-s) ≠ 0 := by
    have hlt : Real.exp (-s) < Real.exp q := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hden2 : Real.exp (s + q) - 1 ≠ 0 := by
    have hgt : 1 < Real.exp (s + q) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have hexp_s : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  rw [hpow, mul_div_assoc, eq_comm]
  congr 1
  rw [inv_eq_one_div, div_eq_div_iff hden2 hden1, one_mul, Real.exp_neg, Real.exp_add]
  field_simp [hexp_s]

private lemma integrableOn_Ioi_pow_inv_exp_sub_one {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun q : ℝ ↦ q ^ (d - 1) * (Real.exp (s + q) - 1)⁻¹) (Set.Ioi (0 : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx_lt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  refine (Real.integrableOn_boseEinsteinKernel hd_pos hx_lt).congr_fun ?_ measurableSet_Ioi
  intro q hq
  exact boseEinsteinKernel_eq_inv_exp_sub_one hd hs (Set.mem_Ioi.mp hq)

private lemma setIntegral_Ioi_pow_inv_exp_sub_one {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ((d - 1).factorial : ℝ)⁻¹ *
        ∫ q in Set.Ioi (0 : ℝ), q ^ (d - 1) * (Real.exp (s + q) - 1)⁻¹ =
      (Complex.polylog (d : ℂ) (Complex.exp (-s : ℂ))).re := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hΓ : Real.Gamma (d : ℝ) = ((d - 1).factorial : ℝ) := by
    have hsucc : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
    rw [hsucc, Real.Gamma_nat_eq_factorial]
  have hcongr : ∫ q in Set.Ioi (0 : ℝ), q ^ (d - 1) * (Real.exp (s + q) - 1)⁻¹ =
      ∫ q in Set.Ioi (0 : ℝ), q ^ ((d : ℝ) - 1) * Real.exp (-s) / (Real.exp q - Real.exp (-s)) :=
    (setIntegral_congr_fun measurableSet_Ioi fun q hq ↦
      boseEinsteinKernel_eq_inv_exp_sub_one hd hs (Set.mem_Ioi.mp hq)).symm
  have hBE : ((d - 1).factorial : ℝ)⁻¹ *
        ∫ q in Set.Ioi (0 : ℝ), q ^ (d - 1) * (Real.exp (s + q) - 1)⁻¹ =
      Real.boseEinsteinIntegral (d : ℝ) (Real.exp (-s)) := by
    rw [hcongr, Real.boseEinsteinIntegral_def, hΓ]
  have hx_lt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hnorm : ‖Complex.exp (-s : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos (-s)).le]
    exact hx_lt
  have hc_re : ((d : ℂ)).re = (d : ℝ) := by simp
  have hpoly : Complex.polylog (d : ℂ) (Complex.exp (-s : ℂ)) =
      (Real.boseEinsteinIntegral (d : ℝ) (Real.exp (-s)) : ℂ) := by
    rw [Complex.polylog_eq_boseEinsteinIntegral (by simpa [hc_re] using hd_pos) hnorm,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, show (d : ℂ) = ((d : ℝ) : ℂ) by rfl,
      Complex.boseEinsteinIntegral_ofReal hd_pos hx_lt]
  rw [hBE, hpoly, Complex.ofReal_re]

/-- For `0 < d` and `0 < s`, the Bose--Einstein integrand `(Real.exp (s + ∑ i, k i) - 1)⁻¹` is
`IntegrableOn` the open positive orthant `(0, ∞)^d`. -/
theorem integrableOn_nonnegOrthantOpen_inv_exp_sub_one {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun k : Fin d → ℝ ↦ (Real.exp (s + ∑ i, k i) - 1)⁻¹)
      (nonnegOrthantOpen d) :=
  (integrableOn_nonnegOrthantOpen_comp_sum_iff hd
    (fun q : ℝ ↦ (Real.exp (s + q) - 1)⁻¹)).mpr (integrableOn_Ioi_pow_inv_exp_sub_one hd hs)

/-- For `0 < d` and `0 < s`, the orthant Bose--Einstein integral equals the real part of
`Complex.polylog (d : ℂ) (Complex.exp (-s : ℂ))`. -/
theorem setIntegral_nonnegOrthantOpen_inv_exp_sub_one {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∫ k in nonnegOrthantOpen d, (Real.exp (s + ∑ i, k i) - 1)⁻¹ =
      (Complex.polylog (d : ℂ) (Complex.exp (-s : ℂ))).re := by
  rw [setIntegral_nonnegOrthantOpen_comp_sum hd (fun q : ℝ ↦ (Real.exp (s + q) - 1)⁻¹),
    smul_eq_mul]
  exact setIntegral_Ioi_pow_inv_exp_sub_one hd hs

/-- Closed-orthant Bose--Einstein integral identity in terms of `Complex.polylog`. -/
theorem setIntegral_nonnegOrthantClosed_inv_exp_sub_one {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) :
    ∫ k in nonnegOrthantClosed d, (Real.exp (s + ∑ i, k i) - 1)⁻¹ =
      (Complex.polylog (d : ℂ) (Complex.exp (-s : ℂ))).re := by
  rw [setIntegral_congr_set (ae_nonnegOrthantOpen_eq_nonnegOrthantClosed d).symm]
  exact setIntegral_nonnegOrthantOpen_inv_exp_sub_one hd hs

private lemma neg_log_one_sub_exp_nonneg_and_le {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    0 ≤ -Real.log (1 - Real.exp (-s - q)) ∧
      -Real.log (1 - Real.exp (-s - q)) ≤
        (1 - Real.exp (-s))⁻¹ * Real.exp (-s) * Real.exp (-q) := by
  have hexp_s : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hexp_sq : Real.exp (-s - q) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have h1x_pos : 0 < 1 - Real.exp (-s - q) := by linarith
  have h1x_le : 1 - Real.exp (-s - q) ≤ 1 := by linarith [Real.exp_pos (-s - q)]
  have hnonneg : 0 ≤ -Real.log (1 - Real.exp (-s - q)) :=
    neg_nonneg.mpr (Real.log_nonpos h1x_pos.le h1x_le)
  have hlog_inv : -Real.log (1 - Real.exp (-s - q)) = Real.log (1 - Real.exp (-s - q))⁻¹ := by
    rw [Real.log_inv]
  have hle_sub : Real.log (1 - Real.exp (-s - q))⁻¹ ≤ (1 - Real.exp (-s - q))⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
  have hsub_eq : (1 - Real.exp (-s - q))⁻¹ - 1 =
      Real.exp (-s - q) / (1 - Real.exp (-s - q)) := by
    field_simp [h1x_pos.ne']
    ring
  have h1s_pos : 0 < 1 - Real.exp (-s) := sub_pos.mpr hexp_s
  have hden_le : 1 - Real.exp (-s) ≤ 1 - Real.exp (-s) * Real.exp (-q) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
    linarith
  have hdiv_le : Real.exp (-s - q) / (1 - Real.exp (-s - q)) ≤
      (1 - Real.exp (-s))⁻¹ * Real.exp (-s) * Real.exp (-q) := by
    rw [sub_eq_add_neg (-s) q, Real.exp_add, div_eq_mul_inv,
      mul_comm (Real.exp (-s) * Real.exp (-q)), mul_assoc]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h1s_pos hden_le)
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  exact ⟨hnonneg, hlog_inv ▸ hle_sub.trans (hsub_eq ▸ hdiv_le)⟩

private lemma integrableOn_Ioi_pow_mul_neg_log_one_sub_exp {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun q : ℝ ↦ q ^ (d - 1) * (-Real.log (1 - Real.exp (-s - q))))
      (Set.Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun q : ℝ ↦ q ^ (d - 1) * (-Real.log (1 - Real.exp (-s - q))))
      (Set.Ioi (0 : ℝ)) := by
    intro q hq
    have hq0 : 0 < q := Set.mem_Ioi.mp hq
    have h1x_ne : 1 - Real.exp (-s - q) ≠ 0 := by
      have : Real.exp (-s - q) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hlog : ContinuousAt (fun x : ℝ ↦ -Real.log (1 - Real.exp (-s - x))) q := by
      have h1 : ContinuousAt (fun x : ℝ ↦ 1 - Real.exp (-s - x)) q := by fun_prop
      exact (h1.log h1x_ne).neg
    exact ((continuousAt_id.pow (d - 1)).mul hlog).continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ ↦ q ^ (d - 1) * (-Real.log (1 - Real.exp (-s - q))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  let C : ℝ := (1 - Real.exp (-s))⁻¹ * Real.exp (-s)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdom : IntegrableOn (fun q : ℝ ↦ C * (q ^ ((d : ℝ) - 1) * Real.exp (-(1 * q))))
      (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hd_pos zero_lt_one).const_mul C
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  have hq0 : 0 < q := Set.mem_Ioi.mp hq
  obtain ⟨hnn, hle⟩ := neg_log_one_sub_exp_nonneg_and_le hs hq0.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le _) hnn)]
  have hpow : q ^ (d - 1) = q ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast q (d - 1), Nat.cast_sub hd, Nat.cast_one]
  calc q ^ (d - 1) * (-Real.log (1 - Real.exp (-s - q)))
      ≤ q ^ (d - 1) * (C * Real.exp (-q)) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg hq0.le _)
    _ = C * (q ^ ((d : ℝ) - 1) * Real.exp (-(1 * q))) := by
        rw [hpow, one_mul]; ring

private lemma setIntegral_Ioi_pow_mul_neg_log_one_sub_exp {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) :
    ((d - 1).factorial : ℝ)⁻¹ *
        ∫ q in Set.Ioi (0 : ℝ), q ^ (d - 1) * (-Real.log (1 - Real.exp (-s - q))) =
      (Complex.polylog ((d + 1 : ℕ) : ℂ) (Complex.exp (-s : ℂ))).re := by
  -- Step 1: Differentiate `u` and `v` and verify `IntegrableOn` for `u' * v` and `u * v'`.
  let u : ℝ → ℝ := fun q ↦ q ^ d / (d : ℝ)
  let u' : ℝ → ℝ := fun q ↦ q ^ (d - 1)
  let v : ℝ → ℝ := fun q ↦ -Real.log (1 - Real.exp (-s - q))
  let v' : ℝ → ℝ := fun q ↦ -(Real.exp (s + q) - 1)⁻¹
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hu : ∀ q ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' q) q := by
    intro q _
    refine ((hasDerivAt_pow d q).div_const (d : ℝ)).congr_deriv ?_
    dsimp only [u']
    field_simp [hd_ne]
  have hv : ∀ q ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' q) q := by
    intro q hq
    have hq0 : 0 < q := Set.mem_Ioi.mp hq
    have h1x_pos : 0 < 1 - Real.exp (-s - q) := by
      have : Real.exp (-s - q) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hinner1 : HasDerivAt (fun x : ℝ ↦ -s - x) (-1) q := by
      simpa using (hasDerivAt_id q).const_sub (-s)
    have hinner2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-s - x)) (Real.exp (-s - q)) q := by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-s - x)) (Real.exp (-s - q) * (-1)) q :=
        (Real.hasDerivAt_exp (-s - q)).comp q hinner1
      convert (hasDerivAt_const q (1 : ℝ)).sub hexp using 1
      ring
    refine (hinner2.log h1x_pos.ne').neg.congr_deriv ?_
    dsimp only [v']
    have hden2 : Real.exp (s + q) - 1 ≠ 0 := by
      have : 1 < Real.exp (s + q) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    have hexp_sq : Real.exp (-s - q) = (Real.exp (s + q))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1; ring
    rw [hexp_sq]
    have hexp_pos : Real.exp (s + q) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [h1x_pos.ne', hden2, hexp_pos]
  have hu'v : IntegrableOn (u' * v) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_pow_mul_neg_log_one_sub_exp hd hs
  have huv' : IntegrableOn (u * v') (Set.Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun q : ℝ ↦ -(d : ℝ)⁻¹ * (q ^ d * (Real.exp (s + q) - 1)⁻¹))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_Ioi_pow_inv_exp_sub_one (Nat.succ_pos d) hs).const_mul (-(d : ℝ)⁻¹)
    refine h1.congr_fun (fun q _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.mul_apply, u, v']
    ring
  -- Step 2: Check vanishing boundary limits of `u * v` at `0⁺` and `+∞`.
  have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hu0 : u 0 = 0 := by
      dsimp only [u]
      rw [zero_pow hd.ne', zero_div]
    have h1s : 1 - Real.exp (-s) ≠ 0 := by
      have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
      linarith
    have hcont : ContinuousAt (u * v) 0 := by
      have hcu : ContinuousAt u 0 := ((continuous_pow d).div_const (d : ℝ)).continuousAt
      have hcv : ContinuousAt v 0 := by
        have h1 : ContinuousAt (fun x : ℝ ↦ 1 - Real.exp (-s - x)) 0 := by fun_prop
        exact (h1.log (by simpa using h1s)).neg
      exact hcu.mul hcv
    have hval : (u * v) 0 = 0 := by
      dsimp only [Pi.mul_apply]
      rw [hu0, zero_mul]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htop : Tendsto (u * v) atTop (𝓝 0) := by
    let K : ℝ := (d : ℝ)⁻¹ * ((1 - Real.exp (-s))⁻¹ * Real.exp (-s))
    have hK_lim : Tendsto (fun q : ℝ ↦ K * (q ^ d * Real.exp (-q))) atTop (𝓝 (K * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d)
    rw [mul_zero] at hK_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
      obtain ⟨hnn, _⟩ := neg_log_one_sub_exp_nonneg_and_le hs hq
      exact mul_nonneg (div_nonneg (pow_nonneg hq d) (Nat.cast_nonneg d)) hnn
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
      obtain ⟨_, hle⟩ := neg_log_one_sub_exp_nonneg_and_le hs hq
      dsimp only [Pi.mul_apply, u, v, K]
      calc q ^ d / (d : ℝ) * (-Real.log (1 - Real.exp (-s - q)))
          ≤ q ^ d / (d : ℝ) * ((1 - Real.exp (-s))⁻¹ * Real.exp (-s) * Real.exp (-q)) :=
            mul_le_mul_of_nonneg_left hle (div_nonneg (pow_nonneg hq d) (Nat.cast_nonneg d))
        _ = ((d : ℝ)⁻¹ * ((1 - Real.exp (-s))⁻¹ * Real.exp (-s))) * (q ^ d * Real.exp (-q)) := by
            ring
  -- Step 3: Integrate by parts and invoke the Bose--Einstein evaluation in dimension `d + 1`.
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero htop
  have heq_neg : ∫ q in Set.Ioi (0 : ℝ), u' q * v q = -∫ q in Set.Ioi (0 : ℝ), u q * v' q := by
    linarith [hibp]
  have heq_rhs : -∫ q in Set.Ioi (0 : ℝ), u q * v' q =
      (d : ℝ)⁻¹ * ∫ q in Set.Ioi (0 : ℝ), q ^ d * (Real.exp (s + q) - 1)⁻¹ := by
    have hfun : (fun q : ℝ ↦ u q * v' q) =
        fun q ↦ (-(d : ℝ)⁻¹) * (q ^ d * (Real.exp (s + q) - 1)⁻¹) := by
      funext q
      dsimp only [u, v']
      ring
    rw [hfun, integral_const_mul]
    ring
  rw [show (fun q : ℝ ↦ q ^ (d - 1) * (-Real.log (1 - Real.exp (-s - q)))) = fun q ↦ u' q * v q
      by rfl,
    heq_neg, heq_rhs, ← mul_assoc, ← mul_inv, ← Nat.cast_mul]
  have hfac : (d - 1).factorial * d = d.factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simpa [Nat.mul_comm] using (Nat.factorial_succ m).symm
  rw [hfac]
  simpa [Nat.succ_sub_one] using setIntegral_Ioi_pow_inv_exp_sub_one (Nat.succ_pos d) hs

/-- For `0 < d` and `0 < s`, `-Real.log (1 - Real.exp (-s - ∑ i, k i))` is `IntegrableOn` the open
positive orthant `(0, ∞)^d`. -/
theorem integrableOn_nonnegOrthantOpen_neg_log_one_sub_exp {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun k : Fin d → ℝ ↦ -Real.log (1 - Real.exp (-s - ∑ i, k i)))
      (nonnegOrthantOpen d) :=
  (integrableOn_nonnegOrthantOpen_comp_sum_iff hd
    (fun q : ℝ ↦ -Real.log (1 - Real.exp (-s - q)))).mpr
    (integrableOn_Ioi_pow_mul_neg_log_one_sub_exp hd hs)

/-- For `0 < d` and `0 < s`, the orthant integral of `-Real.log (1 - Real.exp (-s - ∑ i, k i))`
equals `(Complex.polylog ((d + 1 : ℕ) : ℂ) (Complex.exp (-s : ℂ))).re`. -/
theorem setIntegral_nonnegOrthantOpen_neg_log_one_sub_exp {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) :
    ∫ k in nonnegOrthantOpen d, -Real.log (1 - Real.exp (-s - ∑ i, k i)) =
      (Complex.polylog ((d + 1 : ℕ) : ℂ) (Complex.exp (-s : ℂ))).re := by
  rw [setIntegral_nonnegOrthantOpen_comp_sum hd (fun q : ℝ ↦ -Real.log (1 - Real.exp (-s - q))),
    smul_eq_mul]
  exact setIntegral_Ioi_pow_mul_neg_log_one_sub_exp hd hs

/-- Closed-orthant logarithmic-exponential integral identity in terms of `Complex.polylog`. -/
theorem setIntegral_nonnegOrthantClosed_neg_log_one_sub_exp {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) :
    ∫ k in nonnegOrthantClosed d, -Real.log (1 - Real.exp (-s - ∑ i, k i)) =
      (Complex.polylog ((d + 1 : ℕ) : ℂ) (Complex.exp (-s : ℂ))).re := by
  rw [setIntegral_congr_set (ae_nonnegOrthantOpen_eq_nonnegOrthantClosed d).symm]
  exact setIntegral_nonnegOrthantOpen_neg_log_one_sub_exp hd hs

example : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ nonnegOrthantClosed 2 ∧
    (fun _ : Fin 2 ↦ (0 : ℝ)) ∉ nonnegOrthantOpen 2 := by
  simp [mem_nonnegOrthantClosed_iff, mem_nonnegOrthantOpen_iff]

example : IntegrableOn (fun k : Fin 2 → ℝ ↦ (Real.exp (1 + ∑ i, k i) - 1)⁻¹)
    (nonnegOrthantOpen 2) :=
  integrableOn_nonnegOrthantOpen_inv_exp_sub_one (by decide) one_pos

example : ∫ k in nonnegOrthantOpen 2, -Real.log (1 - Real.exp (-1 - ∑ i, k i)) =
    (Complex.polylog ((3 : ℕ) : ℂ) (Complex.exp (-1 : ℂ))).re :=
  setIntegral_nonnegOrthantOpen_neg_log_one_sub_exp (by decide) one_pos

end PaperLib.MeasureTheory
