module

public import PaperLib.Geometry.RealAnalytic.AnalyticSet
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# Measure Zero of Real-Analytic Zero Sets (Mityagin's Theorem)

A real-analytic function on a connected open subset of a finite-dimensional real normed space, or
on a preconnected boundaryless real-analytic manifold, either vanishes identically or has a zero
locus of measure zero. This fundamental dichotomy (often attributed to Mityagin in the elementary
Fubini form on $\mathbb{R}^n$) extends to arbitrary additive Haar measures, to chartwise nullity
(`TauCeti.IsNullSet`), to Riemannian volume measures and their densities, and to proper global
real-analytic subsets (`TauCeti.IsRealAnalyticSet`, `TauCeti.IsMRealAnalyticSet`).

The proof proceeds in four stages:

1. **One-dimensional real-analytic zero sets**: compact exhaustion of an open interval `(a, b)`
   together with isolated zeros on compact sets yields countability, and hence measure zero for any
   atomless measure on `ℝ` (extended to arbitrary preconnected open subsets of `ℝ`).
2. **Coordinate boxes and open sets in `Fin n → ℝ`**: induction on the dimension `n` using
   `MeasurableEquiv.piFinSuccAbove` and Tonelli's theorem (`Measure.prod_apply_symm`) establishes
   Lebesgue measure zero on coordinate boxes, which passes via countable box covers and the
   analytic identity principle to open preconnected subsets of `Fin n → ℝ`.
3. **Finite-dimensional real normed spaces**: transporting along a linear equivalence
   `E ≃L[ℝ] Fin d → ℝ` and applying uniqueness of additive Haar measure yields
   `RealAnalytic.measure_setOf_eq_zero_of_analyticOnNhd` and the analogous nullity results for
   `TauCeti.RealAnalyticAt` and `TauCeti.IsRealAnalyticSet`.
4. **Boundaryless real-analytic manifolds**: using chartwise analyticity and the manifold identity
   principle (`ContMDiff.eq_of_eventuallyEq`), zero loci of non-identically-zero `C^ω` functions
   and proper `TauCeti.IsMRealAnalyticSet` subsets are shown to be `TauCeti.IsNullSet`, hence null
   for `TauCeti.riemannianVolume`, any weighted density
   `(TauCeti.riemannianVolume I M).withDensity ρ`, and any Borel measure whose chart pushforwards
   are absolutely continuous with respect to coordinate Haar measure.

## Main declarations

* `RealAnalytic.countable_setOf_mem_Ioo_eq_zero`, `RealAnalytic.measure_setOf_mem_Ioo_eq_zero`,
  `RealAnalytic.volume_setOf_mem_Ioo_eq_zero`, `RealAnalytic.countable_setOf_mem_eq_zero_real`,
  `RealAnalytic.measure_setOf_mem_eq_zero_real`: countability and atomless measure zero for
  one-dimensional real-analytic zero sets.
* `RealAnalytic.volume_setOf_mem_pi_Ioo_eq_zero`: Lebesgue measure zero on open coordinate boxes
  in `Fin n → ℝ`.
* `RealAnalytic.measure_setOf_eq_zero_of_analyticOnNhd`,
  `RealAnalytic.measure_setOf_eq_zero_of_analyticOnNhd_univ`,
  `RealAnalytic.measure_inter_eq_zero_of_realAnalyticAt`,
  `RealAnalytic.measure_eq_zero_of_isRealAnalyticSet`: Haar measure zero for real-analytic zero
  sets and real-analytic subsets in finite-dimensional real normed spaces.
* `RealAnalytic.isNullSet_setOf_eq_zero`, `RealAnalytic.isNullSet_of_isMRealAnalyticSet`:
  chartwise nullity on boundaryless preconnected `C^ω` manifolds.
* `RealAnalytic.riemannianVolume_setOf_eq_zero`,
  `RealAnalytic.riemannianVolume_withDensity_setOf_eq_zero`,
  `RealAnalytic.riemannianVolume_eq_zero_of_isMRealAnalyticSet`: Riemannian volume zero and
  density-weighted volume zero.
* `RealAnalytic.measure_eq_zero_of_isNullSet_of_chartwise_addHaar`,
  `RealAnalytic.measure_setOf_eq_zero_of_contMDiff`,
  `RealAnalytic.measure_eq_zero_of_isMRealAnalyticSet`: nullity for arbitrary Borel measures whose
  chart pushforwards are absolutely continuous with respect to coordinate Haar measure.
-/

public section

open Filter IsManifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold

namespace RealAnalytic

/-! ### One-dimensional real-analytic zero sets -/

section OneDim

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `f : ℝ → F` is real-analytic on an open interval `(a, b)` and does not vanish identically
there, then its zero set inside `(a, b)` is countable. -/
theorem countable_setOf_mem_Ioo_eq_zero {f : ℝ → F} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (ht₀ : ∃ t₀ ∈ Ioo a b, f t₀ ≠ 0) :
    {t ∈ Ioo a b | f t = 0}.Countable := by
  rcases le_or_gt b a with hab | hab
  · rw [Ioo_eq_empty_of_le hab]
    simp
  · obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := ht₀
    let δ : ℕ → ℝ := fun m ↦ (b - a) / ((m : ℝ) + 2)
    let K : ℕ → Set ℝ := fun m ↦ Icc (a + δ m) (b - δ m)
    have hδ_pos (m : ℕ) : 0 < δ m := by positivity [sub_pos.2 hab]
    have hK_sub (m : ℕ) : K m ⊆ Ioo a b := fun t ht ↦
      ⟨lt_of_lt_of_le (lt_add_of_pos_right a (hδ_pos m)) ht.1,
       lt_of_le_of_lt ht.2 (sub_lt_self b (hδ_pos m))⟩
    have hfin (m : ℕ) : {t ∈ K m | f t = 0}.Finite :=
      hf.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_Ioo ht₀_mem ht₀_ne
        isCompact_Icc (hK_sub m)
    have hcover : {t ∈ Ioo a b | f t = 0} ⊆ ⋃ m : ℕ, {t ∈ K m | f t = 0} := by
      rintro t ⟨⟨hat, htb⟩, hft⟩
      have hmin : 0 < min (t - a) (b - t) / (b - a) :=
        div_pos (lt_min (sub_pos.2 hat) (sub_pos.2 htb)) (sub_pos.2 hab)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hmin
      have hm2 : (1 : ℝ) / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        linarith
      have hδ_lt : δ m < min (t - a) (b - t) := by
        have h1 : (b - a) * ((1 : ℝ) / ((m : ℝ) + 2)) <
            (b - a) * (min (t - a) (b - t) / (b - a)) :=
          mul_lt_mul_of_pos_left (hm2.trans hm) (sub_pos.2 hab)
        rw [mul_one_div, mul_div_cancel₀ _ (sub_ne_zero.2 hab.ne')] at h1
        exact h1
      refine mem_iUnion.2 ⟨m, ⟨?_, ?_⟩, hft⟩
      · linarith [lt_of_lt_of_le hδ_lt (min_le_left _ _)]
      · linarith [lt_of_lt_of_le hδ_lt (min_le_right _ _)]
    exact (countable_iUnion fun m ↦ (hfin m).countable).mono hcover

/-- If `f : ℝ → F` is real-analytic on `(a, b)` and does not vanish identically there, then its
zero set in `(a, b)` has measure zero for every atomless measure on `ℝ`. -/
theorem measure_setOf_mem_Ioo_eq_zero {f : ℝ → F} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (ht₀ : ∃ t₀ ∈ Ioo a b, f t₀ ≠ 0)
    (μ : Measure ℝ) [NullSingletonClass μ] :
    μ {t ∈ Ioo a b | f t = 0} = 0 :=
  (countable_setOf_mem_Ioo_eq_zero hf ht₀).measure_zero μ

/-- If `f : ℝ → F` is real-analytic on `(a, b)` and does not vanish identically there, then its
zero set in `(a, b)` has Lebesgue measure zero. -/
theorem volume_setOf_mem_Ioo_eq_zero {f : ℝ → F} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (ht₀ : ∃ t₀ ∈ Ioo a b, f t₀ ≠ 0) :
    (volume : Measure ℝ) {t ∈ Ioo a b | f t = 0} = 0 :=
  measure_setOf_mem_Ioo_eq_zero hf ht₀ volume

/-- If `f : ℝ → F` is real-analytic on a preconnected open set `U ⊆ ℝ` and does not vanish
identically on `U`, then its zero set inside `U` is countable. -/
theorem countable_setOf_mem_eq_zero_real {U : Set ℝ} {f : ℝ → F}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (ht₀ : ∃ t₀ ∈ U, f t₀ ≠ 0) :
    {t ∈ U | f t = 0}.Countable := by
  classical
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := ht₀
  have hrad (t : ℝ) : ∃ r : ℝ, 0 < r ∧ (t ∈ U → Ioo (t - r) (t + r) ⊆ U) := by
    by_cases ht : t ∈ U
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds ht)
      refine ⟨r, hr, fun _ y hy ↦ hball ?_⟩
      simpa [Real.ball_eq_Ioo] using hy
    · exact ⟨1, one_pos, fun h ↦ absurd h ht⟩
  choose r hr_pos hr_sub using hrad
  let B : ℝ → Set ℝ := fun t ↦ Ioo (t - r t) (t + r t)
  have hB_nhds (t : ℝ) (_ : t ∈ U) : B t ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ⟨sub_lt_self t (hr_pos t), lt_add_of_pos_right t (hr_pos t)⟩
  obtain ⟨s, hsc, hsU, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover B hB_nhds
  have hpiece (t : ℝ) (ht : t ∈ s) : {y ∈ B t | f y = 0}.Countable := by
    have htU : t ∈ U := hsU t ht
    have hBU : B t ⊆ U := hr_sub t htU
    have hne : ∃ y₀ ∈ B t, f y₀ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hev : f =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (hB_nhds t htU) hzero
      exact ht₀_ne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc htU hev ht₀_mem)
    exact countable_setOf_mem_Ioo_eq_zero (hf.mono hBU) hne
  have hsub : {y ∈ U | f y = 0} ⊆ ⋃ t ∈ s, {y ∈ B t | f y = 0} := by
    rintro y ⟨hyU, hfy⟩
    obtain ⟨t, hts, hyB⟩ := mem_iUnion₂.1 (hcover hyU)
    exact mem_iUnion₂.2 ⟨t, hts, hyB, hfy⟩
  exact (hsc.biUnion hpiece).mono hsub

/-- If `f : ℝ → F` is real-analytic on a preconnected open set `U ⊆ ℝ` and does not vanish
identically on `U`, then its zero set inside `U` has measure zero for every atomless measure on
`ℝ`. -/
theorem measure_setOf_mem_eq_zero_real {U : Set ℝ} {f : ℝ → F}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (ht₀ : ∃ t₀ ∈ U, f t₀ ≠ 0) (μ : Measure ℝ) [NullSingletonClass μ] :
    μ {t ∈ U | f t = 0} = 0 :=
  (countable_setOf_mem_eq_zero_real hUo hUc hf ht₀).measure_zero μ

end OneDim

/-! ### Coordinate boxes and preconnected open sets in `Fin n → ℝ` -/

section EuclideanBoxes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear homeomorphism prepending a scalar coordinate at index `0` to `Fin n → ℝ`. -/
private noncomputable def finConsCLE (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := Prod.ext (by simp) (by ext j; simp)
  right_inv x := Fin.cons_self_tail x
  map_add' p q := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  continuous_toFun := continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
  continuous_invFun :=
    (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)

private lemma finConsCLE_apply {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    finConsCLE n p = Fin.cons p.1 p.2 := rfl

private lemma volume_setOf_mem_pi_Ioo_eq_zero_aux :
    ∀ (n : ℕ) (l u : Fin n → ℝ) (f : (Fin n → ℝ) → F),
      AnalyticOnNhd ℝ f (Set.univ.pi fun i ↦ Ioo (l i) (u i)) →
      (∃ x₀ ∈ Set.univ.pi fun i ↦ Ioo (l i) (u i), f x₀ ≠ 0) →
      (volume : Measure (Fin n → ℝ))
        {x ∈ Set.univ.pi fun i ↦ Ioo (l i) (u i) | f x = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro l u f _ ⟨x₀, _, hx₀⟩
    have hempty : {x ∈ Set.univ.pi fun i : Fin 0 ↦ Ioo (l i) (u i) | f x = 0} = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false, mem_ofPred_eq, not_and]
      intro _
      rw [Subsingleton.elim x x₀]
      exact hx₀
    rw [hempty, measure_empty]
  | succ n ih =>
    intro l u f hf ⟨x₀, hx₀_mem, hx₀_ne⟩
    let Q : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun i ↦ Ioo (l i) (u i)
    let Q' : Set (Fin n → ℝ) := Set.univ.pi fun j ↦ Ioo (l j.succ) (u j.succ)
    let P : Set (ℝ × (Fin n → ℝ)) := Ioo (l 0) (u 0) ×ˢ Q'
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have he_symm (p : ℝ × (Fin n → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hP_open : IsOpen P :=
      isOpen_Ioo.prod (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
    have hP_map : ∀ p ∈ P, finConsCLE n p ∈ Q := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rw [finConsCLE_apply]
      intro i _
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using ht
      · simpa using hy j (mem_univ j)
    have hf_cons : AnalyticOnNhd ℝ (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2)) P := by
      have hcomp : AnalyticOnNhd ℝ (f ∘ finConsCLE n) P :=
        hf.comp ((finConsCLE n).analyticOnNhd P) hP_map
      simpa [Function.comp_def, finConsCLE_apply] using hcomp
    let S : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' {x ∈ Q | f x = 0}
    have hS_eq :
        S = P \ (P ∩ (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2)) ⁻¹' {0}ᶜ) := by
      ext ⟨t, y⟩
      simp only [S, mem_preimage, he_symm, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff,
        mem_compl_iff, mem_singleton_iff, not_and, not_not]
      constructor
      · rintro ⟨hmem, hfz⟩
        have hP : (t, y) ∈ P := ⟨by simpa using hmem 0 (mem_univ 0),
          fun j _ ↦ by simpa using hmem j.succ (mem_univ j.succ)⟩
        exact ⟨hP, fun _ ↦ hfz⟩
      · rintro ⟨⟨ht, hy⟩, hfz⟩
        refine ⟨fun i _ ↦ Fin.cases (by simpa using ht) (fun j ↦ by simpa using hy j (mem_univ j))
          i, hfz ⟨ht, hy⟩⟩
    have hS_open_ne : IsOpen (P ∩ (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2)) ⁻¹' {0}ᶜ) :=
      hf_cons.continuousOn.isOpen_inter_preimage hP_open isClosed_singleton.isOpen_compl
    have hS_meas : MeasurableSet S := by
      rw [hS_eq]
      exact hP_open.measurableSet.diff hS_open_ne.measurableSet
    let t₀ : ℝ := x₀ 0
    let y₀ : Fin n → ℝ := Fin.tail x₀
    have ht₀_mem : t₀ ∈ Ioo (l 0) (u 0) := hx₀_mem 0 (mem_univ 0)
    have hy₀_mem : y₀ ∈ Q' := fun j _ ↦ hx₀_mem j.succ (mem_univ j.succ)
    have ht₀y₀ : Fin.cons t₀ y₀ = x₀ := Fin.cons_self_tail x₀
    have hf_slice_y : AnalyticOnNhd ℝ (fun y : Fin n → ℝ ↦ f (Fin.cons t₀ y)) Q' := by
      intro y hy
      have hpair : AnalyticAt ℝ (fun w : Fin n → ℝ ↦ (t₀, w)) y :=
        analyticAt_const.prod analyticAt_id
      exact (hf_cons (t₀, y) ⟨ht₀_mem, hy⟩).comp_of_eq hpair rfl
    have hnull_y : (volume : Measure (Fin n → ℝ))
        {y ∈ Q' | f (Fin.cons t₀ y) = 0} = 0 :=
      ih (fun j ↦ l j.succ) (fun j ↦ u j.succ) (fun y ↦ f (Fin.cons t₀ y))
        hf_slice_y ⟨y₀, hy₀_mem, by simpa [ht₀y₀] using hx₀_ne⟩
    have hae_y : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
        (volume : Measure ℝ) ((fun t : ℝ ↦ (t, y)) ⁻¹' S) = 0 := by
      filter_upwards [compl_mem_ae_iff.2 hnull_y] with y hy_good
      by_cases hyQ' : y ∈ Q'
      · have hy_ne : f (Fin.cons t₀ y) ≠ 0 := by
          intro hzero
          exact hy_good ⟨hyQ', hzero⟩
        have hf_slice_t : AnalyticOnNhd ℝ (fun t : ℝ ↦ f (Fin.cons t y)) (Ioo (l 0) (u 0)) := by
          intro t ht
          have hpair : AnalyticAt ℝ (fun s : ℝ ↦ (s, y)) t :=
            analyticAt_id.prod analyticAt_const
          exact (hf_cons (t, y) ⟨ht, hyQ'⟩).comp_of_eq hpair rfl
        have hslice_eq : (fun t : ℝ ↦ (t, y)) ⁻¹' S =
            {t ∈ Ioo (l 0) (u 0) | f (Fin.cons t y) = 0} := by
          ext t
          simp only [S, mem_preimage, he_symm, mem_ofPred_eq]
          constructor
          · rintro ⟨hmem, hfz⟩
            exact ⟨by simpa using hmem 0 (mem_univ 0), hfz⟩
          · rintro ⟨ht, hfz⟩
            exact ⟨fun i _ ↦ Fin.cases (by simpa using ht)
              (fun j ↦ by simpa using hyQ' j (mem_univ j)) i, hfz⟩
        rw [hslice_eq]
        exact volume_setOf_mem_Ioo_eq_zero hf_slice_t ⟨t₀, ht₀_mem, hy_ne⟩
      · have hempty : (fun t : ℝ ↦ (t, y)) ⁻¹' S = ∅ := by
          ext t
          simp only [S, mem_preimage, he_symm, mem_ofPred_eq, mem_empty_iff_false, iff_false,
            not_and]
          intro hmem _
          exact hyQ' fun j _ ↦ by simpa using hmem j.succ (mem_univ j.succ)
        rw [hempty, measure_empty]
    have hmp : MeasurePreserving e.symm
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
        (volume : Measure (Fin (n + 1) → ℝ)) := by
      have he_mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
      simpa only [Measure.volume_eq_prod, volume_pi] using he_mp
    rw [← hmp.measure_preimage_equiv {x ∈ Q | f x = 0}]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) S = 0
    rw [Measure.prod_apply_symm hS_meas, lintegral_congr_ae hae_y, lintegral_zero]

/-- **Mityagin's theorem on coordinate boxes.** If `f : (Fin n → ℝ) → F` is real-analytic on an
open coordinate box `Set.univ.pi (fun i ↦ Ioo (l i) (u i))` and does not vanish identically
there, then its zero locus in the box has Lebesgue measure zero. -/
theorem volume_setOf_mem_pi_Ioo_eq_zero {n : ℕ} {l u : Fin n → ℝ} {f : (Fin n → ℝ) → F}
    (hf : AnalyticOnNhd ℝ f (Set.univ.pi fun i ↦ Ioo (l i) (u i)))
    (hx₀ : ∃ x₀ ∈ Set.univ.pi fun i ↦ Ioo (l i) (u i), f x₀ ≠ 0) :
    (volume : Measure (Fin n → ℝ))
      {x ∈ Set.univ.pi fun i ↦ Ioo (l i) (u i) | f x = 0} = 0 :=
  volume_setOf_mem_pi_Ioo_eq_zero_aux n l u f hf hx₀

private lemma volume_setOf_eq_zero_of_analyticOnNhd_pi {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → F} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hx₀ : ∃ x₀ ∈ U, f x₀ ≠ 0) :
    (volume : Measure (Fin n → ℝ)) {x ∈ U | f x = 0} = 0 := by
  classical
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hx₀
  have hrad (x : Fin n → ℝ) : ∃ r : ℝ, 0 < r ∧ (x ∈ U → Metric.ball x r ⊆ U) := by
    by_cases hx : x ∈ U
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hx)
      exact ⟨r, hr, fun _ ↦ hball⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hx⟩
  choose r hr_pos hr_sub using hrad
  have hB_eq (x : Fin n → ℝ) :
      Metric.ball x (r x) = Set.univ.pi fun i ↦ Ioo (x i - r x) (x i + r x) := by
    ext y
    simp only [Metric.mem_ball, dist_pi_lt_iff (hr_pos x), Real.dist_eq, abs_lt, Set.mem_pi,
      mem_univ, true_implies, mem_Ioo]
    exact ⟨fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩,
      fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩⟩
  obtain ⟨s, hsc, hsU, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover
      (fun x ↦ Metric.ball x (r x))
      (fun x _ ↦ Metric.ball_mem_nhds x (hr_pos x))
  have hpiece (x : Fin n → ℝ) (hx : x ∈ s) :
      (volume : Measure (Fin n → ℝ)) {y ∈ Metric.ball x (r x) | f y = 0} = 0 := by
    have hxU : x ∈ U := hsU x hx
    have hBU : Metric.ball x (r x) ⊆ U := hr_sub x hxU
    have hne : ∃ y₀ ∈ Metric.ball x (r x), f y₀ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hev : f =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds x (hr_pos x)) hzero
      exact hx₀_ne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hxU hev hx₀_mem)
    rw [hB_eq x] at hne ⊢
    exact volume_setOf_mem_pi_Ioo_eq_zero (hf.mono (hB_eq x ▸ hBU)) hne
  have hsub : {y ∈ U | f y = 0} ⊆ ⋃ x ∈ s, {y ∈ Metric.ball x (r x) | f y = 0} := by
    rintro y ⟨hyU, hfy⟩
    obtain ⟨x, hxs, hyB⟩ := mem_iUnion₂.1 (hcover hyU)
    exact mem_iUnion₂.2 ⟨x, hxs, hyB, hfy⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hsc).2 hpiece)

end EuclideanBoxes

/-! ### Finite-dimensional real normed spaces and real-analytic subsets -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Mityagin's theorem on finite-dimensional real normed spaces.** If `f : E → F` is
real-analytic on a preconnected open subset `U ⊆ E` and does not vanish identically on `U`, then
its zero locus `{x ∈ U | f x = 0}` has measure zero for every additive Haar measure on `E`. -/
theorem measure_setOf_eq_zero_of_analyticOnNhd {U : Set E} {f : E → F}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (hx₀ : ∃ x₀ ∈ U, f x₀ ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ {x ∈ U | f x = 0} = 0 := by
  let n : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let V : Set (Fin n → ℝ) := e.symm ⁻¹' U
  have hVo : IsOpen V := e.symm.continuous.isOpen_preimage U hUo
  have hVc : IsPreconnected V := by
    have hV_eq : V = e '' U := (e.image_eq_preimage_symm U).symm
    rw [hV_eq]
    exact hUc.image e e.continuous.continuousOn
  have hfV : AnalyticOnNhd ℝ (f ∘ e.symm) V :=
    hf.comp (e.symm.analyticOnNhd V) fun _ hy ↦ hy
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hx₀
  have hy₀ : ∃ y₀ ∈ V, (f ∘ e.symm) y₀ ≠ 0 :=
    ⟨e x₀, by simp [V, hx₀_mem], by simpa using hx₀_ne⟩
  have hvol : (volume : Measure (Fin n → ℝ)) {y ∈ V | (f ∘ e.symm) y = 0} = 0 :=
    volume_setOf_eq_zero_of_analyticOnNhd_pi hVo hVc hfV hy₀
  have hmap_haar : (Measure.map e μ).IsAddHaarMeasure :=
    e.isAddHaarMeasure_map μ
  have hmap_zero : Measure.map e μ {y ∈ V | (f ∘ e.symm) y = 0} = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure (Measure.map e μ) volume hvol
  have hZV_open : IsOpen (V ∩ (f ∘ e.symm) ⁻¹' {0}ᶜ) :=
    hfV.continuousOn.isOpen_inter_preimage hVo isClosed_singleton.isOpen_compl
  have hZV_meas : MeasurableSet {y ∈ V | (f ∘ e.symm) y = 0} := by
    have hZV_eq : {y ∈ V | (f ∘ e.symm) y = 0} = V \ (V ∩ (f ∘ e.symm) ⁻¹' {0}ᶜ) := by
      ext y
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff,
        mem_singleton_iff, not_and, not_not]
      exact ⟨fun ⟨hyV, hfy⟩ ↦ ⟨hyV, fun _ ↦ hfy⟩, fun ⟨hyV, hfy⟩ ↦ ⟨hyV, hfy hyV⟩⟩
    rw [hZV_eq]
    exact hVo.measurableSet.diff hZV_open.measurableSet
  have hpre : e ⁻¹' {y ∈ V | (f ∘ e.symm) y = 0} = {x ∈ U | f x = 0} := by
    ext x
    simp [V]
  rw [← hpre, ← Measure.map_apply e.continuous.measurable hZV_meas]
  exact hmap_zero

/-- Global form of Mityagin's theorem on a finite-dimensional real normed space: the zero set of a
non-identically-zero entire real-analytic function has measure zero for every additive Haar
measure. -/
theorem measure_setOf_eq_zero_of_analyticOnNhd_univ {f : E → F}
    (hf : AnalyticOnNhd ℝ f univ) (hx₀ : ∃ x₀ : E, f x₀ ≠ 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ {x : E | f x = 0} = 0 := by
  obtain ⟨x₀, hx₀⟩ := hx₀
  simpa using measure_setOf_eq_zero_of_analyticOnNhd isOpen_univ isPreconnected_univ hf
    ⟨x₀, mem_univ x₀, hx₀⟩ μ

/-- On a preconnected open set `U ⊆ E`, any subset `s ⊆ E` that is locally real-analytic at every
point of `U` without containing all of `U` meets `U` in a Haar-null set. -/
theorem measure_inter_eq_zero_of_realAnalyticAt {s U : Set E}
    (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hs : ∀ x ∈ U, TauCeti.RealAnalyticAt s x) (hne : ∃ x₀ ∈ U, x₀ ∉ s)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (s ∩ U) = 0 := by
  classical
  have hinter : interior s ∩ U = ∅ := by
    refine (TauCeti.subset_or_interior_inter_eq_empty_of_realAnalyticAt hUo hUc hs).resolve_left ?_
    obtain ⟨x₀, hx₀U, hx₀s⟩ := hne
    exact fun hsub ↦ hx₀s (hsub hx₀U)
  have hloc (x : E) : ∃ r : ℝ, 0 < r ∧
      (x ∈ U → ∃ g : E → ℝ, AnalyticOnNhd ℝ g (Metric.ball x r) ∧
        s ∩ Metric.ball x r = {y ∈ Metric.ball x r | g y = 0} ∧ Metric.ball x r ⊆ U) := by
    by_cases hx : x ∈ U
    · obtain ⟨W, hW, g, hgW, hsW⟩ := TauCeti.realAnalyticAt_iff_exists_eq_zero.1 (hs x hx)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hW (hUo.mem_nhds hx))
      refine ⟨r, hr, fun _ ↦ ⟨g, hgW.mono fun y hy ↦ (hball hy).1, ?_,
        fun y hy ↦ (hball hy).2⟩⟩
      ext y
      constructor
      · rintro ⟨hys, hyB⟩
        have hyW : y ∈ s ∩ W := ⟨hys, (hball hyB).1⟩
        rw [hsW] at hyW
        exact ⟨hyB, hyW.1⟩
      · rintro ⟨hyB, hgy⟩
        have hyW : y ∈ {w | g w = 0} ∩ W := ⟨hgy, (hball hyB).1⟩
        rw [← hsW] at hyW
        exact ⟨hyW.1, hyB⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hx⟩
  choose r hr_pos hr_spec using hloc
  obtain ⟨t, htc, htU, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover
      (fun x ↦ Metric.ball x (r x))
      (fun x _ ↦ Metric.ball_mem_nhds x (hr_pos x))
  have hpiece (x : E) (hx : x ∈ t) : μ (s ∩ Metric.ball x (r x)) = 0 := by
    have hxU : x ∈ U := htU x hx
    obtain ⟨g, hgB, hsg, hBU⟩ := hr_spec x hxU
    have hg_ne : ∃ y₀ ∈ Metric.ball x (r x), g y₀ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hB_sub : Metric.ball x (r x) ⊆ s := by
        intro y hy
        have hy' : y ∈ {w ∈ Metric.ball x (r x) | g w = 0} := ⟨hy, hzero y hy⟩
        rw [← hsg] at hy'
        exact hy'.1
      have hx_int : x ∈ interior s ∩ U :=
        ⟨mem_interior.2 ⟨Metric.ball x (r x), hB_sub, Metric.isOpen_ball,
          Metric.mem_ball_self (hr_pos x)⟩, hxU⟩
      exact Set.notMem_empty x (hinter ▸ hx_int)
    rw [hsg]
    exact measure_setOf_eq_zero_of_analyticOnNhd Metric.isOpen_ball
      (convex_ball x (r x)).isPreconnected hgB hg_ne μ
  have hsub : s ∩ U ⊆ ⋃ x ∈ t, s ∩ Metric.ball x (r x) := by
    rintro y ⟨hys, hyU⟩
    obtain ⟨x, hxt, hyB⟩ := mem_iUnion₂.1 (hcover hyU)
    exact mem_iUnion₂.2 ⟨x, hxt, hys, hyB⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff htc).2 hpiece)

/-- Every proper global real-analytic subset of a finite-dimensional real normed space has measure
zero for every additive Haar measure. -/
theorem measure_eq_zero_of_isRealAnalyticSet {s : Set E}
    (hs : TauCeti.IsRealAnalyticSet s) (hne : s ≠ univ)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ s = 0 := by
  have hx₀ : ∃ x₀ ∈ (univ : Set E), x₀ ∉ s := by
    by_contra hall
    push Not at hall
    exact hne (eq_univ_iff_forall.2 fun x ↦ hall x (mem_univ x))
  simpa using measure_inter_eq_zero_of_realAnalyticAt isOpen_univ isPreconnected_univ
    (fun x _ ↦ hs.realAnalyticAt x) hx₀ μ

end NormedSpace

/-! ### Manifold Mityagin theorem -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section BoundarylessAnalytic

variable [I.Boundaryless] [IsManifold I ω M]

/-- **Manifold Mityagin theorem (chartwise nullity).** On a preconnected boundaryless real-analytic
manifold modelled on a finite-dimensional real normed space, the zero locus of a
non-identically-zero `C^ω` function is chartwise null (`TauCeti.IsNullSet`). -/
theorem isNullSet_setOf_eq_zero [MeasurableSpace E] [BorelSpace E] [PreconnectedSpace M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ω f) (hx₀ : ∃ x₀ : M, f x₀ ≠ 0) :
    TauCeti.IsNullSet I {x : M | f x = 0} := by
  classical
  obtain ⟨x₀, hx₀⟩ := hx₀
  rw [TauCeti.isNullSet_iff]
  intro x μ _
  let e := extChartAt I x
  have he_open : IsOpen e.target := isOpen_extChartAt_target x
  have him : e '' ({z : M | f z = 0} ∩ e.source) = {y ∈ e.target | (f ∘ e.symm) y = 0} := by
    rw [inter_comm, e.image_source_inter_eq']
    rfl
  rw [him]
  have hf_chart : AnalyticOnNhd ℝ (f ∘ e.symm) e.target := by
    intro y hy
    have hz : e.symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact e.map_target hy
    have h1 : AnalyticAt ℝ (f ∘ e.symm) (e (e.symm y)) :=
      (hf (e.symm y)).analyticAt_comp_extend_symm (chart_mem_maximalAtlas x) hz
    rwa [e.right_inv hy] at h1
  have hloc (y : E) : ∃ r : ℝ, 0 < r ∧ (y ∈ e.target → Metric.ball y r ⊆ e.target) := by
    by_cases hy : y ∈ e.target
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (he_open.mem_nhds hy)
      exact ⟨r, hr, fun _ ↦ hball⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hy⟩
  choose r hr_pos hr_sub using hloc
  obtain ⟨t, htc, ht_sub, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof e.target).elim_nhds_subcover
      (fun y ↦ Metric.ball y (r y))
      (fun y _ ↦ Metric.ball_mem_nhds y (hr_pos y))
  have hpiece (y : E) (hy : y ∈ t) :
      μ {w ∈ Metric.ball y (r y) | (f ∘ e.symm) w = 0} = 0 := by
    have hyT : y ∈ e.target := ht_sub y hy
    have hBT : Metric.ball y (r y) ⊆ e.target := hr_sub y hyT
    have hne : ∃ w₀ ∈ Metric.ball y (r y), (f ∘ e.symm) w₀ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hz_src : e.symm y ∈ e.source := e.map_target hyT
      have hev_chart : f ∘ e.symm =ᶠ[𝓝 y] 0 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds y (hr_pos y)) hzero
      have hev_M : f =ᶠ[𝓝 (e.symm y)] 0 := by
        have hc : Tendsto e (𝓝 (e.symm y)) (𝓝 (e (e.symm y))) :=
          (continuousAt_extChartAt' hz_src).tendsto
        rw [e.right_inv hyT] at hc
        filter_upwards [extChartAt_source_mem_nhds' hz_src, hc.eventually hev_chart]
          with z hz_mem hz_zero
        simpa [Function.comp_apply, e.left_inv hz_mem] using hz_zero
      exact hx₀ (congrFun (hf.eq_of_eventuallyEq contMDiff_const hev_M) x₀)
    exact measure_setOf_eq_zero_of_analyticOnNhd Metric.isOpen_ball
      (convex_ball y (r y)).isPreconnected (hf_chart.mono hBT) hne μ
  have hsub : {w ∈ e.target | (f ∘ e.symm) w = 0} ⊆
      ⋃ y ∈ t, {w ∈ Metric.ball y (r y) | (f ∘ e.symm) w = 0} := by
    rintro w ⟨hwT, hfw⟩
    obtain ⟨y, hyt, hwB⟩ := mem_iUnion₂.1 (hcover hwT)
    exact mem_iUnion₂.2 ⟨y, hyt, hwB, hfw⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff htc).2 hpiece)

/-- **Manifold Mityagin theorem for real-analytic sets.** On a preconnected boundaryless
real-analytic manifold modelled on a finite-dimensional real normed space, every proper global
manifold real-analytic subset `s ≠ Set.univ` is chartwise null (`TauCeti.IsNullSet`). -/
theorem isNullSet_of_isMRealAnalyticSet [MeasurableSpace E] [BorelSpace E]
    [PreconnectedSpace M] {s : Set M} (hs : TauCeti.IsMRealAnalyticSet I s) (hne : s ≠ univ) :
    TauCeti.IsNullSet I s := by
  classical
  have hcl_int : closure (interior s) ⊆ interior s := by
    intro x hx
    obtain ⟨W, hW, g, hgW, hsW⟩ :=
      TauCeti.realAnalyticAt_iff_exists_eq_zero.1
        ((TauCeti.mRealAnalyticAt_def I).1 (hs.mRealAnalyticAt x))
    let e := extChartAt I x
    have he_target : e.target ∈ 𝓝 (e x) :=
      (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hW he_target)
    let U : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) r
    have hUo : IsOpen U := isOpen_extChartAt_preimage' x Metric.isOpen_ball
    have hxU : x ∈ U := ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
    obtain ⟨z, hzU, hz_int⟩ := mem_closure_iff.1 hx U hUo hxU
    have hwB : e z ∈ Metric.ball (e x) r := hzU.2
    have hwT : e z ∈ e.target := (hball hwB).2
    have hc_symm : ContinuousAt e.symm (e z) :=
      (continuousOn_extChartAt_symm x).continuousAt ((isOpen_extChartAt_target x).mem_nhds hwT)
    have hev_pre : e.symm ⁻¹' interior s ∈ 𝓝 (e z) := by
      refine hc_symm.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      simpa [e.left_inv hzU.1] using hz_int
    have hev_zero : g =ᶠ[𝓝 (e z)] 0 := by
      filter_upwards [hev_pre, Metric.isOpen_ball.mem_nhds hwB] with y hy_int hyB
      have hyW : y ∈ e.symm ⁻¹' s ∩ W :=
        ⟨mem_preimage.2 (interior_subset (mem_preimage.1 hy_int)), (hball hyB).1⟩
      rw [hsW] at hyW
      exact hyW.1
    have hzero : EqOn g 0 (Metric.ball (e x) r) :=
      (hgW.mono fun y hy ↦ (hball hy).1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (e x) r).isPreconnected hwB hev_zero
    have hUs : U ⊆ s := by
      intro p hp
      have hpW : e p ∈ {y | g y = 0} ∩ W := ⟨hzero hp.2, (hball hp.2).1⟩
      rw [← hsW] at hpW
      have hp_pre : e.symm (e p) ∈ s := hpW.1
      rwa [e.left_inv hp.1] at hp_pre
    exact mem_interior.2 ⟨U, hUs, hUo, hxU⟩
  have hint_empty : interior s = ∅ := by
    have hclopen : IsClopen (interior s) :=
      ⟨isClosed_of_closure_subset hcl_int, isOpen_interior⟩
    rcases isClopen_iff.1 hclopen with hempty | huniv
    · exact hempty
    · exact absurd (eq_univ_iff_forall.2 fun x ↦ interior_subset (huniv ▸ mem_univ x)) hne
  rw [TauCeti.isNullSet_iff]
  intro x μ _
  let e := extChartAt I x
  have him : e '' (s ∩ e.source) = e.target ∩ e.symm ⁻¹' s := by
    rw [inter_comm, e.image_source_inter_eq']
  rw [him, inter_comm]
  have he_open : IsOpen e.target := isOpen_extChartAt_target x
  have hreal (y : E) (hy : y ∈ e.target) : TauCeti.RealAnalyticAt (e.symm ⁻¹' s) y := by
    have hz_src : e.symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact e.map_target hy
    have hmz : TauCeti.MRealAnalyticAt I s (e.symm y) := hs.mRealAnalyticAt (e.symm y)
    have hchar := (TauCeti.mRealAnalyticAt_iff_of_mem_maximalAtlas
      (chart_mem_maximalAtlas x) hz_src).1 hmz
    change TauCeti.RealAnalyticAt (e.symm ⁻¹' s) (e (e.symm y)) at hchar
    rwa [e.right_inv hy] at hchar
  have hloc (y : E) : ∃ r : ℝ, 0 < r ∧ (y ∈ e.target → Metric.ball y r ⊆ e.target) := by
    by_cases hy : y ∈ e.target
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (he_open.mem_nhds hy)
      exact ⟨r, hr, fun _ ↦ hball⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hy⟩
  choose r hr_pos hr_sub using hloc
  obtain ⟨t, htc, ht_sub, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof e.target).elim_nhds_subcover
      (fun y ↦ Metric.ball y (r y))
      (fun y _ ↦ Metric.ball_mem_nhds y (hr_pos y))
  have hpiece (y : E) (hy : y ∈ t) : μ (e.symm ⁻¹' s ∩ Metric.ball y (r y)) = 0 := by
    have hyT : y ∈ e.target := ht_sub y hy
    have hBT : Metric.ball y (r y) ⊆ e.target := hr_sub y hyT
    have hne_ball : ∃ w₀ ∈ Metric.ball y (r y), w₀ ∉ e.symm ⁻¹' s := by
      by_contra hsub
      push Not at hsub
      let U : Set M := e.source ∩ e ⁻¹' Metric.ball y (r y)
      have hUo : IsOpen U := isOpen_extChartAt_preimage' x Metric.isOpen_ball
      have hUs : U ⊆ s := fun p hp ↦ by
        have hp' := hsub (e p) hp.2
        simpa [e.left_inv hp.1] using hp'
      have hz_mem : e.symm y ∈ U := by
        refine ⟨e.map_target hyT, ?_⟩
        simp only [mem_preimage, e.right_inv hyT]
        exact Metric.mem_ball_self (hr_pos y)
      have hz_int : e.symm y ∈ interior s := mem_interior.2 ⟨U, hUs, hUo, hz_mem⟩
      exact Set.notMem_empty (e.symm y) (hint_empty ▸ hz_int)
    exact measure_inter_eq_zero_of_realAnalyticAt Metric.isOpen_ball
      (convex_ball y (r y)).isPreconnected (fun w hw ↦ hreal w (hBT hw)) hne_ball μ
  have hsub : e.symm ⁻¹' s ∩ e.target ⊆ ⋃ y ∈ t, e.symm ⁻¹' s ∩ Metric.ball y (r y) := by
    rintro w ⟨hws, hwT⟩
    obtain ⟨y, hyt, hwB⟩ := mem_iUnion₂.1 (hcover hwT)
    exact mem_iUnion₂.2 ⟨y, hyt, hws, hwB⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff htc).2 hpiece)

section RiemannianVolume

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Manifold Mityagin theorem for the Riemannian volume.** On a preconnected boundaryless
Lindelöf `C^ω` Riemannian manifold, the zero locus of a non-identically-zero `C^ω` function has
Riemannian volume zero. -/
theorem riemannianVolume_setOf_eq_zero [PreconnectedSpace M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ω f) (hx₀ : ∃ x₀ : M, f x₀ ≠ 0) :
    TauCeti.riemannianVolume I M {x : M | f x = 0} = 0 := by
  borelize E
  have : IsManifold I 1 M := .of_le le_top
  exact (isNullSet_setOf_eq_zero hf hx₀).riemannianVolume_eq_zero

/-- **Manifold Mityagin theorem for density-weighted Riemannian volume.** For any density
`ρ : M → ℝ≥0∞`, the zero locus of a non-identically-zero `C^ω` function has measure zero with
respect to `(TauCeti.riemannianVolume I M).withDensity ρ`. -/
theorem riemannianVolume_withDensity_setOf_eq_zero [PreconnectedSpace M]
    (ρ : M → ℝ≥0∞) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ω f) (hx₀ : ∃ x₀ : M, f x₀ ≠ 0) :
    ((TauCeti.riemannianVolume I M).withDensity ρ) {x : M | f x = 0} = 0 :=
  withDensity_absolutelyContinuous (TauCeti.riemannianVolume I M) ρ
    (riemannianVolume_setOf_eq_zero hf hx₀)

/-- On a preconnected boundaryless Lindelöf `C^ω` Riemannian manifold, every proper global
manifold real-analytic subset `s ≠ Set.univ` has Riemannian volume zero. -/
theorem riemannianVolume_eq_zero_of_isMRealAnalyticSet [PreconnectedSpace M]
    {s : Set M} (hs : TauCeti.IsMRealAnalyticSet I s) (hne : s ≠ univ) :
    TauCeti.riemannianVolume I M s = 0 := by
  borelize E
  have : IsManifold I 1 M := .of_le le_top
  exact (isNullSet_of_isMRealAnalyticSet hs hne).riemannianVolume_eq_zero

end RiemannianVolume

end BoundarylessAnalytic

section ChartwiseHaar

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Any measurable chartwise null set (`TauCeti.IsNullSet I s`) on a Lindelöf manifold has
measure zero for every Borel measure `ν : Measure M` whose extended-chart pushforwards are
absolutely continuous with respect to coordinate Haar measure. -/
theorem measure_eq_zero_of_isNullSet_of_chartwise_addHaar {ν : Measure M}
    (hν : ∀ x₀ : M, Measure.map (extChartAt I x₀) (ν.restrict (extChartAt I x₀).source) ≪
      (Module.finBasis ℝ E).addHaar)
    {s : Set M} (hs_meas : MeasurableSet s) (hs_null : TauCeti.IsNullSet I s) :
    ν s = 0 := by
  borelize E
  obtain ⟨t, htc, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (extChartAt I x).source) fun x ↦ extChartAt_source_mem_nhds x
  have hsub : s ⊆ ⋃ x₀ ∈ t, s ∩ (extChartAt I x₀).source := by
    intro x hx
    obtain ⟨x₀, hx₀, hmem⟩ := mem_iUnion₂.1 (hcover ▸ mem_univ x)
    exact mem_iUnion₂.2 ⟨x₀, hx₀, hx, hmem⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff htc).2 fun x₀ _ ↦ ?_)
  let e := extChartAt I x₀
  have hs₀_meas : MeasurableSet (s ∩ e.source) :=
    hs_meas.inter (isOpen_extChartAt_source x₀).measurableSet
  have him_meas : MeasurableSet (e '' (s ∩ e.source)) :=
    hs₀_meas.image_extChartAt x₀ inter_subset_right
  have hae : AEMeasurable e (ν.restrict e.source) :=
    (continuousOn_extChartAt x₀).aemeasurable (isOpen_extChartAt_source x₀).measurableSet
  have hhaar_zero : (Module.finBasis ℝ E).addHaar (e '' (s ∩ e.source)) = 0 :=
    hs_null.chartwise x₀ (Module.finBasis ℝ E).addHaar
  have hmap_zero : Measure.map e (ν.restrict e.source) (e '' (s ∩ e.source)) = 0 :=
    hν x₀ hhaar_zero
  rw [Measure.map_apply_of_aemeasurable hae him_meas] at hmap_zero
  have hrestr : ν (s ∩ e.source) = (ν.restrict e.source) (s ∩ e.source) := by
    rw [Measure.restrict_apply hs₀_meas, inter_assoc, inter_self]
  rw [hrestr]
  exact measure_mono_null (subset_preimage_image e (s ∩ e.source)) hmap_zero

/-- **Manifold Mityagin theorem for chartwise-Haar-dominated Borel measures.** On a preconnected
boundaryless Lindelöf `C^ω` manifold, the zero locus of a non-identically-zero `C^ω` function has
measure zero for every Borel measure `ν : Measure M` whose extended-chart pushforwards are
absolutely continuous with respect to coordinate Haar measure. -/
theorem measure_setOf_eq_zero_of_contMDiff [I.Boundaryless] [IsManifold I ω M]
    [PreconnectedSpace M] {ν : Measure M}
    (hν : ∀ x₀ : M, Measure.map (extChartAt I x₀) (ν.restrict (extChartAt I x₀).source) ≪
      (Module.finBasis ℝ E).addHaar)
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ω f) (hx₀ : ∃ x₀ : M, f x₀ ≠ 0) :
    ν {x : M | f x = 0} = 0 :=
  measure_eq_zero_of_isNullSet_of_chartwise_addHaar hν
    (isClosed_singleton.preimage hf.continuous).measurableSet
    (isNullSet_setOf_eq_zero hf hx₀)

/-- On a preconnected boundaryless Lindelöf `C^ω` manifold, every proper global manifold
real-analytic subset `s ≠ Set.univ` has measure zero for every Borel measure `ν : Measure M` whose
extended-chart pushforwards are absolutely continuous with respect to coordinate Haar measure. -/
theorem measure_eq_zero_of_isMRealAnalyticSet [I.Boundaryless] [IsManifold I ω M]
    [PreconnectedSpace M] {ν : Measure M}
    (hν : ∀ x₀ : M, Measure.map (extChartAt I x₀) (ν.restrict (extChartAt I x₀).source) ≪
      (Module.finBasis ℝ E).addHaar)
    {s : Set M} (hs : TauCeti.IsMRealAnalyticSet I s) (hne : s ≠ univ) :
    ν s = 0 :=
  measure_eq_zero_of_isNullSet_of_chartwise_addHaar hν
    hs.isClosed.measurableSet (isNullSet_of_isMRealAnalyticSet hs hne)

end ChartwiseHaar

end Manifold

end RealAnalytic
