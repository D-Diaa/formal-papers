/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Amenable.Growth
public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.CayleyBridge
public import PaperLib.Probability.Percolation.Isoperimetry
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Cayley Graphs, Discrete Coarea, and Volume-Growth Isoperimetry

This module builds discrete `ℓ¹` gradient and volume-growth isoperimetric inequalities on top of
the canonical right-multiplication Cayley simple graph `SimpleGraph.mulCayley`, together with the
finitely supported `ℓ^p` expression `Finsupp.lpNormExpr`, the discrete coarea formula, Woess's
discrete Sobolev inequality under `p`-isoperimetry, and the Coulhon–Saloff-Coste isoperimetric
inequality from volume growth on Cayley graphs.

## Main declarations

* `Finsupp.lpNormExpr`, `Finsupp.lpNormExpr_def`, `Finsupp.lpNormExpr_nonneg`,
  `Finsupp.lpNormExpr_zero`, `Finsupp.lpNormExpr_eq_sum_superset`: finitely supported `ℓ^p`
  expression and its foundational API.
* `SimpleGraph.l1GradNorm`, `SimpleGraph.l1GradNorm_indicator`,
  `SimpleGraph.l1GradNorm_eq_integral_edgeBoundarySet`: undirected discrete `ℓ¹` gradient
  seminorm, indicator specialization, and discrete coarea formula on locally finite simple graphs.
* `SimpleGraph.lpNormExpr_le_l1GradNorm_of_isoperimetric`: discrete `ℓ^p` Sobolev inequality from
  `1/p`-isoperimetry (Woess 2000, Proposition 4.3).
* `Group.l1GradNorm_mulCayley_eq_sum`: generator decomposition of the discrete `ℓ¹` gradient on
  `SimpleGraph.mulCayley`.
* `Group.card_le_two_mul_radius_mul_edgeBoundary_mulCayley`,
  `Group.hasDimIsop_mulCayley_of_wordGrowth_lower`: Coulhon–Saloff-Coste volume-growth
  isoperimetric lower bound and its polynomial-growth specialization on `SimpleGraph.mulCayley`
  (Coulhon & Saloff-Coste 1993, Théorème 1).

## Source correspondence

* T. Coulhon and L. Saloff-Coste, *Isopérimétrie pour les groupes et les variétés*, Rev. Mat.
  Iberoam. 9(2) (1993), 293–314, Théorème 1.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Mathematics 138
  (2000), Proposition 4.3.
-/

public section

open scoped BigOperators Pointwise

namespace Finsupp

section LpNormExpr

variable {V : Type*}

/-- Finitely supported `ℓ^p` norm expression `(∑_{x ∈ supp(f)} |f x| ^ p) ^ (1 / p)`. -/
noncomputable def lpNormExpr (f : V →₀ ℝ) (p : ℝ) : ℝ :=
  (∑ x ∈ f.support, |f x| ^ p) ^ (1 / p)

/-- Unfolding equation for `Finsupp.lpNormExpr`. -/
theorem lpNormExpr_def (f : V →₀ ℝ) (p : ℝ) :
    f.lpNormExpr p = (∑ x ∈ f.support, |f x| ^ p) ^ (1 / p) := by
  rfl

theorem lpNormExpr_nonneg (f : V →₀ ℝ) (p : ℝ) : 0 ≤ f.lpNormExpr p :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

@[simp]
theorem lpNormExpr_zero {p : ℝ} (hp : 0 < p) : (0 : V →₀ ℝ).lpNormExpr p = 0 := by
  have hne : (1 / p : ℝ) ≠ 0 := one_div_ne_zero hp.ne'
  rw [lpNormExpr_def, Finsupp.support_zero, Finset.sum_empty, Real.zero_rpow hne]

theorem lpNormExpr_eq_sum_superset {p : ℝ} (hp : 0 < p) {f : V →₀ ℝ} {S : Finset V}
    (hS : f.support ⊆ S) :
    f.lpNormExpr p = (∑ x ∈ S, |f x| ^ p) ^ (1 / p) := by
  rw [lpNormExpr_def]
  congr 1
  refine Finset.sum_subset hS fun x _ hx ↦ ?_
  have hfx : f x = 0 := Finsupp.notMem_support_iff.mp hx
  rw [hfx, abs_zero, Real.zero_rpow hp.ne']

end LpNormExpr

end Finsupp

namespace SimpleGraph

section DiscreteGradient

variable {V : Type*}

/-- Undirected oscillation `|f u - f v|` of `f : V → ℝ` across an unordered pair `e : Sym2 V`. -/
private def edgeOsc (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ |f u - f v|, fun u v ↦ abs_sub_comm (f u) (f v)⟩

private theorem edgeOsc_def (f : V → ℝ) (e : Sym2 V) :
    edgeOsc f e =
      Sym2.lift ⟨fun u v ↦ |f u - f v|, fun u v ↦ abs_sub_comm (f u) (f v)⟩ e := by
  rfl

@[simp]
private theorem edgeOsc_mk (f : V → ℝ) (u v : V) : edgeOsc f s(u, v) = |f u - f v| := by rfl

private theorem edgeOsc_nonneg (f : V → ℝ) (e : Sym2 V) : 0 ≤ edgeOsc f e := by
  induction e using Sym2.ind with
  | _ u v => exact abs_nonneg _

/-- Undirected discrete `ℓ¹` gradient seminorm `∑_{e ∈ E(X)} |f u - f v|` of `f : V →₀ ℝ` on a
simple graph `X`, counting each undirected edge once. -/
noncomputable def l1GradNorm (X : SimpleGraph V) (f : V →₀ ℝ) : ℝ :=
  ∑' e : X.edgeSet, edgeOsc f (e : Sym2 V)

/-- Unfolding equation for `SimpleGraph.l1GradNorm`. -/
theorem l1GradNorm_def (X : SimpleGraph V) (f : V →₀ ℝ) :
    X.l1GradNorm f =
      ∑' e : X.edgeSet,
        Sym2.lift ⟨fun u v ↦ |f u - f v|, fun u v ↦ abs_sub_comm (f u) (f v)⟩
          (e : Sym2 V) := by
  rfl

private theorem l1GradNorm_eq_tsum_edgeOsc (X : SimpleGraph V) (f : V →₀ ℝ) :
    X.l1GradNorm f = ∑' e : X.edgeSet, edgeOsc f (e : Sym2 V) := by
  rfl

theorem l1GradNorm_nonneg (X : SimpleGraph V) (f : V →₀ ℝ) : 0 ≤ X.l1GradNorm f :=
  tsum_nonneg fun e ↦ edgeOsc_nonneg f e

@[simp]
theorem l1GradNorm_zero (X : SimpleGraph V) : X.l1GradNorm 0 = 0 := by
  have hzero : (fun e : X.edgeSet ↦ edgeOsc (0 : V →₀ ℝ) (e : Sym2 V)) = fun _ ↦ 0 := by
    ext ⟨e, _⟩
    induction e using Sym2.ind with
    | _ u v => simp
  rw [l1GradNorm_eq_tsum_edgeOsc, hzero, tsum_zero]

private theorem finite_support_edgeOsc (X : SimpleGraph V) [X.LocallyFinite] (f : V →₀ ℝ) :
    (Function.support fun e : X.edgeSet ↦ edgeOsc f (e : Sym2 V)).Finite := by
  let E₀ : Set (Sym2 V) :=
    ⋃ u ∈ (f.support : Set V), (fun v ↦ s(u, v)) '' (X.neighborSet u)
  have hE₀ : E₀.Finite :=
    f.support.finite_toSet.biUnion fun u _ ↦ (Set.toFinite (X.neighborSet u)).image _
  have hsub : (Subtype.val '' (Function.support fun e : X.edgeSet ↦ edgeOsc f (e : Sym2 V))) ⊆
      E₀ := by
    rintro e ⟨⟨e', he'⟩, hne, rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have hadj : X.Adj u v := X.mem_edgeSet.mp he'
      have hne' : f u ≠ 0 ∨ f v ≠ 0 := by
        by_contra! h
        apply hne
        simp [h.1, h.2]
      rcases hne' with hu | hv
      · exact Set.mem_biUnion (Finsupp.mem_support_iff.mpr hu) ⟨v, hadj, rfl⟩
      · exact Set.mem_biUnion (Finsupp.mem_support_iff.mpr hv) ⟨u, hadj.symm, Sym2.eq_swap⟩
  exact (hE₀.subset hsub).of_finite_image Subtype.val_injective.injOn

private theorem summable_edgeOsc (X : SimpleGraph V) [X.LocallyFinite] (f : V →₀ ℝ) :
    Summable (fun e : X.edgeSet ↦ edgeOsc f (e : Sym2 V)) := by
  classical
  refine summable_of_ne_finset_zero (s := (finite_support_edgeOsc X f).toFinset) fun e he ↦ ?_
  simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at he
  exact he

theorem l1GradNorm_abs_le (X : SimpleGraph V) [X.LocallyFinite] (f : V →₀ ℝ) :
    X.l1GradNorm (f.mapRange abs abs_zero) ≤ X.l1GradNorm f := by
  refine (summable_edgeOsc X _).tsum_le_tsum ?_ (summable_edgeOsc X f)
  rintro ⟨e, _⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeOsc_mk, Finsupp.mapRange_apply]
    exact abs_abs_sub_abs_le_abs_sub (f u) (f v)

/-- For a finite vertex set `F` and scalar `c`, the discrete `ℓ¹` gradient of `c • 1_F` equals
`|c|` times the cardinality of the edge boundary `∂_X F`. -/
theorem l1GradNorm_indicator (X : SimpleGraph V) [X.LocallyFinite] (F : Finset V) (c : ℝ) :
    X.l1GradNorm (∑ x ∈ F, Finsupp.single x c) =
      |c| * ((X.edgeBoundarySet (F : Set V)).ncard : ℝ) := by
  classical
  let indF : V →₀ ℝ := ∑ x ∈ F, Finsupp.single x c
  have hindF : ∀ u : V, indF u = if u ∈ F then c else 0 := by
    intro u
    change (∑ x ∈ F, Finsupp.single x c) u = _
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
      by_cases hu : u = a
      · subst hu; simp [ha]
      · simp [hu, Ne.symm hu]
  have hterm : ∀ e : X.edgeSet,
      edgeOsc indF (e : Sym2 V) =
        if (e : Sym2 V) ∈ X.edgeBoundarySet (F : Set V) then |c| else 0 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : X.Adj u v := X.mem_edgeSet.mp he
      rw [edgeOsc_mk, hindF u, hindF v, X.mem_edgeBoundarySet_mk (F : Set V) u v]
      by_cases hu : u ∈ F <;> by_cases hv : v ∈ F <;> simp [hadj, hu, hv]
  have hfinB : (X.edgeBoundarySet (F : Set V)).Finite :=
    X.finite_edgeBoundarySet_of_finite F.finite_toSet
  let B' : Set X.edgeSet := {e : X.edgeSet | (e : Sym2 V) ∈ X.edgeBoundarySet (F : Set V)}
  have hbij : Set.BijOn (Subtype.val : X.edgeSet → Sym2 V) B' (X.edgeBoundarySet (F : Set V)) :=
    ⟨fun _ he ↦ he, Subtype.val_injective.injOn, fun e he ↦
      ⟨⟨e, (X.mem_edgeBoundarySet _ _).mp he |>.1⟩, he, rfl⟩⟩
  have hsub_img : Subtype.val '' B' ⊆ X.edgeBoundarySet (F : Set V) := hbij.mapsTo.image_subset
  have hfinB' : B'.Finite := (hfinB.subset hsub_img).of_finite_image Subtype.val_injective.injOn
  rw [l1GradNorm_eq_tsum_edgeOsc, tsum_congr hterm, tsum_eq_sum (s := hfinB'.toFinset)]
  · have hsum : (∑ e ∈ hfinB'.toFinset,
        if (e : Sym2 V) ∈ X.edgeBoundarySet (F : Set V) then |c| else 0) =
        (hfinB'.toFinset.card : ℝ) * |c| := by
      have hcongr : ∀ e ∈ hfinB'.toFinset,
          (if (e : Sym2 V) ∈ X.edgeBoundarySet (F : Set V) then |c| else 0) = |c| := by
        intro e he
        have he' : (e : Sym2 V) ∈ X.edgeBoundarySet (F : Set V) :=
          (Set.Finite.mem_toFinset hfinB').mp he
        simp [he']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_comm]
    congr 2
    rw [← Set.ncard_coe_finset, hfinB'.coe_toFinset, hbij.ncard_eq]
  · intro e he
    have he' : (e : Sym2 V) ∉ X.edgeBoundarySet (F : Set V) := fun h ↦
      he ((Set.Finite.mem_toFinset hfinB').mpr h)
    simp [he']

private theorem integral_cross_interval {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ M) :
    ∫ t in (0 : ℝ)..M, (if a ≤ t ∧ t < b then (1 : ℝ) else 0) = b - a := by
  have h0M : (0 : ℝ) ≤ M := ha.trans (hab.trans hbM)
  have heq : (fun t : ℝ ↦ if a ≤ t ∧ t < b then (1 : ℝ) else 0) =
      Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℝ)) := by
    ext t; simp [Set.indicator, Set.mem_Ico]
  rw [heq, intervalIntegral.integral_of_le h0M,
    MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
    MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply measurableSet_Ico]
  have hdiff1 : MeasureTheory.volume ((Set.Ico a b ∩ Set.Ioc 0 M) \ Set.Ico a b) = 0 := by
    rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, MeasureTheory.measure_empty]
  have hdiff2 : MeasureTheory.volume (Set.Ico a b \ (Set.Ico a b ∩ Set.Ioc 0 M)) = 0 := by
    have hsub : Set.Ico a b \ (Set.Ico a b ∩ Set.Ioc 0 M) ⊆ ({0} : Set ℝ) := by
      intro t ⟨ht, hnot⟩
      by_contra ht0
      apply hnot
      exact ⟨ht, lt_of_le_of_ne (ha.trans ht.1) (Ne.symm ht0), ht.2.le.trans hbM⟩
    exact MeasureTheory.measure_mono_null hsub (by simp)
  have hinter := MeasureTheory.measure_congr (MeasureTheory.ae_eq_set.mpr ⟨hdiff1, hdiff2⟩)
  rw [hinter, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one]

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk iht =>
    have hk_int := hg k (Finset.mem_insert_self k t)
    have ht_int := iht fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hk] using hk_int.add ht_int

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hj_int := hg j (Finset.mem_insert_self j s)
    have hs_int := intervalIntegrable_finset_sum s g fun i hi ↦
      hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hj_int hs_int,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- **Discrete Coarea Formula**: for any locally finite graph `X`, non-negative finitely supported
`f : V →₀ ℝ`, and upper bound `M ≥ 0` with `∀ x, f x ≤ M`, the discrete `ℓ¹` gradient equals
`∫ t in 0..M, |∂_X {x | t < f x}|`. -/
theorem l1GradNorm_eq_integral_edgeBoundarySet (X : SimpleGraph V) [X.LocallyFinite]
    {f : V →₀ ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) {M : ℝ} (hM0 : 0 ≤ M) (hfM : ∀ x, f x ≤ M) :
    X.l1GradNorm f =
      ∫ t in (0 : ℝ)..M, ((X.edgeBoundarySet {x : V | t < f x}).ncard : ℝ) := by
  classical
  let E_act : Set X.edgeSet := {e : X.edgeSet | ∃ u ∈ f.support, u ∈ (e : Sym2 V)}
  have hE_fin : E_act.Finite := by
    let E₀ : Set (Sym2 V) :=
      ⋃ u ∈ (f.support : Set V), (fun v ↦ s(u, v)) '' (X.neighborSet u)
    have hE₀ : E₀.Finite :=
      f.support.finite_toSet.biUnion fun u _ ↦ (Set.toFinite (X.neighborSet u)).image _
    have hsub : Subtype.val '' E_act ⊆ E₀ := by
      rintro _ ⟨⟨e, he⟩, ⟨u, hu, hue⟩, rfl⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : X.Adj x y := X.mem_edgeSet.mp he
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact Set.mem_biUnion hu ⟨y, hadj, rfl⟩
        · exact Set.mem_biUnion hu ⟨x, hadj.symm, Sym2.eq_swap⟩
    exact (hE₀.subset hsub).of_finite_image Subtype.val_injective.injOn
  let F_act : Finset X.edgeSet := hE_fin.toFinset
  have hlhs : X.l1GradNorm f = ∑ e ∈ F_act, edgeOsc f (e : Sym2 V) := by
    rw [l1GradNorm_eq_tsum_edgeOsc, tsum_eq_sum]
    intro ⟨e, he⟩ hnot
    simp only [F_act, Set.Finite.mem_toFinset, E_act, Set.mem_ofPred_eq, not_exists, not_and]
      at hnot
    induction e using Sym2.ind with
    | _ u v =>
      have hu : f u = 0 := by
        by_contra h
        exact hnot u (Finsupp.mem_support_iff.mpr h) (Sym2.mem_mk_left u v)
      have hv : f v = 0 := by
        by_contra h
        exact hnot v (Finsupp.mem_support_iff.mpr h) (Sym2.mem_mk_right u v)
      simp [hu, hv]
  have hedge_int : ∀ e : X.edgeSet,
      IntervalIntegrable
        (fun t : ℝ ↦ if (e : Sym2 V) ∈ X.edgeBoundarySet {x : V | t < f x} then (1 : ℝ) else 0)
        MeasureTheory.volume 0 M ∧
      (∫ t in (0 : ℝ)..M,
        if (e : Sym2 V) ∈ X.edgeBoundarySet {x : V | t < f x} then (1 : ℝ) else 0) =
        edgeOsc f (e : Sym2 V) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : X.Adj u v := X.mem_edgeSet.mp he
      wlog huv : f u ≤ f v generalizing u v
      · obtain ⟨hint, hval⟩ := this v u (X.mem_edgeSet.mpr hadj.symm) hadj.symm (le_of_not_ge huv)
        have hswap : (s(v, u) : Sym2 V) = s(u, v) := Sym2.eq_swap
        simp only [hswap] at hint hval
        exact ⟨hint, by simpa [edgeOsc_mk, abs_sub_comm] using hval⟩
      have hiff : ∀ t : ℝ,
          (s(u, v) ∈ X.edgeBoundarySet {x : V | t < f x}) ↔ (f u ≤ t ∧ t < f v) := by
        intro t
        rw [X.mem_edgeBoundarySet_mk]
        simp only [hadj, true_and, Set.mem_ofPred_eq, not_lt]
        constructor
        · rintro (⟨htu, htv⟩ | ⟨htv, htu⟩)
          · exact absurd (htu.trans_le (huv.trans htv)) (lt_irrefl t)
          · exact ⟨htu, htv⟩
        · rintro ⟨htu, htv⟩
          exact Or.inr ⟨htv, htu⟩
      simp_rw [hiff]
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ if f u ≤ t ∧ t < f v then (1 : ℝ) else 0) MeasureTheory.volume 0 M := by
        have heq : (fun t : ℝ ↦ if f u ≤ t ∧ t < f v then (1 : ℝ) else 0) =
            Set.indicator (Set.Ico (f u) (f v)) (fun _ ↦ (1 : ℝ)) := by
          ext t; simp [Set.indicator, Set.mem_Ico]
        rw [heq]
        obtain ⟨h1, h2⟩ := intervalIntegrable_const (μ := MeasureTheory.volume)
          (a := (0 : ℝ)) (b := M) (c := (1 : ℝ))
        exact ⟨h1.indicator measurableSet_Ico, h2.indicator measurableSet_Ico⟩
      refine ⟨hint, ?_⟩
      rw [integral_cross_interval (hf_nonneg u) huv (hfM v), edgeOsc_mk,
        abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
  have hncard : ∀ t ∈ Set.Ioc (0 : ℝ) M,
      ((X.edgeBoundarySet {x : V | t < f x}).ncard : ℝ) =
        ∑ e ∈ F_act,
          if (e : Sym2 V) ∈ X.edgeBoundarySet {x : V | t < f x} then (1 : ℝ) else 0 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    let A_t : Set V := {x : V | t < f x}
    have hA_sub : A_t ⊆ f.support := fun x hx ↦
      Finsupp.mem_support_iff.mpr (ne_of_gt (ht0.trans hx))
    let B_t : Finset X.edgeSet :=
      F_act.filter fun e ↦ (e : Sym2 V) ∈ X.edgeBoundarySet A_t
    have hbij : Set.BijOn (Subtype.val : X.edgeSet → Sym2 V) (B_t : Set X.edgeSet)
        (X.edgeBoundarySet A_t) := by
      refine ⟨fun e he ↦ (Finset.mem_filter.mp he).2, Subtype.val_injective.injOn, ?_⟩
      intro e he
      obtain ⟨heX, _⟩ := (X.mem_edgeBoundarySet A_t e).mp he
      have he_act : (⟨e, heX⟩ : X.edgeSet) ∈ F_act := by
        simp only [F_act, Set.Finite.mem_toFinset, E_act, Set.mem_ofPred_eq]
        induction e using Sym2.ind with
        | _ u v =>
          rcases (X.mem_edgeBoundarySet_mk A_t u v).mp he |>.2 with ⟨hu, _⟩ | ⟨hv, _⟩
          · exact ⟨u, hA_sub hu, Sym2.mem_mk_left u v⟩
          · exact ⟨v, hA_sub hv, Sym2.mem_mk_right u v⟩
      exact ⟨⟨e, heX⟩, Finset.mem_filter.mpr ⟨he_act, he⟩, rfl⟩
    have hcard_eq : (X.edgeBoundarySet A_t).ncard = B_t.card := by
      rw [← hbij.ncard_eq, Set.ncard_coe_finset]
    change ((X.edgeBoundarySet A_t).ncard : ℝ) = _
    rw [hcard_eq, ← Finset.sum_boole]
  rw [hlhs, intervalIntegral.integral_of_le hM0]
  have hcongr : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 M))
      (fun t : ℝ ↦ ((X.edgeBoundarySet {x : V | t < f x}).ncard : ℝ)) =
      MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc 0 M))
        (fun t : ℝ ↦ ∑ e ∈ F_act,
          if (e : Sym2 V) ∈ X.edgeBoundarySet {x : V | t < f x} then (1 : ℝ) else 0) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hncard
  rw [hcongr, ← intervalIntegral.integral_of_le hM0,
    intervalIntegral_finset_sum F_act _ fun e _ ↦ (hedge_int e).1]
  exact (Finset.sum_congr rfl fun e _ ↦ (hedge_int e).2).symm

/-- **Woess's Discrete Sobolev Inequality** (Woess 2000, Proposition 4.3): if `p ≥ 1`, `K ≥ 0`,
and every finite nonempty vertex subset `F` satisfies `K * |F| ^ (1 / p) ≤ |∂_X F|`, then
`K * f.lpNormExpr p ≤ X.l1GradNorm f` for every finitely supported `f : V →₀ ℝ`. -/
theorem lpNormExpr_le_l1GradNorm_of_isoperimetric (X : SimpleGraph V) [X.LocallyFinite]
    {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (hisop : ∀ F : Finset V, F.Nonempty →
      K * (F.card : ℝ) ^ (1 / p) ≤ ((X.edgeBoundarySet (F : Set V)).ncard : ℝ))
    (f : V →₀ ℝ) :
    K * f.lpNormExpr p ≤ X.l1GradNorm f := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  suffices hnn : ∀ (n : ℕ) (g : V →₀ ℝ), (∀ x, 0 ≤ g x) → g.support.card = n →
      K * g.lpNormExpr p ≤ X.l1GradNorm g by
    let g := f.mapRange abs abs_zero
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ abs_nonneg (f x)
    have hlp : g.lpNormExpr p = f.lpNormExpr p := by
      have hsupp : g.support = f.support := by
        ext x; simp [g, Finsupp.mem_support_iff]
      simp [Finsupp.lpNormExpr_def, hsupp, g]
    exact (hlp ▸ hnn g.support.card g hg_nn rfl).trans (l1GradNorm_abs_le X f)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hg_nn hcard
    by_cases hne : g.support.Nonempty
    · let S : Finset V := g.support
      obtain ⟨x₀, hx₀S, hmin⟩ := S.exists_min_image g hne
      let m : ℝ := g x₀
      have hm_pos : 0 < m := lt_of_le_of_ne (hg_nn x₀)
        (Ne.symm (Finsupp.mem_support_iff.mp hx₀S))
      let indS : V →₀ ℝ := ∑ x ∈ S, Finsupp.single x m
      have hindS_apply : ∀ x, indS x = if x ∈ S then m else 0 := by
        intro x
        change (∑ y ∈ S, Finsupp.single y m) x = _
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
          by_cases hx : x = a
          · subst hx; simp [ha]
          · simp [hx, Ne.symm hx]
      let h : V →₀ ℝ := g - indS
      have hh_apply : ∀ x, h x = if x ∈ S then g x - m else 0 := by
        intro x
        rw [Finsupp.coe_sub, Pi.sub_apply, hindS_apply]
        by_cases hx : x ∈ S
        · simp [hx]
        · have hgx : g x = 0 := Finsupp.notMem_support_iff.mp hx
          simp [hx, hgx]
      have hh_nn : ∀ x, 0 ≤ h x := by
        intro x
        rw [hh_apply]
        split_ifs with hx
        · exact sub_nonneg.mpr (hmin x hx)
        · exact le_rfl
      have hh_supp_sub : h.support ⊆ S.erase x₀ := by
        intro x hx
        have hx0 : h x ≠ 0 := Finsupp.mem_support_iff.mp hx
        rw [hh_apply] at hx0
        by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte] at hx0
          refine Finset.mem_erase.mpr ⟨?_, hxS⟩
          rintro rfl
          exact hx0 (sub_self m)
        · simp [hxS] at hx0
      have hh_card_lt : h.support.card < n := by
        rw [← hcard]
        exact (Finset.card_le_card hh_supp_sub).trans_lt (Finset.card_erase_lt_of_mem hx₀S)
      have hedge_split : ∀ u v : V,
          |indS u - indS v| + |h u - h v| = |g u - g v| := by
        intro u v
        rw [hindS_apply u, hindS_apply v, hh_apply u, hh_apply v]
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp [hu, hv]
        · have hgv : g v = 0 := Finsupp.notMem_support_iff.mp hv
          have hgu : m ≤ g u := hmin u hu
          simp only [hu, hv, ↓reduceIte, hgv, sub_zero]
          rw [abs_of_pos hm_pos, abs_of_nonneg (sub_nonneg.mpr hgu), abs_of_nonneg (hg_nn u)]
          ring
        · have hgu : g u = 0 := Finsupp.notMem_support_iff.mp hu
          have hgv : m ≤ g v := hmin v hv
          simp only [hu, hv, ↓reduceIte, hgu, zero_sub, abs_neg]
          rw [abs_of_pos hm_pos, abs_of_nonneg (sub_nonneg.mpr hgv), abs_of_nonneg (hg_nn v)]
          ring
        · have hgu : g u = 0 := Finsupp.notMem_support_iff.mp hu
          have hgv : g v = 0 := Finsupp.notMem_support_iff.mp hv
          simp [hu, hv, hgu, hgv]
      have hgrad_split : X.l1GradNorm g = X.l1GradNorm indS + X.l1GradNorm h := by
        rw [l1GradNorm_eq_tsum_edgeOsc, l1GradNorm_eq_tsum_edgeOsc, l1GradNorm_eq_tsum_edgeOsc,
          ← (summable_edgeOsc X indS).tsum_add (summable_edgeOsc X h)]
        refine tsum_congr fun ⟨e, _⟩ ↦ ?_
        induction e using Sym2.ind with
        | _ u v => exact (hedge_split u v).symm
      have hind_grad : m * (K * (S.card : ℝ) ^ (1 / p)) ≤ X.l1GradNorm indS := by
        rw [show indS = ∑ x ∈ S, Finsupp.single x m from rfl, l1GradNorm_indicator,
          abs_of_pos hm_pos]
        exact mul_le_mul_of_nonneg_left (hisop S hne) hm_pos.le
      have hind_lp : indS.lpNormExpr p = m * (S.card : ℝ) ^ (1 / p) := by
        rw [Finsupp.lpNormExpr_eq_sum_superset hp0 (S := S)]
        · have hsum : (∑ x ∈ S, |indS x| ^ p) = (S.card : ℝ) * m ^ p := by
            have hcongr : ∀ x ∈ S, |indS x| ^ p = m ^ p := fun x hx ↦ by
              simp [hindS_apply x, hx, abs_of_pos hm_pos]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hsum, Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hm_pos.le _),
            ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one, mul_comm]
        · intro x hx
          by_contra hxS
          apply Finsupp.mem_support_iff.mp hx
          simp [hindS_apply x, hxS]
      have hmink : g.lpNormExpr p ≤ indS.lpNormExpr p + h.lpNormExpr p := by
        have hsub_ind : indS.support ⊆ S := fun x hx ↦ by
          by_contra hxS
          exact Finsupp.mem_support_iff.mp hx (by simp [hindS_apply x, hxS])
        have hsub_h : h.support ⊆ S := hh_supp_sub.trans (Finset.erase_subset x₀ S)
        rw [Finsupp.lpNormExpr_eq_sum_superset hp0 subset_rfl,
          Finsupp.lpNormExpr_eq_sum_superset hp0 hsub_ind,
          Finsupp.lpNormExpr_eq_sum_superset hp0 hsub_h]
        have hadd : ∀ x ∈ S, |g x| ^ p = (|indS x| + |h x|) ^ p := by
          intro x hx
          have h1 : |indS x| = m := by
            simp only [hindS_apply x, hx, ↓reduceIte]
            exact abs_of_pos hm_pos
          have h2 : |h x| = g x - m := by
            simp only [hh_apply x, hx, ↓reduceIte]
            exact abs_of_nonneg (sub_nonneg.mpr (hmin x hx))
          rw [h1, h2, abs_of_nonneg (hg_nn x), add_sub_cancel]
        rw [Finset.sum_congr rfl hadd]
        exact Real.Lp_add_le_of_nonneg S hp (fun x _ ↦ abs_nonneg _) (fun x _ ↦ abs_nonneg _)
      have hih := ih h.support.card hh_card_lt h hh_nn rfl
      calc K * g.lpNormExpr p
          ≤ K * (indS.lpNormExpr p + h.lpNormExpr p) :=
            mul_le_mul_of_nonneg_left hmink hK
        _ = m * (K * (S.card : ℝ) ^ (1 / p)) + K * h.lpNormExpr p := by
            rw [hind_lp]; ring
        _ ≤ X.l1GradNorm indS + X.l1GradNorm h := add_le_add hind_grad hih
        _ = X.l1GradNorm g := hgrad_split.symm
    · have hg0 : g = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
      subst hg0
      simp [Finsupp.lpNormExpr_zero hp0]

end DiscreteGradient

end SimpleGraph

namespace Group

section CayleyGraph

variable {G : Type*} [Group G]

/-- Symmetric-set adjacency characterization in `SimpleGraph.mulCayley`. -/
private theorem mulCayley_adj_of_symm {S : Set G} (hS : S⁻¹ = S) {x y : G} :
    (SimpleGraph.mulCayley S).Adj x y ↔ x ≠ y ∧ x⁻¹ * y ∈ S := by
  rw [SimpleGraph.mulCayley_adj]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ Or.inl h⟩
  rintro (h | h)
  · exact h
  · have h' : (y⁻¹ * x)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr h
    simpa [hS] using h'

/-- Generator decomposition of the undirected discrete `ℓ¹` gradient on
`SimpleGraph.mulCayley (S : Set G)` for a finite symmetric set `S`:
`‖∇ f‖₁ = (1/2) * ∑_{s ∈ S \ {1}} ∑_x |f(x * s) - f x|`. -/
theorem l1GradNorm_mulCayley_eq_sum [DecidableEq G] {S : Finset G}
    (hS : (S : Set G)⁻¹ = (S : Set G)) (f : G →₀ ℝ) :
    (SimpleGraph.mulCayley (S : Set G)).l1GradNorm f =
      (1 / 2 : ℝ) * ∑ s ∈ S.erase 1, ∑' x : G, |f (x * s) - f x| := by
  classical
  let _ := SimpleGraph.locallyFiniteMulCayley S.finite_toSet
  let X := SimpleGraph.mulCayley (S : Set G)
  let S₁ := S.erase 1
  let A₀ : Finset G := f.support ∪ f.support.biUnion (fun y ↦ S₁.image (fun s ↦ y * s⁻¹))
  have hsum_x_eq : ∀ s ∈ S₁,
      (∑' x : G, |f (x * s) - f x|) = ∑ x ∈ A₀, |f (x * s) - f x| := by
    intro s hs
    refine tsum_eq_sum fun x hx ↦ ?_
    have hx1 : x ∉ f.support := fun h ↦ hx (Finset.mem_union_left _ h)
    have hx2 : x * s ∉ f.support := by
      intro h
      apply hx (Finset.mem_union_right _ _)
      exact Finset.mem_biUnion.mpr ⟨x * s, h, Finset.mem_image.mpr ⟨s, hs, by group⟩⟩
    simp [Finsupp.notMem_support_iff.mp hx1, Finsupp.notMem_support_iff.mp hx2]
  let P : Finset (G × G) := A₀.biUnion fun x ↦ S₁.image fun s ↦ (x, x * s)
  have hrhs : (∑ s ∈ S₁, ∑' x : G, |f (x * s) - f x|) =
      ∑ p ∈ P, |f p.2 - f p.1| := by
    rw [Finset.sum_congr rfl hsum_x_eq, Finset.sum_comm]
    have hrow : ∀ x ∈ A₀, (∑ s ∈ S₁, |f (x * s) - f x|) =
        ∑ p ∈ S₁.image (fun s ↦ (x, x * s)), |f p.2 - f p.1| := by
      intro x _
      rw [Finset.sum_image]
      intro s₁ _ s₂ _ heq
      exact mul_left_cancel (Prod.mk.inj heq).2
    rw [Finset.sum_congr rfl hrow, Finset.sum_biUnion]
    intro x₁ _ x₂ _ hne
    change Disjoint (S₁.image fun s ↦ (x₁, x₁ * s)) (S₁.image fun s ↦ (x₂, x₂ * s))
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨s₁, _, hp₁'⟩ := Finset.mem_image.mp hp₁
    obtain ⟨s₂, _, hp₂'⟩ := Finset.mem_image.mp hp₂
    exact hne ((Prod.mk.inj (hp₁'.trans hp₂'.symm)).1)
  have hsym_mem : ∀ {s : G}, s ∈ S₁ → s⁻¹ ∈ S₁ := by
    intro s hs
    obtain ⟨hs1, hsS⟩ := Finset.mem_erase.mp hs
    refine Finset.mem_erase.mpr ⟨inv_ne_one.mpr hs1, ?_⟩
    have hinv : s⁻¹ ∈ (S : Set G)⁻¹ := Set.inv_mem_inv.mpr hsS
    simpa [hS] using hinv
  have hpair_adj : ∀ {p : G × G}, p ∈ P → s(p.1, p.2) ∈ X.edgeSet := by
    intro p hp
    obtain ⟨x, _, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
    rw [X.mem_edgeSet, mulCayley_adj_of_symm hS]
    refine ⟨?_, by simpa using (Finset.mem_erase.mp hs).2⟩
    intro heq
    dsimp only at heq
    have hs1 : 1 = s := mul_left_cancel ((mul_one x).trans heq)
    exact (Finset.mem_erase.mp hs).1 hs1.symm
  let E_fin : Finset X.edgeSet := P.attach.image fun q ↦ ⟨s(q.1.1, q.1.2), hpair_adj q.2⟩
  have hosc_mk : ∀ (u v : G),
      Sym2.lift ⟨fun a b ↦ |f a - f b|, fun a b ↦ abs_sub_comm (f a) (f b)⟩ s(u, v) =
        |f u - f v| := fun _ _ ↦ rfl
  have hlhs : X.l1GradNorm f = ∑ e ∈ E_fin,
      Sym2.lift ⟨fun a b ↦ |f a - f b|, fun a b ↦ abs_sub_comm (f a) (f b)⟩ (e : Sym2 G) := by
    rw [SimpleGraph.l1GradNorm_def, tsum_eq_sum]
    rintro ⟨e, he⟩ hnot
    induction e using Sym2.ind with
    | _ u v =>
      by_contra hosc
      simp only [hosc_mk] at hosc
      have hadj : u ≠ v ∧ u⁻¹ * v ∈ (S : Set G) :=
        (mulCayley_adj_of_symm hS).mp (X.mem_edgeSet.mp he)
      have hs1 : u⁻¹ * v ∈ S₁ := Finset.mem_erase.mpr
        ⟨fun h1 ↦ hadj.1 (inv_mul_eq_one.mp h1), hadj.2⟩
      have huA₀ : u ∈ A₀ := by
        by_cases hu : u ∈ f.support
        · exact Finset.mem_union_left _ hu
        · have hv : v ∈ f.support := by
            by_contra hv
            exact hosc (by simp [Finsupp.notMem_support_iff.mp hu,
              Finsupp.notMem_support_iff.mp hv])
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩)
          exact Finset.mem_image.mpr ⟨u⁻¹ * v, hs1, by group⟩
      have hpP : (u, v) ∈ P := Finset.mem_biUnion.mpr ⟨u, huA₀,
        Finset.mem_image.mpr ⟨u⁻¹ * v, hs1, by simp⟩⟩
      apply hnot
      exact Finset.mem_image.mpr ⟨⟨(u, v), hpP⟩, Finset.mem_attach _ _, rfl⟩
  have hP_symm : ∀ {u v : G}, (u, v) ∈ P → |f u - f v| ≠ 0 → (v, u) ∈ P := by
    intro u v hp hosc
    obtain ⟨x, _, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨s, hs, hpair⟩ := Finset.mem_image.mp hp'
    obtain ⟨hx_eq, hv_eq⟩ := Prod.mk.inj hpair
    subst hx_eq hv_eq
    have hsinv : s⁻¹ ∈ S₁ := hsym_mem hs
    have hvA₀ : x * s ∈ A₀ := by
      by_cases hv : x * s ∈ f.support
      · exact Finset.mem_union_left _ hv
      · have hu : x ∈ f.support := by
          by_contra hu
          apply hosc
          simp [Finsupp.notMem_support_iff.mp hu, Finsupp.notMem_support_iff.mp hv]
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hu, ?_⟩)
        exact Finset.mem_image.mpr ⟨s⁻¹, hsinv, by group⟩
    exact Finset.mem_biUnion.mpr ⟨x * s, hvA₀, Finset.mem_image.mpr ⟨s⁻¹, hsinv, by group⟩⟩
  let osc : Sym2 G → ℝ :=
    Sym2.lift ⟨fun a b ↦ |f a - f b|, fun a b ↦ abs_sub_comm (f a) (f b)⟩
  let PPos : Finset (G × G) := P.filter fun p ↦ osc s(p.1, p.2) ≠ 0
  let EPos : Finset X.edgeSet := E_fin.filter fun e : X.edgeSet ↦ osc (e : Sym2 G) ≠ 0
  have hrhs' : (∑ p ∈ P, |f p.2 - f p.1|) = ∑ p ∈ PPos, |f p.2 - f p.1| := by
    rw [Finset.sum_filter_of_ne]
    intro p _ hne
    change |f p.1 - f p.2| ≠ 0
    rwa [abs_sub_comm]
  have hlhs' : (∑ e ∈ E_fin, osc (e : Sym2 G)) = ∑ e ∈ EPos, osc (e : Sym2 G) := by
    rw [Finset.sum_filter_of_ne]
    intro _ _ h; exact h
  have hmap : ∀ p ∈ PPos,
      ∃ he : s(p.1, p.2) ∈ X.edgeSet, (⟨s(p.1, p.2), he⟩ : X.edgeSet) ∈ EPos := by
    intro p hp
    obtain ⟨hpP, hosc⟩ := Finset.mem_filter.mp hp
    refine ⟨hpair_adj hpP, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨⟨p, hpP⟩, Finset.mem_attach _ _, rfl⟩, hosc⟩⟩
  let π : (p : G × G) → p ∈ PPos → X.edgeSet := fun p hp ↦ ⟨s(p.1, p.2), (hmap p hp).1⟩
  have hπ_mem : ∀ p (hp : p ∈ PPos), π p hp ∈ EPos := fun p hp ↦ (hmap p hp).2
  have hfiber : ∀ e ∈ EPos,
      (∑ p ∈ PPos.attach.filter (fun q ↦ π q.1 q.2 = e), |f p.1.2 - f p.1.1|) =
        2 * osc (e : Sym2 G) := by
    intro e he
    obtain ⟨he_fin, hosc⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨p₀, hp₀P⟩, _, heq₀⟩ := Finset.mem_image.mp he_fin
    subst heq₀
    rcases p₀ with ⟨u, v⟩
    have hosc_uv : |f u - f v| ≠ 0 := by simpa [osc] using hosc
    have huvPPos : (u, v) ∈ PPos := Finset.mem_filter.mpr ⟨hp₀P, by simpa [osc] using hosc_uv⟩
    have hvuPPos : (v, u) ∈ PPos := Finset.mem_filter.mpr
      ⟨hP_symm hp₀P hosc_uv, by simpa [osc, abs_sub_comm] using hosc_uv⟩
    have hne_pair : (u, v) ≠ (v, u) := by
      intro h
      have huv_eq : u = v := (Prod.mk.inj h).1
      exact hosc_uv (by simp [huv_eq])
    have hset : PPos.attach.filter
        (fun q ↦ π q.1 q.2 = ⟨s(u, v), hpair_adj hp₀P⟩) =
        {⟨(u, v), huvPPos⟩, ⟨(v, u), hvuPPos⟩} := by
      ext ⟨⟨a, b⟩, hab⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, π, Subtype.mk.injEq,
        Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [hset, Finset.sum_pair (fun h ↦ hne_pair (congrArg Subtype.val h))]
    change |f v - f u| + |f u - f v| = 2 * |f u - f v|
    simp only [abs_sub_comm (f v) (f u)]
    ring
  have hpart : (∑ p ∈ PPos, |f p.2 - f p.1|) =
      ∑ e ∈ EPos, ∑ p ∈ PPos.attach.filter (fun q ↦ π q.1 q.2 = e), |f p.1.2 - f p.1.1| := by
    rw [← Finset.sum_attach PPos, ← Finset.sum_fiberwise_of_maps_to (fun q _ ↦ hπ_mem q.1 q.2)]
  change X.l1GradNorm f = (1 / 2 : ℝ) * ∑ s ∈ S₁, ∑' x : G, |f (x * s) - f x|
  rw [hlhs, hlhs', hrhs, hrhs', hpart, Finset.sum_congr rfl hfiber, ← Finset.mul_sum]
  ring

/-- **Coulhon–Saloff-Coste Volume-Growth Isoperimetric Inequality** (Coulhon & Saloff-Coste 1993,
Théorème 1): for any finite subset `S ⊆ G`, finite subset `F ⊆ G`, and radius `r ≥ 1` satisfying
`2 * F.card ≤ wordGrowth S r`, the undirected edge boundary `∂ F` in `SimpleGraph.mulCayley S`
satisfies `F.card / (2 * r) ≤ |∂ F|`. -/
theorem card_le_two_mul_radius_mul_edgeBoundary_mulCayley (S F : Finset G) {r : ℕ}
    (hr : 1 ≤ r) (hvol : 2 * F.card ≤ wordGrowth S r) :
    (F.card : ℝ) / (2 * (r : ℝ)) ≤
      (((SimpleGraph.mulCayley (S : Set G)).edgeBoundarySet (F : Set G)).ncard : ℝ) := by
  classical
  let _ := SimpleGraph.locallyFiniteMulCayley S.finite_toSet
  let X := SimpleGraph.mulCayley (S : Set G)
  let B := wordBall S r
  have hBcard : B.card = wordGrowth S r := card_wordBall S r
  have hBpos : 0 < B.card := hBcard ▸ wordGrowth_pos S r
  let Bdry : Finset (Sym2 G) :=
    (X.finite_edgeBoundarySet_of_finite F.finite_toSet).toFinset
  have hBdry_card : Bdry.card = (X.edgeBoundarySet (F : Set G)).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hmul : ∀ g₁ g₂ : G,
      (F.filter fun x ↦ x * (g₁ * g₂) ∉ F).card ≤
        (F.filter fun x ↦ x * g₁ ∉ F).card + (F.filter fun y ↦ y * g₂ ∉ F).card := by
    intro g₁ g₂
    have hsub : (F.filter fun x ↦ x * (g₁ * g₂) ∉ F) ⊆
        (F.filter fun x ↦ x * g₁ ∉ F) ∪
          (F.filter fun y ↦ y * g₂ ∉ F).image (· * g₁⁻¹) := by
      intro x hx
      obtain ⟨hxF, hxg⟩ := Finset.mem_filter.mp hx
      by_cases hx₁ : x * g₁ ∈ F
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x * g₁, ?_, by group⟩)
        exact Finset.mem_filter.mpr ⟨hx₁, by simpa [mul_assoc] using hxg⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxF, hx₁⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have hgen : ∀ {s : G}, s ∈ symmUnit (S : Set G) →
      (F.filter fun x ↦ x * s ∉ F).card ≤ Bdry.card := by
    intro s hs
    have hmaps : Set.MapsTo (fun x : G ↦ s(x, x * s))
        ((F.filter fun x ↦ x * s ∉ F) : Set G) (Bdry : Set (Sym2 G)) := by
      intro x hx
      obtain ⟨hxF, hxs⟩ := Finset.mem_filter.mp hx
      have hs1 : s ≠ 1 := fun h1 ↦ hxs (by simpa [h1] using hxF)
      have hadj : X.Adj x (x * s) := by
        rw [SimpleGraph.mulCayley_adj]
        refine ⟨?_, ?_⟩
        · intro heq
          have hs1' : 1 = s := mul_left_cancel ((mul_one x).trans heq)
          exact hs1 hs1'.symm
        · rcases mem_symmUnit_iff.mp hs with h | h | h
          · exact Or.inl (by simpa using h)
          · exact Or.inr (by simpa using Set.inv_mem_inv.mpr h)
          · exact (hs1 h).elim
      simp only [Bdry, Set.Finite.coe_toFinset]
      exact (X.mem_edgeBoundarySet_mk (F : Set G) x (x * s)).mpr ⟨hadj, Or.inl ⟨hxF, hxs⟩⟩
    have hinj : Set.InjOn (fun x : G ↦ s(x, x * s))
        ((F.filter fun x ↦ x * s ∉ F) : Set G) := by
      intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hx₁F, _⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨_, hx₂s⟩ := Finset.mem_filter.mp hx₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact (hx₂s (h1 ▸ hx₁F)).elim
    exact Finset.card_le_card_of_injOn (fun x ↦ s(x, x * s))
      (fun x hx ↦ hmaps hx) (fun x₁ hx₁ x₂ hx₂ h ↦ hinj hx₁ hx₂ h)
  have hword : ∀ (w : List G), (∀ s ∈ w, s ∈ symmUnit (S : Set G)) →
      (F.filter fun x ↦ x * w.prod ∉ F).card ≤ w.length * Bdry.card := by
    intro w hw
    induction w with
    | nil => simp
    | cons s w ih =>
      have hs := hw s List.mem_cons_self
      have hw' : ∀ a ∈ w, a ∈ symmUnit (S : Set G) :=
        fun a ha ↦ hw a (List.mem_cons_of_mem s ha)
      calc (F.filter fun x ↦ x * (s :: w).prod ∉ F).card
          = (F.filter fun x ↦ x * (s * w.prod) ∉ F).card := rfl
        _ ≤ (F.filter fun x ↦ x * s ∉ F).card +
            (F.filter fun y ↦ y * w.prod ∉ F).card := hmul s w.prod
        _ ≤ Bdry.card + w.length * Bdry.card := Nat.add_le_add (hgen hs) (ih hw')
        _ = (s :: w).length * Bdry.card := by simp [Nat.succ_mul, Nat.add_comm]
  have hball_step : ∀ g ∈ B,
      (F.filter fun x ↦ x * g ∉ F).card ≤ r * Bdry.card := by
    intro g hg
    have hg' : g ∈ symmUnit (S : Set G) ^ r := by
      have : g ∈ ((B : Finset G) : Set G) := hg
      rwa [coe_wordBall] at this
    obtain ⟨w, hw, hlen⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp hg'
    obtain ⟨hwS, rfl⟩ := Monoid.isWordOver_iff.mp hw
    exact hlen ▸ hword w hwS
  have hsum_upper :
      (∑ g ∈ B, (F.filter fun x ↦ x * g ∉ F).card) ≤ B.card * (r * Bdry.card) :=
    (Finset.sum_le_sum fun g hg ↦ hball_step g hg).trans (by simp)
  have hsum_swap :
      (∑ g ∈ B, (F.filter fun x ↦ x * g ∉ F).card) =
        ∑ x ∈ F, (B.filter fun g ↦ x * g ∉ F).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hrow_lower : ∀ x ∈ F, B.card - F.card ≤ (B.filter fun g ↦ x * g ∉ F).card := by
    intro x _
    have hpart : (B.filter fun g ↦ x * g ∈ F).card +
        (B.filter fun g ↦ x * g ∉ F).card = B.card :=
      Finset.card_filter_add_card_filter_not (s := B) (fun g ↦ x * g ∈ F)
    have hin_le : (B.filter fun g ↦ x * g ∈ F).card ≤ F.card :=
      Finset.card_le_card_of_injOn (fun g ↦ x * g)
        (fun g hg ↦ (Finset.mem_filter.mp hg).2)
        (fun g₁ _ g₂ _ h ↦ mul_left_cancel h)
    omega
  have hsum_lower : F.card * (B.card - F.card) ≤
      ∑ g ∈ B, (F.filter fun x ↦ x * g ∉ F).card := by
    rw [hsum_swap]
    exact (by simp : F.card * (B.card - F.card) = ∑ _ ∈ F, (B.card - F.card)) ▸
      Finset.sum_le_sum hrow_lower
  have h2F : 2 * F.card ≤ B.card := hBcard.symm ▸ hvol
  have hnat_ineq : F.card * B.card ≤ 2 * (B.card * (r * Bdry.card)) := by
    have h1 : F.card * B.card ≤ 2 * (F.card * (B.card - F.card)) := by
      have : B.card ≤ 2 * (B.card - F.card) := by omega
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left 2 (hsum_lower.trans hsum_upper))
  have hreal : (F.card : ℝ) * (B.card : ℝ) ≤
      (B.card : ℝ) * (2 * (r : ℝ) * (((X.edgeBoundarySet (F : Set G)).ncard : ℝ))) := by
    rw [← hBdry_card]
    have hcast : ((F.card * B.card : ℕ) : ℝ) ≤ ((2 * (B.card * (r * Bdry.card)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_ineq
    push_cast at hcast
    linarith
  have hBpos_r : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBpos
  have hrpos_r : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  rw [div_le_iff₀ hrpos_r]
  nlinarith

/-- Polynomial lower volume growth `|B_S(r)| ≥ c₁ * r ^ d` (`d ≥ 1`) implies `d`-dimensional edge
isoperimetry `|∂ F| ≥ K * |F| ^ ((d - 1) / d)` on `SimpleGraph.mulCayley S`. -/
theorem hasDimIsop_mulCayley_of_wordGrowth_lower (S : Finset G)
    {d : ℕ} (hd : 1 ≤ d) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hgrowth : ∀ r : ℕ, 1 ≤ r → c₁ * (r : ℝ) ^ d ≤ (wordGrowth S r : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ F : Finset G, F.Nonempty →
      K * (F.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        (((SimpleGraph.mulCayley (S : Set G)).edgeBoundarySet (F : Set G)).ncard : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let C₀ : ℝ := max 1 ((2 / c₁) ^ (1 / (d : ℝ))) + 1
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ max (1 : ℝ) ((2 / c₁) ^ (1 / (d : ℝ))) := le_max_of_le_left zero_le_one
    linarith
  refine ⟨1 / (2 * C₀), by positivity, fun F hF ↦ ?_⟩
  have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr hF
  have hF_r : (1 : ℝ) ≤ (F.card : ℝ) := Nat.one_le_cast.mpr hF_pos
  have hF_pos_r : (0 : ℝ) < (F.card : ℝ) := by positivity
  let α : ℝ := ((2 * (F.card : ℝ)) / c₁) ^ (1 / (d : ℝ))
  let r : ℕ := max 1 ⌈α⌉₊
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hα_le_r : α ≤ (r : ℝ) :=
    (Nat.le_ceil α).trans (Nat.cast_le.mpr (le_max_right 1 ⌈α⌉₊))
  have hα_nn : 0 ≤ α := by positivity
  have hvol_r : (2 * (F.card : ℝ)) ≤ (wordGrowth S r : ℝ) := by
    have hpow : α ^ d ≤ (r : ℝ) ^ d := pow_le_pow_left₀ hα_nn hα_le_r d
    have hαd : α ^ d = (2 * (F.card : ℝ)) / c₁ := by
      rw [← Real.rpow_natCast α d, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have h1 : 2 * (F.card : ℝ) ≤ c₁ * (r : ℝ) ^ d := by
      rw [← div_le_iff₀' hc₁, ← hαd]
      exact hpow
    exact h1.trans (hgrowth r hr1)
  have hvol : 2 * F.card ≤ wordGrowth S r := by
    exact_mod_cast hvol_r
  have hcsc := card_le_two_mul_radius_mul_edgeBoundary_mulCayley S F hr1 hvol
  have hF_rpow_ge_one : (1 : ℝ) ≤ (F.card : ℝ) ^ (1 / (d : ℝ)) :=
    Real.one_le_rpow hF_r (by positivity)
  have hr_upper : (r : ℝ) ≤ C₀ * (F.card : ℝ) ^ (1 / (d : ℝ)) := by
    have hceil_lt : (⌈α⌉₊ : ℝ) ≤ α + 1 := (Nat.ceil_lt_add_one hα_nn).le
    have hα_eq : α = (2 / c₁) ^ (1 / (d : ℝ)) * (F.card : ℝ) ^ (1 / (d : ℝ)) := by
      change ((2 * (F.card : ℝ)) / c₁) ^ (1 / (d : ℝ)) = _
      rw [show (2 * (F.card : ℝ)) / c₁ = (2 / c₁) * (F.card : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    rcases le_total 1 ⌈α⌉₊ with h | h
    · have hr_eq : r = ⌈α⌉₊ := max_eq_right h
      rw [hr_eq]
      calc (⌈α⌉₊ : ℝ) ≤ α + 1 := hceil_lt
        _ ≤ max 1 ((2 / c₁) ^ (1 / (d : ℝ))) * (F.card : ℝ) ^ (1 / (d : ℝ)) +
            1 * (F.card : ℝ) ^ (1 / (d : ℝ)) := by
            rw [hα_eq, one_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
              hF_rpow_ge_one
        _ = C₀ * (F.card : ℝ) ^ (1 / (d : ℝ)) := by ring
    · have hr_eq : r = 1 := max_eq_left h
      rw [hr_eq, Nat.cast_one]
      have hC1 : (1 : ℝ) ≤ C₀ := by
        have : (1 : ℝ) ≤ max 1 ((2 / c₁) ^ (1 / (d : ℝ))) := le_max_left _ _
        linarith
      nlinarith
  have hexp : (F.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) * (F.card : ℝ) ^ (1 / (d : ℝ)) =
      (F.card : ℝ) := by
    rw [← Real.rpow_add hF_pos_r,
      show ((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) = 1 by field_simp; ring,
      Real.rpow_one]
  have hstep : (1 / (2 * C₀)) * (F.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
      (F.card : ℝ) / (2 * (r : ℝ)) := by
    have hr_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
    have hC_pos : (0 : ℝ) < 2 * C₀ := by positivity
    rw [show (1 / (2 * C₀)) * (F.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) =
        (F.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) / (2 * C₀) by ring,
      div_le_div_iff₀ hC_pos hr_pos]
    calc (F.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) * (2 * (r : ℝ))
        ≤ (F.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
          (2 * (C₀ * (F.card : ℝ) ^ (1 / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * C₀ * ((F.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) * (F.card : ℝ) ^ (1 / (d : ℝ))) := by
          ring
      _ = (F.card : ℝ) * (2 * C₀) := by rw [hexp]; ring
  exact hstep.trans hcsc

end CayleyGraph

end Group
