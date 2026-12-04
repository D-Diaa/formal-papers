module

public import PaperLib.Analysis.StokesOseenExterior.DeLeeuwTransference
public import PaperLib.Analysis.StokesOseenExterior.OseenSmoothWeak
public import PaperLib.Analysis.StokesOseenExterior.StationaryOseenBounds

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Maximal $L^q$ and Mixed $L^q_t L^r_x$ A Priori Estimates for Smooth Oseen Solutions

This module establishes the complete family of unit-period ($\mathcal{T} = 1$) a priori bounds for
the smooth mode-wise Oseen solution `(smoothU, smoothDu, smoothD2u, smoothWt, smoothP, smoothDp)`
associated with any annulus-bandlimited forcing `F : AnnulusTrigPoly` and $\lambda > 0$:

1. **Multiplier identifications**: exact pointwise identification of `smoothDp`, `smoothWt`,
   `smoothD2u`, and $\lambda \partial_{x_0} u$ with 3D Riesz, 3D stationary Oseen, and 4D
   oscillatory Oseen Fourier multipliers acting on `F` and `smoothG`.
2. **Global maximal $L^q(\mathbb{T}_1 \times \mathbb{R}^3)$ bound** (`smooth_oseen_maxreg_bound`):
   uniform constant $C_0 P(\lambda^2 / (2\pi))$ with **single** power of `oseenThetaPoly`,
   achieved by applying 3D Riesz and steady-mode bounds ($\lambda$-independent) before the single
   4D oscillatory multiplier step.
3. **Conditional mixed $L^q(\mathbb{T}_1; L^r(\mathbb{R}^3))$ bounds**:
   - $q < 4$: $\lambda^{1/4} \|Du\|_{L^q_t L^{4q/(4 - q)}_x} \le C \|F\|_{L^q}$,
   - $q < 3$: $\|Du\|_{L^q_t L^{3q/(3 - q)}_x} + \|\mathfrak{p}\|_{L^q_t L^{3q/(3 - q)}_x}
     \le C \|F\|_{L^q}$,
   - $q < 2$: $\lambda^{1/2} \|u\|_{L^q_t L^{2q/(2 - q)}_x} \le C \|F\|_{L^q}$,
   - $q < 3/2$: $\|u\|_{L^q_t L^{3q/(3 - 2q)}_x} \le C \|F\|_{L^q}$.
4. **Master unit-period smooth a priori theorem** `exists_smooth_oseen_unit_period_bounds`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology

/-! ### Section 1: Product-Space $L^q$ and Slicewise-to-Mixed Lifting Lemmas -/

section ProductLpHelpers

private lemma norm_piLp_le_sum_norm {κ : Type*} [Fintype κ]
    (v : EuclideanSpace ℂ κ) :
    ‖v‖ ≤ ∑ a : κ, ‖v a‖ := by
  classical
  rw [PiLp.norm_eq_of_L2]
  have hnn : 0 ≤ ∑ a : κ, ‖v a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine Real.sqrt_le_iff.2 ⟨hnn, ?_⟩
  have hsq : (∑ a : κ, ‖v a‖) ^ 2 =
      ∑ a : κ, (‖v a‖ ^ 2 + ‖v a‖ * ∑ b ∈ Finset.univ.erase a, ‖v b‖) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ ‖v b‖) (Finset.mem_univ a), mul_add, sq]
  rw [hsq]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hnonneg : 0 ≤ ‖v a‖ * ∑ b ∈ Finset.univ.erase a, ‖v b‖ :=
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  linarith

private lemma memLp_finset_sum_local {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : α ↦ ∑ i ∈ (∅ : Finset ι), f i x) = (0 : α → E) := by
      ext x; simp
    rw [h0]
    exact MemLp.zero
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_finset_sum_local {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : α ↦ ∑ i ∈ (∅ : Finset ι), f i x) = (0 : α → E) := by
      ext x; simp
    rw [h0]
    exact aestronglyMeasurable_zero
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_and_lpNorm_piLp_le_sum {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {u : α → EuclideanSpace ℂ κ}
    (hcoord : ∀ a : κ, MemLp (fun z ↦ u z a) (ENNReal.ofReal q) μ) :
    MemLp u (ENNReal.ofReal q) μ ∧
      lpNorm u (ENNReal.ofReal q) μ ≤
        ∑ a : κ, lpNorm (fun z ↦ u z a) (ENNReal.ofReal q) μ := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hu_eq : u = fun z ↦ ∑ a : κ, u z a • EuclideanSpace.single a (1 : ℂ) := by
    ext z a
    have hsum : ∀ s : Finset κ, (∑ b ∈ s, u z b • EuclideanSpace.single b (1 : ℂ)) a =
        ∑ b ∈ s, (u z b • EuclideanSpace.single b (1 : ℂ)) a := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => simp only [Finset.sum_cons, PiLp.add_apply, ih]
    rw [hsum Finset.univ]
    simp [EuclideanSpace.single]
  have hu_meas : AEStronglyMeasurable u μ := by
    rw [hu_eq]
    refine aestronglyMeasurable_finset_sum_local Finset.univ fun a _ ↦ ?_
    exact (continuous_id.smul continuous_const).comp_aestronglyMeasurable
      (hcoord a).aestronglyMeasurable
  have hnorm_le : ∀ z : α, ‖u z‖ ≤ ‖(∑ a : κ, fun y : α ↦ ‖u y a‖) z‖ := fun z ↦ by
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact norm_piLp_le_sum_norm (u z)
  have he_le : eLpNorm u (ENNReal.ofReal q) μ ≤
      ∑ a : κ, eLpNorm (fun z ↦ u z a) (ENNReal.ofReal q) μ := by
    calc eLpNorm u (ENNReal.ofReal q) μ
        ≤ eLpNorm (∑ a : κ, fun z : α ↦ ‖u z a‖) (ENNReal.ofReal q) μ :=
          eLpNorm_mono hu_meas hnorm_le
      _ ≤ ∑ a : κ, eLpNorm (fun z ↦ ‖u z a‖) (ENNReal.ofReal q) μ :=
          eLpNorm_sum_le hp1
      _ = ∑ a : κ, eLpNorm (fun z ↦ u z a) (ENNReal.ofReal q) μ :=
          Finset.sum_congr rfl fun a _ ↦ eLpNorm_norm _ (hcoord a).aestronglyMeasurable
  have hfin : (∑ a : κ, eLpNorm (fun z ↦ u z a) (ENNReal.ofReal q) μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun a _ ↦ (hcoord a).eLpNorm_lt_top.ne
  refine ⟨memLp_iff.2 (he_le.trans_lt (lt_top_iff_ne_top.2 hfin)), ?_⟩
  calc lpNorm u (ENNReal.ofReal q) μ
      = (eLpNorm u (ENNReal.ofReal q) μ).toReal := rfl
    _ ≤ (∑ a : κ, eLpNorm (fun z ↦ u z a) (ENNReal.ofReal q) μ).toReal :=
        ENNReal.toReal_mono hfin he_le
    _ = ∑ a : κ, lpNorm (fun z ↦ u z a) (ENNReal.ofReal q) μ :=
        ENNReal.toReal_sum fun a _ ↦ (hcoord a).eLpNorm_lt_top.ne

private lemma lpNorm_piLp_coord_le {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} {q : ℝ} {u : α → EuclideanSpace ℂ κ}
    (hu : MemLp u (ENNReal.ofReal q) μ) (a : κ) :
    lpNorm (fun z ↦ u z a) (ENNReal.ofReal q) μ ≤ lpNorm u (ENNReal.ofReal q) μ :=
  ENNReal.toReal_mono hu.eLpNorm_lt_top.ne
    (eLpNorm_mono ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℂ) a).comp_aestronglyMeasurable
      hu.aestronglyMeasurable) fun z ↦ PiLp.norm_apply_le (u z) a)

private lemma memLp_trigPolyEval_slice (I : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ))
    (t : AddCircle (1 : ℝ)) (p : ℝ≥0∞) :
    MemLp (fun x : Euclid3 ↦ trigPolyEval 1 I φ (t, x)) p volume := by
  have heq : (fun x : Euclid3 ↦ trigPolyEval 1 I φ (t, x)) =
      fun x : Euclid3 ↦ ∑ k ∈ I, ((fourier (T := (1 : ℝ)) k t : ℂ) • (φ k : Euclid3 → ℂ)) x := by
    ext x; simp [trigPolyEval_def, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact memLp_finset_sum_local I fun k _ ↦ ((φ k).memLp p volume).const_smul _

private lemma memLp_smoothU_slice (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    {r : ℝ} (hr : 1 ≤ r) :
    MemLp (fun x : Euclid3 ↦ smoothU lam F (t, x)) (ENNReal.ofReal r) volume :=
  (memLp_and_lpNorm_piLp_le_sum hr fun j ↦ by
    simp_rw [smoothU_apply]
    exact memLp_trigPolyEval_slice F.I (fun k ↦ uMode lam F k j) t (ENNReal.ofReal r)).1

private lemma memLp_smoothDu_slice (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    {r : ℝ} (hr : 1 ≤ r) :
    MemLp (fun x : Euclid3 ↦ smoothDu lam F (t, x)) (ENNReal.ofReal r) volume :=
  (memLp_and_lpNorm_piLp_le_sum hr fun p ↦ by
    simp_rw [smoothDu_apply]
    exact memLp_trigPolyEval_slice F.I (fun k ↦ duMode lam F k p.1 p.2) t (ENNReal.ofReal r)).1

private lemma memLp_smoothD2u_slice (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    {r : ℝ} (hr : 1 ≤ r) :
    MemLp (fun x : Euclid3 ↦ smoothD2u lam F (t, x)) (ENNReal.ofReal r) volume :=
  (memLp_and_lpNorm_piLp_le_sum hr fun p ↦ by
    simp_rw [smoothD2u_apply]
    exact memLp_trigPolyEval_slice F.I (fun k ↦ d2uMode lam F k p.1 p.2.1 p.2.2) t
      (ENNReal.ofReal r)).1

private lemma memLp_smoothP_slice (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    {r : ℝ} :
    MemLp (fun x : Euclid3 ↦ smoothP F (t, x)) (ENNReal.ofReal r) volume := by
  simp_rw [smoothP_apply]
  exact memLp_trigPolyEval_slice F.I (pMode F) t (ENNReal.ofReal r)

private lemma memLp_smoothDp_slice (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    {r : ℝ} (hr : 1 ≤ r) :
    MemLp (fun x : Euclid3 ↦ smoothDp F (t, x)) (ENNReal.ofReal r) volume :=
  (memLp_and_lpNorm_piLp_le_sum hr fun a ↦ by
    simp_rw [smoothDp_apply]
    exact memLp_trigPolyEval_slice F.I (fun k ↦ dpMode F k a) t (ENNReal.ofReal r)).1

private lemma memLp_and_lpNorm_slice_lpNorm_eq {E : Type*} [NormedAddCommGroup E] {q : ℝ}
    (hq : 0 < q) {g : AddCircle (1 : ℝ) × Euclid3 → E}
    (hg : MemLp g (ENNReal.ofReal q) (torusSpaceMeasure 1)) :
    MemLp (fun t : AddCircle (1 : ℝ) ↦ lpNorm (fun x : Euclid3 ↦ g (t, x))
        (ENNReal.ofReal q) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) ∧
      lpNorm (fun t : AddCircle (1 : ℝ) ↦ lpNorm (fun x : Euclid3 ↦ g (t, x))
          (ENNReal.ofReal q) volume)
        (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) =
        lpNorm g (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hpt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have htr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hg_meas : AEStronglyMeasurable g ((@AddCircle.haarAddCircle 1 _).prod volume) := by
    rw [← torusSpaceMeasure_def]; exact hg.aestronglyMeasurable
  have hmeas_slice : AEStronglyMeasurable
      (fun t : AddCircle (1 : ℝ) ↦ lpNorm (fun x : Euclid3 ↦ g (t, x))
        (ENNReal.ofReal q) volume)
      (@AddCircle.haarAddCircle 1 _) :=
    aestronglyMeasurable_lpNorm_slice hq hg_meas
  have hlint_lt : ∫⁻ t : AddCircle (1 : ℝ), ∫⁻ x : Euclid3, ‖g (t, x)‖ₑ ^ q ∂volume
      ∂(@AddCircle.haarAddCircle 1 _) < ⊤ := by
    rw [← lintegral_prod _ (hg_meas.eNorm.pow_const q)]
    have hlt := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg.aestronglyMeasurable,
      htr, torusSpaceMeasure_def] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 hlt
  have hfin_ae : ∀ᵐ t ∂(@AddCircle.haarAddCircle 1 _),
      ∫⁻ x : Euclid3, ‖g (t, x)‖ₑ ^ q ∂volume ≠ ⊤ :=
    (ae_lt_top' ((hg_meas.eNorm.pow_const q).lintegral_prod_right') hlint_lt.ne).mono fun _ h ↦ h.ne
  have heLp_eq : eLpNorm
      (fun t : AddCircle (1 : ℝ) ↦ lpNorm (fun x : Euclid3 ↦ g (t, x))
        (ENNReal.ofReal q) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) =
      eLpNorm g (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas_slice,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg.aestronglyMeasurable,
      htr, torusSpaceMeasure_def, lintegral_prod _ (hg_meas.eNorm.pow_const q)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hfin_ae, hg_meas.prodMk_left] with t ht ht_meas
    have hne : eLpNorm (fun x : Euclid3 ↦ g (t, x)) (ENNReal.ofReal q) volume ≠ ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt ht_meas, htr]
      exact ((ENNReal.rpow_lt_top_iff_of_pos (by positivity)).2 (lt_top_iff_ne_top.2 ht)).ne
    have h1 : ‖lpNorm (fun x : Euclid3 ↦ g (t, x)) (ENNReal.ofReal q) volume‖ₑ =
        eLpNorm (fun x : Euclid3 ↦ g (t, x)) (ENNReal.ofReal q) volume := by
      rw [Real.eNorm_eq_ofReal lpNorm_nonneg, lpNorm, ENNReal.ofReal_toReal hne]
    rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt ht_meas, htr, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  refine ⟨memLp_iff.2 (by rw [heLp_eq]; exact hg.eLpNorm_lt_top), congrArg ENNReal.toReal heLp_eq⟩

private lemma memMixed_and_norm_le_of_slice_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {q r A : ℝ} (hq : 0 < q) (hr : 0 < r) (hA : 0 ≤ A)
    {w : AddCircle (1 : ℝ) × Euclid3 → E} {g : AddCircle (1 : ℝ) × Euclid3 → F}
    (hw_cont : Continuous w)
    (hw_slice : ∀ t : AddCircle (1 : ℝ), MemLp (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
    (hg : MemLp g (ENNReal.ofReal q) (torusSpaceMeasure 1))
    (hbound : ∀ t : AddCircle (1 : ℝ),
      lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume ≤
        A * lpNorm (fun x ↦ g (t, x)) (ENNReal.ofReal q) volume) :
    MemMixedTorusSpaceLp 1 q r w ∧
      mixedTorusSpaceLpNorm 1 q r w ≤ A * lpNorm g (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
  have hw_meas : AEStronglyMeasurable w (torusSpaceMeasure 1) := hw_cont.aestronglyMeasurable
  have hslice_meas : AEStronglyMeasurable
      (fun t : AddCircle (1 : ℝ) ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
      (@AddCircle.haarAddCircle 1 _) :=
    aestronglyMeasurable_lpNorm_slice hr (by rw [← torusSpaceMeasure_def]; exact hw_meas)
  obtain ⟨hg_slice_mem, hg_slice_norm⟩ := memLp_and_lpNorm_slice_lpNorm_eq hq hg
  have hdom : MemLp (fun t : AddCircle (1 : ℝ) ↦
      A * lpNorm (fun x ↦ g (t, x)) (ENNReal.ofReal q) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) :=
    hg_slice_mem.const_mul A
  have hw_outer_mem : MemLp
      (fun t : AddCircle (1 : ℝ) ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := by
    refine hdom.mono hslice_meas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg lpNorm_nonneg,
      Real.norm_of_nonneg (mul_nonneg hA lpNorm_nonneg)]
    exact hbound t
  refine ⟨⟨hw_meas, Eventually.of_forall hw_slice, hw_outer_mem⟩, ?_⟩
  rw [mixedTorusSpaceLpNorm_def]
  have he_le : eLpNorm
      (fun t : AddCircle (1 : ℝ) ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) ≤
      eLpNorm (fun t : AddCircle (1 : ℝ) ↦
        A * lpNorm (fun x ↦ g (t, x)) (ENNReal.ofReal q) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := by
    refine eLpNorm_mono hslice_meas fun t ↦ ?_
    rw [Real.norm_of_nonneg lpNorm_nonneg,
      Real.norm_of_nonneg (mul_nonneg hA lpNorm_nonneg)]
    exact hbound t
  have htr_le := ENNReal.toReal_mono hdom.eLpNorm_lt_top.ne he_le
  have hrhs_eq : lpNorm (fun t : AddCircle (1 : ℝ) ↦
      A * lpNorm (fun x ↦ g (t, x)) (ENNReal.ofReal q) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) =
      A * lpNorm g (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    change (eLpNorm (A • fun t ↦ lpNorm (fun x ↦ g (t, x)) (ENNReal.ofReal q) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _)).toReal = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hA,
      ENNReal.toReal_ofReal hA]
    exact congrArg (A * ·) hg_slice_norm
  exact htr_le.trans_eq hrhs_eq

end ProductLpHelpers

/-! ### Section 2: Pointwise Fourier Multiplier Identifications -/

section MultiplierIdentifications

private lemma spaceTimeToEuclid4_succ (η : ℝ) (ξ : Euclid3) (a : Fin 3) :
    spaceTimeToEuclid4 η ξ a.succ = ξ a := by
  fin_cases a <;> rfl

private lemma schwartz_eq_euclideanFourierMultiplierOp {ψ φ : 𝓢(Euclid3, ℂ)} {m : Euclid3 → ℂ}
    (h : ∀ ξ : Euclid3, 𝓕 (ψ : Euclid3 → ℂ) ξ = m ξ * 𝓕 (φ : Euclid3 → ℂ) ξ) (x : Euclid3) :
    ψ x = euclideanFourierMultiplierOp m φ x := by
  rw [euclideanFourierMultiplierOp_apply]
  have hinv : ψ = 𝓕⁻ (𝓕 ψ : 𝓢(Euclid3, ℂ)) := (FourierTransform.fourierInv_fourier_eq ψ).symm
  have heq : ((𝓕 ψ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) =
      fun ξ ↦ m ξ * 𝓕 (φ : Euclid3 → ℂ) ξ := by
    ext ξ
    rw [SchwartzMap.fourier_coe]
    exact h ξ
  calc ψ x = (𝓕⁻ (𝓕 ψ : 𝓢(Euclid3, ℂ))) x := congrFun (congrArg DFunLike.coe hinv) x
    _ = 𝓕⁻ ((𝓕 ψ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) x :=
        congrFun (SchwartzMap.fourierInv_coe (𝓕 ψ)) x
    _ = 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 (φ : Euclid3 → ℂ) ξ) x := by rw [heq]

private lemma euclideanFourierMultiplierOp_zero_input (m : Euclid3 → ℂ) (x : Euclid3) :
    euclideanFourierMultiplierOp m (0 : 𝓢(Euclid3, ℂ)) x = 0 := by
  have h := schwartz_eq_euclideanFourierMultiplierOp (ψ := 0) (φ := 0) (m := m)
    (fun ξ ↦ by rw [fourier_zero_schwartz, mul_zero]) x
  exact h.symm

private lemma smoothDp_eq_sum_riesz (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3)
    (a : Fin 3) :
    smoothDp F z a =
      ∑ b : Fin 3, trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b) z := by
  rw [smoothDp_apply, trigPolyEval_def]
  simp_rw [trigPolySpatialMultiplier_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hmode : dpMode F k a = ∑ b : Fin 3,
      annulusMultSchwartz F.r F.R F.hr F.hR (rieszSymbol3D a b)
        (contDiffOn_rieszSymbol3D a b) (F.φ k b) := by
    apply schwartz_eq_of_fourier_eq
    intro ξ
    rw [fourier_dpMode F hk a ξ, fourier_finsetSum_schwartz]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact (fourier_annulusMultSchwartz F.hr F.hR (contDiffOn_rieszSymbol3D a b)
      (F.hsupp k hk b) ξ).symm
  rw [hmode, sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact annulusMultSchwartz_eq_euclideanFourierMultiplierOp F.hr F.hR
    (contDiffOn_rieszSymbol3D a b) (F.hsupp k hk b) z.2

private lemma smoothWt_eq_oscMultiplier (lam : ℝ) (F : AnnulusTrigPoly)
    (z : AddCircle (1 : ℝ) × Euclid3) (j : Fin 3) :
    smoothWt lam F z j =
      trigPolyMultiplier 1 (oscOseenTimeSymbol lam) F.I (fun k ↦ gMode F k j) z := by
  rw [smoothWt_apply, trigPolyEval_def, trigPolyMultiplier_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  refine schwartz_eq_euclideanFourierMultiplierOp (fun ξ ↦ ?_) z.2
  rw [fourier_wtMode lam F hk j ξ, oscOseenTimeSymbol_def, div_one,
    spaceTimeEmbed_eq_spaceTimeToEuclid4, spaceTimeToEuclid4_zero,
    ← oseenDisp_eq_oscOseenDisp4D]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [oscCutoff_int_eq_one hk0, Complex.ofReal_one, one_mul]

private lemma smoothD2u_eq_steady_add_osc (lam : ℝ) (F : AnnulusTrigPoly)
    (z : AddCircle (1 : ℝ) × Euclid3) (j a b : Fin 3) :
    smoothD2u lam F z (j, a, b) =
      trigPolySpatialMultiplier 1 (stationaryOseenHessSymbol lam a b) {0}
        (fun _ ↦ if (0 : ℤ) ∈ F.I then gMode F 0 j else 0) z +
      trigPolyMultiplier 1 (oscOseenHessSymbol lam a b) F.I (fun k ↦ gMode F k j) z := by
  rw [smoothD2u_apply, trigPolyEval_def, trigPolySpatialMultiplier_def, trigPolyMultiplier_def,
    Finset.sum_singleton]
  have hf0 : (fourier (T := (1 : ℝ)) (0 : ℤ) z.1 : ℂ) = 1 := by simp
  by_cases h0 : (0 : ℤ) ∈ F.I
  · rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
    have hosc0 : euclideanFourierMultiplierOp
        (fun ξ ↦ oscOseenHessSymbol lam a b (spaceTimeEmbed (((0 : ℤ) : ℝ) / 1) ξ))
        (gMode F 0 j) z.2 = 0 := by
      have hm0 : (fun ξ : Euclid3 ↦
          oscOseenHessSymbol lam a b (spaceTimeEmbed (((0 : ℤ) : ℝ) / 1) ξ)) = 0 := by
        ext ξ
        rw [oscOseenHessSymbol_def, div_one, spaceTimeEmbed_eq_spaceTimeToEuclid4,
          spaceTimeToEuclid4_zero]
        simp
      rw [hm0, euclideanFourierMultiplierOp_zero]
      rfl
    have hstat0 : d2uMode lam F 0 j a b z.2 =
        euclideanFourierMultiplierOp (stationaryOseenHessSymbol lam a b) (gMode F 0 j) z.2 := by
      refine schwartz_eq_euclideanFourierMultiplierOp (fun ξ ↦ ?_) z.2
      rw [fourier_d2uMode lam F h0 j a b ξ, stationaryOseenHessSymbol_def, oseenDisp_zero]
    have hrest : ∑ k ∈ F.I.erase 0, (fourier (T := (1 : ℝ)) k z.1 : ℂ) * d2uMode lam F k j a b z.2 =
        ∑ k ∈ F.I.erase 0, (fourier (T := (1 : ℝ)) k z.1 : ℂ) *
          euclideanFourierMultiplierOp
            (fun ξ ↦ oscOseenHessSymbol lam a b (spaceTimeEmbed ((k : ℝ) / 1) ξ))
            (gMode F k j) z.2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ 0 := Finset.ne_of_mem_erase hk
      have hkI : k ∈ F.I := Finset.mem_of_mem_erase hk
      congr 1
      refine schwartz_eq_euclideanFourierMultiplierOp (fun ξ ↦ ?_) z.2
      rw [fourier_d2uMode lam F hkI j a b ξ, oscOseenHessSymbol_def, div_one,
        spaceTimeEmbed_eq_spaceTimeToEuclid4, spaceTimeToEuclid4_zero,
        spaceTimeToEuclid4_succ, spaceTimeToEuclid4_succ, oscCutoff_int_eq_one hkne,
        ← oseenDisp_eq_oscOseenDisp4D]
      simp only [Complex.ofReal_one, one_mul]
    simp only [h0, ↓reduceIte, hosc0, mul_zero, zero_add, hstat0, hrest]
  · simp only [h0, ↓reduceIte, euclideanFourierMultiplierOp_zero_input, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkne : k ≠ 0 := fun heq ↦ h0 (heq ▸ hk)
    congr 1
    refine schwartz_eq_euclideanFourierMultiplierOp (fun ξ ↦ ?_) z.2
    rw [fourier_d2uMode lam F hk j a b ξ, oscOseenHessSymbol_def, div_one,
      spaceTimeEmbed_eq_spaceTimeToEuclid4, spaceTimeToEuclid4_zero,
      spaceTimeToEuclid4_succ, spaceTimeToEuclid4_succ, oscCutoff_int_eq_one hkne,
      ← oseenDisp_eq_oscOseenDisp4D]
    simp only [Complex.ofReal_one, one_mul]

private lemma lam_mul_smoothDu_zero_eq_steady_add_osc (lam : ℝ) (F : AnnulusTrigPoly)
    (z : AddCircle (1 : ℝ) × Euclid3) (j : Fin 3) :
    (lam : ℂ) * smoothDu lam F z (j, 0) =
      trigPolySpatialMultiplier 1 (stationaryOseenDriftSymbol lam) {0}
        (fun _ ↦ if (0 : ℤ) ∈ F.I then gMode F 0 j else 0) z +
      trigPolyMultiplier 1 (oscOseenDriftSymbol lam) F.I (fun k ↦ gMode F k j) z := by
  rw [smoothDu_apply, trigPolyEval_def, Finset.mul_sum, trigPolySpatialMultiplier_def,
    trigPolyMultiplier_def, Finset.sum_singleton]
  have hmode_smul : ∀ k : ℤ, (lam : ℂ) * ((fourier (T := (1 : ℝ)) k z.1 : ℂ) *
      duMode lam F k j 0 z.2) =
      (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (((lam : ℂ) • duMode lam F k j 0) z.2) := fun k ↦ by
    simp only [smul_apply, smul_eq_mul]; ring
  simp_rw [hmode_smul]
  by_cases h0 : (0 : ℤ) ∈ F.I
  · rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
    have hosc0 : euclideanFourierMultiplierOp
        (fun ξ ↦ oscOseenDriftSymbol lam (spaceTimeEmbed (((0 : ℤ) : ℝ) / 1) ξ))
        (gMode F 0 j) z.2 = 0 := by
      have hm0 : (fun ξ : Euclid3 ↦
          oscOseenDriftSymbol lam (spaceTimeEmbed (((0 : ℤ) : ℝ) / 1) ξ)) = 0 := by
        ext ξ
        rw [oscOseenDriftSymbol_def, div_one, spaceTimeEmbed_eq_spaceTimeToEuclid4,
          spaceTimeToEuclid4_zero]
        simp
      rw [hm0, euclideanFourierMultiplierOp_zero]
      rfl
    have hstat0 : ((lam : ℂ) • duMode lam F 0 j 0) z.2 =
        euclideanFourierMultiplierOp (stationaryOseenDriftSymbol lam) (gMode F 0 j) z.2 := by
      refine schwartz_eq_euclideanFourierMultiplierOp (fun ξ ↦ ?_) z.2
      rw [fourier_smul_schwartz, fourier_duMode lam F h0 j 0 ξ, stationaryOseenDriftSymbol_def,
        oseenDisp_zero]
      push_cast; ring
    have hrest : ∑ k ∈ F.I.erase 0, (fourier (T := (1 : ℝ)) k z.1 : ℂ) *
          ((lam : ℂ) • duMode lam F k j 0) z.2 =
        ∑ k ∈ F.I.erase 0, (fourier (T := (1 : ℝ)) k z.1 : ℂ) *
          euclideanFourierMultiplierOp
            (fun ξ ↦ oscOseenDriftSymbol lam (spaceTimeEmbed ((k : ℝ) / 1) ξ))
            (gMode F k j) z.2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ 0 := Finset.ne_of_mem_erase hk
      have hkI : k ∈ F.I := Finset.mem_of_mem_erase hk
      congr 1
      refine schwartz_eq_euclideanFourierMultiplierOp (fun ξ ↦ ?_) z.2
      rw [fourier_smul_schwartz, fourier_duMode lam F hkI j 0 ξ, oscOseenDriftSymbol_def,
        div_one, spaceTimeEmbed_eq_spaceTimeToEuclid4, spaceTimeToEuclid4_zero,
        spaceTimeToEuclid4_one, oscCutoff_int_eq_one hkne, ← oseenDisp_eq_oscOseenDisp4D]
      simp only [Complex.ofReal_one, one_mul]
      push_cast; ring
    simp only [h0, ↓reduceIte, hosc0, mul_zero, zero_add, hstat0, hrest]
  · simp only [h0, ↓reduceIte, euclideanFourierMultiplierOp_zero_input, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkne : k ≠ 0 := fun heq ↦ h0 (heq ▸ hk)
    congr 1
    refine schwartz_eq_euclideanFourierMultiplierOp (fun ξ ↦ ?_) z.2
    rw [fourier_smul_schwartz, fourier_duMode lam F hk j 0 ξ, oscOseenDriftSymbol_def,
      div_one, spaceTimeEmbed_eq_spaceTimeToEuclid4, spaceTimeToEuclid4_zero,
      spaceTimeToEuclid4_one, oscCutoff_int_eq_one hkne, ← oseenDisp_eq_oscOseenDisp4D]
    simp only [Complex.ofReal_one, one_mul]
    push_cast; ring

end MultiplierIdentifications

/-! ### Section 3: Global Maximal $L^q$ and Conditional Mixed $L^q_t L^r_x$ Estimates -/

section SmoothOseenBounds

private lemma trigPolyEval_singleton_zero_eq_steady (I : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) :
    trigPolyEval 1 {0} (fun _ ↦ if (0 : ℤ) ∈ I then φ 0 else 0) = trigPolySteadyEval 1 I φ := by
  ext z
  rw [trigPolyEval_def, Finset.sum_singleton, trigPolySteadyEval_def]
  have hf0 : (fourier (T := (1 : ℝ)) (0 : ℤ) z.1 : ℂ) = 1 := by simp
  rw [hf0, one_mul]
  split_ifs <;> simp

private theorem exists_all_oseen_trigPoly_bounds {q : ℝ} (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (lam : ℝ), 0 < lam →
        let C : ℝ := C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
        ∀ (I : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)),
          (∀ a b : Fin 3,
            MemLp (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            lpNorm (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
              C * lpNorm (trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (MemLp (trigPolySteadyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            lpNorm (trigPolySteadyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
              C * lpNorm (trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (∀ a b : Fin 3,
            MemLp (trigPolySpatialMultiplier 1 (stationaryOseenHessSymbol lam a b) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            lpNorm (trigPolySpatialMultiplier 1 (stationaryOseenHessSymbol lam a b) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
              C * lpNorm (trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (MemLp (trigPolySpatialMultiplier 1 (stationaryOseenDriftSymbol lam) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            lpNorm (trigPolySpatialMultiplier 1 (stationaryOseenDriftSymbol lam) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
              C * lpNorm (trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (MemLp (trigPolyMultiplier 1 (oscOseenTimeSymbol lam) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            lpNorm (trigPolyMultiplier 1 (oscOseenTimeSymbol lam) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
              C * lpNorm (trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (∀ a b : Fin 3,
            MemLp (trigPolyMultiplier 1 (oscOseenHessSymbol lam a b) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            lpNorm (trigPolyMultiplier 1 (oscOseenHessSymbol lam a b) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
              C * lpNorm (trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (MemLp (trigPolyMultiplier 1 (oscOseenDriftSymbol lam) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
            lpNorm (trigPolyMultiplier 1 (oscOseenDriftSymbol lam) I φ)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
              C * lpNorm (trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨C3, hC3_pos, hriesz, hstat⟩ := exists_isEuclideanLpMultiplier_3D_oseen hq
  obtain ⟨C4, hC4_pos, hdeleeuw⟩ :=
    PaperLib.Analysis.Fourier.exists_deLeeuw_torusSpace_bound 3 1 hq
  obtain ⟨B₀, hB₀_pos, hosc⟩ := exists_oscOseenSymbols_bound
  let C₀ : ℝ := max (max C3 1) (C4 * B₀)
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le zero_lt_one ((le_max_right C3 1).trans (le_max_left _ _))
  refine ⟨C₀, hC₀_pos, fun lam hlam I φ ↦ ?_⟩
  have hθ : 0 ≤ lam ^ 2 / (2 * Real.pi) := by positivity
  have hP1 : 1 ≤ oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := oseenThetaPoly_ge_one hθ
  have hC3_le : C3 ≤ C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := by
    have h1 : C3 ≤ C₀ := (le_max_left C3 1).trans (le_max_left _ _)
    nlinarith
  have h1_le : 1 ≤ C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := by
    have h1 : (1 : ℝ) ≤ C₀ := (le_max_right C3 1).trans (le_max_left _ _)
    nlinarith
  have hC4B_le : C4 * (B₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) ≤
      C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := by
    have h1 : C4 * B₀ ≤ C₀ := le_max_right _ _
    have hP0 : 0 ≤ oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := zero_le_one.trans hP1
    nlinarith
  have hnn_in : 0 ≤ lpNorm (trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
    ENNReal.toReal_nonneg
  have heval_eq :
      PaperLib.Analysis.Fourier.torusTrigPolyEval (1 : ℝ) I φ = trigPolyEval 1 I φ := by
    funext p
    rw [trigPolyEval_def]
    rfl
  have hmeas_eq : ((@AddCircle.haarAddCircle (1 : ℝ) _).prod volume) = torusSpaceMeasure 1 :=
    (torusSpaceMeasure_def 1).symm
  have hdeleeuw' : ∀ (B : ℝ) (M : EuclideanSpace ℝ (Fin 4) → ℂ),
      Continuous M → (∀ z, ‖M z‖ ≤ B) → SatisfiesLizorkinSymbolBound 4 0 B M →
      MemLp (trigPolyMultiplier 1 M I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      lpNorm (trigPolyMultiplier 1 M I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        C4 * B * lpNorm (trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    intro B M hMc hMb hMl
    have hmult_eq :
        PaperLib.Analysis.Fourier.torusTrigPolyMultiplier (1 : ℝ) M I φ =
          trigPolyMultiplier 1 M I φ := by
      funext p
      rw [trigPolyMultiplier_def]
      change ∑ k ∈ I, (fourier k p.1 : ℂ) *
          𝓕⁻ (fun ξ : Euclid3 ↦
            M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / (1 : ℝ)) ξ)) * 𝓕 (φ k) ξ) p.2 =
        ∑ k ∈ I, (fourier k p.1 : ℂ) *
          euclideanFourierMultiplierOp
            (fun ξ ↦ M (spaceTimeEmbed ((k : ℝ) / 1) ξ)) (φ k) p.2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [euclideanFourierMultiplierOp_apply]
      refine congrArg (fun (g : Euclid3 → ℂ) ↦ 𝓕⁻ g p.2) (funext fun ξ ↦ ?_)
      have hvec : WithLp.toLp 2 (Fin.cons ((k : ℝ) / (1 : ℝ)) ξ.ofLp) =
          spaceTimeEmbed ((k : ℝ) / 1) ξ := by
        rw [spaceTimeEmbed_eq_spaceTimeToEuclid4, div_one]
        ext i
        fin_cases i
        · exact (spaceTimeToEuclid4_zero (k : ℝ) ξ).symm
        · exact (spaceTimeToEuclid4_one (k : ℝ) ξ).symm
        · exact (spaceTimeToEuclid4_two (k : ℝ) ξ).symm
        · exact (spaceTimeToEuclid4_three (k : ℝ) ξ).symm
      rw [hvec]
    have hres := hdeleeuw B M hMc hMb hMl I φ
    rw [hmult_eq, heval_eq, hmeas_eq] at hres
    exact hres
  obtain ⟨hstat_hess, hstat_drift⟩ := hstat lam hlam
  obtain ⟨⟨ht_c, ht_b, ht_l⟩, hh, ⟨hd_c, hd_b, hd_l⟩⟩ := hosc lam hlam
  refine ⟨fun a b ↦ ?_, ?_, fun a b ↦ ?_, ?_, ?_, fun a b ↦ ?_, ?_⟩
  · have ⟨hm, hb⟩ := memLp_and_lpNorm_trigPolySpatialMultiplier_le 1 hq.le (hriesz a b) I φ
    rw [← torusSpaceMeasure_def] at hm hb
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right hC3_le hnn_in)⟩
  · have ⟨hm, hb⟩ := memLp_and_lpNorm_trigPolySteadyEval_le 1 hq.le I φ
    rw [← torusSpaceMeasure_def] at hm hb
    exact ⟨hm, hb.trans (by nlinarith)⟩
  · have ⟨hm, hb⟩ := memLp_and_lpNorm_trigPolySpatialMultiplier_le 1 hq.le (hstat_hess a b) I φ
    rw [← torusSpaceMeasure_def] at hm hb
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right hC3_le hnn_in)⟩
  · have ⟨hm, hb⟩ := memLp_and_lpNorm_trigPolySpatialMultiplier_le 1 hq.le hstat_drift I φ
    rw [← torusSpaceMeasure_def] at hm hb
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right hC3_le hnn_in)⟩
  · have ⟨hm, hb⟩ := hdeleeuw' _ _ ht_c ht_b ht_l
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right hC4B_le hnn_in)⟩
  · obtain ⟨hh_c, hh_b, hh_l⟩ := hh a b
    have ⟨hm, hb⟩ := hdeleeuw' _ _ hh_c hh_b hh_l
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right hC4B_le hnn_in)⟩
  · have ⟨hm, hb⟩ := hdeleeuw' _ _ hd_c hd_b hd_l
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right hC4B_le hnn_in)⟩

/-- Global maximal $L^q(\mathbb{T}_1 \times \mathbb{R}^3)$ a priori estimate for the smooth Oseen
solution with a single power of `oseenThetaPoly (lam ^ 2 / (2 * Real.pi))`. -/
theorem exists_smooth_oseen_maxreg_bound {q : ℝ} (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (lam : ℝ), 0 < lam →
        let C : ℝ := C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
        ∀ F : AnnulusTrigPoly,
          MemLp (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
          MemLp (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
          MemLp (fun z ↦ gradCol (smoothDu lam F z) 0) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
          MemLp (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
          MemLp (smoothG F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
          lpNorm (smoothG F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            lam * lpNorm (fun z ↦ gradCol (smoothDu lam F z) 0)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
            C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
  obtain ⟨C3, hC3_pos, hriesz, hstat⟩ := exists_isEuclideanLpMultiplier_3D_oseen hq
  obtain ⟨Call, hCall_pos, hall⟩ := exists_all_oseen_trigPoly_bounds hq
  let Cg : ℝ := 1 + 9 * C3
  let C₀ : ℝ := (1 + 9 * C3) + 3 * Cg * Call + 27 * Cg * (C3 + Call) +
    3 * Cg * (C3 + Call) + 9 * C3
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun lam hlam F ↦ ?_⟩
  have hθ_nn : 0 ≤ lam ^ 2 / (2 * Real.pi) := by positivity
  have hP1 : 1 ≤ oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := oseenThetaPoly_ge_one hθ_nn
  have hP_pos : 0 < oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := zero_lt_one.trans_le hP1
  have hF_mem : MemLp F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := F.memLp_eval hq.le
  have hF_coord_le : ∀ j : Fin 3,
      lpNorm (trigPolyEval 1 F.I (fun k ↦ F.φ k j)) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun j ↦ by
    have heq : trigPolyEval 1 F.I (fun k ↦ F.φ k j) = fun z ↦ F.eval z j :=
      funext fun z ↦ (AnnulusTrigPoly.eval_apply F z j).symm
    rw [heq]
    exact lpNorm_piLp_coord_le hF_mem j
  have hDp_coord : ∀ a : Fin 3,
      MemLp (fun z ↦ smoothDp F z a) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      lpNorm (fun z ↦ smoothDp F z a) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        (3 * C3) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun a ↦ by
    have heq : (fun z ↦ smoothDp F z a) =
        fun z ↦ ∑ b : Fin 3,
          trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b) z :=
      funext fun z ↦ smoothDp_eq_sum_riesz F z a
    have hbm : ∀ b : Fin 3,
        MemLp (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b))
          (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
        lpNorm (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b))
          (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
          C3 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun b ↦ by
      obtain ⟨hm, hb⟩ := memLp_and_lpNorm_trigPolySpatialMultiplier_le 1 hq.le (hriesz a b)
        F.I (fun k ↦ F.φ k b)
      rw [← torusSpaceMeasure_def] at hm hb
      exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_left (hF_coord_le b) hC3_pos.le)⟩
    have hmem : MemLp (fun z ↦ smoothDp F z a) (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      rw [heq]
      exact memLp_finset_sum_local Finset.univ fun b _ ↦ (hbm b).1
    refine ⟨hmem, ?_⟩
    rw [heq]
    have hsum : lpNorm (fun z ↦ ∑ b : Fin 3,
          trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b) z)
        (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        ∑ b : Fin 3, lpNorm (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b))
          (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
      have he : eLpNorm (∑ b : Fin 3, fun z ↦
            trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b) z)
          (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
          ∑ b : Fin 3, eLpNorm
            (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b))
            (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
        eLpNorm_sum_le hp1
      have hfin : (∑ b : Fin 3, eLpNorm
          (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b))
          (ENNReal.ofReal q) (torusSpaceMeasure 1)) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun b _ ↦ (hbm b).1.eLpNorm_lt_top.ne
      calc lpNorm (fun z ↦ ∑ b : Fin 3,
              trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b) z)
            (ENNReal.ofReal q) (torusSpaceMeasure 1)
          = (eLpNorm (∑ b : Fin 3, fun z ↦
              trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b) z)
            (ENNReal.ofReal q) (torusSpaceMeasure 1)).toReal := by
              rw [show (fun z ↦ ∑ b : Fin 3,
                  trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b) z) =
                  ∑ b : Fin 3, fun z ↦
                    trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b) z by
                ext z; simp [Finset.sum_apply]]
              rfl
        _ ≤ (∑ b : Fin 3, eLpNorm
              (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b))
              (ENNReal.ofReal q) (torusSpaceMeasure 1)).toReal := ENNReal.toReal_mono hfin he
        _ = ∑ b : Fin 3, lpNorm
              (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b))
              (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
            ENNReal.toReal_sum fun b _ ↦ (hbm b).1.eLpNorm_lt_top.ne
    calc lpNorm (fun z ↦ ∑ b : Fin 3,
            trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I (fun k ↦ F.φ k b) z)
          (ENNReal.ofReal q) (torusSpaceMeasure 1)
        ≤ ∑ b : Fin 3, lpNorm (trigPolySpatialMultiplier 1 (rieszSymbol3D a b) F.I
            (fun k ↦ F.φ k b)) (ENNReal.ofReal q) (torusSpaceMeasure 1) := hsum
      _ ≤ ∑ _b : Fin 3, C3 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          Finset.sum_le_sum fun b _ ↦ (hbm b).2
      _ = (3 * C3) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
          simp; ring
  obtain ⟨hDp_mem, hDp_sum⟩ := memLp_and_lpNorm_piLp_le_sum hq.le fun a ↦ (hDp_coord a).1
  have hDp_le : lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      (9 * C3) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    calc lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1)
        ≤ ∑ a : Fin 3, lpNorm (fun z ↦ smoothDp F z a) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          hDp_sum
      _ ≤ ∑ _a : Fin 3, (3 * C3) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          Finset.sum_le_sum fun a _ ↦ (hDp_coord a).2
      _ = (9 * C3) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
          simp; ring
  have hG_eq : smoothG F = F.eval - smoothDp F := by
    ext z j
    simp only [Pi.sub_apply, PiLp.sub_apply, smoothG_apply, AnnulusTrigPoly.eval_apply,
      smoothDp_apply, trigPolyEval_def]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hgm : gMode F k j = F.φ k j - dpMode F k j := by
      apply schwartz_eq_of_fourier_eq
      intro ξ
      rw [fourier_gMode F hk j ξ, fourier_sub_schwartz, fourier_dpMode F hk j ξ]
    rw [hgm, sub_apply, mul_sub]
  have hG_mem : MemLp (smoothG F) (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    rw [hG_eq]; exact hF_mem.sub hDp_mem
  have hG_le : lpNorm (smoothG F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    rw [hG_eq]
    have hsub := lpNorm_sub_le_of_one_le hq.le hF_mem hDp_mem
    dsimp only [Cg]
    linarith
  have hG_coord_le : ∀ j : Fin 3,
      lpNorm (trigPolyEval 1 F.I (fun k ↦ gMode F k j)) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun j ↦ by
    have heq : trigPolyEval 1 F.I (fun k ↦ gMode F k j) = fun z ↦ smoothG F z j :=
      funext fun z ↦ (smoothG_apply F z j).symm
    rw [heq]
    exact (lpNorm_piLp_coord_le hG_mem j).trans hG_le
  obtain ⟨hstat_hess, hstat_drift⟩ := hstat lam hlam
  -- 1. Time derivative `smoothWt`
  have hWt_coord : ∀ j : Fin 3,
      MemLp (fun z ↦ smoothWt lam F z j) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      lpNorm (fun z ↦ smoothWt lam F z j) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        (Cg * Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
          lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun j ↦ by
    have heq : (fun z ↦ smoothWt lam F z j) =
        trigPolyMultiplier 1 (oscOseenTimeSymbol lam) F.I (fun k ↦ gMode F k j) :=
      funext fun z ↦ smoothWt_eq_oscMultiplier lam F z j
    obtain ⟨hm, hb⟩ := (hall lam hlam F.I (fun k ↦ gMode F k j)).2.2.2.2.1
    rw [heq]
    refine ⟨hm, hb.trans ?_⟩
    have hnn : 0 ≤ Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := by positivity
    calc Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
          lpNorm (trigPolyEval 1 F.I (fun k ↦ gMode F k j))
            (ENNReal.ofReal q) (torusSpaceMeasure 1)
        ≤ Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
            (Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul_of_nonneg_left (hG_coord_le j) hnn
      _ = (Cg * Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
  obtain ⟨hWt_mem, hWt_sum⟩ := memLp_and_lpNorm_piLp_le_sum hq.le fun j ↦ (hWt_coord j).1
  have hWt_le : lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      (3 * Cg * Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
        lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    calc lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1)
        ≤ ∑ j : Fin 3, lpNorm (fun z ↦ smoothWt lam F z j)
            (ENNReal.ofReal q) (torusSpaceMeasure 1) := hWt_sum
      _ ≤ ∑ _j : Fin 3, (Cg * Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          Finset.sum_le_sum fun j _ ↦ (hWt_coord j).2
      _ = (3 * Cg * Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
          simp; ring
  -- 2. Spatial Hessian `smoothD2u`
  have hD2u_coord : ∀ p : Fin 3 × Fin 3 × Fin 3,
      MemLp (fun z ↦ smoothD2u lam F z p) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      lpNorm (fun z ↦ smoothD2u lam F z p) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        (Cg * (C3 + Call) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
          lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun ⟨j, a, b⟩ ↦ by
    let g0 : ℤ → 𝓢(Euclid3, ℂ) := fun _ ↦ if (0 : ℤ) ∈ F.I then gMode F 0 j else 0
    have heq : (fun z ↦ smoothD2u lam F z (j, a, b)) =
        trigPolySpatialMultiplier 1 (stationaryOseenHessSymbol lam a b) {0} g0 +
          trigPolyMultiplier 1 (oscOseenHessSymbol lam a b) F.I (fun k ↦ gMode F k j) :=
      funext fun z ↦ smoothD2u_eq_steady_add_osc lam F z j a b
    obtain ⟨hm_st, hb_st⟩ := memLp_and_lpNorm_trigPolySpatialMultiplier_le 1 hq.le
      (hstat_hess a b) {0} g0
    rw [← torusSpaceMeasure_def] at hm_st hb_st
    obtain ⟨_, hb_steady⟩ := memLp_and_lpNorm_trigPolySteadyEval_le 1 hq.le
      F.I (fun k ↦ gMode F k j)
    rw [← torusSpaceMeasure_def] at hb_steady
    have hst_eval : trigPolyEval 1 {0} g0 = trigPolySteadyEval 1 F.I (fun k ↦ gMode F k j) :=
      trigPolyEval_singleton_zero_eq_steady F.I (fun k ↦ gMode F k j)
    rw [hst_eval] at hb_st
    obtain ⟨hm_osc, hb_osc⟩ := (hall lam hlam F.I (fun k ↦ gMode F k j)).2.2.2.2.2.1 a b
    rw [heq]
    refine ⟨hm_st.add hm_osc, ?_⟩
    have hadd := lpNorm_add_le_of_one_le hq.le hm_st hm_osc
    have hst_bound :
        lpNorm (trigPolySpatialMultiplier 1 (stationaryOseenHessSymbol lam a b) {0} g0)
          (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      calc lpNorm (trigPolySpatialMultiplier 1 (stationaryOseenHessSymbol lam a b) {0} g0)
            (ENNReal.ofReal q) (torusSpaceMeasure 1)
          ≤ C3 * lpNorm (trigPolySteadyEval 1 F.I (fun k ↦ gMode F k j))
              (ENNReal.ofReal q) (torusSpaceMeasure 1) := hb_st
        _ ≤ C3 * lpNorm (trigPolyEval 1 F.I (fun k ↦ gMode F k j))
              (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
            mul_le_mul_of_nonneg_left hb_steady hC3_pos.le
        _ ≤ C3 * (Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
            mul_le_mul_of_nonneg_left (hG_coord_le j) hC3_pos.le
        _ = C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    have hosc_bound : lpNorm (trigPolyMultiplier 1 (oscOseenHessSymbol lam a b) F.I
          (fun k ↦ gMode F k j))
        (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        (Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) * Cg *
          lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have hnn : 0 ≤ Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := by positivity
      calc lpNorm (trigPolyMultiplier 1 (oscOseenHessSymbol lam a b) F.I (fun k ↦ gMode F k j))
            (ENNReal.ofReal q) (torusSpaceMeasure 1)
          ≤ Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
              lpNorm (trigPolyEval 1 F.I (fun k ↦ gMode F k j))
                (ENNReal.ofReal q) (torusSpaceMeasure 1) := hb_osc
        _ ≤ Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
              (Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
            mul_le_mul_of_nonneg_left (hG_coord_le j) hnn
        _ = (Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) * Cg *
              lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    have hnn_F : 0 ≤ lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := lpNorm_nonneg
    have hC3P : C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        C3 * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) * Cg *
          lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have hCg_nn : 0 ≤ Cg := by positivity
      calc C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)
          = 1 * (C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by ring
        _ ≤ oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
              (C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
            mul_le_mul_of_nonneg_right hP1 (by positivity)
        _ = C3 * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) * Cg *
              lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    linarith
  obtain ⟨hD2u_mem, hD2u_sum⟩ := memLp_and_lpNorm_piLp_le_sum hq.le fun p ↦ (hD2u_coord p).1
  have hD2u_le : lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      (27 * Cg * (C3 + Call) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
        lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    calc lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1)
        ≤ ∑ p : Fin 3 × Fin 3 × Fin 3,
            lpNorm (fun z ↦ smoothD2u lam F z p) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          hD2u_sum
      _ ≤ ∑ _p : Fin 3 × Fin 3 × Fin 3,
            (Cg * (C3 + Call) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
              lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          Finset.sum_le_sum fun p _ ↦ (hD2u_coord p).2
      _ = (27 * Cg * (C3 + Call) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
          simp; ring
  -- 3. Oseen drift term `lam * gradCol (smoothDu) 0`
  have hDr_coord : ∀ j : Fin 3,
      MemLp (fun z ↦ (lam : ℂ) * smoothDu lam F z (j, 0))
        (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      lpNorm (fun z ↦ (lam : ℂ) * smoothDu lam F z (j, 0))
        (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        (Cg * (C3 + Call) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
          lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun j ↦ by
    let g0 : ℤ → 𝓢(Euclid3, ℂ) := fun _ ↦ if (0 : ℤ) ∈ F.I then gMode F 0 j else 0
    have heq : (fun z ↦ (lam : ℂ) * smoothDu lam F z (j, 0)) =
        trigPolySpatialMultiplier 1 (stationaryOseenDriftSymbol lam) {0} g0 +
          trigPolyMultiplier 1 (oscOseenDriftSymbol lam) F.I (fun k ↦ gMode F k j) :=
      funext fun z ↦ lam_mul_smoothDu_zero_eq_steady_add_osc lam F z j
    obtain ⟨hm_st, hb_st⟩ := memLp_and_lpNorm_trigPolySpatialMultiplier_le 1 hq.le
      hstat_drift {0} g0
    rw [← torusSpaceMeasure_def] at hm_st hb_st
    obtain ⟨_, hb_steady⟩ := memLp_and_lpNorm_trigPolySteadyEval_le 1 hq.le
      F.I (fun k ↦ gMode F k j)
    rw [← torusSpaceMeasure_def] at hb_steady
    have hst_eval : trigPolyEval 1 {0} g0 = trigPolySteadyEval 1 F.I (fun k ↦ gMode F k j) :=
      trigPolyEval_singleton_zero_eq_steady F.I (fun k ↦ gMode F k j)
    rw [hst_eval] at hb_st
    obtain ⟨hm_osc, hb_osc⟩ := (hall lam hlam F.I (fun k ↦ gMode F k j)).2.2.2.2.2.2
    rw [heq]
    refine ⟨hm_st.add hm_osc, ?_⟩
    have hadd := lpNorm_add_le_of_one_le hq.le hm_st hm_osc
    have hst_bound :
        lpNorm (trigPolySpatialMultiplier 1 (stationaryOseenDriftSymbol lam) {0} g0)
          (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      calc lpNorm (trigPolySpatialMultiplier 1 (stationaryOseenDriftSymbol lam) {0} g0)
            (ENNReal.ofReal q) (torusSpaceMeasure 1)
          ≤ C3 * lpNorm (trigPolySteadyEval 1 F.I (fun k ↦ gMode F k j))
              (ENNReal.ofReal q) (torusSpaceMeasure 1) := hb_st
        _ ≤ C3 * lpNorm (trigPolyEval 1 F.I (fun k ↦ gMode F k j))
              (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
            mul_le_mul_of_nonneg_left hb_steady hC3_pos.le
        _ ≤ C3 * (Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
            mul_le_mul_of_nonneg_left (hG_coord_le j) hC3_pos.le
        _ = C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    have hosc_bound : lpNorm (trigPolyMultiplier 1 (oscOseenDriftSymbol lam) F.I
          (fun k ↦ gMode F k j))
        (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        (Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) * Cg *
          lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have hnn : 0 ≤ Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) := by positivity
      calc lpNorm (trigPolyMultiplier 1 (oscOseenDriftSymbol lam) F.I (fun k ↦ gMode F k j))
            (ENNReal.ofReal q) (torusSpaceMeasure 1)
          ≤ Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
              lpNorm (trigPolyEval 1 F.I (fun k ↦ gMode F k j))
                (ENNReal.ofReal q) (torusSpaceMeasure 1) := hb_osc
        _ ≤ Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
              (Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
            mul_le_mul_of_nonneg_left (hG_coord_le j) hnn
        _ = (Call * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) * Cg *
              lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    have hnn_F : 0 ≤ lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := lpNorm_nonneg
    have hC3P : C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        C3 * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) * Cg *
          lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have hCg_nn : 0 ≤ Cg := by positivity
      calc C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)
          = 1 * (C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by ring
        _ ≤ oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
              (C3 * Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
            mul_le_mul_of_nonneg_right hP1 (by positivity)
        _ = C3 * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) * Cg *
              lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    linarith
  have hDr_vec : MemLp (fun z ↦ (lam : ℂ) • gradCol (smoothDu lam F z) 0)
      (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
      lpNorm (fun z ↦ (lam : ℂ) • gradCol (smoothDu lam F z) 0)
        (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        (3 * Cg * (C3 + Call) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
          lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    obtain ⟨hm, hs⟩ := memLp_and_lpNorm_piLp_le_sum hq.le
      (u := fun z ↦ (lam : ℂ) • gradCol (smoothDu lam F z) 0) fun j ↦ by
      simpa only [PiLp.smul_apply, gradCol_apply, smul_eq_mul] using (hDr_coord j).1
    refine ⟨hm, ?_⟩
    calc lpNorm (fun z ↦ (lam : ℂ) • gradCol (smoothDu lam F z) 0)
          (ENNReal.ofReal q) (torusSpaceMeasure 1)
        ≤ ∑ j : Fin 3, lpNorm (fun z ↦ (lam : ℂ) * smoothDu lam F z (j, 0))
            (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
          simpa only [PiLp.smul_apply, gradCol_apply, smul_eq_mul] using hs
      _ ≤ ∑ _j : Fin 3, (Cg * (C3 + Call) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          Finset.sum_le_sum fun j _ ↦ (hDr_coord j).2
      _ = (3 * Cg * (C3 + Call) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
          simp; ring
  have hGrad0_mem : MemLp (fun z ↦ gradCol (smoothDu lam F z) 0)
      (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    have heq : (fun z ↦ gradCol (smoothDu lam F z) 0) =
        ((lam : ℂ)⁻¹) • (fun z ↦ (lam : ℂ) • gradCol (smoothDu lam F z) 0) := by
      ext z j
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
      simp [inv_mul_cancel_left₀ hlamC]
    rw [heq]
    exact hDr_vec.1.const_smul _
  have hDr_scale : lam * lpNorm (fun z ↦ gradCol (smoothDu lam F z) 0)
      (ENNReal.ofReal q) (torusSpaceMeasure 1) =
      lpNorm (fun z ↦ (lam : ℂ) • gradCol (smoothDu lam F z) 0)
        (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    change lam * (eLpNorm (fun z ↦ gradCol (smoothDu lam F z) 0)
        (ENNReal.ofReal q) (torusSpaceMeasure 1)).toReal =
      (eLpNorm ((lam : ℂ) • fun z ↦ gradCol (smoothDu lam F z) 0)
        (ENNReal.ofReal q) (torusSpaceMeasure 1)).toReal
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hlam.le, ENNReal.toReal_ofReal hlam.le]
  refine ⟨hWt_mem, hD2u_mem, hGrad0_mem, hDp_mem, hG_mem, ?_⟩
  rw [hDr_scale]
  have hnn_F : 0 ≤ lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := lpNorm_nonneg
  have hG_P : Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      Cg * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
        lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    have hCg_nn : 0 ≤ Cg := by positivity
    calc Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)
        = 1 * (Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by ring
      _ ≤ oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
            (Cg * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul_of_nonneg_right hP1 (by positivity)
      _ = Cg * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
  have hDp_P : (9 * C3) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      (9 * C3) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
        lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    calc (9 * C3) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)
        = 1 * ((9 * C3) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by ring
      _ ≤ oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
            ((9 * C3) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul_of_nonneg_right hP1 (by positivity)
      _ = (9 * C3) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
  have hsum_all :
      lpNorm (smoothG F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
        lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
        lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
        lpNorm (fun z ↦ (lam : ℂ) • gradCol (smoothDu lam F z) 0)
          (ENNReal.ofReal q) (torusSpaceMeasure 1) +
        lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      ((Cg + 3 * Cg * Call + 27 * Cg * (C3 + Call) + 3 * Cg * (C3 + Call) + 9 * C3) *
        oseenThetaPoly (lam ^ 2 / (2 * Real.pi))) *
        lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    linarith [hG_le, hWt_le, hD2u_le, hDr_vec.2, hDp_le, hG_P, hDp_P]
  simpa only [C₀, Cg] using hsum_all

/-- Master bundled unit-period ($\mathcal{T} = 1$) a priori estimate for the smooth Oseen solution:
global maximal $L^q$ regularity plus all four conditional mixed $L^q_t L^r_x$ estimates with a
single constant $C_0 P(\lambda^2 / (2\pi))$. -/
theorem exists_smooth_oseen_unit_period_bounds {q : ℝ} (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (lam : ℝ), 0 < lam →
        let C : ℝ := C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
        ∀ F : AnnulusTrigPoly,
          MemLp (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
          MemLp (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
          MemLp (fun z ↦ gradCol (smoothDu lam F z) 0) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
          MemLp (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ∧
          (lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            lam * lpNorm (fun z ↦ gradCol (smoothDu lam F z) 0)
              (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
            C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (q < 4 →
            MemMixedTorusSpaceLp 1 q (4 * q / (4 - q)) (smoothDu lam F) ∧
            lam ^ (1 / 4 : ℝ) *
              mixedTorusSpaceLpNorm 1 q (4 * q / (4 - q)) (smoothDu lam F) ≤
              C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (q < 3 →
            MemMixedTorusSpaceLp 1 q (3 * q / (3 - q)) (smoothDu lam F) ∧
            MemMixedTorusSpaceLp 1 q (3 * q / (3 - q)) (smoothP F) ∧
            mixedTorusSpaceLpNorm 1 q (3 * q / (3 - q)) (smoothDu lam F) +
              mixedTorusSpaceLpNorm 1 q (3 * q / (3 - q)) (smoothP F) ≤
              C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (q < 2 →
            MemMixedTorusSpaceLp 1 q (2 * q / (2 - q)) (smoothU lam F) ∧
            lam ^ (1 / 2 : ℝ) *
              mixedTorusSpaceLpNorm 1 q (2 * q / (2 - q)) (smoothU lam F) ≤
              C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) ∧
          (q < 3 / 2 →
            MemMixedTorusSpaceLp 1 q (3 * q / (3 - 2 * q)) (smoothU lam F) ∧
            mixedTorusSpaceLpNorm 1 q (3 * q / (3 - 2 * q)) (smoothU lam F) ≤
              C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨Cm, hCm_pos, hmax⟩ := exists_smooth_oseen_maxreg_bound hq
  -- Extract conditional slice constants once, depending only on `q`
  have hC4_ex : ∃ C4 : ℝ, 0 < C4 ∧
      (q < 4 → ∀ (lam : ℝ), 0 < lam → ∀ (v g : 𝓢(Euclid3, ℂ)),
        (∀ ξ : Euclid3, 𝓕 (g : Euclid3 → ℂ) ξ =
          stationaryOseenDisp3D lam ξ * 𝓕 (v : Euclid3 → ℂ) ξ) →
        ∀ j : Fin 3,
          lam ^ (1 / 4 : ℝ) *
            lpNorm (fun x ↦ fderiv ℝ (v : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)))
              (ENNReal.ofReal (4 * q / (4 - q))) volume ≤
            C4 * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume) := by
    by_cases hq4 : q < 4
    · obtain ⟨C4, hC4_pos, h4⟩ := exists_stationary_oseen_grad_potential_bound hq hq4
      exact ⟨C4, hC4_pos, fun _ ↦ h4⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hq4 h).elim⟩
  have hC3m_ex : ∃ C3m : ℝ, 0 < C3m ∧
      (q < 3 → ∀ u : Euclid3 → Mat3C, ContDiff ℝ 1 u →
        MemLp u (ENNReal.ofReal q) volume → MemLp (fderiv ℝ u) (ENNReal.ofReal q) volume →
        MemLp u (ENNReal.ofReal (3 * q / (3 - q))) volume ∧
        lpNorm u (ENNReal.ofReal (3 * q / (3 - q))) volume ≤
          C3m * lpNorm (fderiv ℝ u) (ENNReal.ofReal q) volume) := by
    by_cases hq3 : q < 3
    · obtain ⟨C3m, hpos, h3⟩ :=
        PaperLib.Analysis.Sobolev.exists_wholeSpace_sobolev_bound (E := Euclid3) (F := Mat3C)
          volume hq.le (by simpa [finrank_euclideanSpace_fin] using hq3)
      exact ⟨C3m, hpos, fun _ ↦ by simpa [finrank_euclideanSpace_fin] using h3⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hq3 h).elim⟩
  have hC3c_ex : ∃ C3c : ℝ, 0 < C3c ∧
      (q < 3 → ∀ u : Euclid3 → ℂ, ContDiff ℝ 1 u →
        MemLp u (ENNReal.ofReal q) volume → MemLp (fderiv ℝ u) (ENNReal.ofReal q) volume →
        MemLp u (ENNReal.ofReal (3 * q / (3 - q))) volume ∧
        lpNorm u (ENNReal.ofReal (3 * q / (3 - q))) volume ≤
          C3c * lpNorm (fderiv ℝ u) (ENNReal.ofReal q) volume) := by
    by_cases hq3 : q < 3
    · obtain ⟨C3c, hpos, h3⟩ :=
        PaperLib.Analysis.Sobolev.exists_wholeSpace_sobolev_bound (E := Euclid3) (F := ℂ)
          volume hq.le (by simpa [finrank_euclideanSpace_fin] using hq3)
      exact ⟨C3c, hpos, fun _ ↦ by simpa [finrank_euclideanSpace_fin] using h3⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hq3 h).elim⟩
  have hC2_ex : ∃ C2 : ℝ, 0 < C2 ∧
      (q < 2 → ∀ (lam : ℝ), 0 < lam → ∀ (v g : 𝓢(Euclid3, ℂ)),
        (∀ ξ : Euclid3, 𝓕 (g : Euclid3 → ℂ) ξ =
          stationaryOseenDisp3D lam ξ * 𝓕 (v : Euclid3 → ℂ) ξ) →
        lam ^ (1 / 2 : ℝ) *
          lpNorm (v : Euclid3 → ℂ) (ENNReal.ofReal (2 * q / (2 - q))) volume ≤
          C2 * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume) := by
    by_cases hq2 : q < 2
    · obtain ⟨C2, hpos, h2⟩ := exists_stationary_oseen_vel_potential_bound hq hq2
      exact ⟨C2, hpos, fun _ ↦ h2⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hq2 h).elim⟩
  have hC32_ex : ∃ C32 : ℝ, 0 < C32 ∧
      (q < 3 / 2 → ∀ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C),
        ContDiff ℝ 1 u → ContDiff ℝ 1 Du →
        (∀ x, ‖fderiv ℝ u x‖ ≤ ‖Du x‖) → (∀ x, ‖fderiv ℝ Du x‖ ≤ ‖D2u x‖) →
        MemLp u (ENNReal.ofReal q) volume → MemLp Du (ENNReal.ofReal q) volume →
        MemLp D2u (ENNReal.ofReal q) volume →
        MemLp u (ENNReal.ofReal (3 * q / (3 - 2 * q))) volume ∧
        lpNorm u (ENNReal.ofReal (3 * q / (3 - 2 * q))) volume ≤
          C32 * lpNorm D2u (ENNReal.ofReal q) volume) := by
    by_cases hq32 : q < 3 / 2
    · obtain ⟨C32, hpos, h32⟩ :=
        PaperLib.Analysis.Sobolev.exists_wholeSpace_sobolev_second_order_bound
          (E := Euclid3) (F := Vec3C) (G := Mat3C) (H := Hess3C) volume hq.le
          (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)
      exact ⟨C32, hpos, fun _ ↦ by simpa [finrank_euclideanSpace_fin] using h32⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hq32 h).elim⟩
  obtain ⟨C4, hC4_pos, hC4⟩ := hC4_ex
  obtain ⟨C3m, hC3m_pos, hC3m⟩ := hC3m_ex
  obtain ⟨C3c, hC3c_pos, hC3c⟩ := hC3c_ex
  obtain ⟨C2, hC2_pos, hC2⟩ := hC2_ex
  obtain ⟨C32, hC32_pos, hC32⟩ := hC32_ex
  let K : ℝ := max (max (max (1 : ℝ) (9 * C4)) (max C3m C3c)) (max (3 * C2) C32)
  have hK1 : 1 ≤ K :=
    (le_max_left 1 (9 * C4)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK4 : 9 * C4 ≤ K :=
    (le_max_right 1 (9 * C4)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK3m : C3m ≤ K :=
    (le_max_left C3m C3c).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hK3c : C3c ≤ K :=
    (le_max_right C3m C3c).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hK2 : 3 * C2 ≤ K := (le_max_left (3 * C2) C32).trans (le_max_right _ _)
  have hK32 : C32 ≤ K := (le_max_right (3 * C2) C32).trans (le_max_right _ _)
  refine ⟨K * Cm, by positivity, fun lam hlam F ↦ ?_⟩
  obtain ⟨hWt_m, hD2u_m, hDr_m, hDp_m, hG_m, htot⟩ := hmax lam hlam F
  set P : ℝ := oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
  have hP_pos : 0 < P := oseenThetaPoly_pos (by positivity)
  have hF_nn : 0 ≤ lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := lpNorm_nonneg
  have hH_mem : MemLp (smoothG F - smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
    hG_m.sub hWt_m
  have hH_le : lpNorm (smoothG F - smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    have hsub := lpNorm_sub_le_of_one_le hq.le hG_m hWt_m
    have hnn1 : 0 ≤ lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
      lpNorm_nonneg
    have hnn2 : 0 ≤ lam * lpNorm (fun z ↦ gradCol (smoothDu lam F z) 0)
        (ENNReal.ofReal q) (torusSpaceMeasure 1) := mul_nonneg hlam.le lpNorm_nonneg
    have hnn3 : 0 ≤ lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) := lpNorm_nonneg
    linarith
  have hD2u_Dp_le : lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
      lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    have hnn1 : 0 ≤ lpNorm (smoothG F) (ENNReal.ofReal q) (torusSpaceMeasure 1) := lpNorm_nonneg
    have hnn2 : 0 ≤ lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
      lpNorm_nonneg
    have hnn3 : 0 ≤ lam * lpNorm (fun z ↦ gradCol (smoothDu lam F z) 0)
        (ENNReal.ofReal q) (torusSpaceMeasure 1) := mul_nonneg hlam.le lpNorm_nonneg
    linarith
  have hD2u_le : lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    linarith [lpNorm_nonneg (f := smoothDp F) (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)]
  refine ⟨hWt_m, hD2u_m, hDr_m, hDp_m, ?_, fun hq4 ↦ ?_, fun hq3 ↦ ?_, fun hq2 ↦ ?_,
    fun hq32 ↦ ?_⟩
  · -- Global maximal regularity sum
    have hG_nn : 0 ≤ lpNorm (smoothG F) (ENNReal.ofReal q) (torusSpaceMeasure 1) := lpNorm_nonneg
    have h1 : Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        K * Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have hCmP : 0 ≤ Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
        by positivity
      nlinarith
    linarith
  · -- Regime q < 4: Du in L^q_t L^{4q/(4-q)}_x
    set r4 : ℝ := 4 * q / (4 - q)
    have hr4_ge1 : 1 ≤ r4 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 - q)]; linarith
    have hr4_pos : 0 < r4 := by positivity
    have hlam14_pos : 0 < lam ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlam _
    have hslice4 : ∀ t : AddCircle (1 : ℝ),
        lpNorm (fun x ↦ smoothDu lam F (t, x)) (ENNReal.ofReal r4) volume ≤
          ((9 * C4) / lam ^ (1 / 4 : ℝ)) *
            lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x)) (ENNReal.ofReal q) volume := by
      intro t
      have hcoord : ∀ p : Fin 3 × Fin 3,
          lam ^ (1 / 4 : ℝ) *
            lpNorm (fun x ↦ smoothDu lam F (t, x) p) (ENNReal.ofReal r4) volume ≤
            C4 * lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
              (ENNReal.ofReal q) volume := fun ⟨j, a⟩ ↦ by
        have hpot := hC4 hq4 lam hlam (smoothUSlice lam F t j) (smoothHSlice lam F t j)
          (fourier_smoothHSlice_eq_stationaryDisp lam F t j) a
        have hlhs : (fun x : Euclid3 ↦ fderiv ℝ (smoothUSlice lam F t j : Euclid3 → ℂ) x
            (EuclideanSpace.single a (1 : ℝ))) = fun x ↦ smoothDu lam F (t, x) (j, a) :=
          funext fun x ↦ fderiv_smoothUSlice_single lam F t j a x
        have hrhs_le : lpNorm (smoothHSlice lam F t j : Euclid3 → ℂ) (ENNReal.ofReal q) volume ≤
            lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x)) (ENNReal.ofReal q) volume := by
          have hmem_slice : MemLp (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
              (ENNReal.ofReal q) volume := by
            refine (memLp_and_lpNorm_piLp_le_sum hq.le fun i ↦ ?_).1
            have heq : (fun x ↦ (smoothG F - smoothWt lam F) (t, x) i) =
                fun x ↦ trigPolyEval 1 F.I (fun k ↦ gMode F k i) (t, x) -
                  trigPolyEval 1 F.I (fun k ↦ wtMode lam F k i) (t, x) := by
              ext x; simp [Pi.sub_apply, PiLp.sub_apply]
            rw [heq]
            exact (memLp_trigPolyEval_slice F.I _ t _).sub (memLp_trigPolyEval_slice F.I _ t _)
          refine ENNReal.toReal_mono hmem_slice.eLpNorm_lt_top.ne
            (eLpNorm_mono (smoothHSlice lam F t j).continuous.aestronglyMeasurable fun x ↦ ?_)
          rw [smoothHSlice_apply]
          exact PiLp.norm_apply_le ((smoothG F - smoothWt lam F) (t, x)) j
        rw [hlhs] at hpot
        exact hpot.trans (mul_le_mul_of_nonneg_left hrhs_le hC4_pos.le)
      have hsum_le := (memLp_and_lpNorm_piLp_le_sum hr4_ge1
        (u := fun x ↦ smoothDu lam F (t, x)) fun p : Fin 3 × Fin 3 ↦ by
          simp_rw [smoothDu_apply]
          exact memLp_trigPolyEval_slice F.I (fun k ↦ duMode lam F k p.1 p.2) t _).2
      have hmul : lam ^ (1 / 4 : ℝ) *
          lpNorm (fun x ↦ smoothDu lam F (t, x)) (ENNReal.ofReal r4) volume ≤
          9 * C4 * lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
            (ENNReal.ofReal q) volume := by
        calc lam ^ (1 / 4 : ℝ) *
              lpNorm (fun x ↦ smoothDu lam F (t, x)) (ENNReal.ofReal r4) volume
            ≤ lam ^ (1 / 4 : ℝ) * ∑ p : Fin 3 × Fin 3,
                lpNorm (fun x ↦ smoothDu lam F (t, x) p) (ENNReal.ofReal r4) volume :=
              mul_le_mul_of_nonneg_left hsum_le hlam14_pos.le
          _ = ∑ p : Fin 3 × Fin 3, lam ^ (1 / 4 : ℝ) *
                lpNorm (fun x ↦ smoothDu lam F (t, x) p) (ENNReal.ofReal r4) volume :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _p : Fin 3 × Fin 3, C4 *
                lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
                  (ENNReal.ofReal q) volume :=
              Finset.sum_le_sum fun p _ ↦ hcoord p
          _ = 9 * C4 * lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
                (ENNReal.ofReal q) volume := by
              simp; ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam14_pos, mul_comm]
      exact hmul
    obtain ⟨hmix, hnb⟩ := memMixed_and_norm_le_of_slice_bound hq0 hr4_pos
      (by positivity) (continuous_smoothDu lam F)
      (fun t ↦ memLp_smoothDu_slice lam F t hr4_ge1) hH_mem hslice4
    refine ⟨hmix, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hnb hlam14_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hlam14_pos.ne'] at hmul
    calc lam ^ (1 / 4 : ℝ) * mixedTorusSpaceLpNorm 1 q r4 (smoothDu lam F)
        ≤ (9 * C4) * lpNorm (smoothG F - smoothWt lam F)
            (ENNReal.ofReal q) (torusSpaceMeasure 1) := hmul
      _ ≤ K * (Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul hK4 hH_le lpNorm_nonneg (by positivity)
      _ = K * Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
  · -- Regime q < 3: Du and p in L^q_t L^{3q/(3-q)}_x
    set r3 : ℝ := 3 * q / (3 - q)
    have hr3_ge1 : 1 ≤ r3 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 3 - q)]; linarith
    have hr3_pos : 0 < r3 := by positivity
    have hslice_Du : ∀ t : AddCircle (1 : ℝ),
        lpNorm (fun x ↦ smoothDu lam F (t, x)) (ENNReal.ofReal r3) volume ≤
          C3m * lpNorm (fun x ↦ smoothD2u lam F (t, x)) (ENNReal.ofReal q) volume := fun t ↦ by
      have hcd : ContDiff ℝ 1 (fun x ↦ smoothDu lam F (t, x)) :=
        (contDiff_smoothDu_slice lam F t).of_le (by simp)
      have hfd_cont : Continuous (fderiv ℝ (fun x ↦ smoothDu lam F (t, x))) :=
        (contDiff_one_iff_fderiv.1 hcd).2
      have hfd_mem : MemLp (fderiv ℝ (fun x ↦ smoothDu lam F (t, x)))
          (ENNReal.ofReal q) volume :=
        (memLp_smoothD2u_slice lam F t hq.le).mono hfd_cont.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ opNorm_fderiv_smoothDu_slice_le lam F t x)
      have hsob := (hC3m hq3 (fun x ↦ smoothDu lam F (t, x)) hcd
        (memLp_smoothDu_slice lam F t hq.le) hfd_mem).2
      have hfd_le : lpNorm (fderiv ℝ (fun x ↦ smoothDu lam F (t, x)))
          (ENNReal.ofReal q) volume ≤
          lpNorm (fun x ↦ smoothD2u lam F (t, x)) (ENNReal.ofReal q) volume :=
        ENNReal.toReal_mono (memLp_smoothD2u_slice lam F t hq.le).eLpNorm_lt_top.ne
          (eLpNorm_mono hfd_cont.aestronglyMeasurable fun x ↦
            opNorm_fderiv_smoothDu_slice_le lam F t x)
      exact hsob.trans (mul_le_mul_of_nonneg_left hfd_le hC3m_pos.le)
    have hslice_P : ∀ t : AddCircle (1 : ℝ),
        lpNorm (fun x ↦ smoothP F (t, x)) (ENNReal.ofReal r3) volume ≤
          C3c * lpNorm (fun x ↦ smoothDp F (t, x)) (ENNReal.ofReal q) volume := fun t ↦ by
      have hcd : ContDiff ℝ 1 (fun x ↦ smoothP F (t, x)) :=
        (contDiff_smoothP_slice F t).of_le (by simp)
      have hfd_cont : Continuous (fderiv ℝ (fun x ↦ smoothP F (t, x))) :=
        (contDiff_one_iff_fderiv.1 hcd).2
      have hfd_mem : MemLp (fderiv ℝ (fun x ↦ smoothP F (t, x)))
          (ENNReal.ofReal q) volume :=
        (memLp_smoothDp_slice F t hq.le).mono hfd_cont.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ opNorm_fderiv_smoothP_slice_le F t x)
      have hsob := (hC3c hq3 (fun x ↦ smoothP F (t, x)) hcd
        (memLp_smoothP_slice F t) hfd_mem).2
      have hfd_le : lpNorm (fderiv ℝ (fun x ↦ smoothP F (t, x)))
          (ENNReal.ofReal q) volume ≤
          lpNorm (fun x ↦ smoothDp F (t, x)) (ENNReal.ofReal q) volume :=
        ENNReal.toReal_mono (memLp_smoothDp_slice F t hq.le).eLpNorm_lt_top.ne
          (eLpNorm_mono hfd_cont.aestronglyMeasurable fun x ↦
            opNorm_fderiv_smoothP_slice_le F t x)
      exact hsob.trans (mul_le_mul_of_nonneg_left hfd_le hC3c_pos.le)
    obtain ⟨hmix_Du, hnb_Du⟩ := memMixed_and_norm_le_of_slice_bound hq0 hr3_pos hC3m_pos.le
      (continuous_smoothDu lam F) (fun t ↦ memLp_smoothDu_slice lam F t hr3_ge1) hD2u_m hslice_Du
    obtain ⟨hmix_P, hnb_P⟩ := memMixed_and_norm_le_of_slice_bound hq0 hr3_pos hC3c_pos.le
      (continuous_smoothP F) (fun t ↦ memLp_smoothP_slice F t) hDp_m hslice_P
    refine ⟨hmix_Du, hmix_P, ?_⟩
    calc mixedTorusSpaceLpNorm 1 q r3 (smoothDu lam F) +
          mixedTorusSpaceLpNorm 1 q r3 (smoothP F)
        ≤ C3m * lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            C3c * lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          add_le_add hnb_Du hnb_P
      _ ≤ K * (lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hK3m lpNorm_nonneg)
            (mul_le_mul_of_nonneg_right hK3c lpNorm_nonneg)
      _ ≤ K * (Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul_of_nonneg_left hD2u_Dp_le (by positivity)
      _ = K * Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
  · -- Regime q < 2: u in L^q_t L^{2q/(2-q)}_x
    set r2 : ℝ := 2 * q / (2 - q)
    have hr2_ge1 : 1 ≤ r2 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 - q)]; linarith
    have hr2_pos : 0 < r2 := by positivity
    have hlam12_pos : 0 < lam ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlam _
    have hslice2 : ∀ t : AddCircle (1 : ℝ),
        lpNorm (fun x ↦ smoothU lam F (t, x)) (ENNReal.ofReal r2) volume ≤
          ((3 * C2) / lam ^ (1 / 2 : ℝ)) *
            lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x)) (ENNReal.ofReal q) volume := by
      intro t
      have hcoord : ∀ j : Fin 3,
          lam ^ (1 / 2 : ℝ) *
            lpNorm (fun x ↦ smoothU lam F (t, x) j) (ENNReal.ofReal r2) volume ≤
            C2 * lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
              (ENNReal.ofReal q) volume := fun j ↦ by
        have hpot := hC2 hq2 lam hlam (smoothUSlice lam F t j) (smoothHSlice lam F t j)
          (fourier_smoothHSlice_eq_stationaryDisp lam F t j)
        have hlhs : (smoothUSlice lam F t j : Euclid3 → ℂ) =
            fun x ↦ smoothU lam F (t, x) j :=
          funext fun x ↦ smoothUSlice_apply lam F t j x
        have hrhs_le : lpNorm (smoothHSlice lam F t j : Euclid3 → ℂ) (ENNReal.ofReal q) volume ≤
            lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x)) (ENNReal.ofReal q) volume := by
          have hmem_slice : MemLp (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
              (ENNReal.ofReal q) volume := by
            refine (memLp_and_lpNorm_piLp_le_sum hq.le fun i ↦ ?_).1
            have heq : (fun x ↦ (smoothG F - smoothWt lam F) (t, x) i) =
                fun x ↦ trigPolyEval 1 F.I (fun k ↦ gMode F k i) (t, x) -
                  trigPolyEval 1 F.I (fun k ↦ wtMode lam F k i) (t, x) := by
              ext x; simp [Pi.sub_apply, PiLp.sub_apply]
            rw [heq]
            exact (memLp_trigPolyEval_slice F.I _ t _).sub (memLp_trigPolyEval_slice F.I _ t _)
          refine ENNReal.toReal_mono hmem_slice.eLpNorm_lt_top.ne
            (eLpNorm_mono (smoothHSlice lam F t j).continuous.aestronglyMeasurable fun x ↦ ?_)
          rw [smoothHSlice_apply]
          exact PiLp.norm_apply_le ((smoothG F - smoothWt lam F) (t, x)) j
        rw [hlhs] at hpot
        exact hpot.trans (mul_le_mul_of_nonneg_left hrhs_le hC2_pos.le)
      have hsum_le := (memLp_and_lpNorm_piLp_le_sum hr2_ge1
        (u := fun x ↦ smoothU lam F (t, x)) fun j : Fin 3 ↦ by
          simp_rw [smoothU_apply]
          exact memLp_trigPolyEval_slice F.I (fun k ↦ uMode lam F k j) t _).2
      have hmul : lam ^ (1 / 2 : ℝ) *
          lpNorm (fun x ↦ smoothU lam F (t, x)) (ENNReal.ofReal r2) volume ≤
          3 * C2 * lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
            (ENNReal.ofReal q) volume := by
        calc lam ^ (1 / 2 : ℝ) *
              lpNorm (fun x ↦ smoothU lam F (t, x)) (ENNReal.ofReal r2) volume
            ≤ lam ^ (1 / 2 : ℝ) * ∑ j : Fin 3,
                lpNorm (fun x ↦ smoothU lam F (t, x) j) (ENNReal.ofReal r2) volume :=
              mul_le_mul_of_nonneg_left hsum_le hlam12_pos.le
          _ = ∑ j : Fin 3, lam ^ (1 / 2 : ℝ) *
                lpNorm (fun x ↦ smoothU lam F (t, x) j) (ENNReal.ofReal r2) volume :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _j : Fin 3, C2 *
                lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
                  (ENNReal.ofReal q) volume :=
              Finset.sum_le_sum fun j _ ↦ hcoord j
          _ = 3 * C2 * lpNorm (fun x ↦ (smoothG F - smoothWt lam F) (t, x))
                (ENNReal.ofReal q) volume := by
              simp; ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam12_pos, mul_comm]
      exact hmul
    obtain ⟨hmix, hnb⟩ := memMixed_and_norm_le_of_slice_bound hq0 hr2_pos
      (by positivity) (continuous_smoothU lam F)
      (fun t ↦ memLp_smoothU_slice lam F t hr2_ge1) hH_mem hslice2
    refine ⟨hmix, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hnb hlam12_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hlam12_pos.ne'] at hmul
    calc lam ^ (1 / 2 : ℝ) * mixedTorusSpaceLpNorm 1 q r2 (smoothU lam F)
        ≤ (3 * C2) * lpNorm (smoothG F - smoothWt lam F)
            (ENNReal.ofReal q) (torusSpaceMeasure 1) := hmul
      _ ≤ K * (Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul hK2 hH_le lpNorm_nonneg (by positivity)
      _ = K * Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
  · -- Regime q < 3/2: u in L^q_t L^{3q/(3-2q)}_x
    set r32 : ℝ := 3 * q / (3 - 2 * q)
    have hr32_ge1 : 1 ≤ r32 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 3 - 2 * q)]; linarith
    have hr32_pos : 0 < r32 := by positivity
    have hslice32 : ∀ t : AddCircle (1 : ℝ),
        lpNorm (fun x ↦ smoothU lam F (t, x)) (ENNReal.ofReal r32) volume ≤
          C32 * lpNorm (fun x ↦ smoothD2u lam F (t, x)) (ENNReal.ofReal q) volume := fun t ↦
      (hC32 hq32 (fun x ↦ smoothU lam F (t, x)) (fun x ↦ smoothDu lam F (t, x))
        (fun x ↦ smoothD2u lam F (t, x))
        ((contDiff_smoothU_slice lam F t).of_le (by simp))
        ((contDiff_smoothDu_slice lam F t).of_le (by simp))
        (opNorm_fderiv_smoothU_slice_le lam F t)
        (opNorm_fderiv_smoothDu_slice_le lam F t)
        (memLp_smoothU_slice lam F t hq.le)
        (memLp_smoothDu_slice lam F t hq.le)
        (memLp_smoothD2u_slice lam F t hq.le)).2
    obtain ⟨hmix, hnb⟩ := memMixed_and_norm_le_of_slice_bound hq0 hr32_pos hC32_pos.le
      (continuous_smoothU lam F) (fun t ↦ memLp_smoothU_slice lam F t hr32_ge1) hD2u_m hslice32
    refine ⟨hmix, ?_⟩
    calc mixedTorusSpaceLpNorm 1 q r32 (smoothU lam F)
        ≤ C32 * lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) := hnb
      _ ≤ K * (Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul hK32 hD2u_le lpNorm_nonneg (by positivity)
      _ = K * Cm * P * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring

end SmoothOseenBounds

end TauCeti.PDE
