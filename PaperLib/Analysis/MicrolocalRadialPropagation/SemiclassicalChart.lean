module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalFrame
public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalParametrix

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic Chart Pullback and $C_b^\infty$ / Schwartz Transport on Adapted Atlases

This module constructs the logarithmic boundary coordinate map `AdaptedAtlas.chartMap` on each
chart of an `AdaptedAtlas ρ`, proves that chart extensions of compactly supported smooth functions
are $C_b^\infty$ on $\mathbb{R}^{n+1}$ (`AdaptedAtlas.isCbSmooth_chartExt`), lifts elements of
$\dot{C}^\infty(X; \mathbb{C})$ into Schwartz space $\mathcal{S}(\mathbb{R}^{n+1}, \mathbb{C})$
(`AdaptedAtlas.chartPullback`), and proves exact pushforward identities for smooth multipliers and
smooth $\mathrm{b}$-vector fields under `chartPullback`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartMap`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartMapInv`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartDom`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartPt`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.closedBox`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartExt`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.isCbSmooth_chartExt`: smooth functions supported
  inside `chartOpen i` extend to $C_b^\infty$ functions on $\mathbb{R}^{n+1}$.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartPullback`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chiPullback`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chi1Pullback`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chi2Pullback`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chi3Pullback`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartPullback_mulOnVanishing`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartPullback_bVectorFieldOnVanishing`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chiPullback_injective`.
-/

public section

noncomputable section

open Set Topology Filter MeasureTheory Finset
open scoped Manifold ContDiff SchwartzMap

namespace Microlocal

namespace SemiclassicalAnalysis

namespace AdaptedAtlas

universe u

private lemma eq_of_eqOn_closure {X : Type u} [TopologicalSpace X] {E : Type*}
    [TopologicalSpace E] [T2Space E] {s : Set X} {f g : X → E} {x : X}
    (hx : x ∈ closure s) (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hEq : EqOn f g s) :
    f x = g x := by
  have hcl : IsClosed {y : X | f y = g y} → x ∈ {y : X | f y = g y} := fun hc ↦
    closure_minimal hEq hc hx
  by_contra hne
  obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation hne
  have hmem : f ⁻¹' U ∩ g ⁻¹' V ∈ 𝓝 x :=
    Filter.inter_mem (hf.preimage_mem_nhds (hU.mem_nhds hfU))
      (hg.preimage_mem_nhds (hV.mem_nhds hgV))
  obtain ⟨y, ⟨hyU, hyV⟩, hys⟩ := mem_closure_iff_nhds.mp hx _ hmem
  exact Set.disjoint_left.mp hdisj hyU (hEq hys ▸ hyV)

private lemma e0_eq_single (n : ℕ) :
    e0 n = EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  ext a
  refine Fin.cases ?_ (fun j ↦ ?_) a
  · simp
  · simp [Fin.succ_ne_zero]

private lemma norm_e0 (n : ℕ) : ‖e0 n‖ = 1 := by
  rw [e0_eq_single]
  simp

private lemma norm_le_sum_abs_coord {d : ℕ} (v : TauCeti.CoordinateSpace d) :
    ‖v‖ ≤ ∑ a : Fin d, |v a| := by
  have hsum : v = ∑ a : Fin d, v a • EuclideanSpace.single a (1 : ℝ) := by
    ext b
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.smul_apply, PiLp.single_apply]
  conv_lhs => rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  simp

private lemma norm_iteratedFDeriv_clm_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {k : ℕ} (hk : 2 ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ k L x‖ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hf : fderiv ℝ (L : E → F) = fun _ ↦ L := funext fun y ↦ L.fderiv
  rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]

private lemma iteratedDeriv_real_exp (k : ℕ) (x : ℝ) :
    iteratedDeriv k Real.exp x = Real.exp x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv Real.exp = Real.exp from Real.deriv_exp]
    exact ih x

private lemma iteratedFDeriv_zero_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (t : E) :
    iteratedFDeriv ℝ k (fun _ : E ↦ (0 : F)) t = 0 := by
  cases k with
  | zero => ext; simp
  | succ k =>
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero k) (0 : F)) t

section ChartMap

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Logarithmic boundary chart coordinate map on $\mathbb{R}^{n+1}$: exponentiates the $0$-th
coordinate on boundary charts and is the identity on interior charts. -/
def chartMap (i : Fin A.card) (t : TauCeti.CoordinateSpace (n + 1)) :
    TauCeti.CoordinateSpace (n + 1) :=
  if A.isBdy i then t + (Real.exp (t 0) - t 0) • e0 n else t

/-- Inverse of `chartMap` on $\{z \mid z_0 > 0\}$: takes $\log$ of the $0$-th coordinate on
boundary charts and is the identity on interior charts. -/
def chartMapInv (i : Fin A.card) (z : TauCeti.CoordinateSpace (n + 1)) :
    TauCeti.CoordinateSpace (n + 1) :=
  if A.isBdy i then z + (Real.log (z 0) - z 0) • e0 n else z

/-- Open domain $\Omega_i = (\mathrm{chartMap}_i)^{-1}(\mathrm{box}_i) \subseteq
\mathbb{R}^{n+1}$ of chart `i` in logarithmic coordinates. -/
def chartDom (i : Fin A.card) : Set (TauCeti.CoordinateSpace (n + 1)) :=
  A.chartMap i ⁻¹' A.box i

/-- Manifold point corresponding to logarithmic coordinate `t` in chart `i`. -/
def chartPt (i : Fin A.card) (t : TauCeti.CoordinateSpace (n + 1)) : X :=
  (A.extChart i).symm (A.chartMap i t)

/-- Definitional unfolding of `chartPt i t` as `(A.extChart i).symm (A.chartMap i t)`. -/
lemma chartPt_eq (i : Fin A.card) (t : TauCeti.CoordinateSpace (n + 1)) :
    A.chartPt i t = (A.extChart i).symm (A.chartMap i t) := by
  unfold chartPt; rfl

@[simp] lemma chartMap_of_not_isBdy {i : Fin A.card} (hi : A.isBdy i = false)
    (t : TauCeti.CoordinateSpace (n + 1)) : A.chartMap i t = t := by
  simp [chartMap, hi]

@[simp] lemma chartMapInv_of_not_isBdy {i : Fin A.card} (hi : A.isBdy i = false)
    (z : TauCeti.CoordinateSpace (n + 1)) : A.chartMapInv i z = z := by
  simp [chartMapInv, hi]

@[simp] lemma chartMap_apply_zero_of_isBdy {i : Fin A.card} (hi : A.isBdy i = true)
    (t : TauCeti.CoordinateSpace (n + 1)) : A.chartMap i t 0 = Real.exp (t 0) := by
  simp [chartMap, hi]

@[simp] lemma chartMap_apply_succ (i : Fin A.card) (t : TauCeti.CoordinateSpace (n + 1))
    (j : Fin n) : A.chartMap i t j.succ = t j.succ := by
  unfold chartMap
  split_ifs <;> simp

@[simp] lemma chartMapInv_apply_zero_of_isBdy {i : Fin A.card} (hi : A.isBdy i = true)
    (z : TauCeti.CoordinateSpace (n + 1)) : A.chartMapInv i z 0 = Real.log (z 0) := by
  simp [chartMapInv, hi]

@[simp] lemma chartMapInv_apply_succ (i : Fin A.card) (z : TauCeti.CoordinateSpace (n + 1))
    (j : Fin n) : A.chartMapInv i z j.succ = z j.succ := by
  unfold chartMapInv
  split_ifs <;> simp

/-- Left-inverse identity `chartMapInv i (chartMap i t) = t` on $\mathbb{R}^{n+1}$. -/
lemma chartMapInv_chartMap (i : Fin A.card) (t : TauCeti.CoordinateSpace (n + 1)) :
    A.chartMapInv i (A.chartMap i t) = t := by
  cases hi : A.isBdy i
  · simp [hi]
  · ext a
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · simp [hi]
    · simp

/-- Right-inverse identity `chartMap i (chartMapInv i z) = z` on $\{z \mid z_0 > 0\}$. -/
lemma chartMap_chartMapInv (i : Fin A.card) {z : TauCeti.CoordinateSpace (n + 1)}
    (hz0 : 0 < z 0) : A.chartMap i (A.chartMapInv i z) = z := by
  cases hi : A.isBdy i
  · simp [hi]
  · ext a
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · simp [hi, Real.exp_log hz0]
    · simp

/-- Smoothness ($C^\infty$) of the logarithmic coordinate map `chartMap i` on $\mathbb{R}^{n+1}$. -/
lemma contDiff_chartMap (i : Fin A.card) : ContDiff ℝ ∞ (A.chartMap i) := by
  unfold chartMap
  split_ifs
  · have hp : ContDiff ℝ ∞ (fun t : TauCeti.CoordinateSpace (n + 1) ↦ t 0) :=
      (EuclideanSpace.proj (0 : Fin (n + 1)) :
        TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ).contDiff
    exact contDiff_id.add (((Real.contDiff_exp.comp hp).sub hp).smul contDiff_const)
  · exact contDiff_id

/-- Smoothness ($C^\infty$) of `chartMapInv i` on the open half-space $\{z \mid z_0 > 0\}$. -/
lemma contDiffOn_chartMapInv (i : Fin A.card) :
    ContDiffOn ℝ ∞ (A.chartMapInv i) {z : TauCeti.CoordinateSpace (n + 1) | 0 < z 0} := by
  unfold chartMapInv
  split_ifs
  · have hp : ContDiff ℝ ∞ (fun z : TauCeti.CoordinateSpace (n + 1) ↦ z 0) :=
      (EuclideanSpace.proj (0 : Fin (n + 1)) :
        TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ).contDiff
    have hlog : ContDiffOn ℝ ∞ (fun z : TauCeti.CoordinateSpace (n + 1) ↦ Real.log (z 0))
        {z | 0 < z 0} := fun z hz ↦ by
      have hlog_at : ContDiffAt ℝ ∞ Real.log (z 0) := Real.contDiffAt_log.mpr (ne_of_gt hz)
      exact hlog_at.comp_contDiffWithinAt z hp.contDiffWithinAt
    exact contDiffOn_id.add ((hlog.sub hp.contDiffOn).smul contDiffOn_const)
  · exact contDiffOn_id

/-- Membership criterion for the logarithmic chart domain `chartDom i`. -/
lemma mem_chartDom_iff (i : Fin A.card) {t : TauCeti.CoordinateSpace (n + 1)} :
    t ∈ A.chartDom i ↔ A.chartMap i t ∈ A.box i :=
  Iff.rfl

/-- The logarithmic chart domain `chartDom i` is open in $\mathbb{R}^{n+1}$. -/
lemma isOpen_chartDom (i : Fin A.card) : IsOpen (A.chartDom i) := by
  cases hi : A.isBdy i
  · have hEq : A.chartDom i = openCube (A.extChart i (A.center i)) (A.radius i) := by
      ext t
      simp [chartDom, A.box_def, hi]
    rw [hEq]
    have hEq2 : openCube (A.extChart i (A.center i)) (A.radius i) =
        ⋂ a : Fin (n + 1), (fun t : TauCeti.CoordinateSpace (n + 1) ↦ t a) ⁻¹'
          Set.Ioo ((A.extChart i (A.center i)) a - A.radius i)
            ((A.extChart i (A.center i)) a + A.radius i) := by
      ext t; simp [mem_openCube_iff]
    rw [hEq2]
    exact isOpen_iInter_of_finite fun a ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj a).continuous
  · have hEq : A.chartDom i =
        ((fun t : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (t 0)) ⁻¹' Set.Iio (A.radius i)) ∩
        ⋂ j : Fin n, (fun t : TauCeti.CoordinateSpace (n + 1) ↦ t j.succ) ⁻¹'
          Set.Ioo ((A.extChart i (A.center i)) j.succ - A.radius i)
            ((A.extChart i (A.center i)) j.succ + A.radius i) := by
      ext t
      simp [chartDom, A.box_def, hi, mem_halfCube_iff, (Real.exp_pos (t 0)).le]
    rw [hEq]
    refine (isOpen_Iio.preimage
      (Real.continuous_exp.comp (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)).inter ?_
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj j.succ).continuous

/-- Points in `chartDom i` map under `chartMap i` to coordinates with strictly positive $0$-th
component. -/
lemma chartMap_zero_pos {i : Fin A.card} {t : TauCeti.CoordinateSpace (n + 1)}
    (ht : t ∈ A.chartDom i) : 0 < A.chartMap i t 0 := by
  cases hi : A.isBdy i
  · rw [A.chartMap_of_not_isBdy hi]
    have hbox : t ∈ openCube (A.extChart i (A.center i)) (A.radius i) := by
      simpa [chartDom, A.box_def, hi] using ht
    rw [mem_openCube_iff] at hbox
    have h0 := (hbox 0).1
    have h2r := A.two_radius_lt_of_not_isBdy i hi
    rw [← A.extChart_def i] at h2r
    linarith [h2r, A.radius_pos i]
  · rw [A.chartMap_apply_zero_of_isBdy hi]
    exact Real.exp_pos (t 0)

/-- Every logarithmic coordinate `t ∈ A.chartDom i` yields a manifold point in `chartOpen i`. -/
lemma chartPt_mem_chartOpen {i : Fin A.card} {t : TauCeti.CoordinateSpace (n + 1)}
    (ht : t ∈ A.chartDom i) : A.chartPt i t ∈ A.chartOpen i :=
  A.mem_chartOpen_symm ht

/-- Evaluating `extChart i` at `chartPt i t` recovers `chartMap i t` for `t ∈ A.chartDom i`. -/
lemma extChart_chartPt {i : Fin A.card} {t : TauCeti.CoordinateSpace (n + 1)}
    (ht : t ∈ A.chartDom i) : A.extChart i (A.chartPt i t) = A.chartMap i t :=
  (A.extChart i).right_inv (A.box_subset_target i ht)

/-- Every logarithmic coordinate `t ∈ A.chartDom i` maps to an interior point of $X$. -/
lemma chartPt_isInteriorPoint {i : Fin A.card}
    {t : TauCeti.CoordinateSpace (n + 1)} (ht : t ∈ A.chartDom i) :
    (𝓡∂ (n + 1)).IsInteriorPoint (A.chartPt i t) := by
  rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
    (e := chartAt (EuclideanHalfSpace (n + 1)) (A.center i))
    (by simpa [A.extChart_source_eq i] using (A.chartPt_mem_chartOpen ht).1)]
  change 0 < (A.extChart i (A.chartPt i t)) 0
  rw [A.extChart_chartPt ht]
  exact A.chartMap_zero_pos ht

/-- The logarithmic coordinate map `chartPt i` is injective on `chartDom i`. -/
lemma chartPt_injOn (i : Fin A.card) : Set.InjOn (A.chartPt i) (A.chartDom i) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 : A.chartMap i t₁ = A.chartMap i t₂ := by
    rw [← A.extChart_chartPt ht₁, ← A.extChart_chartPt ht₂, heq]
  have h2 := congrArg (A.chartMapInv i) h1
  rwa [A.chartMapInv_chartMap, A.chartMapInv_chartMap] at h2

/-- Every interior point in `chartOpen i` pulls back via `chartMapInv i ∘ extChart i` into
`chartDom i`. -/
lemma chartMapInv_mem_chartDom {i : Fin A.card} {x : X}
    (hx : x ∈ A.chartOpen i) (hint : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    A.chartMapInv i (A.extChart i x) ∈ A.chartDom i := by
  rw [mem_chartDom_iff, A.chartMap_chartMapInv i (A.extChart_zero_pos_of_isInteriorPoint hx hint)]
  exact hx.2

/-- Recovering an interior point `x ∈ A.chartOpen i` from its logarithmic coordinates
`chartMapInv i (extChart i x)`. -/
lemma chartPt_chartMapInv {i : Fin A.card} {x : X}
    (hx : x ∈ A.chartOpen i) (hint : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    A.chartPt i (A.chartMapInv i (A.extChart i x)) = x := by
  unfold chartPt
  rw [A.chartMap_chartMapInv i (A.extChart_zero_pos_of_isInteriorPoint hx hint)]
  exact (A.extChart i).left_inv hx.1

/-- The differential of `chartMap i` acts diagonally on standard basis vectors with scaling
factors `bScale i (chartMap i t) a`. -/
lemma fderiv_chartMap_single (i : Fin A.card) (t : TauCeti.CoordinateSpace (n + 1))
    (a : Fin (n + 1)) :
    fderiv ℝ (A.chartMap i) t (EuclideanSpace.single a (1 : ℝ)) =
      A.bScale i (A.chartMap i t) a • EuclideanSpace.single a (1 : ℝ) := by
  cases hi : A.isBdy i
  · have hEq : A.chartMap i = id := funext (A.chartMap_of_not_isBdy hi)
    rw [hEq, fderiv_id, ContinuousLinearMap.id_apply, A.bScale_of_not_isBdy hi, one_smul]
  · let p0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
    have hEq : A.chartMap i = fun s ↦ s + (Real.exp (p0 s) - p0 s) • e0 n := by
      funext s; simp [chartMap, hi, p0]
    have hd_exp : HasFDerivAt (Real.exp ∘ p0) (Real.exp (p0 t) • p0) t :=
      (Real.hasDerivAt_exp (p0 t)).comp_hasFDerivAt t p0.hasFDerivAt
    have hd_diff : HasFDerivAt (fun s ↦ Real.exp (p0 s) - p0 s)
        (Real.exp (p0 t) • p0 - p0) t := hd_exp.sub p0.hasFDerivAt
    have hd : HasFDerivAt (A.chartMap i)
        (ContinuousLinearMap.id ℝ _ +
          (Real.exp (p0 t) • p0 - p0).smulRight (e0 n)) t := by
      rw [hEq]
      exact (hasFDerivAt_id t).add (hd_diff.smul_const (e0 n))
    rw [hd.fderiv]
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · have hp1 : p0 (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) = 1 := by
        change (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) :
          TauCeti.CoordinateSpace (n + 1)) 0 = 1
        simp
      have hp0t : p0 t = t 0 := rfl
      simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        sub_apply, smul_apply, hp1, hp0t, smul_eq_mul, mul_one,
        A.bScale_zero_of_isBdy hi, A.chartMap_apply_zero_of_isBdy hi, e0_eq_single]
      rw [sub_smul, one_smul, add_sub_cancel]
    · have hp0j : p0 (EuclideanSpace.single j.succ (1 : ℝ)) = 0 := by
        change (EuclideanSpace.single j.succ (1 : ℝ) :
          TauCeti.CoordinateSpace (n + 1)) 0 = 0
        simp [Fin.succ_ne_zero]
      simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        sub_apply, smul_apply, hp0j, smul_eq_mul, mul_zero, sub_self, zero_smul, add_zero,
        A.bScale_succ, one_smul]

/-- Pointwise bound `2 + Real.exp (t 0)` on the $k$-th Fréchet derivative ($k \ge 1$) of
`chartMap i`. -/
lemma norm_iteratedFDeriv_chartMap_le (i : Fin A.card) {k : ℕ} (hk : 1 ≤ k)
    (t : TauCeti.CoordinateSpace (n + 1)) :
    ‖iteratedFDeriv ℝ k (A.chartMap i) t‖ ≤ 2 + Real.exp (t 0) := by
  cases hi : A.isBdy i
  · have hEq : A.chartMap i = id := funext (A.chartMap_of_not_isBdy hi)
    rw [hEq]
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · rw [norm_iteratedFDeriv_one, fderiv_id]
      have h1 : ‖ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace (n + 1))‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      linarith [Real.exp_pos (t 0)]
    · have h0 := norm_iteratedFDeriv_clm_eq_zero
        (ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace (n + 1))) hk2 t
      change ‖iteratedFDeriv ℝ k (ContinuousLinearMap.id ℝ _) t‖ ≤ _
      rw [h0]
      linarith [Real.exp_pos (t 0)]
  · let p0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
    let L : TauCeti.CoordinateSpace (n + 1) →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
      ContinuousLinearMap.id ℝ _ - p0.smulRight (e0 n)
    let R : ℝ →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (e0 n)
    have hEq : A.chartMap i = (L : TauCeti.CoordinateSpace (n + 1) → _) +
        (R ∘ (Real.exp ∘ p0)) := by
      funext s
      have hp0s : p0 s = s 0 := rfl
      simp only [chartMap, hi, ↓reduceIte, Pi.add_apply, Function.comp_apply, L, R, sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hp0s, sub_smul]
      abel
    have hR_norm : ‖R‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
      simp only [R, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        norm_smul, Real.norm_eq_abs, one_mul, norm_e0, mul_one]
      exact le_rfl
    have hp0_norm : ‖p0‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
      have h := PiLp.norm_apply_le s (0 : Fin (n + 1))
      simpa [p0] using h
    have hexp_cd : ContDiff ℝ ∞ (Real.exp ∘ p0) := Real.contDiff_exp.comp p0.contDiff
    have hexp_bd : ‖iteratedFDeriv ℝ k (R ∘ (Real.exp ∘ p0)) t‖ ≤ Real.exp (t 0) := by
      have h1 : ‖iteratedFDeriv ℝ k (R ∘ (Real.exp ∘ p0)) t‖ ≤
          ‖R‖ * ‖iteratedFDeriv ℝ k (Real.exp ∘ p0) t‖ :=
        R.norm_iteratedFDeriv_comp_left (hexp_cd.contDiffAt (x := t)) (by exact_mod_cast le_top)
      have h2 : iteratedFDeriv ℝ k (Real.exp ∘ p0) t =
          (iteratedFDeriv ℝ k Real.exp (p0 t)).compContinuousLinearMap fun _ ↦ p0 :=
        p0.iteratedFDeriv_comp_right Real.contDiff_exp t (by exact_mod_cast le_top)
      have h3 : ‖iteratedFDeriv ℝ k (Real.exp ∘ p0) t‖ ≤ Real.exp (t 0) := by
        rw [h2]
        calc ‖(iteratedFDeriv ℝ k Real.exp (p0 t)).compContinuousLinearMap fun _ ↦ p0‖
            ≤ ‖iteratedFDeriv ℝ k Real.exp (p0 t)‖ * ∏ _ : Fin k, ‖p0‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖iteratedFDeriv ℝ k Real.exp (p0 t)‖ * ∏ _ : Fin k, (1 : ℝ) := by gcongr
          _ = ‖iteratedFDeriv ℝ k Real.exp (p0 t)‖ := by simp
          _ = ‖iteratedDeriv k Real.exp (p0 t)‖ := norm_iteratedFDeriv_eq_norm_iteratedDeriv
          _ = Real.exp (t 0) := by
              rw [iteratedDeriv_real_exp, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
      calc ‖iteratedFDeriv ℝ k (R ∘ (Real.exp ∘ p0)) t‖
          ≤ ‖R‖ * ‖iteratedFDeriv ℝ k (Real.exp ∘ p0) t‖ := h1
        _ ≤ 1 * Real.exp (t 0) := mul_le_mul hR_norm h3 (norm_nonneg _) zero_le_one
        _ = Real.exp (t 0) := one_mul _
    have hL_bd : ‖iteratedFDeriv ℝ k (L : TauCeti.CoordinateSpace (n + 1) → _) t‖ ≤ 2 := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hk2
      · rw [norm_iteratedFDeriv_one, L.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun s ↦ ?_
        calc ‖L s‖ = ‖s - (p0 s) • e0 n‖ := rfl
          _ ≤ ‖s‖ + ‖(p0 s) • e0 n‖ := norm_sub_le _ _
          _ = ‖s‖ + |p0 s| * ‖e0 n‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖s‖ + ‖s‖ * 1 := by
              rw [norm_e0]
              gcongr
              have h := PiLp.norm_apply_le s (0 : Fin (n + 1))
              simpa [p0, Real.norm_eq_abs] using h
          _ = 2 * ‖s‖ := by ring
      · rw [norm_iteratedFDeriv_clm_eq_zero L hk2 t]; norm_num
    rw [hEq, iteratedFDeriv_add (L.contDiff.of_le (by exact_mod_cast le_top))
      ((R.contDiff.comp hexp_cd).of_le (by exact_mod_cast le_top))]
    exact (norm_add_le _ _).trans (add_le_add hL_bd hexp_bd)

/-- Chain rule for coordinate directional derivatives of `f ∘ chartPt i` at `t ∈ A.chartDom i`,
producing the $\mathrm{b}$-scaling factor `bScale i (chartMap i t) a`. -/
lemma fderiv_comp_chartPt_single [IsManifold (𝓡∂ (n + 1)) ∞ X] {i : Fin A.card}
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {t : TauCeti.CoordinateSpace (n + 1)}
    (ht : t ∈ A.chartDom i) (a : Fin (n + 1)) :
    fderiv ℝ (fun s ↦ f (A.chartPt i s)) t (EuclideanSpace.single a (1 : ℝ)) =
      (A.bScale i (A.chartMap i t) a : ℂ) *
        fderivWithin ℝ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) (A.chartMap i t)
          (EuclideanSpace.single a (1 : ℝ)) := by
  have hf_cd : ContDiffOn ℝ ∞ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) :=
    (f.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))).contDiffOn
  have hbox_nhds : A.box i ∈ 𝓝 (A.chartMap i t) := by
    have h1 := A.box_mem_nhds_of_isInteriorPoint (A.chartPt_mem_chartOpen ht)
      (A.chartPt_isInteriorPoint ht)
    rwa [A.extChart_chartPt ht] at h1
  have hfd_f : DifferentiableAt ℝ (fun z ↦ f ((A.extChart i).symm z)) (A.chartMap i t) :=
    (hf_cd.differentiableOn (by simp) _ ht).differentiableAt hbox_nhds
  have hfd_m : DifferentiableAt ℝ (A.chartMap i) t :=
    ((A.contDiff_chartMap i).differentiable (by simp)) t
  have hcomp : fderiv ℝ (fun s ↦ f (A.chartPt i s)) t =
      (fderiv ℝ (fun z ↦ f ((A.extChart i).symm z)) (A.chartMap i t)).comp
        (fderiv ℝ (A.chartMap i) t) :=
    fderiv_comp t hfd_f hfd_m
  rw [hcomp, ContinuousLinearMap.comp_apply, A.fderiv_chartMap_single, map_smul,
    fderivWithin_of_mem_nhds hbox_nhds, Complex.real_smul]

end ChartMap

/-! ### Section 2: Compact Sub-Cubes and $C_b^\infty$ Chart Extensions -/

section ChartCbSmooth

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Closed sub-cube inside `A.box i` of radius `r'`. -/
def closedBox (i : Fin A.card) (r' : ℝ) : Set (TauCeti.CoordinateSpace (n + 1)) :=
  if A.isBdy i then
    {z | 0 ≤ z 0 ∧ z 0 ≤ r' ∧
      ∀ j : Fin n, |z j.succ - (A.extChart i (A.center i)) j.succ| ≤ r'}
  else
    {z | ∀ a : Fin (n + 1), |z a - (A.extChart i (A.center i)) a| ≤ r'}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Every closed coordinate sub-cube `closedBox i r'` is compact in $\mathbb{R}^{n+1}$. -/
lemma isCompact_closedBox (i : Fin A.card) (r' : ℝ) : IsCompact (A.closedBox i r') := by
  let c := A.extChart i (A.center i)
  have hcl : IsClosed (A.closedBox i r') := by
    unfold closedBox
    split_ifs
    · have hEq :
          {z : TauCeti.CoordinateSpace (n + 1) | 0 ≤ z 0 ∧ z 0 ≤ r' ∧
            ∀ j : Fin n, |z j.succ - c j.succ| ≤ r'} =
          {z : TauCeti.CoordinateSpace (n + 1) | (0 : ℝ) ≤ z 0} ∩
          ({z : TauCeti.CoordinateSpace (n + 1) | z 0 ≤ r'} ∩
          ⋂ j : Fin n, {z : TauCeti.CoordinateSpace (n + 1) | |z j.succ - c j.succ| ≤ r'}) := by
        ext z; simp
      rw [hEq]
      refine (isClosed_le continuous_const
        (EuclideanSpace.proj (0 : Fin (n + 1)) :
          TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ).continuous).inter ?_
      refine (isClosed_le
        (EuclideanSpace.proj (0 : Fin (n + 1)) :
          TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ).continuous continuous_const).inter ?_
      exact isClosed_iInter fun j : Fin n ↦ isClosed_le
        (((EuclideanSpace.proj j.succ :
          TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ).continuous.sub continuous_const).abs)
        continuous_const
    · have hEq :
          {z : TauCeti.CoordinateSpace (n + 1) | ∀ a : Fin (n + 1), |z a - c a| ≤ r'} =
          ⋂ a : Fin (n + 1), {z : TauCeti.CoordinateSpace (n + 1) | |z a - c a| ≤ r'} := by
        ext z; simp
      rw [hEq]
      exact isClosed_iInter fun a : Fin (n + 1) ↦ isClosed_le
        (((EuclideanSpace.proj a :
          TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ).continuous.sub continuous_const).abs)
        continuous_const
  have hbd : Bornology.IsBounded (A.closedBox i r') := by
    rw [Metric.isBounded_iff_subset_closedBall c]
    refine ⟨(n + 1 : ℝ) * (|r'| + |c 0| + 1), fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hcoord : ∀ a : Fin (n + 1), |z a - c a| ≤ |r'| + |c 0| + 1 := fun a ↦ by
      unfold closedBox at hz
      split_ifs at hz with hbi
      · refine Fin.cases ?_ (fun j ↦ ?_) a
        · have hc0 : c 0 = 0 := A.center_zero_of_isBdy i hbi
          rw [hc0, sub_zero, abs_of_nonneg hz.1, abs_zero]
          linarith [hz.2.1, le_abs_self r']
        · exact (hz.2.2 j).trans (by linarith [le_abs_self r', abs_nonneg (c 0)])
      · exact (hz a).trans (by linarith [le_abs_self r', abs_nonneg (c 0)])
    calc ‖z - c‖ ≤ ∑ a : Fin (n + 1), |(z - c) a| := norm_le_sum_abs_coord (z - c)
      _ = ∑ a : Fin (n + 1), |z a - c a| := by rfl
      _ ≤ ∑ _ : Fin (n + 1), (|r'| + |c 0| + 1) := Finset.sum_le_sum fun a _ ↦ hcoord a
      _ = (n + 1 : ℝ) * (|r'| + |c 0| + 1) := by simp; ring
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- A closed sub-cube `closedBox i r'` with radius `r' < A.radius i` lies inside `A.box i`. -/
lemma closedBox_subset_box {i : Fin A.card} {r' : ℝ} (hr' : r' < A.radius i) :
    A.closedBox i r' ⊆ A.box i := by
  intro z hz
  rw [A.box_def]
  unfold closedBox at hz
  cases hi : A.isBdy i <;> simp only [hi, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · rw [mem_openCube_iff]
    intro a
    have h := abs_le.mp (hz a)
    exact ⟨by linarith, by linarith⟩
  · rw [mem_halfCube_iff]
    refine ⟨⟨hz.1, lt_of_le_of_lt hz.2.1 hr'⟩, fun j ↦ ?_⟩
    have h := abs_le.mp (hz.2.2 j)
    exact ⟨by linarith, by linarith⟩

private lemma continuousOn_finset_sup' {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) (ht : t.Nonempty) (f : ι → α → ℝ)
    (hf : ∀ a ∈ t, ContinuousOn (f a) s) :
    ContinuousOn (fun x ↦ t.sup' ht fun a ↦ f a x) s := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a u ha hu ih =>
    have hEq : (fun x ↦ (Finset.cons a u ha).sup' (Finset.cons_nonempty (s := u) (a := a) (h := ha))
        (fun b ↦ f b x)) = (fun x ↦ max (f a x) (u.sup' hu fun b ↦ f b x)) := by
      funext x; exact Finset.sup'_cons hu _
    rw [hEq]
    exact continuous_max.comp_continuousOn
      ((hf a (Finset.mem_cons_self a u)).prodMk
        (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)))

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- If `tsupport g ⊆ A.chartOpen i` on compact $X$, then `extChart i` maps `tsupport g` into a
strictly smaller closed sub-cube `closedBox i r'` with `0 < r' < A.radius i`. -/
lemma exists_closedBox_of_tsupport_subset {E : Type*} [Zero E] {i : Fin A.card} {g : X → E}
    (hg : tsupport g ⊆ A.chartOpen i) :
    ∃ r' : ℝ, 0 < r' ∧ r' < A.radius i ∧
      ∀ x ∈ tsupport g, A.extChart i x ∈ A.closedBox i r' := by
  by_cases hne : (tsupport g).Nonempty
  · have hK : IsCompact (tsupport g) := (isClosed_tsupport g).isCompact
    let c := A.extChart i (A.center i)
    let φ : X → ℝ := fun x ↦
      Finset.univ.sup' Finset.univ_nonempty fun a : Fin (n + 1) ↦ |(A.extChart i x) a - c a|
    have hφ_cont : ContinuousOn φ (tsupport g) := by
      have hext_cont : ContinuousOn (A.extChart i) (tsupport g) :=
        (continuousOn_extChartAt (A.center i)).mono (hg.trans (A.chartOpen_subset_source i))
      refine continuousOn_finset_sup' Finset.univ Finset.univ_nonempty _ fun a _ ↦ ?_
      exact (((EuclideanSpace.proj a).continuous.comp_continuousOn hext_cont).sub
        continuousOn_const).abs
    obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hne hφ_cont
    have hφ_lt : φ x₀ < A.radius i := by
      rw [Finset.sup'_lt_iff]
      intro a _
      have hx₀ : x₀ ∈ A.chartOpen i := hg hx₀K
      have hbox : A.extChart i x₀ ∈ A.box i := hx₀.2
      rw [A.box_def] at hbox
      cases hi : A.isBdy i <;> simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbox
      · rw [mem_openCube_iff] at hbox
        have ha := hbox a
        exact abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      · rw [mem_halfCube_iff] at hbox
        refine Fin.cases ?_ (fun j ↦ ?_) a
        · have hc0 : c 0 = 0 := A.center_zero_of_isBdy i hi
          rw [hc0, sub_zero, abs_of_nonneg hbox.1.1]
          exact hbox.1.2
        · have hj := hbox.2 j
          exact abs_lt.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hφ_nn : 0 ≤ φ x₀ :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun a : Fin (n + 1) ↦ |(A.extChart i x₀) a - c a|)
          (Finset.mem_univ (0 : Fin (n + 1))))
    refine ⟨(φ x₀ + A.radius i) / 2, by linarith [A.radius_pos i], by linarith, fun x hx ↦ ?_⟩
    have hle : φ x ≤ (φ x₀ + A.radius i) / 2 := le_trans (hx₀max hx) (by linarith)
    have hcoord : ∀ a : Fin (n + 1), |(A.extChart i x) a - c a| ≤ (φ x₀ + A.radius i) / 2 :=
      fun a ↦ le_trans (Finset.le_sup' (f := fun b ↦ |(A.extChart i x) b - c b|)
        (Finset.mem_univ a)) hle
    unfold closedBox
    cases hi : A.isBdy i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hcoord
    · simp only [↓reduceIte]
      have hbox : A.extChart i x ∈ halfCube c (A.radius i) := by
        simpa [A.box_def, hi] using (hg hx).2
      rw [mem_halfCube_iff] at hbox
      have hc0 : c 0 = 0 := A.center_zero_of_isBdy i hi
      refine ⟨hbox.1.1, ?_, fun j ↦ hcoord j.succ⟩
      have h0 := hcoord 0
      rwa [hc0, sub_zero, abs_of_nonneg hbox.1.1] at h0
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨A.radius i / 2, by linarith [A.radius_pos i], by linarith [A.radius_pos i],
      fun x hx ↦ ?_⟩
    rw [hne] at hx
    exact hx.elim

/-- Zero-extension of a function `F : X → ℂ` pushed forward into logarithmic coordinates of chart
`i` on $\mathbb{R}^{n+1}$. -/
def chartExt (i : Fin A.card) (F : X → ℂ) (t : TauCeti.CoordinateSpace (n + 1)) : ℂ :=
  Set.indicator (A.chartDom i) (fun s ↦ F (A.chartPt i s)) t

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
@[simp] lemma chartExt_apply_of_mem {i : Fin A.card} (F : X → ℂ)
    {t : TauCeti.CoordinateSpace (n + 1)} (ht : t ∈ A.chartDom i) :
    A.chartExt i F t = F (A.chartPt i t) :=
  Set.indicator_of_mem ht _

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
@[simp] lemma chartExt_apply_of_notMem {i : Fin A.card} (F : X → ℂ)
    {t : TauCeti.CoordinateSpace (n + 1)} (ht : t ∉ A.chartDom i) :
    A.chartExt i F t = 0 :=
  Set.indicator_of_notMem ht _

omit [T2Space X] in
/-- Every smooth function on $X$ supported inside `chartOpen i` extends via `chartExt` to a
$C_b^\infty$ function on $\mathbb{R}^{n+1}$. -/
theorem isCbSmooth_chartExt {i : Fin A.card} (g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hg : tsupport g ⊆ A.chartOpen i) : IsCbSmooth (A.chartExt i g) := by
  obtain ⟨r', hr'pos, hr'lt, hr'sub⟩ := A.exists_closedBox_of_tsupport_subset hg
  let Kz : Set (TauCeti.CoordinateSpace (n + 1)) := A.closedBox i r'
  let S : Set (TauCeti.CoordinateSpace (n + 1)) := A.chartMap i ⁻¹' Kz
  have hKz_comp : IsCompact Kz := A.isCompact_closedBox i r'
  have hKz_sub : Kz ⊆ A.box i := A.closedBox_subset_box hr'lt
  have hS_closed : IsClosed S :=
    hKz_comp.isClosed.preimage (A.contDiff_chartMap i).continuous
  have hS_sub : S ⊆ A.chartDom i := fun t ht ↦ hKz_sub ht
  have hvanish : ∀ t ∉ S, A.chartExt i g t = 0 := fun t ht ↦ by
    by_cases hdom : t ∈ A.chartDom i
    · rw [A.chartExt_apply_of_mem _ hdom]
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ht ?_
      have h1 := hr'sub (A.chartPt i t) hmem
      rwa [A.extChart_chartPt hdom] at h1
    · exact A.chartExt_apply_of_notMem _ hdom
  have hgloc_cd : ContDiffOn ℝ ∞ (fun z ↦ g ((A.extChart i).symm z)) (A.box i) :=
    (g.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))).contDiffOn
  have hcd : ContDiff ℝ ∞ (A.chartExt i g) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ S
    · have hdom : t ∈ A.chartDom i := hS_sub ht
      have hcomp : ContDiffAt ℝ ∞
          ((fun z ↦ g ((A.extChart i).symm z)) ∘ A.chartMap i) t :=
        ((hgloc_cd.contDiffWithinAt hdom).comp t (A.contDiff_chartMap i).contDiffWithinAt
          (fun s hs ↦ hs)).contDiffAt ((A.isOpen_chartDom i).mem_nhds hdom)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(A.isOpen_chartDom i).mem_nhds hdom] with s hs
      exact A.chartExt_apply_of_mem _ hs
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hS_closed.isOpen_compl.mem_nhds ht] with s hs
      exact hvanish s hs
  refine ⟨hcd, fun k ↦ ?_⟩
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ k, ∀ z ∈ Kz,
      ‖iteratedFDerivWithin ℝ j (fun w ↦ g ((A.extChart i).symm w)) (A.box i) z‖ ≤ M := by
    have hEach : ∀ j : Fin (k + 1), ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ z ∈ Kz,
        ‖iteratedFDerivWithin ℝ j (fun w ↦ g ((A.extChart i).symm w)) (A.box i) z‖ ≤ Cj := by
      intro j
      have hcont : ContinuousOn
          (fun z ↦ ‖iteratedFDerivWithin ℝ j (fun w ↦ g ((A.extChart i).symm w)) (A.box i) z‖)
          Kz :=
        ((hgloc_cd.continuousOn_iteratedFDerivWithin (by simp) (A.uniqueDiffOn_box i)).mono
          hKz_sub).norm
      obtain ⟨C, hC⟩ := hKz_comp.exists_bound_of_continuousOn hcont
      refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
      have h1 := hC z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    choose Cj hCj_nn hCj using hEach
    refine ⟨∑ j : Fin (k + 1), Cj j, Finset.sum_nonneg fun j _ ↦ hCj_nn j,
      fun j hj z hz ↦ (hCj ⟨j, Nat.lt_succ_of_le hj⟩ z hz).trans
        (Finset.single_le_sum (fun m _ ↦ hCj_nn m) (Finset.mem_univ _))⟩
  obtain ⟨M, hM, hMg⟩ := hM_ex
  let D : ℝ := max (2 + r') 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD_bd : ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ S,
      ‖iteratedFDerivWithin ℝ j (A.chartMap i) (A.chartDom i) t‖ ≤ D := by
    intro j hj _ t ht
    rw [iteratedFDerivWithin_of_isOpen j (A.isOpen_chartDom i) (hS_sub ht)]
    cases hi : A.isBdy i
    · have hEq : A.chartMap i = id := funext (A.chartMap_of_not_isBdy hi)
      rw [hEq]
      rcases Nat.eq_or_lt_of_le hj with rfl | hj2
      · rw [norm_iteratedFDeriv_one, fderiv_id]
        exact ContinuousLinearMap.norm_id_le.trans hD1
      · change ‖iteratedFDeriv ℝ j (ContinuousLinearMap.id ℝ _) t‖ ≤ D
        rw [norm_iteratedFDeriv_clm_eq_zero _ hj2 t]
        exact zero_le_one.trans hD1
    · have hexp_le : Real.exp (t 0) ≤ r' := by
        have ht' : A.chartMap i t ∈ A.closedBox i r' := ht
        unfold closedBox at ht'
        simp only [hi, ↓reduceIte, mem_ofPred_eq, A.chartMap_apply_zero_of_isBdy hi] at ht'
        exact ht'.2.1
      exact (A.norm_iteratedFDeriv_chartMap_le i hj t).trans
        ((by linarith : 2 + Real.exp (t 0) ≤ 2 + r').trans (le_max_left _ _))
  refine ⟨(Nat.factorial k : ℝ) * M * D ^ k, by positivity, fun t ↦ ?_⟩
  by_cases ht : t ∈ S
  · have hdom : t ∈ A.chartDom i := hS_sub ht
    have hev : A.chartExt i g =ᶠ[𝓝 t] ((fun z ↦ g ((A.extChart i).symm z)) ∘ A.chartMap i) := by
      filter_upwards [(A.isOpen_chartDom i).mem_nhds hdom] with s hs
      exact A.chartExt_apply_of_mem _ hs
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds,
      ← iteratedFDerivWithin_of_isOpen k (A.isOpen_chartDom i) hdom]
    have hcomp := norm_iteratedFDerivWithin_comp_le (n := k) (N := ∞)
      hgloc_cd (A.contDiff_chartMap i).contDiffOn (by simp) (A.uniqueDiffOn_box i)
      (A.isOpen_chartDom i).uniqueDiffOn (fun s hs ↦ hs) hdom
      (C := M) (D := D)
      (fun j hj ↦ hMg j hj (A.chartMap i t) ht)
      (fun j hj1 hjk ↦ (hD_bd j hj1 hjk t ht).trans (le_self_pow₀ hD1 (by omega)))
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp
  · have hev : A.chartExt i g =ᶠ[𝓝 t] (fun _ ↦ (0 : ℂ)) := by
      filter_upwards [hS_closed.isOpen_compl.mem_nhds ht] with s hs
      exact hvanish s hs
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_zero_apply, norm_zero]
    positivity

end ChartCbSmooth

/-! ### Section 3: Schwartz Pullback of $\dot{C}^\infty(X; \mathbb{C})$ and Operator Transport -/

section ChartPullback

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma tsupport_ofReal_mul_subset {ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    {f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯} :
    tsupport (ContMDiffMap.ofReal ψ * f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport ψ)
  intro x hx
  rw [Function.mem_support] at hx
  refine subset_tsupport ψ ?_
  rw [Function.mem_support]
  intro h0
  apply hx
  simp [h0]

private lemma norm_iteratedFDeriv_exp_nat_mul_le (k j : ℕ)
    (t : TauCeti.CoordinateSpace (n + 1)) :
    ‖iteratedFDeriv ℝ j (fun s : TauCeti.CoordinateSpace (n + 1) ↦
      (Real.exp ((k : ℝ) * s 0) : ℂ)) t‖ ≤ (k : ℝ) ^ j * Real.exp ((k : ℝ) * t 0) := by
  let p0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ :=
    (k : ℝ) • (EuclideanSpace.proj (0 : Fin (n + 1)) : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ)
  have hp0_apply : ∀ s : TauCeti.CoordinateSpace (n + 1), p0 s = (k : ℝ) * s 0 := fun _ ↦ rfl
  have hp0_norm : ‖p0‖ ≤ (k : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg k) fun s ↦ ?_
    rw [hp0_apply, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    gcongr
    have h := PiLp.norm_apply_le s (0 : Fin (n + 1))
    simpa [Real.norm_eq_abs] using h
  have hexp_cd : ContDiff ℝ ∞ (Real.exp ∘ p0) := Real.contDiff_exp.comp p0.contDiff
  have h1 : ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ (Real.exp ∘ p0)) t‖ =
      ‖iteratedFDeriv ℝ j (Real.exp ∘ p0) t‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hexp_cd.contDiffAt (x := t))
      (by exact_mod_cast le_top)
  have h2 : iteratedFDeriv ℝ j (Real.exp ∘ p0) t =
      (iteratedFDeriv ℝ j Real.exp (p0 t)).compContinuousLinearMap fun _ ↦ p0 :=
    p0.iteratedFDeriv_comp_right Real.contDiff_exp t (by exact_mod_cast le_top)
  have h3 : ‖iteratedFDeriv ℝ j (Real.exp ∘ p0) t‖ ≤ (k : ℝ) ^ j * Real.exp ((k : ℝ) * t 0) := by
    rw [h2]
    calc ‖(iteratedFDeriv ℝ j Real.exp (p0 t)).compContinuousLinearMap fun _ ↦ p0‖
        ≤ ‖iteratedFDeriv ℝ j Real.exp (p0 t)‖ * ∏ _ : Fin j, ‖p0‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ j Real.exp (p0 t)‖ * ∏ _ : Fin j, (k : ℝ) := by gcongr
      _ = (k : ℝ) ^ j * ‖iteratedDeriv j Real.exp (p0 t)‖ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_comm]
      _ = (k : ℝ) ^ j * Real.exp ((k : ℝ) * t 0) := by
          rw [iteratedDeriv_real_exp, Real.norm_of_nonneg (Real.exp_pos _).le, hp0_apply]
  have hEq : (fun s : TauCeti.CoordinateSpace (n + 1) ↦ (Real.exp ((k : ℝ) * s 0) : ℂ)) =
      Complex.ofRealLI ∘ (Real.exp ∘ p0) := by
    funext s; simp [hp0_apply]
  rw [hEq, h1]
  exact h3

private lemma real_pow_mul_exp_le {R C : ℝ} (hC : 0 ≤ C) (k : ℕ) {x : ℝ} (hx : x ≤ R) :
    (|x| + C) ^ k * Real.exp ((k : ℝ) * x) ≤
      ((max |R| 1 + C) * Real.exp (max R 0)) ^ k := by
  have h1 : (|x| + C) * Real.exp x ≤ (max |R| 1 + C) * Real.exp (max R 0) := by
    by_cases hneg : x ≤ 0
    · have hexp_le : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hneg
      have hx_exp : |x| * Real.exp x ≤ 1 := by
        rw [abs_of_nonpos hneg]
        have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
        have hle : -x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
        calc (-x) * Real.exp x = (-x) / Real.exp (-x) := by
              rw [Real.exp_neg, div_eq_mul_inv, inv_inv]
          _ ≤ 1 := (div_le_one hpos).mpr hle
      have hmax1 : 1 ≤ Real.exp (max R 0) := Real.one_le_exp (le_max_right R 0)
      calc (|x| + C) * Real.exp x = |x| * Real.exp x + C * Real.exp x := add_mul _ _ _
        _ ≤ 1 + C * 1 := add_le_add hx_exp (mul_le_mul_of_nonneg_left hexp_le hC)
        _ ≤ (max |R| 1 + C) * 1 := by linarith [le_max_right |R| 1]
        _ ≤ (max |R| 1 + C) * Real.exp (max R 0) :=
            mul_le_mul_of_nonneg_left hmax1 (by linarith [le_max_right |R| 1])
    · push Not at hneg
      have hax : |x| ≤ |R| := by
        rw [abs_of_pos hneg]
        exact hx.trans (le_abs_self R)
      have hmax : |x| + C ≤ max |R| 1 + C := by linarith [hax.trans (le_max_left |R| 1)]
      have hexp : Real.exp x ≤ Real.exp (max R 0) :=
        Real.exp_le_exp.mpr (hx.trans (le_max_left R 0))
      exact mul_le_mul hmax hexp (Real.exp_pos x).le (by linarith [le_max_right |R| 1])
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.exp_pos x).le) h1 k
  rwa [mul_pow, ← Real.exp_nat_mul] at hpow

/-- Chart pullback linear map $\dot{C}^\infty(X; \mathbb{C}) \to
\mathcal{S}(\mathbb{R}^{n+1}, \mathbb{C})$ associated with a smooth cutoff $\psi$ supported in
`chartOpen i`. -/
def chartPullback (i : Fin A.card) (ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hψ : tsupport ψ ⊆ A.chartOpen i) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) where
  toFun u :=
    { toFun := A.chartExt i (ContMDiffMap.ofReal ψ * u.1)
      smooth' := (A.isCbSmooth_chartExt _ (tsupport_ofReal_mul_subset.trans hψ)).1
      decay' := fun k m ↦ by
        obtain ⟨r', hr'pos, hr'lt, hr'sub⟩ := A.exists_closedBox_of_tsupport_subset hψ
        let Kz : Set (TauCeti.CoordinateSpace (n + 1)) := A.closedBox i r'
        let S : Set (TauCeti.CoordinateSpace (n + 1)) := A.chartMap i ⁻¹' Kz
        have hS_closed : IsClosed S :=
          (A.isCompact_closedBox i r').isClosed.preimage (A.contDiff_chartMap i).continuous
        have hvan : ∀ t ∉ S, A.chartExt i (ContMDiffMap.ofReal ψ * u.1) t = 0 := fun t ht ↦ by
          by_cases hdom : t ∈ A.chartDom i
          · rw [A.chartExt_apply_of_mem _ hdom]
            have hnot : A.chartPt i t ∉ tsupport ψ := fun hmem ↦ ht (by
              have h1 := hr'sub (A.chartPt i t) hmem
              rwa [A.extChart_chartPt hdom] at h1)
            simp [image_eq_zero_of_notMem_tsupport hnot]
          · exact A.chartExt_apply_of_notMem _ hdom
        cases hi : A.isBdy i
        · have hS_comp : IsCompact S := by
            have hEq : S = Kz := by ext t; simp [S, hi]
            rw [hEq]; exact A.isCompact_closedBox i r'
          have hcd := (A.isCbSmooth_chartExt (ContMDiffMap.ofReal ψ * u.1)
            (tsupport_ofReal_mul_subset.trans hψ)).1
          have hcont : Continuous (fun t ↦ ‖t‖ ^ k *
              ‖iteratedFDeriv ℝ m (A.chartExt i (ContMDiffMap.ofReal ψ * u.1)) t‖) :=
            (continuous_norm.pow k).mul (hcd.continuous_iteratedFDeriv (by simp)).norm
          obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hcont.continuousOn
          refine ⟨max C 0, fun t ↦ ?_⟩
          by_cases ht : t ∈ S
          · have h1 := hC t ht
            rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
              at h1
            exact h1.trans (le_max_left _ _)
          · have hev : A.chartExt i (ContMDiffMap.ofReal ψ * u.1) =ᶠ[𝓝 t] (fun _ ↦ (0 : ℂ)) := by
              filter_upwards [hS_closed.isOpen_compl.mem_nhds ht] with s hs
              exact hvan s hs
            rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_zero_apply, norm_zero,
              mul_zero]
            exact le_max_right _ _
        · obtain ⟨vk, hvk⟩ := u.2 k
          let gk : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
            ContMDiffMap.ofReal ψ * (ContMDiffMap.ofReal (A.bGlobal i) ^ k * vk)
          have hgk_cb : IsCbSmooth (A.chartExt i gk) :=
            A.isCbSmooth_chartExt gk (tsupport_ofReal_mul_subset.trans hψ)
          have hfac : A.chartExt i (ContMDiffMap.ofReal ψ * u.1) =
              fun t ↦ (Real.exp ((k : ℝ) * t 0) : ℂ) * A.chartExt i gk t := by
            funext t
            by_cases hdom : t ∈ A.chartDom i
            · rw [A.chartExt_apply_of_mem _ hdom, A.chartExt_apply_of_mem _ hdom]
              have hrho := A.rho_eq_coordFun_mul_bGlobal hi (A.chartPt_mem_chartOpen hdom)
              have hc0 : A.coordFun i 0 (A.chartPt i t) = Real.exp (t 0) := by
                rw [A.coordFun_apply_of_mem (A.chartPt_mem_chartOpen hdom),
                  A.extChart_chartPt hdom, A.chartMap_apply_zero_of_isBdy hi]
              have hu_val : u.1 (A.chartPt i t) =
                  ((Real.exp (t 0) : ℝ) : ℂ) ^ k *
                    (((A.bGlobal i (A.chartPt i t) : ℝ) : ℂ) ^ k * vk (A.chartPt i t)) := by
                rw [hvk]
                simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_pow,
                  ContMDiffMap.ofReal_apply, Pi.mul_apply, Pi.pow_apply, hrho, hc0,
                  Complex.ofReal_mul, mul_pow, mul_assoc]
              simp only [gk, ContMDiffMap.coe_mul, ContMDiffMap.coe_pow,
                ContMDiffMap.ofReal_apply, Pi.mul_apply, Pi.pow_apply, hu_val]
              rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
              ring
            · rw [A.chartExt_apply_of_notMem _ hdom, A.chartExt_apply_of_notMem _ hdom, mul_zero]
          choose Cg hCg_nn hCg using hgk_cb.2
          let Csum : ℝ := ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (k : ℝ) ^ j * Cg (m - j)
          have hCsum_nn : 0 ≤ Csum :=
            Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
              (hCg_nn (m - j))
          let Crest : ℝ := ∑ j : Fin n, (|(A.extChart i (A.center i)) j.succ| + r')
          have hCrest_nn : 0 ≤ Crest :=
            Finset.sum_nonneg fun j _ ↦ add_nonneg (abs_nonneg _) hr'pos.le
          let B : ℝ := ((max |Real.log r'| 1 + Crest) * Real.exp (max (Real.log r') 0)) ^ k
          refine ⟨B * Csum, fun t ↦ ?_⟩
          by_cases ht : t ∈ S
          · have hder_bd :
                ‖iteratedFDeriv ℝ m (A.chartExt i (ContMDiffMap.ofReal ψ * u.1)) t‖ ≤
                  Real.exp ((k : ℝ) * t 0) * Csum := by
              rw [hfac]
              have hp0_cd : ContDiff ℝ ∞ (fun s : TauCeti.CoordinateSpace (n + 1) ↦ s 0) :=
                (EuclideanSpace.proj (0 : Fin (n + 1)) :
                  TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ).contDiff
              have hexp_cd : ContDiff ℝ ∞ (fun s : TauCeti.CoordinateSpace (n + 1) ↦
                  (Real.exp ((k : ℝ) * s 0) : ℂ)) :=
                Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul hp0_cd))
              have hleib := norm_iteratedFDeriv_mul_le (n := m) hexp_cd hgk_cb.1 t (by simp)
              refine hleib.trans ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have h1 := norm_iteratedFDeriv_exp_nat_mul_le k j t
              have h2 := hCg (m - j) t
              calc (m.choose j : ℝ) *
                    ‖iteratedFDeriv ℝ j (fun s : TauCeti.CoordinateSpace (n + 1) ↦
                      (Real.exp ((k : ℝ) * s 0) : ℂ)) t‖ *
                    ‖iteratedFDeriv ℝ (m - j) (A.chartExt i gk) t‖
                  ≤ (m.choose j : ℝ) * ((k : ℝ) ^ j * Real.exp ((k : ℝ) * t 0)) * Cg (m - j) := by
                    gcongr
                _ = Real.exp ((k : ℝ) * t 0) * ((m.choose j : ℝ) * (k : ℝ) ^ j * Cg (m - j)) := by
                    ring
            have ht' : A.chartMap i t ∈ A.closedBox i r' := ht
            unfold closedBox at ht'
            simp only [hi, ↓reduceIte, mem_ofPred_eq, A.chartMap_apply_zero_of_isBdy hi,
              A.chartMap_apply_succ] at ht'
            have ht0_le : t 0 ≤ Real.log r' := by
              rw [← Real.log_exp (t 0)]
              exact Real.log_le_log (Real.exp_pos (t 0)) ht'.2.1
            have hnorm_t : ‖t‖ ≤ |t 0| + Crest := by
              calc ‖t‖ ≤ ∑ a : Fin (n + 1), |t a| := norm_le_sum_abs_coord t
                _ = |t 0| + ∑ j : Fin n, |t j.succ| := Fin.sum_univ_succ _
                _ ≤ |t 0| + Crest :=
                    add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ by
                      have hj := ht'.2.2 j
                      have htri := abs_sub_abs_le_abs_sub (t j.succ)
                        ((A.extChart i (A.center i)) j.succ)
                      linarith)
            have hpow_bd : ‖t‖ ^ k * Real.exp ((k : ℝ) * t 0) ≤ B :=
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg t) hnorm_t k)
                (Real.exp_pos _).le).trans (real_pow_mul_exp_le hCrest_nn k ht0_le)
            calc ‖t‖ ^ k * ‖iteratedFDeriv ℝ m (A.chartExt i (ContMDiffMap.ofReal ψ * u.1)) t‖
                ≤ ‖t‖ ^ k * (Real.exp ((k : ℝ) * t 0) * Csum) :=
                  mul_le_mul_of_nonneg_left hder_bd (pow_nonneg (norm_nonneg _) _)
              _ = (‖t‖ ^ k * Real.exp ((k : ℝ) * t 0)) * Csum := by ring
              _ ≤ B * Csum := mul_le_mul_of_nonneg_right hpow_bd hCsum_nn
          · have hev : A.chartExt i (ContMDiffMap.ofReal ψ * u.1) =ᶠ[𝓝 t] (fun _ ↦ (0 : ℂ)) := by
              filter_upwards [hS_closed.isOpen_compl.mem_nhds ht] with s hs
              exact hvan s hs
            rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_zero_apply, norm_zero,
              mul_zero]
            exact mul_nonneg (pow_nonneg (mul_nonneg (by linarith [le_max_right |Real.log r'| 1])
              (Real.exp_pos _).le) k) hCsum_nn }
  map_add' u₁ u₂ := by
    ext t
    change A.chartExt i (ContMDiffMap.ofReal ψ * (u₁.1 + u₂.1)) t =
      A.chartExt i (ContMDiffMap.ofReal ψ * u₁.1) t +
        A.chartExt i (ContMDiffMap.ofReal ψ * u₂.1) t
    by_cases ht : t ∈ A.chartDom i
    · simp [ht, mul_add]
    · simp [ht]
  map_smul' c u := by
    ext t
    change A.chartExt i (ContMDiffMap.ofReal ψ * (c • u).1) t =
      c * A.chartExt i (ContMDiffMap.ofReal ψ * u.1) t
    by_cases ht : t ∈ A.chartDom i
    · simp [ht]; ring
    · simp [ht]

omit [T2Space X] in
@[simp] lemma chartPullback_apply (i : Fin A.card) (ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hψ : tsupport ψ ⊆ A.chartOpen i) (u : vanishingToInfiniteOrder ρ)
    (t : TauCeti.CoordinateSpace (n + 1)) :
    A.chartPullback i ψ hψ u t = A.chartExt i (ContMDiffMap.ofReal ψ * u.1) t := by
  unfold chartPullback; rfl

/-- Chart pullback localized by the partition-of-unity cutoff $\chi_i$. -/
def chiPullback (i : Fin A.card) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
  A.chartPullback i (A.chi i) (A.tsupport_chi_subset i)

/-- Chart pullback localized by the first nested cutoff $\chi^{(1)}_i$. -/
def chi1Pullback (i : Fin A.card) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
  A.chartPullback i (A.chi1 i) (A.tsupport_chi1_subset i)

/-- Chart pullback localized by the second nested cutoff $\chi^{(2)}_i$. -/
def chi2Pullback (i : Fin A.card) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
  A.chartPullback i (A.chi2 i) (A.tsupport_chi2_subset i)

/-- Chart pullback localized by the third nested cutoff $\chi^{(3)}_i$. -/
def chi3Pullback (i : Fin A.card) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
  A.chartPullback i (A.chi3 i) (A.tsupport_chi3_subset i)

omit [T2Space X] in
@[simp] lemma chiPullback_apply (i : Fin A.card) (u : vanishingToInfiniteOrder ρ)
    (t : TauCeti.CoordinateSpace (n + 1)) :
    A.chiPullback i u t = A.chartExt i (ContMDiffMap.ofReal (A.chi i) * u.1) t := by
  unfold chiPullback; exact A.chartPullback_apply i (A.chi i) (A.tsupport_chi_subset i) u t

omit [T2Space X] in
@[simp] lemma chi1Pullback_apply (i : Fin A.card) (u : vanishingToInfiniteOrder ρ)
    (t : TauCeti.CoordinateSpace (n + 1)) :
    A.chi1Pullback i u t = A.chartExt i (ContMDiffMap.ofReal (A.chi1 i) * u.1) t := by
  unfold chi1Pullback; exact A.chartPullback_apply i (A.chi1 i) (A.tsupport_chi1_subset i) u t

omit [T2Space X] in
@[simp] lemma chi2Pullback_apply (i : Fin A.card) (u : vanishingToInfiniteOrder ρ)
    (t : TauCeti.CoordinateSpace (n + 1)) :
    A.chi2Pullback i u t = A.chartExt i (ContMDiffMap.ofReal (A.chi2 i) * u.1) t := by
  unfold chi2Pullback; exact A.chartPullback_apply i (A.chi2 i) (A.tsupport_chi2_subset i) u t

omit [T2Space X] in
@[simp] lemma chi3Pullback_apply (i : Fin A.card) (u : vanishingToInfiniteOrder ρ)
    (t : TauCeti.CoordinateSpace (n + 1)) :
    A.chi3Pullback i u t = A.chartExt i (ContMDiffMap.ofReal (A.chi3 i) * u.1) t := by
  unfold chi3Pullback; exact A.chartPullback_apply i (A.chi3 i) (A.tsupport_chi3_subset i) u t

omit [T2Space X] in
/-- Exact transport of smooth multiplication under `chartPullback` with nested cutoffs. -/
theorem chartPullback_mulOnVanishing {i : Fin A.card}
    {ψ ψ₁ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (hψ : tsupport ψ ⊆ A.chartOpen i) (hψ₁ : tsupport ψ₁ ⊆ A.chartOpen i)
    (hnest : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (u : vanishingToInfiniteOrder ρ) :
    A.chartPullback i ψ hψ (mulOnVanishing ρ f u) =
      SchwartzMap.smulLeftCLM ℂ (A.chartExt i (ContMDiffMap.ofReal ψ * f))
        (A.chartPullback i ψ₁ hψ₁ u) := by
  have hcb : IsCbSmooth (A.chartExt i (ContMDiffMap.ofReal ψ * f)) :=
    A.isCbSmooth_chartExt _ (tsupport_ofReal_mul_subset.trans hψ)
  ext t
  rw [SchwartzMap.smulLeftCLM_apply_apply hcb.hasTemperateGrowth]
  simp only [chartPullback_apply, mulOnVanishing_apply, smul_eq_mul]
  by_cases hdom : t ∈ A.chartDom i
  · rw [A.chartExt_apply_of_mem _ hdom, A.chartExt_apply_of_mem _ hdom,
      A.chartExt_apply_of_mem _ hdom]
    simp only [ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply, Pi.mul_apply]
    by_cases hx : A.chartPt i t ∈ tsupport ψ
    · have h1 : ψ₁ (A.chartPt i t) = 1 :=
        (eventually_nhdsSet_iff_forall.mp hnest (A.chartPt i t) hx).self_of_nhds
      rw [h1, Complex.ofReal_one, one_mul, mul_assoc]
    · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
  · simp [hdom]

/-- Exact transport of any smooth $\mathrm{b}$-vector field under `chartPullback` with nested
cutoffs: on `tsupport ψ`, $V$ becomes $\sum_a c_{i, a} \partial_{t_a}$. -/
theorem chartPullback_bVectorFieldOnVanishing {i : Fin A.card}
    {ψ ψ₁ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (hψ : tsupport ψ ⊆ A.chartOpen i) (hψ₁ : tsupport ψ₁ ⊆ A.chartOpen i)
    (hnest : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    (u : vanishingToInfiniteOrder ρ) :
    A.chartPullback i ψ hψ (bVectorFieldOnVanishing ρ V hV u) =
      ∑ a : Fin (n + 1),
        SchwartzMap.smulLeftCLM ℂ (A.chartExt i (ContMDiffMap.ofReal ψ * A.bCoeff V hV i a))
          (coordDerivOp a (A.chartPullback i ψ₁ hψ₁ u)) := by
  ext t
  rw [sum_apply]
  simp only [chartPullback_apply, bVectorFieldOnVanishing_apply]
  by_cases hdom : t ∈ A.chartDom i
  · by_cases hx : A.chartPt i t ∈ tsupport ψ
    · have hψ₁_nhds : ∀ᶠ x in 𝓝 (A.chartPt i t), ψ₁ x = 1 :=
        eventually_nhdsSet_iff_forall.mp hnest (A.chartPt i t) hx
      have hcont_symm : ContinuousAt (A.extChart i).symm (A.chartMap i t) := by
        have h1 := continuousAt_extChartAt_symm' (I := 𝓡∂ (n + 1)) (x := A.center i)
          (x' := A.chartPt i t) (A.chartPt_mem_chartOpen hdom).1
        rwa [← A.extChart_def i, A.extChart_chartPt hdom] at h1
      have hcont_pt : ContinuousAt (A.chartPt i) t :=
        hcont_symm.comp (A.contDiff_chartMap i).continuous.continuousAt
      have hev : (A.chartPullback i ψ₁ hψ₁ u : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 t]
          (fun s ↦ u.1 (A.chartPt i s)) := by
        filter_upwards [(A.isOpen_chartDom i).mem_nhds hdom,
          hcont_pt.preimage_mem_nhds hψ₁_nhds] with s hs h1
        change A.chartExt i (ContMDiffMap.ofReal ψ₁ * u.1) s = u.1 (A.chartPt i s)
        have h1' : ψ₁ (A.chartPt i s) = 1 := h1
        rw [A.chartExt_apply_of_mem _ hs]
        simp only [Pi.mul_apply, ContMDiffMap.ofReal_apply, h1', Complex.ofReal_one, one_mul]
      rw [A.chartExt_apply_of_mem _ hdom]
      simp only [Pi.mul_apply, ContMDiffMap.ofReal_apply]
      rw [A.bCoeff_apply_eq hV u.1 (A.chartPt_mem_chartOpen hdom), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hcb : IsCbSmooth (A.chartExt i (ContMDiffMap.ofReal ψ * A.bCoeff V hV i a)) :=
        A.isCbSmooth_chartExt _ (tsupport_ofReal_mul_subset.trans hψ)
      rw [SchwartzMap.smulLeftCLM_apply_apply hcb.hasTemperateGrowth, smul_eq_mul,
        A.chartExt_apply_of_mem _ hdom, coordDerivOp_apply,
        TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hev.fderiv_eq,
        A.fderiv_comp_chartPt_single u.1 hdom a, A.extChart_chartPt hdom]
      simp only [Pi.mul_apply, ContMDiffMap.ofReal_apply]
      ring
    · rw [A.chartExt_apply_of_mem _ hdom]
      simp only [Pi.mul_apply, ContMDiffMap.ofReal_apply,
        image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hcb : IsCbSmooth (A.chartExt i (ContMDiffMap.ofReal ψ * A.bCoeff V hV i a)) :=
        A.isCbSmooth_chartExt _ (tsupport_ofReal_mul_subset.trans hψ)
      rw [SchwartzMap.smulLeftCLM_apply_apply hcb.hasTemperateGrowth, smul_eq_mul,
        A.chartExt_apply_of_mem _ hdom]
      simp [image_eq_zero_of_notMem_tsupport hx]
  · rw [A.chartExt_apply_of_notMem _ hdom]
    symm
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hcb : IsCbSmooth (A.chartExt i (ContMDiffMap.ofReal ψ * A.bCoeff V hV i a)) :=
      A.isCbSmooth_chartExt _ (tsupport_ofReal_mul_subset.trans hψ)
    rw [SchwartzMap.smulLeftCLM_apply_apply hcb.hasTemperateGrowth, smul_eq_mul,
      A.chartExt_apply_of_notMem _ hdom, zero_mul]

omit [T2Space X] in
/-- Joint injectivity of the chart pullbacks `chiPullback i` on $\dot{C}^\infty(X; \mathbb{C})$. -/
theorem chiPullback_injective {u : vanishingToInfiniteOrder ρ}
    (hu : ∀ i : Fin A.card, A.chiPullback i u = 0) : u = 0 := by
  ext x
  change u.1 x = 0
  have hEq : EqOn (fun y ↦ u.1 y) (fun _ ↦ (0 : ℂ))
      (Set.univ ∩ {y : X | (𝓡∂ (n + 1)).IsInteriorPoint y}) := by
    intro y ⟨_, hint⟩
    have hex : ∃ i : Fin A.card, A.chi i y ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ i : Fin A.card, (A.chi i y) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hnone i, zero_pow two_ne_zero]
      linarith [A.sum_chi_sq y]
    obtain ⟨i, hi_ne⟩ := hex
    have hyi : y ∈ A.chartOpen i := A.tsupport_chi_subset i (subset_tsupport (A.chi i) hi_ne)
    let t := A.chartMapInv i (A.extChart i y)
    have ht_dom : t ∈ A.chartDom i := A.chartMapInv_mem_chartDom hyi hint
    have ht_pt : A.chartPt i t = y := A.chartPt_chartMapInv hyi hint
    have h0 : A.chiPullback i u t = 0 := by rw [hu i]; rfl
    rw [A.chiPullback_apply, A.chartExt_apply_of_mem _ ht_dom, ht_pt] at h0
    simp only [Pi.mul_apply, ContMDiffMap.ofReal_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hi_ne)
  exact eq_of_eqOn_closure (A.dense_inter_isInteriorPoint isOpen_univ (mem_univ x))
    u.1.contMDiff.continuous.continuousAt continuousAt_const hEq

end ChartPullback

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
