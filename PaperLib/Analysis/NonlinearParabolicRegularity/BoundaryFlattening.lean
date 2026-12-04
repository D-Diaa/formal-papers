module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceGreen
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Smooth Boundary Flattening and `W^{1,p}` Boundary Density

Constructs the foundational geometric primitives on any smooth bounded domain
`Ω ⊆ EuclideanSpace ℝ (Fin N)` (`1 ≤ N`):

1. **Coordinate splitting, Householder reflections, and smooth radial bumps**
   (`eucSplitIso`, `householderIso`, `radialBump`): orthogonal maps sending `e₀` to any unit
   vector and smooth `C^∞` radial cutoff functions valid in all dimensions (including `N = 1`).
2. **Local smooth boundary graphs and `W^{1,p}(Ω)` boundary density**
   (`exists_local_smooth_inverse`, `exists_local_boundary_graph`,
   `denseRange_restrictL_ofTestFunctionₗ_top_of_isSmoothBoundedDomain`): proves that smooth
   bounded domains are Lipschitz domains in `eucSplitIso` coordinates and lifts
   `TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top` to `EuclideanSpace ℝ (Fin N)`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal InnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Coordinate Splitting, Householder Reflections, and Radial Bumps -/

section GeometryPrimitives

/-- Linear isometry equivalence splitting `ℝ^N` (`1 ≤ N`) into its `0`-th coordinate and the
remaining `N - 1` tangential coordinates. -/
def eucSplitIso (N : ℕ) (hN : 1 ≤ N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) :=
  let toFun : Euc N → WithLp 2 (ℝ × Euc (N - 1)) := fun x =>
    WithLp.toLp 2 (x ⟨0, hN⟩, WithLp.toLp 2 fun i : Fin (N - 1) => x ⟨i.1 + 1, by omega⟩)
  let invFun : WithLp 2 (ℝ × Euc (N - 1)) → Euc N := fun p =>
    WithLp.toLp 2 fun i : Fin N =>
      if h0 : i.1 = 0 then p.fst else p.snd ⟨i.1 - 1, by omega⟩
  { toFun := toFun
    invFun := invFun
    map_add' := fun x y => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · rfl
      · ext i; rfl
    map_smul' := fun c x => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · rfl
      · ext i; rfl
    left_inv := fun x => by
      ext i
      change (if h0 : i.1 = 0 then x ⟨0, hN⟩ else x ⟨i.1 - 1 + 1, _⟩) = x i
      split_ifs with h0
      · exact congrArg (WithLp.ofLp x) (Fin.ext (by dsimp only; omega))
      · exact congrArg (WithLp.ofLp x) (Fin.ext (by dsimp only; omega))
    right_inv := fun p => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · dsimp only [toFun, invFun]
        simp
      · ext i
        change (if h0 : i.1 + 1 = 0 then p.fst else p.snd ⟨i.1 + 1 - 1, _⟩) = p.snd i
        have hne : i.1 + 1 ≠ 0 := Nat.succ_ne_zero i.1
        rw [dite_eq_right hne]
        exact congrArg (WithLp.ofLp p.snd) (Fin.ext (by dsimp only; omega))
    norm_map' := fun x => by
      have hsq : ‖toFun x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        let eFin : Fin ((N - 1) + 1) ≃ Fin N := finCongr (by omega)
        rw [← eFin.sum_comp, Fin.sum_univ_succ]
        congr 1
      change ‖toFun x‖ = ‖x‖
      nlinarith [norm_nonneg (toFun x), norm_nonneg x] }

@[simp]
theorem eucSplitIso_fst {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    (eucSplitIso N hN x).fst = x ⟨0, hN⟩ := by
  unfold eucSplitIso; rfl

@[simp]
theorem eucSplitIso_symm_zero {N : ℕ} (hN : 1 ≤ N)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :
    (eucSplitIso N hN).symm p ⟨0, hN⟩ = p.fst := by
  rw [← eucSplitIso_fst hN ((eucSplitIso N hN).symm p), LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem eucSplitIso_e0Vec {N : ℕ} (hN : 1 ≤ N) :
    eucSplitIso N hN (e0Vec N hN) =
      WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (N - 1)))) := by
  unfold eucSplitIso
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact e0Vec_apply_zero N hN
  · ext i
    change e0Vec N hN ⟨i.1 + 1, _⟩ = 0
    have hsq : ∑ j : Fin N, ‖e0Vec N hN j‖ ^ 2 = 1 := by
      rw [← PiLp.norm_sq_eq_of_L2, norm_e0Vec, one_pow]
    have h0 : ‖e0Vec N hN ⟨0, hN⟩‖ ^ 2 = 1 := by rw [e0Vec_apply_zero, norm_one, one_pow]
    have hsum0 : ∑ j ∈ Finset.univ.erase ⟨0, hN⟩, ‖e0Vec N hN j‖ ^ 2 = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin N => ‖e0Vec N hN j‖ ^ 2)
        (Finset.mem_univ ⟨0, hN⟩)
      linarith
    have hne : (⟨i.1 + 1, by omega⟩ : Fin N) ≠ ⟨0, hN⟩ := by
      intro h
      have hval : i.1 + 1 = 0 := congrArg Fin.val h
      omega
    have hmem : (⟨i.1 + 1, by omega⟩ : Fin N) ∈ Finset.univ.erase ⟨0, hN⟩ :=
      Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
    have hji : ‖e0Vec N hN ⟨i.1 + 1, by omega⟩‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum0 _ hmem
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hji)

theorem eucSplitIso_symm_one_zero {N : ℕ} (hN : 1 ≤ N) :
    (eucSplitIso N hN).symm
      (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (N - 1))))) = e0Vec N hN := by
  rw [← eucSplitIso_e0Vec hN, LinearIsometryEquiv.symm_apply_apply]

/-- Orthogonal reflection (Householder map) sending `e0Vec N hN` to a prescribed unit vector `v`. -/
def householderIso {N : ℕ} (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N)) (_hv : ‖v‖ = 1) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  if hve : v = e0Vec N hN then
    LinearIsometryEquiv.refl ℝ (Euc N)
  else
    let w : Euc N := v - e0Vec N hN
    have hw0 : w ≠ 0 := sub_ne_zero.2 hve
    have hwsq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw0)
    let f : Euc N →ₗ[ℝ] Euc N :=
      { toFun := fun x => x - (2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) • w
        map_add' := fun x y => by
          rw [inner_add_left, mul_add, add_div, add_smul]
          abel
        map_smul' := fun c x => by
          change c • x - (2 * ⟪c • x, w⟫_ℝ / ‖w‖ ^ 2) • w =
            c • (x - (2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) • w)
          have hmul : 2 * (c * ⟪x, w⟫_ℝ) / ‖w‖ ^ 2 = c * (2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) := by ring
          rw [inner_smul_left, RCLike.conj_to_real, hmul, ← smul_smul, ← smul_sub] }
    have hf : ∀ x, f x = x - (2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) • w := fun _ => rfl
    have hinv : ∀ x, f (f x) = x := fun x => by
      have h0 : ⟪f x, w⟫_ℝ = -⟪x, w⟫_ℝ := by
        rw [hf x, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq w]
        field_simp [hwsq]
        ring
      rw [hf (f x), h0, hf x]
      simp only [mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
    { LinearEquiv.ofInvolutive f hinv with
      norm_map' := fun x => by
        have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
          set α : ℝ := 2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2
          rw [hf x, ← real_inner_self_eq_norm_sq (x - α • w), inner_sub_left,
            inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq x,
            real_inner_self_eq_norm_sq w]
          simp only [RCLike.conj_to_real, real_inner_comm w x, α]
          field_simp [hwsq]
          ring
        change ‖f x‖ = ‖x‖
        nlinarith [norm_nonneg (f x), norm_nonneg x] }

@[simp]
theorem householderIso_apply_e0 {N : ℕ} (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N))
    (hv : ‖v‖ = 1) : householderIso hN v hv (e0Vec N hN) = v := by
  unfold householderIso
  split_ifs with hve
  · exact hve.symm
  · change e0Vec N hN - (2 * ⟪e0Vec N hN, v - e0Vec N hN⟫_ℝ / ‖v - e0Vec N hN‖ ^ 2) •
      (v - e0Vec N hN) = v
    have hwsq : ‖v - e0Vec N hN‖ ^ 2 = 2 - 2 * ⟪v, e0Vec N hN⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq (e0Vec N hN), hv, norm_e0Vec,
        real_inner_comm (e0Vec N hN) v]
      ring
    have hwne : ‖v - e0Vec N hN‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hve))
    have hnum : 2 * ⟪e0Vec N hN, v - e0Vec N hN⟫_ℝ = -‖v - e0Vec N hN‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq (e0Vec N hN), norm_e0Vec,
        real_inner_comm, hwsq]
      ring
    rw [hnum, neg_div, div_self hwne, neg_one_smul, sub_neg_eq_add, add_sub_cancel]

/-- Smooth radial bump function on any normed group, equal to `1` on `closedBall 0 rIn`
and `0` outside `ball 0 rOut`. Works in all dimensions, including zero-dimensional spaces. -/
def radialBump {E : Type*} [NormedAddCommGroup E] (rIn rOut : ℝ) (x : E) : ℝ :=
  1 - Real.smoothTransition ((‖x‖ ^ 2 - rIn ^ 2) / (rOut ^ 2 - rIn ^ 2))

theorem contDiff_radialBump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {rIn rOut : ℝ} : ContDiff ℝ ∞ (radialBump (E := E) rIn rOut) := by
  unfold radialBump
  have hsq : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := by
    have h : (fun x : E => ‖x‖ ^ 2) = fun x => ⟪x, x⟫_ℝ :=
      funext fun x => (real_inner_self_eq_norm_sq x).symm
    rw [h]
    exact contDiff_id.inner ℝ contDiff_id
  have htr : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.sub (htr.comp ((hsq.sub contDiff_const).div_const _))

theorem radialBump_nonneg {E : Type*} [NormedAddCommGroup E]
    (rIn rOut : ℝ) (x : E) : 0 ≤ radialBump rIn rOut x :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

theorem radialBump_le_one {E : Type*} [NormedAddCommGroup E]
    (rIn rOut : ℝ) (x : E) : radialBump rIn rOut x ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem radialBump_eq_one_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {rIn rOut : ℝ} (h0 : 0 ≤ rIn) (hlt : rIn < rOut) {x : E} (hx : ‖x‖ ≤ rIn) :
    radialBump rIn rOut x = 1 := by
  unfold radialBump
  have hden : 0 < rOut ^ 2 - rIn ^ 2 := by nlinarith
  have hnum : ‖x‖ ^ 2 - rIn ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]

theorem radialBump_eq_zero_of_norm_ge {E : Type*} [NormedAddCommGroup E]
    {rIn rOut : ℝ} (h0 : 0 ≤ rIn) (hlt : rIn < rOut) {x : E} (hx : rOut ≤ ‖x‖) :
    radialBump rIn rOut x = 0 := by
  unfold radialBump
  have hden : 0 < rOut ^ 2 - rIn ^ 2 := by nlinarith
  have hge : 1 ≤ (‖x‖ ^ 2 - rIn ^ 2) / (rOut ^ 2 - rIn ^ 2) := by
    rw [one_le_div hden]
    nlinarith [norm_nonneg x]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

theorem tsupport_radialBump_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    {rIn rOut : ℝ} (h0 : 0 ≤ rIn) (hlt : rIn < rOut) :
    tsupport (radialBump (E := E) rIn rOut) ⊆ closedBall 0 rOut := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_contra hnot
  simp only [mem_closedBall, dist_zero_right, not_le] at hnot
  exact hx (radialBump_eq_zero_of_norm_ge h0 hlt hnot.le)

theorem hasCompactSupport_radialBump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {rIn rOut : ℝ} (h0 : 0 ≤ rIn) (hlt : rIn < rOut) :
    HasCompactSupport (radialBump (E := E) rIn rOut) :=
  (isCompact_closedBall (0 : E) rOut).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_radialBump_subset_closedBall h0 hlt)

end GeometryPrimitives

/-! ### Section 2: Local Smooth Boundary Graph and `W^{1,p}` Boundary Density -/

section BoundaryGraphAndDensity

/-- Helper: if `f : E → E` is `C^∞` on an open set `s` containing `a` with invertible derivative
`f₀' : E ≃L[ℝ] E` at `a`, then `f` defines an `OpenPartialHomeomorph` whose inverse is `C^∞` on
an open neighborhood of `f a`. -/
theorem exists_local_smooth_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {s : Set E} {a : E} {f₀' : E ≃L[ℝ] E}
    (hs : IsOpen s) (ha : a ∈ s) (hf : ContDiffOn ℝ ∞ f s)
    (hf' : HasFDerivAt f (f₀' : E →L[ℝ] E) a) :
    ∃ (P : OpenPartialHomeomorph E E) (W U : Set E),
      (P : E → E) = f ∧ IsOpen W ∧ IsOpen U ∧ a ∈ W ∧ f a ∈ U ∧
      W ⊆ P.source ∩ s ∧ U ⊆ P.target ∧ MapsTo f W U ∧ MapsTo P.symm U W ∧
      LeftInvOn P.symm f W ∧ RightInvOn P.symm f U ∧
      ContDiffOn ℝ ∞ P.symm U ∧
      ∀ x ∈ W, ∃ e : E ≃L[ℝ] E, HasFDerivAt f (e : E →L[ℝ] E) x := by
  let P := (hf.contDiffAt (hs.mem_nhds ha)).toOpenPartialHomeomorph f hf' (by simp)
  have hPcoe : (P : E → E) = f := rfl
  have haP : a ∈ P.source :=
    (hf.contDiffAt (hs.mem_nhds ha)).mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hfaP : f a ∈ P.target :=
    (hf.contDiffAt (hs.mem_nhds ha)).image_mem_toOpenPartialHomeomorph_target hf' (by simp)
  have hfderiv_cont : ContinuousAt (fderiv ℝ f) a :=
    (hf.continuousOn_fderiv_of_isOpen hs (by simp)).continuousAt (hs.mem_nhds ha)
  have h_nhds :
      {x : E | ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ f x} ∈ 𝓝 a := by
    have h0 := f₀'.nhds
    rw [← hf'.fderiv] at h0
    exact hfderiv_cont.preimage_mem_nhds h0
  obtain ⟨t, ht_sub, ht_open, hat⟩ := _root_.mem_nhds_iff.mp h_nhds
  let W : Set E := P.source ∩ s ∩ t
  have hW_open : IsOpen W := (P.open_source.inter hs).inter ht_open
  have haW : a ∈ W := ⟨⟨haP, ha⟩, hat⟩
  let U : Set E := P.target ∩ P.symm ⁻¹' W
  have hU_open : IsOpen U := P.isOpen_inter_preimage_symm hW_open
  have hfaU : f a ∈ U := ⟨hfaP, by
    change P.symm (P a) ∈ W
    rw [P.left_inv haP]; exact haW⟩
  have hmaps_f : MapsTo f W U := fun x hx => by
    have hxP : x ∈ P.source := hx.1.1
    refine ⟨P.mapsTo hxP, ?_⟩
    change P.symm (P x) ∈ W
    rw [P.left_inv hxP]; exact hx
  have hmaps_symm : MapsTo P.symm U W := fun y hy => hy.2
  have hleft : LeftInvOn P.symm f W := fun x hx => P.left_inv hx.1.1
  have hright : RightInvOn P.symm f U := fun y hy => P.right_inv hy.1
  have hderivW : ∀ x ∈ W, ∃ e : E ≃L[ℝ] E, HasFDerivAt f (e : E →L[ℝ] E) x :=
    fun x hx => by
      obtain ⟨e, he⟩ := ht_sub hx.2
      refine ⟨e, ?_⟩
      rw [he]
      exact ((hf.contDiffAt (hs.mem_nhds hx.1.2)).differentiableAt (by simp)).hasFDerivAt
  have hsymm_smooth : ContDiffOn ℝ ∞ P.symm U := fun y hy => by
    obtain ⟨e, he⟩ := hderivW (P.symm y) hy.2
    exact (P.contDiffAt_symm hy.1 he (hf.contDiffAt (hs.mem_nhds hy.2.1.2))).contDiffWithinAt
  exact ⟨P, W, U, hPcoe, hW_open, hU_open, haW, hfaU, inter_subset_left, inter_subset_left,
    hmaps_f, hmaps_symm, hleft, hright, hsymm_smooth, hderivW⟩

/-- Near any boundary point `x₀ ∈ frontier Ω` of a smooth bounded domain `Ω ⊆ ℝ^N`, in rotated
coordinates `z = (z₀, z')` aligned with the inward unit normal, `Ω` is locally the epigraph
`g(z') < z₀` of a `C^∞` function `g` with `g 0 = 0` and `fderiv ℝ g 0 = 0`. -/
theorem exists_local_boundary_graph {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
      (g : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (a b : ℝ),
      0 < a ∧ 0 < b ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      ContDiffOn ℝ ∞ g (ball 0 b) ∧
      (∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) b, |g y'| < a) ∧
      (∀ z ∈ normalCylinder a b,
        x₀ + Q ((eucSplitIso N hN).symm z) ∈ Ω ↔ g z.snd < z.fst) ∧
      (∀ z ∈ normalCylinder a b,
        x₀ + Q ((eucSplitIso N hN).symm z) ∈ frontier Ω ↔ g z.snd = z.fst) := by
  obtain ⟨hΩ_open, -, hloc⟩ := isSmoothBoundedDomain_iff.1 hΩ
  obtain ⟨V, φ, hV_open, hx₀V, hφ_smooth, hφ0, hgrad_ne, hV_eq⟩ := hloc x₀ hx₀
  let c : ℝ := ‖gradient φ x₀‖
  have hc_pos : 0 < c := norm_pos_iff.2 hgrad_ne
  let ν : Euc N := -(c⁻¹ • gradient φ x₀)
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc_pos)]
    exact inv_mul_cancel₀ hc_pos.ne'
  let Q : Euc N ≃ₗᵢ[ℝ] Euc N := householderIso hN ν hν_norm
  let e := eucSplitIso N hN
  let E_sp := WithLp 2 (ℝ × Euc (N - 1))
  let φQ : E_sp → ℝ := fun z => φ (x₀ + Q (e.symm z))
  have hφQ_smooth : ContDiff ℝ ∞ φQ :=
    hφ_smooth.comp (contDiff_const.add (Q.toContinuousLinearEquiv.contDiff.comp
      e.symm.toContinuousLinearEquiv.contDiff))
  have hφQ_zero : φQ 0 = 0 := by simp [φQ, hφ0]
  let prodCLE := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))
  have hφQ_deriv0 : HasFDerivAt φQ
      ((-c) • ((ContinuousLinearMap.fst ℝ ℝ (Euc (N - 1))).comp
        prodCLE.toContinuousLinearMap)) 0 := by
    let linMap : E_sp →L[ℝ] Euc N :=
      Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hlin : HasFDerivAt (fun z : E_sp => x₀ + Q (e.symm z)) linMap 0 := by
      convert (linMap.hasFDerivAt (x := (0 : E_sp))).const_add x₀ using 1
      rfl
    have hcomp :=
      (hφ_smooth.differentiable (by simp) (x₀ + Q (e.symm 0))).hasFDerivAt.comp 0 hlin
    have h0eq : x₀ + Q (e.symm 0) = x₀ := by simp
    rw [h0eq] at hcomp
    convert hcomp using 1
    · rfl
    · ext z
      change -c * z.fst = fderiv ℝ φ x₀ (Q (e.symm z))
      rw [← inner_gradient_left]
      have hgrad_eq : gradient φ x₀ = (-c) • ν := by
        simp only [ν, smul_neg, smul_smul, neg_mul, mul_inv_cancel₀ hc_pos.ne', neg_smul, one_smul,
          neg_neg]
      rw [hgrad_eq, real_inner_smul_left, ← householderIso_apply_e0 hN ν hν_norm]
      change -c * z.fst = -c * ⟪Q (e0Vec N hN), Q (e.symm z)⟫_ℝ
      rw [Q.inner_map_map, real_inner_comm, inner_e0Vec, eucSplitIso_symm_zero]
  let F : E_sp → E_sp := fun z => WithLp.toLp 2 (φQ z, z.snd)
  have hF_smooth : ContDiff ℝ ∞ F := by
    have hto : ContDiff ℝ ∞ prodCLE.symm := prodCLE.symm.contDiff
    have hsnd : ContDiff ℝ ∞ ((ContinuousLinearMap.snd ℝ ℝ (Euc (N - 1))).comp
        prodCLE.toContinuousLinearMap) :=
      ((ContinuousLinearMap.snd ℝ ℝ (Euc (N - 1))).comp prodCLE.toContinuousLinearMap).contDiff
    exact hto.comp (hφQ_smooth.prodMk hsnd)
  have hF0 : F 0 = 0 := by
    apply WithLp.ofLp_injective 2; exact Prod.ext hφQ_zero rfl
  let DF0 : E_sp ≃L[ℝ] E_sp :=
    { toFun := fun z => WithLp.toLp 2 (-c * z.fst, z.snd)
      invFun := fun z => WithLp.toLp 2 (-c⁻¹ * z.fst, z.snd)
      map_add' := fun x y => by
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · change -c * (x + y).fst =
            (WithLp.toLp 2 (-c * x.fst, x.snd) + WithLp.toLp 2 (-c * y.fst, y.snd)).fst
          rw [WithLp.add_fst, WithLp.add_fst]
          change -c * (x.fst + y.fst) = -c * x.fst + -c * y.fst
          ring
        · rfl
      map_smul' := fun r x => by
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · change -c * (r • x).fst = (r • WithLp.toLp 2 (-c * x.fst, x.snd)).fst
          rw [WithLp.smul_fst, WithLp.smul_fst]
          change -c * (r * x.fst) = r * (-c * x.fst)
          ring
        · rfl
      left_inv := fun z => by
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · change -c⁻¹ * (-c * z.fst) = z.fst; field_simp [hc_pos.ne']
        · rfl
      right_inv := fun z => by
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · change -c * (-c⁻¹ * z.fst) = z.fst; field_simp [hc_pos.ne']
        · rfl
      continuous_toFun := prodCLE.symm.continuous.comp
        ((continuous_const.mul (continuous_fst.comp prodCLE.continuous)).prodMk
          (continuous_snd.comp prodCLE.continuous))
      continuous_invFun := prodCLE.symm.continuous.comp
        ((continuous_const.mul (continuous_fst.comp prodCLE.continuous)).prodMk
          (continuous_snd.comp prodCLE.continuous)) }
  have hF_deriv0 : HasFDerivAt F (DF0 : E_sp →L[ℝ] E_sp) 0 := by
    let sndL : E_sp →L[ℝ] Euc (N - 1) :=
      (ContinuousLinearMap.snd ℝ ℝ (Euc (N - 1))).comp prodCLE.toContinuousLinearMap
    have hcomp := prodCLE.symm.toContinuousLinearMap.hasFDerivAt.comp 0
      (hφQ_deriv0.prodMk sndL.hasFDerivAt)
    have hDF0_eq : (DF0 : E_sp →L[ℝ] E_sp) =
        prodCLE.symm.toContinuousLinearMap.comp
          (((-c) • ((ContinuousLinearMap.fst ℝ ℝ (Euc (N - 1))).comp
            prodCLE.toContinuousLinearMap)).prod sndL) := by
      ext z
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change -c * z.fst = (-c) * z.fst; rfl
      · rfl
    rw [hDF0_eq]
    exact hcomp
  obtain ⟨P, W0, U0, hPcoe, hW0_open, hU0_open, h0W0, h0U0, -, -, hmapsF, hmapsS, hleft, hright,
    hPsymm_smooth, -⟩ :=
    exists_local_smooth_inverse isOpen_univ (mem_univ (0 : E_sp)) hF_smooth.contDiffOn hF_deriv0
  rw [hF0] at h0U0
  -- Define `g(y') = (P.symm (0, y')).fst`.
  let ι : Euc (N - 1) →L[ℝ] E_sp :=
    prodCLE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (Euc (N - 1)))
  let g : Euc (N - 1) → ℝ := fun y' => (P.symm (ι y')).fst
  have hg0 : g 0 = 0 := by
    have hι0 : ι 0 = F 0 := by rw [hF0]; apply WithLp.ofLp_injective 2; apply Prod.ext <;> rfl
    change (P.symm (ι 0)).fst = 0
    rw [hι0, hleft h0W0]; rfl
  -- Choose `a > 0` so `normalCylinder a a ⊆ W0 ∩ {x₀ + Q (e.symm z) ∈ V} ∩ {∂_0 φQ < 0}`.
  let d0φQ : E_sp → ℝ :=
    fun z => fderiv ℝ φQ z (WithLp.toLp 2 ((1 : ℝ), (0 : Euc (N - 1))))
  have hd0_cont : Continuous d0φQ :=
    (hφQ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd0_zero : d0φQ 0 = -c := by
    change fderiv ℝ φQ 0 (WithLp.toLp 2 ((1 : ℝ), (0 : Euc (N - 1)))) = -c
    rw [hφQ_deriv0.fderiv]
    change (-c) * (1 : ℝ) = -c
    ring
  have hpreV : IsOpen {z : E_sp | x₀ + Q (e.symm z) ∈ V} :=
    hV_open.preimage (continuous_const.add (Q.continuous.comp e.symm.continuous))
  have hpreNeg : IsOpen {z : E_sp | d0φQ z < 0} := isOpen_lt hd0_cont continuous_const
  have h0_inter : (0 : E_sp) ∈ W0 ∩ {z | x₀ + Q (e.symm z) ∈ V} ∩ {z | d0φQ z < 0} :=
    ⟨⟨h0W0, by simpa using hx₀V⟩, by change d0φQ 0 < 0; rw [hd0_zero]; linarith⟩
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.1
    ((hW0_open.inter hpreV).inter hpreNeg) 0 h0_inter
  let a : ℝ := r1 / 2
  have ha_pos : 0 < a := by positivity
  have hcyl_a : normalCylinder (E := Euc (N - 1)) a a ⊆
      W0 ∩ {z | x₀ + Q (e.symm z) ∈ V} ∩ {z | d0φQ z < 0} := by
    intro z hz
    refine hr1_sub ?_
    rw [mem_ball_zero_iff]
    rw [mem_normalCylinder] at hz
    have hsq : ‖z‖ ^ 2 < r1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
      have h1 : |z.fst| < a := abs_lt.2 ⟨hz.1, hz.2.1⟩
      have ha2 : 2 * a ^ 2 < r1 ^ 2 := by dsimp only [a]; nlinarith
      nlinarith [abs_nonneg z.fst, norm_nonneg z.snd, hz.2.2]
    nlinarith [norm_nonneg z]
  -- Choose `b ∈ (0, a]` so `ι (ball 0 b) ⊆ U0` and `|g y'| < a` on `ball 0 b`.
  have hι_open : IsOpen (ι ⁻¹' U0) := hU0_open.preimage ι.continuous
  have h0_ι : (0 : Euc (N - 1)) ∈ ι ⁻¹' U0 := by
    change ι 0 ∈ U0
    have : ι 0 = 0 := map_zero ι
    rw [this]; exact h0U0
  obtain ⟨b1, hb1_pos, hb1_sub⟩ := Metric.isOpen_iff.1 hι_open 0 h0_ι
  have hg_smooth_b1 : ContDiffOn ℝ ∞ g (ball 0 b1) := by
    have hfst : ContDiff ℝ ∞ ((ContinuousLinearMap.fst ℝ ℝ (Euc (N - 1))).comp
        prodCLE.toContinuousLinearMap) :=
      ((ContinuousLinearMap.fst ℝ ℝ (Euc (N - 1))).comp prodCLE.toContinuousLinearMap).contDiff
    exact hfst.comp_contDiffOn (hPsymm_smooth.comp ι.contDiff.contDiffOn hb1_sub)
  have hg_cont0 : ContinuousAt g 0 :=
    (hg_smooth_b1.continuousOn).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hb1_pos))
  obtain ⟨b2, hb2_pos, hb2_sub⟩ := Metric.continuousAt_iff.1 hg_cont0 a ha_pos
  let b : ℝ := min a (min b1 b2)
  have hb_pos : 0 < b := lt_min ha_pos (lt_min hb1_pos hb2_pos)
  have hb_le_a : b ≤ a := min_le_left _ _
  have hb_le_b1 : b ≤ b1 := (min_le_right _ _).trans (min_le_left _ _)
  have hb_le_b2 : b ≤ b2 := (min_le_right _ _).trans (min_le_right _ _)
  have hg_smooth : ContDiffOn ℝ ∞ g (ball 0 b) :=
    hg_smooth_b1.mono (ball_subset_ball hb_le_b1)
  have hg_lt_a : ∀ y' ∈ ball (0 : Euc (N - 1)) b, |g y'| < a := fun y' hy' => by
    have h1 := hb2_sub (by simpa only [dist_zero_right] using
      (mem_ball_zero_iff.1 hy').trans_le hb_le_b2)
    simpa only [hg0, Real.dist_eq, sub_zero] using h1
  -- On `ball 0 b`, `φQ (g y', y') = 0`.
  have hφQ_graph : ∀ y' ∈ ball (0 : Euc (N - 1)) b,
      φQ (WithLp.toLp 2 (g y', y')) = 0 := fun y' hy' => by
    have hmemU : ι y' ∈ U0 := hb1_sub (ball_subset_ball hb_le_b1 hy')
    have hinv_eq : F (P.symm (ι y')) = ι y' := hright hmemU
    have h1 : φQ (P.symm (ι y')) = 0 := congrArg (fun p : E_sp => p.fst) hinv_eq
    have h2 : (P.symm (ι y')).snd = y' := congrArg (fun p : E_sp => p.snd) hinv_eq
    have h3 : P.symm (ι y') = WithLp.toLp 2 (g y', y') := by
      apply WithLp.ofLp_injective 2; exact Prod.ext rfl h2
    rwa [← h3]
  -- Differentiate `y' ↦ φQ (g y', y') = 0` at `0` to get `fderiv ℝ g 0 = 0`.
  have hdg0 : fderiv ℝ g 0 = 0 := by
    let γ : Euc (N - 1) → E_sp := fun y' => WithLp.toLp 2 (g y', y')
    have hg_diff0 : DifferentiableAt ℝ g 0 :=
      (hg_smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hb_pos))).differentiableAt
        (by simp)
    have hγ_deriv0 : HasFDerivAt γ
        (prodCLE.symm.toContinuousLinearMap.comp
          ((fderiv ℝ g 0).prod (ContinuousLinearMap.id ℝ (Euc (N - 1))))) 0 := by
      have h1 := hg_diff0.hasFDerivAt.prodMk (hasFDerivAt_id (0 : Euc (N - 1)))
      exact prodCLE.symm.toContinuousLinearMap.hasFDerivAt.comp 0 h1
    have hγ0 : γ 0 = 0 := by apply WithLp.ofLp_injective 2; exact Prod.ext hg0 rfl
    have hcomp_deriv : HasFDerivAt (fun y' => φQ (γ y'))
        (((-c) • ((ContinuousLinearMap.fst ℝ ℝ (Euc (N - 1))).comp
          prodCLE.toContinuousLinearMap)).comp
          (prodCLE.symm.toContinuousLinearMap.comp
            ((fderiv ℝ g 0).prod (ContinuousLinearMap.id ℝ (Euc (N - 1)))))) 0 :=
      (hγ0.symm ▸ hφQ_deriv0).comp 0 hγ_deriv0
    have hzero_ev : (fun y' => φQ (γ y')) =ᶠ[𝓝 (0 : Euc (N - 1))] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hb_pos)] with y' hy'
      exact hφQ_graph y' hy'
    have hzero_deriv : HasFDerivAt (fun y' => φQ (γ y')) (0 : Euc (N - 1) →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (0 : ℝ) (0 : Euc (N - 1))).congr_of_eventuallyEq hzero_ev
    have heq := hcomp_deriv.unique hzero_deriv
    ext v
    have hv := congrArg (fun L : Euc (N - 1) →L[ℝ] ℝ => L v) heq
    change (-c) * (fderiv ℝ g 0 v) = 0 at hv
    exact (mul_eq_zero.1 hv).resolve_left (neg_ne_zero.2 hc_pos.ne')
  -- Strict monotonicity of `s ↦ φQ (s, y')` on `(-a, a)` for `y' ∈ ball 0 b`.
  have hstrict : ∀ y' ∈ ball (0 : Euc (N - 1)) b,
      StrictAntiOn (fun s : ℝ => φQ (WithLp.toLp 2 (s, y'))) (Ioo (-a) a) := fun y' hy' => by
    refine strictAntiOn_of_deriv_neg (convex_Ioo (-a) a)
      (hφQ_smooth.continuous.comp
        (prodCLE.symm.continuous.comp
          (continuous_id.prodMk continuous_const))).continuousOn fun s hs => ?_
    rw [interior_Ioo] at hs
    have hmem : WithLp.toLp 2 (s, y') ∈ normalCylinder a a := by
      rw [mem_normalCylinder]
      exact ⟨hs.1, hs.2, (mem_ball_zero_iff.1 hy').trans_le hb_le_a⟩
    have hd_neg : d0φQ (WithLp.toLp 2 (s, y')) < 0 := (hcyl_a hmem).2
    have hcurve : HasDerivAt (fun t : ℝ => WithLp.toLp 2 (t, y'))
        (WithLp.toLp 2 ((1 : ℝ), (0 : Euc (N - 1)))) s := by
      have h1 : HasDerivAt (fun t : ℝ => (t, y')) ((1 : ℝ), (0 : Euc (N - 1))) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y')
      exact prodCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h1
    have hcomp := (hφQ_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hcurve
    change deriv (φQ ∘ fun t : ℝ => WithLp.toLp 2 (t, y')) s < 0
    rw [hcomp.deriv]
    exact hd_neg
  have hiff_mem : ∀ z ∈ normalCylinder a b,
      x₀ + Q (e.symm z) ∈ Ω ↔ g z.snd < z.fst := fun z hz => by
    have hz_aa : z ∈ normalCylinder a a := normalCylinder_mono le_rfl hb_le_a hz
    have hzV : x₀ + Q (e.symm z) ∈ V := (hcyl_a hz_aa).1.2
    have hmem_iff : x₀ + Q (e.symm z) ∈ Ω ↔ φQ z < 0 := by
      have h := Set.ext_iff.1 hV_eq (x₀ + Q (e.symm z))
      simp only [mem_inter_iff, hzV, true_and] at h
      exact h
    rw [hmem_iff]
    have hy' : z.snd ∈ ball (0 : Euc (N - 1)) b := by
      rw [mem_ball_zero_iff]; exact (mem_normalCylinder.1 hz).2.2
    have hgz : g z.snd ∈ Ioo (-a) a := abs_lt.1 (hg_lt_a z.snd hy')
    have hzf : z.fst ∈ Ioo (-a) a :=
      ⟨(mem_normalCylinder.1 hz).1, (mem_normalCylinder.1 hz).2.1⟩
    have hz_eq : z = WithLp.toLp 2 (z.fst, z.snd) := rfl
    rw [hz_eq, ← hφQ_graph z.snd hy']
    exact (hstrict z.snd hy').lt_iff_gt hzf hgz
  have hiff_fr : ∀ z ∈ normalCylinder a b,
      x₀ + Q (e.symm z) ∈ frontier Ω ↔ g z.snd = z.fst := fun z hz => by
    have hmem_open : IsOpen (normalCylinder (E := Euc (N - 1)) a b) := isOpen_normalCylinder a b
    have hhy' : z.snd ∈ ball (0 : Euc (N - 1)) b := by
      rw [mem_ball_zero_iff]; exact (mem_normalCylinder.1 hz).2.2
    constructor
    · intro hfr
      have hnot : ¬ g z.snd < z.fst := fun hlt =>
        hfr.2 (hΩ_open.interior_eq.symm ▸ (hiff_mem z hz).2 hlt)
      by_contra hne
      have hlt : z.fst < g z.snd := lt_of_le_of_ne (not_lt.1 hnot) (Ne.symm hne)
      have hopen_lt : IsOpen {w : E_sp | w ∈ normalCylinder a b ∧ w.fst < g w.snd} := by
        have hcont : ContinuousOn (fun w : E_sp => g w.snd - w.fst) (normalCylinder a b) :=
          (hg_smooth.continuousOn.comp
            ((WithLp.prod_continuous_ofLp 2 ℝ (Euc (N - 1))).snd).continuousOn
            (fun w hw => by rw [mem_ball_zero_iff]; exact (mem_normalCylinder.1 hw).2.2)).sub
            ((WithLp.prod_continuous_ofLp 2 ℝ (Euc (N - 1))).fst).continuousOn
        have h1 := hcont.isOpen_inter_preimage hmem_open (isOpen_Ioi (a := (0 : ℝ)))
        convert h1 using 1
        ext w; simp [sub_pos]
      let T : Set (Euc N) := (fun w : E_sp => x₀ + Q (e.symm w)) ''
        {w : E_sp | w ∈ normalCylinder a b ∧ w.fst < g w.snd}
      have hT_open : IsOpen T := by
        let aff : E_sp ≃ₜ Euc N :=
          e.symm.toHomeomorph.trans (Q.toHomeomorph.trans (Homeomorph.addLeft x₀))
        exact aff.isOpenMap _ hopen_lt
      have hxT : x₀ + Q (e.symm z) ∈ T := ⟨z, ⟨hz, hlt⟩, rfl⟩
      obtain ⟨y, hyT, hyΩ⟩ := _root_.mem_closure_iff.1 hfr.1 T hT_open hxT
      obtain ⟨w, ⟨hw_cyl, hw_lt⟩, rfl⟩ := hyT
      exact not_lt.2 hw_lt.le ((hiff_mem w hw_cyl).1 hyΩ)
    · intro heq
      rw [frontier, hΩ_open.interior_eq]
      refine ⟨?_, fun hmem => lt_irrefl _ (heq ▸ (hiff_mem z hz).1 hmem)⟩
      rw [_root_.mem_closure_iff]
      intro U hU hxU
      let γ : ℝ → E_sp := fun t => WithLp.toLp 2 (z.fst + t, z.snd)
      have hγ_cont : Continuous γ :=
        prodCLE.symm.continuous.comp
          ((continuous_const.add continuous_id).prodMk continuous_const)
      have hγ0_eq : γ 0 = z := by
        apply WithLp.ofLp_injective 2; exact Prod.ext (by simp [γ]) rfl
      have hγ0 : x₀ + Q (e.symm (γ 0)) = x₀ + Q (e.symm z) := by rw [hγ0_eq]
      let S_t : Set ℝ := {t : ℝ | γ t ∈ normalCylinder a b ∧ x₀ + Q (e.symm (γ t)) ∈ U}
      have hopen_t : IsOpen S_t :=
        (hmem_open.preimage hγ_cont).inter
          (hU.preimage (continuous_const.add (Q.continuous.comp (e.symm.continuous.comp hγ_cont))))
      have h0_mem : (0 : ℝ) ∈ S_t := ⟨hγ0_eq.symm ▸ hz, by rwa [hγ0]⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hopen_t 0 h0_mem
      have ht_mem : δ / 2 ∈ S_t :=
        hδ_sub (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
      refine ⟨x₀ + Q (e.symm (γ (δ / 2))), ht_mem.2, (hiff_mem (γ (δ / 2)) ht_mem.1).2 ?_⟩
      change g z.snd < z.fst + δ / 2
      linarith
  exact ⟨Q, g, a, b, ha_pos, hb_pos, hg0, hdg0, hg_smooth, hg_lt_a, hiff_mem, hiff_fr⟩

private theorem denseRange_restrictL_pullback_linearIso {F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F']
    {Ω : Opens F} {Ω' : Opens F'} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : F ≃ₗᵢ[ℝ] F')
    (hΩ_eq : (Ω : Set F) = e.toAffineIsometryEquiv ⁻¹' (Ω' : Set F'))
    (hΩ'_eq : (Ω' : Set F') = e.toAffineIsometryEquiv.symm ⁻¹' (Ω : Set F))
    (hdense' : DenseRange fun φ : 𝓓((⊤ : Opens F'), ℝ) =>
      TauCeti.W1p.restrictL (le_top : Ω' ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens F') p φ)) :
    DenseRange fun φ : 𝓓((⊤ : Opens F), ℝ) =>
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens F) p φ) := by
  let g : F ≃ᵃⁱ[ℝ] F' := e.toAffineIsometryEquiv
  let T : TauCeti.W1p volume Ω' p →L[ℝ] TauCeti.W1p volume Ω p :=
    TauCeti.W1p.compAffineIsometryEquivL g hΩ_eq
  have hT_surj : Function.Surjective T := fun u =>
    ⟨TauCeti.W1p.compAffineIsometryEquivL g.symm hΩ'_eq u, by
      have hg_eq : (Ω : Set F) = g.symm.symm ⁻¹' (Ω' : Set F') := by
        simpa only [AffineIsometryEquiv.symm_symm] using hΩ_eq
      simpa only [T, AffineIsometryEquiv.symm_symm] using
        TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
          g.symm hΩ'_eq hg_eq u⟩
  have hcomp_dense := hT_surj.denseRange.comp hdense' T.continuous
  refine hcomp_dense.mono ?_
  rintro _ ⟨φ, rfl⟩
  let ψ : 𝓓((⊤ : Opens F), ℝ) :=
    e.symm.toContinuousLinearEquiv.transportTestFunction (fun _ _ => trivial) φ
  refine ⟨ψ, ?_⟩
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set F))
      (volume.restrict (Ω' : Set F')) :=
    hΩ_eq ▸ e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p ψ),
    ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _)
      (TauCeti.testFunctionLp_apply_ae (mu := volume) p ψ),
    TauCeti.W1p.value_compAffineIsometryEquivL_ae g hΩ_eq
      (TauCeti.W1p.restrictL (le_top : Ω' ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p φ)),
    hmp.quasiMeasurePreserving.ae (TauCeti.W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p φ)),
    hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _)
      (TauCeti.testFunctionLp_apply_ae (mu := volume) p φ))] with x h1 h2 h3 h4 h5
  rw [h1, TauCeti.W1p.value_ofTestFunctionₗ, h2]
  dsimp only [Function.comp_apply, T]
  rw [h3]
  have hgx : g x = e x := rfl
  rw [hgx, h4, TauCeti.W1p.value_ofTestFunctionₗ, h5]
  rw [show (ψ : F → ℝ) x = (φ : F' → ℝ) (e.symm.toContinuousLinearEquiv.symm x) from
    ContinuousLinearEquiv.transportTestFunction_apply e.symm.toContinuousLinearEquiv
      (fun _ _ => trivial) φ x]
  congr 1

/-- **Boundary density of test functions in `W^{1,p}(Ω)`** on any smooth bounded domain
`Ω ⊆ EuclideanSpace ℝ (Fin N)` (`1 ≤ N`, `1 ≤ p < ∞`). -/
theorem denseRange_restrictL_ofTestFunctionₗ_top_of_isSmoothBoundedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) =>
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p φ) := by
  let e := eucSplitIso N hN
  let E_sp := WithLp 2 (ℝ × Euc (N - 1))
  let Ω' : Opens E_sp :=
    ⟨e.symm ⁻¹' (Ω : Set (Euc N)), Ω.isOpen.preimage e.symm.continuous⟩
  have hΩ'_bdd : Bornology.IsBounded (Ω' : Set E_sp) :=
    e.symm.antilipschitzWith.isBounded_preimage hΩ.isBounded
  have hΩ'_lip : (Ω' : Set E_sp).IsLipschitzDomainWith (1 : ℝ≥0) := by
    refine TauCeti.isLipschitzDomainWith_of_contDiffAt_fderiv_eq_zero Ω'.isOpen zero_lt_one ?_
    intro w hw
    have hx₀ : e.symm w ∈ frontier (Ω : Set (Euc N)) := by
      have hfr : e.symm ⁻¹' frontier (Ω : Set (Euc N)) = frontier (Ω' : Set E_sp) :=
        e.symm.toHomeomorph.preimage_frontier (Ω : Set (Euc N))
      exact hfr.symm.subset hw
    obtain ⟨Q, g, a, b, ha, hb, hg0, hdg0, hg_sm, -, hiff, -⟩ :=
      exists_local_boundary_graph hN hΩ hx₀
    let L : E_sp ≃ₗᵢ[ℝ] E_sp := (e.symm.trans Q.symm).trans e
    let e_aff : E_sp ≃ᵃⁱ[ℝ] E_sp :=
      (AffineIsometryEquiv.vaddConst ℝ (-w)).trans L.toAffineIsometryEquiv
    have he_w : e_aff w = 0 := by
      simp [e_aff, vadd_eq_add]
    have he_symm : ∀ z : E_sp, e_aff.symm z = e (e.symm w + Q (e.symm z)) := fun z => by
      apply e_aff.injective
      rw [AffineIsometryEquiv.apply_symm_apply]
      symm
      simp [e_aff, L, vadd_eq_add]
    refine ⟨e_aff, g, a, b, he_w, ha, hb, hg0,
      (hg_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hb))).of_le (by simp), hdg0,
      fun z hz => ?_⟩
    change e.symm (e_aff.symm z) ∈ (Ω : Set (Euc N)) ↔ g z.snd < z.fst
    rw [he_symm z, LinearIsometryEquiv.symm_apply_apply]
    exact hiff z hz
  have hdense' := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top (Ω := Ω') (p := p)
    hpt hΩ'_lip hΩ'_bdd
  have hΩ_eq : (Ω : Set (Euc N)) = e.toAffineIsometryEquiv ⁻¹' (Ω' : Set E_sp) := by
    ext x; simp [Ω', e]
  have hΩ'_eq : (Ω' : Set E_sp) = e.toAffineIsometryEquiv.symm ⁻¹' (Ω : Set (Euc N)) := rfl
  exact denseRange_restrictL_pullback_linearIso e hΩ_eq hΩ'_eq hdense'

end BoundaryGraphAndDensity

end TauCeti.PDE
