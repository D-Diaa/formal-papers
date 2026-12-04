module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import PaperLib.Analysis.LipschitzMaxwellRegularity.HypographExtension
import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinReflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.Analysis.Sobolev.Wkp.Translation

/-!
# Exterior $W^{2,2}$ Extension and Zero-Trace Characterization on Bounded Lipschitz Domains

This module lifts the Lipschitz hypograph $W^{2,2}$ extension operator from `HypographExtension`
to the exterior $(\overline{\Omega})^c$ of any bounded Lipschitz domain
$\Omega \subset \mathbb{R}^3$ via a finite boundary chart cover and smooth partition of unity,
and proves two companion geometric results needed for the Birman--Solomyak regular decomposition:
vanishing Lebesgue measure of $\partial\Omega$, and membership in $W_0^{1,2}(\Omega)$ for
whole-space $W^{1,2}(\mathbb{R}^3)$ functions vanishing almost everywhere outside $\Omega$.

## Main declarations

* `MeasureTheory.bs_vol_frontier_zero_lip`: the boundary $\partial\Omega$
  of a bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$ has Lebesgue measure zero.
* `MeasureTheory.exists_exterior_wkp_two_extension`: bounded $W^{2,2}$ extension operator from
  $(\overline{\Omega})^c$ to $\mathbb{R}^3$.
* `MeasureTheory.mem_w1p0Submodule_of_ae_eq_zero_compl`: any $u \in W^{1,2}(\mathbb{R}^3)$
  vanishing almost everywhere outside a bounded Lipschitz domain $\Omega$ restricts to
  $W_0^{1,2}(\Omega)$.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal Topology

namespace MeasureTheory

section LocalHelpers

private abbrev steinE2 : Euclid3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma norm_steinE2 : ‖steinE2‖ = 1 := by
  simp [steinE2, PiLp.norm_single]

private lemma tangentialCoord_sub_smul_steinE2 (y : Euclid3) (c : ℝ) :
    tangentialCoord (y - c • steinE2) = tangentialCoord y := by
  ext i
  have hne : (⟨i.1, by omega⟩ : Fin 3) ≠ 2 := by
    intro h; have hi := i.isLt; have hv := congrArg Fin.val h; dsimp at hv; omega
  simp [tangentialCoord_apply, steinE2, EuclideanSpace.single, hne]

private lemma verticalCoord_sub_smul_steinE2 (y : Euclid3) (c : ℝ) :
    verticalCoord (y - c • steinE2) = verticalCoord y - c := by
  simp [verticalCoord_apply_of_pos, steinE2, EuclideanSpace.single]

private lemma continuous_tangentialCoord3 :
    Continuous (fun y : Euclid3 ↦ tangentialCoord y) := by
  have hdef : (@tangentialCoord 3) =
      fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩ :=
    funext tangentialCoord_def
  rw [hdef]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (EuclideanSpace.proj ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩ :
      Euclid3 →L[ℝ] ℝ).continuous)

private lemma lipschitzWith_of_bound {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ x' z', |ψ x' - ψ z'| ≤ M * ‖x' - z'‖) :
    LipschitzWith ⟨M, hM⟩ ψ :=
  LipschitzWith.of_dist_le_mul fun x' z' ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hψ x' z'

end LocalHelpers

section SobolevGlueHelpers

/-- Almost-everywhere evaluation of a finite sum in `Lp`. -/
private lemma lp_coeFn_finset_sum {α : Type*} {μ : Measure Euclid3} (s : Finset α)
    (f : α → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, f i) : Euclid3 → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, (f i : Euclid3 → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 μ).trans (EventuallyEq.of_eq (by ext x; simp))
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert hat]

/-- Extension by zero does not increase the $L^2$ norm. -/
private lemma lp_norm_le_of_ae_eq_indicator {F : Type*} [NormedAddCommGroup F]
    {U V : Opens Euclid3} (f : Lp F 2 (volume.restrict U))
    (g : Lp F 2 (volume.restrict V))
    (h : (g : Euclid3 → F) =ᵐ[volume.restrict V] (U : Set Euclid3).indicator f) :
    ‖g‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top ?_
  rw [eLpNorm_congr_ae h]
  calc eLpNorm ((U : Set Euclid3).indicator f) 2 (volume.restrict V)
      ≤ eLpNorm ((U : Set Euclid3).indicator f) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm f 2 (volume.restrict U) :=
        eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet

/-- Extension by zero across an artificial boundary does not increase the $W^{k,2}$ norm. -/
private lemma norm_le_of_value_ae_eq_indicator_of_isClosed
    {U V : Opens Euclid3} {K : Set Euclid3} (hK : IsClosed K)
    (hKV : (V : Set Euclid3) ∩ K ⊆ (U : Set Euclid3)) :
    ∀ (k : ℕ) (u : TauCeti.Wkp volume U 2 k) (w : TauCeti.Wkp volume V 2 k),
      (∀ᵐ x ∂volume.restrict U, x ∉ K → TauCeti.Wkp.value k u x = 0) →
      (TauCeti.Wkp.value k w : Euclid3 → ℝ) =ᵐ[volume.restrict V]
        (U : Set Euclid3).indicator (TauCeti.Wkp.value k u) →
      ‖w‖ ≤ ‖u‖ := by
  intro k
  induction k with
  | zero =>
    intro u w _ hw
    have hle := lp_norm_le_of_ae_eq_indicator
      (TauCeti.Wkp.value 0 u) (TauCeti.Wkp.value 0 w) hw
    simpa only [TauCeti.Wkp.value_zero] using hle
  | succ k ih =>
    intro u w hu hw
    have hlo_hu : ∀ᵐ x ∂volume.restrict U,
        x ∉ K → TauCeti.Wkp.value k (TauCeti.Wkp.lowerOrder k u) x = 0 := by
      simpa only [TauCeti.Wkp.value_succ] using hu
    have hlo_hw : (TauCeti.Wkp.value k (TauCeti.Wkp.lowerOrder k w) : Euclid3 → ℝ) =ᵐ[
        volume.restrict V]
        (U : Set Euclid3).indicator (TauCeti.Wkp.value k (TauCeti.Wkp.lowerOrder k u)) := by
      simpa only [TauCeti.Wkp.value_succ] using hw
    have hlo : ‖TauCeti.Wkp.lowerOrder k w‖ ≤ ‖TauCeti.Wkp.lowerOrder k u‖ :=
      ih (TauCeti.Wkp.lowerOrder k u) (TauCeti.Wkp.lowerOrder k w) hlo_hu hlo_hw
    have hgr : ‖TauCeti.Wkp.iteratedGradient k w‖ ≤ ‖TauCeti.Wkp.iteratedGradient k u‖ :=
      lp_norm_le_of_ae_eq_indicator _ _
        (TauCeti.Wkp.iteratedGradient_ae_eq_indicator_of_isClosed hK hKV k hu hw)
    have hsq_w := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k w
    have hsq_u := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u
    nlinarith [norm_nonneg w, norm_nonneg u, norm_nonneg (TauCeti.Wkp.lowerOrder k w),
      norm_nonneg (TauCeti.Wkp.lowerOrder k u), norm_nonneg (TauCeti.Wkp.iteratedGradient k w),
      norm_nonneg (TauCeti.Wkp.iteratedGradient k u)]

/-- Multiplication by a smooth compactly supported scalar function acts boundedly on
$W^{2,2}(U)$ for any open set $U \subseteq \mathbb{R}^3$ (not necessarily bounded). -/
private lemma exists_mul_compactSupport_wkp_two (U : Opens Euclid3)
    {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : TauCeti.Wkp volume U 2 2,
      ∃ w : TauCeti.Wkp volume U 2 2,
        (TauCeti.Wkp.value 2 w : Euclid3 → ℝ) =ᵐ[volume.restrict U]
          (fun x ↦ χ x * TauCeti.Wkp.value 2 u x) ∧
        ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨R, hR⟩ := hχ_cs.isBounded.subset_ball (0 : Euclid3)
  let V : Opens Euclid3 := U ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  have hV_cl : closure (V : Set Euclid3) ⊆ closedBall (0 : Euclid3) R :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hV_cpt : IsCompact (closure (V : Set Euclid3)) :=
    (isCompact_closedBall (0 : Euclid3) R).of_isClosed_subset isClosed_closure hV_cl
  let M_op := TauCeti.Wkp.contDiffOnSMulL (mu := volume) (Omega := V) (p := 2)
    uniqueDiffOn_univ hV_cpt (subset_univ _) 2 hχ.contDiffOn
  have hKV : (U : Set Euclid3) ∩ tsupport χ ⊆ (V : Set Euclid3) :=
    fun x ⟨hxU, hxχ⟩ ↦ ⟨hxU, hR hxχ⟩
  refine ⟨‖M_op‖, norm_nonneg _, fun u ↦ ?_⟩
  let uV := TauCeti.Wkp.restrictL (inf_le_left : V ≤ U) 2 u
  let v := M_op uV
  have hv_ae : (TauCeti.Wkp.value 2 v : Euclid3 → ℝ) =ᵐ[volume.restrict V]
      fun x ↦ χ x * TauCeti.Wkp.value 2 u x := by
    filter_upwards [TauCeti.Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hV_cpt (subset_univ _)
        2 hχ.contDiffOn uV,
      TauCeti.Wkp.value_restrictL_ae (inf_le_left : V ≤ U) 2 u] with x h1 h2
    rw [h1, h2]
  have hv0 : ∀ᵐ x ∂volume.restrict V, x ∉ tsupport χ → TauCeti.Wkp.value 2 v x = 0 := by
    filter_upwards [hv_ae] with x hx hnot
    rw [hx, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  obtain ⟨w, hw⟩ := TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed
    (isClosed_tsupport χ) hKV 2 v hv0
  have hw_ae : (TauCeti.Wkp.value 2 w : Euclid3 → ℝ) =ᵐ[volume.restrict U]
      fun x ↦ χ x * TauCeti.Wkp.value 2 u x := by
    have hv_vol : ∀ᵐ x ∂volume, x ∈ (V : Set Euclid3) →
        TauCeti.Wkp.value 2 v x = χ x * TauCeti.Wkp.value 2 u x :=
      (ae_restrict_iff' V.isOpen.measurableSet).mp hv_ae
    filter_upwards [hw, ae_restrict_of_ae hv_vol,
      ae_restrict_mem U.isOpen.measurableSet] with x hx1 hx2 hxU
    rw [hx1]
    by_cases hxV : x ∈ (V : Set Euclid3)
    · rw [indicator_of_mem hxV, hx2 hxV]
    · have hnot : x ∉ tsupport χ := fun hts ↦ hxV (hKV ⟨hxU, hts⟩)
      rw [indicator_of_notMem hxV, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hw_norm : ‖w‖ ≤ ‖M_op‖ * ‖u‖ := by
    calc ‖w‖ ≤ ‖v‖ := norm_le_of_value_ae_eq_indicator_of_isClosed
            (isClosed_tsupport χ) hKV 2 v w hv0 hw
      _ ≤ ‖M_op‖ * ‖uV‖ := M_op.le_opNorm uV
      _ ≤ ‖M_op‖ * ‖u‖ := mul_le_mul_of_nonneg_left
            (TauCeti.Wkp.norm_restrictL_le (inf_le_left : V ≤ U) 2 u) (norm_nonneg _)
  exact ⟨w, hw_ae, hw_norm⟩

/-- Any rigid Euclidean motion `x ↦ Q x + b` mapping `U` into `V` is a change of variables of
every Sobolev order with derivative bound `1` and Jacobian `|det Q|`. -/
private lemma isChangeOfVariables_rigid (k : ℕ) (U V : Opens Euclid3)
    (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (b : Euclid3)
    (hmaps : MapsTo (fun x ↦ Q x + b) U V) :
    TauCeti.Wkp.IsChangeOfVariables k U V (fun x ↦ Q x + b) 1
      |(Q : Euclid3 →L[ℝ] Euclid3).det| := by
  have hd : fderiv ℝ (fun x : Euclid3 ↦ Q x + b) = fun _ ↦ (Q : Euclid3 →L[ℝ] Euclid3) :=
    funext fun x ↦ ((Q.toContinuousLinearMap.hasFDerivAt (x := x)).add_const b).fderiv
  exact
    { contDiffOn := (Q.toContinuousLinearMap.contDiff.add contDiff_const).contDiffOn
      differentiableOn := (Q.toContinuousLinearMap.differentiable.add_const b).differentiableOn
      injOn := ((add_left_injective b).comp Q.injective).injOn
      mapsTo := hmaps
      norm_iteratedFDeriv_le := fun i hi _ x _ ↦ by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [← norm_iteratedFDeriv_fderiv]
        rcases n with _ | n
        · simp [hd]
        · rw [hd, iteratedFDeriv_const_of_ne n.succ_ne_zero]; simp
      pos := abs_pos.2 (LinearEquiv.isUnit_det' Q.toLinearEquiv).ne_zero
      le_abs_det := fun x _ ↦ by rw [congrFun hd x] }

/-- Forward rigid chart coordinates `C.toCoord` preserve Lebesgue volume on $\mathbb{R}^3$. -/
private lemma measurePreserving_toCoord (C : BoundaryGraphChart 3) :
    MeasurePreserving C.toCoord volume volume := by
  have heq : C.toCoord = (fun x ↦ C.rotation x) ∘ (fun x ↦ x + (-C.center)) := by
    ext x
    simp [BoundaryGraphChart.toCoord_apply, sub_eq_add_neg]
  rw [heq]
  exact C.rotation.measurePreserving.comp (measurePreserving_add_right volume (-C.center))

/-- Inverse rigid chart coordinates `C.fromCoord` preserve Lebesgue volume on $\mathbb{R}^3$. -/
private lemma measurePreserving_fromCoord (C : BoundaryGraphChart 3) :
    MeasurePreserving C.fromCoord volume volume := by
  have heq : C.fromCoord = (fun x ↦ C.center + x) ∘ (fun y ↦ C.rotation.symm y) := by
    ext y
    simp [BoundaryGraphChart.fromCoord_apply]
  rw [heq]
  exact (measurePreserving_add_left volume C.center).comp C.rotation.symm.measurePreserving

/-- Telescoping partition-of-unity identity for the smooth functions
`θ k x = η k x * ∏_{j < k} (1 - η j x)`. -/
private lemma sum_partition_eq_one_sub_prod {N : ℕ} (η : Fin N → Euclid3 → ℝ)
    (x : Euclid3) :
    ∀ m ≤ N,
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < m),
          (η k x * ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), (1 - η j x)) =
        1 - ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), (1 - η j x) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    have hlt : m < N := Nat.lt_of_succ_le hm
    let k₀ : Fin N := ⟨m, hlt⟩
    have hfilt_eq : Finset.univ.filter (fun k : Fin N ↦ k.1 < m + 1) =
        insert k₀ (Finset.univ.filter (fun k : Fin N ↦ k.1 < m)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        k₀]
      omega
    have hk₀_not : k₀ ∉ Finset.univ.filter (fun k : Fin N ↦ k.1 < m) := by
      simp [k₀]
    have hlt_eq : Finset.univ.filter (fun j : Fin N ↦ j < k₀) =
        Finset.univ.filter (fun j : Fin N ↦ j.1 < m) := by
      ext j
      simp [Fin.lt_def, k₀]
    rw [hfilt_eq, Finset.sum_insert hk₀_not, Finset.prod_insert hk₀_not, hlt_eq,
      ih (Nat.le_of_succ_le hm)]
    ring

/-- Finite boundary chart cover and companion smooth partition of unity for any bounded
Lipschitz domain $\Omega \subset \mathbb{R}^3$. -/
private lemma exists_boundary_cover_partition {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ (r₀ M : ℝ) (N : ℕ) (C : Fin N → BoundaryGraphChart 3)
      (θ χ : Fin N → Euclid3 → ℝ),
      0 < r₀ ∧ 0 < M ∧
      (∀ k, (C k).profile 0 = 0) ∧
      (∀ k a b, |(C k).profile a - (C k).profile b| ≤ M * ‖a - b‖) ∧
      (∀ k, (C k).MatchesCylinder r₀ M Ω) ∧
      frontier Ω ⊆ ⋃ k : Fin N, ball (C k).center (r₀ / 4) ∧
      (∀ k, ContDiff ℝ ∞ (θ k) ∧ HasCompactSupport (θ k) ∧
        tsupport (θ k) ⊆ ball (C k).center (r₀ / 2)) ∧
      (∀ x ∈ ⋃ k : Fin N, ball (C k).center (r₀ / 4), ∑ k : Fin N, θ k x = 1) ∧
      (∀ k, ContDiff ℝ ∞ (χ k) ∧ HasCompactSupport (χ k) ∧
        tsupport (χ k) ⊆ ball (C k).center (3 * r₀ / 4) ∧
        ∀ x ∈ tsupport (θ k), χ k x = 1) := by
  obtain ⟨hbdd, r₀, M, hLip⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  obtain ⟨_, hr₀, hM, _, hcharts⟩ := hasLipschitzBoundary_iff.mp hLip
  have hfr_cpt : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose chart hcent hzero hlip hmatch using fun z : frontier Ω ↦ hcharts z.1 z.2
  have hcov : frontier Ω ⊆ ⋃ z : frontier Ω, ball z.1 (r₀ / 4) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by positivity)⟩
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover (fun z : frontier Ω ↦ ball z.1 (r₀ / 4))
    (fun _ ↦ isOpen_ball) hcov
  let N : ℕ := Fintype.card t
  let e : t ≃ Fin N := Fintype.equivFin t
  let C : Fin N → BoundaryGraphChart 3 := fun k ↦ chart (e.symm k).1
  have hC_cent : ∀ k, (C k).center = (e.symm k).1.1 := fun k ↦ hcent (e.symm k).1
  have hfr_sub : frontier Ω ⊆ ⋃ k : Fin N, ball (C k).center (r₀ / 4) := by
    intro x hx
    obtain ⟨z, hz_mem, hxz⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨e ⟨z, hz_mem⟩, ?_⟩
    simpa only [hC_cent, Equiv.symm_apply_apply] using hxz
  have hex_η : ∀ k : Fin N, ∃ η : Euclid3 → ℝ,
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ ball (C k).center (r₀ / 2) ∧
      ∀ x ∈ ball (C k).center (r₀ / 4), η x = 1 := fun k ↦ by
    have hsub : closedBall (C k).center (r₀ / 4) ⊆ ball (C k).center (r₀ / 2) :=
      closedBall_subset_ball (by linarith)
    obtain ⟨η, hη_cd, _, hη_one, hη_cs, hη_ts⟩ :=
      (isCompact_closedBall (C k).center (r₀ / 4)).exists_contDiff_cutoff isOpen_ball hsub
    refine ⟨η, hη_cd, hη_cs, hη_ts, fun x hx ↦ ?_⟩
    exact interior_subset (hη_one (ball_subset_closedBall hx))
  choose η hη_cd hη_cs hη_ts hη_one using hex_η
  let θ : Fin N → Euclid3 → ℝ := fun k x ↦
    η k x * ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), (1 - η j x)
  have hθ_props : ∀ k : Fin N, ContDiff ℝ ∞ (θ k) ∧ HasCompactSupport (θ k) ∧
      tsupport (θ k) ⊆ ball (C k).center (r₀ / 2) := fun k ↦ by
    have hprod_cd : ∀ s : Finset (Fin N),
        ContDiff ℝ ∞ (fun x ↦ ∏ j ∈ s, (1 - η j x)) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Euclid3 ↦ (1 : ℝ))
      · intro a t hat ih
        simpa [Finset.prod_insert hat] using (contDiff_const.sub (hη_cd a)).mul ih
    refine ⟨(hη_cd k).mul (hprod_cd _), (hη_cs k).mul_right,
      tsupport_mul_subset_left.trans (hη_ts k)⟩
  have hθ_sum :
      ∀ x ∈ ⋃ k : Fin N, ball (C k).center (r₀ / 4), ∑ k : Fin N, θ k x = 1 := by
    intro x hx
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hx
    have hfilt_all : Finset.univ.filter (fun k : Fin N ↦ k.1 < N) = Finset.univ := by
      ext k; simp
    have htel := sum_partition_eq_one_sub_prod η x N le_rfl
    rw [hfilt_all] at htel
    have hprod0 : ∏ j : Fin N, (1 - η j x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hη_one k₀ x hk₀, sub_self])
    change ∑ k : Fin N, θ k x = 1
    linarith
  have hex_χ : ∀ k : Fin N, ∃ χ : Euclid3 → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ball (C k).center (3 * r₀ / 4) ∧
      ∀ x ∈ tsupport (θ k), χ x = 1 := fun k ↦ by
    have hsub : tsupport (θ k) ⊆ ball (C k).center (3 * r₀ / 4) :=
      (hθ_props k).2.2.trans (ball_subset_ball (by linarith))
    obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cs, hχ_ts⟩ :=
      (hθ_props k).2.1.exists_contDiff_cutoff isOpen_ball hsub
    exact ⟨χ, hχ_cd, hχ_cs, hχ_ts, fun x hx ↦ interior_subset (hχ_one hx)⟩
  choose χ hχ_cd hχ_cs hχ_ts hχ_one using hex_χ
  exact ⟨r₀, M, N, C, θ, χ, hr₀, hM, fun k ↦ hzero (e.symm k).1,
    fun k ↦ hlip (e.symm k).1, fun k ↦ hmatch (e.symm k).1, hfr_sub, hθ_props, hθ_sum,
    fun k ↦ ⟨hχ_cd k, hχ_cs k, hχ_ts k, hχ_one k⟩⟩

end SobolevGlueHelpers

section FrontierMeasureZero

/-- The boundary $\partial\Omega$ of a bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$
has three-dimensional Lebesgue measure zero. -/
theorem bs_vol_frontier_zero_lip {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    volume (frontier Ω) = 0 := by
  obtain ⟨r₀, M, N, C, _, _, hr₀, hM, _, hlip, hmatch, hfr_sub, -, -, -⟩ :=
    exists_boundary_cover_partition hΩ
  have hsub :
      frontier Ω ⊆ ⋃ k : Fin N, (ball (C k).center r₀ ∩ frontier Ω) := fun x hx ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hfr_sub hx)
    exact mem_iUnion.mpr ⟨k, ball_subset_ball (by linarith) hk, hx⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  let G : Set Euclid3 := {y | verticalCoord y = (C k).profile (tangentialCoord y)}
  have hG_closed : IsClosed G :=
    isClosed_eq (continuous_verticalCoord 3)
      ((lipschitzWith_of_bound hM.le (hlip k)).continuous.comp continuous_tangentialCoord3)
  have hG_zero : volume G = 0 :=
    PaperLib.MeasureTheory.volume_graph_eq_zero_of_lipschitz
      (lipschitzWith_of_bound hM.le (hlip k))
  have hpiece : ball (C k).center r₀ ∩ frontier Ω ⊆ (C k).toCoord ⁻¹' G := by
    rw [(C k).inter_ball_frontier_eq (hmatch k) hr₀ hM.le]
    intro z hz
    exact hz.2
  refine measure_mono_null hpiece ?_
  rw [(measurePreserving_toCoord (C k)).measure_preimage hG_closed.measurableSet.nullMeasurableSet]
  exact hG_zero

end FrontierMeasureZero

section ExteriorWkpExtension

/-- Inside the chart ball $B(z, r_0)$, points in $(\overline{\Omega})^c$ correspond precisely to
the open Lipschitz hypograph $\{y_3 < \psi(y')\}$. -/
private lemma fromCoord_mem_compl_closure_iff {Ω : Set Euclid3} (hopen : IsOpen Ω)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) {C : BoundaryGraphChart 3}
    (hmatch : C.MatchesCylinder r₀ M Ω) {y : Euclid3} (hy : y ∈ ball (0 : Euclid3) r₀) :
    C.fromCoord y ∈ (closure Ω)ᶜ ↔ verticalCoord y < C.profile (tangentialCoord y) := by
  have hx_ball : C.fromCoord y ∈ ball C.center r₀ := by
    rw [mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
      C.rotation.symm.norm_map]
    simpa [mem_ball, dist_eq_norm] using hy
  have hy_cyl : y ∈ boundaryCylinder 3 r₀ M := by
    simpa only [C.toCoord_fromCoord] using
      C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hx_ball
  have hmc := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
  have hmem_Ω : C.fromCoord y ∈ Ω ↔ C.profile (tangentialCoord y) < verticalCoord y := by
    have h := Set.ext_iff.mp hmc.1 y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hy_cyl, and_true, true_and] at h
    exact h
  have hmem_fr :
      C.fromCoord y ∈ frontier Ω ↔ verticalCoord y = C.profile (tangentialCoord y) := by
    have h := Set.ext_iff.mp hmc.2 y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hy_cyl, and_true, true_and] at h
    exact h
  have hcl_iff : C.fromCoord y ∈ closure Ω ↔
      C.fromCoord y ∈ Ω ∨ C.fromCoord y ∈ frontier Ω := by
    constructor
    · intro hcl
      by_cases h : C.fromCoord y ∈ Ω
      · exact Or.inl h
      · exact Or.inr ⟨hcl, by rwa [hopen.interior_eq]⟩
    · rintro (h | h)
      · exact subset_closure h
      · exact frontier_subset_closure h
  rw [mem_compl_iff, hcl_iff, not_or, hmem_Ω, hmem_fr, not_lt]
  exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, hlt.ne⟩⟩

/-- Bounded $W^{2,2}$ extension operator from the exterior $(\overline{\Omega})^c$ of any
bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$ to $\mathbb{R}^3$. -/
theorem exists_exterior_wkp_two_extension {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : TauCeti.Wkp volume ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl⟩ 2 2,
        ∃ w : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2,
          TauCeti.Wkp.restrictL
            (le_top : ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl⟩ ≤ ⊤) 2 w = u ∧
          ‖w‖ ≤ C * ‖u‖ := by
  let E : Opens Euclid3 := ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨r₀, M, N, C, θ, χ, hr₀, hM, _, hlip, hmatch,
    hfr_sub, hθ_props, hθ_sum, hχ_props⟩ := exists_boundary_cover_partition hΩ
  let W : Set Euclid3 := ⋃ k : Fin N, ball (C k).center (r₀ / 4)
  have hW_open : IsOpen W := isOpen_iUnion fun _ ↦ isOpen_ball
  -- Prepare per-chart operators and norm constants independent of `u`.
  let H : Fin N → Opens Euclid3 := fun k ↦
    ⟨{y : Euclid3 | verticalCoord y < (C k).profile (tangentialCoord y)},
      PaperLib.MeasureTheory.isOpen_hypograph_of_lipschitz
        (lipschitzWith_of_bound hM.le (hlip k))⟩
  let B : Fin N → Opens Euclid3 := fun k ↦ ⟨ball (C k).center r₀, isOpen_ball⟩
  let B0 : Opens Euclid3 := ⟨ball (0 : Euclid3) r₀, isOpen_ball⟩
  have hmaps_from : ∀ k, MapsTo (C k).fromCoord (H k ⊓ B0 : Opens Euclid3) (E ⊓ B k) := by
    intro k y ⟨hyH, hyB0⟩
    refine ⟨(fromCoord_mem_compl_closure_iff hΩ.isOpen hr₀ hM.le (hmatch k) hyB0).mpr hyH,
      ?_⟩
    rw [Opens.coe_mk, mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply,
      add_sub_cancel_left, (C k).rotation.symm.norm_map]
    simpa [B0, mem_ball, dist_eq_norm] using hyB0
  have hcov_from : ∀ k, TauCeti.Wkp.IsChangeOfVariables 2 (H k ⊓ B0) (E ⊓ B k) (C k).fromCoord
      1 |((C k).rotation.symm : Euclid3 →L[ℝ] Euclid3).det| := fun k ↦ by
    have heq : (C k).fromCoord = fun y ↦ (C k).rotation.symm y + (C k).center := by
      ext y; simp [BoundaryGraphChart.fromCoord_apply, add_comm]
    rw [heq]
    exact isChangeOfVariables_rigid 2 (H k ⊓ B0) (E ⊓ B k) (C k).rotation.symm (C k).center
      fun y hy ↦ by
        have h := hmaps_from k hy
        rw [heq] at h
        exact h
  have hcov_to : ∀ k,
      TauCeti.Wkp.IsChangeOfVariables 2 (⊤ : Opens Euclid3) (⊤ : Opens Euclid3)
        (C k).toCoord 1 |((C k).rotation : Euclid3 →L[ℝ] Euclid3).det| := fun k ↦ by
    have heq : (C k).toCoord = fun x ↦ (C k).rotation x + (-(C k).rotation (C k).center) := by
      ext x; simp [BoundaryGraphChart.toCoord_apply, sub_eq_add_neg]
    rw [heq]
    exact isChangeOfVariables_rigid 2 ⊤ ⊤ (C k).rotation (-(C k).rotation (C k).center)
      (fun _ _ ↦ trivial)
  choose C_θ hC_θ_nn hmul_θ using
    fun k ↦ exists_mul_compactSupport_wkp_two E (hθ_props k).1 (hθ_props k).2.1
  choose C_hyp hC_hyp_nn hhyp using
    fun k ↦ exists_hypograph_wkp_two_extension hM.le (hlip k)
  choose C_χ hC_χ_nn hmul_χ using fun k ↦
    exists_mul_compactSupport_wkp_two (⊤ : Opens Euclid3) (hχ_props k).1 (hχ_props k).2.1
  let B_from : Fin N → ℝ := fun k ↦
    ‖(TauCeti.Wkp.compL (mu := volume) (p := 2) (hcov_from k) (by norm_num) :
      TauCeti.Wkp volume (E ⊓ B k) 2 2 →L[ℝ] TauCeti.Wkp volume (H k ⊓ B0) 2 2)‖
  let B_to : Fin N → ℝ := fun k ↦
    ‖(TauCeti.Wkp.compL (mu := volume) (p := 2) (hcov_to k) (by norm_num) :
      TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2 →L[ℝ]
        TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2)‖
  let C_tot : ℝ := (1 + ∑ k : Fin N, C_θ k) +
    ∑ k : Fin N, C_χ k * B_to k * C_hyp k * B_from k * C_θ k
  have hC_tot_nn : 0 ≤ C_tot := by
    refine add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ ↦ hC_θ_nn k))
      (Finset.sum_nonneg fun k _ ↦ ?_)
    have h1 : 0 ≤ B_from k := norm_nonneg _
    have h2 : 0 ≤ B_to k := norm_nonneg _
    have h3 := hC_χ_nn k
    have h4 := hC_hyp_nn k
    have h5 := hC_θ_nn k
    positivity
  refine ⟨C_tot, hC_tot_nn, fun u ↦ ?_⟩
  -- Step 1: localized pieces `u_k = θ_k u` on `E` and their whole-space extensions `w_k`.
  choose u_k hu_k_ae hu_k_norm using fun k ↦ hmul_θ k u
  have hex_wk : ∀ k : Fin N, ∃ w_k : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2,
      TauCeti.Wkp.restrictL (le_top : E ≤ ⊤) 2 w_k = u_k k ∧
      ‖w_k‖ ≤ C_χ k * B_to k * C_hyp k * B_from k * C_θ k * ‖u‖ := by
    intro k
    let u_loc := TauCeti.Wkp.restrictL (inf_le_left : E ⊓ B k ≤ E) 2 (u_k k)
    let v_loc := TauCeti.Wkp.compL (mu := volume) (p := 2) (hcov_from k) (by norm_num) u_loc
    let K_k : Set Euclid3 := (C k).toCoord '' tsupport (θ k)
    have hto_cont : Continuous (C k).toCoord := by
      rw [BoundaryGraphChart.toCoord_def (C k)]
      exact (C k).rotation.continuous.comp (continuous_id.sub continuous_const)
    have hKk_cpt : IsCompact K_k := (hθ_props k).2.1.image hto_cont
    have hKk_sub_B0 : K_k ⊆ (B0 : Set Euclid3) := by
      rintro y ⟨x, hx, rfl⟩
      have hxB : x ∈ ball (C k).center (r₀ / 2) := (hθ_props k).2.2 hx
      rw [mem_ball, dist_eq_norm] at hxB
      change (C k).toCoord x ∈ ball (0 : Euclid3) r₀
      rw [mem_ball, dist_zero_right, BoundaryGraphChart.toCoord_apply, (C k).rotation.norm_map]
      linarith
    have hKk_sub : (H k : Set Euclid3) ∩ K_k ⊆ (H k ⊓ B0 : Set Euclid3) :=
      fun y ⟨hyH, hyK⟩ ↦ ⟨hyH, hKk_sub_B0 hyK⟩
    have hvloc_val :
        (TauCeti.Wkp.value 2 v_loc : Euclid3 → ℝ) =ᵐ[volume.restrict (H k ⊓ B0)]
          fun y ↦ TauCeti.Wkp.value 2 u_loc ((C k).fromCoord y) :=
      TauCeti.Wkp.value_compL_ae (hcov_from k) (by norm_num) u_loc
    have huloc_val : (TauCeti.Wkp.value 2 u_loc : Euclid3 → ℝ) =ᵐ[volume.restrict (E ⊓ B k)]
        TauCeti.Wkp.value 2 (u_k k) :=
      TauCeti.Wkp.value_restrictL_ae (inf_le_left : E ⊓ B k ≤ E) 2 (u_k k)
    have hvloc_zero : ∀ᵐ y ∂volume.restrict (H k ⊓ B0),
        y ∉ K_k → TauCeti.Wkp.value 2 v_loc y = 0 := by
      have h1 : ∀ᵐ x ∂volume, x ∈ (E ⊓ B k : Set Euclid3) →
          TauCeti.Wkp.value 2 u_loc x = TauCeti.Wkp.value 2 (u_k k) x :=
        (ae_restrict_iff' (E ⊓ B k).isOpen.measurableSet).mp huloc_val
      have h2 : ∀ᵐ x ∂volume, x ∈ (E : Set Euclid3) →
          TauCeti.Wkp.value 2 (u_k k) x = θ k x * TauCeti.Wkp.value 2 u x :=
        (ae_restrict_iff' E.isOpen.measurableSet).mp (hu_k_ae k)
      have h1' := (measurePreserving_fromCoord (C k)).quasiMeasurePreserving.ae h1
      have h2' := (measurePreserving_fromCoord (C k)).quasiMeasurePreserving.ae h2
      filter_upwards [hvloc_val, ae_restrict_of_ae h1', ae_restrict_of_ae h2',
        ae_restrict_mem (H k ⊓ B0).isOpen.measurableSet] with y hy1 hy2 hy3 hyHB hyK
      have hmap : (C k).fromCoord y ∈ (E ⊓ B k : Set Euclid3) := hmaps_from k hyHB
      have hnot_ts : (C k).fromCoord y ∉ tsupport (θ k) := fun hts ↦
        hyK ((C k).mem_image_toCoord.mpr hts)
      rw [hy1, hy2 hmap, hy3 hmap.1, image_eq_zero_of_notMem_tsupport hnot_ts, zero_mul]
    obtain ⟨v_k, hv_k_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed
      hKk_cpt.isClosed hKk_sub 2 v_loc hvloc_zero
    have hv_k_zero :
        ∀ᵐ y ∂volume.restrict (H k), y ∉ K_k → TauCeti.Wkp.value 2 v_k y = 0 :=
      TauCeti.Wkp.value_ae_eq_zero_of_value_ae_eq_indicator hvloc_zero hv_k_ae
    obtain ⟨v_ext, hv_ext_restr, hv_ext_norm⟩ := hhyp k K_k hKk_cpt v_k hv_k_zero
    let z_k := TauCeti.Wkp.compL (mu := volume) (p := 2) (hcov_to k) (by norm_num) v_ext
    obtain ⟨w_k, hw_k_ae, hw_k_norm⟩ := hmul_χ k z_k
    have hw_k_restr : TauCeti.Wkp.restrictL (le_top : E ≤ ⊤) 2 w_k = u_k k := by
      refine TauCeti.Wkp.restrictL_eq_of_value_ae_eq (le_top : E ≤ ⊤) 2 ?_
      have hv_ext_ae : (TauCeti.Wkp.value 2 v_ext : Euclid3 → ℝ) =ᵐ[volume.restrict (H k)]
          TauCeti.Wkp.value 2 v_k := by
        simpa only [hv_ext_restr] using
          (TauCeti.Wkp.value_restrictL_ae (le_top : H k ≤ ⊤) 2 v_ext).symm
      have h1 : ∀ᵐ y ∂volume, y ∈ (H k : Set Euclid3) →
          TauCeti.Wkp.value 2 v_ext y = TauCeti.Wkp.value 2 v_k y :=
        (ae_restrict_iff' (H k).isOpen.measurableSet).mp hv_ext_ae
      have h2 : ∀ᵐ y ∂volume, y ∈ (H k : Set Euclid3) →
          TauCeti.Wkp.value 2 v_k y =
            (H k ⊓ B0 : Set Euclid3).indicator (TauCeti.Wkp.value 2 v_loc) y :=
        (ae_restrict_iff' (H k).isOpen.measurableSet).mp hv_k_ae
      have h3 : ∀ᵐ y ∂volume, y ∈ (H k ⊓ B0 : Set Euclid3) →
          TauCeti.Wkp.value 2 v_loc y = TauCeti.Wkp.value 2 u_loc ((C k).fromCoord y) :=
        (ae_restrict_iff' (H k ⊓ B0).isOpen.measurableSet).mp hvloc_val
      have h4 : ∀ᵐ x ∂volume, x ∈ (E ⊓ B k : Set Euclid3) →
          TauCeti.Wkp.value 2 u_loc x = TauCeti.Wkp.value 2 (u_k k) x :=
        (ae_restrict_iff' (E ⊓ B k).isOpen.measurableSet).mp huloc_val
      have h1' := (measurePreserving_toCoord (C k)).quasiMeasurePreserving.ae h1
      have h2' := (measurePreserving_toCoord (C k)).quasiMeasurePreserving.ae h2
      have h3' := (measurePreserving_toCoord (C k)).quasiMeasurePreserving.ae h3
      have hz_ae := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (le_top : E ≤ ⊤))
        (TauCeti.Wkp.value_compL_ae (hcov_to k) (by norm_num) v_ext)
      have hw_E := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (le_top : E ≤ ⊤)) hw_k_ae
      filter_upwards [hw_E, hz_ae, hu_k_ae k, ae_restrict_of_ae h1', ae_restrict_of_ae h2',
        ae_restrict_of_ae h3', ae_restrict_of_ae h4,
        ae_restrict_mem E.isOpen.measurableSet] with x hwx hzx huk hx1 hx2 hx3 hx4 hxE
      rw [hwx, huk]
      by_cases hxB : x ∈ (B k : Set Euclid3)
      · have hyB0 : (C k).toCoord x ∈ (B0 : Set Euclid3) := by
          change (C k).toCoord x ∈ ball (0 : Euclid3) r₀
          rw [mem_ball, dist_zero_right, BoundaryGraphChart.toCoord_apply, (C k).rotation.norm_map]
          simpa [B, mem_ball, dist_eq_norm] using hxB
        have hxE' : x ∈ (closure Ω)ᶜ := hxE
        have hyH : (C k).toCoord x ∈ (H k : Set Euclid3) :=
          (fromCoord_mem_compl_closure_iff hΩ.isOpen hr₀ hM.le (hmatch k) hyB0).mp
            (by simpa only [(C k).fromCoord_toCoord] using hxE')
        have hyHB : (C k).toCoord x ∈ (H k ⊓ B0 : Set Euclid3) := ⟨hyH, hyB0⟩
        have hz_eq : TauCeti.Wkp.value 2 z_k x = θ k x * TauCeti.Wkp.value 2 u x := by
          rw [hzx, hx1 hyH, hx2 hyH, indicator_of_mem hyHB, hx3 hyHB, (C k).fromCoord_toCoord,
            hx4 ⟨hxE, hxB⟩, huk]
        rw [hz_eq]
        by_cases hxts : x ∈ tsupport (θ k)
        · rw [(hχ_props k).2.2.2 x hxts, one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hxts, zero_mul, mul_zero]
      · have hnot_χ : x ∉ tsupport (χ k) := fun hts ↦
          hxB (ball_subset_ball (by linarith) ((hχ_props k).2.2.1 hts))
        have hnot_θ : x ∉ tsupport (θ k) := fun hts ↦
          hxB (ball_subset_ball (by linarith) ((hθ_props k).2.2 hts))
        rw [image_eq_zero_of_notMem_tsupport hnot_χ, image_eq_zero_of_notMem_tsupport hnot_θ,
          zero_mul, zero_mul]
    have hw_k_bd : ‖w_k‖ ≤ C_χ k * B_to k * C_hyp k * B_from k * C_θ k * ‖u‖ := by
      have h1 : ‖u_loc‖ ≤ ‖u_k k‖ :=
        TauCeti.Wkp.norm_restrictL_le (inf_le_left : E ⊓ B k ≤ E) 2 (u_k k)
      have h2 : ‖v_loc‖ ≤ B_from k * ‖u_loc‖ :=
        (TauCeti.Wkp.compL (mu := volume) (p := 2) (hcov_from k) (by norm_num)).le_opNorm u_loc
      have h3 : ‖v_k‖ ≤ ‖v_loc‖ :=
        norm_le_of_value_ae_eq_indicator_of_isClosed hKk_cpt.isClosed hKk_sub 2 v_loc v_k
          hvloc_zero hv_k_ae
      have h4 : ‖z_k‖ ≤ B_to k * ‖v_ext‖ :=
        (TauCeti.Wkp.compL (mu := volume) (p := 2) (hcov_to k) (by norm_num)).le_opNorm v_ext
      have hB_from_nn : 0 ≤ B_from k := norm_nonneg _
      have hB_to_nn : 0 ≤ B_to k := norm_nonneg _
      calc ‖w_k‖ ≤ C_χ k * ‖z_k‖ := hw_k_norm
        _ ≤ C_χ k * (B_to k * ‖v_ext‖) := mul_le_mul_of_nonneg_left h4 (hC_χ_nn k)
        _ ≤ C_χ k * (B_to k * (C_hyp k * ‖v_k‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_ext_norm hB_to_nn) (hC_χ_nn k)
        _ ≤ C_χ k * (B_to k * (C_hyp k * ‖v_loc‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h3 (hC_hyp_nn k)) hB_to_nn) (hC_χ_nn k)
        _ ≤ C_χ k * (B_to k * (C_hyp k * (B_from k * ‖u_loc‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 (hC_hyp_nn k)) hB_to_nn) (hC_χ_nn k)
        _ ≤ C_χ k * (B_to k * (C_hyp k * (B_from k * ‖u_k k‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hB_from_nn)
                (hC_hyp_nn k)) hB_to_nn) (hC_χ_nn k)
        _ ≤ C_χ k * (B_to k * (C_hyp k * (B_from k * (C_θ k * ‖u‖)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu_k_norm k) hB_from_nn)
                (hC_hyp_nn k)) hB_to_nn) (hC_χ_nn k)
        _ = C_χ k * B_to k * C_hyp k * B_from k * C_θ k * ‖u‖ := by ring
    exact ⟨w_k, hw_k_restr, hw_k_bd⟩
  choose w_k hw_k_restr hw_k_norm using hex_wk
  -- Step 2: remainder `u_0 = u - ∑ k, u_k`, extended by zero across `W ∪ Ω`.
  let u_0 : TauCeti.Wkp volume E 2 2 := u - ∑ k : Fin N, u_k k
  let K_0 : Set Euclid3 := (W ∪ Ω)ᶜ
  have hK0_closed : IsClosed K_0 := (hW_open.union hΩ.isOpen).isClosed_compl
  have hK0_sub : ((⊤ : Opens Euclid3) : Set Euclid3) ∩ K_0 ⊆ (E : Set Euclid3) := by
    rintro x ⟨_, hxK⟩
    simp only [K_0, mem_compl_iff, mem_union, not_or] at hxK
    intro hcl
    by_cases hxΩ : x ∈ Ω
    · exact hxK.2 hxΩ
    · exact hxK.1 (hfr_sub ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩)
  have hu0_zero : ∀ᵐ x ∂volume.restrict E, x ∉ K_0 → TauCeti.Wkp.value 2 u_0 x = 0 := by
    have hval_u0 : TauCeti.Wkp.value 2 u_0 =
        TauCeti.Wkp.value 2 u - ∑ k : Fin N, TauCeti.Wkp.value 2 (u_k k) := by
      simp only [u_0, ← TauCeti.Wkp.valueL_apply, map_sub, map_sum]
    have hall : ∀ᵐ x ∂volume.restrict E,
        ∀ k : Fin N, TauCeti.Wkp.value 2 (u_k k) x = θ k x * TauCeti.Wkp.value 2 u x :=
      ae_all_iff.mpr hu_k_ae
    rw [hval_u0]
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value 2 u)
        (∑ k : Fin N, TauCeti.Wkp.value 2 (u_k k)),
      lp_coeFn_finset_sum Finset.univ (fun k : Fin N ↦ TauCeti.Wkp.value 2 (u_k k)),
      hall, ae_restrict_mem E.isOpen.measurableSet] with x hsub hsum hθx hxE hnotK
    have hxW : x ∈ W := by
      simp only [K_0, mem_compl_iff, not_not, mem_union] at hnotK
      exact hnotK.resolve_right fun hxΩ ↦ hxE (subset_closure hxΩ)
    rw [hsub, Pi.sub_apply, hsum]
    have hsum_eq : ∑ k : Fin N, TauCeti.Wkp.value 2 (u_k k) x = TauCeti.Wkp.value 2 u x := by
      calc ∑ k : Fin N, TauCeti.Wkp.value 2 (u_k k) x
          = ∑ k : Fin N, θ k x * TauCeti.Wkp.value 2 u x :=
            Finset.sum_congr rfl fun k _ ↦ hθx k
        _ = (∑ k : Fin N, θ k x) * TauCeti.Wkp.value 2 u x := (Finset.sum_mul ..).symm
        _ = 1 * TauCeti.Wkp.value 2 u x := by rw [hθ_sum x hxW]
        _ = TauCeti.Wkp.value 2 u x := one_mul _
    rw [hsum_eq, sub_self]
  obtain ⟨w_0, hw_0_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed
    hK0_closed hK0_sub 2 u_0 hu0_zero
  have hw_0_restr : TauCeti.Wkp.restrictL (le_top : E ≤ ⊤) 2 w_0 = u_0 := by
    refine TauCeti.Wkp.restrictL_eq_of_value_ae_eq (le_top : E ≤ ⊤) 2 ?_
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (le_top : E ≤ ⊤)) hw_0_ae
    filter_upwards [h1, ae_restrict_mem E.isOpen.measurableSet] with x hx hxE
    rw [hx, indicator_of_mem hxE]
  have hw_0_norm : ‖w_0‖ ≤ (1 + ∑ k : Fin N, C_θ k) * ‖u‖ := by
    calc ‖w_0‖ ≤ ‖u_0‖ := norm_le_of_value_ae_eq_indicator_of_isClosed
            hK0_closed hK0_sub 2 u_0 w_0 hu0_zero hw_0_ae
      _ ≤ ‖u‖ + ‖∑ k : Fin N, u_k k‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + ∑ k : Fin N, ‖u_k k‖ := add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ ‖u‖ + ∑ k : Fin N, C_θ k * ‖u‖ :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hu_k_norm k)
      _ = (1 + ∑ k : Fin N, C_θ k) * ‖u‖ := by rw [← Finset.sum_mul]; ring
  -- Step 3: reassemble `w = w_0 + ∑ k, w_k`.
  refine ⟨w_0 + ∑ k : Fin N, w_k k, ?_, ?_⟩
  · rw [map_add, map_sum, hw_0_restr]
    have hsum : ∑ k : Fin N, TauCeti.Wkp.restrictL (le_top : E ≤ ⊤) 2 (w_k k) =
        ∑ k : Fin N, u_k k := Finset.sum_congr rfl fun k _ ↦ hw_k_restr k
    rw [hsum]
    dsimp [u_0]
    abel
  · calc ‖w_0 + ∑ k : Fin N, w_k k‖
        ≤ ‖w_0‖ + ∑ k : Fin N, ‖w_k k‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ (1 + ∑ k : Fin N, C_θ k) * ‖u‖ +
            ∑ k : Fin N, C_χ k * B_to k * C_hyp k * B_from k * C_θ k * ‖u‖ :=
          add_le_add hw_0_norm (Finset.sum_le_sum fun k _ ↦ hw_k_norm k)
      _ = C_tot * ‖u‖ := by rw [← Finset.sum_mul, ← add_mul]

end ExteriorWkpExtension

section ZeroTraceCharacterization

/-- Any whole-space Sobolev function $u \in W^{1,2}(\mathbb{R}^3)$ vanishing almost everywhere
outside a bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$ restricts to an element of
$W_0^{1,2}(\Omega)$. -/
theorem mem_w1p0Submodule_of_ae_eq_zero_compl {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) (u : TauCeti.W1p volume (⊤ : Opens Euclid3) 2)
    (hu : ∀ᵐ x ∂volume, x ∉ Ω → TauCeti.W1p.value u x = 0) :
    TauCeti.W1p.restrictL (le_top : ⟨Ω, hΩ.isOpen⟩ ≤ ⊤) u ∈
      TauCeti.w1p0Submodule volume ⟨Ω, hΩ.isOpen⟩ 2 := by
  let Ω_op : Opens Euclid3 := ⟨Ω, hΩ.isOpen⟩
  obtain ⟨r₀, M, N, C, θ, _, hr₀, hM, _, _, hmatch, hfr_sub, hθ_props, hθ_sum, -⟩ :=
    exists_boundary_cover_partition hΩ
  let W : Set Euclid3 := ⋃ k : Fin N, ball (C k).center (r₀ / 4)
  have hW_open : IsOpen W := isOpen_iUnion fun _ ↦ isOpen_ball
  -- Build smooth cutoffs `u_k = θ_k • u` in `W^{1,2}(ℝ³)`.
  choose M_θ hM_θ_nn hθ_bd hθ_grad using fun k ↦
    ((hθ_props k).1.of_le (by simp)).exists_abs_le_and_norm_gradient_le (hθ_props k).2.1
  let u_k : Fin N → TauCeti.W1p volume (⊤ : Opens Euclid3) 2 := fun k ↦
    TauCeti.W1p.contDiffSMul (θ k) (hθ_props k).1 (hM_θ_nn k)
      (fun x _ ↦ hθ_bd k x) (fun x _ ↦ hθ_grad k x) u
  have hu_k_val : ∀ k : Fin N, (TauCeti.W1p.value (u_k k) : Euclid3 → ℝ) =ᵐ[volume]
      fun x ↦ θ k x * TauCeti.W1p.value u x := fun k ↦ by
    have h := TauCeti.W1p.value_contDiffSMul_ae (hθ_props k).1 (hM_θ_nn k)
      (fun x _ ↦ hθ_bd k x) (fun x _ ↦ hθ_grad k x) u
    have h' : ∀ᵐ x ∂volume,
        TauCeti.W1p.value (u_k k) x = θ k x • TauCeti.W1p.value u x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
    exact h'.mono fun x hx ↦ by simpa only [smul_eq_mul] using hx
  -- Interior piece `u_0 = u - ∑ k, u_k` is compactly supported inside `Ω`.
  let u_0 : TauCeti.W1p volume (⊤ : Opens Euclid3) 2 := u - ∑ k : Fin N, u_k k
  have hu0_mem : TauCeti.W1p.restrictL (le_top : Ω_op ≤ ⊤) u_0 ∈
      TauCeti.w1p0Submodule volume Ω_op 2 := by
    let K_0 : Set Euclid3 := closure Ω \ W
    have hK0_cpt : IsCompact K_0 :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure.of_isClosed_subset
        (isClosed_closure.sdiff hW_open) sdiff_subset
    have hK0_sub : K_0 ⊆ (Ω_op : Set Euclid3) := fun x ⟨hcl, hnotW⟩ ↦ by
      by_contra hxΩ
      exact hnotW (hfr_sub ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩)
    have hval_u0 : TauCeti.W1p.value u_0 =
        TauCeti.W1p.value u - ∑ k : Fin N, TauCeti.W1p.value (u_k k) := by
      simp only [u_0, ← TauCeti.W1p.valueL_apply, map_sub, map_sum]
    have hu0_zero : ∀ᵐ x ∂volume.restrict Ω_op, x ∉ K_0 →
        TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : Ω_op ≤ ⊤) u_0) x = 0 := by
      have hall : ∀ᵐ x ∂volume, ∀ k : Fin N,
          TauCeti.W1p.value (u_k k) x = θ k x * TauCeti.W1p.value u x :=
        ae_all_iff.mpr hu_k_val
      have hsub_vol : (TauCeti.W1p.value u_0 : Euclid3 → ℝ) =ᵐ[volume]
          fun x ↦ TauCeti.W1p.value u x - ∑ k : Fin N, TauCeti.W1p.value (u_k k) x := by
        rw [hval_u0]
        have h1 := Lp.coeFn_sub (TauCeti.W1p.value u)
          (∑ k : Fin N, TauCeti.W1p.value (u_k k))
        have h2 := lp_coeFn_finset_sum Finset.univ
          (fun k : Fin N ↦ TauCeti.W1p.value (u_k k))
        simp only [Opens.coe_top, Measure.restrict_univ] at h1 h2
        filter_upwards [h1, h2] with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2]
      filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω_op ≤ ⊤) u_0,
        ae_restrict_of_ae hsub_vol, ae_restrict_of_ae hall,
        ae_restrict_mem Ω_op.isOpen.measurableSet] with x hres hsub hθx hxΩ hnotK
      have hxW : x ∈ W := by
        by_contra hnotW
        exact hnotK ⟨subset_closure hxΩ, hnotW⟩
      rw [hres, hsub]
      have hsum_eq : ∑ k : Fin N, TauCeti.W1p.value (u_k k) x = TauCeti.W1p.value u x := by
        calc ∑ k : Fin N, TauCeti.W1p.value (u_k k) x
            = ∑ k : Fin N, θ k x * TauCeti.W1p.value u x :=
              Finset.sum_congr rfl fun k _ ↦ hθx k
          _ = (∑ k : Fin N, θ k x) * TauCeti.W1p.value u x := (Finset.sum_mul ..).symm
          _ = 1 * TauCeti.W1p.value u x := by rw [hθ_sum x hxW]
          _ = TauCeti.W1p.value u x := one_mul _
      rw [hsum_eq, sub_self]
    exact TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hK0_cpt hK0_sub hu0_zero
  -- Each boundary piece `u_k` lies in `W_0^{1,2}(Ω)` by inward vertical translation in its chart.
  have huk_mem : ∀ k : Fin N, TauCeti.W1p.restrictL (le_top : Ω_op ≤ ⊤) (u_k k) ∈
      TauCeti.w1p0Submodule volume Ω_op 2 := by
    intro k
    let v_k : Euclid3 := (C k).rotation.symm steinE2
    have hv_norm : ‖v_k‖ = 1 := by
      dsimp [v_k]
      rw [(C k).rotation.symm.norm_map, norm_steinE2]
    let K_k : Set Euclid3 := tsupport (θ k) ∩ closure Ω
    have hKk_cpt : IsCompact K_k :=
      (hθ_props k).2.1.of_isClosed_subset ((isClosed_tsupport _).inter isClosed_closure)
        inter_subset_left
    have huk_zero_K : ∀ᵐ x ∂volume, x ∉ K_k → TauCeti.W1p.value (u_k k) x = 0 := by
      filter_upwards [hu_k_val k, hu] with x hxk hu0 hnotK
      rw [hxk]
      by_cases hxts : x ∈ tsupport (θ k)
      · have hxΩ : x ∉ Ω := fun h ↦ hnotK ⟨hxts, subset_closure h⟩
        rw [hu0 hxΩ, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hxts, zero_mul]
    let ε : ℕ → ℝ := fun n ↦ r₀ / (4 * ((n : ℝ) + 2))
    let shift : ℕ → Euclid3 := fun n ↦ -(ε n • v_k)
    have hshift_tendsto : Tendsto shift atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hε : Tendsto ε atTop (𝓝 0) := by
        have heq : ε = fun n : ℕ ↦ (r₀ / 4) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
          ext n; dsimp [ε]; push_cast
          have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [heq]
        simpa using (h1.comp (tendsto_add_atTop_nat 1)).const_mul (r₀ / 4)
      simpa [shift] using (hε.smul_const v_k).neg
    let tr : ℕ → TauCeti.W1p volume (⊤ : Opens Euclid3) 2 := fun n ↦
      TauCeti.W1p.translate (h := shift n) (fun _ _ ↦ by simp) (u_k k)
    have hlim : Tendsto (fun n ↦ TauCeti.W1p.restrictL (le_top : Ω_op ≤ ⊤) (tr n)) atTop
        (𝓝 (TauCeti.W1p.restrictL (le_top : Ω_op ≤ ⊤) (u_k k))) := by
      let uk1 : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 1 := u_k k
      have htr_eq : tr = fun n ↦ TauCeti.Wkp.translate (shift n) 1 uk1 :=
        funext fun n ↦ (TauCeti.Wkp.translate_one_eq_W1p_translate (shift n) uk1).symm
      have ht1 : Tendsto tr atTop (𝓝 (u_k k)) := by
        rw [htr_eq]
        have hc := (TauCeti.Wkp.continuous_translate (mu := volume) (p := 2) (by norm_num)
          1 uk1).tendsto 0
        rw [TauCeti.Wkp.translate_zero 1 uk1] at hc
        exact hc.comp hshift_tendsto
      exact ((TauCeti.W1p.restrictL (mu := volume) (p := 2)
        (le_top : Ω_op ≤ ⊤)).continuous.tendsto (u_k k)).comp ht1
    refine (TauCeti.w1p0Submodule volume Ω_op 2).isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ ?_)
    have hε_pos : 0 < ε n := by dsimp [ε]; positivity
    have hε_lt : ε n < r₀ / 4 := by
      dsimp [ε]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    let K_n : Set Euclid3 := (fun z ↦ z + ε n • v_k) '' K_k
    have hKn_cpt : IsCompact K_n := hKk_cpt.image (continuous_id.add continuous_const)
    have hKn_sub : K_n ⊆ (Ω_op : Set Euclid3) := by
      rintro x ⟨z, ⟨hz_ts, hz_cl⟩, rfl⟩
      have hz_ball : z ∈ ball (C k).center (r₀ / 2) := (hθ_props k).2.2 hz_ts
      have hz_r0 : z ∈ ball (C k).center r₀ := ball_subset_ball (by linarith) hz_ball
      have hx_r0 : z + ε n • v_k ∈ ball (C k).center r₀ := by
        rw [mem_ball, dist_eq_norm] at hz_ball ⊢
        calc ‖z + ε n • v_k - (C k).center‖
            = ‖(z - (C k).center) + ε n • v_k‖ := by abel_nf
          _ ≤ ‖z - (C k).center‖ + ‖ε n • v_k‖ := norm_add_le _ _
          _ = ‖z - (C k).center‖ + ε n := by
              rw [norm_smul, Real.norm_of_nonneg hε_pos.le, hv_norm, mul_one]
          _ < r₀ / 2 + r₀ / 4 := add_lt_add hz_ball hε_lt
          _ < r₀ := by linarith
      have hyz_cyl : (C k).toCoord z ∈ boundaryCylinder 3 r₀ M :=
        (C k).toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hz_r0
      have hyx_cyl : (C k).toCoord (z + ε n • v_k) ∈ boundaryCylinder 3 r₀ M :=
        (C k).toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hx_r0
      have hyx_eq : (C k).toCoord (z + ε n • v_k) = (C k).toCoord z + ε n • steinE2 := by
        simp only [BoundaryGraphChart.toCoord_apply, v_k,
          show z + ε n • (C k).rotation.symm steinE2 - (C k).center =
            (z - (C k).center) + ε n • (C k).rotation.symm steinE2 by abel,
          map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
      have htang : tangentialCoord ((C k).toCoord (z + ε n • v_k)) =
          tangentialCoord ((C k).toCoord z) := by
        rw [hyx_eq, show (C k).toCoord z + ε n • steinE2 =
          (C k).toCoord z - (-ε n) • steinE2 by simp, tangentialCoord_sub_smul_steinE2]
      have hvert : verticalCoord ((C k).toCoord (z + ε n • v_k)) =
          verticalCoord ((C k).toCoord z) + ε n := by
        rw [hyx_eq, show (C k).toCoord z + ε n • steinE2 =
          (C k).toCoord z - (-ε n) • steinE2 by simp, verticalCoord_sub_smul_steinE2]
        ring
      have hmc := BoundaryGraphChart.matchesCylinder_iff.mp (hmatch k)
      have hle_z : (C k).profile (tangentialCoord ((C k).toCoord z)) ≤
          verticalCoord ((C k).toCoord z) := by
        by_cases hzΩ : z ∈ Ω
        · have h := Set.ext_iff.mp hmc.1 ((C k).toCoord z)
          simp only [mem_inter_iff, (C k).mem_image_toCoord, (C k).fromCoord_toCoord,
            mem_ofPred_eq, hyz_cyl, and_true, true_and] at h
          exact (h.mp hzΩ).le
        · have hzfr : z ∈ frontier Ω := ⟨hz_cl, by rwa [hΩ.isOpen.interior_eq]⟩
          have h := Set.ext_iff.mp hmc.2 ((C k).toCoord z)
          simp only [mem_inter_iff, (C k).mem_image_toCoord, (C k).fromCoord_toCoord,
            mem_ofPred_eq, hyz_cyl, and_true, true_and] at h
          exact (h.mp hzfr).symm.le
      have hgt_x : (C k).profile (tangentialCoord ((C k).toCoord (z + ε n • v_k))) <
          verticalCoord ((C k).toCoord (z + ε n • v_k)) := by
        rw [htang, hvert]; linarith
      have h := Set.ext_iff.mp hmc.1 ((C k).toCoord (z + ε n • v_k))
      simp only [mem_inter_iff, (C k).mem_image_toCoord, (C k).fromCoord_toCoord,
        mem_ofPred_eq, hyx_cyl, and_true, true_and] at h
      exact h.mpr hgt_x
    have hshift_zero : ∀ᵐ x ∂volume.restrict Ω_op, x ∉ K_n →
        TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : Ω_op ≤ ⊤) (tr n)) x = 0 := by
      have htr_val : (TauCeti.W1p.value (tr n) : Euclid3 → ℝ) =ᵐ[volume]
          fun x ↦ TauCeti.W1p.value (u_k k) (x + shift n) := by
        have h := TauCeti.W1p.value_translate_ae (mu := volume) (p := 2)
          (V := (⊤ : Opens Euclid3)) (h := shift n) (fun _ _ ↦ by simp) (u_k k)
        simpa only [Opens.coe_top, Measure.restrict_univ] using h
      have huk_shifted :=
        (measurePreserving_add_right (volume : Measure Euclid3)
          (shift n)).quasiMeasurePreserving.ae huk_zero_K
      filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω_op ≤ ⊤) (tr n),
        ae_restrict_of_ae htr_val, ae_restrict_of_ae huk_shifted] with x hres htr hzero hnotKn
      rw [hres, htr]
      refine hzero fun hmem ↦ hnotKn ⟨x + shift n, hmem, ?_⟩
      simp [shift]
    exact TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hKn_cpt hKn_sub hshift_zero
  -- Reassemble `u = u_0 + ∑ k, u_k`.
  have heq : TauCeti.W1p.restrictL (le_top : Ω_op ≤ ⊤) u =
      TauCeti.W1p.restrictL (le_top : Ω_op ≤ ⊤) u_0 +
        ∑ k : Fin N, TauCeti.W1p.restrictL (le_top : Ω_op ≤ ⊤) (u_k k) := by
    rw [← map_sum, ← map_add]
    congr 1
    dsimp [u_0]
    abel
  rw [heq]
  exact Submodule.add_mem _ hu0_mem (Submodule.sum_mem _ fun k _ ↦ huk_mem k)

end ZeroTraceCharacterization

end MeasureTheory
