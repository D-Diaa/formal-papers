module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bolte–Pauwels Conservative Jacobians, Path-Differentiability, and Nonsmooth Calculus

Set-valued conservative Jacobians, path-differentiable mappings, local Lipschitz regularity,
Hilbert-space realizations, and nonsmooth conservative calculus on real Banach, Hilbert, and
finite-dimensional normed spaces (Bolte–Pauwels 2021):

1. **Conservative Jacobians and path-differentiability**: `IsConservativeJacobian`,
   `IsPathDifferentiable`, closed-graph and compact-bound projections, and local Lipschitz
   regularity (`IsConservativeJacobian.locallyLipschitz`) via line-segment integration.
2. **Hilbert-space scalar bridge and concrete realizations**: exact correspondence
   `isConservativeJacobian_map_innerSL_iff` with `ODE.IsConservativeField`, singleton conservative
   Jacobians for $C^1$ and continuous linear maps, subdifferential conservative Jacobians for
   continuous convex functions on Hilbert spaces, and path-differentiability of distance and
   squared-distance functions to convex sets.
3. **Nonsmooth conservative calculus**: monotonicity, finite-dimensional convex hulls, scalar
   multiplication, negation, finite-dimensional sums and differences, pointwise maxima and absolute
   values, Cartesian and $L^2$ products, coordinate projections, and the finite-dimensional chain
   rule (`IsConservativeJacobian.comp`).

## Main declarations

- `VariationalAnalysis.IsConservativeJacobian`, `VariationalAnalysis.IsPathDifferentiable`,
  `VariationalAnalysis.IsConservativeJacobian.locallyLipschitz`,
  `VariationalAnalysis.isConservativeJacobian_map_innerSL_iff`.
- `ContDiff.isConservativeJacobian_singleton`, `ContDiff.isPathDifferentiable`,
  `ContinuousLinearMap.isPathDifferentiable`, `VariationalAnalysis.isPathDifferentiable_const`,
  `VariationalAnalysis.isPathDifferentiable_id`,
  `ConvexOn.isPathDifferentiable_of_continuous`,
  `VariationalAnalysis.isPathDifferentiable_infDist_of_convex`.
- `VariationalAnalysis.IsConservativeJacobian.mono`,
  `VariationalAnalysis.IsConservativeJacobian.convexHull`,
  `VariationalAnalysis.IsConservativeJacobian.add`,
  `VariationalAnalysis.IsConservativeJacobian.neg`,
  `VariationalAnalysis.IsConservativeJacobian.smul`,
  `VariationalAnalysis.IsConservativeJacobian.sub`,
  `VariationalAnalysis.IsConservativeJacobian.prodMk`,
  `VariationalAnalysis.IsConservativeJacobian.prodMk_withLp`,
  `VariationalAnalysis.IsPathDifferentiable.fst`, `VariationalAnalysis.IsPathDifferentiable.snd`,
  `VariationalAnalysis.IsConservativeJacobian.comp`,
  `VariationalAnalysis.IsPathDifferentiable.max`, `VariationalAnalysis.IsPathDifferentiable.abs`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma mem_cb_zero' {V : Type*} [NormedAddCommGroup V] {K : ℝ} {x : V} (h : ‖x‖ ≤ K) :
    x ∈ Metric.closedBall (0 : V) K := by
  simpa [dist_zero_right] using h

private lemma exists_lipschitzOnWith_of_locallyLipschitz_map {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {φ : E → F} (hφ : LocallyLipschitz φ)
    {K : Set E} (hK : IsCompact K) : ∃ L : ℝ≥0, LipschitzOnWith L φ K := by
  classical
  rcases eq_empty_or_nonempty K with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, by simp⟩
  have hcont : ContinuousOn (fun x : E ↦ dist (φ x) (φ y₀)) K :=
    (hφ.continuous.dist continuous_const).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.mp hK).exists_bound_of_continuousOn
    (f := fun p : K ↦ dist (φ p) (φ y₀))
    (continuousOn_iff_continuous_domRestrict.mp hcont).continuousOn
  have hdiam : ∀ x ∈ K, ∀ y ∈ K, dist (φ x) (φ y) ≤ 2 * Max.max 0 C := fun x hx y hy ↦ by
    have h1 : dist (φ x) (φ y₀) ≤ Max.max 0 C :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC ⟨x, hx⟩ trivial).trans (le_max_right _ _))
    have h2 : dist (φ y) (φ y₀) ≤ Max.max 0 C :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC ⟨y, hy⟩ trivial).trans (le_max_right _ _))
    linarith [dist_triangle_right (φ x) (φ y) (φ y₀)]
  have hloc : ∀ x : E, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L φ (Metric.ball x r) := by
    intro x
    obtain ⟨L, U, hU, hL⟩ := hφ x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r, hr, L, hL.mono hball⟩
  choose r hr_pos L hL using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : E ↦ Metric.ball x (r x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hr_pos x))⟩)
  by_cases hte : t.Nonempty
  · set δ : ℝ := (t.inf' hte r) / 2
    have hδ : 0 < δ := half_pos ((Finset.lt_inf'_iff hte).mpr fun x _ ↦ hr_pos x)
    set L₀ : ℝ := Max.max (t.sup' hte fun x ↦ (L x : ℝ)) (2 * Max.max 0 C / δ)
    have hL₀ : 0 ≤ L₀ := le_trans (by positivity) (le_max_right _ _)
    refine ⟨⟨L₀, hL₀⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
    by_cases hxy : dist x y < δ
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (ht hx)
      have hrz : δ ≤ r z / 2 := div_le_div_of_nonneg_right (Finset.inf'_le r hz) zero_le_two
      have hxz' : x ∈ Metric.ball z (r z) := by
        rw [Metric.mem_ball] at hxz ⊢; linarith [hr_pos z]
      have hyz' : y ∈ Metric.ball z (r z) := by
        rw [Metric.mem_ball] at hxz ⊢; linarith [dist_triangle y x z, dist_comm x y]
      exact ((lipschitzOnWith_iff_dist_le_mul.mp (hL z)) x hxz' y hyz').trans
        (mul_le_mul_of_nonneg_right
          ((Finset.le_sup' (fun w ↦ (L w : ℝ)) hz).trans (le_max_left _ _)) dist_nonneg)
    · push Not at hxy
      calc dist (φ x) (φ y) ≤ 2 * Max.max 0 C := hdiam x hx y hy
        _ = (2 * Max.max 0 C / δ) * δ := by field_simp [hδ.ne']
        _ ≤ L₀ * dist x y := mul_le_mul (le_max_right _ _) hxy hδ.le hL₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    exact ⟨0, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx ↦ by have := ht hx; simp [hte] at this⟩

private lemma comp_ac_of_locallyLipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : LocallyLipschitz f) {T : ℝ} (hT : 0 < T) {γ v : ℝ → E}
    (hv : IntervalIntegrable v volume 0 T)
    (hM : ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M)
    (hrep : ∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) :
    IntervalIntegrable (deriv (f ∘ γ)) volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, f (γ t) = f (γ 0) + ∫ s in (0 : ℝ)..t, deriv (f ∘ γ) s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        t ∈ Set.Ioo 0 T ∧ HasDerivAt (f ∘ γ) (deriv (f ∘ γ) t) t := by
  obtain ⟨M, hM⟩ := hM
  let Mnn : ℝ≥0 := ⟨Max.max 0 M, le_max_left _ _⟩
  have hγ_lip : LipschitzOnWith Mnn γ (Set.Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep
      (hM.mono fun _ ht ↦ ht.trans (le_max_right _ _))
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_locallyLipschitz_map hf
    (isCompact_Icc.image_of_continuousOn hγ_lip.continuousOn)
  have hcomp_lip : LipschitzOnWith (L * Mnn) (f ∘ γ) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact hL.comp hγ_lip (Set.mapsTo_image γ _)
  have hcomp_ac : AbsolutelyContinuousOnInterval (f ∘ γ) 0 T :=
    hcomp_lip.absolutelyContinuousOnInterval
  refine ⟨hcomp_ac.intervalIntegrable_deriv, fun t ht ↦ ?_, ?_⟩
  · have hsub : AbsolutelyContinuousOnInterval (f ∘ γ) 0 t :=
      hcomp_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
    have hftc := hsub.integral_deriv_eq_sub
    simp only [Function.comp_apply] at hftc
    rw [hftc, add_sub_cancel]
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hae0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have haeT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [hcomp_ac.ae_differentiableAt, hae0, haeT] with t hdt ht0 htT htmem
    exact ⟨⟨htmem.1.lt_of_ne' ht0, htmem.2.lt_of_ne htT⟩,
      (hdt (by rwa [uIcc_of_le hT.le])).hasDerivAt⟩

private lemma isCompact_convexHull_of_isCompact {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Set V} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  rcases eq_empty_or_nonempty S with rfl | ⟨x₀, hx₀⟩
  · simp
  let n : ℕ := Module.finrank ℝ V + 1
  let Δ : Set (Fin n → ℝ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hsum_cont : ∀ s : Finset (Fin n), Continuous (fun w : Fin n → ℝ ↦ ∑ i ∈ s, w i) :=
    fun s ↦ Finset.induction_on s continuous_const fun a s ha ih ↦ by
      have heq : (fun w : Fin n → ℝ ↦ ∑ i ∈ insert a s, w i) =
          (fun w ↦ w a) + (fun w ↦ ∑ i ∈ s, w i) :=
        funext fun w ↦ Finset.sum_insert ha
      rw [heq]
      exact (continuous_apply a).add ih
  have hΔ_cpt : IsCompact Δ := by
    refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset ?_ fun w hw ↦ ?_
    · have hnonneg : IsClosed {w : Fin n → ℝ | ∀ i, 0 ≤ w i} := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
      exact hnonneg.inter (isClosed_eq (hsum_cont Finset.univ) continuous_const)
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_of_nonneg (hw.1 i), ← hw.2]
      exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have : CompactSpace Δ := isCompact_iff_compactSpace.mp hΔ_cpt
  let f : Δ × (Fin n → S) → V :=
    fun k ↦ ∑ i : Fin n, (k.1 : Fin n → ℝ) i • (k.2 i : V)
  have hf_cont : Continuous f := by
    have hpart : ∀ s : Finset (Fin n),
        Continuous (fun k : Δ × (Fin n → S) ↦ ∑ i ∈ s, (k.1 : Fin n → ℝ) i • (k.2 i : V)) :=
      fun s ↦ Finset.induction_on s continuous_const fun a s ha ih ↦ by
        have heq : (fun k : Δ × (Fin n → S) ↦
              ∑ i ∈ insert a s, (k.1 : Fin n → ℝ) i • (k.2 i : V)) =
            (fun k : Δ × (Fin n → S) ↦ (k.1 : Fin n → ℝ) a • (k.2 a : V)) +
              (fun k ↦ ∑ i ∈ s, (k.1 : Fin n → ℝ) i • (k.2 i : V)) :=
          funext fun k ↦ Finset.sum_insert ha
        rw [heq]
        exact ((((continuous_apply a).comp continuous_subtype_val).comp continuous_fst).smul
          (continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd))).add ih
    exact hpart Finset.univ
  have hrange : convexHull ℝ S = Set.range f := by
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨ι, hfin, z, w, hz, haff, hw_pos, hw_sum, hxw⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let : Fintype ι := hfin
      have hcard : Fintype.card ι ≤ n :=
        haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e : ι ↪ Fin n := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
      let w' : Fin n → ℝ := Function.extend e w 0
      let z' : Fin n → S :=
        Function.extend e (fun i ↦ (⟨z i, hz (Set.mem_range_self i)⟩ : S)) (fun _ ↦ ⟨x₀, hx₀⟩)
      have hw'_mem : w' ∈ Δ := by
        refine ⟨fun j ↦ ?_, ?_⟩
        · by_cases hj : ∃ i, e i = j
          · obtain ⟨i, rfl⟩ := hj
            simp only [w', e.injective.extend_apply]
            exact (hw_pos i).le
          · simp only [w', Function.extend_apply' _ _ _ hj, Pi.zero_apply, le_rfl]
        · rw [← hw_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) ?_,
            Finset.sum_map]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [w', e.injective.extend_apply]
          · intro j _ hj
            have hnot : ¬ ∃ i, e i = j := by
              simpa only [Finset.mem_map, Finset.mem_univ, true_and] using hj
            simp only [w', Function.extend_apply' _ _ _ hnot, Pi.zero_apply]
      refine ⟨(⟨w', hw'_mem⟩, z'), ?_⟩
      change ∑ j : Fin n, w' j • (z' j : V) = x
      rw [← hxw, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) ?_,
        Finset.sum_map]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [w', z', e.injective.extend_apply]
      · intro j _ hj
        have hnot : ¬ ∃ i, e i = j := by
          simpa only [Finset.mem_map, Finset.mem_univ, true_and] using hj
        simp only [w', Function.extend_apply' _ _ _ hnot, Pi.zero_apply, zero_smul]
    · rintro ⟨⟨w, z⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ w.2.1 i) w.2.2
        fun i _ ↦ subset_convexHull ℝ S (z i).2
  rw [hrange]
  exact isCompact_range hf_cont

private lemma mem_convexHull_of_tendsto' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S K : Set V} (hS : IsCompact S) (hK : IsCompact K) {T : ℕ → Set V}
    (hTK : ∀ n, T n ⊆ K) {xs : ℕ → V} (hx : ∀ n, xs n ∈ convexHull ℝ (T n)) {x : V}
    (hlim : Tendsto xs atTop (𝓝 x))
    (hlimT : ∀ {a : ℕ → V} {a₀ : V} {φ : ℕ → ℕ}, StrictMono φ →
      (∀ n, a n ∈ T (φ n)) → Tendsto a atTop (𝓝 a₀) → a₀ ∈ S) : x ∈ convexHull ℝ S := by
  by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      (isCompact_convexHull_of_isCompact hS).isClosed hnot
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((Λ.continuous.tendsto x).comp hlim).eventually (Ioi_mem_nhds hgt))
  choose y hyT hyα using fun n : ℕ ↦ show ∃ y ∈ T (n + N), α < Λ y by
    by_contra h; push Not at h
    have hsub : convexHull ℝ (T (n + N)) ⊆ {z | Λ z ≤ α} :=
      convexHull_min h ((convex_Iic α).linear_preimage Λ.toLinearMap)
    exact (hN (n + N) (Nat.le_add_left N n)).not_ge (hsub (hx (n + N)))
  obtain ⟨y₀, _, φ, hφ, hy_lim⟩ := hK.tendsto_subseq fun n ↦ hTK (n + N) (hyT n)
  exact (hlt y₀ (subset_convexHull ℝ S (hlimT (fun _ _ hab ↦ Nat.add_lt_add_right (hφ hab) N)
    (fun n ↦ hyT (φ n)) hy_lim))).not_ge
    (ge_of_tendsto ((Λ.continuous.tendsto y₀).comp hy_lim)
      (.of_forall fun n ↦ (hyα (φ n)).le))

/-! ### Bolte–Pauwels Conservative Jacobians and Path-Differentiability -/

section CoreDefinitions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Bolte–Pauwels conservative Jacobian**: a set-valued map `J : E → Set (E →L[ℝ] F)` is a
conservative Jacobian for `φ : E → F` if it has nonempty values, closed graph, and is locally
bounded, and along every Lipschitz absolutely continuous curve `γ : ℝ → E` on `[0, T]` (`T > 0`)
with velocity `v`, there exists an interval-integrable `w : ℝ → F` such that
`φ (γ t) = φ (γ 0) + ∫ s in 0..t, w s` on `[0, T]` and `w t = A (v t)` for all `A ∈ J (γ t)`
almost everywhere on `[0, T]`. -/
def IsConservativeJacobian (φ : E → F) (J : E → Set (E →L[ℝ] F)) : Prop :=
  (∀ x : E, (J x).Nonempty) ∧
    IsClosed {p : E × (E →L[ℝ] F) | p.2 ∈ J p.1} ∧
    (∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ∀ A ∈ J y, ‖A‖ ≤ M) ∧
    ∀ T > 0, ∀ (γ v : ℝ → E),
      IntervalIntegrable v volume 0 T →
      (∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M) →
      (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) →
      ∃ w : ℝ → F, IntervalIntegrable w volume 0 T ∧
        (∀ t ∈ Set.Icc 0 T, φ (γ t) = φ (γ 0) + ∫ s in (0 : ℝ)..t, w s) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ A ∈ J (γ t), w t = A (v t)

/-- Characterization of `VariationalAnalysis.IsConservativeJacobian`. -/
@[simp, grind =]
theorem isConservativeJacobian_iff {φ : E → F} {J : E → Set (E →L[ℝ] F)} :
    IsConservativeJacobian φ J ↔
      (∀ x : E, (J x).Nonempty) ∧
        IsClosed {p : E × (E →L[ℝ] F) | p.2 ∈ J p.1} ∧
        (∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ∀ A ∈ J y, ‖A‖ ≤ M) ∧
        ∀ T > 0, ∀ (γ v : ℝ → E),
          IntervalIntegrable v volume 0 T →
          (∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M) →
          (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) →
          ∃ w : ℝ → F, IntervalIntegrable w volume 0 T ∧
            (∀ t ∈ Set.Icc 0 T, φ (γ t) = φ (γ 0) + ∫ s in (0 : ℝ)..t, w s) ∧
            ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ A ∈ J (γ t), w t = A (v t) :=
  Iff.rfl

/-- Nonemptiness projection for `VariationalAnalysis.IsConservativeJacobian`. -/
theorem IsConservativeJacobian.nonempty {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) (x : E) : (J x).Nonempty :=
  hJ.1 x

/-- Closed-graph projection for `VariationalAnalysis.IsConservativeJacobian`. -/
theorem IsConservativeJacobian.isClosed_graph {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) : IsClosed {p : E × (E →L[ℝ] F) | p.2 ∈ J p.1} :=
  hJ.2.1

/-- Local-boundedness projection for `VariationalAnalysis.IsConservativeJacobian`. -/
theorem IsConservativeJacobian.locallyBounded {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) (x : E) :
    ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ∀ A ∈ J y, ‖A‖ ≤ M :=
  hJ.2.2.1 x

/-- Sequential closed-graph property for a conservative Jacobian `J`. -/
theorem IsConservativeJacobian.mem_of_tendsto {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) {xs : ℕ → E} {x : E}
    {As : ℕ → E →L[ℝ] F} {A : E →L[ℝ] F}
    (hx : Tendsto xs atTop (𝓝 x)) (hA : Tendsto As atTop (𝓝 A))
    (hmem : ∀ n, As n ∈ J (xs n)) : A ∈ J x :=
  IsClosed.mem_of_tendsto (s := {p : E × (E →L[ℝ] F) | p.2 ∈ J p.1}) hJ.isClosed_graph
    (hx.prodMk_nhds hA) (Eventually.of_forall hmem)

/-- Each value `J x` of a conservative Jacobian is closed in operator norm. -/
theorem IsConservativeJacobian.isClosed_apply {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) (x : E) : IsClosed (J x) :=
  hJ.isClosed_graph.preimage (continuous_const.prodMk continuous_id)

/-- A conservative Jacobian is uniformly bounded in operator norm on any compact set `K`. -/
theorem IsConservativeJacobian.exists_bound_on_isCompact {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) {K : Set E} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, ∀ A ∈ J y, ‖A‖ ≤ M := by
  have hball : ∀ x : E, ∃ r > 0, ∃ M : ℝ, ∀ y ∈ Metric.ball x r, ∀ A ∈ J y, ‖A‖ ≤ M := by
    intro x
    obtain ⟨U, hU, M, hM⟩ := hJ.locallyBounded x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r, hr, M, fun y hy A hA ↦ hM y (hball hy) A hA⟩
  choose r hr_pos M hM using hball
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : E ↦ Metric.ball x (r x))
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  by_cases hte : t.Nonempty
  · refine ⟨max 0 (t.sup' hte M), le_max_left _ _, fun y hy A hA ↦ ?_⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (ht hy)
    exact (hM z y hyz A hA).trans ((Finset.le_sup' M hz).trans (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    exact ⟨0, le_rfl, fun y hy ↦ by have := ht hy; simp [hte] at this⟩

/-- In finite dimensions, every value `J x` of a conservative Jacobian is compact. -/
theorem IsConservativeJacobian.isCompact_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {φ : E → F} {J : E → Set (E →L[ℝ] F)} (hJ : IsConservativeJacobian φ J) (x : E) :
    IsCompact (J x) := by
  obtain ⟨U, hU, M, hM⟩ := hJ.locallyBounded x
  exact (isCompact_closedBall (0 : E →L[ℝ] F) M).of_isClosed_subset (hJ.isClosed_apply x)
    fun A hA ↦ mem_cb_zero' (hM x (mem_of_mem_nhds hU) A hA)

/-- A map `φ : E → F` is *path-differentiable* if it admits at least one conservative Jacobian. -/
def IsPathDifferentiable (φ : E → F) : Prop :=
  ∃ J : E → Set (E →L[ℝ] F), IsConservativeJacobian φ J

/-- Characterization of `VariationalAnalysis.IsPathDifferentiable`. -/
@[simp, grind =]
theorem isPathDifferentiable_iff {φ : E → F} :
    IsPathDifferentiable φ ↔ ∃ J : E → Set (E →L[ℝ] F), IsConservativeJacobian φ J :=
  Iff.rfl

/-- Any map admitting a conservative Jacobian is path-differentiable. -/
theorem IsConservativeJacobian.isPathDifferentiable {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) : IsPathDifferentiable φ :=
  ⟨J, hJ⟩

/-- Every map admitting a conservative Jacobian on a real Banach space is locally Lipschitz. -/
theorem IsConservativeJacobian.locallyLipschitz [CompleteSpace E]
    {φ : E → F} {J : E → Set (E →L[ℝ] F)} (hJ : IsConservativeJacobian φ J) :
    LocallyLipschitz φ := by
  intro x₀
  obtain ⟨U, hU, M, hM⟩ := hJ.locallyBounded x₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let K : ℝ≥0 := ⟨Max.max 0 M, le_max_left 0 M⟩
  refine ⟨K, Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr,
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let v : ℝ → E := fun _ ↦ y - x
  have hv : IntervalIntegrable v volume 0 1 := intervalIntegrable_const
  have hMv : ∃ Mv : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 1)), ‖v t‖ ≤ Mv :=
    ⟨‖y - x‖, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hrep : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s := fun t _ ↦ by
    simp [γ, v, smul_sub]
  obtain ⟨w, _, hw_rep, hw_ae⟩ := hJ.2.2.2 1 zero_lt_one γ v hv hMv hrep
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ r := by
    intro t ht
    have hconv : γ t = (1 - t) • x + t • y := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hconv]
    exact (convex_ball x₀ r) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hae_uIoc : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ‖w t‖ ≤ (K : ℝ) * ‖y - x‖ := by
    rw [Set.uIoc_of_le zero_le_one]
    rw [ae_restrict_iff' measurableSet_Icc] at hw_ae
    filter_upwards [hw_ae] with t ht ht_ioc
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht_ioc
    obtain ⟨A, hA⟩ := hJ.nonempty (γ t)
    rw [ht ht_icc A hA]
    have hAnorm : ‖A‖ ≤ K := (hM (γ t) (hball (hγ_ball t ht_icc)) A hA).trans (le_max_right 0 M)
    exact (A.le_opNorm (y - x)).trans (mul_le_mul_of_nonneg_right hAnorm (norm_nonneg _))
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_uIoc
  simp only [sub_zero, abs_one, mul_one] at hint_le
  have hdiff : φ x - φ y = -(∫ s in (0 : ℝ)..1, w s) := by
    have h1 := hw_rep 1 ⟨zero_le_one, le_rfl⟩
    simp only [γ, one_smul, add_sub_cancel, zero_smul, add_zero] at h1
    rw [h1]; abel
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_neg, norm_sub_rev x y]
  exact hint_le

/-- Every map admitting a conservative Jacobian on a real Banach space is continuous. -/
theorem IsConservativeJacobian.continuous [CompleteSpace E]
    {φ : E → F} {J : E → Set (E →L[ℝ] F)} (hJ : IsConservativeJacobian φ J) :
    Continuous φ :=
  hJ.locallyLipschitz.continuous

/-- Every path-differentiable map on a real Banach space is locally Lipschitz. -/
theorem IsPathDifferentiable.locallyLipschitz [CompleteSpace E]
    {φ : E → F} (hφ : IsPathDifferentiable φ) : LocallyLipschitz φ :=
  let ⟨_, hJ⟩ := hφ; hJ.locallyLipschitz

/-- Every path-differentiable map on a real Banach space is continuous. -/
theorem IsPathDifferentiable.continuous [CompleteSpace E]
    {φ : E → F} (hφ : IsPathDifferentiable φ) : Continuous φ :=
  hφ.locallyLipschitz.continuous

end CoreDefinitions

/-! ### Hilbert-Space Scalar Bridge and Smooth, Convex, and Distance Realizations -/

section Realizations

/-- Bridge between `IsConservativeJacobian` for a scalar function `f : H → ℝ` on a real Hilbert
space `H` (via `innerSL ℝ`) and `ODE.IsConservativeField f D`. -/
theorem isConservativeJacobian_map_innerSL_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (D : H → Set H) :
    IsConservativeJacobian f (fun x ↦ (innerSL ℝ : H → (H →L[ℝ] ℝ)) '' D x) ↔
      (∀ x : H, (D x).Nonempty) ∧
        IsClosed {p : H × H | p.2 ∈ D p.1} ∧
        ODE.IsLocallyBoundedSetValued D ∧
        ODE.IsConservativeField f D := by
  let e : H ≃ₗᵢ[ℝ] StrongDual ℝ H := InnerProductSpace.toDual ℝ H
  let Φ : H × H ≃ₜ H × (H →L[ℝ] ℝ) := (Homeomorph.refl H).prodCongr e.toHomeomorph
  have hΦ_apply : ∀ p : H × H, Φ p = (p.1, e p.2) := fun _ ↦ rfl
  have hΦ_eq : {p : H × (H →L[ℝ] ℝ) | p.2 ∈ (innerSL ℝ : H → (H →L[ℝ] ℝ)) '' D p.1} =
      Φ '' {q : H × H | q.2 ∈ D q.1} := by
    ext ⟨x, A⟩
    simp only [mem_ofPred_eq, mem_image, Prod.exists, hΦ_apply, Prod.mk.injEq]
    exact ⟨fun ⟨d, hd, hA⟩ ↦ ⟨x, d, hd, rfl, hA⟩, fun ⟨_, d, hd, rfl, hA⟩ ↦ ⟨d, hd, hA⟩⟩
  rw [isConservativeJacobian_iff, ODE.isConservativeField_iff]
  refine and_congr (forall_congr' fun _ ↦ Set.image_nonempty)
    (and_congr (by rw [hΦ_eq]; exact Φ.isClosed_image) (and_congr ?_ ?_))
  · simp only [ODE.isLocallyBoundedSetValued_iff, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, innerSL_apply_norm]
  · refine forall₂_congr fun T _ ↦ forall₂_congr fun γ v ↦ ?_
    refine ⟨fun h hM hv hγ ↦ ?_, fun h hv hM hγ ↦ ?_⟩
    · obtain ⟨w, hw_int, hw_rep, hw_ae⟩ := h hv hM hγ
      refine ⟨w, hw_int, hw_rep, ?_⟩
      filter_upwards [hw_ae] with t ht d hd
      simpa [innerSL_apply_apply] using ht (innerSL ℝ d) (Set.mem_image_of_mem _ hd)
    · obtain ⟨w, hw_int, hw_rep, hw_ae⟩ := h hM hv hγ
      refine ⟨w, hw_int, hw_rep, ?_⟩
      filter_upwards [hw_ae] with t ht A hA
      obtain ⟨d, hd, rfl⟩ := hA
      simpa [innerSL_apply_apply] using ht d hd

/-- A closed-graph, locally bounded, nonempty conservative field on a real Hilbert space induces
path-differentiability of its potential `f : H → ℝ`. -/
theorem isPathDifferentiable_of_isConservativeField {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {D : H → Set H}
    (hne : ∀ x : H, (D x).Nonempty)
    (hclosed : IsClosed {p : H × H | p.2 ∈ D p.1})
    (hbdd : ODE.IsLocallyBoundedSetValued D)
    (hcons : ODE.IsConservativeField f D) : IsPathDifferentiable f :=
  ⟨_, (isConservativeJacobian_map_innerSL_iff f D).mpr ⟨hne, hclosed, hbdd, hcons⟩⟩

/-- Every $C^1$ map `φ : E → F` between real Banach spaces admits the singleton conservative
Jacobian `x ↦ {fderiv ℝ φ x}`. -/
theorem _root_.ContDiff.isConservativeJacobian_singleton {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : E → F} (hφ : ContDiff ℝ 1 φ) :
    IsConservativeJacobian φ (fun x ↦ {fderiv ℝ φ x}) := by
  have hcont_df : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hloc_lip : LocallyLipschitz φ := by
    intro x
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont_df.continuousAt 1 zero_lt_one
    refine ⟨⟨‖fderiv ℝ φ x‖ + 1, by positivity⟩, Metric.ball x r, Metric.ball_mem_nhds x hr,
      (convex_ball x r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun y _ ↦ ((hφ.differentiable one_ne_zero) y).hasFDerivAt.hasFDerivWithinAt)
        fun y hy ↦ ?_⟩
    have hlt := hball (Metric.mem_ball.mp hy)
    rw [dist_eq_norm] at hlt
    change ‖fderiv ℝ φ y‖ ≤ ‖fderiv ℝ φ x‖ + 1
    linarith [norm_sub_norm_le (fderiv ℝ φ y) (fderiv ℝ φ x)]
  refine ⟨fun x ↦ Set.singleton_nonempty _, ?_, ?_, ?_⟩
  · change IsClosed {p : E × (E →L[ℝ] F) | p.2 = fderiv ℝ φ p.1}
    exact isClosed_eq continuous_snd (hcont_df.comp continuous_fst)
  · intro x
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont_df.continuousAt 1 zero_lt_one
    refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ‖fderiv ℝ φ x‖ + 1, fun y hy A hA ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hA; subst hA
    have hlt := hball (Metric.mem_ball.mp hy)
    rw [dist_eq_norm] at hlt
    linarith [norm_sub_norm_le (fderiv ℝ φ y) (fderiv ℝ φ x)]
  · intro T hT γ v hv hM hrep
    let w : ℝ → F := fun t ↦ fderiv ℝ φ (γ t) (v t)
    have hγ_cont : ContinuousOn γ (Set.Icc 0 T) :=
      ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv, hrep⟩
    have hA_cont : ContinuousOn (fun t ↦ fderiv ℝ φ (γ t)) (Set.Icc 0 T) :=
      hcont_df.comp_continuousOn hγ_cont
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    have hw_int : IntervalIntegrable w volume 0 T := by
      have hv' : IntegrableOn v (Set.Ioc 0 T) volume := by
        simpa only [IntervalIntegrable, Set.uIoc_of_le hT.le] using hv.1
      have hA_meas : AEStronglyMeasurable (fun t ↦ fderiv ℝ φ (γ t))
          (volume.restrict (Set.Ioc 0 T)) :=
        (hA_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 T)) :=
        (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (hA_meas.prodMk hv'.aestronglyMeasurable)
      have hw_ioc : IntegrableOn w (Set.Ioc 0 T) volume := by
        refine (hv'.norm.const_mul (Max.max 0 C)).mono' hw_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact ((fderiv ℝ φ (γ t)).le_opNorm (v t)).trans
          (mul_le_mul_of_nonneg_right
            ((hC t (Set.Ioc_subset_Icc_self ht)).trans (le_max_right 0 C)) (norm_nonneg _))
      exact ⟨hw_ioc, by rw [Set.Ioc_eq_empty_of_le hT.le]; exact integrableOn_empty⟩
    have hw_rep : ∀ t ∈ Set.Icc 0 T, φ (γ t) = φ (γ 0) + ∫ s in (0 : ℝ)..t, w s := by
      intro t ht
      rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
      intro Λ
      have hΛφ_lip : LocallyLipschitz (Λ ∘ φ) := fun x ↦ by
        obtain ⟨L, U, hU, hL⟩ := hloc_lip x
        exact ⟨‖Λ‖₊ * L, U, hU, Λ.lipschitzWith.comp_lipschitzOnWith hL⟩
      obtain ⟨_, hΛ_rep, hΛ_deriv⟩ :=
        comp_ac_of_locallyLipschitz hΛφ_lip hT hv hM hrep
      have hae_eq : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
          deriv (Λ ∘ φ ∘ γ) s = Λ (w s) := by
        filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hΛ_deriv]
          with s hγs ⟨_, hcomp_s⟩
        have hchain : HasDerivAt (Λ ∘ φ ∘ γ) (Λ (w s)) s :=
          HasFDerivAt.comp_hasDerivAt s (Λ.hasFDerivAt (x := φ (γ s)))
            (HasFDerivAt.comp_hasDerivAt s (((hφ.differentiable one_ne_zero) (γ s)).hasFDerivAt)
              hγs)
        exact hcomp_s.unique hchain
      have hsub_uIoc : Set.uIoc (0 : ℝ) t ⊆ Set.Icc 0 T := by
        rw [Set.uIoc_of_le ht.1]
        exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
      have hint_congr : ∫ s in (0 : ℝ)..t, deriv (Λ ∘ φ ∘ γ) s =
          ∫ s in (0 : ℝ)..t, Λ (w s) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hae_eq
        filter_upwards [hae_eq] with s hs hs_mem
        exact hs (hsub_uIoc hs_mem)
      have hsub_uIcc : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 T :=
        Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
      have hΛt : Λ (φ (γ t)) = Λ (φ (γ 0)) + ∫ s in (0 : ℝ)..t, deriv (Λ ∘ φ ∘ γ) s :=
        hΛ_rep t ht
      rw [map_add, hΛt, hint_congr,
        Λ.intervalIntegral_comp_comm (hw_int.mono_set hsub_uIcc)]
    refine ⟨w, hw_int, hw_rep, Eventually.of_forall fun t A hA ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hA; subst hA; rfl

/-- Every $C^1$ map between real Banach spaces is path-differentiable. -/
theorem _root_.ContDiff.isPathDifferentiable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : E → F} (hφ : ContDiff ℝ 1 φ) : IsPathDifferentiable φ :=
  hφ.isConservativeJacobian_singleton.isPathDifferentiable

/-- Every continuous linear map `L : E →L[ℝ] F` between real Banach spaces admits the constant
singleton conservative Jacobian `x ↦ {L}`. -/
theorem _root_.ContinuousLinearMap.isConservativeJacobian_singleton {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) : IsConservativeJacobian L (fun _ ↦ {L}) := by
  simpa only [ContinuousLinearMap.fderiv] using L.contDiff.isConservativeJacobian_singleton

/-- Every continuous linear map between real Banach spaces is path-differentiable. -/
theorem _root_.ContinuousLinearMap.isPathDifferentiable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) : IsPathDifferentiable L :=
  L.isConservativeJacobian_singleton.isPathDifferentiable

/-- Every constant map between real Banach spaces is path-differentiable. -/
theorem isPathDifferentiable_const {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (c : F) : IsPathDifferentiable (fun _ : E ↦ c) :=
  (contDiff_const (c := c)).isPathDifferentiable

/-- The identity map on a real Banach space is path-differentiable. -/
theorem isPathDifferentiable_id (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    IsPathDifferentiable (id : E → E) :=
  (ContinuousLinearMap.id ℝ E).isPathDifferentiable

/-- Every continuous convex function `f : H → ℝ` on a real Hilbert space admits its convex
subdifferential (mapped via `innerSL ℝ`) as a conservative Jacobian. -/
theorem _root_.ConvexOn.isConservativeJacobian_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    IsConservativeJacobian f
      (fun x ↦ (innerSL ℝ : H → (H →L[ℝ] ℝ)) ''
        TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) := by
  let D : H → Set H := fun x ↦ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x
  have hD_eq : ∀ x : H, D x = clarkeGradSubdiff f x := by
    intro x
    rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf hcont.continuousAt]
    ext g
    simp only [D, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply, mem_ofPred_eq]
    exact forall_congr' fun y ↦ by rw [real_inner_comm]
  have hloc : ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.ball x r) := by
    intro x
    obtain ⟨K, hK0, U, hU, hlip⟩ :=
      isLocallyLipschitzAt_of_convexOn_of_continuousAt hf hcont.continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r, hr, ⟨K, hK0⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm]
    exact hlip y (hball hy) z (hball hz)
  refine (isConservativeJacobian_map_innerSL_iff f D).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [hD_eq x]
    exact (isLocallyLipschitzAt_of_convexOn_of_continuousAt hf
      hcont.continuousAt).nonempty_clarkeGradSubdiff
  · have hgraph_eq : {p : H × H | p.2 ∈ D p.1} =
        ⋂ y : H, {p : H × H | f p.1 + ⟪y - p.1, p.2⟫_ℝ ≤ f y} := by
      ext ⟨x, g⟩
      simp only [D, mem_ofPred_eq, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply,
        mem_iInter]
    rw [hgraph_eq]
    exact isClosed_iInter fun y ↦ isClosed_le
      ((hcont.comp continuous_fst).add
        ((continuous_const.sub continuous_fst).inner continuous_snd))
      continuous_const
  · intro x
    obtain ⟨r, hr, L, hlip⟩ := hloc x
    refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, (L : ℝ), fun y hy g hg ↦ ?_⟩
    rw [hD_eq y] at hg
    have hy_lip : IsLocallyLipschitzWithAt (L : ℝ) f y :=
      isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
        ⟨Metric.ball x r, Metric.isOpen_ball.mem_nhds hy, hlip⟩
    exact hy_lip.norm_le_of_mem_clarkeGradSubdiff hg
  · exact ODE.isConservativeField_subdifferential_of_convex hloc

/-- Every continuous convex function `f : H → ℝ` on a real Hilbert space is path-differentiable. -/
theorem _root_.ConvexOn.isPathDifferentiable_of_continuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    IsPathDifferentiable f :=
  (hf.isConservativeJacobian_subdifferential hcont).isPathDifferentiable

/-- The distance function `z ↦ Metric.infDist z S` to any nonempty convex subset `S` of a real
Hilbert space is path-differentiable. -/
theorem isPathDifferentiable_infDist_of_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) :
    IsPathDifferentiable (fun z : H ↦ Metric.infDist z S) := by
  have hconv : ConvexOn ℝ Set.univ (fun z : H ↦ Metric.infDist z S) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨sx, hsx, hdx⟩ := (Metric.infDist_lt_iff hS_ne).1
      (by linarith : Metric.infDist x S < Metric.infDist x S + ε / 2)
    obtain ⟨sy, hsy, hdy⟩ := (Metric.infDist_lt_iff hS_ne).1
      (by linarith : Metric.infDist y S < Metric.infDist y S + ε / 2)
    have hle : Metric.infDist (a • x + b • y) S ≤ dist (a • x + b • y) (a • sx + b • sy) :=
      Metric.infDist_le_dist_of_mem (hS_conv hsx hsy ha hb hab)
    rw [dist_eq_norm, show a • x + b • y - (a • sx + b • sy) =
      a • (x - sx) + b • (y - sy) by rw [smul_sub, smul_sub]; abel] at hle
    have htri : ‖a • (x - sx) + b • (y - sy)‖ ≤ a * ‖x - sx‖ + b * ‖y - sy‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    rw [dist_eq_norm] at hdx hdy
    nlinarith
  exact hconv.isPathDifferentiable_of_continuous (Metric.lipschitz_infDist_pt S).continuous

/-- The half squared distance function `halfInfDistSq S` to any nonempty closed convex subset `S`
of a real Hilbert space is path-differentiable. -/
theorem isPathDifferentiable_halfInfDistSq_of_isClosed_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    IsPathDifferentiable (halfInfDistSq S) :=
  (convexOn_halfInfDistSq_of_isClosed_convex hS_ne hS_closed
    hS_conv).isPathDifferentiable_of_continuous
    ((continuous_const.mul ((Metric.lipschitz_infDist_pt S).continuous.pow 2)))

end Realizations

/-! ### Nonsmooth Conservative Calculus Rules -/

section CalculusRules

section GeneralNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Monotonicity (restriction) rule: any closed-graph, nonempty-valued submap `J' x ⊆ J x` of a
conservative Jacobian `J` is again a conservative Jacobian for `φ`. -/
theorem IsConservativeJacobian.mono {φ : E → F} {J J' : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) (hne : ∀ x : E, (J' x).Nonempty)
    (hclosed : IsClosed {p : E × (E →L[ℝ] F) | p.2 ∈ J' p.1})
    (hsub : ∀ x : E, J' x ⊆ J x) :
    IsConservativeJacobian φ J' := by
  refine ⟨hne, hclosed, fun x ↦ ?_, fun T hT γ v hv hM hrep ↦ ?_⟩
  · obtain ⟨U, hU, M, hM⟩ := hJ.locallyBounded x
    exact ⟨U, hU, M, fun y hy A hA ↦ hM y hy A (hsub y hA)⟩
  · obtain ⟨w, hw_int, hw_rep, hw_ae⟩ := hJ.2.2.2 T hT γ v hv hM hrep
    exact ⟨w, hw_int, hw_rep, hw_ae.mono fun t ht A hA ↦ ht A (hsub (γ t) hA)⟩

/-- Scalar multiplication rule for conservative Jacobians: `c • J` is a conservative Jacobian for
`c • φ`. -/
theorem IsConservativeJacobian.smul {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) (c : ℝ) :
    IsConservativeJacobian (fun x ↦ c • φ x) (fun x ↦ c • J x) := by
  refine ⟨fun x ↦ (hJ.nonempty x).smul_set, ?_, ?_, ?_⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · have hgraph : {p : E × (E →L[ℝ] F) | p.2 ∈ (0 : ℝ) • J p.1} =
          {p : E × (E →L[ℝ] F) | p.2 = 0} := by
        ext ⟨x, A⟩
        simp only [mem_ofPred_eq, Set.zero_smul_set (hJ.nonempty x), Set.mem_zero]
      rw [hgraph]
      exact isClosed_eq continuous_snd continuous_const
    · let Φ : E × (E →L[ℝ] F) ≃ₜ E × (E →L[ℝ] F) :=
        { toFun := fun p ↦ (p.1, c • p.2)
          invFun := fun p ↦ (p.1, c⁻¹ • p.2)
          left_inv := fun p ↦ by ext <;> simp [inv_smul_smul₀ hc]
          right_inv := fun p ↦ by ext <;> simp [smul_inv_smul₀ hc]
          continuous_toFun :=
            continuous_fst.prodMk ((continuous_const (y := c)).smul continuous_snd)
          continuous_invFun :=
            continuous_fst.prodMk ((continuous_const (y := c⁻¹)).smul continuous_snd) }
      have hΦ_apply : ∀ p : E × (E →L[ℝ] F), Φ p = (p.1, c • p.2) := fun _ ↦ rfl
      have hgraph : {p : E × (E →L[ℝ] F) | p.2 ∈ c • J p.1} =
          Φ '' {q : E × (E →L[ℝ] F) | q.2 ∈ J q.1} := by
        ext ⟨x, A⟩
        simp only [mem_ofPred_eq, mem_smul_set, mem_image, Prod.exists, hΦ_apply, Prod.mk.injEq]
        exact ⟨fun ⟨B, hB, hBA⟩ ↦ ⟨x, B, hB, rfl, hBA⟩, fun ⟨_, B, hB, rfl, hBA⟩ ↦ ⟨B, hB, hBA⟩⟩
      rw [hgraph]
      exact Φ.isClosed_image.mpr hJ.isClosed_graph
  · intro x
    obtain ⟨U, hU, M, hM⟩ := hJ.locallyBounded x
    refine ⟨U, hU, ‖c‖ * Max.max 0 M, fun y hy A hA ↦ ?_⟩
    obtain ⟨B, hB, rfl⟩ := Set.mem_smul_set.mp hA
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hM y hy B hB).trans (le_max_right 0 M)) (norm_nonneg c)
  · intro T hT γ v hv hM hrep
    obtain ⟨w, hw_int, hw_rep, hw_ae⟩ := hJ.2.2.2 T hT γ v hv hM hrep
    refine ⟨fun t ↦ c • w t, hw_int.smul c, fun t ht ↦ ?_, ?_⟩
    · dsimp only
      rw [intervalIntegral.integral_smul, hw_rep t ht, smul_add]
    · filter_upwards [hw_ae] with t ht A hA
      obtain ⟨B, hB, rfl⟩ := Set.mem_smul_set.mp hA
      rw [smul_apply, ht B hB]

/-- Scalar multiplication preserves path-differentiability. -/
theorem IsPathDifferentiable.smul {φ : E → F} (hφ : IsPathDifferentiable φ) (c : ℝ) :
    IsPathDifferentiable (fun x ↦ c • φ x) :=
  let ⟨_, hJ⟩ := hφ; (hJ.smul c).isPathDifferentiable

/-- Negation rule for conservative Jacobians: `-J` is a conservative Jacobian for `-φ`. -/
theorem IsConservativeJacobian.neg {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) :
    IsConservativeJacobian (fun x ↦ -φ x) (fun x ↦ -J x) := by
  have heq : (fun x ↦ -J x) = (fun x ↦ (-1 : ℝ) • J x) := by
    funext x; ext A
    simp only [Set.mem_neg, Set.mem_smul_set, neg_one_smul]
    exact ⟨fun h ↦ ⟨-A, h, neg_neg A⟩, fun ⟨B, hB, hBA⟩ ↦ by simpa [← hBA] using hB⟩
  rw [heq]
  simpa only [neg_one_smul] using hJ.smul (-1)

/-- Negation preserves path-differentiability. -/
theorem IsPathDifferentiable.neg {φ : E → F} (hφ : IsPathDifferentiable φ) :
    IsPathDifferentiable (fun x ↦ -φ x) :=
  let ⟨_, hJ⟩ := hφ; hJ.neg.isPathDifferentiable

end GeneralNormed

section MaxAndAbs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise maximum rule for conservative Jacobians of scalar functions `f₁, f₂ : E → ℝ`:
setting `Jmax x` to `J₁ x` where `f₂ x < f₁ x`, `J₂ x` where `f₁ x < f₂ x`, and `J₁ x ∪ J₂ x`
along the tie locus `f₁ x = f₂ x` yields a conservative Jacobian for `x ↦ max (f₁ x) (f₂ x)`. -/
theorem IsConservativeJacobian.max [CompleteSpace E] {f₁ f₂ : E → ℝ}
    {J₁ J₂ : E → Set (E →L[ℝ] ℝ)}
    (h₁ : IsConservativeJacobian f₁ J₁) (h₂ : IsConservativeJacobian f₂ J₂) :
    IsConservativeJacobian (fun x ↦ max (f₁ x) (f₂ x))
      (fun x ↦ if f₂ x < f₁ x then J₁ x else if f₁ x < f₂ x then J₂ x else J₁ x ∪ J₂ x) := by
  let Jmax : E → Set (E →L[ℝ] ℝ) :=
    fun x ↦ if f₂ x < f₁ x then J₁ x else if f₁ x < f₂ x then J₂ x else J₁ x ∪ J₂ x
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only [Jmax]
    split_ifs
    · exact h₁.nonempty x
    · exact h₂.nonempty x
    · exact (h₁.nonempty x).inl
  · have hgraph : {p : E × (E →L[ℝ] ℝ) | p.2 ∈ Jmax p.1} =
        ({p : E × (E →L[ℝ] ℝ) | f₂ p.1 ≤ f₁ p.1} ∩ {p | p.2 ∈ J₁ p.1}) ∪
        ({p : E × (E →L[ℝ] ℝ) | f₁ p.1 ≤ f₂ p.1} ∩ {p | p.2 ∈ J₂ p.1}) := by
      ext ⟨x, A⟩
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, Jmax]
      rcases lt_trichotomy (f₁ x) (f₂ x) with hlt | heq | hgt
      · have hnot : ¬ f₂ x < f₁ x := not_lt_of_gt hlt
        simp [hnot, hlt, hlt.le]
      · simp [heq]
      · simp [hgt, hgt.le, not_le_of_gt hgt]
    rw [hgraph]
    exact ((isClosed_le (h₂.continuous.comp continuous_fst)
      (h₁.continuous.comp continuous_fst)).inter h₁.isClosed_graph).union
      ((isClosed_le (h₁.continuous.comp continuous_fst)
        (h₂.continuous.comp continuous_fst)).inter h₂.isClosed_graph)
  · intro x
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := h₁.locallyBounded x
    obtain ⟨U₂, hU₂, M₂, hM₂⟩ := h₂.locallyBounded x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, Max.max M₁ M₂, fun y hy A hA ↦ ?_⟩
    dsimp only [Jmax] at hA
    split_ifs at hA
    · exact (hM₁ y hy.1 A hA).trans (le_max_left _ _)
    · exact (hM₂ y hy.2 A hA).trans (le_max_right _ _)
    · rcases hA with hA1 | hA2
      · exact (hM₁ y hy.1 A hA1).trans (le_max_left _ _)
      · exact (hM₂ y hy.2 A hA2).trans (le_max_right _ _)
  · intro T hT γ v hv hM hrep
    obtain ⟨w₁, hw₁_int, hw₁_rep, hw₁_ae⟩ := h₁.2.2.2 T hT γ v hv hM hrep
    obtain ⟨w₂, hw₂_int, hw₂_rep, hw₂_ae⟩ := h₂.2.2.2 T hT γ v hv hM hrep
    have hmax_lip : LocallyLipschitz (fun x ↦ Max.max (f₁ x) (f₂ x)) :=
      h₁.locallyLipschitz.max h₂.locallyLipschitz
    obtain ⟨hw_int, hw_rep, hw_deriv⟩ := comp_ac_of_locallyLipschitz hmax_lip hT hv hM hrep
    refine ⟨deriv (fun t ↦ Max.max (f₁ (γ t)) (f₂ (γ t))), hw_int, hw_rep, ?_⟩
    have hcont₁ : ContinuousOn (f₁ ∘ γ) (Set.Icc 0 T) :=
      ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨w₁, hw₁_int, hw₁_rep⟩
    have hcont₂ : ContinuousOn (f₂ ∘ γ) (Set.Icc 0 T) :=
      ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨w₂, hw₂_int, hw₂_rep⟩
    filter_upwards [hw_deriv,
      ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hw₁_int hw₁_rep,
      ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hw₂_int hw₂_rep,
      hw₁_ae, hw₂_ae] with t ⟨htIoo, hdw⟩ hdw₁ hdw₂ ht₁ ht₂ A hA
    have hIoo_nhds : Set.Ioo 0 T ∈ 𝓝 t := Ioo_mem_nhds htIoo.1 htIoo.2
    have hca₁ : ContinuousAt (f₁ ∘ γ) t :=
      hcont₁.continuousAt (Filter.mem_of_superset hIoo_nhds Set.Ioo_subset_Icc_self)
    have hca₂ : ContinuousAt (f₂ ∘ γ) t :=
      hcont₂.continuousAt (Filter.mem_of_superset hIoo_nhds Set.Ioo_subset_Icc_self)
    rcases lt_trichotomy (f₁ (γ t)) (f₂ (γ t)) with hlt | heq | hgt
    · rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt] at hA
      have hev : (f₂ ∘ γ) =ᶠ[𝓝 t] ((fun x ↦ Max.max (f₁ x) (f₂ x)) ∘ γ) := by
        filter_upwards [Filter.Tendsto.eventually_lt hca₁ hca₂ hlt] with s hs
        exact (max_eq_right hs.le).symm
      change deriv ((fun x ↦ Max.max (f₁ x) (f₂ x)) ∘ γ) t = A (v t)
      rw [(hdw.congr_of_eventuallyEq hev).unique hdw₂]
      exact ht₂ A hA
    · have hnot1 : ¬ f₂ (γ t) < f₁ (γ t) := by rw [heq]; exact lt_irrefl _
      have hnot2 : ¬ f₁ (γ t) < f₂ (γ t) := by rw [heq]; exact lt_irrefl _
      rw [ite_eq_right hnot1, ite_eq_right hnot2] at hA
      have hmin₁ : IsLocalMin (fun s ↦ Max.max (f₁ (γ s)) (f₂ (γ s)) - f₁ (γ s)) t :=
        Filter.Eventually.of_forall fun s ↦ by
          dsimp only
          rw [max_eq_left heq.ge, sub_self, sub_nonneg]
          exact le_max_left _ _
      have hmin₂ : IsLocalMin (fun s ↦ Max.max (f₁ (γ s)) (f₂ (γ s)) - f₂ (γ s)) t :=
        Filter.Eventually.of_forall fun s ↦ by
          dsimp only
          rw [max_eq_right heq.le, sub_self, sub_nonneg]
          exact le_max_right _ _
      have heqw₁ : deriv (fun s ↦ Max.max (f₁ (γ s)) (f₂ (γ s))) t = w₁ t :=
        sub_eq_zero.mp (IsLocalMin.hasDerivAt_eq_zero hmin₁ (hdw.sub hdw₁))
      have heqw₂ : deriv (fun s ↦ Max.max (f₁ (γ s)) (f₂ (γ s))) t = w₂ t :=
        sub_eq_zero.mp (IsLocalMin.hasDerivAt_eq_zero hmin₂ (hdw.sub hdw₂))
      rcases hA with hA1 | hA2
      · exact heqw₁.trans (ht₁ A hA1)
      · exact heqw₂.trans (ht₂ A hA2)
    · rw [ite_eq_left hgt] at hA
      have hev : (f₁ ∘ γ) =ᶠ[𝓝 t] ((fun x ↦ Max.max (f₁ x) (f₂ x)) ∘ γ) := by
        filter_upwards [Filter.Tendsto.eventually_lt hca₂ hca₁ hgt] with s hs
        exact (max_eq_left hs.le).symm
      change deriv ((fun x ↦ Max.max (f₁ x) (f₂ x)) ∘ γ) t = A (v t)
      rw [(hdw.congr_of_eventuallyEq hev).unique hdw₁]
      exact ht₁ A hA

/-- Pointwise maximum of two path-differentiable scalar functions on a real Banach space is
path-differentiable. -/
theorem IsPathDifferentiable.max [CompleteSpace E] {f₁ f₂ : E → ℝ}
    (h₁ : IsPathDifferentiable f₁) (h₂ : IsPathDifferentiable f₂) :
    IsPathDifferentiable (fun x ↦ max (f₁ x) (f₂ x)) :=
  let ⟨_, hJ₁⟩ := h₁; let ⟨_, hJ₂⟩ := h₂; (hJ₁.max hJ₂).isPathDifferentiable

/-- Pointwise absolute value rule for conservative Jacobians of scalar functions `f : E → ℝ`. -/
theorem IsConservativeJacobian.abs [CompleteSpace E] {f : E → ℝ} {J : E → Set (E →L[ℝ] ℝ)}
    (hJ : IsConservativeJacobian f J) :
    IsConservativeJacobian (fun x ↦ |f x|)
      (fun x ↦ if -f x < f x then J x else if f x < -f x then -J x else J x ∪ -J x) := by
  simpa only [abs_eq_max_neg] using hJ.max hJ.neg

/-- Pointwise absolute value of a path-differentiable scalar function on a real Banach space is
path-differentiable. -/
theorem IsPathDifferentiable.abs [CompleteSpace E] {f : E → ℝ} (hf : IsPathDifferentiable f) :
    IsPathDifferentiable (fun x ↦ |f x|) :=
  let ⟨_, hJ⟩ := hf; hJ.abs.isPathDifferentiable

end MaxAndAbs

section Products

variable {E F G F₁ F₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]

/-- Post-composing a conservative Jacobian with a continuous linear equivalence `e : F ≃L[ℝ] G`
yields a conservative Jacobian for `e ∘ φ`. -/
theorem IsConservativeJacobian.comp_continuousLinearEquiv_left
    {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) (e : F ≃L[ℝ] G) :
    IsConservativeJacobian (fun x ↦ e (φ x))
      (fun x ↦ (fun A : E →L[ℝ] F ↦ e.toContinuousLinearMap.comp A) '' J x) := by
  let L : F →L[ℝ] G := e.toContinuousLinearMap
  let Linv : G →L[ℝ] F := e.symm.toContinuousLinearMap
  refine ⟨fun x ↦ (hJ.nonempty x).image _, ?_, ?_, ?_⟩
  · let Φ : E × (E →L[ℝ] G) ≃ₜ E × (E →L[ℝ] F) :=
      { toFun := fun p ↦ (p.1, Linv.comp p.2)
        invFun := fun p ↦ (p.1, L.comp p.2)
        left_inv := fun p ↦ by ext x <;> simp [L, Linv]
        right_inv := fun p ↦ by ext x <;> simp [L, Linv]
        continuous_toFun := continuous_fst.prodMk
          ((ContinuousLinearMap.compL ℝ E G F Linv).continuous.comp continuous_snd)
        continuous_invFun := continuous_fst.prodMk
          ((ContinuousLinearMap.compL ℝ E F G L).continuous.comp continuous_snd) }
    have hgraph : {p : E × (E →L[ℝ] G) | p.2 ∈ (fun A ↦ L.comp A) '' J p.1} =
        Φ ⁻¹' {q : E × (E →L[ℝ] F) | q.2 ∈ J q.1} := by
      ext ⟨x, B⟩
      simp only [mem_ofPred_eq, mem_image, mem_preimage, Φ]
      exact ⟨fun ⟨A, hA, hAB⟩ ↦ by
          have h1 : Linv.comp B = A := by ext v; simp [← hAB, L, Linv]
          change Linv.comp B ∈ J x
          rwa [h1],
        fun hB ↦ ⟨Linv.comp B, hB, by ext v; simp [L, Linv]⟩⟩
    rw [hgraph]
    exact hJ.isClosed_graph.preimage Φ.continuous
  · intro x
    obtain ⟨U, hU, M, hM⟩ := hJ.locallyBounded x
    refine ⟨U, hU, ‖L‖ * Max.max 0 M, fun y hy B hB ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := hB
    exact (L.opNorm_comp_le A).trans
      (mul_le_mul_of_nonneg_left ((hM y hy A hA).trans (le_max_right 0 M)) (norm_nonneg L))
  · intro T hT γ v hv hM hrep
    obtain ⟨w, hw_int, hw_rep, hw_ae⟩ := hJ.2.2.2 T hT γ v hv hM hrep
    refine ⟨fun t ↦ L (w t), intervalIntegrable_iff.2 <| L.integrable_comp hw_int.def',
      fun t ht ↦ ?_, ?_⟩
    · dsimp only [L]
      have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
        Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
      rw [e.toContinuousLinearMap.intervalIntegral_comp_comm (hw_int.mono_set hsub),
        hw_rep t ht, map_add]
      rfl
    · filter_upwards [hw_ae] with t ht B hB
      obtain ⟨A, hA, rfl⟩ := hB
      rw [ContinuousLinearMap.comp_apply, ht A hA]

/-- Cartesian product rule for conservative Jacobians on `E → F₁ × F₂`. -/
theorem IsConservativeJacobian.prodMk
    {φ₁ : E → F₁} {J₁ : E → Set (E →L[ℝ] F₁)}
    {φ₂ : E → F₂} {J₂ : E → Set (E →L[ℝ] F₂)}
    (h₁ : IsConservativeJacobian φ₁ J₁) (h₂ : IsConservativeJacobian φ₂ J₂) :
    IsConservativeJacobian (fun x ↦ (φ₁ x, φ₂ x))
      (fun x ↦ { A₁.prod A₂ | (A₁ ∈ J₁ x) (A₂ ∈ J₂ x) }) := by
  let fstC := ContinuousLinearMap.fst ℝ F₁ F₂
  let sndC := ContinuousLinearMap.snd ℝ F₁ F₂
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨A₁, hA₁⟩ := h₁.nonempty x
    obtain ⟨A₂, hA₂⟩ := h₂.nonempty x
    exact ⟨A₁.prod A₂, A₁, hA₁, A₂, hA₂, rfl⟩
  · have hgraph : {p : E × (E →L[ℝ] F₁ × F₂) |
        p.2 ∈ { A₁.prod A₂ | (A₁ ∈ J₁ p.1) (A₂ ∈ J₂ p.1) }} =
        ((fun p : E × (E →L[ℝ] F₁ × F₂) ↦ (p.1, fstC.comp p.2)) ⁻¹'
          {q : E × (E →L[ℝ] F₁) | q.2 ∈ J₁ q.1}) ∩
        ((fun p : E × (E →L[ℝ] F₁ × F₂) ↦ (p.1, sndC.comp p.2)) ⁻¹'
          {q : E × (E →L[ℝ] F₂) | q.2 ∈ J₂ q.1}) := by
      ext ⟨x, A⟩
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
      refine ⟨fun ⟨A₁, hA₁, A₂, hA₂, hA⟩ ↦ ?_, fun ⟨hA₁, hA₂⟩ ↦ ?_⟩
      · have h1 : fstC.comp A = A₁ := by ext v; simp [← hA, fstC]
        have h2 : sndC.comp A = A₂ := by ext v; simp [← hA, sndC]
        exact ⟨h1 ▸ hA₁, h2 ▸ hA₂⟩
      · exact ⟨fstC.comp A, hA₁, sndC.comp A, hA₂, by ext v <;> rfl⟩
    rw [hgraph]
    exact (h₁.isClosed_graph.preimage (continuous_fst.prodMk
      ((ContinuousLinearMap.compL ℝ E (F₁ × F₂) F₁ fstC).continuous.comp continuous_snd))).inter
      (h₂.isClosed_graph.preimage (continuous_fst.prodMk
        ((ContinuousLinearMap.compL ℝ E (F₁ × F₂) F₂ sndC).continuous.comp continuous_snd)))
  · intro x
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := h₁.locallyBounded x
    obtain ⟨U₂, hU₂, M₂, hM₂⟩ := h₂.locallyBounded x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      Max.max (Max.max 0 M₁) (Max.max 0 M₂), fun y hy A hA ↦ ?_⟩
    obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := hA
    refine ContinuousLinearMap.opNorm_le_bound _
      (le_trans (le_max_left 0 M₁) (le_max_left _ _)) fun v ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, max_mul_of_nonneg _ _ (norm_nonneg v)]
    exact max_le_max
      ((A₁.le_opNorm v).trans (mul_le_mul_of_nonneg_right
        ((hM₁ y hy.1 A₁ hA₁).trans (le_max_right 0 M₁)) (norm_nonneg v)))
      ((A₂.le_opNorm v).trans (mul_le_mul_of_nonneg_right
        ((hM₂ y hy.2 A₂ hA₂).trans (le_max_right 0 M₂)) (norm_nonneg v)))
  · intro T hT γ v hv hM hrep
    obtain ⟨w₁, hw₁_int, hw₁_rep, hw₁_ae⟩ := h₁.2.2.2 T hT γ v hv hM hrep
    obtain ⟨w₂, hw₂_int, hw₂_rep, hw₂_ae⟩ := h₂.2.2.2 T hT γ v hv hM hrep
    let inlC := ContinuousLinearMap.inl ℝ F₁ F₂
    let inrC := ContinuousLinearMap.inr ℝ F₁ F₂
    let w : ℝ → F₁ × F₂ := fun t ↦ (w₁ t, w₂ t)
    have hw_eq : w = fun t ↦ inlC (w₁ t) + inrC (w₂ t) := by
      ext t <;> simp [w, inlC, inrC]
    have hw_int : IntervalIntegrable w volume 0 T := by
      rw [hw_eq]
      exact (intervalIntegrable_iff.2 <| inlC.integrable_comp hw₁_int.def').add
        (intervalIntegrable_iff.2 <| inrC.integrable_comp hw₂_int.def')
    refine ⟨w, hw_int, fun t ht ↦ ?_, ?_⟩
    · have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
        Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
      have hint_eq : ∫ s in (0 : ℝ)..t, w s =
          (∫ s in (0 : ℝ)..t, w₁ s, ∫ s in (0 : ℝ)..t, w₂ s) := by
        simp_rw [hw_eq]
        rw [intervalIntegral.integral_add
          ((intervalIntegrable_iff.2 <| inlC.integrable_comp hw₁_int.def').mono_set hsub)
          ((intervalIntegrable_iff.2 <| inrC.integrable_comp hw₂_int.def').mono_set hsub),
          inlC.intervalIntegral_comp_comm (hw₁_int.mono_set hsub),
          inrC.intervalIntegral_comp_comm (hw₂_int.mono_set hsub)]
        ext <;> simp [inlC, inrC]
      rw [hint_eq, Prod.mk_add_mk, ← hw₁_rep t ht, ← hw₂_rep t ht]
    · filter_upwards [hw₁_ae, hw₂_ae] with t ht₁ ht₂ A hA
      obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := hA
      simp only [w, ContinuousLinearMap.prod_apply, ht₁ A₁ hA₁, ht₂ A₂ hA₂]

/-- Euclidean $L^2$ product rule for conservative Jacobians on `E → WithLp 2 (F₁ × F₂)`. -/
theorem IsConservativeJacobian.prodMk_withLp
    {φ₁ : E → F₁} {J₁ : E → Set (E →L[ℝ] F₁)}
    {φ₂ : E → F₂} {J₂ : E → Set (E →L[ℝ] F₂)}
    (h₁ : IsConservativeJacobian φ₁ J₁) (h₂ : IsConservativeJacobian φ₂ J₂) :
    IsConservativeJacobian (fun x ↦ WithLp.toLp 2 (φ₁ x, φ₂ x))
      (fun x ↦ { (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.toContinuousLinearMap.comp
        (A₁.prod A₂) | (A₁ ∈ J₁ x) (A₂ ∈ J₂ x) }) := by
  have hcomp := (h₁.prodMk h₂).comp_continuousLinearEquiv_left
    (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm
  convert hcomp using 2
  · rfl
  · ext A
    simp only [mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨A₁, hA₁, A₂, hA₂, hA⟩ ↦ ⟨A₁.prod A₂, ⟨A₁, hA₁, A₂, hA₂, rfl⟩, hA⟩,
      fun ⟨B, ⟨A₁, hA₁, A₂, hA₂, hB⟩, hA⟩ ↦ ⟨A₁, hA₁, A₂, hA₂, hB ▸ hA⟩⟩

/-- Cartesian product of two path-differentiable maps is path-differentiable. -/
theorem IsPathDifferentiable.prodMk {φ₁ : E → F₁} {φ₂ : E → F₂}
    (h₁ : IsPathDifferentiable φ₁) (h₂ : IsPathDifferentiable φ₂) :
    IsPathDifferentiable (fun x ↦ (φ₁ x, φ₂ x)) :=
  let ⟨_, hJ₁⟩ := h₁; let ⟨_, hJ₂⟩ := h₂; (hJ₁.prodMk hJ₂).isPathDifferentiable

/-- Euclidean $L^2$ product of two path-differentiable maps is path-differentiable. -/
theorem IsPathDifferentiable.prodMk_withLp {φ₁ : E → F₁} {φ₂ : E → F₂}
    (h₁ : IsPathDifferentiable φ₁) (h₂ : IsPathDifferentiable φ₂) :
    IsPathDifferentiable (fun x ↦ WithLp.toLp 2 (φ₁ x, φ₂ x)) :=
  let ⟨_, hJ₁⟩ := h₁; let ⟨_, hJ₂⟩ := h₂; (hJ₁.prodMk_withLp hJ₂).isPathDifferentiable

end Products

section FiniteDimCalculus

variable {E F G F₁ F₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]

/-- Finite-dimensional convex-hull rule: the pointwise convex hull of a conservative Jacobian is
again a conservative Jacobian. -/
theorem IsConservativeJacobian.convexHull {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) :
    IsConservativeJacobian φ (fun x ↦ _root_.convexHull ℝ (J x)) := by
  refine ⟨fun x ↦ (hJ.nonempty x).convexHull, ?_, ?_, ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    rintro p ⟨x, B⟩ hp hlim
    have hx_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto (x, B)).comp hlim
    have hB_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 B) :=
      (continuous_snd.tendsto (x, B)).comp hlim
    obtain ⟨U, hU, M, hM⟩ := hJ.locallyBounded x
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually hU)
    let K : Set (E →L[ℝ] F) := Metric.closedBall 0 (Max.max 0 M)
    have hK_cpt : IsCompact K := isCompact_closedBall 0 (Max.max 0 M)
    have hS_sub : J x ⊆ K := fun A hA ↦
      mem_cb_zero' ((hM x (mem_of_mem_nhds hU) A hA).trans (le_max_right 0 M))
    have hS_cpt : IsCompact (J x) := hK_cpt.of_isClosed_subset (hJ.isClosed_apply x) hS_sub
    have hTK : ∀ n : ℕ, J (p (n + N)).1 ⊆ K := fun n A hA ↦
      mem_cb_zero' ((hM _ (hN (n + N) (Nat.le_add_left N n)) A hA).trans (le_max_right 0 M))
    exact mem_convexHull_of_tendsto' hS_cpt hK_cpt hTK (fun n ↦ hp (n + N))
      (hB_lim.comp (tendsto_add_atTop_nat N)) fun {a} {a₀} {σ} hσ ha ha_lim ↦
      hJ.mem_of_tendsto ((hx_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop)
        ha_lim ha
  · intro x
    obtain ⟨U, hU, M, hM⟩ := hJ.locallyBounded x
    refine ⟨U, hU, Max.max 0 M, fun y hy B hB ↦ ?_⟩
    have hsub : _root_.convexHull ℝ (J y) ⊆
        Metric.closedBall (0 : E →L[ℝ] F) (Max.max 0 M) :=
      convexHull_min (fun A hA ↦ mem_cb_zero' ((hM y hy A hA).trans (le_max_right 0 M)))
        (convex_closedBall (0 : E →L[ℝ] F) (Max.max 0 M))
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hB
  · intro T hT γ v hv hM hrep
    obtain ⟨w, hw_int, hw_rep, hw_ae⟩ := hJ.2.2.2 T hT γ v hv hM hrep
    refine ⟨w, hw_int, hw_rep, ?_⟩
    filter_upwards [hw_ae] with t ht B hB
    have hconv : Convex ℝ {A : E →L[ℝ] F | A (v t) = w t} := by
      intro A₁ hA₁ A₂ hA₂ a b _ _ hab
      change (a • A₁ + b • A₂) (v t) = w t
      rw [add_apply, smul_apply, smul_apply, hA₁, hA₂, ← add_smul, hab, one_smul]
    exact (convexHull_min (fun A hA ↦ (ht A hA).symm) hconv hB).symm

/-- Finite-dimensional closed-convex-hull rule for conservative Jacobians. -/
theorem IsConservativeJacobian.closure_convexHull {φ : E → F} {J : E → Set (E →L[ℝ] F)}
    (hJ : IsConservativeJacobian φ J) :
    IsConservativeJacobian φ (fun x ↦ closure (_root_.convexHull ℝ (J x))) := by
  have heq : (fun x ↦ closure (_root_.convexHull ℝ (J x))) =
      (fun x ↦ _root_.convexHull ℝ (J x)) := by
    funext x
    exact (isCompact_convexHull_of_isCompact (hJ.isCompact_apply x)).isClosed.closure_eq
  rw [heq]
  exact hJ.convexHull

/-- Finite-dimensional sum rule for conservative Jacobians: `J₁ + J₂` is a conservative Jacobian
for `φ₁ + φ₂`. -/
theorem IsConservativeJacobian.add
    {φ₁ φ₂ : E → F} {J₁ J₂ : E → Set (E →L[ℝ] F)}
    (h₁ : IsConservativeJacobian φ₁ J₁) (h₂ : IsConservativeJacobian φ₂ J₂) :
    IsConservativeJacobian (fun x ↦ φ₁ x + φ₂ x) (fun x ↦ J₁ x + J₂ x) := by
  refine ⟨fun x ↦ (h₁.nonempty x).add (h₂.nonempty x), ?_, ?_, ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    rintro p ⟨x, C⟩ hp hlim
    have hx_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto (x, C)).comp hlim
    have hC_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 C) :=
      (continuous_snd.tendsto (x, C)).comp hlim
    choose A hA B hB hAB using fun n ↦ Set.mem_add.mp (hp n)
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := h₁.locallyBounded x
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually hU₁)
    obtain ⟨A₀, _, σ, hσ, hA_lim⟩ :=
      (isCompact_closedBall (0 : E →L[ℝ] F) M₁).tendsto_subseq
        (x := fun n ↦ A (n + N)) fun n ↦
          mem_cb_zero' (hM₁ _ (hN (n + N) (Nat.le_add_left N n)) _ (hA (n + N)))
    have hx_sub := (hx_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop
    have hC_sub := (hC_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop
    have hB_sub : Tendsto (fun k ↦ B (σ k + N)) atTop (𝓝 (C - A₀)) := by
      have hsub := hC_sub.sub hA_lim
      refine hsub.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← hAB (σ k + N), add_sub_cancel_left]
    exact Set.mem_add.mpr ⟨A₀, h₁.mem_of_tendsto hx_sub hA_lim fun k ↦ hA (σ k + N),
      C - A₀, h₂.mem_of_tendsto hx_sub hB_sub fun k ↦ hB (σ k + N), add_sub_cancel A₀ C⟩
  · intro x
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := h₁.locallyBounded x
    obtain ⟨U₂, hU₂, M₂, hM₂⟩ := h₂.locallyBounded x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, M₁ + M₂, fun y hy C hC ↦ ?_⟩
    obtain ⟨A, hA, B, hB, rfl⟩ := Set.mem_add.mp hC
    exact (norm_add_le A B).trans (add_le_add (hM₁ y hy.1 A hA) (hM₂ y hy.2 B hB))
  · intro T hT γ v hv hM hrep
    obtain ⟨w₁, hw₁_int, hw₁_rep, hw₁_ae⟩ := h₁.2.2.2 T hT γ v hv hM hrep
    obtain ⟨w₂, hw₂_int, hw₂_rep, hw₂_ae⟩ := h₂.2.2.2 T hT γ v hv hM hrep
    refine ⟨fun t ↦ w₁ t + w₂ t, hw₁_int.add hw₂_int, fun t ht ↦ ?_, ?_⟩
    · dsimp only
      have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
        Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
      rw [intervalIntegral.integral_add (hw₁_int.mono_set hsub) (hw₂_int.mono_set hsub),
        hw₁_rep t ht, hw₂_rep t ht]
      abel
    · filter_upwards [hw₁_ae, hw₂_ae] with t ht₁ ht₂ C hC
      obtain ⟨A, hA, B, hB, rfl⟩ := Set.mem_add.mp hC
      rw [add_apply, ht₁ A hA, ht₂ B hB]

/-- Finite-dimensional sum of path-differentiable maps is path-differentiable. -/
theorem IsPathDifferentiable.add {φ₁ φ₂ : E → F}
    (h₁ : IsPathDifferentiable φ₁) (h₂ : IsPathDifferentiable φ₂) :
    IsPathDifferentiable (fun x ↦ φ₁ x + φ₂ x) :=
  let ⟨_, hJ₁⟩ := h₁; let ⟨_, hJ₂⟩ := h₂; (hJ₁.add hJ₂).isPathDifferentiable

/-- Finite-dimensional difference rule for conservative Jacobians: `J₁ - J₂` is a conservative
Jacobian for `φ₁ - φ₂`. -/
theorem IsConservativeJacobian.sub
    {φ₁ φ₂ : E → F} {J₁ J₂ : E → Set (E →L[ℝ] F)}
    (h₁ : IsConservativeJacobian φ₁ J₁) (h₂ : IsConservativeJacobian φ₂ J₂) :
    IsConservativeJacobian (fun x ↦ φ₁ x - φ₂ x) (fun x ↦ J₁ x - J₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Finite-dimensional difference of path-differentiable maps is path-differentiable. -/
theorem IsPathDifferentiable.sub {φ₁ φ₂ : E → F}
    (h₁ : IsPathDifferentiable φ₁) (h₂ : IsPathDifferentiable φ₂) :
    IsPathDifferentiable (fun x ↦ φ₁ x - φ₂ x) :=
  let ⟨_, hJ₁⟩ := h₁; let ⟨_, hJ₂⟩ := h₂; (hJ₁.sub hJ₂).isPathDifferentiable

/-- **Bolte–Pauwels chain rule for conservative Jacobians**: if `Jψ` is a conservative Jacobian for
`ψ : F → G` and `Jφ` is a conservative Jacobian for `φ : E → F` in finite dimensions, then
`x ↦ { B.comp A | (A ∈ Jφ x) (B ∈ Jψ (φ x)) }` is a conservative Jacobian for `ψ ∘ φ`. -/
theorem IsConservativeJacobian.comp
    {ψ : F → G} {Jψ : F → Set (F →L[ℝ] G)}
    {φ : E → F} {Jφ : E → Set (E →L[ℝ] F)}
    (hψ : IsConservativeJacobian ψ Jψ) (hφ : IsConservativeJacobian φ Jφ) :
    IsConservativeJacobian (ψ ∘ φ)
      (fun x ↦ { B.comp A | (A ∈ Jφ x) (B ∈ Jψ (φ x)) }) := by
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := hφ.nonempty x
    obtain ⟨B, hB⟩ := hψ.nonempty (φ x)
    exact ⟨B.comp A, A, hA, B, hB, rfl⟩
  · rw [← isSeqClosed_iff_isClosed]
    rintro p ⟨x, C⟩ hp hlim
    have hx_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto (x, C)).comp hlim
    have hC_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 C) :=
      (continuous_snd.tendsto (x, C)).comp hlim
    choose A hA B hB hBA using hp
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := hφ.locallyBounded x
    obtain ⟨U₂, hU₂, M₂, hM₂⟩ := hψ.locallyBounded (φ x)
    have hφx_lim : Tendsto (fun n ↦ φ (p n).1) atTop (𝓝 (φ x)) :=
      hφ.continuous.continuousAt.tendsto.comp hx_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hx_lim.eventually hU₁).and (hφx_lim.eventually hU₂))
    obtain ⟨⟨A₀, B₀⟩, _, σ, hσ, hAB_lim⟩ :=
      ((isCompact_closedBall (0 : E →L[ℝ] F) M₁).prod
        (isCompact_closedBall (0 : F →L[ℝ] G) M₂)).tendsto_subseq
        (x := fun n ↦ (A (n + N), B (n + N))) fun n ↦
        ⟨mem_cb_zero' (hM₁ _ (hN (n + N) (Nat.le_add_left N n)).1 _ (hA (n + N))),
         mem_cb_zero' (hM₂ _ (hN (n + N) (Nat.le_add_left N n)).2 _ (hB (n + N)))⟩
    have hx_sub := (hx_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop
    have hφx_sub := (hφx_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop
    have hA_sub := (continuous_fst.tendsto (A₀, B₀)).comp hAB_lim
    have hB_sub := (continuous_snd.tendsto (A₀, B₀)).comp hAB_lim
    have hC_eq : C = B₀.comp A₀ := tendsto_nhds_unique
      ((hC_lim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop)
      ((((ContinuousLinearMap.compL ℝ E F G).continuous₂.tendsto (B₀, A₀)).comp
        (hB_sub.prodMk_nhds hA_sub)).congr fun k ↦ by
        dsimp only [Function.comp_apply, Function.uncurry_apply_pair,
          ContinuousLinearMap.compL_apply]
        exact hBA (σ k + N))
    exact ⟨A₀, hφ.mem_of_tendsto hx_sub hA_sub fun k ↦ hA (σ k + N),
      B₀, hψ.mem_of_tendsto hφx_sub hB_sub fun k ↦ hB (σ k + N), hC_eq.symm⟩
  · intro x
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := hφ.locallyBounded x
    obtain ⟨U₂, hU₂, M₂, hM₂⟩ := hψ.locallyBounded (φ x)
    have hU₂_pre : φ ⁻¹' U₂ ∈ 𝓝 x := hφ.continuous.continuousAt.preimage_mem_nhds hU₂
    refine ⟨U₁ ∩ φ ⁻¹' U₂, Filter.inter_mem hU₁ hU₂_pre, (Max.max 0 M₂) * (Max.max 0 M₁),
      fun y hy C hC ↦ ?_⟩
    obtain ⟨A, hA, B, hB, rfl⟩ := hC
    exact (B.opNorm_comp_le A).trans (mul_le_mul
      ((hM₂ (φ y) hy.2 B hB).trans (le_max_right 0 M₂))
      ((hM₁ y hy.1 A hA).trans (le_max_right 0 M₁))
      (norm_nonneg A) (le_max_left 0 M₂))
  · intro T hT γ v hv ⟨Mv, hMv⟩ hrep
    obtain ⟨w₁, hw₁_int, hw₁_rep, hw₁_ae⟩ := hφ.2.2.2 T hT γ v hv ⟨Mv, hMv⟩ hrep
    have hγ_cont : ContinuousOn γ (Set.Icc 0 T) :=
      ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv, hrep⟩
    obtain ⟨MJ, hMJ0, hMJ⟩ :=
      hφ.exists_bound_on_isCompact (isCompact_Icc.image_of_continuousOn hγ_cont)
    have hw₁_bdd : ∃ Mw : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖w₁ t‖ ≤ Mw := by
      refine ⟨MJ * Max.max 0 Mv, ?_⟩
      filter_upwards [hw₁_ae, hMv, ae_restrict_mem measurableSet_Icc] with t ht hvt htmem
      obtain ⟨A, hA⟩ := hφ.nonempty (γ t)
      rw [ht A hA]
      exact (A.le_opNorm (v t)).trans
        (mul_le_mul (hMJ (γ t) (mem_image_of_mem γ htmem) A hA)
          (hvt.trans (le_max_right 0 Mv)) (norm_nonneg _) hMJ0)
    obtain ⟨w₂, hw₂_int, hw₂_rep, hw₂_ae⟩ :=
      hψ.2.2.2 T hT (φ ∘ γ) w₁ hw₁_int hw₁_bdd hw₁_rep
    refine ⟨w₂, hw₂_int, hw₂_rep, ?_⟩
    filter_upwards [hw₁_ae, hw₂_ae] with t ht₁ ht₂ C hC
    obtain ⟨A, hA, B, hB, rfl⟩ := hC
    rw [ContinuousLinearMap.comp_apply, ht₂ B hB, ht₁ A hA]

/-- Composition of two path-differentiable maps in finite dimensions is path-differentiable. -/
theorem IsPathDifferentiable.comp {ψ : F → G} {φ : E → F}
    (hψ : IsPathDifferentiable ψ) (hφ : IsPathDifferentiable φ) :
    IsPathDifferentiable (ψ ∘ φ) :=
  let ⟨_, hJψ⟩ := hψ; let ⟨_, hJφ⟩ := hφ; (hJψ.comp hJφ).isPathDifferentiable

/-- First coordinate projection of a path-differentiable product-valued map is path-differentiable.
-/
theorem IsPathDifferentiable.fst {φ : E → F₁ × F₂} (hφ : IsPathDifferentiable φ) :
    IsPathDifferentiable (fun x ↦ (φ x).1) :=
  (ContinuousLinearMap.fst ℝ F₁ F₂).isPathDifferentiable.comp hφ

/-- Second coordinate projection of a path-differentiable product-valued map is
path-differentiable. -/
theorem IsPathDifferentiable.snd {φ : E → F₁ × F₂} (hφ : IsPathDifferentiable φ) :
    IsPathDifferentiable (fun x ↦ (φ x).2) :=
  (ContinuousLinearMap.snd ℝ F₁ F₂).isPathDifferentiable.comp hφ

/-- First coordinate projection of a path-differentiable `WithLp 2 (F₁ × F₂)`-valued map is
path-differentiable. -/
theorem IsPathDifferentiable.fst_withLp {φ : E → WithLp 2 (F₁ × F₂)}
    (hφ : IsPathDifferentiable φ) : IsPathDifferentiable (fun x ↦ (φ x).ofLp.1) :=
  (WithLp.fstL 2 ℝ F₁ F₂).isPathDifferentiable.comp hφ

/-- Second coordinate projection of a path-differentiable `WithLp 2 (F₁ × F₂)`-valued map is
path-differentiable. -/
theorem IsPathDifferentiable.snd_withLp {φ : E → WithLp 2 (F₁ × F₂)}
    (hφ : IsPathDifferentiable φ) : IsPathDifferentiable (fun x ↦ (φ x).ofLp.2) :=
  (WithLp.sndL 2 ℝ F₁ F₂).isPathDifferentiable.comp hφ

end FiniteDimCalculus

end CalculusRules

end VariationalAnalysis
