module

public import PaperLib.Analysis.Noncompactness.Basic
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Topology.PartitionOfUnity

/-!
# Hausdorff Measure of Noncompactness on Spaces of Continuous Maps

This module develops the Hausdorff measure of noncompactness `χ` on spaces of continuous maps
`C(X, E)`, establishing:

* Evaluation slices `ContinuousMap.evalImage Y x = (fun f ↦ f x) '' Y`, boundedness inheritance,
  and continuity of `x ↦ χ(Y(x))` for equicontinuous families with bounded fibers.
* The **Banaś–Goebel theorem** (`ContinuousMap.hausdorffNoncompactness_eq_iSup_evalImage`): for
  bounded equicontinuous `Y : Set C(X, E)` on a compact Hausdorff space `X`,
  `χ(Y) = ⨆ x : X, χ(Y(x))`, proved via a continuous partition of unity subordinate to an
  equicontinuity open cover, together with the Arzelà–Ascoli corollary
  `ContinuousMap.totallyBounded_of_equicontinuous`.
* **Heinz's weighted Bochner integral inequality**
  (`MeasureTheory.hausdorffNoncompactness_integral_weighted_le`): for bounded equicontinuous
  `Y : Set C(Set.Icc a b, E)` into a real Banach space and nonnegative integrable weights `w`,
  `χ((fun f ↦ ∫ t in Ioo a b, w t • f (projIcc t)) '' Y) ≤ ∫ t in Ioo a b, w t * χ(Y(t))`,
  together with unweighted (`MeasureTheory.hausdorffNoncompactness_integral_le`) and
  Riemann–Liouville fractional integral
  (`MeasureTheory.hausdorffNoncompactness_riemannLiouvilleIntegral_le`) specializations.
* Positive infinite-dimensional equality witnesses on `C(Set.Icc (0 : ℝ) 1, C₀(ℕ, ℝ))` and negative
  equicontinuity sharpness witnesses on `C(Set.Icc (0 : ℝ) 1, ℝ)`.

## Main declarations

* `ContinuousMap.evalImage`, `ContinuousMap.evalImage_def`, `ContinuousMap.mem_evalImage_iff`,
  `Bornology.IsBounded.evalImage`, `ContinuousMap.hausdorffNoncompactness_evalImage_le`,
  `ContinuousMap.bddAbove_range_hausdorffNoncompactness_evalImage`.
* `ContinuousMap.continuousAt_hausdorffNoncompactness_evalImage`,
  `ContinuousMap.continuous_hausdorffNoncompactness_evalImage`,
  `ContinuousMap.continuous_hausdorffNoncompactness_evalImage_of_isBounded`.
* `ContinuousMap.hausdorffNoncompactness_eq_iSup_evalImage`,
  `ContinuousMap.totallyBounded_of_equicontinuous`,
  `ContinuousMap.isCompact_closure_of_equicontinuous`.
* `MeasureTheory.integrableOn_smul_comp_projIcc`,
  `MeasureTheory.integrableOn_mul_hausdorffNoncompactness_evalImage`,
  `MeasureTheory.hausdorffNoncompactness_integral_weighted_le`,
  `MeasureTheory.integrableOn_hausdorffNoncompactness_evalImage`,
  `MeasureTheory.hausdorffNoncompactness_integral_le`,
  `MeasureTheory.riemannLiouvilleIntegrable_hausdorffNoncompactness_evalImage`,
  `MeasureTheory.hausdorffNoncompactness_riemannLiouvilleIntegral_le`.
* `ContinuousMap.hausdorffNoncompactness_linearScale_closedBall_c0`,
  `ContinuousMap.powIccMap`, `ContinuousMap.hausdorffNoncompactness_evalImage_pow_Icc_eq_zero`,
  `ContinuousMap.hausdorffNoncompactness_pow_Icc_eq_half`,
  `ContinuousMap.not_equicontinuous_pow_Icc`.
-/

@[expose] public section

open Bornology Filter Metric Set
open scoped NNReal Pointwise Topology ZeroAtInfty

namespace ContinuousMap

/-! ### Evaluation Slices and Continuity of `x ↦ χ(Y(x))` -/

section EvalImage

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- The evaluation slice of a set `Y : Set C(X, E)` at a point `x : X`:
`evalImage Y x = {f x | f ∈ Y}`. -/
def evalImage (Y : Set C(X, E)) (x : X) : Set E :=
  (fun f : C(X, E) ↦ f x) '' Y

/-- Definitional unfolding of `ContinuousMap.evalImage`. -/
lemma evalImage_def (Y : Set C(X, E)) (x : X) :
    evalImage Y x = (fun f : C(X, E) ↦ f x) '' Y :=
  rfl

/-- Membership characterization of `ContinuousMap.evalImage`. -/
@[simp, grind =]
lemma mem_evalImage_iff {Y : Set C(X, E)} {x : X} {y : E} :
    y ∈ evalImage Y x ↔ ∃ f ∈ Y, f x = y :=
  Iff.rfl

@[simp, grind =]
lemma evalImage_empty (x : X) : evalImage (∅ : Set C(X, E)) x = ∅ := by
  simp [evalImage_def]

@[simp, grind =]
lemma evalImage_singleton (f : C(X, E)) (x : X) :
    evalImage ({f} : Set C(X, E)) x = {f x} := by
  simp [evalImage_def]

/-- Monotonicity of evaluation slices with respect to set inclusion. -/
lemma evalImage_mono {Y₁ Y₂ : Set C(X, E)} (h : Y₁ ⊆ Y₂) (x : X) :
    evalImage Y₁ x ⊆ evalImage Y₂ x :=
  image_mono h

@[simp, grind =]
lemma evalImage_union (Y₁ Y₂ : Set C(X, E)) (x : X) :
    evalImage (Y₁ ∪ Y₂) x = evalImage Y₁ x ∪ evalImage Y₂ x :=
  image_union _ Y₁ Y₂

end EvalImage

section EvalImageBounded

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [PseudoMetricSpace E]

private lemma lipschitzWith_eval (x : X) :
    LipschitzWith 1 (fun f : C(X, E) ↦ f x) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [NNReal.coe_one, one_mul] using ContinuousMap.dist_apply_le_dist (x := x)

/-- Every evaluation slice of a bounded subset of `C(X, E)` on a compact space `X` is bounded. -/
theorem _root_.Bornology.IsBounded.evalImage {Y : Set C(X, E)} (hY : IsBounded Y) (x : X) :
    IsBounded (evalImage Y x) :=
  (lipschitzWith_eval x).isBounded_image hY

/-- The Hausdorff measure of noncompactness of each evaluation slice is at most that of `Y`. -/
theorem hausdorffNoncompactness_evalImage_le {Y : Set C(X, E)} (hY : IsBounded Y) (x : X) :
    Metric.hausdorffNoncompactness (evalImage Y x) ≤ Metric.hausdorffNoncompactness Y := by
  simpa only [evalImage_def, NNReal.coe_one, one_mul] using
    Metric.hausdorffNoncompactness_image_le_of_lipschitz (lipschitzWith_eval x) hY

/-- For a bounded set `Y : Set C(X, E)` on a compact space `X`, the slice measures
`x ↦ χ(evalImage Y x)` are bounded above. -/
theorem bddAbove_range_hausdorffNoncompactness_evalImage {Y : Set C(X, E)}
    (hY : IsBounded Y) :
    BddAbove (range fun x : X ↦ Metric.hausdorffNoncompactness (evalImage Y x)) :=
  ⟨Metric.hausdorffNoncompactness Y, by
    rintro _ ⟨x, rfl⟩
    exact hausdorffNoncompactness_evalImage_le hY x⟩

end EvalImageBounded

section Continuity

variable {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]

/-- Perturbation bound for finite `ε`-nets on evaluation slices: if `evalImage Y x` is bounded and
all `f ∈ Y` move by `< δ` between `x` and `x'`, then `evalImage Y x'` is bounded. -/
private lemma isBounded_evalImage_of_forall_dist_lt {Y : Set C(X, E)} {x x' : X} {δ : ℝ}
    (hx : IsBounded (evalImage Y x))
    (hdist : ∀ f ∈ Y, dist (f x') (f x) < δ) :
    IsBounded (evalImage Y x') := by
  obtain ⟨r, hr_pos, S, hS_fin, hS_net⟩ := hx.exists_hasFiniteEpsNet
  refine (HasFiniteEpsNet.isBounded (ε := r + δ) ⟨S, hS_fin, ?_⟩)
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨s, hs, hfs⟩ := hS_net (f x) ⟨f, hf, rfl⟩
  exact ⟨s, hs, by linarith [dist_triangle (f x') (f x) s, hdist f hf, hfs]⟩

/-- Perturbation bound for the Hausdorff measure of noncompactness of evaluation slices: if
`evalImage Y x` is bounded and `∀ f ∈ Y, dist (f x') (f x) < δ`, then
`χ(evalImage Y x') ≤ χ(evalImage Y x) + δ`. -/
theorem hausdorffNoncompactness_evalImage_le_add {Y : Set C(X, E)} {x x' : X} {δ : ℝ}
    (hx : IsBounded (evalImage Y x)) (hδ : 0 < δ)
    (hdist : ∀ f ∈ Y, dist (f x') (f x) < δ) :
    Metric.hausdorffNoncompactness (evalImage Y x') ≤
      Metric.hausdorffNoncompactness (evalImage Y x) + δ := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hlt : Metric.hausdorffNoncompactness (evalImage Y x) <
      Metric.hausdorffNoncompactness (evalImage Y x) + η :=
    lt_add_of_pos_right _ hη
  obtain ⟨S, hS_fin, hS_net⟩ := Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt hx hlt
  have hpos : 0 < Metric.hausdorffNoncompactness (evalImage Y x) + η + δ := by
    have hnn := Metric.hausdorffNoncompactness_nonneg (evalImage Y x)
    linarith
  have hnet : HasFiniteEpsNet (Metric.hausdorffNoncompactness (evalImage Y x) + η + δ)
      (evalImage Y x') := by
    refine ⟨S, hS_fin, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨s, hs, hfs⟩ := hS_net (f x) ⟨f, hf, rfl⟩
    refine ⟨s, hs, (dist_triangle (f x') (f x) s).trans_lt ?_⟩
    linarith [hdist f hf]
  exact (Metric.hausdorffNoncompactness_le_of_hasFiniteEpsNet hpos hnet).trans_eq (by ring)

/-- If `Y : Set C(X, E)` is equicontinuous at `x₀` and `evalImage Y x₀` is bounded, then
`x ↦ χ(evalImage Y x)` is continuous at `x₀`. -/
theorem continuousAt_hausdorffNoncompactness_evalImage {Y : Set C(X, E)} {x₀ : X}
    (hbdd : IsBounded (evalImage Y x₀))
    (heq : EquicontinuousAt (fun (f : Y) (x : X) ↦ f.1 x) x₀) :
    ContinuousAt (fun x : X ↦ Metric.hausdorffNoncompactness (evalImage Y x)) x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have heq' := (Metric.equicontinuousAt_iff_right.mp heq) (ε / 2) (half_pos hε)
  refine heq'.mono fun x hx ↦ ?_
  have hdist0 : ∀ f ∈ Y, dist (f x) (f x₀) < ε / 2 := fun f hf ↦ by
    simpa only [dist_comm] using hx ⟨f, hf⟩
  have hdist1 : ∀ f ∈ Y, dist (f x₀) (f x) < ε / 2 := fun f hf ↦ hx ⟨f, hf⟩
  have hbx : IsBounded (evalImage Y x) :=
    isBounded_evalImage_of_forall_dist_lt hbdd hdist0
  have hle1 := hausdorffNoncompactness_evalImage_le_add hbdd (half_pos hε) hdist0
  have hle2 := hausdorffNoncompactness_evalImage_le_add hbx (half_pos hε) hdist1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- If `Y : Set C(X, E)` is equicontinuous and every evaluation slice `evalImage Y x` is bounded,
then `x ↦ χ(evalImage Y x)` is continuous on `X`. -/
theorem continuous_hausdorffNoncompactness_evalImage {Y : Set C(X, E)}
    (hbdd : ∀ x : X, IsBounded (evalImage Y x))
    (heq : Equicontinuous fun (f : Y) (x : X) ↦ f.1 x) :
    Continuous fun x : X ↦ Metric.hausdorffNoncompactness (evalImage Y x) :=
  continuous_iff_continuousAt.mpr fun x ↦
    continuousAt_hausdorffNoncompactness_evalImage (hbdd x) (heq x)

/-- If `X` is compact and `Y : Set C(X, E)` is bounded and equicontinuous, then
`x ↦ χ(evalImage Y x)` is continuous on `X`. -/
theorem continuous_hausdorffNoncompactness_evalImage_of_isBounded [CompactSpace X]
    {Y : Set C(X, E)} (hY_bdd : IsBounded Y)
    (hY_eq : Equicontinuous fun (f : Y) (x : X) ↦ f.1 x) :
    Continuous fun x : X ↦ Metric.hausdorffNoncompactness (evalImage Y x) :=
  continuous_hausdorffNoncompactness_evalImage (fun x ↦ hY_bdd.evalImage x) hY_eq

end Continuity

/-! ### Banaś–Goebel Theorem and Arzelà–Ascoli Corollary -/

section BanasGoebel

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Banaś–Goebel theorem**: for a bounded equicontinuous subset `Y` of `C(X, E)` on a compact
Hausdorff space `X`, the Hausdorff measure of noncompactness of `Y` equals the supremum of the
pointwise slice measures `χ(evalImage Y x)`. -/
theorem hausdorffNoncompactness_eq_iSup_evalImage {Y : Set C(X, E)} (hY_bdd : IsBounded Y)
    (hY_eq : Equicontinuous fun (f : Y) (x : X) ↦ f.1 x) :
    Metric.hausdorffNoncompactness Y =
      ⨆ x : X, Metric.hausdorffNoncompactness (evalImage Y x) := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · have hsub : Y.Subsingleton := fun f _ g _ ↦ ContinuousMap.ext fun x ↦ isEmptyElim x
    have hY_tb : TotallyBounded Y := by
      rcases Y.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
      · exact totallyBounded_empty
      · have hsf : Y = {f} :=
          Set.Subset.antisymm (fun g hg ↦ hsub hg hf) (singleton_subset_iff.mpr hf)
        rw [hsf]
        exact totallyBounded_singleton f
    rw [Metric.hausdorffNoncompactness_eq_zero_of_totallyBounded hY_tb]
    symm
    simp
  · let μ : ℝ := ⨆ x : X, Metric.hausdorffNoncompactness (evalImage Y x)
    have hbdd_above := bddAbove_range_hausdorffNoncompactness_evalImage hY_bdd
    refine le_antisymm ?_ (ciSup_le fun x ↦ hausdorffNoncompactness_evalImage_le hY_bdd x)
    have hμ_nonneg : 0 ≤ μ := by
      obtain ⟨x₀⟩ := hNonempty
      exact (Metric.hausdorffNoncompactness_nonneg _).trans (le_ciSup hbdd_above x₀)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hcov_pt : ∀ x₀ : X, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
        ∀ x ∈ U, ∀ f ∈ Y, dist (f x) (f x₀) < ε := fun x₀ ↦ by
      have hx₀ := (Metric.equicontinuousAt_iff_right.mp (hY_eq x₀)) ε hε
      obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := mem_nhds_iff.mp hx₀
      refine ⟨U, hU_open, hx₀U, fun x hx f hf ↦ ?_⟩
      simpa only [dist_comm] using hU_sub hx ⟨f, hf⟩
    choose U hU_open hU_mem hU_dist using hcov_pt
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open
      fun x _ ↦ mem_iUnion.mpr ⟨x, hU_mem x⟩
    have hs_cov' : (univ : Set X) ⊆ ⋃ k : s, U k.1 := by
      intro x hx
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hs_cov hx)
      exact mem_iUnion.mpr ⟨⟨k, hk⟩, hxk⟩
    obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
      (fun k : s ↦ U k.1) (fun k ↦ hU_open k.1) (locallyFinite_of_finite _) hs_cov'
    have hS_ex : ∀ k : s, ∃ S : Finset E, IsEpsNet (μ + ε) (evalImage Y k.1) (S : Set E) := by
      intro k
      have hlt : Metric.hausdorffNoncompactness (evalImage Y k.1) < μ + ε :=
        (le_ciSup hbdd_above k.1).trans_lt (lt_add_of_pos_right μ hε)
      obtain ⟨S, hS_fin, hS_net⟩ :=
        Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt (hY_bdd.evalImage k.1) hlt
      exact ⟨hS_fin.toFinset, by simpa only [Finite.coe_toFinset] using hS_net⟩
    choose S hS_net using hS_ex
    let F : Finset (s → E) := Fintype.piFinset S
    let mkMap : (s → E) → C(X, E) := fun c ↦
      ⟨fun t ↦ ∑ k : s, ρ k t • c k,
        continuous_finsetSum _ fun k _ ↦ (ρ k).continuous.smul continuous_const⟩
    let T : Set C(X, E) := mkMap '' (F : Set (s → E))
    have hT_fin : T.Finite := F.finite_toSet.image mkMap
    have hμδ_pos : 0 < μ + δ := add_pos_of_nonneg_of_pos hμ_nonneg hδ
    refine Metric.hausdorffNoncompactness_le_of_hasFiniteEpsNet hμδ_pos ⟨T, hT_fin, ?_⟩
    intro f hf
    have hc_ex : ∀ k : s, ∃ y ∈ S k, dist (f k.1) y < μ + ε := fun k ↦ by
      obtain ⟨y, hy, hfy⟩ := hS_net k (f k.1) ⟨f, hf, rfl⟩
      exact ⟨y, hy, hfy⟩
    choose c hc_mem hc_dist using hc_ex
    have hcF : c ∈ (F : Set (s → E)) := Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr hc_mem)
    refine ⟨mkMap c, mem_image_of_mem mkMap hcF, ?_⟩
    refine (ContinuousMap.dist_lt_iff hμδ_pos).mpr fun t ↦ ?_
    have hsum1 : ∑ k : s, ρ k t = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ t)
    have hdiff : f t - mkMap c t = ∑ k : s, ρ k t • (f t - c k) := by
      dsimp only [mkMap, ContinuousMap.coe_mk]
      calc f t - ∑ k : s, ρ k t • c k
          = (∑ k : s, ρ k t) • f t - ∑ k : s, ρ k t • c k := by rw [hsum1, one_smul]
        _ = ∑ k : s, ρ k t • f t - ∑ k : s, ρ k t • c k := by rw [Finset.sum_smul]
        _ = ∑ k : s, (ρ k t • f t - ρ k t • c k) := by rw [Finset.sum_sub_distrib]
        _ = ∑ k : s, ρ k t • (f t - c k) := by
          refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    have hne0 : ∃ k₀ : s, ρ k₀ t ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ k : s, ρ k t = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
      linarith
    obtain ⟨k₀, hk₀⟩ := hne0
    have hball_lt : ∀ k : s, ρ k t ≠ 0 → ‖f t - c k‖ < μ + δ := fun k hk ↦ by
      have htk : t ∈ U k.1 := hρ_sub k (subset_closure hk)
      have h1 : dist (f t) (f k.1) < ε := hU_dist k.1 t htk f hf
      have h2 : dist (f k.1) (c k) < μ + ε := hc_dist k
      have hdist_tri := (dist_triangle (f t) (f k.1) (c k)).trans_lt (add_lt_add h1 h2)
      rw [dist_eq_norm] at hdist_tri
      calc ‖f t - c k‖ < ε + (μ + ε) := hdist_tri
        _ = μ + δ := by dsimp only [ε]; ring
    have hterm_le : ∀ k : s, ‖ρ k t • (f t - c k)‖ ≤ ρ k t * (μ + δ) := fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg k t)]
      rcases eq_or_lt_of_le (ρ.nonneg k t) with hzero | hpos
      · rw [← hzero, zero_mul, zero_mul]
      · exact (mul_lt_mul_of_pos_left (hball_lt k hpos.ne') hpos).le
    have hk₀_lt : ‖ρ k₀ t • (f t - c k₀)‖ < ρ k₀ t * (μ + δ) := by
      have hpos : 0 < ρ k₀ t := lt_of_le_of_ne (ρ.nonneg k₀ t) hk₀.symm
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos.le]
      exact mul_lt_mul_of_pos_left (hball_lt k₀ hk₀) hpos
    calc dist (f t) (mkMap c t)
        = ‖f t - mkMap c t‖ := dist_eq_norm _ _
      _ = ‖∑ k : s, ρ k t • (f t - c k)‖ := by rw [hdiff]
      _ ≤ ∑ k : s, ‖ρ k t • (f t - c k)‖ := norm_sum_le _ _
      _ < ∑ k : s, ρ k t * (μ + δ) :=
        Finset.sum_lt_sum (fun k _ ↦ hterm_le k) ⟨k₀, Finset.mem_univ k₀, hk₀_lt⟩
      _ = (∑ k : s, ρ k t) * (μ + δ) := (Finset.sum_mul _ _ _).symm
      _ = μ + δ := by rw [hsum1, one_mul]

/-- **Arzelà–Ascoli total-boundedness criterion** via the Banaś–Goebel theorem: a bounded
equicontinuous set `Y : Set C(X, E)` on a compact Hausdorff space with totally bounded evaluation
slices is totally bounded. -/
theorem totallyBounded_of_equicontinuous {Y : Set C(X, E)} (hY_bdd : IsBounded Y)
    (hY_eq : Equicontinuous fun (f : Y) (x : X) ↦ f.1 x)
    (hY_tb : ∀ x : X, TotallyBounded (evalImage Y x)) :
    TotallyBounded Y := by
  rw [← Metric.hausdorffNoncompactness_eq_zero_iff hY_bdd,
    hausdorffNoncompactness_eq_iSup_evalImage hY_bdd hY_eq]
  simp only [Metric.hausdorffNoncompactness_eq_zero_of_totallyBounded (hY_tb _),
    Real.iSup_const_zero]

/-- **Arzelà–Ascoli compactness criterion** for the closure in a complete space: a bounded
equicontinuous set `Y : Set C(X, E)` into a real Banach space with totally bounded evaluation slices
has compact closure. -/
theorem isCompact_closure_of_equicontinuous [CompleteSpace E] {Y : Set C(X, E)}
    (hY_bdd : IsBounded Y) (hY_eq : Equicontinuous fun (f : Y) (x : X) ↦ f.1 x)
    (hY_tb : ∀ x : X, TotallyBounded (evalImage Y x)) :
    IsCompact (closure Y) :=
  (Metric.hausdorffNoncompactness_eq_zero_iff_isCompact_closure hY_bdd).mp <|
    (Metric.hausdorffNoncompactness_eq_zero_iff hY_bdd).mpr
      (totallyBounded_of_equicontinuous hY_bdd hY_eq hY_tb)

end BanasGoebel

end ContinuousMap

namespace MeasureTheory

/-! ### Heinz's Weighted Bochner and Riemann–Liouville Integral MNC Bounds -/

section HeinzIntegrability

/-- For a bounded equicontinuous set `Y : Set C(Icc a b, E)` and an `IntegrableOn` weight `w`,
the weighted Hausdorff measure of noncompactness `t ↦ w t * χ(evalImage Y (projIcc t))` is
`IntegrableOn` `(a, b)`. -/
theorem integrableOn_mul_hausdorffNoncompactness_evalImage {E : Type*} [PseudoMetricSpace E]
    {a b : ℝ} (hab : a ≤ b) {Y : Set C(Icc a b, E)} (hY_bdd : IsBounded Y)
    (hY_eq : Equicontinuous fun (f : Y) (t : Icc a b) ↦ f.1 t) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b)) :
    IntegrableOn
      (fun t ↦ w t * Metric.hausdorffNoncompactness
        (ContinuousMap.evalImage Y (Set.projIcc a b hab t)))
      (Ioo a b) := by
  have hcont : Continuous fun t : ℝ ↦
      Metric.hausdorffNoncompactness (ContinuousMap.evalImage Y (Set.projIcc a b hab t)) :=
    (ContinuousMap.continuous_hausdorffNoncompactness_evalImage_of_isBounded hY_bdd hY_eq).comp
      continuous_projIcc
  refine (hw.norm.const_mul (Metric.hausdorffNoncompactness Y)).mono'
    (hw.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
    abs_of_nonneg (Metric.hausdorffNoncompactness_nonneg _), mul_comm |w t|]
  exact mul_le_mul_of_nonneg_right
    (ContinuousMap.hausdorffNoncompactness_evalImage_le hY_bdd (Set.projIcc a b hab t))
    (abs_nonneg _)

/-- For a bounded equicontinuous set `Y : Set C(Icc a b, E)`, the pointwise Hausdorff measure of
noncompactness `t ↦ χ(evalImage Y (projIcc t))` is `IntegrableOn` `(a, b)`. -/
theorem integrableOn_hausdorffNoncompactness_evalImage {E : Type*} [PseudoMetricSpace E]
    {a b : ℝ} (hab : a ≤ b) {Y : Set C(Icc a b, E)} (hY_bdd : IsBounded Y)
    (hY_eq : Equicontinuous fun (f : Y) (t : Icc a b) ↦ f.1 t) :
    IntegrableOn
      (fun t ↦ Metric.hausdorffNoncompactness
        (ContinuousMap.evalImage Y (Set.projIcc a b hab t)))
      (Ioo a b) := by
  simpa only [one_mul] using integrableOn_mul_hausdorffNoncompactness_evalImage hab hY_bdd hY_eq
    (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne)

/-- For a bounded equicontinuous set `Y : Set C(Icc a b, E)` and `0 < β`, the pointwise Hausdorff
measure of noncompactness `t ↦ χ(evalImage Y (projIcc t))` is Riemann–Liouville integrable of
order `β` at `x`. -/
theorem riemannLiouvilleIntegrable_hausdorffNoncompactness_evalImage {E : Type*}
    [PseudoMetricSpace E] {a b β x : ℝ} (hab : a ≤ b) (hβ : 0 < β) {Y : Set C(Icc a b, E)}
    (hY_bdd : IsBounded Y) (hY_eq : Equicontinuous fun (f : Y) (t : Icc a b) ↦ f.1 t) :
    RiemannLiouvilleIntegrable β a
      (fun t ↦ Metric.hausdorffNoncompactness
        (ContinuousMap.evalImage Y (Set.projIcc a b hab t)))
      x :=
  ContinuousOn.riemannLiouvilleIntegrable hβ
    (ContinuousMap.continuous_hausdorffNoncompactness_evalImage_of_isBounded hY_bdd hY_eq |>.comp
      continuous_projIcc).continuousOn

end HeinzIntegrability

section FinsetSumSet

variable {E : Type*} [SeminormedAddCommGroup E]

private def finsetSumSet {ι : Type*} (s : Finset ι) (A : ι → Set E) : Set E :=
  {x : E | ∃ c : ι → E, (∀ i ∈ s, c i ∈ A i) ∧ ∑ i ∈ s, c i = x}

private lemma mem_finsetSumSet_of_forall {ι : Type*} (s : Finset ι) (A : ι → Set E)
    {c : ι → E} (hc : ∀ i ∈ s, c i ∈ A i) :
    ∑ i ∈ s, c i ∈ finsetSumSet s A :=
  ⟨c, hc, rfl⟩

private lemma isBounded_and_hausdorffNoncompactness_finsetSumSet_le {ι : Type*}
    (s : Finset ι) (A : ι → Set E) (hbdd : ∀ i ∈ s, IsBounded (A i)) :
    IsBounded (finsetSumSet s A) ∧
      Metric.hausdorffNoncompactness (finsetSumSet s A) ≤
        ∑ i ∈ s, Metric.hausdorffNoncompactness (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : finsetSumSet (∅ : Finset ι) A = {0} := by
      ext x
      simp only [finsetSumSet, Finset.notMem_empty, false_implies, implies_true,
        Finset.sum_empty, true_and, mem_ofPred_eq, exists_const, mem_singleton_iff, eq_comm]
    rw [h0, Finset.sum_empty, Metric.hausdorffNoncompactness_singleton]
    exact ⟨isBounded_singleton, le_rfl⟩
  | @insert j s hj ih =>
    have hbdd_s : ∀ i ∈ s, IsBounded (A i) := fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi)
    obtain ⟨hs_bdd, hs_le⟩ := ih hbdd_s
    have hsub : finsetSumSet (insert j s) A ⊆ A j + finsetSumSet s A := by
      rintro _ ⟨c, hc, rfl⟩
      rw [Finset.sum_insert hj]
      exact Set.add_mem_add (hc j (Finset.mem_insert_self j s))
        ⟨c, fun i hi ↦ hc i (Finset.mem_insert_of_mem hi), rfl⟩
    have hj_bdd : IsBounded (A j) := hbdd j (Finset.mem_insert_self j s)
    have hadd_bdd : IsBounded (A j + finsetSumSet s A) := hj_bdd.add hs_bdd
    refine ⟨hadd_bdd.subset hsub, ?_⟩
    calc Metric.hausdorffNoncompactness (finsetSumSet (insert j s) A)
        ≤ Metric.hausdorffNoncompactness (A j + finsetSumSet s A) :=
          Metric.hausdorffNoncompactness_mono hsub hadd_bdd
      _ ≤ Metric.hausdorffNoncompactness (A j) +
            Metric.hausdorffNoncompactness (finsetSumSet s A) :=
          Metric.hausdorffNoncompactness_add_le hj_bdd hs_bdd
      _ ≤ Metric.hausdorffNoncompactness (A j) +
            ∑ i ∈ s, Metric.hausdorffNoncompactness (A i) := by gcongr
      _ = ∑ i ∈ insert j s, Metric.hausdorffNoncompactness (A i) := by rw [Finset.sum_insert hj]

end FinsetSumSet

section Heinz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous map on `[a, b]` composed with `Set.projIcc` and multiplied by an `IntegrableOn`
real weight is `IntegrableOn` `(a, b)`. -/
theorem integrableOn_smul_comp_projIcc {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b)) (f : C(Icc a b, E)) :
    IntegrableOn (fun t ↦ w t • f (Set.projIcc a b hab t)) (Ioo a b) := by
  have hcont : Continuous (fun t ↦ f (Set.projIcc a b hab t)) :=
    f.continuous.comp continuous_projIcc
  refine (hw.norm.const_mul ‖f‖).mono' (hw.aestronglyMeasurable.smul hcont.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_smul, mul_comm ‖w t‖]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (Set.projIcc a b hab t)) (norm_nonneg _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma exists_uniformPartition_Ioo {a b η : ℝ} (hab : a < b) (hη : 0 < η) :
    ∃ (N' : ℕ) (h : ℝ) (J : Fin N' → Set ℝ) (p : Fin N' → Icc a b),
      (∀ k : Fin N', J k ⊆ Ioo a b) ∧
      (∀ k : Fin N', (p k : ℝ) = a + k * h) ∧
      (∀ k : Fin N', MeasurableSet (J k)) ∧
      (Pairwise fun j k ↦ Disjoint (J j) (J k)) ∧
      (⋃ k : Fin N', J k = Ioo a b) ∧
      (∀ (k : Fin N') {t : ℝ}, t ∈ J k → dist (Set.projIcc a b hab.le t) (p k) < η) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
  let N' : ℕ := N + 1
  have hN'_pos : (0 : ℝ) < N' := by positivity
  let h : ℝ := (b - a) / N'
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN'_pos
  have hh_lt : h < η := by
    rw [div_lt_iff₀ hN'_pos]
    have h1 : (b - a) / η < N' := lt_trans hN (by norm_cast; omega)
    rw [div_lt_iff₀ hη] at h1
    linarith
  have hNh : (N' : ℝ) * h = b - a := by dsimp only [h]; field_simp [hN'_pos.ne']
  let J : Fin N' → Set ℝ := fun k ↦ Ioo a b ∩ Ico (a + k * h) (a + (k + 1 : ℝ) * h)
  let p : Fin N' → Icc a b := fun k ↦ Set.projIcc a b hab.le (a + k * h)
  have hp_coe : ∀ k : Fin N', (p k : ℝ) = a + k * h := fun k ↦ by
    have hk_mem : a + (k : ℝ) * h ∈ Icc a b := by
      refine ⟨by nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k], ?_⟩
      have hk_le : (k : ℝ) ≤ N' := by exact_mod_cast k.isLt.le
      have hkh : (k : ℝ) * h ≤ (N' : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
      linarith
    exact congrArg Subtype.val (Set.projIcc_of_mem hab.le hk_mem)
  refine ⟨N', h, J, p, fun _ ↦ inter_subset_left, hp_coe,
    fun _ ↦ measurableSet_Ioo.inter measurableSet_Ico, ?_, ?_, ?_⟩
  · intro j k hjk
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hj_le : (j : ℝ) + 1 ≤ k := by exact_mod_cast Fin.lt_def.mp hlt
      have hle : a + ((j : ℝ) + 1) * h ≤ a + (k : ℝ) * h := by nlinarith
      linarith [ht1.2.2, ht2.2.1]
    · have hk_le : (k : ℝ) + 1 ≤ j := by exact_mod_cast Fin.lt_def.mp hgt
      have hle : a + ((k : ℝ) + 1) * h ≤ a + (j : ℝ) * h := by nlinarith
      linarith [ht2.2.2, ht1.2.1]
  · ext t
    refine ⟨fun ht ↦ let ⟨_, hk⟩ := mem_iUnion.mp ht; hk.1, fun ht ↦ ?_⟩
    have ht0 : 0 ≤ (t - a) / h := div_nonneg (sub_pos.mpr ht.1).le hh_pos.le
    have ht_lt : (t - a) / h < N' := by rw [div_lt_iff₀ hh_pos, hNh]; linarith [ht.2]
    let m : ℕ := Nat.floor ((t - a) / h)
    have hm_lt : m < N' := by exact_mod_cast (Nat.floor_le ht0).trans_lt ht_lt
    refine mem_iUnion.mpr ⟨⟨m, hm_lt⟩, ht, ?_, ?_⟩
    · have hle := Nat.floor_le ht0; rw [le_div_iff₀ hh_pos] at hle
      change a + (m : ℝ) * h ≤ t; linarith
    · have hlt := Nat.lt_floor_add_one ((t - a) / h); rw [div_lt_iff₀ hh_pos] at hlt
      change t < a + ((m : ℝ) + 1) * h; linarith
  · intro k t ht
    have hpt : (Set.projIcc a b hab.le t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self ht.1))
    rw [Subtype.dist_eq, hpt, hp_coe k, Real.dist_eq, abs_of_nonneg (by linarith [ht.2.1])]
    calc t - (a + (k : ℝ) * h) < (a + ((k : ℝ) + 1) * h) - (a + (k : ℝ) * h) := by linarith [ht.2.2]
      _ = h := by ring
      _ < η := hh_lt

/-- **Heinz's weighted integral MNC bound**: for a bounded equicontinuous family
`Y : Set C(Icc a b, E)` into a real Banach space and a nonnegative `IntegrableOn` weight `w`,
the Hausdorff measure of noncompactness of the weighted integrals is at most the weighted integral
of the pointwise Hausdorff measures of noncompactness. -/
theorem hausdorffNoncompactness_integral_weighted_le [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {Y : Set C(Icc a b, E)} (hY_bdd : IsBounded Y)
    (hY_eq : Equicontinuous fun (f : Y) (t : Icc a b) ↦ f.1 t) {w : ℝ → ℝ}
    (hw_nn : ∀ t ∈ Ioo a b, 0 ≤ w t) (hw_int : IntegrableOn w (Ioo a b)) :
    Metric.hausdorffNoncompactness
        ((fun f : C(Icc a b, E) ↦ ∫ t in Ioo a b, w t • f (Set.projIcc a b hab t)) '' Y) ≤
      ∫ t in Ioo a b, w t * Metric.hausdorffNoncompactness
        (ContinuousMap.evalImage Y (Set.projIcc a b hab t)) := by
  let φ : ℝ → ℝ := fun t ↦
    Metric.hausdorffNoncompactness (ContinuousMap.evalImage Y (Set.projIcc a b hab t))
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [Ioo_self, setIntegral_empty]
    have hsub : (fun _ : C(Icc a a, E) ↦ (0 : E)) '' Y ⊆ {0} := by
      rintro _ ⟨f, -, rfl⟩
      simp
    exact (Metric.hausdorffNoncompactness_mono hsub isBounded_singleton).trans_eq
      (Metric.hausdorffNoncompactness_singleton 0)
  · have hφ_int : IntegrableOn (fun t ↦ w t * φ t) (Ioo a b) :=
      integrableOn_mul_hausdorffNoncompactness_evalImage hab hY_bdd hY_eq hw_int
    have hrhs_nn : 0 ≤ ∫ t in Ioo a b, w t * φ t :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        mul_nonneg (hw_nn t ht) (Metric.hausdorffNoncompactness_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let W : ℝ := ∫ t in Ioo a b, w t
    have hW_nn : 0 ≤ W := setIntegral_nonneg measurableSet_Ioo hw_nn
    let δ : ℝ := ε / (3 * (W + 1))
    have hW1_pos : 0 < W + 1 := by linarith
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have h_unif : UniformEquicontinuous fun (f : Y) (t : Icc a b) ↦ f.1 t :=
      uniformEquicontinuous_iff_uniformContinuous.mpr
        (CompactSpace.uniformContinuous_of_continuous (equicontinuous_iff_continuous.mp hY_eq))
    obtain ⟨η, hη_pos, hη_mod⟩ := (Metric.uniformEquicontinuous_iff.mp h_unif) δ hδ_pos
    obtain ⟨N', h, J, p, hJ_sub, hp_coe, hJ_meas, hJ_disj, hJ_union, hJ_dist⟩ :=
      exists_uniformPartition_Ioo hab_lt hη_pos
    have hWk_int : ∀ k : Fin N', IntegrableOn w (J k) := fun k ↦ hw_int.mono_set (hJ_sub k)
    let Wk : Fin N' → ℝ := fun k ↦ ∫ t in J k, w t
    have hWk_nn : ∀ k : Fin N', 0 ≤ Wk k := fun k ↦
      setIntegral_nonneg (hJ_meas k) fun t ht ↦ hw_nn t (hJ_sub k ht)
    have hWk_sum : ∑ k : Fin N', Wk k = W := by
      dsimp only [Wk, W]
      rw [← hJ_union, integral_iUnion_fintype hJ_meas hJ_disj hWk_int]
    let Φ : C(Icc a b, E) → E := fun f ↦ ∑ k : Fin N', Wk k • f (p k)
    have hΦ_dist : ∀ f ∈ Y,
        dist (∫ t in Ioo a b, w t • f (Set.projIcc a b hab t)) (Φ f) ≤ δ * W := by
      intro f hf
      have hf_int : IntegrableOn (fun t ↦ w t • f (Set.projIcc a b hab t)) (Ioo a b) :=
        integrableOn_smul_comp_projIcc hab hw_int f
      have hf_split : ∫ t in Ioo a b, w t • f (Set.projIcc a b hab t) =
          ∑ k : Fin N', ∫ t in J k, w t • f (Set.projIcc a b hab t) := by
        rw [← hJ_union, integral_iUnion_fintype hJ_meas hJ_disj
          fun k ↦ hf_int.mono_set (hJ_sub k)]
      have hpiece : ∀ k : Fin N',
          ‖(∫ t in J k, w t • f (Set.projIcc a b hab t)) - Wk k • f (p k)‖ ≤ δ * Wk k := by
        intro k
        have hconst : Wk k • f (p k) = ∫ t in J k, w t • f (p k) :=
          (integral_smul_const w (f (p k))).symm
        have hsub : (∫ t in J k, w t • f (Set.projIcc a b hab t)) - Wk k • f (p k) =
            ∫ t in J k, w t • (f (Set.projIcc a b hab t) - f (p k)) := by
          rw [hconst, ← integral_sub (hf_int.mono_set (hJ_sub k))
            ((hWk_int k).smul_const (f (p k)))]
          exact setIntegral_congr_fun (hJ_meas k) fun t _ ↦ (smul_sub _ _ _).symm
        rw [hsub]
        have hnorm_le : ∫ t in J k, ‖w t • (f (Set.projIcc a b hab t) - f (p k))‖ ≤
            ∫ t in J k, δ * w t := by
          refine setIntegral_mono_on ?_ ((hWk_int k).const_mul δ) (hJ_meas k) fun t ht ↦ ?_
          · exact (((hf_int.mono_set (hJ_sub k)).sub
              ((hWk_int k).smul_const (f (p k)))).norm).congr
              (Eventually.of_forall fun t ↦ by simp [smul_sub])
          · have hw_t : 0 ≤ w t := hw_nn t (hJ_sub k ht)
            have hft : dist (f (Set.projIcc a b hab t)) (f (p k)) < δ :=
              hη_mod (Set.projIcc a b hab t) (p k) (hJ_dist k ht) ⟨f, hf⟩
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_t, ← dist_eq_norm, mul_comm δ]
            exact mul_le_mul_of_nonneg_left hft.le hw_t
        calc ‖∫ t in J k, w t • (f (Set.projIcc a b hab t) - f (p k))‖
            ≤ ∫ t in J k, ‖w t • (f (Set.projIcc a b hab t) - f (p k))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t in J k, δ * w t := hnorm_le
          _ = δ * Wk k := integral_const_mul δ w
      rw [dist_eq_norm, hf_split, show Φ f = ∑ k : Fin N', Wk k • f (p k) from rfl,
        ← Finset.sum_sub_distrib]
      calc ‖∑ k : Fin N', ((∫ t in J k, w t • f (Set.projIcc a b hab t)) - Wk k • f (p k))‖
          ≤ ∑ k : Fin N', ‖(∫ t in J k, w t • f (Set.projIcc a b hab t)) - Wk k • f (p k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k : Fin N', δ * Wk k := Finset.sum_le_sum fun k _ ↦ hpiece k
        _ = δ * W := by rw [← Finset.mul_sum, hWk_sum]
    let A : Fin N' → Set E := fun k ↦ Wk k • ContinuousMap.evalImage Y (p k)
    have hA_bdd : ∀ k : Fin N', IsBounded (A k) := fun k ↦ by
      have hlip : LipschitzWith ‖Wk k‖₊ (fun x : E ↦ Wk k • x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
      simpa only [A, Set.image_smul] using hlip.isBounded_image (hY_bdd.evalImage (p k))
    have hΦ_sub : Φ '' Y ⊆ finsetSumSet Finset.univ A := by
      rintro _ ⟨f, hf, rfl⟩
      exact mem_finsetSumSet_of_forall Finset.univ A fun k _ ↦
        Set.smul_mem_smul_set ⟨f, hf, rfl⟩
    obtain ⟨hsum_bdd, hsum_chi⟩ :=
      isBounded_and_hausdorffNoncompactness_finsetSumSet_le Finset.univ A fun k _ ↦ hA_bdd k
    have hΦ_bdd : IsBounded (Φ '' Y) := hsum_bdd.subset hΦ_sub
    have hχ_piece : ∀ k : Fin N',
        Metric.hausdorffNoncompactness (A k) ≤ (∫ t in J k, w t * φ t) + δ * Wk k := fun k ↦ by
      have hpk : Set.projIcc a b hab (a + (k : ℝ) * h) = p k := by
        rw [← hp_coe k, Set.projIcc_val]
      rw [show Metric.hausdorffNoncompactness (A k) = Wk k * φ (a + (k : ℝ) * h) by
        dsimp only [A, φ]
        rw [Metric.hausdorffNoncompactness_smul (Wk k) (hY_bdd.evalImage (p k)),
          Real.norm_eq_abs, abs_of_nonneg (hWk_nn k), hpk]]
      have hpt : ∀ t ∈ J k, w t * φ (a + (k : ℝ) * h) ≤ w t * φ t + δ * w t := fun t ht ↦ by
        have hdist_k : ∀ f ∈ Y, dist (f (Set.projIcc a b hab (a + (k : ℝ) * h)))
            (f (Set.projIcc a b hab t)) < δ := fun f hf ↦ by
          rw [dist_comm, hpk]
          exact hη_mod (Set.projIcc a b hab t) (p k) (hJ_dist k ht) ⟨f, hf⟩
        have hφ_le := ContinuousMap.hausdorffNoncompactness_evalImage_le_add
          (hY_bdd.evalImage (Set.projIcc a b hab t)) hδ_pos hdist_k
        have hw_t : 0 ≤ w t := hw_nn t (hJ_sub k ht)
        calc w t * φ (a + (k : ℝ) * h) ≤ w t * (φ t + δ) := mul_le_mul_of_nonneg_left hφ_le hw_t
          _ = w t * φ t + δ * w t := by ring
      have hmul_int : IntegrableOn (fun t ↦ w t * φ (a + (k : ℝ) * h)) (J k) :=
        (hWk_int k).mul_const _
      have hrhs_int : IntegrableOn (fun t ↦ w t * φ t + δ * w t) (J k) :=
        (hφ_int.mono_set (hJ_sub k)).add ((hWk_int k).const_mul δ)
      calc Wk k * φ (a + (k : ℝ) * h)
          = ∫ t in J k, w t * φ (a + (k : ℝ) * h) := (integral_mul_const _ w).symm
        _ ≤ ∫ t in J k, (w t * φ t + δ * w t) :=
          setIntegral_mono_on hmul_int hrhs_int (hJ_meas k) hpt
        _ = (∫ t in J k, w t * φ t) + δ * Wk k := by
          rw [integral_add (hφ_int.mono_set (hJ_sub k)) ((hWk_int k).const_mul δ),
            integral_const_mul]
    have hΦ_chi : Metric.hausdorffNoncompactness (Φ '' Y) ≤
        (∫ t in Ioo a b, w t * φ t) + δ * W := by
      calc Metric.hausdorffNoncompactness (Φ '' Y)
          ≤ Metric.hausdorffNoncompactness (finsetSumSet Finset.univ A) :=
            Metric.hausdorffNoncompactness_mono hΦ_sub hsum_bdd
        _ ≤ ∑ k : Fin N', Metric.hausdorffNoncompactness (A k) := hsum_chi
        _ ≤ ∑ k : Fin N', ((∫ t in J k, w t * φ t) + δ * Wk k) :=
          Finset.sum_le_sum fun k _ ↦ hχ_piece k
        _ = (∫ t in Ioo a b, w t * φ t) + δ * W := by
          rw [Finset.sum_add_distrib, ← hJ_union, integral_iUnion_fintype hJ_meas hJ_disj
            fun k ↦ hφ_int.mono_set (hJ_sub k), ← Finset.mul_sum, hWk_sum]
    obtain ⟨S, hS_fin, hS_net⟩ := Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt hΦ_bdd
      (lt_add_of_pos_right _ (div_pos hε three_pos))
    have hpos_rad : 0 < (∫ t in Ioo a b, w t * φ t) + ε := add_pos_of_nonneg_of_pos hrhs_nn hε
    have h2δW : 2 * δ * W + ε / 3 ≤ ε := by
      have hdiv : W / (W + 1) ≤ 1 := (div_le_one hW1_pos).mpr (by linarith)
      have hcalc : 2 * δ * W = (2 * ε / 3) * (W / (W + 1)) := by
        dsimp only [δ]; field_simp [hW1_pos.ne']
      rw [hcalc]; nlinarith
    refine Metric.hausdorffNoncompactness_le_of_hasFiniteEpsNet hpos_rad ⟨S, hS_fin, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨s, hs, hfs⟩ := hS_net (Φ f) (mem_image_of_mem Φ hf)
    refine ⟨s, hs, (dist_triangle _ (Φ f) s).trans_lt ?_⟩
    linarith [hΦ_dist f hf]

/-- **Heinz's unweighted Bochner integral MNC bound**: for a bounded equicontinuous family
`Y : Set C(Icc a b, E)` into a real Banach space,
`χ((fun f ↦ ∫ t in Ioo a b, f (projIcc t)) '' Y) ≤ ∫ t in Ioo a b, χ(evalImage Y (projIcc t))`. -/
theorem hausdorffNoncompactness_integral_le [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {Y : Set C(Icc a b, E)} (hY_bdd : IsBounded Y)
    (hY_eq : Equicontinuous fun (f : Y) (t : Icc a b) ↦ f.1 t) :
    Metric.hausdorffNoncompactness
        ((fun f : C(Icc a b, E) ↦ ∫ t in Ioo a b, f (Set.projIcc a b hab t)) '' Y) ≤
      ∫ t in Ioo a b, Metric.hausdorffNoncompactness
        (ContinuousMap.evalImage Y (Set.projIcc a b hab t)) := by
  simpa only [one_smul, one_mul] using
    hausdorffNoncompactness_integral_weighted_le hab hY_bdd hY_eq
      (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
      (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne)

private lemma integrableOn_rlKernel {a x β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t ↦ (x - t) ^ (β - 1) / Real.Gamma β) (Ioo a x) := by
  have hint : RiemannLiouvilleIntegrable β a (fun _ : ℝ ↦ (1 : ℝ)) x :=
    ContinuousOn.riemannLiouvilleIntegrable hβ continuousOn_const
  rw [riemannLiouvilleIntegrable_iff] at hint
  simpa only [smul_eq_mul, mul_one] using hint

/-- **Heinz's Riemann–Liouville fractional integral MNC bound**: for a bounded equicontinuous
family `Y : Set C(Icc a b, E)` into a real Banach space, `0 < β`, and `x ∈ Icc a b`,
`χ((fun f ↦ I_{a^+}^β (f ∘ projIcc) x) '' Y) ≤ I_{a^+}^β (t ↦ χ(evalImage Y (projIcc t))) x`. -/
theorem hausdorffNoncompactness_riemannLiouvilleIntegral_le [CompleteSpace E] {a b β x : ℝ}
    (hab : a ≤ b) (hβ : 0 < β) (hx : x ∈ Icc a b) {Y : Set C(Icc a b, E)}
    (hY_bdd : IsBounded Y) (hY_eq : Equicontinuous fun (f : Y) (t : Icc a b) ↦ f.1 t) :
    Metric.hausdorffNoncompactness
        ((fun f : C(Icc a b, E) ↦
          riemannLiouvilleIntegral β a (fun t ↦ f (Set.projIcc a b hab t)) x) '' Y) ≤
      riemannLiouvilleIntegral β a
        (fun t ↦ Metric.hausdorffNoncompactness
          (ContinuousMap.evalImage Y (Set.projIcc a b hab t)))
        x := by
  let w : ℝ → ℝ := (Ioo a x).indicator fun t ↦ (x - t) ^ (β - 1) / Real.Gamma β
  have hw_nn : ∀ t ∈ Ioo a b, 0 ≤ w t := fun t _ ↦ by
    dsimp only [w]
    by_cases htx : t ∈ Ioo a x
    · rw [indicator_of_mem htx]
      exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr htx.2).le _)
        (Real.Gamma_pos_of_pos hβ).le
    · rw [indicator_of_notMem htx]
  have hw_int : IntegrableOn w (Ioo a b) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2)]
    exact integrableOn_rlKernel hβ
  have hle := hausdorffNoncompactness_integral_weighted_le hab hY_bdd hY_eq hw_nn hw_int
  have hL : (fun f : C(Icc a b, E) ↦ ∫ t in Ioo a b, w t • f (Set.projIcc a b hab t)) =
      fun f : C(Icc a b, E) ↦
        riemannLiouvilleIntegral β a (fun t ↦ f (Set.projIcc a b hab t)) x := by
    ext f
    rw [riemannLiouvilleIntegral_def]
    have hind : (fun t ↦ w t • f (Set.projIcc a b hab t)) =
        (Ioo a x).indicator
          (fun t ↦ ((x - t) ^ (β - 1) / Real.Gamma β) • f (Set.projIcc a b hab t)) := by
      ext t
      dsimp only [w]
      by_cases htx : t ∈ Ioo a x <;> simp [htx]
    rw [hind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2)]
  have hR : (∫ t in Ioo a b, w t * Metric.hausdorffNoncompactness
        (ContinuousMap.evalImage Y (Set.projIcc a b hab t))) =
      riemannLiouvilleIntegral β a
        (fun t ↦ Metric.hausdorffNoncompactness
          (ContinuousMap.evalImage Y (Set.projIcc a b hab t)))
        x := by
    rw [riemannLiouvilleIntegral_def]
    have hind : (fun t ↦ w t * Metric.hausdorffNoncompactness
          (ContinuousMap.evalImage Y (Set.projIcc a b hab t))) =
        (Ioo a x).indicator
          (fun t ↦ ((x - t) ^ (β - 1) / Real.Gamma β) •
            Metric.hausdorffNoncompactness
              (ContinuousMap.evalImage Y (Set.projIcc a b hab t))) := by
      ext t
      dsimp only [w]
      by_cases htx : t ∈ Ioo a x <;> simp [htx, smul_eq_mul]
    rw [hind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2)]
  rwa [hL, hR] at hle

end Heinz

end MeasureTheory

/-! ### Positive Infinite-Dimensional and Negative Sharpness Witnesses -/

namespace ContinuousMap

section Witnesses

/-- Positive infinite-dimensional witness for the Banaś–Goebel theorem on
`C(Set.Icc (0 : ℝ) 1, C₀(ℕ, ℝ))`: scaling the closed unit ball of `C₀(ℕ, ℝ)` linearly in `t`
produces a bounded equicontinuous family with strictly positive measure of noncompactness `1`
equal to `⨆ t, χ(evalImage Y t)`. -/
theorem hausdorffNoncompactness_linearScale_closedBall_c0 :
    let linearScaleC0 : C₀(ℕ, ℝ) → C(Icc (0 : ℝ) 1, C₀(ℕ, ℝ)) := fun v ↦
      ⟨fun t ↦ (t : ℝ) • v, continuous_subtype_val.smul continuous_const⟩
    let Y : Set C(Icc (0 : ℝ) 1, C₀(ℕ, ℝ)) :=
      linearScaleC0 '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1
    IsBounded Y ∧
      (Equicontinuous fun (f : Y) (t : Icc (0 : ℝ) 1) ↦ f.1 t) ∧
      Metric.hausdorffNoncompactness Y =
        (⨆ t : Icc (0 : ℝ) 1, Metric.hausdorffNoncompactness (evalImage Y t)) ∧
      Metric.hausdorffNoncompactness Y = 1 ∧
      0 < Metric.hausdorffNoncompactness Y := by
  intro linearScaleC0 Y
  have hbdd : IsBounded Y := by
    refine (isBounded_closedBall (x := (0 : C(Icc (0 : ℝ) 1, C₀(ℕ, ℝ)))) (r := 1)).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff, ContinuousMap.norm_le _ zero_le_one]
    intro t
    rw [mem_closedBall_zero_iff] at hv
    calc ‖linearScaleC0 v t‖ = |(t : ℝ)| * ‖v‖ := by
          dsimp only [linearScaleC0, ContinuousMap.coe_mk]
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * 1 := mul_le_mul (abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩) hv (norm_nonneg v)
          zero_le_one
      _ = 1 := one_mul 1
  have heq : Equicontinuous fun (f : Y) (t : Icc (0 : ℝ) 1) ↦ f.1 t := by
    refine Metric.equicontinuous_of_continuity_modulus id tendsto_id _ fun t s f ↦ ?_
    obtain ⟨v, hv, hfv⟩ := f.2
    rw [← hfv]
    rw [mem_closedBall_zero_iff] at hv
    dsimp only [linearScaleC0, ContinuousMap.coe_mk, id_eq]
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    calc |(t : ℝ) - s| * ‖v‖ ≤ |(t : ℝ) - s| * 1 :=
          mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = dist t s := by rw [mul_one, Subtype.dist_eq, Real.dist_eq]
  have hslice : ∀ t : Icc (0 : ℝ) 1,
      Metric.hausdorffNoncompactness (evalImage Y t) = (t : ℝ) := fun t ↦ by
    have heval : evalImage Y t = (t : ℝ) • Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by
      ext y
      simp only [mem_evalImage_iff, Set.mem_smul_set, Y]
      exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hy⟩ ↦ ⟨v, hv, hy⟩,
        fun ⟨v, hv, hy⟩ ↦ ⟨linearScaleC0 v, ⟨v, hv, rfl⟩, hy⟩⟩
    rw [heval, Metric.hausdorffNoncompactness_smul (t : ℝ) Metric.isBounded_closedBall,
      Metric.hausdorffNoncompactness_closedBall_zeroAtInfty_nat_real, Real.norm_eq_abs,
      abs_of_nonneg t.2.1, mul_one]
  have hsup : (⨆ t : Icc (0 : ℝ) 1, Metric.hausdorffNoncompactness (evalImage Y t)) = 1 := by
    simp_rw [hslice]
    refine le_antisymm (ciSup_le fun t ↦ t.2.2) ?_
    have hbdd_top : BddAbove (range fun t : Icc (0 : ℝ) 1 ↦ (t : ℝ)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact t.2.2⟩
    exact le_ciSup_of_le hbdd_top ⟨1, zero_le_one, le_rfl⟩ le_rfl
  have hchi : Metric.hausdorffNoncompactness Y =
      ⨆ t : Icc (0 : ℝ) 1, Metric.hausdorffNoncompactness (evalImage Y t) :=
    hausdorffNoncompactness_eq_iSup_evalImage hbdd heq
  refine ⟨hbdd, heq, hchi, hchi.trans hsup, ?_⟩
  rw [hchi, hsup]
  exact zero_lt_one

/-- Power monomial map `t ↦ t ^ n` on `[0, 1]`. -/
def powIccMap (n : ℕ) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ (t : ℝ) ^ n, continuous_subtype_val.pow n⟩

/-- Definitional unfolding of `ContinuousMap.powIccMap`. -/
lemma powIccMap_def (n : ℕ) :
    powIccMap n = ⟨fun t ↦ (t : ℝ) ^ n, continuous_subtype_val.pow n⟩ :=
  rfl

/-- Evaluation formula for `ContinuousMap.powIccMap`. -/
@[simp, grind =]
lemma powIccMap_apply (n : ℕ) (t : Icc (0 : ℝ) 1) : powIccMap n t = (t : ℝ) ^ n := rfl

private lemma isBounded_powIccSet : IsBounded (range powIccMap) := by
  refine (isBounded_closedBall (x := (0 : C(Icc (0 : ℝ) 1, ℝ))) (r := 1)).subset ?_
  rintro _ ⟨n, rfl⟩
  rw [mem_closedBall_zero_iff, ContinuousMap.norm_le _ zero_le_one]
  intro t
  dsimp only [powIccMap, ContinuousMap.coe_mk]
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg t.2.1 n)]
  exact pow_le_one₀ t.2.1 t.2.2

/-- Every evaluation slice of `{t ↦ t ^ n | n : ℕ}` on `[0, 1]` has Hausdorff measure of
noncompactness `0`. -/
theorem hausdorffNoncompactness_evalImage_pow_Icc_eq_zero (t : Icc (0 : ℝ) 1) :
    Metric.hausdorffNoncompactness (evalImage (range powIccMap) t) = 0 := by
  have hsub : evalImage (range powIccMap) t ⊆ Metric.closedBall (0 : ℝ) 1 := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only [powIccMap, ContinuousMap.coe_mk]
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg t.2.1 n)]
    exact pow_le_one₀ t.2.1 t.2.2
  exact le_antisymm
    ((Metric.hausdorffNoncompactness_mono hsub isBounded_closedBall).trans_eq
      Metric.hausdorffNoncompactness_closedBall_real_eq_zero)
    (Metric.hausdorffNoncompactness_nonneg _)

/-- Negative equicontinuity sharpness witness: the bounded family `{t ↦ t ^ n | n : ℕ}` in
`C(Set.Icc (0 : ℝ) 1, ℝ)` has Hausdorff measure of noncompactness `1 / 2 > 0`, whereas all of its
evaluation slices have measure `0`. -/
theorem hausdorffNoncompactness_pow_Icc_eq_half :
    Metric.hausdorffNoncompactness (range powIccMap) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · let c : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Icc (0 : ℝ) 1) (1 / 2 : ℝ)
    have hsub : range powIccMap ⊆ Metric.closedBall c (1 / 2) := by
      rintro _ ⟨n, rfl⟩
      rw [mem_closedBall_iff_norm, ContinuousMap.norm_le _ (by norm_num)]
      intro t
      have h0 : 0 ≤ (t : ℝ) ^ n := pow_nonneg t.2.1 n
      have h1 : (t : ℝ) ^ n ≤ 1 := pow_le_one₀ t.2.1 t.2.2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> dsimp only [c, powIccMap, ContinuousMap.sub_apply, ContinuousMap.coe_mk,
        ContinuousMap.const_apply] <;> linarith
    exact (Metric.hausdorffNoncompactness_mono hsub isBounded_closedBall).trans
      (Metric.hausdorffNoncompactness_closedBall_le c (by norm_num))
  · refine le_csInf (Metric.nonempty_setOf_hasFiniteEpsNet isBounded_powIccSet) ?_
    rintro ε ⟨hε_pos, S, hS_fin, hS_net⟩
    by_contra hlt
    push Not at hlt
    have hmem : ∀ n : ℕ, ∃ g ∈ S, dist (powIccMap n) g < ε := fun n ↦
      hS_net (powIccMap n) (mem_range_self n)
    choose g hgS hg_dist using hmem
    have hfinS : Finite S := hS_fin
    obtain ⟨g₀, hg₀_inf⟩ :=
      Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨g n, hgS n⟩ : S))
    let r : ℝ := g₀.1 ⟨1, zero_le_one, le_rfl⟩
    have hr_lt : 1 - ε < r := by
      obtain ⟨n₀, hn₀⟩ := hg₀_inf.nonempty
      have h1 : dist (powIccMap n₀ ⟨1, zero_le_one, le_rfl⟩) r < ε :=
        (ContinuousMap.dist_apply_le_dist _).trans_lt (by
          have heq : g n₀ = g₀.1 := congrArg Subtype.val hn₀
          rw [← heq]
          exact hg_dist n₀)
      have hp : powIccMap n₀ ⟨1, zero_le_one, le_rfl⟩ = 1 := by simp [powIccMap]
      rw [hp, Real.dist_eq, abs_lt] at h1
      linarith
    let η : ℝ := (1 / 2 - ε) / 2
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (g₀.1.continuous.continuousAt (x := ⟨1, zero_le_one, le_rfl⟩))
        η hη_pos
    let t₀ : ℝ := 1 - min (δ / 2) (1 / 2)
    have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 := by
      have hm1 : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
      have hm2 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have ht₀_nonneg : 0 ≤ t₀ := ht₀_mem.1
    have ht₀_lt_one : t₀ < 1 := by
      have hm1 : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
      dsimp only [t₀]; linarith
    have ht₀_dist : dist (⟨t₀, ht₀_mem⟩ : Icc (0 : ℝ) 1) ⟨1, zero_le_one, le_rfl⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp only [t₀]
      have hm1 : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
      have hm2 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
      rw [show (1 - min (δ / 2) (1 / 2)) - 1 = -min (δ / 2) (1 / 2) by ring, abs_neg,
        abs_of_pos hm1]
      linarith
    have hg₀_t₀ : r - η < g₀.1 ⟨t₀, ht₀_mem⟩ := by
      have h := hδ ht₀_dist
      rw [Real.dist_eq, abs_lt] at h
      dsimp only [r] at *
      linarith
    have hpow_lim : Tendsto (fun n : ℕ ↦ t₀ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one ht₀_nonneg ht₀_lt_one
    have hev : ∀ᶠ n : ℕ in atTop, t₀ ^ n < η := by
      have h := Metric.tendsto_nhds.mp hpow_lim η hη_pos
      refine h.mono fun n hn ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg ht₀_nonneg n)] at hn
      exact hn
    have hfreq : ∃ᶠ n : ℕ in atTop, (⟨g n, hgS n⟩ : S) = g₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hg₀_inf)
    obtain ⟨n, hn_eq, hn_pow⟩ := (hfreq.and_eventually hev).exists
    have hdist_pt : dist (powIccMap n ⟨t₀, ht₀_mem⟩) (g₀.1 ⟨t₀, ht₀_mem⟩) < ε := by
      rw [show g₀.1 = g n from (congrArg Subtype.val hn_eq).symm]
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt (hg_dist n)
    have hp : powIccMap n ⟨t₀, ht₀_mem⟩ = t₀ ^ n := rfl
    rw [hp, Real.dist_eq, abs_lt] at hdist_pt
    have hcontra : 1 / 2 < ε := by
      have hsub_lt : g₀.1 ⟨t₀, ht₀_mem⟩ - t₀ ^ n < ε := by linarith [hdist_pt.1]
      have hsub_gt : 1 - ε - 2 * η < g₀.1 ⟨t₀, ht₀_mem⟩ - t₀ ^ n := by linarith
      dsimp only [η] at hsub_gt; linarith
    exact lt_asymm hlt hcontra

/-- Negative equicontinuity sharpness witness: equicontinuity cannot be dropped in
`ContinuousMap.hausdorffNoncompactness_eq_iSup_evalImage`, since `{t ↦ t ^ n | n : ℕ}` in
`C(Set.Icc (0 : ℝ) 1, ℝ)` is bounded yet non-equicontinuous, with
`⨆ t, χ(evalImage Y t) = 0 < 1 / 2 = χ(Y)`. -/
theorem not_equicontinuous_pow_Icc :
    ¬ Equicontinuous fun (f : range powIccMap) (t : Icc (0 : ℝ) 1) ↦ f.1 t := by
  intro heq
  have hbg := hausdorffNoncompactness_eq_iSup_evalImage isBounded_powIccSet heq
  simp only [hausdorffNoncompactness_evalImage_pow_Icc_eq_zero,
    Real.iSup_const_zero] at hbg
  rw [hausdorffNoncompactness_pow_Icc_eq_half] at hbg
  norm_num at hbg

end Witnesses

end ContinuousMap
