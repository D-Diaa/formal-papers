/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.CausalBump
public import PaperLib.Geometry.Lorentzian.CausalStability
public import PaperLib.Geometry.Lorentzian.GerochTime
public import PaperLib.Geometry.Lorentzian.TemporalSplitting
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Bernal--Sánchez Smooth Cauchy Temporal Function Existence

Given a preconnected Hausdorff second-countable boundaryless smooth manifold `X` equipped with a
globally hyperbolic Lorentzian metric `g` of signature `(n, 1)` and time orientation `τ`, this
module constructs a smooth Cauchy temporal function `T : X → ℝ`, proving Theorem 1.2 of
Bernal and Sánchez (2005):

* **Compact-slab `csInf` descent**:
  `exists_compact_slab_hup` descends along a continuous Cauchy time function `τ₀` for a widened
  metric `(g̃, τ̃)` on each compact slab `J^+_{g̃}(A) ∩ {τ₀ ≤ a_top}` by combining finitely many
  local hup functions (`CausalBump`) with Lorentzian Cauchy--Schwarz cap domination.
* **Locally finite half-slab and step assembly**:
  `exists_half_slab_function` sums compact-slab hups locally finitely across a compact exhaustion
  (using dual past-slab compactness from `GerochTime`) and adjoins a smooth `Bool`
  partition-of-unity tail; `exists_slab_step_function` pairs `(τ, τ̃, τ₀)` with its time-reversed
  counterpart to build smooth slab step functions `H_k = Ψ^-_k / (Ψ^-_k + Ψ^+_k)`.
* **Global smooth Cauchy temporal function**:
  `Lorentzian.exists_isSmoothCauchyTemporalFunction_of_isLipGloballyHyperbolic` and
  `Lorentzian.exists_isSmoothCauchyTemporalFunction_of_isGloballyHyperbolic` sum `H_k` (`k ≥ 0`)
  and `H_k - 1` (`k < 0`) locally finitely to obtain a smooth Cauchy temporal function `T`.

## Main declarations

* `Lorentzian.exists_isSmoothCauchyTemporalFunction_of_isLipGloballyHyperbolic`
* `Lorentzian.exists_isSmoothCauchyTemporalFunction_of_isGloballyHyperbolic`
* `Lorentzian.temporalSmoothing_minkowski2_witness`

## References

* A. N. Bernal and M. Sánchez, *Smoothness of time functions and the metric splitting of globally
  hyperbolic spacetimes*, Commun. Math. Phys. **257** (2005), 43--50, Proposition 3.1 & Theorem 1.2.
-/

public section

open Bundle FiberBundle Filter Function Manifold Metric Set TauCeti TauCeti.Manifold Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Lorentzian

/-! ### 1. Finite-Sum Derivative and Ratio Helpers -/

section Helpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
private theorem mvfderiv_div_add_eq {a b : X → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hpos : ∀ y : X, 0 < a y + b y) (y : X) (v : TangentSpace I y) :
    (a y + b y) ^ 2 * mvfderiv I (fun x ↦ a x * (a x + b x)⁻¹) y v =
      b y * mvfderiv I a y v - a y * mvfderiv I b y v := by
  let H : X → ℝ := fun x ↦ a x * (a x + b x)⁻¹
  have hH_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ H :=
    ha.mul ((ha.add hb).inv₀ fun x ↦ (hpos x).ne')
  have hprod : H * (a + b) = a := by
    ext x
    simp only [Pi.mul_apply, Pi.add_apply, H]
    exact inv_mul_cancel_right₀ (hpos x).ne' (a x)
  have hmd_H : MDifferentiableAt I 𝓘(ℝ, ℝ) H y := hH_sm.mdifferentiableAt (by simp)
  have hmd_a : MDifferentiableAt I 𝓘(ℝ, ℝ) a y := ha.mdifferentiableAt (by simp)
  have hmd_b : MDifferentiableAt I 𝓘(ℝ, ℝ) b y := hb.mdifferentiableAt (by simp)
  have hd : mvfderiv I (H * (a + b)) y v = mvfderiv I a y v := by rw [hprod]
  rw [mvfderiv_mul hmd_H (hmd_a.add hmd_b), mvfderiv_add hmd_a hmd_b] at hd
  simp only [add_apply, smul_apply, Pi.add_apply, smul_eq_mul] at hd
  have hHy : H y * (a y + b y) = a y := inv_mul_cancel_right₀ (hpos y).ne' (a y)
  have h1 : (a y + b y) * mvfderiv I H y v + H y * (mvfderiv I a y v + mvfderiv I b y v) =
      mvfderiv I a y v := by linarith [hd]
  calc (a y + b y) ^ 2 * mvfderiv I H y v
      = (a y + b y) * ((a y + b y) * mvfderiv I H y v +
          H y * (mvfderiv I a y v + mvfderiv I b y v)) -
          (H y * (a y + b y)) * (mvfderiv I a y v + mvfderiv I b y v) := by ring
    _ = (a y + b y) * mvfderiv I a y v -
          a y * (mvfderiv I a y v + mvfderiv I b y v) := by rw [h1, hHy]
    _ = b y * mvfderiv I a y v - a y * mvfderiv I b y v := by ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
private theorem contMDiff_finset_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using contMDiff_const
  | @insert a s ha ih =>
    have hfn : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        f a + (fun y ↦ ∑ i ∈ s, f i y) := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
private theorem mvfderiv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} {y : X}
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i)) (v : TangentSpace I y) :
    mvfderiv I (fun x ↦ ∑ i ∈ s, f i x) y v =
      ∑ i ∈ s, mvfderiv I (f i) y v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (fun _ : X ↦ (0 : ℝ)) = 0 from rfl, mvfderiv_zero, zero_apply]
  | @insert a s ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        f a + (fun x ↦ ∑ i ∈ s, f i x) := by
      ext x; simp [Finset.sum_insert ha]
    have hfa : MDifferentiableAt I 𝓘(ℝ, ℝ) (f a) y :=
      (hf a (Finset.mem_insert_self a s)).mdifferentiableAt (by simp)
    have hfs : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x ↦ ∑ i ∈ s, f i x) y :=
      (contMDiff_finset_sum s fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)).mdifferentiableAt (by simp)
    rw [hfn, mvfderiv_add hfa hfs, add_apply,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

omit [FiniteDimensional ℝ E] in
private theorem isLipGloballyHyperbolic_reverse {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) :
    IsLipGloballyHyperbolic n g (reverseTimeOrientation τ) := by
  obtain ⟨hg, hcausal, hcomp_seg⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  rw [isLipGloballyHyperbolic_iff]
  refine ⟨hg,
    (isLipCausalSpacetime_iff _).mpr fun x y hxy hyx ↦
      (isLipCausalSpacetime_iff τ).mp hcausal x y
        ((lipCausalLe_reverse_iff τ y x).mp hyx)
        ((lipCausalLe_reverse_iff τ x y).mp hxy),
    fun p q ↦ ?_⟩
  have heq : lipCausalSegment (reverseTimeOrientation τ) p q = lipCausalSegment τ q p := by
    ext z
    simp only [mem_lipCausalSegment_iff, lipCausalLe_reverse_iff, and_comm]
  rw [heq]
  exact hcomp_seg q p

end Helpers

/-! ### 2. Compact-Slab `csInf` Descent and Locally Finite Slab Step Functions -/

section SlabFunctions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **Compact-slab `csInf` descent**: given compact `A ⊆ {a_bot ≤ τ₀ ≤ a_top}` (`a_lo < a_bot`),
there exists a smooth nonnegative function `Ψ` supported inside the `g_R`-`(1 / 2)`-neighborhood of
`H_A := J^+_{g̃}(A) ∩ {τ₀ ≤ a_top}` intersected with `{a_lo < τ₀}`, strictly positive on `A`,
whose differential is `≥ 0` (and strictly `> 0` where `Ψ > 0`) along future `g`-causal vectors on
`{τ₀ ≤ a_top}`. -/
private theorem exists_compact_slab_hup
    [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g g_w : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {τ_w : TimeOrientation g_w}
    (hgh_w : IsLipGloballyHyperbolic n g_w τ_w)
    (hdom : ∀ (y : X) (v : TangentSpace I y),
      IsFutureCausalVector τ y v → IsFutureTimelikeVector τ_w y v)
    (hquad : ∀ x : X, ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I x,
      g_w x v v ≤ g x v v - κ * (-g_w x (τ_w x) (τ_w x))⁻¹ * (g_w x (τ_w x) v) ^ 2)
    {τ₀ : X → ℝ} (hτ₀ : IsCauchyTimeFunction τ_w τ₀)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {a_lo a_bot a_top : ℝ} (halo : a_lo < a_bot) (hab : a_bot ≤ a_top)
    {A : Set X} (hA : IsCompact A) (hA_sub : A ⊆ {y : X | a_bot ≤ τ₀ y ∧ τ₀ y ≤ a_top}) :
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    let H_A : Set X := {y : X | ∃ x ∈ A, LipCausalLe τ_w x y} ∩ {y : X | τ₀ y ≤ a_top}
    ∃ Ψ : X → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ Ψ ∧ (∀ y, 0 ≤ Ψ y) ∧
      (∀ y, Ψ y ≠ 0 →
        (∃ z ∈ H_A, dist (WithMetric.toWithMetric g_R y) (WithMetric.toWithMetric g_R z) < 1 / 2) ∧
        a_lo < τ₀ y) ∧
      (∀ y ∈ A, 0 < Ψ y) ∧
      (∀ y, τ₀ y ≤ a_top → ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
        0 ≤ mvfderiv I Ψ y v) ∧
      (∀ y, τ₀ y ≤ a_top → 0 < Ψ y → ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
        0 < mvfderiv I Ψ y v) := by
  intro _ H_A
  obtain ⟨hg_w, hcausal_w, -⟩ := (isLipGloballyHyperbolic_iff n g_w τ_w).mp hgh_w
  have hH_comp : IsCompact H_A :=
    isCompact_lipCausalFuture_inter_le_of_isCauchyTimeFunction hgh_w hτ₀ hA a_top
  have hH_ge_bot : ∀ z ∈ H_A, a_bot ≤ τ₀ z := fun z ⟨⟨x, hxA, hxz⟩, _⟩ ↦
    (hA_sub hxA).1.trans (hτ₀.isTimeFunction.mono_of_lipCausalLe hxz)
  let U_env : Set X :=
    {y : X | ∃ z ∈ H_A,
      dist (WithMetric.toWithMetric g_R y) (WithMetric.toWithMetric g_R z) < 1 / 2} ∩
      {y : X | a_lo < τ₀ y}
  have hU_env_open : IsOpen U_env := by
    have h1 : IsOpen {y : X | ∃ z ∈ H_A,
        dist (WithMetric.toWithMetric g_R y) (WithMetric.toWithMetric g_R z) < 1 / 2} := by
      have heq : {y : X | ∃ z ∈ H_A,
          dist (WithMetric.toWithMetric g_R y) (WithMetric.toWithMetric g_R z) < 1 / 2} =
          ⋃ z ∈ H_A, WithMetric.toWithMetric g_R ⁻¹'
            Metric.ball (WithMetric.toWithMetric g_R z) (1 / 2) := by
        ext y; simp [Metric.mem_ball]
      rw [heq]
      exact isOpen_biUnion fun z _ ↦ isOpen_ball.preimage WithMetric.continuous_toWithMetric
    exact h1.inter (isOpen_lt continuous_const hτ₀.isTimeFunction.continuous)
  let a_mid : ℝ := (a_lo + a_bot) / 2
  have hamid_lt : a_mid < a_bot := by dsimp [a_mid]; linarith
  let IsGoodAt : ℝ → (X → ℝ) → Prop := fun c Φ ↦
    ContMDiff I 𝓘(ℝ, ℝ) ∞ Φ ∧ (∀ y, 0 ≤ Φ y) ∧
    (∃ K_s : Set X, IsCompact K_s ∧ K_s ⊆ U_env ∧ ∀ y ∉ K_s, Φ y = 0) ∧
    (∀ y, τ₀ y ≤ a_top → ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
      0 ≤ mvfderiv I Φ y v) ∧
    (∀ y, τ₀ y ≤ a_top → 0 < Φ y → ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
      0 < mvfderiv I Φ y v) ∧
    (∀ y ∈ H_A, c ≤ τ₀ y → 0 < Φ y)
  let Good : Set ℝ := {c ∈ Icc a_mid (a_top + 1) | ∃ Φ : X → ℝ, IsGoodAt c Φ}
  have htop_good : a_top + 1 ∈ Good := by
    refine ⟨⟨by linarith, le_rfl⟩, 0, contMDiff_const, fun _ ↦ le_rfl,
      ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl⟩,
      fun y _ v _ ↦ by rw [mvfderiv_zero, zero_apply],
      fun _ _ h0 ↦ (lt_irrefl (0 : ℝ) h0).elim,
      fun y hy hge ↦ by have hle : τ₀ y ≤ a_top := hy.2; linarith⟩
  have hGood_bdd : BddBelow Good := ⟨a_mid, fun _ hc ↦ hc.1.1⟩
  set c_star : ℝ := sInf Good
  have hc_ge_mid : a_mid ≤ c_star := le_csInf ⟨a_top + 1, htop_good⟩ fun _ hc ↦ hc.1.1
  have hc_le_top1 : c_star ≤ a_top + 1 := csInf_le hGood_bdd htop_good
  have hlower : a_mid < c_star → ∀ Φ : X → ℝ, IsGoodAt c_star Φ → False := by
    intro hc_gt Φ ⟨hΦ_sm, hΦ_nn, hΦ_supp, hΦ_ge0, hΦ_gt0, hΦ_pos⟩
    let R_lo : Set X := H_A \ {y : X | 0 < Φ y}
    have hR_comp : IsCompact R_lo := hH_comp.diff (isOpen_lt continuous_const hΦ_sm.continuous)
    have hR_lt : ∀ y ∈ R_lo, τ₀ y < c_star := fun y ⟨hyH, hy_npos⟩ ↦
      not_le.mp fun hge ↦ hy_npos (hΦ_pos y hyH hge)
    by_cases hR_ne : R_lo.Nonempty
    · obtain ⟨y_max, hy_mem, hy_max⟩ :=
        hR_comp.exists_isMaxOn hR_ne hτ₀.isTimeFunction.continuous.continuousOn
      have hmax_lt : τ₀ y_max < c_star := hR_lt y_max hy_mem
      let c₀ : ℝ := max a_mid ((τ₀ y_max + c_star) / 2)
      have hc₀_lt : c₀ < c_star := max_lt hc_gt (by linarith)
      have hc₀_good : c₀ ∈ Good := ⟨⟨le_max_left _ _, hc₀_lt.le.trans hc_le_top1⟩, Φ,
        hΦ_sm, hΦ_nn, hΦ_supp, hΦ_ge0, hΦ_gt0, fun y hyH hge ↦ by
          by_contra hnpos
          have hle : τ₀ y ≤ τ₀ y_max := hy_max ⟨hyH, hnpos⟩
          have hmid_le : (τ₀ y_max + c_star) / 2 ≤ c₀ := le_max_right _ _
          linarith⟩
      exact not_lt.mpr (csInf_le hGood_bdd hc₀_good) hc₀_lt
    · have hamid_good : a_mid ∈ Good := ⟨⟨le_rfl, hc_gt.le.trans hc_le_top1⟩, Φ,
        hΦ_sm, hΦ_nn, hΦ_supp, hΦ_ge0, hΦ_gt0, fun y hyH _ ↦ by
          by_contra hnpos; exact hR_ne ⟨y, hyH, hnpos⟩⟩
      exact not_lt.mpr (csInf_le hGood_bdd hamid_good) hc_gt
  have hc_eq_mid : c_star = a_mid := by
    by_contra hne_mid
    have hc_gt_mid : a_mid < c_star := lt_of_le_of_ne hc_ge_mid (Ne.symm hne_mid)
    let S_star : Set X := H_A ∩ {y : X | τ₀ y = c_star}
    have hS_comp : IsCompact S_star :=
      hH_comp.inter_right (isClosed_eq hτ₀.isTimeFunction.continuous continuous_const)
    by_cases hS_ne : S_star.Nonempty
    · classical
      have hloc : ∀ z : S_star, ∃ (φ : X → ℝ) (K_s K_b : Set X) (η : ℝ),
          0 < η ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ φ ∧
          IsCompact K_s ∧ K_s ⊆ U_env ∧ (∀ y ∉ K_s, φ y = 0) ∧
          IsCompact K_b ∧ (∀ y ∈ K_b, ChronoLt τ_w z.1 y) ∧
          (∀ y ∈ K_b, c_star + η ≤ τ₀ y) ∧
          (∀ y, 0 ≤ φ y) ∧ 0 < φ z.1 ∧
          (∀ y ∉ K_b, ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
            0 ≤ mvfderiv I φ y v) ∧
          (∀ y ∉ K_b, 0 < φ y → ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
            0 < mvfderiv I φ y v) := fun ⟨z, hzS⟩ ↦ by
        have hz_env : z ∈ U_env := ⟨⟨z, hzS.1, by simp⟩, halo.trans_le (hH_ge_bot z hzS.1)⟩
        obtain ⟨φ, K_s, K_b, hφ_sm, hKs_c, hKs_U, hφ_out, hKb_c, hKb_ch,
            hφ_nn, hφ_z, hφ_ge0, hφ_gt0⟩ :=
          exists_local_future_hup hg_w hdom hquad z hU_env_open hz_env
        have hKb_gt : ∀ y ∈ K_b, c_star < τ₀ y := fun y hy ↦ by
          rw [← hzS.2]
          refine hτ₀.isTimeFunction.lt_of_lipCausalLe_ne (hKb_ch y hy).lipCausalLe fun hEq ↦ ?_
          obtain ⟨γ, a, b, hγ, ha, hb⟩ := (chronoLt_iff _ _ _).mp (hKb_ch y hy)
          exact (isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve τ_w).mp hcausal_w
            γ a b hγ.isFutureCausalCurveOn.isLipFutureCausalCurveOn (ha.trans (hEq.trans hb.symm))
        obtain ⟨η, hη_pos, hKb_ge⟩ : ∃ η > 0, ∀ y ∈ K_b, c_star + η ≤ τ₀ y := by
          by_cases hKb_ne : K_b.Nonempty
          · obtain ⟨y₀, hy₀, hmin⟩ :=
              hKb_c.exists_isMinOn hKb_ne hτ₀.isTimeFunction.continuous.continuousOn
            refine ⟨(τ₀ y₀ - c_star) / 2, by linarith [hKb_gt y₀ hy₀], fun y hy ↦ ?_⟩
            have hle_min : τ₀ y₀ ≤ τ₀ y := hmin hy
            linarith [hKb_gt y₀ hy₀, hle_min]
          · exact ⟨1, one_pos, fun y hy ↦ (hKb_ne ⟨y, hy⟩).elim⟩
        exact ⟨φ, K_s, K_b, η, hη_pos, hφ_sm, hKs_c, hKs_U, hφ_out, hKb_c, hKb_ch, hKb_ge,
          hφ_nn, hφ_z, hφ_ge0, hφ_gt0⟩
      choose φ K_s K_b η hη_pos hφ_sm hKs_c hKs_U hφ_out hKb_c hKb_ch hKb_ge
        hφ_nn hφ_z hφ_ge0 hφ_gt0 using hloc
      obtain ⟨F, hS_sub_F⟩ := hS_comp.elim_finite_subcover
        (fun i : S_star ↦ {y : X | 0 < φ i y})
        (fun i ↦ isOpen_lt continuous_const (hφ_sm i).continuous)
        (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hφ_z ⟨x, hx⟩⟩)
      have hF_ne : F.Nonempty := by
        obtain ⟨z₀, hz₀⟩ := hS_ne
        obtain ⟨i, hi, -⟩ := mem_iUnion₂.mp (hS_sub_F hz₀)
        exact ⟨i, hi⟩
      let η_min : ℝ := F.inf' hF_ne η
      have hη_min_pos : 0 < η_min := (Finset.lt_inf'_iff hF_ne).mpr fun i _ ↦ hη_pos i
      let U_open : Set X := ⋃ i ∈ F, {y : X | 0 < φ i y}
      have hU_open : IsOpen U_open :=
        isOpen_biUnion fun i _ ↦ isOpen_lt continuous_const (hφ_sm i).continuous
      let R_rem : Set X := (H_A ∩ {y : X | c_star ≤ τ₀ y}) \ U_open
      have hR_rem_comp : IsCompact R_rem :=
        (hH_comp.inter_right (isClosed_le continuous_const hτ₀.isTimeFunction.continuous)).diff
          hU_open
      have hR_rem_gt : ∀ y ∈ R_rem, c_star < τ₀ y := fun y ⟨⟨hyH, hge⟩, hy_notU⟩ ↦
        lt_of_le_of_ne hge fun hEq ↦ hy_notU (hS_sub_F ⟨hyH, hEq.symm⟩)
      obtain ⟨m_rem, hm_rem_gt, hm_rem_le⟩ : ∃ m_rem > c_star, ∀ y ∈ R_rem, m_rem ≤ τ₀ y := by
        by_cases hne_rem : R_rem.Nonempty
        · obtain ⟨y₀, hy₀, hmin⟩ :=
            hR_rem_comp.exists_isMinOn hne_rem hτ₀.isTimeFunction.continuous.continuousOn
          exact ⟨τ₀ y₀, hR_rem_gt y₀ hy₀, fun y hy ↦ hmin hy⟩
        · exact ⟨c_star + 1, by linarith, fun y hy ↦ (hne_rem ⟨y, hy⟩).elim⟩
      obtain ⟨c', ⟨-, Φ', hΦ'_sm, hΦ'_nn, ⟨K_s', hKs'_c, hKs'_U, hΦ'_out⟩,
          hΦ'_ge0, hΦ'_gt0, hΦ'_pos⟩, hc'_lt⟩ :=
        (csInf_lt_iff hGood_bdd ⟨a_top + 1, htop_good⟩).mp
          (lt_min (by linarith : c_star < c_star + η_min) hm_rem_gt)
      let φ_sum : X → ℝ := fun y ↦ ∑ i ∈ F, φ i y
      have hφsum_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ_sum := contMDiff_finset_sum F fun i _ ↦ hφ_sm i
      let K_bad_sum : Set X := (⋃ i ∈ F, K_b i) ∩ {y : X | τ₀ y ≤ a_top}
      have hKbad_comp : IsCompact K_bad_sum :=
        (F.isCompact_biUnion fun i _ ↦ hKb_c i).inter_right
          (isClosed_le hτ₀.isTimeFunction.continuous continuous_const)
      have hΦ'_on_bad : ∀ y ∈ K_bad_sum, ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
          0 < mvfderiv I Φ' y v := by
        intro y ⟨hy_bi, hy_le⟩ v hv
        obtain ⟨i, hiF, hyKb⟩ := mem_iUnion₂.mp hy_bi
        obtain ⟨⟨x₀, hx₀A, hx₀i⟩, -⟩ := i.2.1
        have hyH : y ∈ H_A := ⟨⟨x₀, hx₀A, hx₀i.trans (hKb_ch i y hyKb).lipCausalLe⟩, hy_le⟩
        have hc'_le_y : c' ≤ τ₀ y := by
          linarith [hc'_lt.trans_le (min_le_left _ _), Finset.inf'_le η hiF, hKb_ge i y hyKb]
        exact hΦ'_gt0 y hy_le (hΦ'_pos y hyH hc'_le_y) v hv
      obtain ⟨C, hC_pos, hC_dom⟩ :=
        exists_const_dom_mvfderiv_on_compact hg hΦ'_sm hφsum_sm hKbad_comp hΦ'_on_bad
      let Φ_new : X → ℝ := fun y ↦ C * Φ' y + φ_sum y
      have hΦ_new_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ Φ_new :=
        (contMDiff_const.mul hΦ'_sm).add hφsum_sm
      have hmv_new : ∀ (y : X) (v : TangentSpace I y),
          mvfderiv I Φ_new y v = C * mvfderiv I Φ' y v + mvfderiv I φ_sum y v := fun y v ↦ by
        have hfn : Φ_new = C • Φ' + φ_sum := by ext x; simp [Φ_new, smul_eq_mul]
        have hCΦ_md : MDifferentiableAt I 𝓘(ℝ, ℝ) (C • Φ') y :=
          ((contMDiff_const (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞)).smul hΦ'_sm).mdifferentiableAt
            (by simp)
        rw [hfn, mvfderiv_add hCΦ_md (hφsum_sm.mdifferentiableAt (by simp)),
          mvfderiv_const_smul_field Φ' y C, add_apply, smul_apply, smul_eq_mul]
      refine hlower hc_gt_mid Φ_new ⟨hΦ_new_sm,
        fun y ↦ add_nonneg (mul_nonneg hC_pos.le (hΦ'_nn y))
          (Finset.sum_nonneg fun i _ ↦ hφ_nn i y),
        ⟨K_s' ∪ ⋃ i ∈ F, K_s i,
          hKs'_c.union (F.isCompact_biUnion fun i _ ↦ hKs_c i),
          union_subset hKs'_U (iUnion₂_subset fun i _ ↦ hKs_U i),
          fun y hy ↦ by
            have hy1 : y ∉ K_s' := fun h ↦ hy (Or.inl h)
            have hy2 : ∀ i ∈ F, φ i y = 0 := fun i hi ↦
              hφ_out i y fun h ↦ hy (Or.inr (mem_iUnion₂.mpr ⟨i, hi, h⟩))
            simp [Φ_new, φ_sum, hΦ'_out y hy1, Finset.sum_eq_zero hy2]⟩,
        fun y hy_top v hv ↦ ?_,
        fun y hy_top hy_pos v hv ↦ ?_,
        fun y hyH hge ↦ ?_⟩
      · rw [hmv_new]
        by_cases hy_bad : y ∈ ⋃ i ∈ F, K_b i
        · exact (hC_dom y ⟨hy_bad, hy_top⟩ v hv).le
        · rw [mvfderiv_finset_sum F (fun i _ ↦ hφ_sm i) v]
          refine add_nonneg (mul_nonneg hC_pos.le (hΦ'_ge0 y hy_top v hv))
            (Finset.sum_nonneg fun i hi ↦ hφ_ge0 i y
              (fun hk ↦ hy_bad (mem_iUnion₂.mpr ⟨i, hi, hk⟩)) v hv)
      · rw [hmv_new]
        by_cases hy_bad : y ∈ ⋃ i ∈ F, K_b i
        · exact hC_dom y ⟨hy_bad, hy_top⟩ v hv
        · rw [mvfderiv_finset_sum F (fun i _ ↦ hφ_sm i) v]
          have hsum_nn : 0 ≤ ∑ i ∈ F, mvfderiv I (φ i) y v :=
            Finset.sum_nonneg fun i hi ↦
              hφ_ge0 i y (fun hk ↦ hy_bad (mem_iUnion₂.mpr ⟨i, hi, hk⟩)) v hv
          by_cases hΦ'_y : 0 < Φ' y
          · exact add_pos_of_pos_of_nonneg
              (mul_pos hC_pos (hΦ'_gt0 y hy_top hΦ'_y v hv)) hsum_nn
          · have hΦ'0 : Φ' y = 0 := le_antisymm (not_lt.mp hΦ'_y) (hΦ'_nn y)
            have hφsum_pos : 0 < φ_sum y := by
              dsimp only [Φ_new] at hy_pos
              rw [hΦ'0, mul_zero, zero_add] at hy_pos
              exact hy_pos
            obtain ⟨i₀, hi₀F, hi₀_pos⟩ : ∃ i₀ ∈ F, 0 < φ i₀ y := by
              by_contra hall
              have h0 : φ_sum y = 0 := Finset.sum_eq_zero fun i hi ↦
                le_antisymm (not_lt.mp fun hp ↦ hall ⟨i, hi, hp⟩) (hφ_nn i y)
              linarith
            have hi₀_d : 0 < mvfderiv I (φ i₀) y v :=
              hφ_gt0 i₀ y (fun hk ↦ hy_bad (mem_iUnion₂.mpr ⟨i₀, hi₀F, hk⟩)) hi₀_pos v hv
            have hsum_pos : 0 < ∑ i ∈ F, mvfderiv I (φ i) y v :=
              lt_of_lt_of_le hi₀_d (Finset.single_le_sum
                (fun i hi ↦ hφ_ge0 i y (fun hk ↦ hy_bad (mem_iUnion₂.mpr ⟨i, hi, hk⟩)) v hv)
                hi₀F)
            exact add_pos_of_nonneg_of_pos
              (mul_nonneg hC_pos.le (hΦ'_ge0 y hy_top v hv)) hsum_pos
      · by_cases hyU : y ∈ U_open
        · obtain ⟨i₀, hi₀F, hi₀_pos⟩ := mem_iUnion₂.mp hyU
          have hsum_pos : 0 < φ_sum y :=
            lt_of_lt_of_le hi₀_pos (Finset.single_le_sum (fun i _ ↦ hφ_nn i y) hi₀F)
          exact add_pos_of_nonneg_of_pos (mul_nonneg hC_pos.le (hΦ'_nn y)) hsum_pos
        · have hc'_le : c' ≤ τ₀ y :=
            (hc'_lt.trans_le (min_le_right _ _)).le.trans (hm_rem_le y ⟨⟨hyH, hge⟩, hyU⟩)
          exact add_pos_of_pos_of_nonneg
            (mul_pos hC_pos (hΦ'_pos y hyH hc'_le))
            (Finset.sum_nonneg fun i _ ↦ hφ_nn i y)
    · let R_hi : Set X := H_A ∩ {y : X | c_star ≤ τ₀ y}
      have hR_hi_comp : IsCompact R_hi :=
        hH_comp.inter_right (isClosed_le continuous_const hτ₀.isTimeFunction.continuous)
      have hR_hi_gt : ∀ y ∈ R_hi, c_star < τ₀ y := fun y ⟨hyH, hge⟩ ↦
        lt_of_le_of_ne hge fun hEq ↦ hS_ne ⟨y, hyH, hEq.symm⟩
      obtain ⟨m_hi, hm_hi_gt, hm_hi_le⟩ : ∃ m_hi > c_star, ∀ y ∈ R_hi, m_hi ≤ τ₀ y := by
        by_cases hne_hi : R_hi.Nonempty
        · obtain ⟨y₀, hy₀, hmin⟩ :=
            hR_hi_comp.exists_isMinOn hne_hi hτ₀.isTimeFunction.continuous.continuousOn
          exact ⟨τ₀ y₀, hR_hi_gt y₀ hy₀, fun y hy ↦ hmin hy⟩
        · exact ⟨c_star + 1, by linarith, fun y hy ↦ (hne_hi ⟨y, hy⟩).elim⟩
      obtain ⟨c', ⟨-, Φ', hΦ'_sm, hΦ'_nn, hΦ'_supp, hΦ'_ge0, hΦ'_gt0, hΦ'_pos⟩, hc'_lt⟩ :=
        (csInf_lt_iff hGood_bdd ⟨a_top + 1, htop_good⟩).mp hm_hi_gt
      exact hlower hc_gt_mid Φ' ⟨hΦ'_sm, hΦ'_nn, hΦ'_supp, hΦ'_ge0, hΦ'_gt0,
        fun y hyH hge ↦ hΦ'_pos y hyH (hc'_lt.le.trans (hm_hi_le y ⟨hyH, hge⟩))⟩
  obtain ⟨c_fin, ⟨-, Ψ, hΨ_sm, hΨ_nn, ⟨K_s, -, hKs_U, hΨ_out⟩, hΨ_ge0, hΨ_gt0, hΨ_pos⟩,
      hc_fin_lt⟩ :=
    (csInf_lt_iff hGood_bdd ⟨a_top + 1, htop_good⟩).mp (hc_eq_mid ▸ hamid_lt)
  refine ⟨Ψ, hΨ_sm, hΨ_nn, fun y hne ↦ hKs_U (not_not.mp (mt (hΨ_out y) hne)),
    fun y hyA ↦ hΨ_pos y ⟨⟨y, hyA, .refl τ_w y⟩, (hA_sub hyA).2⟩
      (hc_fin_lt.le.trans (hA_sub hyA).1),
    hΨ_ge0, hΨ_gt0⟩

/-- **Half-slab smooth causal bump**: for each `k : ℤ`, locally finite summation of compact-slab
hup functions across a compact exhaustion plus a smooth `Bool` partition-of-unity tail yields a
smooth nonnegative function `Ψ_minus` vanishing below `k - 1 / 2`, strictly positive on `{k ≤ τ₀}`,
and strictly increasing along future `g`-causal vectors on `{k ≤ τ₀ ≤ k + 2}` (nondecreasing on
`{τ₀ ≤ k + 2}`). -/
private theorem exists_half_slab_function
    [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g g_w : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {τ_w : TimeOrientation g_w}
    (hgh_w : IsLipGloballyHyperbolic n g_w τ_w)
    (hdom : ∀ (y : X) (v : TangentSpace I y),
      IsFutureCausalVector τ y v → IsFutureTimelikeVector τ_w y v)
    (hquad : ∀ x : X, ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I x,
      g_w x v v ≤ g x v v - κ * (-g_w x (τ_w x) (τ_w x))⁻¹ * (g_w x (τ_w x) v) ^ 2)
    {τ₀ : X → ℝ} (hτ₀ : IsCauchyTimeFunction τ_w τ₀) (k : ℤ) :
    ∃ Ψ_minus : X → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ Ψ_minus ∧ (∀ y, 0 ≤ Ψ_minus y) ∧
      (∀ y, τ₀ y < (k : ℝ) - 1 / 2 → Ψ_minus y = 0) ∧
      (∀ y, (k : ℝ) ≤ τ₀ y → 0 < Ψ_minus y) ∧
      (∀ y, τ₀ y ≤ (k : ℝ) + 2 → ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
        0 ≤ mvfderiv I Ψ_minus y v) ∧
      (∀ y, (k : ℝ) ≤ τ₀ y → τ₀ y ≤ (k : ℝ) + 2 →
        ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
          0 < mvfderiv I Ψ_minus y v) := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  have : SigmaCompactSpace X := inferInstance
  obtain ⟨g_R, hprop, -⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hK_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → K a ⊆ K b := fun {a b} hab ↦
    Nat.le_induction Subset.rfl
      (fun r _ ih ↦ ih.trans ((K.subset_interior_succ r).trans interior_subset)) b hab
  let slab : Set X := {y : X | (k : ℝ) ≤ τ₀ y ∧ τ₀ y ≤ (k : ℝ) + 3}
  have hslab_cl : IsClosed slab :=
    (isClosed_le continuous_const hτ₀.isTimeFunction.continuous).inter
      (isClosed_le hτ₀.isTimeFunction.continuous continuous_const)
  let A : ℕ → Set X := fun m ↦
    match m with
    | 0 => K 0 ∩ slab
    | r + 1 => (K (r + 1) \ interior (K r)) ∩ slab
  have hA_comp : ∀ m, IsCompact (A m) := fun m ↦ by
    cases m with
    | zero => exact (K.isCompact 0).inter_right hslab_cl
    | succ r => exact ((K.isCompact (r + 1)).diff isOpen_interior).inter_right hslab_cl
  have hA_sub : ∀ m, A m ⊆ {y : X | (k : ℝ) ≤ τ₀ y ∧ τ₀ y ≤ (k : ℝ) + 4} := fun m y hy ↦ by
    cases m <;> exact ⟨hy.2.1, by linarith [hy.2.2]⟩
  choose Ψ hΨ_sm hΨ_nn hΨ_supp hΨ_pos hΨ_ge0 hΨ_gt0 using fun m : ℕ ↦
    exists_compact_slab_hup hg hgh_w hdom hquad hτ₀ g_R
      (a_lo := (k : ℝ) - 1 / 2) (a_bot := (k : ℝ)) (a_top := (k : ℝ) + 4)
      (by linarith) (by linarith) (hA_comp m) (hA_sub m)
  have hlf : ∀ x₀ : X, ∃ (M₁ : ℕ) (V : Set X), IsOpen V ∧ x₀ ∈ V ∧
      ∀ m ≥ M₁, ∀ w ∈ V, Ψ m w = 0 := fun x₀ ↦ by
    let V : Set X :=
      WithMetric.toWithMetric g_R ⁻¹' Metric.ball (WithMetric.toWithMetric g_R x₀) 1
    let B₂ : Set X :=
      WithMetric.ofWithMetric '' Metric.closedBall (WithMetric.toWithMetric g_R x₀) 2
    have hB₂_comp : IsCompact B₂ :=
      (isCompact_closedBall (WithMetric.toWithMetric g_R x₀) 2).image
        WithMetric.continuous_ofWithMetric
    let Q : Set X := {x : X | ∃ z ∈ B₂, LipCausalLe τ_w x z} ∩ {x : X | (k : ℝ) ≤ τ₀ x}
    have hQ_comp : IsCompact Q :=
      isCompact_lipCausalPast_inter_ge_of_isCauchyTimeFunction hgh_w hτ₀ hB₂_comp (k : ℝ)
    obtain ⟨S, hQ_sub_S⟩ := hQ_comp.elim_finite_subcover (fun r : ℕ ↦ interior (K r))
      (fun _ ↦ isOpen_interior)
      (fun x _ ↦ by
        obtain ⟨r, hr⟩ := K.exists_mem x
        exact mem_iUnion.mpr ⟨r + 1, K.subset_interior_succ r hr⟩)
    let M₀ : ℕ := S.sup id
    have hQ_sub_int : Q ⊆ interior (K (M₀ + 1)) := fun x hx ↦ by
      obtain ⟨r, hrS, hxr⟩ := mem_iUnion₂.mp (hQ_sub_S hx)
      exact K.subset_interior_succ M₀ (hK_mono (Finset.le_sup (f := id) hrS) (interior_subset hxr))
    refine ⟨M₀ + 2, V, isOpen_ball.preimage WithMetric.continuous_toWithMetric,
      Metric.mem_ball_self zero_lt_one, fun m hm w hw ↦ ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hr_ge : M₀ + 1 ≤ r := by omega
    by_contra hne
    obtain ⟨⟨z, ⟨⟨x, hxA, hxz⟩, -⟩, hdist_wz⟩, -⟩ := hΨ_supp (r + 1) w hne
    have hdist_wx₀ : dist (WithMetric.toWithMetric g_R w) (WithMetric.toWithMetric g_R x₀) < 1 :=
      Metric.mem_ball.mp hw
    have hz_B₂ : z ∈ B₂ := by
      refine ⟨WithMetric.toWithMetric g_R z, Metric.mem_closedBall.mpr ?_, rfl⟩
      have htri := dist_triangle (WithMetric.toWithMetric g_R z)
        (WithMetric.toWithMetric g_R w) (WithMetric.toWithMetric g_R x₀)
      rw [dist_comm (WithMetric.toWithMetric g_R z) (WithMetric.toWithMetric g_R w)] at htri
      linarith
    have hxQ : x ∈ Q := ⟨⟨z, hz_B₂, hxz⟩, hxA.2.1⟩
    exact hxA.1.2 (interior_mono (hK_mono hr_ge) (hQ_sub_int hxQ))
  let Φ_minus : X → ℝ := fun y ↦ ∑' m : ℕ, Ψ m y
  have hΦ_ev : ∀ x₀ : X, ∃ M₁ : ℕ,
      Φ_minus =ᶠ[𝓝 x₀] (fun w ↦ ∑ m ∈ Finset.range M₁, Ψ m w) ∧
      Φ_minus x₀ = ∑ m ∈ Finset.range M₁, Ψ m x₀ ∧
      (∀ m ≥ M₁, Ψ m x₀ = 0) := fun x₀ ↦ by
    obtain ⟨M₁, V, hV_open, hx₀_V, hzero⟩ := hlf x₀
    have hpt : ∀ w ∈ V, Φ_minus w = ∑ m ∈ Finset.range M₁, Ψ m w := fun w hw ↦
      tsum_eq_sum fun m hm ↦ hzero m (Nat.le_of_not_lt (mt Finset.mem_range.mpr hm)) w hw
    exact ⟨M₁, Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hx₀_V, hpt⟩,
      hpt x₀ hx₀_V, fun m hm ↦ hzero m hm x₀ hx₀_V⟩
  have hΦ_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ Φ_minus := fun x₀ ↦ by
    obtain ⟨M₁, hev, -, -⟩ := hΦ_ev x₀
    exact ((contMDiff_finset_sum (Finset.range M₁)
      fun m _ ↦ hΨ_sm m).contMDiffAt).congr_of_eventuallyEq hev
  have hmem_A : ∀ y : X, (k : ℝ) ≤ τ₀ y → τ₀ y ≤ (k : ℝ) + 3 → ∃ m₀ : ℕ, y ∈ A m₀ :=
    fun y hge hle3 ↦ by
      classical
      let m₀ : ℕ := Nat.find (K.exists_mem y)
      refine ⟨m₀, ?_⟩
      have hm₀_mem : y ∈ K m₀ := Nat.find_spec (K.exists_mem y)
      cases hm₀_eq : m₀ with
      | zero =>
        rw [hm₀_eq] at hm₀_mem
        exact ⟨hm₀_mem, hge, hle3⟩
      | succ r =>
        rw [hm₀_eq] at hm₀_mem
        have hlt_find : r < Nat.find (K.exists_mem y) := by change r < m₀; omega
        have hnot : y ∉ K r := Nat.find_min (K.exists_mem y) hlt_find
        exact ⟨⟨hm₀_mem, fun hi ↦ hnot (interior_subset hi)⟩, hge, hle3⟩
  let U_tail : Bool → Set X := fun b ↦
    if b then {y : X | (k : ℝ) + 2 < τ₀ y} else {y : X | τ₀ y < (k : ℝ) + 3}
  have hU_tail_open : ∀ b, IsOpen (U_tail b) := fun b ↦ by
    cases b
    · exact isOpen_lt hτ₀.isTimeFunction.continuous continuous_const
    · exact isOpen_lt continuous_const hτ₀.isTimeFunction.continuous
  have hU_tail_cov : (univ : Set X) ⊆ ⋃ b, U_tail b := fun y _ ↦ by
    rcases lt_or_ge (τ₀ y) ((k : ℝ) + 3) with hlt | hge
    · exact mem_iUnion.mpr ⟨false, hlt⟩
    · exact mem_iUnion.mpr ⟨true, by change (k : ℝ) + 2 < τ₀ y; linarith⟩
  obtain ⟨ρ, hρ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ U_tail hU_tail_open
      hU_tail_cov
  let Ψ_minus : X → ℝ := fun y ↦ Φ_minus y + ρ true y
  have hρ_true_ev0 : ∀ y : X, τ₀ y ≤ (k : ℝ) + 2 → (ρ true : X → ℝ) =ᶠ[𝓝 y] 0 := fun y hle ↦ by
    have hy_not : y ∉ tsupport (ρ true) := fun h ↦ not_lt.mpr hle (hρ_sub true h)
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(tsupport (ρ true))ᶜ, (isClosed_tsupport (ρ true)).isOpen_compl.mem_nhds hy_not,
        fun z hz ↦ Function.notMem_support.mp fun hs ↦ hz (subset_tsupport _ hs)⟩
  refine ⟨Ψ_minus, hΦ_sm.add (ρ true).contMDiff,
    fun y ↦ ?_, fun y hlt ↦ ?_, fun y hge ↦ ?_, fun y hle v hv ↦ ?_, fun y hge hle v hv ↦ ?_⟩
  · obtain ⟨M₁, -, hval, -⟩ := hΦ_ev y
    dsimp only [Ψ_minus]
    rw [hval]
    exact add_nonneg (Finset.sum_nonneg fun m _ ↦ hΨ_nn m y) (ρ.nonneg true y)
  · have hΦ0 : Φ_minus y = 0 := by
      dsimp only [Φ_minus]
      have hall : ∀ m : ℕ, Ψ m y = 0 := fun m ↦ by
        by_contra hne
        exact not_lt.mpr (hΨ_supp m y hne).2.le hlt
      simp [hall]
    have hρ0 : ρ true y = 0 := (hρ_true_ev0 y (by linarith)).eq_of_nhds
    simp [Ψ_minus, hΦ0, hρ0]
  · rcases le_or_gt (τ₀ y) ((k : ℝ) + 3) with hle3 | hgt3
    · obtain ⟨m₀, hyA⟩ := hmem_A y hge hle3
      have hpos₀ : 0 < Ψ m₀ y := hΨ_pos m₀ y hyA
      obtain ⟨M₁, -, hval, hzero_pt⟩ := hΦ_ev y
      have hm₀_lt : m₀ < M₁ := by
        by_contra hge_M
        exact hpos₀.ne' (hzero_pt m₀ (Nat.le_of_not_lt hge_M))
      dsimp only [Ψ_minus]
      rw [hval]
      exact add_pos_of_pos_of_nonneg
        (lt_of_lt_of_le hpos₀
          (Finset.single_le_sum (fun m _ ↦ hΨ_nn m y) (Finset.mem_range.mpr hm₀_lt)))
        (ρ.nonneg true y)
    · have hy_not_f : y ∉ tsupport (ρ false) := fun h ↦ not_lt.mpr hgt3.le (hρ_sub false h)
      have hρf0 : ρ false y = 0 :=
        Function.notMem_support.mp fun hs ↦ hy_not_f (subset_tsupport _ hs)
      obtain ⟨b, hb_pos⟩ := ρ.exists_pos_of_mem (mem_univ y)
      have hρt_pos : 0 < ρ true y := by
        cases b with
        | false => exact (hb_pos.ne' hρf0).elim
        | true => exact hb_pos
      obtain ⟨M₁, -, hval, -⟩ := hΦ_ev y
      dsimp only [Ψ_minus]
      rw [hval]
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun m _ ↦ hΨ_nn m y) hρt_pos
  · obtain ⟨M₁, hev, -, -⟩ := hΦ_ev y
    have hev_Ψ : Ψ_minus =ᶠ[𝓝 y] (fun w ↦ ∑ m ∈ Finset.range M₁, Ψ m w) :=
      (hev.add (hρ_true_ev0 y hle)).trans (Eventually.of_forall fun _ ↦ add_zero _)
    rw [hev_Ψ.mvfderiv_eq, mvfderiv_finset_sum (Finset.range M₁) (fun m _ ↦ hΨ_sm m) v]
    exact Finset.sum_nonneg fun m _ ↦ hΨ_ge0 m y (by linarith) v hv
  · obtain ⟨M₁, hev, -, hzero_pt⟩ := hΦ_ev y
    have hev_Ψ : Ψ_minus =ᶠ[𝓝 y] (fun w ↦ ∑ m ∈ Finset.range M₁, Ψ m w) :=
      (hev.add (hρ_true_ev0 y hle)).trans (Eventually.of_forall fun _ ↦ add_zero _)
    rw [hev_Ψ.mvfderiv_eq, mvfderiv_finset_sum (Finset.range M₁) (fun m _ ↦ hΨ_sm m) v]
    obtain ⟨m₀, hyA⟩ := hmem_A y hge (by linarith)
    have hpos₀ : 0 < Ψ m₀ y := hΨ_pos m₀ y hyA
    have hm₀_lt : m₀ < M₁ := by
      by_contra hge_M
      exact hpos₀.ne' (hzero_pt m₀ (Nat.le_of_not_lt hge_M))
    exact lt_of_lt_of_le (hΨ_gt0 m₀ y (by linarith) hpos₀ v hv)
      (Finset.single_le_sum (fun m _ ↦ hΨ_ge0 m y (by linarith) v hv)
        (Finset.mem_range.mpr hm₀_lt))

/-- **Smooth slab step function**: pairing `Ψ_minus` at `k` with its time-reversed counterpart
`Ψ_plus` at `-(k + 1)` produces a smooth function `H_k : X → [0, 1]` equal to `0` on
`{τ₀ ≤ k - 1}` and `1` on `{k + 2 ≤ τ₀}`, nondecreasing along all future `g`-causal vectors
everywhere on `X`, and strictly increasing on `{k ≤ τ₀ ≤ k + 1}`. -/
private theorem exists_slab_step_function
    [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g g_w : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {τ_w : TimeOrientation g_w}
    (hgh_w : IsLipGloballyHyperbolic n g_w τ_w)
    (hdom : ∀ (y : X) (v : TangentSpace I y),
      IsFutureCausalVector τ y v → IsFutureTimelikeVector τ_w y v)
    (hquad : ∀ x : X, ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I x,
      g_w x v v ≤ g x v v - κ * (-g_w x (τ_w x) (τ_w x))⁻¹ * (g_w x (τ_w x) v) ^ 2)
    {τ₀ : X → ℝ} (hτ₀ : IsCauchyTimeFunction τ_w τ₀) (k : ℤ) :
    ∃ H_k : X → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ H_k ∧
      (∀ y, 0 ≤ H_k y ∧ H_k y ≤ 1) ∧
      (∀ y, τ₀ y ≤ (k : ℝ) - 1 → H_k y = 0) ∧
      (∀ y, (k : ℝ) + 2 ≤ τ₀ y → H_k y = 1) ∧
      (∀ (y : X) (v : TangentSpace I y), IsFutureCausalVector τ y v → 0 ≤ mvfderiv I H_k y v) ∧
      (∀ y, (k : ℝ) ≤ τ₀ y → τ₀ y ≤ (k : ℝ) + 1 →
        ∀ v : TangentSpace I y, IsFutureCausalVector τ y v → 0 < mvfderiv I H_k y v) := by
  obtain ⟨Ψ_m, hΨm_sm, hΨm_nn, hΨm_zero, hΨm_pos, hΨm_ge0, hΨm_gt0⟩ :=
    exists_half_slab_function hg hgh_w hdom hquad hτ₀ k
  have hdom_rev : ∀ (y : X) (v : TangentSpace I y),
      IsFutureCausalVector (reverseTimeOrientation τ) y v →
      IsFutureTimelikeVector (reverseTimeOrientation τ_w) y v := fun y v hv ↦ by
    rw [isFutureTimelikeVector_reverse_iff]
    exact hdom y (-v) ((isFutureCausalVector_reverse_iff τ y v).mp hv)
  have hquad_rev : ∀ x : X, ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I x,
      g_w x v v ≤ g x v v -
        κ * (-g_w x (reverseTimeOrientation τ_w x) (reverseTimeOrientation τ_w x))⁻¹ *
          (g_w x (reverseTimeOrientation τ_w x) v) ^ 2 := fun x ↦ by
    obtain ⟨κ, hκ, hineq⟩ := hquad x
    refine ⟨κ, hκ, fun v ↦ ?_⟩
    simp only [reverseTimeOrientation_apply, map_neg, neg_apply, neg_neg, neg_sq]
    exact hineq v
  obtain ⟨Ψ_p, hΨp_sm, hΨp_nn, hΨp_zero_raw, hΨp_pos_raw, hΨp_ge0_raw, hΨp_gt0_raw⟩ :=
    exists_half_slab_function hg (isLipGloballyHyperbolic_reverse hgh_w) hdom_rev hquad_rev
      (isCauchyTimeFunction_neg_reverse hτ₀) (-(k + 1))
  have hΨp_zero : ∀ y, (k : ℝ) + 3 / 2 < τ₀ y → Ψ_p y = 0 := fun y hgt ↦
    hΨp_zero_raw y (by push_cast; linarith)
  have hΨp_pos : ∀ y, τ₀ y ≤ (k : ℝ) + 1 → 0 < Ψ_p y := fun y hle ↦
    hΨp_pos_raw y (by push_cast; linarith)
  have hΨp_le0 : ∀ y, (k : ℝ) - 1 ≤ τ₀ y → ∀ v : TangentSpace I y,
      IsFutureCausalVector τ y v → mvfderiv I Ψ_p y v ≤ 0 := fun y hge v hv ↦ by
    have hv_rev : IsFutureCausalVector (reverseTimeOrientation τ) y (-v) := by
      rw [isFutureCausalVector_reverse_iff, neg_neg]; exact hv
    have h1 := hΨp_ge0_raw y (by push_cast; linarith) (-v) hv_rev
    rw [map_neg] at h1
    linarith
  have hΨp_lt0 : ∀ y, (k : ℝ) - 1 ≤ τ₀ y → τ₀ y ≤ (k : ℝ) + 1 →
      ∀ v : TangentSpace I y, IsFutureCausalVector τ y v → mvfderiv I Ψ_p y v < 0 :=
    fun y hge hle v hv ↦ by
      have hv_rev : IsFutureCausalVector (reverseTimeOrientation τ) y (-v) := by
        rw [isFutureCausalVector_reverse_iff, neg_neg]; exact hv
      have h1 := hΨp_gt0_raw y (by push_cast; linarith) (by push_cast; linarith) (-v) hv_rev
      rw [map_neg] at h1
      linarith
  have hsum_pos : ∀ y, 0 < Ψ_m y + Ψ_p y := fun y ↦ by
    rcases le_or_gt (τ₀ y) ((k : ℝ) + 1) with hle1 | hgt1
    · exact add_pos_of_nonneg_of_pos (hΨm_nn y) (hΨp_pos y hle1)
    · exact add_pos_of_pos_of_nonneg (hΨm_pos y (by linarith)) (hΨp_nn y)
  let H_k : X → ℝ := fun y ↦ Ψ_m y * (Ψ_m y + Ψ_p y)⁻¹
  have hHk_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ H_k :=
    hΨm_sm.mul ((hΨm_sm.add hΨp_sm).inv₀ fun y ↦ (hsum_pos y).ne')
  refine ⟨H_k, hHk_sm,
    fun y ↦ ⟨mul_nonneg (hΨm_nn y) (inv_nonneg.mpr (hsum_pos y).le),
      calc Ψ_m y * (Ψ_m y + Ψ_p y)⁻¹
          ≤ (Ψ_m y + Ψ_p y) * (Ψ_m y + Ψ_p y)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith [hΨp_nn y]) (inv_nonneg.mpr (hsum_pos y).le)
        _ = 1 := mul_inv_cancel₀ (hsum_pos y).ne'⟩,
    fun y hle ↦ by simp [H_k, hΨm_zero y (by linarith)],
    fun y hge ↦ by
      dsimp only [H_k]
      rw [hΨp_zero y (by linarith), add_zero]
      exact mul_inv_cancel₀ (hΨm_pos y (by linarith)).ne',
    fun y v hv ↦ ?_,
    fun y hge hle v hv ↦ ?_⟩
  · rcases lt_or_ge (τ₀ y) ((k : ℝ) - 1 / 2) with hlt_lo | hge_lo
    · have hev0 : H_k =ᶠ[𝓝 y] 0 :=
        eventuallyEq_of_mem
          ((isOpen_lt hτ₀.isTimeFunction.continuous continuous_const).mem_nhds hlt_lo)
          fun z hz ↦ by simp [H_k, hΨm_zero z hz]
      rw [hev0.mvfderiv_eq, mvfderiv_zero, zero_apply]
    rcases lt_or_ge ((k : ℝ) + 3 / 2) (τ₀ y) with hgt_hi | hle_hi
    · have hev1 : H_k =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        eventuallyEq_of_mem
          ((isOpen_lt continuous_const hτ₀.isTimeFunction.continuous).mem_nhds hgt_hi)
          fun z hz ↦ by
            have hz' : (k : ℝ) + 3 / 2 < τ₀ z := hz
            dsimp only [H_k]
            rw [hΨp_zero z hz', add_zero]
            exact mul_inv_cancel₀ (hΨm_pos z (by linarith)).ne'
      rw [hev1.mvfderiv_eq, mvfderiv_const, zero_apply]
    · have hquot := mvfderiv_div_add_eq hΨm_sm hΨp_sm hsum_pos y v
      have hrhs_nn : 0 ≤ Ψ_p y * mvfderiv I Ψ_m y v - Ψ_m y * mvfderiv I Ψ_p y v := by
        have h1 : 0 ≤ Ψ_p y * mvfderiv I Ψ_m y v :=
          mul_nonneg (hΨp_nn y) (hΨm_ge0 y (by linarith) v hv)
        have h2 : Ψ_m y * mvfderiv I Ψ_p y v ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hΨm_nn y) (hΨp_le0 y (by linarith) v hv)
        linarith
      exact nonneg_of_mul_nonneg_right (hquot.symm ▸ hrhs_nn) (pow_pos (hsum_pos y) 2)
  · have hquot := mvfderiv_div_add_eq hΨm_sm hΨp_sm hsum_pos y v
    have hrhs_pos : 0 < Ψ_p y * mvfderiv I Ψ_m y v - Ψ_m y * mvfderiv I Ψ_p y v := by
      have h1 : 0 < Ψ_p y * mvfderiv I Ψ_m y v :=
        mul_pos (hΨp_pos y hle) (hΨm_gt0 y hge (by linarith) v hv)
      have h2 : Ψ_m y * mvfderiv I Ψ_p y v < 0 :=
        mul_neg_of_pos_of_neg (hΨm_pos y hge) (hΨp_lt0 y (by linarith) hle v hv)
      linarith
    exact pos_of_mul_pos_right (hquot.symm ▸ hrhs_pos) (pow_pos (hsum_pos y) 2).le

end SlabFunctions

/-! ### 3. Global Smooth Cauchy Temporal Function -/

section GlobalTemporalFunction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **Bernal--Sánchez smooth Cauchy temporal function (Lipschitz globally hyperbolic form)**:
every preconnected Hausdorff second-countable boundaryless smooth manifold `X` equipped with a
Lipschitz globally hyperbolic Lorentzian metric `g` of signature `(n, 1)` and time orientation `τ`
admits a smooth Cauchy temporal function `T : X → ℝ`. -/
theorem exists_isSmoothCauchyTemporalFunction_of_isLipGloballyHyperbolic
    [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) :
    ∃ T : X → ℝ, IsSmoothCauchyTemporalFunction τ T := by
  obtain ⟨hg, -, -⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  obtain ⟨lam, hlam_sm, hlam_pos, hgh_w, hdom⟩ := exists_widenedMetric_isLipGloballyHyperbolic hgh
  set g_w := widenedMetric g τ lam hlam_sm hlam_pos
  set τ_w := widenedTimeOrientation g τ lam hlam_sm hlam_pos
  have hquad := widenedMetric_quad_dom g τ lam hlam_sm hlam_pos
  obtain ⟨τ₀, hτ₀⟩ := exists_isCauchyTimeFunction_of_isLipGloballyHyperbolic hgh_w
  choose H hH_sm hH_bdd hH_zero hH_one hH_ge0 hH_gt0 using fun k : ℤ ↦
    exists_slab_step_function hg hgh_w hdom hquad hτ₀ k
  let T : X → ℝ := fun y ↦
    (∑' m : ℕ, H (m : ℤ) y) + (∑' m : ℕ, (H (-(m + 1 : ℤ)) y - 1))
  -- Locally finite cutoff of `T` on `{|τ₀| < N - 2}` for any `N : ℕ`:
  have hT_fin : ∀ (N : ℕ) (y : X), |τ₀ y| < (N : ℝ) - 2 →
      T y = (∑ m ∈ Finset.range N, H (m : ℤ) y) +
        (∑ m ∈ Finset.range N, (H (-(m + 1 : ℤ)) y - 1)) := fun N y habs ↦ by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
    have hs1 : (∑' m : ℕ, H (m : ℤ) y) = ∑ m ∈ Finset.range N, H (m : ℤ) y :=
      tsum_eq_sum fun m hm ↦ by
        have hm_ge : (N : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.mpr (Nat.le_of_not_lt (mt Finset.mem_range.mpr hm))
        exact hH_zero (m : ℤ) y (by push_cast; linarith)
    have hs2 : (∑' m : ℕ, (H (-(m + 1 : ℤ)) y - 1)) =
        ∑ m ∈ Finset.range N, (H (-(m + 1 : ℤ)) y - 1) :=
      tsum_eq_sum fun m hm ↦ by
        have hm_ge : (N : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.mpr (Nat.le_of_not_lt (mt Finset.mem_range.mpr hm))
        have h1 : H (-(m + 1 : ℤ)) y = 1 :=
          hH_one (-(m + 1 : ℤ)) y (by push_cast; linarith)
        linarith
    dsimp only [T]
    rw [hs1, hs2]
  have hT_ev : ∀ y₀ : X, ∃ N : ℕ, |τ₀ y₀| < (N : ℝ) - 2 ∧
      T =ᶠ[𝓝 y₀] fun y ↦ (∑ m ∈ Finset.range N, H (m : ℤ) y) +
        (∑ m ∈ Finset.range N, (H (-(m + 1 : ℤ)) y - 1)) := fun y₀ ↦ by
    let N : ℕ := Nat.ceil |τ₀ y₀| + 4
    have hy₀_lt : |τ₀ y₀| < (N : ℝ) - 2 := by
      have hceil : |τ₀ y₀| ≤ (Nat.ceil |τ₀ y₀| : ℝ) := Nat.le_ceil |τ₀ y₀|
      dsimp only [N]; push_cast; linarith
    refine ⟨N, hy₀_lt, eventuallyEq_of_mem
      ((isOpen_lt hτ₀.isTimeFunction.continuous.abs continuous_const).mem_nhds hy₀_lt)
      fun y hy ↦ hT_fin N y hy⟩
  have hsub1_sm : ∀ k : ℤ, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ H k y - 1) := fun k ↦
    (hH_sm k).sub contMDiff_const
  have hmv_sub1 : ∀ (k : ℤ) (y : X) (v : TangentSpace I y),
      mvfderiv I (fun x ↦ H k x - 1) y v = mvfderiv I (H k) y v := fun k y v ↦ by
    have hfn : (fun x ↦ H k x - 1) = H k + fun _ ↦ (-1 : ℝ) :=
      funext fun x ↦ sub_eq_add_neg (H k x) 1
    rw [hfn, mvfderiv_add ((hH_sm k).mdifferentiableAt (by simp))
      ((contMDiff_const (n := ∞)).mdifferentiableAt (by simp)), mvfderiv_const,
      add_apply, zero_apply, add_zero]
  have hT_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ T := fun y₀ ↦ by
    obtain ⟨N, -, hev⟩ := hT_ev y₀
    exact (((contMDiff_finset_sum (Finset.range N) fun m _ ↦ hH_sm (m : ℤ)).add
      (contMDiff_finset_sum (Finset.range N) fun m _ ↦ hsub1_sm (-(m + 1 : ℤ)))).contMDiffAt
      ).congr_of_eventuallyEq hev
  have hT_temp : IsTemporalFunction τ T := by
    rw [isTemporalFunction_iff]
    refine ⟨hT_sm, fun y₀ ↦
      isFutureTimelikeVector_neg_lorentzGrad_of_forall_futureCausal_pos hg fun v hv ↦ ?_⟩
    obtain ⟨N, hy₀_lt, hev⟩ := hT_ev y₀
    obtain ⟨hlo_y, hhi_y⟩ := abs_lt.mp hy₀_lt
    have hf1_md : MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun y ↦ ∑ m ∈ Finset.range N, H (m : ℤ) y) y₀ :=
      (contMDiff_finset_sum (Finset.range N) fun m _ ↦ hH_sm (m : ℤ)).mdifferentiableAt (by simp)
    have hf2_md : MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun y ↦ ∑ m ∈ Finset.range N, (H (-(m + 1 : ℤ)) y - 1)) y₀ :=
      (contMDiff_finset_sum (Finset.range N)
        fun m _ ↦ hsub1_sm (-(m + 1 : ℤ))).mdifferentiableAt (by simp)
    rw [hev.mvfderiv_eq,
      show (fun y ↦ (∑ m ∈ Finset.range N, H (m : ℤ) y) +
          (∑ m ∈ Finset.range N, (H (-(m + 1 : ℤ)) y - 1))) =
        (fun y ↦ ∑ m ∈ Finset.range N, H (m : ℤ) y) +
          (fun y ↦ ∑ m ∈ Finset.range N, (H (-(m + 1 : ℤ)) y - 1)) from rfl,
      mvfderiv_add hf1_md hf2_md, add_apply,
      mvfderiv_finset_sum (Finset.range N) (fun m _ ↦ hH_sm (m : ℤ)) v,
      mvfderiv_finset_sum (Finset.range N) (fun m _ ↦ hsub1_sm (-(m + 1 : ℤ))) v]
    have hsum1_nn : 0 ≤ ∑ m ∈ Finset.range N, mvfderiv I (H (m : ℤ)) y₀ v :=
      Finset.sum_nonneg fun m _ ↦ hH_ge0 (m : ℤ) y₀ v hv
    have hsum2_nn : 0 ≤ ∑ m ∈ Finset.range N,
        mvfderiv I (fun x ↦ H (-(m + 1 : ℤ)) x - 1) y₀ v :=
      Finset.sum_nonneg fun m _ ↦ by rw [hmv_sub1]; exact hH_ge0 _ y₀ v hv
    let k₀ : ℤ := ⌊τ₀ y₀⌋
    have hk₀_le : (k₀ : ℝ) ≤ τ₀ y₀ := Int.floor_le (τ₀ y₀)
    have hk₀_ge : τ₀ y₀ ≤ (k₀ : ℝ) + 1 := (Int.lt_floor_add_one (τ₀ y₀)).le
    have hk₀_pos_d : 0 < mvfderiv I (H k₀) y₀ v := hH_gt0 k₀ y₀ hk₀_le hk₀_ge v hv
    rcases le_or_gt 0 k₀ with hk₀_nn | hk₀_neg
    · let m₀ : ℕ := k₀.toNat
      have hm₀_eq : (m₀ : ℤ) = k₀ := Int.toNat_of_nonneg hk₀_nn
      have hm₀_lt : m₀ < N := by
        have hlt_r : (m₀ : ℝ) < (N : ℝ) := by
          have h1 : ((m₀ : ℤ) : ℝ) = (k₀ : ℝ) := by exact_mod_cast hm₀_eq
          push_cast at h1; linarith
        exact_mod_cast hlt_r
      have hd_m₀ : 0 < mvfderiv I (H (m₀ : ℤ)) y₀ v := hm₀_eq.symm ▸ hk₀_pos_d
      exact add_pos_of_pos_of_nonneg
        (lt_of_lt_of_le hd_m₀
          (Finset.single_le_sum (f := fun m : ℕ ↦ mvfderiv I (H (m : ℤ)) y₀ v)
            (fun m _ ↦ hH_ge0 (m : ℤ) y₀ v hv) (Finset.mem_range.mpr hm₀_lt)))
        hsum2_nn
    · let m₀ : ℕ := (-k₀ - 1).toNat
      have hm₀_eq : -((m₀ : ℤ) + 1) = k₀ := by omega
      have hm₀_lt : m₀ < N := by
        have hlt_r : (m₀ : ℝ) < (N : ℝ) := by
          have h1 : -((m₀ : ℝ) + 1) = (k₀ : ℝ) := by exact_mod_cast hm₀_eq
          linarith
        exact_mod_cast hlt_r
      have hd_m₀ : 0 < mvfderiv I (fun x ↦ H (-(m₀ + 1 : ℤ)) x - 1) y₀ v := by
        rw [hmv_sub1]
        have heq_idx : -(m₀ + 1 : ℤ) = k₀ := by omega
        rwa [heq_idx]
      exact add_pos_of_nonneg_of_pos hsum1_nn
        (lt_of_lt_of_le hd_m₀
          (Finset.single_le_sum
            (f := fun m : ℕ ↦ mvfderiv I (fun x ↦ H (-(m + 1 : ℤ)) x - 1) y₀ v)
            (fun m _ ↦ by rw [hmv_sub1]; exact hH_ge0 _ y₀ v hv)
            (Finset.mem_range.mpr hm₀_lt)))
  refine ⟨T, (isSmoothCauchyTemporalFunction_iff τ T).mpr ⟨hT_temp, fun γ hγ ↦ ?_⟩⟩
  obtain ⟨hγ_fc, hγ_top, hγ_bot⟩ :=
    (isInextendibleLipFutureCausalCurve_iff τ γ).mp hγ.isInextendibleLipFutureCausalCurve
  have hγ_w : IsInextendibleLipFutureCausalCurve τ_w γ :=
    (isInextendibleLipFutureCausalCurve_iff τ_w γ).mpr
      ⟨fun a b hab ↦ isLipFutureCausalCurveOn_widened_of_base lam hlam_sm hlam_pos
        (hγ_fc a b hab), hγ_top, hγ_bot⟩
  obtain ⟨hτ₀_top, hτ₀_bot⟩ := (isCauchyTimeFunction_iff_tendsto hτ₀.isTimeFunction).mp hτ₀ γ hγ_w
  have hT_ge : ∀ (M : ℕ) (y : X), (M : ℝ) + 2 ≤ τ₀ y → (M : ℝ) + 1 ≤ T y := fun M y hge ↦ by
    let N_b : ℕ := max (M + 1) (Nat.ceil |τ₀ y| + 4)
    have habs_b : |τ₀ y| < (N_b : ℝ) - 2 := by
      have hceil : |τ₀ y| ≤ (Nat.ceil |τ₀ y| : ℝ) := Nat.le_ceil |τ₀ y|
      have hle_Nb : ((Nat.ceil |τ₀ y| + 4 : ℕ) : ℝ) ≤ (N_b : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      push_cast at hle_Nb; linarith
    rw [hT_fin N_b y habs_b]
    have hs2_0 : ∑ m ∈ Finset.range N_b, (H (-(m + 1 : ℤ)) y - 1) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        rw [hH_one (-(m + 1 : ℤ)) y (by push_cast; linarith), sub_self]
    rw [hs2_0, add_zero]
    have hsub_sum : ∑ m ∈ Finset.range (M + 1), H (m : ℤ) y ≤
        ∑ m ∈ Finset.range N_b, H (m : ℤ) y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
        fun m _ _ ↦ (hH_bdd (m : ℤ) y).1
    have hones : ∑ m ∈ Finset.range (M + 1), H (m : ℤ) y = (M : ℝ) + 1 := by
      have h1 : ∀ m ∈ Finset.range (M + 1), H (m : ℤ) y = 1 := fun m hm ↦ by
        have hm_le : (m : ℝ) ≤ (M : ℝ) :=
          Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        exact hH_one (m : ℤ) y (by push_cast; linarith)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; ring
    linarith
  have hT_le : ∀ (M : ℕ) (y : X), τ₀ y ≤ -((M : ℝ) + 2) → T y ≤ -((M : ℝ) + 1) :=
    fun M y hle ↦ by
      let N_b : ℕ := max (M + 1) (Nat.ceil |τ₀ y| + 4)
      have habs_b : |τ₀ y| < (N_b : ℝ) - 2 := by
        have hceil : |τ₀ y| ≤ (Nat.ceil |τ₀ y| : ℝ) := Nat.le_ceil |τ₀ y|
        have hle_Nb : ((Nat.ceil |τ₀ y| + 4 : ℕ) : ℝ) ≤ (N_b : ℝ) :=
          Nat.cast_le.mpr (le_max_right _ _)
        push_cast at hle_Nb; linarith
      rw [hT_fin N_b y habs_b]
      have hs1_0 : ∑ m ∈ Finset.range N_b, H (m : ℤ) y = 0 :=
        Finset.sum_eq_zero fun m _ ↦ hH_zero (m : ℤ) y (by push_cast; linarith)
      rw [hs1_0, zero_add]
      have hneg_sum : (M : ℝ) + 1 ≤ ∑ m ∈ Finset.range N_b, (1 - H (-(m + 1 : ℤ)) y) := by
        have hsub : ∑ m ∈ Finset.range (M + 1), (1 - H (-(m + 1 : ℤ)) y) ≤
            ∑ m ∈ Finset.range N_b, (1 - H (-(m + 1 : ℤ)) y) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
            fun m _ _ ↦ sub_nonneg.mpr (hH_bdd _ y).2
        have hones : ∑ m ∈ Finset.range (M + 1), (1 - H (-(m + 1 : ℤ)) y) = (M : ℝ) + 1 := by
          have h1 : ∀ m ∈ Finset.range (M + 1), 1 - H (-(m + 1 : ℤ)) y = 1 := fun m hm ↦ by
            have hm_le : (m : ℝ) ≤ (M : ℝ) :=
              Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
            rw [hH_zero (-(m + 1 : ℤ)) y (by push_cast; linarith), sub_zero]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast; ring
        linarith
      have hsum_neg : ∑ m ∈ Finset.range N_b, (H (-(m + 1 : ℤ)) y - 1) =
          -(∑ m ∈ Finset.range N_b, (1 - H (-(m + 1 : ℤ)) y)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      linarith
  refine ⟨tendsto_atTop_atTop.mpr fun B ↦ ?_, tendsto_atBot_atBot.mpr fun B ↦ ?_⟩
  · let M : ℕ := Nat.ceil (max 0 B)
    obtain ⟨s₀, hs₀⟩ := tendsto_atTop_atTop.mp hτ₀_top ((M : ℝ) + 2)
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have hBM : B ≤ (M : ℝ) := (le_max_right 0 B).trans (Nat.le_ceil _)
    have h1 := hT_ge M (γ s) (hs₀ s hs)
    dsimp only [Function.comp_apply]
    linarith
  · let M : ℕ := Nat.ceil (max 0 (-B))
    obtain ⟨s₀, hs₀⟩ := tendsto_atBot_atBot.mp hτ₀_bot (-((M : ℝ) + 2))
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have hBM : -B ≤ (M : ℝ) := (le_max_right 0 (-B)).trans (Nat.le_ceil _)
    have h1 := hT_le M (γ s) (hs₀ s hs)
    dsimp only [Function.comp_apply]
    linarith

/-- **Bernal--Sánchez smooth Cauchy temporal function existence**: every preconnected Hausdorff
second-countable boundaryless smooth manifold `X` equipped with a globally hyperbolic Lorentzian
metric `g` of signature `(n, 1)` and time orientation `τ` admits a smooth Cauchy temporal function
`T : X → ℝ`. -/
theorem exists_isSmoothCauchyTemporalFunction_of_isGloballyHyperbolic
    [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ) :
    ∃ T : X → ℝ, IsSmoothCauchyTemporalFunction τ T :=
  exists_isSmoothCauchyTemporalFunction_of_isLipGloballyHyperbolic
    (isLipGloballyHyperbolic_of_isGloballyHyperbolic hgh)

end GlobalTemporalFunction

/-! ### 4. Non-Vacuity Witness on Minkowski Space -/

section Witness

/-- Non-vacuity witness: `2`-dimensional Minkowski space admits a smooth Cauchy temporal function
constructed by the Bernal--Sánchez locally finite slab-smoothing assembly. -/
theorem temporalSmoothing_minkowski2_witness :
    ∃ T : ℝ × ℝ → ℝ, IsSmoothCauchyTemporalFunction minkowskiTimeOrientation2 T :=
  exists_isSmoothCauchyTemporalFunction_of_isLipGloballyHyperbolic
    minkowski2_isLipGloballyHyperbolic

end Witness

end Lorentzian

end
