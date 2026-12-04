module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Complex.LeviForm

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.Pompeiu.Parameter
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Exact-Support `∂̄`-Resolution on the Closed Complex Upper Half-Space

Geometry of the complex upper half-space `{z ∈ ℂ^n | 0 < Im z_{n-1}}`, its Levi-flatness and
pseudoconvexity, exact-support compactly supported `∂̄`-resolution on its closure
`{z ∈ ℂ^n | 0 ≤ Im z_{n-1}}` for Dolbeault `(0, q + 1)`-forms (and `(p, q + 1)`-forms) in the
sharp degree range `q + 1 ≤ n - 1`, and the top-degree integral obstruction at `q = n`.

## Main declarations

* **Half-space geometry & pseudoconvexity**: `Complex.complexUpperHalfSpace`,
  `Complex.complexClosedUpperHalfSpace`, `Complex.complexHalfSpaceBoundary`,
  `Complex.complexLowerHalfSpace`, `Complex.closure_complexUpperHalfSpace`,
  `Complex.interior_closure_complexUpperHalfSpace`, `Complex.frontier_complexUpperHalfSpace`,
  `Complex.compl_complexClosedUpperHalfSpace`, `Complex.convex_complexUpperHalfSpace`,
  `Complex.convex_complexClosedUpperHalfSpace`, `Complex.convex_complexLowerHalfSpace`,
  `Complex.not_isBounded_complexUpperHalfSpace`, `Complex.not_isBounded_complexLowerHalfSpace`,
  `Complex.leviForm_im_last_eq_zero`,
  `Complex.hasSmoothStrictlyPshExhaustion_complexUpperHalfSpace`,
  `Complex.isPseudoconvex_complexUpperHalfSpace`.
* **Exact-support `∂̄`-resolution**: `Complex.exists_closedHalfSpace_dbar_eq`,
  `Complex.exists_closedHalfSpace_biDbar_eq`.
* **Top-degree obstruction**: `Complex.topOrderEmb`, `Complex.dbar_top_eq_zero`,
  `Complex.integral_dbar_eq_zero_of_hasCompactSupport`,
  `Complex.integral_dbar_top_eq_zero_of_hasCompactSupport`,
  `Complex.exists_closedHalfSpace_dbar_closed_top_not_exact`.
-/

@[expose] public section

open Bornology Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Topology

namespace Complex

/-! ### Complex Upper Half-Space Geometry and Pseudoconvexity -/

section HalfSpaceGeometry

private noncomputable def imLastCLM (n : ℕ) (hn : 1 ≤ n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).restrictScalars ℝ)

/-- The open **complex upper half-space** `{z ∈ ℂ^n | 0 < Im z_{n-1}}` in
`EuclideanSpace ℂ (Fin n)` for `1 ≤ n`. -/
def complexUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) : Opens (EuclideanSpace ℂ (Fin n)) :=
  ⟨{z | 0 < (z.ofLp ⟨n - 1, by omega⟩).im},
    isOpen_lt continuous_const
      (Complex.continuous_im.comp
        (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous)⟩

/-- Explicit unfolding of `Complex.complexUpperHalfSpace`. -/
theorem complexUpperHalfSpace_def (n : ℕ) (hn : 1 ≤ n) :
    (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) =
      {z | 0 < (z.ofLp ⟨n - 1, by omega⟩).im} := rfl

/-- Membership characterization for `Complex.complexUpperHalfSpace`. -/
@[simp, grind =]
theorem mem_complexUpperHalfSpace_iff {n : ℕ} (hn : 1 ≤ n) {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ complexUpperHalfSpace n hn ↔ 0 < (z.ofLp ⟨n - 1, by omega⟩).im := Iff.rfl

/-- The **closed complex upper half-space** `{z ∈ ℂ^n | 0 ≤ Im z_{n-1}}` in
`EuclideanSpace ℂ (Fin n)` for `1 ≤ n`. -/
def complexClosedUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | 0 ≤ (z.ofLp ⟨n - 1, by omega⟩).im}

/-- Explicit unfolding of `Complex.complexClosedUpperHalfSpace`. -/
theorem complexClosedUpperHalfSpace_def (n : ℕ) (hn : 1 ≤ n) :
    complexClosedUpperHalfSpace n hn = {z | 0 ≤ (z.ofLp ⟨n - 1, by omega⟩).im} := rfl

/-- Membership characterization for `Complex.complexClosedUpperHalfSpace`. -/
@[simp, grind =]
theorem mem_complexClosedUpperHalfSpace_iff {n : ℕ} (hn : 1 ≤ n)
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ complexClosedUpperHalfSpace n hn ↔ 0 ≤ (z.ofLp ⟨n - 1, by omega⟩).im := Iff.rfl

/-- The **boundary hyperplane** `{z ∈ ℂ^n | Im z_{n-1} = 0}` of the complex upper half-space in
`EuclideanSpace ℂ (Fin n)` for `1 ≤ n`. -/
def complexHalfSpaceBoundary (n : ℕ) (hn : 1 ≤ n) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | (z.ofLp ⟨n - 1, by omega⟩).im = 0}

/-- Explicit unfolding of `Complex.complexHalfSpaceBoundary`. -/
theorem complexHalfSpaceBoundary_def (n : ℕ) (hn : 1 ≤ n) :
    complexHalfSpaceBoundary n hn = {z | (z.ofLp ⟨n - 1, by omega⟩).im = 0} := rfl

/-- Membership characterization for `Complex.complexHalfSpaceBoundary`. -/
@[simp, grind =]
theorem mem_complexHalfSpaceBoundary_iff {n : ℕ} (hn : 1 ≤ n) {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ complexHalfSpaceBoundary n hn ↔ (z.ofLp ⟨n - 1, by omega⟩).im = 0 := Iff.rfl

/-- The open **complex lower half-space** `{z ∈ ℂ^n | Im z_{n-1} < 0}` in
`EuclideanSpace ℂ (Fin n)` for `1 ≤ n`. -/
def complexLowerHalfSpace (n : ℕ) (hn : 1 ≤ n) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | (z.ofLp ⟨n - 1, by omega⟩).im < 0}

/-- Explicit unfolding of `Complex.complexLowerHalfSpace`. -/
theorem complexLowerHalfSpace_def (n : ℕ) (hn : 1 ≤ n) :
    complexLowerHalfSpace n hn = {z | (z.ofLp ⟨n - 1, by omega⟩).im < 0} := rfl

/-- Membership characterization for `Complex.complexLowerHalfSpace`. -/
@[simp, grind =]
theorem mem_complexLowerHalfSpace_iff {n : ℕ} (hn : 1 ≤ n) {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ complexLowerHalfSpace n hn ↔ (z.ofLp ⟨n - 1, by omega⟩).im < 0 := Iff.rfl

/-- The closed complex upper half-space is closed. -/
theorem isClosed_complexClosedUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    IsClosed (complexClosedUpperHalfSpace n hn) :=
  isClosed_le continuous_const (imLastCLM n hn).continuous

/-- The boundary hyperplane of the complex upper half-space is closed. -/
theorem isClosed_complexHalfSpaceBoundary (n : ℕ) (hn : 1 ≤ n) :
    IsClosed (complexHalfSpaceBoundary n hn) :=
  isClosed_eq (imLastCLM n hn).continuous continuous_const

/-- The complex lower half-space is open. -/
theorem isOpen_complexLowerHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    IsOpen (complexLowerHalfSpace n hn) :=
  isOpen_lt (imLastCLM n hn).continuous continuous_const

/-- The open complex upper half-space is contained in the closed complex upper half-space. -/
theorem complexUpperHalfSpace_subset_closed (n : ℕ) (hn : 1 ≤ n) :
    (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) ⊆
      complexClosedUpperHalfSpace n hn :=
  fun _ hz ↦ (mem_complexUpperHalfSpace_iff hn).mp hz |>.le

/-- The complement of the closed complex upper half-space is the open complex lower half-space. -/
theorem compl_complexClosedUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    (complexClosedUpperHalfSpace n hn)ᶜ = complexLowerHalfSpace n hn := by
  ext z; simp [not_le]

/-- The closure of the open complex upper half-space is the closed complex upper half-space. -/
theorem closure_complexUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    closure (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) =
      complexClosedUpperHalfSpace n hn := by
  refine Subset.antisymm
    (closure_minimal (complexUpperHalfSpace_subset_closed n hn)
      (isClosed_complexClosedUpperHalfSpace n hn))
    fun z hz ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let k : Fin n := ⟨n - 1, by omega⟩
  refine ⟨z + EuclideanSpace.single k (((ε / 2 : ℝ) : ℂ) * I), ?_, ?_⟩
  · change 0 < ((z + EuclideanSpace.single k (((ε / 2 : ℝ) : ℂ) * I)).ofLp k).im
    have hz0 : 0 ≤ (z.ofLp k).im := hz
    simp only [PiLp.add_apply, PiLp.single_apply, ↓reduceIte, add_im, mul_im, ofReal_re,
      I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    simpa [abs_of_pos hε] using half_lt_self hε

/-- The complex upper half-space is a regular open set: `interior (closure H₊) = H₊`. -/
theorem interior_closure_complexUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    interior (closure (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n)))) =
      (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) := by
  rw [closure_complexUpperHalfSpace n hn]
  refine Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal (complexUpperHalfSpace_subset_closed n hn)
      (complexUpperHalfSpace n hn).isOpen)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let k : Fin n := ⟨n - 1, by omega⟩
  by_contra hnot
  have hle : (z.ofLp k).im ≤ 0 := not_lt.mp hnot
  have hw : 0 ≤ ((z - EuclideanSpace.single k (((ε / 2 : ℝ) : ℂ) * I)).ofLp k).im :=
    hball (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      simpa [abs_of_pos hε] using half_lt_self hε)
  simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, sub_im, mul_im, ofReal_re,
    I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at hw
  linarith

/-- The topological frontier of the complex upper half-space is the hyperplane
`{z | Im z_{n-1} = 0}`. -/
theorem frontier_complexUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    frontier (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) =
      complexHalfSpaceBoundary n hn := by
  rw [frontier, closure_complexUpperHalfSpace n hn, (complexUpperHalfSpace n hn).isOpen.interior_eq]
  ext z
  simp only [Set.mem_sdiff, mem_complexClosedUpperHalfSpace_iff, SetLike.mem_coe,
    mem_complexUpperHalfSpace_iff, mem_complexHalfSpaceBoundary_iff, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- The open complex upper half-space is `ℝ`-convex. -/
theorem convex_complexUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    Convex ℝ (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) :=
  convex_halfSpace_gt (imLastCLM n hn).isLinear 0

/-- The closed complex upper half-space is `ℝ`-convex. -/
theorem convex_complexClosedUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    Convex ℝ (complexClosedUpperHalfSpace n hn) :=
  convex_halfSpace_ge (imLastCLM n hn).isLinear 0

/-- The open complex lower half-space is `ℝ`-convex. -/
theorem convex_complexLowerHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    Convex ℝ (complexLowerHalfSpace n hn) :=
  convex_halfSpace_lt (imLastCLM n hn).isLinear 0

/-- The complex upper half-space is unbounded. -/
theorem not_isBounded_complexUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    ¬ IsBounded (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) := fun hbdd ↦ by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by positivity
  let z : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨n - 1, by omega⟩ ((R : ℂ) * I)
  have hz_mem : z ∈ (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) := by
    change 0 < (z.ofLp ⟨n - 1, by omega⟩).im; simpa [z] using hR
  have hz_norm : ‖z‖ = R := by simp [z, Real.norm_of_nonneg hR.le]
  linarith [hM z hz_mem, le_max_left M 0]

/-- The complex lower half-space is unbounded. -/
theorem not_isBounded_complexLowerHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    ¬ IsBounded (complexLowerHalfSpace n hn) := fun hbdd ↦ by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by positivity
  let z : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨n - 1, by omega⟩ (-((R : ℂ) * I))
  have hz_mem : z ∈ complexLowerHalfSpace n hn := by
    change (z.ofLp ⟨n - 1, by omega⟩).im < 0; simpa [z] using hR
  have hz_norm : ‖z‖ = R := by simp [z, Real.norm_of_nonneg hR.le]
  linarith [hM z hz_mem, le_max_left M 0]

/-- **Levi-flatness of the defining function `Im z_{n-1}`**: since `Im z_{n-1} = Re (-I * z_{n-1})`
is pluriharmonic, its Levi form vanishes identically on `EuclideanSpace ℂ (Fin n)`. -/
theorem leviForm_im_last_eq_zero {n : ℕ} (hn : 1 ≤ n) (z v w : EuclideanSpace ℂ (Fin n)) :
    TauCeti.leviForm (fun u : EuclideanSpace ℂ (Fin n) ↦
      (u.ofLp ⟨n - 1, by omega⟩).im) z v w = 0 := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := (-I) • EuclideanSpace.proj ⟨n - 1, by omega⟩
  have hfun : (fun u : EuclideanSpace ℂ (Fin n) ↦ (u.ofLp ⟨n - 1, by omega⟩).im) =
      fun u ↦ (L u).re := by ext u; simp [L]
  rw [hfun, TauCeti.leviForm_re_eq_zero L.contDiff.contDiffAt]; rfl

/-- The complex upper half-space admits a smooth strictly plurisubharmonic exhaustion function,
namely `ψ z = -Real.log (Im z_{n-1}) + ‖z‖ ^ 2`. -/
theorem hasSmoothStrictlyPshExhaustion_complexUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    HasSmoothStrictlyPshExhaustion
      (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) := by
  let Ω : Set (EuclideanSpace ℂ (Fin n)) := complexUpperHalfSpace n hn
  let k : Fin n := ⟨n - 1, by omega⟩
  let imLast : EuclideanSpace ℂ (Fin n) → ℝ := imLastCLM n hn
  have him_cd : ContDiff ℝ ∞ imLast := (imLastCLM n hn).contDiff
  let ψ₁ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ -Real.log (imLast z)
  let ψ₂ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ 2
  let ψ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ψ₁ z + ψ₂ z
  have hψ₁_at : ∀ z ∈ Ω, ContDiffAt ℝ ∞ ψ₁ z := fun z hz ↦
    ((him_cd.contDiffAt).log (ne_of_gt hz)).neg
  have hψ₂_cd : ContDiff ℝ ∞ ψ₂ := contDiff_id.norm_sq ℂ
  have hψ_smooth : ContDiffOn ℝ ∞ ψ Ω := fun z hz ↦
    ((hψ₁_at z hz).add hψ₂_cd.contDiffAt).contDiffWithinAt
  refine ⟨(complexUpperHalfSpace n hn).isOpen, ψ, hψ_smooth, fun z hz ↦ ?_, fun c ↦ ?_⟩
  · refine TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ ?_
    have hadd : TauCeti.leviForm ψ z = TauCeti.leviForm ψ₁ z + TauCeti.leviForm ψ₂ z :=
      TauCeti.leviForm_add ((hψ₁_at z hz).of_le (by simp)) ((hψ₂_cd.of_le (by simp)).contDiffAt)
    have hlog_ge : 0 ≤ (TauCeti.leviForm ψ₁ z v v).re := by
      let φ : ℝ → ℝ := fun t ↦ -Real.log t
      have ht : 0 < imLast z := hz
      have hφ₁ : deriv φ =ᶠ[𝓝 (imLast z)] fun t ↦ -(t⁻¹) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with t (ht' : 0 < t)
        exact ((Real.hasDerivAt_log ht'.ne').neg).deriv
      have hφ₂ : 0 ≤ iteratedDeriv 2 φ (imLast z) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hφ₁.deriv_eq,
          (by simpa [Pi.neg_def] using (hasDerivAt_inv ht.ne').neg :
            HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) (imLast z ^ 2)⁻¹ (imLast z)).deriv]
        positivity
      have hφ_cd : ContDiffAt ℝ 2 φ (imLast z) := (contDiffAt_id.log ht.ne').neg
      have him_cd2 : ContDiffAt ℝ 2 imLast z := (him_cd.of_le (by simp)).contDiffAt
      have h0 : TauCeti.leviForm imLast z v v = 0 := leviForm_im_last_eq_zero hn z v v
      simpa [φ, ψ₁, Function.comp_def, h0] using
        TauCeti.le_re_leviForm_scalar_comp_apply_self hφ_cd him_cd2 hφ₂ v
    have hnorm_pos : 0 < (TauCeti.leviForm ψ₂ z v v).re := by
      have hsq : (TauCeti.leviForm ψ₂ z v v).re = ‖v‖ ^ 2 := by
        simp [ψ₂, TauCeti.leviForm_norm_sq, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
      rw [hsq]; exact pow_pos (norm_pos_iff.mpr hv) 2
    rw [hadd]; simp only [LinearMap.add_apply, add_re]; linarith
  · let S : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | ψ z ≤ c}
    have hclosed : IsClosed S := closure_subset_iff_isClosed.mp fun z hz_cl ↦ by
      have hne : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
      have him_ge : Real.exp (-c) ≤ imLast z :=
        ge_of_tendsto (him_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun w (hw : w ∈ S) ↦
            (Real.exp_le_exp.mpr (by linarith [hw.2, sq_nonneg ‖w‖])).trans_eq (Real.exp_log hw.1))
      have hzΩ : z ∈ Ω := (Real.exp_pos (-c)).trans_le him_ge
      exact ⟨hzΩ, le_of_tendsto
        ((hψ_smooth.continuousOn.continuousAt
          ((complexUpperHalfSpace n hn).isOpen.mem_nhds hzΩ)).tendsto.mono_left
            nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ S) ↦ hw.2)⟩
    have hbdd : IsBounded S :=
      (isBounded_closedBall (x := (0 : EuclideanSpace ℂ (Fin n))) (r := max 2 c)).subset
        fun z hz ↦ by
        rw [mem_closedBall_zero_iff]
        have him_le : imLast z ≤ ‖z‖ :=
          (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (PiLp.norm_apply_le z k))
        have hlog_le : Real.log (imLast z) ≤ ‖z‖ - 1 :=
          (Real.log_le_sub_one_of_pos (show 0 < imLast z from hz.1)).trans (by linarith)
        by_cases h2 : ‖z‖ ≤ 2
        · exact h2.trans (le_max_left 2 c)
        · exact (by nlinarith [hz.2, hlog_le] : ‖z‖ ≤ c).trans (le_max_right 2 c)
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The complex upper half-space is pseudoconvex (`Complex.IsPseudoconvex`). -/
theorem isPseudoconvex_complexUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) :
    IsPseudoconvex (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) :=
  (hasSmoothStrictlyPshExhaustion_complexUpperHalfSpace n hn).isPseudoconvex

end HalfSpaceGeometry

/-! ### Exact-Support `∂̄`-Resolution on the Closed Complex Upper Half-Space -/

section HalfSpaceDbarSupport

private def succEmb {m k : ℕ} (J : Fin k ↪o Fin m) : Fin k ↪o Fin (m + 1) :=
  J.trans (OrderEmbedding.ofStrictMono Fin.succ fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)

private lemma succEmb_apply {m k : ℕ} (J : Fin k ↪o Fin m) (r : Fin k) :
    succEmb J r = (J r).succ := rfl

private lemma removeOrderEmb_succEmb {m k : ℕ} (I : Fin (k + 1) ↪o Fin m) (r : Fin (k + 1)) :
    removeOrderEmb (succEmb I) r = succEmb (removeOrderEmb I r) := by ext s; rfl

private def prependZero {m k : ℕ} (J : Fin k ↪o Fin m) : Fin (k + 1) ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 fun r ↦ (J r).succ) fun a b hab ↦ by
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact absurd hab (lt_irrefl 0)
    · simp [Fin.succ_pos]
    · exact absurd hab (not_lt.mpr (Fin.zero_le _))
    · exact Fin.succ_lt_succ_iff.mpr (J.strictMono (Fin.succ_lt_succ_iff.mp hab))

private lemma prependZero_zero {m k : ℕ} (J : Fin k ↪o Fin m) : prependZero J 0 = 0 := rfl

private lemma prependZero_succ {m k : ℕ} (J : Fin k ↪o Fin m) (r : Fin k) :
    prependZero J r.succ = (J r).succ := rfl

private lemma removeOrderEmb_prependZero_zero {m k : ℕ} (J : Fin k ↪o Fin m) :
    removeOrderEmb (prependZero J) 0 = succEmb J := by ext r; rfl

private lemma removeOrderEmb_prependZero_succ {m k : ℕ} (I : Fin (k + 1) ↪o Fin m)
    (r : Fin (k + 1)) :
    removeOrderEmb (prependZero I) r.succ = prependZero (removeOrderEmb I r) := by
  ext s; cases s using Fin.cases with
  | zero => simp [removeOrderEmb_apply, prependZero_zero]
  | succ s' => simp [removeOrderEmb_apply, Fin.succ_succAbove_succ, prependZero_succ]

private def predEmb {m k : ℕ} (J : Fin k ↪o Fin (m + 1)) (h0 : ∀ r, J r ≠ 0) : Fin k ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun r ↦ (J r).pred (h0 r)) fun a b hab ↦ by
    rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact J.strictMono hab

private lemma succEmb_predEmb {m k : ℕ} (J : Fin k ↪o Fin (m + 1)) (h0 : ∀ r, J r ≠ 0) :
    succEmb (predEmb J h0) = J := by
  ext r; change ((J r).pred (h0 r)).succ.val = (J r).val; rw [Fin.succ_pred]

private lemma predEmb_succEmb {m k : ℕ} (J : Fin k ↪o Fin m) (h0 : ∀ r, succEmb J r ≠ 0) :
    predEmb (succEmb J) h0 = J := by ext r; simp [predEmb, succEmb_apply]

private lemma forall_ne_zero_of_zero_ne {m k : ℕ} (J : Fin (k + 1) ↪o Fin (m + 1))
    (h0 : J 0 ≠ 0) (r : Fin (k + 1)) : J r ≠ 0 := fun hr ↦
  h0 (le_antisymm (hr ▸ J.monotone (Fin.zero_le r)) (Fin.zero_le _))

private lemma remove_zero_ne_zero {m k : ℕ} (I : Fin (k + 1) ↪o Fin (m + 1))
    (h0 : I 0 = 0) (r : Fin k) : removeOrderEmb I 0 r ≠ 0 := fun hr ↦ by
  have hlt : I 0 < I r.succ := I.strictMono (Fin.succ_pos r)
  simp only [removeOrderEmb_apply, Fin.succAbove_zero] at hr; omega

private lemma prependZero_pred_remove_zero {m k : ℕ} (I : Fin (k + 1) ↪o Fin (m + 1))
    (h0 : I 0 = 0) :
    prependZero (predEmb (removeOrderEmb I 0) (remove_zero_ne_zero I h0)) = I := by
  ext r; cases r using Fin.cases with
  | zero => exact congrArg Fin.val h0.symm
  | succ r' =>
    have hne : I r'.succ ≠ 0 := remove_zero_ne_zero I h0 r'
    change ((I r'.succ).pred hne).succ.val = (I r'.succ).val; rw [Fin.succ_pred]

private noncomputable def dbarPi {n q : ℕ} (f : (Fin q ↪o Fin n) → (Fin n → ℂ) → ℂ)
    (I : Fin (q + 1) ↪o Fin n) (z : Fin n → ℂ) : ℂ :=
  ∑ r : Fin (q + 1),
    (-1 : ℂ) ^ (r : ℕ) * TauCeti.conjWirtingerDeriv (f (removeOrderEmb I r)) z (Pi.single (I r) 1)

private lemma dbarPi_sub {n q : ℕ} {f g : (Fin q ↪o Fin n) → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ∀ J, DifferentiableAt ℝ (f J) z) (hg : ∀ J, DifferentiableAt ℝ (g J) z)
    (I : Fin (q + 1) ↪o Fin n) :
    dbarPi (fun J y ↦ f J y - g J y) I z = dbarPi f I z - dbarPi g I z := by
  simp only [dbarPi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change _ * TauCeti.conjWirtingerDeriv (f (removeOrderEmb I r) - g (removeOrderEmb I r)) z _ = _
  rw [TauCeti.conjWirtingerDeriv_sub (hf _) (hg _), sub_apply, mul_sub]

private lemma dbarPi_congr_ev {n q : ℕ} {f g : (Fin q ↪o Fin n) → (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (hfg : ∀ J, f J =ᶠ[𝓝 z] g J) (I : Fin (q + 1) ↪o Fin n) :
    dbarPi f I z = dbarPi g I z :=
  Finset.sum_congr rfl fun r _ ↦ by rw [(hfg (removeOrderEmb I r)).conjWirtingerDeriv_eq]

private lemma conjW_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x v : E) :
    TauCeti.conjWirtingerDeriv (0 : E → ℂ) x v = 0 := by
  change TauCeti.conjWirtingerDeriv (fun _ : E ↦ (0 : ℂ)) x v = 0
  rw [(differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]; rfl

private lemma conjW_eq_of_line {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → ℂ} {g : F → ℂ} {x : E} {y : F} {u : E} {v : F}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y)
    (h : ∀ t : ℂ, f (x + t • u) = g (y + t • v)) :
    TauCeti.conjWirtingerDeriv f x u = TauCeti.conjWirtingerDeriv g y v := by
  rw [TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hf,
    TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hg]
  congr 2; exact funext h

private lemma conjW_fst {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {F : P → E → ℂ} {w : P} {z : E}
    (hF : DifferentiableAt ℝ (uncurry F) (w, z)) (v : P) :
    TauCeti.conjWirtingerDeriv (fun p ↦ F p z) w v =
      TauCeti.conjWirtingerDeriv (uncurry F) (w, z) (v, 0) :=
  conjW_eq_of_line
    (hF.comp (f := fun p ↦ (p, z)) w (differentiableAt_id.prodMk (differentiableAt_const z))) hF
    fun t ↦ by simp [Prod.smul_mk]

private lemma conjW_snd {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {F : P → E → ℂ} {w : P} {z : E}
    (hF : DifferentiableAt ℝ (uncurry F) (w, z)) (u : E) :
    TauCeti.conjWirtingerDeriv (fun y ↦ F w y) z u =
      TauCeti.conjWirtingerDeriv (uncurry F) (w, z) (0, u) :=
  conjW_eq_of_line
    (hF.comp (f := fun y ↦ (w, y)) z ((differentiableAt_const w).prodMk differentiableAt_id)) hF
    fun t ↦ by simp [Prod.smul_mk]

private lemma dbar_eq_dbarPi_equiv {n q : ℕ} {f : DolbeaultForm n q}
    (hf : ∀ J z, DifferentiableAt ℝ (f J) z) (I : Fin (q + 1) ↪o Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    dbar f I z = dbarPi (fun J y ↦ f J ((EuclideanSpace.equiv (Fin n) ℂ).symm y)) I
      (EuclideanSpace.equiv (Fin n) ℂ z) := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  rw [dbar_apply, dbarPi]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
  have h1 : DifferentiableAt ℝ (f (removeOrderEmb I r)) (e.symm (e z)) := by
    rw [e.symm_apply_apply]; exact hf _ z
  exact conjW_eq_of_line (hf _ z) (h1.comp (e z) (e.symm.differentiableAt.restrictScalars ℝ))
    fun t ↦ congrArg (f (removeOrderEmb I r)) (by ext i; simp)

private lemma dbarPi_dbarPi_eq_zero {n q : ℕ} {f : (Fin q ↪o Fin n) → (Fin n → ℂ) → ℂ}
    (hf : ∀ J, ContDiff ℝ 2 (f J)) (K : Fin (q + 2) ↪o Fin n) (z : Fin n → ℂ) :
    dbarPi (dbarPi f) K z = 0 := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  let fE : DolbeaultForm n q := fun J w ↦ f J (e w)
  have hfE : ∀ J, ContDiffOn ℝ 2 (fE J) Set.univ := fun J ↦
    ((hf J).comp (e.contDiff.restrict_scalars ℝ)).contDiffOn
  have h1 : ∀ J w, dbar fE J w = dbarPi f J (e w) := fun J w ↦ by
    have hdiff : ∀ L y, DifferentiableAt ℝ (fE L) y := fun L y ↦
      ((hf L).comp (e.contDiff.restrict_scalars ℝ)).differentiable (by norm_num) y
    have h := dbar_eq_dbarPi_equiv hdiff J w
    have hfun : (fun L y ↦ fE L (e.symm y)) = f := by ext L y; simp only [fE, e.apply_symm_apply]
    rwa [hfun] at h
  have hdbar_diff : ∀ J w, DifferentiableAt ℝ (dbar fE J) w := fun J w ↦
    (ContDiff.sum fun r _ ↦ contDiff_const.mul (contDiffOn_univ.mp <|
      (hfE _).conjWirtingerDeriv_apply_of_isOpen isOpen_univ (by norm_num) _)).differentiable
      one_ne_zero w
  have h0 := dbar_dbar_eqOn_zero isOpen_univ hfE K (mem_univ (e.symm z))
  rw [dbar_eq_dbarPi_equiv hdbar_diff K (e.symm z), e.apply_symm_apply] at h0
  have hfun2 : (fun J y ↦ dbar fE J (e.symm y)) = dbarPi f := by
    ext J y; rw [h1, e.apply_symm_apply]
  rwa [hfun2] at h0

private lemma slice_cd {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set P} {F : P → E → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (W ×ˢ Set.univ)) {w : P} (hw : w ∈ W) :
    ContDiff ℝ ∞ (F w) :=
  contDiffOn_univ.mp <|
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨hw, mem_univ _⟩

private lemma param_diff {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set P} (hW : IsOpen W) {F : P → E → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (W ×ˢ Set.univ)) {w : P} (hw : w ∈ W) (z : E) :
    DifferentiableAt ℝ (fun p ↦ F p z) w :=
  ((hF.contDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨hw, mem_univ z⟩)).comp w
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

private lemma contDiffOn_dbarPi_param {n q : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {W : Set P} (hW : IsOpen W)
    {H : (Fin q ↪o Fin n) → P → (Fin n → ℂ) → ℂ}
    (hH : ∀ K, ContDiffOn ℝ ∞ (uncurry (H K)) (W ×ˢ Set.univ)) (J : Fin (q + 1) ↪o Fin n) :
    ContDiffOn ℝ ∞ (uncurry fun w z ↦ dbarPi (fun K y ↦ H K w y) J z) (W ×ˢ Set.univ) := by
  have hfun : EqOn (uncurry fun w z ↦ dbarPi (fun K y ↦ H K w y) J z)
      (fun p : P × (Fin n → ℂ) ↦ ∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
        TauCeti.conjWirtingerDeriv (uncurry (H (removeOrderEmb J r))) p
          (0, Pi.single (J r) 1)) (W ×ˢ Set.univ) := fun p hp ↦ by
    simp only [uncurry, dbarPi]
    exact Finset.sum_congr rfl fun r _ ↦ congrArg _ <| conjW_snd
      (((hH _).contDiffAt ((hW.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)) _
  exact (ContDiffOn.sum fun r _ ↦ contDiffOn_const.mul <|
    (hH _).conjWirtingerDeriv_apply_of_isOpen (hW.prod isOpen_univ) (by simp) _).congr hfun

private lemma hcs_of_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : ℝ} {f : E → ℂ} (h : ∀ y : E, R < ‖y‖ → f y = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun y hy ↦ h y (by simpa using hy)

private lemma norm_le_finCons {m : ℕ} (a : ℂ) (y : Fin m → ℂ) :
    ‖a‖ ≤ ‖(Fin.cons (α := fun _ ↦ ℂ) a y : Fin (m + 1) → ℂ)‖ := by
  simpa using norm_le_pi_norm (Fin.cons (α := fun _ ↦ ℂ) a y : Fin (m + 1) → ℂ) 0

private lemma contDiff_update0_slice {m : ℕ} (z : Fin (m + 1) → ℂ) :
    ContDiff ℝ 1 (fun ζ : ℂ ↦ Function.update z 0 ζ) :=
  contDiff_pi' fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; exact contDiff_id
    · simp only [Function.update_of_ne hj]; exact contDiff_const

private lemma contDiffOn_sliceCauchy_param {m : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {W : Set P} (hW : IsOpen W) {R : ℝ} {F : P → (Fin (m + 1) → ℂ) → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (W ×ˢ Set.univ))
    (hFsupp : ∀ w ∈ W, ∀ z : Fin (m + 1) → ℂ, R < ‖z‖ → F w z = 0) :
    ContDiffOn ℝ ∞ (uncurry fun w z ↦ sliceCauchyPrimitive 0 (F w) z) (W ×ˢ Set.univ) := by
  let G : (P × (Fin (m + 1) → ℂ)) → ℂ → ℂ := fun p ζ ↦ F p.1 (Function.update p.2 0 ζ)
  have hupd : ContDiff ℝ ∞ (fun q : (P × (Fin (m + 1) → ℂ)) × ℂ ↦
      (q.1.1, Function.update q.1.2 0 q.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi' fun j ↦ by
      by_cases hj : j = 0
      · subst hj; simpa using contDiff_snd
      · simp only [Function.update_of_ne hj]
        exact (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℂ) j).comp (contDiff_snd.comp contDiff_fst))
  have hG_sm : ContDiffOn ℝ ∞ (uncurry G) ((W ×ˢ Set.univ) ×ˢ Set.univ) :=
    hF.comp hupd.contDiffOn fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
  have hG_supp : ∀ p x, p ∈ W ×ˢ (Set.univ : Set (Fin (m + 1) → ℂ)) →
      x ∉ closedBall (0 : ℂ) R → G p x = 0 := fun p x hp hx ↦
    hFsupp p.1 hp.1 _ ((by simpa using hx : R < ‖x‖).trans_le
      (by simpa using norm_le_pi_norm (Function.update p.2 0 x) 0))
  have hint := TauCeti.contDiffOn_integral_sub_inv_smul_with_param (hW.prod isOpen_univ)
    (isCompact_closedBall (0 : ℂ) R) hG_supp hG_sm
  have hsplit : ContDiff ℝ ∞ (fun p : P × (Fin (m + 1) → ℂ) ↦ (p, p.2 0)) :=
    contDiff_id.prodMk ((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℂ) 0).comp contDiff_snd)
  exact ((hint.comp hsplit.contDiffOn fun p hp ↦ ⟨hp, mem_univ _⟩).const_smul
    (Real.pi : ℂ)⁻¹).congr fun p _ ↦ by
    simp [uncurry, sliceCauchyPrimitive_def, TauCeti.cauchyTransform_apply, G]

private lemma conjW_param_sliceCauchy {m : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] {W : Set P} (hW : IsOpen W) {R : ℝ}
    {F : P → (Fin (m + 1) → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 (uncurry F) (W ×ˢ Set.univ))
    (hFsupp : ∀ w ∈ W, ∀ z : Fin (m + 1) → ℂ, R < ‖z‖ → F w z = 0)
    {w : P} (hw : w ∈ W) (v : P) (z : Fin (m + 1) → ℂ) :
    TauCeti.conjWirtingerDeriv (fun p ↦ sliceCauchyPrimitive 0 (F p) z) w v =
      sliceCauchyPrimitive 0
        (fun y ↦ TauCeti.conjWirtingerDeriv (fun p ↦ F p y) w v) z := by
  let G : P → ℂ → ℂ := fun p ζ ↦ F p (Function.update z 0 ζ)
  have hG_sm : ContDiffOn ℝ 1 (uncurry G) (W ×ˢ Set.univ) :=
    hF.comp (contDiff_fst.prodMk ((contDiff_update0_slice z).comp contDiff_snd)).contDiffOn
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hG_supp : ∀ p x, p ∈ W → x ∉ closedBall (0 : ℂ) R → G p x = 0 := fun p x hp hx ↦
    hFsupp p hp _ ((by simpa using hx : R < ‖x‖).trans_le
      (by simpa using norm_le_pi_norm (Function.update z 0 x) 0))
  have heq : (fun p ↦ sliceCauchyPrimitive 0 (F p) z) =
      (Real.pi : ℂ)⁻¹ • fun p ↦ ∫ ζ, (z 0 - ζ)⁻¹ • G p ζ := by
    ext p; simp [sliceCauchyPrimitive_def, TauCeti.cauchyTransform_apply, G]
  rw [heq, TauCeti.conjWirtingerDeriv_const_smul, smul_apply,
    TauCeti.conjWirtingerDeriv_integral_sub_inv_smul_with_param hW (isCompact_closedBall 0 R)
      hG_supp hG_sm hw (z 0) v,
    sliceCauchyPrimitive_def, TauCeti.cauchyTransform_apply]

private lemma hcs_update0 {m : ℕ} {u : (Fin (m + 1) → ℂ) → ℂ} (huc : HasCompactSupport u)
    (z : Fin (m + 1) → ℂ) : HasCompactSupport (fun ζ ↦ u (Function.update z 0 ζ)) := by
  obtain ⟨R, hR⟩ := huc.isCompact.isBounded.subset_closedBall 0
  exact hcs_of_gt (R := R) fun x hx ↦ image_eq_zero_of_notMem_tsupport (f := u) fun hm ↦
    hx.not_ge <| by
      simpa using (norm_le_pi_norm (Function.update z 0 x) 0).trans (by simpa using hR hm)

private lemma conjW_sliceCauchy_self {m : ℕ} {g : (Fin (m + 1) → ℂ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (z : Fin (m + 1) → ℂ) :
    TauCeti.conjWirtingerDeriv (sliceCauchyPrimitive 0 g) z (Pi.single 0 1) = g z := by
  have hslice_c := hcs_update0 hgc z
  have hslice_s : ContDiff ℝ 1 (fun ζ ↦ g (Function.update z 0 ζ)) :=
    hg.comp (contDiff_update0_slice z)
  have heq := conjW_eq_of_line
    ((contDiff_sliceCauchyPrimitive 0 hg hgc).differentiable one_ne_zero z)
    ((hslice_c.contDiff_cauchyTransform hslice_s).differentiable one_ne_zero (z 0))
    (u := Pi.single 0 1) (v := (1 : ℂ)) fun t ↦ by
      simp only [sliceCauchyPrimitive_def, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
      congr 2; funext ζ; congr 1; ext i; by_cases hi : i = 0 <;> simp [hi]
  rw [heq, hslice_c.conjWirtingerDeriv_cauchyTransform hslice_s (z 0), Function.update_eq_self]

private lemma conjW_sliceCauchy_ne {m : ℕ} {g : (Fin (m + 1) → ℂ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) {j : Fin (m + 1)} (hj : j ≠ 0)
    (z : Fin (m + 1) → ℂ) :
    TauCeti.conjWirtingerDeriv (sliceCauchyPrimitive 0 g) z (Pi.single j 1) =
      sliceCauchyPrimitive 0 (fun y ↦ TauCeti.conjWirtingerDeriv g y (Pi.single j 1)) z := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  let G : (Fin (m + 1) → ℂ) → ℂ → ℂ := fun p ζ ↦ g (Function.update p 0 ζ)
  have hGs : ∀ p x, p ∈ (Set.univ : Set (Fin (m + 1) → ℂ)) →
      x ∉ closedBall (0 : ℂ) R → G p x = 0 := fun p x _ hx ↦
    image_eq_zero_of_notMem_tsupport (f := g) fun hm ↦ hx <| by
      simpa using (norm_le_pi_norm (Function.update p 0 x) 0).trans (by simpa using hR hm)
  have hG_sm : ContDiff ℝ 1 (uncurry G) := hg.comp (contDiff_pi' fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simpa using contDiff_snd
    · simp only [Function.update_of_ne hi]; fun_prop)
  have hparam_diff : DifferentiableAt ℝ (fun q : Fin (m + 1) → ℂ ↦ ∫ ζ, (z 0 - ζ)⁻¹ • G q ζ) z :=
    (TauCeti.hasFDerivAt_integral_sub_inv_smul_with_param isOpen_univ hK hGs
      hG_sm.contDiffOn (mem_univ z) (z 0)).differentiableAt
  have heq := conjW_eq_of_line
    ((contDiff_sliceCauchyPrimitive 0 hg hgc).differentiable one_ne_zero z)
    (hparam_diff.const_smul (Real.pi : ℂ)⁻¹)
    (u := Pi.single j 1) (v := Pi.single j 1) fun t ↦ by
      simp only [sliceCauchyPrimitive_def, TauCeti.cauchyTransform_apply, Pi.add_apply,
        Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hj), smul_zero, add_zero, G]
  rw [heq, TauCeti.conjWirtingerDeriv_const_smul, smul_apply,
    TauCeti.conjWirtingerDeriv_integral_sub_inv_smul_with_param isOpen_univ hK hGs
      hG_sm.contDiffOn (mem_univ z) (z 0) (Pi.single j 1),
    sliceCauchyPrimitive_def, TauCeti.cauchyTransform_apply]
  congr 1; refine integral_congr_ae (.of_forall fun ζ ↦ congrArg _ ?_)
  exact conjW_eq_of_line
    ((hG_sm.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero z)
    (hg.differentiable one_ne_zero (Function.update z 0 ζ)) fun t ↦ by
      dsimp only [G]; congr 1; ext i; by_cases hi : i = 0 <;> simp [hi, Ne.symm hj]

private lemma sliceCauchy_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → (Fin (m + 1) → ℂ) → ℂ} (hcont : ∀ i ∈ s, Continuous (g i))
    (hcs : ∀ i ∈ s, HasCompactSupport (g i)) (z : Fin (m + 1) → ℂ) :
    sliceCauchyPrimitive 0 (fun y ↦ ∑ i ∈ s, g i y) z =
      ∑ i ∈ s, sliceCauchyPrimitive 0 (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [sliceCauchyPrimitive_def] using
      congr_fun (sliceCauchyPrimitive_zero (ι := Fin (m + 1)) (F := ℂ) 0) z
  | insert a s ha ih =>
    have hc : ∀ i ∈ insert a s, Continuous (fun ζ ↦ g i (Function.update z 0 ζ)) := fun i hi ↦
      (hcont i hi).comp (continuous_const.update 0 continuous_id)
    have h2_cs : HasCompactSupport (fun ζ ↦ ∑ i ∈ s, g i (Function.update z 0 ζ)) :=
      (show (fun ζ ↦ ∑ i ∈ s, g i (Function.update z 0 ζ)) =
          ∑ i ∈ s, fun ζ ↦ g i (Function.update z 0 ζ) by ext; simp) ▸
        HasCompactSupport.finset_sum fun i hi ↦ hcs_update0 (hcs i (Finset.mem_insert_of_mem hi)) z
    simp only [Finset.sum_insert ha]
    have hadd := congr_fun (TauCeti.cauchyTransform_add (hc a (Finset.mem_insert_self a s))
      (hcs_update0 (hcs a (Finset.mem_insert_self a s)) z)
      (continuous_finsetSum s fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)) h2_cs) (z 0)
    change TauCeti.cauchyTransform ((fun ζ ↦ g a (Function.update z 0 ζ)) +
        fun ζ ↦ ∑ i ∈ s, g i (Function.update z 0 ζ)) (z 0) = _
    rw [hadd, Pi.add_apply]
    exact congrArg (sliceCauchyPrimitive 0 (g a) z + ·)
      (ih (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcs i (Finset.mem_insert_of_mem hi)))

private lemma isDelBarClosedOn_of_dbarPi {n : ℕ}
    {f : (Fin 1 ↪o Fin n) → (Fin n → ℂ) → ℂ} (hclosed : dbarPi f = 0) :
    IsDelBarClosedOn (fun j y ↦ f (singleOrderEmb j) y) Set.univ :=
  isDelBarClosedOn_iff.mpr fun y _ i j ↦ by
    have hpair : ∀ {a b : Fin n} (hab : a < b),
        TauCeti.conjWirtingerDeriv (f (singleOrderEmb b)) y (Pi.single a 1) =
          TauCeti.conjWirtingerDeriv (f (singleOrderEmb a)) y (Pi.single b 1) := fun hab ↦ by
      have h0 := congr_fun (congr_fun hclosed (pairOrderEmb hab)) y
      rw [dbarPi, Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, pow_zero, one_mul, removeOrderEmb_pairOrderEmb_zero,
        Fin.val_one, pow_one, neg_mul, removeOrderEmb_pairOrderEmb_one, Pi.zero_apply] at h0
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hpair hij
    · rfl
    · exact (hpair hji).symm

private noncomputable def sliceZeroPrim {m q : ℕ}
    (f : (Fin (q + 2) ↪o Fin (m + 1)) → (Fin (m + 1) → ℂ) → ℂ)
    (J : Fin (q + 1) ↪o Fin (m + 1)) (z : Fin (m + 1) → ℂ) : ℂ :=
  if h0 : J 0 = 0 then 0
  else sliceCauchyPrimitive 0
    (f (prependZero (predEmb J (forall_ne_zero_of_zero_ne J h0)))) z

private lemma dbarPi_sliceZeroPrim {m q : ℕ} {R : ℝ}
    {f : (Fin (q + 2) ↪o Fin (m + 1)) → (Fin (m + 1) → ℂ) → ℂ}
    (hsm : ∀ I, ContDiff ℝ ∞ (f I))
    (hsupp : ∀ I, ∀ z : Fin (m + 1) → ℂ, R < ‖z‖ → f I z = 0) (hclosed : dbarPi f = 0) :
    dbarPi (sliceZeroPrim f) = f := by
  ext I z
  have hcs : ∀ L, HasCompactSupport (f L) := fun L ↦ hcs_of_gt (hsupp L)
  by_cases hI0 : I 0 = 0
  · rw [dbarPi, Fin.sum_univ_succ]
    have htail : ∀ s : Fin (q + 1), (-1 : ℂ) ^ (s.succ : ℕ) *
        TauCeti.conjWirtingerDeriv (sliceZeroPrim f (removeOrderEmb I s.succ)) z
          (Pi.single (I s.succ) 1) = 0 := fun s ↦ by
      have hs0 : removeOrderEmb I s.succ 0 = 0 := by simp [removeOrderEmb_apply, hI0]
      rw [show sliceZeroPrim f (removeOrderEmb I s.succ) = 0 from funext fun _ ↦ by
          simp [sliceZeroPrim, hs0], conjW_zero, mul_zero]
    rw [Finset.sum_eq_zero fun s _ ↦ htail s, add_zero, Fin.val_zero, pow_zero, one_mul, hI0]
    have hrem_ne : removeOrderEmb I 0 0 ≠ 0 := remove_zero_ne_zero I hI0 0
    rw [show sliceZeroPrim f (removeOrderEmb I 0) = sliceCauchyPrimitive 0 (f I) from
      funext fun _ ↦ by simp only [sliceZeroPrim, hrem_ne, ↓reduceDIte,
        prependZero_pred_remove_zero I hI0]]
    exact conjW_sliceCauchy_self ((hsm I).of_le (by simp)) (hcs I) z
  · let I' : Fin (q + 2) ↪o Fin m := predEmb I (forall_ne_zero_of_zero_ne I hI0)
    have hI_eq : succEmb I' = I := succEmb_predEmb I _
    rw [dbarPi]
    have hterm : ∀ r : Fin (q + 2), (-1 : ℂ) ^ (r : ℕ) *
        TauCeti.conjWirtingerDeriv (sliceZeroPrim f (removeOrderEmb I r)) z
          (Pi.single (I r) 1) =
        sliceCauchyPrimitive 0 (fun y ↦ (-1 : ℂ) ^ (r : ℕ) *
          TauCeti.conjWirtingerDeriv (f (prependZero (removeOrderEmb I' r))) y
            (Pi.single (I r) 1)) z := fun r ↦ by
      have hrem_eq : removeOrderEmb I r = succEmb (removeOrderEmb I' r) := by
        rw [← hI_eq, removeOrderEmb_succEmb]
      have hrem0 : removeOrderEmb I r 0 ≠ 0 := by rw [hrem_eq]; exact Fin.succ_ne_zero _
      have hpred_eq : predEmb (removeOrderEmb I r) (forall_ne_zero_of_zero_ne _ hrem0) =
          removeOrderEmb I' r := by ext k; simp [predEmb, hrem_eq, succEmb_apply]
      rw [show sliceZeroPrim f (removeOrderEmb I r) =
            sliceCauchyPrimitive 0 (f (prependZero (removeOrderEmb I' r))) from
            funext fun _ ↦ by simp only [sliceZeroPrim, hrem0, ↓reduceDIte, hpred_eq],
        conjW_sliceCauchy_ne ((hsm _).of_le (by simp)) (hcs _)
          (forall_ne_zero_of_zero_ne I hI0 r) z]
      exact (congr_fun (sliceCauchyPrimitive_const_smul 0 ((-1 : ℂ) ^ (r : ℕ)) _) z).symm
    simp_rw [hterm]
    have hcont_t : ∀ r ∈ (Finset.univ : Finset (Fin (q + 2))), Continuous (fun y ↦
        (-1 : ℂ) ^ (r : ℕ) * TauCeti.conjWirtingerDeriv
          (f (prependZero (removeOrderEmb I' r))) y (Pi.single (I r) 1)) := fun r _ ↦
      continuous_const.mul (continuousOn_univ.mp <|
        (((hsm _).of_le (by simp) : ContDiff ℝ 2 _).contDiffOn.conjWirtingerDeriv_apply_of_isOpen
          isOpen_univ (m := 1) (by norm_num) _).continuousOn)
    have hcs_t : ∀ r ∈ (Finset.univ : Finset (Fin (q + 2))), HasCompactSupport (fun y ↦
        (-1 : ℂ) ^ (r : ℕ) * TauCeti.conjWirtingerDeriv
          (f (prependZero (removeOrderEmb I' r))) y (Pi.single (I r) 1)) := fun r _ ↦
      hcs_of_gt (R := R) fun y hy ↦ by
        have h0 : f (prependZero (removeOrderEmb I' r)) =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hy)
            (hsupp _)
        rw [h0.conjWirtingerDeriv_eq, conjW_zero, mul_zero]
    rw [← sliceCauchy_sum Finset.univ hcont_t hcs_t z]
    have hsum_eq : (fun y ↦ ∑ r : Fin (q + 2), (-1 : ℂ) ^ (r : ℕ) *
        TauCeti.conjWirtingerDeriv (f (prependZero (removeOrderEmb I' r))) y
          (Pi.single (I r) 1)) =
        fun y ↦ TauCeti.conjWirtingerDeriv (f I) y (Pi.single 0 1) := by
      ext y
      have hcl := congr_fun (congr_fun hclosed (prependZero I')) y
      rw [dbarPi, Fin.sum_univ_succ] at hcl
      simp only [Fin.val_zero, pow_zero, one_mul, prependZero_zero,
        removeOrderEmb_prependZero_zero, hI_eq, Fin.val_succ, pow_succ, prependZero_succ,
        removeOrderEmb_prependZero_succ, Pi.zero_apply] at hcl
      have hI_succ : ∀ r : Fin (q + 2), (I' r).succ = I r := fun r ↦ by rw [← hI_eq]; rfl
      simp_rw [hI_succ] at hcl
      have hneg : ∑ x : Fin (q + 2), (-1 : ℂ) ^ (x : ℕ) * -1 *
          TauCeti.conjWirtingerDeriv (f (prependZero (removeOrderEmb I' x))) y
            (Pi.single (I x) 1) =
          -(∑ x : Fin (q + 2), (-1 : ℂ) ^ (x : ℕ) *
            TauCeti.conjWirtingerDeriv (f (prependZero (removeOrderEmb I' x))) y
              (Pi.single (I x) 1)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hneg] at hcl
      exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hcl)).symm
    rw [hsum_eq, sliceCauchyPrimitive_def]
    have hfI_sm : ContDiff ℝ 1 (f I) := (hsm I).of_le (by simp)
    have hslice_s : ContDiff ℝ 1 (fun ζ ↦ f I (Function.update z 0 ζ)) :=
      hfI_sm.comp (contDiff_update0_slice z)
    have hslice_c : HasCompactSupport (fun ζ ↦ f I (Function.update z 0 ζ)) :=
      hcs_of_gt (R := R) fun x hx ↦
        hsupp I _ (hx.trans_le (by simpa using norm_le_pi_norm (Function.update z 0 x) 0))
    have hderiv_eq : (fun ζ : ℂ ↦ TauCeti.conjWirtingerDeriv (f I) (Function.update z 0 ζ)
        (Pi.single 0 1)) =
        fun ζ : ℂ ↦ TauCeti.conjWirtingerDeriv (fun ζ' ↦ f I (Function.update z 0 ζ')) ζ 1 :=
      funext fun ζ ↦ conjW_eq_of_line (hfI_sm.differentiable one_ne_zero _)
        (hslice_s.differentiable one_ne_zero ζ) fun t ↦ by
          congr 1; ext i; by_cases hi : i = 0 <;> simp [hi]
    rw [hderiv_eq]
    simpa only [Function.update_eq_self] using
      hslice_c.cauchyTransform_conjWirtingerDeriv hslice_s (z 0)

private lemma conjW_param_dbarPi_eq_zero {m q : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] {W : Set P} (hW : IsOpen W)
    {H : (Fin q ↪o Fin (m + 1)) → P → (Fin (m + 1) → ℂ) → ℂ}
    (hH_sm : ∀ K, ContDiffOn ℝ ∞ (uncurry (H K)) (W ×ˢ Set.univ))
    {w : P} (hw : w ∈ W) (v : P)
    (hH_param : ∀ K y, TauCeti.conjWirtingerDeriv (fun p ↦ H K p y) w v = 0)
    (J : Fin (q + 1) ↪o Fin (m + 1)) (z : Fin (m + 1) → ℂ) :
    TauCeti.conjWirtingerDeriv (fun p ↦ dbarPi (fun K y ↦ H K p y) J z) w v = 0 := by
  have hev : ∀ r : Fin (q + 1),
      (fun p ↦ TauCeti.conjWirtingerDeriv (fun y ↦ H (removeOrderEmb J r) p y) z
        (Pi.single (J r) 1)) =ᶠ[𝓝 w]
      fun p ↦ TauCeti.conjWirtingerDeriv (uncurry (H (removeOrderEmb J r))) (p, z)
        (0, Pi.single (J r) 1) := fun r ↦ by
    filter_upwards [hW.mem_nhds hw] with p hp
    exact conjW_snd
      (((hH_sm _).contDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨hp, mem_univ z⟩)).differentiableAt
        (by simp)) _
  have hd_sm : ∀ r : Fin (q + 1), DifferentiableAt ℝ (fun p ↦ (-1 : ℂ) ^ (r : ℕ) *
      TauCeti.conjWirtingerDeriv (fun y ↦ H (removeOrderEmb J r) p y) z
        (Pi.single (J r) 1)) w := fun r ↦
    ((param_diff hW (F := fun p y ↦
      TauCeti.conjWirtingerDeriv (uncurry (H (removeOrderEmb J r))) (p, y)
        (0, Pi.single (J r) 1))
      ((hH_sm _).conjWirtingerDeriv_apply_of_isOpen (hW.prod isOpen_univ) (by simp) _) hw z
      ).congr_of_eventuallyEq (hev r)).const_mul _
  change TauCeti.conjWirtingerDeriv (fun p ↦ ∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
    TauCeti.conjWirtingerDeriv (fun y ↦ H (removeOrderEmb J r) p y) z (Pi.single (J r) 1)) w v = 0
  rw [TauCeti.conjWirtingerDeriv_fun_sum fun r _ ↦ hd_sm r, sum_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  change TauCeti.conjWirtingerDeriv ((-1 : ℂ) ^ (r : ℕ) • fun p ↦
    TauCeti.conjWirtingerDeriv (fun y ↦ H (removeOrderEmb J r) p y) z (Pi.single (J r) 1)) w v = 0
  rw [TauCeti.conjWirtingerDeriv_const_smul, smul_apply]
  suffices h0' : TauCeti.conjWirtingerDeriv (fun p ↦
      TauCeti.conjWirtingerDeriv (fun y ↦ H (removeOrderEmb J r) p y) z (Pi.single (J r) 1))
      w v = 0 by rw [h0', smul_zero]
  have hH2 : ContDiffAt ℝ 2 (uncurry (H (removeOrderEmb J r))) (w, z) :=
    ((hH_sm _).of_le (by simp)).contDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨hw, mem_univ z⟩)
  rw [(hev r).conjWirtingerDeriv_eq,
    conjW_fst (F := fun p y ↦
      TauCeti.conjWirtingerDeriv (uncurry (H (removeOrderEmb J r))) (p, y) (0, Pi.single (J r) 1))
      (hH2.hasFDerivAt_conjWirtingerDeriv_apply (0, Pi.single (J r) 1)).differentiableAt v]
  change TauCeti.conjWirtingerDeriv (fun q ↦
    TauCeti.conjWirtingerDeriv (uncurry (H (removeOrderEmb J r))) q (0, Pi.single (J r) 1))
    (w, z) (v, 0) = 0
  rw [TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm hH2 (0, Pi.single (J r) 1) (v, 0)]
  change TauCeti.conjWirtingerDeriv (uncurry fun p y ↦
    TauCeti.conjWirtingerDeriv (uncurry (H (removeOrderEmb J r))) (p, y) (v, 0))
    (w, z) (0, Pi.single (J r) 1) = 0
  rw [← conjW_snd (F := fun p y ↦
      TauCeti.conjWirtingerDeriv (uncurry (H (removeOrderEmb J r))) (p, y) (v, 0))
      (hH2.hasFDerivAt_conjWirtingerDeriv_apply (v, 0)).differentiableAt (Pi.single (J r) 1)]
  have hzero_y : (fun y ↦ TauCeti.conjWirtingerDeriv (uncurry (H (removeOrderEmb J r)))
      (w, y) (v, 0)) = 0 := funext fun y ↦ by
    rw [← conjW_fst (((hH_sm _).contDiffAt
      ((hW.prod isOpen_univ).mem_nhds ⟨hw, mem_univ y⟩)).differentiableAt (by simp)) v]
    exact hH_param (removeOrderEmb J r) y
  rw [hzero_y, conjW_zero]

private def ParamHalfSpaceDbarStmt (q : ℕ) : Prop :=
  ∀ (n : ℕ) (hn : q + 2 ≤ n) (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P]
    {W : Set P} (hW : IsOpen W) {R : ℝ} (hR : 0 ≤ R)
    {f : (Fin (q + 1) ↪o Fin n) → P → (Fin n → ℂ) → ℂ},
    (∀ I, ContDiffOn ℝ ∞ (uncurry (f I)) (W ×ˢ Set.univ)) →
    (∀ I, ∀ w ∈ W, ∀ z : Fin n → ℂ, (R < ‖z‖ ∨ (z ⟨n - 1, by omega⟩).im < 0) → f I w z = 0) →
    (∀ w ∈ W, dbarPi (fun I z ↦ f I w z) = 0) →
    ∃ R' : ℝ, R ≤ R' ∧
      ∃ g : (Fin q ↪o Fin n) → P → (Fin n → ℂ) → ℂ,
        (∀ J, ContDiffOn ℝ ∞ (uncurry (g J)) (W ×ˢ Set.univ)) ∧
        (∀ J, ∀ w ∈ W, ∀ z : Fin n → ℂ,
          (R' < ‖z‖ ∨ (z ⟨n - 1, by omega⟩).im < 0) → g J w z = 0) ∧
        (∀ w ∈ W, dbarPi (fun J z ↦ g J w z) = fun I z ↦ f I w z) ∧
        (∀ w ∈ W, ∀ v : P,
          (∀ I z, TauCeti.conjWirtingerDeriv (fun p ↦ f I p z) w v = 0) →
          ∀ J z, TauCeti.conjWirtingerDeriv (fun p ↦ g J p z) w v = 0)

private lemma paramHalfSpaceDbar_zero : ParamHalfSpaceDbarStmt 0 := by
  intro n hn P _ _ W hW R hR f hsm hsupp hclosed
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let g : (Fin 0 ↪o Fin (m + 1)) → P → (Fin (m + 1) → ℂ) → ℂ :=
    fun _ w z ↦ sliceCauchyPrimitive 0 (f (singleOrderEmb 0) w) z
  have hf₁ : ∀ w ∈ W,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ f (singleOrderEmb j) w y)) ∧
      (∀ j, HasCompactSupport (fun y ↦ f (singleOrderEmb j) w y)) ∧
      IsDelBarClosedOn (fun j y ↦ f (singleOrderEmb j) w y) Set.univ := fun w hw ↦
    ⟨fun j ↦ (slice_cd (hsm (singleOrderEmb j)) hw).of_le (by simp),
      fun j ↦ hcs_of_gt (fun y hy ↦ hsupp _ w hw y (Or.inl hy)),
      isDelBarClosedOn_of_dbarPi (hclosed w hw)⟩
  refine ⟨R, le_rfl, g, fun _ ↦ contDiffOn_sliceCauchy_param hW (hsm (singleOrderEmb 0))
    (fun w hw z hz ↦ hsupp (singleOrderEmb 0) w hw z (Or.inl hz)), ?_, ?_, ?_⟩
  · intro _ w hw z hz
    obtain ⟨h1, h2, h3⟩ := hf₁ w hw
    rcases hz with hzR | hzim
    · obtain ⟨k, -, hkR⟩ : ∃ k ∈ Finset.univ, R < ‖z k‖ := by
        by_contra hle; push Not at hle
        exact hzR.not_ge ((pi_norm_le_iff_of_nonneg hR).mpr fun k ↦ hle k (Finset.mem_univ k))
      by_cases hk0 : k = 0
      · subst hk0
        let i₁ : Fin (m + 1) := ⟨1, by omega⟩
        have hi₁ : i₁ ≠ 0 := by simp [i₁]
        change sliceCauchyPrimitive 0 (fun y ↦ f (singleOrderEmb 0) w y) z = 0
        rw [sliceCauchyPrimitive_eq_sliceCauchyPrimitive (k := (⊤ : ℕ∞)) (by simp) 0 i₁ h1 h2 h3]
        exact sliceCauchyPrimitive_eq_zero_of_forall_update_eq_zero fun ζ ↦
          hsupp (singleOrderEmb i₁) w hw _ (Or.inl <| hkR.trans_le
            (by simpa [hi₁.symm] using norm_le_pi_norm (Function.update z i₁ ζ) 0))
      · exact sliceCauchyPrimitive_eq_zero_of_forall_update_eq_zero fun ζ ↦
          hsupp (singleOrderEmb 0) w hw _ (Or.inl <| hkR.trans_le
            (by simpa [hk0] using norm_le_pi_norm (Function.update z 0 ζ) k))
    · refine sliceCauchyPrimitive_eq_zero_of_forall_update_eq_zero fun ζ ↦
        hsupp (singleOrderEmb 0) w hw _ (Or.inr ?_)
      have hlast : (⟨m, by omega⟩ : Fin (m + 1)) ≠ 0 := by simp [Fin.ext_iff]; omega
      simpa [hlast] using hzim
  · intro w hw; ext I z
    obtain ⟨h1, h2, h3⟩ := hf₁ w hw
    rw [dbarPi, Fin.sum_univ_one]; simp only [Fin.val_zero, pow_zero, one_mul]
    simpa [g, singleOrderEmb_apply_zero] using
      conjWirtingerDeriv_sliceCauchyPrimitive_eq (k := (⊤ : ℕ∞)) (by simp) 0 h1 h2 h3 z (I 0)
  · intro w hw v hv _ z
    rw [conjW_param_sliceCauchy hW ((hsm (singleOrderEmb 0)).of_le (by simp))
      (fun p hp y hy ↦ hsupp (singleOrderEmb 0) p hp y (Or.inl hy)) hw v z]
    exact sliceCauchyPrimitive_eq_zero_of_forall_update_eq_zero fun ζ ↦
      hv (singleOrderEmb 0) (Function.update z 0 ζ)

private lemma paramHalfSpaceDbar_succ {q : ℕ} (ih : ParamHalfSpaceDbarStmt q) :
    ParamHalfSpaceDbarStmt (q + 1) := by
  intro n hn P _ _ W hW R hR f hsm hsupp hclosed
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : q + 2 ≤ m := by omega
  let g₁ : (Fin (q + 1) ↪o Fin (m + 1)) → P → (Fin (m + 1) → ℂ) → ℂ :=
    fun J w z ↦ sliceZeroPrim (fun I y ↦ f I w y) J z
  have hg₁_sm : ∀ J, ContDiffOn ℝ ∞ (uncurry (g₁ J)) (W ×ˢ Set.univ) := fun J ↦ by
    by_cases h0 : J 0 = 0
    · exact (contDiffOn_const (c := (0 : ℂ))).congr fun ⟨w, z⟩ _ ↦ by
        simp [uncurry, g₁, sliceZeroPrim, h0]
    · exact (contDiffOn_sliceCauchy_param hW
        (hsm (prependZero (predEmb J (forall_ne_zero_of_zero_ne J h0))))
        fun w hw z hz ↦ hsupp _ w hw z (Or.inl hz)).congr fun ⟨w, z⟩ _ ↦ by
        simp [uncurry, g₁, sliceZeroPrim, h0]
  have hg₁_supp : ∀ J, ∀ w ∈ W, ∀ z : Fin (m + 1) → ℂ,
      ((∃ j : Fin m, R < ‖z j.succ‖) ∨ (z ⟨m, by omega⟩).im < 0) → g₁ J w z = 0 := by
    intro J w hw z hz
    by_cases h0 : J 0 = 0
    · simp [g₁, sliceZeroPrim, h0]
    · simp only [g₁, sliceZeroPrim, h0, ↓reduceDIte]
      refine sliceCauchyPrimitive_eq_zero_of_forall_update_eq_zero fun ζ ↦ hsupp _ w hw _ ?_
      rcases hz with ⟨j, hj⟩ | hzim
      · left
        have hle := norm_le_pi_norm (Function.update z 0 ζ) j.succ
        rw [Function.update_of_ne (Fin.succ_ne_zero j)] at hle
        exact hj.trans_le hle
      · right
        have hlast : (⟨m, by omega⟩ : Fin (m + 1)) ≠ 0 := by simp [Fin.ext_iff]; omega
        simpa [Function.update_of_ne hlast] using hzim
  have hg₁_dbar : ∀ w ∈ W, dbarPi (fun J z ↦ g₁ J w z) = fun I z ↦ f I w z := fun w hw ↦
    dbarPi_sliceZeroPrim (fun I ↦ slice_cd (hsm I) hw)
      (fun I y hy ↦ hsupp I w hw y (Or.inl hy)) (hclosed w hw)
  have hg₁_param : ∀ w ∈ W, ∀ v : P,
      (∀ I z, TauCeti.conjWirtingerDeriv (fun p ↦ f I p z) w v = 0) →
      ∀ J z, TauCeti.conjWirtingerDeriv (fun p ↦ g₁ J p z) w v = 0 := fun w hw v hv J z ↦ by
    by_cases h0 : J 0 = 0
    · rw [show (fun p ↦ g₁ J p z) = 0 from funext fun p ↦ by simp [g₁, sliceZeroPrim, h0],
        conjW_zero]
    · rw [show (fun p ↦ g₁ J p z) = fun p ↦ sliceCauchyPrimitive 0
          (f (prependZero (predEmb J (forall_ne_zero_of_zero_ne J h0))) p) z from
          funext fun p ↦ by simp [g₁, sliceZeroPrim, h0],
        conjW_param_sliceCauchy hW ((hsm _).of_le (by simp))
          (fun p hp y hy ↦ hsupp _ p hp y (Or.inl hy)) hw v z]
      exact sliceCauchyPrimitive_eq_zero_of_forall_update_eq_zero fun ζ ↦ hv _ _
  let W' : Set (P × ℂ) := W ×ˢ {ζ : ℂ | R < ‖ζ‖}
  have hW' : IsOpen W' := hW.prod (isOpen_lt continuous_const continuous_norm)
  let g₁' : (Fin (q + 1) ↪o Fin m) → (P × ℂ) → (Fin m → ℂ) → ℂ :=
    fun J' p z' ↦ g₁ (succEmb J') p.1 (Fin.cons p.2 z')
  have hcons_cd : ContDiff ℝ ∞ (fun q : (P × ℂ) × (Fin m → ℂ) ↦
      (q.1.1, (Fin.cons (α := fun _ ↦ ℂ) q.1.2 q.2 : Fin (m + 1) → ℂ))) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi' fun i ↦ by
      cases i using Fin.cases with
      | zero => exact contDiff_snd.comp contDiff_fst
      | succ j => exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℂ) j).comp contDiff_snd)
  have hg₁'_sm : ∀ J', ContDiffOn ℝ ∞ (uncurry (g₁' J')) (W' ×ˢ Set.univ) := fun J' ↦
    (hg₁_sm (succEmb J')).comp hcons_cd.contDiffOn fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
  have hg₁'_supp : ∀ J', ∀ p ∈ W', ∀ z' : Fin m → ℂ,
      (R < ‖z'‖ ∨ (z' ⟨m - 1, by omega⟩).im < 0) → g₁' J' p z' = 0 := fun J' p hp z' hz' ↦
    hg₁_supp (succEmb J') p.1 hp.1 (Fin.cons p.2 z') (hz'.imp
      (fun hzR ↦ by
        by_contra hall; push Not at hall
        exact hzR.not_ge ((pi_norm_le_iff_of_nonneg hR).mpr fun j ↦ by simpa using hall j))
      (fun hzim ↦ by
        have hidx : (⟨m, by omega⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).succ := by
          ext; simp; omega
        rwa [hidx, Fin.cons_succ]))
  have hg₁'_dbar : ∀ p ∈ W', dbarPi (fun J' z' ↦ g₁' J' p z') = 0 := fun p hp ↦ by
    ext I' z'
    have hcoord : ∀ r : Fin (q + 2),
        TauCeti.conjWirtingerDeriv (fun y' ↦ g₁' (removeOrderEmb I' r) p y') z'
          (Pi.single (I' r) 1) =
        TauCeti.conjWirtingerDeriv (fun y ↦ g₁ (removeOrderEmb (succEmb I') r) p.1 y)
          (Fin.cons p.2 z') (Pi.single (succEmb I' r) 1) := fun r ↦
      conjW_eq_of_line ((slice_cd (hg₁'_sm _) hp).differentiable (by simp) z')
        ((slice_cd (hg₁_sm _) hp.1).differentiable (by simp) _) fun t ↦ by
          simp only [g₁', removeOrderEmb_succEmb]; congr 1; ext i
          cases i using Fin.cases with
          | zero => simp [succEmb_apply]
          | succ j => simp [succEmb_apply, Pi.single_apply]
    rw [dbarPi, Finset.sum_congr rfl fun r _ ↦ by rw [hcoord r]]
    change dbarPi (fun J y ↦ g₁ J p.1 y) (succEmb I') (Fin.cons p.2 z') = 0
    rw [hg₁_dbar p.1 hp.1]
    exact hsupp (succEmb I') p.1 hp.1 (Fin.cons p.2 z')
      (Or.inl (hp.2.trans_le (norm_le_finCons p.2 z')))
  obtain ⟨R', hRR', h, hh_sm, hh_supp, hh_dbar, hh_param⟩ :=
    ih m hm (P × ℂ) hW' hR hg₁'_sm hg₁'_supp hg₁'_dbar
  let β : ContDiffBump (0 : ℂ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let χ : ℂ → ℝ := fun ζ ↦ 1 - β ζ
  have hχ_zero : ∀ ζ : ℂ, ‖ζ‖ ≤ R + 1 → χ ζ = 0 := fun ζ hζ ↦ by
    simp [χ, β.one_of_mem_closedBall (by simpa [β] using hζ)]
  have hχ_one : ∀ ζ : ℂ, R + 2 ≤ ‖ζ‖ → χ ζ = 1 := fun ζ hζ ↦ by
    simp [χ, β.zero_of_le_dist (by simpa [β] using hζ)]
  let H : (Fin q ↪o Fin (m + 1)) → P → (Fin (m + 1) → ℂ) → ℂ := fun K w z ↦
    if h0 : ∀ r, K r ≠ 0 then (χ (z 0) : ℂ) * h (predEmb K h0) (w, z 0) (Fin.tail z) else 0
  have hH_sm : ∀ K, ContDiffOn ℝ ∞ (uncurry (H K)) (W ×ˢ Set.univ) := fun K ↦ by
    by_cases h0 : ∀ r, K r ≠ 0
    · intro ⟨w, z⟩ ⟨hw, _⟩
      by_cases hz0 : R < ‖z 0‖
      · have hmap : ContDiff ℝ ∞ (fun q : P × (Fin (m + 1) → ℂ) ↦ ((q.1, q.2 0), Fin.tail q.2)) :=
          (contDiff_fst.prodMk ((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℂ) 0).comp contDiff_snd)
            ).prodMk (contDiff_pi' fun j ↦
              (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℂ) j.succ).comp contDiff_snd)
        have hmul : ContDiffOn ℝ ∞ (fun q : P × (Fin (m + 1) → ℂ) ↦
            (χ (q.2 0) : ℂ) * h (predEmb K h0) (q.1, q.2 0) (Fin.tail q.2))
            (W ×ˢ {y : Fin (m + 1) → ℂ | R < ‖y 0‖}) :=
          (Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub β.contDiff).comp
            ((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℂ) 0).comp contDiff_snd))).contDiffOn.mul
            ((hh_sm _).comp hmap.contDiffOn fun q hq ↦ ⟨⟨hq.1, hq.2⟩, mem_univ _⟩)
        exact ((hmul.contDiffAt ((hW.prod (isOpen_lt continuous_const
          (continuous_norm.comp (continuous_apply 0)))).mem_nhds ⟨hw, hz0⟩)).congr_of_eventuallyEq
          (.of_forall fun q ↦ by simp [uncurry, H, h0])).contDiffWithinAt
      · refine ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_).contDiffWithinAt
        have hlt : ‖z 0‖ < R + 1 := by linarith [not_lt.mp hz0]
        let U : Set (P × (Fin (m + 1) → ℂ)) := W ×ˢ {y : Fin (m + 1) → ℂ | ‖y 0‖ < R + 1}
        have hUo : IsOpen U :=
          hW.prod (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const)
        filter_upwards [hUo.mem_nhds ⟨hw, hlt⟩] with q hq
        simp [uncurry, H, h0, hχ_zero (q.2 0) hq.2.le]
    · exact (contDiffOn_const (c := (0 : ℂ))).congr fun ⟨w, z⟩ _ ↦ by simp [uncurry, H, h0]
  have hH_zero : ∀ K, ∀ w ∈ W, ∀ y : Fin (m + 1) → ℂ,
      ((∃ j : Fin m, R' < ‖y j.succ‖) ∨ (y ⟨m, by omega⟩).im < 0) → H K w y = 0 := by
    intro K w hw y hy
    by_cases h0 : ∀ r, K r ≠ 0
    · by_cases hy0 : R < ‖y 0‖
      · have hval : h (predEmb K h0) (w, y 0) (Fin.tail y) = 0 :=
          hh_supp _ (w, y 0) ⟨hw, hy0⟩ (Fin.tail y) (hy.imp
            (fun ⟨j, hj⟩ ↦ hj.trans_le (by simpa [Fin.tail] using norm_le_pi_norm (Fin.tail y) j))
            (fun him ↦ by
              have hidx : (⟨m, by omega⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).succ := by
                ext; simp; omega
              simpa [Fin.tail, ← hidx] using him))
        simp [H, h0, hval]
      · simp [H, h0, hχ_zero (y 0) (by linarith [not_lt.mp hy0])]
    · simp [H, h0]
  let g : (Fin (q + 1) ↪o Fin (m + 1)) → P → (Fin (m + 1) → ℂ) → ℂ :=
    fun J w z ↦ g₁ J w z - dbarPi (fun K y ↦ H K w y) J z
  refine ⟨max R' (R + 2), hRR'.trans (le_max_left _ _), g,
    fun J ↦ (hg₁_sm J).sub (contDiffOn_dbarPi_param hW hH_sm J), ?_, ?_, ?_⟩
  · intro J w hw z hz
    rcases hz with hzR | hzim
    · by_cases htail : ∃ j : Fin m, R' < ‖z j.succ‖
      · obtain ⟨j, hj⟩ := htail
        have hH_ev : ∀ K, H K w =ᶠ[𝓝 z] 0 := fun K ↦
          Filter.eventually_of_mem ((isOpen_lt continuous_const
            (continuous_norm.comp (continuous_apply j.succ))).mem_nhds hj)
            fun y hy ↦ hH_zero K w hw y (Or.inl ⟨j, hy⟩)
        have hd0 : dbarPi (fun K y ↦ H K w y) J z = 0 := by
          rw [dbarPi_congr_ev hH_ev J]; simp [dbarPi]
        simp [g, hg₁_supp J w hw z (Or.inl ⟨j, hRR'.trans_lt hj⟩), hd0]
      · push Not at htail
        have hz0_gt : max R' (R + 2) < ‖z 0‖ := by
          by_contra hle; push Not at hle
          exact hzR.not_ge ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
            Fin.cases hle (fun j ↦ (htail j).trans (le_max_left _ _)) i)
        have hz0_R2 : R + 2 < ‖z 0‖ := (le_max_right R' (R + 2)).trans_lt hz0_gt
        have hz0_R : R < ‖z 0‖ := by linarith
        have hH_ev : ∀ K, H K w =ᶠ[𝓝 z] fun y ↦
            if h0 : ∀ r, K r ≠ 0 then h (predEmb K h0) (w, y 0) (Fin.tail y) else 0 :=
          fun K ↦ Filter.eventually_of_mem ((isOpen_lt continuous_const
            (continuous_norm.comp (continuous_apply 0))).mem_nhds hz0_R2) fun y hy ↦ by
              by_cases h0 : ∀ r, K r ≠ 0 <;> simp [H, h0, hχ_one (y 0) hy.le]
        have hmap_h : ∀ K', DifferentiableAt ℝ (fun y ↦ h K' (w, y 0) (Fin.tail y)) z := fun K' ↦ by
          have hmap : ContDiff ℝ ∞ (fun y : Fin (m + 1) → ℂ ↦ ((w, y 0), Fin.tail y)) :=
            (contDiff_const.prodMk (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℂ) 0)).prodMk
              (contDiff_pi' fun j ↦ contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℂ) j.succ)
          exact (((hh_sm K').contDiffAt ((hW'.prod isOpen_univ).mem_nhds
            ⟨⟨hw, hz0_R⟩, mem_univ _⟩)).comp z hmap.contDiffAt).differentiableAt (by simp)
        by_cases hJ0 : J 0 = 0
        · have hg1_0 : g₁ J w z = 0 := by simp [g₁, sliceZeroPrim, hJ0]
          have hd0 : dbarPi (fun K y ↦ H K w y) J z = 0 := by
            rw [dbarPi_congr_ev hH_ev J, dbarPi, Fin.sum_univ_succ]
            have htail_0 : ∀ s : Fin q, (-1 : ℂ) ^ (s.succ : ℕ) *
                TauCeti.conjWirtingerDeriv (fun y ↦
                  if h0 : ∀ r, removeOrderEmb J s.succ r ≠ 0 then
                    h (predEmb (removeOrderEmb J s.succ) h0) (w, y 0) (Fin.tail y)
                  else 0) z (Pi.single (J s.succ) 1) = 0 := fun s ↦ by
              have hnot : ¬ ∀ r, removeOrderEmb J s.succ r ≠ 0 := fun hall ↦ by
                have hlt : (⟨0, s.pos⟩ : Fin q).castSucc < s.succ := Fin.succ_pos s
                have h00 : removeOrderEmb J s.succ ⟨0, s.pos⟩ = 0 := by
                  rw [removeOrderEmb_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]; exact hJ0
                exact hall ⟨0, s.pos⟩ h00
              rw [show (fun y : Fin (m + 1) → ℂ ↦ if h0 : ∀ r, removeOrderEmb J s.succ r ≠ 0 then
                  h (predEmb (removeOrderEmb J s.succ) h0) (w, y 0) (Fin.tail y) else 0) = 0
                from funext fun _ ↦ dite_eq_right_iff.mpr fun h0 ↦ absurd h0 hnot,
                conjW_zero, mul_zero]
            rw [Finset.sum_eq_zero fun s _ ↦ htail_0 s, add_zero, Fin.val_zero, pow_zero,
              one_mul, hJ0]
            have hrem0 : ∀ r, removeOrderEmb J 0 r ≠ 0 := remove_zero_ne_zero J hJ0
            let K' : Fin q ↪o Fin m := predEmb (removeOrderEmb J 0) hrem0
            rw [show (fun y : Fin (m + 1) → ℂ ↦ if h0 : ∀ r, removeOrderEmb J 0 r ≠ 0 then
                h (predEmb (removeOrderEmb J 0) h0) (w, y 0) (Fin.tail y) else 0) =
                fun y ↦ h K' (w, y 0) (Fin.tail y) from funext fun _ ↦ by
                  rw [dite_eq_left_of_eq_true (eq_true hrem0)],
              conjW_eq_of_line (hmap_h K')
                (param_diff hW' (hh_sm K') (w := (w, z 0)) ⟨hw, hz0_R⟩ (Fin.tail z))
                (v := (0, (1 : ℂ))) fun t ↦ by
                  have ht : Fin.tail (z + t • Pi.single 0 1) = Fin.tail z := by
                    ext j; simp [Fin.tail, Fin.succ_ne_zero]
                  simp [ht, Prod.smul_mk]]
            refine hh_param (w, z 0) ⟨hw, hz0_R⟩ (0, 1) (fun J' y' ↦ ?_) K' (Fin.tail z)
            rw [conjW_eq_of_line (param_diff hW' (hg₁'_sm J') (w := (w, z 0)) ⟨hw, hz0_R⟩ y')
              ((slice_cd (hg₁_sm _) hw).differentiable (by simp)
                (Fin.cons (α := fun _ ↦ ℂ) (z 0) y'))
              (v := Pi.single 0 1) fun t ↦ by
                simp only [g₁', Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
                  smul_eq_mul, mul_one]
                congr 1; ext i; cases i using Fin.cases <;> simp]
            have hne0 : succEmb J' 0 ≠ 0 := Fin.succ_ne_zero _
            rw [show g₁ (succEmb J') w =
                sliceCauchyPrimitive 0 (f (prependZero J') w) from funext fun y ↦ by
                  simp [g₁, sliceZeroPrim, hne0, predEmb_succEmb J' _],
              conjW_sliceCauchy_self ((slice_cd (hsm _) hw).of_le (by simp))
                (hcs_of_gt fun y hy ↦ hsupp _ w hw y (Or.inl hy))]
            exact hsupp _ w hw _ (Or.inl (hz0_R.trans_le (norm_le_finCons (z 0) y')))
          simp [g, hg1_0, hd0]
        · let J' : Fin (q + 1) ↪o Fin m := predEmb J (forall_ne_zero_of_zero_ne J hJ0)
          have hJ_eq : succEmb J' = J := succEmb_predEmb J _
          have hd_eq : dbarPi (fun K y ↦ H K w y) J z =
              dbarPi (fun K' y' ↦ h K' (w, z 0) y') J' (Fin.tail z) := by
            rw [dbarPi_congr_ev hH_ev J, dbarPi, dbarPi]
            refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
            have hrem_eq : removeOrderEmb J r = succEmb (removeOrderEmb J' r) := by
              rw [← hJ_eq, removeOrderEmb_succEmb]
            have hrem0 : ∀ k, removeOrderEmb J r k ≠ 0 := fun k ↦ by
              rw [hrem_eq]; exact Fin.succ_ne_zero _
            have hpred_eq : predEmb (removeOrderEmb J r) hrem0 = removeOrderEmb J' r := by
              ext k; simp [predEmb, hrem_eq, succEmb_apply]
            rw [show (fun y : Fin (m + 1) → ℂ ↦ if h0 : ∀ k, removeOrderEmb J r k ≠ 0 then
                h (predEmb (removeOrderEmb J r) h0) (w, y 0) (Fin.tail y) else 0) =
                fun y ↦ h (removeOrderEmb J' r) (w, y 0) (Fin.tail y) from funext fun _ ↦ by
                  rw [dite_eq_left_of_eq_true (eq_true hrem0), hpred_eq]]
            exact conjW_eq_of_line (hmap_h (removeOrderEmb J' r))
              ((slice_cd (hh_sm _) ⟨hw, hz0_R⟩).differentiable (by simp) _) fun t ↦ by
                have hJr : J r = (J' r).succ := by rw [← hJ_eq]; rfl
                have h0_eq : (z + t • Pi.single (M := fun _ ↦ ℂ) (J r) 1) 0 = z 0 := by simp [hJr]
                have htail_eq : Fin.tail (z + t • Pi.single (M := fun _ ↦ ℂ) (J r) 1) =
                    Fin.tail z + t • Pi.single (J' r) 1 := by
                  ext j; simp [Fin.tail, hJr, Pi.single_apply]
                rw [h0_eq, htail_eq]
          have hd_val : dbarPi (fun K y ↦ H K w y) J z = g₁ J w z := by
            rw [hd_eq, hh_dbar (w, z 0) ⟨hw, hz0_R⟩]; simp [g₁', hJ_eq, Fin.cons_self_tail z]
          simp [g, hd_val]
    · have hH_ev : ∀ K, H K w =ᶠ[𝓝 z] 0 := fun K ↦
        Filter.eventually_of_mem ((isOpen_lt (Complex.continuous_im.comp
          (continuous_apply (⟨m, by omega⟩ : Fin (m + 1)))) continuous_const).mem_nhds hzim)
          fun y hy ↦ hH_zero K w hw y (Or.inr hy)
      have hd0 : dbarPi (fun K y ↦ H K w y) J z = 0 := by
        rw [dbarPi_congr_ev hH_ev J]; simp [dbarPi]
      simp [g, hg₁_supp J w hw z (Or.inr hzim), hd0]
  · intro w hw; ext I z
    rw [dbarPi_sub (fun J ↦ (slice_cd (hg₁_sm J) hw).differentiable (by simp) z)
      (fun J ↦ (slice_cd (contDiffOn_dbarPi_param hW hH_sm J) hw).differentiable (by simp) z) I,
      hg₁_dbar w hw,
      dbarPi_dbarPi_eq_zero (fun K ↦ (slice_cd (hH_sm K) hw).of_le (by simp)), sub_zero]
  · intro w hw v hv J z
    change TauCeti.conjWirtingerDeriv
      ((fun p ↦ g₁ J p z) - (fun p ↦ dbarPi (fun K y ↦ H K p y) J z)) w v = 0
    rw [TauCeti.conjWirtingerDeriv_sub (param_diff hW (hg₁_sm J) hw z)
      (param_diff hW (contDiffOn_dbarPi_param hW hH_sm J) hw z),
      sub_apply, hg₁_param w hw v hv J z, zero_sub, neg_eq_zero]
    refine conjW_param_dbarPi_eq_zero hW hH_sm hw v (fun K y ↦ ?_) J z
    by_cases h0 : ∀ r, K r ≠ 0
    · by_cases hy0 : R < ‖y 0‖
      · rw [show (fun p ↦ H K p y) =
            (χ (y 0) : ℂ) • fun p ↦ h (predEmb K h0) (p, y 0) (Fin.tail y) from
            funext fun p ↦ by simp [H, h0],
          TauCeti.conjWirtingerDeriv_const_smul, smul_apply]
        have hd1 : DifferentiableAt ℝ (fun p ↦ h (predEmb K h0) (p, y 0) (Fin.tail y)) w :=
          (((hh_sm _).contDiffAt ((hW'.prod isOpen_univ).mem_nhds
            ⟨⟨hw, hy0⟩, mem_univ _⟩)).comp w
            ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)).differentiableAt
            (by simp)
        rw [conjW_eq_of_line hd1
          (param_diff hW' (hh_sm (predEmb K h0)) (w := (w, y 0)) ⟨hw, hy0⟩ (Fin.tail y))
          (v := (v, (0 : ℂ))) fun t ↦ by simp [Prod.smul_mk],
          hh_param (w, y 0) ⟨hw, hy0⟩ (v, 0) (fun J' y' ↦ by
            rw [conjW_eq_of_line (param_diff hW' (hg₁'_sm J') (w := (w, y 0)) ⟨hw, hy0⟩ y')
              (param_diff hW (hg₁_sm (succEmb J')) hw (Fin.cons (α := fun _ ↦ ℂ) (y 0) y'))
              (v := v) fun t ↦ by simp [g₁', Prod.smul_mk]]
            exact hg₁_param w hw v hv (succEmb J') (Fin.cons (y 0) y')) _ (Fin.tail y),
          smul_zero]
      · rw [show (fun p ↦ H K p y) = 0 from funext fun p ↦ by
            simp [H, h0, hχ_zero (y 0) (by linarith [not_lt.mp hy0])], conjW_zero]
    · rw [show (fun p ↦ H K p y) = 0 from funext fun p ↦ by simp [H, h0], conjW_zero]

private lemma paramHalfSpaceDbar (q : ℕ) : ParamHalfSpaceDbarStmt q := by
  induction q with
  | zero => exact paramHalfSpaceDbar_zero
  | succ _ ih => exact paramHalfSpaceDbar_succ ih

/-- **Exact-support `∂̄`-resolution on the closed complex upper half-space** (`1 ≤ q + 1 ≤ n - 1`):
every smooth compactly supported `∂̄`-closed `(0, q + 1)`-form `f` on `ℂ^n` with support in
`{z | 0 ≤ Im z_{n-1}}` admits a smooth compactly supported `(0, q)`-primitive `g` with support in
`{z | 0 ≤ Im z_{n-1}}` solving `dbar g = f`. -/
theorem exists_closedHalfSpace_dbar_eq {n q : ℕ} (hn : 1 ≤ n) (hq : q + 1 ≤ n - 1)
    {f : DolbeaultForm n (q + 1)} (hsm : ∀ I, ContDiff ℝ ∞ (f I))
    (hcs : ∀ I, HasCompactSupport (f I))
    (hsupp : ∀ I, tsupport (f I) ⊆ complexClosedUpperHalfSpace n hn)
    (hclosed : dbar f = 0) :
    ∃ g : DolbeaultForm n q,
      (∀ J, ContDiff ℝ ∞ (g J)) ∧ (∀ J, HasCompactSupport (g J)) ∧
      (∀ J, tsupport (g J) ⊆ complexClosedUpperHalfSpace n hn) ∧ dbar g = f := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  have hqn : q + 2 ≤ n := by omega
  let fPi : (Fin (q + 1) ↪o Fin n) → ℂ → (Fin n → ℂ) → ℂ := fun I _ y ↦ f I (e.symm y)
  have hK : IsCompact (⋃ I : Fin (q + 1) ↪o Fin n, tsupport (fun y ↦ f I (e.symm y))) :=
    isCompact_iUnion fun I ↦ ((hcs I).comp_homeomorph e.symm.toHomeomorph).isCompact
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hfPi_sm : ∀ I, ContDiffOn ℝ ∞ (uncurry (fPi I)) ((Set.univ : Set ℂ) ×ˢ Set.univ) := fun I ↦
    ((hsm I).comp ((e.symm.contDiff.restrict_scalars ℝ).comp contDiff_snd)).contDiffOn
  have hfPi_supp : ∀ I, ∀ w ∈ (Set.univ : Set ℂ), ∀ y : Fin n → ℂ,
      (R < ‖y‖ ∨ (y ⟨n - 1, by omega⟩).im < 0) → fPi I w y = 0 := fun I _ _ y hy ↦ by
    rcases hy with hyR | hyim
    · refine image_eq_zero_of_notMem_tsupport (f := fun u ↦ f I (e.symm u)) fun hm ↦ ?_
      have hle : ‖y‖ ≤ R₀ := by simpa using hR₀ (mem_iUnion.mpr ⟨I, hm⟩)
      linarith [le_max_left R₀ 0]
    · refine image_eq_zero_of_notMem_tsupport (f := f I) fun hm ↦ ?_
      have hge : 0 ≤ (y ⟨n - 1, by omega⟩).im := hsupp I hm
      linarith
  have hfPi_cl : ∀ w ∈ (Set.univ : Set ℂ), dbarPi (fun I y ↦ fPi I w y) = 0 := fun _ _ ↦ by
    ext I y
    have h0 := congr_fun (congr_fun hclosed I) (e.symm y)
    rw [dbar_eq_dbarPi_equiv (fun J z ↦ (hsm J).differentiable (by simp) z) I (e.symm y),
      e.apply_symm_apply] at h0
    simpa [fPi, e] using h0
  obtain ⟨R', _, gPi, hg_sm, hg_supp, hg_dbar, -⟩ :=
    paramHalfSpaceDbar q n hqn ℂ isOpen_univ (le_max_right R₀ 0) hfPi_sm hfPi_supp hfPi_cl
  let g : DolbeaultForm n q := fun J z ↦ gPi J 0 (e z)
  have hg_cd : ∀ J, ContDiff ℝ ∞ (g J) := fun J ↦
    (slice_cd (hg_sm J) (mem_univ 0)).comp (e.contDiff.restrict_scalars ℝ)
  refine ⟨g, hg_cd, fun J ↦ (hcs_of_gt (R := R') fun y hy ↦
      hg_supp J 0 (mem_univ 0) y (Or.inl hy)).comp_homeomorph e.toHomeomorph,
    fun J ↦ closure_minimal (fun z hz ↦ by
      by_contra hnot; exact hz (hg_supp J 0 (mem_univ 0) (e z) (Or.inr (not_le.mp hnot))))
      (isClosed_complexClosedUpperHalfSpace n hn), ?_⟩
  ext I z
  rw [dbar_eq_dbarPi_equiv (fun J w ↦ (hg_cd J).differentiable (by simp) w) I z]
  have hfun : (fun J y ↦ g J (e.symm y)) = fun J y ↦ gPi J 0 y := by
    ext J y; simp only [g, e.apply_symm_apply]
  rw [hfun, hg_dbar 0 (mem_univ 0)]
  change f I (e.symm (e z)) = f I z
  rw [e.symm_apply_apply]

/-- **Spectator-index `(p, q + 1)` exact-support `∂̄`-resolution on the closed complex upper
half-space** (`1 ≤ q + 1 ≤ n - 1`): applies `Complex.exists_closedHalfSpace_dbar_eq` independently
to each holomorphic multi-index `K : Fin p ↪o Fin n`. -/
theorem exists_closedHalfSpace_biDbar_eq {n p q : ℕ} (hn : 1 ≤ n) (hq : q + 1 ≤ n - 1)
    {f : (Fin p ↪o Fin n) → DolbeaultForm n (q + 1)}
    (hsm : ∀ K I, ContDiff ℝ ∞ (f K I))
    (hcs : ∀ K I, HasCompactSupport (f K I))
    (hsupp : ∀ K I, tsupport (f K I) ⊆ complexClosedUpperHalfSpace n hn)
    (hclosed : ∀ K, dbar (f K) = 0) :
    ∃ g : (Fin p ↪o Fin n) → DolbeaultForm n q,
      (∀ K J, ContDiff ℝ ∞ (g K J)) ∧ (∀ K J, HasCompactSupport (g K J)) ∧
      (∀ K J, tsupport (g K J) ⊆ complexClosedUpperHalfSpace n hn) ∧
      ∀ K, dbar (g K) = f K := by
  choose g hg_sm hg_cs hg_supp hg_eq using fun K : Fin p ↪o Fin n ↦
    exists_closedHalfSpace_dbar_eq hn hq (hsm K) (hcs K) (hsupp K) (hclosed K)
  exact ⟨g, hg_sm, hg_cs, hg_supp, hg_eq⟩

end HalfSpaceDbarSupport

/-! ### Top-Degree Integral Obstruction (`q = n`, Sharpness of `q ≤ n - 1`) -/

section TopDegreeObstruction

/-- The unique top-degree order embedding `Fin n ↪o Fin n`. -/
def topOrderEmb (n : ℕ) : Fin n ↪o Fin n := (OrderIso.refl (Fin n)).toOrderEmbedding

/-- Explicit unfolding of `Complex.topOrderEmb`. -/
theorem topOrderEmb_def (n : ℕ) :
    topOrderEmb n = (OrderIso.refl (Fin n)).toOrderEmbedding := rfl

/-- Evaluation of `Complex.topOrderEmb`. -/
@[simp, grind =]
theorem topOrderEmb_apply (n : ℕ) (i : Fin n) : topOrderEmb n i = i := rfl

/-- Every top-degree Dolbeault `(0, n)`-form on `ℂ^n` is automatically `∂̄`-closed. -/
theorem dbar_top_eq_zero {n : ℕ} (f : DolbeaultForm n n) : dbar f = 0 := by
  ext I
  have hle : n + 1 ≤ n := by simpa using Fintype.card_le_of_injective I I.injective
  omega

/-- The Lebesgue integral of every component `dbar g I` of a compactly supported `C¹` Dolbeault
`(0, q)`-form `g` vanishes on `EuclideanSpace ℂ (Fin n)`. -/
theorem integral_dbar_eq_zero_of_hasCompactSupport {n q : ℕ} {g : DolbeaultForm n q}
    (hsm : ∀ J, ContDiff ℝ 1 (g J)) (hcs : ∀ J, HasCompactSupport (g J))
    (I : Fin (q + 1) ↪o Fin n) :
    ∫ z, dbar g I z = 0 := by
  simp_rw [dbar_apply]
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin (q + 1))), Integrable (fun z ↦
      (-1 : ℂ) ^ (r : ℕ) * dbarCoord (g (removeOrderEmb I r)) (I r) z) := fun r _ ↦ by
    have hcont : Continuous (fun z ↦ dbarCoord (g (removeOrderEmb I r)) (I r) z) :=
      continuousOn_univ.mp <|
        ((hsm _).contDiffOn.conjWirtingerDeriv_apply_of_isOpen isOpen_univ (m := 0)
          (by norm_num) _).continuousOn
    have hcs_r : HasCompactSupport (fun z ↦ dbarCoord (g (removeOrderEmb I r)) (I r) z) :=
      HasCompactSupport.of_support_subset_isCompact (hcs _).isCompact fun z hz ↦ by
        by_contra hnot
        have h0 : dbarCoord (g (removeOrderEmb I r)) (I r) z = 0 := by
          rw [dbarCoord_def, (notMem_tsupport_iff_eventuallyEq.mp hnot).conjWirtingerDeriv_eq,
            conjW_zero]
        exact hz h0
    exact (continuous_const.mul hcont).integrable_of_hasCompactSupport
      (hcs_r.comp_left (g := fun c : ℂ ↦ (-1 : ℂ) ^ (r : ℕ) * c) (mul_zero _))
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [integral_const_mul,
    show ∫ z, dbarCoord (g (removeOrderEmb I r)) (I r) z = 0 from
      integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport (hsm _) (hcs _) _,
    mul_zero]

/-- **Top-degree integral vanishing**: for every compactly supported `C¹` Dolbeault
`(0, n - 1)`-form `g` on `ℂ^n` (`1 ≤ n`), the Lebesgue integral of the top component
`dbar g (Fin.castOrderIso _).toOrderEmbedding` vanishes. -/
theorem integral_dbar_top_eq_zero_of_hasCompactSupport {n : ℕ} (hn : 1 ≤ n)
    {g : DolbeaultForm n (n - 1)} (hsm : ∀ J, ContDiff ℝ 1 (g J))
    (hcs : ∀ J, HasCompactSupport (g J)) :
    ∫ z, dbar g (Fin.castOrderIso (Nat.sub_add_cancel hn)).toOrderEmbedding z = 0 :=
  integral_dbar_eq_zero_of_hasCompactSupport hsm hcs _

/-- **Sharp top-degree obstruction on the complex upper half-space (`q = n`)**: for every
dimension `1 ≤ n`, there exists an explicit `C^∞` compactly supported `∂̄`-closed `(0, n)`-form `f`
supported strictly inside `complexUpperHalfSpace n hn` (hence inside
`complexClosedUpperHalfSpace n hn`) that admits no compactly supported `C¹` `∂̄`-primitive on
`ℂ^n`. -/
theorem exists_closedHalfSpace_dbar_closed_top_not_exact (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : DolbeaultForm n n,
      (∀ I, ContDiff ℝ ∞ (f I)) ∧ (∀ I, HasCompactSupport (f I)) ∧
      (∀ I, tsupport (f I) ⊆
        (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n)))) ∧
      (∀ I, tsupport (f I) ⊆ complexClosedUpperHalfSpace n hn) ∧
      dbar f = 0 ∧
      ∀ g : DolbeaultForm n (n - 1),
        (∀ J, ContDiff ℝ 1 (g J) ∧ HasCompactSupport (g J)) →
        ∃ z, dbar g (Fin.castOrderIso (Nat.sub_add_cancel hn)).toOrderEmbedding z ≠
          f (topOrderEmb n) z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let k : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let c : EuclideanSpace ℂ (Fin (m + 1)) := EuclideanSpace.single k ((2 : ℂ) * I)
  let χ : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : DolbeaultForm (m + 1) (m + 1) := fun _ z ↦ (χ z : ℂ)
  have htsupp_open : ∀ I, tsupport (f I) ⊆
      (complexUpperHalfSpace (m + 1) hn : Set (EuclideanSpace ℂ (Fin (m + 1)))) := fun I z hz ↦ by
    have hz_ball : z ∈ closedBall c 1 :=
      χ.tsupport_eq ▸ (tsupport_comp_subset Complex.ofReal_zero χ hz)
    change 0 < (z.ofLp k).im
    have hdist : ‖z.ofLp k - c.ofLp k‖ ≤ 1 :=
      (PiLp.norm_apply_le (z - c) k).trans (by simpa [mem_closedBall, dist_eq_norm] using hz_ball)
    have him_sub : |(z.ofLp k).im - 2| ≤ 1 := by
      have hc_im : (c.ofLp k).im = 2 := by simp [c]
      simpa [sub_im, hc_im] using (Complex.abs_im_le_norm (z.ofLp k - c.ofLp k)).trans hdist
    linarith [(abs_le.mp him_sub).1]
  refine ⟨f, fun _ ↦ Complex.ofRealCLM.contDiff.comp χ.contDiff,
    fun _ ↦ χ.hasCompactSupport.comp_left Complex.ofReal_zero, htsupp_open,
    fun I ↦ (htsupp_open I).trans (complexUpperHalfSpace_subset_closed (m + 1) hn),
    dbar_top_eq_zero f, fun g hg ↦ ?_⟩
  by_contra hall; push Not at hall
  have hzero : ∫ z, f (topOrderEmb (m + 1)) z = 0 := by
    simp_rw [← hall]
    exact integral_dbar_top_eq_zero_of_hasCompactSupport hn (fun J ↦ (hg J).1) (fun J ↦ (hg J).2)
  have hpos : 0 < ∫ z, χ z :=
    χ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero χ.hasCompactSupport
      (fun _ ↦ χ.nonneg)
      ((χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))).trans_ne one_ne_zero)
  exact ((Complex.ofRealCLM.integral_comp_comm
    (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport)).trans_ne
    (Complex.ofReal_ne_zero.mpr hpos.ne')) hzero

end TopDegreeObstruction

end Complex
