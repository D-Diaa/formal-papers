module

public import PaperLib.Analysis.Subharmonic.Core.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import PaperLib.MeasureTheory.Group.SpecialOrthogonal
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Subharmonic Functions: Closure, Maximum Principles, Hadamard Convexity, and $C^2$ Characterization

Core structural theorems for upper-semicontinuous $[-\infty, \infty)$-valued subharmonic functions
on finite-dimensional real inner product spaces, proved entirely under standard Lean axioms.

## Main declarations and source correspondence

- Closure (`\label{subhmp:sec-closure}`): `IsSubharmonicOn.const_mul`, `IsSubharmonicOn.add`,
  `isSubharmonicOn_finset_sum`, `IsSubharmonicOn.sup`, `IsSubharmonicOn.max`,
  `isSubharmonicOn_finset_sup`, `convexERealExt`, `IsSubharmonicOn.comp_convexOn_monotone`,
  `isSubharmonicOn_iInf_of_antitone`, `uscReg`, `upperSemicontinuousOn_uscReg`,
  `isSubharmonicOn_uscReg_iSup`.
- Maximum principles (`\label{subhmp:sec-max-principle}`): `weakMaximumPrinciple`,
  `subharmonic_strongMaximumPrinciple`.
- Monotonicity and Hadamard convexity (`\label{subhmp:sec-hadamard}`): `sphereMean_mono`,
  `ballMean_le_sphereMean`, `ballMean_mono`, `fundamentalRadialScale`,
  `strictMonoOn_fundamentalRadialScale`, `sphereMean_hadamard_convex`,
  `ballMean_monotone_and_logRadiusConvex`.
- Exact $C^2$ characterization (`\label{subhmp:sec-c2}`): `c2_isSubharmonic_iff_laplacian_nonneg`.
- Non-vacuity witnesses (`\label{subhmp:sec-witnesses}`): `isSubharmonicOn_max_inner_zero`,
  `c2_norm_sq_laplacian_witness`, `strongMaximumPrinciple_const_witness`, `uscReg_dirac_witness`.
-/

public section

noncomputable section

open scoped InnerProductSpace ENNReal Topology Matrix Laplacian
open MeasureTheory Metric Set Filter InnerProductSpace

namespace Subharmonic

private theorem measurable_toENNReal : Measurable EReal.toENNReal :=
  measurable_of_Iic fun a ↦ by
    rw [show EReal.toENNReal ⁻¹' Iic a = Iic (a : EReal) by ext z; simp [EReal.toENNReal_le_iff]]
    exact measurableSet_Iic

private theorem measurable_ereal_coe_sub (M : ℝ) :
    Measurable (fun z : EReal ↦ (M : EReal) - z) :=
  measurable_of_Iic fun a ↦ by
    rw [show (fun z : EReal ↦ (M : EReal) - z) ⁻¹' Iic a = Ici ((M : EReal) - a) by
      ext z; simp [EReal.coe_sub_le_comm]]
    exact measurableSet_Ici

/-! ### 1. Closure Properties -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem isSubharmonicOn_const [Nontrivial E] (c : EReal) (hc : c < ⊤) (Ω : Set E) :
    IsSubharmonicOn (fun _ ↦ c) Ω :=
  isSubharmonicOn_iff.mpr ⟨upperSemicontinuousOn_const, fun _ _ ↦ hc, fun _ _ _ _ _ ↦ by
    rw [sphereMean_def, erealAverage_const]⟩

private theorem coe_mul_lt_top_of_pos {c : ℝ} (hc : 0 < c) {z : EReal} (hz : z < ⊤) :
    (c : EReal) * z < ⊤ := by
  cases z with
  | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact bot_lt_top
  | top => exact absurd hz (lt_irrefl _)
  | coe t => rw [← EReal.coe_mul]; exact EReal.coe_lt_top _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem upperSemicontinuousOn_const_mul {c : ℝ} (hc : 0 < c) {u : E → EReal} {Ω : Set E}
    (hu : UpperSemicontinuousOn u Ω) (hfin : ∀ x ∈ Ω, u x < ⊤) :
    UpperSemicontinuousOn (fun x ↦ (c : EReal) * u x) Ω := by
  intro x hx a ha; dsimp only at ha
  cases a with
  | bot => exact absurd ha (not_lt_of_ge bot_le)
  | top => exact eventually_nhdsWithin_of_forall fun y hy ↦ coe_mul_lt_top_of_pos hc (hfin y hy)
  | coe t =>
    have hux : u x < ((t / c : ℝ) : EReal) := by
      cases h : u x with
      | bot => exact EReal.bot_lt_coe _
      | top => exact absurd (h ▸ hfin x hx) (lt_irrefl _)
      | coe r =>
        rw [h, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at ha
        exact EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ hc).mpr (by linarith))
    filter_upwards [hu x hx ((t / c : ℝ) : EReal) hux, self_mem_nhdsWithin] with y hy hyΩ
    cases h : u y with
    | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact EReal.bot_lt_coe _
    | top => exact absurd (h ▸ hfin y hyΩ) (lt_irrefl _)
    | coe r =>
      rw [h, EReal.coe_lt_coe_iff] at hy
      rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]; linarith [(lt_div_iff₀ hc).mp hy]

/-- Nonnegative real scalar multiples of subharmonic functions are subharmonic. -/
theorem IsSubharmonicOn.const_mul [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) {c : ℝ} (hc : 0 ≤ c) :
    IsSubharmonicOn (fun x ↦ (c : EReal) * u x) Ω := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa using isSubharmonicOn_const (0 : EReal) (EReal.coe_lt_top 0) Ω
  · rw [isSubharmonicOn_iff] at hu ⊢
    refine ⟨upperSemicontinuousOn_const_mul hcpos hu.1 hu.2.1,
      fun x hx ↦ coe_mul_lt_top_of_pos hcpos (hu.2.1 x hx), fun x hx r hr hcb ↦ ?_⟩
    have hs : sphere x r ⊆ Ω := sphere_subset_closedBall.trans hcb
    rcases exists_upperBound_of_uscOn_compact (isCompact_sphere x r) (hu.1.mono hs)
        (fun y hy ↦ hu.2.1 y (hs hy)) with ⟨M, hM⟩
    rw [sphereMean_def, erealAverage_const_mul hc
      (measurable_sphere_of_uscOn (hu.1.mono hs) hr.le).aemeasurable
      (Eventually.of_forall fun θ ↦ hM _ (mem_sphere_add_smul hr.le θ)), ← sphereMean_def]
    exact mul_le_mul_of_nonneg_left (hu.2.2 x hx r hr hcb) (by exact_mod_cast hc)

/-- The sum of two subharmonic functions is subharmonic. -/
theorem IsSubharmonicOn.add [Nontrivial E] {u v : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) (hv : IsSubharmonicOn v Ω) :
    IsSubharmonicOn (fun x ↦ u x + v x) Ω := by
  rw [isSubharmonicOn_iff] at hu hv ⊢
  refine ⟨upperSemicontinuousOn_add hu.1 hv.1 hu.2.1 hv.2.1,
    fun x hx ↦ EReal.add_lt_top (hu.2.1 x hx).ne (hv.2.1 x hx).ne, fun x hx r hr hcb ↦ ?_⟩
  have hs : sphere x r ⊆ Ω := sphere_subset_closedBall.trans hcb
  rcases exists_upperBound_of_uscOn_compact (isCompact_sphere x r) (hu.1.mono hs)
      (fun y hy ↦ hu.2.1 y (hs hy)) with ⟨Mu, hMu⟩
  rcases exists_upperBound_of_uscOn_compact (isCompact_sphere x r) (hv.1.mono hs)
      (fun y hy ↦ hv.2.1 y (hs hy)) with ⟨Mv, hMv⟩
  rw [sphereMean_def, erealAverage_add
    (measurable_sphere_of_uscOn (hu.1.mono hs) hr.le).aemeasurable
    (measurable_sphere_of_uscOn (hv.1.mono hs) hr.le).aemeasurable
    (Eventually.of_forall fun θ ↦ hMu _ (mem_sphere_add_smul hr.le θ))
    (Eventually.of_forall fun θ ↦ hMv _ (mem_sphere_add_smul hr.le θ)),
    ← sphereMean_def, ← sphereMean_def]
  exact add_le_add (hu.2.2 x hx r hr hcb) (hv.2.2 x hx r hr hcb)

/-- Every finite sum of subharmonic functions is subharmonic. -/
theorem isSubharmonicOn_finset_sum [Nontrivial E] {ι : Type*} (s : Finset ι)
    {u : ι → E → EReal} {Ω : Set E} (hu : ∀ i ∈ s, IsSubharmonicOn (u i) Ω) :
    IsSubharmonicOn (fun x ↦ ∑ i ∈ s, u i x) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSubharmonicOn_const (0 : EReal) (EReal.coe_lt_top 0) Ω
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- The pointwise supremum of two subharmonic functions is subharmonic. -/
theorem IsSubharmonicOn.sup [Nontrivial E] {u v : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) (hv : IsSubharmonicOn v Ω) :
    IsSubharmonicOn (fun x ↦ u x ⊔ v x) Ω := by
  rw [isSubharmonicOn_iff] at hu hv ⊢
  refine ⟨fun x hx a ha ↦ by
      filter_upwards [hu.1 x hx a (lt_of_le_of_lt le_sup_left ha),
        hv.1 x hx a (lt_of_le_of_lt le_sup_right ha)] with _ hyu hyv
      exact sup_lt_iff.mpr ⟨hyu, hyv⟩,
    fun x hx ↦ sup_lt_iff.mpr ⟨hu.2.1 x hx, hv.2.1 x hx⟩, fun x hx r hr hcb ↦ ?_⟩
  have hs : sphere x r ⊆ Ω := sphere_subset_closedBall.trans hcb
  rcases exists_upperBound_of_uscOn_compact (isCompact_sphere x r) (hu.1.mono hs)
      (fun y hy ↦ hu.2.1 y (hs hy)) with ⟨Mu, hMu⟩
  rcases exists_upperBound_of_uscOn_compact (isCompact_sphere x r) (hv.1.mono hs)
      (fun y hy ↦ hv.2.1 y (hs hy)) with ⟨Mv, hMv⟩
  have hm_u := measurable_sphere_of_uscOn (hu.1.mono hs) hr.le
  have hm_v := measurable_sphere_of_uscOn (hv.1.mono hs) hr.le
  have hMuv : ∀ᵐ θ : sphere (0 : E) 1 ∂TauCeti.Probability.uniformSphereMeasure E,
      u (x + r • (θ : E)) ⊔ v (x + r • (θ : E)) ≤ ((max Mu Mv : ℝ) : EReal) :=
    Eventually.of_forall fun θ ↦ sup_le
      ((hMu _ (mem_sphere_add_smul hr.le θ)).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
      ((hMv _ (mem_sphere_add_smul hr.le θ)).trans (EReal.coe_le_coe_iff.mpr (le_max_right _ _)))
  rw [sphereMean_def]
  exact sup_le ((hu.2.2 x hx r hr hcb).trans (by
      rw [sphereMean_def]; exact erealAverage_mono_ae hm_u.aemeasurable (hm_u.sup hm_v).aemeasurable
        hMuv (Eventually.of_forall fun _ ↦ le_sup_left)))
    ((hv.2.2 x hx r hr hcb).trans (by
      rw [sphereMean_def]; exact erealAverage_mono_ae hm_v.aemeasurable (hm_u.sup hm_v).aemeasurable
        hMuv (Eventually.of_forall fun _ ↦ le_sup_right)))

/-- The pointwise maximum of two subharmonic functions is subharmonic. -/
theorem IsSubharmonicOn.max [Nontrivial E] {u v : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) (hv : IsSubharmonicOn v Ω) :
    IsSubharmonicOn (fun x ↦ max (u x) (v x)) Ω := hu.sup hv

/-- The pointwise supremum of a nonempty finite family of subharmonic functions is subharmonic. -/
theorem isSubharmonicOn_finset_sup [Nontrivial E] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : ι → E → EReal} {Ω : Set E} (hu : ∀ i ∈ s, IsSubharmonicOn (u i) Ω) :
    IsSubharmonicOn (fun x ↦ s.sup' hs (fun i ↦ u i x)) Ω := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hu a (Finset.mem_singleton_self a)
  | @cons a t ha ht ih =>
    rw [show (fun x ↦ (t.cons a ha).sup' (Finset.cons_nonempty ha) (fun i ↦ u i x)) =
        fun x ↦ u a x ⊔ t.sup' ht (fun i ↦ u i x) from
      funext fun x ↦ Finset.sup'_cons (f := fun i ↦ u i x) ht]
    exact (hu a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hu i (Finset.mem_cons.mpr (Or.inr hi)))

/-- Extension of `φ : ℝ → ℝ` to `EReal → EReal` sending `⊥ ↦ ⨅ t, φ t`, `⊤ ↦ ⊤`, and
`(t : EReal) ↦ (φ t : EReal)`. -/
def convexERealExt (φ : ℝ → ℝ) : EReal → EReal
  | ⊥ => ⨅ t : ℝ, (φ t : EReal)
  | ⊤ => ⊤
  | (t : ℝ) => (φ t : EReal)

@[simp]
theorem convexERealExt_coe (φ : ℝ → ℝ) (t : ℝ) :
    convexERealExt φ (t : EReal) = (φ t : EReal) := by rw [convexERealExt.eq_def]; rfl

theorem convexERealExt_bot (φ : ℝ → ℝ) :
    convexERealExt φ ⊥ = ⨅ t : ℝ, (φ t : EReal) := by rw [convexERealExt.eq_def]; rfl

theorem convexERealExt_top (φ : ℝ → ℝ) :
    convexERealExt φ ⊤ = ⊤ := by rw [convexERealExt.eq_def]; rfl

theorem convexERealExt_mono {φ : ℝ → ℝ} (hφ : Monotone φ) : Monotone (convexERealExt φ) := by
  intro x y hxy; cases x <;> cases y <;> try exact le_rfl
  · rw [convexERealExt_bot, convexERealExt_coe]; exact iInf_le _ _
  · exact le_top
  · exact absurd hxy (not_le_of_gt (EReal.bot_lt_coe _))
  · rw [convexERealExt_coe, convexERealExt_coe]
    exact EReal.coe_le_coe_iff.mpr (hφ (EReal.coe_le_coe_iff.mp hxy))
  · exact le_top
  · exact absurd hxy (not_le_of_gt bot_lt_top)
  · exact absurd hxy (not_le_of_gt (EReal.coe_lt_top _))

private theorem convexERealExt_lt_top (φ : ℝ → ℝ) {z : EReal} (hz : z < ⊤) :
    convexERealExt φ z < ⊤ := by
  cases z with
  | bot => rw [convexERealExt_bot]; exact (iInf_le _ 0).trans_lt (EReal.coe_lt_top _)
  | top => exact absurd hz (lt_irrefl _)
  | coe t => rw [convexERealExt_coe]; exact EReal.coe_lt_top _

private theorem exists_supporting_affine_of_convexOn_monotone {φ : ℝ → ℝ}
    (hφc : ConvexOn ℝ univ φ) (hφm : Monotone φ) (t₀ : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a * t₀ + b = φ t₀ ∧ ∀ t : ℝ, a * t + b ≤ φ t := by
  let S : Set ℝ := (fun s ↦ (φ s - φ t₀) / (s - t₀)) '' Ioi t₀
  have hS_ne : S.Nonempty := ⟨_, ⟨t₀ + 1, lt_add_one t₀, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro _ ⟨s, hs, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (hφm hs.le)) (sub_nonneg.mpr hs.le)⟩
  let a : ℝ := sInf S
  refine ⟨a, φ t₀ - a * t₀, le_csInf hS_ne fun _ ⟨s, hs, hy⟩ ↦
    hy ▸ div_nonneg (sub_nonneg.mpr (hφm hs.le)) (sub_nonneg.mpr hs.le), by ring, fun t ↦ ?_⟩
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsl : (φ t - φ t₀) / (t - t₀) ≤ a := le_csInf hS_ne fun _ ⟨s, hs, hy⟩ ↦
      hy ▸ hφc.secant_mono (mem_univ t₀) (mem_univ t) (mem_univ s) hlt.ne hs.ne' (hlt.trans hs).le
    rw [show (φ t - φ t₀) / (t - t₀) = (φ t₀ - φ t) / (t₀ - t) by
      rw [show t - t₀ = -(t₀ - t) by ring, show φ t - φ t₀ = -(φ t₀ - φ t) by ring,
        neg_div_neg_eq], div_le_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · linarith
  · have hsl : a ≤ (φ t - φ t₀) / (t - t₀) := csInf_le hS_bdd ⟨t, hgt, rfl⟩
    rw [le_div_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem upperSemicontinuousOn_comp_convexERealExt {u : E → EReal} {Ω : Set E}
    (hu : UpperSemicontinuousOn u Ω) (hfin : ∀ x ∈ Ω, u x < ⊤)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφm : Monotone φ) :
    UpperSemicontinuousOn (fun x ↦ convexERealExt φ (u x)) Ω := by
  intro x hx a ha; dsimp only at ha
  cases hux : u x with
  | bot =>
    rw [hux, convexERealExt_bot] at ha; rcases iInf_lt_iff.mp ha with ⟨t₀, ht₀⟩
    filter_upwards [hu x hx (t₀ : EReal) (by dsimp only; rw [hux]; exact EReal.bot_lt_coe t₀)]
      with y hy
    exact (convexERealExt_mono hφm hy.le).trans_lt ht₀
  | top => exact absurd (hux ▸ hfin x hx) (lt_irrefl _)
  | coe t =>
    cases a with
    | bot => exact absurd ha (not_lt_of_ge bot_le)
    | top => exact eventually_nhdsWithin_of_forall fun y hy ↦ convexERealExt_lt_top φ (hfin y hy)
    | coe s =>
      rw [hux, convexERealExt_coe, EReal.coe_lt_coe_iff] at ha
      rcases Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := t)) (s - φ t)
          (sub_pos.mpr ha) with ⟨δ, hδ, hball⟩
      have hφ_lt : φ (t + δ / 2) < s := by
        have h1 := hball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
                             linarith)
        rw [Real.dist_eq, abs_lt] at h1; linarith
      filter_upwards [hu x hx ((t + δ / 2 : ℝ) : EReal)
          (by dsimp only; rw [hux]; exact EReal.coe_lt_coe_iff.mpr (by linarith))] with y hy
      exact (convexERealExt_mono hφm hy.le).trans_lt (EReal.coe_lt_coe_iff.mpr hφ_lt)

/-- Composition of a subharmonic function with a convex nondecreasing real function (extended to
`EReal` via `convexERealExt`) is subharmonic. -/
theorem IsSubharmonicOn.comp_convexOn_monotone [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) {φ : ℝ → ℝ} (hφc : ConvexOn ℝ univ φ) (hφm : Monotone φ) :
    IsSubharmonicOn (fun x ↦ convexERealExt φ (u x)) Ω := by
  have hφ_cont : Continuous φ := continuousOn_univ.mp (by simpa using hφc.continuousOn_interior)
  rw [isSubharmonicOn_iff] at hu ⊢
  have hφu_usc := upperSemicontinuousOn_comp_convexERealExt hu.1 hu.2.1 hφ_cont hφm
  refine ⟨hφu_usc, fun x hx ↦ convexERealExt_lt_top φ (hu.2.1 x hx), fun x hx r hr hcb ↦ ?_⟩
  have hs : sphere x r ⊆ Ω := sphere_subset_closedBall.trans hcb
  rcases exists_upperBound_of_uscOn_compact (isCompact_sphere x r) (hu.1.mono hs)
      (fun y hy ↦ hu.2.1 y (hs hy)) with ⟨M, hM⟩
  have hm_u := measurable_sphere_of_uscOn (hu.1.mono hs) hr.le
  have hm_φu := measurable_sphere_of_uscOn (hφu_usc.mono hs) hr.le
  have hMφ : ∀ᵐ θ : sphere (0 : E) 1 ∂TauCeti.Probability.uniformSphereMeasure E,
      convexERealExt φ (u (x + r • (θ : E))) ≤ (φ M : EReal) :=
    Eventually.of_forall fun θ ↦
      (convexERealExt_mono hφm (hM _ (mem_sphere_add_smul hr.le θ))).trans_eq
        (convexERealExt_coe φ M)
  cases hux : u x with
  | bot =>
    cases hbot : convexERealExt φ ⊥ with
    | bot => exact bot_le
    | top => exact absurd (hbot ▸ convexERealExt_lt_top φ bot_lt_top) (lt_irrefl _)
    | coe m =>
      rw [sphereMean_def]
      exact coe_le_erealAverage hm_φu.aemeasurable hMφ
        (Eventually.of_forall fun _ ↦ hbot ▸ convexERealExt_mono hφm bot_le)
  | top => exact absurd (hux ▸ hu.2.1 x hx) (lt_irrefl _)
  | coe t₀ =>
    rcases exists_supporting_affine_of_convexOn_monotone hφc hφm t₀ with ⟨a, b, ha0, heq0, hle⟩
    have ha0' : (0 : EReal) ≤ (a : EReal) := by exact_mod_cast ha0
    have haff_le : ∀ z : EReal, z < ⊤ →
        (a : EReal) * z + (b : EReal) ≤ convexERealExt φ z := fun z hz ↦ by
      cases z with
      | top => exact absurd hz (lt_irrefl _)
      | coe t => rw [← EReal.coe_mul, ← EReal.coe_add, convexERealExt_coe]
                 exact EReal.coe_le_coe_iff.mpr (hle t)
      | bot =>
        rcases eq_or_lt_of_le ha0 with rfl | hapos
        · simp only [EReal.coe_zero, zero_mul, zero_add, convexERealExt_bot]
          exact le_iInf fun t ↦ EReal.coe_le_coe_iff.mpr (by linarith [hle t])
        · rw [EReal.coe_mul_bot_of_pos hapos, EReal.bot_add]; exact bot_le
    have hma : AEMeasurable (fun θ : sphere (0 : E) 1 ↦ (a : EReal) * u (x + r • (θ : E)))
        (TauCeti.Probability.uniformSphereMeasure E) := aemeasurable_const.mul hm_u.aemeasurable
    calc convexERealExt φ (t₀ : EReal)
        = (a : EReal) * (t₀ : EReal) + (b : EReal) := by
            rw [convexERealExt_coe, ← EReal.coe_mul, ← EReal.coe_add, heq0]
      _ ≤ (a : EReal) * sphereMean u x r + (b : EReal) :=
            add_le_add (mul_le_mul_of_nonneg_left (hux ▸ hu.2.2 x hx r hr hcb) ha0') le_rfl
      _ = erealAverage (TauCeti.Probability.uniformSphereMeasure E)
            (fun θ : sphere (0 : E) 1 ↦ (a : EReal) * u (x + r • (θ : E)) + (b : EReal)) := by
            rw [erealAverage_add hma aemeasurable_const (Eventually.of_forall fun θ ↦ by
                  rw [EReal.coe_mul]
                  exact mul_le_mul_of_nonneg_left (hM _ (mem_sphere_add_smul hr.le θ)) ha0')
                (Eventually.of_forall fun _ ↦ le_rfl),
              erealAverage_const_mul ha0 hm_u.aemeasurable
                (Eventually.of_forall fun θ ↦ hM _ (mem_sphere_add_smul hr.le θ)),
              erealAverage_const, sphereMean_def]
      _ ≤ sphereMean (fun y ↦ convexERealExt φ (u y)) x r := by
            rw [sphereMean_def]
            exact erealAverage_mono_ae (hma.add aemeasurable_const) hm_φu.aemeasurable hMφ
              (Eventually.of_forall fun θ ↦
                haff_le _ (hu.2.1 _ (hs (mem_sphere_add_smul hr.le θ))))

/-- The pointwise infimum of an antitone sequence of subharmonic functions is subharmonic. -/
theorem isSubharmonicOn_iInf_of_antitone [Nontrivial E] {u : ℕ → E → EReal} {Ω : Set E}
    (hu : ∀ n, IsSubharmonicOn (u n) Ω) (hanti : Antitone u) :
    IsSubharmonicOn (fun x ↦ ⨅ n, u n x) Ω := by
  rw [isSubharmonicOn_iff]
  have hu' := fun n ↦ isSubharmonicOn_iff.mp (hu n)
  refine ⟨fun x hx a ha ↦ ?_,
    fun x hx ↦ (iInf_le (fun n ↦ u n x) 0).trans_lt ((hu' 0).2.1 x hx),
    fun x hx r hr hcb ↦ ?_⟩
  · rcases iInf_lt_iff.mp ha with ⟨n, hn⟩
    filter_upwards [(hu' n).1 x hx a hn] with y hy
    exact (iInf_le (fun m ↦ u m y) n).trans_lt hy
  · have hs : sphere x r ⊆ Ω := sphere_subset_closedBall.trans hcb
    rcases exists_upperBound_of_uscOn_compact (isCompact_sphere x r) ((hu' 0).1.mono hs)
        (fun y hy ↦ (hu' 0).2.1 y (hs hy)) with ⟨M, hM⟩
    rw [sphereMean_def, erealAverage_iInf_of_antitone
      (fun n ↦ (measurable_sphere_of_uscOn ((hu' n).1.mono hs) hr.le).aemeasurable)
      (fun _ _ hmn _ ↦ hanti hmn _)
      (Eventually.of_forall fun θ ↦ hM _ (mem_sphere_add_smul hr.le θ))]
    refine le_iInf fun n ↦ (iInf_le (fun m ↦ u m x) n).trans ?_
    rw [← sphereMean_def]; exact (hu' n).2.2 x hx r hr hcb

/-- Upper-semicontinuous regularization of `f : X → EReal` relative to `Ω`, defined as
`limsup f (𝓝[Ω] x)`. -/
def uscReg {X : Type*} [TopologicalSpace X] (f : X → EReal) (Ω : Set X) (x : X) : EReal :=
  limsup f (𝓝[Ω] x)

theorem uscReg_def {X : Type*} [TopologicalSpace X] (f : X → EReal) (Ω : Set X) (x : X) :
    uscReg f Ω x = limsup f (𝓝[Ω] x) := by rw [uscReg]

theorem le_uscReg {X : Type*} [TopologicalSpace X] {f : X → EReal} {Ω : Set X} {x : X}
    (hx : x ∈ Ω) : f x ≤ uscReg f Ω x := by
  rw [uscReg_def, Filter.limsup_eq]; exact le_sInf fun _ ha ↦ ha.self_of_nhdsWithin hx

/-- The upper-semicontinuous regularization `uscReg f Ω` is always upper-semicontinuous on `Ω`. -/
theorem upperSemicontinuousOn_uscReg {X : Type*} [TopologicalSpace X]
    (f : X → EReal) (Ω : Set X) : UpperSemicontinuousOn (uscReg f Ω) Ω := by
  intro x _ a ha; rw [uscReg_def, Filter.limsup_eq] at ha
  rcases sInf_lt_iff.mp ha with ⟨b, hb, hba⟩
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hb with ⟨W, hW, hWf⟩
  rcases mem_nhds_iff.mp hW with ⟨U, hUW, hUopen, hxU⟩
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨U, hUopen.mem_nhds hxU, fun y hy ↦ ?_⟩
  exact (by rw [uscReg_def, Filter.limsup_eq]
            exact sInf_le (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
              ⟨U, hUopen.mem_nhds hy.1, fun z hz ↦ hWf ⟨hUW hz.1, hz.2⟩⟩) :
    uscReg f Ω y ≤ b).trans_lt hba

/-! ### 2. Weak and Strong Maximum Principles -/

/-- **Weak Maximum Principle** for subharmonic functions on open bounded sets: if `u` is
subharmonic on `U`, upper-semicontinuous and `< +∞` on `closure U`, and `u ≤ M` on `frontier U`,
then `u ≤ M` throughout `closure U`. -/
theorem weakMaximumPrinciple [Nontrivial E] {U : Set E} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {u : E → EReal}
    (hu : IsSubharmonicOn u U) (husc : UpperSemicontinuousOn u (closure U))
    (hfin : ∀ x ∈ closure U, u x < ⊤) {M : ℝ} (hbd : ∀ x ∈ frontier U, u x ≤ (M : EReal)) :
    ∀ x ∈ closure U, u x ≤ (M : EReal) := by
  refine le_of_le_frontier_of_ball_submean hU hUb husc hfin (fun x hx ↦ ?_) hbd
  rcases Metric.isOpen_iff.mp hU x hx with ⟨ε, hε, hball⟩
  have hcb : closedBall x (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hball
  exact ⟨ε / 2, half_pos hε, hcb, hu.le_ballMean hx (half_pos hε) hcb⟩

private theorem isSubharmonicOn_of_harmonicOnNhd [Nontrivial E] {h : E → ℝ} {U : Set E}
    (hh : HarmonicOnNhd h U) : IsSubharmonicOn (fun y ↦ (h y : EReal)) U :=
  isSubharmonicOn_iff.mpr
    ⟨(continuous_coe_real_ereal.comp_continuousOn hh.continuousOn).upperSemicontinuousOn,
      fun _ _ ↦ EReal.coe_lt_top _, fun _ _ _ hr hcb ↦ by
        rw [harmonic_sphereMean_eq hr (hh.mono (ball_subset_closedBall.trans hcb))
          (hh.continuousOn.mono hcb)]⟩

private theorem subharmonic_le_harmonic_on_closure [Nontrivial E] {U : Set E} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {u : E → EReal} (hu : IsSubharmonicOn u U)
    (husc : UpperSemicontinuousOn u (closure U)) (hfin : ∀ x ∈ closure U, u x < ⊤)
    {h : E → ℝ} (hh : HarmonicOnNhd h U) (hhc : ContinuousOn h (closure U))
    (hbd : ∀ x ∈ frontier U, u x ≤ (h x : EReal)) :
    ∀ x ∈ closure U, u x ≤ (h x : EReal) := by
  have hw_le := weakMaximumPrinciple hU hUb (hu.add (isSubharmonicOn_of_harmonicOnNhd hh.neg))
    (upperSemicontinuousOn_add husc
      (continuous_coe_real_ereal.comp_continuousOn hhc.neg).upperSemicontinuousOn
      hfin (fun _ _ ↦ EReal.coe_lt_top _))
    (fun y hy ↦ EReal.add_lt_top (hfin y hy).ne (EReal.coe_ne_top _))
    (fun y hy ↦ (add_le_add (hbd y hy) le_rfl).trans_eq (by
      rw [← EReal.coe_add, Pi.neg_apply, add_neg_cancel, EReal.coe_zero]))
  intro x hx
  calc u x = (u x + ((-h x : ℝ) : EReal)) + (h x : EReal) := by
        rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    _ ≤ (0 : EReal) + (h x : EReal) := add_le_add (hw_le x hx) le_rfl
    _ = (h x : EReal) := zero_add _

/-- The upper-semicontinuous regularization of the supremum of a locally uniformly bounded-above
family of subharmonic functions on an open set is subharmonic. -/
theorem isSubharmonicOn_uscReg_iSup [Nontrivial E] {ι : Type*} {u : ι → E → EReal}
    {Ω : Set E} (_hΩ : IsOpen Ω) (hu : ∀ i, IsSubharmonicOn (u i) Ω)
    (hbdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U ∩ Ω, ∀ i, u i y ≤ (M : EReal)) :
    IsSubharmonicOn (uscReg (fun x ↦ ⨆ i, u i x) Ω) Ω := by
  let f : E → EReal := fun x ↦ ⨆ i, u i x
  let v : E → EReal := uscReg f Ω
  have hv_usc : UpperSemicontinuousOn v Ω := upperSemicontinuousOn_uscReg f Ω
  have hv_fin : ∀ x ∈ Ω, v x < ⊤ := fun x hx ↦ by
    rcases hbdd x hx with ⟨U, hU, M, hM⟩
    exact (by dsimp only [v]; rw [uscReg_def, Filter.limsup_eq]
              exact sInf_le (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
                ⟨U, hU, fun y hy ↦ iSup_le fun i ↦ hM y hy i⟩) : v x ≤ (M : EReal)).trans_lt
      (EReal.coe_lt_top M)
  rw [isSubharmonicOn_iff]
  refine ⟨hv_usc, hv_fin, fun x _ r hr hcb ↦ ?_⟩
  rw [sphereMean_eq_iInf_continuous_majorant hr (hv_usc.mono (sphere_subset_closedBall.trans hcb))
    (fun y hy ↦ hv_fin y (hcb (sphere_subset_closedBall hy)))]
  refine le_iInf fun φ ↦ ?_
  rcases TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere φ.2.1 with
    ⟨h, hh, hhc, heq⟩
  have hcl : closure (ball x r) = closedBall x r := closure_ball x hr.ne'
  have hfr : frontier (ball x r) = sphere x r := frontier_ball x hr.ne'
  have hf_le_h : ∀ y ∈ closedBall x r, f y ≤ (h y : EReal) := fun y hy ↦ iSup_le fun i ↦ by
    have hui := isSubharmonicOn_iff.mp (hu i)
    refine subharmonic_le_harmonic_on_closure isOpen_ball isBounded_ball
      ((hu i).mono (ball_subset_closedBall.trans hcb)) (hcl ▸ hui.1.mono hcb)
      (fun z hz ↦ hui.2.1 z (hcb (hcl ▸ hz))) hh (hcl ▸ hhc) (fun z hz ↦ ?_) y (hcl ▸ hy)
    rw [hfr] at hz
    exact (le_iSup (fun j ↦ u j z) i).trans ((le_uscReg (hcb (sphere_subset_closedBall hz))).trans
      ((φ.2.2 z hz).trans_eq (congrArg Real.toEReal (heq hz).symm)))
  have hvx_le : v x ≤ (h x : EReal) := le_of_forall_gt_imp_ge_of_dense fun a ha ↦ by
    cases a with
    | bot => exact absurd ha (not_lt_of_ge bot_le)
    | top => exact le_top
    | coe t =>
      have hW : {y | h y < t} ∩ ball x r ∈ 𝓝 x := Filter.inter_mem
        ((hhc.continuousAt (Filter.mem_of_superset (ball_mem_nhds x hr)
          ball_subset_closedBall)).preimage_mem_nhds (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp ha)))
        (ball_mem_nhds x hr)
      dsimp only [v]; rw [uscReg_def, Filter.limsup_eq]
      exact sInf_le (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, hW, fun y hy ↦
        (hf_le_h y (ball_subset_closedBall hy.1.2)).trans (EReal.coe_le_coe_iff.mpr hy.1.1.le)⟩)
  have hsph_eq : sphereMean (fun y ↦ (h y : EReal)) x r =
      sphereMean (fun y ↦ (φ.1 y : EReal)) x r := by
    rw [sphereMean_def, sphereMean_def]
    exact erealAverage_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [heq (mem_sphere_add_smul hr.le θ)])
  rw [← hsph_eq, harmonic_sphereMean_eq hr hh hhc]; exact hvx_le

/-- **Strong Maximum Principle** for subharmonic functions: if `u` is subharmonic on a
preconnected open set `Ω` and attains a global maximum on `Ω` at `x₀ ∈ Ω`, then `u` is constant
on `Ω`. -/
theorem subharmonic_strongMaximumPrinciple [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {u : E → EReal} (hu : IsSubharmonicOn u Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hmax : ∀ y ∈ Ω, u y ≤ u x₀) :
    ∀ y ∈ Ω, u y = u x₀ := by
  classical
  have hu' := isSubharmonicOn_iff.mp hu
  cases hux₀ : u x₀ with
  | bot => intro y hy; exact le_antisymm (hux₀ ▸ hmax y hy) bot_le
  | top => exact absurd (hux₀ ▸ hu'.2.1 x₀ hx₀) (lt_irrefl _)
  | coe M =>
    let A : Set E := {x ∈ Ω | u x = (M : EReal)}
    let B : Set E := {x ∈ Ω | u x < (M : EReal)}
    have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
      have h1 := hu'.1 x hx.1 (M : EReal) hx.2
      rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx.1)] at h1
      exact Filter.inter_mem (hΩ.mem_nhds hx.1) h1
    have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
      rcases Metric.isOpen_iff.mp hΩ x hx.1 with ⟨ε, hε, hball⟩
      have hr : 0 < ε / 2 := half_pos hε
      have hcb : closedBall x (ε / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hball
      have _ := isProbabilityMeasure_ballMeasure x hr
      have hm_u : AEMeasurable u (ballMeasure x (ε / 2)) :=
        (measurable_ext_of_uscOn isClosed_closedBall.measurableSet (hu'.1.mono hcb)).aemeasurable
          |>.congr (ae_ballMeasure_of_forall fun y hy ↦ by
            simp only [ball_subset_closedBall hy, ↓reduceIte])
      have hae_eq := ae_eq_coe_of_coe_le_erealAverage hm_u
        (ae_ballMeasure_of_forall fun y hy ↦ hux₀ ▸ hmax y (hcb (ball_subset_closedBall hy)))
        (by rw [← ballMean_def]; exact hx.2 ▸ hu.le_ballMean hx.1 hr hcb)
      refine Filter.mem_of_superset (ball_mem_nhds x hr) fun y hy ↦
        ⟨hcb (ball_subset_closedBall hy), by_contra fun hne ↦ ?_⟩
      rcases Metric.isOpen_iff.mp (hB_open.inter isOpen_ball) y
          ⟨⟨hcb (ball_subset_closedBall hy),
            lt_of_le_of_ne (hux₀ ▸ hmax y (hcb (ball_subset_closedBall hy))) hne⟩, hy⟩ with
        ⟨δ, hδ, hsub_δ⟩
      have hpos : 0 < ballMeasure x (ε / 2) (ball y δ) := by
        rw [ballMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
          inter_eq_left.mpr (fun z hz ↦ (hsub_δ hz).2)]
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne)
          (Metric.measure_ball_pos volume y hδ).ne'
      exact hpos.ne' (measure_mono_null (fun z hz ↦ (hsub_δ hz).1.2.ne) (ae_iff.mp hae_eq))
    exact fun y hy ↦ (hconn.subset_left_of_subset_union hA_open hB_open
      (Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2.ne h1)
      (fun z hz ↦ (eq_or_lt_of_le (hux₀ ▸ hmax z hz)).imp (⟨hz, ·⟩) (⟨hz, ·⟩))
      ⟨x₀, hx₀, hx₀, hux₀⟩ hy).2

/-! ### 3. Monotonicity of Means and Hadamard Three-Spheres Convexity -/

private theorem aemeasurable_sphereMean_mul [Nontrivial E] {u : E → EReal} (hu : Measurable u)
    {M : ℝ} (hM : ∀ y : E, u y ≤ (M : EReal)) (x : E) (r : ℝ) :
    AEMeasurable (fun t : ℝ ↦ sphereMean u x (r * t))
      (radialUnitMeasure (Module.finrank ℝ E)) := by
  simp_rw [show ∀ t : ℝ, sphereMean u x (r * t) =
      (M : EReal) - ((∫⁻ θ : sphere (0 : E) 1,
        ((M : EReal) - u (x + (r * t) • (θ : E))).toENNReal
        ∂TauCeti.Probability.uniformSphereMeasure E : ℝ≥0∞) : EReal) from fun t ↦ by
    rw [sphereMean_def]
    exact erealAverage_eq_sub_lintegral_deficit
      (hu.comp (measurable_const.add (measurable_const.smul measurable_subtype_coe))).aemeasurable
      (Eventually.of_forall fun _ ↦ hM _)]
  have h2 : Measurable (fun p : ℝ × sphere (0 : E) 1 ↦
      ((M : EReal) - u (x + (r * p.1) • (p.2 : E))).toENNReal) :=
    (measurable_toENNReal.comp ((measurable_ereal_coe_sub M).comp hu)).comp
      (continuous_const.add ((continuous_const.mul continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))).measurable
  exact ((measurable_ereal_coe_sub M).comp
    (continuous_coe_ennreal_ereal.measurable.comp h2.lintegral_prod_right')).aemeasurable

/-- Spherical means of a subharmonic function are nondecreasing in the radius. -/
theorem sphereMean_mono [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) {x : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    (hcb : closedBall x r₂ ⊆ Ω) :
    sphereMean u x r₁ ≤ sphereMean u x r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le h12
  have hu' := isSubharmonicOn_iff.mp hu
  rw [sphereMean_eq_iInf_continuous_majorant hr₂
    (hu'.1.mono (sphere_subset_closedBall.trans hcb))
    (fun y hy ↦ hu'.2.1 y (hcb (sphere_subset_closedBall hy)))]
  refine le_iInf fun φ ↦ ?_
  rcases TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere φ.2.1 with
    ⟨h, hh, hhc, heq⟩
  have hcl : closure (ball x r₂) = closedBall x r₂ := closure_ball x hr₂.ne'
  have hfr : frontier (ball x r₂) = sphere x r₂ := frontier_ball x hr₂.ne'
  have hu_le_h : ∀ y ∈ closedBall x r₂, u y ≤ (h y : EReal) :=
    fun y hy ↦ subharmonic_le_harmonic_on_closure isOpen_ball isBounded_ball
      (hu.mono (ball_subset_closedBall.trans hcb)) (hcl ▸ hu'.1.mono hcb)
      (fun z hz ↦ hu'.2.1 z (hcb (hcl ▸ hz))) hh (hcl ▸ hhc)
      (fun z hz ↦ by rw [hfr] at hz; rw [heq hz]; exact φ.2.2 z hz) y (hcl ▸ hy)
  have hh_cont : Continuous (fun θ : sphere (0 : E) 1 ↦ h (x + r₁ • (θ : E))) :=
    hhc.comp_continuous (continuous_const.add (continuous_const.smul continuous_subtype_val))
      fun θ ↦ mem_closedBall_add_smul hr₁.le h12 θ
  rcases isCompact_univ.exists_isMaxOn
      (let ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := E).mpr (zero_le_one' ℝ)
       ⟨⟨v, hv⟩, mem_univ _⟩) hh_cont.continuousOn with ⟨θ₀, _, hθ₀⟩
  have h1 : sphereMean u x r₁ ≤ sphereMean (fun y ↦ (h y : EReal)) x r₁ := by
    rw [sphereMean_def, sphereMean_def]
    exact erealAverage_mono_ae
      (measurable_sphere_of_uscOn
        (hu'.1.mono ((sphere_subset_closedBall.trans (closedBall_subset_closedBall h12)).trans hcb))
        hr₁.le).aemeasurable
      (continuous_coe_real_ereal.comp hh_cont).measurable.aemeasurable
      (Eventually.of_forall fun θ ↦ EReal.coe_le_coe_iff.mpr (hθ₀ (mem_univ θ)))
      (Eventually.of_forall fun θ ↦ hu_le_h _ (mem_closedBall_add_smul hr₁.le h12 θ))
  have h3 : sphereMean (fun y ↦ (h y : EReal)) x r₂ =
      sphereMean (fun y ↦ (φ.1 y : EReal)) x r₂ := by
    rw [sphereMean_def, sphereMean_def]
    exact erealAverage_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [heq (mem_sphere_add_smul hr₂.le θ)])
  rw [← h3, harmonic_sphereMean_eq hr₂ hh hhc,
    ← harmonic_sphereMean_eq hr₁ (hh.mono (ball_subset_ball h12))
      (hhc.mono (closedBall_subset_closedBall h12))]
  exact h1

private theorem ballMean_eq_radial_ext [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) {x : E} {r r₂ : ℝ} (hr : 0 < r) (hrr : r ≤ r₂)
    (hcb : closedBall x r₂ ⊆ Ω) [DecidablePred (· ∈ closedBall x r₂)]
    {M : ℝ} (hM : ∀ y ∈ closedBall x r₂, u y ≤ (M : EReal)) :
    let u_ext : E → EReal := fun y ↦ if y ∈ closedBall x r₂ then u y else ⊥
    ballMean u x r = erealAverage (radialUnitMeasure (Module.finrank ℝ E))
      (fun t ↦ sphereMean u_ext x (r * t)) ∧
      AEMeasurable (fun t ↦ sphereMean u_ext x (r * t)) (radialUnitMeasure (Module.finrank ℝ E)) ∧
      ∀ᵐ t ∂radialUnitMeasure (Module.finrank ℝ E),
        t ∈ Ioo (0 : ℝ) 1 ∧ sphereMean u_ext x (r * t) = sphereMean u x (r * t) := by
  let u_ext : E → EReal := fun y ↦ if y ∈ closedBall x r₂ then u y else ⊥
  have hm_ext := measurable_ext_of_uscOn isClosed_closedBall.measurableSet
    ((isSubharmonicOn_iff.mp hu).1.mono hcb)
  have hu_le : ∀ y : E, u_ext y ≤ (M : EReal) := fun y ↦ by
    dsimp only [u_ext]; split_ifs with hy <;> [exact hM y hy; exact bot_le]
  have hbm_eq : ballMean u x r = ballMean u_ext x r := by
    rw [ballMean_def, ballMean_def]
    exact erealAverage_congr_ae (ae_ballMeasure_of_forall fun y hy ↦
      (ite_eq_left_iff.mpr fun h ↦
        absurd (closedBall_subset_closedBall hrr (ball_subset_closedBall hy)) h).symm)
  refine ⟨hbm_eq.trans (ballMean_eq_erealAverage_sphereMean hm_ext x hr (M := M)
      (fun y _ ↦ hu_le y)), aemeasurable_sphereMean_mul hm_ext hu_le x r,
    (ae_mem_Ioo_radialUnitMeasure (d := Module.finrank ℝ E)).mono fun t ht ↦ ⟨ht, by
      rw [sphereMean_def, sphereMean_def]
      exact erealAverage_congr_ae (Eventually.of_forall fun θ ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (mem_closedBall_add_smul (mul_pos hr ht.1).le
          ((mul_lt_of_lt_one_right hr ht.2).le.trans hrr) θ) h)⟩⟩

/-- The ball mean of a subharmonic function is bounded above by the spherical mean at the same
radius. -/
theorem ballMean_le_sphereMean [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) {x : E} {r : ℝ} (hr : 0 < r) (hcb : closedBall x r ⊆ Ω) :
    ballMean u x r ≤ sphereMean u x r := by
  classical
  have hu' := isSubharmonicOn_iff.mp hu
  rcases exists_upperBound_of_uscOn_compact (isCompact_closedBall x r) (hu'.1.mono hcb)
      (fun y hy ↦ hu'.2.1 y (hcb hy)) with ⟨M, hM⟩
  rcases ballMean_eq_radial_ext hu hr le_rfl hcb hM with ⟨hbm, hm, hae⟩
  have _ : IsProbabilityMeasure (radialUnitMeasure (Module.finrank ℝ E)) :=
    isProbabilityMeasure_radialUnitMeasure Module.finrank_pos
  have hle_ae := hae.mono fun t ⟨ht, heq⟩ ↦ heq ▸
    sphereMean_mono hu (mul_pos hr ht.1) (mul_lt_of_lt_one_right hr ht.2).le hcb
  rw [hbm]
  cases hs : sphereMean u x r with
  | top => exact le_top
  | bot =>
    rw [hs] at hle_ae
    rw [erealAverage_congr_ae (hle_ae.mono fun _ ht ↦ le_antisymm ht bot_le), erealAverage_const]
  | coe c => rw [hs] at hle_ae; exact erealAverage_le_coe hm hle_ae

/-- Ball means of a subharmonic function are nondecreasing in the radius. -/
theorem ballMean_mono [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) {x : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    (hcb : closedBall x r₂ ⊆ Ω) :
    ballMean u x r₁ ≤ ballMean u x r₂ := by
  classical
  have hr₂ : 0 < r₂ := hr₁.trans_le h12
  have hu' := isSubharmonicOn_iff.mp hu
  rcases exists_upperBound_of_uscOn_compact (isCompact_closedBall x r₂) (hu'.1.mono hcb)
      (fun y hy ↦ hu'.2.1 y (hcb hy)) with ⟨M, hM⟩
  rcases ballMean_eq_radial_ext hu hr₁ h12 hcb hM with ⟨hbm₁, hm₁, hae₁⟩
  rcases ballMean_eq_radial_ext hu hr₂ le_rfl hcb hM with ⟨hbm₂, hm₂, hae₂⟩
  have _ : IsProbabilityMeasure (radialUnitMeasure (Module.finrank ℝ E)) :=
    isProbabilityMeasure_radialUnitMeasure Module.finrank_pos
  rw [hbm₁, hbm₂]
  refine erealAverage_mono_ae hm₁ hm₂ (M := M) (hae₂.mono fun t ⟨ht, heq⟩ ↦ by
      rw [heq, sphereMean_def]
      exact erealAverage_le_coe (measurable_sphere_of_uscOn (hu'.1.mono
        ((sphere_subset_closedBall.trans
          (closedBall_subset_closedBall (mul_lt_of_lt_one_right hr₂ ht.2).le)).trans hcb))
        (mul_pos hr₂ ht.1).le).aemeasurable
        (Eventually.of_forall fun θ ↦ hM _ (mem_closedBall_add_smul (mul_pos hr₂ ht.1).le
          (mul_lt_of_lt_one_right hr₂ ht.2).le θ))) ?_
  filter_upwards [hae₁, hae₂] with t ⟨ht, heq₁⟩ ⟨_, heq₂⟩
  rw [heq₁, heq₂]
  exact sphereMean_mono hu (mul_pos hr₁ ht.1) (mul_le_mul_of_nonneg_right h12 ht.1.le)
    ((closedBall_subset_closedBall (mul_lt_of_lt_one_right hr₂ ht.2).le).trans hcb)

/-- Dimension-dependent radial scale in which spherical means of subharmonic functions are convex:
`r` for `d = 1`, `log r` for `d = 2`, and `-r^(2 - d)` for `d ≥ 3`. -/
def fundamentalRadialScale (d : ℕ) (r : ℝ) : ℝ :=
  if d = 2 then Real.log r else if d = 1 then r else -(r ^ (2 - (d : ℝ)))

theorem fundamentalRadialScale_def (d : ℕ) (r : ℝ) :
    fundamentalRadialScale d r =
      if d = 2 then Real.log r else if d = 1 then r else -(r ^ (2 - (d : ℝ))) := by
  rw [fundamentalRadialScale]

/-- For every positive dimension `d`, `fundamentalRadialScale d` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_fundamentalRadialScale {d : ℕ} (hd : 0 < d) :
    StrictMonoOn (fundamentalRadialScale d) (Ioi (0 : ℝ)) := by
  intro r₁ hr₁ r₂ _ h12; rw [fundamentalRadialScale_def, fundamentalRadialScale_def]
  split_ifs with h2 h1
  · exact Real.log_lt_log hr₁ h12
  · exact h12
  · exact neg_lt_neg (Real.rpow_lt_rpow_of_neg hr₁ h12 (by
      have : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
      linarith))

private theorem continuousOn_fundamentalRadialScale (d : ℕ) :
    ContinuousOn (fundamentalRadialScale d) (Ioi (0 : ℝ)) := by
  refine ContinuousOn.congr (f := if d = 2 then Real.log else if d = 1 then id else
      fun r ↦ -(r ^ (2 - (d : ℝ)))) ?_ (fun r _ ↦ by
    rw [fundamentalRadialScale_def]; split_ifs <;> rfl)
  split_ifs with h2 h1
  · exact Real.continuousOn_log.mono fun r (hr : 0 < r) ↦ hr.ne'
  · exact continuousOn_id
  · exact (ContinuousOn.rpow_const continuousOn_id fun r (hr : 0 < r) ↦ Or.inl hr.ne').neg

omit [MeasurableSpace E] [BorelSpace E] in
private theorem harmonicAt_linear_inner (v : E) (c : ℝ) (x : E) :
    HarmonicAt (fun y : E ↦ c + ⟪v, y⟫_ℝ) x := by
  refine ⟨(contDiff_const.add (innerSL ℝ v).contDiff).contDiffAt, Filter.Eventually.of_forall ?_⟩
  have hf1 : fderiv ℝ (fun z : E ↦ c + ⟪v, z⟫_ℝ) = fun _ ↦ innerSL ℝ v := funext fun y ↦ by
    have hd := (hasFDerivAt_const c y).add (innerSL ℝ v).hasFDerivAt
    rw [zero_add] at hd; exact hd.fderiv
  intro y; change Δ (fun z : E ↦ c + ⟪v, z⟫_ℝ) y = 0
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [iteratedFDeriv_two_apply, hf1, fderiv_const_apply, zero_apply, zero_apply]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem finrank_one_repr (hd1 : Module.finrank ℝ E = 1) (z : E) :
    let b := stdOrthonormalBasis ℝ E
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    z = ⟪b i₀, z⟫_ℝ • b i₀ ∧ ‖z‖ = |⟪b i₀, z⟫_ℝ| := by
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  have hrepr : z = ⟪b i₀, z⟫_ℝ • b i₀ := by
    have h1 := (b.sum_repr' z).symm
    rwa [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at h1
  refine ⟨hrepr, ?_⟩
  conv_lhs => rw [hrepr]
  rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i₀, mul_one]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem harmonicOnNhd_fundamentalRadialScale [Nontrivial E] (x : E) :
    HarmonicOnNhd (fun y : E ↦ fundamentalRadialScale (Module.finrank ℝ E) ‖y - x‖)
      ({x}ᶜ : Set E) := by
  set d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  by_cases hd2 : d = 2
  · exact (funext fun y ↦ by rw [fundamentalRadialScale_def, ite_eq_left_iff.mpr fun h ↦
      absurd hd2 h] : (fun y : E ↦ fundamentalRadialScale d ‖y - x‖) = fun y ↦ Real.log ‖y - x‖) ▸
      TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two hd2 x
  · by_cases hd1 : d = 1
    · rw [show (fun y : E ↦ fundamentalRadialScale d ‖y - x‖) = fun y ↦ ‖y - x‖ from funext fun y ↦
        by rw [fundamentalRadialScale_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd2,
          ite_eq_left_iff.mpr fun h ↦ absurd hd1 h]]
      intro y hy
      let u₀ : E := stdOrthonormalBasis ℝ E ⟨0, hd⟩
      have hnorm : ∀ z : E, ‖z‖ = |⟪u₀, z⟫_ℝ| := fun z ↦ (finrank_one_repr hd1 z).2
      have hne0 : ⟪u₀, y - x⟫_ℝ ≠ 0 := fun h0 ↦
        sub_ne_zero.mpr hy (norm_eq_zero.mp (by rw [hnorm, h0, abs_zero]))
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · refine (harmonicAt_congr_nhds (Filter.mem_of_superset
          ((isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const))
            continuous_const).mem_nhds hlt) fun z (hz : ⟪u₀, z - x⟫_ℝ < 0) ↦ by
            change ‖z - x‖ = ⟪u₀, x⟫_ℝ + ⟪-u₀, z⟫_ℝ
            rw [hnorm (z - x), abs_of_neg hz, inner_sub_right, inner_neg_left]; ring)).mpr
          (harmonicAt_linear_inner (-u₀) ⟪u₀, x⟫_ℝ y)
      · refine (harmonicAt_congr_nhds (Filter.mem_of_superset
          ((isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const))
            ).mem_nhds hgt) fun z (hz : 0 < ⟪u₀, z - x⟫_ℝ) ↦ by
            change ‖z - x‖ = -⟪u₀, x⟫_ℝ + ⟪u₀, z⟫_ℝ
            rw [hnorm (z - x), abs_of_pos hz, inner_sub_right]; ring)).mpr
          (harmonicAt_linear_inner u₀ (-⟪u₀, x⟫_ℝ) y)
    · let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
      let C : ℝ := (d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      have hC_ne : C ≠ 0 := (mul_pos (mul_pos (Nat.cast_pos.mpr hd)
        (sub_pos.mpr (by exact_mod_cast (show 2 < d by omega) : (2 : ℝ) < (d : ℝ))))
        (TauCeti.volume_real_unitBall_pos d)).ne'
      have hnk : HarmonicOnNhd (fun y : E ↦ TauCeti.newtonianKernel d (e y -
        e x)) ({x}ᶜ : Set E) := by
        have h2 := (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff e
          (s := {e x}ᶜ)).mpr (TauCeti.harmonicOnNhd_newtonianKernel_sub d (e x))
        rwa [show (e ⁻¹' ({e x}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) = ({x}ᶜ : Set E) by
          ext y; simp [e.injective.eq_iff]] at h2
      rw [show (fun y : E ↦ fundamentalRadialScale d ‖y - x‖) =
          (-C) • fun y : E ↦ TauCeti.newtonianKernel d (e y - e x) from funext fun y ↦ by
        rw [fundamentalRadialScale_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hd1, Pi.smul_apply, smul_eq_mul,
          TauCeti.newtonianKernel_def, ← map_sub, e.norm_map]
        change -(‖y - x‖ ^ (2 - (d : ℝ))) = (-C) * (C⁻¹ * ‖y - x‖ ^ (2 - (d : ℝ)))
        rw [neg_mul, ← mul_assoc, mul_inv_cancel₀ hC_ne, one_mul]]
      exact hnk.const_smul (c := -C)

private theorem sphereMean_comp_linearIsometryEquiv
    (L : E ≃ₗᵢ[ℝ] E) {u : E → EReal} (x z : E) (r : ℝ) :
    sphereMean (fun y ↦ u (x + L (y - x))) z r = sphereMean u (x + L (z - x)) r := by
  let me : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 :=
    { toEquiv := ⟨Subtype.map L fun v hv ↦ by simpa using hv,
        Subtype.map L.symm fun v hv ↦ by simpa using hv,
        fun θ ↦ Subtype.ext (L.symm_apply_apply _), fun θ ↦ Subtype.ext (L.apply_symm_apply _)⟩
      measurable_toFun := ((L.continuous.comp continuous_subtype_val).subtype_mk _).measurable
      measurable_invFun :=
        ((L.symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable }
  have hfun : ∀ θ : sphere (0 : E) 1,
      x + L (z + r • (θ : E) - x) = (x + L (z - x)) + r • (me θ : E) := fun θ ↦ by
    rw [show z + r • (θ : E) - x = (z - x) + r • (θ : E) by abel, map_add, map_smul, add_assoc]; rfl
  have hlint : ∀ g : EReal → ℝ≥0∞,
      (∫⁻ θ : sphere (0 : E) 1, g (u (x + L (z + r • (θ : E) - x)))
        ∂TauCeti.Probability.uniformSphereMeasure E) =
      ∫⁻ η : sphere (0 : E) 1, g (u ((x + L (z - x)) + r • (η : E)))
        ∂TauCeti.Probability.uniformSphereMeasure E := fun g ↦ by
    simp_rw [hfun]; conv_rhs => rw [← L.map_uniformSphereMeasure]
    exact (lintegral_map_equiv (f := fun η : sphere (0 : E) 1 ↦
      g (u ((x + L (z - x)) + r • (η : E)))) me).symm
  rw [sphereMean_def, sphereMean_def, erealAverage_def, erealAverage_def]
  congr 1 <;> congr 1 <;> [exact hlint EReal.toENNReal; exact hlint (fun z ↦ (-z).toENNReal)]

private theorem isSubharmonicOn_comp_rotate (L : E ≃ₗᵢ[ℝ] E) (x : E)
    {u : E → EReal} {Ω : Set E} (hu : IsSubharmonicOn u Ω) :
    IsSubharmonicOn (fun y ↦ u (x + L (y - x))) ((fun y ↦ x + L (y - x)) ⁻¹' Ω) := by
  rw [isSubharmonicOn_iff] at hu ⊢
  have hcont : Continuous (fun y : E ↦ x + L (y - x)) :=
    continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))
  refine ⟨fun _ hz a ha ↦ (hcont.continuousWithinAt.tendsto_nhdsWithin
      (mapsTo_preimage _ _)).eventually (hu.1 _ hz a ha),
    fun _ hy ↦ hu.2.1 _ hy, fun z hz r hr hcb ↦ ?_⟩
  rw [sphereMean_comp_linearIsometryEquiv L x z r]
  refine hu.2.2 _ hz r hr fun w hw ↦ ?_
  have hmem : x + L.symm (w - x) ∈ closedBall z r := by
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    rw [show x + L.symm (w - x) - z = L.symm (w - (x + L (z - x))) by
      calc x + L.symm (w - x) - z = L.symm (w - x) - L.symm (L (z - x)) := by
            rw [L.symm_apply_apply]; abel
        _ = L.symm (w - (x + L (z - x))) := by rw [← map_sub]; congr 1; abel,
      L.symm.norm_map]; exact hw
  simpa [add_sub_cancel_left, L.apply_symm_apply] using hcb hmem

private theorem sphereMean_finrank_one [Nontrivial E] (hd1 : Module.finrank ℝ E = 1)
    {u : E → EReal} {x : E} {r : ℝ} (hfin : ∀ y ∈ sphere x r, u y < ⊤) (hr : 0 ≤ r)
    (e₀ : sphere (0 : E) 1) :
    sphereMean u x r =
      ((2⁻¹ : ℝ) : EReal) * (u (x + r • (e₀ : E)) + u (x - r • (e₀ : E))) := by
  classical
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let e₁ : sphere (0 : E) 1 := ⟨-(e₀ : E), by simp [mem_sphere_zero_iff_norm.mp e₀.2]⟩
  have he_ne : e₀ ≠ e₁ := fun h ↦ by
    have h2 : (e₀ : E) = 0 := (smul_eq_zero.mp (show (2 : ℝ) • (e₀ : E) = 0 by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (congrArg Subtype.val h))).resolve_left
      two_ne_zero
    simpa [h2] using mem_sphere_zero_iff_norm.mp e₀.2
  have hmem_pair : ∀ θ : sphere (0 : E) 1, θ = e₀ ∨ θ = e₁ := fun θ ↦ by
    rcases finrank_one_repr hd1 (e₀ : E) with ⟨he_r, he_n⟩
    rcases finrank_one_repr hd1 (θ : E) with ⟨hθ_r, hθ_n⟩
    rw [mem_sphere_zero_iff_norm.mp e₀.2] at he_n; rw [mem_sphere_zero_iff_norm.mp θ.2] at hθ_n
    rcases (abs_eq (zero_le_one' ℝ)).mp he_n.symm with he | he <;>
      rcases (abs_eq (zero_le_one' ℝ)).mp hθ_n.symm with hθ | hθ
    · exact Or.inl (Subtype.ext (by rw [hθ_r, he_r, hθ, he]))
    · exact Or.inr (Subtype.ext (by change (θ : E) = -(e₀ : E); rw [hθ_r, he_r, hθ, he]; simp))
    · exact Or.inr (Subtype.ext (by change (θ : E) = -(e₀ : E); rw [hθ_r, he_r, hθ, he]; simp))
    · exact Or.inl (Subtype.ext (by rw [hθ_r, he_r, hθ, he]))
  have huniv : (univ : Set (sphere (0 : E) 1)) = {e₀} ∪ {e₁} := by
    ext θ; simpa [mem_union, mem_singleton_iff] using (hmem_pair θ).symm
  have hneg_map : σ {e₀} = σ {e₁} := by
    let mNeg : sphere (0 : E) 1 → sphere (0 : E) 1 :=
      Subtype.map (LinearIsometryEquiv.neg ℝ) fun v hv ↦ by simpa using hv
    have hm_m : Measurable mNeg :=
      (((LinearIsometryEquiv.neg ℝ).continuous.comp continuous_subtype_val).subtype_mk _).measurable
    rw [show ({e₀} : Set (sphere (0 : E) 1)) = mNeg ⁻¹' {e₁} by
        ext θ; simp [mNeg, e₁, Subtype.ext_iff, Subtype.map],
      ← Measure.map_apply hm_m (measurableSet_singleton e₁),
      (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure]
  have h0_meas : σ {e₀} = (2 : ℝ≥0∞)⁻¹ := by
    have hsum : 2 * σ {e₀} = 1 := by
      rw [two_mul]; nth_rw 2 [hneg_map]
      rw [← measure_union (disjoint_singleton.mpr he_ne) (measurableSet_singleton e₁), ← huniv,
        measure_univ]
    calc σ {e₀} = (2 : ℝ≥0∞)⁻¹ * (2 * σ {e₀}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]
  have hlint : ∀ g : sphere (0 : E) 1 → ℝ≥0∞,
      ∫⁻ θ, g θ ∂σ = (2 : ℝ≥0∞)⁻¹ * g e₀ + (2 : ℝ≥0∞)⁻¹ * g e₁ := fun g ↦ by
    rw [← setLIntegral_univ, huniv, lintegral_union (measurableSet_singleton e₁)
      (disjoint_singleton.mpr he_ne), lintegral_singleton, lintegral_singleton,
      ← hneg_map, h0_meas, mul_comm (g e₀), mul_comm (g e₁)]
  have he1_pt : x + r • (e₁ : E) = x - r • (e₀ : E) := by
    change x + r • (-(e₀ : E)) = x - r • (e₀ : E); simp [sub_eq_add_neg]
  have h0_lt : u (x + r • (e₀ : E)) < ⊤ := hfin _ (mem_sphere_add_smul hr e₀)
  have h1_lt : u (x - r • (e₀ : E)) < ⊤ := he1_pt ▸ hfin _ (mem_sphere_add_smul hr e₁)
  let M : ℝ := max (u (x + r • (e₀ : E))).toReal (u (x - r • (e₀ : E))).toReal
  have hle_M : ∀ θ : sphere (0 : E) 1, u (x + r • (θ : E)) ≤ (M : EReal) := fun θ ↦ by
    rcases hmem_pair θ with hθ | hθ
    · rw [hθ]; cases h : u (x + r • (e₀ : E)) with
      | bot => exact bot_le | top => exact absurd (h ▸ h0_lt) (lt_irrefl _)
      | coe a => exact EReal.coe_le_coe_iff.mpr (by simp [M, h])
    · rw [hθ, he1_pt]; cases h : u (x - r • (e₀ : E)) with
      | bot => exact bot_le | top => exact absurd (h ▸ h1_lt) (lt_irrefl _)
      | coe b => exact EReal.coe_le_coe_iff.mpr (by simp [M, h])
  have hm_all : Measurable (fun θ : sphere (0 : E) 1 ↦ u (x + r • (θ : E))) :=
    measurable_of_Iio fun _ ↦ (Set.Finite.subset (Set.toFinite ({e₀, e₁} : Set _))
      fun θ _ ↦ by simpa using hmem_pair θ).measurableSet
  rw [sphereMean_def, erealAverage_eq_sub_lintegral_deficit hm_all.aemeasurable
    (Eventually.of_forall hle_M), hlint, he1_pt]
  have hto : ∀ {t : ℝ}, 0 ≤ t → (t : EReal).toENNReal = ENNReal.ofReal t := fun ht ↦
    EReal.coe_ennreal_injective (by
      rw [EReal.coe_toENNReal (by exact_mod_cast ht), EReal.coe_ennreal_ofReal, max_eq_left ht])
  have h2pos : (0 : ℝ) < 2⁻¹ := by norm_num
  have htop_inv : (2 : ℝ≥0∞)⁻¹ * ⊤ = ⊤ :=
    ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  cases h0 : u (x + r • (e₀ : E)) <;> cases h1 : u (x - r • (e₀ : E)) <;>
    simp only [h0, h1] at h0_lt h1_lt ⊢
  case coe.coe a b =>
    have hMa : 0 ≤ M - a := sub_nonneg.mpr (by simp [M, h0])
    have hMb : 0 ≤ M - b := sub_nonneg.mpr (by simp [M, h1])
    rw [← EReal.coe_sub, ← EReal.coe_sub, hto hMa, hto hMb,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul h2pos.le, ← ENNReal.ofReal_mul h2pos.le,
      ← ENNReal.ofReal_add (mul_nonneg h2pos.le hMa) (mul_nonneg h2pos.le hMb),
      EReal.coe_ennreal_ofReal, max_eq_left (by positivity),
      ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_mul]
    congr 1; ring
  all_goals first
    | exact absurd ‹_ < ⊤› (lt_irrefl _)
    | simp [htop_inv, EReal.coe_mul_bot_of_pos h2pos]

section RotationalAverage

open Matrix (specialOrthogonalGroup)
open Matrix.SpecialOrthogonalGroup

private theorem continuous_so_toLinearIsometryEquiv_apply {d : ℕ} :
    Continuous (fun p : specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      toLinearIsometryEquiv p.1 p.2) :=
  (isBoundedBilinearMap_apply.continuous).comp
    ((Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp
      (continuous_subtype_val.subtype_mk _ : Continuous (Submonoid.inclusion
        (Matrix.specialUnitaryGroup_le_unitaryGroup (n := Fin d) (α := ℝ))))).prodMap continuous_id)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem limsup_le_of_upperSemicontinuousOn {u : E → EReal} {K : Set E}
    (hu : UpperSemicontinuousOn u K) {y : E} (hy : y ∈ K) {z : ℕ → E}
    (hzK : ∀ n, z n ∈ K) (hlim : Tendsto z atTop (𝓝 y)) :
    limsup (fun n ↦ u (z n)) atTop ≤ u y :=
  le_of_forall_gt_imp_ge_of_dense fun a ha ↦ by
    rw [Filter.limsup_eq]
    exact sInf_le (((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hlim
      (Eventually.of_forall hzK)).eventually (hu y hy a ha)).mono fun _ h ↦ h.le)

private def rotPoint {d : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (x : E)
    (g : specialOrthogonalGroup (Fin d) ℝ) (y : E) : E :=
  x + e.symm (toLinearIsometryEquiv g (e (y - x)))

private def rotAvg {d : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (u : E → EReal)
    (x y : E) : EReal :=
  erealAverage (haarProbMeasure d) (fun g ↦ u (rotPoint e x g y))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_rotPoint {d : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (x : E) :
    Continuous (fun p : specialOrthogonalGroup (Fin d) ℝ × E ↦ rotPoint e x p.1 p.2) :=
  continuous_const.add (e.symm.continuous.comp (continuous_so_toLinearIsometryEquiv_apply.comp
    (continuous_fst.prodMk (e.continuous.comp (continuous_snd.sub continuous_const)))))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem rotPoint_mem_closedBall {d : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {x y : E} {r : ℝ} (g : specialOrthogonalGroup (Fin d) ℝ) (hy : y ∈ closedBall x r) :
    rotPoint e x g y ∈ closedBall x r := by
  rw [mem_closedBall, dist_eq_norm, rotPoint, add_sub_cancel_left, e.symm.norm_map,
    (toLinearIsometryEquiv g).norm_map, e.norm_map]
  simpa [mem_closedBall, dist_eq_norm] using hy

private theorem rotAvg_eq_sphereMean {d : ℕ} (hd2 : 2 ≤ d)
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {u : E → EReal} {x y : E} (hyx : y ≠ x) (hu_m : Measurable u) :
    rotAvg e u x y = sphereMean u x ‖y - x‖ := by
  have _ : NeZero d := ⟨by omega⟩
  have hr : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  let η₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖y - x‖⁻¹ • e (y - x), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        e.norm_map, inv_mul_cancel₀ hr.ne']⟩
  have he_yx : e (y - x) = ‖y - x‖ • (η₀ : EuclideanSpace ℝ (Fin d)) := by
    change e (y - x) = ‖y - x‖ • (‖y - x‖⁻¹ • e (y - x))
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rcases exists_actSphere_northPole_eq (d := d) hd2 η₀ with ⟨g₀, hg₀⟩
  have hpt : ∀ g : specialOrthogonalGroup (Fin d) ℝ,
      rotPoint e x g y = x + ‖y - x‖ • e.symm (actSphere (g * g₀) (northPole d) :
        EuclideanSpace ℝ (Fin d)) :=
    fun g ↦ by rw [rotPoint, he_yx, map_smul, map_smul, actSphere_mul, hg₀, coe_actSphere]
  have hlint : ∀ F : EReal → ℝ≥0∞, Measurable F →
      (∫⁻ g, F (u (rotPoint e x g y)) ∂haarProbMeasure d) =
      ∫⁻ θ : sphere (0 : E) 1, F (u (x + ‖y - x‖ • (θ : E)))
        ∂TauCeti.Probability.uniformSphereMeasure E := fun F hF ↦ by
    simp_rw [hpt]
    let Φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞ :=
      fun η ↦ F (u (x + ‖y - x‖ • (e.symm (η : EuclideanSpace ℝ (Fin d)))))
    have hΦ_m : Measurable Φ := hF.comp (hu_m.comp (continuous_const.add
      (continuous_const.smul (e.symm.continuous.comp continuous_subtype_val))).measurable)
    have hcomp_m : Measurable (fun g : specialOrthogonalGroup (Fin d) ℝ ↦
        Φ (actSphere g (northPole d))) := hΦ_m.comp (continuous_actSphere_left _).measurable
    rw [MeasureTheory.lintegral_mul_right_eq_self (μ := haarProbMeasure d)
        (fun g ↦ Φ (actSphere g (northPole d))) g₀,
      lintegral_haarProbMeasure_eq_sphere_stabilizer hd2 hcomp_m.aemeasurable]
    have hinner : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫⁻ h, Φ (actSphere (sphereSection d hd2 η * stabilizerEmb (Nat.sub_le d 1) h)
          (northPole d)) ∂haarProbMeasure (d - 1)) = Φ η := fun η ↦ by
      have hc : ∀ h : specialOrthogonalGroup (Fin (d - 1)) ℝ,
          actSphere (sphereSection d hd2 η * stabilizerEmb (Nat.sub_le d 1) h) (northPole d) =
            η := fun h ↦ by
        rw [actSphere_mul, stabilizerEmb_actSphere_northPole (by omega),
          actSphere_sphereSection_northPole]
      simp_rw [hc, lintegral_const, measure_univ, mul_one]
    simp_rw [hinner]
    have hG_m : Measurable (fun θ : sphere (0 : E) 1 ↦ F (u (x + ‖y - x‖ • (θ : E)))) :=
      hF.comp (hu_m.comp (continuous_const.add
        (continuous_const.smul continuous_subtype_val)).measurable)
    have hm_m : Measurable (Subtype.map e.symm (fun v hv ↦ by simpa using hv) :
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : E) 1) :=
      ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable
    rw [← e.symm.map_uniformSphereMeasure, lintegral_map hG_m hm_m]; rfl
  rw [rotAvg, sphereMean_def, erealAverage_def, erealAverage_def]
  congr 1 <;> congr 1
  · exact hlint EReal.toENNReal measurable_toENNReal
  · exact hlint (fun z ↦ (-z).toENNReal) (measurable_toENNReal.comp measurable_neg)

omit [FiniteDimensional ℝ E] in
private theorem rotAvg_usc {d : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {u u_ext : E → EReal} {x : E} {r₂ M : ℝ}
    (husc : UpperSemicontinuousOn u (closedBall x r₂)) (hm_ext : Measurable u_ext)
    (heq : ∀ y ∈ closedBall x r₂, u_ext y = u y) (hM : ∀ y : E, u_ext y ≤ (M : EReal)) :
    UpperSemicontinuousOn (rotAvg e u_ext x) (closedBall x r₂) := by
  intro y hy a ha; by_contra hnot
  have hfreq : ∀ n : ℕ, ∃ z ∈ closedBall x r₂, dist z y < 1 / ((n : ℝ) + 1) ∧
      a ≤ rotAvg e u_ext x z := fun n ↦ by
    by_contra hall; push Not at hall
    exact hnot (Filter.mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds y (by positivity)))
      fun z ⟨hz1, hz2⟩ ↦ hall z hz1 hz2)
  choose z hzK hzdist hza using hfreq
  have hlim : Tendsto z atTop (𝓝 y) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ (hzdist n).trans (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)⟩
  have hm_z : ∀ w : E, AEMeasurable (fun g ↦ u_ext (rotPoint e x g w)) (haarProbMeasure d) :=
    fun w ↦ (hm_ext.comp ((continuous_rotPoint e x).comp
      (continuous_id.prodMk continuous_const)).measurable).aemeasurable
  have ha_le : a ≤ limsup (fun n ↦ rotAvg e u_ext x (z n)) atTop := by
    rw [Filter.limsup_eq]
    exact le_sInf fun _ hb ↦ by rcases hb.exists with ⟨n, hn⟩; exact (hza n).trans hn
  have hpt_le : ∀ g : specialOrthogonalGroup (Fin d) ℝ,
      limsup (fun n ↦ u_ext (rotPoint e x g (z n))) atTop ≤ u_ext (rotPoint e x g y) := fun g ↦ by
    rw [show (fun n ↦ u_ext (rotPoint e x g (z n))) = fun n ↦ u (rotPoint e x g (z n)) from
      funext fun n ↦ heq _ (rotPoint_mem_closedBall e g (hzK n)),
      heq _ (rotPoint_mem_closedBall e g hy)]
    exact limsup_le_of_upperSemicontinuousOn husc (rotPoint_mem_closedBall e g hy)
      (fun n ↦ rotPoint_mem_closedBall e g (hzK n))
      ((((continuous_rotPoint e x).comp
        (continuous_const.prodMk continuous_id)).tendsto y).comp hlim)
  have hlim_m : AEMeasurable (fun g ↦ limsup (fun n ↦ u_ext (rotPoint e x g (z n))) atTop)
      (haarProbMeasure d) := by
    rw [show (fun g ↦ limsup (fun n ↦ u_ext (rotPoint e x g (z n))) atTop) =
        fun g ↦ ⨅ N : ℕ, ⨆ k : ℕ, u_ext (rotPoint e x g (z (N + k))) by
      ext g; rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact iInf_congr fun N ↦ le_antisymm
        (iSup₂_le fun n hn ↦ (Nat.add_sub_of_le hn) ▸
          le_iSup (fun k ↦ u_ext (rotPoint e x g (z (N + k)))) (n - N))
        (iSup_le fun k ↦ le_iSup₂_of_le (N + k) (Nat.le_add_right N k) le_rfl)]
    exact AEMeasurable.iInf fun N ↦ AEMeasurable.iSup fun k ↦ hm_z (z (N + k))
  exact not_lt_of_ge ((ha_le.trans (limsup_erealAverage_le (fun n ↦ hm_z (z n)) (M := M)
    (fun _ ↦ Eventually.of_forall fun _ ↦ hM _))).trans
    (erealAverage_mono_ae hlim_m (hm_z y)
      (Eventually.of_forall fun _ ↦ hM _) (Eventually.of_forall hpt_le))) ha

private theorem measurable_rotSphereMean [Nontrivial E] {d : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) {u_ext : E → EReal} {x z : E} {ρ M : ℝ}
    (hm_ext : Measurable u_ext) (hM : ∀ y : E, u_ext y ≤ (M : EReal)) :
    Measurable (fun g : specialOrthogonalGroup (Fin d) ℝ ↦
      erealAverage (TauCeti.Probability.uniformSphereMeasure E)
        (fun θ : sphere (0 : E) 1 ↦ u_ext (rotPoint e x g (z + ρ • (θ : E))))) := by
  have hjoint : Measurable (fun p : specialOrthogonalGroup (Fin d) ℝ × sphere (0 : E) 1 ↦
      u_ext (rotPoint e x p.1 (z + ρ • (p.2 : E)))) :=
    hm_ext.comp ((continuous_rotPoint e x).comp (continuous_fst.prodMk (continuous_const.add
      (continuous_const.smul (continuous_subtype_val.comp continuous_snd))))).measurable
  simp_rw [show ∀ g : specialOrthogonalGroup (Fin d) ℝ,
      erealAverage (TauCeti.Probability.uniformSphereMeasure E)
        (fun θ : sphere (0 : E) 1 ↦ u_ext (rotPoint e x g (z + ρ • (θ : E)))) =
      (M : EReal) - ((∫⁻ θ : sphere (0 : E) 1,
        ((M : EReal) - u_ext (rotPoint e x g (z + ρ • (θ : E)))).toENNReal
        ∂TauCeti.Probability.uniformSphereMeasure E : ℝ≥0∞) : EReal) from fun g ↦
    erealAverage_eq_sub_lintegral_deficit
      (hjoint.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Eventually.of_forall fun _ ↦ hM _)]
  exact (measurable_ereal_coe_sub M).comp (continuous_coe_ennreal_ereal.measurable.comp
    (measurable_toENNReal.comp ((measurable_ereal_coe_sub M).comp hjoint)).lintegral_prod_right')

private theorem rotAvg_isSubharmonicOn [Nontrivial E] {d : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) {u u_ext : E → EReal} {Ω : Set E} {x : E} {r₂ M : ℝ}
    (hu : IsSubharmonicOn u Ω) (hcb : closedBall x r₂ ⊆ Ω)
    (hm_ext : Measurable u_ext) (heq : ∀ y ∈ closedBall x r₂, u_ext y = u y)
    (hM : ∀ y : E, u_ext y ≤ (M : EReal)) :
    IsSubharmonicOn (rotAvg e u_ext x) (closedBall x r₂) := by
  have hu' := isSubharmonicOn_iff.mp hu
  have hm_w : ∀ w : E, AEMeasurable (fun g ↦ u_ext (rotPoint e x g w)) (haarProbMeasure d) :=
    fun w ↦ (hm_ext.comp ((continuous_rotPoint e x).comp
      (continuous_id.prodMk continuous_const)).measurable).aemeasurable
  rw [isSubharmonicOn_iff]
  refine ⟨rotAvg_usc e (hu'.1.mono hcb) hm_ext heq hM, fun y _ ↦
    (erealAverage_le_coe (hm_w y)
      (Eventually.of_forall fun _ ↦ hM _)).trans_lt (EReal.coe_lt_top M),
    fun z hz ρ hρ hcbz ↦ ?_⟩
  have hjoint : Measurable (fun p : sphere (0 : E) 1 × specialOrthogonalGroup (Fin d) ℝ ↦
      u_ext (rotPoint e x p.2 (z + ρ • (p.1 : E)))) :=
    hm_ext.comp ((continuous_rotPoint e x).comp (continuous_snd.prodMk (continuous_const.add
      (continuous_const.smul (continuous_subtype_val.comp continuous_fst))))).measurable
  rw [sphereMean_def, rotAvg]
  change erealAverage (haarProbMeasure d) (fun g ↦ u_ext (rotPoint e x g z)) ≤
    erealAverage (TauCeti.Probability.uniformSphereMeasure E)
      (fun θ ↦ erealAverage (haarProbMeasure d) (fun g ↦ u_ext (rotPoint e x g (z + ρ • (θ : E)))))
  rw [erealAverage_prod_swap hjoint (fun _ _ ↦ hM _)]
  refine erealAverage_mono_ae (hm_w z) (measurable_rotSphereMean e hm_ext hM).aemeasurable
    (Eventually.of_forall fun g ↦ erealAverage_le_coe
      (hjoint.comp (measurable_id.prodMk measurable_const)).aemeasurable
      (Eventually.of_forall fun _ ↦ hM _)) (Eventually.of_forall fun g ↦ ?_)
  let L : E ≃ₗᵢ[ℝ] E := e.trans ((toLinearIsometryEquiv g).trans e.symm)
  have hcongr_g : erealAverage (TauCeti.Probability.uniformSphereMeasure E)
        (fun θ : sphere (0 : E) 1 ↦ u_ext (rotPoint e x g (z + ρ • (θ : E)))) =
      sphereMean (fun y ↦ u (x + L (y - x))) z ρ := by
    rw [sphereMean_def]
    exact erealAverage_congr_ae (Eventually.of_forall fun θ ↦ heq _
      (rotPoint_mem_closedBall e g (hcbz (mem_closedBall_add_smul hρ.le le_rfl θ))))
  rw [heq _ (rotPoint_mem_closedBall e g hz), hcongr_g]
  exact (isSubharmonicOn_iff.mp (isSubharmonicOn_comp_rotate L x hu)).2.2 z
    (hcb (rotPoint_mem_closedBall e g hz)) ρ hρ
    (fun w hw ↦ hcb (rotPoint_mem_closedBall e g (hcbz hw)))

end RotationalAverage

private theorem sphereMean_hadamard_real_bound [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) {x : E} {r₁ r r₂ : ℝ}
    (hr₁ : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂) (hcb : closedBall x r₂ ⊆ Ω)
    {t : ℝ} (hscale : fundamentalRadialScale (Module.finrank ℝ E) r =
      (1 - t) * fundamentalRadialScale (Module.finrank ℝ E) r₁ +
        t * fundamentalRadialScale (Module.finrank ℝ E) r₂)
    {m₁ m₂ : ℝ} (hm₁ : sphereMean u x r₁ ≤ (m₁ : EReal))
    (hm₂ : sphereMean u x r₂ ≤ (m₂ : EReal)) :
    sphereMean u x r ≤ (((1 - t) * m₁ + t * m₂ : ℝ) : EReal) := by
  classical
  set d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  have hr : 0 < r := hr₁.trans h1
  have hr₂ : 0 < r₂ := hr.trans h2
  have hu' := isSubharmonicOn_iff.mp hu
  have hrad_sub : ∃ v : E → EReal, IsSubharmonicOn v (closedBall x r₂) ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ r₂ → ∀ y ∈ sphere x ρ, v y = sphereMean u x ρ := by
    by_cases hd1 : d = 1
    · refine ⟨fun y ↦ ((2⁻¹ : ℝ) : EReal) * (u y + u (x + -(y - x))),
        ((hu.mono hcb).add ((isSubharmonicOn_comp_rotate (LinearIsometryEquiv.neg ℝ) x hu).mono
          fun y hy ↦ hcb (by
            change dist (x + -(y - x)) x ≤ r₂
            rw [dist_eq_norm, add_sub_cancel_left, norm_neg]
            simpa [mem_closedBall, dist_eq_norm] using hy))).const_mul
          (by norm_num), fun {ρ} hρ hρ2 y hy ↦ ?_⟩
      have hn : ‖y - x‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hy
      let θy : sphere (0 : E) 1 := ⟨ρ⁻¹ • (y - x), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
          hn, inv_mul_cancel₀ hρ.ne']⟩
      have hρy : ρ • (θy : E) = y - x := by
        change ρ • (ρ⁻¹ • (y - x)) = y - x; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      rw [sphereMean_finrank_one hd1 (fun z hz ↦ hu'.2.1 z (hcb (closedBall_subset_closedBall hρ2
        (sphere_subset_closedBall hz)))) hρ.le θy, hρy, add_sub_cancel, sub_eq_add_neg]
    · have hd2 : 2 ≤ d := by omega
      let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
      rcases exists_upperBound_of_uscOn_compact (isCompact_closedBall x r₂) (hu'.1.mono hcb)
          (fun y hy ↦ hu'.2.1 y (hcb hy)) with ⟨M, hM⟩
      let u_ext : E → EReal := fun y ↦ if y ∈ closedBall x r₂ then u y else ⊥
      have hm_ext := measurable_ext_of_uscOn isClosed_closedBall.measurableSet (hu'.1.mono hcb)
      have hu_ext_eq : ∀ y ∈ closedBall x r₂, u_ext y = u y := fun y hy ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hy h
      have hu_ext_le : ∀ y : E, u_ext y ≤ (M : EReal) := fun y ↦ by
        dsimp only [u_ext]; split_ifs with hy <;> [exact hM y hy; exact bot_le]
      refine ⟨rotAvg e u_ext x, rotAvg_isSubharmonicOn e hu hcb hm_ext hu_ext_eq hu_ext_le,
        fun {ρ} hρ hρ2 y hy ↦ ?_⟩
      have hn : ‖y - x‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hy
      have hyx : y ≠ x := fun h ↦ by rw [h, sub_self, norm_zero] at hn; linarith
      rw [rotAvg_eq_sphereMean hd2 e hyx hm_ext, hn, sphereMean_def, sphereMean_def]
      exact erealAverage_congr_ae (Eventually.of_forall fun θ ↦
        hu_ext_eq _ (mem_closedBall_add_smul hρ.le hρ2 θ))
  rcases hrad_sub with ⟨v, hv_sub, hv_val⟩
  let φ : ℝ → ℝ := fundamentalRadialScale d
  have hden : φ r₂ - φ r₁ ≠ 0 :=
    (sub_pos.mpr (strictMonoOn_fundamentalRadialScale hd hr₁ hr₂ (h1.trans h2))).ne'
  let b : ℝ := (m₂ - m₁) / (φ r₂ - φ r₁)
  let a : ℝ := m₁ - b * φ r₁
  let H : E → ℝ := fun y ↦ a + b * φ ‖y - x‖
  have hH_r₁ : ∀ y ∈ sphere x r₁, H y = m₁ := fun y hy ↦ by
    simp only [H, show ‖y - x‖ = r₁ by simpa [mem_sphere, dist_eq_norm] using hy, a]; ring
  have hH_r₂ : ∀ y ∈ sphere x r₂, H y = m₂ := fun y hy ↦ by
    simp only [H, show ‖y - x‖ = r₂ by simpa [mem_sphere, dist_eq_norm] using hy, a, b]
    field_simp [hden]; ring
  have hH_r : ∀ y ∈ sphere x r, H y = (1 - t) * m₁ + t * m₂ := fun y hy ↦ by
    have hn : ‖y - x‖ = r := by simpa [mem_sphere, dist_eq_norm] using hy
    have hdiff : φ r - φ r₁ = t * (φ r₂ - φ r₁) := by dsimp only [φ]; linarith [hscale]
    calc H y = m₁ + b * (φ r - φ r₁) := by simp only [H, hn, a]; ring
      _ = (1 - t) * m₁ + t * m₂ := by rw [hdiff]; dsimp only [b]; field_simp [hden]; ring
  let A : Set E := (closedBall x r₁)ᶜ ∩ ball x r₂
  have hA_open : IsOpen A := isClosed_closedBall.isOpen_compl.inter isOpen_ball
  have hclA : closure A ⊆ (ball x r₁)ᶜ ∩ closedBall x r₂ :=
    closure_minimal (inter_subset_inter (compl_subset_compl.mpr ball_subset_closedBall)
      ball_subset_closedBall) (isOpen_ball.isClosed_compl.inter isClosed_closedBall)
  have hfrA : frontier A ⊆ sphere x r₁ ∪ sphere x r₂ := fun y hy ↦ by
    rw [frontier, hA_open.interior_eq] at hy; have hy1 := hclA hy.1
    rcases eq_or_lt_of_le (le_of_not_gt (show ¬dist y x < r₁ from hy1.1)) with h_eq | h_lt
    · exact Or.inl (mem_sphere.mpr h_eq.symm)
    · rcases eq_or_lt_of_le (mem_closedBall.mp hy1.2) with h_eq | h_lt2
      · exact Or.inr (mem_sphere.mpr h_eq)
      · exact absurd ⟨by simpa [mem_closedBall] using not_le_of_gt h_lt, h_lt2⟩ hy.2
  have hH_harm : HarmonicOnNhd H A :=
    (harmonicOnNhd_const a).add (((harmonicOnNhd_fundamentalRadialScale x).mono
      (fun y hy (heq : y = x) ↦ (heq ▸ hy.1) (mem_closedBall_self hr₁.le))).const_smul (c := b))
  have hH_cont : ContinuousOn H (closure A) :=
    continuousOn_const.add (continuousOn_const.mul ((continuousOn_fundamentalRadialScale d).comp
      (continuous_id.sub continuous_const).norm.continuousOn fun y hy ↦
      hr₁.trans_le (dist_eq_norm y x ▸ le_of_not_gt (show ¬dist y x < r₁ from (hclA hy).1))))
  rcases NormedSpace.sphere_nonempty (E := E).mpr (zero_le_one' ℝ) with ⟨v₀, hv₀⟩
  let e₀ : sphere (0 : E) 1 := ⟨v₀, hv₀⟩
  have hy₀_sph : x + r • (e₀ : E) ∈ sphere x r := mem_sphere_add_smul hr.le e₀
  have hy₀_A : x + r • (e₀ : E) ∈ A :=
    ⟨by simpa [mem_closedBall, mem_sphere.mp hy₀_sph] using h1, mem_ball_add_smul hr.le h2 e₀⟩
  have hv' := isSubharmonicOn_iff.mp hv_sub
  have hle := subharmonic_le_harmonic_on_closure hA_open (isBounded_ball.subset inter_subset_right)
    (hv_sub.mono (subset_closure.trans (hclA.trans inter_subset_right)))
    (hv'.1.mono (hclA.trans inter_subset_right)) (fun y hy ↦ hv'.2.1 y ((hclA hy).2))
    hH_harm hH_cont (fun y hy ↦ by
      rcases hfrA hy with hy1 | hy2
      · rw [hv_val hr₁ (h1.trans h2).le y hy1, hH_r₁ y hy1]; exact hm₁
      · rw [hv_val hr₂ le_rfl y hy2, hH_r₂ y hy2]; exact hm₂)
    (x + r • (e₀ : E)) (subset_closure hy₀_A)
  rwa [hv_val hr h2.le _ hy₀_sph, hH_r _ hy₀_sph] at hle

/-- **Hadamard Three-Spheres Convexity** for spherical means of subharmonic functions:
`r ↦ sphereMean u x r` is convex as a function of `fundamentalRadialScale (finrank ℝ E) r`. -/
theorem sphereMean_hadamard_convex [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) {x : E} {r₁ r r₂ : ℝ}
    (hr₁ : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂) (hcb : closedBall x r₂ ⊆ Ω)
    {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 1)
    (hscale : fundamentalRadialScale (Module.finrank ℝ E) r =
      (1 - t) * fundamentalRadialScale (Module.finrank ℝ E) r₁ +
        t * fundamentalRadialScale (Module.finrank ℝ E) r₂) :
    sphereMean u x r ≤
      ((1 - t : ℝ) : EReal) * sphereMean u x r₁ + (t : EReal) * sphereMean u x r₂ := by
  set d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  have hr : 0 < r := hr₁.trans h1
  have hr₂ : 0 < r₂ := hr.trans h2
  have hφ1 := strictMonoOn_fundamentalRadialScale hd hr₁ hr h1
  have hφ2 := strictMonoOn_fundamentalRadialScale hd hr hr₂ h2
  have hdiff_pos : 0 < fundamentalRadialScale d r₂ - fundamentalRadialScale d r₁ :=
    sub_pos.mpr (hφ1.trans hφ2)
  have ht0 : 0 < t := pos_of_mul_pos_left
    (by linarith : 0 < t * (fundamentalRadialScale d r₂ - fundamentalRadialScale d r₁)) hdiff_pos.le
  have ht1 : 0 < 1 - t := pos_of_mul_pos_left
    (by linarith : 0 < (1 - t) * (fundamentalRadialScale d r₂ - fundamentalRadialScale d r₁))
    hdiff_pos.le
  have hu' := isSubharmonicOn_iff.mp hu
  rcases exists_upperBound_of_uscOn_compact (isCompact_closedBall x r₂) (hu'.1.mono hcb)
      (fun y hy ↦ hu'.2.1 y (hcb hy)) with ⟨M, hM⟩
  have hle_M : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ r₂ → sphereMean u x ρ ≤ (M : EReal) := fun hρ hρ2 ↦ by
    rw [sphereMean_def]
    exact erealAverage_le_coe (measurable_sphere_of_uscOn
      (hu'.1.mono ((sphere_subset_closedBall.trans (closedBall_subset_closedBall hρ2)).trans hcb))
      hρ.le).aemeasurable (Eventually.of_forall fun θ ↦ hM _ (mem_closedBall_add_smul hρ.le hρ2 θ))
  have hlt1 := (hle_M hr₁ (h1.trans h2).le).trans_lt (EReal.coe_lt_top M)
  have hlt2 := (hle_M hr₂ le_rfl).trans_lt (EReal.coe_lt_top M)
  have hle_bot : (∀ B : ℝ, sphereMean u x r ≤ (B : EReal)) → sphereMean u x r ≤ ⊥ := fun hB ↦
    le_of_forall_gt_imp_ge_of_dense fun a ha ↦ by
      cases a with
      | bot => exact absurd ha (lt_irrefl _) | top => exact le_top | coe B => exact hB B
  cases hs1 : sphereMean u x r₁ with
  | top => exact absurd (hs1 ▸ hlt1) (lt_irrefl _)
  | bot =>
    rw [EReal.coe_mul_bot_of_pos ht1, show (⊥ : EReal) + (t : EReal) * sphereMean u x r₂ = ⊥ by
      cases hs2 : sphereMean u x r₂ with
      | top => exact absurd (hs2 ▸ hlt2) (lt_irrefl _)
      | bot => rw [EReal.coe_mul_bot_of_pos ht0]; rfl
      | coe m₂ => rw [← EReal.coe_mul]; exact EReal.bot_add _]
    exact hle_bot fun B ↦ by
      have hbd := sphereMean_hadamard_real_bound hu hr₁ h1 h2 hcb hscale
        (m₁ := (B - t * M) / (1 - t)) (m₂ := M) (hs1 ▸ bot_le) (hle_M hr₂ le_rfl)
      rwa [show (1 - t) * ((B - t * M) / (1 - t)) + t * M = B by field_simp [ht1.ne']; ring] at hbd
  | coe m₁ =>
    cases hs2 : sphereMean u x r₂ with
    | top => exact absurd (hs2 ▸ hlt2) (lt_irrefl _)
    | bot =>
      rw [EReal.coe_mul_bot_of_pos ht0, ← EReal.coe_mul, EReal.add_bot]
      exact hle_bot fun B ↦ by
        have hbd := sphereMean_hadamard_real_bound hu hr₁ h1 h2 hcb hscale
          (m₁ := m₁) (m₂ := (B - (1 - t) * m₁) / t) (hs1 ▸ le_rfl) (hs2 ▸ bot_le)
        rwa [show (1 - t) * m₁ + t * ((B - (1 - t) * m₁) / t) = B by
          field_simp [ht0.ne']; ring] at hbd
    | coe m₂ =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact sphereMean_hadamard_real_bound hu hr₁ h1 h2 hcb hscale (hs1 ▸ le_rfl) (hs2 ▸ le_rfl)

/-- Combined monotonicity of spherical and ball means, comparison `ballMean ≤ sphereMean`, and
Hadamard three-spheres convexity of spherical means in the fundamental radial coordinate. -/
theorem ballMean_monotone_and_logRadiusConvex [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) (x : E) :
    (∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → closedBall x r₂ ⊆ Ω →
        sphereMean u x r₁ ≤ sphereMean u x r₂) ∧
      (∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → closedBall x r₂ ⊆ Ω →
        ballMean u x r₁ ≤ ballMean u x r₂) ∧
      (∀ {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
        ballMean u x r ≤ sphereMean u x r) ∧
      (∀ {r₁ r r₂ t : ℝ}, 0 < r₁ → r₁ < r → r < r₂ → closedBall x r₂ ⊆ Ω →
        t ∈ Icc (0 : ℝ) 1 →
        fundamentalRadialScale (Module.finrank ℝ E) r =
          (1 - t) * fundamentalRadialScale (Module.finrank ℝ E) r₁ +
            t * fundamentalRadialScale (Module.finrank ℝ E) r₂ →
        sphereMean u x r ≤
          ((1 - t : ℝ) : EReal) * sphereMean u x r₁ + (t : EReal) * sphereMean u x r₂) :=
  ⟨fun hr₁ h12 hcb ↦ sphereMean_mono hu hr₁ h12 hcb,
   fun hr₁ h12 hcb ↦ ballMean_mono hu hr₁ h12 hcb,
   fun hr hcb ↦ ballMean_le_sphereMean hu hr hcb,
   fun hr₁ h1 h2 hcb ht hscale ↦ sphereMean_hadamard_convex hu hr₁ h1 h2 hcb ht hscale⟩

/-! ### 4. Exact $C^2$ Characterization -/

private theorem integrable_sphere_of_continuousOn {f : E → ℝ} {x : E} {r : ℝ}
    (hr : 0 ≤ r) (hf : ContinuousOn f (closedBall x r)) :
    Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (TauCeti.Probability.uniformSphereMeasure E) :=
  (hf.comp_continuous (continuous_const.add (continuous_const.smul continuous_subtype_val))
    fun θ ↦ mem_closedBall_add_smul hr le_rfl θ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Exact $C^2$ characterization of subharmonicity**: a $C^2$ real-valued function `u` on an open
set `Ω` is subharmonic on `Ω` if and only if its Laplacian satisfies `0 ≤ Δ u x` for all
`x ∈ Ω`. -/
theorem c2_isSubharmonic_iff_laplacian_nonneg [Nontrivial E] {u : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    IsSubharmonicOn (fun x ↦ (u x : EReal)) Ω ↔ ∀ x ∈ Ω, 0 ≤ Δ u x := by
  constructor
  · intro hsub x₀ hx₀; by_contra hneg; push Not at hneg
    set d := Module.finrank ℝ E
    have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    let ε : ℝ := -Δ u x₀ / (4 * (d : ℝ))
    have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
    have hlt0 : Δ u x₀ < -2 * (d : ℝ) * ε := by simp only [ε]; field_simp; linarith
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem
      (((hu.continuousOn_laplacian hΩ).continuousAt (hΩ.mem_nhds hx₀)
        ).preimage_mem_nhds (Iio_mem_nhds hlt0)) (hΩ.mem_nhds hx₀)) with ⟨R, hR, hRsub⟩
    let r : ℝ := R / 2
    have hr : 0 < r := half_pos hR
    have hcb : closedBall x₀ r ⊆ Ω :=
      fun y hy ↦ (hRsub (closedBall_subset_ball (half_lt_self hR) hy)).2
    have hΔ_ball : ∀ y ∈ ball x₀ r, Δ u y < -2 * (d : ℝ) * ε := fun y hy ↦
      (hRsub (ball_subset_ball (half_lt_self hR).le hy)).1
    let w : E → ℝ := fun y ↦ -u y - ε * ‖y‖ ^ 2
    have hq_cd : ContDiff ℝ 2 (fun y : E ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
    have hw_Δ : ∀ y ∈ ball x₀ r, 0 ≤ Δ w y := fun y hy ↦ by
      have h1 : Δ w y = Δ (-u) y - Δ (ε • fun z : E ↦ ‖z‖ ^ 2) y := by
        rw [show w = (-u) - (ε • fun z : E ↦ ‖z‖ ^ 2) from funext fun _ ↦ rfl]
        exact (hu.contDiffAt (hΩ.mem_nhds (hcb (ball_subset_closedBall hy)))).neg.laplacian_sub
          (hq_cd.contDiffAt.const_smul ε)
      have h3 : Δ (ε • fun z : E ↦ ‖z‖ ^ 2) y = ε * Δ (fun z : E ↦ ‖z‖ ^ 2) y := by
        simpa [smul_eq_mul] using laplacian_smul ε (hq_cd.contDiffAt (x := y))
      rw [h1, show Δ (-u) y = -Δ u y by rw [laplacian_neg]; rfl, h3, TauCeti.laplacian_norm_sq y]
      linarith [hΔ_ball y hy]
    have havg_w := TauCeti.le_average_toSphere_of_laplacian_nonneg (μ := (volume : Measure E))
      ((hu.mono (ball_subset_closedBall.trans hcb)).neg.sub (contDiffOn_const.mul hq_cd.contDiffOn))
      ((hu.continuousOn.mono hcb).neg.sub
        (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)) hw_Δ hr.le
    have hint_u := integrable_sphere_of_continuousOn hr.le (hu.continuousOn.mono hcb)
    have hint_q := integrable_sphere_of_continuousOn (f := fun y : E ↦ ‖y‖ ^ 2) (x := x₀) hr.le
      (continuous_norm.pow 2).continuousOn
    have havg_u : u x₀ ≤ ⨍ θ : sphere (0 : E) 1, u (x₀ + r • (θ : E))
        ∂(volume : Measure E).toSphere := by
      have h1 := (isSubharmonicOn_iff.mp hsub).2.2 x₀ hx₀ r hr hcb
      rwa [sphereMean_coe_of_integrable hint_u, EReal.coe_le_coe_iff] at h1
    have havg_q : (⨍ θ : sphere (0 : E) 1, ‖x₀ + r • (θ : E)‖ ^ 2
        ∂(volume : Measure E).toSphere) = ‖x₀‖ ^ 2 + r ^ 2 := by
      have h1 := sphereMean_norm_sq x₀ r
      rwa [sphereMean_coe_of_integrable hint_q, EReal.coe_eq_coe_iff] at h1
    have havg_eq : (⨍ θ : sphere (0 : E) 1, w (x₀ + r • (θ : E)) ∂(volume : Measure E).toSphere) =
        -(⨍ θ : sphere (0 : E) 1, u (x₀ + r • (θ : E)) ∂(volume : Measure E).toSphere) -
          ε * (⨍ θ : sphere (0 : E) 1, ‖x₀ + r • (θ : E)‖ ^ 2 ∂(volume : Measure E).toSphere) := by
      simp only [MeasureTheory.average, ← TauCeti.Probability.uniformSphereMeasure_def, w]
      rw [integral_sub (f := fun θ : sphere (0 : E) 1 ↦ -u (x₀ + r • (θ : E)))
        hint_u.neg (hint_q.const_mul ε), integral_neg, integral_const_mul]
    rw [havg_eq, havg_q] at havg_w; nlinarith [sq_pos_of_pos hr]
  · intro hΔ
    refine isSubharmonicOn_iff.mpr
      ⟨(continuous_coe_real_ereal.comp_continuousOn hu.continuousOn).upperSemicontinuousOn,
        fun _ _ ↦ EReal.coe_lt_top _, fun x _ r hr hcb ↦ ?_⟩
    rw [sphereMean_coe_of_integrable (integrable_sphere_of_continuousOn hr.le
      (hu.continuousOn.mono hcb)), EReal.coe_le_coe_iff]
    exact TauCeti.le_average_toSphere_of_laplacian_nonneg (μ := (volume : Measure E))
      (hu.mono (ball_subset_closedBall.trans hcb)) (hu.continuousOn.mono hcb)
      (fun y hy ↦ hΔ y (hcb (ball_subset_closedBall hy))) hr.le

/-! ### 5. Non-Vacuity Witnesses -/

/-- Non-$C^2$ subharmonic witness: `x ↦ max ⟪v, x⟫ 0` is subharmonic on `univ` for every `v : E`. -/
theorem isSubharmonicOn_max_inner_zero [Nontrivial E] (v : E) :
    IsSubharmonicOn (fun x : E ↦ max (⟪v, x⟫_ℝ : EReal) 0) univ :=
  (isSubharmonicOn_of_harmonicOnNhd fun x _ ↦ by simpa using harmonicAt_linear_inner v 0 x).max
    (isSubharmonicOn_const 0 (EReal.coe_lt_top 0) univ)

/-- Concrete $C^2$ Laplacian witness: `x ↦ ‖x‖^2` is subharmonic on `univ` with strictly positive
Laplacian everywhere in any nontrivial space. -/
theorem c2_norm_sq_laplacian_witness [Nontrivial E] :
    IsSubharmonicOn (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) univ ∧
      ∀ x : E, 0 < Δ (fun y : E ↦ ‖y‖ ^ 2) x := by
  have hpos : ∀ x : E, 0 < Δ (fun y : E ↦ ‖y‖ ^ 2) x := fun x ↦ by
    rw [TauCeti.laplacian_norm_sq x]
    exact mul_pos two_pos (Nat.cast_pos.mpr Module.finrank_pos)
  exact ⟨(c2_isSubharmonic_iff_laplacian_nonneg isOpen_univ (contDiff_norm_sq ℝ).contDiffOn).mpr
    fun x _ ↦ (hpos x).le, hpos⟩

/-- Non-vacuity witness for `subharmonic_strongMaximumPrinciple`: any global subharmonic function
attaining its maximum at the origin is constant. -/
theorem strongMaximumPrinciple_const_witness [Nontrivial E] {u : E → EReal}
    (hu : IsSubharmonicOn u univ) (hmax : ∀ y : E, u y ≤ u 0) :
    ∀ y : E, u y = u 0 :=
  fun y ↦ subharmonic_strongMaximumPrinciple isOpen_univ isPreconnected_univ hu (mem_univ 0)
    (fun z _ ↦ hmax z) y (mem_univ y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Concrete witness for `uscReg`: regularizing a function equal to `1` away from `0` and `0` at
`0` raises its value at `0` to `1`. -/
theorem uscReg_dirac_witness [Nontrivial E] [DecidableEq E] :
    uscReg (fun x : E ↦ if x = 0 then (0 : EReal) else (1 : EReal)) univ 0 = 1 := by
  rw [uscReg_def, nhdsWithin_univ, Filter.limsup_eq]
  refine le_antisymm (sInf_le (Eventually.of_forall fun y ↦ by split_ifs <;> norm_num))
    (le_sInf fun a ha ↦ ?_)
  rcases Metric.mem_nhds_iff.mp ha with ⟨δ, hδ, hsub⟩
  rcases NormedSpace.sphere_nonempty (E := E).mpr (zero_le_one : (0 : ℝ) ≤ 1) with ⟨v, hv⟩
  let y : E := (δ / 2) • v
  have hn : ‖y‖ = δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le, mem_sphere_zero_iff_norm.mp hv, mul_one]
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn; linarith
  have hy_ball : y ∈ ball (0 : E) δ := by rw [mem_ball_zero_iff, hn]; linarith
  simpa [hy_ne] using hsub hy_ball

end Subharmonic
