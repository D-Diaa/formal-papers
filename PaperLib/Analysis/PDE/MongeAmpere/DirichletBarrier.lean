module

public import PaperLib.Analysis.PDE.MongeAmpere.DomainBarriers

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Analysis.Convex.MongeAmpere.Convergence
public import TauCeti.Analysis.Convex.MongeAmpere.DirichletEnvelope

/-!
# Perron Monge–Ampère Dirichlet Barrier Vanishing on an Open Interior Subdomain

This module constructs the zero-boundary convex Monge–Ampère Perron envelope `h` on a bounded open
convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) for a finite measure `ν` supported on `Ω` that is dominated by
the Aleksandrov Monge–Ampère measure of a convex barrier `u₀ ∈ C(closure Ω)` (`u₀ = 0` on
`frontier Ω`) and vanishes on an open subset `V ⊆ Ω`.

We prove that `h := TauCeti.dirichletSubsolutionEnvelope volume ν Ω` satisfies:
1. `ConvexOn ℝ (closure Ω) h` and `ContinuousOn h (closure Ω)` with `h = 0` on `frontier Ω` and
   `u₀ ≤ h ≤ 0` on `closure Ω`;
2. `ν ≤ MA(h)` (via closure of subsolutions under pairwise `max`, approximation on a countable
   dense subset, uniform local Lipschitzness, `TauCeti.limsup_mongeAmpereMeasure_le`, and inner
   regularity of finite Borel measures on `ℝⁿ`);
3. `MA(h)(V) = 0` (via affine lifting on closed balls `closedBall z₀ r ⊆ V` and
   `TauCeti.measure_setOf_exists_ne_mem_subdifferential_eq_zero`).

## Main declarations

* `TauCeti.PDE.convexOn_lipschitz_on_closedBall`
* `TauCeti.PDE.dirichletSubsolutionEnvelope_props_of_barrier`
* `TauCeti.PDE.exists_section_annulus_barrier`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section Helpers

/-- Uniform Lipschitz bound on `closedBall x r` for a convex function bounded by `[m, M]` on
`closedBall x (2 * r) ⊆ Ω`. -/
theorem convexOn_lipschitz_on_closedBall {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ConvexOn ℝ Ω w) {x : EuclideanSpace ℝ (Fin n)} {r m M : ℝ}
    (hr : 0 < r) (hball : closedBall x (2 * r) ⊆ Ω)
    (hbd : ∀ z ∈ closedBall x (2 * r), m ≤ w z ∧ w z ≤ M) :
    ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, |w y - w z| ≤ ((M - m) / r) * ‖y - z‖ := by
  have hhalf : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      w y - w z ≤ ((M - m) / r) * ‖y - z‖ := fun y hy z hz ↦ by
    by_cases hyz : y = z
    · subst hyz; simp
    · set d : ℝ := ‖y - z‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
      set p : EuclideanSpace ℝ (Fin n) := y + (r / d) • (y - z)
      have hp_ball : p ∈ closedBall x (2 * r) := by
        rw [mem_closedBall, dist_eq_norm] at hy ⊢
        have hsub : p - x = (y - x) + (r / d) • (y - z) := by simp [p]; abel
        rw [hsub]
        have hsmul : ‖(r / d) • (y - z)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ r hd_pos.ne']
        linarith [norm_add_le (y - x) ((r / d) • (y - z))]
      have hz_ball : z ∈ closedBall x (2 * r) :=
        closedBall_subset_closedBall (by linarith) hz
      have hy_ball : y ∈ closedBall x (2 * r) :=
        closedBall_subset_closedBall (by linarith) hy
      have hcomb : y = (r / (r + d)) • z + (d / (r + d)) • p := by
        have hne : r + d ≠ 0 := by positivity
        have hp_eq : d • p = (r + d) • y - r • z := by
          simp only [p, smul_add, smul_smul, mul_div_cancel₀ r hd_pos.ne', add_smul, smul_sub]
          abel
        have h1 : (r + d) • ((r / (r + d)) • z + (d / (r + d)) • p) = (r + d) • y := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ r hne, mul_div_cancel₀ d hne, hp_eq]
          abel
        exact smul_right_injective _ hne h1.symm
      have hcv := hw.2 (hball hz_ball) (hball hp_ball)
        (show 0 ≤ r / (r + d) by positivity) (show 0 ≤ d / (r + d) by positivity)
        (by field_simp [show r + d ≠ 0 by positivity])
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
      have hmul := mul_le_mul_of_nonneg_left hcv (show 0 ≤ r + d by positivity)
      have hne : r + d ≠ 0 := by positivity
      have hrhs : (r + d) * (r / (r + d) * w z + d / (r + d) * w p) = r * w z + d * w p := by
        field_simp [hne]
      rw [hrhs] at hmul
      have hwp_le : w p - w y ≤ M - m := by linarith [(hbd p hp_ball).2, (hbd y hy_ball).1]
      have hr_le : r * (w y - w z) ≤ d * (M - m) := by
        have h1 : r * (w y - w z) ≤ d * (w p - w y) := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hwp_le hd_pos.le)
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
  intro y hy z hz
  refine abs_le.mpr ⟨?_, hhalf y hy z hz⟩
  have h2 := hhalf z hz y hy
  rw [norm_sub_rev] at h2
  linarith

/-- Pairwise maximum preserves `dirichletSubsolutions volume ν Ω` whenever `ν Ωᶜ = 0`. -/
private lemma max_mem_dirichletSubsolutions {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν_compl : ν Ωᶜ = 0) {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw₁ : w₁ ∈ TauCeti.dirichletSubsolutions volume ν Ω)
    (hw₂ : w₂ ∈ TauCeti.dirichletSubsolutions volume ν Ω) :
    (fun x ↦ max (w₁ x) (w₂ x)) ∈ TauCeti.dirichletSubsolutions volume ν Ω := by
  obtain ⟨hw₁_conv, hw₁_cont, hw₁_fr, hw₁_MA⟩ := (TauCeti.mem_dirichletSubsolutions volume ν).mp hw₁
  obtain ⟨hw₂_conv, hw₂_cont, hw₂_fr, hw₂_MA⟩ := (TauCeti.mem_dirichletSubsolutions volume ν).mp hw₂
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (w₁ x) (w₂ x)
  have hw_conv : ConvexOn ℝ (closure Ω) w := hw₁_conv.sup hw₂_conv
  have hw_cont : ContinuousOn w (closure Ω) := hw₁_cont.sup hw₂_cont
  have hw_fr : ∀ z ∈ frontier Ω, w z ≤ 0 := fun z hz ↦
    max_le (hw₁_fr z hz) (hw₂_fr z hz)
  refine (TauCeti.mem_dirichletSubsolutions volume ν).mpr ⟨hw_conv, hw_cont, hw_fr, ?_⟩
  refine Measure.le_iff.2 fun s hs ↦ ?_
  set A₁ : Set (EuclideanSpace ℝ (Fin n)) := (s ∩ Ω) ∩ {x | w₂ x ≤ w₁ x}
  set A₂ : Set (EuclideanSpace ℝ (Fin n)) := (s ∩ Ω) ∩ {x | w₁ x < w₂ x}
  have hA₂_open_Ω : IsOpen (Ω ∩ {x | w₁ x < w₂ x}) := by
    have hdiff : ContinuousOn (fun x ↦ w₁ x - w₂ x) Ω :=
      (hw₁_cont.mono subset_closure).sub (hw₂_cont.mono subset_closure)
    have heq : Ω ∩ {x | w₁ x < w₂ x} = Ω ∩ (fun x ↦ w₁ x - w₂ x) ⁻¹' Iio 0 := by
      ext x; simp
    rw [heq]
    exact hdiff.isOpen_inter_preimage hΩo isOpen_Iio
  have hA₂_meas : MeasurableSet A₂ := by
    have heq : A₂ = s ∩ (Ω ∩ {x | w₁ x < w₂ x}) := by ext x; simp [A₂, and_assoc]
    rw [heq]; exact hs.inter hA₂_open_Ω.measurableSet
  have hA₁_meas : MeasurableSet A₁ := by
    have heq : A₁ = (s ∩ Ω) \ A₂ := by
      ext x; simp only [A₁, A₂, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
      tauto
    rw [heq]; exact (hs.inter hΩo.measurableSet).diff hA₂_meas
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.2 fun x hx₁ hx₂ ↦
    not_lt_of_ge (show w₂ x ≤ w₁ x from hx₁.2) (show w₁ x < w₂ x from hx₂.2)
  have hunion : A₁ ∪ A₂ = s ∩ Ω := by
    ext x; simp only [A₁, A₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_or_gt (w₂ x) (w₁ x)).elim (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hlt ↦ Or.inr ⟨h, hlt⟩)⟩
  have hMA₁ : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (w₁ x : EReal) else ⊤) A₁ ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) A₁ := by
    rw [TauCeti.mongeAmpereMeasure_ite_apply volume hΩo (hw₁_conv.subset subset_closure hΩc)
        Measure.AbsolutelyContinuous.rfl hA₁_meas,
      TauCeti.mongeAmpereMeasure_ite_apply volume hΩo (hw_conv.subset subset_closure hΩc)
        Measure.AbsolutelyContinuous.rfl hA₁_meas]
    refine measure_mono ?_
    rintro y hy
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hy ⊢
    obtain ⟨x, hx, hsub⟩ := hy
    refine ⟨x, hx, fun x' hx' ↦ ?_⟩
    have hwx : w x = w₁ x := max_eq_left hx.1.2
    rw [hwx]
    exact (hsub x' hx').trans (le_max_left (w₁ x') (w₂ x'))
  have hMA₂ : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (w₂ x : EReal) else ⊤) A₂ ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) A₂ := by
    rw [TauCeti.mongeAmpereMeasure_ite_apply volume hΩo (hw₂_conv.subset subset_closure hΩc)
        Measure.AbsolutelyContinuous.rfl hA₂_meas,
      TauCeti.mongeAmpereMeasure_ite_apply volume hΩo (hw_conv.subset subset_closure hΩc)
        Measure.AbsolutelyContinuous.rfl hA₂_meas]
    refine measure_mono ?_
    rintro y hy
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hy ⊢
    obtain ⟨x, hx, hsub⟩ := hy
    refine ⟨x, hx, fun x' hx' ↦ ?_⟩
    have hwx : w x = w₂ x := max_eq_right hx.1.2.le
    rw [hwx]
    exact (hsub x' hx').trans (le_max_right (w₁ x') (w₂ x'))
  have hν_diff : ν (s \ Ω) = 0 := measure_mono_null (fun x hx ↦ hx.2) hν_compl
  have hν_eq : ν s = ν (s ∩ Ω) := by
    rw [← measure_inter_add_sdiff s hΩo.measurableSet, hν_diff, add_zero]
  calc ν s = ν (A₁ ∪ A₂) := by rw [hν_eq, hunion]
    _ = ν A₁ + ν A₂ := measure_union hdisj hA₂_meas
    _ ≤ TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (w₁ x : EReal) else ⊤) A₁ +
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (w₂ x : EReal) else ⊤) A₂ :=
        add_le_add (Measure.le_iff'.1 hw₁_MA A₁) (Measure.le_iff'.1 hw₂_MA A₂)
    _ ≤ TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) A₁ +
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) A₂ :=
        add_le_add hMA₁ hMA₂
    _ = TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) (s ∩ Ω) := by
        rw [← measure_union hdisj hA₂_meas, hunion]
    _ ≤ TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤) s :=
        measure_mono inter_subset_left

/-- Finite prefix maximum of a sequence of real-valued functions. -/
private def maxPrefix {E : Type*} (g : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => g 0
  | m + 1 => fun x ↦ max (maxPrefix g m x) (g (m + 1) x)

private lemma maxPrefix_mem_dirichletSubsolutions {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν_compl : ν Ωᶜ = 0) {g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} :
    ∀ m : ℕ, (∀ j ≤ m, g j ∈ TauCeti.dirichletSubsolutions volume ν Ω) →
      maxPrefix g m ∈ TauCeti.dirichletSubsolutions volume ν Ω
  | 0, hg => hg 0 le_rfl
  | m + 1, hg =>
    max_mem_dirichletSubsolutions hΩo hΩc hν_compl
      (maxPrefix_mem_dirichletSubsolutions hΩo hΩc hν_compl m fun j hj ↦
        hg j (Nat.le_succ_of_le hj))
      (hg (m + 1) le_rfl)

private lemma le_maxPrefix {E : Type*} (g : ℕ → E → ℝ) :
    ∀ m j : ℕ, j ≤ m → ∀ x : E, g j x ≤ maxPrefix g m x
  | 0, j, hj, x => by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0; exact le_rfl
  | m + 1, j, hj, x => by
    rcases Nat.of_le_succ hj with hjm | rfl
    · exact (le_maxPrefix g m j hjm x).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Existence of a sequence of Dirichlet subsolutions converging locally uniformly on `Ω` to the
Perron envelope `TauCeti.dirichletSubsolutionEnvelope volume ν Ω`. -/
private lemma exists_seq_dirichletSubsolutions_tendstoLocallyUniformlyOn {n : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin n))]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν_compl : ν Ωᶜ = 0)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : u₀ ∈ TauCeti.dirichletSubsolutions volume ν Ω) :
    ∃ G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, G k ∈ TauCeti.dirichletSubsolutions volume ν Ω) ∧
      TendstoLocallyUniformlyOn G (TauCeti.dirichletSubsolutionEnvelope volume ν Ω) atTop Ω := by
  set h := TauCeti.dirichletSubsolutionEnvelope volume ν Ω
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · refine ⟨fun _ ↦ u₀, fun _ ↦ hu₀, ?_⟩
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro _ _ _ hx
    exact hx.elim
  have _ : Nonempty Ω := hΩ_ne.to_subtype
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ (TopologicalSpace.denseSeq Ω j : _)
  have hd_mem : ∀ j, d j ∈ Ω := fun j ↦ (TopologicalSpace.denseSeq Ω j).2
  have hd_dense : ∀ x ∈ Ω, ∀ δ > 0, ∃ j, dist (d j) x < δ := fun x hx δ hδ ↦ by
    let U : Set Ω := {z : Ω | dist (z : EuclideanSpace ℝ (Fin n)) x < δ}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
    have hU_ne : U.Nonempty := ⟨⟨x, hx⟩, by simpa [U] using hδ⟩
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq Ω).exists_mem_open hU_open hU_ne
    exact ⟨j, hj⟩
  have hS_ne : (TauCeti.dirichletSubsolutions volume ν Ω).Nonempty := ⟨u₀, hu₀⟩
  have hex_w : ∀ j k : ℕ, ∃ w ∈ TauCeti.dirichletSubsolutions volume ν Ω,
      h (d j) - 1 / ((k : ℝ) + 1) < w (d j) := fun j k ↦ by
    have hlt : h (d j) - 1 / ((k : ℝ) + 1) < h (d j) := by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    dsimp only [h] at hlt
    rw [TauCeti.dirichletSubsolutionEnvelope_apply] at hlt
    obtain ⟨_, ⟨w, hw, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hS_ne.image _) hlt
    rw [← TauCeti.dirichletSubsolutionEnvelope_apply] at hgt
    exact ⟨w, hw, hgt⟩
  choose w hw_mem hw_gt using hex_w
  let G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ max (u₀ x) (maxPrefix (fun j ↦ w j k) k x)
  have hG_mem : ∀ k, G k ∈ TauCeti.dirichletSubsolutions volume ν Ω := fun k ↦
    max_mem_dirichletSubsolutions hΩo hΩc hν_compl hu₀
      (maxPrefix_mem_dirichletSubsolutions hΩo hΩc hν_compl k fun j _ ↦ hw_mem j k)
  have hG_lo : ∀ k, ∀ z ∈ closure Ω, u₀ z ≤ G k z := fun _ _ _ ↦ le_max_left _ _
  have hG_hi : ∀ k, ∀ z ∈ closure Ω, G k z ≤ h z := fun k z hz ↦
    TauCeti.le_dirichletSubsolutionEnvelope volume ν hΩo hΩc hΩb (hG_mem k) hz
  have hG_approx : ∀ k j, j ≤ k → h (d j) - 1 / ((k : ℝ) + 1) < G k (d j) := fun k j hjk ↦
    lt_of_lt_of_le (hw_gt j k) ((le_maxPrefix (fun i ↦ w i k) k j hjk (d j)).trans
      (le_max_right _ _))
  obtain ⟨xm, -, hxm_min⟩ := hΩb.isCompact_closure.exists_isMinOn
    (hΩ_ne.mono subset_closure) ((TauCeti.mem_dirichletSubsolutions volume ν).mp hu₀).2.1
  set m : ℝ := u₀ xm
  have hm_le : ∀ z ∈ closure Ω, m ≤ u₀ z := fun z hz ↦ hxm_min hz
  have hm_nonpos : m ≤ 0 := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    exact (hm_le x₀ (subset_closure hx₀)).trans
      (TauCeti.nonpos_of_mem_dirichletSubsolutions volume ν hΩo hΩc hΩb hu₀ (subset_closure hx₀))
  have hh_conv : ConvexOn ℝ Ω h :=
    (TauCeti.convexOn_dirichletSubsolutionEnvelope volume ν hΩo hΩc hΩb).subset
      subset_closure hΩc
  have hh_bd : ∀ z ∈ closure Ω, m ≤ h z ∧ h z ≤ 0 := fun z hz ↦
    ⟨(hm_le z hz).trans
      (TauCeti.le_dirichletSubsolutionEnvelope volume ν hΩo hΩc hΩb hu₀ hz),
      TauCeti.dirichletSubsolutionEnvelope_nonpos volume ν hΩo hΩc hΩb hz⟩
  refine ⟨G, hG_mem, Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx ↦ ?_⟩
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩo x hx
  set r : ℝ := R / 5
  have hr_pos : 0 < r := by positivity
  have hball4 : closedBall x (4 * r) ⊆ Ω := fun z hz ↦ by
    apply hR_sub
    rw [mem_ball]
    rw [mem_closedBall] at hz
    have hr_eq : r = R / 5 := rfl
    linarith
  have hball1 : closedBall x r ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hball4
  set L : ℝ := (0 - m) / (2 * r)
  have hL_nn : 0 ≤ L := div_nonneg (by linarith) (by positivity)
  have hh_lip : ∀ y ∈ closedBall x (2 * r), ∀ z ∈ closedBall x (2 * r),
      |h y - h z| ≤ L * ‖y - z‖ :=
    convexOn_lipschitz_on_closedBall hh_conv (r := 2 * r) (by positivity)
      (by simpa [show 2 * (2 * r) = 4 * r by ring] using hball4)
      (fun z hz ↦ hh_bd z (subset_closure (hball4 (by simpa [show 2 * (2 * r) = 4 * r by ring]
        using hz))))
  have hG_lip : ∀ k, ∀ y ∈ closedBall x (2 * r), ∀ z ∈ closedBall x (2 * r),
      |G k y - G k z| ≤ L * ‖y - z‖ := fun k ↦
    convexOn_lipschitz_on_closedBall
      (((TauCeti.mem_dirichletSubsolutions volume ν).mp (hG_mem k)).1.subset subset_closure hΩc)
      (r := 2 * r) (by positivity)
      (by simpa [show 2 * (2 * r) = 4 * r by ring] using hball4)
      (fun z hz ↦ by
        have hz_cl : z ∈ closure Ω :=
          subset_closure (hball4 (by simpa [show 2 * (2 * r) = 4 * r by ring] using hz))
        exact ⟨(hm_le z hz_cl).trans (hG_lo k z hz_cl),
          (hG_hi k z hz_cl).trans (hh_bd z hz_cl).2⟩)
  set δ : ℝ := min r (ε / (3 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min hr_pos (by positivity)
  have hδ_le_r : δ ≤ r := min_le_left _ _
  have hLδ_lt : L * δ < ε / 3 := by
    have h1 : δ ≤ ε / (3 * (L + 1)) := min_le_right _ _
    have h2 : L * δ ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left h1 hL_nn
    have h3 : L * (ε / (3 * (L + 1))) < ε / 3 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact lt_of_le_of_lt h2 h3
  have hex_j : ∀ y : closedBall x r, ∃ j : ℕ, dist (d j) y.1 < δ := fun y ↦
    hd_dense y.1 (hball1 y.2) δ hδ_pos
  choose jOf hjOf using hex_j
  have hcov : closedBall x r ⊆ ⋃ y : closedBall x r, ball (d (jOf y)) δ := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, by rw [mem_ball, dist_comm]; exact hjOf ⟨z, hz⟩⟩
  obtain ⟨T, hT_cov⟩ := (isCompact_closedBall x r).elim_finite_subcover
    (fun y : closedBall x r ↦ ball (d (jOf y)) δ) (fun _ ↦ isOpen_ball) hcov
  let N : ℕ := max (T.sup jOf) (Nat.ceil (3 / ε))
  refine ⟨closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr_pos), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk z hz ↦ ?_⟩
  obtain ⟨y, hyT, hz_ball⟩ := mem_iUnion₂.mp (hT_cov hz)
  have hdj_ball2 : d (jOf y) ∈ closedBall x (2 * r) := by
    rw [mem_closedBall]
    have hyx : dist y.1 x ≤ r := mem_closedBall.mp y.2
    have hdjy : dist (d (jOf y)) y.1 < δ := hjOf y
    linarith [dist_triangle (d (jOf y)) y.1 x]
  have hz_ball2 : z ∈ closedBall x (2 * r) := closedBall_subset_closedBall (by linarith) hz
  have hjk : jOf y ≤ k := (Finset.le_sup hyT).trans ((le_max_left _ _).trans hk)
  have h1 : |h z - h (d (jOf y))| < ε / 3 := by
    have hlip := hh_lip z hz_ball2 (d (jOf y)) hdj_ball2
    have hnorm : ‖z - d (jOf y)‖ < δ := by rwa [← dist_eq_norm]
    have hmul : L * ‖z - d (jOf y)‖ ≤ L * δ := mul_le_mul_of_nonneg_left hnorm.le hL_nn
    linarith
  have h2 : |G k (d (jOf y)) - G k z| < ε / 3 := by
    have hlip := hG_lip k (d (jOf y)) hdj_ball2 z hz_ball2
    have hnorm : ‖d (jOf y) - z‖ < δ := by
      rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hz_ball
    have hmul : L * ‖d (jOf y) - z‖ ≤ L * δ := mul_le_mul_of_nonneg_left hnorm.le hL_nn
    linarith
  have h3 : |h (d (jOf y)) - G k (d (jOf y))| < ε / 3 := by
    have hge := hG_approx k (jOf y) hjk
    have hle := hG_hi k (d (jOf y)) (subset_closure (hd_mem (jOf y)))
    have hinv : 1 / ((k : ℝ) + 1) < ε / 3 := by
      have hk_ge : 3 / ε ≤ (k : ℝ) :=
        (Nat.le_ceil (3 / ε)).trans (by exact_mod_cast (le_max_right _ _).trans hk)
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h3le : 3 ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk_ge
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  rw [Real.dist_eq]
  have htri : |h z - G k z| ≤
      |h z - h (d (jOf y))| + |h (d (jOf y)) - G k (d (jOf y))| + |G k (d (jOf y)) - G k z| := by
    have hstep1 := abs_sub_le (h z) (h (d (jOf y))) (G k z)
    have hstep2 := abs_sub_le (h (d (jOf y))) (G k (d (jOf y))) (G k z)
    linarith
  linarith

/-- The Perron envelope satisfies the Monge–Ampère measure lower bound `ν ≤ MA(h)`. -/
private lemma measure_le_mongeAmpereMeasure_dirichletSubsolutionEnvelope {n : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin n))]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν_compl : ν Ωᶜ = 0) (hν_top : ν Ω ≠ ⊤)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : u₀ ∈ TauCeti.dirichletSubsolutions volume ν Ω) :
    ν ≤ TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (TauCeti.dirichletSubsolutionEnvelope volume ν Ω x : EReal)
        else ⊤) := by
  set h := TauCeti.dirichletSubsolutionEnvelope volume ν Ω
  obtain ⟨G, hG_mem, hG_tend⟩ :=
    exists_seq_dirichletSubsolutions_tendstoLocallyUniformlyOn hΩo hΩc hΩb hν_compl hu₀
  have hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ν K ≤ TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤) K := by
    intro K hK hKΩ
    have hlimsup := TauCeti.limsup_mongeAmpereMeasure_le (μ := volume) (ν := volume)
      Measure.AbsolutelyContinuous.rfl hΩo
      (Eventually.of_forall fun k ↦
        ((TauCeti.mem_dirichletSubsolutions volume ν).mp (hG_mem k)).1.subset subset_closure hΩc)
      hG_tend hK hKΩ
    have hle_lim : ν K ≤ limsup
        (fun k ↦ TauCeti.mongeAmpereMeasure volume
          (fun x ↦ if x ∈ Ω then (G k x : EReal) else ⊤) K) atTop :=
      le_limsup_of_frequently_le (Frequently.of_forall fun k ↦
        Measure.le_iff'.1 ((TauCeti.mem_dirichletSubsolutions volume ν).mp (hG_mem k)).2.2.2 K)
        (by isBoundedDefault)
    exact hle_lim.trans hlimsup
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hν_diff : ν (s \ Ω) = 0 := measure_mono_null (fun x hx ↦ hx.2) hν_compl
  have hν_eq : ν s = ν (s ∩ Ω) := by
    rw [← measure_inter_add_sdiff s hΩo.measurableSet, hν_diff, add_zero]
  have hsΩ_meas : MeasurableSet (s ∩ Ω) := hs.inter hΩo.measurableSet
  have hsΩ_ne_top : ν (s ∩ Ω) ≠ ⊤ :=
    ne_top_of_le_ne_top hν_top (measure_mono inter_subset_right)
  rw [hν_eq, hsΩ_meas.measure_eq_iSup_isCompact_of_ne_top hsΩ_ne_top]
  refine iSup₂_le fun K hK_sub ↦ iSup_le fun hK_comp ↦ ?_
  exact (hcompact K hK_comp (hK_sub.trans inter_subset_right)).trans
    (measure_mono (hK_sub.trans inter_subset_left))

/-- On any closed ball `closedBall z₀ r ⊆ V` where `V ⊆ Ω` is open and `ν V = 0`, the Perron
envelope `h` has zero Monge–Ampère measure on `ball z₀ r`. -/
private lemma mongeAmpereMeasure_dirichletSubsolutionEnvelope_ball_eq_zero {n : ℕ}
    (hn : 1 ≤ n) [Nontrivial (EuclideanSpace ℝ (Fin n))]
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν_compl : ν Ωᶜ = 0) (hν_top : ν Ω ≠ ⊤)
    (hVo : IsOpen V) (hV_sub : V ⊆ Ω) (hν_V : ν V = 0)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : u₀ ∈ TauCeti.dirichletSubsolutions volume ν Ω)
    (hh_cont : ContinuousOn (TauCeti.dirichletSubsolutionEnvelope volume ν Ω) (closure Ω))
    (hh_fr : ∀ z ∈ frontier Ω, TauCeti.dirichletSubsolutionEnvelope volume ν Ω z = 0)
    {z₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hball : closedBall z₀ r ⊆ V) :
    TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (TauCeti.dirichletSubsolutionEnvelope volume ν Ω x : EReal) else ⊤)
      (ball z₀ r) = 0 := by
  set h := TauCeti.dirichletSubsolutionEnvelope volume ν Ω
  have hh_conv_cl : ConvexOn ℝ (closure Ω) h :=
    TauCeti.convexOn_dirichletSubsolutionEnvelope volume ν hΩo hΩc hΩb
  have hh_conv : ConvexOn ℝ Ω h := hh_conv_cl.subset subset_closure hΩc
  have hh_MA : ν ≤ TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤) :=
    measure_le_mongeAmpereMeasure_dirichletSubsolutionEnvelope hΩo hΩc hΩb hν_compl hν_top hu₀
  set A : Set (EuclideanSpace ℝ (Fin n)) := closure Ω \ ball z₀ r
  have hA_closed : IsClosed A := isClosed_closure.sdiff isOpen_ball
  have hA_comp : IsCompact A := hΩb.isCompact_closure.of_isClosed_subset hA_closed sdiff_subset
  have hball_sub_Ω : ball z₀ r ⊆ Ω := ball_subset_closedBall.trans (hball.trans hV_sub)
  have hfr_sub_A : frontier Ω ⊆ A := fun z hz ↦
    ⟨frontier_subset_closure hz, fun hmem ↦ hz.2 (hΩo.interior_eq.symm ▸ hball_sub_Ω hmem)⟩
  have hsph_sub_A : sphere z₀ r ⊆ A := fun z hz ↦
    ⟨subset_closure (hV_sub (hball (sphere_subset_closedBall hz))),
      by rw [mem_ball, mem_sphere.mp hz]; exact lt_irrefl r⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hA_ne : A.Nonempty := ⟨z₀ + r • e₀, hsph_sub_A (by
    rw [mem_sphere, dist_eq_norm]
    simp [norm_smul, Real.norm_of_nonneg hr.le, he₀_norm])⟩
  -- Affine minorants on `A`, parameterized by `(p, c) : E × ℝ` as `y ↦ ⟪y, p⟫ + c`.
  let F : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {pc | ∀ y ∈ A, ⟪y, pc.1⟫_ℝ + pc.2 ≤ h y}
  obtain ⟨xm, -, hxm_min⟩ := hΩb.isCompact_closure.exists_isMinOn
    (hA_ne.mono sdiff_subset) hh_cont
  have hF_ne : F.Nonempty := ⟨(0, h xm), fun y hy ↦ by
    simp only [inner_zero_right, zero_add]; exact hxm_min hy.1⟩
  have hF_ub : ∀ x ∈ closure Ω, ∀ pc ∈ F, ⟪x, pc.1⟫_ℝ + pc.2 ≤ 0 := fun x hx pc hpc ↦ by
    by_cases hxA : x ∈ A
    · exact (hpc x hxA).trans
        (TauCeti.dirichletSubsolutionEnvelope_nonpos volume ν hΩo hΩc hΩb hx)
    · have hx_ball : x ∈ ball z₀ r := by
        by_contra hnb; exact hxA ⟨hx, hnb⟩
      have hxz_lt : ‖x - z₀‖ < r := by rwa [mem_ball, dist_eq_norm] at hx_ball
      let g : ℝ → ℝ := fun t ↦ ‖(x + t • e₀) - z₀‖
      have hg_cont : Continuous g := by simp only [g]; fun_prop
      have hg0 : g 0 < r := by simpa [g] using hxz_lt
      have hg_pos : r < g (2 * r) := by
        have h1 : 2 * r = ‖(2 * r) • e₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
        have h2 : ‖(2 * r) • e₀‖ - ‖x - z₀‖ ≤ ‖(x - z₀) + (2 * r) • e₀‖ := by
          have := norm_sub_le ((x - z₀) + (2 * r) • e₀) (x - z₀)
          rw [add_sub_cancel_left] at this
          linarith
        have h3 : (x + (2 * r) • e₀) - z₀ = (x - z₀) + (2 * r) • e₀ := by abel
        simp only [g, h3]; linarith
      have hg_neg : r < g (-(2 * r)) := by
        have h1 : 2 * r = ‖(-(2 * r)) • e₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), he₀_norm,
            mul_one]
        have h2 : ‖(-(2 * r)) • e₀‖ - ‖x - z₀‖ ≤ ‖(x - z₀) + (-(2 * r)) • e₀‖ := by
          have := norm_sub_le ((x - z₀) + (-(2 * r)) • e₀) (x - z₀)
          rw [add_sub_cancel_left] at this
          linarith
        have h3 : (x + (-(2 * r)) • e₀) - z₀ = (x - z₀) + (-(2 * r)) • e₀ := by abel
        simp only [g, h3]; linarith
      obtain ⟨t₁, ht₁_Icc, ht₁_eq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * r by positivity)
        hg_cont.continuousOn ⟨hg0.le, hg_pos.le⟩
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_Icc.1 fun h0 ↦ by
        rw [← h0] at ht₁_eq; linarith
      obtain ⟨t₂, ht₂_Icc, ht₂_eq⟩ := intermediate_value_Icc'
        (show -(2 * r) ≤ (0 : ℝ) by linarith) hg_cont.continuousOn ⟨hg0.le, hg_neg.le⟩
      have ht₂_neg : t₂ < 0 := lt_of_le_of_ne ht₂_Icc.2 fun h0 ↦ by
        rw [h0] at ht₂_eq; linarith
      set p₁ : EuclideanSpace ℝ (Fin n) := x + t₁ • e₀
      set p₂ : EuclideanSpace ℝ (Fin n) := x + t₂ • e₀
      have hp₁_A : p₁ ∈ A := hsph_sub_A (by rwa [mem_sphere, dist_eq_norm])
      have hp₂_A : p₂ ∈ A := hsph_sub_A (by rwa [mem_sphere, dist_eq_norm])
      have hden : 0 < t₁ - t₂ := by linarith
      set a : ℝ := t₁ / (t₁ - t₂)
      set b : ℝ := (-t₂) / (t₁ - t₂)
      have ha_nn : 0 ≤ a := by positivity
      have hb_nn : 0 ≤ b := div_nonneg (by linarith) hden.le
      have hab : a + b = 1 := by
        simp only [a, b]; field_simp [hden.ne']; ring
      have hx_comb : x = a • p₂ + b • p₁ := by
        simp only [p₁, p₂, smul_add, smul_smul]
        have hcoef : a * t₂ + b * t₁ = 0 := by
          simp only [a, b]; field_simp [hden.ne']; ring
        calc x = (a + b) • x + (a * t₂ + b * t₁) • e₀ := by
              rw [hab, one_smul, hcoef, zero_smul, add_zero]
          _ = (a • x + (a * t₂) • e₀) + (b • x + (b * t₁) • e₀) := by
              rw [add_smul, add_smul]; abel
      have h1 : ⟪p₁, pc.1⟫_ℝ + pc.2 ≤ 0 :=
        (hpc p₁ hp₁_A).trans
          (TauCeti.dirichletSubsolutionEnvelope_nonpos volume ν hΩo hΩc hΩb hp₁_A.1)
      have h2 : ⟪p₂, pc.1⟫_ℝ + pc.2 ≤ 0 :=
        (hpc p₂ hp₂_A).trans
          (TauCeti.dirichletSubsolutionEnvelope_nonpos volume ν hΩo hΩc hΩb hp₂_A.1)
      have haff : ⟪x, pc.1⟫_ℝ + pc.2 = a * (⟪p₂, pc.1⟫_ℝ + pc.2) + b * (⟪p₁, pc.1⟫_ℝ + pc.2) := by
        rw [hx_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        linear_combination pc.2 * hab.symm
      rw [haff]
      nlinarith
  have hF_bdd : ∀ x ∈ closure Ω, BddAbove ((fun pc : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ⟪x, pc.1⟫_ℝ + pc.2) '' F) := fun x hx ↦
    ⟨0, by rintro _ ⟨pc, hpc, rfl⟩; exact hF_ub x hx pc hpc⟩
  let htilde : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ sSup ((fun pc : EuclideanSpace ℝ (Fin n) × ℝ ↦ ⟪x, pc.1⟫_ℝ + pc.2) '' F)
  let hhat : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (h x) (htilde x)
  have htilde_le_on_A : ∀ x ∈ A, htilde x ≤ h x := fun x hx ↦
    csSup_le (hF_ne.image _) (by rintro _ ⟨pc, hpc, rfl⟩; exact hpc x hx)
  have hhat_eq_on_A : ∀ x ∈ A, hhat x = h x := fun x hx ↦ max_eq_left (htilde_le_on_A x hx)
  have htilde_conv : ConvexOn ℝ (closure Ω) htilde := by
    refine ⟨hΩc.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
    refine csSup_le (hF_ne.image _) ?_
    rintro _ ⟨pc, hpc, rfl⟩
    have hlin : ⟪a • x + b • y, pc.1⟫_ℝ + pc.2 =
        a * (⟪x, pc.1⟫_ℝ + pc.2) + b * (⟪y, pc.1⟫_ℝ + pc.2) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linear_combination pc.2 * hab.symm
    dsimp only
    rw [hlin, smul_eq_mul, smul_eq_mul]
    have hx_le : ⟪x, pc.1⟫_ℝ + pc.2 ≤ htilde x := le_csSup (hF_bdd x hx) ⟨pc, hpc, rfl⟩
    have hy_le : ⟪y, pc.1⟫_ℝ + pc.2 ≤ htilde y := le_csSup (hF_bdd y hy) ⟨pc, hpc, rfl⟩
    exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
  have hhat_conv_cl : ConvexOn ℝ (closure Ω) hhat := hh_conv_cl.sup htilde_conv
  have hhat_cont : ContinuousOn hhat (closure Ω) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · have hcont_Ω : ContinuousOn hhat Ω :=
        (hhat_conv_cl.subset subset_closure hΩc).continuousOn hΩo
      exact (hcont_Ω.continuousAt (hΩo.mem_nhds hxΩ)).continuousWithinAt
    · have hx_fr : x ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩
      have hx_compl : x ∈ (closedBall z₀ r)ᶜ := fun hmem ↦
        hx_fr.2 (hΩo.interior_eq.symm ▸ hV_sub (hball hmem))
      have heq_ev : hhat =ᶠ[𝓝[closure Ω] x] h := by
        filter_upwards [nhdsWithin_le_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hx_compl),
          self_mem_nhdsWithin] with y hy_compl hy_cl
        exact hhat_eq_on_A y ⟨hy_cl, fun hb ↦ hy_compl (ball_subset_closedBall hb)⟩
      exact (hh_cont x hx).congr_of_eventuallyEq heq_ev (hhat_eq_on_A x (hfr_sub_A hx_fr))
  have hhat_fr : ∀ z ∈ frontier Ω, hhat z ≤ 0 := fun z hz ↦ by
    rw [hhat_eq_on_A z (hfr_sub_A hz), hh_fr z hz]
  have hhat_MA : ν ≤ TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (hhat x : EReal) else ⊤) := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    set E : Set (EuclideanSpace ℝ (Fin n)) := s ∩ (Ω \ V)
    have hE_meas : MeasurableSet E := hs.inter (hΩo.measurableSet.diff hVo.measurableSet)
    have hν_le_E : ν s ≤ ν E := by
      have hsub : s ⊆ E ∪ (Ωᶜ ∪ V) := fun x hx ↦ by
        by_cases hxΩ : x ∈ Ω
        · by_cases hxV : x ∈ V
          · exact Or.inr (Or.inr hxV)
          · exact Or.inl ⟨hx, hxΩ, hxV⟩
        · exact Or.inr (Or.inl hxΩ)
      have hnull : ν (Ωᶜ ∪ V) = 0 := by
        have hle := measure_union_le (μ := ν) Ωᶜ V
        rw [hν_compl, hν_V, add_zero] at hle
        exact le_antisymm hle bot_le
      calc ν s ≤ ν (E ∪ (Ωᶜ ∪ V)) := measure_mono hsub
        _ ≤ ν E + ν (Ωᶜ ∪ V) := measure_union_le E (Ωᶜ ∪ V)
        _ = ν E := by rw [hnull, add_zero]
    have hMA_mono : TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤) E ≤
        TauCeti.mongeAmpereMeasure volume
          (fun x ↦ if x ∈ Ω then (hhat x : EReal) else ⊤) E := by
      rw [TauCeti.mongeAmpereMeasure_ite_apply volume hΩo hh_conv
          Measure.AbsolutelyContinuous.rfl hE_meas,
        TauCeti.mongeAmpereMeasure_ite_apply volume hΩo (hhat_conv_cl.subset subset_closure hΩc)
          Measure.AbsolutelyContinuous.rfl hE_meas]
      refine measure_mono ?_
      rintro y hy
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hy ⊢
      obtain ⟨x, hx, hsub⟩ := hy
      refine ⟨x, hx, fun x' hx' ↦ ?_⟩
      have hxA : x ∈ A := ⟨subset_closure hx.2,
        fun hb ↦ hx.1.2.2 (hball (ball_subset_closedBall hb))⟩
      rw [hhat_eq_on_A x hxA]
      exact (hsub x' hx').trans (le_max_left (h x') (htilde x'))
    calc ν s ≤ ν E := hν_le_E
      _ ≤ TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤) E :=
          Measure.le_iff'.1 hh_MA E
      _ ≤ TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (hhat x : EReal) else ⊤) E :=
          hMA_mono
      _ ≤ TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (hhat x : EReal) else ⊤) s :=
          measure_mono inter_subset_left
  have hhat_mem : hhat ∈ TauCeti.dirichletSubsolutions volume ν Ω :=
    (TauCeti.mem_dirichletSubsolutions volume ν).mpr ⟨hhat_conv_cl, hhat_cont, hhat_fr, hhat_MA⟩
  have htilde_le_h : ∀ x ∈ closure Ω, htilde x ≤ h x := fun x hx ↦
    (le_max_right (h x) (htilde x)).trans
      (TauCeti.le_dirichletSubsolutionEnvelope volume ν hΩo hΩc hΩb hhat_mem hx)
  -- Every subgradient of `h` at `x ∈ ball z₀ r` is also a subgradient at some `y₁ ∈ sphere z₀ r`.
  rw [TauCeti.mongeAmpereMeasure_ite_apply volume hΩo hh_conv
    Measure.AbsolutelyContinuous.rfl isOpen_ball.measurableSet]
  refine measure_mono_null ?_
    (TauCeti.measure_setOf_exists_ne_mem_subdifferential_eq_zero volume
      (fun z ↦ if z ∈ Ω then (h z : EReal) else ⊤))
  rintro p hp
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hp ⊢
  obtain ⟨x, ⟨hx_ball, hxΩ⟩, hp_sub⟩ := hp
  have hp_sub_cl : ∀ y ∈ closure Ω, h x + ⟪y - x, p⟫_ℝ ≤ h y := fun y hy ↦ by
    obtain ⟨sy, hsy_mem, hsy_lim⟩ := mem_closure_iff_seq_limit.mp hy
    have hlhs : Tendsto (fun k ↦ h x + ⟪sy k - x, p⟫_ℝ) atTop (𝓝 (h x + ⟪y - x, p⟫_ℝ)) :=
      tendsto_const_nhds.add ((hsy_lim.sub tendsto_const_nhds).inner tendsto_const_nhds)
    have hrhs : Tendsto (fun k ↦ h (sy k)) atTop (𝓝 (h y)) :=
      (hh_cont.continuousWithinAt hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy_lim
          (Eventually.of_forall fun k ↦ subset_closure (hsy_mem k)))
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun k ↦ hp_sub (sy k) (hsy_mem k))
  let gA : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ h y - (h x + ⟪y - x, p⟫_ℝ)
  have hgA_cont : ContinuousOn gA A :=
    (hh_cont.mono sdiff_subset).sub (continuousOn_const.add
      (((continuous_id.sub continuous_const).inner continuous_const).continuousOn))
  obtain ⟨y₀, hy₀_A, hy₀_min⟩ := hA_comp.exists_isMinOn hA_ne hgA_cont
  set m₀ : ℝ := gA y₀
  have hm₀_nn : 0 ≤ m₀ := by
    have := hp_sub_cl y₀ hy₀_A.1
    simp only [m₀, gA]; linarith
  have hpc_mem : (p, h x + m₀ - ⟪x, p⟫_ℝ) ∈ F := fun y hy ↦ by
    have hmin : m₀ ≤ gA y := hy₀_min hy
    simp only [gA, inner_sub_left] at hmin
    linarith
  have hm₀_le0 : m₀ ≤ 0 := by
    have hle : ⟪x, p⟫_ℝ + (h x + m₀ - ⟪x, p⟫_ℝ) ≤ htilde x :=
      le_csSup (hF_bdd x (subset_closure hxΩ)) ⟨(p, h x + m₀ - ⟪x, p⟫_ℝ), hpc_mem, rfl⟩
    have hle' := hle.trans (htilde_le_h x (subset_closure hxΩ))
    linarith
  have hm₀_eq0 : m₀ = 0 := le_antisymm hm₀_le0 hm₀_nn
  have hy₀_eq : h y₀ = h x + ⟪y₀ - x, p⟫_ℝ := by
    simp only [m₀, gA] at hm₀_eq0; linarith
  let seg : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • y₀
  let distf : ℝ → ℝ := fun t ↦ ‖seg t - z₀‖
  have hdistf_cont : Continuous distf := by simp only [distf, seg]; fun_prop
  have hdistf0 : distf 0 < r := by
    have : ‖x - z₀‖ < r := by rwa [mem_ball, dist_eq_norm] at hx_ball
    simpa [distf, seg] using this
  have hdistf1 : r ≤ distf 1 := by
    have : ¬ ‖y₀ - z₀‖ < r := by
      have hnb := hy₀_A.2
      rwa [mem_ball, dist_eq_norm] at hnb
    simpa [distf, seg] using not_lt.mp this
  obtain ⟨t₁, ht₁_Icc, ht₁_eq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hdistf_cont.continuousOn ⟨hdistf0.le, hdistf1⟩
  set y₁ : EuclideanSpace ℝ (Fin n) := seg t₁
  have hy₁_sph : y₁ ∈ sphere z₀ r := by rwa [mem_sphere, dist_eq_norm]
  have hy₁_Ω : y₁ ∈ Ω := hV_sub (hball (sphere_subset_closedBall hy₁_sph))
  have hne : x ≠ y₁ := fun heq ↦ by
    rw [heq] at hx_ball
    exact lt_irrefl r (by rwa [mem_ball, mem_sphere.mp hy₁_sph] at hx_ball)
  have hy₁_sub : y₁ - x = t₁ • (y₀ - x) := by
    simp only [y₁, seg, sub_smul, one_smul, smul_sub]; abel
  have hy₁_le : h y₁ ≤ h x + ⟪y₁ - x, p⟫_ℝ := by
    have hcv := hh_conv_cl.2 (subset_closure hxΩ) hy₀_A.1
      (show (0 : ℝ) ≤ 1 - t₁ by linarith [ht₁_Icc.2]) ht₁_Icc.1 (by ring)
    rw [smul_eq_mul, smul_eq_mul, hy₀_eq] at hcv
    have hlin : (1 - t₁) * h x + t₁ * (h x + ⟪y₀ - x, p⟫_ℝ) = h x + ⟪y₁ - x, p⟫_ℝ := by
      rw [hy₁_sub, real_inner_smul_left]; ring
    exact hcv.trans_eq hlin
  have hy₁_eq : h y₁ = h x + ⟪y₁ - x, p⟫_ℝ := le_antisymm hy₁_le (hp_sub y₁ hy₁_Ω)
  have hp_sub_y₁ : ∀ x' ∈ Ω, h y₁ + ⟪x' - y₁, p⟫_ℝ ≤ h x' := fun x' hx' ↦ by
    have hdiff : x' - x = (y₁ - x) + (x' - y₁) := by abel
    have hsum : h y₁ + ⟪x' - y₁, p⟫_ℝ = h x + ⟪x' - x, p⟫_ℝ := by
      rw [hy₁_eq, hdiff, inner_add_left]; ring
    rw [hsum]
    exact hp_sub x' hx'
  refine ⟨x, y₁, hne, ?_, ?_⟩
  · exact (TauCeti.mem_subdifferential_ite_iff (innerₗ _) hxΩ).2 hp_sub
  · exact (TauCeti.mem_subdifferential_ite_iff (innerₗ _) hy₁_Ω).2 hp_sub_y₁

end Helpers

/-- **Properties of the zero-boundary Perron Monge–Ampère envelope with a barrier.**
On a bounded open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), let `ν` be a finite measure supported on `Ω`
vanishing on an open subset `V ⊆ Ω`, and let `u₀ ∈ C(closure Ω)` be a convex barrier vanishing on
`frontier Ω` with `ν ≤ MA(u₀)`. Then `h := TauCeti.dirichletSubsolutionEnvelope volume ν Ω` is
convex and continuous on `closure Ω`, satisfies `u₀ ≤ h ≤ 0` on `closure Ω`, `h = 0` on
`frontier Ω`, `ν ≤ MA(h)`, and `MA(h)(V) = 0`. -/
theorem dirichletSubsolutionEnvelope_props_of_barrier {n : ℕ} (hn : 1 ≤ n)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν_compl : ν Ωᶜ = 0) (hν_top : ν Ω ≠ ⊤)
    (hVo : IsOpen V) (hV_sub : V ⊆ Ω) (hν_V : ν V = 0)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_conv : ConvexOn ℝ (closure Ω) u₀) (hu₀_cont : ContinuousOn u₀ (closure Ω))
    (hu₀_fr : ∀ z ∈ frontier Ω, u₀ z = 0)
    (hu₀_MA : ν ≤ TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (u₀ x : EReal) else ⊤)) :
    let h := TauCeti.dirichletSubsolutionEnvelope volume ν Ω
    ConvexOn ℝ (closure Ω) h ∧
    ContinuousOn h (closure Ω) ∧
    (∀ x ∈ closure Ω, u₀ x ≤ h x ∧ h x ≤ 0) ∧
    (∀ z ∈ frontier Ω, h z = 0) ∧
    ν ≤ TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤) ∧
    TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤) V = 0 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  set h := TauCeti.dirichletSubsolutionEnvelope volume ν Ω
  have hu₀_mem : u₀ ∈ TauCeti.dirichletSubsolutions volume ν Ω :=
    (TauCeti.mem_dirichletSubsolutions volume ν).mpr
      ⟨hu₀_conv, hu₀_cont, fun z hz ↦ (hu₀_fr z hz).le, hu₀_MA⟩
  have hh_conv : ConvexOn ℝ (closure Ω) h :=
    TauCeti.convexOn_dirichletSubsolutionEnvelope volume ν hΩo hΩc hΩb
  have hh_bd : ∀ x ∈ closure Ω, u₀ x ≤ h x ∧ h x ≤ 0 := fun x hx ↦
    ⟨TauCeti.le_dirichletSubsolutionEnvelope volume ν hΩo hΩc hΩb hu₀_mem hx,
      TauCeti.dirichletSubsolutionEnvelope_nonpos volume ν hΩo hΩc hΩb hx⟩
  have hh_fr : ∀ z ∈ frontier Ω, h z = 0 := fun z hz ↦
    le_antisymm (hh_bd z (frontier_subset_closure hz)).2
      ((hu₀_fr z hz).symm.trans_le (hh_bd z (frontier_subset_closure hz)).1)
  have hh_cont : ContinuousOn h (closure Ω) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · have hcont_Ω := TauCeti.continuousOn_dirichletSubsolutionEnvelope volume ν hΩo hΩc hΩb
      exact (hcont_Ω.continuousAt (hΩo.mem_nhds hxΩ)).continuousWithinAt
    · have hx_fr : x ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩
      rw [ContinuousWithinAt, hh_fr x hx_fr]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa [hu₀_fr x hx_fr] using (hu₀_cont x hx).tendsto) tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hh_bd y hy).1
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hh_bd y hy).2
  have hh_MA : ν ≤ TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤) :=
    measure_le_mongeAmpereMeasure_dirichletSubsolutionEnvelope hΩo hΩc hΩb hν_compl hν_top hu₀_mem
  have hh_V0 : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤) V = 0 := by
    rcases V.eq_empty_or_nonempty with rfl | hV_ne
    · simp
    have _ : Nonempty V := hV_ne.to_subtype
    let dV : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ (TopologicalSpace.denseSeq V j : _)
    have hdV_dense : ∀ x ∈ V, ∀ δ > 0, ∃ j, dist (dV j) x < δ := fun x hx δ hδ ↦ by
      let U : Set V := {z : V | dist (z : EuclideanSpace ℝ (Fin n)) x < δ}
      have hU_open : IsOpen U :=
        isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
      have hU_ne : U.Nonempty := ⟨⟨x, hx⟩, by simpa [U] using hδ⟩
      obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq V).exists_mem_open hU_open hU_ne
      exact ⟨j, hj⟩
    classical
    let B : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun p ↦
      if closedBall (dV p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ V then
        ball (dV p.1) (1 / ((p.2 : ℝ) + 1))
      else ∅
    have hV_sub_iUnion : V ⊆ ⋃ p : ℕ × ℕ, B p := fun x hx ↦ by
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hVo x hx
      obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hm_lt : 1 / ((m : ℝ) + 1) < ε / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 3 < (m : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hm
        nlinarith
      obtain ⟨j, hj⟩ := hdV_dense x hx (1 / ((m : ℝ) + 1)) hm_pos
      have hcb_sub : closedBall (dV j) (1 / ((m : ℝ) + 1)) ⊆ V := fun z hz ↦ by
        apply hε_ball
        rw [mem_ball]
        have h1 : dist z (dV j) ≤ 1 / ((m : ℝ) + 1) := mem_closedBall.mp hz
        linarith [dist_triangle z (dV j) x]
      refine mem_iUnion.mpr ⟨(j, m), ?_⟩
      simp only [B, hcb_sub, ite_true, mem_ball]
      rwa [dist_comm]
    refine measure_mono_null hV_sub_iUnion (measure_iUnion_null fun p ↦ ?_)
    dsimp only [B]
    split_ifs with hsub
    · exact mongeAmpereMeasure_dirichletSubsolutionEnvelope_ball_eq_zero hn hΩo hΩc hΩb
        hν_compl hν_top hVo hV_sub hν_V hu₀_mem hh_cont hh_fr (by positivity) hsub
    · simp
  exact ⟨hh_conv, hh_cont, hh_bd, hh_fr, hh_MA, hh_V0⟩

/-- **Existence of an annulus Monge–Ampère barrier on a convex section `S₁`.**
Given a bounded open convex set `S₁ ⊆ ℝⁿ` (`n ≥ 1`), a convex function `u ∈ C(closure S₁)` with
`u = 1` on `frontier S₁` and finite total Monge–Ampère measure `MA(u)(S₁) < ⊤`, and an open
subset `V ⊆ S₁`, there exists a convex function `h ∈ C(closure S₁)` satisfying `u - 1 ≤ h ≤ 0` on
`closure S₁`, `h = 0` on `frontier S₁`, `MA(u)(s) ≤ MA(h)(s)` for every measurable `s ⊆ S₁ \ V`,
and `MA(h)(V) = 0`. -/
theorem exists_section_annulus_barrier {n : ℕ} (hn : 1 ≤ n)
    {S₁ V : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S₁)]
    (hS₁o : IsOpen S₁) (hS₁c : Convex ℝ S₁) (hS₁b : Bornology.IsBounded S₁)
    (hVo : IsOpen V) (hV_sub : V ⊆ S₁)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ (closure S₁) u) (hu_cont : ContinuousOn u (closure S₁))
    (hu_fr : ∀ z ∈ frontier S₁, u z = 1)
    (hu_fin : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ S₁ then (u x : EReal) else ⊤) S₁ ≠ ⊤) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (closure S₁) h ∧
      ContinuousOn h (closure S₁) ∧
      (∀ x ∈ closure S₁, u x - 1 ≤ h x ∧ h x ≤ 0) ∧
      (∀ z ∈ frontier S₁, h z = 0) ∧
      (∀ s : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet s → s ⊆ S₁ \ V →
        TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S₁ then (u x : EReal) else ⊤) s ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S₁ then (h x : EReal) else ⊤) s) ∧
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S₁ then (h x : EReal) else ⊤) V = 0 := by
  set u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - 1
  have hu₀_conv : ConvexOn ℝ (closure S₁) u₀ := hu_conv.add (convexOn_const (-1) hS₁c.closure)
  have hu₀_cont : ContinuousOn u₀ (closure S₁) := hu_cont.sub continuousOn_const
  have hu₀_fr : ∀ z ∈ frontier S₁, u₀ z = 0 := fun z hz ↦ sub_eq_zero.mpr (hu_fr z hz)
  have hMA_eq : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S₁ then (u₀ x : EReal) else ⊤) =
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S₁ then (u x : EReal) else ⊤) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o (hu₀_conv.subset subset_closure hS₁c)
        Measure.AbsolutelyContinuous.rfl hs,
      TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o (hu_conv.subset subset_closure hS₁c)
        Measure.AbsolutelyContinuous.rfl hs]
    congr 1; ext y
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, u₀]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦
      forall₂_congr fun x' _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  set μ_u := TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S₁ then (u x : EReal) else ⊤)
  set ν : Measure (EuclideanSpace ℝ (Fin n)) := μ_u.restrict (S₁ \ V)
  have hν_compl : ν S₁ᶜ = 0 := by
    rw [Measure.restrict_apply hS₁o.isClosed_compl.measurableSet]
    have hempty : S₁ᶜ ∩ (S₁ \ V) = ∅ := by ext x; simp; tauto
    rw [hempty, measure_empty]
  have hν_top : ν S₁ ≠ ⊤ :=
    ne_top_of_le_ne_top hu_fin (Measure.restrict_apply_le (S₁ \ V) S₁)
  have hν_V : ν V = 0 := by
    rw [Measure.restrict_apply hVo.measurableSet]
    have hempty : V ∩ (S₁ \ V) = ∅ := by ext x; simp
    rw [hempty, measure_empty]
  have hu₀_MA : ν ≤ TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ S₁ then (u₀ x : EReal) else ⊤) := by
    rw [hMA_eq]
    exact Measure.restrict_le_self
  obtain ⟨hh_conv, hh_cont, hh_bd, hh_fr, hh_MA, hh_V0⟩ :=
    dirichletSubsolutionEnvelope_props_of_barrier hn hS₁o hS₁c hS₁b hν_compl hν_top
      hVo hV_sub hν_V hu₀_conv hu₀_cont hu₀_fr hu₀_MA
  refine ⟨TauCeti.dirichletSubsolutionEnvelope volume ν S₁, hh_conv, hh_cont, hh_bd, hh_fr, ?_,
    hh_V0⟩
  intro s hs hsub
  have h1 := Measure.le_iff'.1 hh_MA s
  rw [Measure.restrict_apply hs, inter_eq_left.2 hsub] at h1
  exact h1

end TauCeti.PDE
