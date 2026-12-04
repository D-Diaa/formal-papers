/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.Peierls

import PaperLib.Dynamics.WeakKAM.SmoothApprox
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# Mather Minimizing Measures and the Mather Set

Develops Mather minimizing measures `Dynamics.IsMatherMeasure`, the Mather set
`Dynamics.matherSet`, and the projected Mather set `Dynamics.projectedMatherSet` on compact
finite-dimensional smooth Riemannian manifolds without boundary, establishing existence, uniform
compact velocity support, weak-* compactness, and inclusion in the projected Aubry set
`Dynamics.projectedAubrySet`.

## Main declarations

- `Dynamics.IsMatherMeasure`, `Dynamics.matherMeasures`, `Dynamics.matherSet`,
  `Dynamics.projectedMatherSet`: Mather minimizing measures, Mather set, and projected Mather set.
- `Dynamics.matherMeasures_nonempty`,
  `Dynamics.exists_support_subset_norm_le_of_isMatherMeasure`,
  `Dynamics.exists_matherSet_subset_norm_le`, `Dynamics.isCompact_matherSet`,
  `Dynamics.isCompact_projectedMatherSet`, `Dynamics.isCompact_matherMeasures`,
  `Dynamics.support_map_proj_subset_projectedAubrySet`,
  `Dynamics.projectedMatherSet_subset_projectedAubrySet`: existence, uniform velocity support,
  weak-* compactness, and inclusion in the projected Aubry set.
- `Dynamics.witness_circle_peierls_mather`: non-vacuity and non-tautology witness on `S¹`.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Dynamics

/-! ### Mather measures, Mather set, and projected Mather set -/

section MatherDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace (TangentBundle I M)]

/-- A probability measure `μ` on `TangentBundle I M` is a **Mather minimizing measure** for `H`
if `μ` is closed and `∫ z, (fenchelLagrangianBundle I H z + criticalValue I H) ∂μ = 0`. -/
def IsMatherMeasure (H : CotangentBundle I M → ℝ)
    (μ : ProbabilityMeasure (TangentBundle I M)) : Prop :=
  IsClosedMeasure I μ ∧
    Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M)) ∧
    ∫ z, (fenchelLagrangianBundle I H z + criticalValue I H)
      ∂(μ : Measure (TangentBundle I M)) = 0

lemma isMatherMeasure_def (H : CotangentBundle I M → ℝ)
    (μ : ProbabilityMeasure (TangentBundle I M)) :
    IsMatherMeasure I H μ = (IsClosedMeasure I μ ∧
      Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M)) ∧
      ∫ z, (fenchelLagrangianBundle I H z + criticalValue I H)
        ∂(μ : Measure (TangentBundle I M)) = 0) := rfl

/-- The set of all Mather minimizing measures for `H`. -/
def matherMeasures (H : CotangentBundle I M → ℝ) :
    Set (ProbabilityMeasure (TangentBundle I M)) := {μ | IsMatherMeasure I H μ}

lemma matherMeasures_def (H : CotangentBundle I M → ℝ) :
    matherMeasures I H = {μ | IsMatherMeasure I H μ} := rfl

variable {I}

@[simp, grind =]
lemma isMatherMeasure_iff {H : CotangentBundle I M → ℝ}
    {μ : ProbabilityMeasure (TangentBundle I M)} :
    IsMatherMeasure I H μ ↔ IsClosedMeasure I μ ∧
      Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M)) ∧
      ∫ z, (fenchelLagrangianBundle I H z + criticalValue I H)
        ∂(μ : Measure (TangentBundle I M)) = 0 := Iff.rfl

@[simp, grind =]
lemma mem_matherMeasures_iff {H : CotangentBundle I M → ℝ}
    {μ : ProbabilityMeasure (TangentBundle I M)} :
    μ ∈ matherMeasures I H ↔ IsMatherMeasure I H μ := Iff.rfl

lemma IsMatherMeasure.isClosedMeasure {H : CotangentBundle I M → ℝ}
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsMatherMeasure I H μ) :
    IsClosedMeasure I μ := hμ.1

lemma IsMatherMeasure.integrable {H : CotangentBundle I M → ℝ}
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsMatherMeasure I H μ) :
    Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M)) := hμ.2.1

lemma IsMatherMeasure.integral_eq_zero {H : CotangentBundle I M → ℝ}
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsMatherMeasure I H μ) :
    ∫ z, (fenchelLagrangianBundle I H z + criticalValue I H)
      ∂(μ : Measure (TangentBundle I M)) = 0 := hμ.2.2

lemma IsMatherMeasure.integral_fenchelLagrangian_eq {H : CotangentBundle I M → ℝ}
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsMatherMeasure I H μ) :
    ∫ z, fenchelLagrangianBundle I H z ∂(μ : Measure (TangentBundle I M)) =
      -criticalValue I H := by
  have h := hμ.integral_eq_zero
  rw [integral_add hμ.integrable (integrable_const _), integral_const, probReal_univ,
    one_smul] at h
  linarith

end MatherDefs

section MatherSetDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace (TangentBundle I M)]

/-- The **Mather set** $\widetilde{\mathcal{M}}_L \subseteq TM$: closure of the union of supports
of all Mather minimizing measures. -/
def matherSet (H : CotangentBundle I M → ℝ) : Set (TangentBundle I M) :=
  closure (⋃ μ ∈ matherMeasures I H, MeasureTheory.Measure.support
    (μ : Measure (TangentBundle I M)))

lemma matherSet_def (H : CotangentBundle I M → ℝ) :
    matherSet I H = closure (⋃ μ ∈ matherMeasures I H, MeasureTheory.Measure.support
      (μ : Measure (TangentBundle I M))) := rfl

/-- The **projected Mather set** $\mathcal{M}_L \subseteq M$. -/
def projectedMatherSet (H : CotangentBundle I M → ℝ) : Set M :=
  Bundle.TotalSpace.proj '' matherSet I H

lemma projectedMatherSet_def (H : CotangentBundle I M → ℝ) :
    projectedMatherSet I H = Bundle.TotalSpace.proj '' matherSet I H := rfl

end MatherSetDefs

section MatherExistence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]

/-- **Non-emptiness of Mather measures.** -/
theorem matherMeasures_nonempty
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    (matherMeasures I H).Nonempty := by
  obtain ⟨μ, hclosed, -, -, hint, hzero, -⟩ :=
    exists_isClosedMeasure_integral_fenchelLagrangian_eq_neg_criticalValue hH_cont hH_conv hH_sup
  exact ⟨μ, hclosed, hint, hzero⟩

end MatherExistence

section MatherHelpers

private lemma isClosed_Icc_inter_preimage {M : Type*} [TopologicalSpace M] {γ : ℝ → M}
    {a₀ b₀ a b : ℝ} {K : Set M} (hK : IsClosed K) (hγ : ContinuousOn γ (Icc a₀ b₀))
    (ha : a₀ ≤ a) (hb : b ≤ b₀) : IsClosed {s ∈ Icc a b | γ s ∈ K} := by
  set S : Set ℝ := {s ∈ Icc a b | γ s ∈ K}
  have hcomp : IsClosed (Subtype.val ⁻¹' S : Set (Icc a₀ b₀)) := by
    rw [show (Subtype.val ⁻¹' S : Set (Icc a₀ b₀)) =
        (Subtype.val ⁻¹' Icc a b) ∩ ((fun s : Icc a₀ b₀ ↦ γ s.1) ⁻¹' K) by
      ext ⟨s, _⟩; simp [S]]
    exact (isClosed_Icc.preimage continuous_subtype_val).inter (hK.preimage hγ.domRestrict)
  have himage : Subtype.val '' (Subtype.val ⁻¹' S : Set (Icc a₀ b₀)) = S := by
    ext s; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨ha.trans h.1.1, h.1.2.trans hb⟩, h⟩⟩
  rw [← himage]
  exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcomp

private lemma secondCountableTopology_tangentBundle'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] [CompactSpace M] :
    SecondCountableTopology (TangentBundle I M) := by
  have := I.locallyCompactSpace; have := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H_mod M
  exact TauCeti.FiberBundle.secondCountableTopology_totalSpace

section
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma fenchelLagrangianBundle_props {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    Continuous (fenchelLagrangianBundle I H) ∧
      IsFiberConvexLagrangian I (fenchelLagrangianBundle I H) ∧
      IsFiberSuperlinearLagrangian I (fenchelLagrangianBundle I H) :=
  ⟨continuous_fenchelLagrangianBundle hH_cont hH_sup,
    isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup,
    isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup⟩

private lemma minimalAction_le_curveAction_of_le {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → M} (hγ : IsActionAdmissibleOn I L γ a b) :
    minimalAction I L (b - a) (γ a) (γ b) ≤ curveAction I L γ a b := by
  have hadm' := isActionAdmissibleOn_comp_add_right (a := 0) (b := b - a) (τ := a)
    (by simpa only [zero_add, sub_add_cancel] using hγ)
  have hact' : curveAction I L (fun s ↦ γ (s + a)) 0 (b - a) = curveAction I L γ a b := by
    simpa only [zero_add, sub_add_cancel] using curveAction_comp_add_right L γ 0 (b - a) a
  exact (minimalAction_le_curveAction hL_cont hL_sup (sub_nonneg.mpr hab) hadm'
    (by simp) (by simp [sub_add_cancel])).trans_eq hact'
end

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma fenchelLagrangianBundle_add_base
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) (g : M → ℝ) (z : TangentBundle I M) :
    fenchelLagrangianBundle I (fun w : CotangentBundle I M ↦ H w + g w.1) z =
      fenchelLagrangianBundle I H z - g z.1 := by
  have hbdd : BddAbove (range fun p : TangentSpace I z.1 →L[ℝ] ℝ ↦
      p z.2 - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 p)) :=
    ⟨fenchelLagrangianBundle I H z, by
      rintro _ ⟨p, rfl⟩; linarith [apply_le_fenchelLagrangianBundle_add hH_cont hH_sup z p]⟩
  have hbdd' : BddAbove (range fun p : TangentSpace I z.1 →L[ℝ] ℝ ↦
      p z.2 - (H (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 p) + g z.1)) :=
    ⟨fenchelLagrangianBundle I H z - g z.1, by
      rintro _ ⟨p, rfl⟩; linarith [apply_le_fenchelLagrangianBundle_add hH_cont hH_sup z p]⟩
  rw [fenchelLagrangianBundle_apply, fenchelLagrangianBundle_apply]
  refine le_antisymm ?_ (sub_le_iff_le_add.mpr ?_)
  · refine csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨p, hp⟩ ↦ ?_
    rw [← hp]; have h1 := le_csSup hbdd ⟨p, rfl⟩; dsimp only at h1 ⊢; linarith
  · refine csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨p, hp⟩ ↦ ?_
    rw [← hp]; have h1 := le_csSup hbdd' ⟨p, rfl⟩; dsimp only at h1 ⊢; linarith

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma greedy_action_lower_bound {L : TangentBundle I M → ℝ}
    {a₀ b₀ c T₀ δ η B_u : ℝ} {x₀ : M} {r : ℝ} {χ : M → ℝ} {γ : ℝ → M}
    (hT₀ : 1 ≤ T₀) (hη0 : 0 ≤ η) (hηT₀ : η * T₀ ≤ δ / 2)
    (hχ_cont : Continuous χ) (hχ_le1 : ∀ x, χ x ≤ 1)
    (hχ_zero : ∀ x, x ∉ closedBall x₀ r → χ x = 0)
    (hγ_cont : ContinuousOn γ (Icc a₀ b₀)) (ha₀b₀ : a₀ ≤ b₀)
    (hγ_adm : ∀ a b, a₀ ≤ a → a ≤ b → b ≤ b₀ → IsActionAdmissibleOn I L γ a b)
    (hsub_dom : ∀ a b, a₀ ≤ a → a ≤ b → b ≤ b₀ →
      -2 * B_u ≤ curveAction I L γ a b + c * (b - a))
    (hlong : ∀ a b, a₀ ≤ a → a ≤ b → b ≤ b₀ → T₀ ≤ b - a →
      γ a ∈ closedBall x₀ r → γ b ∈ closedBall x₀ r →
      δ / 2 ≤ curveAction I L γ a b + c * (b - a)) :
    -(δ / 2) - 4 * B_u ≤
      curveAction I L γ a₀ b₀ + c * (b₀ - a₀) - η * ∫ s in a₀..b₀, χ (γ s) := by
  have hT₀_pos : 0 < T₀ := one_pos.trans_le hT₀
  have hBu0 : 0 ≤ 2 * B_u := by
    have h := hsub_dom a₀ a₀ le_rfl le_rfl ha₀b₀
    simp only [curveAction_apply, intervalIntegral.integral_same, sub_self, mul_zero,
      add_zero] at h; linarith
  have hint_χ : ∀ a b : ℝ, a₀ ≤ a → a ≤ b → b ≤ b₀ →
      IntervalIntegrable (fun s ↦ χ (γ s)) volume a b := fun a b ha hab hb ↦
    (hχ_cont.comp_continuousOn
      (hγ_cont.mono (Icc_subset_Icc ha hb))).intervalIntegrable_of_Icc hab
  have hχ_le_len : ∀ a b : ℝ, a₀ ≤ a → a ≤ b → b ≤ b₀ →
      ∫ s in a..b, χ (γ s) ≤ b - a := fun a b ha hab hb ↦ by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab (hint_χ a b ha hab hb)
        intervalIntegrable_const fun s _ ↦ hχ_le1 (γ s)
  have hχ_zero_on : ∀ a b : ℝ, a ≤ b → (∀ s ∈ Ioo a b, γ s ∉ closedBall x₀ r) →
      ∫ s in a..b, χ (γ s) = 0 := fun a b h hdisj ↦ by
    rw [intervalIntegral.integral_of_le h, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hχ_zero (γ s) (hdisj s hs)
  have hind : ∀ (n : ℕ) (a b : ℝ), a₀ ≤ a → a ≤ b → b ≤ b₀ →
      b - a ≤ (n : ℝ) * T₀ → γ a ∈ closedBall x₀ r →
      -(δ / 2) - 2 * B_u ≤
        curveAction I L γ a b + c * (b - a) - η * ∫ s in a..b, χ (γ s) := by
    intro n; induction n with
    | zero =>
      intro a b _ hab _ hlen _; simp only [Nat.cast_zero, zero_mul] at hlen
      have heq : a = b := by linarith
      subst heq; have hδ0 : 0 ≤ δ / 2 := (mul_nonneg hη0 hT₀_pos.le).trans hηT₀
      simp only [curveAction_apply, intervalIntegral.integral_same, sub_self, mul_zero, add_zero]
      linarith
    | succ n ih =>
      intro a b ha hab hb hlen hγa
      let S' : Set ℝ := {s ∈ Icc (a + T₀) b | γ s ∈ closedBall x₀ r}
      rcases S'.eq_empty_or_nonempty with hemp | hne
      · have hχ_le_T₀ : ∫ s in a..b, χ (γ s) ≤ T₀ := by
          rcases le_or_gt b (a + T₀) with hle | hlt
          · exact (hχ_le_len a b ha hab hb).trans (by linarith)
          · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
              (hint_χ a (a + T₀) ha (by linarith) (by linarith))
              (hint_χ (a + T₀) b (by linarith) hlt.le hb)).symm
            have h1 := hχ_le_len a (a + T₀) ha (by linarith) (by linarith)
            have h2 := hχ_zero_on (a + T₀) b hlt.le
              fun s hs hmem ↦ hemp.subset ⟨Ioo_subset_Icc_self hs, hmem⟩
            linarith
        linarith [hsub_dom a b ha hab hb, mul_le_mul_of_nonneg_left hχ_le_T₀ hη0]
      · have hS'_closed : IsClosed S' := isClosed_Icc_inter_preimage (K := closedBall x₀ r)
          isClosed_closedBall hγ_cont (by linarith) hb
        have hS'_bdd : BddBelow S' := ⟨a + T₀, fun _ hs ↦ hs.1.1⟩
        let s₁ : ℝ := sInf S'; have hs₁_mem : s₁ ∈ S' := hS'_closed.csInf_mem hne hS'_bdd
        have hs₁_ge := hs₁_mem.1.1; have hs₁_le := hs₁_mem.1.2
        have hχ_first : ∫ s in a..s₁, χ (γ s) ≤ T₀ := by
          have hsplit := (intervalIntegral.integral_add_adjacent_intervals
            (hint_χ a (a + T₀) ha (by linarith) (by linarith))
            (hint_χ (a + T₀) s₁ (by linarith) hs₁_ge (hs₁_le.trans hb))).symm
          have h1 := hχ_le_len a (a + T₀) ha (by linarith) (by linarith)
          have h2 := hχ_zero_on (a + T₀) s₁ hs₁_ge fun s hs hmem ↦
            hs.2.not_ge (csInf_le hS'_bdd ⟨⟨hs.1.le, hs.2.le.trans hs₁_le⟩, hmem⟩)
          linarith
        have hact_first :=
          hlong a s₁ ha (by linarith) (hs₁_le.trans hb) (by linarith) hγa hs₁_mem.2
        have hrest :=
          ih s₁ b (by linarith) hs₁_le hb (by push_cast at hlen; linarith) hs₁_mem.2
        have hact_split := (intervalIntegral.integral_add_adjacent_intervals
          (hγ_adm a s₁ ha (by linarith) (hs₁_le.trans hb)).2
          (hγ_adm s₁ b (by linarith) hs₁_le hb).2).symm
        have hχ_split := (intervalIntegral.integral_add_adjacent_intervals
          (hint_χ a s₁ ha (by linarith) (hs₁_le.trans hb))
          (hint_χ s₁ b (by linarith) hs₁_le hb)).symm
        have hη_first := mul_le_mul_of_nonneg_left hχ_first hη0
        change -(δ / 2) - 2 * B_u ≤ curveAction I L γ s₁ b + c * (b - s₁) -
          η * ∫ s in s₁..b, χ (γ s) at hrest
        change -(δ / 2) - 2 * B_u ≤ curveAction I L γ a b + c * (b - a) -
          η * ∫ s in a..b, χ (γ s)
        rw [curveAction_apply, hact_split, ← curveAction_apply, ← curveAction_apply,
          hχ_split, mul_add]
        linarith
  let S : Set ℝ := {s ∈ Icc a₀ b₀ | γ s ∈ closedBall x₀ r}
  rcases S.eq_empty_or_nonempty with hemp | hne_S
  · have hχ_zero_T := hχ_zero_on a₀ b₀ ha₀b₀
      fun s hs hmem ↦ hemp.subset ⟨Ioo_subset_Icc_self hs, hmem⟩
    have hδ0 : 0 ≤ δ / 2 := (mul_nonneg hη0 hT₀_pos.le).trans hηT₀
    rw [hχ_zero_T, mul_zero, sub_zero]; linarith [hsub_dom a₀ b₀ le_rfl ha₀b₀ le_rfl]
  · have hS_closed : IsClosed S := isClosed_Icc_inter_preimage (K := closedBall x₀ r)
      isClosed_closedBall hγ_cont le_rfl le_rfl
    have hS_bdd : BddBelow S := ⟨a₀, fun _ hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S; have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hne_S hS_bdd
    have hχ_pre := hχ_zero_on a₀ s₀ hs₀_mem.1.1 fun s hs hmem ↦
      hs.2.not_ge (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans hs₀_mem.1.2⟩, hmem⟩)
    have hact_pre := hsub_dom a₀ s₀ le_rfl hs₀_mem.1.1 hs₀_mem.1.2
    have hn_len : b₀ - s₀ ≤ (Nat.ceil (b₀ - s₀) : ℝ) * T₀ :=
      (Nat.le_ceil _).trans (by simpa using mul_le_mul_of_nonneg_left hT₀ (Nat.cast_nonneg _))
    have hpost :=
      hind (Nat.ceil (b₀ - s₀)) s₀ b₀ hs₀_mem.1.1 hs₀_mem.1.2 le_rfl hn_len hs₀_mem.2
    have hact_split := (intervalIntegral.integral_add_adjacent_intervals
      (hγ_adm a₀ s₀ le_rfl hs₀_mem.1.1 hs₀_mem.1.2).2
      (hγ_adm s₀ b₀ hs₀_mem.1.1 hs₀_mem.1.2 le_rfl).2).symm
    have hχ_split := (intervalIntegral.integral_add_adjacent_intervals
      (hint_χ a₀ s₀ le_rfl hs₀_mem.1.1 hs₀_mem.1.2)
      (hint_χ s₀ b₀ hs₀_mem.1.1 hs₀_mem.1.2 le_rfl)).symm
    rw [curveAction_apply, hact_split, ← curveAction_apply, ← curveAction_apply,
      hχ_split, hχ_pre, zero_add]
    linarith

end MatherHelpers

section MatherProperties

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]

/-- **Uniform compact velocity support of Mather measures:** there exists `R₁ > 0` depending
only on `H` such that every Mather measure is supported in `{z | ‖z.2‖ ≤ R₁}`. -/
theorem exists_support_subset_norm_le_of_isMatherMeasure
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    ∃ R₁ : ℝ, 0 < R₁ ∧
      ∀ μ : ProbabilityMeasure (TangentBundle I M), IsMatherMeasure I H μ →
        (μ : Measure (TangentBundle I M)).support ⊆
          {z : TangentBundle I M | ‖z.2‖ ≤ R₁} := by
  rcases isEmpty_or_nonempty M with hM | hne
  · exact ⟨1, one_pos, fun _ _ z _ ↦ (hM.false z.1).elim⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  let K₀ : ℝ := max (coercivityBound I H (criticalValue I H + 1)) 0
  obtain ⟨C, hC⟩ := hL_sup.exists_bound hL_cont (K₀ + 1)
  let R₁ : ℝ := max (C - criticalValue I H + 1) 1
  refine ⟨R₁, lt_of_lt_of_le one_pos (le_max_right _ _), fun μ hμ ↦ ?_⟩
  have hclosed_ball : IsClosed {z : TangentBundle I M | ‖z.2‖ ≤ R₁} :=
    isClosed_le (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)) continuous_const
  refine Measure.support_subset_of_isClosed hclosed_ball ?_
  set S : Set (TangentBundle I M) := {z : TangentBundle I M | ‖z.2‖ ≤ R₁}ᶜ
  have hreal_zero : (μ : Measure (TangentBundle I M)).real S = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ENNReal.toReal_nonneg
    rw [zero_add]; let ε' : ℝ := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε one_pos; have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
    obtain ⟨v, hv_sm, -, hv_H⟩ :=
      exists_contMDiff_approx_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu.1 hε'_pos
    have hv1 : ContMDiff I 𝓘(ℝ) 1 v := hv_sm.of_le (by simp)
    have hdv_bound : ∀ z : TangentBundle I M, differentialLift I v z ≤ K₀ * ‖z.2‖ :=
      fun z ↦ by
        let p : TangentSpace I z.1 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) v z.1
        have hH_le : H (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 p) ≤ criticalValue I H + 1 :=
          (hv_H z.1).trans (by linarith)
        have hp_norm := (norm_le_coercivityBound hH_sup hH_le).trans (le_max_left _ (0 : ℝ))
        change p z.2 ≤ K₀ * ‖z.2‖
        exact (le_abs_self _).trans ((p.le_opNorm z.2).trans
          (mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)))
    let f : TangentBundle I M → ℝ := fun z ↦
      (fenchelLagrangianBundle I H z + criticalValue I H) + ε' - differentialLift I v z
    have hf_nonneg : ∀ z : TangentBundle I M, 0 ≤ f z := fun z ↦ by
      let p : TangentSpace I z.1 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) v z.1
      have hYF := apply_le_fenchelLagrangianBundle_add hH_cont hH_sup z p
      have hH := hv_H z.1
      change 0 ≤ (fenchelLagrangianBundle I H z + criticalValue I H) + ε' - p z.2; linarith
    have hf_ge1 : ∀ z ∈ S, (1 : ℝ) ≤ f z := fun z hz ↦ by
      have hgt : R₁ < ‖z.2‖ := not_le.mp hz
      have hR₁_le : C - criticalValue I H + 1 ≤ R₁ := le_max_left _ _
      dsimp only [f]; nlinarith [hC z, hdv_bound z]
    have hint_dv := integrable_differentialLift hμ.isClosedMeasure.integrable_norm hv1
    have hint_Lc : Integrable (fun z ↦ fenchelLagrangianBundle I H z + criticalValue I H)
        (μ : Measure (TangentBundle I M)) := hμ.integrable.add (integrable_const _)
    have hint_Lcε : Integrable
        (fun z ↦ (fenchelLagrangianBundle I H z + criticalValue I H) + ε')
        (μ : Measure (TangentBundle I M)) := hint_Lc.add (integrable_const ε')
    have hf_int : Integrable f (μ : Measure (TangentBundle I M)) := hint_Lcε.sub hint_dv
    have hf_integral : ∫ z, f z ∂(μ : Measure (TangentBundle I M)) = ε' := by
      dsimp only [f]
      rw [integral_sub hint_Lcε hint_dv, integral_add hint_Lc (integrable_const ε'),
        hμ.integral_eq_zero, hμ.isClosedMeasure.integral_differentialLift_eq_zero hv1,
        integral_const, probReal_univ, one_smul]; ring
    have h1 : (μ : Measure (TangentBundle I M)).real S ≤
        ∫ z in S, f z ∂(μ : Measure (TangentBundle I M)) := by
      rw [show (μ : Measure (TangentBundle I M)).real S =
        ∫ _ in S, (1 : ℝ) ∂(μ : Measure (TangentBundle I M)) by
          rw [setIntegral_const, smul_eq_mul, mul_one]]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hf_int.integrableOn hclosed_ball.isOpen_compl.measurableSet hf_ge1
    exact (h1.trans (setIntegral_le_integral (s := S) hf_int
      (Eventually.of_forall hf_nonneg))).trans (hf_integral.le.trans (min_le_left ε 1))
  rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal_zero
  exact hreal_zero.resolve_right (measure_ne_top _ _)

/-- The Mather set `matherSet I H` lies inside a closed velocity disc bundle
`{z | ‖z.2‖ ≤ R₁}`. -/
theorem exists_matherSet_subset_norm_le
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    ∃ R₁ : ℝ, 0 < R₁ ∧
      matherSet I H ⊆ {z : TangentBundle I M | ‖z.2‖ ≤ R₁} := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨R₁, hR₁, hsupp⟩ :=
    exists_support_subset_norm_le_of_isMatherMeasure hH_cont hH_conv hH_sup
  refine ⟨R₁, hR₁, ?_⟩; rw [matherSet_def]
  exact closure_minimal (iUnion₂_subset fun μ hμ ↦ hsupp μ hμ)
    (isClosed_le (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x))
      continuous_const)

/-- Compactness of the Mather set `matherSet I H` in `TangentBundle I M`. -/
theorem isCompact_matherSet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    IsCompact (matherSet I H) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨R₁, -, hsub⟩ := exists_matherSet_subset_norm_le hH_cont hH_conv hH_sup
  exact (isCompact_tangentBundle_norm_le (I := I) (M := M) R₁).of_isClosed_subset
    (by rw [matherSet_def]; exact isClosed_closure) hsub

/-- Compactness of the projected Mather set `projectedMatherSet I H` in `M`. -/
theorem isCompact_projectedMatherSet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    IsCompact (projectedMatherSet I H) :=
  (isCompact_matherSet hH_cont hH_conv hH_sup).image
    (FiberBundle.continuous_proj E (TangentSpace I))

/-- **Weak-* compactness of the set of Mather measures:** `matherMeasures I H` is compact in
`ProbabilityMeasure (TangentBundle I M)`. -/
theorem isCompact_matherMeasures
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    IsCompact (matherMeasures I H) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  obtain ⟨R₁, -, hsupp⟩ :=
    exists_support_subset_norm_le_of_isMatherMeasure hH_cont hH_conv hH_sup
  let K : Set (TangentBundle I M) := {z : TangentBundle I M | ‖z.2‖ ≤ R₁}
  have hK : IsCompact K := isCompact_tangentBundle_norm_le (I := I) (M := M) R₁
  have hclosed : IsClosed (matherMeasures I H) := by
    rw [isClosed_iff_clusterPt]; intro μ hcl
    let l : Filter (ProbabilityMeasure (TangentBundle I M)) := 𝓝 μ ⊓ 𝓟 (matherMeasures I H)
    have : l.NeBot := hcl; have htend : Tendsto id l (𝓝 μ) := tendsto_inf_left tendsto_id
    have hmem : ∀ᶠ ν in l, ν ∈ matherMeasures I H :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    have hsupp_l : ∀ᶠ ν : ProbabilityMeasure (TangentBundle I M) in l,
        (ν : Measure (TangentBundle I M)).support ⊆ K := hmem.mono fun ν hν ↦ hsupp ν hν
    have hμ_closed := isClosedMeasure_of_tendsto_of_support_subset_isCompact hK htend hsupp_l
      (hmem.mono fun _ hν ↦ hν.isClosedMeasure)
    obtain ⟨hμ_supp, htend_int⟩ :=
      tendsto_integral_of_support_subset_isCompact hK htend hsupp_l
    have hμ_int := integrable_of_continuous_of_support_subset_isCompact hK hμ_supp hL_cont
    have hlim := htend_int (hL_cont.add continuous_const :
      Continuous fun z ↦ fenchelLagrangianBundle I H z + criticalValue I H)
    have hzero : Tendsto (fun ν : ProbabilityMeasure (TangentBundle I M) ↦
        ∫ z, (fenchelLagrangianBundle I H z + criticalValue I H)
          ∂(ν : Measure (TangentBundle I M))) l (𝓝 0) :=
      tendsto_const_nhds.congr' (hmem.mono fun _ hν ↦ hν.integral_eq_zero.symm)
    exact ⟨hμ_closed, hμ_int, tendsto_nhds_unique hlim hzero⟩
  exact (isCompact_probabilityMeasure_subset_compact hK).of_isClosed_subset hclosed
    fun μ hμ ↦ hsupp μ hμ

omit [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] in
private lemma exists_time_lower_bound_minimalAction_on_closedBall
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {x₀ : M} {r' δ : ℝ} (hδ : 0 < δ) (hball :
      ∀ x ∈ closedBall x₀ r', ∀ y ∈ closedBall x₀ r', δ ≤ peierlsBarrier I H x y) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      ∀ x ∈ closedBall x₀ r', ∀ y ∈ closedBall x₀ r',
        δ / 2 ≤ minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t := by
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction_ge_one hL_conv hL_cont hL_sup
  obtain ⟨C, -, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
  let ρ : ℝ := δ / (8 * ((K : ℝ) + 1)); have hρ_pos : 0 < ρ := by positivity
  have hK_prod : IsCompact (closedBall x₀ r' ×ˢ closedBall x₀ r') :=
    isClosed_closedBall.isCompact.prod isClosed_closedBall.isCompact
  obtain ⟨_, hs_sub, hs_fin, hcover⟩ := hK_prod.elim_finite_subcover_image
    (fun (p : M × M) _ ↦ isOpen_ball (x := p) (ε := ρ))
    fun p hp ↦ mem_biUnion hp (mem_ball_self hρ_pos)
  have hex_T : ∀ p ∈ hs_fin.toFinset, ∃ Tp : ℝ, ∀ t : ℝ, Tp ≤ t →
      3 * δ / 4 ≤ minimalAction I (fenchelLagrangianBundle I H) t p.1 p.2 +
        criticalValue I H * t := fun p hp ↦ by
    have hpK := hs_sub (hs_fin.mem_toFinset.mp hp); have hp_ge := hball p.1 hpK.1 p.2 hpK.2
    have hne_s : {a : ℝ | ∀ᶠ t in atTop,
        a ≤ minimalAction I (fenchelLagrangianBundle I H) t p.1 p.2 +
          criticalValue I H * t}.Nonempty :=
      ⟨-C, eventually_atTop.mpr ⟨1, fun t ht ↦ (abs_le.mp (hC t ht p.1 p.2)).1⟩⟩
    obtain ⟨a, ha_ev, ha_gt⟩ := exists_lt_of_lt_csSup hne_s
      (show 3 * δ / 4 < sSup _ by rw [← Filter.liminf_eq, ← peierlsBarrier_apply]; linarith)
    obtain ⟨Tp, hTp⟩ := eventually_atTop.mp ha_ev
    exact ⟨Tp, fun t ht ↦ ha_gt.le.trans (hTp t ht)⟩
  classical
  let s := hs_fin.toFinset
  let T_fun : M × M → ℝ := fun p ↦ if hp : p ∈ s then (hex_T p hp).choose else 0
  let T₀ : ℝ := 1 + ∑ p ∈ s, max (T_fun p) 0
  have hT₀_ge1 : 1 ≤ T₀ := by
    have hsum : 0 ≤ ∑ p ∈ s, max (T_fun p) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  refine ⟨T₀, hT₀_ge1, fun t ht x hx y hy ↦ ?_⟩
  obtain ⟨p, hp_set, hxy_p⟩ := mem_iUnion₂.mp (hcover (show (x, y) ∈ _ from ⟨hx, hy⟩))
  have hp : p ∈ s := hs_fin.mem_toFinset.mpr hp_set
  have ht_Tp : (hex_T p hp).choose ≤ t := by
    have hle_sum := Finset.single_le_sum (f := fun q ↦ max (T_fun q) 0)
      (fun _ _ ↦ le_max_right _ _) hp
    have hTf : T_fun p = (hex_T p hp).choose := dite_eq_left hp
    linarith [le_max_left (T_fun p) 0]
  have hp_act := (hex_T p hp).choose_spec t ht_Tp
  have hd1 : dist x p.1 < ρ := (le_max_left _ _).trans_lt (mem_ball.mp hxy_p)
  have hd2 : dist y p.2 < ρ := (le_max_right _ _).trans_lt (mem_ball.mp hxy_p)
  have hlip1 := ((hK t (hT₀_ge1.trans ht)).1 y).dist_le_mul x p.1
  have hlip2 := ((hK t (hT₀_ge1.trans ht)).2 p.1).dist_le_mul y p.2
  rw [Real.dist_eq] at hlip1 hlip2
  have hKρ : (K : ℝ) * ρ ≤ δ / 8 := by
    calc (K : ℝ) * ρ ≤ ((K : ℝ) + 1) * (δ / (8 * ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = δ / 8 := by field_simp
  linarith [(abs_le.mp hlip1).1, (abs_le.mp hlip2).1,
    (mul_le_mul_of_nonneg_left hd1.le K.coe_nonneg).trans hKρ,
    (mul_le_mul_of_nonneg_left hd2.le K.coe_nonneg).trans hKρ]

private lemma criticalValue_lt_add_cutoff
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsMatherMeasure I H μ)
    {z₀ : TangentBundle I M} (hz₀ : z₀ ∈ (μ : Measure (TangentBundle I M)).support)
    {χ : M → ℝ} (hχ_cont : Continuous χ) (hχ_nonneg : ∀ x, 0 ≤ χ x)
    (hχ_le1 : ∀ x, χ x ≤ 1) (hχ_z₀ : χ z₀.1 = 1) {η : ℝ} (hη : 0 < η) :
    let H_η : CotangentBundle I M → ℝ := fun w ↦ H w + η * χ w.1
    Continuous H_η ∧ IsFiberConvexHamiltonian I H_η ∧ IsFiberSuperlinearHamiltonian I H_η ∧
      criticalValue I H < criticalValue I H_η := by
  intro H_η; have hne : Nonempty M := ⟨z₀.1⟩
  have hH_η_cont : Continuous H_η := hH_cont.add
    (continuous_const.mul (hχ_cont.comp (FiberBundle.continuous_proj (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))))
  have hH_η_conv : IsFiberConvexHamiltonian I H_η := fun x ↦
    (hH_conv x).add (convexOn_const (η * χ x) convex_univ)
  have hH_η_sup : IsFiberSuperlinearHamiltonian I H_η := fun K' ↦ by
    obtain ⟨R, hR, htail⟩ := hH_sup K'
    exact ⟨R, hR, fun w hw ↦ (htail w hw).trans (by
      dsimp only [H_η]; linarith [mul_nonneg hη.le (hχ_nonneg w.1)])⟩
  refine ⟨hH_η_cont, hH_η_conv, hH_η_sup, ?_⟩
  have hχ_int0 : Integrable (fun z : TangentBundle I M ↦ χ z.1)
      (μ : Measure (TangentBundle I M)) :=
    Integrable.of_mem_Icc 0 1
      (hχ_cont.comp (FiberBundle.continuous_proj E (TangentSpace I))).aemeasurable
      (Eventually.of_forall fun z ↦ ⟨hχ_nonneg z.1, hχ_le1 z.1⟩)
  have hint_χ_pos : 0 < ∫ z, χ z.1 ∂(μ : Measure (TangentBundle I M)) := by
    let U : Set (TangentBundle I M) := {z | (1 / 2 : ℝ) < χ z.1}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (hχ_cont.comp (FiberBundle.continuous_proj E (TangentSpace I)))
    have hz₀_U : z₀ ∈ U := by change (1 / 2 : ℝ) < χ z₀.1; rw [hχ_z₀]; norm_num
    have hμU_pos : 0 < (μ : Measure (TangentBundle I M)).real U :=
      ENNReal.toReal_pos ((Measure.mem_support_iff_forall z₀).mp hz₀ U
        (hU_open.mem_nhds hz₀_U)).ne' (measure_ne_top _ _)
    have h1 : (1 / 2 : ℝ) * (μ : Measure (TangentBundle I M)).real U ≤
        ∫ z in U, χ z.1 ∂(μ : Measure (TangentBundle I M)) := by
      rw [show (1 / 2 : ℝ) * (μ : Measure (TangentBundle I M)).real U =
        ∫ _ in U, (1 / 2 : ℝ) ∂(μ : Measure (TangentBundle I M)) by
          rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hχ_int0.integrableOn hU_open.measurableSet fun _ hz ↦ le_of_lt hz
    have h2 :=
      setIntegral_le_integral (s := U) hχ_int0 (Eventually.of_forall fun z ↦ hχ_nonneg z.1)
    linarith
  obtain ⟨u_η, hu_η⟩ := exists_isStationaryHJSolution_criticalValue hH_η_cont hH_η_sup
  have hL_η_eq := fenchelLagrangianBundle_add_base hH_cont hH_sup (fun x ↦ η * χ x)
  have hχ_int : Integrable (fun z : TangentBundle I M ↦ η * χ z.1)
      (μ : Measure (TangentBundle I M)) := hχ_int0.const_mul η
  have hL_η_int : Integrable (fenchelLagrangianBundle I H_η)
      (μ : Measure (TangentBundle I M)) :=
    (hμ.integrable.sub hχ_int).congr (Eventually.of_forall fun z ↦ (hL_η_eq z).symm)
  have hlow := le_integral_fenchelLagrangian_add_const_of_isClosedMeasure
    hH_η_cont hH_η_conv hH_η_sup hu_η.1 hμ.isClosedMeasure hL_η_int
  have hint_Lc : Integrable (fun z ↦ fenchelLagrangianBundle I H z + criticalValue I H)
      (μ : Measure (TangentBundle I M)) := hμ.integrable.add (integrable_const _)
  have hint_sub : Integrable
      (fun z ↦ (fenchelLagrangianBundle I H z + criticalValue I H) - η * χ z.1)
      (μ : Measure (TangentBundle I M)) := hint_Lc.sub hχ_int
  have hrewrite :
      ∫ z, (fenchelLagrangianBundle I H_η z + criticalValue I H_η)
        ∂(μ : Measure (TangentBundle I M)) =
      (∫ z, (fenchelLagrangianBundle I H z + criticalValue I H)
        ∂(μ : Measure (TangentBundle I M))) -
        η * (∫ z, χ z.1 ∂(μ : Measure (TangentBundle I M))) +
        (criticalValue I H_η - criticalValue I H) := by
    have heq_fn : (fun z ↦ fenchelLagrangianBundle I H_η z + criticalValue I H_η) =
        fun z ↦ ((fenchelLagrangianBundle I H z + criticalValue I H) - η * χ z.1) +
          (criticalValue I H_η - criticalValue I H) := by ext z; rw [hL_η_eq z]; ring
    rw [heq_fn, integral_add hint_sub (integrable_const _), integral_sub hint_Lc hχ_int,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hrewrite, hμ.integral_eq_zero] at hlow; nlinarith

omit [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] in
private lemma cutoff_criticalValue_contradiction [Nonempty M]
    {H H_η : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (hH_η_cont : Continuous H_η) (hH_η_conv : IsFiberConvexHamiltonian I H_η)
    (hH_η_sup : IsFiberSuperlinearHamiltonian I H_η)
    (hc_lt : criticalValue I H < criticalValue I H_η)
    {x₀ : M} {r' δ T₀ η : ℝ} {χ : M → ℝ}
    (hL_η_eq : ∀ z : TangentBundle I M,
      fenchelLagrangianBundle I H_η z = fenchelLagrangianBundle I H z - η * χ z.1)
    (hT₀_ge1 : 1 ≤ T₀) (hη_nonneg : 0 ≤ η) (hηT₀ : η * T₀ ≤ δ / 2)
    (hχ_cont : Continuous χ) (hχ_le1 : ∀ x, χ x ≤ 1)
    (hχ_zero : ∀ x, x ∉ closedBall x₀ r' → χ x = 0)
    (hT₀ : ∀ t : ℝ, T₀ ≤ t → ∀ x ∈ closedBall x₀ r', ∀ y ∈ closedBall x₀ r',
      δ / 2 ≤ minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t) :
    False := by
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  obtain ⟨u_η, hu_η⟩ := exists_isStationaryHJSolution_criticalValue hH_η_cont hH_η_sup
  obtain ⟨u_max, -, hu_max⟩ := (isCompact_univ (X := M)).exists_isMaxOn
    ⟨x₀, mem_univ x₀⟩ hu.1.continuous.abs.continuousOn
  obtain ⟨uη_max, -, huη_max⟩ := (isCompact_univ (X := M)).exists_isMaxOn
    ⟨x₀, mem_univ x₀⟩ hu_η.1.continuous.abs.continuousOn
  let B_u : ℝ := |u u_max|; let B_η : ℝ := |u_η uη_max|
  obtain ⟨γ, -, hγ_back⟩ :=
    ((isStationaryHJSolution_iff_exists_isBackwardCalibratedCurve hH_η_cont hH_η_conv
      hH_η_sup).mp hu_η).2 x₀
  have hc_pos : 0 < criticalValue I H_η - criticalValue I H := sub_pos.mpr hc_lt
  obtain ⟨T, hT_pos, hT_eq⟩ : ∃ T : ℝ, 0 < T ∧
      (criticalValue I H_η - criticalValue I H) * T = 2 * B_η + δ / 2 + 4 * B_u + 1 := by
    refine ⟨(2 * B_η + δ / 2 + 4 * B_u + 1) / (criticalValue I H_η - criticalValue I H), ?_,
      mul_div_cancel₀ _ hc_pos.ne'⟩
    have h1 := abs_nonneg (u u_max); have h2 := abs_nonneg (u_η uη_max)
    have h3 := (mul_nonneg hη_nonneg (zero_le_one.trans hT₀_ge1)).trans hηT₀
    positivity
  have hT_neg : -T ≤ 0 := by linarith
  have hcal_T := hγ_back.on_neg_zero hT_pos.le
  have hγ_cont_T : ContinuousOn γ (Icc (-T) 0) := by
    have h1 := hcal_T.admissible.1.continuousOn'; rwa [uIcc_of_le hT_neg] at h1
  have hγ_adm_L : ∀ a b : ℝ, -T ≤ a → a ≤ b → b ≤ 0 →
      IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b := fun a b ha hab hb ↦ by
    have hadm_η := isActionAdmissibleOn_mono hcal_T.admissible
      (by rw [uIcc_of_le hab, uIcc_of_le hT_neg]; exact Icc_subset_Icc ha hb)
    have hχ_int : IntervalIntegrable (fun s ↦ η * χ (γ s)) volume a b :=
      (continuousOn_const.mul (hχ_cont.comp_continuousOn
        (hγ_cont_T.mono (Icc_subset_Icc ha hb)))).intervalIntegrable_of_Icc hab
    have hfun : (fun s ↦ fenchelLagrangianBundle I H (curveVelocityLift I γ s)) =
        fun s ↦ fenchelLagrangianBundle I H_η (curveVelocityLift I γ s) + η * χ (γ s) := by
      ext s; rw [hL_η_eq, curveVelocityLift_proj]; ring
    exact ⟨hadm_η.1, hfun ▸ hadm_η.2.add hχ_int⟩
  have h_total : -(δ / 2) - 4 * B_u ≤ curveAction I (fenchelLagrangianBundle I H) γ (-T) 0 +
      criticalValue I H * (0 - -T) - η * ∫ s in (-T)..0, χ (γ s) :=
    greedy_action_lower_bound (c := criticalValue I H) (B_u := B_u)
      hT₀_ge1 hη_nonneg hηT₀ hχ_cont hχ_le1 hχ_zero hγ_cont_T hT_neg hγ_adm_L
      (fun a b ha hab hb ↦ by
        have hdom :=
          hu.1.sub_le_curveAction_add hH_cont hH_conv hH_sup hab (hγ_adm_L a b ha hab hb)
        linarith [(abs_le.mp (hu_max (mem_univ (γ a)))).2,
          (abs_le.mp (hu_max (mem_univ (γ b)))).1])
      (fun a b ha hab hb hlen hγa hγb ↦ by
        linarith [minimalAction_le_curveAction_of_le hL_cont hL_sup hab (hγ_adm_L a b ha hab hb),
          hT₀ (b - a) hlen (γ a) hγa (γ b) hγb])
  have hcal_eq := hcal_T.action_eq
  have hint_χ_T : IntervalIntegrable (fun s ↦ χ (γ s)) volume (-T) 0 :=
    (hχ_cont.comp_continuousOn hγ_cont_T).intervalIntegrable_of_Icc hT_neg
  have hLη_split : curveAction I (fenchelLagrangianBundle I H_η) γ (-T) 0 =
      curveAction I (fenchelLagrangianBundle I H) γ (-T) 0 - η * ∫ s in (-T)..0, χ (γ s) := by
    rw [curveAction_apply, curveAction_apply]
    have hfun : (fun s ↦ fenchelLagrangianBundle I H_η (curveVelocityLift I γ s)) =
        fun s ↦ fenchelLagrangianBundle I H (curveVelocityLift I γ s) - η * χ (γ s) := by
      ext s; rw [hL_η_eq, curveVelocityLift_proj]
    rw [hfun, intervalIntegral.integral_sub (hγ_adm_L (-T) 0 le_rfl hT_neg le_rfl).2
      (hint_χ_T.const_mul η), intervalIntegral.integral_const_mul]
  rw [hLη_split, sub_neg_eq_add, zero_add] at hcal_eq
  rw [sub_neg_eq_add, zero_add] at h_total
  linarith [(abs_le.mp (huη_max (mem_univ (γ 0)))).2,
    (abs_le.mp (huη_max (mem_univ (γ (-T))))).1]

private lemma image_proj_support_subset_projectedAubrySet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsMatherMeasure I H μ) :
    Bundle.TotalSpace.proj '' (μ : Measure (TangentBundle I M)).support ⊆
      projectedAubrySet I H := by
  rintro x₀ ⟨z₀, hz₀_supp, rfl⟩; by_contra hx₀_not
  have hne : Nonempty M := ⟨z₀.1⟩
  have hpos : 0 < peierlsBarrier I H z₀.1 z₀.1 :=
    lt_of_le_of_ne (peierlsBarrier_self_nonneg hH_cont hH_conv hH_sup z₀.1) (Ne.symm hx₀_not)
  let δ : ℝ := peierlsBarrier I H z₀.1 z₀.1 / 2; have hδ_pos : 0 < δ := half_pos hpos
  obtain ⟨K₁, hK₁⟩ := peierlsBarrier_lipschitzWith_fst hH_cont hH_conv hH_sup
  obtain ⟨K₂, hK₂⟩ := peierlsBarrier_lipschitzWith_snd hH_cont hH_conv hH_sup
  let r' : ℝ := δ / (2 * ((K₁ : ℝ) + K₂ + 1)); have hr'_pos : 0 < r' := by positivity
  have hball_ge : ∀ x ∈ closedBall z₀.1 r', ∀ y ∈ closedBall z₀.1 r',
      δ ≤ peierlsBarrier I H x y := fun x hx y hy ↦ by
    have h1 := (hK₁ y).dist_le_mul x z₀.1; have h2 := (hK₂ z₀.1).dist_le_mul y z₀.1
    have htri := dist_triangle (peierlsBarrier I H x y) (peierlsBarrier I H z₀.1 y)
      (peierlsBarrier I H z₀.1 z₀.1)
    rw [Real.dist_eq] at htri
    have hK_bound : ((K₁ : ℝ) + K₂) * r' ≤ δ := by
      calc ((K₁ : ℝ) + K₂) * r'
          ≤ ((K₁ : ℝ) + K₂ + 1) * (δ / (2 * ((K₁ : ℝ) + K₂ + 1))) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = δ / 2 := by field_simp
        _ ≤ δ := by linarith
    have hδ_eq : peierlsBarrier I H z₀.1 z₀.1 = 2 * δ := by dsimp [δ]; ring
    linarith [(abs_le.mp (htri.trans (add_le_add h1 h2))).1,
      mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K₁.coe_nonneg,
      mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) K₂.coe_nonneg]
  obtain ⟨T₀, hT₀_ge1, hT₀⟩ := exists_time_lower_bound_minimalAction_on_closedBall
    hH_cont hH_conv hH_sup hδ_pos hball_ge
  let χ : M → ℝ := fun x ↦ max 0 (1 - dist x z₀.1 / r')
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r'))
  have hχ_nonneg : ∀ x, 0 ≤ χ x := fun _ ↦ le_max_left _ _
  have hχ_le1 : ∀ x, χ x ≤ 1 := fun x ↦
    max_le zero_le_one (sub_le_self 1 (div_nonneg dist_nonneg hr'_pos.le))
  have hχ_zero : ∀ x, x ∉ closedBall z₀.1 r' → χ x = 0 := fun x hx ↦
    max_eq_left (by linarith [(one_le_div hr'_pos).mpr (not_le.mp hx).le])
  let η : ℝ := min 1 (δ / (2 * T₀)); have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hηT₀ : η * T₀ ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq (by field_simp)
  obtain ⟨hH_η_cont, hH_η_conv, hH_η_sup, hc_lt⟩ := criticalValue_lt_add_cutoff
    hH_cont hH_conv hH_sup hμ hz₀_supp hχ_cont hχ_nonneg hχ_le1 (by simp [χ]) hη_pos
  exact cutoff_criticalValue_contradiction hH_cont hH_conv hH_sup hH_η_cont hH_η_conv hH_η_sup
    hc_lt (fenchelLagrangianBundle_add_base hH_cont hH_sup (fun x ↦ η * χ x))
    hT₀_ge1 hη_pos.le hηT₀ hχ_cont hχ_le1 hχ_zero hT₀

/-- Every projected Mather measure is supported inside `projectedAubrySet I H`. -/
theorem support_map_proj_subset_projectedAubrySet
    [MeasurableSpace M] [BorelSpace M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsMatherMeasure I H μ) :
    ((μ : Measure (TangentBundle I M)).map
      (Bundle.TotalSpace.proj : TangentBundle I M → M)).support ⊆ projectedAubrySet I H := by
  have : SecondCountableTopology (TangentBundle I M) :=
    secondCountableTopology_tangentBundle' I M
  have hclosed := isClosed_projectedAubrySet hH_cont hH_conv hH_sup
  refine Measure.support_subset_of_isClosed hclosed ?_
  rw [mem_ae_iff, Measure.map_apply (FiberBundle.continuous_proj E (TangentSpace I)).measurable
    hclosed.isOpen_compl.measurableSet]
  have hsub :
      (Bundle.TotalSpace.proj : TangentBundle I M → M) ⁻¹' (projectedAubrySet I H)ᶜ ⊆
        ((μ : Measure (TangentBundle I M)).support)ᶜ := fun z hz hsupp ↦
    hz (image_proj_support_subset_projectedAubrySet hH_cont hH_conv hH_sup hμ ⟨z, hsupp, rfl⟩)
  exact measure_mono_null hsub Measure.measure_compl_support

/-- **Inclusion of the projected Mather set in the projected Aubry set.** -/
theorem projectedMatherSet_subset_projectedAubrySet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    projectedMatherSet I H ⊆ projectedAubrySet I H := by
  have hpre : matherSet I H ⊆
      (Bundle.TotalSpace.proj : TangentBundle I M → M) ⁻¹' projectedAubrySet I H := by
    rw [matherSet_def]
    exact closure_minimal
      (iUnion₂_subset fun μ hμ z hz ↦
        image_proj_support_subset_projectedAubrySet hH_cont hH_conv hH_sup hμ ⟨z, hz, rfl⟩)
      ((isClosed_projectedAubrySet hH_cont hH_conv hH_sup).preimage
        (FiberBundle.continuous_proj E (TangentSpace I)))
  rintro x ⟨z, hz, rfl⟩; exact hpre hz

end MatherProperties

/-! ### Non-vacuity and non-tautology witness -/

section Witnesses

/-- Concrete non-vacuity and non-tautology witness on `Metric.sphere (0 : ℂ) 1` with kinetic
Hamiltonian `H (x, p) = (1 / 2) * ‖p‖ ^ 2`. -/
theorem witness_circle_peierls_mather :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : RiemannianBundle fun x : M ↦ TangentSpace (𝓡 1) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M) (_ : CompactSpace M) (_ : Nonempty M)
      (_ : MeasurableSpace (TangentBundle (𝓡 1) M)) (_ : BorelSpace (TangentBundle (𝓡 1) M))
      (x₀ : M) (v₀ : TangentSpace (𝓡 1) x₀),
      let H : CotangentBundle (𝓡 1) M → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
      v₀ ≠ 0 ∧ Continuous H ∧ IsFiberConvexHamiltonian (𝓡 1) H ∧
      IsFiberSuperlinearHamiltonian (𝓡 1) H ∧ x₀ ∈ projectedAubrySet (𝓡 1) H ∧
      IsMatherMeasure (𝓡 1) H (diracProba
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ (0 : TangentSpace (𝓡 1) x₀))) ∧
      ¬ IsMatherMeasure (𝓡 1) H
        (diracProba (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ v₀)) := by
  let S : Type := Metric.sphere (0 : ℂ) 1
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.1 <| IsConnected.isPreconnected <|
      isConnected_sphere (by norm_num [← Module.finrank_eq_rank, Complex.finrank_real_complex])
        (0 : ℂ) zero_le_one
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let instM : MetricSpace S := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) S
  let _ : MetricSpace S := instM; let _ : PseudoMetricSpace S := instM.toPseudoMetricSpace
  let _ : MeasurableSpace (TangentBundle (𝓡 1) S) := borel (TangentBundle (𝓡 1) S)
  have : BorelSpace (TangentBundle (𝓡 1) S) := ⟨rfl⟩
  let x₀ : S := ⟨1, by simp⟩; have hne : Nonempty S := ⟨x₀⟩
  have instContRiem : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : S ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp)
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : S ↦ TangentSpace (𝓡 1) x) := instContRiem.toIsContinuousRiemannianBundle
  have : IsManifold (𝓡 1) ∞ S := IsManifold.of_le (n := ⊤) le_top
  have : T2Space (TangentBundle (𝓡 1) S) := TauCeti.FiberBundle.t2Space_totalSpace
  let H : CotangentBundle (𝓡 1) S → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hH_cont : Continuous H := continuous_const.mul
    ((TauCeti.CotangentBundle.continuous_norm_snd (I := 𝓡 1) (M := S)).pow 2)
  have hH_conv : IsFiberConvexHamiltonian (𝓡 1) H :=
    isFiberConvexHamiltonian_half_norm_sq (I := 𝓡 1)
  have hH_sup : IsFiberSuperlinearHamiltonian (𝓡 1) H :=
    isFiberSuperlinearHamiltonian_half_norm_sq (I := 𝓡 1)
  have hsol : IsStationaryHJSolution (𝓡 1) H 0 (fun _ ↦ 0) :=
    (isStationaryHJSolution_iff_of_contMDiff contMDiff_const).mpr fun x ↦ by
      have hm : (mfderiv (𝓡 1) 𝓘(ℝ) (fun _ : S ↦ (0 : ℝ)) x :
          TangentSpace (𝓡 1) x →L[ℝ] ℝ) = 0 := by
        ext v; rw [(hasMFDerivAt_const (0 : ℝ) x).mfderiv]
      have hmf : (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x
          (mfderiv (𝓡 1) 𝓘(ℝ) (fun _ : S ↦ (0 : ℝ)) x) : CotangentBundle (𝓡 1) S) =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x 0 :=
        CotangentBundle.ext rfl fun v ↦ congrArg (fun L ↦ L v) hm
      rw [hmf]; simp [H]
  have hcrit : criticalValue (𝓡 1) H = 0 :=
    criticalValue_eq_of_isStationaryHJSolution (I := 𝓡 1) hH_cont hH_sup hsol
  let z₀ : TangentBundle (𝓡 1) S := TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ 0
  have hL0 : fenchelLagrangianBundle (𝓡 1) H z₀ = 0 := by
    rw [fenchelLagrangianBundle_apply]
    refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_) (le_csSup ⟨0, ?_⟩ ⟨0, by simp [H]⟩) <;>
      · rintro _ ⟨p, rfl⟩; simp only [z₀, map_zero, zero_sub, H]; nlinarith [sq_nonneg ‖p‖]
  have hmather0 : IsMatherMeasure (𝓡 1) H (diracProba z₀) := by
    refine ⟨isClosedMeasure_dirac_zero x₀, ?_, ?_⟩
    · change Integrable (fenchelLagrangianBundle (𝓡 1) H) (Measure.dirac z₀)
      exact integrable_dirac (by simp)
    · change ∫ z, (fenchelLagrangianBundle (𝓡 1) H z + criticalValue (𝓡 1) H)
        ∂Measure.dirac z₀ = 0
      rw [integral_dirac, hL0, hcrit, add_zero]
  have hx₀_aubry : x₀ ∈ projectedAubrySet (𝓡 1) H := by
    have hsupp0 : z₀ ∈ (diracProba z₀ : Measure (TangentBundle (𝓡 1) S)).support := by
      change z₀ ∈ (Measure.dirac z₀).support; rw [Measure.mem_support_iff_forall]; intro U hU
      obtain ⟨V, hVU, hVopen, hzV⟩ := mem_nhds_iff.mp hU
      have hposV : (0 : ℝ≥0∞) < Measure.dirac z₀ V := by
        rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem hzV]
        exact zero_lt_one
      exact hposV.trans_le (measure_mono hVU)
    exact image_proj_support_subset_projectedAubrySet hH_cont hH_conv hH_sup hmather0
      ⟨_, hsupp0, rfl⟩
  let e := trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) x₀
  let u₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) h; simp [u₁] at h0
  let v₀ : TangentSpace (𝓡 1) x₀ := e.symmL ℝ x₀ u₁
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hu₁_ne <| by
    have h1 := congrArg (e.continuousLinearMapAt ℝ x₀) h
    rw [e.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' x₀) u₁,
      map_zero] at h1; exact h1
  have hnot_mather : ¬ IsMatherMeasure (𝓡 1) H
      (diracProba (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ v₀)) := by
    intro hm; have hint := hm.integral_eq_zero
    change ∫ z, (fenchelLagrangianBundle (𝓡 1) H z + criticalValue (𝓡 1) H)
      ∂Measure.dirac (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ v₀) = 0 at hint
    rw [integral_dirac, hcrit, add_zero] at hint
    obtain ⟨q, hq_norm, hq_apply⟩ := exists_dual_vector ℝ v₀ (norm_ne_zero_iff.mpr hv₀_ne)
    let p : TangentSpace (𝓡 1) x₀ →L[ℝ] ℝ := ‖v₀‖ • q
    have hp_norm : ‖p‖ = ‖v₀‖ := by
      dsimp only [p]; rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), hq_norm, mul_one]
    have hp_apply : p v₀ = ‖v₀‖ ^ 2 := by
      dsimp only [p]; rw [smul_apply, smul_eq_mul, hq_apply, RCLike.ofReal_real_eq_id, id_eq, sq]
    have hYF := apply_le_fenchelLagrangianBundle_add hH_cont hH_sup
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ v₀) p
    dsimp only [H] at hYF; rw [hp_apply, hp_norm, hint] at hYF
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)]
  exact ⟨S, instM, inferInstance, inferInstance, inferInstance, instContRiem, inferInstance,
    inferInstance, hne, inferInstance, inferInstance, x₀, v₀, hv₀_ne, hH_cont, hH_conv,
    hH_sup, hx₀_aubry, hmather0, hnot_mather⟩

end Witnesses

end Dynamics

end
