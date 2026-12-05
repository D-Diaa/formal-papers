/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.ClosedSymmetricForm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import PaperLib.Analysis.PositiveDefinite.MercerTrace
import PaperLib.Analysis.Semigroups.Approximation
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.LinearMapCompletion
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Closed Convex Invariance, Monotone Form Convergence, and Closability

Ouhabaz closed convex set invariance for the semigroup of a closed symmetric form, variational
Dirichlet principles, monotone increasing and decreasing form convergence (with a core),
closability and canonical form closure via Hilbert completion, and concrete non-closability
witnesses.

## Main declarations

* `Analysis.realConvexProj`, `Analysis.eq_realConvexProj_iff`,
  `Analysis.ClosedSymmetricForm.mapsTo_semigroup_iff_form_nonneg`.
* `Analysis.ClosedSymmetricForm.dirichletEnergy`,
  `Analysis.ClosedSymmetricForm.variationalFunctional`,
  `Analysis.ClosedSymmetricForm.instPartialOrder`,
  `Analysis.ClosedSymmetricForm.inner_resolvent_le_of_le`,
  `Analysis.ClosedSymmetricForm.tendsto_resolvent_of_monotone_increasing`,
  `Analysis.ClosedSymmetricForm.tendsto_resolvent_of_monotone_decreasing_of_core`.
* `Analysis.IsClosableForm`, `Analysis.ClosedSymmetricForm.isClosableForm`,
  `Analysis.closureForm`, `Analysis.eq_closureForm_of_dense`.
* `Analysis.innerProductSymmetricForm`, `Analysis.zeroSymmetricForm`,
  `Analysis.zeroSymmetricForm_lt_innerProductSymmetricForm_fin2`,
  `Analysis.pointEvalForm`, `Analysis.not_isClosableForm_pointEvalForm`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal unitInterval

namespace Analysis

private lemma tendsto_of_dist_lt_inv {X : Type*} [MetricSpace X] {u : ℕ → X} {y : X}
    (hu : ∀ n, dist (u n) y < 1 / ((n : ℝ) + 1)) : Tendsto u atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ (hu n).trans ?_⟩
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hN' : 1 / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hn))
  rw [div_lt_iff₀ hε] at hN'; linarith

/-! ### Real Hilbert convex projection and Ouhabaz closed convex set invariance -/

section ConvexProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Metric projection onto a nonempty closed convex subset `C` of a real Hilbert space `H`. -/
def realConvexProj {C : Set H} (hCne : C.Nonempty) (hCc : IsClosed C)
    (hCconv : Convex ℝ C) (u : H) : H :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hCne hCc.isComplete hCconv u)

theorem realConvexProj_mem {C : Set H} (hCne : C.Nonempty) (hCc : IsClosed C)
    (hCconv : Convex ℝ C) (u : H) : realConvexProj hCne hCc hCconv u ∈ C :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hCne hCc.isComplete hCconv u)).1

theorem realConvexProj_norm_eq_iInf {C : Set H} (hCne : C.Nonempty) (hCc : IsClosed C)
    (hCconv : Convex ℝ C) (u : H) :
    ‖u - realConvexProj hCne hCc hCconv u‖ = ⨅ w : C, ‖u - w‖ :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hCne hCc.isComplete hCconv u)).2

/-- Variational inequality: `⟪u - P_C u, w - P_C u⟫_ℝ ≤ 0` for all `w ∈ C`. -/
theorem realConvexProj_inner_le_zero {C : Set H} (hCne : C.Nonempty) (hCc : IsClosed C)
    (hCconv : Convex ℝ C) (u : H) {w : H} (hw : w ∈ C) :
    ⟪u - realConvexProj hCne hCc hCconv u, w - realConvexProj hCne hCc hCconv u⟫_ℝ ≤ 0 :=
  ((norm_eq_iInf_iff_real_inner_le_zero hCconv (realConvexProj_mem hCne hCc hCconv u)).mp
    (realConvexProj_norm_eq_iInf hCne hCc hCconv u)) w hw

/-- Variational characterization of the metric projection `realConvexProj`. -/
theorem eq_realConvexProj_iff {C : Set H} (hCne : C.Nonempty) (hCc : IsClosed C)
    (hCconv : Convex ℝ C) {u v : H} :
    v = realConvexProj hCne hCc hCconv u ↔ v ∈ C ∧ ∀ w ∈ C, ⟪u - v, w - v⟫_ℝ ≤ 0 := by
  refine ⟨by rintro rfl; exact ⟨realConvexProj_mem hCne hCc hCconv u,
    fun _ hw ↦ realConvexProj_inner_le_zero hCne hCc hCconv u hw⟩, fun ⟨hvC, hv⟩ ↦ ?_⟩
  set p := realConvexProj hCne hCc hCconv u
  have h1 := hv p (realConvexProj_mem hCne hCc hCconv u)
  have h2 := realConvexProj_inner_le_zero hCne hCc hCconv u hvC
  have hid : ⟪v - p, v - p⟫_ℝ = ⟪u - p, v - p⟫_ℝ + ⟪u - v, p - v⟫_ℝ := by
    rw [show p - v = -(v - p) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    congr 1; abel
  have hnorm : ‖v - p‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq, hid]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))

@[simp] theorem realConvexProj_eq_self {C : Set H} (hCne : C.Nonempty) (hCc : IsClosed C)
    (hCconv : Convex ℝ C) {u : H} (hu : u ∈ C) : realConvexProj hCne hCc hCconv u = u :=
  ((eq_realConvexProj_iff hCne hCc hCconv).mpr ⟨hu, fun _ _ ↦ by simp⟩).symm

/-- Nonexpansiveness of the metric projection `‖P_C u - P_C v‖ ≤ ‖u - v‖`. -/
theorem norm_realConvexProj_sub_le {C : Set H} (hCne : C.Nonempty) (hCc : IsClosed C)
    (hCconv : Convex ℝ C) (u v : H) :
    ‖realConvexProj hCne hCc hCconv u - realConvexProj hCne hCc hCconv v‖ ≤ ‖u - v‖ := by
  set p := realConvexProj hCne hCc hCconv u; set q := realConvexProj hCne hCc hCconv v
  have h1 := realConvexProj_inner_le_zero hCne hCc hCconv u (realConvexProj_mem hCne hCc hCconv v)
  have h2 := realConvexProj_inner_le_zero hCne hCc hCconv v (realConvexProj_mem hCne hCc hCconv u)
  have hid : ⟪u - p, q - p⟫_ℝ + ⟪v - q, p - q⟫_ℝ = ⟪p - q, p - q⟫_ℝ - ⟪u - v, p - q⟫_ℝ := by
    rw [show q - p = -(p - q) by abel, inner_neg_right, ← sub_eq_neg_add, ← inner_sub_left,
      ← inner_sub_left]; congr 1; abel
  have hsq : ‖p - q‖ ^ 2 ≤ ⟪u - v, p - q⟫_ℝ := by rw [← real_inner_self_eq_norm_sq]; linarith
  have hcs := real_inner_le_norm (u - v) (p - q)
  rcases eq_or_lt_of_le (norm_nonneg (p - q)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

end ConvexProjection

namespace ClosedSymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Closed convex set invariance for `a.semigroup` is equivalent to invariance under `λ R_λ`. -/
theorem mapsTo_semigroup_iff_mapsTo_smul_resolvent (a : ClosedSymmetricForm H) {C : Set H}
    (hCc : IsClosed C) (hCconv : Convex ℝ C) :
    (∀ t : ℝ≥0, MapsTo (a.semigroup t) C C) ↔
      ∀ (lam : ℝ) (hlam : 0 < lam), MapsTo (lam • a.resolvent hlam) C C := by
  have h := a.semigroup.toStronglyContinuousSemigroup.mapsTo_closed_convex_iff_mapsTo_smul_resolvent
    a.semigroup.hasGrowthBound hCc hCconv
  simp only [max_self] at h
  refine h.trans (forall_congr' fun lam ↦ forall_congr' fun hlam ↦ ?_)
  rw [show LinearPMap.resolvent a.semigroup.toStronglyContinuousSemigroup.generator lam =
    a.resolvent hlam by rw [a.semigroup_generator_eq, a.resolvent_neg_operator_eq hlam]]

/-- Ouhabaz resolvent criterion: `λ R_λ(C) ⊆ C` for all `λ > 0` iff `P_C` preserves `a.domain`
and `a(P_C u, u - P_C u) ≥ 0` for all `u ∈ a.domain`. -/
theorem mapsTo_smul_resolvent_iff_form_nonneg (a : ClosedSymmetricForm H) {C : Set H}
    (hCne : C.Nonempty) (hCc : IsClosed C) (hCconv : Convex ℝ C) :
    (∀ (lam : ℝ) (hlam : 0 < lam), MapsTo (lam • a.resolvent hlam) C C) ↔
      ∀ u : a.domain, ∃ hP : realConvexProj hCne hCc hCconv (u : H) ∈ a.domain,
        0 ≤ a.form ⟨realConvexProj hCne hCc hCconv (u : H), hP⟩
          (u - ⟨realConvexProj hCne hCc hCconv (u : H), hP⟩) := by
  set P := realConvexProj hCne hCc hCconv
  constructor
  · intro hR u
    have hbd (lam : ℝ) (hlam : 0 < lam) :
        lam * ⟪P (u : H) - lam • a.resolvent hlam (P (u : H)), P (u : H)⟫_ℝ ≤ a.form u u := by
      set x := P (u : H); set y := (u : H) - x
      set T : H → H := fun z ↦ z - lam • a.resolvent hlam z
      have hproj : ⟪y, lam • a.resolvent hlam x - x⟫_ℝ ≤ 0 :=
        realConvexProj_inner_le_zero hCne hCc hCconv (u : H)
          (hR lam hlam (realConvexProj_mem hCne hCc hCconv (u : H)))
      have hstep1 : 0 ≤ ⟪T x, y⟫_ℝ := by
        rw [real_inner_comm, show T x = -(lam • a.resolvent hlam x - x) by simp only [T]; abel,
          inner_neg_right]; linarith
      have hstep2 : 0 ≤ ⟪T y, y⟫_ℝ := by
        have hnorm : ‖lam • a.resolvent hlam y‖ ≤ ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam.le]; exact a.mul_norm_resolvent_le hlam y
        dsimp only [T]; rw [inner_sub_left, real_inner_self_eq_norm_sq]
        nlinarith [real_inner_le_norm (lam • a.resolvent hlam y) y, norm_nonneg y]
      have hlin : T (u : H) = T x + T y := by dsimp only [T, y]; rw [map_sub, smul_sub]; abel
      have hsym : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by
        have h1 : ⟪T y, x⟫_ℝ = ⟪y, x⟫_ℝ - lam * ⟪a.resolvent hlam y, x⟫_ℝ := by
          simp only [T, inner_sub_left, real_inner_smul_left]
        have h2 : ⟪T x, y⟫_ℝ = ⟪x, y⟫_ℝ - lam * ⟪a.resolvent hlam x, y⟫_ℝ := by
          simp only [T, inner_sub_left, real_inner_smul_left]
        rw [h1, h2, real_inner_comm y x, a.resolvent_symm hlam y x,
          real_inner_comm (a.resolvent hlam x) y]
      have hsplit : ⟪T (u : H), (u : H)⟫_ℝ = ⟪T x, x⟫_ℝ + 2 * ⟪T x, y⟫_ℝ + ⟪T y, y⟫_ℝ := by
        have hu_eq : (u : H) = x + y := by dsimp only [y]; abel
        rw [hlin]; conv_lhs => rw [hu_eq]
        rw [inner_add_left, inner_add_right, inner_add_right, hsym]; ring
      exact (mul_le_mul_of_nonneg_left (by linarith : ⟪T x, x⟫_ℝ ≤ ⟪T (u : H), (u : H)⟫_ℝ)
        hlam.le).trans (a.mul_inner_sub_smul_resolvent_le hlam u)
    have hP : P (u : H) ∈ a.domain := a.mem_domain_of_bdd_resolvent_quotient ⟨a.form u u, hbd⟩
    refine ⟨hP, ge_of_tendsto (a.tendsto_form_smul_resolvent ⟨P (u : H), hP⟩
      (u - ⟨P (u : H), hP⟩)) ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)⟩
    split_ifs with h'; swap; · exact absurd hlam h'
    rw [a.form_smul_resolvent_eq h' (P (u : H)) (u - ⟨P (u : H), hP⟩)]
    have hproj : ⟪(u : H) - P (u : H), lam • a.resolvent h' (P (u : H)) - P (u : H)⟫_ℝ ≤ 0 :=
      realConvexProj_inner_le_zero hCne hCc hCconv (u : H)
        (hR lam h' (realConvexProj_mem hCne hCc hCconv (u : H)))
    have hsign : 0 ≤ ⟪P (u : H) - lam • a.resolvent h' (P (u : H)), (u : H) - P (u : H)⟫_ℝ := by
      rw [real_inner_comm, show P (u : H) - lam • a.resolvent h' (P (u : H)) =
        -(lam • a.resolvent h' (P (u : H)) - P (u : H)) by abel, inner_neg_right]; linarith
    exact mul_nonneg h'.le hsign
  · intro hform lam hlam f hf
    set u : a.domain := ⟨lam • a.resolvent hlam f,
      a.domain.smul_mem lam (a.resolvent_mem_domain hlam f)⟩
    obtain ⟨hP, hP_nn⟩ := hform u; set w : a.domain := ⟨P (u : H), hP⟩
    have hvar := a.form_smul_resolvent_eq hlam f (u - w)
    have hproj := realConvexProj_inner_le_zero hCne hCc hCconv (u : H) hf
    have hsplit : a.form u (u - w) = a.form (u - w) (u - w) + a.form w (u - w) := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    have hnorm : ⟪f - (u : H), (u : H) - (w : H)⟫_ℝ =
        ⟪(u : H) - (w : H), f - (w : H)⟫_ℝ - ‖(u : H) - (w : H)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, show f - (u : H) = (f - (w : H)) - ((u : H) - (w : H))
        by abel, inner_sub_left, real_inner_comm (f - (w : H))]
    have hle : lam * ‖(u : H) - (w : H)‖ ^ 2 ≤ 0 := by
      have huw : (u - w : a.domain).1 = (u : H) - (w : H) := rfl; rw [huw, hnorm] at hvar
      linarith [a.nonneg (u - w), hP_nn, mul_nonpos_of_nonneg_of_nonpos hlam.le hproj]
    have heq : (u : H) = P (u : H) := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle hlam) (sq_nonneg _))))
    change (u : H) ∈ C; rw [heq]; exact realConvexProj_mem hCne hCc hCconv (u : H)

/-- **Ouhabaz closed convex set invariance theorem**: a nonempty closed convex set `C ⊆ H` is
invariant under `a.semigroup` iff `P_C` preserves `a.domain` and `a(P_C u, u - P_C u) ≥ 0`
for every `u ∈ a.domain`. -/
theorem mapsTo_semigroup_iff_form_nonneg (a : ClosedSymmetricForm H) {C : Set H}
    (hCne : C.Nonempty) (hCc : IsClosed C) (hCconv : Convex ℝ C) :
    (∀ t : ℝ≥0, MapsTo (a.semigroup t) C C) ↔
      ∀ u : a.domain, ∃ hP : realConvexProj hCne hCc hCconv (u : H) ∈ a.domain,
        0 ≤ a.form ⟨realConvexProj hCne hCc hCconv (u : H), hP⟩
          (u - ⟨realConvexProj hCne hCc hCconv (u : H), hP⟩) :=
  (a.mapsTo_semigroup_iff_mapsTo_smul_resolvent hCc hCconv).trans
    (a.mapsTo_smul_resolvent_iff_form_nonneg hCne hCc hCconv)

/-! ### Variational Dirichlet principle, form ordering, and monotone form convergence -/

/-- The penalized Dirichlet energy `v ↦ a(v, v) + λ ‖v - g‖²` on `a.domain`. -/
def dirichletEnergy (a : ClosedSymmetricForm H) (lam : ℝ) (g : H) (v : a.domain) : ℝ :=
  a.form v v + lam * ‖(v : H) - g‖ ^ 2

theorem dirichletEnergy_def (a : ClosedSymmetricForm H) (lam : ℝ) (g : H) (v : a.domain) :
    a.dirichletEnergy lam g v = a.form v v + lam * ‖(v : H) - g‖ ^ 2 := by rfl

@[simp, grind =] theorem dirichletEnergy_apply (a : ClosedSymmetricForm H) (lam : ℝ) (g : H)
    (v : a.domain) : a.dirichletEnergy lam g v = a.form v v + lam * ‖(v : H) - g‖ ^ 2 := by rfl

/-- The variational resolvent functional `v ↦ a(v, v) + λ ‖v‖² - 2 ⟪f, v⟫_ℝ` on `a.domain`. -/
def variationalFunctional (a : ClosedSymmetricForm H) (lam : ℝ) (f : H) (v : a.domain) : ℝ :=
  a.form v v + lam * ‖(v : H)‖ ^ 2 - 2 * ⟪f, (v : H)⟫_ℝ

theorem variationalFunctional_def (a : ClosedSymmetricForm H) (lam : ℝ) (f : H) (v : a.domain) :
    a.variationalFunctional lam f v = a.form v v + lam * ‖(v : H)‖ ^ 2 - 2 * ⟪f, (v : H)⟫_ℝ := by
  rfl

@[simp, grind =] theorem variationalFunctional_apply (a : ClosedSymmetricForm H) (lam : ℝ)
    (f : H) (v : a.domain) :
    a.variationalFunctional lam f v = a.form v v + lam * ‖(v : H)‖ ^ 2 - 2 * ⟪f, (v : H)⟫_ℝ := by
  rfl

/-- Exact quadratic expansion of `variationalFunctional` around `u = R_λ f`. -/
theorem variationalFunctional_eq_add (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (f : H) (v : a.domain) :
    a.variationalFunctional lam f v =
      -⟪a.resolvent hlam f, f⟫_ℝ +
        (a.form (v - ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩)
          (v - ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩) +
          lam * ‖(v : H) - a.resolvent hlam f‖ ^ 2) := by
  set u : a.domain := ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩
  have hu := a.form_resolvent_add_smul_inner hlam f u
  have hv := a.form_resolvent_add_smul_inner hlam f v
  have hsq : ‖(v : H) - (u : H)‖ ^ 2 =
      ‖(v : H)‖ ^ 2 - 2 * ⟪(u : H), (v : H)⟫_ℝ + ‖(u : H)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (v : H) (u : H)]
  simp only [variationalFunctional_apply, map_sub, LinearMap.sub_apply, a.symm v u]
  rw [show a.resolvent hlam f = (u : H) from rfl, hsq, real_inner_comm f (u : H)]
  rw [real_inner_self_eq_norm_sq] at hu; linarith

theorem variationalFunctional_resolvent (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (f : H) :
    a.variationalFunctional lam f ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩ =
      -⟪a.resolvent hlam f, f⟫_ℝ := by rw [a.variationalFunctional_eq_add hlam f]; simp

/-- Minimality of `R_λ f` for `variationalFunctional`. -/
theorem variationalFunctional_min (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (f : H) (v : a.domain) : -⟪a.resolvent hlam f, f⟫_ℝ ≤ a.variationalFunctional lam f v := by
  rw [a.variationalFunctional_eq_add hlam f v]
  linarith [a.nonneg (v - ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩),
    mul_nonneg hlam.le (sq_nonneg ‖(v : H) - a.resolvent hlam f‖)]

/-- Uniqueness of the minimizer of `variationalFunctional`. -/
theorem eq_resolvent_of_variationalFunctional_le (a : ClosedSymmetricForm H) {lam : ℝ}
    (hlam : 0 < lam) {f : H} {v : a.domain}
    (hv : a.variationalFunctional lam f v ≤ -⟪a.resolvent hlam f, f⟫_ℝ) :
    (v : H) = a.resolvent hlam f := by
  rw [a.variationalFunctional_eq_add hlam f v] at hv
  have h0 : lam * ‖(v : H) - a.resolvent hlam f‖ ^ 2 ≤ 0 := by
    linarith [a.nonneg (v - ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h0 hlam) (sq_nonneg _))))

/-- Exact quadratic expansion of `dirichletEnergy` around `λ R_λ g`. -/
theorem dirichletEnergy_eq_add (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (g : H) (v : a.domain) :
    a.dirichletEnergy lam g v =
      a.dirichletEnergy lam g
        ⟨lam • a.resolvent hlam g, a.domain.smul_mem lam (a.resolvent_mem_domain hlam g)⟩ +
        (a.form (v - ⟨lam • a.resolvent hlam g,
            a.domain.smul_mem lam (a.resolvent_mem_domain hlam g)⟩)
          (v - ⟨lam • a.resolvent hlam g,
            a.domain.smul_mem lam (a.resolvent_mem_domain hlam g)⟩) +
          lam * ‖(v : H) - lam • a.resolvent hlam g‖ ^ 2) := by
  have hrel (w : a.domain) :
      a.dirichletEnergy lam g w = a.variationalFunctional lam (lam • g) w + lam * ‖g‖ ^ 2 := by
    simp only [dirichletEnergy_apply, variationalFunctional_apply, norm_sub_sq_real,
      real_inner_smul_left, real_inner_comm (w : H) g]; ring
  rw [hrel v, hrel, a.variationalFunctional_eq_add hlam (lam • g) v,
    show (⟨lam • a.resolvent hlam g,
        a.domain.smul_mem lam (a.resolvent_mem_domain hlam g)⟩ : a.domain) =
      ⟨a.resolvent hlam (lam • g), a.resolvent_mem_domain hlam (lam • g)⟩ from
      Subtype.ext (map_smul _ _ _).symm,
    a.variationalFunctional_resolvent hlam (lam • g)]
  simp only [map_smul]; ring

/-- Minimality of `λ R_λ g` for `dirichletEnergy`. -/
theorem dirichletEnergy_min (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (g : H) (v : a.domain) :
    a.dirichletEnergy lam g
        ⟨lam • a.resolvent hlam g, a.domain.smul_mem lam (a.resolvent_mem_domain hlam g)⟩ ≤
      a.dirichletEnergy lam g v := by
  rw [a.dirichletEnergy_eq_add hlam g v]
  linarith [a.nonneg (v - ⟨lam • a.resolvent hlam g,
      a.domain.smul_mem lam (a.resolvent_mem_domain hlam g)⟩),
    mul_nonneg hlam.le (sq_nonneg ‖(v : H) - lam • a.resolvent hlam g‖)]

/-- Uniqueness of the minimizer of `dirichletEnergy`. -/
theorem eq_smul_resolvent_of_dirichletEnergy_le (a : ClosedSymmetricForm H) {lam : ℝ}
    (hlam : 0 < lam) {g : H} {v : a.domain}
    (hv : a.dirichletEnergy lam g v ≤ a.dirichletEnergy lam g
      ⟨lam • a.resolvent hlam g, a.domain.smul_mem lam (a.resolvent_mem_domain hlam g)⟩) :
    (v : H) = lam • a.resolvent hlam g := by
  rw [a.dirichletEnergy_eq_add hlam g v] at hv
  have h0 : lam * ‖(v : H) - lam • a.resolvent hlam g‖ ^ 2 ≤ 0 := by
    linarith [a.nonneg (v - ⟨lam • a.resolvent hlam g,
      a.domain.smul_mem lam (a.resolvent_mem_domain hlam g)⟩)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h0 hlam) (sq_nonneg _))))

/-- Natural form ordering on `ClosedSymmetricForm H`: `a ≤ b` iff `b.domain ≤ a.domain` and
`a(u, u) ≤ b(u, u)` for every `u ∈ b.domain`. -/
instance instPartialOrder : PartialOrder (ClosedSymmetricForm H) where
  le a b := ∃ hdom : b.domain ≤ a.domain,
    ∀ u : b.domain, a.form ⟨u, hdom u.2⟩ ⟨u, hdom u.2⟩ ≤ b.form u u
  le_refl _ := ⟨le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ := fun ⟨h₁, hf₁⟩ ⟨h₂, hf₂⟩ ↦ ⟨h₂.trans h₁, fun u ↦ (hf₁ ⟨u, h₂ u.2⟩).trans (hf₂ u)⟩
  le_antisymm a b := fun ⟨h₁, hf₁⟩ ⟨h₂, hf₂⟩ ↦ by
    have hdom : a.domain = b.domain := le_antisymm h₂ h₁
    exact ext_diag hdom fun u ↦ le_antisymm (hf₁ ⟨u, hdom ▸ u.2⟩) (hf₂ u)

theorem le_def {a b : ClosedSymmetricForm H} :
    a ≤ b ↔ ∃ hdom : b.domain ≤ a.domain,
      ∀ u : b.domain, a.form ⟨u, hdom u.2⟩ ⟨u, hdom u.2⟩ ≤ b.form u u := Iff.rfl

theorem domain_le_of_le {a b : ClosedSymmetricForm H} (h : a ≤ b) : b.domain ≤ a.domain := h.1

theorem form_le_of_le {a b : ClosedSymmetricForm H} (h : a ≤ b) (u : b.domain) :
    a.form ⟨u, h.1 u.2⟩ ⟨u, h.1 u.2⟩ ≤ b.form u u := h.2 u

theorem le_of_domain_le_of_form_le {a b : ClosedSymmetricForm H} (hdom : b.domain ≤ a.domain)
    (hform : ∀ u : b.domain, a.form ⟨u, hdom u.2⟩ ⟨u, hdom u.2⟩ ≤ b.form u u) : a ≤ b :=
  ⟨hdom, hform⟩

/-- Monotonicity of resolvent quadratic forms: `a ≤ b` implies `⟪R_λ^b f, f⟫ ≤ ⟪R_λ^a f, f⟫`. -/
theorem inner_resolvent_le_of_le {a b : ClosedSymmetricForm H} (hle : a ≤ b)
    {lam : ℝ} (hlam : 0 < lam) (f : H) :
    ⟪b.resolvent hlam f, f⟫_ℝ ≤ ⟪a.resolvent hlam f, f⟫_ℝ := by
  set ub : b.domain := ⟨b.resolvent hlam f, b.resolvent_mem_domain hlam f⟩
  have hmin := a.variationalFunctional_min hlam f ⟨ub, hle.1 ub.2⟩
  have hval := b.variationalFunctional_resolvent hlam f
  have hle' : a.variationalFunctional lam f ⟨ub, hle.1 ub.2⟩ ≤
      b.variationalFunctional lam f ub := by
    simp only [variationalFunctional_apply]; linarith [hle.2 ub]
  linarith

private lemma mul_norm_resolvent_sub_sq_le_of_le {a b : ClosedSymmetricForm H} (hle : a ≤ b)
    {lam : ℝ} (hlam : 0 < lam) (f : H) :
    lam * ‖b.resolvent hlam f - a.resolvent hlam f‖ ^ 2 ≤
      ⟪a.resolvent hlam f, f⟫_ℝ - ⟪b.resolvent hlam f, f⟫_ℝ := by
  set ub : b.domain := ⟨b.resolvent hlam f, b.resolvent_mem_domain hlam f⟩
  have h1 := a.variationalFunctional_eq_add hlam f ⟨ub, hle.1 ub.2⟩
  have h2 := b.variationalFunctional_resolvent hlam f
  have h3 : a.variationalFunctional lam f ⟨ub, hle.1 ub.2⟩ ≤
      b.variationalFunctional lam f ub := by
    simp only [variationalFunctional_apply]; linarith [hle.2 ub]
  linarith [a.nonneg (⟨ub, hle.1 ub.2⟩ - ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩)]

/-- **Monotone increasing form convergence**: if `(a_n)` increases to `aLim` with domain equal to
`{x ∈ ⋂ D(a_n) | sup_n a_n(x, x) < ∞}` and `a_n(u, u) → aLim(u, u)`, then
`R_λ^{a_n} f → R_λ^{aLim} f` in `H`. -/
theorem tendsto_resolvent_of_monotone_increasing (a : ℕ → ClosedSymmetricForm H)
    (aLim : ClosedSymmetricForm H) (hmono : ∀ n, a n ≤ a (n + 1)) (hle : ∀ n, a n ≤ aLim)
    (hdom : ∀ x : H, x ∈ aLim.domain ↔
      ∃ hmem : ∀ n, x ∈ (a n).domain,
        BddAbove (Set.range fun n ↦ (a n).form ⟨x, hmem n⟩ ⟨x, hmem n⟩))
    (htend : ∀ u : aLim.domain,
      Tendsto (fun n ↦ (a n).form ⟨u, (hle n).1 u.2⟩ ⟨u, (hle n).1 u.2⟩)
        atTop (𝓝 (aLim.form u u)))
    {lam : ℝ} (hlam : 0 < lam) (f : H) :
    Tendsto (fun n ↦ (a n).resolvent hlam f) atTop (𝓝 (aLim.resolvent hlam f)) := by
  have hle_mn : ∀ {m n}, m ≤ n → a m ≤ a n := fun h ↦ monotone_nat_of_le_succ hmono h
  let u : ℕ → H := fun n ↦ (a n).resolvent hlam f
  let uLim : aLim.domain := ⟨aLim.resolvent hlam f, aLim.resolvent_mem_domain hlam f⟩
  have hu_mem (n : ℕ) : u n ∈ (a n).domain := (a n).resolvent_mem_domain hlam f
  have hanti : Antitone (fun n ↦ ⟪u n, f⟫_ℝ) :=
    antitone_nat_of_succ_le fun n ↦ inner_resolvent_le_of_le (hmono n) hlam f
  have hbd (n : ℕ) : ⟪(uLim : H), f⟫_ℝ ≤ ⟪u n, f⟫_ℝ := inner_resolvent_le_of_le (hle n) hlam f
  set L : ℝ := ⨅ n, ⟪u n, f⟫_ℝ
  have hL : Tendsto (fun n ↦ ⟪u n, f⟫_ℝ) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti ⟨⟪(uLim : H), f⟫_ℝ, by rintro _ ⟨n, rfl⟩; exact hbd n⟩
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (lam * ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hsq : ‖u m - u n‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · have h1 := mul_norm_resolvent_sub_sq_le_of_le (hle_mn hmn) hlam f; rw [norm_sub_rev] at h1
        have h2 : |⟪u m, f⟫_ℝ - ⟪u n, f⟫_ℝ| < lam * ε ^ 2 := by
          simpa [Real.dist_eq] using hN m hm n hn
        nlinarith [le_abs_self (⟪u m, f⟫_ℝ - ⟪u n, f⟫_ℝ)]
      · have h1 := mul_norm_resolvent_sub_sq_le_of_le (hle_mn hnm) hlam f
        have h2 : |⟪u n, f⟫_ℝ - ⟪u m, f⟫_ℝ| < lam * ε ^ 2 := by
          simpa [Real.dist_eq] using hN n hn m hm
        nlinarith [le_abs_self (⟪u n, f⟫_ℝ - ⟪u m, f⟫_ℝ)]
    nlinarith [norm_nonneg (u m - u n)]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLw : L = ⟪w, f⟫_ℝ := tendsto_nhds_unique hL (hw.inner tendsto_const_nhds)
  have hw_dom_m (m : ℕ) : ∃ hm : w ∈ (a m).domain,
      (a m).form ⟨w, hm⟩ ⟨w, hm⟩ ≤ ⟪w, f⟫_ℝ - lam * ‖w‖ ^ 2 := by
    let seq : ℕ → (a m).domain :=
      fun k ↦ ⟨u (m + k), (hle_mn (Nat.le_add_right m k)).1 (hu_mem _)⟩
    have hseq_lim : Tendsto (fun k ↦ (seq k : H)) atTop (𝓝 w) :=
      hw.comp (by simpa [add_comm] using Filter.tendsto_add_atTop_nat m)
    have hle_seq : ∀ k, (a m).form (seq k) (seq k) ≤
        ⟪u (m + k), f⟫_ℝ - lam * ‖u (m + k)‖ ^ 2 := fun k ↦ by
      have h1 := (a (m + k)).form_resolvent_add_smul_inner hlam f ⟨u (m + k), hu_mem (m + k)⟩
      rw [real_inner_self_eq_norm_sq, real_inner_comm (u (m + k)) f] at h1
      linarith [(hle_mn (Nat.le_add_right m k)).2 ⟨u (m + k), hu_mem (m + k)⟩]
    have hseq_bdd : BddAbove (Set.range fun k ↦ (a m).form (seq k) (seq k)) := by
      refine ⟨⟪u 0, f⟫_ℝ, ?_⟩; rintro _ ⟨k, rfl⟩
      have hnn : 0 ≤ lam * ‖u (m + k)‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
      linarith [hle_seq k, hanti (Nat.zero_le (m + k))]
    obtain ⟨hm, hliminf⟩ := (a m).exists_mem_domain_and_form_le_liminf seq hseq_bdd hseq_lim
    have hup : Tendsto (fun k ↦ ⟪u (m + k), f⟫_ℝ - lam * ‖u (m + k)‖ ^ 2) atTop
        (𝓝 (⟪w, f⟫_ℝ - lam * ‖w‖ ^ 2)) :=
      (hLw ▸ hL.comp (by simpa [add_comm] using Filter.tendsto_add_atTop_nat m)).sub
        (tendsto_const_nhds.mul ((hseq_lim.norm).pow 2))
    refine ⟨hm, hliminf.trans ?_⟩; rw [← hup.liminf_eq]
    have hcb : Filter.IsBoundedUnder (· ≥ ·) atTop (fun k ↦ (a m).form (seq k) (seq k)) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun k ↦ (a m).nonneg (seq k))⟩
    exact Filter.liminf_le_liminf (Eventually.of_forall hle_seq) hcb
      hup.isBoundedUnder_le.isCoboundedUnder_ge
  have hw_aLim : w ∈ aLim.domain := (hdom w).mpr ⟨fun m ↦ (hw_dom_m m).1,
    ⟨⟪w, f⟫_ℝ - lam * ‖w‖ ^ 2, by rintro _ ⟨m, rfl⟩; exact (hw_dom_m m).2⟩⟩
  have hform_le : aLim.form ⟨w, hw_aLim⟩ ⟨w, hw_aLim⟩ ≤ ⟪w, f⟫_ℝ - lam * ‖w‖ ^ 2 :=
    le_of_tendsto (htend ⟨w, hw_aLim⟩) (Eventually.of_forall fun m ↦ (hw_dom_m m).2)
  have hmin_le : aLim.variationalFunctional lam f ⟨w, hw_aLim⟩ ≤ -⟪(uLim : H), f⟫_ℝ := by
    have hLw_ge : ⟪(uLim : H), f⟫_ℝ ≤ ⟪w, f⟫_ℝ := hLw ▸ ge_of_tendsto hL (Eventually.of_forall hbd)
    simp only [variationalFunctional_apply]; rw [real_inner_comm w f]; linarith
  have hweq : w = aLim.resolvent hlam f :=
    aLim.eq_resolvent_of_variationalFunctional_le hlam hmin_le
  rwa [hweq] at hw

/-- **Monotone decreasing form convergence with a core**: if `(a_n)` decreases to `aLim` and
converges pointwise to `aLim` on a core `C` dense in `FormHilbert aLim`, then
`R_λ^{a_n} f → R_λ^{aLim} f` in `H`. -/
theorem tendsto_resolvent_of_monotone_decreasing_of_core (a : ℕ → ClosedSymmetricForm H)
    (aLim : ClosedSymmetricForm H) (hanti : ∀ n, a (n + 1) ≤ a n) (hle : ∀ n, aLim ≤ a n)
    (C : Submodule ℝ H) (hC_n : ∀ n, C ≤ (a n).domain) (hC_lim : C ≤ aLim.domain)
    (hC_dense : Dense {u : FormHilbert aLim | (u.val : H) ∈ C})
    (htend : ∀ u : C,
      Tendsto (fun n ↦ (a n).form ⟨u, hC_n n u.2⟩ ⟨u, hC_n n u.2⟩)
        atTop (𝓝 (aLim.form ⟨u, hC_lim u.2⟩ ⟨u, hC_lim u.2⟩)))
    {lam : ℝ} (hlam : 0 < lam) (f : H) :
    Tendsto (fun n ↦ (a n).resolvent hlam f) atTop (𝓝 (aLim.resolvent hlam f)) := by
  let _ := hanti; let u : ℕ → H := fun n ↦ (a n).resolvent hlam f
  let uLim : aLim.domain := ⟨aLim.resolvent hlam f, aLim.resolvent_mem_domain hlam f⟩
  have hbd (n : ℕ) : ⟪u n, f⟫_ℝ ≤ ⟪(uLim : H), f⟫_ℝ := inner_resolvent_le_of_le (hle n) hlam f
  have hlim_in : Tendsto (fun n ↦ ⟪u n, f⟫_ℝ) atTop (𝓝 ⟪(uLim : H), f⟫_ℝ) := by
    refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦
      Eventually.of_forall fun n ↦ (hbd n).trans_lt hy⟩
    have hcont : Continuous
        (fun w : FormHilbert aLim ↦ aLim.variationalFunctional lam f w.val) := by
      simp only [ClosedSymmetricForm.variationalFunctional_apply, ← FormHilbert.toH_apply]
      have hform_c : Continuous (fun w : FormHilbert aLim ↦ aLim.form w.val w.val) := by
        have heq : (fun w : FormHilbert aLim ↦ aLim.form w.val w.val) =
            fun w ↦ ‖w‖ ^ 2 - ‖FormHilbert.toH aLim w‖ ^ 2 := funext fun w ↦ by
          rw [FormHilbert.norm_sq_eq_formNormSq, ClosedSymmetricForm.formNormSq_def,
            FormHilbert.toH_apply]; ring
        rw [heq]; exact (continuous_norm.pow 2).sub (((FormHilbert.toH aLim).continuous.norm).pow 2)
      exact (hform_c.add (continuous_const.mul
        (((FormHilbert.toH aLim).continuous.norm).pow 2))).sub
          (continuous_const.mul (continuous_const.inner (FormHilbert.toH aLim).continuous))
    have hne : {w : FormHilbert aLim | aLim.variationalFunctional lam f w.val < -y}.Nonempty :=
      ⟨⟨uLim⟩, by change aLim.variationalFunctional lam f uLim < -y
                  rw [aLim.variationalFunctional_resolvent hlam f]; linarith⟩
    obtain ⟨w, hw_lt, hwC⟩ := hC_dense.inter_open_nonempty _ (isOpen_lt hcont continuous_const) hne
    have hvn : Tendsto (fun n ↦ (a n).variationalFunctional lam f ⟨w.val, hC_n n hwC⟩) atTop
        (𝓝 (aLim.variationalFunctional lam f w.val)) :=
      ((htend ⟨(w.val : H), hwC⟩).add tendsto_const_nhds).sub tendsto_const_nhds
    obtain ⟨N, hN⟩ := (hvn.eventually (gt_mem_nhds hw_lt)).exists_forall_of_atTop
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
      linarith [(a n).variationalFunctional_min hlam f ⟨w.val, hC_n n hwC⟩, hN n hn]⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (hlim_in.eventually (lt_mem_nhds (sub_lt_self _ (show 0 < lam * ε ^ 2 by
    positivity)))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  have hsq : ‖u n - (uLim : H)‖ ^ 2 < ε ^ 2 := by
    nlinarith [mul_norm_resolvent_sub_sq_le_of_le (hle n) hlam f, hN n hn]
  nlinarith [norm_nonneg (u n - (uLim : H))]

end ClosedSymmetricForm

/-! ### Closability and closure of symmetric nonnegative forms -/

section Closability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A symmetric nonnegative bilinear form `E` on a submodule `D ⊆ H` is **closable** if every
`E`-Cauchy sequence in `D` converging to `0` in `H` satisfies `E(u_n, u_n) → 0`. -/
def IsClosableForm (D : Submodule ℝ H) (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  (∀ u v : D, E u v = E v u) ∧ (∀ u : D, 0 ≤ E u u) ∧
    ∀ u : ℕ → D,
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, E (u m - u n) (u m - u n) < ε) →
      Tendsto (fun n ↦ (u n : H)) atTop (𝓝 0) →
      Tendsto (fun n ↦ E (u n) (u n)) atTop (𝓝 0)

theorem isClosableForm_def (D : Submodule ℝ H) (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsClosableForm D E ↔ (∀ u v : D, E u v = E v u) ∧ (∀ u : D, 0 ≤ E u u) ∧
      ∀ u : ℕ → D,
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, E (u m - u n) (u m - u n) < ε) →
        Tendsto (fun n ↦ (u n : H)) atTop (𝓝 0) →
        Tendsto (fun n ↦ E (u n) (u n)) atTop (𝓝 0) := Iff.rfl

@[simp] theorem isClosableForm_iff (D : Submodule ℝ H) (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsClosableForm D E ↔ (∀ u v : D, E u v = E v u) ∧ (∀ u : D, 0 ≤ E u u) ∧
      ∀ u : ℕ → D,
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, E (u m - u n) (u m - u n) < ε) →
        Tendsto (fun n ↦ (u n : H)) atTop (𝓝 0) →
        Tendsto (fun n ↦ E (u n) (u n)) atTop (𝓝 0) := Iff.rfl

theorem IsClosableForm.symm {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hE : IsClosableForm D E) (u v : D) : E u v = E v u := hE.1 u v

theorem IsClosableForm.nonneg {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hE : IsClosableForm D E) (u : D) : 0 ≤ E u u := hE.2.1 u

private structure PreFormSpace {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (_hE : IsClosableForm D E) where val : D

namespace PreFormSpace

variable {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} {hE : IsClosableForm D E}

private lemma ext {u v : PreFormSpace hE} (h : u.val = v.val) : u = v := by cases u; cases v; congr

private instance instAddCommGroupPre : AddCommGroup (PreFormSpace hE) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _); zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

private instance instModulePre : Module ℝ (PreFormSpace hE) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul _ := ext (zero_smul _ _)

@[instance_reducible]
private def core (hE : IsClosableForm D E) : InnerProductSpace.Core ℝ (PreFormSpace hE) where
  inner u v := E u.val v.val + ⟪(u.val : H), (v.val : H)⟫_ℝ
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, hE.symm u.val v.val, real_inner_comm]
  re_inner_nonneg u := by
    rw [RCLike.re_to_real, real_inner_self_eq_norm_sq]
    exact add_nonneg (hE.nonneg u.val) (sq_nonneg _)
  add_left u v w := by
    change E (u.val + v.val) w.val + ⟪(u.val : H) + (v.val : H), (w.val : H)⟫_ℝ = _
    simp only [map_add, LinearMap.add_apply, inner_add_left]; ring
  smul_left u v c := by
    change E (c • u.val) v.val + ⟪c • (u.val : H), (v.val : H)⟫_ℝ = _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, real_inner_smul_left,
      starRingEnd_apply, star_trivial]; ring
  definite u hu := by
    rw [real_inner_self_eq_norm_sq] at hu
    exact ext (Subtype.ext (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (u.val : H), hE.nonneg u.val]) (norm_nonneg _))))

private instance instNormedPre : NormedAddCommGroup (PreFormSpace hE) :=
  (core hE).toNormedAddCommGroup

private instance instInnerPre : InnerProductSpace ℝ (PreFormSpace hE) :=
  let _ := core hE
  { toInner := (core hE).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)).norm_smul_le
    norm_sq_eq_re_inner u := by
      change (Real.sqrt (RCLike.re (E u.val u.val + ⟪(u.val : H), (u.val : H)⟫_ℝ))) ^ 2 =
        RCLike.re (E u.val u.val + ⟪(u.val : H), (u.val : H)⟫_ℝ)
      rw [RCLike.re_to_real, real_inner_self_eq_norm_sq]
      exact Real.sq_sqrt (add_nonneg (hE.nonneg u.val) (sq_nonneg _))
    conj_inner_symm := (core hE).conj_inner_symm
    add_left := (core hE).add_left
    smul_left := (core hE).smul_left }

private lemma norm_sq_eq (u : PreFormSpace hE) :
    ‖u‖ ^ 2 = E u.val u.val + ‖(u.val : H)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change E u.val u.val + ⟪(u.val : H), (u.val : H)⟫_ℝ = _; rw [real_inner_self_eq_norm_sq]

private def toH (hE : IsClosableForm D E) : PreFormSpace hE →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.val : H), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
      rw [one_mul]; change ‖(u.val : H)‖ ≤ ‖u‖
      nlinarith [norm_nonneg (u.val : H), norm_nonneg u, norm_sq_eq u, hE.nonneg u.val]

end PreFormSpace

end Closability

section ClosureConstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every closed symmetric form is closable. -/
theorem ClosedSymmetricForm.isClosableForm (a : ClosedSymmetricForm H) :
    IsClosableForm a.domain a.form := by
  refine ⟨a.symm, a.nonneg, fun u hEc hH ↦ ?_⟩
  have hF : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      a.form (u m - u n) (u m - u n) + ‖((u m - u n : a.domain) : H)‖ ^ 2 < ε := fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := hEc (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hH.cauchySeq (Real.sqrt (ε / 2))
      (Real.sqrt_pos.mpr (half_pos hε))
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have h1 := hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have hd : ‖((u m - u n : a.domain) : H)‖ < Real.sqrt (ε / 2) := by
      simpa [dist_eq_norm, Submodule.coe_sub] using
        hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    have h2 : ‖((u m - u n : a.domain) : H)‖ ^ 2 < ε / 2 :=
      (by nlinarith [norm_nonneg ((u m - u n : a.domain) : H)] :
        _ < (Real.sqrt (ε / 2)) ^ 2).trans_eq (Real.sq_sqrt (half_pos hε).le)
    linarith
  obtain ⟨v, hv⟩ := a.isClosed_form u hF
  have hv0 : v = 0 := Subtype.ext <| tendsto_nhds_unique (Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (hv.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists_forall_of_atTop
    exact ⟨N, fun n hn ↦ by
      rw [dist_eq_norm]
      have hsq : ‖(u n : H) - (v : H)‖ ^ 2 < ε ^ 2 :=
        (le_add_of_nonneg_left (a.nonneg (u n - v))).trans_lt (hN n hn)
      nlinarith [norm_nonneg ((u n : H) - (v : H))]⟩) hH
  rw [hv0] at hv
  exact squeeze_zero (fun n ↦ a.nonneg (u n)) (fun n ↦ by
    simp only [sub_zero]; exact le_add_of_nonneg_right (sq_nonneg ‖(u n : H)‖)) hv

namespace PreFormSpace

variable {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} {hE : IsClosableForm D E}

private def extToH (hE : IsClosableForm D E) :
    UniformSpace.Completion (PreFormSpace hE) →L[ℝ] H := (toH hE).fromCompletion

private lemma norm_extToH_le (w : UniformSpace.Completion (PreFormSpace hE)) :
    ‖extToH hE w‖ ≤ ‖w‖ := by
  refine UniformSpace.Completion.induction_on w
    (isClosed_le (extToH hE).continuous.norm continuous_norm) fun u ↦ ?_
  rw [extToH, ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
  change ‖(u.val : H)‖ ≤ ‖u‖
  nlinarith [norm_nonneg (u.val : H), norm_nonneg u, norm_sq_eq u, hE.nonneg u.val]

private lemma extToH_injective (hE : IsClosableForm D E) : Function.Injective (extToH hE) := by
  rw [injective_iff_map_eq_zero]; intro w hw
  have happrox (n : ℕ) : ∃ u : PreFormSpace hE,
      dist (u : UniformSpace.Completion (PreFormSpace hE)) w < (1 : ℝ) / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp
      (UniformSpace.Completion.denseRange_coe w) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, by rwa [dist_comm]⟩
  choose u hu using happrox
  have hu_lim : Tendsto (fun n ↦ (u n : UniformSpace.Completion (PreFormSpace hE))) atTop (𝓝 w) :=
    tendsto_of_dist_lt_inv hu
  have hu_H : Tendsto (fun n ↦ ((u n).val : H)) atTop (𝓝 0) :=
    (hw ▸ ((extToH hE).continuous.tendsto w).comp hu_lim).congr fun n ↦ by
      change extToH hE (u n : UniformSpace.Completion (PreFormSpace hE)) = ((u n).val : H)
      rw [extToH, ContinuousLinearMap.fromCompletion_apply_coe]; rfl
  have hu_Ec : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      E ((u m).val - (u n).val) ((u m).val - (u n).val) < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd : ‖u m - u n‖ < Real.sqrt ε := by
      have h1 := hN m hm n hn
      rwa [dist_eq_norm, ← UniformSpace.Completion.coe_sub,
        UniformSpace.Completion.norm_coe] at h1
    have hsq : ‖u m - u n‖ ^ 2 < ε :=
      (by nlinarith [norm_nonneg (u m - u n)] : _ < (Real.sqrt ε) ^ 2).trans_eq (Real.sq_sqrt hε.le)
    have hns := norm_sq_eq (u m - u n)
    change ‖u m - u n‖ ^ 2 = E ((u m).val - (u n).val) ((u m).val - (u n).val) +
      ‖(((u m).val - (u n).val : D) : H)‖ ^ 2 at hns
    linarith [sq_nonneg ‖(((u m).val - (u n).val : D) : H)‖]
  have hE0 := hE.2.2 (fun n ↦ (u n).val) hu_Ec hu_H
  have hnorm_sq : Tendsto (fun n ↦ ‖(u n : UniformSpace.Completion (PreFormSpace hE))‖ ^ 2)
      atTop (𝓝 0) :=
    (by simpa using hE0.add ((hu_H.norm).pow 2) :
      Tendsto (fun n ↦ E (u n).val (u n).val + ‖((u n).val : H)‖ ^ 2) atTop (𝓝 0)).congr fun n ↦ by
        rw [UniformSpace.Completion.norm_coe, norm_sq_eq]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique ((hu_lim.norm).pow 2) hnorm_sq))

private def equiv (hE : IsClosableForm D E) :
    UniformSpace.Completion (PreFormSpace hE) ≃ₗ[ℝ] LinearMap.range (extToH hE).toLinearMap :=
  LinearEquiv.ofInjective (extToH hE).toLinearMap (extToH_injective hE)

end PreFormSpace

private def closureBilin {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : IsClosableForm D E) :
    LinearMap.range (PreFormSpace.extToH hE).toLinearMap →ₗ[ℝ]
      LinearMap.range (PreFormSpace.extToH hE).toLinearMap →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        ⟪(PreFormSpace.equiv hE).symm u, (PreFormSpace.equiv hE).symm v⟫_ℝ - ⟪(u : H), (v : H)⟫_ℝ
      map_add' := fun _ _ ↦ by simp only [map_add, inner_add_right, Submodule.coe_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, real_inner_smul_right, Submodule.coe_smul, smul_eq_mul,
          RingHom.id_apply]; ring }
  map_add' _ _ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      inner_add_left, Submodule.coe_add]; ring
  map_smul' _ _ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      real_inner_smul_left, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]; ring

private lemma closureBilin_add_norm_sq {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hE : IsClosableForm D E) (x : LinearMap.range (PreFormSpace.extToH hE).toLinearMap) :
    closureBilin hE x x + ‖(x : H)‖ ^ 2 = ‖(PreFormSpace.equiv hE).symm x‖ ^ 2 := by
  change (⟪(PreFormSpace.equiv hE).symm x, (PreFormSpace.equiv hE).symm x⟫_ℝ -
    ⟪(x : H), (x : H)⟫_ℝ) + ‖(x : H)‖ ^ 2 = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring

/-- The canonical **closure** of a densely defined closable symmetric nonnegative form `(D, E)` on
a real Hilbert space `H`, constructed via completion of `D` in the form inner product. -/
def closureForm {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hD : Dense (D : Set H)) (hE : IsClosableForm D E) : ClosedSymmetricForm H where
  domain := LinearMap.range (PreFormSpace.extToH hE).toLinearMap
  dense_domain := hD.mono fun x hx ↦
    ⟨(⟨⟨x, hx⟩⟩ : PreFormSpace hE), by
      change PreFormSpace.extToH hE _ = x
      rw [PreFormSpace.extToH, ContinuousLinearMap.fromCompletion_apply_coe]; rfl⟩
  form := closureBilin hE
  symm u v := by
    change ⟪(PreFormSpace.equiv hE).symm u, (PreFormSpace.equiv hE).symm v⟫_ℝ -
        ⟪(u : H), (v : H)⟫_ℝ =
      ⟪(PreFormSpace.equiv hE).symm v, (PreFormSpace.equiv hE).symm u⟫_ℝ - ⟪(v : H), (u : H)⟫_ℝ
    rw [real_inner_comm ((PreFormSpace.equiv hE).symm u), real_inner_comm (u : H)]
  nonneg u := by
    have hns := closureBilin_add_norm_sq hE u
    have hval : (u : H) = PreFormSpace.extToH hE ((PreFormSpace.equiv hE).symm u) :=
      (congrArg Subtype.val ((PreFormSpace.equiv hE).apply_symm_apply u)).symm
    have hle := PreFormSpace.norm_extToH_le ((PreFormSpace.equiv hE).symm u)
    rw [← hval] at hle; nlinarith [norm_nonneg (u : H)]
  isClosed_form u hcu := by
    let w : ℕ → UniformSpace.Completion (PreFormSpace hE) :=
      fun n ↦ (PreFormSpace.equiv hE).symm (u n)
    have hwc : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcu (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, show w m - w n = (PreFormSpace.equiv hE).symm (u m - u n) from
        (map_sub _ _ _).symm]
      have hsq : ‖(PreFormSpace.equiv hE).symm (u m - u n)‖ ^ 2 < ε ^ 2 := by
        rw [← closureBilin_add_norm_sq hE (u m - u n)]; exact hN m hm n hn
      nlinarith [norm_nonneg ((PreFormSpace.equiv hE).symm (u m - u n))]
    obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hwc
    refine ⟨PreFormSpace.equiv hE w₀,
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw₀).pow 2 :
        Tendsto (fun n ↦ ‖w n - w₀‖ ^ 2) atTop (𝓝 0)).congr fun n ↦ ?_⟩
    have hsub : w n - w₀ = (PreFormSpace.equiv hE).symm (u n - PreFormSpace.equiv hE w₀) := by
      simp [w, map_sub]
    rw [hsub, ← closureBilin_add_norm_sq hE (u n - PreFormSpace.equiv hE w₀)]

theorem le_closureForm_domain {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hD : Dense (D : Set H)) (hE : IsClosableForm D E) : D ≤ (closureForm hD hE).domain :=
  fun x hx ↦ ⟨(⟨⟨x, hx⟩⟩ : PreFormSpace hE), by
    change PreFormSpace.extToH hE _ = x
    rw [PreFormSpace.extToH, ContinuousLinearMap.fromCompletion_apply_coe]; rfl⟩

private lemma closureEquiv_symm_coe {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hD : Dense (D : Set H)) (hE : IsClosableForm D E) (x : D) :
    (PreFormSpace.equiv hE).symm ⟨x, le_closureForm_domain hD hE x.2⟩ =
      ((⟨x⟩ : PreFormSpace hE) : UniformSpace.Completion (PreFormSpace hE)) := by
  apply (PreFormSpace.equiv hE).injective
  rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext
  change (x : H) = PreFormSpace.extToH hE _
  rw [PreFormSpace.extToH, ContinuousLinearMap.fromCompletion_apply_coe]; rfl

@[simp] theorem closureForm_apply_coe {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hD : Dense (D : Set H)) (hE : IsClosableForm D E) (u v : D) :
    (closureForm hD hE).form ⟨u, le_closureForm_domain hD hE u.2⟩
      ⟨v, le_closureForm_domain hD hE v.2⟩ = E u v := by
  change ⟪(PreFormSpace.equiv hE).symm ⟨u, le_closureForm_domain hD hE u.2⟩,
      (PreFormSpace.equiv hE).symm ⟨v, le_closureForm_domain hD hE v.2⟩⟫_ℝ -
    ⟪(u : H), (v : H)⟫_ℝ = E u v
  rw [closureEquiv_symm_coe hD hE u, closureEquiv_symm_coe hD hE v,
    UniformSpace.Completion.inner_coe]
  change (E u v + ⟪(u : H), (v : H)⟫_ℝ) - ⟪(u : H), (v : H)⟫_ℝ = E u v; ring

/-- The original domain `D` is dense in `FormHilbert (closureForm hD hE)`. -/
theorem dense_closureForm_domain {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hD : Dense (D : Set H)) (hE : IsClosableForm D E) :
    Dense {u : FormHilbert (closureForm hD hE) | (u.val : H) ∈ D} := by
  intro u; rw [Metric.mem_closure_iff]; intro ε hε
  let uR : LinearMap.range (PreFormSpace.extToH hE).toLinearMap := ⟨u.val.1, u.val.2⟩
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp
    (UniformSpace.Completion.denseRange_coe ((PreFormSpace.equiv hE).symm uR)) ε hε
  let vR : LinearMap.range (PreFormSpace.extToH hE).toLinearMap :=
    ⟨(v.val : H), le_closureForm_domain hD hE v.val.2⟩
  let v' : FormHilbert (closureForm hD hE) := ⟨vR⟩
  refine ⟨v', v.val.2, ?_⟩
  have hd : dist u v' =
      dist ((PreFormSpace.equiv hE).symm uR) (v : UniformSpace.Completion (PreFormSpace hE)) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖u - v'‖ ^ 2 = ‖(PreFormSpace.equiv hE).symm uR -
        (v : UniformSpace.Completion (PreFormSpace hE))‖ ^ 2 := by
      rw [FormHilbert.norm_sq_eq_formNormSq, ClosedSymmetricForm.formNormSq_def]
      change closureBilin hE (uR - vR) (uR - vR) + ‖((uR - vR : _) : H)‖ ^ 2 = _
      rw [closureBilin_add_norm_sq hE (uR - vR), map_sub, closureEquiv_symm_coe hD hE v.val]
    nlinarith [norm_nonneg (u - v'), norm_nonneg ((PreFormSpace.equiv hE).symm uR -
      (v : UniformSpace.Completion (PreFormSpace hE)))]
  rwa [hd]

/-- Uniqueness of the closure: any closed symmetric form `b` extending `(D, E)` in which `D` is
form-dense equals `closureForm hD hE`. -/
theorem eq_closureForm_of_dense {D : Submodule ℝ H} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hD : Dense (D : Set H)) (hE : IsClosableForm D E) (b : ClosedSymmetricForm H)
    (hDb : D ≤ b.domain) (hEb : ∀ u v : D, b.form ⟨u, hDb u.2⟩ ⟨v, hDb v.2⟩ = E u v)
    (hbdense : Dense {u : FormHilbert b | (u.val : H) ∈ D}) : b = closureForm hD hE := by
  let ι : PreFormSpace hE →L[ℝ] FormHilbert b :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨⟨(u.val : H), hDb u.val.2⟩⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun u ↦ by
        rw [one_mul]; apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [FormHilbert.norm_sq_eq_formNormSq, ClosedSymmetricForm.formNormSq_def,
          PreFormSpace.norm_sq_eq]
        change b.form ⟨u.val, hDb u.val.2⟩ ⟨u.val, hDb u.val.2⟩ + ‖(u.val : H)‖ ^ 2 ≤ _
        rw [hEb]
  let Φ : UniformSpace.Completion (PreFormSpace hE) →L[ℝ] FormHilbert b := ι.fromCompletion
  have hΦ_inner (w₁ w₂ : UniformSpace.Completion (PreFormSpace hE)) :
      ⟪Φ w₁, Φ w₂⟫_ℝ = ⟪w₁, w₂⟫_ℝ := by
    refine UniformSpace.Completion.induction_on₂ w₁ w₂
      (isClosed_eq ((Φ.continuous.comp continuous_fst).inner (Φ.continuous.comp continuous_snd))
        (continuous_fst.inner continuous_snd)) fun u v ↦ ?_
    rw [show Φ u = ι u from ContinuousLinearMap.fromCompletion_apply_coe ι u,
      show Φ v = ι v from ContinuousLinearMap.fromCompletion_apply_coe ι v,
      UniformSpace.Completion.inner_coe, FormHilbert.inner_def]
    change b.form ⟨u.val, hDb u.val.2⟩ ⟨v.val, hDb v.val.2⟩ + ⟪(u.val : H), (v.val : H)⟫_ℝ =
      E u.val v.val + ⟪(u.val : H), (v.val : H)⟫_ℝ; rw [hEb]
  have hΦ_toH (w : UniformSpace.Completion (PreFormSpace hE)) :
      ((Φ w).val : H) = PreFormSpace.extToH hE w := by
    rw [← FormHilbert.toH_apply (Φ w)]
    refine UniformSpace.Completion.induction_on w
      (isClosed_eq ((FormHilbert.toH b).continuous.comp Φ.continuous)
        (PreFormSpace.extToH hE).continuous) fun u ↦ ?_
    rw [FormHilbert.toH_apply, show Φ u = ι u from ContinuousLinearMap.fromCompletion_apply_coe ι u,
      PreFormSpace.extToH, ContinuousLinearMap.fromCompletion_apply_coe]; rfl
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    have happrox (n : ℕ) : ∃ u : FormHilbert b, (u.val : H) ∈ D ∧
        dist u y < 1 / ((n : ℝ) + 1) := by
      obtain ⟨u, huD, hu⟩ := Metric.mem_closure_iff.mp (hbdense y)
        (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨u, huD, by rwa [dist_comm]⟩
    choose u huD hu using happrox
    let w : ℕ → UniformSpace.Completion (PreFormSpace hE) :=
      fun n ↦ (⟨⟨(u n).val, huD n⟩⟩ : PreFormSpace hE)
    have hΦw (n : ℕ) : Φ (w n) = u n := by
      rw [show Φ (w n) = ι ⟨⟨(u n).val, huD n⟩⟩ from
        ContinuousLinearMap.fromCompletion_apply_coe ι _]
      exact FormHilbert.ext (Subtype.ext rfl)
    have hu_lim : Tendsto u atTop (𝓝 y) := tendsto_of_dist_lt_inv hu
    have hwc : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hiso : ‖w m - w n‖ = ‖u m - u n‖ := by
        have hsq : ‖w m - w n‖ ^ 2 = ‖u m - u n‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hΦ_inner, map_sub,
            hΦw m, hΦw n]
        nlinarith [norm_nonneg (w m - w n), norm_nonneg (u m - u n)]
      simpa [dist_eq_norm, hiso] using hN m hm n hn
    obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hwc
    exact ⟨w₀, tendsto_nhds_unique (((Φ.continuous.tendsto w₀).comp hw₀).congr fun n ↦ hΦw n)
      hu_lim⟩
  have hdom : b.domain = (closureForm hD hE).domain := by
    ext x; constructor
    · intro hx; obtain ⟨w, hw⟩ := hΦ_surj ⟨⟨x, hx⟩⟩
      exact ⟨w, by change PreFormSpace.extToH hE w = x; rw [← hΦ_toH w, hw]⟩
    · rintro ⟨w, rfl⟩; change PreFormSpace.extToH hE w ∈ b.domain
      rw [← hΦ_toH w]; exact (Φ w).val.2
  refine ClosedSymmetricForm.ext hdom fun u v ↦ ?_
  have huR : (u : H) ∈ LinearMap.range (PreFormSpace.extToH hE).toLinearMap := by
    have hu2 : (u : H) ∈ (closureForm hD hE).domain := hdom ▸ u.2; exact hu2
  have hvR : (v : H) ∈ LinearMap.range (PreFormSpace.extToH hE).toLinearMap := by
    have hv2 : (v : H) ∈ (closureForm hD hE).domain := hdom ▸ v.2; exact hv2
  set w₁ := (PreFormSpace.equiv hE).symm ⟨u, huR⟩
  set w₂ := (PreFormSpace.equiv hE).symm ⟨v, hvR⟩
  have hΦ1 : Φ w₁ = ⟨u⟩ := FormHilbert.ext <| Subtype.ext <| by
    rw [hΦ_toH w₁]; exact congrArg Subtype.val ((PreFormSpace.equiv hE).apply_symm_apply _)
  have hΦ2 : Φ w₂ = ⟨v⟩ := FormHilbert.ext <| Subtype.ext <| by
    rw [hΦ_toH w₂]; exact congrArg Subtype.val ((PreFormSpace.equiv hE).apply_symm_apply _)
  have hinner := hΦ_inner w₁ w₂; rw [hΦ1, hΦ2, FormHilbert.inner_def] at hinner
  change b.form u v = ⟪w₁, w₂⟫_ℝ - ⟪(u : H), (v : H)⟫_ℝ; linarith

end ClosureConstruction

/-! ### Concrete witnesses and non-closable point-evaluation counterexample -/

section ConcreteWitnesses

/-- The bounded closed symmetric form `(u, v) ↦ ⟪u, v⟫_ℝ` on all of `H`. -/
def innerProductSymmetricForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : ClosedSymmetricForm H where
  domain := ⊤
  dense_domain := by simp [dense_univ]
  form :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪(u : H), (v : H)⟫_ℝ
          map_add' := fun _ _ ↦ inner_add_right _ _ _
          map_smul' := fun _ _ ↦ by simp [real_inner_smul_right] }
      map_add' := fun _ _ ↦ by ext v; exact inner_add_left _ _ _
      map_smul' := fun _ _ ↦ by ext v; simp [real_inner_smul_left] }
  symm _ _ := real_inner_comm _ _
  nonneg _ := real_inner_self_nonneg
  isClosed_form u hcu := by
    have hc : CauchySeq (fun n ↦ (u n : H)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcu (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have h1 : ‖(u m : H) - (u n : H)‖ ^ 2 + ‖(u m : H) - (u n : H)‖ ^ 2 < ε ^ 2 := by
        simpa [real_inner_self_eq_norm_sq] using hN m hm n hn
      nlinarith [norm_nonneg ((u m : H) - (u n : H)), sq_nonneg ‖(u m : H) - (u n : H)‖]
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨v, trivial⟩, ?_⟩
    have h0 : Tendsto (fun n ↦ (2 : ℝ) * ‖(u n : H) - v‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_iff_norm_sub_tendsto_zero.mp hv).pow 2)
    exact h0.congr fun n ↦ by
      change (2 : ℝ) * ‖(u n : H) - v‖ ^ 2 = ⟪(u n : H) - v, (u n : H) - v⟫_ℝ + ‖(u n : H) - v‖ ^ 2
      rw [real_inner_self_eq_norm_sq]; ring

@[simp] theorem innerProductSymmetricForm_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    (innerProductSymmetricForm H).domain = ⊤ := by rfl

@[simp] theorem innerProductSymmetricForm_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u v : (innerProductSymmetricForm H).domain) :
    (innerProductSymmetricForm H).form u v = ⟪(u : H), (v : H)⟫_ℝ := by rfl

theorem innerProductSymmetricForm_resolvent_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {lam : ℝ} (hlam : 0 < lam) (f : H) :
    (innerProductSymmetricForm H).resolvent hlam f = (1 + lam)⁻¹ • f :=
  ((innerProductSymmetricForm H).eq_of_form_resolvent_eq hlam
    (u := ⟨(1 + lam)⁻¹ • f, trivial⟩) fun ψ ↦ by
      change ⟪(1 + lam)⁻¹ • f, (ψ : H)⟫_ℝ + lam * ⟪(1 + lam)⁻¹ • f, (ψ : H)⟫_ℝ = ⟪f, (ψ : H)⟫_ℝ
      rw [real_inner_smul_left]; have hne : (1 + lam : ℝ) ≠ 0 := by linarith
      field_simp [hne]).symm

/-- The zero closed symmetric form `(u, v) ↦ 0` on all of `H`. -/
def zeroSymmetricForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : ClosedSymmetricForm H where
  domain := ⊤
  dense_domain := by simp [dense_univ]
  form := 0
  symm _ _ := rfl
  nonneg _ := le_rfl
  isClosed_form u hcu := by
    have hc : CauchySeq (fun n ↦ (u n : H)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcu (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have hsq : ‖(u m : H) - (u n : H)‖ ^ 2 < ε ^ 2 := by simpa using hN m hm n hn
      nlinarith [norm_nonneg ((u m : H) - (u n : H))]
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨⟨v, trivial⟩, by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv).pow 2⟩

@[simp] theorem zeroSymmetricForm_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : (zeroSymmetricForm H).domain = ⊤ := by rfl

@[simp] theorem zeroSymmetricForm_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u v : (zeroSymmetricForm H).domain) :
    (zeroSymmetricForm H).form u v = 0 := by rfl

theorem zeroSymmetricForm_resolvent_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {lam : ℝ} (hlam : 0 < lam) (f : H) :
    (zeroSymmetricForm H).resolvent hlam f = lam⁻¹ • f :=
  ((zeroSymmetricForm H).eq_of_form_resolvent_eq hlam (u := ⟨lam⁻¹ • f, trivial⟩) fun ψ ↦ by
    rw [zeroSymmetricForm_apply, zero_add, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ hlam.ne', one_mul]).symm

/-- Strict form order witness on `EuclideanSpace ℝ (Fin 2)`: `0 < ⟪·, ·⟫_ℝ`. -/
theorem zeroSymmetricForm_lt_innerProductSymmetricForm_fin2 :
    zeroSymmetricForm (EuclideanSpace ℝ (Fin 2)) <
      innerProductSymmetricForm (EuclideanSpace ℝ (Fin 2)) := by
  refine lt_of_le_of_ne ⟨le_rfl, fun u ↦ by
    rw [zeroSymmetricForm_apply, innerProductSymmetricForm_apply]; exact real_inner_self_nonneg⟩
    fun heq ↦ ?_
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hres := congrArg (fun c : ClosedSymmetricForm _ ↦ c.resolvent one_pos e₀) heq
  rw [zeroSymmetricForm_resolvent_apply, innerProductSymmetricForm_resolvent_apply] at hres
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hres
  simp only [e₀, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
    ↓reduceIte, mul_one] at h0; norm_num at h0

/-- Strict resolvent monotonicity witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_resolvent_innerProduct_lt_zero_fin2 :
    ⟪(innerProductSymmetricForm (EuclideanSpace ℝ (Fin 2))).resolvent one_pos
        (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫_ℝ <
      ⟪(zeroSymmetricForm (EuclideanSpace ℝ (Fin 2))).resolvent one_pos
        (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫_ℝ := by
  rw [innerProductSymmetricForm_resolvent_apply, zeroSymmetricForm_resolvent_apply,
    real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one]; norm_num

/-- Dense submodule of continuous functions inside `L²(I)` on the unit interval `I = [0, 1]`. -/
def contUnitIntervalSubmodule : Submodule ℝ (Lp ℝ 2 (volume : Measure I)) :=
  LinearMap.range
    (ContinuousMap.toLp (p := 2) (μ := (volume : Measure I)) (𝕜 := ℝ) (E := ℝ)).toLinearMap

/-- `contUnitIntervalSubmodule` is dense in `L²(I)`. -/
theorem contUnitIntervalSubmodule_dense :
    Dense (contUnitIntervalSubmodule : Set (Lp ℝ 2 (volume : Measure I))) := by
  have _ : (volume : Measure I).WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure volume
  exact ContinuousMap.toLp_denseRange (α := I) (E := ℝ) (p := 2) (μ := volume) (𝕜 := ℝ)
    (by norm_num)

theorem mem_contUnitIntervalSubmodule (f : C(I, ℝ)) :
    ContinuousMap.toLp 2 (volume : Measure I) ℝ f ∈ contUnitIntervalSubmodule :=
  LinearMap.mem_range.mpr ⟨f, rfl⟩

private lemma unitInterval_volume_isOpenPos : (volume : Measure I).IsOpenPosMeasure := by
  rw [unitInterval.volume_def]
  exact MeasureTheory.isOpenPosMeasure_comap_subtype_Icc (zero_lt_one (α := ℝ))

private def contUnitIntervalEquiv : C(I, ℝ) ≃ₗ[ℝ] contUnitIntervalSubmodule :=
  have _ : (volume : Measure I).IsOpenPosMeasure := unitInterval_volume_isOpenPos
  LinearEquiv.ofInjective
    (ContinuousMap.toLp (p := 2) (μ := (volume : Measure I)) (𝕜 := ℝ) (E := ℝ)).toLinearMap
    (ContinuousMap.toLp_injective (α := I) (E := ℝ) (p := 2) (μ := volume) (𝕜 := ℝ))

/-- The non-closable point-evaluation bilinear form `(f, g) ↦ f(0) g(0)` on `C(I) ⊆ L²(I)`. -/
def pointEvalForm : contUnitIntervalSubmodule →ₗ[ℝ] contUnitIntervalSubmodule →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        ((contUnitIntervalEquiv.symm u 0) : ℝ) * ((contUnitIntervalEquiv.symm v 0) : ℝ)
      map_add' := fun _ _ ↦ by simp only [map_add, ContinuousMap.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      ContinuousMap.add_apply]; ring
  map_smul' _ _ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem pointEvalForm_apply (f g : C(I, ℝ)) :
    pointEvalForm ⟨ContinuousMap.toLp 2 volume ℝ f, mem_contUnitIntervalSubmodule f⟩
      ⟨ContinuousMap.toLp 2 volume ℝ g, mem_contUnitIntervalSubmodule g⟩ = f 0 * g 0 := by
  have heq (h : C(I, ℝ)) : contUnitIntervalEquiv.symm
      ⟨ContinuousMap.toLp 2 volume ℝ h, mem_contUnitIntervalSubmodule h⟩ = h :=
    contUnitIntervalEquiv.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  change ((contUnitIntervalEquiv.symm _ 0) : ℝ) * ((contUnitIntervalEquiv.symm _ 0) : ℝ) = _
  rw [heq f, heq g]

theorem pointEvalForm_symm (u v : contUnitIntervalSubmodule) :
    pointEvalForm u v = pointEvalForm v u := by
  change ((contUnitIntervalEquiv.symm u 0) : ℝ) * ((contUnitIntervalEquiv.symm v 0) : ℝ) =
    ((contUnitIntervalEquiv.symm v 0) : ℝ) * ((contUnitIntervalEquiv.symm u 0) : ℝ)
  exact mul_comm _ _

theorem pointEvalForm_nonneg (u : contUnitIntervalSubmodule) : 0 ≤ pointEvalForm u u := by
  change 0 ≤ ((contUnitIntervalEquiv.symm u 0) : ℝ) * ((contUnitIntervalEquiv.symm u 0) : ℝ)
  exact mul_self_nonneg _

/-- Counterexample witness: the symmetric nonnegative point-evaluation form `(f, g) ↦ f(0) g(0)`
on the dense subspace `C(I) ⊆ L²(I)` is **not closable**. -/
theorem not_isClosableForm_pointEvalForm :
    ¬ IsClosableForm (H := Lp ℝ 2 (volume : Measure I))
      contUnitIntervalSubmodule pointEvalForm := by
  intro hcl
  let f : ℕ → C(I, ℝ) := fun n ↦
    ⟨fun t ↦ max 0 (1 - ((n : ℝ) + 1) * (t : ℝ)), by fun_prop⟩
  let u : ℕ → contUnitIntervalSubmodule := fun n ↦
    ⟨ContinuousMap.toLp 2 volume ℝ (f n), mem_contUnitIntervalSubmodule (f n)⟩
  have hf0 (n : ℕ) : f n 0 = 1 := by
    change max (0 : ℝ) (1 - ((n : ℝ) + 1) * (0 : ℝ)) = 1; norm_num
  have hE_diff (m n : ℕ) : pointEvalForm (u m - u n) (u m - u n) = 0 := by
    have hsub : u m - u n = ⟨ContinuousMap.toLp 2 volume ℝ (f m - f n),
        mem_contUnitIntervalSubmodule (f m - f n)⟩ := Subtype.ext (map_sub _ _ _).symm
    rw [hsub, pointEvalForm_apply]; simp [hf0]
  have hEc : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      pointEvalForm (u m - u n) (u m - u n) < ε := fun ε hε ↦ ⟨0, fun m _ n _ ↦ by rwa [hE_diff]⟩
  have hH_sq (n : ℕ) : ‖(u n : Lp ℝ 2 (volume : Measure I))‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hae : (fun t : I ↦ ⟪(u n : Lp ℝ 2 (volume : Measure I)) t,
        (u n : Lp ℝ 2 (volume : Measure I)) t⟫_ℝ) =ᵐ[volume] fun t : I ↦ (f n t) ^ 2 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure I)) (𝕜 := ℝ) (f n)]
        with t ht
      rw [ht, RCLike.inner_apply, conj_trivial, sq]
    rw [integral_congr_ae hae]
    let c : I := ⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hle_ind : ∀ t : I, (f n t) ^ 2 ≤ (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) t := fun t ↦ by
      by_cases ht : t ≤ c
      · rw [Set.indicator_of_mem ht]
        have h1 : 0 ≤ f n t := le_max_left _ _
        have h2 : f n t ≤ 1 := max_le zero_le_one (by nlinarith [t.2.1])
        nlinarith
      · rw [Set.indicator_of_notMem ht]
        have ht' : (1 : ℝ) / ((n : ℝ) + 1) < (t : ℝ) := not_le.mp ht
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at ht'
        have h0 : f n t = 0 := max_eq_left (by linarith)
        rw [h0]; norm_num
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (Eventually.of_forall hle_ind)).trans_eq ?_
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
      Measure.real_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal c.2.1]
  have hH : Tendsto (fun n ↦ (u n : Lp ℝ 2 (volume : Measure I))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]
    have hlt : 1 / ((n : ℝ) + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hN' : 1 / ε ^ 2 < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hn))
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN'; linarith
    have hsq : ‖(u n : Lp ℝ 2 (volume : Measure I))‖ ^ 2 < ε ^ 2 := (hH_sq n).trans_lt hlt
    nlinarith [norm_nonneg (u n : Lp ℝ 2 (volume : Measure I))]
  have hconst : Tendsto (fun n ↦ pointEvalForm (u n) (u n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ by simp only [u, pointEvalForm_apply, hf0, mul_one]
  exact one_ne_zero (tendsto_nhds_unique hconst (hcl.2.2 u hEc hH))

end ConcreteWitnesses

end Analysis

end
