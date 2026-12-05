/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Common-Core Resolvent Convergence, Functional Calculus, and Spectral Inclusion

Common-core strong resolvent convergence (Reed–Simon Theorem VIII.25), strong
functional-calculus and weak diagonal-measure convergence (Theorem VIII.20), spectral projection
and spectrum inclusion (Theorem VIII.24), and truncated `ℓ²(ℕ)` diagonal witnesses.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VIII, Theorems VIII.20, VIII.24, and VIII.25.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped BoundedContinuousFunction CompactlySupported ENNReal InnerProductSpace LinearPMap
open scoped ZeroAtInfty

namespace LinearPMap

private lemma norm_sub_le_three {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
  linarith [norm_sub_le_norm_sub_add_norm_sub a b d, norm_sub_le_norm_sub_add_norm_sub b c d]

section SymbolAdapter

/-- Canonical `⋆`-algebra homomorphism sending `f : ℝ →ᵇ ℂ` to a `BoundedBorelFunction ℝ`. -/
@[expose] def boundedContinuousSymbol : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] BoundedBorelFunction ℝ :=
  { toFun := fun f ↦ BoundedBorelFunction.ofFunction (⇑f) f.continuous.measurable
      ⟨‖f‖, norm_nonneg f, f.norm_coe_le_norm⟩
    map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp,
    map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp,
    commutes' := fun _ ↦ by ext; simp, map_star' := fun _ ↦ by ext; simp }

/-- Definitional unfolding lemma for `boundedContinuousSymbol`. -/
theorem boundedContinuousSymbol_def (f : ℝ →ᵇ ℂ) :
    boundedContinuousSymbol f = BoundedBorelFunction.ofFunction (⇑f) f.continuous.measurable
      ⟨‖f‖, norm_nonneg f, f.norm_coe_le_norm⟩ := rfl

/-- Pointwise evaluation of `boundedContinuousSymbol f`. -/
@[simp] theorem boundedContinuousSymbol_apply (f : ℝ →ᵇ ℂ) (t : ℝ) :
    boundedContinuousSymbol f t = f t := BoundedBorelFunction.ofFunction_apply ..

end SymbolAdapter

section ResolventAndCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a self-adjoint operator `A` and nonreal `z`, `‖A.resolvent z‖ ≤ |z.im|⁻¹`. -/
theorem norm_resolvent_le_inv_abs_im {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z.im ≠ 0) : ‖A.resolvent z‖ ≤ |z.im|⁻¹ := hA.norm_resolvent_le hz

/-- Pointwise nonreal resolvent norm bound for a self-adjoint operator `A`. -/
theorem norm_resolvent_apply_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z.im ≠ 0) (x : H) : ‖A.resolvent z x‖ ≤ |z.im|⁻¹ * ‖x‖ :=
  (A.resolvent z).le_of_opNorm_le (norm_resolvent_le_inv_abs_im hA hz) x

/-- If `T` is essentially self-adjoint and `z.im ≠ 0`, then `(z I - T)(D(T))` has dense range. -/
theorem denseRange_smul_sub_of_isEssentiallySelfAdjoint {T : H →ₗ.[ℂ] H}
    (hT : T.IsEssentiallySelfAdjoint) {z : ℂ} (hz : z.im ≠ 0) :
    DenseRange (fun x : T.domain ↦ z • (x : H) - T x) := by
  rw [denseRange_iff_closure_range]; refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  have hz_res := hT.isSelfAdjoint_closure.mem_resolventSet_of_im_ne_zero hz
  let u : H := T.closure.resolvent z y
  have hu : u ∈ T.closure.domain := resolvent_mem_domain hz_res y
  have hmem : (u, T.closure ⟨u, hu⟩) ∈ _root_.closure (T.graph : Set (H × H)) := by
    simpa only [← hT.isClosable.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] using T.closure.mem_graph ⟨u, hu⟩
  rw [show Set.range (fun x : T.domain ↦ z • (x : H) - T x) =
      (fun p : H × H ↦ z • p.1 - p.2) '' (T.graph : Set (H × H)) by
    ext w; simp only [Set.mem_image, SetLike.mem_coe, T.mem_graph_iff, Prod.exists, Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨(x : H), T x, ⟨x, rfl, rfl⟩, hx⟩,
      fun ⟨_, _, ⟨x, rfl, rfl⟩, hw⟩ ↦ ⟨x, hw⟩⟩]
  exact image_closure_subset_closure_image ((continuous_const.smul continuous_fst).sub
    continuous_snd) ⟨(u, T.closure ⟨u, hu⟩), hmem, smul_sub_apply_resolvent hz_res y⟩

/-- Set-comprehension form of `denseRange_smul_sub_of_isEssentiallySelfAdjoint`. -/
theorem dense_range_sub_smul_of_isEssentiallySelfAdjoint {T : H →ₗ.[ℂ] H}
    (hT : T.IsEssentiallySelfAdjoint) {z : ℂ} (hz : z.im ≠ 0) :
    Dense {y : H | ∃ x : T.domain, z • (x : H) - T x = y} :=
  dense_iff_closure_eq.mpr (denseRange_smul_sub_of_isEssentiallySelfAdjoint hT hz).closure_range

/-- **Common-core strong resolvent convergence (eventual core form, Reed–Simon VIII.25)**. -/
theorem tendsto_resolvent_of_eventually_tendsto_on_core {ι : Type*} {l : Filter ι}
    {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H} {D : Submodule ℂ H}
    (hAₙ : ∀ᶠ n in l, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) (hDA : D ≤ A.domain)
    (hcore : (A.domRestrict D).IsEssentiallySelfAdjoint)
    (hconv : ∀ u : D, ∀ ε > 0,
      ∀ᶠ n in l, ∃ hu : (u : H) ∈ (Aₙ n).domain, ‖Aₙ n ⟨u.1, hu⟩ - A ⟨u.1, hDA u.2⟩‖ < ε)
    {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    Tendsto (fun n ↦ (Aₙ n).resolvent z x) l (𝓝 (A.resolvent z x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set M : ℝ := |z.im|⁻¹; have hM : 0 < M := inv_pos.mpr (abs_pos.mpr hz)
  obtain ⟨y, ⟨u₀, hu₀⟩, hyx⟩ := Metric.mem_closure_iff.mp
    (dense_range_sub_smul_of_isEssentiallySelfAdjoint hcore hz x) (ε / (3 * M)) (by positivity)
  rw [dist_eq_norm] at hyx; let u : D := ⟨(u₀ : H), (Submodule.mem_inf.mp u₀.2).1⟩
  have hy_eq : z • (u : H) - A ⟨u.1, hDA u.2⟩ = y := by
    rwa [← A.domRestrict_le.2 (x := u₀) (y := ⟨u.1, hDA u.2⟩) rfl]
  have hu_res : A.resolvent z y = (u : H) :=
    hy_eq ▸ resolvent_smul_sub_apply (hA.mem_resolventSet_of_im_ne_zero hz) ⟨u.1, hDA u.2⟩
  filter_upwards [hAₙ, hconv u (ε / (3 * M)) (by positivity)] with n hn_sa ⟨huₙ, hAuₙ⟩
  rw [dist_eq_norm]
  have hres_n := resolvent_smul_sub_apply (hn_sa.mem_resolventSet_of_im_ne_zero hz) ⟨u.1, huₙ⟩
  have hdiff_y : (Aₙ n).resolvent z y - A.resolvent z y =
      (Aₙ n).resolvent z (Aₙ n ⟨u.1, huₙ⟩ - A ⟨u.1, hDA u.2⟩) := by
    calc (Aₙ n).resolvent z y - A.resolvent z y
        = (Aₙ n).resolvent z y - (Aₙ n).resolvent z (z • (u : H) - Aₙ n ⟨u.1, huₙ⟩) := by
          rw [hu_res, hres_n]
      _ = _ := by rw [← _root_.map_sub, ← hy_eq]; congr 1; abel
  have hMe : M * (ε / (3 * M)) = ε / 3 := by field_simp [hM.ne']
  linarith [show ‖(Aₙ n).resolvent z x - (Aₙ n).resolvent z y‖ ≤ M * ‖x - y‖ by
      simpa only [_root_.map_sub] using norm_resolvent_apply_le hn_sa hz (x - y),
    show ‖(Aₙ n).resolvent z y - A.resolvent z y‖ ≤ M * ‖Aₙ n ⟨u.1, huₙ⟩ - A ⟨u.1, hDA u.2⟩‖ from
      hdiff_y ▸ norm_resolvent_apply_le hn_sa hz _,
    show ‖A.resolvent z y - A.resolvent z x‖ ≤ M * ‖x - y‖ by
      simpa only [_root_.map_sub, norm_sub_rev] using norm_resolvent_apply_le hA hz (y - x),
    mul_lt_mul_of_pos_left hyx hM, mul_lt_mul_of_pos_left hAuₙ hM, norm_sub_le_three
      ((Aₙ n).resolvent z x) ((Aₙ n).resolvent z y) (A.resolvent z y) (A.resolvent z x)]

/-- **Common-core strong resolvent convergence (Reed–Simon Theorem VIII.25)**. -/
theorem tendsto_resolvent_of_tendsto_on_core {ι : Type*} {l : Filter ι}
    {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H} {D : Submodule ℂ H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) (hDA : D ≤ A.domain)
    (hcore : (A.domRestrict D).IsEssentiallySelfAdjoint) (hDₙ : ∀ n, D ≤ (Aₙ n).domain)
    (hconv : ∀ u : D, Tendsto (fun n ↦ Aₙ n ⟨u.1, hDₙ n u.2⟩) l (𝓝 (A ⟨u.1, hDA u.2⟩)))
    {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    Tendsto (fun n ↦ (Aₙ n).resolvent z x) l (𝓝 (A.resolvent z x)) :=
  tendsto_resolvent_of_eventually_tendsto_on_core (Eventually.of_forall hAₙ) hA hDA hcore
    (fun u _ hε ↦ (Metric.tendsto_nhds.mp (hconv u) _ hε).mono fun n hn ↦
      ⟨hDₙ n u.2, by simpa [dist_eq_norm] using hn⟩) hz x

end ResolventAndCore

section FunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma i_im_ne_zero : Complex.I.im ≠ 0 := by simp

private lemma neg_i_im_ne_zero : (-Complex.I).im ≠ 0 := by simp

omit [CompleteSpace H] in
private lemma resolvent_sub_resolvent_factor_local {T₁ T₂ : H →ₗ.[ℂ] H} {z z₀ : ℂ}
    (hz₁ : z ∈ T₁.resolventSet) (hz₀₁ : z₀ ∈ T₁.resolventSet)
    (hz₂ : z ∈ T₂.resolventSet) (hz₀₂ : z₀ ∈ T₂.resolventSet) :
    T₁.resolvent z - T₂.resolvent z = (1 + (z₀ - z) • T₁.resolvent z) *
      (T₁.resolvent z₀ - T₂.resolvent z₀) * (1 + (z₀ - z) • T₂.resolvent z) := by
  have hL : (1 + (z₀ - z) • T₁.resolvent z) * T₁.resolvent z₀ = T₁.resolvent z := by
    simp only [add_mul, one_mul, smul_mul_assoc, ContinuousLinearMap.mul_def,
      ← resolvent_sub_resolvent hz₁ hz₀₁]; abel
  have hR : T₂.resolvent z₀ * (1 + (z₀ - z) • T₂.resolvent z) = T₂.resolvent z := by
    simp only [mul_add, mul_one, mul_smul_comm, ContinuousLinearMap.mul_def,
      resolvent_comm hz₀₂ hz₂, ← resolvent_sub_resolvent hz₂ hz₀₂]; abel
  rw [show T₁.resolvent z - T₂.resolvent z = T₁.resolvent z * (1 + (z₀ - z) • T₂.resolvent z) -
      (1 + (z₀ - z) • T₁.resolvent z) * T₂.resolvent z by
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]; abel]
  nth_rw 1 [← hL]; nth_rw 2 [← hR]; rw [← mul_assoc _ (T₂.resolvent z₀), ← sub_mul, ← mul_sub]

/-- Strong resolvent convergence at one nonreal point `z₀` propagates to all nonreal `z`. -/
theorem tendsto_resolvent_of_tendsto_resolvent_nonreal {ι : Type*} {l : Filter ι}
    {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ᶠ n in l, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    Tendsto (fun n ↦ (Aₙ n).resolvent z x) l (𝓝 (A.resolvent z x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]; let w : H := (1 + (z₀ - z) • A.resolvent z) x
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hres w)).const_mul (1 + ‖z₀ - z‖ * |z.im|⁻¹))
  filter_upwards [hAₙ] with n hn_sa
  have hfac := congrArg (fun M : H →L[ℂ] H ↦ M x) (resolvent_sub_resolvent_factor_local
    (hn_sa.mem_resolventSet_of_im_ne_zero hz) (hn_sa.mem_resolventSet_of_im_ne_zero hz₀)
    (hA.mem_resolventSet_of_im_ne_zero hz) (hA.mem_resolventSet_of_im_ne_zero hz₀))
  rw [show (Aₙ n).resolvent z x - A.resolvent z x = (1 + (z₀ - z) • (Aₙ n).resolvent z)
      ((Aₙ n).resolvent z₀ w - A.resolvent z₀ w) by
    simpa [w, _root_.sub_apply, mul_apply_eq_comp] using hfac]
  have hbd : ‖(1 : H →L[ℂ] H) + (z₀ - z) • (Aₙ n).resolvent z‖ ≤ 1 + ‖z₀ - z‖ * |z.im|⁻¹ :=
    (norm_add_le _ _).trans <| by
      rw [norm_smul]; exact add_le_add ContinuousLinearMap.norm_id_le
        (mul_le_mul_of_nonneg_left (hn_sa.norm_resolvent_le hz) (norm_nonneg _))
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))

omit [CompleteSpace H] in
private lemma tendsto_mul_apply_strong {ι : Type*} {l : Filter ι}
    {S T : ι → H →L[ℂ] H} {S₀ T₀ : H →L[ℂ] H} {M : ℝ} (hbd : ∀ᶠ n in l, ‖S n‖ ≤ M)
    (hS : ∀ y : H, Tendsto (fun n ↦ S n y) l (𝓝 (S₀ y)))
    (hT : ∀ y : H, Tendsto (fun n ↦ T n y) l (𝓝 (T₀ y))) (x : H) :
    Tendsto (fun n ↦ (S n * T n) x) l (𝓝 ((S₀ * T₀) x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n ↦ ‖S n (T n x - T₀ x)‖) l (𝓝 0) :=
    squeeze_zero_norm' (a := fun n ↦ max M 0 * ‖T n x - T₀ x‖) (hbd.mono fun n hn ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (ContinuousLinearMap.le_opNorm (S n) _).trans
        (mul_le_mul_of_nonneg_right (hn.trans (le_max_left M 0)) (norm_nonneg _)))
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hT x)).const_mul (max M 0))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [add_zero] using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp (hS (T₀ x))))
  rw [show (S n * T n) x - (S₀ * T₀) x = S n (T n x - T₀ x) + (S n (T₀ x) - S₀ (T₀ x)) by
    simp only [mul_apply_eq_comp, (S n).map_sub]; abel]
  exact norm_add_le _ _

private def toOnePointBBF : C(OnePoint ℝ, ℂ) →⋆ₐ[ℂ] BoundedBorelFunction ℝ :=
  { toFun := fun g ↦ BoundedBorelFunction.ofFunction (fun t : ℝ ↦ g (t : OnePoint ℝ))
      (g.continuous.comp OnePoint.continuous_coe).measurable
      ⟨‖g‖, norm_nonneg g, fun t ↦ g.norm_coe_le_norm (t : OnePoint ℝ)⟩
    map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp,
    map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp,
    commutes' := fun _ ↦ by ext; simp, map_star' := fun _ ↦ by ext; simp }

private lemma norm_integral_toOnePointBBF_le (Q : ProjValMeasure ℝ H) (g : C(OnePoint ℝ, ℂ)) :
    ‖Q.integral (toOnePointBBF g)‖ ≤ ‖g‖ :=
  (Q.norm_integral_le (norm_nonneg _) (toOnePointBBF g).norm_coe_le_norm).trans
    ((BoundedBorelFunction.norm_le (norm_nonneg g)).mpr fun t ↦ by
      simpa [toOnePointBBF] using g.norm_coe_le_norm (t : OnePoint ℝ))

private def resolventI_c0 : C₀(ℝ, ℂ) where
  toFun t := (Complex.I - (t : ℂ))⁻¹
  continuous_toFun := (continuous_const.sub Complex.continuous_ofReal).inv₀ fun t h ↦
    i_im_ne_zero (by simpa using congrArg Complex.im h)
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_inv]
    exact Tendsto.inv_tendsto_atTop (tendsto_atTop_mono (fun r ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (Complex.I - (r : ℂ)))
      (tendsto_norm_cocompact_atTop (E := ℝ)))

/-- **Strong convergence on `C₀(ℝ, ℂ)` (Reed–Simon Theorem VIII.20)**: if `Aₙ → A` in strong
resolvent sense at `I` and `-I`, then `P_{Aₙ}(f) x → P_A(f) x` for all `f : C₀(ℝ, ℂ)`. -/
theorem tendsto_integral_realSpectralPVM_zeroAtInfty_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A)
    (hI : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent Complex.I x) l (𝓝 (A.resolvent Complex.I x)))
    (hNegI : ∀ x : H,
      Tendsto (fun n ↦ (Aₙ n).resolvent (-Complex.I) x) l (𝓝 (A.resolvent (-Complex.I) x)))
    (f : C₀(ℝ, ℂ)) (x : H) :
    Tendsto (fun n ↦ ((Aₙ n).realSpectralPVM (hAₙ n)).integral
        (boundedContinuousSymbol f.toBCF) x) l
      (𝓝 ((A.realSpectralPVM hA).integral (boundedContinuousSymbol f.toBCF) x)) := by
  let Pₙ : ι → ProjValMeasure ℝ H := fun n ↦ (Aₙ n).realSpectralPVM (hAₙ n)
  let P : ProjValMeasure ℝ H := A.realSpectralPVM hA
  let S : StarSubalgebra ℂ C(OnePoint ℝ, ℂ) :=
    { carrier := {g | ∀ y : H,
        Tendsto (fun n ↦ (Pₙ n).integral (toOnePointBBF g) y) l
          (𝓝 (P.integral (toOnePointBBF g) y)) ∧
        Tendsto (fun n ↦ (Pₙ n).integral (toOnePointBBF (star g)) y) l
          (𝓝 (P.integral (toOnePointBBF (star g)) y))}
      zero_mem' := fun _ ↦ by simp [tendsto_const_nhds]
      one_mem' := fun _ ↦ by simp [tendsto_const_nhds]
      add_mem' := fun h₁ h₂ y ↦ by
        simp only [_root_.map_add, star_add, _root_.add_apply]
        exact ⟨(h₁ y).1.add (h₂ y).1, (h₁ y).2.add (h₂ y).2⟩
      mul_mem' := fun h₁ h₂ y ↦ by
        simp only [_root_.map_mul, star_mul]
        exact ⟨tendsto_mul_apply_strong (Eventually.of_forall fun _ ↦
            norm_integral_toOnePointBBF_le _ _) (fun z ↦ (h₁ z).1) (fun z ↦ (h₂ z).1) y,
          tendsto_mul_apply_strong (Eventually.of_forall fun _ ↦
            norm_integral_toOnePointBBF_le _ _) (fun z ↦ (h₂ z).2) (fun z ↦ (h₁ z).2) y⟩
      algebraMap_mem' := fun c _ ↦ by
        have hc (Q : ProjValMeasure ℝ H) (a : ℂ) (y : H) :
            Q.integral (toOnePointBBF (algebraMap ℂ C(OnePoint ℝ, ℂ) a)) y = a • y := by
          rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
            _root_.smul_apply, one_apply_eq_self]
        rw [show star (algebraMap ℂ C(OnePoint ℝ, ℂ) c) =
          algebraMap ℂ C(OnePoint ℝ, ℂ) (star c) by ext; simp]
        simp_rw [hc]; exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
      star_mem' := fun h y ↦ ⟨(h y).2, by simpa only [star_star] using (h y).1⟩ }
  have hrI_mem : resolventI_c0.toOnePoint ∈ S := fun y ↦ by
    have h1 : toOnePointBBF resolventI_c0.toOnePoint =
        ProjValMeasure.resolventSymbol Complex.I i_im_ne_zero := by
      ext; simp [toOnePointBBF, resolventI_c0]
    have h2 : toOnePointBBF (star resolventI_c0.toOnePoint) =
        ProjValMeasure.resolventSymbol (-Complex.I) neg_i_im_ne_zero := by
      ext; simp [toOnePointBBF, resolventI_c0, RCLike.star_def]
    exact ⟨by simpa only [Pₙ, P, h1, ← resolvent_eq_integral_realSpectralPVM (hAₙ _) i_im_ne_zero,
        ← resolvent_eq_integral_realSpectralPVM hA i_im_ne_zero] using hI y,
      by simpa only [Pₙ, P, h2, ← resolvent_eq_integral_realSpectralPVM (hAₙ _) neg_i_im_ne_zero,
        ← resolvent_eq_integral_realSpectralPVM hA neg_i_im_ne_zero] using hNegI y⟩
  have hsep : S.SeparatesPoints := fun w₁ w₂ hne ↦ ⟨resolventI_c0.toOnePoint, ⟨_, hrI_mem, rfl⟩,
    fun heq ↦ by
      have him0 (t : ℝ) : Complex.I - (t : ℂ) ≠ 0 :=
        fun h ↦ i_im_ne_zero (by simpa using congrArg Complex.im h)
      induction w₁ using OnePoint.rec <;> induction w₂ using OnePoint.rec
      · exact hne rfl
      · exact inv_ne_zero (him0 _) (by simpa [resolventI_c0] using heq.symm)
      · exact inv_ne_zero (him0 _) (by simpa [resolventI_c0] using heq)
      · simp only [ZeroAtInftyContinuousMap.toOnePoint_coe, resolventI_c0,
          ZeroAtInftyContinuousMap.coe_mk] at heq
        exact hne (congrArg ((↑) : ℝ → OnePoint ℝ)
          (Complex.ofReal_injective (by linear_combination -(inv_injective heq))))⟩
  have hmem_cl : f.toOnePoint ∈ (S.topologicalClosure : Set C(OnePoint ℝ, ℂ)) := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep]; trivial
  rw [show boundedContinuousSymbol f.toBCF = toOnePointBBF f.toOnePoint by
    ext; simp [toOnePointBBF, ZeroAtInftyContinuousMap.toOnePoint_coe]]
  change Tendsto (fun n ↦ (Pₙ n).integral (toOnePointBBF f.toOnePoint) x) l
    (𝓝 (P.integral (toOnePointBBF f.toOnePoint) x))
  rw [Metric.tendsto_nhds]; intro ε hε
  by_cases hx0 : x = 0
  · subst hx0; exact Eventually.of_forall fun _ ↦ by simpa using hε
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / (3 * ‖x‖)) (by positivity)
  have happrox (Q : ProjValMeasure ℝ H) : ‖Q.integral (toOnePointBBF f.toOnePoint) x -
      Q.integral (toOnePointBBF g) x‖ ≤ ‖f.toOnePoint - g‖ * ‖x‖ := by
    rw [← _root_.sub_apply, ← _root_.map_sub Q.integral, ← _root_.map_sub toOnePointBBF]
    exact (ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_mul_of_nonneg_right (norm_integral_toOnePointBBF_le Q _) (norm_nonneg x))
  filter_upwards [Metric.tendsto_nhds.mp (hg x).1 (ε / 3) (by positivity)] with n hn
  rw [dist_eq_norm] at hn hfg ⊢; have h3 := happrox P; rw [norm_sub_rev] at h3
  have hlt : ‖f.toOnePoint - g‖ * ‖x‖ < ε / 3 :=
    (mul_lt_mul_of_pos_right hfg hx_pos).trans_eq (by field_simp [hx_pos.ne'])
  linarith [happrox (Pₙ n), norm_sub_le_three ((Pₙ n).integral (toOnePointBBF f.toOnePoint) x)
    ((Pₙ n).integral (toOnePointBBF g) x) (P.integral (toOnePointBBF g) x)
    (P.integral (toOnePointBBF f.toOnePoint) x)]

/-- Strong convergence on `C₀(ℝ, ℂ)` from strong resolvent convergence at a single `z₀`. -/
theorem tendsto_integral_realSpectralPVM_zeroAtInfty_of_tendsto_resolvent_at
    {ι : Type*} {l : Filter ι} {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    (f : C₀(ℝ, ℂ)) (x : H) :
    Tendsto (fun n ↦ ((Aₙ n).realSpectralPVM (hAₙ n)).integral
        (boundedContinuousSymbol f.toBCF) x) l
      (𝓝 ((A.realSpectralPVM hA).integral (boundedContinuousSymbol f.toBCF) x)) :=
  tendsto_integral_realSpectralPVM_zeroAtInfty_of_tendsto_resolvent hAₙ hA
    (fun y ↦ tendsto_resolvent_of_tendsto_resolvent_nonreal (Eventually.of_forall hAₙ) hA hz₀ hres
      i_im_ne_zero y)
    (fun y ↦ tendsto_resolvent_of_tendsto_resolvent_nonreal (Eventually.of_forall hAₙ) hA hz₀ hres
      neg_i_im_ne_zero y) f x

/-- Strong convergence for continuous functions `f : C(ℝ, ℂ)` vanishing along `cocompact ℝ`. -/
theorem tendsto_integral_realSpectralPVM_of_tendsto_cocompact
    {ι : Type*} {l : Filter ι} {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    (f : C(ℝ, ℂ)) (hf : Tendsto f (cocompact ℝ) (𝓝 0)) (x : H) :
    Tendsto (fun n ↦ ((Aₙ n).realSpectralPVM (hAₙ n)).integral
        (boundedContinuousSymbol (⟨f, hf⟩ : C₀(ℝ, ℂ)).toBCF) x) l
      (𝓝 ((A.realSpectralPVM hA).integral
        (boundedContinuousSymbol (⟨f, hf⟩ : C₀(ℝ, ℂ)).toBCF) x)) :=
  tendsto_integral_realSpectralPVM_zeroAtInfty_of_tendsto_resolvent_at hAₙ hA hz₀ hres ⟨f, hf⟩ x

/-- Strong convergence for compactly supported continuous functions `f : C_c(ℝ, ℂ)`. -/
theorem tendsto_integral_realSpectralPVM_compactlySupported
    {ι : Type*} {l : Filter ι} {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    (f : C_c(ℝ, ℂ)) (x : H) :
    Tendsto (fun n ↦ ((Aₙ n).realSpectralPVM (hAₙ n)).integral
        (boundedContinuousSymbol f.toBoundedContinuousFunction) x) l
      (𝓝 ((A.realSpectralPVM hA).integral
        (boundedContinuousSymbol f.toBoundedContinuousFunction) x)) := by
  let f₀ : C₀(ℝ, ℂ) := ⟨f.toContinuousMap, tendsto_const_nhds.congr' <|
    Filter.Eventually.mono f.hasCompactSupport.isCompact.compl_mem_cocompact fun _ ht ↦
      (image_eq_zero_of_notMem_tsupport ht).symm⟩
  simpa only [show f₀.toBCF = f.toBoundedContinuousFunction by ext; rfl] using
    tendsto_integral_realSpectralPVM_zeroAtInfty_of_tendsto_resolvent_at hAₙ hA hz₀ hres f₀ x

private def cutoffFun (K t : ℝ) : ℝ := max 0 (min 1 (K + 1 - |t|))

private lemma cutoffFun_eq_zero_eventually (K : ℝ) :
    ∀ᶠ t : ℝ in cocompact ℝ, cutoffFun K t = 0 := by
  filter_upwards [(isCompact_Icc (a := -(K + 1)) (b := K + 1)).compl_mem_cocompact] with t ht
  rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
  have hle : K + 1 - |t| ≤ 0 := by
    rcases ht with h | h <;> linarith [neg_le_abs t, le_abs_self t]
  simp [cutoffFun, min_eq_right (hle.trans zero_le_one), hle]

private def cutoffC0 (K : ℝ) (g : ℝ →ᵇ ℂ) : C₀(ℝ, ℂ) :=
  ⟨⟨fun t ↦ (cutoffFun K t : ℂ) * g t, (Complex.continuous_ofReal.comp
      (by change Continuous fun t : ℝ ↦ max 0 (min 1 (K + 1 - |t|)); fun_prop)).mul g.continuous⟩,
    tendsto_const_nhds.congr' <| (cutoffFun_eq_zero_eventually K).mono fun _ ht ↦ by simp [ht]⟩

/-- **Strong convergence on `BoundedContinuousFunction ℝ ℂ` (Reed–Simon Theorem VIII.20)**:
for `f : ℝ →ᵇ ℂ` and `x : H`, strong resolvent convergence gives `P_{Aₙ}(f) x → P_A(f) x`. -/
theorem tendsto_integral_realSpectralPVM_boundedContinuous_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    (f : ℝ →ᵇ ℂ) (x : H) :
    Tendsto (fun n ↦ ((Aₙ n).realSpectralPVM (hAₙ n)).integral (boundedContinuousSymbol f) x) l
      (𝓝 ((A.realSpectralPVM hA).integral (boundedContinuousSymbol f) x)) := by
  let Pₙ : ι → ProjValMeasure ℝ H := fun n ↦ (Aₙ n).realSpectralPVM (hAₙ n)
  let P : ProjValMeasure ℝ H := A.realSpectralPVM hA
  rw [Metric.tendsto_nhds]; intro ε hε
  set M : ℝ := ‖f‖ + 1; have hM : 0 < M := by positivity
  set δ : ℝ := ε / (3 * M); have hδ : 0 < δ := by positivity
  have hcut_tend : Tendsto
      (fun K : ℕ ↦ P.integral (boundedContinuousSymbol (cutoffC0 (K : ℝ) 1).toBCF) x)
      atTop (𝓝 x) := by
    have hlim := P.tendsto_integral_apply_filter_of_dominated_convergence
      (F := fun K : ℕ ↦ boundedContinuousSymbol (cutoffC0 (K : ℝ) 1).toBCF) (f := 1) (M := 1)
      (Eventually.of_forall fun K ↦ Eventually.of_forall fun t ↦ by
        rw [boundedContinuousSymbol_apply]; change ‖(cutoffFun (K : ℝ) t : ℂ) * 1‖ ≤ 1
        rw [mul_one, Complex.norm_real]; dsimp only [cutoffFun]
        rw [Real.norm_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _))
      (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_ge |t|
        filter_upwards [eventually_ge_atTop N] with K hK
        have hle : 1 ≤ (K : ℝ) + 1 - |t| := by linarith [hN.trans (Nat.cast_le.mpr hK)]
        simp [cutoffC0, cutoffFun, min_eq_left hle])) x
    simpa only [_root_.map_one, one_apply_eq_self] using hlim
  obtain ⟨K, hcut_P⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp hcut_tend).eventually
    (gt_mem_nhds hδ)).exists
  rw [norm_sub_rev] at hcut_P
  have hcut_lim : Tendsto
      (fun n ↦ ‖x - (Pₙ n).integral (boundedContinuousSymbol (cutoffC0 (K : ℝ) 1).toBCF) x‖) l
      (𝓝 ‖x - P.integral (boundedContinuousSymbol (cutoffC0 (K : ℝ) 1).toBCF) x‖) :=
    (continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp
      (tendsto_integral_realSpectralPVM_zeroAtInfty_of_tendsto_resolvent_at hAₙ hA hz₀ hres
        (cutoffC0 (K : ℝ) 1) x)
  have hf_diff (Q : ProjValMeasure ℝ H)
      (hq : ‖x - Q.integral (boundedContinuousSymbol (cutoffC0 (K : ℝ) 1).toBCF) x‖ < δ) :
      ‖Q.integral (boundedContinuousSymbol f) x -
        Q.integral (boundedContinuousSymbol (cutoffC0 (K : ℝ) f).toBCF) x‖ < ε / 3 := by
    have hfac : boundedContinuousSymbol f - boundedContinuousSymbol (cutoffC0 (K : ℝ) f).toBCF =
        boundedContinuousSymbol f * (1 - boundedContinuousSymbol (cutoffC0 (K : ℝ) 1).toBCF) := by
      ext t; simp only [BoundedBorelFunction.coe_sub, BoundedBorelFunction.coe_mul,
        BoundedBorelFunction.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.one_apply,
        boundedContinuousSymbol_apply]
      change f t - (cutoffFun (K : ℝ) t : ℂ) * f t = f t * (1 - (cutoffFun (K : ℝ) t : ℂ) * 1)
      ring
    rw [← _root_.sub_apply, ← _root_.map_sub Q.integral, hfac, _root_.map_mul, mul_apply_eq_comp,
      _root_.map_sub, _root_.map_one, _root_.sub_apply, one_apply_eq_self]
    have hnormf : ‖Q.integral (boundedContinuousSymbol f)‖ ≤ M :=
      (Q.norm_integral_le (norm_nonneg f) fun t ↦ by simpa using f.norm_coe_le_norm t).trans
        (by linarith)
    have hMδ : M * δ = ε / 3 := by simp only [δ]; field_simp [hM.ne']
    exact (ContinuousLinearMap.le_opNorm _ _).trans_lt
      ((mul_le_mul_of_nonneg_right hnormf (norm_nonneg _)).trans_lt
        (hMδ ▸ mul_lt_mul_of_pos_left hq hM))
  have hP_diff := hf_diff P hcut_P; rw [norm_sub_rev] at hP_diff
  have h0_lim := tendsto_integral_realSpectralPVM_zeroAtInfty_of_tendsto_resolvent_at
    hAₙ hA hz₀ hres (cutoffC0 (K : ℝ) f) x
  filter_upwards [hcut_lim.eventually (gt_mem_nhds hcut_P),
    Metric.tendsto_nhds.mp h0_lim (ε / 3) (by positivity)] with n hn_cut hn0
  rw [dist_eq_norm] at hn0 ⊢
  linarith [hf_diff (Pₙ n) hn_cut, norm_sub_le_three
    ((Pₙ n).integral (boundedContinuousSymbol f) x)
    ((Pₙ n).integral (boundedContinuousSymbol (cutoffC0 (K : ℝ) f).toBCF) x)
    (P.integral (boundedContinuousSymbol (cutoffC0 (K : ℝ) f).toBCF) x)
    (P.integral (boundedContinuousSymbol f) x)]

private def ofRealBCF (g : ℝ →ᵇ ℝ) : ℝ →ᵇ ℂ :=
  g.comp Complex.ofReal Complex.isometry_ofReal.lipschitzWith

private lemma integral_diag_eq_re_inner_ofRealBCF (Q : ProjValMeasure ℝ H) (g : ℝ →ᵇ ℝ) (ξ : H) :
    ∫ t : ℝ, g t ∂(Q.diag ξ) =
      (⟪ξ, Q.integral (boundedContinuousSymbol (ofRealBCF g)) ξ⟫_ℂ).re := by
  have h1 : ((∫ t : ℝ, g t ∂(Q.diag ξ) : ℝ) : ℂ) =
      ⟪ξ, Q.integral (boundedContinuousSymbol (ofRealBCF g)) ξ⟫_ℂ := by
    rw [← integral_complex_ofReal, ← Q.integral_diag_eq_inner_integral]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp [ofRealBCF, BoundedContinuousFunction.comp_apply])
  simpa only [Complex.ofReal_re] using congrArg Complex.re h1

/-- **Weak convergence of spectral integrals (Reed–Simon Theorem VIII.20)**. -/
theorem tendsto_integral_diag_realSpectralPVM_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    (g : ℝ →ᵇ ℝ) (ξ : H) :
    Tendsto (fun n ↦ ∫ t : ℝ, g t ∂(((Aₙ n).realSpectralPVM (hAₙ n)).diag ξ)) l
      (𝓝 (∫ t : ℝ, g t ∂((A.realSpectralPVM hA).diag ξ))) := by
  simp_rw [integral_diag_eq_re_inner_ofRealBCF]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    ((continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (tendsto_integral_realSpectralPVM_boundedContinuous_of_tendsto_resolvent
        hAₙ hA hz₀ hres (ofRealBCF g) ξ))

/-- **Weak convergence of diagonal spectral finite measures (Reed–Simon Theorem VIII.20)**. -/
theorem tendsto_diag_finiteMeasure_realSpectralPVM_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x))) (ξ : H) :
    Tendsto (fun n ↦ (⟨((Aₙ n).realSpectralPVM (hAₙ n)).diag ξ,
      ((Aₙ n).realSpectralPVM (hAₙ n)).diag_finite ξ⟩ : FiniteMeasure ℝ)) l
      (@nhds (FiniteMeasure ℝ) _
        ⟨(A.realSpectralPVM hA).diag ξ, (A.realSpectralPVM hA).diag_finite ξ⟩) :=
  (MeasureTheory.FiniteMeasure.tendsto_of_forall_integral_tendsto
    (μs := fun n ↦ ⟨((Aₙ n).realSpectralPVM (hAₙ n)).diag ξ,
      ((Aₙ n).realSpectralPVM (hAₙ n)).diag_finite ξ⟩)
    (μ := (⟨(A.realSpectralPVM hA).diag ξ, (A.realSpectralPVM hA).diag_finite ξ⟩ :
      FiniteMeasure ℝ))) fun g ↦
    tendsto_integral_diag_realSpectralPVM_of_tendsto_resolvent hAₙ hA hz₀ hres g ξ

end FunctionalCalculus

section SpectralInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def ballTentBCF (E δ : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ max (δ - |t - E|) 0) (by fun_prop)
    (max δ 0) fun _ ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self δ (abs_nonneg _)).trans (le_max_left _ _)) (le_max_right _ _)

private lemma ballTentBCF_ne_zero_iff (E δ t : ℝ) :
    ballTentBCF E δ t ≠ 0 ↔ t ∈ Metric.ball E δ := by
  change max (δ - |t - E|) 0 ≠ 0 ↔ dist t E < δ
  rw [Real.dist_eq, ne_comm, ← (le_max_right (δ - |t - E|) 0).lt_iff_ne, lt_max_iff]
  simp [sub_pos]

/-- **Spectral projection support inclusion (eventual form, Reed–Simon Theorem VIII.24)**. -/
theorem eventually_realSpectralPVM_proj_ball_ne_zero_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    {E δ : ℝ} (hproj : (A.realSpectralPVM hA).proj (Metric.ball E δ) measurableSet_ball ≠ 0) :
    ∀ᶠ n in l,
      ((Aₙ n).realSpectralPVM (hAₙ n)).proj (Metric.ball E δ) measurableSet_ball ≠ 0 := by
  let Pₙ : ι → ProjValMeasure ℝ H := fun n ↦ (Aₙ n).realSpectralPVM (hAₙ n)
  let P : ProjValMeasure ℝ H := A.realSpectralPVM hA
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H, P.proj (Metric.ball E δ) measurableSet_ball ξ ≠ 0 := by
    by_contra h; push Not at h; exact hproj (ContinuousLinearMap.ext fun ξ ↦ h ξ)
  have hdiag_P : P.diag ξ (Metric.ball E δ) ≠ 0 := fun h0 ↦
    hξ (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [P.norm_sq_proj_apply, h0, ENNReal.toReal_zero])))
  let φ : ℝ →ᵇ ℝ := ballTentBCF E δ
  have hint_P_pos : 0 < ∫ t : ℝ, φ t ∂(P.diag ξ) := by
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ le_max_right _ _) fun h0 ↦ ?_
    have hae : (⇑φ) =ᵐ[P.diag ξ] 0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ le_max_right _ _) (φ.integrable (P.diag ξ))).mp h0.symm
    exact hdiag_P (measure_mono_null (fun t ht ↦ (ballTentBCF_ne_zero_iff E δ t).mpr ht)
      (ae_iff.mp hae))
  filter_upwards [(tendsto_integral_diag_realSpectralPVM_of_tendsto_resolvent
      hAₙ hA hz₀ hres φ ξ).eventually (lt_mem_nhds hint_P_pos)] with n _ hproj_n
  have hdiag_n : (Pₙ n).diag ξ (Metric.ball E δ) = 0 := by
    have hsq : ‖(Pₙ n).proj (Metric.ball E δ) measurableSet_ball ξ‖ ^ 2 = 0 := by
      dsimp only [Pₙ]; rw [hproj_n]; simp
    rw [(Pₙ n).norm_sq_proj_apply] at hsq
    exact (ENNReal.toReal_eq_zero_iff _).mp hsq |>.resolve_right (measure_ne_top _ _)
  linarith [integral_eq_zero_of_ae (ae_iff.mpr (measure_mono_null
    (fun t ht ↦ (ballTentBCF_ne_zero_iff E δ t).mp ht) hdiag_n) : (⇑φ) =ᵐ[(Pₙ n).diag ξ] 0)]

/-- **Spectral projection support inclusion (existence form, Reed–Simon Theorem VIII.24)**. -/
theorem exists_realSpectralPVM_proj_ball_ne_zero_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} [l.NeBot] {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    {E δ : ℝ} (hproj : (A.realSpectralPVM hA).proj (Metric.ball E δ) measurableSet_ball ≠ 0) :
    ∃ n : ι, ((Aₙ n).realSpectralPVM (hAₙ n)).proj (Metric.ball E δ) measurableSet_ball ≠ 0 :=
  (eventually_realSpectralPVM_proj_ball_ne_zero_of_tendsto_resolvent
    hAₙ hA hz₀ hres hproj).exists

/-- **Spectrum inclusion (eventual form, Reed–Simon Theorem VIII.24)**. -/
theorem eventually_mem_spectrum_near_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    {E δ : ℝ} (hδ : 0 < δ) (hE : (E : ℂ) ∈ A.spectrum) :
    ∀ᶠ n in l, ∃ lam ∈ Metric.ball E δ, (lam : ℂ) ∈ (Aₙ n).spectrum := by
  have hproj := realSpectralPVM_proj_ne_zero_of_isOpen hA Metric.isOpen_ball
    ⟨E, Metric.mem_ball_self hδ, hE⟩
  filter_upwards [eventually_realSpectralPVM_proj_ball_ne_zero_of_tendsto_resolvent
    hAₙ hA hz₀ hres hproj] with n hn
  by_contra hno; push Not at hno
  exact hn (realSpectralPVM_proj_eq_zero_of_disjoint_spectrum (hAₙ n) measurableSet_ball
    (Set.disjoint_left.mpr fun t ht htS ↦ hno t ht htS))

/-- **Spectrum inclusion (Reed–Simon Theorem VIII.24)**. -/
theorem exists_mem_spectrum_near_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} [l.NeBot] {Aₙ : ι → H →ₗ.[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n)) (hA : IsSelfAdjoint A) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun n ↦ (Aₙ n).resolvent z₀ x) l (𝓝 (A.resolvent z₀ x)))
    {E δ : ℝ} (hδ : 0 < δ) (hE : (E : ℂ) ∈ A.spectrum) :
    ∃ n : ι, ∃ lam ∈ Metric.ball E δ, (lam : ℂ) ∈ (Aₙ n).spectrum :=
  (eventually_mem_spectrum_near_of_tendsto_resolvent hAₙ hA hz₀ hres hδ hE).exists

end SpectralInclusion

section Witnesses

private abbrev l2Nat : Type := lp (fun _ : ℕ ↦ ℂ) 2

private def natDiagOp : l2Nat →ₗ.[ℂ] l2Nat := MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))

private def natTruncDiagOp (N : ℕ) : l2Nat →ₗ.[ℂ] l2Nat :=
  MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((min n N : ℕ) : ℂ))

private def natSpanCore : Submodule ℂ l2Nat :=
  Submodule.span ℂ (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)))

private lemma natSpanCore_le_domain (Λ : ℕ → ℂ) :
    natSpanCore ≤ (MeasureTheory.lpDiagonalOp Λ).domain :=
  Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact MeasureTheory.lpDiagonalOp_single_mem Λ n 1)

/-- **Witness (core essential self-adjointness)**: `natSpanCore` is a core for `natDiagOp`. -/
theorem isEssentiallySelfAdjoint_lpDiagonalOp_nat_domRestrict_span :
    Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ((MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))).domRestrict
        (Submodule.span ℂ (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))))
      ).IsEssentiallySelfAdjoint := by
  refine ⟨⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    simpa [lp.single_apply] using congrArg (fun f : l2Nat ↦ f 0) h⟩⟩, ?_⟩
  let A := natDiagOp; let D := natSpanCore
  have hA : _root_.IsSelfAdjoint A := MeasureTheory.isSelfAdjoint_lpDiagonalOp_nat
  have hDA : D ≤ A.domain := natSpanCore_le_domain _
  have hspan (c : ℕ → ℂ) (s : Finset ℕ) :
      ∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (c n) ∈ D := Submodule.sum_mem _ fun n _ ↦ by
    rw [← mul_one (c n), ← smul_eq_mul, lp.single_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hdense : Dense ((A.domRestrict D).domain : Set l2Nat) := by
    rw [domRestrict_domain, inf_of_le_left hDA]
    exact fun f ↦ mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) f)
      (Eventually.of_forall fun s ↦ hspan (fun n ↦ f n) s)
  have hcore : A.HasCore D := by
    refine ((MeasureTheory.lpDiagonalOp_isClosed _).hasCore_iff_graph_subset_closure hDA).mpr ?_
    rintro ⟨_, _⟩ hxy; obtain ⟨u, rfl, rfl⟩ := A.mem_graph_iff.mp hxy
    let xFin (s : Finset ℕ) : l2Nat := ∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n ((u : l2Nat) n)
    have hxFin_mem (s : Finset ℕ) : xFin s ∈ D := hspan (fun n ↦ (u : l2Nat) n) s
    have hAxFin_eq (s : Finset ℕ) : A ⟨xFin s, hDA (hxFin_mem s)⟩ =
        ∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n ((A u : l2Nat) n) := by
      ext k; simp only [A, natDiagOp, MeasureTheory.lpDiagonalOp_apply, xFin, lp.coeFn_sum,
        Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hkn : k = n
      · subst hkn; simp only [lp.single_apply, Pi.single_eq_same]
        exact (MeasureTheory.lpDiagonalOp_apply (fun n : ℕ ↦ (n : ℂ)) u k).symm
      · simp [lp.single_apply, hkn]
    have hx_dom (s : Finset ℕ) : xFin s ∈ (A.domRestrict D).domain :=
      A.domRestrict_domain.symm ▸ Submodule.mem_inf.mpr ⟨hxFin_mem s, hDA (hxFin_mem s)⟩
    exact mem_closure_of_tendsto ((lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞)
        (u : l2Nat)).prodMk_nhds ((lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) (A u)).congr
        fun s ↦ (hAxFin_eq s).symm))
      (Eventually.of_forall fun s ↦ (A.domRestrict D).mem_graph_iff.mpr ⟨⟨xFin s, hx_dom s⟩, rfl,
        A.domRestrict_le.2 (x := ⟨xFin s, hx_dom s⟩) (y := ⟨xFin s, hDA (hxFin_mem s)⟩) rfl⟩)
  exact ⟨hdense, (hA.isFormalAdjoint.mono A.domRestrict_le A.domRestrict_le).isClosable hdense, by
    change _root_.IsSelfAdjoint (A.domRestrict D).closure; rw [hcore.closure_eq]; exact hA⟩

/-- **Witness (strong resolvent convergence of truncated diagonal operators)**. -/
theorem tendsto_resolvent_lpDiagonalOp_nat_truncate {z : ℂ} (hz : z.im ≠ 0)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun N : ℕ ↦
        (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((min n N : ℕ) : ℂ))).resolvent z x)
      atTop (𝓝 ((MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))).resolvent z x)) := by
  have hAₙ : ∀ N : ℕ, IsSelfAdjoint (natTruncDiagOp N) := fun _ ↦
    MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ ↦ ((min n _ : ℕ) : ℝ))
  have hDA : natSpanCore ≤ natDiagOp.domain := natSpanCore_le_domain _
  have hDₙ : ∀ N : ℕ, natSpanCore ≤ (natTruncDiagOp N).domain := fun _ ↦ natSpanCore_le_domain _
  refine tendsto_resolvent_of_tendsto_on_core hAₙ MeasureTheory.isSelfAdjoint_lpDiagonalOp_nat
    hDA isEssentiallySelfAdjoint_lpDiagonalOp_nat_domRestrict_span.2 hDₙ (fun u ↦ ?_) hz x
  have hev : ∀ᶠ N : ℕ in atTop, natTruncDiagOp N ⟨u.1, hDₙ N u.2⟩ = natDiagOp ⟨u.1, hDA u.2⟩ := by
    obtain ⟨_, hu_mem⟩ := u
    induction hu_mem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv; filter_upwards [eventually_ge_atTop k] with N hN
      ext j; simp only [natTruncDiagOp, natDiagOp, MeasureTheory.lpDiagonalOp_apply]
      by_cases hjk : j = k
      · subst hjk; simp [Nat.min_eq_left hN]
      · simp [lp.single_apply, hjk]
    | zero => exact Eventually.of_forall fun _ ↦ by change natTruncDiagOp _ 0 = natDiagOp 0; simp
    | add v w hv hw ihv ihw =>
      filter_upwards [ihv, ihw] with N hvN hwN
      change natTruncDiagOp N (⟨v, hDₙ N hv⟩ + ⟨w, hDₙ N hw⟩) =
        natDiagOp (⟨v, hDA hv⟩ + ⟨w, hDA hw⟩); rw [map_add, map_add, hvN, hwN]
    | smul c v hv ihv =>
      filter_upwards [ihv] with N hvN
      change natTruncDiagOp N (c • ⟨v, hDₙ N hv⟩) = natDiagOp (c • ⟨v, hDA hv⟩)
      rw [map_smul, map_smul, hvN]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Witness (functional calculus convergence)** for truncated diagonal operators. -/
theorem tendsto_integral_realSpectralPVM_lpDiagonalOp_nat_truncate
    (f : C₀(ℝ, ℂ)) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun N : ℕ ↦
        ((MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((min n N : ℕ) : ℂ))).realSpectralPVM
          (MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal
            (fun n : ℕ ↦ ((min n N : ℕ) : ℝ)))).integral
          (boundedContinuousSymbol f.toBCF) x)
      atTop (𝓝 (((MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))).realSpectralPVM
        MeasureTheory.isSelfAdjoint_lpDiagonalOp_nat).integral
          (boundedContinuousSymbol f.toBCF) x)) :=
  tendsto_integral_realSpectralPVM_zeroAtInfty_of_tendsto_resolvent
    (fun N ↦ MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ ↦ ((min n N : ℕ) : ℝ)))
    MeasureTheory.isSelfAdjoint_lpDiagonalOp_nat
    (fun y ↦ tendsto_resolvent_lpDiagonalOp_nat_truncate (z := Complex.I) i_im_ne_zero y)
    (fun y ↦ tendsto_resolvent_lpDiagonalOp_nat_truncate (z := -Complex.I) neg_i_im_ne_zero y) f x

/-- Every `(k : ℂ)` belongs to the spectrum of `lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))`. -/
theorem mem_spectrum_lpDiagonalOp_nat (k : ℕ) :
    (k : ℂ) ∈ (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))).spectrum := by
  rw [mem_spectrum_iff]; intro hk
  have hzero := eq_zero_of_apply_eq_smul hk ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ),
    MeasureTheory.lpDiagonalOp_single_mem _ k 1⟩ (MeasureTheory.lpDiagonalOp_single _ k 1)
  simpa [lp.single_apply] using congrArg (fun u : natDiagOp.domain ↦ (u : l2Nat) k) hzero

/-- **Witness (eventual spectrum inclusion)** for truncated diagonal operators. -/
theorem eventually_mem_spectrum_near_lpDiagonalOp_nat_truncate (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ lam ∈ Metric.ball (k : ℝ) δ,
      (lam : ℂ) ∈ (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((min n N : ℕ) : ℂ))).spectrum :=
  eventually_mem_spectrum_near_of_tendsto_resolvent
    (fun N ↦ MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ ↦ ((min n N : ℕ) : ℝ)))
    MeasureTheory.isSelfAdjoint_lpDiagonalOp_nat neg_i_im_ne_zero
    (fun y ↦ tendsto_resolvent_lpDiagonalOp_nat_truncate (z := -Complex.I) neg_i_im_ne_zero y)
    hδ (mem_spectrum_lpDiagonalOp_nat k)

/-- **Witness (existence form of spectrum inclusion)** for truncated diagonal operators. -/
theorem exists_mem_spectrum_near_lpDiagonalOp_nat_truncate (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ lam ∈ Metric.ball (k : ℝ) δ,
      (lam : ℂ) ∈ (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((min n N : ℕ) : ℂ))).spectrum :=
  (eventually_mem_spectrum_near_lpDiagonalOp_nat_truncate k hδ).exists

end Witnesses

end LinearPMap

end
