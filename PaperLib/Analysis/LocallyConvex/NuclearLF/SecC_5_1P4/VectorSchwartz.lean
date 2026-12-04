/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Locally Convex Vector-Valued Schwartz Space on `ℝᵈ` (`𝒮(ℝᵈ, E)`)

This module defines the locally convex topological vector space `VectorSchwartz d E` (`𝒮(ℝᵈ, E)`)
of vector-valued Schwartz functions on `ℝᵈ` valued in a Hausdorff locally convex topological
`ℂ`-vector space `E`, endowed with its canonical family of continuous seminorms, and proves
Theorem C.5.1.30(1)–(3) for `𝒮(ℝᵈ, E)`:

* **Real partial derivatives (`HasRealPartialDerivAt`)** and the Hahn–Banach uniform-limit
  criterion (`hasRealPartialDerivAt_of_tendstoUniformly`) showing that uniform convergence of
  continuous partial derivatives preserves `HasRealPartialDerivAt` in any Hausdorff locally
  convex space.
* **Vector-valued Schwartz space `VectorSchwartz d E`** (`𝒮(ℝᵈ, E)`):
  families of continuous functions `deriv α : (Fin d → ℝ) → E` (`α : Fin d → ℕ`) linked by
  `HasRealPartialDerivAt j (deriv α) (deriv (α + Pi.single j 1) x) x`, with rapid decay
  `sup_{x ∈ ℝᵈ} (1 + ‖x‖)^k * q (deriv α x) < ∞` for every continuous `ℂ`-seminorm `q` on `E`,
  every `k : ℕ`, and every multi-index `α : Fin d → ℕ`.
* **Locally convex topology, completeness, and Fréchet property** (Theorem C.5.1.30(1)–(3)):
  `VectorSchwartz.seminorm`, `VectorSchwartz.withSeminorms`, `VectorSchwartz.instT2Space`,
  `VectorSchwartz.instLocallyConvexSpace`, `VectorSchwartz.instCompleteSpace`,
  `VectorSchwartz.isFrechetSpace` (when `E` is Fréchet), and `VectorSchwartz.partialDerivCLM`.

## Main declarations

* `LocallyConvex.coordStep`, `LocallyConvex.HasRealPartialDerivAt`,
  `LocallyConvex.seminorm_diffQuot_sub_deriv_le`,
  `LocallyConvex.hasRealPartialDerivAt_of_tendstoUniformly`,
  `LocallyConvex.eq_deriv_of_deriv_zero_eq`
* `LocallyConvex.VectorSchwartz`, `LocallyConvex.VectorSchwartz.seminorm`,
  `LocallyConvex.VectorSchwartz.withSeminorms`, `LocallyConvex.VectorSchwartz.instCompleteSpace`,
  `LocallyConvex.VectorSchwartz.isFrechetSpace`, `LocallyConvex.VectorSchwartz.partialDerivCLM`

## Source correspondence

Corresponds to Theorem C.5.1.30(1)–(3) for `𝒮(ℝᵈ, E)` in Section C.5.1.
-/

@[expose] public section

open Filter Set Topology Bornology
open scoped BigOperators ComplexOrder NNReal Pointwise Topology Uniformity

namespace LocallyConvex

/-! ### Coordinate steps and real partial derivatives in locally convex spaces -/

section RealPartialDeriv

/-- Coordinate increment `x + h • e_j` on `Fin d → ℝ`. -/
def coordStep {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (h : ℝ) : Fin d → ℝ :=
  Function.update x j (x j + h)

/-- Evaluating `coordStep x j h` at the updated coordinate `j`. -/
@[simp] theorem coordStep_self {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (h : ℝ) :
    coordStep x j h j = x j + h := by
  simp [coordStep]

/-- Evaluating `coordStep x j h` away from `j`. -/
@[simp] theorem coordStep_of_ne {d : ℕ} (x : Fin d → ℝ) {i j : Fin d} (h : ℝ) (hij : i ≠ j) :
    coordStep x j h i = x i := by
  simp [coordStep, Function.update_of_ne hij]

/-- `coordStep x j 0 = x`. -/
@[simp] theorem coordStep_zero {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    coordStep x j 0 = x := by
  ext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

/-- `coordStep (coordStep x j h₁) j h₂ = coordStep x j (h₁ + h₂)`. -/
@[simp] theorem coordStep_add {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (h₁ h₂ : ℝ) :
    coordStep (coordStep x j h₁) j h₂ = coordStep x j (h₁ + h₂) := by
  ext i
  by_cases hi : i = j
  · subst hi; simp [add_assoc]
  · simp [hi]

/-- `coordStep` commutes with translation by `m : Fin d → ℝ`. -/
theorem coordStep_add_vec {d : ℕ} (x m : Fin d → ℝ) (j : Fin d) (h : ℝ) :
    coordStep (x + m) j h = coordStep x j h + m := by
  ext i
  by_cases hi : i = j
  · subst hi; simp; ring
  · simp [hi]

/-- Continuity of `h ↦ coordStep x j h`. -/
theorem continuous_coordStep {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    Continuous (fun h : ℝ ↦ coordStep x j h) :=
  continuous_pi fun i ↦ by
    by_cases hi : i = j
    · subst hi; simp only [coordStep_self]
      exact continuous_const.add continuous_id
    · simp only [coordStep_of_ne _ _ hi]; exact continuous_const

/-- Real one-variable coordinate partial derivative of a map `f : (Fin d → ℝ) → E` into a TVS. -/
def HasRealPartialDerivAt {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (j : Fin d) (f : (Fin d → ℝ) → E) (v : E) (x : Fin d → ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ h⁻¹ • (f (coordStep x j h) - f x)) (𝓝[≠] 0) (𝓝 v)

/-- Characterization of `HasRealPartialDerivAt`. -/
@[simp, grind =] theorem hasRealPartialDerivAt_iff {d : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {j : Fin d} {f : (Fin d → ℝ) → E} {v : E}
    {x : Fin d → ℝ} :
    HasRealPartialDerivAt j f v x ↔
      Tendsto (fun h : ℝ ↦ h⁻¹ • (f (coordStep x j h) - f x)) (𝓝[≠] 0) (𝓝 v) := Iff.rfl

/-- Uniqueness of `HasRealPartialDerivAt` in a Hausdorff space. -/
theorem HasRealPartialDerivAt.unique {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] {j : Fin d} {f : (Fin d → ℝ) → E} {v₁ v₂ : E}
    {x : Fin d → ℝ}
    (h₁ : HasRealPartialDerivAt j f v₁ x) (h₂ : HasRealPartialDerivAt j f v₂ x) : v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Sum rule for `HasRealPartialDerivAt`. -/
theorem HasRealPartialDerivAt.add {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] {j : Fin d} {f g : (Fin d → ℝ) → E}
    {v w : E} {x : Fin d → ℝ}
    (hf : HasRealPartialDerivAt j f v x) (hg : HasRealPartialDerivAt j g w x) :
    HasRealPartialDerivAt j (fun y ↦ f y + g y) (v + w) x := by
  rw [hasRealPartialDerivAt_iff]
  refine (Filter.Tendsto.add hf hg).congr fun h ↦ ?_
  rw [← smul_add]; congr 1; abel

/-- Negation rule for `HasRealPartialDerivAt`. -/
theorem HasRealPartialDerivAt.neg {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousNeg E] {j : Fin d} {f : (Fin d → ℝ) → E}
    {v : E} {x : Fin d → ℝ} (hf : HasRealPartialDerivAt j f v x) :
    HasRealPartialDerivAt j (fun y ↦ -f y) (-v) x := by
  rw [hasRealPartialDerivAt_iff]
  refine (Filter.Tendsto.neg hf).congr fun h ↦ ?_
  rw [← smul_neg]; congr 1; abel

/-- Scalar multiplication rule for `HasRealPartialDerivAt`. -/
theorem HasRealPartialDerivAt.const_smul {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module ℂ E] [SMulCommClass ℂ ℝ E] [TopologicalSpace E] [ContinuousConstSMul ℂ E]
    {j : Fin d} {f : (Fin d → ℝ) → E} {v : E} {x : Fin d → ℝ} (c : ℂ)
    (hf : HasRealPartialDerivAt j f v x) :
    HasRealPartialDerivAt j (fun y ↦ c • f y) (c • v) x := by
  rw [hasRealPartialDerivAt_iff]
  refine (((continuous_const_smul c).tendsto v).comp hf).congr fun h ↦ ?_
  dsimp only [Function.comp_apply]
  rw [smul_comm, ← smul_sub]

/-- Constant map has zero partial derivative. -/
theorem hasRealPartialDerivAt_const {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (j : Fin d) (c : E) (x : Fin d → ℝ) :
    HasRealPartialDerivAt j (fun _ : Fin d → ℝ ↦ c) 0 x := by
  simp only [hasRealPartialDerivAt_iff, sub_self, smul_zero]
  exact tendsto_const_nhds

/-- Composing `HasRealPartialDerivAt` with a continuous `ℝ`-linear functional gives Mathlib's
`HasDerivAt` along the `j`-th coordinate line. -/
theorem HasRealPartialDerivAt.comp_strongDual_real {d : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {j : Fin d} {f : (Fin d → ℝ) → E} {v : E}
    {x : Fin d → ℝ} (hf : HasRealPartialDerivAt j f v x) (φ : StrongDual ℝ E) :
    HasDerivAt (fun t : ℝ ↦ φ (f (coordStep x j t))) (φ v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((φ.continuous.tendsto v).comp hf).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [slope_def_field, sub_zero, coordStep_zero, map_smul, map_sub, smul_eq_mul, div_eq_inv_mul]

/-- Hahn–Banach seminorm attainment in a real polynormable space: for every continuous
`ℝ`-seminorm `p` and vector `v ∈ E`, there exists `φ : StrongDual ℝ E` with `φ v = p v` and
`|φ w| ≤ p w` for all `w ∈ E`. -/
private theorem exists_strongDual_real_apply_eq_seminorm {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [PolynormableSpace ℝ E]
    {p : Seminorm ℝ E} (hp : Continuous p) (v : E) :
    ∃ φ : StrongDual ℝ E, φ v = p v ∧ ∀ w : E, |φ w| ≤ p w := by
  by_cases hv : p v = 0
  · refine ⟨0, by simp [hv], fun w ↦ by simp [apply_nonneg]⟩
  · have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
    let S : Subspace ℝ E := Submodule.span ℝ {v}
    let fS : Module.Dual ℝ S :=
      { toFun := fun x ↦
          let c : ℝ := Classical.choose (Submodule.mem_span_singleton.mp x.2)
          c * p v
        map_add' := fun x y ↦ by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
          have hy := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
          have hxy := Classical.choose_spec (Submodule.mem_span_singleton.mp (x + y).2)
          dsimp only at hx hy hxy ⊢
          set cx := Classical.choose (Submodule.mem_span_singleton.mp x.2)
          set cy := Classical.choose (Submodule.mem_span_singleton.mp y.2)
          set cxy := Classical.choose (Submodule.mem_span_singleton.mp (x + y).2)
          have hsm : cxy • v = (cx + cy) • v := by
            rw [hxy, add_smul, hx, hy]; rfl
          have heq : cxy = cx + cy := smul_left_injective ℝ hv0 hsm
          rw [heq, add_mul]
        map_smul' := fun r x ↦ by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
          have hrx := Classical.choose_spec (Submodule.mem_span_singleton.mp (r • x).2)
          dsimp only [RingHom.id_apply, smul_eq_mul] at hx hrx ⊢
          set cx := Classical.choose (Submodule.mem_span_singleton.mp x.2)
          set crx := Classical.choose (Submodule.mem_span_singleton.mp (r • x).2)
          have hsm : crx • v = (r * cx) • v := by
            rw [hrx, mul_smul, hx]; rfl
          have heq : crx = r * cx := smul_left_injective ℝ hv0 hsm
          rw [heq, mul_assoc] }
    have hfS_le : ∀ x : S, fS x ≤ p x := fun x ↦ by
      have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
      dsimp only [fS, LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
      set cx := Classical.choose (Submodule.mem_span_singleton.mp x.2)
      rw [← hx, map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self cx) (apply_nonneg p v)
    obtain ⟨φ, hφ_ext, hφ_le⟩ :=
      Module.Dual.exists_continuous_extension_of_le_seminorm_real S fS hp hfS_le
    refine ⟨φ, ?_, hφ_le⟩
    have hvS : v ∈ S := Submodule.subset_span (mem_singleton v)
    have h1 := hφ_ext ⟨v, hvS⟩
    have hc := Classical.choose_spec (Submodule.mem_span_singleton.mp hvS)
    have hceq : Classical.choose (Submodule.mem_span_singleton.mp hvS) = 1 :=
      smul_left_injective ℝ hv0 (by simpa using hc)
    simpa [fS, hceq] using h1

/-- Seminorm mean-value increment bound for a map `f : (Fin d → ℝ) → E` with continuous `j`-th
partial derivative `g`: for every continuous `ℝ`-seminorm `p`,
`p (h⁻¹ • (f (coordStep x j h) - f x) - g x) ≤ C` whenever `p (g (coordStep x j s) - g x) ≤ C`
for all `s ∈ uIcc 0 h`. -/
theorem seminorm_diffQuot_sub_deriv_le {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [PolynormableSpace ℝ E]
    {j : Fin d} {f g : (Fin d → ℝ) → E}
    (hderiv : ∀ y, HasRealPartialDerivAt j f (g y) y)
    (hg_cont : Continuous g) {p : Seminorm ℝ E} (hp : Continuous p)
    {x : Fin d → ℝ} {h C : ℝ} (hh : h ≠ 0)
    (hbound : ∀ s ∈ Set.uIcc 0 h, p (g (coordStep x j s) - g x) ≤ C) :
    p (h⁻¹ • (f (coordStep x j h) - f x) - g x) ≤ C := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup ℝ E
  obtain ⟨φ, hφ_eq, hφ_le⟩ :=
    exists_strongDual_real_apply_eq_seminorm hp (h⁻¹ • (f (coordStep x j h) - f x) - g x)
  rw [← hφ_eq]
  let ψ : ℝ → ℝ := fun t ↦ φ (f (coordStep x j t)) - t * φ (g x)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (φ (g (coordStep x j t) - g x)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (f (coordStep x j s))) (φ (g (coordStep x j t))) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h0 := (hderiv (coordStep x j t)).comp_strongDual_real φ
      rw [hasDerivAt_iff_tendsto_slope] at h0
      have hmap : Tendsto (fun s : ℝ ↦ s - t) (𝓝[≠] t) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa [sub_self] using (continuous_sub_right t).tendsto t |>.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact sub_ne_zero.mpr hs
      refine (h0.comp hmap).congr fun s ↦ ?_
      simp only [Function.comp_apply, slope_def_field, sub_zero, coordStep_add, add_zero,
        add_sub_cancel]
    have h2 : HasDerivAt (fun s : ℝ ↦ s * φ (g x)) (φ (g x)) t := by
      simpa using (hasDerivAt_id t).mul_const (φ (g x))
    have hsub : HasDerivAt ψ (φ (g (coordStep x j t)) - φ (g x)) t := h1.sub h2
    rwa [← map_sub] at hsub
  have hψ_cont : Continuous (fun t : ℝ ↦ φ (g (coordStep x j t) - g x)) :=
    φ.continuous.comp ((hg_cont.comp (continuous_coordStep x j)).sub continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := h) (fun t _ ↦ hψ_deriv t) hψ_cont.continuousOn.intervalIntegrable
  have hψ0 : ψ 0 = φ (f x) := by simp [ψ]
  have hψh : ψ h = φ (f (coordStep x j h)) - h * φ (g x) := rfl
  rw [hψh, hψ0] at hftc
  have hval : φ (h⁻¹ • (f (coordStep x j h) - f x) - g x) =
      h⁻¹ * ∫ t in (0 : ℝ)..h, φ (g (coordStep x j t) - g x) := by
    rw [hftc, map_sub, map_smul, map_sub, smul_eq_mul]
    field_simp [hh]
    ring
  rw [hval]
  calc h⁻¹ * ∫ t in (0 : ℝ)..h, φ (g (coordStep x j t) - g x)
      ≤ |h⁻¹ * ∫ t in (0 : ℝ)..h, φ (g (coordStep x j t) - g x)| := le_abs_self _
    _ = |h|⁻¹ * ‖∫ t in (0 : ℝ)..h, φ (g (coordStep x j t) - g x)‖ := by
        rw [abs_mul, abs_inv, Real.norm_eq_abs]
    _ ≤ |h|⁻¹ * (C * |h - 0|) := by
        gcongr
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [Real.norm_eq_abs]
        exact (hφ_le _).trans (hbound t (Set.uIoc_subset_uIcc ht))
    _ = C := by
        rw [sub_zero, mul_comm C |h|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]

/-- **Uniform convergence preserves `HasRealPartialDerivAt`** in a Hausdorff locally convex space:
if `f_l → f` pointwise and `∂_j f_l → g` uniformly on `ℝᵈ` with `g_l` and `g` continuous, then
`HasRealPartialDerivAt j f (g x) x` for all `x`. -/
theorem hasRealPartialDerivAt_of_tendstoUniformly {d : ℕ} {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {l : Filter ι} [l.NeBot]
    {f_seq g_seq : ι → (Fin d → ℝ) → E} {f g : (Fin d → ℝ) → E} {j : Fin d}
    (hderiv : ∀ n y, HasRealPartialDerivAt j (f_seq n) (g_seq n y) y)
    (hg_cont_seq : ∀ n, Continuous (g_seq n))
    (hf_lim : ∀ y, Tendsto (fun n ↦ f_seq n y) l (𝓝 (f y)))
    (hg_unif : TendstoUniformly g_seq g l)
    (hg_cont : Continuous g) (x : Fin d → ℝ) :
    HasRealPartialDerivAt j f (g x) x := by
  have : PolynormableSpace ℝ E := LocallyConvexSpace.toPolynormableSpace
  have hws := PolynormableSpace.withSeminorms ℝ E
  rw [hasRealPartialDerivAt_iff, hws.tendsto_nhds _ _]
  rintro ⟨p, hp⟩ ε hε
  have hcont_p : Continuous (fun s : ℝ ↦ p (g (coordStep x j s) - g x)) :=
    hp.comp ((hg_cont.comp (continuous_coordStep x j)).sub continuous_const)
  have h0_eq : p (g (coordStep x j 0) - g x) = 0 := by simp
  have hε5 : (0 : ℝ) < ε / 5 := by linarith
  have hδ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), p (g (coordStep x j s) - g x) < ε / 5 :=
    (hcont_p.tendsto 0).eventually (by rw [h0_eq]; exact Iio_mem_nhds hε5)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hδ_ev
  have hU_mem : {z : E × E | p (z.1 - z.2) < ε / 5} ∈ uniformity E := by
    rw [uniformity_eq_comap_nhds_zero E, Filter.mem_comap]
    refine ⟨p.ball 0 (ε / 5), ?_, ?_⟩
    · have hmem := hws.hasBasis_zero_ball.mem_of_mem (i := ({⟨p, hp⟩}, ε / 5)) hε5
      simpa [Finset.sup_singleton] using hmem
    · rintro ⟨a, b⟩ hab
      rw [Set.mem_preimage, Seminorm.mem_ball_zero] at hab
      change p (a - b) < ε / 5
      rw [← neg_sub, map_neg_eq_map]; exact hab
  have hunif_ev : ∀ᶠ n in l, ∀ y : Fin d → ℝ, p (g y - g_seq n y) < ε / 5 :=
    hg_unif _ hU_mem
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
    self_mem_nhdsWithin] with h hh_ball hh_ne
  have hh_abs : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh_ball
  have hlim_h : Tendsto (fun n ↦ p (h⁻¹ • (f_seq n (coordStep x j h) - f_seq n x) - g x)) l
      (𝓝 (p (h⁻¹ • (f (coordStep x j h) - f x) - g x))) := by
    have hvec : Tendsto (fun n ↦ h⁻¹ • (f_seq n (coordStep x j h) - f_seq n x) - g x) l
        (𝓝 (h⁻¹ • (f (coordStep x j h) - f x) - g x)) :=
      (((hf_lim (coordStep x j h)).sub (hf_lim x)).const_smul h⁻¹).sub tendsto_const_nhds
    exact (hp.tendsto _).comp hvec
  have hle_ev : ∀ᶠ n in l,
      p (h⁻¹ • (f_seq n (coordStep x j h) - f_seq n x) - g x) ≤ 4 * ε / 5 := by
    filter_upwards [hunif_ev] with n hn
    have hgn_bound : ∀ s ∈ Set.uIcc 0 h,
        p (g_seq n (coordStep x j s) - g_seq n x) ≤ 3 * ε / 5 := by
      intro s hs
      have hs_abs : |s| < δ := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self h) hh_abs)
        · rw [abs_of_nonpos h2]
          have : -s ≤ -h := neg_le_neg h1
          exact lt_of_le_of_lt this (lt_of_le_of_lt (neg_le_abs h) hh_abs)
      have h1 : p (g_seq n (coordStep x j s) - g (coordStep x j s)) < ε / 5 := by
        rw [← neg_sub, map_neg_eq_map]; exact hn (coordStep x j s)
      have h2 : p (g (coordStep x j s) - g x) < ε / 5 :=
        hδ (by simpa [Real.dist_eq] using hs_abs)
      have h3 : p (g x - g_seq n x) < ε / 5 := hn x
      have hsplit : g_seq n (coordStep x j s) - g_seq n x =
          (g_seq n (coordStep x j s) - g (coordStep x j s)) +
            ((g (coordStep x j s) - g x) + (g x - g_seq n x)) := by abel
      rw [hsplit]
      calc p _ ≤ p (g_seq n (coordStep x j s) - g (coordStep x j s)) +
            p ((g (coordStep x j s) - g x) + (g x - g_seq n x)) := map_add_le_add p _ _
        _ ≤ p (g_seq n (coordStep x j s) - g (coordStep x j s)) +
            (p (g (coordStep x j s) - g x) + p (g x - g_seq n x)) := by
              gcongr; exact map_add_le_add p _ _
        _ ≤ 3 * ε / 5 := by linarith
    have hmv := seminorm_diffQuot_sub_deriv_le (hderiv n) (hg_cont_seq n) hp hh_ne hgn_bound
    have hsplit2 : h⁻¹ • (f_seq n (coordStep x j h) - f_seq n x) - g x =
        (h⁻¹ • (f_seq n (coordStep x j h) - f_seq n x) - g_seq n x) + (g_seq n x - g x) := by abel
    have h4 : p (g_seq n x - g x) < ε / 5 := by
      rw [← neg_sub, map_neg_eq_map]; exact hn x
    rw [hsplit2]
    calc p _ ≤ p (h⁻¹ • (f_seq n (coordStep x j h) - f_seq n x) - g_seq n x) +
          p (g_seq n x - g x) := map_add_le_add p _ _
      _ ≤ 4 * ε / 5 := by linarith
  exact lt_of_le_of_lt (le_of_tendsto hlim_h hle_ev) (by linarith)

/-- Inductive uniqueness of all partial derivatives from the `0`-th derivative in a `T2Space`. -/
theorem eq_deriv_of_deriv_zero_eq {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E]
    {u v : (Fin d → ℕ) → (Fin d → ℝ) → E}
    (hu : ∀ α j x, HasRealPartialDerivAt j (u α) (u (α + Pi.single j 1) x) x)
    (hv : ∀ α j x, HasRealPartialDerivAt j (v α) (v (α + Pi.single j 1) x) x)
    (h0 : u 0 = v 0) : u = v := by
  have hsum : ∀ n : ℕ, ∀ α : Fin d → ℕ, ∑ i : Fin d, α i = n → u α = v α := by
    intro n
    induction n with
    | zero =>
      intro α hα
      have hα0 : α = 0 := by
        ext i
        have hle := Finset.single_le_sum (f := α) (fun k _ ↦ Nat.zero_le (α k)) (Finset.mem_univ i)
        have h0i : α i = 0 := by omega
        exact h0i
      subst hα0; exact h0
    | succ k ih =>
      intro α hα
      have hex : ∃ j : Fin d, 0 < α j := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i : Fin d, α i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hall i)
        omega
      obtain ⟨j, hj⟩ := hex
      classical
      let β : Fin d → ℕ := Function.update α j (α j - 1)
      have hα_eq : α = β + Pi.single j 1 := by
        ext i
        by_cases hi : i = j
        · subst hi; simp only [β, Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
        · simp [β, hi]
      have hβ_sum : ∑ i : Fin d, β i = k := by
        have h1 : ∑ i : Fin d, α i = ∑ i : Fin d, β i +
            ∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i := by
          rw [hα_eq]; simp only [Pi.add_apply, Finset.sum_add_distrib]
        have h2 : ∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        omega
      have hβ_eq : u β = v β := ih β hβ_sum
      rw [hα_eq]
      ext x
      have hu' := hu β j x
      rw [hβ_eq] at hu'
      exact hu'.unique (hv β j x)
  funext α
  exact hsum (∑ i : Fin d, α i) α rfl

end RealPartialDeriv

/-! ### Vector-valued Schwartz space `VectorSchwartz d E` (`𝒮(ℝᵈ, E)`) -/

section VectorSchwartzSpace

/-- A **vector-valued Schwartz function** on `ℝᵈ` valued in a locally convex `ℂ`-vector space `E`
(`VectorSchwartz d E`, written `𝒮(ℝᵈ, E)`): a family of continuous partial derivatives
`deriv α : (Fin d → ℝ) → E` (`α : Fin d → ℕ`) linked by strong coordinate partial derivatives
`∂_j (deriv α) = deriv (α + Pi.single j 1)`, such that for every continuous `ℂ`-seminorm `q` on
`E`, every `k : ℕ`, and every multi-index `α : Fin d → ℕ`, `(1 + ‖x‖)^k * q (deriv α x)` is
bounded on `ℝᵈ`. -/
structure VectorSchwartz (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [TopologicalSpace E] where
  /-- The `α`-th partial derivative `∂^α f : (Fin d → ℝ) → E` (`α = 0` is `f` itself). -/
  deriv : (Fin d → ℕ) → (Fin d → ℝ) → E
  /-- Each partial derivative `∂^α f` is continuous on `ℝᵈ`. -/
  continuous_deriv : ∀ α : Fin d → ℕ, Continuous (deriv α)
  /-- Coordinate partial derivative relation `∂_j (∂^α f) = ∂^{α + e_j} f`. -/
  hasPartialDeriv : ∀ (α : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ),
    HasRealPartialDerivAt j (deriv α) (deriv (α + Pi.single j 1) x) x
  /-- Rapid decay with respect to every continuous `ℂ`-seminorm `q` on `E`. -/
  decay : ∀ (q : Seminorm ℂ E), Continuous q → ∀ (k : ℕ) (α : Fin d → ℕ),
    ∃ C : ℝ, ∀ x : Fin d → ℝ, (1 + ‖x‖) ^ k * q (deriv α x) ≤ C

namespace VectorSchwartz

section Algebraic

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [TopologicalSpace E]

/-- Extensionality for `VectorSchwartz` via the full derivative jet. -/
@[ext] theorem ext_deriv {f g : VectorSchwartz d E} (h : f.deriv = g.deriv) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

/-- In a Hausdorff space, two vector-valued Schwartz functions are equal iff their `0`-th
derivatives agree pointwise. -/
theorem ext [T2Space E] {f g : VectorSchwartz d E} (h : ∀ x, f.deriv 0 x = g.deriv 0 x) :
    f = g :=
  ext_deriv (eq_deriv_of_deriv_zero_eq f.hasPartialDeriv g.hasPartialDeriv (funext h))

/-- `FunLike` instance on `VectorSchwartz d E` when `E` is Hausdorff (`T2Space E`). -/
instance instFunLike [T2Space E] : FunLike (VectorSchwartz d E) (Fin d → ℝ) E where
  coe f := f.deriv 0
  coe_injective _ _ h := ext (congr_fun h)

/-- Zero vector-valued Schwartz function. -/
instance instZero : Zero (VectorSchwartz d E) where
  zero :=
    { deriv := fun _ _ ↦ 0
      continuous_deriv := fun _ ↦ continuous_const
      hasPartialDeriv := fun _ j x ↦ hasRealPartialDerivAt_const j 0 x
      decay := fun q _ k _ ↦ ⟨0, fun x ↦ by simp⟩ }

@[simp] theorem deriv_zero (α : Fin d → ℕ) (x : Fin d → ℝ) :
    (0 : VectorSchwartz d E).deriv α x = 0 := rfl

/-- Addition of vector-valued Schwartz functions. -/
instance instAdd [ContinuousAdd E] : Add (VectorSchwartz d E) where
  add f g :=
    { deriv := fun α x ↦ f.deriv α x + g.deriv α x
      continuous_deriv := fun α ↦ (f.continuous_deriv α).add (g.continuous_deriv α)
      hasPartialDeriv := fun α j x ↦ (f.hasPartialDeriv α j x).add (g.hasPartialDeriv α j x)
      decay := fun q hq k α ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay q hq k α
        obtain ⟨Cg, hCg⟩ := g.decay q hq k α
        refine ⟨Cf + Cg, fun x ↦ ?_⟩
        have hw : 0 ≤ (1 + ‖x‖) ^ k := by positivity
        calc (1 + ‖x‖) ^ k * q (f.deriv α x + g.deriv α x)
            ≤ (1 + ‖x‖) ^ k * (q (f.deriv α x) + q (g.deriv α x)) :=
              mul_le_mul_of_nonneg_left (map_add_le_add q _ _) hw
          _ = (1 + ‖x‖) ^ k * q (f.deriv α x) + (1 + ‖x‖) ^ k * q (g.deriv α x) := by ring
          _ ≤ Cf + Cg := add_le_add (hCf x) (hCg x) }

@[simp] theorem deriv_add [ContinuousAdd E] (f g : VectorSchwartz d E) (α : Fin d → ℕ)
    (x : Fin d → ℝ) : (f + g).deriv α x = f.deriv α x + g.deriv α x := rfl

/-- Negation of vector-valued Schwartz functions. -/
instance instNeg [ContinuousNeg E] : Neg (VectorSchwartz d E) where
  neg f :=
    { deriv := fun α x ↦ -f.deriv α x
      continuous_deriv := fun α ↦ (f.continuous_deriv α).neg
      hasPartialDeriv := fun α j x ↦ (f.hasPartialDeriv α j x).neg
      decay := fun q hq k α ↦ by
        obtain ⟨C, hC⟩ := f.decay q hq k α
        exact ⟨C, fun x ↦ by simpa [map_neg_eq_map] using hC x⟩ }

@[simp] theorem deriv_neg [ContinuousNeg E] (f : VectorSchwartz d E) (α : Fin d → ℕ)
    (x : Fin d → ℝ) : (-f).deriv α x = -f.deriv α x := rfl

/-- Subtraction of vector-valued Schwartz functions. -/
instance instSub [IsTopologicalAddGroup E] : Sub (VectorSchwartz d E) where
  sub f g :=
    { deriv := fun α x ↦ f.deriv α x - g.deriv α x
      continuous_deriv := fun α ↦ (f.continuous_deriv α).sub (g.continuous_deriv α)
      hasPartialDeriv := fun α j x ↦ by
        have h := (f.hasPartialDeriv α j x).add (g.hasPartialDeriv α j x).neg
        simpa [sub_eq_add_neg] using h
      decay := fun q hq k α ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay q hq k α
        obtain ⟨Cg, hCg⟩ := g.decay q hq k α
        refine ⟨Cf + Cg, fun x ↦ ?_⟩
        have hw : 0 ≤ (1 + ‖x‖) ^ k := by positivity
        calc (1 + ‖x‖) ^ k * q (f.deriv α x - g.deriv α x)
            ≤ (1 + ‖x‖) ^ k * (q (f.deriv α x) + q (g.deriv α x)) :=
              mul_le_mul_of_nonneg_left (map_sub_le_add q _ _) hw
          _ = (1 + ‖x‖) ^ k * q (f.deriv α x) + (1 + ‖x‖) ^ k * q (g.deriv α x) := by ring
          _ ≤ Cf + Cg := add_le_add (hCf x) (hCg x) }

@[simp] theorem deriv_sub [IsTopologicalAddGroup E] (f g : VectorSchwartz d E) (α : Fin d → ℕ)
    (x : Fin d → ℝ) : (f - g).deriv α x = f.deriv α x - g.deriv α x := rfl

/-- `ℂ`-scalar multiplication on vector-valued Schwartz functions. -/
instance instSMulComplex [SMulCommClass ℂ ℝ E] [ContinuousConstSMul ℂ E] :
    SMul ℂ (VectorSchwartz d E) where
  smul c f :=
    { deriv := fun α x ↦ c • f.deriv α x
      continuous_deriv := fun α ↦ (continuous_const_smul c).comp (f.continuous_deriv α)
      hasPartialDeriv := fun α j x ↦ (f.hasPartialDeriv α j x).const_smul c
      decay := fun q hq k α ↦ by
        obtain ⟨C, hC⟩ := f.decay q hq k α
        refine ⟨‖c‖ * C, fun x ↦ ?_⟩
        rw [map_smul_eq_mul, ← mul_assoc, mul_comm ((1 + ‖x‖) ^ k), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c) }

@[simp] theorem deriv_smul [SMulCommClass ℂ ℝ E] [ContinuousConstSMul ℂ E] (c : ℂ)
    (f : VectorSchwartz d E) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    (c • f).deriv α x = c • f.deriv α x := rfl

/-- `ℝ`-scalar multiplication on vector-valued Schwartz functions (compatible with `ℂ`-action). -/
instance instSMulReal [SMulCommClass ℂ ℝ E] [ContinuousConstSMul ℂ E] :
    SMul ℝ (VectorSchwartz d E) where
  smul r f := (r : ℂ) • f

@[simp] theorem deriv_smul_real [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E]
    [ContinuousConstSMul ℂ E] (r : ℝ) (f : VectorSchwartz d E) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    (r • f).deriv α x = r • f.deriv α x := by
  change (r : ℂ) • f.deriv α x = r • f.deriv α x
  exact algebraMap_smul ℂ r (f.deriv α x)

/-- `AddCommGroup` structure on `VectorSchwartz d E`. -/
instance instAddCommGroup [IsTopologicalAddGroup E] : AddCommGroup (VectorSchwartz d E) where
  add_assoc _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ zero_add _)
  add_zero _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ neg_add_cancel _)
  sub_eq_add_neg _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _)
  add_comm _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ add_comm _ _)

/-- `Module ℂ` structure on `VectorSchwartz d E`. -/
instance instModuleComplex [IsTopologicalAddGroup E] [SMulCommClass ℂ ℝ E]
    [ContinuousConstSMul ℂ E] : Module ℂ (VectorSchwartz d E) where
  one_smul _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ one_smul ℂ _)
  mul_smul _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ mul_smul _ _ _)
  smul_zero _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ smul_zero _)
  smul_add _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ smul_add _ _ _)
  add_smul _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ add_smul _ _ _)
  zero_smul _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ zero_smul ℂ _)

/-- `Module ℝ` structure on `VectorSchwartz d E`. -/
instance instModuleReal [IsTopologicalAddGroup E] [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E]
    [ContinuousConstSMul ℂ E] : Module ℝ (VectorSchwartz d E) where
  one_smul _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    rw [deriv_smul_real, one_smul])
  mul_smul _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    simp only [deriv_smul_real, mul_smul])
  smul_zero _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    rw [deriv_smul_real, deriv_zero, smul_zero])
  smul_add _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    simp only [deriv_smul_real, deriv_add, smul_add])
  add_smul _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    simp only [deriv_smul_real, deriv_add, add_smul])
  zero_smul _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    rw [deriv_smul_real, deriv_zero, zero_smul])

/-- Scalar tower `ℝ → ℂ → VectorSchwartz d E`. -/
instance instIsScalarTowerRealComplex [IsTopologicalAddGroup E] [IsScalarTower ℝ ℂ E]
    [SMulCommClass ℂ ℝ E] [ContinuousConstSMul ℂ E] :
    IsScalarTower ℝ ℂ (VectorSchwartz d E) where
  smul_assoc r c f := ext_deriv (funext fun α ↦ funext fun x ↦ by
    simp only [deriv_smul_real, deriv_smul, smul_assoc])

end Algebraic

/-! ### Canonical seminorms and locally convex topology on `VectorSchwartz d E` -/

/-- Index type for the canonical family of continuous seminorms on `VectorSchwartz d E`:
triples `(q, k, α)` consisting of a continuous `ℂ`-seminorm `q` on `E`, a polynomial weight
exponent `k : ℕ`, and a multi-index `α : Fin d → ℕ`. -/
abbrev SeminormIndex (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :=
  {q : Seminorm ℂ E // Continuous q} × ℕ × (Fin d → ℕ)

section SeminormFunAux

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [TopologicalSpace E]

/-- Weighted seminorm value `sSup { (1 + ‖x‖)^k * q (f.deriv α x) | x : Fin d → ℝ }`. -/
noncomputable def seminormFun (q : Seminorm ℂ E) (k : ℕ) (α : Fin d → ℕ)
    (f : VectorSchwartz d E) : ℝ :=
  sSup (Set.range fun x : Fin d → ℝ ↦ (1 + ‖x‖) ^ k * q (f.deriv α x))

theorem bddAbove_weighted (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
    (f : VectorSchwartz d E) :
    BddAbove (Set.range fun x : Fin d → ℝ ↦ (1 + ‖x‖) ^ k * q (f.deriv α x)) := by
  obtain ⟨C, hC⟩ := f.decay q hq k α
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

theorem seminormFun_nonneg (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
    (f : VectorSchwartz d E) : 0 ≤ seminormFun q k α f :=
  le_csSup_of_le (bddAbove_weighted q hq k α f) ⟨0, rfl⟩ (by positivity)

theorem le_seminormFun (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
    (f : VectorSchwartz d E) (x : Fin d → ℝ) :
    (1 + ‖x‖) ^ k * q (f.deriv α x) ≤ seminormFun q k α f :=
  le_csSup (bddAbove_weighted q hq k α f) ⟨x, rfl⟩

theorem seminormFun_le_iff (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
    (f : VectorSchwartz d E) {C : ℝ} :
    seminormFun q k α f ≤ C ↔ ∀ x : Fin d → ℝ, (1 + ‖x‖) ^ k * q (f.deriv α x) ≤ C := by
  refine ⟨fun h x ↦ (le_seminormFun q hq k α f x).trans h, fun h ↦ ?_⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

end SeminormFunAux

section SeminormsBasic

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [SMulCommClass ℂ ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]

/-- Canonical `ℂ`-seminorm `p_{q, k, α}(f) = sup_{x ∈ ℝᵈ} (1 + ‖x‖)^k * q (∂^α f(x))` on
`VectorSchwartz d E`. -/
noncomputable def seminorm (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ) :
    Seminorm ℂ (VectorSchwartz d E) :=
  Seminorm.ofSMulLE (seminormFun q k α)
    (by
      have h0 : seminormFun q k α 0 ≤ 0 :=
        (seminormFun_le_iff q hq k α 0).mpr fun x ↦ by simp
      exact le_antisymm h0 (seminormFun_nonneg q hq k α 0))
    (fun f g ↦ (seminormFun_le_iff q hq k α (f + g)).mpr fun x ↦ by
      have hw : 0 ≤ (1 + ‖x‖) ^ k := by positivity
      calc (1 + ‖x‖) ^ k * q (f.deriv α x + g.deriv α x)
          ≤ (1 + ‖x‖) ^ k * (q (f.deriv α x) + q (g.deriv α x)) :=
            mul_le_mul_of_nonneg_left (map_add_le_add q _ _) hw
        _ = (1 + ‖x‖) ^ k * q (f.deriv α x) + (1 + ‖x‖) ^ k * q (g.deriv α x) := by ring
        _ ≤ seminormFun q k α f + seminormFun q k α g :=
            add_le_add (le_seminormFun q hq k α f x) (le_seminormFun q hq k α g x))
    (fun c f ↦ (seminormFun_le_iff q hq k α (c • f)).mpr fun x ↦ by
      rw [deriv_smul, map_smul_eq_mul, ← mul_assoc, mul_comm ((1 + ‖x‖) ^ k), mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_seminormFun q hq k α f x) (norm_nonneg c))

/-- Evaluation of `VectorSchwartz.seminorm`. -/
@[simp] theorem seminorm_apply (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
    (f : VectorSchwartz d E) :
    seminorm q hq k α f = seminormFun q k α f := rfl

/-- Pointwise bound from `VectorSchwartz.seminorm`. -/
theorem le_seminorm (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
    (f : VectorSchwartz d E) (x : Fin d → ℝ) :
    (1 + ‖x‖) ^ k * q (f.deriv α x) ≤ seminorm q hq k α f :=
  le_seminormFun q hq k α f x

/-- Upper bound characterization for `VectorSchwartz.seminorm`. -/
theorem seminorm_le_iff (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
    (f : VectorSchwartz d E) {C : ℝ} :
    seminorm q hq k α f ≤ C ↔ ∀ x : Fin d → ℝ, (1 + ‖x‖) ^ k * q (f.deriv α x) ≤ C :=
  seminormFun_le_iff q hq k α f

/-- Unweighted seminorm bound `q (f.deriv α x) ≤ seminorm q hq k α f`. -/
theorem seminorm_deriv_le (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
    (f : VectorSchwartz d E) (x : Fin d → ℝ) :
    q (f.deriv α x) ≤ seminorm q hq k α f := by
  have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
  calc q (f.deriv α x) = 1 * q (f.deriv α x) := (one_mul _).symm
    _ ≤ (1 + ‖x‖) ^ k * q (f.deriv α x) := mul_le_mul_of_nonneg_right h1 (apply_nonneg q _)
    _ ≤ seminorm q hq k α f := le_seminorm q hq k α f x

end SeminormsBasic

/-- Full canonical seminorm family on `VectorSchwartz d E`. -/
noncomputable def seminormFamily (d : ℕ) (E : Type*)
    [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [SMulCommClass ℂ ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul ℂ E] :
    SeminormFamily ℂ (VectorSchwartz d E) (SeminormIndex d E) :=
  fun i ↦ seminorm i.1.1 i.1.2 i.2.1 i.2.2

section SeminormsTopology

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [SMulCommClass ℂ ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]

/-- Indexing lemma for `VectorSchwartz.seminormFamily`. -/
@[simp] theorem seminormFamily_apply (i : SeminormIndex d E) :
    seminormFamily d E i = seminorm i.1.1 i.1.2 i.2.1 i.2.2 := rfl

/-- Canonical topological space structure on `VectorSchwartz d E`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (VectorSchwartz d E) :=
  (seminormFamily d E).moduleFilterBasis.topology

/-- `VectorSchwartz d E` carries `WithSeminorms (seminormFamily d E)`. -/
theorem withSeminorms : WithSeminorms (seminormFamily d E) := ⟨rfl⟩

/-- `VectorSchwartz d E` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup : IsTopologicalAddGroup (VectorSchwartz d E) :=
  withSeminorms.isTopologicalAddGroup

/-- Canonical uniform space structure on `VectorSchwartz d E`. -/
noncomputable instance instUniformSpace : UniformSpace (VectorSchwartz d E) :=
  IsTopologicalAddGroup.rightUniformSpace (VectorSchwartz d E)

/-- `VectorSchwartz d E` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (VectorSchwartz d E) :=
  isUniformAddGroup_of_addCommGroup

/-- `VectorSchwartz d E` has continuous `ℂ`-scalar multiplication. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (VectorSchwartz d E) :=
  withSeminorms.continuousSMul

/-- `VectorSchwartz d E` is polynormable over `ℂ`. -/
instance instPolynormableSpace : PolynormableSpace ℂ (VectorSchwartz d E) :=
  withSeminorms.toPolynormableSpace

/-- `VectorSchwartz d E` is a real locally convex topological vector space. -/
instance instLocallyConvexSpace [IsScalarTower ℝ ℂ E] :
    LocallyConvexSpace ℝ (VectorSchwartz d E) :=
  withSeminorms.toLocallyConvexSpace

/-- `VectorSchwartz d E` is Hausdorff whenever `E` is Hausdorff and polynormable. -/
instance instT2Space [PolynormableSpace ℂ E] [T2Space E] : T2Space (VectorSchwartz d E) := by
  rw [t2Space_iff_disjoint_nhds]
  intro f g hne
  have hex : ∃ α x, f.deriv α x ≠ g.deriv α x := by
    by_contra hall
    push Not at hall
    exact hne (ext_deriv (funext fun α ↦ funext fun x ↦ hall α x))
  obtain ⟨α, x, hfx⟩ := hex
  have hE_ws := PolynormableSpace.withSeminorms ℂ E
  have hsep : ∃ (q : Seminorm ℂ E) (hq : Continuous q), 0 < q (f.deriv α x - g.deriv α x) := by
    by_contra hall
    push Not at hall
    have hsub0 : f.deriv α x - g.deriv α x = 0 := by
      have htend : Tendsto (fun _ : ℕ ↦ f.deriv α x - g.deriv α x) atTop (𝓝 (0 : E)) := by
        rw [hE_ws.tendsto_nhds _ _]
        rintro ⟨q, hq⟩ ε hε
        refine Eventually.of_forall fun _ ↦ ?_
        have hle : q (f.deriv α x - g.deriv α x) ≤ 0 := hall q hq
        simpa using hle.trans_lt hε
      exact tendsto_nhds_unique tendsto_const_nhds htend
    exact hfx (sub_eq_zero.mp hsub0)
  obtain ⟨q, hq, hq_pos⟩ := hsep
  let r : ℝ := q (f.deriv α x - g.deriv α x) / 2
  have hr : 0 < r := half_pos hq_pos
  let p := seminorm q hq 0 α
  have hp_cont : Continuous p := withSeminorms.continuous_seminorm (⟨q, hq⟩, 0, α)
  refine Filter.disjoint_iff.mpr ⟨{h | p (h - f) < r}, ?_, {h | p (h - g) < r}, ?_, ?_⟩
  · exact (hp_cont.comp (continuous_sub_right f)).tendsto f
      (by simpa [sub_self] using Iio_mem_nhds hr)
  · exact (hp_cont.comp (continuous_sub_right g)).tendsto g
      (by simpa [sub_self] using Iio_mem_nhds hr)
  · rw [Set.disjoint_iff]
    rintro h ⟨hf_lt, hg_lt⟩
    change p (h - f) < r at hf_lt
    change p (h - g) < r at hg_lt
    have htri : q (f.deriv α x - g.deriv α x) ≤ p (f - g) := seminorm_deriv_le q hq 0 α (f - g) x
    have hfg : p (f - g) ≤ p (h - f) + p (h - g) := by
      have hrew : f - g = -(h - f) + (h - g) := by abel
      rw [hrew]
      exact (map_add_le_add p _ _).trans (by rw [map_neg_eq_map])
    have : q (f.deriv α x - g.deriv α x) < 2 * r := by linarith
    dsimp only [r] at this
    linarith

/-- Any generating seminorm family `p : ι → Seminorm ℂ E` on `E` induces a generating seminorm
family `(i, k, α) ↦ seminorm (p i) (hp.continuous_seminorm i) k α` on `VectorSchwartz d E`. -/
theorem withSeminorms_of_withSeminorms {ι : Type*} {p : SeminormFamily ℂ E ι}
    (hp : WithSeminorms p) :
    WithSeminorms (fun j : ι × ℕ × (Fin d → ℕ) ↦
      seminorm (p j.1) (hp.continuous_seminorm j.1) j.2.1 j.2.2) := by
  classical
  refine withSeminorms.congr ?_ ?_
  · rintro ⟨i, k, α⟩
    refine ⟨{(⟨p i, hp.continuous_seminorm i⟩, k, α)}, 1, ?_⟩
    simp [seminormFamily]
  · rintro ⟨⟨q, hq⟩, k, α⟩
    obtain ⟨s, C, _, hs⟩ := Seminorm.bound_of_continuous hp q hq
    refine ⟨s.image (fun i ↦ (i, k, α)), C, Seminorm.le_def.mpr fun f ↦ ?_⟩
    change seminormFun q k α f ≤ _
    rw [seminormFun_le_iff q hq k α f]
    intro x
    have hqx : q (f.deriv α x) ≤ (C : ℝ) * (s.sup p) (f.deriv α x) := hs (f.deriv α x)
    have hw_pos : 0 < (1 + ‖x‖) ^ k := by positivity
    have hsup : (s.sup p) (f.deriv α x) ≤
        (s.image (fun i ↦ (i, k, α))).sup
          (fun j : ι × ℕ × (Fin d → ℕ) ↦
            seminorm (p j.1) (hp.continuous_seminorm j.1) j.2.1 j.2.2) f /
          (1 + ‖x‖) ^ k := by
      refine Seminorm.finset_sup_apply_le (div_nonneg (apply_nonneg _ _) hw_pos.le) fun i₀ hi₀ ↦ ?_
      rw [le_div_iff₀ hw_pos, mul_comm]
      have hmem : (i₀, k, α) ∈ s.image (fun i ↦ (i, k, α)) :=
        Finset.mem_image_of_mem (fun i ↦ (i, k, α)) hi₀
      have hle_sup := Finset.le_sup
        (f := fun j : ι × ℕ × (Fin d → ℕ) ↦
          seminorm (p j.1) (hp.continuous_seminorm j.1) j.2.1 j.2.2) hmem
      exact (le_seminorm (p i₀) (hp.continuous_seminorm i₀) k α f x).trans
        (Seminorm.le_def.mp hle_sup f)
    calc (1 + ‖x‖) ^ k * q (f.deriv α x)
        ≤ (1 + ‖x‖) ^ k * ((C : ℝ) * (s.sup p) (f.deriv α x)) :=
          mul_le_mul_of_nonneg_left hqx hw_pos.le
      _ ≤ (1 + ‖x‖) ^ k * ((C : ℝ) *
            ((s.image (fun i ↦ (i, k, α))).sup
              (fun j : ι × ℕ × (Fin d → ℕ) ↦
                seminorm (p j.1) (hp.continuous_seminorm j.1) j.2.1 j.2.2) f /
              (1 + ‖x‖) ^ k)) := by
          gcongr
      _ = (C : ℝ) * (s.image (fun i ↦ (i, k, α))).sup
            (fun j : ι × ℕ × (Fin d → ℕ) ↦
              seminorm (p j.1) (hp.continuous_seminorm j.1) j.2.1 j.2.2) f := by
          field_simp [hw_pos.ne']

/-- **Partial differentiation is a continuous `ℂ`-linear operator** on `VectorSchwartz d E`. -/
noncomputable def partialDerivCLM (j : Fin d) :
    VectorSchwartz d E →L[ℂ] VectorSchwartz d E :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦
        { deriv := fun α ↦ f.deriv (α + Pi.single j 1)
          continuous_deriv := fun α ↦ f.continuous_deriv (α + Pi.single j 1)
          hasPartialDeriv := fun α i x ↦ by
            have h := f.hasPartialDeriv (α + Pi.single j 1) i x
            have hcomm : α + Pi.single j 1 + Pi.single i 1 = α + Pi.single i 1 + Pi.single j 1 := by
              abel
            rwa [hcomm] at h
          decay := fun q hq k α ↦ f.decay q hq k (α + Pi.single j 1) }
      map_add' := fun _ _ ↦ ext_deriv rfl
      map_smul' := fun _ _ ↦ ext_deriv rfl }
    (WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _ fun ⟨⟨q, hq⟩, k, α⟩ ↦ by
      refine ⟨{(⟨q, hq⟩, k, α + Pi.single j 1)}, 1, Seminorm.le_def.mpr fun f ↦ ?_⟩
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, seminormFamily,
        seminorm_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact le_rfl)

/-- Evaluation of `VectorSchwartz.partialDerivCLM`. -/
@[simp] theorem partialDerivCLM_deriv (j : Fin d) (f : VectorSchwartz d E) (α : Fin d → ℕ)
    (x : Fin d → ℝ) : (partialDerivCLM j f).deriv α x = f.deriv (α + Pi.single j 1) x := rfl

end SeminormsTopology

/-! ### Completeness and Fréchet structure of `VectorSchwartz d E` (Theorem C.5.1.30(2)–(3)) -/

section Completeness

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Completeness of `VectorSchwartz d E`** (Theorem C.5.1.30(2)):
if `E` is a complete Hausdorff locally convex `ℂ`-vector space, then `VectorSchwartz d E` is
complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (VectorSchwartz d E) := by
  have : LocallyConvexSpace ℂ E := LocallyConvexSpace.of_real
  have : PolynormableSpace ℂ E := LocallyConvexSpace.toPolynormableSpace
  have hE_ws := PolynormableSpace.withSeminorms ℂ E
  refine ⟨fun {l} hl ↦ ?_⟩
  have : l.NeBot := hl.1
  have hcauchy_pt : ∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      Cauchy (l.map fun f : VectorSchwartz d E ↦ f.deriv α x) := by
    intro α x
    let ev : VectorSchwartz d E →ₗ[ℂ] E :=
      { toFun := fun f ↦ f.deriv α x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcont : Continuous ev :=
      WithSeminorms.continuous_of_isBounded withSeminorms hE_ws ev fun ⟨q, hq⟩ ↦ by
        refine ⟨{(⟨q, hq⟩, 0, α)}, 1, Seminorm.le_def.mpr fun f ↦ ?_⟩
        simpa [ev, seminormFamily] using seminorm_deriv_le q hq 0 α f x
    exact hl.map (uniformContinuous_of_continuousAt_zero ev.toAddMonoidHom hcont.continuousAt)
  choose g hg_lim using fun α x ↦ CompleteSpace.complete (hcauchy_pt α x)
  have hweighted_cauchy : ∀ (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
      {ε : ℝ} (_ : 0 < ε),
      ∃ s ∈ l, ∀ f ∈ s, ∀ f' ∈ s, seminorm q hq k α (f - f') < ε := by
    intro q hq k α ε hε
    have hU : {p : VectorSchwartz d E × VectorSchwartz d E |
        seminorm q hq k α (p.2 - p.1) < ε} ∈ uniformity (VectorSchwartz d E) := by
      rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap]
      refine ⟨(seminorm q hq k α).ball 0 ε, ?_, fun _ hp ↦ by
        rwa [Set.mem_preimage, Seminorm.mem_ball_zero] at hp⟩
      have hmem := withSeminorms.hasBasis_zero_ball.mem_of_mem
        (i := ({(⟨q, hq⟩, k, α)}, ε)) hε
      simpa [seminormFamily, Finset.sup_singleton] using hmem
    obtain ⟨s, hs, hsub⟩ := (cauchy_iff.mp hl).2 _ hU
    exact ⟨s, hs, fun f hf f' hf' ↦ hsub (mk_mem_prod hf' hf)⟩
  have hweighted_lim : ∀ (q : Seminorm ℂ E) (hq : Continuous q) (k : ℕ) (α : Fin d → ℕ)
      {ε : ℝ} (_ : 0 < ε),
      ∀ᶠ f in l, ∀ x : Fin d → ℝ, (1 + ‖x‖) ^ k * q (f.deriv α x - g α x) ≤ ε := by
    intro q hq k α ε hε
    obtain ⟨s, hs, hss⟩ := hweighted_cauchy q hq k α hε
    filter_upwards [hs] with f hf x
    have htend : Tendsto (fun f' : VectorSchwartz d E ↦
        (1 + ‖x‖) ^ k * q (f.deriv α x - f'.deriv α x)) l
        (𝓝 ((1 + ‖x‖) ^ k * q (f.deriv α x - g α x))) :=
      tendsto_const_nhds.mul ((hq.tendsto _).comp (tendsto_const_nhds.sub (hg_lim α x)))
    refine le_of_tendsto htend ?_
    filter_upwards [hs] with f' hf'
    have hle := le_seminorm q hq k α (f - f') x
    exact hle.trans (hss f hf f' hf').le
  have hunif : ∀ α : Fin d → ℕ,
      TendstoUniformly (fun f : VectorSchwartz d E ↦ f.deriv α) (g α) l := by
    intro α U hU
    rw [uniformity_eq_comap_nhds_zero E, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨⟨S, r⟩, hr, hSr⟩ := hE_ws.hasBasis_zero_ball.mem_iff.mp hV
    have hEv : ∀ q ∈ S, ∀ᶠ f in l, ∀ x : Fin d → ℝ, q.1 (f.deriv α x - g α x) ≤ r / 2 := by
      intro q _
      filter_upwards [hweighted_lim q.1 q.2 0 α (half_pos hr)] with f hf x
      simpa using hf x
    have hAll : ∀ᶠ f in l, ∀ q ∈ S, ∀ x : Fin d → ℝ, q.1 (f.deriv α x - g α x) ≤ r / 2 :=
      (Filter.eventually_all_finset S).mpr hEv
    filter_upwards [hAll] with f hf x
    apply hVU
    apply hSr
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun q hq ↦ ?_
    exact lt_of_le_of_lt (hf q hq x) (half_lt_self hr)
  have hg_cont : ∀ α : Fin d → ℕ, Continuous (g α) := fun α ↦
    (hunif α).continuous (Filter.Frequently.of_forall fun f : VectorSchwartz d E ↦
      f.continuous_deriv α)
  have hg_deriv : ∀ (α : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ),
      HasRealPartialDerivAt j (g α) (g (α + Pi.single j 1) x) x := fun α j x ↦
    hasRealPartialDerivAt_of_tendstoUniformly
      (fun f y ↦ f.hasPartialDeriv α j y)
      (fun f ↦ f.continuous_deriv (α + Pi.single j 1))
      (fun y ↦ hg_lim α y)
      (hunif (α + Pi.single j 1))
      (hg_cont (α + Pi.single j 1)) x
  have hg_decay : ∀ (q : Seminorm ℂ E), Continuous q → ∀ (k : ℕ) (α : Fin d → ℕ),
      ∃ C : ℝ, ∀ x : Fin d → ℝ, (1 + ‖x‖) ^ k * q (g α x) ≤ C := by
    intro q hq k α
    obtain ⟨f₀, hf₀⟩ := (hweighted_lim q hq k α one_pos).exists
    obtain ⟨C₀, hC₀⟩ := f₀.decay q hq k α
    refine ⟨C₀ + 1, fun x ↦ ?_⟩
    have hw : 0 ≤ (1 + ‖x‖) ^ k := by positivity
    have htri : q (g α x) ≤ q (f₀.deriv α x) + q (f₀.deriv α x - g α x) := by
      have hsub : g α x = f₀.deriv α x - (f₀.deriv α x - g α x) := by abel
      conv_lhs => rw [hsub]
      exact map_sub_le_add q _ _
    calc (1 + ‖x‖) ^ k * q (g α x)
        ≤ (1 + ‖x‖) ^ k * (q (f₀.deriv α x) + q (f₀.deriv α x - g α x)) :=
          mul_le_mul_of_nonneg_left htri hw
      _ = (1 + ‖x‖) ^ k * q (f₀.deriv α x) + (1 + ‖x‖) ^ k * q (f₀.deriv α x - g α x) := by ring
      _ ≤ C₀ + 1 := add_le_add (hC₀ x) (hf₀ x)
  let f_lim : VectorSchwartz d E :=
    { deriv := g
      continuous_deriv := hg_cont
      hasPartialDeriv := hg_deriv
      decay := hg_decay }
  refine ⟨f_lim, ?_⟩
  change Tendsto id l (𝓝 f_lim)
  rw [withSeminorms.tendsto_nhds _ _]
  rintro ⟨⟨q, hq⟩, k, α⟩ ε hε
  filter_upwards [hweighted_lim q hq k α (half_pos hε)] with f hf
  have hle : seminorm q hq k α (f - f_lim) ≤ ε / 2 :=
    (seminorm_le_iff q hq k α (f - f_lim)).mpr hf
  exact lt_of_le_of_lt hle (half_lt_self hε)

end Completeness

section Frechet

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [T2Space E]

/-- **Fréchet structure of `VectorSchwartz d E`** (Theorem C.5.1.30(3)):
if `E` is a Fréchet space over `ℂ`, then `VectorSchwartz d E` is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace [hE : IsFrechetSpace ℂ E] :
    IsFrechetSpace ℂ (VectorSchwartz d E) := by
  have : CompleteSpace E := hE.completeSpace
  have : LocallyConvexSpace ℝ E := hE.locallyConvexSpace
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : PolynormableSpace ℂ E := hE.polynormableSpace
  obtain ⟨p, _, hp_ws⟩ := hE.exists_monotone_nat
  have hws_cnt := withSeminorms_of_withSeminorms (d := d) hp_ws
  exact IsFrechetSpace.of_withSeminorms hws_cnt

end Frechet

end VectorSchwartz

end VectorSchwartzSpace

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete Fréchet witness for `VectorSchwartz 2 ℂ`. -/
theorem vectorSchwartz_frechet_witness : IsFrechetSpace ℂ (VectorSchwartz 2 ℂ) := by
  have : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  exact VectorSchwartz.isFrechetSpace

end Witnesses

end LocallyConvex
