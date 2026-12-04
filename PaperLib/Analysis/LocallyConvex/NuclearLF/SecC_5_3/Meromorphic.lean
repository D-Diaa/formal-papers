module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.Holomorphic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Order
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Meromorphic Functions Valued in Quasi-Complete Locally Convex Spaces

Let `E` be a quasi-complete Hausdorff locally convex complex topological vector space and
`Ω ⊆ ℂ` be open. This module develops the foundational theory of `E`-valued meromorphic
functions on `Ω`: local meromorphy, canonical Laurent coefficients, the complex vector space
`LocallyConvex.MeromorphicLCS` of codiscrete meromorphic germs, meromorphic orders and poles,
and contour/circle integral representations of Laurent coefficients.

## Main definitions

* `LocallyConvex.IsMeromorphicAtLCS`: local meromorphy at `ξ₀ : ℂ`, meaning there exist `N : ℕ`
  and `g : ℂ → E` holomorphic on an open neighborhood of `ξ₀` such that
  `(z - ξ₀) ^ N • f z = g z` on `𝓝[≠] ξ₀`.
* `LocallyConvex.lcsLaurentCoeff`: the `k`-th Laurent coefficient `a_k(f, ξ₀) ∈ E` for `k : ℤ`.
* `LocallyConvex.lcsMeromorphicOrderAt`: the meromorphic order `ord_{ξ₀}(f) : WithTop ℤ`.
* `LocallyConvex.IsPoleAtLCS` / `LocallyConvex.IsPoleOfOrderAtLCS`: poles and pole orders.
* `LocallyConvex.IsMeromorphicOnLCS` / `LocallyConvex.IsMeromorphicPairOn`: global meromorphy
  on `Ω` and meromorphic pairs `(f, D)` with closed discrete singular locus `D ⊆ Ω`.
* `LocallyConvex.MeromorphicLCS`: the `ℂ`-submodule of `Filter.Germ (Filter.codiscreteWithin Ω) E`
  of meromorphic `E`-valued functions on `Ω`.

## Main results

* `LocallyConvex.lcsLaurentCoeff_eq_of_presentation`, `LocallyConvex.lcsLaurentCoeff_add`,
  `LocallyConvex.lcsLaurentCoeff_const_smul`, `LocallyConvex.map_lcsLaurentCoeff`,
  `LocallyConvex.map_lcsLaurentCoeff_eq_residue`.
* `LocallyConvex.lcsMeromorphicOrderAt_eq_top_iff`,
  `LocallyConvex.lcsMeromorphicOrderAt_eq_coe_iff`,
  `LocallyConvex.exists_differentiableOn_pow_smul_of_neg_le_order`.
* `LocallyConvex.isMeromorphicOnLCS_iff_exists_pair`: equivalence of pointwise meromorphy and
  meromorphic pairs `(f, D)` with discrete singular locus `D`.
* `LocallyConvex.lcsLaurentCoeff_eq_two_pi_I_inv_smul_lcsContourIntegral` and
  `LocallyConvex.lcsLaurentCoeff_eq_two_pi_I_inv_smul_lcsCircleIntegral`: contour and circle
  integral representations of Laurent coefficients in `E`.
-/

public noncomputable section

open Filter Set Topology

namespace LocallyConvex

section LocalMeromorphic

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A function `f : ℂ → E` into a topological complex vector space is **meromorphic at `ξ₀ : ℂ`**
if there exists `N : ℕ` and a function `g : ℂ → E` holomorphic on an open neighborhood of `ξ₀`
such that `(z - ξ₀) ^ N • f z = g z` on a punctured neighborhood of `ξ₀`. -/
def IsMeromorphicAtLCS (f : ℂ → E) (ξ₀ : ℂ) : Prop :=
  ∃ (N : ℕ) (g : ℂ → E),
    (∃ U, IsOpen U ∧ ξ₀ ∈ U ∧ DifferentiableOn ℂ g U) ∧
    (fun z ↦ (z - ξ₀) ^ N • f z) =ᶠ[𝓝[≠] ξ₀] g

/-- Definitional characterization of `IsMeromorphicAtLCS`. -/
theorem isMeromorphicAtLCS_iff {f : ℂ → E} {ξ₀ : ℂ} :
    IsMeromorphicAtLCS f ξ₀ ↔
      ∃ (N : ℕ) (g : ℂ → E),
        (∃ U, IsOpen U ∧ ξ₀ ∈ U ∧ DifferentiableOn ℂ g U) ∧
        (fun z ↦ (z - ξ₀) ^ N • f z) =ᶠ[𝓝[≠] ξ₀] g :=
  Iff.rfl

/-- Local meromorphy depends only on the germ on a punctured neighborhood `𝓝[≠] ξ₀`. -/
theorem IsMeromorphicAtLCS.congr_nhdsNE {f₁ f₂ : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f₁ ξ₀) (h : f₁ =ᶠ[𝓝[≠] ξ₀] f₂) :
    IsMeromorphicAtLCS f₂ ξ₀ := by
  obtain ⟨N, g, hg, heq⟩ := hf
  refine ⟨N, g, hg, ?_⟩
  filter_upwards [heq, h] with z hz₁ hz₂
  rw [← hz₂, hz₁]

/-- A function holomorphic on an open neighborhood of `ξ₀` is meromorphic at `ξ₀`. -/
theorem isMeromorphicAtLCS_of_differentiableOn {f : ℂ → E} {Ω : Set ℂ} {ξ₀ : ℂ}
    (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω) (hf : DifferentiableOn ℂ f Ω) :
    IsMeromorphicAtLCS f ξ₀ :=
  ⟨0, f, ⟨Ω, hΩ, hξ₀, hf⟩, Filter.Eventually.of_forall fun z ↦ by simp⟩

/-- Every constant function `ℂ → E` is meromorphic at every `ξ₀ : ℂ`. -/
theorem isMeromorphicAtLCS_const (v : E) (ξ₀ : ℂ) :
    IsMeromorphicAtLCS (fun _ ↦ v) ξ₀ :=
  isMeromorphicAtLCS_of_differentiableOn isOpen_univ (Set.mem_univ ξ₀)
    (differentiableOn_const v)

/-- Local meromorphy is preserved by composition with continuous `ℂ`-linear maps. -/
theorem IsMeromorphicAtLCS.comp_clm [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] {f : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f ξ₀) (T : E →L[ℂ] F) :
    IsMeromorphicAtLCS (fun z ↦ T (f z)) ξ₀ := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
  refine ⟨N, fun z ↦ T (g z),
    ⟨U, hU, hξ₀, differentiableOn_clm_comp_of_isOpen T hU hg⟩, ?_⟩
  filter_upwards [heq] with z hz
  rw [← map_smul, hz]

/-- Pairing a locally meromorphic `E`-valued function with any `ℓ : StrongDual ℂ E` yields a
classical scalar meromorphic function in Mathlib's `MeromorphicAt` sense. -/
theorem IsMeromorphicAtLCS.meromorphicAt_strongDual [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {f : ℂ → E} {ξ₀ : ℂ} (hf : IsMeromorphicAtLCS f ξ₀) (ℓ : StrongDual ℂ E) :
    MeromorphicAt (fun z ↦ ℓ (f z)) ξ₀ := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
  have hℓg : AnalyticAt ℂ (fun z ↦ ℓ (g z)) ξ₀ :=
    (differentiableOn_clm_comp_of_isOpen ℓ hU hg).analyticAt (hU.mem_nhds hξ₀)
  rw [MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt]
  refine ⟨-(N : ℤ), fun z ↦ ℓ (g z), hℓg, ?_⟩
  filter_upwards [heq, self_mem_nhdsWithin] with z hz hne
  have hpow : (z - ξ₀) ^ N ≠ 0 := pow_ne_zero N (sub_ne_zero.2 hne)
  have hℓz : (z - ξ₀) ^ N * ℓ (f z) = ℓ (g z) := by
    simpa [map_smul, smul_eq_mul] using congrArg ℓ hz
  calc
    ℓ (f z) = (z - ξ₀) ^ (-(N : ℤ)) * ((z - ξ₀) ^ N * ℓ (f z)) := by
      rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ hpow, one_mul]
    _ = (z - ξ₀) ^ (-(N : ℤ)) • ℓ (g z) := by
      rw [hℓz, smul_eq_mul]

/-- The `k`-th **Laurent coefficient** `a_k(f, ξ₀) ∈ E` (`k : ℤ`) of a function `f : ℂ → E`
at `ξ₀ : ℂ`. If `f` is locally meromorphic at `ξ₀` with `(z - ξ₀) ^ N • f z = g z` near `ξ₀`
and `g` holomorphic at `ξ₀`, this equals `((k + N)!)⁻¹ • deriv^[k + N] g ξ₀` when `k + N ≥ 0`
and `0` when `k + N < 0` (and defaults to `0` when `f` is not meromorphic at `ξ₀`). -/
def lcsLaurentCoeff (f : ℂ → E) (ξ₀ : ℂ) (k : ℤ) : E :=
  by
    classical
    exact if hf : IsMeromorphicAtLCS f ξ₀ then
      let N := hf.choose
      let g := hf.choose_spec.choose
      if 0 ≤ k + (N : ℤ) then
        (((k + N).toNat.factorial : ℂ)⁻¹ • deriv^[(k + N).toNat] g ξ₀)
      else 0
    else 0

/-- If `f` is not meromorphic at `ξ₀`, its Laurent coefficients vanish by convention. -/
theorem lcsLaurentCoeff_of_not_meromorphic {f : ℂ → E} {ξ₀ : ℂ}
    (h : ¬ IsMeromorphicAtLCS f ξ₀) (k : ℤ) :
    lcsLaurentCoeff f ξ₀ k = 0 := by
  classical
  simp [lcsLaurentCoeff, h]

/-- A function `f : ℂ → E` is **meromorphic on `Ω ⊆ ℂ`** if it is locally meromorphic at every
point of `Ω`. -/
def IsMeromorphicOnLCS (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ ξ₀ ∈ Ω, IsMeromorphicAtLCS f ξ₀

/-- Definitional characterization of `IsMeromorphicOnLCS`. -/
theorem isMeromorphicOnLCS_iff {f : ℂ → E} {Ω : Set ℂ} :
    IsMeromorphicOnLCS f Ω ↔ ∀ ξ₀ ∈ Ω, IsMeromorphicAtLCS f ξ₀ :=
  Iff.rfl

/-- A **meromorphic pair `(f, D)` on `Ω`** consists of a subset `D ⊆ Ω` that is closed discrete
in `Ω` (`Dᶜ ∈ Filter.codiscreteWithin Ω`), with `f` holomorphic on `Ω \ D` and locally
meromorphic at every point of `D`. -/
def IsMeromorphicPairOn (f : ℂ → E) (D Ω : Set ℂ) : Prop :=
  D ⊆ Ω ∧ Dᶜ ∈ Filter.codiscreteWithin Ω ∧ DifferentiableOn ℂ f (Ω \ D) ∧
    ∀ ξ₀ ∈ D, IsMeromorphicAtLCS f ξ₀

/-- If `(f, D)` is a meromorphic pair on `Ω`, then `D` is discrete as a subset of `ℂ`. -/
theorem IsMeromorphicPairOn.isDiscrete {f : ℂ → E} {D Ω : Set ℂ}
    (h : IsMeromorphicPairOn f D Ω) : IsDiscrete D := by
  have hd := isDiscrete_of_codiscreteWithin h.2.1
  rwa [Set.inter_eq_left.2 h.1] at hd

/-- On an open set `Ω ⊆ ℂ`, `IsMeromorphicOnLCS` is invariant under codiscrete equivalence. -/
theorem IsMeromorphicOnLCS.congr_codiscreteWithin {f₁ f₂ : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf₁ : IsMeromorphicOnLCS f₁ Ω) (h : f₁ =ᶠ[Filter.codiscreteWithin Ω] f₂) :
    IsMeromorphicOnLCS f₂ Ω := by
  intro ξ₀ hξ₀
  have h1 : {x | f₁ x = f₂ x} ∪ Ωᶜ ∈ 𝓝[≠] ξ₀ :=
    (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h) ξ₀ hξ₀
  have h2 : Ω ∈ 𝓝[≠] ξ₀ := nhdsWithin_le_nhds (hΩ.mem_nhds hξ₀)
  have hne : f₁ =ᶠ[𝓝[≠] ξ₀] f₂ := by
    filter_upwards [h1, h2] with z hz₁ hz₂
    exact hz₁.resolve_right (not_not.2 hz₂)
  exact (hf₁ ξ₀ hξ₀).congr_nhdsNE hne

/-- Composition of a meromorphic function on `Ω` with a continuous `ℂ`-linear map is meromorphic
on `Ω`. -/
theorem IsMeromorphicOnLCS.comp_clm [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] {f : ℂ → E} {Ω : Set ℂ}
    (hf : IsMeromorphicOnLCS f Ω) (T : E →L[ℂ] F) :
    IsMeromorphicOnLCS (fun z ↦ T (f z)) Ω :=
  fun ξ₀ hξ₀ ↦ (hf ξ₀ hξ₀).comp_clm T

end LocalMeromorphic

section Meromorphic

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-! ### Algebraic closure and punctured-ball holomorphy -/

/-- Sum of two locally meromorphic functions is locally meromorphic. -/
theorem IsMeromorphicAtLCS.add [QuasiCompleteSpace ℂ E] {f₁ f₂ : ℂ → E} {ξ₀ : ℂ}
    (hf₁ : IsMeromorphicAtLCS f₁ ξ₀) (hf₂ : IsMeromorphicAtLCS f₂ ξ₀) :
    IsMeromorphicAtLCS (fun z ↦ f₁ z + f₂ z) ξ₀ := by
  obtain ⟨N₁, g₁, ⟨U₁, hU₁, hξ₁, hg₁⟩, heq₁⟩ := hf₁
  obtain ⟨N₂, g₂, ⟨U₂, hU₂, hξ₂, hg₂⟩, heq₂⟩ := hf₂
  let N : ℕ := max N₁ N₂
  let U : Set ℂ := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hξU : ξ₀ ∈ U := ⟨hξ₁, hξ₂⟩
  let g : ℂ → E := fun z ↦
    (z - ξ₀) ^ (N - N₁) • g₁ z + (z - ξ₀) ^ (N - N₂) • g₂ z
  have hg : DifferentiableOn ℂ g U := by
    refine differentiableOn_add_tvs hU ?_ ?_
    · exact differentiableOn_smul_tvs hU
        ((differentiableOn_id.sub (differentiableOn_const ξ₀)).pow _)
        (hg₁.mono inter_subset_left)
    · exact differentiableOn_smul_tvs hU
        ((differentiableOn_id.sub (differentiableOn_const ξ₀)).pow _)
        (hg₂.mono inter_subset_right)
  refine ⟨N, g, ⟨U, hU, hξU, hg⟩, ?_⟩
  filter_upwards [heq₁, heq₂] with z hz₁ hz₂
  have h1 : (N - N₁) + N₁ = N := Nat.sub_add_cancel (le_max_left N₁ N₂)
  have h2 : (N - N₂) + N₂ = N := Nat.sub_add_cancel (le_max_right N₁ N₂)
  simp only [g, smul_add, ← hz₁, ← hz₂, smul_smul, ← pow_add, h1, h2]

/-- Constant scalar multiple of a locally meromorphic function is locally meromorphic. -/
theorem IsMeromorphicAtLCS.const_smul [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (c : ℂ) (hf : IsMeromorphicAtLCS f ξ₀) :
    IsMeromorphicAtLCS (fun z ↦ c • f z) ξ₀ := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
  refine ⟨N, fun z ↦ c • g z, ⟨U, hU, hξ₀, differentiableOn_const_smul_tvs hU c hg⟩, ?_⟩
  filter_upwards [heq] with z hz
  rw [smul_comm, hz]

/-- Multiplying a locally meromorphic function by `(z - ξ₀) ^ m` (`m : ℤ`) preserves local
meromorphy at `ξ₀`. -/
theorem IsMeromorphicAtLCS.zpow_sub_smul [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (m : ℤ) (hf : IsMeromorphicAtLCS f ξ₀) :
    IsMeromorphicAtLCS (fun z ↦ (z - ξ₀) ^ m • f z) ξ₀ := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    refine ⟨N, fun z ↦ (z - ξ₀) ^ m • g z, ⟨U, hU, hξ₀,
      differentiableOn_smul_tvs hU
        ((differentiableOn_id.sub (differentiableOn_const ξ₀)).pow m) hg⟩, ?_⟩
    filter_upwards [heq] with z hz
    rw [zpow_natCast, smul_comm, hz]
  · let k : ℕ := (-m).toNat
    have hkm : -(k : ℤ) = m := by omega
    refine ⟨N + k, g, ⟨U, hU, hξ₀, hg⟩, ?_⟩
    filter_upwards [heq, self_mem_nhdsWithin] with z hz hne
    have hsub : z - ξ₀ ≠ 0 := sub_ne_zero.2 hne
    rw [smul_smul, pow_add, ← hkm, zpow_neg, zpow_natCast, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero k hsub), mul_one, hz]

/-- Every locally meromorphic function at `ξ₀` is holomorphic on a punctured open ball around
`ξ₀`. -/
theorem IsMeromorphicAtLCS.exists_ball_differentiableOn [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {ξ₀ : ℂ} (hf : IsMeromorphicAtLCS f ξ₀) :
    ∃ r > 0, DifferentiableOn ℂ f (Metric.ball ξ₀ r \ {ξ₀}) := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
  rw [Filter.EventuallyEq, Filter.Eventually, mem_nhdsWithin] at heq
  obtain ⟨V, hV, hξV, hsub⟩ := heq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.inter hV) ξ₀ ⟨hξ₀, hξV⟩
  refine ⟨r, hr, ?_⟩
  have hopen : IsOpen (Metric.ball ξ₀ r \ {ξ₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hpow_diff : DifferentiableOn ℂ (fun z ↦ (z - ξ₀) ^ (-(N : ℤ)))
      (Metric.ball ξ₀ r \ {ξ₀}) := by
    intro z hz
    have hne : z - ξ₀ ≠ 0 := sub_ne_zero.2 (Set.notMem_singleton_iff.1 hz.2)
    exact ((analyticAt_id.sub analyticAt_const).zpow hne).differentiableAt.differentiableWithinAt
  have hprod : DifferentiableOn ℂ (fun z ↦ (z - ξ₀) ^ (-(N : ℤ)) • g z)
      (Metric.ball ξ₀ r \ {ξ₀}) :=
    differentiableOn_smul_tvs hopen hpow_diff
      (hg.mono ((sdiff_subset.trans hball).trans inter_subset_left))
  refine hprod.congr fun z hz ↦ ?_
  have hzUV : z ∈ U ∩ V := hball hz.1
  have hne : z - ξ₀ ≠ 0 := sub_ne_zero.2 (Set.notMem_singleton_iff.1 hz.2)
  have hzeq : (z - ξ₀) ^ N • f z = g z := hsub ⟨hzUV.2, hz.2⟩
  rw [← hzeq, smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero N hne), one_smul]

/-! ### Canonical Laurent coefficients -/

/-- Auxiliary: two local holomorphic presentations of `f` at `ξ₀` give the same `k`-th Laurent
coefficient. -/
private lemma laurentCoeff_wellDefined [QuasiCompleteSpace ℂ E] {f g₁ g₂ : ℂ → E}
    {U₁ U₂ : Set ℂ} {ξ₀ : ℂ} {N₁ N₂ : ℕ}
    (hU₁ : IsOpen U₁) (hξ₁ : ξ₀ ∈ U₁) (hg₁ : DifferentiableOn ℂ g₁ U₁)
    (heq₁ : (fun z ↦ (z - ξ₀) ^ N₁ • f z) =ᶠ[𝓝[≠] ξ₀] g₁)
    (hU₂ : IsOpen U₂) (hξ₂ : ξ₀ ∈ U₂) (hg₂ : DifferentiableOn ℂ g₂ U₂)
    (heq₂ : (fun z ↦ (z - ξ₀) ^ N₂ • f z) =ᶠ[𝓝[≠] ξ₀] g₂)
    (k : ℤ) :
    (if 0 ≤ k + (N₁ : ℤ) then
        (((k + N₁).toNat.factorial : ℂ)⁻¹ • deriv^[(k + N₁).toNat] g₁ ξ₀) else 0) =
      (if 0 ≤ k + (N₂ : ℤ) then
        (((k + N₂).toNat.factorial : ℂ)⁻¹ • deriv^[(k + N₂).toNat] g₂ ξ₀) else 0) := by
  suffices hle : ∀ {M₁ M₂ : ℕ} {h₁ h₂ : ℂ → E} {V₁ V₂ : Set ℂ},
      M₁ ≤ M₂ →
      IsOpen V₁ → ξ₀ ∈ V₁ → DifferentiableOn ℂ h₁ V₁ →
      (fun z ↦ (z - ξ₀) ^ M₁ • f z) =ᶠ[𝓝[≠] ξ₀] h₁ →
      IsOpen V₂ → ξ₀ ∈ V₂ → DifferentiableOn ℂ h₂ V₂ →
      (fun z ↦ (z - ξ₀) ^ M₂ • f z) =ᶠ[𝓝[≠] ξ₀] h₂ →
      (if 0 ≤ k + (M₁ : ℤ) then
          (((k + M₁).toNat.factorial : ℂ)⁻¹ • deriv^[(k + M₁).toNat] h₁ ξ₀) else 0) =
        (if 0 ≤ k + (M₂ : ℤ) then
          (((k + M₂).toNat.factorial : ℂ)⁻¹ • deriv^[(k + M₂).toNat] h₂ ξ₀) else 0) by
    rcases le_total N₁ N₂ with h | h
    · exact hle h hU₁ hξ₁ hg₁ heq₁ hU₂ hξ₂ hg₂ heq₂
    · exact (hle h hU₂ hξ₂ hg₂ heq₂ hU₁ hξ₁ hg₁ heq₁).symm
  intro M₁ M₂ h₁ h₂ V₁ V₂ hM hV₁ hξV₁ hh₁ he₁ hV₂ hξV₂ hh₂ he₂
  let p : ℕ := M₂ - M₁
  have hpM : p + M₁ = M₂ := Nat.sub_add_cancel hM
  have hshift_ne : (fun z ↦ (z - ξ₀) ^ p • h₁ z) =ᶠ[𝓝[≠] ξ₀] h₂ := by
    filter_upwards [he₁, he₂] with z hz₁ hz₂
    rw [← hz₁, smul_smul, ← pow_add, hpM, hz₂]
  have hcont_lhs : ContinuousAt (fun z ↦ (z - ξ₀) ^ p • h₁ z) ξ₀ :=
    (((continuousAt_id.sub continuousAt_const).pow p).smul
      (hh₁.continuousOn.continuousAt (hV₁.mem_nhds hξV₁)))
  have hcont_rhs : ContinuousAt h₂ ξ₀ := hh₂.continuousOn.continuousAt (hV₂.mem_nhds hξV₂)
  have hshift : (fun z ↦ (z - ξ₀) ^ p • h₁ z) =ᶠ[𝓝 ξ₀] h₂ :=
    (hcont_lhs.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont_rhs).1 hshift_ne
  split_ifs with h1 h2
  · have hidx : p + (k + M₁).toNat = (k + M₂).toNat := by omega
    rw [← hidx, ← iterated_deriv_congr_of_eventuallyEq hshift]
    exact (inv_factorial_smul_iterated_deriv_pow_sub_smul hV₁ hξV₁ hh₁ p (k + M₁).toNat).symm
  · omega
  · have hlt : (k + M₂).toNat < p := by omega
    rw [← iterated_deriv_congr_of_eventuallyEq hshift,
      iterated_deriv_pow_sub_smul_eq_zero_of_lt hV₁ hξV₁ hh₁ hlt, smul_zero]
  · rfl

/-- Characteristic formula for `lcsLaurentCoeff` from any local holomorphic presentation
`(z - ξ₀) ^ N • f z = g z` on `𝓝[≠] ξ₀`. -/
theorem lcsLaurentCoeff_eq_of_presentation [QuasiCompleteSpace ℂ E] {f g : ℂ → E} {U : Set ℂ}
    {ξ₀ : ℂ} {N : ℕ} (hU : IsOpen U) (hξ₀ : ξ₀ ∈ U) (hg : DifferentiableOn ℂ g U)
    (heq : (fun z ↦ (z - ξ₀) ^ N • f z) =ᶠ[𝓝[≠] ξ₀] g) (k : ℤ) :
    lcsLaurentCoeff f ξ₀ k =
      if 0 ≤ k + (N : ℤ) then
        (((k + N).toNat.factorial : ℂ)⁻¹ • deriv^[(k + N).toNat] g ξ₀)
      else 0 := by
  classical
  have hf : IsMeromorphicAtLCS f ξ₀ := ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩
  rw [lcsLaurentCoeff, dite_eq_left hf]
  obtain ⟨⟨U₀, hU₀, hξ₀', hg₀⟩, heq₀⟩ := hf.choose_spec.choose_spec
  exact laurentCoeff_wellDefined hU₀ hξ₀' hg₀ heq₀ hU hξ₀ hg heq k

/-- When `k + N ≥ 0` for a local presentation `(z - ξ₀) ^ N • f z = g z`, the `k`-th Laurent
coefficient is the `(k + N)`-th Taylor coefficient of `g` at `ξ₀`. -/
theorem lcsLaurentCoeff_eq_inv_factorial_smul_deriv [QuasiCompleteSpace ℂ E] {f g : ℂ → E}
    {U : Set ℂ} {ξ₀ : ℂ} {N : ℕ} (hU : IsOpen U) (hξ₀ : ξ₀ ∈ U) (hg : DifferentiableOn ℂ g U)
    (heq : (fun z ↦ (z - ξ₀) ^ N • f z) =ᶠ[𝓝[≠] ξ₀] g) {k : ℤ} (hk : 0 ≤ k + (N : ℤ)) :
    lcsLaurentCoeff f ξ₀ k = (((k + N).toNat.factorial : ℂ)⁻¹ • deriv^[(k + N).toNat] g ξ₀) := by
  rw [lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq k, ite_eq_left hk]

/-- When `k + N < 0` for a local presentation `(z - ξ₀) ^ N • f z = g z`, the `k`-th Laurent
coefficient vanishes. -/
theorem lcsLaurentCoeff_eq_zero_of_lt_neg [QuasiCompleteSpace ℂ E] {f g : ℂ → E}
    {U : Set ℂ} {ξ₀ : ℂ} {N : ℕ} (hU : IsOpen U) (hξ₀ : ξ₀ ∈ U) (hg : DifferentiableOn ℂ g U)
    (heq : (fun z ↦ (z - ξ₀) ^ N • f z) =ᶠ[𝓝[≠] ξ₀] g) {k : ℤ} (hk : k + (N : ℤ) < 0) :
    lcsLaurentCoeff f ξ₀ k = 0 := by
  rw [lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq k, ite_eq_right (not_le.2 hk)]

/-- All Laurent coefficients of the zero function vanish. -/
@[simp]
theorem lcsLaurentCoeff_zero [QuasiCompleteSpace ℂ E] (ξ₀ : ℂ) (k : ℤ) :
    lcsLaurentCoeff (fun _ : ℂ ↦ (0 : E)) ξ₀ k = 0 := by
  rw [lcsLaurentCoeff_eq_of_presentation (N := 0) isOpen_univ (Set.mem_univ ξ₀)
    (differentiableOn_const (0 : E)) (Eventually.of_forall fun _ ↦ by simp) k]
  split_ifs with hk
  · rw [eq_iff_forall_strongDual]
    intro ℓ
    rw [map_smul, map_iterated_deriv_eq_iteratedDeriv isOpen_univ (differentiableOn_const (0 : E))
      ℓ _ (Set.mem_univ ξ₀), map_zero]
    have hder : ∀ m : ℕ, iteratedDeriv m (fun _ : ℂ ↦ (0 : ℂ)) ξ₀ = 0 := by
      intro m
      induction m generalizing ξ₀ with
      | zero => simp
      | succ m ih =>
        rw [iteratedDeriv_succ']
        have hfun : deriv (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 := by ext w; simp
        rw [hfun]
        exact ih ξ₀
    rw [hder, smul_zero]
  · rfl

/-- Laurent coefficients depend only on the germ on a punctured neighborhood `𝓝[≠] ξ₀`. -/
theorem lcsLaurentCoeff_congr_nhdsNE [QuasiCompleteSpace ℂ E] {f₁ f₂ : ℂ → E} {ξ₀ : ℂ}
    (h : f₁ =ᶠ[𝓝[≠] ξ₀] f₂) (k : ℤ) :
    lcsLaurentCoeff f₁ ξ₀ k = lcsLaurentCoeff f₂ ξ₀ k := by
  by_cases hf₁ : IsMeromorphicAtLCS f₁ ξ₀
  · obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq₁⟩ := hf₁
    have heq₂ : (fun z ↦ (z - ξ₀) ^ N • f₂ z) =ᶠ[𝓝[≠] ξ₀] g := by
      filter_upwards [heq₁, h] with z hz₁ hz₂
      rw [← hz₂, hz₁]
    rw [lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq₁ k,
      lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq₂ k]
  · have hf₂ : ¬ IsMeromorphicAtLCS f₂ ξ₀ := fun h2 ↦ hf₁ (h2.congr_nhdsNE h.symm)
    rw [lcsLaurentCoeff_of_not_meromorphic hf₁, lcsLaurentCoeff_of_not_meromorphic hf₂]

/-- Additivity of Laurent coefficients for locally meromorphic functions. -/
theorem lcsLaurentCoeff_add [QuasiCompleteSpace ℂ E] {f₁ f₂ : ℂ → E} {ξ₀ : ℂ}
    (hf₁ : IsMeromorphicAtLCS f₁ ξ₀) (hf₂ : IsMeromorphicAtLCS f₂ ξ₀) (k : ℤ) :
    lcsLaurentCoeff (fun z ↦ f₁ z + f₂ z) ξ₀ k =
      lcsLaurentCoeff f₁ ξ₀ k + lcsLaurentCoeff f₂ ξ₀ k := by
  obtain ⟨N₁, g₁, ⟨U₁, hU₁, hξ₁, hg₁⟩, heq₁⟩ := hf₁
  obtain ⟨N₂, g₂, ⟨U₂, hU₂, hξ₂, hg₂⟩, heq₂⟩ := hf₂
  let N : ℕ := max N₁ N₂
  let U : Set ℂ := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hξU : ξ₀ ∈ U := ⟨hξ₁, hξ₂⟩
  let h₁ : ℂ → E := fun z ↦ (z - ξ₀) ^ (N - N₁) • g₁ z
  let h₂ : ℂ → E := fun z ↦ (z - ξ₀) ^ (N - N₂) • g₂ z
  have hh₁ : DifferentiableOn ℂ h₁ U :=
    differentiableOn_smul_tvs hU
      ((differentiableOn_id.sub (differentiableOn_const ξ₀)).pow _)
      (hg₁.mono inter_subset_left)
  have hh₂ : DifferentiableOn ℂ h₂ U :=
    differentiableOn_smul_tvs hU
      ((differentiableOn_id.sub (differentiableOn_const ξ₀)).pow _)
      (hg₂.mono inter_subset_right)
  have he₁' : (fun z ↦ (z - ξ₀) ^ N • f₁ z) =ᶠ[𝓝[≠] ξ₀] h₁ := by
    filter_upwards [heq₁] with z hz
    have hpow : (N - N₁) + N₁ = N := Nat.sub_add_cancel (le_max_left N₁ N₂)
    simp only [h₁, ← hz, smul_smul, ← pow_add, hpow]
  have he₂' : (fun z ↦ (z - ξ₀) ^ N • f₂ z) =ᶠ[𝓝[≠] ξ₀] h₂ := by
    filter_upwards [heq₂] with z hz
    have hpow : (N - N₂) + N₂ = N := Nat.sub_add_cancel (le_max_right N₁ N₂)
    simp only [h₂, ← hz, smul_smul, ← pow_add, hpow]
  have he₁₂ : (fun z ↦ (z - ξ₀) ^ N • (f₁ z + f₂ z)) =ᶠ[𝓝[≠] ξ₀] fun z ↦ h₁ z + h₂ z := by
    filter_upwards [he₁', he₂'] with z hz₁ hz₂
    rw [smul_add, hz₁, hz₂]
  rw [lcsLaurentCoeff_eq_of_presentation hU hξU (differentiableOn_add_tvs hU hh₁ hh₂) he₁₂ k,
    lcsLaurentCoeff_eq_of_presentation hU hξU hh₁ he₁' k,
    lcsLaurentCoeff_eq_of_presentation hU hξU hh₂ he₂' k]
  split_ifs with hk
  · rw [iterated_deriv_add_of_differentiableOn hU hh₁ hh₂ _ hξU, smul_add]
  · simp

/-- Scalar homogeneity of Laurent coefficients for locally meromorphic functions. -/
theorem lcsLaurentCoeff_const_smul [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (c : ℂ) (hf : IsMeromorphicAtLCS f ξ₀) (k : ℤ) :
    lcsLaurentCoeff (fun z ↦ c • f z) ξ₀ k = c • lcsLaurentCoeff f ξ₀ k := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
  have heq' : (fun z ↦ (z - ξ₀) ^ N • (c • f z)) =ᶠ[𝓝[≠] ξ₀] fun z ↦ c • g z := by
    filter_upwards [heq] with z hz
    rw [smul_comm, hz]
  rw [lcsLaurentCoeff_eq_of_presentation hU hξ₀ (differentiableOn_const_smul_tvs hU c hg) heq' k,
    lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq k]
  split_ifs with hk
  · rw [iterated_deriv_const_smul_of_differentiableOn hU c hg _ hξ₀, smul_comm]
  · simp

/-- Continuous `ℂ`-linear operators commute with all Laurent coefficients. -/
theorem map_lcsLaurentCoeff [QuasiCompleteSpace ℂ E] {F : Type*} [AddCommGroup F] [Module ℂ F]
    [Module ℝ F] [IsScalarTower ℝ ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F] [T2Space F] [QuasiCompleteSpace ℂ F]
    {f : ℂ → E} {ξ₀ : ℂ} (hf : IsMeromorphicAtLCS f ξ₀) (T : E →L[ℂ] F) (k : ℤ) :
    T (lcsLaurentCoeff f ξ₀ k) = lcsLaurentCoeff (fun z ↦ T (f z)) ξ₀ k := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
  have hTg : DifferentiableOn ℂ (fun z ↦ T (g z)) U :=
    differentiableOn_clm_comp_of_isOpen T hU hg
  have heqT : (fun z ↦ (z - ξ₀) ^ N • T (f z)) =ᶠ[𝓝[≠] ξ₀] fun z ↦ T (g z) := by
    filter_upwards [heq] with z hz
    rw [← map_smul, hz]
  rw [lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq k,
    lcsLaurentCoeff_eq_of_presentation hU hξ₀ hTg heqT k]
  split_ifs with hk
  · rw [map_smul, map_iterated_deriv T hU hg _ hξ₀]
  · simp

/-- Shifting a locally meromorphic function by `(z - ξ₀) ^ m` shifts its Laurent coefficients
by `m`. -/
theorem lcsLaurentCoeff_zpow_sub_smul [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f ξ₀) (m k : ℤ) :
    lcsLaurentCoeff (fun z ↦ (z - ξ₀) ^ m • f z) ξ₀ k = lcsLaurentCoeff f ξ₀ (k - m) := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    have hg' : DifferentiableOn ℂ (fun z ↦ (z - ξ₀) ^ m • g z) U :=
      differentiableOn_smul_tvs hU
        ((differentiableOn_id.sub (differentiableOn_const ξ₀)).pow m) hg
    have heq' : (fun z ↦ (z - ξ₀) ^ N • ((z - ξ₀) ^ (m : ℤ) • f z)) =ᶠ[𝓝[≠] ξ₀]
        fun z ↦ (z - ξ₀) ^ m • g z := by
      filter_upwards [heq] with z hz
      rw [zpow_natCast, smul_comm, hz]
    rw [lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg' heq' k,
      lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq (k - m)]
    split_ifs with h1 h2
    · have hidx : m + (k - m + N).toNat = (k + N).toNat := by omega
      rw [← hidx]
      exact inv_factorial_smul_iterated_deriv_pow_sub_smul hU hξ₀ hg m (k - m + N).toNat
    · have hlt : (k + N).toNat < m := by omega
      rw [iterated_deriv_pow_sub_smul_eq_zero_of_lt hU hξ₀ hg hlt, smul_zero]
    · omega
    · rfl
  · let p : ℕ := (-m).toNat
    have hpm : -(p : ℤ) = m := by omega
    have heq' : (fun z ↦ (z - ξ₀) ^ (N + p) • ((z - ξ₀) ^ m • f z)) =ᶠ[𝓝[≠] ξ₀] g := by
      filter_upwards [heq, self_mem_nhdsWithin] with z hz hne
      have hsub : z - ξ₀ ≠ 0 := sub_ne_zero.2 hne
      rw [smul_smul, pow_add, ← hpm, zpow_neg, zpow_natCast, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero p hsub), mul_one, hz]
    rw [lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq' k,
      lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq (k - m)]
    have heq_idx : k + ((N + p : ℕ) : ℤ) = k - m + (N : ℤ) := by
      push_cast; omega
    simp only [heq_idx]

/-- Applying a continuous linear functional `ℓ : StrongDual ℂ E` to the `k`-th Laurent
coefficient recovers the classical scalar residue of `(z - ξ₀) ^ (-(k + 1)) * ℓ (f z)`. -/
theorem map_lcsLaurentCoeff_eq_residue [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f ξ₀) (ℓ : StrongDual ℂ E) (k : ℤ) :
    ℓ (lcsLaurentCoeff f ξ₀ k) =
      TauCeti.Contour.residue (fun z ↦ (z - ξ₀) ^ (-(k + 1)) * ℓ (f z)) ξ₀ := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
  have hℓg_diff : DifferentiableOn ℂ (fun z ↦ ℓ (g z)) U :=
    differentiableOn_clm_comp_of_isOpen ℓ hU hg
  have hℓg_an : AnalyticAt ℂ (fun z ↦ ℓ (g z)) ξ₀ := hℓg_diff.analyticAt (hU.mem_nhds hξ₀)
  have hpres : (fun z ↦ (z - ξ₀) ^ (-(k + 1)) * ℓ (f z)) =ᶠ[𝓝[≠] ξ₀]
      fun z ↦ (z - ξ₀) ^ (-(k + 1 + (N : ℤ))) • ℓ (g z) := by
    filter_upwards [heq, self_mem_nhdsWithin] with z hz hne
    have hsub : z - ξ₀ ≠ 0 := sub_ne_zero.2 hne
    have hℓz : (z - ξ₀) ^ N * ℓ (f z) = ℓ (g z) := by
      simpa [map_smul, smul_eq_mul] using congrArg ℓ hz
    rw [smul_eq_mul, ← hℓz, ← mul_assoc, ← zpow_natCast (z - ξ₀) N, ← zpow_add₀ hsub]
    congr 2
    ring
  rw [lcsLaurentCoeff_eq_of_presentation hU hξ₀ hg heq k]
  split_ifs with hk
  · have hn : -(k + 1 + (N : ℤ)) ≤ -1 := by omega
    rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul hn hℓg_an hpres]
    have hidx : (-1 - -(k + 1 + (N : ℤ))).toNat = (k + (N : ℤ)).toNat := by omega
    rw [hidx, map_smul, map_iterated_deriv_eq_iteratedDeriv hU hg ℓ _ hξ₀]
  · rw [map_zero]
    have hnn : 0 ≤ -(k + 1 + (N : ℤ)) := by omega
    lift -(k + 1 + (N : ℤ)) to ℕ using hnn with m hm
    have han : AnalyticAt ℂ (fun z ↦ (z - ξ₀) ^ m • ℓ (g z)) ξ₀ := by
      have hp : AnalyticAt ℂ (fun z ↦ (z - ξ₀) ^ m) ξ₀ := by fun_prop
      exact hp.smul hℓg_an
    have hpres' : (fun z ↦ (z - ξ₀) ^ (-(k + 1)) * ℓ (f z)) =ᶠ[𝓝[≠] ξ₀]
        fun z ↦ (z - ξ₀) ^ m • ℓ (g z) := by
      filter_upwards [hpres] with z hz
      simpa [← hm, zpow_natCast] using hz
    rw [TauCeti.Contour.residue_congr_nhdsNE hpres',
      TauCeti.Contour.residue_eq_zero_of_analyticAt han]

/-- For `k = -1`, applying `ℓ : StrongDual ℂ E` to `lcsLaurentCoeff f ξ₀ (-1)` recovers the
classical scalar residue `TauCeti.Contour.residue (fun z ↦ ℓ (f z)) ξ₀`. -/
theorem map_lcsLaurentCoeff_neg_one_eq_residue [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f ξ₀) (ℓ : StrongDual ℂ E) :
    ℓ (lcsLaurentCoeff f ξ₀ (-1)) = TauCeti.Contour.residue (fun z ↦ ℓ (f z)) ξ₀ := by
  simpa using map_lcsLaurentCoeff_eq_residue hf ℓ (-1)

/-! ### Meromorphic order and poles -/

/-- The **meromorphic order** `ord_{ξ₀}(f) : WithTop ℤ` of `f : ℂ → E` at `ξ₀ : ℂ`: the minimal
integer `n` with `lcsLaurentCoeff f ξ₀ n ≠ 0` when `f` is locally meromorphic at `ξ₀` and not
locally identically `0`, and `⊤` otherwise. -/
def lcsMeromorphicOrderAt [QuasiCompleteSpace ℂ E] (f : ℂ → E) (ξ₀ : ℂ) : WithTop ℤ :=
  by
    classical
    exact if h : IsMeromorphicAtLCS f ξ₀ ∧ ∃ n : ℤ, lcsLaurentCoeff f ξ₀ n ≠ 0 then
      let N := h.1.choose
      have hex : ∃ m : ℕ, lcsLaurentCoeff f ξ₀ ((m : ℤ) - N) ≠ 0 := by
        obtain ⟨n, hn⟩ := h.2
        obtain ⟨⟨U, hU, hξ₀, hg⟩, heq⟩ := h.1.choose_spec.choose_spec
        have hnn : 0 ≤ n + (N : ℤ) := by
          by_contra hlt
          exact hn (lcsLaurentCoeff_eq_zero_of_lt_neg hU hξ₀ hg heq (not_le.1 hlt))
        exact ⟨(n + N).toNat, by convert hn using 2; omega⟩
      (((Nat.find hex : ℕ) : ℤ) - (N : ℤ) : ℤ)
    else ⊤

/-- A locally meromorphic function has order `⊤` at `ξ₀` iff all its Laurent coefficients at `ξ₀`
vanish, iff it vanishes identically on a punctured neighborhood of `ξ₀`. -/
theorem lcsMeromorphicOrderAt_eq_top_iff [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f ξ₀) :
    lcsMeromorphicOrderAt f ξ₀ = ⊤ ↔ f =ᶠ[𝓝[≠] ξ₀] 0 := by
  classical
  have h1 : lcsMeromorphicOrderAt f ξ₀ = ⊤ ↔ ∀ n : ℤ, lcsLaurentCoeff f ξ₀ n = 0 := by
    unfold lcsMeromorphicOrderAt
    split_ifs with h
    · simp only [WithTop.coe_ne_top, false_iff, not_forall]
      exact h.2
    · simp only [true_iff]
      intro n
      by_contra hn
      exact h ⟨hf, n, hn⟩
  rw [h1]
  constructor
  · intro hall
    obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := hf
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU ξ₀ hξ₀
    have hg_zero : ∀ m : ℕ, deriv^[m] g ξ₀ = 0 := by
      intro m
      have hc := hall ((m : ℤ) - N)
      have hnn : 0 ≤ ((m : ℤ) - N) + N := by omega
      have hnat : (((m : ℤ) - N) + N).toNat = m := by omega
      rw [lcsLaurentCoeff_eq_inv_factorial_smul_deriv hU hξ₀ hg heq hnn, hnat] at hc
      have hfac : ((m.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 m.factorial_ne_zero)
      exact (smul_eq_zero.1 hc).resolve_left hfac
    have hball_mem : Metric.ball ξ₀ r \ {ξ₀} ∈ 𝓝[≠] ξ₀ := by
      rw [mem_nhdsWithin]
      exact ⟨Metric.ball ξ₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr, Subset.rfl⟩
    filter_upwards [heq, hball_mem] with z hz hzb
    have hgz : g z = 0 :=
      eq_zero_on_ball_of_forall_iterated_deriv_eq_zero hr (hg.mono hball) hg_zero hzb.1
    rw [hgz] at hz
    have hpow : (z - ξ₀) ^ N ≠ 0 := pow_ne_zero N (sub_ne_zero.2 (Set.notMem_singleton_iff.1 hzb.2))
    exact (smul_eq_zero.1 hz).resolve_left hpow
  · intro hzero n
    rw [lcsLaurentCoeff_congr_nhdsNE hzero n]
    exact lcsLaurentCoeff_zero ξ₀ n

/-- Characterization of finite meromorphic order: `lcsMeromorphicOrderAt f ξ₀ = n` iff `n` is the
minimal integer with nonzero `n`-th Laurent coefficient. -/
theorem lcsMeromorphicOrderAt_eq_coe_iff [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f ξ₀) (n : ℤ) :
    lcsMeromorphicOrderAt f ξ₀ = (n : WithTop ℤ) ↔
      lcsLaurentCoeff f ξ₀ n ≠ 0 ∧ ∀ m : ℤ, m < n → lcsLaurentCoeff f ξ₀ m = 0 := by
  classical
  constructor
  · intro hord
    have hex_n : ∃ k : ℤ, lcsLaurentCoeff f ξ₀ k ≠ 0 := by
      by_contra hall
      have htop : lcsMeromorphicOrderAt f ξ₀ = ⊤ := by
        unfold lcsMeromorphicOrderAt
        rw [dite_eq_right]
        exact fun h ↦ hall h.2
      rw [htop] at hord
      exact WithTop.top_ne_coe hord
    have hcond : IsMeromorphicAtLCS f ξ₀ ∧ ∃ k : ℤ, lcsLaurentCoeff f ξ₀ k ≠ 0 := ⟨hf, hex_n⟩
    have hex_nat : ∃ m : ℕ, lcsLaurentCoeff f ξ₀ ((m : ℤ) - hf.choose) ≠ 0 := by
      obtain ⟨k, hk⟩ := hex_n
      obtain ⟨⟨U, hU, hξ₀, hg⟩, heq⟩ := hf.choose_spec.choose_spec
      have hnn : 0 ≤ k + (hf.choose : ℤ) := by
        by_contra hlt
        exact hk (lcsLaurentCoeff_eq_zero_of_lt_neg hU hξ₀ hg heq (not_le.1 hlt))
      exact ⟨(k + hf.choose).toNat, by convert hk using 2; omega⟩
    unfold lcsMeromorphicOrderAt at hord
    rw [dite_eq_left hcond] at hord
    have hEq : ((Nat.find hex_nat : ℕ) : ℤ) - (hf.choose : ℤ) = n := WithTop.coe_eq_coe.1 hord
    have hspec := Nat.find_spec hex_nat
    refine ⟨by rwa [hEq] at hspec, fun m hmn ↦ ?_⟩
    obtain ⟨⟨U, hU, hξ₀, hg⟩, heq⟩ := hf.choose_spec.choose_spec
    by_cases hnn : 0 ≤ m + (hf.choose : ℤ)
    · have hlt : (m + hf.choose).toNat < Nat.find hex_nat := by omega
      have hmin := Nat.find_min hex_nat hlt
      push Not at hmin
      convert hmin using 2
      omega
    · exact lcsLaurentCoeff_eq_zero_of_lt_neg hU hξ₀ hg heq (not_le.1 hnn)
  · rintro ⟨hn_ne, hlt⟩
    have hcond : IsMeromorphicAtLCS f ξ₀ ∧ ∃ k : ℤ, lcsLaurentCoeff f ξ₀ k ≠ 0 := ⟨hf, n, hn_ne⟩
    obtain ⟨⟨U, hU, hξ₀, hg⟩, heq⟩ := hf.choose_spec.choose_spec
    have hnn : 0 ≤ n + (hf.choose : ℤ) := by
      by_contra hneg
      exact hn_ne (lcsLaurentCoeff_eq_zero_of_lt_neg hU hξ₀ hg heq (not_le.1 hneg))
    have hex_nat : ∃ m : ℕ, lcsLaurentCoeff f ξ₀ ((m : ℤ) - hf.choose) ≠ 0 :=
      ⟨(n + hf.choose).toNat, by convert hn_ne using 2; omega⟩
    unfold lcsMeromorphicOrderAt
    rw [dite_eq_left hcond, WithTop.coe_eq_coe]
    have hfind : Nat.find hex_nat = (n + hf.choose).toNat := by
      refine (Nat.find_eq_iff hex_nat).2 ⟨by convert hn_ne using 2; omega, fun j hj ↦ ?_⟩
      push Not
      exact hlt ((j : ℤ) - hf.choose) (by omega)
    rw [hfind]
    omega

/-- All Laurent coefficients strictly below the meromorphic order vanish. -/
theorem lcsLaurentCoeff_eq_zero_of_lt_order [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f ξ₀) {m : ℤ} (hm : (m : WithTop ℤ) < lcsMeromorphicOrderAt f ξ₀) :
    lcsLaurentCoeff f ξ₀ m = 0 := by
  cases hord : lcsMeromorphicOrderAt f ξ₀ with
  | top =>
    have hzero := (lcsMeromorphicOrderAt_eq_top_iff hf).1 hord
    rw [lcsLaurentCoeff_congr_nhdsNE hzero m]
    exact lcsLaurentCoeff_zero ξ₀ m
  | coe n =>
    rw [hord, WithTop.coe_lt_coe] at hm
    exact ((lcsMeromorphicOrderAt_eq_coe_iff hf n).1 hord).2 m hm

/-- Order depends only on the germ on a punctured neighborhood `𝓝[≠] ξ₀`. -/
theorem lcsMeromorphicOrderAt_congr_nhdsNE [QuasiCompleteSpace ℂ E] {f₁ f₂ : ℂ → E} {ξ₀ : ℂ}
    (h : f₁ =ᶠ[𝓝[≠] ξ₀] f₂) :
    lcsMeromorphicOrderAt f₁ ξ₀ = lcsMeromorphicOrderAt f₂ ξ₀ := by
  by_cases hf₁ : IsMeromorphicAtLCS f₁ ξ₀
  · have hf₂ : IsMeromorphicAtLCS f₂ ξ₀ := hf₁.congr_nhdsNE h
    cases hord : lcsMeromorphicOrderAt f₁ ξ₀ with
    | top =>
      symm
      rw [lcsMeromorphicOrderAt_eq_top_iff hf₂]
      exact h.symm.trans ((lcsMeromorphicOrderAt_eq_top_iff hf₁).1 hord)
    | coe n =>
      symm
      rw [lcsMeromorphicOrderAt_eq_coe_iff hf₂ n]
      have h1 := (lcsMeromorphicOrderAt_eq_coe_iff hf₁ n).1 hord
      simpa only [← lcsLaurentCoeff_congr_nhdsNE h] using h1
  · have hf₂ : ¬ IsMeromorphicAtLCS f₂ ξ₀ := fun h2 ↦ hf₁ (h2.congr_nhdsNE h.symm)
    classical
    unfold lcsMeromorphicOrderAt
    rw [dite_eq_right (fun hc ↦ hf₁ hc.1), dite_eq_right (fun hc ↦ hf₂ hc.1)]

/-- If `f` is meromorphic at `ξ₀` with `lcsMeromorphicOrderAt f ξ₀ ≥ -k` (`k : ℕ`), then
`z ↦ (z - ξ₀) ^ k • f z` extends holomorphically to an open neighborhood of `ξ₀`. -/
theorem exists_differentiableOn_pow_smul_of_neg_le_order [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {ξ₀ : ℂ} (hf : IsMeromorphicAtLCS f ξ₀) {k : ℕ}
    (hk : (((-(k : ℤ)) : ℤ) : WithTop ℤ) ≤ lcsMeromorphicOrderAt f ξ₀) :
    ∃ (g : ℂ → E) (U : Set ℂ), IsOpen U ∧ ξ₀ ∈ U ∧ DifferentiableOn ℂ g U ∧
      (fun z ↦ (z - ξ₀) ^ k • f z) =ᶠ[𝓝[≠] ξ₀] g := by
  rcases hf with ⟨N, h, ⟨U₀, hU₀, hξ₀, hh⟩, heq⟩
  have hf' : IsMeromorphicAtLCS f ξ₀ := ⟨N, h, ⟨U₀, hU₀, hξ₀, hh⟩, heq⟩
  rcases le_or_gt N k with hNk | hkN
  · refine ⟨fun z ↦ (z - ξ₀) ^ (k - N) • h z, U₀, hU₀, hξ₀,
      differentiableOn_smul_tvs hU₀
        ((differentiableOn_id.sub (differentiableOn_const ξ₀)).pow _) hh, ?_⟩
    filter_upwards [heq] with z hz
    rw [← hz, smul_smul, ← pow_add, Nat.sub_add_cancel hNk]
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU₀ ξ₀ hξ₀
    let R : ℝ := ε / 2
    have hR : 0 < R := half_pos hε
    have hcb : Metric.closedBall ξ₀ R ⊆ U₀ :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hzero_deriv : ∀ j < N - k, deriv^[j] h ξ₀ = 0 := by
      intro j hj
      have hlt_int : ((j : ℤ) - (N : ℤ)) < -(k : ℤ) := by omega
      have hlt : ((((j : ℤ) - (N : ℤ)) : ℤ) : WithTop ℤ) < lcsMeromorphicOrderAt f ξ₀ :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.2 hlt_int) hk
      have hc := lcsLaurentCoeff_eq_zero_of_lt_order hf' hlt
      have hnn : 0 ≤ ((j : ℤ) - (N : ℤ)) + (N : ℤ) := by omega
      have hnat : (((j : ℤ) - (N : ℤ)) + (N : ℤ)).toNat = j := by omega
      rw [lcsLaurentCoeff_eq_inv_factorial_smul_deriv hU₀ hξ₀ hh heq hnn, hnat] at hc
      exact (smul_eq_zero.1 hc).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.2 j.factorial_ne_zero))
    have hsphere_sub : Metric.sphere ξ₀ |R| ⊆ U₀ \ {ξ₀} := by
      intro ζ hζ
      rw [abs_of_pos hR, Metric.mem_sphere, dist_eq_norm] at hζ
      refine ⟨hcb (Metric.mem_closedBall.2 (by rw [dist_eq_norm, hζ])), ?_⟩
      intro hzeq; rw [Set.mem_singleton_iff] at hzeq; subst hzeq; simp at hζ; linarith
    have hcont_q : ContinuousOn (fun ζ ↦ (ζ - ξ₀) ^ (-((N - k : ℕ) : ℤ)) • h ζ)
        (Metric.sphere ξ₀ |R|) := by
      refine ContinuousOn.smul ?_ (hh.continuousOn.mono (hsphere_sub.trans sdiff_subset))
      exact (continuousOn_id.sub continuousOn_const).zpow₀ _ fun ζ hζ ↦
        Or.inl (sub_ne_zero.2 (Set.notMem_singleton_iff.1 (hsphere_sub hζ).2))
    let g : ℂ → E := fun z ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      lcsCircleIntegral (fun ζ ↦ (ζ - z)⁻¹ • ((ζ - ξ₀) ^ (-((N - k : ℕ) : ℤ)) • h ζ)) ξ₀ R
    have hg_hol : DifferentiableOn ℂ g (Metric.ball ξ₀ R) := by
      refine differentiableOn_const_smul_tvs Metric.isOpen_ball _ ?_
      intro z hz
      have hzn : z ∉ Metric.sphere ξ₀ |R| := by
        rw [abs_of_pos hR, Metric.mem_sphere]
        exact (Metric.mem_ball.1 hz).ne
      have hd := hasDerivAt_lcsCircleIntegral_sub_zpow_smul (n := -1) hcont_q hzn
      have hfun : (fun w ↦ lcsCircleIntegral
          (fun ζ ↦ (ζ - w) ^ (-1 : ℤ) • ((ζ - ξ₀) ^ (-((N - k : ℕ) : ℤ)) • h ζ)) ξ₀ R) =
          fun w ↦ lcsCircleIntegral
            (fun ζ ↦ (ζ - w)⁻¹ • ((ζ - ξ₀) ^ (-((N - k : ℕ) : ℤ)) • h ζ)) ξ₀ R := by
        ext w; congr 1; ext ζ; rw [zpow_neg_one]
      rw [← hfun]
      exact hd.hasFDerivAt.differentiableAt.differentiableWithinAt
    refine ⟨g, Metric.ball ξ₀ R, Metric.isOpen_ball, Metric.mem_ball_self hR, hg_hol, ?_⟩
    have hmem : Metric.ball ξ₀ R \ {ξ₀} ∈ 𝓝[≠] ξ₀ := by
      rw [mem_nhdsWithin]
      exact ⟨Metric.ball ξ₀ R, Metric.isOpen_ball, Metric.mem_ball_self hR, Subset.rfl⟩
    filter_upwards [heq, hmem] with z hz hzb
    rw [eq_iff_forall_strongDual]
    intro ℓ
    have hz_ball : z ∈ Metric.ball ξ₀ R := hzb.1
    have hz_ne : z ≠ ξ₀ := Set.notMem_singleton_iff.1 hzb.2
    have hℓh_diff : DifferentiableOn ℂ (fun w ↦ ℓ (h w)) U₀ :=
      differentiableOn_clm_comp_of_isOpen ℓ hU₀ hh
    have hℓh_an : AnalyticAt ℂ (fun w ↦ ℓ (h w)) ξ₀ := hℓh_diff.analyticAt (hU₀.mem_nhds hξ₀)
    have hℓh_ord : ((N - k : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ ℓ (h w)) ξ₀ := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hℓh_an]
      intro j hj
      rw [← map_iterated_deriv_eq_iteratedDeriv hU₀ hh ℓ j hξ₀, hzero_deriv j hj, map_zero]
    have hmero_q : MeromorphicAt (fun w ↦ (w - ξ₀) ^ (-((N - k : ℕ) : ℤ)) * ℓ (h w)) ξ₀ :=
      (by fun_prop : MeromorphicAt (fun w ↦ (w - ξ₀) ^ (-((N - k : ℕ) : ℤ))) ξ₀).mul
        hℓh_an.meromorphicAt
    have hord_q :
        0 ≤ meromorphicOrderAt (fun w ↦ (w - ξ₀) ^ (-((N - k : ℕ) : ℤ)) * ℓ (h w)) ξ₀ := by
      have hfun : (fun w ↦ (w - ξ₀) ^ (-((N - k : ℕ) : ℤ)) * ℓ (h w)) =
          ((fun w ↦ w - ξ₀) ^ (-((N - k : ℕ) : ℤ))) * (fun w ↦ ℓ (h w)) := rfl
      rw [hfun, meromorphicOrderAt_mul (by fun_prop) hℓh_an.meromorphicAt,
        meromorphicOrderAt_zpow_id_sub_const, hℓh_an.meromorphicOrderAt_eq]
      cases hao : analyticOrderAt (fun w ↦ ℓ (h w)) ξ₀ with
      | top => simp
      | coe m =>
        rw [hao, Nat.cast_le] at hℓh_ord
        simp only [ENat.map_natCast]
        rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
        omega
    obtain ⟨ψ₀, hψ₀_an, hψ₀_eq⟩ :=
      TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hmero_q hord_q
    let ψ : ℂ → ℂ :=
      Function.update (fun w ↦ (w - ξ₀) ^ (-((N - k : ℕ) : ℤ)) * ℓ (h w)) ξ₀ (ψ₀ ξ₀)
    have hψ_diff : DifferentiableOn ℂ ψ U₀ := by
      intro w hw
      rcases eq_or_ne w ξ₀ with hweq | hwne
      · subst hweq
        have hψ_eq_nhds : ψ =ᶠ[𝓝 w] ψ₀ := by
          have h1 : ψ =ᶠ[𝓝[≠] w] ψ₀ := by
            filter_upwards [hψ₀_eq, self_mem_nhdsWithin] with x hx hxne
            simpa [ψ, Function.update_of_ne hxne] using hx
          rw [Filter.EventuallyEq, ← nhdsWithin_univ, ← compl_union_self {w}, nhdsWithin_union,
            nhdsWithin_singleton, Filter.eventually_sup]
          exact ⟨h1, by simp [ψ]⟩
        exact (hψ₀_an.differentiableAt.congr_of_eventuallyEq hψ_eq_nhds).differentiableWithinAt
      · have hq_diff :
            DifferentiableAt ℂ (fun x ↦ (x - ξ₀) ^ (-((N - k : ℕ) : ℤ)) * ℓ (h x)) w := by
          have hp : DifferentiableAt ℂ (fun x ↦ (x - ξ₀) ^ (-((N - k : ℕ) : ℤ))) w :=
            ((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.2 hwne)).differentiableAt
          exact hp.mul ((hℓh_diff.analyticAt (hU₀.mem_nhds hw)).differentiableAt)
        have hψ_eq_w : ψ =ᶠ[𝓝 w] fun x ↦ (x - ξ₀) ^ (-((N - k : ℕ) : ℤ)) * ℓ (h x) := by
          filter_upwards [isOpen_ne.mem_nhds hwne] with x hx
          exact Function.update_of_ne hx _ _
        exact (hq_diff.congr_of_eventuallyEq hψ_eq_w).differentiableWithinAt
    have hdiff_cl : DiffContOnCl ℂ ψ (Metric.ball ξ₀ R) :=
      ⟨hψ_diff.mono (Metric.ball_subset_closedBall.trans hcb),
        hψ_diff.continuousOn.mono (by rw [closure_ball ξ₀ hR.ne']; exact hcb)⟩
    have hcf := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz_ball
    have hcont_z : ContinuousOn (fun ζ ↦ (ζ - z)⁻¹ • ((ζ - ξ₀) ^ (-((N - k : ℕ) : ℤ)) • h ζ))
        (Metric.sphere ξ₀ |R|) := by
      refine ContinuousOn.smul ?_ hcont_q
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ ?_
      rw [abs_of_pos hR, Metric.mem_sphere, dist_eq_norm] at hζ
      have hz_lt : ‖z - ξ₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
      have htri : ‖ζ - ξ₀‖ ≤ ‖ζ - z‖ + ‖z - ξ₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - ξ₀)
      exact norm_pos_iff.1 (by dsimp; linarith)
    dsimp only [g]
    rw [map_smul, map_smul, map_lcsCircleIntegral hcont_z ℓ]
    have hci_eq :
        (∮ ζ in C(ξ₀, R), (ζ - z)⁻¹ • ψ ζ) =
          ∮ ζ in C(ξ₀, R), ℓ ((ζ - z)⁻¹ • ((ζ - ξ₀) ^ (-((N - k : ℕ) : ℤ)) • h ζ)) := by
      refine circleIntegral.integral_congr hR.le fun ζ hζ ↦ ?_
      have hζne : ζ ≠ ξ₀ := by
        rw [Metric.mem_sphere, dist_eq_norm] at hζ
        exact sub_ne_zero.1 (norm_pos_iff.1 (by linarith))
      simp [ψ, Function.update_of_ne hζne, map_smul, smul_eq_mul]
    rw [← hci_eq, hcf]
    dsimp only [ψ]
    rw [Function.update_of_ne hz_ne]
    have hℓz : (z - ξ₀) ^ N * ℓ (f z) = ℓ (h z) := by
      simpa [map_smul, smul_eq_mul] using congrArg ℓ hz
    rw [smul_eq_mul, ← hℓz, ← mul_assoc, ← zpow_natCast (z - ξ₀) N,
      ← zpow_add₀ (sub_ne_zero.2 hz_ne)]
    congr 1
    rw [← zpow_natCast (z - ξ₀) k]
    congr 1
    omega

/-- `ξ₀` is a **pole** of `f : ℂ → E` if its meromorphic order at `ξ₀` is strictly negative
(`≤ -1`). -/
def IsPoleAtLCS [QuasiCompleteSpace ℂ E] (f : ℂ → E) (ξ₀ : ℂ) : Prop :=
  lcsMeromorphicOrderAt f ξ₀ < 0

/-- Definitional characterization of `IsPoleAtLCS`. -/
theorem isPoleAtLCS_iff [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ} :
    IsPoleAtLCS f ξ₀ ↔ lcsMeromorphicOrderAt f ξ₀ < 0 :=
  Iff.rfl

/-- `ξ₀` is a **pole of order `k`** (`k : ℕ`) of `f : ℂ → E` if `0 < k` and
`lcsMeromorphicOrderAt f ξ₀ = -k`. -/
def IsPoleOfOrderAtLCS [QuasiCompleteSpace ℂ E] (f : ℂ → E) (ξ₀ : ℂ) (k : ℕ) : Prop :=
  0 < k ∧ lcsMeromorphicOrderAt f ξ₀ = ((-(k : ℤ) : ℤ) : WithTop ℤ)

/-- Definitional characterization of `IsPoleOfOrderAtLCS`. -/
theorem isPoleOfOrderAtLCS_iff [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ} {k : ℕ} :
    IsPoleOfOrderAtLCS f ξ₀ k ↔
      0 < k ∧ lcsMeromorphicOrderAt f ξ₀ = ((-(k : ℤ) : ℤ) : WithTop ℤ) :=
  Iff.rfl

/-- Every pole of order `k` is a pole. -/
theorem IsPoleOfOrderAtLCS.isPoleAtLCS [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ} {k : ℕ}
    (hp : IsPoleOfOrderAtLCS f ξ₀ k) : IsPoleAtLCS f ξ₀ := by
  rw [IsPoleAtLCS, hp.2, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  have hk : 0 < k := hp.1
  omega

/-- Every pole has a unique positive natural-number pole order `k`. -/
theorem IsPoleAtLCS.exists_order [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (hp : IsPoleAtLCS f ξ₀) :
    ∃ k : ℕ, IsPoleOfOrderAtLCS f ξ₀ k := by
  cases hord : lcsMeromorphicOrderAt f ξ₀ with
  | top =>
    rw [IsPoleAtLCS, hord] at hp
    exact absurd hp (not_lt_of_ge le_top)
  | coe n =>
    rw [IsPoleAtLCS, hord, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hp
    refine ⟨(-n).toNat, by omega, ?_⟩
    rw [hord, WithTop.coe_eq_coe]
    omega

/-! ### Global meromorphy pairs and the complex vector space `MeromorphicLCS` -/

/-- On an open set `Ω ⊆ ℂ`, a function `f : ℂ → E` is meromorphic on `Ω` if and only if there
exists a closed discrete singular subset `D ⊆ Ω` such that `(f, D)` is a meromorphic pair on `Ω`. -/
theorem isMeromorphicOnLCS_iff_exists_pair [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    IsMeromorphicOnLCS f Ω ↔ ∃ D : Set ℂ, IsMeromorphicPairOn f D Ω := by
  constructor
  · intro hf
    let D : Set ℂ := {z ∈ Ω | ¬ DifferentiableAt ℂ f z}
    have hD_sub : D ⊆ Ω := fun _ hz ↦ hz.1
    have hD_codisc : Dᶜ ∈ Filter.codiscreteWithin Ω := by
      rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
      intro ξ₀ hξ₀
      obtain ⟨r, hr, hdiff⟩ := (hf ξ₀ hξ₀).exists_ball_differentiableOn
      have hopen : IsOpen (Metric.ball ξ₀ r \ {ξ₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hmem : Metric.ball ξ₀ r \ {ξ₀} ∈ 𝓝[≠] ξ₀ := by
        rw [mem_nhdsWithin]
        exact ⟨Metric.ball ξ₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr, Subset.rfl⟩
      filter_upwards [hmem] with z hz
      exact Or.inl fun hzD ↦ hzD.2 (hdiff.differentiableAt (hopen.mem_nhds hz))
    have hf_off : DifferentiableOn ℂ f (Ω \ D) := fun z hz ↦ by
      have hda : DifferentiableAt ℂ f z := by
        by_contra hnd
        exact hz.2 ⟨hz.1, hnd⟩
      exact hda.differentiableWithinAt
    exact ⟨D, hD_sub, hD_codisc, hf_off, fun ξ₀ hξ₀ ↦ hf ξ₀ hξ₀.1⟩
  · rintro ⟨D, -, hD_codisc, hf_off, hf_D⟩ ξ₀ hξ₀
    by_cases hξD : ξ₀ ∈ D
    · exact hf_D ξ₀ hξD
    · have h1 : Dᶜ ∪ Ωᶜ ∈ 𝓝[≠] ξ₀ :=
        (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hD_codisc) ξ₀ hξ₀
      have h2 : Ω ∈ 𝓝[≠] ξ₀ := nhdsWithin_le_nhds (hΩ.mem_nhds hξ₀)
      have hD_nhds : Dᶜ ∈ 𝓝[≠] ξ₀ := by
        filter_upwards [h1, h2] with z hz₁ hz₂
        exact hz₁.resolve_right (not_not.2 hz₂)
      rw [mem_nhdsWithin] at hD_nhds
      obtain ⟨V, hV, hξV, hVsub⟩ := hD_nhds
      have hUV : Ω ∩ V ⊆ Ω \ D := by
        intro z ⟨hzΩ, hzV⟩
        refine ⟨hzΩ, ?_⟩
        rcases eq_or_ne z ξ₀ with rfl | hne
        · exact hξD
        · exact hVsub ⟨hzV, hne⟩
      exact isMeromorphicAtLCS_of_differentiableOn (hΩ.inter hV) ⟨hξ₀, hξV⟩ (hf_off.mono hUV)

/-- Sum of two meromorphic functions on `Ω` is meromorphic on `Ω`. -/
theorem IsMeromorphicOnLCS.add [QuasiCompleteSpace ℂ E] {f₁ f₂ : ℂ → E} {Ω : Set ℂ}
    (hf₁ : IsMeromorphicOnLCS f₁ Ω) (hf₂ : IsMeromorphicOnLCS f₂ Ω) :
    IsMeromorphicOnLCS (fun z ↦ f₁ z + f₂ z) Ω :=
  fun w hw ↦ (hf₁ w hw).add (hf₂ w hw)

/-- Scalar multiple of a meromorphic function on `Ω` is meromorphic on `Ω`. -/
theorem IsMeromorphicOnLCS.const_smul [QuasiCompleteSpace ℂ E] (c : ℂ) {f : ℂ → E} {Ω : Set ℂ}
    (hf : IsMeromorphicOnLCS f Ω) :
    IsMeromorphicOnLCS (fun z ↦ c • f z) Ω :=
  fun w hw ↦ (hf w hw).const_smul c

end Meromorphic

section MeromorphicSpace

/-- The **complex vector space `ℳ(Ω, E)`** of meromorphic `E`-valued functions on `Ω ⊆ ℂ`,
defined as the `ℂ`-submodule of `Filter.Germ (Filter.codiscreteWithin Ω) E` consisting of
codiscrete equivalence classes of functions meromorphic on `Ω`. -/
def MeromorphicLCS (Ω : Set ℂ) (E : Type*)
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace ℂ E] :
    Submodule ℂ (Filter.Germ (Filter.codiscreteWithin Ω) E) where
  carrier := {Φ | ∃ f : ℂ → E, IsMeromorphicOnLCS f Ω ∧
    (f : Filter.Germ (Filter.codiscreteWithin Ω) E) = Φ}
  zero_mem' := ⟨fun _ ↦ 0, fun ξ₀ _ ↦ isMeromorphicAtLCS_const 0 ξ₀, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
    exact ⟨fun z ↦ f₁ z + f₂ z, fun ξ₀ hξ₀ ↦ (hf₁ ξ₀ hξ₀).add (hf₂ ξ₀ hξ₀), rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨fun z ↦ c • f z, fun ξ₀ hξ₀ ↦ (hf ξ₀ hξ₀).const_smul c, rfl⟩

end MeromorphicSpace

section Meromorphic

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

namespace MeromorphicLCS

variable [QuasiCompleteSpace ℂ E] {Ω : Set ℂ}

/-- Carrier membership characterization for `MeromorphicLCS`. -/
theorem mem_iff {Φ : Filter.Germ (Filter.codiscreteWithin Ω) E} :
    Φ ∈ MeromorphicLCS Ω E ↔
      ∃ f : ℂ → E, IsMeromorphicOnLCS f Ω ∧
        (f : Filter.Germ (Filter.codiscreteWithin Ω) E) = Φ :=
  Iff.rfl

/-- On an open set `Ω`, a function's codiscrete germ belongs to `MeromorphicLCS Ω E` iff it is
meromorphic on `Ω`. -/
@[simp]
theorem coe_mem_iff (hΩ : IsOpen Ω) {f : ℂ → E} :
    (f : Filter.Germ (Filter.codiscreteWithin Ω) E) ∈ MeromorphicLCS Ω E ↔
      IsMeromorphicOnLCS f Ω := by
  refine ⟨fun h ↦ ?_, fun hf ↦ ⟨f, hf, rfl⟩⟩
  obtain ⟨g, hg, hgf⟩ := h
  exact hg.congr_codiscreteWithin hΩ (Filter.Germ.coe_eq.1 hgf)

/-- Construct an element of `MeromorphicLCS Ω E` from a meromorphic function `f : ℂ → E`. -/
def ofMeromorphic (f : ℂ → E) (hf : IsMeromorphicOnLCS f Ω) : MeromorphicLCS Ω E :=
  ⟨(f : Filter.Germ (Filter.codiscreteWithin Ω) E), ⟨f, hf, rfl⟩⟩

/-- Underlying codiscrete germ of `MeromorphicLCS.ofMeromorphic f hf`. -/
@[simp]
theorem coe_ofMeromorphic (f : ℂ → E) (hf : IsMeromorphicOnLCS f Ω) :
    ((ofMeromorphic f hf : MeromorphicLCS Ω E) :
      Filter.Germ (Filter.codiscreteWithin Ω) E) = f := by
  rfl

/-- Two meromorphic functions define the same element of `MeromorphicLCS Ω E` iff they agree
along `Filter.codiscreteWithin Ω`. -/
@[simp]
theorem ofMeromorphic_eq_iff {f₁ f₂ : ℂ → E} {hf₁ : IsMeromorphicOnLCS f₁ Ω}
    {hf₂ : IsMeromorphicOnLCS f₂ Ω} :
    ofMeromorphic f₁ hf₁ = ofMeromorphic f₂ hf₂ ↔ f₁ =ᶠ[Filter.codiscreteWithin Ω] f₂ := by
  rw [Subtype.ext_iff, coe_ofMeromorphic, coe_ofMeromorphic, Filter.Germ.coe_eq]

/-- Every element of `MeromorphicLCS Ω E` admits a meromorphic representative on `Ω`. -/
theorem exists_ofMeromorphic (Φ : MeromorphicLCS Ω E) :
    ∃ (f : ℂ → E) (hf : IsMeromorphicOnLCS f Ω), ofMeromorphic f hf = Φ := by
  obtain ⟨f, hf, hΦ⟩ := Φ.2
  exact ⟨f, hf, Subtype.ext hΦ⟩

/-- Addition of meromorphic representatives in `MeromorphicLCS Ω E`. -/
@[simp]
theorem ofMeromorphic_add {f₁ f₂ : ℂ → E} (hf₁ : IsMeromorphicOnLCS f₁ Ω)
    (hf₂ : IsMeromorphicOnLCS f₂ Ω) :
    ofMeromorphic f₁ hf₁ + ofMeromorphic f₂ hf₂ =
      ofMeromorphic (fun z ↦ f₁ z + f₂ z) (hf₁.add hf₂) := by
  rfl

/-- Scalar multiplication of a meromorphic representative in `MeromorphicLCS Ω E`. -/
@[simp]
theorem ofMeromorphic_smul (c : ℂ) {f : ℂ → E} (hf : IsMeromorphicOnLCS f Ω) :
    c • ofMeromorphic f hf =
      ofMeromorphic (fun z ↦ c • f z) (hf.const_smul c) := by
  rfl

/-- Post-composition by a continuous `ℂ`-linear operator `T : E →L[ℂ] F` induces a `ℂ`-linear map
`MeromorphicLCS Ω E →ₗ[ℂ] MeromorphicLCS Ω F`. -/
def map {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    [T2Space F] [QuasiCompleteSpace ℂ F] (T : E →L[ℂ] F) :
    MeromorphicLCS Ω E →ₗ[ℂ] MeromorphicLCS Ω F where
  toFun Φ :=
    ⟨Filter.Germ.map T Φ.1, by
      obtain ⟨f, hf, hΦ⟩ := Φ.2
      exact ⟨fun z ↦ T (f z), hf.comp_clm T, by rw [← hΦ]; rfl⟩⟩
  map_add' Φ₁ Φ₂ := by
    obtain ⟨f₁, hf₁, rfl⟩ := exists_ofMeromorphic Φ₁
    obtain ⟨f₂, hf₂, rfl⟩ := exists_ofMeromorphic Φ₂
    apply Subtype.ext
    change ((fun z ↦ T (f₁ z + f₂ z)) : Filter.Germ (Filter.codiscreteWithin Ω) F) =
      ((fun z ↦ T (f₁ z) + T (f₂ z)) : Filter.Germ (Filter.codiscreteWithin Ω) F)
    exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun z ↦ map_add T (f₁ z) (f₂ z))
  map_smul' c Φ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofMeromorphic Φ
    apply Subtype.ext
    change ((fun z ↦ T (c • f z)) : Filter.Germ (Filter.codiscreteWithin Ω) F) =
      ((fun z ↦ c • T (f z)) : Filter.Germ (Filter.codiscreteWithin Ω) F)
    exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun z ↦ map_smul T c (f z))

/-- Evaluating `MeromorphicLCS.map T` on a representative `ofMeromorphic f hf`. -/
@[simp]
theorem map_ofMeromorphic {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℂ F]
    [LocallyConvexSpace ℝ F] [T2Space F] [QuasiCompleteSpace ℂ F] (T : E →L[ℂ] F) (f : ℂ → E)
    (hf : IsMeromorphicOnLCS f Ω) :
    map T (ofMeromorphic f hf) = ofMeromorphic (fun z ↦ T (f z)) (hf.comp_clm T) := by
  rfl

end MeromorphicLCS

/-! ### Contour and circle integral formulas for Laurent coefficients -/

/-- **Contour integral formula for Laurent coefficients**: let `Ω ⊆ ℂ` be open, `f : ℂ → E`
meromorphic on `Ω` and holomorphic on `Ω \ S` for a finite set `S : Finset ℂ`, `ξ₀ ∈ Ω`, and
`γ : ℝ → ℂ` a closed piecewise-`C¹` null-homologous curve in `Ω` avoiding `S ∪ {ξ₀}` with
winding number `1` about `ξ₀` and `0` about every `s ∈ S \ {ξ₀}`. Then for every `k : ℤ`,
`lcsLaurentCoeff f ξ₀ k` equals
`(2πi)⁻¹ • lcsContourIntegral (fun z ↦ (z - ξ₀) ^ (-(k + 1)) • f z) γ a b`. -/
theorem lcsLaurentCoeff_eq_two_pi_I_inv_smul_lcsContourIntegral [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} {S : Finset ℂ} {ξ₀ : ℂ} (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω)
    (hf_mero : IsMeromorphicOnLCS f Ω) (hf_hol : DifferentiableOn ℂ f (Ω \ (S : Set ℂ)))
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγΩ : ∀ t ∈ Set.uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b)
    (hoff_S : ∀ t ∈ Set.uIcc a b, γ t ∉ (S : Set ℂ))
    (hoff_ξ₀ : ∀ t ∈ Set.uIcc a b, γ t ≠ ξ₀)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b Ω)
    (hwind_ξ₀ : TauCeti.Contour.windingNumber γ a b ξ₀ = 1)
    (hwind_other : ∀ s ∈ S, s ≠ ξ₀ → TauCeti.Contour.windingNumber γ a b s = 0)
    (k : ℤ) :
    lcsLaurentCoeff f ξ₀ k =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        lcsContourIntegral (fun z ↦ (z - ξ₀) ^ (-(k + 1)) • f z) γ a b := by
  classical
  have hcont_f : ContinuousOn (fun z ↦ (z - ξ₀) ^ (-(k + 1)) • f z) (γ '' Set.uIcc a b) := by
    refine ContinuousOn.smul ?_ ?_
    · refine (continuousOn_id.sub continuousOn_const).zpow₀ _ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact Or.inl (sub_ne_zero.2 (hoff_ξ₀ t ht))
    · refine hf_hol.continuousOn.mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hγΩ t ht, hoff_S t ht⟩
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_smul, map_lcsContourIntegral hγ hcont_f ℓ,
    map_lcsLaurentCoeff_eq_residue (hf_mero ξ₀ hξ₀) ℓ k]
  let S' : Finset ℂ := insert ξ₀ S
  have hdiff_S' : DifferentiableOn ℂ (fun z ↦ (z - ξ₀) ^ (-(k + 1)) * ℓ (f z))
      (Ω \ (S' : Set ℂ)) := by
    have hopen : IsOpen (Ω \ (S' : Set ℂ)) := hΩ.sdiff S'.finite_toSet.isClosed
    refine DifferentiableOn.fun_mul ?_ ?_
    · intro z hz
      have hne : z - ξ₀ ≠ 0 :=
        sub_ne_zero.2 fun hzeq ↦ hz.2 (Finset.mem_coe.2 (by simp [S', hzeq]))
      exact ((analyticAt_id.sub analyticAt_const).zpow hne).differentiableAt.differentiableWithinAt
    · refine differentiableOn_clm_comp_of_isOpen ℓ hopen ?_
      exact hf_hol.mono fun z hz ↦
        ⟨hz.1, fun hzS ↦ hz.2 (Finset.mem_coe.2 (Finset.mem_insert_of_mem hzS))⟩
  have hmero_S' : ∀ s ∈ S', s ∈ Ω →
      MeromorphicAt (fun z ↦ (z - ξ₀) ^ (-(k + 1)) * ℓ (f z)) s := by
    intro s _ hsΩ
    exact (by fun_prop : MeromorphicAt (fun z ↦ (z - ξ₀) ^ (-(k + 1))) s).mul
      ((hf_mero s hsΩ).meromorphicAt_strongDual ℓ)
  have hoff_S' : ∀ t ∈ Set.uIcc a b, γ t ∉ (S' : Set ℂ) := by
    intro t ht hmem
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hmem) with h1 | h2
    · exact hoff_ξ₀ t ht h1
    · exact hoff_S t ht (Finset.mem_coe.2 h2)
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hΩ hdiff_S' hmero_S'
    hγ hγΩ hclosed hoff_S' hnull
  have hsum : (∑ s ∈ S', TauCeti.Contour.windingNumber γ a b s *
      TauCeti.Contour.residue (fun z ↦ (z - ξ₀) ^ (-(k + 1)) * ℓ (f z)) s) =
      TauCeti.Contour.residue (fun z ↦ (z - ξ₀) ^ (-(k + 1)) * ℓ (f z)) ξ₀ := by
    rw [Finset.sum_eq_single ξ₀]
    · rw [hwind_ξ₀, one_mul]
    · intro s hs hne
      have hsS : s ∈ S := (Finset.mem_insert.1 hs).resolve_left hne
      rw [hwind_other s hsS hne, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_insert_self ξ₀ S) hnot
  rw [hsum] at hres
  have hint_eq :
      (∫ t in a..b, deriv γ t • ℓ ((γ t - ξ₀) ^ (-(k + 1)) • f (γ t))) =
        ∫ t in a..b, deriv γ t • ((γ t - ξ₀) ^ (-(k + 1)) * ℓ (f (γ t))) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [map_smul, smul_eq_mul]
  rw [hint_eq, hres, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- **Circle integral formula for Laurent coefficients**: if `Ω ⊆ ℂ` is open,
`Metric.closedBall ξ₀ R ⊆ Ω` (`R > 0`), and `f : ℂ → E` is meromorphic at `ξ₀` and holomorphic on
`Ω \ {ξ₀}`, then for every `k : ℤ`, `lcsLaurentCoeff f ξ₀ k` equals
`(2πi)⁻¹ • lcsCircleIntegral (fun z ↦ (z - ξ₀) ^ (-(k + 1)) • f z) ξ₀ R`. -/
theorem lcsLaurentCoeff_eq_two_pi_I_inv_smul_lcsCircleIntegral [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} {ξ₀ : ℂ} {R : ℝ} (hΩ : IsOpen Ω) (hR : 0 < R)
    (hcb : Metric.closedBall ξ₀ R ⊆ Ω)
    (hf_mero : IsMeromorphicAtLCS f ξ₀)
    (hf_hol : DifferentiableOn ℂ f (Ω \ {ξ₀})) (k : ℤ) :
    lcsLaurentCoeff f ξ₀ k =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        lcsCircleIntegral (fun z ↦ (z - ξ₀) ^ (-(k + 1)) • f z) ξ₀ R := by
  have hsphere_sub : Metric.sphere ξ₀ |R| ⊆ Ω \ {ξ₀} := by
    intro z hz
    rw [abs_of_pos hR, Metric.mem_sphere, dist_eq_norm] at hz
    refine ⟨hcb (Metric.mem_closedBall.2 (by rw [dist_eq_norm, hz])), ?_⟩
    intro hzeq; rw [Set.mem_singleton_iff] at hzeq; subst hzeq; simp at hz; linarith
  have hcont : ContinuousOn (fun z ↦ (z - ξ₀) ^ (-(k + 1)) • f z) (Metric.sphere ξ₀ |R|) := by
    refine ContinuousOn.smul ?_ (hf_hol.continuousOn.mono hsphere_sub)
    exact (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz ↦
      Or.inl (sub_ne_zero.2 (Set.notMem_singleton_iff.1 (hsphere_sub hz).2))
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_smul, map_lcsCircleIntegral hcont ℓ, map_lcsLaurentCoeff_eq_residue hf_mero ℓ k]
  have hopen_diff : IsOpen (Ω \ {ξ₀}) := hΩ.sdiff isClosed_singleton
  have hmero_prod : MeromorphicOn (fun z ↦ (z - ξ₀) ^ (-(k + 1)) * ℓ (f z))
      (Metric.closedBall ξ₀ R) := by
    intro z hz
    have hpow : MeromorphicAt (fun w ↦ (w - ξ₀) ^ (-(k + 1))) z := by fun_prop
    have hℓf : MeromorphicAt (fun w ↦ ℓ (f w)) z := by
      rcases eq_or_ne z ξ₀ with rfl | hne
      · exact hf_mero.meromorphicAt_strongDual ℓ
      · exact ((differentiableOn_clm_comp_of_isOpen ℓ hopen_diff hf_hol).analyticAt
          (hopen_diff.mem_nhds ⟨hcb hz, hne⟩)).meromorphicAt
    exact hpow.mul hℓf
  have hsupp : ∀ z ∈ Metric.closedBall ξ₀ R,
      meromorphicOrderAt (fun w ↦ (w - ξ₀) ^ (-(k + 1)) * ℓ (f w)) z < 0 →
        z ∈ ({ξ₀} : Finset ℂ) := by
    intro z hz hlt
    rw [Finset.mem_singleton]
    by_contra hne
    have hℓ_an : AnalyticAt ℂ (fun w ↦ ℓ (f w)) z :=
      (differentiableOn_clm_comp_of_isOpen ℓ hopen_diff hf_hol).analyticAt
        (hopen_diff.mem_nhds ⟨hcb hz, hne⟩)
    have hp_an : AnalyticAt ℂ (fun w ↦ (w - ξ₀) ^ (-(k + 1))) z :=
      (analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.2 hne)
    exact absurd (hp_an.mul hℓ_an).meromorphicOrderAt_nonneg hlt.not_ge
  have hct := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR {ξ₀}
    hmero_prod (by simp [Metric.mem_ball_self hR]) hsupp
  rw [Finset.sum_singleton] at hct
  have hci_eq :
      (∮ z in C(ξ₀, R), ℓ ((z - ξ₀) ^ (-(k + 1)) • f z)) =
        ∮ z in C(ξ₀, R), (z - ξ₀) ^ (-(k + 1)) * ℓ (f z) :=
    circleIntegral.integral_congr hR.le fun z _ ↦ by simp [map_smul, smul_eq_mul]
  rw [hci_eq, hct, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

end Meromorphic

end LocallyConvex
