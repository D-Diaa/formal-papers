/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Global Generating-Function Extensions of Exact Monotone Twist Maps

This module develops general smooth fiberwise inversion, cutoff blending, and global
generating-function extension for exact area-preserving monotone twist maps of the cylinder cover
`ℝ × ℝ`:

- **Smooth global and fiberwise inversion**: `exists_smooth_global_inv`,
  `exists_smooth_fiber_inv_strip`, and `exists_smooth_global_fiber_inv`, proved via `TauCeti`'s
  joint implicit function theorem.
- **Smooth cutoff blending and local generating-function perturbation**:
  `exists_smooth_blend_bump` and `exists_local_gen_fun_diff`, constructing the local generating
  function `h_loc(x, x') = S(x, y_loc(x, x'))` and controlling `C^0`, `C^1`, and mixed `C^2`
  deviations from the integrable reference generating function `h₀(x, x') = ∫_0^{x' - x} α⁻¹`.
- **Global exact monotone twist extension**: `exists_global_exact_twist_extension`, extending any
  sufficiently `C^{max 1 K}`-close `2π`-equivariant exact map `(T, S)` on a strip
  `ℝ × (a_out, b_out)` to a global `C^∞` exact monotone twist map `(F_glob, S_glob)` on `ℝ × ℝ`
  with prescribed twist constant `β_glob ∈ (0, β_lo)` that agrees identically with `T` on the
  inner strip `ℝ × (a_core, b_core)` and preserves the `C^K` proximity bound there.

## Main declarations

- `PaperLib.Dynamics.Hamiltonian.TwistMap.exists_smooth_global_inv`
- `PaperLib.Dynamics.Hamiltonian.TwistMap.exists_smooth_fiber_inv_strip`
- `PaperLib.Dynamics.Hamiltonian.TwistMap.exists_smooth_global_fiber_inv`
- `PaperLib.Dynamics.Hamiltonian.TwistMap.exists_smooth_blend_bump`
- `PaperLib.Dynamics.Hamiltonian.TwistMap.exists_local_gen_fun_diff`
- `PaperLib.Dynamics.Hamiltonian.TwistMap.exists_global_exact_twist_extension`

## References

- J. Moser, *On invariant curves of area-preserving mappings of an annulus*, *Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II* (1962), 1–20.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications **54**, Cambridge University Press, 1995,
  Chapter 9.
-/

public section

namespace PaperLib.Dynamics.Hamiltonian.TwistMap

open Filter Function MeasureTheory Set Topology

/-! ### Section 1: Global and fiberwise smooth inversion lemmas -/

/-- Global `C^∞` inverse of a `C^∞` function `f : ℝ → ℝ` with uniformly positive derivative. -/
theorem exists_smooth_global_inv {f : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_deriv : ∀ y : ℝ, c₀ ≤ deriv f y) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ y : ℝ, g (f y) = y) ∧
      (∀ t : ℝ, f (g t) = t) ∧
      (∀ t : ℝ, deriv g t = (deriv f (g t))⁻¹) := by
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by simp)
  have hf_mono : StrictMono f := strictMono_of_deriv_pos fun y ↦ hc₀.trans_le (hf_deriv y)
  have hf_surj : Surjective f := by
    intro t
    have hhi : ∃ b : ℝ, t ≤ f b := by
      refine ⟨max 0 ((t - f 0) / c₀), ?_⟩
      set b : ℝ := max 0 ((t - f 0) / c₀)
      have hb0 : 0 ≤ b := le_max_left _ _
      rcases eq_or_lt_of_le hb0 with h0 | hpos
      · have hle : (t - f 0) / c₀ ≤ b := le_max_right _ _
        rw [← h0] at hle
        have := (div_le_iff₀ hc₀).mp hle
        rw [← h0]; linarith
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hpos hf_diff.continuous.continuousOn
          fun u _ ↦ hf_diff.differentiableAt.differentiableWithinAt
        have hslope : c₀ ≤ (f b - f 0) / (b - 0) := hc ▸ hf_deriv c
        have h1 : c₀ * b ≤ f b - f 0 := by
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < b - 0)).mp hslope
          linarith
        have h2 : (t - f 0) / c₀ ≤ b := le_max_right _ _
        have h3 : t - f 0 ≤ c₀ * b := by
          have := (div_le_iff₀ hc₀).mp h2
          linarith
        linarith
    have hlo : ∃ a : ℝ, f a ≤ t := by
      refine ⟨min 0 ((t - f 0) / c₀), ?_⟩
      set a : ℝ := min 0 ((t - f 0) / c₀)
      have ha0 : a ≤ 0 := min_le_left _ _
      rcases eq_or_lt_of_le ha0 with h0 | hneg
      · have hge : a ≤ (t - f 0) / c₀ := min_le_right _ _
        rw [h0] at hge
        have := (le_div_iff₀ hc₀).mp hge
        rw [h0]; linarith
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hneg hf_diff.continuous.continuousOn
          fun u _ ↦ hf_diff.differentiableAt.differentiableWithinAt
        have hslope : c₀ ≤ (f 0 - f a) / (0 - a) := hc ▸ hf_deriv c
        have h1 : c₀ * (-a) ≤ f 0 - f a := by
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < 0 - a)).mp hslope
          linarith
        have h2 : a ≤ (t - f 0) / c₀ := min_le_right _ _
        have h3 : c₀ * a ≤ t - f 0 := by
          have := (le_div_iff₀ hc₀).mp h2
          linarith
        linarith
    obtain ⟨a, ha⟩ := hlo
    obtain ⟨b, hb⟩ := hhi
    have hab : a ≤ b := hf_mono.le_iff_le.mp (ha.trans hb)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hf_diff.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx⟩
  let g : ℝ → ℝ := Function.invFun f
  have hleft : ∀ y : ℝ, g (f y) = y := Function.leftInverse_invFun hf_mono.injective
  have hright : ∀ t : ℝ, f (g t) = t := Function.rightInverse_invFun hf_surj
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    set y : ℝ := g t
    let F : ℝ × ℝ → ℝ := fun p ↦ f p.2
    have hF_cd : ContDiffAt ℝ (⊤ : ℕ∞) F (0, y) := (hf_cd.comp contDiff_snd).contDiffAt
    have dfu : HasStrictFDerivAt F (fderiv ℝ F (0, y)) (0, y) :=
      hF_cd.hasStrictFDerivAt_fderiv (by simp)
    have hval : (fderiv ℝ F (0, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = deriv f y := by
      have hF1 : DifferentiableAt ℝ F (0, y) := hF_cd.differentiableAt (by simp)
      simpa [F] using (TauCeti.hasDerivAt_slice_right hF1).deriv.symm
    have if₂u : (fderiv ℝ F (0, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
      ⟨Units.mk0 _ (hval ▸ (hc₀.trans_le (hf_deriv y)).ne') • ContinuousLinearEquiv.refl ℝ ℝ,
        ContinuousLinearMap.ext_ring (by simp)⟩
    have hev : (fun p : ℝ × ℝ ↦ g p.2) =ᶠ[𝓝 (0, F (0, y))]
        dfu.jointImplicitFunctionOfProdDomain if₂u :=
      dfu.eventuallyEq_jointImplicitFunctionOfProdDomain if₂u
        (Eventually.of_forall fun v ↦ hleft v.2)
    have hFt : F (0, y) = t := hright t
    have hcd := (dfu.contDiffAt_jointImplicitFunctionOfProdDomain if₂u hF_cd).congr_of_eventuallyEq
      hev
    rw [hFt] at hcd
    exact hcd.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hg_deriv : ∀ t : ℝ, deriv g t = (deriv f (g t))⁻¹ := by
    intro t
    have h1 := ((hf_diff (g t)).hasDerivAt.comp t ((hg_cd.differentiable (by simp)) t).hasDerivAt)
    have h2 : HasDerivAt (f ∘ g) 1 t := by
      have heq : f ∘ g = id := funext hright
      rw [heq]; exact hasDerivAt_id t
    have hmul : deriv f (g t) * deriv g t = 1 := h1.unique h2
    exact eq_inv_of_mul_eq_one_right hmul
  exact ⟨g, hg_cd, hleft, hright, hg_deriv⟩

/-- Smooth fiberwise inversion of `y ↦ X (x, y)` on a diagonal strip
`W = {p : ℝ × ℝ | p.2 - p.1 ∈ Set.Ioo c₁ c₂}` for a `P`-equivariant smooth function `X` with
uniformly positive vertical derivative `β > 0`. -/
theorem exists_smooth_fiber_inv_strip
    {X : ℝ × ℝ → ℝ} {a b a' b' c₁ c₂ β P : ℝ}
    (haa : a < a') (hab' : a' < b') (hbb : b' < b) (hβ : 0 < β)
    (hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X ((Set.univ : Set ℝ) ×ˢ Set.Ioo a b))
    (hX_deriv : ∀ x : ℝ, ∀ y ∈ Set.Ioo a b, β ≤ deriv (fun y' ↦ X (x, y')) y)
    (hX_lo : ∀ x : ℝ, X (x, a') < x + c₁)
    (hX_hi : ∀ x : ℝ, x + c₂ < X (x, b'))
    (hX_per : ∀ x : ℝ, ∀ y ∈ Set.Ioo a b, X (x + P, y) = X (x, y) + P) :
    let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 - p.1 ∈ Set.Ioo c₁ c₂}
    ∃ y_inv : ℝ × ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) y_inv W ∧
      (∀ p ∈ W, y_inv p ∈ Set.Ioo a' b' ∧ X (p.1, y_inv p) = p.2) ∧
      (∀ x y : ℝ, y ∈ Set.Ioo a b → X (x, y) - x ∈ Set.Ioo c₁ c₂ → y_inv (x, X (x, y)) = y) ∧
      (∀ p ∈ W, y_inv (p.1 + P, p.2 + P) = y_inv p) ∧
      (∀ p ∈ W, deriv (fun x' ↦ y_inv (p.1, x')) p.2 =
        (deriv (fun y' ↦ X (p.1, y')) (y_inv p))⁻¹) := by
  dsimp only
  let U : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo a b
  let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 - p.1 ∈ Set.Ioo c₁ c₂}
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hW_open : IsOpen W := isOpen_Ioo.preimage (continuous_snd.sub continuous_fst)
  have hmono : ∀ x : ℝ, StrictMonoOn (fun y ↦ X (x, y)) (Set.Ioo a b) := by
    intro x
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (hX_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨trivial, hy⟩) fun y hy ↦ ?_
    rw [interior_Ioo] at hy
    exact hβ.trans_le (hX_deriv x y hy)
  have hex : ∀ p : ℝ × ℝ, p ∈ W → ∃ y ∈ Set.Ioo a' b', X (p.1, y) = p.2 := by
    rintro ⟨x, x'⟩ ⟨hx1, hx2⟩
    have hcont : ContinuousOn (fun y ↦ X (x, y)) (Set.Icc a' b') :=
      hX_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨trivial, by linarith [hy.1], by linarith [hy.2]⟩
    exact intermediate_value_Ioo hab'.le hcont ⟨by linarith [hX_lo x], by linarith [hX_hi x]⟩
  let y_inv : ℝ × ℝ → ℝ := fun p ↦
    if hp : p ∈ W then (hex p hp).choose else (a' + b') / 2
  have hy_spec : ∀ p ∈ W, y_inv p ∈ Set.Ioo a' b' ∧ X (p.1, y_inv p) = p.2 := by
    intro p hp
    simp only [y_inv, hp, ↓reduceDIte]
    exact (hex p hp).choose_spec
  have hy_left : ∀ x y : ℝ, y ∈ Set.Ioo a b → X (x, y) - x ∈ Set.Ioo c₁ c₂ →
      y_inv (x, X (x, y)) = y := by
    intro x y hy hW
    have hs := hy_spec (x, X (x, y)) hW
    exact (hmono x).injOn ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩ hy hs.2
  have hy_per : ∀ p ∈ W, y_inv (p.1 + P, p.2 + P) = y_inv p := by
    intro p hp
    have hs := hy_spec p hp
    have hmem : y_inv p ∈ Set.Ioo a b := ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
    have hp' : (p.1 + P, p.2 + P) ∈ W := by
      change (p.2 + P) - (p.1 + P) ∈ Set.Ioo c₁ c₂
      simpa [W] using hp
    have hXeq : X (p.1 + P, y_inv p) = p.2 + P := by
      rw [hX_per p.1 (y_inv p) hmem, hs.2]
    have h1 := hy_left (p.1 + P) (y_inv p) hmem (by rw [hXeq]; exact hp')
    rwa [hXeq] at h1
  have hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_inv W := by
    intro p hp
    have hs := hy_spec p hp
    set u : ℝ × ℝ := (p.1, y_inv p)
    have huU : u ∈ U := ⟨trivial, by linarith [hs.1.1], by linarith [hs.1.2]⟩
    have hXat : ContDiffAt ℝ (⊤ : ℕ∞) X u := hX_cd.contDiffAt (hU_open.mem_nhds huU)
    have dfu : HasStrictFDerivAt X (fderiv ℝ X u) u := hXat.hasStrictFDerivAt_fderiv (by simp)
    have hval : (fderiv ℝ X u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
        deriv (fun y' ↦ X (p.1, y')) (y_inv p) := by
      simpa [u] using (TauCeti.hasDerivAt_slice_right (hXat.differentiableAt (by simp))).deriv.symm
    have if₂u : (fderiv ℝ X u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
      ⟨Units.mk0 _ (hval ▸ (hβ.trans_le (hX_deriv p.1 (y_inv p) huU.2)).ne') •
        ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext_ring (by simp)⟩
    have hcont_at : ContinuousAt (fun v : ℝ × ℝ ↦ X v - v.1) u :=
      hXat.continuousAt.sub continuous_fst.continuousAt
    have hpre_nhds : (fun v : ℝ × ℝ ↦ X v - v.1) ⁻¹' Set.Ioo c₁ c₂ ∈ 𝓝 u :=
      hcont_at.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa [u, hs.2, W] using hp))
    have hev_left : ∀ᶠ v in 𝓝 u, y_inv (v.1, X v) = v.2 := by
      filter_upwards [hU_open.mem_nhds huU, hpre_nhds] with v hvU hvW
      exact hy_left v.1 v.2 hvU.2 hvW
    have hev : y_inv =ᶠ[𝓝 (u.1, X u)] dfu.jointImplicitFunctionOfProdDomain if₂u :=
      dfu.eventuallyEq_jointImplicitFunctionOfProdDomain if₂u hev_left
    have hu_eq : (u.1, X u) = p := Prod.ext rfl hs.2
    have hcd := (dfu.contDiffAt_jointImplicitFunctionOfProdDomain if₂u hXat).congr_of_eventuallyEq
      hev
    rw [hu_eq] at hcd
    exact hcd.contDiffWithinAt
  have hy_deriv : ∀ p ∈ W, deriv (fun x' ↦ y_inv (p.1, x')) p.2 =
      (deriv (fun y' ↦ X (p.1, y')) (y_inv p))⁻¹ := by
    intro p hp
    have hs := hy_spec p hp
    have huU : (p.1, y_inv p) ∈ U := ⟨trivial, by linarith [hs.1.1], by linarith [hs.1.2]⟩
    have hX_diff : DifferentiableAt ℝ (fun y' ↦ X (p.1, y')) (y_inv p) :=
      (TauCeti.hasDerivAt_slice_right ((hX_cd.contDiffAt (hU_open.mem_nhds huU)).differentiableAt
        (by simp))).differentiableAt
    have hy_diff : DifferentiableAt ℝ (fun x' ↦ y_inv (p.1, x')) p.2 :=
      (TauCeti.hasDerivAt_slice_right ((hy_cd.contDiffAt (hW_open.mem_nhds hp)).differentiableAt
        (by simp))).differentiableAt
    have hcomp := hX_diff.hasDerivAt.comp p.2 hy_diff.hasDerivAt
    have hev_id : ((fun y' ↦ X (p.1, y')) ∘ fun x' ↦ y_inv (p.1, x')) =ᶠ[𝓝 p.2] id := by
      have hnhds : (fun x' : ℝ ↦ (p.1, x')) ⁻¹' W ∈ 𝓝 p.2 :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW_open.mem_nhds hp)
      filter_upwards [hnhds] with x' hx'
      exact (hy_spec (p.1, x') hx').2
    have h1 : deriv (fun y' ↦ X (p.1, y')) (y_inv p) * deriv (fun x' ↦ y_inv (p.1, x')) p.2 = 1 :=
      hcomp.unique ((hasDerivAt_id p.2).congr_of_eventuallyEq hev_id)
    exact eq_inv_of_mul_eq_one_right h1
  exact ⟨y_inv, hy_cd, hy_spec, hy_left, hy_per, hy_deriv⟩

/-- Global smooth fiberwise inversion of `x' ↦ Ψ (x, x')` when `∂₂ Ψ ≥ c₀ > 0` everywhere and `Ψ`
is diagonally `P`-periodic. -/
theorem exists_smooth_global_fiber_inv
    {Ψ : ℝ × ℝ → ℝ} {c₀ P : ℝ}
    (hc₀ : 0 < c₀) (hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΨ_deriv : ∀ x x' : ℝ, c₀ ≤ deriv (fun u' ↦ Ψ (x, u')) x')
    (hΨ_per : ∀ x x' : ℝ, Ψ (x + P, x' + P) = Ψ (x, x')) :
    ∃ X : ℝ × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) X ∧
      (∀ x y : ℝ, Ψ (x, X (x, y)) = y) ∧
      (∀ x x' : ℝ, X (x, Ψ (x, x')) = x') ∧
      (∀ x y : ℝ, X (x + P, y) = X (x, y) + P) ∧
      (∀ x y : ℝ, deriv (fun y' ↦ X (x, y')) y =
        (deriv (fun u' ↦ Ψ (x, u')) (X (x, y)))⁻¹) := by
  have hfiber : ∀ x : ℝ, ∃ g : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x' : ℝ, g (Ψ (x, x')) = x') ∧
      (∀ y : ℝ, Ψ (x, g y) = y) ∧
      (∀ y : ℝ, deriv g y = (deriv (fun u' ↦ Ψ (x, u')) (g y))⁻¹) := fun x ↦
    exists_smooth_global_inv hc₀ (hΨ_cd.comp (contDiff_const.prodMk contDiff_id)) (hΨ_deriv x)
  choose g hg_cd hg_left hg_right hg_deriv using hfiber
  let X : ℝ × ℝ → ℝ := fun p ↦ g p.1 p.2
  have hX_right : ∀ x y : ℝ, Ψ (x, X (x, y)) = y := hg_right
  have hX_left : ∀ x x' : ℝ, X (x, Ψ (x, x')) = x' := hg_left
  have hX_per : ∀ x y : ℝ, X (x + P, y) = X (x, y) + P := by
    intro x y
    have h1 : Ψ (x + P, X (x, y) + P) = y := by
      rw [hΨ_per, hX_right]
    have h2 := hX_left (x + P) (X (x, y) + P)
    rwa [h1] at h2
  have hX_cd : ContDiff ℝ (⊤ : ℕ∞) X := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨x, y⟩
    set u : ℝ × ℝ := (x, X (x, y))
    have hΨat : ContDiffAt ℝ (⊤ : ℕ∞) Ψ u := hΨ_cd.contDiffAt
    have dfu : HasStrictFDerivAt Ψ (fderiv ℝ Ψ u) u := hΨat.hasStrictFDerivAt_fderiv (by simp)
    have hval : (fderiv ℝ Ψ u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
        deriv (fun u' ↦ Ψ (x, u')) (X (x, y)) := by
      simpa [u] using (TauCeti.hasDerivAt_slice_right (hΨat.differentiableAt (by simp))).deriv.symm
    have if₂u : (fderiv ℝ Ψ u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
      ⟨Units.mk0 _ (hval ▸ (hc₀.trans_le (hΨ_deriv x (X (x, y)))).ne') •
        ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext_ring (by simp)⟩
    have hev : X =ᶠ[𝓝 (u.1, Ψ u)] dfu.jointImplicitFunctionOfProdDomain if₂u :=
      dfu.eventuallyEq_jointImplicitFunctionOfProdDomain if₂u
        (Eventually.of_forall fun v ↦ hX_left v.1 v.2)
    have hu_eq : (u.1, Ψ u) = (x, y) := Prod.ext rfl (hX_right x y)
    have hcd := (dfu.contDiffAt_jointImplicitFunctionOfProdDomain if₂u hΨat).congr_of_eventuallyEq
      hev
    rwa [hu_eq] at hcd
  exact ⟨X, hX_cd, hX_right, hX_left, hX_per, fun x y ↦ hg_deriv x y⟩

/-! ### Section 2: Smooth blending cutoffs and local generating functions -/

/-- Smooth cutoff function `ρ : ℝ → ℝ` equal to `1` on `[d₁, d₂]`, taking values in `[0, 1]`,
vanishing outside a compact subset of `(c₁, c₂)`, with global bounds on `ρ'` and `ρ''`. -/
theorem exists_smooth_blend_bump {c₁ d₁ d₂ c₂ : ℝ}
    (h1 : c₁ < d₁) (h2 : d₁ < d₂) (h3 : d₂ < c₂) :
    ∃ (ρ : ℝ → ℝ) (M₁ M₂ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ρ ∧
      0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ t : ℝ, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
      (∀ t ∈ Set.Icc d₁ d₂, ρ t = 1) ∧
      (∃ δ_s > (0 : ℝ), ∀ t : ℝ, t ≤ c₁ + δ_s ∨ c₂ - δ_s ≤ t → ρ t = 0) ∧
      (∀ t : ℝ, |deriv ρ t| ≤ M₁) ∧
      (∀ t : ℝ, |deriv (deriv ρ) t| ≤ M₂) := by
  let center : ℝ := (d₁ + d₂) / 2
  let rIn : ℝ := (d₂ - d₁) / 2
  let margin : ℝ := min (d₁ - c₁) (c₂ - d₂)
  have hmargin : 0 < margin := lt_min (by linarith) (by linarith)
  let rOut : ℝ := rIn + margin / 2
  let χ : ContDiffBump center :=
    { rIn := rIn
      rOut := rOut
      rIn_pos := by dsimp only [rIn]; linarith
      rIn_lt_rOut := by dsimp only [rOut]; linarith }
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) (χ : ℝ → ℝ) := χ.contDiff
  have hχ_zero : ∀ t : ℝ, t ≤ c₁ + margin / 2 ∨ c₂ - margin / 2 ≤ t → χ t = 0 := by
    intro t ht
    apply χ.zero_of_le_dist
    rw [Real.dist_eq]
    have hm1 : margin ≤ d₁ - c₁ := min_le_left _ _
    have hm2 : margin ≤ c₂ - d₂ := min_le_right _ _
    rcases ht with hlo | hhi
    · rw [abs_of_neg (by dsimp only [center]; linarith)]
      dsimp only [χ, rOut, rIn, center]; linarith
    · rw [abs_of_nonneg (by dsimp only [center]; linarith)]
      dsimp only [χ, rOut, rIn, center]; linarith
  have hχ'_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp hχ_cd).2
  have hχ''_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (χ : ℝ → ℝ))) :=
    (contDiff_infty_iff_deriv.mp hχ'_cd).2
  obtain ⟨M₁_raw, hM₁_raw⟩ :=
    (isCompact_Icc (a := c₁) (b := c₂)).exists_bound_of_continuousOn
      hχ'_cd.continuous.continuousOn
  obtain ⟨M₂_raw, hM₂_raw⟩ :=
    (isCompact_Icc (a := c₁) (b := c₂)).exists_bound_of_continuousOn
      hχ''_cd.continuous.continuousOn
  let M₁ : ℝ := max M₁_raw 0
  let M₂ : ℝ := max M₂_raw 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hzero_out : ∀ t : ℝ, t ∉ Set.Icc c₁ c₂ →
      deriv (χ : ℝ → ℝ) t = 0 ∧ deriv (deriv (χ : ℝ → ℝ)) t = 0 := by
    intro t ht
    have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      have hlt_or : t < c₁ ∨ c₂ < t := by
        by_contra h
        push Not at h
        exact ht ⟨h.1, h.2⟩
      rcases hlt_or with hlt | hgt
      · filter_upwards [gt_mem_nhds (show t < c₁ + margin / 2 by linarith)] with u hu
        exact hχ_zero u (Or.inl hu.le)
      · filter_upwards [lt_mem_nhds (show c₂ - margin / 2 < t by linarith)] with u hu
        exact hχ_zero u (Or.inr hu.le)
    have hd1 : deriv (χ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev.eventuallyEq_nhds] with u hu
      rw [hu.deriv_eq, deriv_const]
    exact ⟨hd1.self_of_nhds, by rw [hd1.deriv_eq, deriv_const]⟩
  refine ⟨χ, M₁, M₂, hχ_cd, hM₁_nn, hM₂_nn, fun t ↦ ⟨χ.nonneg, χ.le_one⟩, fun t ht ↦ ?_,
    ⟨margin / 2, by positivity, hχ_zero⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp only [χ, center, rIn]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · by_cases ht : t ∈ Set.Icc c₁ c₂
    · exact (Real.norm_eq_abs _ ▸ hM₁_raw t ht).trans (le_max_left _ _)
    · rw [(hzero_out t ht).1, abs_zero]; exact hM₁_nn
  · by_cases ht : t ∈ Set.Icc c₁ c₂
    · exact (Real.norm_eq_abs _ ▸ hM₂_raw t ht).trans (le_max_left _ _)
    · rw [(hzero_out t ht).2, abs_zero]; exact hM₂_nn

/-- Local generating function `h_loc(x, x') = S(x, y_loc(x, x'))`, integrable reference
`h₀(x, x') = ∫_0^{x' - x} α_inv(u) du`, and normalized difference `Δh = h_loc - h₀ - C₀` on the
diagonal strip `W = {(x, x') | x' - x ∈ (α(a₁), α(b₁))}` for general nested intervals
`a_out < a' < a₁ < b₁ < b' < b_out` and general `C^∞` twist profile `α` with `deriv α ≥ β_lo > 0`,
together with `C^0`, `C^1`, and mixed `C^2` estimates controlled by `η`. -/
theorem exists_local_gen_fun_diff
    {α α_inv : ℝ → ℝ} {β_lo L_α a_out a' a₁ b₁ b' b_out η : ℝ}
    {T : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ}
    (hβ_lo : 0 < β_lo)
    (hL_α : 0 ≤ L_α)
    (ha_out : a_out < a') (ha' : a' < a₁) (ha₁ : a₁ < b₁) (hb₁ : b₁ < b') (hb' : b' < b_out)
    (hα_cd : ContDiff ℝ (⊤ : ℕ∞) α)
    (hα_lo : ∀ y : ℝ, β_lo ≤ deriv α y)
    (hα_d2 : ∀ y ∈ Set.Icc a' b', |deriv (deriv α) y| ≤ L_α)
    (hαinv_cd : ContDiff ℝ (⊤ : ℕ∞) α_inv)
    (hαinv_right : ∀ t : ℝ, α (α_inv t) = t)
    (hαinv_deriv : ∀ t : ℝ, deriv α_inv t = (deriv α (α_inv t))⁻¹)
    (hη_nn : 0 ≤ η)
    (hη_half : η < β_lo / 2)
    (hη_g1 : η < α a₁ - α a')
    (hη_g2 : η < α b' - α b₁)
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T ((Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out))
    (hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S ((Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out))
    (hT_per : ∀ x : ℝ, ∀ y ∈ Set.Ioo a_out b_out,
      (T (x + 2 * Real.pi, y)).1 = (T (x, y)).1 + 2 * Real.pi ∧
      (T (x + 2 * Real.pi, y)).2 = (T (x, y)).2 ∧
      S (x + 2 * Real.pi, y) = S (x, y))
    (hS_exact : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out, ∀ dz : ℝ × ℝ,
      fderiv ℝ S z dz = (T z).2 * fderiv ℝ (Prod.fst ∘ T) z dz - z.2 * dz.1)
    (hT_diff : ∀ m ≤ 1, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out,
      ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ T w - (w.1 + α w.2, w.2)) z‖ ≤ η) :
    let c₁ : ℝ := α a₁
    let c₂ : ℝ := α b₁
    let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 - p.1 ∈ Set.Ioo c₁ c₂}
    ∃ (y_loc h_loc h₀ Δh : ℝ × ℝ → ℝ) (C₀ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) h₀ ∧
      (∀ x x' : ℝ, h₀ (x + 2 * Real.pi, x' + 2 * Real.pi) = h₀ (x, x')) ∧
      (∀ x x' : ℝ, HasDerivAt (fun u ↦ h₀ (u, x')) (-α_inv (x' - x)) x) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) y_loc W ∧
      (∀ x : ℝ, ∀ y ∈ Set.Ioo a_out b_out,
        (T (x, y)).1 - x ∈ Set.Ioo c₁ c₂ → y_loc (x, (T (x, y)).1) = y) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) h_loc W ∧
      (∀ p ∈ W, ∀ dp : ℝ × ℝ, fderiv ℝ h_loc p dp = (T (p.1, y_loc p)).2 * dp.2 - y_loc p * dp.1) ∧
      (∀ p : ℝ × ℝ, Δh p = h_loc p - h₀ p - C₀) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Δh W ∧
      (∀ p ∈ W, Δh (p.1 + 2 * Real.pi, p.2 + 2 * Real.pi) = Δh p) ∧
      (∀ p ∈ W, HasDerivAt (fun u ↦ Δh (u, p.2)) (α_inv (p.2 - p.1) - y_loc p) p.1) ∧
      (∀ p ∈ W, HasDerivAt (fun u' ↦ Δh (p.1, u'))
        ((T (p.1, y_loc p)).2 - α_inv (p.2 - p.1)) p.2) ∧
      (∀ p ∈ W, |α_inv (p.2 - p.1) - y_loc p| ≤ β_lo⁻¹ * η) ∧
      (∀ p ∈ W, |(T (p.1, y_loc p)).2 - α_inv (p.2 - p.1)| ≤ (1 + β_lo⁻¹) * η) ∧
      (∀ p ∈ W, |Δh p| ≤ (2 * Real.pi * (1 + 2 * β_lo⁻¹) + (1 + β_lo⁻¹) * (c₂ - c₁)) * η) ∧
      (∀ p ∈ W, |deriv α_inv (p.2 - p.1) - deriv (fun u' ↦ y_loc (p.1, u')) p.2| ≤
        (2 / β_lo ^ 2) * (1 + L_α * β_lo⁻¹) * η) := by
  intro c₁ c₂ W
  let U : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hW_open : IsOpen W := isOpen_Ioo.preimage (continuous_snd.sub continuous_fst)
  have hα_mono : StrictMono α := strictMono_of_deriv_pos fun y ↦ hβ_lo.trans_le (hα_lo y)
  let H₀ : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, α_inv u
  have hH₀_deriv : ∀ t : ℝ, HasDerivAt H₀ (α_inv t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hαinv_cd.continuous.intervalIntegrable 0 t)
      (hαinv_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hαinv_cd.continuous.continuousAt
  have hH₀_cd : ContDiff ℝ (⊤ : ℕ∞) H₀ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hH₀_deriv t).differentiableAt, ?_⟩
    have hdeq : deriv H₀ = α_inv := funext fun t ↦ (hH₀_deriv t).deriv
    rwa [hdeq]
  let h₀ : ℝ × ℝ → ℝ := fun p ↦ H₀ (p.2 - p.1)
  have hh₀_cd : ContDiff ℝ (⊤ : ℕ∞) h₀ := hH₀_cd.comp (contDiff_snd.sub contDiff_fst)
  have hh₀_per : ∀ x x' : ℝ, h₀ (x + 2 * Real.pi, x' + 2 * Real.pi) = h₀ (x, x') := fun x x' ↦ by
    dsimp only [h₀]; rw [add_sub_add_right_eq_sub]
  have hh₀_d1 : ∀ x x' : ℝ, HasDerivAt (fun u ↦ h₀ (u, x')) (-α_inv (x' - x)) x := fun x x' ↦ by
    have h1 := (hH₀_deriv (x' - x)).comp x ((hasDerivAt_id x).const_sub x')
    simpa [Function.comp_def, h₀] using h1
  have hh₀_d2 : ∀ x x' : ℝ, HasDerivAt (fun u' ↦ h₀ (x, u')) (α_inv (x' - x)) x' := fun x x' ↦ by
    have h1 := (hH₀_deriv (x' - x)).comp x' ((hasDerivAt_id x').sub_const x)
    simpa [Function.comp_def, h₀] using h1
  -- Step 1: Invert `y ↦ X(x, y) = (T(x, y)).1` on `W`.
  let X : ℝ × ℝ → ℝ := fun z ↦ (T z).1
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X U := contDiff_fst.comp_contDiffOn hT_cd
  have hX_c0 : ∀ z ∈ U, |X z - (z.1 + α z.2)| ≤ η ∧ |(T z).2 - z.2| ≤ η := by
    intro z hz
    have h0 := hT_diff 0 (by omega) z hz
    rw [norm_iteratedFDeriv_zero] at h0
    have h1 : |X z - (z.1 + α z.2)| ≤ ‖T z - (z.1 + α z.2, z.2)‖ := by
      simpa [X, Real.norm_eq_abs] using norm_fst_le (T z - (z.1 + α z.2, z.2))
    have h2 : |(T z).2 - z.2| ≤ ‖T z - (z.1 + α z.2, z.2)‖ := by
      simpa [Real.norm_eq_abs] using norm_snd_le (T z - (z.1 + α z.2, z.2))
    exact ⟨h1.trans h0, h2.trans h0⟩
  have hX_c1 : ∀ x : ℝ, ∀ y ∈ Set.Ioo a_out b_out,
      |deriv (fun y' ↦ X (x, y')) y - deriv α y| ≤ η := by
    intro x y hy
    have hz : (x, y) ∈ U := ⟨trivial, hy⟩
    have h1 := hT_diff 1 (by omega) (x, y) hz
    rw [norm_iteratedFDeriv_one] at h1
    let G : ℝ × ℝ → ℝ × ℝ := fun w ↦ T w - (w.1 + α w.2, w.2)
    have hG_at : DifferentiableAt ℝ G (x, y) := by
      have hT_at := (hT_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
      have hα_at : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ α w.2) (x, y) :=
        ((hα_cd.differentiable (by simp)) y).comp (x, y) differentiableAt_snd
      exact hT_at.sub ((differentiableAt_fst.add hα_at).prodMk differentiableAt_snd)
    have hdir : ‖(fderiv ℝ G (x, y) (0, 1)).1‖ ≤ η := by
      calc ‖(fderiv ℝ G (x, y) (0, 1)).1‖
          ≤ ‖fderiv ℝ G (x, y) (0, 1)‖ := norm_fst_le _
        _ ≤ ‖fderiv ℝ G (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * 1 := by
            have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by norm_num [Prod.norm_def]
            rw [h01]; exact mul_le_mul_of_nonneg_right h1 zero_le_one
        _ = η := mul_one _
    have hslice := TauCeti.hasDerivAt_slice_right hG_at
    have hslice1 : HasDerivAt (fun y' ↦ (G (x, y')).1) (fderiv ℝ G (x, y) (0, 1)).1 y :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hslice
    have hX_slice : HasDerivAt (fun y' ↦ X (x, y')) (deriv (fun y' ↦ X (x, y')) y) y :=
      (TauCeti.hasDerivAt_slice_right
        ((hX_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp))).differentiableAt
        |>.hasDerivAt
    have hα_d : HasDerivAt (fun y' ↦ x + α y') (deriv α y) y :=
      ((hα_cd.differentiable (by simp)) y).hasDerivAt.const_add x
    have hdiff_d : HasDerivAt (fun y' ↦ (G (x, y')).1)
        (deriv (fun y' ↦ X (x, y')) y - deriv α y) y :=
      (hX_slice.sub hα_d).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have heq : (fderiv ℝ G (x, y) (0, 1)).1 = deriv (fun y' ↦ X (x, y')) y - deriv α y :=
      hslice1.unique hdiff_d
    rwa [heq, Real.norm_eq_abs] at hdir
  have hX_deriv_ge : ∀ x : ℝ, ∀ y ∈ Set.Ioo a_out b_out,
      β_lo / 2 ≤ deriv (fun y' ↦ X (x, y')) y := by
    intro x y hy
    have h1 := (abs_le.mp (hX_c1 x y hy)).1
    linarith [hα_lo y]
  have hX_lo : ∀ x : ℝ, X (x, a') < x + c₁ := fun x ↦ by
    have ha'_mem : (x, a') ∈ U := ⟨trivial, ha_out, by linarith⟩
    have hc := (abs_le.mp (hX_c0 (x, a') ha'_mem).1).2
    dsimp only [c₁]; linarith
  have hX_hi : ∀ x : ℝ, x + c₂ < X (x, b') := fun x ↦ by
    have hb'_mem : (x, b') ∈ U := ⟨trivial, by linarith, hb'⟩
    have hc := (abs_le.mp (hX_c0 (x, b') hb'_mem).1).1
    dsimp only [c₂]; linarith
  obtain ⟨y_loc, hy_cd, hy_spec, hy_left, hy_per, hy_deriv⟩ :=
    exists_smooth_fiber_inv_strip (a := a_out) (b := b_out) (a' := a') (b' := b')
      (c₁ := c₁) (c₂ := c₂) (β := β_lo / 2) (P := 2 * Real.pi)
      ha_out (by linarith) hb' (by positivity)
      hX_cd hX_deriv_ge hX_lo hX_hi (fun x y hy ↦ (hT_per x y hy).1)
  -- Step 2: Local generating function `h_loc` and normalized difference `Δh` on `W`.
  let h_loc : ℝ × ℝ → ℝ := fun p ↦ S (p.1, y_loc p)
  have hhloc_cd : ContDiffOn ℝ (⊤ : ℕ∞) h_loc W :=
    hS_cd.comp (contDiff_fst.contDiffOn.prodMk hy_cd) fun p hp ↦
      ⟨trivial, by linarith [(hy_spec p hp).1.1], by linarith [(hy_spec p hp).1.2]⟩
  have hhloc_fderiv : ∀ p ∈ W, ∀ dp : ℝ × ℝ,
      fderiv ℝ h_loc p dp = (T (p.1, y_loc p)).2 * dp.2 - y_loc p * dp.1 := by
    intro p hp dp
    set z : ℝ × ℝ := (p.1, y_loc p)
    have hzU : z ∈ U :=
      ⟨trivial, by linarith [(hy_spec p hp).1.1], by linarith [(hy_spec p hp).1.2]⟩
    have hy_at : DifferentiableAt ℝ y_loc p :=
      (hy_cd.contDiffAt (hW_open.mem_nhds hp)).differentiableAt (by simp)
    have hS_at : DifferentiableAt ℝ S z :=
      (hS_cd.contDiffAt (hU_open.mem_nhds hzU)).differentiableAt (by simp)
    have hX_at : DifferentiableAt ℝ X z :=
      (hX_cd.contDiffAt (hU_open.mem_nhds hzU)).differentiableAt (by simp)
    let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, y_loc q)
    have hφ_at : HasFDerivAt φ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ y_loc p)) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hy_at.hasFDerivAt
    have hh_at : HasFDerivAt h_loc
        (fderiv ℝ S z ∘L ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ y_loc p))) p :=
      hS_at.hasFDerivAt.comp p hφ_at
    have hcomp_id : (X ∘ φ) =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [hW_open.mem_nhds hp] with q hq
      exact (hy_spec q hq).2
    have hXφ : HasFDerivAt (X ∘ φ)
        (fderiv ℝ X z ∘L ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ y_loc p))) p :=
      hX_at.hasFDerivAt.comp p hφ_at
    have hXφ_snd : fderiv ℝ X z (dp.1, fderiv ℝ y_loc p dp) = dp.2 := by
      have heq := hXφ.unique ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq
        hcomp_id)
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L dp) heq
    rw [hh_at.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst']
    have hex := hS_exact z hzU (dp.1, fderiv ℝ y_loc p dp)
    change fderiv ℝ S z (dp.1, fderiv ℝ y_loc p dp) =
      (T z).2 * fderiv ℝ X z (dp.1, fderiv ℝ y_loc p dp) - z.2 * dp.1 at hex
    rw [hex, hXφ_snd]
  have hhloc_per : ∀ p ∈ W, h_loc (p.1 + 2 * Real.pi, p.2 + 2 * Real.pi) = h_loc p := by
    intro p hp
    have hs := hy_spec p hp
    have hmem : y_loc p ∈ Set.Ioo a_out b_out :=
      ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
    dsimp only [h_loc]
    rw [hy_per p hp, (hT_per p.1 (y_loc p) hmem).2.2]
  let y_mid : ℝ := (a₁ + b₁) / 2
  have hp₀_mem : ((0 : ℝ), α y_mid) ∈ W := by
    change α y_mid - 0 ∈ Set.Ioo c₁ c₂
    rw [sub_zero]
    exact ⟨hα_mono (by dsimp only [y_mid]; linarith), hα_mono (by dsimp only [y_mid]; linarith)⟩
  let C₀ : ℝ := h_loc (0, α y_mid) - h₀ (0, α y_mid)
  let Δh : ℝ × ℝ → ℝ := fun p ↦ h_loc p - h₀ p - C₀
  have hΔh_cd : ContDiffOn ℝ (⊤ : ℕ∞) Δh W := (hhloc_cd.sub hh₀_cd.contDiffOn).sub contDiffOn_const
  have hΔh_per : ∀ p ∈ W, Δh (p.1 + 2 * Real.pi, p.2 + 2 * Real.pi) = Δh p := by
    intro p hp
    dsimp only [Δh, h₀]
    rw [hhloc_per p hp]
    ring_nf
  have hΔh_d1 : ∀ p ∈ W, HasDerivAt (fun u ↦ Δh (u, p.2)) (α_inv (p.2 - p.1) - y_loc p) p.1 := by
    intro p hp
    have hdN : HasDerivAt (fun u ↦ h_loc (u, p.2)) (-y_loc p) p.1 := by
      have h1 := TauCeti.hasDerivAt_slice_left
        ((hhloc_cd.contDiffAt (hW_open.mem_nhds hp)).differentiableAt (by simp))
      have hv := hhloc_fderiv p hp (1, 0)
      simpa using h1.congr_deriv (by linarith [hv])
    have hd0 := hh₀_d1 p.1 p.2
    exact ((hdN.sub hd0).sub_const C₀).congr_deriv (by ring)
  have hΔh_d2 : ∀ p ∈ W,
      HasDerivAt (fun u' ↦ Δh (p.1, u')) ((T (p.1, y_loc p)).2 - α_inv (p.2 - p.1)) p.2 := by
    intro p hp
    have hdN : HasDerivAt (fun u' ↦ h_loc (p.1, u')) (T (p.1, y_loc p)).2 p.2 := by
      have h1 := TauCeti.hasDerivAt_slice_right
        ((hhloc_cd.contDiffAt (hW_open.mem_nhds hp)).differentiableAt (by simp))
      have hv := hhloc_fderiv p hp (0, 1)
      simpa using h1.congr_deriv (by linarith [hv])
    have hd0 := hh₀_d2 p.1 p.2
    exact (hdN.sub hd0).sub_const C₀
  -- Step 3: Quantitative `C^0`, `C^1`, and mixed `C^2` bounds for `Δh` on `W`.
  have hy_diff : ∀ p ∈ W, |y_loc p - α_inv (p.2 - p.1)| ≤ β_lo⁻¹ * η := by
    intro p hp
    have hs := hy_spec p hp
    set y₁ : ℝ := y_loc p
    set y₀' : ℝ := α_inv (p.2 - p.1)
    have hα_sub : |α y₁ - α y₀'| ≤ η := by
      rw [hαinv_right (p.2 - p.1), ← hs.2]
      have h0 := (hX_c0 (p.1, y₁)
        ⟨trivial, by linarith [hs.1.1], by linarith [hs.1.2]⟩).1
      rw [show α y₁ - (X (p.1, y₁) - p.1) = -(X (p.1, y₁) - (p.1 + α y₁)) by ring, abs_neg]
      exact h0
    have hmv : β_lo * |y₁ - y₀'| ≤ |α y₁ - α y₀'| := by
      have hdiff : Differentiable ℝ α := hα_cd.differentiable (by simp)
      rcases lt_trichotomy y₁ y₀' with hlt | heq | hgt
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope α hlt hdiff.continuous.continuousOn
          fun u _ ↦ (hdiff u).differentiableWithinAt
        have h1 : β_lo ≤ (α y₀' - α y₁) / (y₀' - y₁) := hc ▸ hα_lo c
        have h2 : β_lo * (y₀' - y₁) ≤ α y₀' - α y₁ := by
          have := (le_div_iff₀ (by linarith : 0 < y₀' - y₁)).mp h1; linarith
        rw [abs_of_neg (by linarith), abs_of_neg (by nlinarith)]; linarith
      · simp [heq]
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope α hgt hdiff.continuous.continuousOn
          fun u _ ↦ (hdiff u).differentiableWithinAt
        have h1 : β_lo ≤ (α y₁ - α y₀') / (y₁ - y₀') := hc ▸ hα_lo c
        have h2 : β_lo * (y₁ - y₀') ≤ α y₁ - α y₀' := by
          have := (le_div_iff₀ (by linarith : 0 < y₁ - y₀')).mp h1; linarith
        rw [abs_of_pos (by linarith), abs_of_pos (by nlinarith)]; linarith
    have hle : β_lo * |y₁ - y₀'| ≤ η := hmv.trans hα_sub
    calc |y₁ - y₀'| = β_lo⁻¹ * (β_lo * |y₁ - y₀'|) := by field_simp [hβ_lo.ne']
      _ ≤ β_lo⁻¹ * η := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hβ_lo.le)
  have hΔh_d1_bound : ∀ p ∈ W, |α_inv (p.2 - p.1) - y_loc p| ≤ β_lo⁻¹ * η := fun p hp ↦ by
    rw [abs_sub_comm]; exact hy_diff p hp
  have hΔh_d2_bound : ∀ p ∈ W, |(T (p.1, y_loc p)).2 - α_inv (p.2 - p.1)| ≤ (1 + β_lo⁻¹) * η := by
    intro p hp
    have hs := hy_spec p hp
    have h1 := (hX_c0 (p.1, y_loc p)
      ⟨trivial, by linarith [hs.1.1], by linarith [hs.1.2]⟩).2
    have h2 := hy_diff p hp
    calc |(T (p.1, y_loc p)).2 - α_inv (p.2 - p.1)|
        = |((T (p.1, y_loc p)).2 - y_loc p) + (y_loc p - α_inv (p.2 - p.1))| := by ring_nf
      _ ≤ |(T (p.1, y_loc p)).2 - y_loc p| + |y_loc p - α_inv (p.2 - p.1)| := abs_add_le _ _
      _ ≤ η + β_lo⁻¹ * η := add_le_add h1 h2
      _ = (1 + β_lo⁻¹) * η := by ring
  have hΔh_c0_bound : ∀ p ∈ W,
      |Δh p| ≤ (2 * Real.pi * (1 + 2 * β_lo⁻¹) + (1 + β_lo⁻¹) * (c₂ - c₁)) * η := by
    rintro ⟨x, x'⟩ hp
    let k : ℤ := ⌊x / (2 * Real.pi)⌋
    let x₁ : ℝ := x - (k : ℝ) * (2 * Real.pi)
    let x₁' : ℝ := x' - (k : ℝ) * (2 * Real.pi)
    have hx₁_ge : 0 ≤ x₁ := by
      have hk : (k : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
      have := (le_div_iff₀ Real.two_pi_pos).mp hk
      dsimp only [x₁]; linarith
    have hx₁_le : x₁ ≤ 2 * Real.pi := by
      have hk : x / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ Real.two_pi_pos).mp hk
      dsimp only [x₁]; linarith
    have hper_int : ∀ m : ℤ, ∀ q ∈ W,
        Δh (q.1 + (m : ℝ) * (2 * Real.pi), q.2 + (m : ℝ) * (2 * Real.pi)) = Δh q := by
      intro m
      induction m using Int.induction_on with
      | zero => intro q _; simp
      | succ n ih =>
        intro q hq
        have hq' : (q.1 + (n : ℝ) * (2 * Real.pi), q.2 + (n : ℝ) * (2 * Real.pi)) ∈ W := by
          change (q.2 + (n : ℝ) * (2 * Real.pi)) - (q.1 + (n : ℝ) * (2 * Real.pi)) ∈ Set.Ioo c₁ c₂
          simpa [W] using hq
        have h1 := hΔh_per _ hq'
        have heq1 : q.1 + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            q.1 + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
        have heq2 : q.2 + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            q.2 + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
        have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
        rw [heq1, heq2, h1, ← hcast, ih q hq]
      | pred n ih =>
        intro q hq
        have hq' : (q.1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi),
            q.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) ∈ W := by
          change (q.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) -
            (q.1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) ∈ Set.Ioo c₁ c₂
          simpa [W] using hq
        have h1 := hΔh_per _ hq'
        have hstep1 : q.1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            q.1 + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        have hstep2 : q.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            q.2 + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [hstep1, hstep2, ih q hq] at h1
        exact h1.symm
    have hp1 : (x₁, x₁') ∈ W := by
      change x₁' - x₁ ∈ Set.Ioo c₁ c₂
      have hdiff : x₁' - x₁ = x' - x := by dsimp only [x₁, x₁']; ring
      rw [hdiff]; exact hp
    have hshift_eq : Δh (x, x') = Δh (x₁, x₁') := by
      have h1 := hper_int k (x₁, x₁') hp1
      have hx1 : x₁ + (k : ℝ) * (2 * Real.pi) = x := by dsimp only [x₁]; ring
      have hx2 : x₁' + (k : ℝ) * (2 * Real.pi) = x' := by dsimp only [x₁']; ring
      rwa [hx1, hx2] at h1
    rw [hshift_eq]
    have hseg1 : |Δh (x₁, x₁ + α y_mid) - Δh (0, α y_mid)| ≤
        (1 + 2 * β_lo⁻¹) * η * |x₁ - 0| := by
      let γ₁ : ℝ → ℝ := fun t ↦ Δh (t, t + α y_mid)
      have hγ₁_mem : ∀ t : ℝ, (t, t + α y_mid) ∈ W := fun t ↦ by
        change (t + α y_mid) - t ∈ Set.Ioo c₁ c₂
        simpa [W] using hp₀_mem
      have hγ₁_d : ∀ t : ℝ, HasDerivAt γ₁
          ((α_inv (α y_mid) - y_loc (t, t + α y_mid)) +
            ((T (t, y_loc (t, t + α y_mid))).2 - α_inv (α y_mid))) t := by
        intro t
        set q : ℝ × ℝ := (t, t + α y_mid)
        have hq : q ∈ W := hγ₁_mem t
        have hΔat : DifferentiableAt ℝ Δh q :=
          (hΔh_cd.contDiffAt (hW_open.mem_nhds hq)).differentiableAt (by simp)
        have hcomp : HasDerivAt γ₁ (fderiv ℝ Δh q (1, 1)) t := by
          have hline : HasDerivAt (fun s : ℝ ↦ (s, s + α y_mid)) (1, 1) t :=
            (hasDerivAt_id t).prodMk ((hasDerivAt_id t).add_const (α y_mid))
          exact hΔat.hasFDerivAt.comp_hasDerivAt t hline
        have h1 := (TauCeti.hasDerivAt_slice_left hΔat).unique (hΔh_d1 q hq)
        have h2 := (TauCeti.hasDerivAt_slice_right hΔat).unique (hΔh_d2 q hq)
        have hsum : fderiv ℝ Δh q (1, 1) = fderiv ℝ Δh q (1, 0) + fderiv ℝ Δh q (0, 1) := by
          rw [← map_add]; congr 1; ext <;> norm_num
        refine hcomp.congr_deriv ?_
        rw [hsum, h1, h2]
        simp [q]
      have hconv : Convex ℝ (Set.Icc (0 : ℝ) (2 * Real.pi)) := convex_Icc _ _
      have hm := hconv.norm_image_sub_le_of_norm_deriv_le (f := γ₁) (x := 0) (y := x₁)
        (fun t _ ↦ (hγ₁_d t).differentiableAt)
        (fun t _ ↦ by
          rw [(hγ₁_d t).deriv, Real.norm_eq_abs]
          have hq := hγ₁_mem t
          have hb1 := hΔh_d1_bound _ hq
          have hb2 := hΔh_d2_bound _ hq
          simp only [add_sub_cancel_left] at hb1 hb2
          calc |(α_inv (α y_mid) - y_loc (t, t + α y_mid)) +
                ((T (t, y_loc (t, t + α y_mid))).2 - α_inv (α y_mid))|
              ≤ |α_inv (α y_mid) - y_loc (t, t + α y_mid)| +
                |(T (t, y_loc (t, t + α y_mid))).2 - α_inv (α y_mid)| := abs_add_le _ _
            _ ≤ β_lo⁻¹ * η + (1 + β_lo⁻¹) * η := add_le_add hb1 hb2
            _ = (1 + 2 * β_lo⁻¹) * η := by ring)
        ⟨le_rfl, Real.two_pi_pos.le⟩ ⟨hx₁_ge, hx₁_le⟩
      simpa [γ₁, Real.norm_eq_abs] using hm
    have hseg2 : |Δh (x₁, x₁') - Δh (x₁, x₁ + α y_mid)| ≤
        (1 + β_lo⁻¹) * η * |x₁' - (x₁ + α y_mid)| := by
      have hconv : Convex ℝ (Set.Ioo (x₁ + c₁) (x₁ + c₂)) := convex_Ioo _ _
      have hm := hconv.norm_image_sub_le_of_norm_deriv_le (f := fun u ↦ Δh (x₁, u))
        (x := x₁ + α y_mid) (y := x₁')
        (fun u hu ↦ (hΔh_d2 (x₁, u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).differentiableAt)
        (fun u hu ↦ by
          have hq : (x₁, u) ∈ W := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rw [(hΔh_d2 (x₁, u) hq).deriv, Real.norm_eq_abs]
          exact hΔh_d2_bound (x₁, u) hq)
        ⟨by linarith [hp₀_mem.1], by linarith [hp₀_mem.2]⟩
        ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
      simpa [Real.norm_eq_abs] using hm
    have hΔh_zero : Δh (0, α y_mid) = 0 := by dsimp only [Δh, C₀]; ring
    have hx₁_abs : |x₁ - 0| ≤ 2 * Real.pi := by rw [sub_zero, abs_of_nonneg hx₁_ge]; exact hx₁_le
    have hdiff_abs : |x₁' - (x₁ + α y_mid)| ≤ c₂ - c₁ := by
      rw [abs_le]
      exact ⟨by linarith [hp1.1, hp₀_mem.2], by linarith [hp1.2, hp₀_mem.1]⟩
    have hcoef1_nn : 0 ≤ (1 + β_lo⁻¹) * η := mul_nonneg (by positivity) hη_nn
    have hcoef2_nn : 0 ≤ (1 + 2 * β_lo⁻¹) * η := mul_nonneg (by positivity) hη_nn
    calc |Δh (x₁, x₁')|
        = |(Δh (x₁, x₁') - Δh (x₁, x₁ + α y_mid)) +
            (Δh (x₁, x₁ + α y_mid) - Δh (0, α y_mid))| := by
              rw [hΔh_zero]; ring_nf
      _ ≤ |Δh (x₁, x₁') - Δh (x₁, x₁ + α y_mid)| +
            |Δh (x₁, x₁ + α y_mid) - Δh (0, α y_mid)| := abs_add_le _ _
      _ ≤ (1 + β_lo⁻¹) * η * |x₁' - (x₁ + α y_mid)| + (1 + 2 * β_lo⁻¹) * η * |x₁ - 0| :=
            add_le_add hseg2 hseg1
      _ ≤ (1 + β_lo⁻¹) * η * (c₂ - c₁) + (1 + 2 * β_lo⁻¹) * η * (2 * Real.pi) :=
            add_le_add (mul_le_mul_of_nonneg_left hdiff_abs hcoef1_nn)
              (mul_le_mul_of_nonneg_left hx₁_abs hcoef2_nn)
      _ = (2 * Real.pi * (1 + 2 * β_lo⁻¹) + (1 + β_lo⁻¹) * (c₂ - c₁)) * η := by ring
  have hΔh_d2d1_bound : ∀ p ∈ W,
      |deriv α_inv (p.2 - p.1) - deriv (fun u' ↦ y_loc (p.1, u')) p.2| ≤
        (2 / β_lo ^ 2) * (1 + L_α * β_lo⁻¹) * η := by
    intro p hp
    have hs := hy_spec p hp
    set y₁ : ℝ := y_loc p
    set y₀' : ℝ := α_inv (p.2 - p.1)
    have hy₀'_lo : a₁ < y₀' := by
      have h1 : α a₁ < α y₀' := by rw [hαinv_right]; exact hp.1
      exact hα_mono.lt_iff_lt.mp h1
    have hy₀'_hi : y₀' < b₁ := by
      have h1 : α y₀' < α b₁ := by rw [hαinv_right]; exact hp.2
      exact hα_mono.lt_iff_lt.mp h1
    have hA_eq : deriv α_inv (p.2 - p.1) = (deriv α y₀')⁻¹ := hαinv_deriv _
    have hB_eq : deriv (fun u' ↦ y_loc (p.1, u')) p.2 =
        (deriv (fun y' ↦ X (p.1, y')) y₁)⁻¹ := hy_deriv p hp
    rw [hA_eq, hB_eq]
    set A : ℝ := deriv α y₀'
    set B : ℝ := deriv (fun y' ↦ X (p.1, y')) y₁
    have hA_ge : β_lo ≤ A := hα_lo y₀'
    have hy₁_U : y₁ ∈ Set.Ioo a_out b_out := ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
    have hB_est : |B - deriv α y₁| ≤ η := hX_c1 p.1 y₁ hy₁_U
    have hB_ge : β_lo / 2 ≤ B := by
      have h1 := (abs_le.mp hB_est).1
      linarith [hα_lo y₁]
    have hA_pos : 0 < A := hβ_lo.trans_le hA_ge
    have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_ge
    have hinv_diff : |A⁻¹ - B⁻¹| ≤ (2 / β_lo ^ 2) * |B - A| := by
      rw [inv_sub_inv hA_pos.ne' hB_pos.ne', abs_div, abs_of_pos (mul_pos hA_pos hB_pos)]
      have hAB : β_lo ^ 2 / 2 ≤ A * B := by nlinarith
      rw [div_le_iff₀ (mul_pos hA_pos hB_pos)]
      calc |B - A| = (2 / β_lo ^ 2) * |B - A| * (β_lo ^ 2 / 2) := by field_simp [hβ_lo.ne']
        _ ≤ (2 / β_lo ^ 2) * |B - A| * (A * B) :=
            mul_le_mul_of_nonneg_left hAB (mul_nonneg (by positivity) (abs_nonneg _))
    have hBA_split : |B - A| ≤ |B - deriv α y₁| + |deriv α y₁ - A| := by
      calc |B - A| = |(B - deriv α y₁) + (deriv α y₁ - A)| := by ring_nf
        _ ≤ |B - deriv α y₁| + |deriv α y₁ - A| := abs_add_le _ _
    have hα'_est : |deriv α y₁ - A| ≤ L_α * (β_lo⁻¹ * η) := by
      have hα'_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv α) := (contDiff_infty_iff_deriv.mp hα_cd).2
      have hα'_diff : Differentiable ℝ (deriv α) := hα'_cd.differentiable (by simp)
      have hm := (convex_Icc a' b').norm_image_sub_le_of_norm_deriv_le (f := deriv α)
        (x := y₀') (y := y₁) (fun y _ ↦ hα'_diff y)
        (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hα_d2 y hy)
        ⟨by linarith, by linarith⟩ ⟨hs.1.1.le, hs.1.2.le⟩
      have h1 : |deriv α y₁ - A| ≤ L_α * |y₁ - y₀'| := by
        simpa [A, Real.norm_eq_abs] using hm
      exact h1.trans (mul_le_mul_of_nonneg_left (hy_diff p hp) hL_α)
    calc |A⁻¹ - B⁻¹| ≤ (2 / β_lo ^ 2) * |B - A| := hinv_diff
      _ ≤ (2 / β_lo ^ 2) * (η + L_α * (β_lo⁻¹ * η)) :=
          mul_le_mul_of_nonneg_left (hBA_split.trans (add_le_add hB_est hα'_est)) (by positivity)
      _ = (2 / β_lo ^ 2) * (1 + L_α * β_lo⁻¹) * η := by ring
  exact ⟨y_loc, h_loc, h₀, Δh, C₀, hh₀_cd, hh₀_per, hh₀_d1, hy_cd, hy_left, hhloc_cd, hhloc_fderiv,
    fun _ ↦ rfl, hΔh_cd, hΔh_per, hΔh_d1, hΔh_d2, hΔh_d1_bound, hΔh_d2_bound, hΔh_c0_bound,
    hΔh_d2d1_bound⟩

/-! ### Section 3: Global exact monotone twist extension theorem -/

/-- **Global `C^∞` exact monotone twist extension by generating-function blending.**
Let `α : ℝ → ℝ` be a global `C^∞` monotone twist profile satisfying `0 < β_lo ≤ deriv α y ≤ β_hi`
everywhere, let `a_out < a_core < b_core < b_out` be nested vertical strip bounds, and let
`0 < β_glob < β_lo` be any target global twist constant. Then there exists a uniform threshold
`η₀ > 0` such that for every smoothness order `K : ℕ`, every `η ∈ [0, η₀)`, and every `C^∞`
`2π`-equivariant exact map `(T, S)` on `ℝ × (a_out, b_out)` within `η` of
`F₀(x, y) = (x + α(y), y)` in `C^{max 1 K}` on `ℝ × (a_out, b_out)`, there exists a global `C^∞`
exact monotone twist map `(F_glob, S_glob)` on `ℝ × ℝ` with twist constant `β_glob` agreeing
identically with `T` on `ℝ × (a_core, b_core)` and inheriting the `η`-proximity bound in `C^K` on
`ℝ × (a_core, b_core)`. -/
theorem exists_global_exact_twist_extension
    {α : ℝ → ℝ} {β_lo β_hi β_glob a_out a_core b_core b_out : ℝ}
    (hβ_lo : 0 < β_lo) (hβ_glob_pos : 0 < β_glob) (hβ_glob_lt : β_glob < β_lo)
    (hα_cd : ContDiff ℝ (⊤ : ℕ∞) α)
    (hα_lo : ∀ y : ℝ, β_lo ≤ deriv α y)
    (hα_hi : ∀ y : ℝ, deriv α y ≤ β_hi)
    (ha_out : a_out < a_core) (hab_core : a_core < b_core) (hb_out : b_core < b_out) :
    ∃ η₀ > (0 : ℝ),
      ∀ (K : ℕ) {η : ℝ} {T : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ},
        0 ≤ η → η < η₀ →
        ContDiffOn ℝ (⊤ : ℕ∞) T ((Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out) →
        ContDiffOn ℝ (⊤ : ℕ∞) S ((Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out) →
        (∀ x : ℝ, ∀ y ∈ Set.Ioo a_out b_out,
          (T (x + 2 * Real.pi, y)).1 = (T (x, y)).1 + 2 * Real.pi ∧
          (T (x + 2 * Real.pi, y)).2 = (T (x, y)).2 ∧
          S (x + 2 * Real.pi, y) = S (x, y)) →
        (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out, ∀ dz : ℝ × ℝ,
          fderiv ℝ S z dz = (T z).2 * fderiv ℝ (Prod.fst ∘ T) z dz - z.2 * dz.1) →
        (∀ m ≤ max 1 K, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out,
          ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ T w - (w.1 + α w.2, w.2)) z‖ ≤ η) →
        ∃ (F_glob : ℝ × ℝ → ℝ × ℝ) (S_glob : ℝ × ℝ → ℝ),
          _root_.Dynamics.IsExactMonotoneTwistMap F_glob S_glob β_glob ∧
          ContDiff ℝ (⊤ : ℕ∞) F_glob ∧
          ContDiff ℝ (⊤ : ℕ∞) S_glob ∧
          (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo a_core b_core, F_glob z = T z) ∧
          (∀ m ≤ K, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo a_core b_core,
            ‖iteratedFDeriv ℝ m F_glob z -
              iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2)) z‖ ≤ η) := by
  have hβ_hi : 0 < β_hi := hβ_lo.trans_le ((hα_lo 0).trans (hα_hi 0))
  have hα_mono : StrictMono α := strictMono_of_deriv_pos fun y ↦ hβ_lo.trans_le (hα_lo y)
  obtain ⟨α_inv, hαinv_cd, _, hαinv_right, hαinv_deriv⟩ :=
    exists_smooth_global_inv hβ_lo hα_cd hα_lo
  let a' : ℝ := (3 * a_out + a_core) / 4
  let a₁ : ℝ := (a_out + a_core) / 2
  let a₂ : ℝ := (a_out + 3 * a_core) / 4
  let b₂ : ℝ := (3 * b_core + b_out) / 4
  let b₁ : ℝ := (b_core + b_out) / 2
  let b' : ℝ := (b_core + 3 * b_out) / 4
  have ha_step1 : a_out < a' := by dsimp only [a']; linarith
  have ha_step2 : a' < a₁ := by dsimp only [a', a₁]; linarith
  have ha_step3 : a₁ < a₂ := by dsimp only [a₁, a₂]; linarith
  have ha_step4 : a₂ < a_core := by dsimp only [a₂]; linarith
  have hb_step1 : b_core < b₂ := by dsimp only [b₂]; linarith
  have hb_step2 : b₂ < b₁ := by dsimp only [b₂, b₁]; linarith
  have hb_step3 : b₁ < b' := by dsimp only [b₁, b']; linarith
  have hb_step4 : b' < b_out := by dsimp only [b']; linarith
  let c₁ : ℝ := α a₁
  let d₁ : ℝ := α a₂
  let d₂ : ℝ := α b₂
  let c₂ : ℝ := α b₁
  have hc1_d1 : c₁ < d₁ := hα_mono ha_step3
  have hd1_d2 : d₁ < d₂ := hα_mono (by linarith)
  have hd2_c2 : d₂ < c₂ := hα_mono hb_step2
  obtain ⟨ρ, M₁, M₂, hρ_cd, hM₁_nn, hM₂_nn, hρ_01, hρ_one, ⟨δ_s, hδs_pos, hρ_zero⟩,
    hρ_d1, hρ_d2⟩ := exists_smooth_blend_bump hc1_d1 hd1_d2 hd2_c2
  have hα''_cont : Continuous (deriv (deriv α)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hα_cd).2).2.continuous
  obtain ⟨L_α_raw, hL_α_raw⟩ :=
    (isCompact_Icc (a := a') (b := b')).exists_bound_of_continuousOn hα''_cont.continuousOn
  let L_α : ℝ := max L_α_raw 0
  have hL_α_nn : 0 ≤ L_α := le_max_right _ _
  have hα_d2 : ∀ y ∈ Set.Icc a' b', |deriv (deriv α) y| ≤ L_α := fun y hy ↦
    (Real.norm_eq_abs _ ▸ hL_α_raw y hy).trans (le_max_left _ _)
  let δ_pert : ℝ := min ((2 * β_hi)⁻¹) (β_glob⁻¹ - β_lo⁻¹)
  have hδ_pert_pos : 0 < δ_pert :=
    lt_min (by positivity) (sub_pos.mpr (inv_strictAnti₀ hβ_glob_pos hβ_glob_lt))
  let C_blend : ℝ :=
    M₂ * (2 * Real.pi * (1 + 2 * β_lo⁻¹) + (1 + β_lo⁻¹) * (c₂ - c₁)) +
      M₁ * (1 + 2 * β_lo⁻¹) + (2 / β_lo ^ 2) * (1 + L_α * β_lo⁻¹)
  have hC_blend_pos : 0 < C_blend := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hc : 0 < c₂ - c₁ := sub_pos.mpr (hc1_d1.trans (hd1_d2.trans hd2_c2))
    have h2 : 0 < (2 / β_lo ^ 2) * (1 + L_α * β_lo⁻¹) := by positivity
    have h1 : 0 ≤ M₂ * (2 * Real.pi * (1 + 2 * β_lo⁻¹) + (1 + β_lo⁻¹) * (c₂ - c₁)) +
        M₁ * (1 + 2 * β_lo⁻¹) := by positivity
    linarith
  let η₀ : ℝ := min (β_lo / 2)
    (min (min (α a₁ - α a') (α b' - α b₁))
      (min (min (α a_core - d₁) (d₂ - α b_core)) (δ_pert / C_blend)))
  have hη₀_pos : 0 < η₀ := by
    have hg1 : 0 < α a₁ - α a' := sub_pos.mpr (hα_mono ha_step2)
    have hg2 : 0 < α b' - α b₁ := sub_pos.mpr (hα_mono hb_step3)
    have hg3 : 0 < α a_core - d₁ := sub_pos.mpr (hα_mono ha_step4)
    have hg4 : 0 < d₂ - α b_core := sub_pos.mpr (hα_mono hb_step1)
    exact lt_min (by positivity)
      (lt_min (lt_min hg1 hg2) (lt_min (lt_min hg3 hg4) (div_pos hδ_pert_pos hC_blend_pos)))
  refine ⟨η₀, hη₀_pos, fun K {η T S} hη_nn hη_lt hT_cd hS_cd hT_per hS_exact hT_diff ↦ ?_⟩
  have hη_half : η < β_lo / 2 := hη_lt.trans_le (min_le_left _ _)
  have hη_g1 : η < α a₁ - α a' :=
    hη_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη_g2 : η < α b' - α b₁ :=
    hη_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη_g3 : η < α a_core - d₁ :=
    hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _))))
  have hη_g4 : η < d₂ - α b_core :=
    hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _))))
  have hη_blend : C_blend * η ≤ δ_pert := by
    have hle : η ≤ δ_pert / C_blend :=
      hη_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc C_blend * η ≤ C_blend * (δ_pert / C_blend) :=
          mul_le_mul_of_nonneg_left hle hC_blend_pos.le
      _ = δ_pert := mul_div_cancel₀ _ hC_blend_pos.ne'
  let U : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo a_out b_out
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 - p.1 ∈ Set.Ioo c₁ c₂}
  have hW_open : IsOpen W := isOpen_Ioo.preimage (continuous_snd.sub continuous_fst)
  have hαinv_bounds : ∀ t : ℝ, β_hi⁻¹ ≤ deriv α_inv t ∧ deriv α_inv t ≤ β_lo⁻¹ := by
    intro t
    rw [hαinv_deriv t]
    have h1 : β_lo ≤ deriv α (α_inv t) := hα_lo _
    have h2 : deriv α (α_inv t) ≤ β_hi := hα_hi _
    have hpos : 0 < deriv α (α_inv t) := hβ_lo.trans_le h1
    exact ⟨inv_anti₀ hpos h2, inv_anti₀ hβ_lo h1⟩
  let X : ℝ × ℝ → ℝ := fun z ↦ (T z).1
  have hX_c0 : ∀ z ∈ U, |X z - (z.1 + α z.2)| ≤ η := by
    intro z hz
    have h0 := hT_diff 0 (Nat.zero_le _) z hz
    rw [norm_iteratedFDeriv_zero] at h0
    have h1 : |X z - (z.1 + α z.2)| ≤ ‖T z - (z.1 + α z.2, z.2)‖ := by
      simpa [X, Real.norm_eq_abs] using norm_fst_le (T z - (z.1 + α z.2, z.2))
    exact h1.trans h0
  obtain ⟨y_loc, h_loc, h₀, Δh, C₀, hh₀_cd, hh₀_per, hh₀_d1, hy_cd, hy_left, hhloc_cd,
      hhloc_fderiv, hΔh_def, hΔh_cd, hΔh_per, hΔh_d1, hΔh_d2, hΔh_d1_bound, hΔh_d2_bound,
      hΔh_c0_bound, hΔh_d2d1_bound⟩ :=
    exists_local_gen_fun_diff hβ_lo hL_α_nn ha_step1 ha_step2 (by linarith : a₁ < b₁)
      hb_step3 hb_step4 hα_cd hα_lo hα_d2 hαinv_cd hαinv_right hαinv_deriv hη_nn hη_half
      hη_g1 hη_g2 hT_cd hS_cd hT_per hS_exact
      (fun m hm z hz ↦ hT_diff m (hm.trans (le_max_left 1 K)) z hz)
  -- Blend the generating functions `h₀` and `h_loc`.
  let h_glob : ℝ × ℝ → ℝ := fun p ↦ h₀ p + if p ∈ W then ρ (p.2 - p.1) * Δh p else 0
  have hhglob_eq_W : ∀ p ∈ W, h_glob p = h₀ p + ρ (p.2 - p.1) * Δh p := fun p hp ↦ by
    simp only [h_glob, hp, ↓reduceIte]
  have hhglob_eq_out : ∀ p : ℝ × ℝ, p ∉ W → h_glob =ᶠ[𝓝 p] h₀ := by
    intro p hp
    have hnot : p.2 - p.1 ≤ c₁ ∨ c₂ ≤ p.2 - p.1 := by
      by_contra h
      push Not at h
      exact hp ⟨h.1, h.2⟩
    have hnhds : {q : ℝ × ℝ | q.2 - q.1 < c₁ + δ_s ∨ c₂ - δ_s < q.2 - q.1} ∈ 𝓝 p := by
      have hopen : IsOpen {q : ℝ × ℝ | q.2 - q.1 < c₁ + δ_s ∨ c₂ - δ_s < q.2 - q.1} :=
        (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const).union
          (isOpen_lt continuous_const (continuous_snd.sub continuous_fst))
      refine hopen.mem_nhds ?_
      rcases hnot with hlo | hhi
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    filter_upwards [hnhds] with q hq
    have hρ0 : ρ (q.2 - q.1) = 0 := hρ_zero (q.2 - q.1) (hq.imp le_of_lt le_of_lt)
    by_cases hqW : q ∈ W
    · simp only [h_glob, hqW, ↓reduceIte, hρ0, zero_mul, add_zero]
    · simp only [h_glob, hqW, ↓reduceIte, add_zero]
  have hhglob_cd : ContDiff ℝ (⊤ : ℕ∞) h_glob := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ W
    · have hev : h_glob =ᶠ[𝓝 p] fun q ↦ h₀ q + ρ (q.2 - q.1) * Δh q := by
        filter_upwards [hW_open.mem_nhds hp] with q hq
        exact hhglob_eq_W q hq
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ h₀ q + ρ (q.2 - q.1) * Δh q) p :=
        hh₀_cd.contDiffAt.add
          ((hρ_cd.comp (contDiff_snd.sub contDiff_fst)).contDiffAt.mul
            (hΔh_cd.contDiffAt (hW_open.mem_nhds hp)))
      exact h1.congr_of_eventuallyEq hev
    · exact hh₀_cd.contDiffAt.congr_of_eventuallyEq (hhglob_eq_out p hp)
  have hhglob_per : ∀ x x' : ℝ, h_glob (x + 2 * Real.pi, x' + 2 * Real.pi) = h_glob (x, x') := by
    intro x x'
    have hiff : (x + 2 * Real.pi, x' + 2 * Real.pi) ∈ W ↔ (x, x') ∈ W := by
      change (x' + 2 * Real.pi) - (x + 2 * Real.pi) ∈ Set.Ioo c₁ c₂ ↔ x' - x ∈ Set.Ioo c₁ c₂
      rw [add_sub_add_right_eq_sub]
    by_cases hp : (x, x') ∈ W
    · have hp' : (x + 2 * Real.pi, x' + 2 * Real.pi) ∈ W := hiff.mpr hp
      rw [hhglob_eq_W _ hp', hhglob_eq_W _ hp, hh₀_per, hΔh_per (x, x') hp,
        add_sub_add_right_eq_sub]
    · have hp' : (x + 2 * Real.pi, x' + 2 * Real.pi) ∉ W := mt hiff.mp hp
      simp only [h_glob, hp, hp', ↓reduceIte, add_zero, hh₀_per]
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ -deriv (fun u ↦ h_glob (u, p.2)) p.1
  have hΨ_eq_fderiv : ∀ p : ℝ × ℝ, Ψ p = -(fderiv ℝ h_glob p (1, 0)) := fun p ↦ by
    have h1 := (TauCeti.hasDerivAt_slice_left ((hhglob_cd.differentiable (by simp)) p)).deriv
    simp only [Ψ, h1]
  have hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
    have heq : Ψ =
        fun p ↦ -(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) (fderiv ℝ h_glob p)) :=
      funext hΨ_eq_fderiv
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hhglob_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).neg
  have hΨ_per : ∀ x x' : ℝ, Ψ (x + 2 * Real.pi, x' + 2 * Real.pi) = Ψ (x, x') := by
    intro x x'
    have h1 : deriv (fun u ↦ h_glob (u, x' + 2 * Real.pi)) (x + 2 * Real.pi) =
        deriv (fun u ↦ h_glob (u, x')) x := by
      have hd0 : HasDerivAt (fun u ↦ h_glob (u, x')) (deriv (fun u ↦ h_glob (u, x')) x)
          ((x + 2 * Real.pi) - 2 * Real.pi) := by
        rw [add_sub_cancel_right]
        exact (TauCeti.hasDerivAt_slice_left
          ((hhglob_cd.differentiable (by simp)) (x, x'))).differentiableAt.hasDerivAt
      have hd := hd0.comp (x + 2 * Real.pi)
        ((hasDerivAt_id (x + 2 * Real.pi)).sub_const (2 * Real.pi))
      have heq_f : (fun u ↦ h_glob (u, x' + 2 * Real.pi)) =
          (fun u ↦ h_glob (u, x')) ∘ (fun u ↦ id u - 2 * Real.pi) := by
        ext u; simp only [Function.comp_apply, id_eq]
        have := hhglob_per (u - 2 * Real.pi) x'
        simpa [sub_add_cancel] using this
      rw [heq_f]
      simpa using hd.deriv
    simp only [Ψ, h1]
  have hΨ_deriv_bounds : ∀ x x' : ℝ,
      (2 * β_hi)⁻¹ ≤ deriv (fun u' ↦ Ψ (x, u')) x' ∧
      deriv (fun u' ↦ Ψ (x, u')) x' ≤ β_glob⁻¹ := by
    intro x x'
    have hβ_hi_half : β_hi⁻¹ - (2 * β_hi)⁻¹ = (2 * β_hi)⁻¹ := by
      field_simp [hβ_hi.ne']; ring
    have hδ1 : δ_pert ≤ (2 * β_hi)⁻¹ := min_le_left _ _
    have hδ2 : δ_pert ≤ β_glob⁻¹ - β_lo⁻¹ := min_le_right _ _
    by_cases hp : (x, x') ∈ W
    · have hΨ_on_W : ∀ q ∈ W, Ψ q = α_inv (q.2 - q.1) +
          deriv ρ (q.2 - q.1) * Δh q - ρ (q.2 - q.1) * (α_inv (q.2 - q.1) - y_loc q) := by
        intro q hq
        have hev : (fun u ↦ h_glob (u, q.2)) =ᶠ[𝓝 q.1]
            fun u ↦ h₀ (u, q.2) + ρ (q.2 - u) * Δh (u, q.2) := by
          have hnhds : (fun u : ℝ ↦ (u, q.2)) ⁻¹' W ∈ 𝓝 q.1 :=
            (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
              (hW_open.mem_nhds hq)
          filter_upwards [hnhds] with u hu
          exact hhglob_eq_W (u, q.2) hu
        have hd_ρ : HasDerivAt (fun u ↦ ρ (q.2 - u)) (-deriv ρ (q.2 - q.1)) q.1 := by
          have h1 := ((hρ_cd.differentiable (by simp)) (q.2 - q.1)).hasDerivAt.comp q.1
            ((hasDerivAt_id q.1).const_sub q.2)
          simpa [Function.comp_def] using h1
        have hd_all := (hh₀_d1 q.1 q.2).fun_add (hd_ρ.fun_mul (hΔh_d1 q hq))
        dsimp only [Ψ]
        rw [hev.deriv_eq, hd_all.deriv]
        ring
      have hev2 : (fun u' ↦ Ψ (x, u')) =ᶠ[𝓝 x'] fun u' ↦
          α_inv (u' - x) + deriv ρ (u' - x) * Δh (x, u') -
            ρ (u' - x) * (α_inv (u' - x) - y_loc (x, u')) := by
        have hnhds : (fun u' : ℝ ↦ (x, u')) ⁻¹' W ∈ 𝓝 x' :=
          (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (hW_open.mem_nhds hp)
        filter_upwards [hnhds] with u' hu'
        exact hΨ_on_W (x, u') hu'
      have hd_αinv : HasDerivAt (fun u' ↦ α_inv (u' - x)) (deriv α_inv (x' - x)) x' := by
        have h1 := ((hαinv_cd.differentiable (by simp)) (x' - x)).hasDerivAt.comp x'
          ((hasDerivAt_id x').sub_const x)
        simpa [Function.comp_def] using h1
      have hd_ρ : HasDerivAt (fun u' ↦ ρ (u' - x)) (deriv ρ (x' - x)) x' := by
        have h1 := ((hρ_cd.differentiable (by simp)) (x' - x)).hasDerivAt.comp x'
          ((hasDerivAt_id x').sub_const x)
        simpa [Function.comp_def] using h1
      have hd_ρ' : HasDerivAt (fun u' ↦ deriv ρ (u' - x)) (deriv (deriv ρ) (x' - x)) x' := by
        have hρ'_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ_cd).2
        have h1 := ((hρ'_cd.differentiable (by simp)) (x' - x)).hasDerivAt.comp x'
          ((hasDerivAt_id x').sub_const x)
        simpa [Function.comp_def] using h1
      have hd_y : HasDerivAt (fun u' ↦ y_loc (x, u')) (deriv (fun u' ↦ y_loc (x, u')) x') x' :=
        (TauCeti.hasDerivAt_slice_right
          ((hy_cd.contDiffAt (hW_open.mem_nhds hp)).differentiableAt (by simp))).differentiableAt
          |>.hasDerivAt
      have hd_full := (hd_αinv.fun_add (hd_ρ'.fun_mul (hΔh_d2 (x, x') hp))).fun_sub
        (hd_ρ.fun_mul (hd_αinv.fun_sub hd_y))
      have hderiv_eq : deriv (fun u' ↦ Ψ (x, u')) x' - deriv α_inv (x' - x) =
          deriv (deriv ρ) (x' - x) * Δh (x, x') +
          deriv ρ (x' - x) * ((T (x, y_loc (x, x'))).2 - α_inv (x' - x)) -
          deriv ρ (x' - x) * (α_inv (x' - x) - y_loc (x, x')) -
          ρ (x' - x) * (deriv α_inv (x' - x) - deriv (fun u' ↦ y_loc (x, u')) x') := by
        rw [hev2.deriv_eq, hd_full.deriv]; ring
      have hpert_le : |deriv (fun u' ↦ Ψ (x, u')) x' - deriv α_inv (x' - x)| ≤ δ_pert := by
        rw [hderiv_eq]
        have h1 : |deriv (deriv ρ) (x' - x) * Δh (x, x')| ≤
            M₂ * ((2 * Real.pi * (1 + 2 * β_lo⁻¹) + (1 + β_lo⁻¹) * (c₂ - c₁)) * η) := by
          rw [abs_mul]
          exact mul_le_mul (hρ_d2 _) (hΔh_c0_bound (x, x') hp) (abs_nonneg _) hM₂_nn
        have h2 : |deriv ρ (x' - x) * ((T (x, y_loc (x, x'))).2 - α_inv (x' - x))| ≤
            M₁ * ((1 + β_lo⁻¹) * η) := by
          rw [abs_mul]
          exact mul_le_mul (hρ_d1 _) (hΔh_d2_bound (x, x') hp) (abs_nonneg _) hM₁_nn
        have h3 : |deriv ρ (x' - x) * (α_inv (x' - x) - y_loc (x, x'))| ≤ M₁ * (β_lo⁻¹ * η) := by
          rw [abs_mul]
          exact mul_le_mul (hρ_d1 _) (hΔh_d1_bound (x, x') hp) (abs_nonneg _) hM₁_nn
        have h4 : |ρ (x' - x) * (deriv α_inv (x' - x) - deriv (fun u' ↦ y_loc (x, u')) x')| ≤
            1 * ((2 / β_lo ^ 2) * (1 + L_α * β_lo⁻¹) * η) := by
          rw [abs_mul, abs_of_nonneg (hρ_01 _).1]
          exact mul_le_mul (hρ_01 _).2 (hΔh_d2d1_bound (x, x') hp) (abs_nonneg _) zero_le_one
        have htri : ∀ a b c d : ℝ, |a + b - c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
          calc |a + b - c - d|
              ≤ |a + b - c| + |d| := abs_sub _ _
            _ ≤ |a + b| + |c| + |d| := add_le_add (abs_sub _ _) le_rfl
            _ ≤ |a| + |b| + |c| + |d| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        have hsum := (htri _ _ _ _).trans (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
        have hsum_eq :
            M₂ * ((2 * Real.pi * (1 + 2 * β_lo⁻¹) + (1 + β_lo⁻¹) * (c₂ - c₁)) * η) +
              M₁ * ((1 + β_lo⁻¹) * η) + M₁ * (β_lo⁻¹ * η) +
              1 * ((2 / β_lo ^ 2) * (1 + L_α * β_lo⁻¹) * η) = C_blend * η := by
          dsimp only [C_blend]; ring
        rw [hsum_eq] at hsum
        exact hsum.trans hη_blend
      have hαb := hαinv_bounds (x' - x)
      have habs := abs_le.mp hpert_le
      exact ⟨by linarith [hαb.1, habs.1, hδ1, hβ_hi_half], by linarith [hαb.2, habs.2, hδ2]⟩
    · have hev := hhglob_eq_out (x, x') hp
      have hΨ_ev : (fun u' ↦ Ψ (x, u')) =ᶠ[𝓝 x'] fun u' ↦ α_inv (u' - x) := by
        have hnhds : (fun u' : ℝ ↦ (x, u')) ⁻¹' {q | h_glob =ᶠ[𝓝 q] h₀} ∈ 𝓝 x' :=
          (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            hev.eventuallyEq_nhds
        filter_upwards [hnhds] with u' hu'
        have hslice_ev : (fun u ↦ h_glob (u, u')) =ᶠ[𝓝 x] fun u ↦ h₀ (u, u') :=
          (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hu'
        dsimp only [Ψ]
        rw [hslice_ev.deriv_eq, (hh₀_d1 x u').deriv, neg_neg]
      have hd_αinv : HasDerivAt (fun u' ↦ α_inv (u' - x)) (deriv α_inv (x' - x)) x' := by
        have h1 := ((hαinv_cd.differentiable (by simp)) (x' - x)).hasDerivAt.comp x'
          ((hasDerivAt_id x').sub_const x)
        simpa [Function.comp_def] using h1
      rw [hΨ_ev.deriv_eq, hd_αinv.deriv]
      have hαb := hαinv_bounds (x' - x)
      have h2hi : (2 * β_hi)⁻¹ ≤ β_hi⁻¹ := inv_anti₀ hβ_hi (by linarith)
      have hlo_glob : β_lo⁻¹ ≤ β_glob⁻¹ := inv_anti₀ hβ_glob_pos hβ_glob_lt.le
      exact ⟨h2hi.trans hαb.1, hαb.2.trans hlo_glob⟩
  -- Global fiberwise inversion of `Ψ` to obtain `(F_glob, S_glob)`.
  obtain ⟨X_glob, hXg_cd, hXg_right, hXg_left, hXg_per, hXg_deriv⟩ :=
    exists_smooth_global_fiber_inv (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * β_hi))
      hΨ_cd (fun x x' ↦ (hΨ_deriv_bounds x x').1) hΨ_per
  let Y_glob : ℝ × ℝ → ℝ := fun z ↦ deriv (fun u' ↦ h_glob (z.1, u')) (X_glob z)
  let F_glob : ℝ × ℝ → ℝ × ℝ := fun z ↦ (X_glob z, Y_glob z)
  let S_glob : ℝ × ℝ → ℝ := fun z ↦ h_glob (z.1, X_glob z)
  have hYg_eq : ∀ z : ℝ × ℝ, Y_glob z = fderiv ℝ h_glob (z.1, X_glob z) (0, 1) := fun z ↦
    (TauCeti.hasDerivAt_slice_right ((hhglob_cd.differentiable (by simp)) (z.1, X_glob z))).deriv
  have hYg_cd : ContDiff ℝ (⊤ : ℕ∞) Y_glob := by
    have heq : Y_glob = fun z ↦ ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
        (fderiv ℝ h_glob (z.1, X_glob z)) := funext hYg_eq
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      ((hhglob_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp (contDiff_fst.prodMk hXg_cd))
  have hFg_cd : ContDiff ℝ (⊤ : ℕ∞) F_glob := hXg_cd.prodMk hYg_cd
  have hSg_cd : ContDiff ℝ (⊤ : ℕ∞) S_glob := hhglob_cd.comp (contDiff_fst.prodMk hXg_cd)
  have hYg_per : ∀ x y : ℝ, Y_glob (x + 2 * Real.pi, y) = Y_glob (x, y) := by
    intro x y
    dsimp only [Y_glob]
    rw [hXg_per x y]
    have hd0 : HasDerivAt (fun u' ↦ h_glob (x, u'))
        (deriv (fun u' ↦ h_glob (x, u')) (X_glob (x, y)))
        ((X_glob (x, y) + 2 * Real.pi) - 2 * Real.pi) := by
      rw [add_sub_cancel_right]
      exact (TauCeti.hasDerivAt_slice_right
        ((hhglob_cd.differentiable (by simp)) (x, X_glob (x, y)))).differentiableAt.hasDerivAt
    have hd := hd0.comp (X_glob (x, y) + 2 * Real.pi)
      ((hasDerivAt_id (X_glob (x, y) + 2 * Real.pi)).sub_const (2 * Real.pi))
    have heq_f : (fun u' ↦ h_glob (x + 2 * Real.pi, u')) =
        (fun u' ↦ h_glob (x, u')) ∘ (fun u' ↦ id u' - 2 * Real.pi) := by
      ext u'; simp only [Function.comp_apply, id_eq]
      have := hhglob_per x (u' - 2 * Real.pi)
      simpa [sub_add_cancel] using this
    rw [heq_f]
    simpa using hd.deriv
  have hSg_per : ∀ x y : ℝ, S_glob (x + 2 * Real.pi, y) = S_glob (x, y) := fun x y ↦ by
    dsimp only [S_glob]; rw [hXg_per x y, hhglob_per]
  have hSg_exact : ∀ z dz : ℝ × ℝ,
      fderiv ℝ S_glob z dz = (F_glob z).2 * fderiv ℝ (Prod.fst ∘ F_glob) z dz - z.2 * dz.1 := by
    intro z dz
    have hh_at := (hhglob_cd.differentiable (by simp)) (z.1, X_glob z)
    have hX_at := (hXg_cd.differentiable (by simp)) z
    have hcomp : HasFDerivAt S_glob
        (fderiv ℝ h_glob (z.1, X_glob z) ∘L
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ X_glob z))) z := by
      simpa [Function.comp_def, S_glob] using
        hh_at.hasFDerivAt.comp z
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hX_at.hasFDerivAt)
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst']
    have hsplit : (dz.1, fderiv ℝ X_glob z dz) =
        dz.1 • ((1 : ℝ), (0 : ℝ)) + (fderiv ℝ X_glob z dz) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hd1 : fderiv ℝ h_glob (z.1, X_glob z) (1, 0) = -z.2 := by
      have h1 := hΨ_eq_fderiv (z.1, X_glob z)
      have h2 := hXg_right z.1 z.2
      linarith
    have hd2 : fderiv ℝ h_glob (z.1, X_glob z) (0, 1) = Y_glob z := (hYg_eq z).symm
    rw [hd1, hd2]
    change dz.1 * -z.2 + fderiv ℝ X_glob z dz * Y_glob z =
      Y_glob z * fderiv ℝ X_glob z dz - z.2 * dz.1
    ring
  have hFg_twist : ∀ x y : ℝ, β_glob ≤ deriv (fun y' ↦ (F_glob (x, y')).1) y := by
    intro x y
    change β_glob ≤ deriv (fun y' ↦ X_glob (x, y')) y
    rw [hXg_deriv x y]
    have hle : deriv (fun u' ↦ Ψ (x, u')) (X_glob (x, y)) ≤ β_glob⁻¹ :=
      (hΨ_deriv_bounds x _).2
    have hpos : 0 < deriv (fun u' ↦ Ψ (x, u')) (X_glob (x, y)) :=
      lt_of_lt_of_le (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * β_hi))
        (hΨ_deriv_bounds x _).1
    have hinv : β_glob ≤ (deriv (fun u' ↦ Ψ (x, u')) (X_glob (x, y)))⁻¹ := by
      simpa using inv_anti₀ hpos hle
    exact hinv
  have hExactTwist : _root_.Dynamics.IsExactMonotoneTwistMap F_glob S_glob β_glob :=
    ⟨hβ_glob_pos, hFg_cd.of_le (by simp), hSg_cd.of_le (by simp),
      fun x y ↦ ⟨hXg_per x y, hYg_per x y, hSg_per x y⟩, hSg_exact, hFg_twist⟩
  -- Agreement `F_glob = T` on `ℝ × (a_core, b_core)` and `C^K` proximity.
  let U_core : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo a_core b_core
  have hUcore_open : IsOpen U_core := isOpen_univ.prod isOpen_Ioo
  have hFg_agree : ∀ z ∈ U_core, F_glob z = T z := by
    rintro ⟨x, y⟩ ⟨_, hy1, hy2⟩
    have hzU : (x, y) ∈ U := ⟨trivial, by linarith, by linarith⟩
    have hc0 := abs_le.mp (hX_c0 (x, y) hzU)
    have hα_lo_y : α a_core < α y := hα_mono hy1
    have hα_hi_y : α y < α b_core := hα_mono hy2
    have hshift_in : X (x, y) - x ∈ Set.Ioo d₁ d₂ :=
      ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
    have hpW : (x, X (x, y)) ∈ W := ⟨hc1_d1.trans hshift_in.1, hshift_in.2.trans hd2_c2⟩
    have hW_inner_open : IsOpen {q : ℝ × ℝ | q.2 - q.1 ∈ Set.Ioo d₁ d₂} :=
      isOpen_Ioo.preimage (continuous_snd.sub continuous_fst)
    have hglob_eq_hloc : h_glob =ᶠ[𝓝 (x, X (x, y))] fun q ↦ h_loc q - C₀ := by
      filter_upwards [hW_inner_open.mem_nhds hshift_in] with q hq
      have hqW : q ∈ W := ⟨hc1_d1.trans hq.1, hq.2.trans hd2_c2⟩
      rw [hhglob_eq_W q hqW, hρ_one (q.2 - q.1) ⟨hq.1.le, hq.2.le⟩, one_mul, hΔh_def q]
      ring
    have hΨ_val : Ψ (x, X (x, y)) = y := by
      have hslice_ev : (fun u ↦ h_glob (u, X (x, y))) =ᶠ[𝓝 x]
          fun u ↦ h_loc (u, X (x, y)) - C₀ :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hglob_eq_hloc
      have hdN : HasDerivAt (fun u ↦ h_loc (u, X (x, y)) - C₀) (-y_loc (x, X (x, y))) x := by
        have h1 := TauCeti.hasDerivAt_slice_left
          ((hhloc_cd.contDiffAt (hW_open.mem_nhds hpW)).differentiableAt (by simp))
        have hv := hhloc_fderiv (x, X (x, y)) hpW (1, 0)
        exact (h1.congr_deriv (by linarith [hv])).sub_const C₀
      dsimp only [Ψ]
      rw [hslice_ev.deriv_eq, hdN.deriv, neg_neg, hy_left x y hzU.2 hpW]
    have hXeq : X_glob (x, y) = X (x, y) := by
      have h1 := hXg_left x (X (x, y))
      rwa [hΨ_val] at h1
    have hYeq : Y_glob (x, y) = (T (x, y)).2 := by
      dsimp only [Y_glob]
      rw [hXeq]
      have hslice_ev : (fun u' ↦ h_glob (x, u')) =ᶠ[𝓝 (X (x, y))]
          fun u' ↦ h_loc (x, u') - C₀ :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hglob_eq_hloc
      have hdN : HasDerivAt (fun u' ↦ h_loc (x, u') - C₀)
          (T (x, y_loc (x, X (x, y)))).2 (X (x, y)) := by
        have h1 := TauCeti.hasDerivAt_slice_right
          ((hhloc_cd.contDiffAt (hW_open.mem_nhds hpW)).differentiableAt (by simp))
        have hv := hhloc_fderiv (x, X (x, y)) hpW (0, 1)
        exact (h1.congr_deriv (by linarith [hv])).sub_const C₀
      rw [hslice_ev.deriv_eq, hdN.deriv, hy_left x y hzU.2 hpW]
    exact Prod.ext hXeq hYeq
  refine ⟨F_glob, S_glob, hExactTwist, hFg_cd, hSg_cd, hFg_agree, fun m hm z hz ↦ ?_⟩
  have hz_U : z ∈ U := ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hev_F : F_glob =ᶠ[𝓝 z] T := by
    filter_upwards [hUcore_open.mem_nhds hz] with w hw
    exact hFg_agree w hw
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev_F m).eq_of_nhds]
  have hsub_eq : iteratedFDeriv ℝ m T z -
      iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2)) z =
      iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ T w - (w.1 + α w.2, w.2)) z := by
    have hT_at : ContDiffAt ℝ m T z :=
      (hT_cd.contDiffAt (hU_open.mem_nhds hz_U)).of_le (by simp)
    have hF0_at : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ (p.1 + α p.2, p.2)) z :=
      ((contDiffAt_fst.add (hα_cd.comp contDiff_snd).contDiffAt).prodMk contDiffAt_snd).of_le
        (by simp)
    exact (iteratedFDeriv_sub_apply hT_at hF0_at).symm
  rw [hsub_eq]
  exact hT_diff m (hm.trans (le_max_right 1 K)) z hz_U

/-! ### Non-vacuity witness -/

section Examples

-- Non-vacuity witness for `exists_global_exact_twist_extension` on the linear integrable twist
-- map `F₀(x, y) = (x + y, y)` with `α = id`, `β_lo = β_hi = 1`, `β_glob = 1 / 2`, and `K = 2`.
example :
    ∃ (F_glob : ℝ × ℝ → ℝ × ℝ) (S_glob : ℝ × ℝ → ℝ),
      _root_.Dynamics.IsExactMonotoneTwistMap F_glob S_glob (1 / 2) ∧
      ContDiff ℝ (⊤ : ℕ∞) F_glob ∧
      (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 : ℝ) 2, F_glob z = (z.1 + z.2, z.2)) := by
  obtain ⟨η₀, hη₀, hext⟩ := exists_global_exact_twist_extension (α := id)
    (β_lo := 1) (β_hi := 1) (β_glob := 1 / 2) (a_out := 0) (a_core := 1) (b_core := 2)
    (b_out := 3) zero_lt_one (by norm_num) (by norm_num) contDiff_id
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by norm_num) (by norm_num) (by norm_num)
  let T : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 + z.2, z.2)
  let S : ℝ × ℝ → ℝ := fun z ↦ z.2 ^ 2 / 2
  have hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 3) :=
    (contDiff_fst.add contDiff_snd).prodMk contDiff_snd |>.contDiffOn
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 3) :=
    ((contDiff_snd.pow 2).div_const 2).contDiffOn
  have hT_per : ∀ x : ℝ, ∀ y ∈ Set.Ioo (0 : ℝ) 3,
      (T (x + 2 * Real.pi, y)).1 = (T (x, y)).1 + 2 * Real.pi ∧
      (T (x + 2 * Real.pi, y)).2 = (T (x, y)).2 ∧
      S (x + 2 * Real.pi, y) = S (x, y) := fun x y _ ↦ by
    dsimp only [T, S]; exact ⟨by ring, rfl, rfl⟩
  have hS_exact : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 3, ∀ dz : ℝ × ℝ,
      fderiv ℝ S z dz = (T z).2 * fderiv ℝ (Prod.fst ∘ T) z dz - z.2 * dz.1 := by
    intro z _ dz
    have hSd : HasFDerivAt S (z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2).const_mul
        (1 / 2 : ℝ)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp only [S]; ring)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [smul_apply, smul_eq_mul]
      ring
    have hT1d : HasFDerivAt (Prod.fst ∘ T)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).add
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hSd.fderiv, hT1d.fderiv]
    simp only [T, smul_apply, add_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have hT_diff : ∀ m ≤ max 1 2, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 3,
      ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ T w - (w.1 + id w.2, w.2)) z‖ ≤ 0 := by
    intro m _ z _
    have h0 : (fun w : ℝ × ℝ ↦ T w - (w.1 + id w.2, w.2)) = fun _ ↦ (0 : ℝ × ℝ) := by
      ext w <;> simp [T]
    rw [h0]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [iteratedFDeriv_const_of_ne hm]
  obtain ⟨F_glob, S_glob, hExact, hFg_cd, _, hFg_agree, _⟩ :=
    hext 2 le_rfl hη₀ hT_cd hS_cd hT_per hS_exact hT_diff
  exact ⟨F_glob, S_glob, hExact, hFg_cd, hFg_agree⟩

end Examples

end PaperLib.Dynamics.Hamiltonian.TwistMap

end
