/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Billiard.LazutkinTwistIterate
public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
import PaperLib.Dynamics.Hamiltonian.TwistMap.Extension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Global Generating-Function Extension of the Rescaled Lazutkin Iterate

This module instantiates the general generating-function twist extension theorem
(`PaperLib.Dynamics.Hamiltonian.TwistMap.exists_global_exact_twist_extension`) for the `N`-fold
rescaled Lazutkin action-angle iterate `T_δ^[N]` (`δ = 1 / N`):

- `PaperLib.Dynamics.Billiard.exists_global_twist_extension_of_lazutkin_on`: for any smoothness
  order `K ≤ 334`, any nested vertical strip `(a_core, b_core) ⊂ (5/8, 37/8)`, and any global
  twist constant `β_glob ∈ (0, 1)`, constructs a global `C^∞` exact monotone twist map
  `(F_glob, S_glob)` on `ℝ × ℝ` with twist constant `β_glob` agreeing identically with
  `T_δ^[N]` on `ℝ × (a_core, b_core)` and inheriting the `O(1 / N)` `C^K` proximity bound to
  `F₀(x, y) = (x + α_sqrt y, y)` on `ℝ × (a_core, b_core)`.
- `PaperLib.Dynamics.Billiard.exists_global_twist_extension_of_lazutkin`: the specialization to
  `K = 333`, `(a_core, b_core) = (31/32, 129/32)` (containing `[1, 4]`), and `β_glob = 1 / 4`.

## References

- V. F. Lazutkin, *The existence of caustics for a billiard problem in a convex domain*,
  *Izv. Akad. Nauk SSSR Ser. Mat.* **37** (1973), 186–216; English transl.
  *Math. USSR-Izv.* **7** (1973), 185–214, §§1–3.
- J. Moser, *On invariant curves of area-preserving mappings of an annulus*,
  *Nachr. Akad. Wiss. Göttingen Math.-Phys. Kl. II* (1962), 1–20.
-/

public section

namespace PaperLib.Dynamics.Billiard

open Filter Function MeasureTheory Set Topology

/-- **Parameterized global `C^∞` exact monotone twist extension of the rescaled Lazutkin
`N`-fold iterate.** Given a smooth near-boundary action-angle map `(T_act, S_act)` in Lazutkin
normal form, any smoothness order `K ≤ 334`, any inner strip `(a_core, b_core) ⊂ (5/8, 37/8)`,
and any global twist constant `β_glob ∈ (0, 1)`, there exist a global `C^∞` twist profile
`α_sqrt` (agreeing with `2π √y` on `[1/2, 5]`, with `1 ≤ deriv α_sqrt ≤ 2π`), an integer
threshold `N₀ ≥ 1`, and constants `C_E, K_iter ≥ 0` such that for every `N ≥ N₀` (`δ = 1 / N`),
there is a global `C^∞` exact monotone twist map `(F_glob, S_glob)` on `ℝ × ℝ` with twist
constant `β_glob` that agrees identically with `T_δ^[N]` on `ℝ × (a_core, b_core)` and satisfies
`‖iteratedFDeriv ℝ m F_glob z - iteratedFDeriv ℝ m F₀ z‖ ≤ K_iter * δ` for all `m ≤ K` and
`z ∈ ℝ × (a_core, b_core)`. -/
theorem exists_global_twist_extension_of_lazutkin_on
    {y₀ a_core b_core β_glob : ℝ} {K : ℕ}
    {R_X R_Y : ℝ × ℝ → ℝ} {T_act : ℝ × ℝ → ℝ × ℝ} {S_act : ℝ × ℝ → ℝ}
    (hK : K ≤ 334)
    (ha_core : (5 / 8 : ℝ) < a_core) (hab_core : a_core < b_core) (hb_core : b_core < 37 / 8)
    (hβ_pos : 0 < β_glob) (hβ_lt : β_glob < 1)
    (hy₀ : 0 < y₀)
    (hRX_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_X ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀))
    (hRY_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_Y ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀))
    (hR_per : ∀ x y : ℝ, |y| < y₀ → R_X (x + 1, y) = R_X (x, y) ∧ R_Y (x + 1, y) = R_Y (x, y))
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)))
    (hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)))
    (hT_nf : ∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
      T_act (ξ, η) =
        (ξ + 2 * Real.pi * √η + 2 * Real.pi * η * R_X (ξ / (2 * Real.pi), √η),
          (√η + η * √η * R_Y (ξ / (2 * Real.pi), √η)) ^ 2))
    (hT_per : ∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
      (T_act (ξ + 2 * Real.pi, η)).1 = (T_act (ξ, η)).1 + 2 * Real.pi ∧
      (T_act (ξ + 2 * Real.pi, η)).2 = (T_act (ξ, η)).2 ∧
      S_act (ξ + 2 * Real.pi, η) = S_act (ξ, η))
    (hS_exact : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2), ∀ dz : ℝ × ℝ,
      fderiv ℝ S_act z dz = (T_act z).2 * fderiv ℝ (Prod.fst ∘ T_act) z dz - z.2 * dz.1) :
    ∃ (α_sqrt : ℝ → ℝ) (N₀ : ℕ) (C_E K_iter : ℝ),
      1 ≤ N₀ ∧ 0 ≤ C_E ∧ 0 ≤ K_iter ∧
      ContDiff ℝ (⊤ : ℕ∞) α_sqrt ∧
      (∀ y : ℝ, β_glob ≤ deriv α_sqrt y) ∧
      (∀ y ∈ Set.Icc (1 / 2 : ℝ) 5, α_sqrt y = 2 * Real.pi * √y) ∧
      ∀ N : ℕ, N₀ ≤ N →
        let δ : ℝ := (N : ℝ)⁻¹
        let T_δ : ℝ × ℝ → ℝ × ℝ := fun z ↦
          ((T_act (z.1, δ ^ 2 * z.2)).1, (T_act (z.1, δ ^ 2 * z.2)).2 / δ ^ 2)
        let S_δ : ℝ × ℝ → ℝ := fun z ↦ S_act (z.1, δ ^ 2 * z.2) / δ ^ 2
        ∃ (F_glob : ℝ × ℝ → ℝ × ℝ) (S_glob : ℝ × ℝ → ℝ),
          6 * δ ^ 2 < y₀ ^ 2 ∧
          ContDiffOn ℝ (⊤ : ℕ∞) T_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) S_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
          (∀ ξ : ℝ, ∀ y ∈ Set.Ioo (1 / 4 : ℝ) 6,
            (T_δ (ξ + 2 * Real.pi, y)).1 = (T_δ (ξ, y)).1 + 2 * Real.pi ∧
            (T_δ (ξ + 2 * Real.pi, y)).2 = (T_δ (ξ, y)).2 ∧
            S_δ (ξ + 2 * Real.pi, y) = S_δ (ξ, y)) ∧
          (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6, ∀ dz : ℝ × ℝ,
            fderiv ℝ S_δ z dz = (T_δ z).2 * fderiv ℝ (Prod.fst ∘ T_δ) z dz - z.2 * dz.1) ∧
          (∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
            ‖iteratedFDeriv ℝ m
              (fun w : ℝ × ℝ ↦ T_δ w - (w.1 + δ * (2 * Real.pi * √w.2), w.2)) z‖ ≤
              δ ^ 2 * C_E) ∧
          _root_.Dynamics.IsExactMonotoneTwistMap F_glob S_glob β_glob ∧
          ContDiff ℝ (⊤ : ℕ∞) F_glob ∧
          ContDiff ℝ (⊤ : ℕ∞) S_glob ∧
          (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo a_core b_core,
            F_glob z = T_δ^[N] z) ∧
          (∀ m ≤ K, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo a_core b_core,
            ‖iteratedFDeriv ℝ m F_glob z -
              iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ (p.1 + α_sqrt p.2, p.2)) z‖ ≤
              K_iter * δ) := by
  obtain ⟨α_sqrt, hα_cd, hα_lo, hα_hi, hα_eq⟩ := exists_sqrt_twist_profile
  obtain ⟨N₁, C_E, K_iter, hN₁_ge, hCE_nn, hKiter_nn, hiter⟩ :=
    exists_rescaled_lazutkin_iterate_bounds hy₀ hRX_cd hRY_cd hR_per hT_cd hS_cd hT_nf hT_per
      hS_exact
  obtain ⟨η₀, hη₀_pos, hext⟩ :=
    PaperLib.Dynamics.Hamiltonian.TwistMap.exists_global_exact_twist_extension
      (α := α_sqrt) (β_lo := 1) (β_hi := 2 * Real.pi) (β_glob := β_glob)
      (a_out := 5 / 8) (a_core := a_core) (b_core := b_core) (b_out := 37 / 8)
      zero_lt_one hβ_pos hβ_lt hα_cd hα_lo hα_hi ha_core hab_core hb_core
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((K_iter + 1) / η₀)
  let N₀ : ℕ := max N₁ N₂
  have hN₀_ge1 : 1 ≤ N₀ := hN₁_ge.trans (le_max_left _ _)
  refine ⟨α_sqrt, N₀, C_E, K_iter, hN₀_ge1, hCE_nn, hKiter_nn, hα_cd,
    fun y ↦ hβ_lt.le.trans (hα_lo y), hα_eq, fun N hN ↦ ?_⟩
  dsimp only
  set δ : ℝ := (N : ℝ)⁻¹
  let T_δ : ℝ × ℝ → ℝ × ℝ := fun z ↦
    ((T_act (z.1, δ ^ 2 * z.2)).1, (T_act (z.1, δ ^ 2 * z.2)).2 / δ ^ 2)
  let S_δ : ℝ × ℝ → ℝ := fun z ↦ S_act (z.1, δ ^ 2 * z.2) / δ ^ 2
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hN₀_ge1.trans hN))
  have hδ_pos : 0 < δ := inv_pos.mpr hN_pos
  have hη_lt : K_iter * δ < η₀ := by
    have hlt : (K_iter + 1) / η₀ < (N : ℝ) :=
      hN₂.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
    have h1 : K_iter + 1 < (N : ℝ) * η₀ := (div_lt_iff₀ hη₀_pos).mp hlt
    have h3 : K_iter < (N : ℝ) * η₀ := by linarith
    rw [mul_comm K_iter δ]
    exact (inv_mul_lt_iff₀ hN_pos).mpr h3
  obtain ⟨h6δ2, hTδ_cd, hSδ_cd, hTδ_diff, _, hTN_cd, hSN_cd, hTN_per, hSN_exact, hTN_diff⟩ :=
    hiter N hN1
  have hTδ_per : ∀ ξ : ℝ, ∀ y ∈ Set.Ioo (1 / 4 : ℝ) 6,
      (T_δ (ξ + 2 * Real.pi, y)).1 = (T_δ (ξ, y)).1 + 2 * Real.pi ∧
      (T_δ (ξ + 2 * Real.pi, y)).2 = (T_δ (ξ, y)).2 ∧
      S_δ (ξ + 2 * Real.pi, y) = S_δ (ξ, y) := by
    intro ξ y hy
    have hη_mem : δ ^ 2 * y ∈ Set.Ioo 0 (y₀ ^ 2) :=
      ⟨by nlinarith [sq_pos_of_pos hδ_pos, hy.1], by nlinarith [sq_pos_of_pos hδ_pos, hy.2, h6δ2]⟩
    have hp := hT_per ξ (δ ^ 2 * y) hη_mem
    exact ⟨hp.1, by simp only [T_δ, hp.2.1], by simp only [S_δ, hp.2.2]⟩
  have hSδ_exact : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6, ∀ dz : ℝ × ℝ,
      fderiv ℝ S_δ z dz = (T_δ z).2 * fderiv ℝ (Prod.fst ∘ T_δ) z dz - z.2 * dz.1 := by
    intro z hz dz
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hη_mem : (z.1, δ ^ 2 * z.2) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2) :=
      ⟨trivial, by nlinarith [hz.2.1], by nlinarith [hz.2.2, h6δ2]⟩
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (δ ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL_apply : ∀ w : ℝ × ℝ, L w = (w.1, δ ^ 2 * w.2) := fun w ↦ by simp [L]
    have hS_at : DifferentiableAt ℝ S_act (L z) :=
      (hS_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hη_mem)).differentiableAt (by simp)
    have hT1_at : DifferentiableAt ℝ (Prod.fst ∘ T_act) (L z) :=
      (contDiffAt_fst.comp (L z)
        (hT_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hη_mem))).differentiableAt
        (by simp)
    have hSδ_eq : S_δ = fun w ↦ (δ ^ 2)⁻¹ * S_act (L w) := by
      ext w; simp [S_δ, hL_apply, div_eq_inv_mul]
    have hTδ1_eq : (Prod.fst ∘ T_δ) = (Prod.fst ∘ T_act) ∘ L := by
      ext w; simp [T_δ, hL_apply]
    have hfdS : HasFDerivAt S_δ ((δ ^ 2)⁻¹ • (fderiv ℝ S_act (L z) ∘L L)) z := by
      rw [hSδ_eq]
      exact (hS_at.hasFDerivAt.comp z L.hasFDerivAt).const_mul (δ ^ 2)⁻¹
    have hfdT1 : HasFDerivAt (Prod.fst ∘ T_δ) (fderiv ℝ (Prod.fst ∘ T_act) (L z) ∘L L) z := by
      rw [hTδ1_eq]
      exact hT1_at.hasFDerivAt.comp z L.hasFDerivAt
    rw [hfdS.fderiv, hfdT1.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hex := hS_exact (L z) hη_mem (L dz)
    rw [hex]
    simp only [T_δ, hL_apply]
    field_simp [hδ2_pos.ne']
  have hTN_diff_α : ∀ m ≤ max 1 K, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8),
      ‖iteratedFDeriv ℝ m
        (fun w : ℝ × ℝ ↦ T_δ^[N] w - (w.1 + α_sqrt w.2, w.2)) z‖ ≤ K_iter * δ := by
    intro m hm z hz
    have hev : (fun w : ℝ × ℝ ↦ T_δ^[N] w - (w.1 + α_sqrt w.2, w.2)) =ᶠ[𝓝 z]
        fun w : ℝ × ℝ ↦ T_δ^[N] w - (w.1 + 2 * Real.pi * √w.2, w.2) := by
      have hz_in : z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 5 :=
        ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hz_in] with w hw
      rw [hα_eq w.2 ⟨hw.2.1.le, hw.2.2.le⟩]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev m).eq_of_nhds]
    exact hTN_diff m (by omega) z hz
  obtain ⟨F_glob, S_glob, hExactTwist, hFg_cd, hSg_cd, hFg_agree, hFg_prox⟩ :=
    hext K (mul_nonneg hKiter_nn hδ_pos.le) hη_lt hTN_cd hSN_cd hTN_per hSN_exact hTN_diff_α
  exact ⟨F_glob, S_glob, h6δ2, hTδ_cd, hSδ_cd, hTδ_per, hSδ_exact, hTδ_diff,
    hExactTwist, hFg_cd, hSg_cd, hFg_agree, hFg_prox⟩

/-- **Global `C^∞` exact monotone twist extension of the rescaled Lazutkin `N`-fold iterate.**
Given a smooth near-boundary action-angle map `(T_act, S_act)` in Lazutkin normal form, there
exist a global `C^∞` twist profile `α_sqrt` (agreeing with `2π √y` on `[1/2, 5]`, with
`1 / 4 ≤ deriv α_sqrt`), an integer threshold `N₀ ≥ 1`, and constants `C_E, K_iter ≥ 0` such that
for every `N ≥ N₀` (with `δ = 1 / N`), there is a global `C^∞` exact monotone twist map
`(F_glob, S_glob)` on `ℝ × ℝ` with twist constant `1 / 4` that agrees identically with `T_δ^[N]`
on the open strip `ℝ × (31/32, 129/32)` and satisfies the `C^{333}` proximity bound
`‖iteratedFDeriv ℝ m F_glob z - iteratedFDeriv ℝ m F₀ z‖ ≤ K_iter * δ` on `ℝ × [1, 4]`. -/
theorem exists_global_twist_extension_of_lazutkin
    {y₀ : ℝ} {R_X R_Y : ℝ × ℝ → ℝ} {T_act : ℝ × ℝ → ℝ × ℝ} {S_act : ℝ × ℝ → ℝ}
    (hy₀ : 0 < y₀)
    (hRX_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_X ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀))
    (hRY_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_Y ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀))
    (hR_per : ∀ x y : ℝ, |y| < y₀ → R_X (x + 1, y) = R_X (x, y) ∧ R_Y (x + 1, y) = R_Y (x, y))
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)))
    (hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)))
    (hT_nf : ∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
      T_act (ξ, η) =
        (ξ + 2 * Real.pi * √η + 2 * Real.pi * η * R_X (ξ / (2 * Real.pi), √η),
          (√η + η * √η * R_Y (ξ / (2 * Real.pi), √η)) ^ 2))
    (hT_per : ∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
      (T_act (ξ + 2 * Real.pi, η)).1 = (T_act (ξ, η)).1 + 2 * Real.pi ∧
      (T_act (ξ + 2 * Real.pi, η)).2 = (T_act (ξ, η)).2 ∧
      S_act (ξ + 2 * Real.pi, η) = S_act (ξ, η))
    (hS_exact : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2), ∀ dz : ℝ × ℝ,
      fderiv ℝ S_act z dz = (T_act z).2 * fderiv ℝ (Prod.fst ∘ T_act) z dz - z.2 * dz.1) :
    ∃ (α_sqrt : ℝ → ℝ) (N₀ : ℕ) (C_E K_iter : ℝ),
      1 ≤ N₀ ∧ 0 ≤ C_E ∧ 0 ≤ K_iter ∧
      ContDiff ℝ (⊤ : ℕ∞) α_sqrt ∧
      (∀ y : ℝ, (1 / 4 : ℝ) ≤ deriv α_sqrt y) ∧
      (∀ y ∈ Set.Icc (1 / 2 : ℝ) 5, α_sqrt y = 2 * Real.pi * √y) ∧
      ∀ N : ℕ, N₀ ≤ N →
        let δ : ℝ := (N : ℝ)⁻¹
        let T_δ : ℝ × ℝ → ℝ × ℝ := fun z ↦
          ((T_act (z.1, δ ^ 2 * z.2)).1, (T_act (z.1, δ ^ 2 * z.2)).2 / δ ^ 2)
        let S_δ : ℝ × ℝ → ℝ := fun z ↦ S_act (z.1, δ ^ 2 * z.2) / δ ^ 2
        ∃ (F_glob : ℝ × ℝ → ℝ × ℝ) (S_glob : ℝ × ℝ → ℝ),
          6 * δ ^ 2 < y₀ ^ 2 ∧
          ContDiffOn ℝ (⊤ : ℕ∞) T_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) S_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
          (∀ ξ : ℝ, ∀ y ∈ Set.Ioo (1 / 4 : ℝ) 6,
            (T_δ (ξ + 2 * Real.pi, y)).1 = (T_δ (ξ, y)).1 + 2 * Real.pi ∧
            (T_δ (ξ + 2 * Real.pi, y)).2 = (T_δ (ξ, y)).2 ∧
            S_δ (ξ + 2 * Real.pi, y) = S_δ (ξ, y)) ∧
          (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6, ∀ dz : ℝ × ℝ,
            fderiv ℝ S_δ z dz = (T_δ z).2 * fderiv ℝ (Prod.fst ∘ T_δ) z dz - z.2 * dz.1) ∧
          (∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
            ‖iteratedFDeriv ℝ m
              (fun w : ℝ × ℝ ↦ T_δ w - (w.1 + δ * (2 * Real.pi * √w.2), w.2)) z‖ ≤
              δ ^ 2 * C_E) ∧
          _root_.Dynamics.IsExactMonotoneTwistMap F_glob S_glob (1 / 4) ∧
          ContDiff ℝ (⊤ : ℕ∞) F_glob ∧
          (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (31 / 32 : ℝ) (129 / 32),
            F_glob z = T_δ^[N] z) ∧
          (∀ m ≤ 333, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 : ℝ) 4,
            ‖iteratedFDeriv ℝ m F_glob z -
              iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ (p.1 + α_sqrt p.2, p.2)) z‖ ≤
              K_iter * δ) := by
  obtain ⟨α_sqrt, N₀, C_E, K_iter, hN₀_ge1, hCE_nn, hKiter_nn, hα_cd, hα_lo, hα_eq, hglob⟩ :=
    exists_global_twist_extension_of_lazutkin_on (K := 333)
      (a_core := 31 / 32) (b_core := 129 / 32) (β_glob := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hy₀ hRX_cd hRY_cd hR_per hT_cd hS_cd hT_nf hT_per hS_exact
  refine ⟨α_sqrt, N₀, C_E, K_iter, hN₀_ge1, hCE_nn, hKiter_nn, hα_cd, hα_lo, hα_eq,
    fun N hN ↦ ?_⟩
  obtain ⟨F_glob, S_glob, h6δ2, hTδ_cd, hSδ_cd, hTδ_per, hSδ_exact, hTδ_diff,
      hExact, hFg_cd, _, hFg_agree, hFg_prox⟩ := hglob N hN
  refine ⟨F_glob, S_glob, h6δ2, hTδ_cd, hSδ_cd, hTδ_per, hSδ_exact, hTδ_diff,
    hExact, hFg_cd, hFg_agree, fun m hm z hz ↦ ?_⟩
  exact hFg_prox m hm z ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩

end PaperLib.Dynamics.Billiard

end
