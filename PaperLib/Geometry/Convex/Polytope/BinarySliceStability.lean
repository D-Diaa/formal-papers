/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Polytope.BinaryProjection

import PaperLib.Geometry.Convex.Polytope.KupavskiiWeltge
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stability Arithmetic, Subspace Rank Bounds, and Codimension-Two Slice Analysis

This module establishes, under standard Lean axioms, the stability cross-product inequality,
projected simplex-subset rank lower bounds, and the codimension-two (`dim(span A₀) = d - 2`)
slice analysis used in the Kupavskii–Tsarev stability theorem:

1. **Stability cross-product inequality** (`PaperLib.Convex.stability_cross_bound`): proves
   `(d + f) * (2 ^ (d - 1) + 2 ^ (d - f)) ≤ d * 2 ^ d + 2 * d` for integers `2 ≤ f ≤ d`.
2. **Projected simplex-subset rank bounds**
   (`PaperLib.Convex.card_add_one_le_finrank_span_of_proj_subset`,
   `PaperLib.Convex.card_add_two_le_finrank_span_of_double_fiber`): lower-bounds `dim(span B₁)`
   via dual evaluation against a minimal spanning binary configuration `W ⊆ U₀`.
3. **Codimension-two slice stability (`dim U₀ = d - 2`)**
   (`PaperLib.Convex.card_mul_le_of_finrank_sliceZero_eq_sub_two`): proves
   `A'.card * B'.card ≤ d * 2 ^ d + 2 * d` across all three subcases (`|A₀| = d - 1`,
   `|A₀|, |Y| ≥ d`, and `|Y| = d - 1` with both `|B₀| = 0` and `|B₀| = 2`, including the
   optimal-pivot face-dimension refinement when `B₁` has a unique nonzero projected fiber).

## Main declarations

- `PaperLib.Convex.stability_cross_bound`
- `PaperLib.Convex.card_add_one_le_finrank_span_of_proj_subset`
- `PaperLib.Convex.card_add_two_le_finrank_span_of_double_fiber`
- `PaperLib.Convex.card_mul_le_of_finrank_sliceZero_eq_sub_two`

## References

- A. Kupavskii and D. Tsarev, *European J. Combin.* **135** (2026), 104376.
- A. Kupavskii and S. Weltge, *Binary scalar products*, *J. Combin. Theory Ser. B* **156** (2022),
  18–30.
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.Convex

open _root_.Convex

/-! ### 1. Combinatorial arithmetic inequalities for stability analysis -/

section ArithmeticBounds

private lemma add_two_le_two_mul_two_pow (p : ℕ) : p + 2 ≤ 2 * 2 ^ p := by
  induction p with
  | zero => decide
  | succ k ih =>
    rw [pow_succ']
    omega

private lemma linear_le_two_pow_succ_pred {p : ℕ} (hp : 1 ≤ p) :
    2 * p + 4 ≤ 2 * (2 ^ (p + 1) - 1) := by
  induction p with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have hk_ih := ih hk
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [show 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) from pow_succ' 2 (k + 1)]
      omega

/-- **Auxiliary Inequality 4** (Kupavskii–Tsarev, Section 4): for all integers `2 ≤ f ≤ d`,
`(d + f) * (2 ^ (d - 1) + 2 ^ (d - f)) ≤ d * 2 ^ d + 2 * d`. -/
theorem stability_cross_bound {d f : ℕ} (hf2 : 2 ≤ f) (hfd : f ≤ d) :
    (d + f) * (2 ^ (d - 1) + 2 ^ (d - f)) ≤ d * 2 ^ d + 2 * d := by
  set p := f - 2
  set m := d - f
  have hf_eq : f = p + 2 := by omega
  have hd_eq : d = p + m + 2 := by omega
  have hd1_eq : d - 1 = m + (p + 1) := by omega
  have hd_pow : 2 ^ d = 2 * 2 ^ m * 2 ^ (p + 1) := by
    rw [show d = 1 + m + (p + 1) by omega, pow_add, pow_add, pow_one]
  rw [hd1_eq, pow_add, hd_pow, hd_eq, hf_eq]
  have hlhs : (p + m + 2 + (p + 2)) * (2 ^ m * 2 ^ (p + 1) + 2 ^ m) =
      2 ^ m * ((2 * p + 4) * 2 ^ (p + 1)) +
        2 ^ m * (m * 2 ^ (p + 1) + 2 * p + m + 4) := by ring
  have hrhs : (p + m + 2) * (2 * 2 ^ m * 2 ^ (p + 1)) + 2 * (p + m + 2) =
      2 ^ m * ((2 * p + 4) * 2 ^ (p + 1)) +
        (2 ^ m * (2 * m * 2 ^ (p + 1)) + (2 * p + 2 * m + 4)) := by ring
  rw [hlhs, hrhs]
  refine Nat.add_le_add_left ?_ _
  rcases m with _ | _ | m'
  · simp
  · have hp := add_two_le_two_mul_two_pow p
    rw [show 0 + 1 = 1 from rfl, pow_one, one_mul, mul_one, pow_succ']
    omega
  · rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · rw [hp0]
      rcases m' with _ | _ | m''
      · decide
      · decide
      · have hle : (m'' + 4) * 2 ^ 1 + 2 * 0 + (m'' + 4) + 4 ≤
            2 * (m'' + 4) * 2 ^ 1 := by omega
        exact (Nat.mul_le_mul_left _ hle).trans (Nat.le_add_right _ _)
    · have h1 := linear_le_two_pow_succ_pred hp_pos
      have hpos : 1 ≤ 2 ^ (p + 1) := Nat.one_le_two_pow
      have h2 : 2 * (2 ^ (p + 1) - 1) ≤ (m' + 2) * (2 ^ (p + 1) - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (m' + 2) * 2 ^ (p + 1) + 2 * p + (m' + 2) + 4 ≤
          2 * (m' + 2) * 2 ^ (p + 1) := by
        calc (m' + 2) * 2 ^ (p + 1) + 2 * p + (m' + 2) + 4
            = (m' + 2) * 2 ^ (p + 1) + (2 * p + 4) + (m' + 2) := by ring
          _ ≤ (m' + 2) * 2 ^ (p + 1) + 2 * (2 ^ (p + 1) - 1) + (m' + 2) :=
              Nat.add_le_add_right (Nat.add_le_add_left h1 _) _
          _ ≤ (m' + 2) * 2 ^ (p + 1) + (m' + 2) * (2 ^ (p + 1) - 1) + (m' + 2) :=
              Nat.add_le_add_right (Nat.add_le_add_left h2 _) _
          _ = (m' + 2) * 2 ^ (p + 1) + ((m' + 2) * (2 ^ (p + 1) - 1) + (m' + 2)) := by ring
          _ = (m' + 2) * 2 ^ (p + 1) + (m' + 2) * 2 ^ (p + 1) := by
              rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hpos)]
          _ = 2 * (m' + 2) * 2 ^ (p + 1) := by ring
      exact (Nat.mul_le_mul_left _ h3).trans (Nat.le_add_right _ _)

/-- For `4 ≤ d`, `4 * d ^ 2 ≤ d * 2 ^ d`. -/
private lemma four_mul_sq_le_mul_two_pow {d : ℕ} (hd : 4 ≤ d) : 4 * d ^ 2 ≤ d * 2 ^ d := by
  have hlin : 4 * d ≤ 2 ^ d := by
    revert hd
    induction d with
    | zero => intro hd; omega
    | succ k ih =>
      intro hd
      rcases eq_or_lt_of_le hd with heq | hk4
      · have hk3 : k = 3 := by omega
        subst hk3; decide
      · have hk_ih := ih (by omega)
        rw [pow_succ']
        omega
  calc 4 * d ^ 2 = d * (4 * d) := by ring
    _ ≤ d * 2 ^ d := Nat.mul_le_mul_left d hlin

/-- For `3 ≤ d`, `4 * (d - 1) ^ 2 ≤ d * 2 ^ d + 2 * d`. -/
private lemma four_mul_sub_one_sq_le {d : ℕ} (hd : 3 ≤ d) :
    4 * (d - 1) ^ 2 ≤ d * 2 ^ d + 2 * d := by
  rcases eq_or_lt_of_le hd with rfl | hd4
  · decide
  · calc 4 * (d - 1) ^ 2 ≤ 4 * d ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ d * 2 ^ d := four_mul_sq_le_mul_two_pow hd4
      _ ≤ d * 2 ^ d + 2 * d := Nat.le_add_right _ _

private lemma thirty_six_mul_le_two_pow {d : ℕ} (hd : 9 ≤ d) : 36 * d ≤ 2 ^ d := by
  revert hd
  induction d with
  | zero => intro hd; omega
  | succ k ih =>
    intro hd
    rcases eq_or_lt_of_le hd with heq | hk9
    · have hk8 : k = 8 := by omega
      subst hk8; decide
    · have hk_ih := ih (by omega)
      rw [pow_succ']
      omega

/-- For `5 ≤ d`, `4 * (3 * d - 9) ^ 2 ≤ d * 2 ^ d + 2 * d`. -/
private lemma four_mul_three_mul_sub_nine_sq_le {d : ℕ} (hd : 5 ≤ d) :
    4 * (3 * d - 9) ^ 2 ≤ d * 2 ^ d + 2 * d := by
  rcases lt_or_ge d 9 with hd9 | hd9
  · interval_cases d <;> decide
  · have h1 : 4 * (3 * d - 9) ^ 2 ≤ 36 * d ^ 2 := by
      have hle : 3 * d - 9 ≤ 3 * d := Nat.sub_le _ _
      calc 4 * (3 * d - 9) ^ 2 ≤ 4 * (3 * d) ^ 2 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
        _ = 36 * d ^ 2 := by ring
    calc 4 * (3 * d - 9) ^ 2 ≤ 36 * d ^ 2 := h1
      _ = d * (36 * d) := by ring
      _ ≤ d * 2 ^ d := Nat.mul_le_mul_left d (thirty_six_mul_le_two_pow hd9)
      _ ≤ d * 2 ^ d + 2 * d := Nat.le_add_right _ _

/-- For `3 ≤ d`, `3 * 2 ^ (d - 3) * (2 * d + 1) ≤ d * 2 ^ d`. -/
private lemma three_mul_two_pow_sub_three_mul_le {d : ℕ} (hd : 3 ≤ d) :
    3 * 2 ^ (d - 3) * (2 * d + 1) ≤ d * 2 ^ d := by
  set m := d - 3
  have hd_eq : d = m + 3 := by omega
  rw [hd_eq, pow_add]
  have hlhs : 3 * 2 ^ m * (2 * (m + 3) + 1) = 2 ^ m * (6 * m + 21) := by ring
  have hrhs : (m + 3) * (2 ^ m * 2 ^ 3) = 2 ^ m * (8 * m + 24) := by ring
  rw [hlhs, hrhs]
  exact Nat.mul_le_mul_left _ (by omega)

end ArithmeticBounds

/-! ### 2. Subspace rank lower bounds from projected simplex subsets -/

section SubspaceIndepBounds

/-- If `W ⊆ U₀` spans `U₀` with `0 ∈ W` and `W.card = dim U₀ + 1`, `b_d ∈ B₁ \ {0}` is orthogonal
to `U₀`, and `S ⊆ W \ {0}` lies in `U₀.starProjection '' B₁`, then `S.card + 1 ≤ dim(span B₁)`. -/
theorem card_add_one_le_finrank_span_of_proj_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (U₀ : Submodule ℝ E) {W B₁ S : Finset E} {b_d : E}
    (hWU : (W : Set E) ⊆ U₀) (hspanW : Submodule.span ℝ (W : Set E) = U₀)
    (h0W : (0 : E) ∈ W) (hcardW : W.card = Module.finrank ℝ U₀ + 1)
    (hbd_B₁ : b_d ∈ B₁) (hbd_ne : b_d ≠ 0) (horth_bd : ∀ u ∈ U₀, ⟪u, b_d⟫ = 0)
    (hSW : S ⊆ W.erase 0)
    (hproj_S : ∀ s ∈ S, ∃ b ∈ B₁, (U₀.starProjection b : E) = s) :
    S.card + 1 ≤ Module.finrank ℝ (Submodule.span ℝ (B₁ : Set E)) := by
  obtain ⟨Φ, hΦ⟩ := exists_dualEvalEquiv_of_card_eq_finrank_succ U₀ hWU hspanW h0W hcardW
  have htau_bd : U₀.starProjection b_d = 0 := by
    refine U₀.eq_starProjection_of_mem_orthogonal U₀.zero_mem ?_
    rw [sub_zero, Submodule.mem_orthogonal']
    intro u hu
    rw [real_inner_comm]
    exact horth_bd u hu
  choose b_of hb_mem hb_proj using fun s : ↥S ↦ hproj_S s.1 s.2
  let V₁ : Submodule ℝ E := Submodule.span ℝ (B₁ : Set E)
  let F₀ : ((↥S → ℝ) × ℝ) →ₗ[ℝ] V₁ :=
    { toFun := fun p ↦
        (∑ s : ↥S, p.1 s • ⟨b_of s, Submodule.subset_span (hb_mem s)⟩) +
          p.2 • ⟨b_d, Submodule.subset_span hbd_B₁⟩
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum, smul_add] }
  have hF₀_inj : Function.Injective F₀ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨c, μ⟩ hzero
    have hzeroE : (∑ s : ↥S, c s • b_of s) + μ • b_d = 0 := by
      simpa [F₀, Submodule.coe_sum] using congrArg Subtype.val hzero
    have htau0 : ∑ s : ↥S, c s • (s.1 : E) = 0 := by
      have h1 := congrArg (fun x : E ↦ (U₀.starProjection x : E)) hzeroE
      simp only [map_add, map_sum, map_smul, map_zero, hb_proj, htau_bd,
        smul_zero, add_zero] at h1
      exact h1
    have hc0 : c = 0 := by
      funext s₀
      let w₀ : ↥(W.erase 0) := ⟨s₀.1, hSW s₀.2⟩
      let d₀ := Φ.symm (Pi.single w₀ (1 : ℝ))
      have hin := congrArg (fun x : E ↦ ⟪x, d₀.1⟫) htau0
      rw [sum_inner, inner_zero_left] at hin
      have hterm : ∀ s : ↥S, ⟪c s • s.1, d₀.1⟫ = if s = s₀ then c s₀ else 0 := fun s ↦ by
        rw [real_inner_smul_left]
        let ws : ↥(W.erase 0) := ⟨s.1, hSW s.2⟩
        have hd_eval : ⟪s.1, d₀.1⟫ = (Φ d₀) ws := (hΦ d₀ ws).symm
        have hd_app : Φ d₀ = Pi.single w₀ (1 : ℝ) := Φ.apply_symm_apply _
        rw [hd_eval, hd_app]
        by_cases hss : s = s₀
        · subst hss; simp [w₀, ws]
        · have hw_ne : ws ≠ w₀ := fun h ↦
            hss (Subtype.ext (congrArg (fun x : ↥(W.erase 0) ↦ (x : E)) h))
          simp [Pi.single_eq_of_ne hw_ne, hss]
      rw [Finset.sum_congr rfl fun s _ ↦ hterm s] at hin
      simpa [Pi.zero_apply] using hin
    subst hc0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hzeroE
    have hμ0 : μ = 0 := (smul_eq_zero.mp hzeroE).resolve_right hbd_ne
    exact Prod.ext rfl hμ0
  have hfin := LinearMap.finrank_le_finrank_of_injective hF₀_inj
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self] at hfin
  simpa [Fintype.card_coe] using hfin

/-- Strengthened rank lower bound `S.card + 2 ≤ dim(span B₁)` when `B₁` additionally contains two
elements with distinct `orthLineProj b_d` projections and equal `U₀.starProjection` projections. -/
theorem card_add_two_le_finrank_span_of_double_fiber {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (U₀ : Submodule ℝ E) {W B₁ S : Finset E} {b_d b_α b_β : E}
    (hWU : (W : Set E) ⊆ U₀) (hspanW : Submodule.span ℝ (W : Set E) = U₀)
    (h0W : (0 : E) ∈ W) (hcardW : W.card = Module.finrank ℝ U₀ + 1)
    (hbd_B₁ : b_d ∈ B₁) (hbd_ne : b_d ≠ 0) (horth_bd : ∀ u ∈ U₀, ⟪u, b_d⟫ = 0)
    (hSW : S ⊆ W.erase 0)
    (hproj_S : ∀ s ∈ S, ∃ b ∈ B₁, (U₀.starProjection b : E) = s)
    (hbα : b_α ∈ B₁) (hbβ : b_β ∈ B₁)
    (hπ_ne : orthLineProj b_d b_α ≠ orthLineProj b_d b_β)
    (hτ_eq : U₀.starProjection b_α = U₀.starProjection b_β) :
    S.card + 2 ≤ Module.finrank ℝ (Submodule.span ℝ (B₁ : Set E)) := by
  obtain ⟨Φ, hΦ⟩ := exists_dualEvalEquiv_of_card_eq_finrank_succ U₀ hWU hspanW h0W hcardW
  have htau_bd : U₀.starProjection b_d = 0 := by
    refine U₀.eq_starProjection_of_mem_orthogonal U₀.zero_mem ?_
    rw [sub_zero, Submodule.mem_orthogonal']
    intro u hu
    rw [real_inner_comm]
    exact horth_bd u hu
  choose b_of hb_mem hb_proj using fun s : ↥S ↦ hproj_S s.1 s.2
  let V₁ : Submodule ℝ E := Submodule.span ℝ (B₁ : Set E)
  let w_diff : V₁ := ⟨b_α - b_β, Submodule.sub_mem _ (Submodule.subset_span hbα)
    (Submodule.subset_span hbβ)⟩
  have htau_w : U₀.starProjection (b_α - b_β) = 0 := by rw [map_sub, hτ_eq, sub_self]
  have hpi_w_ne : orthLineProj b_d (b_α - b_β) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr hπ_ne
  let F : ((↥S → ℝ) × ℝ × ℝ) →ₗ[ℝ] V₁ :=
    { toFun := fun p ↦
        (∑ s : ↥S, p.1 s • ⟨b_of s, Submodule.subset_span (hb_mem s)⟩) +
          p.2.1 • w_diff + p.2.2 • ⟨b_d, Submodule.subset_span hbd_B₁⟩
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum, smul_add] }
  have hF_inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro ⟨c, lam, μ⟩ hzero
    have hzeroE : (∑ s : ↥S, c s • b_of s) + lam • (b_α - b_β) + μ • b_d = 0 := by
      simpa [F, w_diff, Submodule.coe_sum, add_assoc] using
        congrArg Subtype.val hzero
    have htau0 : ∑ s : ↥S, c s • (s.1 : E) = 0 := by
      have h1 := congrArg (fun x : E ↦ (U₀.starProjection x : E)) hzeroE
      simp only [map_add, map_sum, map_smul, map_zero, hb_proj, htau_w, htau_bd,
        smul_zero, add_zero] at h1
      exact h1
    have hc0 : c = 0 := by
      funext s₀
      let w₀ : ↥(W.erase 0) := ⟨s₀.1, hSW s₀.2⟩
      let d₀ := Φ.symm (Pi.single w₀ (1 : ℝ))
      have hin := congrArg (fun x : E ↦ ⟪x, d₀.1⟫) htau0
      rw [sum_inner, inner_zero_left] at hin
      have hterm : ∀ s : ↥S, ⟪c s • s.1, d₀.1⟫ = if s = s₀ then c s₀ else 0 := fun s ↦ by
        rw [real_inner_smul_left]
        let ws : ↥(W.erase 0) := ⟨s.1, hSW s.2⟩
        have hd_eval : ⟪s.1, d₀.1⟫ = (Φ d₀) ws := (hΦ d₀ ws).symm
        have hd_app : Φ d₀ = Pi.single w₀ (1 : ℝ) := Φ.apply_symm_apply _
        rw [hd_eval, hd_app]
        by_cases hss : s = s₀
        · subst hss; simp [w₀, ws]
        · have hw_ne : ws ≠ w₀ := fun h ↦
            hss (Subtype.ext (congrArg (fun x : ↥(W.erase 0) ↦ (x : E)) h))
          simp [Pi.single_eq_of_ne hw_ne, hss]
      rw [Finset.sum_congr rfl fun s _ ↦ hterm s] at hin
      simpa [Pi.zero_apply] using hin
    subst hc0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hzeroE
    have hpi0 : lam • orthLineProj b_d (b_α - b_β) = 0 := by
      have h2 := congrArg (orthLineProj b_d) hzeroE
      rw [map_add, map_smul, map_smul, orthLineProj_self hbd_ne, smul_zero, add_zero,
        map_zero] at h2
      exact h2
    have hlam0 : lam = 0 := (smul_eq_zero.mp hpi0).resolve_right hpi_w_ne
    subst hlam0
    rw [zero_smul, zero_add] at hzeroE
    have hμ0 : μ = 0 := (smul_eq_zero.mp hzeroE).resolve_right hbd_ne
    exact Prod.ext rfl (Prod.ext rfl hμ0)
  have hfin := LinearMap.finrank_le_finrank_of_injective hF_inj
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_self] at hfin
  simpa [Fintype.card_coe, add_assoc] using hfin

end SubspaceIndepBounds

/-! ### 3. Codimension-two slice stability (`dim(span A₀) = d - 2`) -/

section CodimTwoSliceStability

/-- **Case 2 (`dim(span A₀) = d - 2`) of Kupavskii–Tsarev**: if `3 ≤ d`, `(A', B')` is a normalized
inclusion-maximal spanning binary scalar product pair with optimal pivot `b_d ∈ B' \ {0}`,
`dim(span A₀) = d - 2`, and the Kupavskii–Tsarev bound holds on `span A₀` for spanning pairs
of cardinality at least `(d - 2) + 2`, then `A'.card * B'.card ≤ d * 2 ^ d + 2 * d`. -/
theorem card_mul_le_of_finrank_sliceZero_eq_sub_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} {A' B' : Finset E} {b_d : E}
    (hd3 : 3 ≤ d) (hdim : Module.finrank ℝ E = d)
    (hsA' : Submodule.span ℝ (A' : Set E) = ⊤)
    (hsB' : Submodule.span ℝ (B' : Set E) = ⊤)
    (hmax' : IsMaximalInnerBinaryPair ℝ (A' : Set E) (B' : Set E))
    (hB'_card_le : B'.card ≤ A'.card)
    (hbdB' : b_d ∈ B') (hbd_ne' : b_d ≠ 0)
    (hcard_le' : (binarySliceOne A' b_d).card ≤ (binarySliceZero A' b_d).card)
    (hphi_opt' : ∀ b ∈ B', b ≠ 0 →
      max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b : Set E)))
          (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b : Set E))) ≤
        max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b_d : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b_d : Set E))))
    (hr_eq : Module.finrank ℝ (Submodule.span ℝ (binarySliceZero A' b_d : Set E)) = d - 2)
    (h_ih_U₀ : ∀ {X_U Y_U : Finset ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E))},
      Submodule.span ℝ (X_U : Set ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E))) = ⊤ →
      Submodule.span ℝ (Y_U : Set ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E))) = ⊤ →
      IsInnerBinaryScalarProductPair ℝ
        (X_U : Set ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E)))
        (Y_U : Set ↥(Submodule.span ℝ (binarySliceZero A' b_d : Set E))) →
      (d - 2) + 2 ≤ X_U.card → (d - 2) + 2 ≤ Y_U.card →
      X_U.card * Y_U.card ≤ (d - 2) * 2 ^ (d - 2) + 2 * (d - 2)) :
    A'.card * B'.card ≤ d * 2 ^ d + 2 * d := by
  classical
  have hpair' := hmax'.isInnerBinaryScalarProductPair ℝ
  have h0A' : (0 : E) ∈ A' := hmax'.zero_mem_left
  have h0B' : (0 : E) ∈ B' := hmax'.zero_mem_right
  have hbd_bin : ∀ a ∈ A', ⟪a, b_d⟫ = 0 ∨ ⟪a, b_d⟫ = 1 :=
    fun a ha ↦ (isInnerBinaryScalarProductPair_iff ℝ).mp hpair' a ha b_d hbdB'
  obtain ⟨a₁_ref, ha₁_ref⟩ := binarySliceOne_nonempty_of_span_top hsA' hbd_bin hbd_ne'
  let A₀ := binarySliceZero A' b_d
  let A₁ := binarySliceOne A' b_d
  let B_hat := signedFlipFinset A₀ A₁ B' a₁_ref
  let π := orthLineProj b_d
  let U₀ : Submodule ℝ E := Submodule.span ℝ (A₀ : Set E)
  let P := B_hat.image π
  let Y := P.image U₀.starProjection
  have hr_U₀ : Module.finrank ℝ U₀ = d - 2 := hr_eq
  have hA₁_le_A₀ : A₁.card ≤ A₀.card := hcard_le'
  have hA'_sum : A₀.card + A₁.card = A'.card :=
    card_binarySliceZero_add_card_binarySliceOne hbd_bin
  obtain ⟨hA₀_sub, hY_sub, hA₀_span, hY_span, h0_A₀, h0_Y, hpair_Y, _⟩ :
      (A₀ : Set E) ⊆ U₀ ∧ (Y : Set E) ⊆ U₀ ∧
        Submodule.span ℝ (A₀ : Set E) = U₀ ∧
        Submodule.span ℝ (Y : Set E) = U₀ ∧
        (0 : E) ∈ A₀ ∧ (0 : E) ∈ Y ∧
        IsInnerBinaryScalarProductPair ℝ (A₀ : Set E) (Y : Set E) ∧
        Module.finrank ℝ U₀ ≤ Module.finrank ℝ E - 1 :=
    projectedPair_in_span_sliceZero hsA' hsB' hpair' h0A' h0B' hbdB' hbd_ne' ha₁_ref
  have hA₀_lb : d - 1 ≤ A₀.card := by
    have h1 : Module.finrank ℝ U₀ + 1 ≤ A₀.card :=
      finrank_add_one_le_card_of_span_eq U₀ hA₀_sub hA₀_span h0_A₀
    omega
  have hY_lb : d - 1 ≤ Y.card := by
    have h1 : Module.finrank ℝ U₀ + 1 ≤ Y.card :=
      finrank_add_one_le_card_of_span_eq U₀ hY_sub hY_span h0_Y
    omega
  -- Subcase 2b: |A₀| = d - 1
  rcases eq_or_lt_of_le hA₀_lb with hA₀_eq | hA₀_gt
  · have hA'_le : A'.card ≤ 2 * (d - 1) := by omega
    calc A'.card * B'.card ≤ A'.card * A'.card := Nat.mul_le_mul_left _ hB'_card_le
      _ ≤ (2 * (d - 1)) * (2 * (d - 1)) := Nat.mul_le_mul hA'_le hA'_le
      _ = 4 * (d - 1) ^ 2 := by ring
      _ ≤ d * 2 ^ d + 2 * d := four_mul_sub_one_sq_le hd3
  -- Now d ≤ A₀.card; split on Y.card = d - 1 vs d ≤ Y.card
  rcases eq_or_lt_of_le hY_lb with hY_eq | hY_gt
  · -- Subcase 2a: Y.card = d - 1 and d ≤ A₀.card
    have hspec := signedFlipFinset_spec hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
    have hpart := projPartition_spec hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
    have hclaim3 := card_image_orthLineProj_le hsA' hsB' hmax' hbdB' hbd_ne' ha₁_ref hphi_opt'
    have hU₀_orth_bd : ∀ v ∈ U₀, ⟪v, b_d⟫ = 0 := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem a ha => exact (mem_binarySliceZero.mp ha).2
      | zero => exact inner_zero_left b_d
      | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
      | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
    -- Every b ∈ B' has b ∈ B_hat or -b ∈ B_hat (bijection by equal cardinality & antipodal-free)
    have hB'_in_Bhat : ∀ b ∈ B', b ∈ B_hat ∨ -b ∈ B_hat := by
      let toB : ↥B_hat → ↥B' := fun x ↦
        if hxB : x.1 ∈ B' then ⟨x.1, hxB⟩
        else ⟨-x.1, (hspec.2.2.2.2.1 x.1 x.2).resolve_left hxB⟩
      have htoB_inj : Function.Injective toB := by
        intro x₁ x₂ heq
        apply Subtype.ext
        have hval := congrArg Subtype.val heq
        dsimp only [toB] at hval
        split_ifs at hval with h1 h2 h2
        · change x₁.1 = x₂.1 at hval
          exact hval
        · change x₁.1 = -x₂.1 at hval
          have hnx₁ : -x₁.1 ∈ B_hat := by rw [neg_eq_iff_eq_neg.mpr hval]; exact x₂.2
          have hx₁0 := (isAntipodalFree_iff.mp hspec.2.2.2.2.2.1) x₁.1 x₁.2 hnx₁
          have hx₂0 : x₂.1 = 0 := neg_eq_zero.mp (hval.symm.trans hx₁0)
          exact hx₁0.trans hx₂0.symm
        · change -x₁.1 = x₂.1 at hval
          have hnx₂ : -x₂.1 ∈ B_hat := by rw [neg_eq_iff_eq_neg.mpr hval.symm]; exact x₁.2
          have hx₂0 := (isAntipodalFree_iff.mp hspec.2.2.2.2.2.1) x₂.1 x₂.2 hnx₂
          have hx₁0 : x₁.1 = 0 := neg_eq_zero.mp (hval.trans hx₂0)
          exact hx₁0.trans hx₂0.symm
        · change -x₁.1 = -x₂.1 at hval
          exact neg_injective hval
      have hcard_Bhat : B_hat.card = B'.card := hspec.1
      have hcard_eq : Fintype.card ↥B_hat = Fintype.card ↥B' := by
        simp [Fintype.card_coe, hcard_Bhat]
      have hsurj : Function.Surjective toB :=
        (Fintype.bijective_iff_injective_and_card toB).mpr ⟨htoB_inj, hcard_eq⟩ |>.2
      intro b hb
      obtain ⟨x, hx⟩ := hsurj ⟨b, hb⟩
      have hval := congrArg Subtype.val hx
      dsimp only [toB] at hval
      split_ifs at hval with hxB
      · change x.1 = b at hval
        exact Or.inl (hval ▸ x.2)
      · change -x.1 = b at hval
        exact Or.inr (by rw [← hval, neg_neg]; exact x.2)
    -- Dual closure of A₀ on U₀ implies A₀.card = 2 ^ (d - 2)
    have hA₀_closed : ∀ v ∈ U₀, (∀ y ∈ Y, ⟪v, y⟫ = 0 ∨ ⟪v, y⟫ = 1) → v ∈ A₀ := by
      intro v hv hy_bin
      refine mem_binarySliceZero.mpr ⟨?_, hU₀_orth_bd v hv⟩
      refine (((isMaximalInnerBinaryPair_iff ℝ).mp hmax').1 v).mpr fun b hb ↦ ?_
      by_cases horth_b : ∀ a ∈ A₀, ⟪a, b⟫ = 0
      · left
        clear hy_bin
        induction hv using Submodule.span_induction with
        | mem a ha => exact horth_b a ha
        | zero => exact inner_zero_left b
        | add u₁ u₂ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
        | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
      · push Not at horth_b
        obtain ⟨a₀, ha₀, ha₀_ne⟩ := horth_b
        have hb_hat : b ∈ B_hat := by
          rcases hB'_in_Bhat b hb with hpos | hneg
          · exact hpos
          · exfalso
            have hnb_B' : -b ∈ B' := hspec.2.2.2.2.2.2.2.1 (-b) hneg
              ⟨a₀, ha₀, by rw [inner_neg_right, neg_ne_zero]; exact ha₀_ne⟩
            have hb_ne0 : b ≠ 0 := fun h0 ↦ ha₀_ne (by rw [h0, inner_zero_right])
            exact hpair'.neg_notMem_right hsA' hb hb_ne0 hnb_B'
        let y_b := U₀.starProjection (π b)
        have hy_b_mem : y_b ∈ Y :=
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb_hat)
        have hv_eq : ⟪v, b⟫ = ⟪v, y_b⟫ := by
          have h0 := U₀.starProjection_inner_eq_zero (π b) v hv
          rw [inner_sub_left, real_inner_comm v (π b), real_inner_comm v y_b] at h0
          rw [← inner_orthLineProj_of_orth (hU₀_orth_bd v hv)]
          linarith
        rw [hv_eq]
        exact hy_bin y_b hy_b_mem
    have hA₀_card_eq : A₀.card = 2 ^ (d - 2) := by
      have hlb := two_pow_finrank_le_card_of_dual_closed U₀ hY_sub hY_span h0_Y
        (by omega) hA₀_closed
      rw [hr_eq] at hlb
      have hub : A₀.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)) :=
        card_le_two_pow_finrank_vectorSpan_of_innerPair (S := A₀) hsB' hpair'
          (fun a ha ↦ (mem_binarySliceZero.mp ha).1)
      have hvspan : vectorSpan ℝ (A₀ : Set E) = U₀ := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr h0_A₀)]
        congr 1
        ext x
        simp [vsub_eq_sub]
      have hdim_eq : Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)) = d - 2 :=
        (congrArg (fun W : Submodule ℝ E ↦ Module.finrank ℝ W) hvspan).trans hr_eq
      rw [hdim_eq] at hub
      exact le_antisymm hub hlb
    let B_star := projSingletons B_hat b_d
    let B_zero := projZeroDoubles A₀ B_hat b_d
    let B_one := projOneDoubles A₀ B_hat b_d
    obtain ⟨hc5_1, hc5_0⟩ :
        A₁.card * B_one.card ≤ 2 ^ Module.finrank ℝ E ∧
          A₀.card * (B_zero.card + 2) ≤ 2 ^ Module.finrank ℝ E :=
      card_slice_mul_doubles_le hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
    rw [hdim] at hc5_1
    rw [hdim, hA₀_card_eq] at hc5_0
    have hB₀_le2 : B_zero.card ≤ 2 := by
      have hpow : 2 ^ d = 2 ^ (d - 2) * 4 := by
        rw [show d = (d - 2) + 2 by omega, pow_add]; norm_num
      have hpos : 0 < 2 ^ (d - 2) := Nat.pos_of_ne_zero (by positivity)
      rw [hpow] at hc5_0
      exact Nat.le_of_add_le_add_right (Nat.le_of_mul_le_mul_left hc5_0 hpos)
    have hB₀_even : B_zero.card = 2 * (B_zero.image π).card :=
      hpart.2.2.2.2.2.2.2.2.2.2.1
    have hP₀_le1 : (B_zero.image π).card ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos (B_zero.image π).card with hP₀_0 | hP₀_pos
    · -- Subcase 2a(i): B_zero.card = 0
      have hB₀_0 : B_zero.card = 0 := by omega
      have hP_ub : P.card ≤ 2 * (d - 1) := by
        have hc3 : P.card ≤ 2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ U₀) * Y.card :=
          hclaim3.2
        rw [hdim, hr_U₀, show d - 1 - (d - 2) = 1 by omega, pow_one,
          hY_eq.symm] at hc3
        exact hc3
      have hslack : A'.card * B'.card + (A₀.card - A₁.card) * B_star.card =
          2 * A₀.card * P.card + A₁.card * (B_zero.card + B_one.card) :=
        card_mul_add_slack_eq hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref hcard_le'
      have hterm1 : 2 * A₀.card * P.card ≤ (d - 1) * 2 ^ d := by
        rw [hA₀_card_eq]
        calc 2 * 2 ^ (d - 2) * P.card ≤ 2 * 2 ^ (d - 2) * (2 * (d - 1)) :=
              Nat.mul_le_mul_left _ hP_ub
          _ = (d - 1) * (2 ^ (d - 2) * 4) := by ring
          _ = (d - 1) * 2 ^ d := by rw [show d = (d - 2) + 2 by omega, pow_add]; norm_num
      have htot : A'.card * B'.card ≤ d * 2 ^ d := by
        have h1 : A'.card * B'.card ≤ 2 * A₀.card * P.card + A₁.card * B_one.card := by
          rw [hB₀_0, zero_add] at hslack
          omega
        calc A'.card * B'.card
            ≤ 2 * A₀.card * P.card + A₁.card * B_one.card := h1
          _ ≤ (d - 1) * 2 ^ d + 2 ^ d := Nat.add_le_add hterm1 hc5_1
          _ = (d - 1 + 1) * 2 ^ d := by ring
          _ = d * 2 ^ d := by rw [Nat.sub_add_cancel (by omega)]
      exact htot.trans (Nat.le_add_right _ _)
    · -- Subcase 2a(ii): (B_zero.image π).card = 1, B_zero.card = 2
      have hP₀_1 : (B_zero.image π).card = 1 := by omega
      have hB₀_2 : B_zero.card = 2 := by omega
      let P_star := B_star.image π
      let P_zero := B_zero.image π
      let P_one := B_one.image π
      have hP_part : P_star ∪ P_zero ∪ P_one = P := hpart.2.2.2.2.2.2.2.2.1
      let τ : E →ₗ[ℝ] E := (U₀.starProjection : E →ₗ[ℝ] E)
      have hfib_le2 : ∀ z ∈ Y, (P.filter fun u ↦ τ u = z).card ≤ 2 := by
        intro z hz
        have hc : (P.filter fun u ↦ τ u = z).card ≤
            2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ U₀) := hclaim3.1 z hz
        rwa [hdim, hr_U₀, show d - 1 - (d - 2) = 1 by omega, pow_one] at hc
      -- Fiber of τ over 0 in P is {0, w₀} where P_zero = {w₀} and 0 ∈ P_one
      have h0_P₁ : (0 : E) ∈ P_one :=
        Finset.mem_image.mpr ⟨0, hpart.2.2.2.2.2.2.2.2.2.2.2.2.1, map_zero π⟩
      obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hP₀_1
      have hw₀_P₀ : w₀ ∈ P_zero := by
        change w₀ ∈ B_zero.image π
        rw [hw₀_eq]
        exact Finset.mem_singleton_self w₀
      obtain ⟨b_z, hb_z, rfl⟩ := Finset.mem_image.mp hw₀_P₀
      have hπbz_ne0 : π b_z ≠ 0 ∧ ∀ a ∈ A₀, ⟪a, π b_z⟫ = 0 :=
        ⟨fun h0 ↦ Finset.disjoint_left.mp hpart.2.2.2.2.2.2.2.1 hw₀_P₀ (h0 ▸ h0_P₁),
          fun a ha ↦ by
            rw [inner_orthLineProj_of_orth (mem_binarySliceZero.mp ha).2]
            exact hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b_z hb_z a ha⟩
      have hτ_w₀ : τ (π b_z) = 0 := by
        change U₀.starProjection (π b_z) = 0
        refine U₀.eq_starProjection_of_mem_orthogonal U₀.zero_mem ?_
        rw [sub_zero, Submodule.mem_orthogonal']
        intro v hv
        rw [real_inner_comm]
        induction hv using Submodule.span_induction with
        | mem a ha => exact hπbz_ne0.2 a ha
        | zero => exact inner_zero_left _
        | add u₁ u₂ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
        | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
      have hF0_eq : (P.filter fun u ↦ τ u = 0) = {0, π b_z} := by
        have hsub0 : ({0, π b_z} : Finset E) ⊆ P.filter fun u ↦ τ u = 0 := by
          intro u hu
          rw [Finset.mem_filter]
          rcases Finset.mem_insert.mp hu with rfl | hw
          · refine ⟨?_, map_zero τ⟩
            rw [← hP_part]
            exact Finset.mem_union_right _ h0_P₁
          · rw [Finset.mem_singleton.mp hw]
            refine ⟨?_, hτ_w₀⟩
            rw [← hP_part]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hw₀_P₀)
        exact (Finset.eq_of_subset_of_card_le hsub0
          ((hfib_le2 0 h0_Y).trans_eq (Finset.card_pair hπbz_ne0.1.symm).symm)).symm
      let Y' := Y.erase 0
      have hY'_card : Y'.card = d - 2 := by
        have hc : Y'.card + 1 = Y.card := Finset.card_erase_add_one h0_Y
        omega
      have hPstar_maps : P_star.image τ ⊆ Y' := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        refine Finset.mem_erase.mpr ⟨fun hτ0 ↦ ?_, ?_⟩
        · have huP : u ∈ P := by
            rw [← hP_part]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
          have hu_pair : u ∈ ({0, π b_z} : Finset E) :=
            hF0_eq ▸ Finset.mem_filter.mpr ⟨huP, hτ0⟩
          rcases Finset.mem_insert.mp hu_pair with rfl | hw
          · exact Finset.disjoint_left.mp hpart.2.2.2.2.2.2.1 hu h0_P₁
          · rw [Finset.mem_singleton.mp hw] at hu
            exact Finset.disjoint_left.mp hpart.2.2.2.2.2.1 hu hw₀_P₀
        · refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
          rw [← hP_part]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
      let P_one' := P_one.erase 0
      let S_one := P_one'.image τ
      have hS_one_sub : S_one ⊆ Y' := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hu_ne0, hu_P₁⟩ := Finset.mem_erase.mp hu
        refine Finset.mem_erase.mpr ⟨fun hτ0 ↦ ?_, ?_⟩
        · have huP : u ∈ P := by
            rw [← hP_part]
            exact Finset.mem_union_right _ hu_P₁
          have hu_pair : u ∈ ({0, π b_z} : Finset E) :=
            hF0_eq ▸ Finset.mem_filter.mpr ⟨huP, hτ0⟩
          rcases Finset.mem_insert.mp hu_pair with rfl | hw
          · exact hu_ne0 rfl
          · rw [Finset.mem_singleton.mp hw] at hu_P₁
            exact Finset.disjoint_right.mp hpart.2.2.2.2.2.2.2.1 hu_P₁ hw₀_P₀
        · refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
          rw [← hP_part]
          exact Finset.mem_union_right _ hu_P₁
      let T₂ := Y'.filter fun y ↦ 2 ≤ (P_one'.filter fun u ↦ τ u = y).card
      have hT₂_sub : T₂ ⊆ S_one := by
        intro y hy
        obtain ⟨_, hge2⟩ := Finset.mem_filter.mp hy
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (P_one'.filter fun u ↦ τ u = y).card)
        exact Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      -- Bound B'.card ≤ 2 * d + S_one.card + T₂.card
      have hB'_ub : B'.card ≤ 2 * d + S_one.card + T₂.card := by
        have hPstar_sum : P_star.card = ∑ y ∈ Y', (P_star.filter fun u ↦ τ u = y).card := by
          rw [Finset.card_eq_sum_card_image τ P_star]
          refine Finset.sum_subset hPstar_maps fun y _ hy_not ↦ ?_
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hτu
          exact hy_not (Finset.mem_image.mpr ⟨u, hu, hτu⟩)
        have hPone'_sum : P_one'.card = ∑ y ∈ Y', (P_one'.filter fun u ↦ τ u = y).card := by
          rw [Finset.card_eq_sum_card_image τ P_one']
          refine Finset.sum_subset hS_one_sub fun y _ hy_not ↦ ?_
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hτu
          exact hy_not (Finset.mem_image.mpr ⟨u, hu, hτu⟩)
        have hpt : ∀ y ∈ Y', (P_star.filter fun u ↦ τ u = y).card +
            2 * (P_one'.filter fun u ↦ τ u = y).card ≤
            2 + (if y ∈ S_one then 1 else 0) + (if y ∈ T₂ then 1 else 0) := by
          intro y hy
          have hdisj_y : Disjoint (P_star.filter fun u ↦ τ u = y)
              (P_one'.filter fun u ↦ τ u = y) :=
            Finset.disjoint_filter_filter
              (hpart.2.2.2.2.2.2.1.mono_right (Finset.erase_subset 0 P_one))
          have hsub_P : (P_star.filter fun u ↦ τ u = y) ∪ (P_one'.filter fun u ↦ τ u = y) ⊆
              P.filter fun u ↦ τ u = y := by
            intro u hu
            rw [Finset.mem_filter]
            rcases Finset.mem_union.mp hu with hs | ho
            · obtain ⟨hus, hτ⟩ := Finset.mem_filter.mp hs
              refine ⟨?_, hτ⟩
              rw [← hP_part]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ hus)
            · obtain ⟨huo, hτ⟩ := Finset.mem_filter.mp ho
              refine ⟨?_, hτ⟩
              rw [← hP_part]
              exact Finset.mem_union_right _ (Finset.mem_of_mem_erase huo)
          have hsum_le2 : (P_star.filter fun u ↦ τ u = y).card +
              (P_one'.filter fun u ↦ τ u = y).card ≤ 2 := by
            rw [← Finset.card_union_of_disjoint hdisj_y]
            exact (Finset.card_le_card hsub_P).trans (hfib_le2 y (Finset.mem_of_mem_erase hy))
          by_cases hyS : y ∈ S_one
          · by_cases hyT : y ∈ T₂
            · simp only [hyS, hyT, ↓reduceIte]; omega
            · have hlt2 : (P_one'.filter fun u ↦ τ u = y).card < 2 := by
                by_contra! hge
                exact hyT (Finset.mem_filter.mpr ⟨hy, hge⟩)
              simp only [hyS, hyT, ↓reduceIte]; omega
          · have ho0 : (P_one'.filter fun u ↦ τ u = y).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro u hu hτu
              exact hyS (Finset.mem_image.mpr ⟨u, hu, hτu⟩)
            have hyT : y ∉ T₂ := fun h ↦ hyS (hT₂_sub h)
            simp only [hyS, hyT, ↓reduceIte, ho0]; omega
        have hS_ind : ∑ y ∈ Y', (if y ∈ S_one then (1 : ℕ) else 0) = S_one.card := by
          have h1 : ∑ y ∈ S_one, (if y ∈ S_one then (1 : ℕ) else 0) = ∑ _y ∈ S_one, 1 :=
            Finset.sum_congr rfl fun y hy ↦ by simp [hy]
          rw [← Finset.sum_subset hS_one_sub (fun y _ hy ↦ by simp [hy]), h1,
            Finset.sum_const, smul_eq_mul, mul_one]
        have hT_ind : ∑ y ∈ Y', (if y ∈ T₂ then (1 : ℕ) else 0) = T₂.card := by
          have h1 : ∑ y ∈ T₂, (if y ∈ T₂ then (1 : ℕ) else 0) = ∑ _y ∈ T₂, 1 :=
            Finset.sum_congr rfl fun y hy ↦ by simp [hy]
          rw [← Finset.sum_subset (hT₂_sub.trans hS_one_sub) (fun y _ hy ↦ by simp [hy]), h1,
            Finset.sum_const, smul_eq_mul, mul_one]
        have hcomb : P_star.card + 2 * P_one'.card ≤ 2 * Y'.card + S_one.card + T₂.card := by
          rw [hPstar_sum, hPone'_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          calc ∑ y ∈ Y', ((P_star.filter fun u ↦ τ u = y).card +
                2 * (P_one'.filter fun u ↦ τ u = y).card)
              ≤ ∑ y ∈ Y', (2 + (if y ∈ S_one then 1 else 0) + (if y ∈ T₂ then 1 else 0)) :=
                Finset.sum_le_sum hpt
            _ = (∑ _y ∈ Y', 2) + (∑ y ∈ Y', if y ∈ S_one then 1 else 0) +
                (∑ y ∈ Y', if y ∈ T₂ then 1 else 0) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ = 2 * Y'.card + S_one.card + T₂.card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm _ 2, hS_ind, hT_ind]
        have hB_sum : B_star.card + B_zero.card + B_one.card = B'.card := hpart.2.2.2.2.1
        have hs_c : B_star.card = P_star.card := hpart.2.2.2.2.2.2.2.2.2.1
        have ho_c : B_one.card = 2 * P_one.card := hpart.2.2.2.2.2.2.2.2.2.2.2.1
        have hP₁_er : P_one'.card + 1 = P_one.card := Finset.card_erase_add_one h0_P₁
        omega
      -- Every s ∈ S_one comes from U₀.starProjection of an element of B_one
      have hproj_S_one : ∀ s ∈ S_one, ∃ b ∈ B_one, (U₀.starProjection b : E) = s := by
        intro s hs
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hu)
        exact ⟨b, hb, (starProjection_span_sliceZero_orthLineProj A' b_d b).symm⟩
      have hfib_one := projOneDoubles_fiber_pair hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
      have hA₁_card_ub : A₁.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) :=
        card_le_two_pow_finrank_vectorSpan_of_innerPair (S := A₁) hsB' hpair'
          (fun a ha ↦ (mem_binarySliceOne.mp ha).1)
      have hdim_sum_one : Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) +
          Module.finrank ℝ (Submodule.span ℝ (B_one : Set E)) ≤ d := by
        rw [← hdim]
        refine finrank_vectorSpan_add_finrank_span_le fun y hy x₁ hx₁ x₂ hx₂ ↦ ?_
        rcases hfib_one.1 y hy with h0 | h1
        · rw [h0 x₁ hx₁, h0 x₂ hx₂]
        · rw [h1 x₁ hx₁, h1 x₂ hx₂]
      have hS_le_d2 : S_one.card ≤ d - 2 := (Finset.card_le_card hS_one_sub).trans_eq hY'_card
      -- Split on T₂.Nonempty vs T₂ = ∅
      by_cases hT₂_ne : T₂.Nonempty
      · obtain ⟨y₀, hy₀⟩ := hT₂_ne
        have hy₀_ge2 : 2 ≤ (P_one'.filter fun u ↦ τ u = y₀).card := (Finset.mem_filter.mp hy₀).2
        obtain ⟨u_α, hu_α⟩ := Finset.card_pos.mp
          (by omega : 0 < (P_one'.filter fun u ↦ τ u = y₀).card)
        have hpos_er : 0 < ((P_one'.filter fun u ↦ τ u = y₀).erase u_α).card := by
          have := Finset.card_erase_add_one hu_α
          omega
        obtain ⟨u_β, hu_β_er⟩ := Finset.card_pos.mp hpos_er
        obtain ⟨hu_βα_ne, hu_β⟩ := Finset.mem_erase.mp hu_β_er
        obtain ⟨b_α, hb_α, rfl⟩ :=
          Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hu_α).1)
        obtain ⟨b_β, hb_β, rfl⟩ :=
          Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hu_β).1)
        have hτ_αβ : U₀.starProjection b_α = U₀.starProjection b_β := by
          have hα : τ (π b_α) = U₀.starProjection b_α :=
            starProjection_span_sliceZero_orthLineProj A' b_d b_α
          have hβ : τ (π b_β) = U₀.starProjection b_β :=
            starProjection_span_sliceZero_orthLineProj A' b_d b_β
          exact hα.symm.trans ((Finset.mem_filter.mp hu_α).2.trans
            ((Finset.mem_filter.mp hu_β).2.symm.trans hβ))
        have hrank_B₁ : S_one.card + 2 ≤ Module.finrank ℝ (Submodule.span ℝ (B_one : Set E)) :=
          card_add_two_le_finrank_span_of_double_fiber U₀ hY_sub hY_span h0_Y
            (by omega) hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbd_ne' hU₀_orth_bd hS_one_sub
            hproj_S_one hb_α hb_β hu_βα_ne.symm hτ_αβ
        set m := S_one.card with hm_def
        have hm_pos : 1 ≤ m :=
          Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨y₀, hy₀⟩) (Finset.card_le_card hT₂_sub)
        have hT₂_le_m : T₂.card ≤ m := Finset.card_le_card hT₂_sub
        have hA₁_le : A₁.card ≤ 2 ^ (d - 2 - m) :=
          hA₁_card_ub.trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hA'_le : A'.card ≤ 2 ^ (d - 2) + 2 ^ (d - 2 - m) := by omega
        have hB'_le : B'.card ≤ 2 * (d + m) := by omega
        calc A'.card * B'.card
            ≤ (2 ^ (d - 2) + 2 ^ (d - 2 - m)) * (2 * (d + m)) :=
              Nat.mul_le_mul hA'_le hB'_le
          _ = (d + m) * (2 * 2 ^ (d - 2) + 2 * 2 ^ (d - 2 - m)) := by ring
          _ = (d + m) * (2 ^ (d - 1) + 2 ^ (d - (m + 1))) := by
              have h1 : 2 * 2 ^ (d - 2) = 2 ^ (d - 1) := by
                conv_rhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
              have h2 : 2 * 2 ^ (d - 2 - m) = 2 ^ (d - (m + 1)) := by
                conv_rhs => rw [show d - (m + 1) = (d - 2 - m) + 1 by omega, pow_succ']
              rw [h1, h2]
          _ ≤ (d + (m + 1)) * (2 ^ (d - 1) + 2 ^ (d - (m + 1))) :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ d * 2 ^ d + 2 * d := stability_cross_bound (by omega) (by omega)
      · -- T₂ = ∅, so T₂.card = 0 and B'.card ≤ 2 * d + S_one.card
        have hT₂_0 : T₂.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hT₂_ne)
        set m := S_one.card with hm_def
        have hB'_le : B'.card ≤ 2 * d + m := by omega
        have hrank_B₁ : S_one.card + 1 ≤ Module.finrank ℝ (Submodule.span ℝ (B_one : Set E)) :=
          card_add_one_le_finrank_span_of_proj_subset U₀ hY_sub hY_span h0_Y
            (by omega) hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbd_ne' hU₀_orth_bd hS_one_sub hproj_S_one
        rcases m with _ | _ | m'
        · -- m = 0
          have hA'_le : A'.card ≤ 2 ^ (d - 1) := by
            have h1 : A'.card ≤ 2 * 2 ^ (d - 2) := by omega
            rwa [show 2 * 2 ^ (d - 2) = 2 ^ (d - 1) by
              conv_rhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']] at h1
          calc A'.card * B'.card ≤ 2 ^ (d - 1) * (2 * d) :=
                Nat.mul_le_mul hA'_le (by omega)
            _ = d * (2 * 2 ^ (d - 1)) := by ring
            _ = d * 2 ^ d := by
                rw [show 2 * 2 ^ (d - 1) = 2 ^ d by
                  conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']]
            _ ≤ d * 2 ^ d + 2 * d := Nat.le_add_right _ _
        · -- m = 1: optimal-pivot slice refinement gives dim(dir A₁) ≤ d - 3
          have hS_pos : 0 < S_one.card := by omega
          obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp hS_pos
          obtain ⟨u₁, hu₁_er, _⟩ := Finset.mem_image.mp hs₁
          obtain ⟨hu₁_ne0, hu₁_P₁⟩ := Finset.mem_erase.mp hu₁_er
          obtain ⟨b_star, hb_star_B₁, hb_star_π, hb_star_A₁, _⟩ := hfib_one.2 u₁ hu₁_P₁
          have hb_star_B' : b_star ∈ B' := hpart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb_star_B₁
          have hb_star_ne : b_star ≠ 0 := fun h0 ↦ hu₁_ne0 (by rw [← hb_star_π, h0, map_zero])
          have hvspan_eq : vectorSpan ℝ (A₀ : Set E) = Submodule.span ℝ (A₀ : Set E) := by
            rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr h0_A₀)]
            congr 1
            ext x
            simp [vsub_eq_sub]
          have hvspan_A₀ : Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)) = d - 2 :=
            (congrArg (fun W : Submodule ℝ E ↦ Module.finrank ℝ W) hvspan_eq).trans hr_eq
          have hvspan_A₁_le2 : Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) ≤ d - 2 := by omega
          have hsub_star : insert (0 : E) (A₁ : Set E) ⊆
              (binarySliceZero A' b_star : Set E) := by
            intro x hx
            rw [Finset.mem_coe, mem_binarySliceZero]
            rcases Set.mem_insert_iff.mp hx with rfl | hx₁
            · exact ⟨h0A', inner_zero_left b_star⟩
            · exact ⟨(mem_binarySliceOne.mp hx₁).1, hb_star_A₁ x hx₁⟩
          have hgrow : Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) + 1 ≤
              Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b_star : Set E)) :=
            (finrank_vectorSpan_insert_gt_of_inner_ne ⟨a₁_ref, ha₁_ref⟩
              (fun x hx ↦ (mem_binarySliceOne.mp hx).2)
              (by rw [inner_zero_left]; exact zero_ne_one)).trans
              (Submodule.finrank_mono (vectorSpan_mono ℝ hsub_star))
          have hopt_star : max
              (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A' b_star : Set E)))
              (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A' b_star : Set E))) ≤
              max (Module.finrank ℝ (vectorSpan ℝ (A₀ : Set E)))
                (Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E))) :=
            hphi_opt' b_star hb_star_B' hb_star_ne
          have hvspan_A₁_le3 : Module.finrank ℝ (vectorSpan ℝ (A₁ : Set E)) ≤ d - 3 := by omega
          have hA₁_le : A₁.card ≤ 2 ^ (d - 3) :=
            hA₁_card_ub.trans (Nat.pow_le_pow_right (by omega) hvspan_A₁_le3)
          have hA'_le : A'.card ≤ 3 * 2 ^ (d - 3) := by
            have h2 : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
              conv_lhs => rw [show d - 2 = (d - 3) + 1 by omega, pow_succ']
            omega
          calc A'.card * B'.card ≤ (3 * 2 ^ (d - 3)) * (2 * d + 1) :=
                Nat.mul_le_mul hA'_le hB'_le
            _ ≤ d * 2 ^ d := three_mul_two_pow_sub_three_mul_le hd3
            _ ≤ d * 2 ^ d + 2 * d := Nat.le_add_right _ _
        · -- m ≥ 2 (m = m' + 2 ≤ d - 2, so 4 ≤ d)
          have hA₁_le : A₁.card ≤ 2 ^ (d - 1 - (m' + 2)) :=
            hA₁_card_ub.trans (Nat.pow_le_pow_right (by omega) (by omega))
          rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
          · -- m = 2 (4 ≤ d)
            have hd4 : 4 ≤ d := by omega
            have hA'_le : A'.card ≤ 3 * 2 ^ (d - 3) := by
              have h2 : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
                conv_lhs => rw [show d - 2 = (d - 3) + 1 by omega, pow_succ']
              have h3 : d - 1 - 2 = d - 3 := by omega
              rw [h3] at hA₁_le
              omega
            calc A'.card * B'.card ≤ (3 * 2 ^ (d - 3)) * (2 * d + 2) :=
                  Nat.mul_le_mul hA'_le hB'_le
              _ = 2 ^ (d - 3) * (6 * d + 6) := by ring
              _ ≤ 2 ^ (d - 3) * (8 * d) := Nat.mul_le_mul_left _ (by omega)
              _ = d * (2 ^ (d - 3) * 2 ^ 3) := by ring
              _ = d * 2 ^ d := by rw [← pow_add, show d - 3 + 3 = d by omega]
              _ ≤ d * 2 ^ d + 2 * d := Nat.le_add_right _ _
          · -- m ≥ 3 (5 ≤ d)
            have hd5 : 5 ≤ d := by omega
            have hA₁_le4 : A₁.card ≤ 2 ^ (d - 4) :=
              hA₁_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
            have hA'_le : A'.card ≤ 5 * 2 ^ (d - 4) := by
              have h4 : 2 ^ (d - 2) = 4 * 2 ^ (d - 4) := by
                rw [show d - 2 = (d - 4) + 2 by omega, pow_add]; ring
              omega
            have hB'_le3 : B'.card ≤ 3 * d - 2 := by omega
            calc A'.card * B'.card ≤ (5 * 2 ^ (d - 4)) * (3 * d - 2) :=
                  Nat.mul_le_mul hA'_le hB'_le3
              _ = 2 ^ (d - 4) * (5 * (3 * d - 2)) := by ring
              _ ≤ 2 ^ (d - 4) * (16 * d) := Nat.mul_le_mul_left _ (by omega)
              _ = d * (2 ^ (d - 4) * 2 ^ 4) := by ring
              _ = d * 2 ^ d := by rw [← pow_add, show d - 4 + 4 = d by omega]
              _ ≤ d * 2 ^ d + 2 * d := Nat.le_add_right _ _
  · -- Subcase 2c: d ≤ A₀.card and d ≤ Y.card
    obtain ⟨X_U, Y_U, hcX, hcY, hspX, hspY, hpU⟩ :=
      exists_submodule_binaryPair U₀ hA₀_sub hY_sub hA₀_span hY_span hpair_Y
    have hd5 : 5 ≤ d := by
      by_contra! hd4
      exact kupavskiiTsarev_of_finrank_le_two (E := ↥U₀) (by omega) hspX hspY hpU
        (by omega) (by omega)
    have hih : A₀.card * Y.card ≤ (d - 2) * 2 ^ (d - 2) + 2 * (d - 2) := by
      rw [← hcX, ← hcY]
      exact h_ih_U₀ hspX hspY hpU (by omega) (by omega)
    have hclaim3 : P.card ≤ 2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ U₀) * Y.card :=
      (card_image_orthLineProj_le hsA' hsB' hmax' hbdB' hbd_ne' ha₁_ref hphi_opt').2
    rw [hdim, hr_U₀, show d - 1 - (d - 2) = 1 by omega, pow_one] at hclaim3
    have hterm1 : 2 * A₀.card * P.card ≤ (d - 2) * 2 ^ d + 8 * (d - 2) := by
      calc 2 * A₀.card * P.card ≤ 2 * A₀.card * (2 * Y.card) :=
            Nat.mul_le_mul_left _ hclaim3
        _ = 4 * (A₀.card * Y.card) := by ring
        _ ≤ 4 * ((d - 2) * 2 ^ (d - 2) + 2 * (d - 2)) := Nat.mul_le_mul_left 4 hih
        _ = (d - 2) * (2 ^ (d - 2) * 2 ^ 2) + 8 * (d - 2) := by ring
        _ = (d - 2) * 2 ^ d + 8 * (d - 2) := by rw [← pow_add, show d - 2 + 2 = d by omega]
    let B_zero := projZeroDoubles A₀ B_hat b_d
    let B_one := projOneDoubles A₀ B_hat b_d
    have hslack : A'.card * B'.card + (A₀.card - A₁.card) * (projSingletons B_hat b_d).card =
        2 * A₀.card * P.card + A₁.card * (B_zero.card + B_one.card) :=
      card_mul_add_slack_eq hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref hcard_le'
    obtain ⟨hc5_1, hc5_0⟩ :
        A₁.card * B_one.card ≤ 2 ^ Module.finrank ℝ E ∧
          A₀.card * (B_zero.card + 2) ≤ 2 ^ Module.finrank ℝ E :=
      card_slice_mul_doubles_le hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
    rw [hdim] at hc5_1 hc5_0
    have hsum_ub : A'.card * B'.card + 2 * A₀.card ≤ d * 2 ^ d + 8 * d - 16 := by
      have hle1 : A'.card * B'.card ≤
          2 * A₀.card * P.card + A₀.card * B_zero.card + A₁.card * B_one.card := by
        have hdist : A₁.card * (B_zero.card + B_one.card) ≤
            A₀.card * B_zero.card + A₁.card * B_one.card := by
          rw [Nat.left_distrib]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hA₁_le_A₀) _
        omega
      have hpow_sum : (d - 2) * 2 ^ d + 2 ^ d + 2 ^ d = d * 2 ^ d := by
        calc (d - 2) * 2 ^ d + 2 ^ d + 2 ^ d = (d - 2 + 2) * 2 ^ d := by ring
          _ = d * 2 ^ d := by rw [show d - 2 + 2 = d by omega]
      have hc5_0' : A₀.card * B_zero.card + 2 * A₀.card ≤ 2 ^ d := by
        calc A₀.card * B_zero.card + 2 * A₀.card = A₀.card * (B_zero.card + 2) := by ring
          _ ≤ 2 ^ d := hc5_0
      omega
    by_cases hA₀_large : 3 * d - 8 ≤ A₀.card
    · omega
    · have hA'_le : A'.card ≤ 2 * (3 * d - 9) := by omega
      calc A'.card * B'.card ≤ A'.card * A'.card := Nat.mul_le_mul_left _ hB'_card_le
        _ ≤ (2 * (3 * d - 9)) * (2 * (3 * d - 9)) := Nat.mul_le_mul hA'_le hA'_le
        _ = 4 * (3 * d - 9) ^ 2 := by ring
        _ ≤ d * 2 ^ d + 2 * d := four_mul_three_mul_sub_nine_sq_le hd5

end CodimTwoSliceStability

end PaperLib.Convex
