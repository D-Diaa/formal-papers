/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Convex.StrictConvexSpace

import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Strict Schur–Ostrowski Inequality and Strictly Convex Norms

Building on `PaperLib.Analysis.Convex.Majorization` (`TauCeti.decSort`, `TauCeti.MajorizedBy`,
`TauCeti.IsAntitoneRobinHoodStep`, `TauCeti.exists_antitone_robinHood_chain_of_majorizedBy`) and
`TauCeti.Analysis.Convex.StrictConvexSpace` (`TauCeti.strictConvexOn_norm_rpow`), this module
develops the weak and strict multivariate Schur–Ostrowski majorization inequalities together with a
typeclass-diamond-free predicate `Convex.IsStrictlyConvexNorm` for strictly convex norms on
arbitrary real vector spaces:

1. **Sorted Robin Hood steps and multivariate Schur–Ostrowski inequalities**:
   `Convex.le_of_convexOn_of_antitoneRobinHoodStep`,
   `Convex.lt_of_strictConvexOn_of_antitoneRobinHoodStep`,
   `Convex.convexOn_decSort_le_of_majorizedBy`, and
   `Convex.strictConvexOn_decSort_lt_of_majorizedBy`.
2. **Strictly convex norms on arbitrary real vector spaces (`Convex.IsStrictlyConvexNorm`)**:
   norm axioms, ray-collinearity characterization of triangle-inequality equality
   (`Convex.IsStrictlyConvexNorm.sameRay_iff_add_eq`,
   `Convex.IsStrictlyConvexNorm.add_lt_of_not_sameRay`), open-segment ball contraction
   (`Convex.IsStrictlyConvexNorm.midpoint_lt`, `Convex.IsStrictlyConvexNorm.combo_lt`),
   equivalence with `StrictConvexSpace ℝ E`
   (`Convex.strictConvexSpace_iff_isStrictlyConvexNorm`), and invariance under real linear
   equivalences (`LinearEquiv.isStrictlyConvexNorm_comp`,
   `LinearEquiv.isStrictlyConvexNorm_comp_iff`).
3. **Squared/power strict convexity and strict Schur monotonicity of norms**:
   `Convex.IsStrictlyConvexNorm.strictConvexOn_sq`,
   `Convex.IsStrictlyConvexNorm.strictConvexOn_rpow`,
   `Convex.IsStrictlyConvexNorm.le_of_majorizedBy`, and
   `Convex.IsStrictlyConvexNorm.lt_of_majorizedBy`.
4. **Finite `ℓᵖ` models and endpoint sharpness witnesses**:
   `Convex.isStrictlyConvexNorm_norm_piLp` and `Convex.isStrictlyConvexNorm_norm_toLp` for
   `1 < p < ∞`, permutation invariance `Convex.norm_toLp_comp_perm`, `ℓᵖ` majorization bounds
   `Convex.norm_toLp_le_of_majorizedBy` and `Convex.norm_toLp_lt_of_majorizedBy`, positive
   witnesses on `ℝ`, `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`, and `PiLp 1 (fun _ : Fin 1 ↦ ℝ)`, negative
   endpoint witnesses for `p = 1` and `p = ⊤` when `2 ≤ Fintype.card ι`, and a concrete `Fin 2`
   majorization witness `(1, 1) ≺ (2, 0)` separating `ℓ²` strict decrease from `ℓ¹` equality.

## Main declarations

* `Convex.le_of_convexOn_of_antitoneRobinHoodStep`,
  `Convex.lt_of_strictConvexOn_of_antitoneRobinHoodStep`,
  `Convex.convexOn_decSort_le_of_majorizedBy`,
  `Convex.strictConvexOn_decSort_lt_of_majorizedBy`,
  `Convex.majorizedBy_add_decSort`, `Convex.majorizedBy_decSort_add_decSort`,
  `Convex.convexOn_add_le_add_decSort`
* `Convex.IsStrictlyConvexNorm`, `Convex.isStrictlyConvexNorm_def`,
  `Convex.isStrictlyConvexNorm_iff`, `Convex.IsStrictlyConvexNorm.add_lt_of_not_sameRay`,
  `Convex.IsStrictlyConvexNorm.sameRay_iff_add_eq`,
  `Convex.IsStrictlyConvexNorm.midpoint_lt`, `Convex.IsStrictlyConvexNorm.combo_lt`,
  `Convex.strictConvexSpace_iff_isStrictlyConvexNorm`,
  `LinearEquiv.isStrictlyConvexNorm_comp`, `LinearEquiv.isStrictlyConvexNorm_comp_iff`
* `Convex.IsStrictlyConvexNorm.strictConvexOn_sq`,
  `Convex.IsStrictlyConvexNorm.strictConvexOn_rpow`,
  `Convex.IsStrictlyConvexNorm.le_of_majorizedBy`,
  `Convex.IsStrictlyConvexNorm.lt_of_majorizedBy`
* `Convex.isStrictlyConvexNorm_norm_piLp`, `Convex.isStrictlyConvexNorm_norm_toLp`,
  `Convex.norm_toLp_comp_perm`, `Convex.norm_toLp_le_of_majorizedBy`,
  `Convex.norm_toLp_lt_of_majorizedBy`
* `Convex.isStrictlyConvexNorm_norm_real`,
  `Convex.isStrictlyConvexNorm_norm_piLp_two_fin2`,
  `Convex.isStrictlyConvexNorm_norm_piLp_one_fin1`,
  `Convex.not_isStrictlyConvexNorm_norm_piLp_one`,
  `Convex.not_isStrictlyConvexNorm_norm_piLp_top`,
  `Convex.exists_majorizedBy_strict_toLp_two_eq_one_fin2`
-/

@[expose] public section

open Finset Function Set
open scoped ENNReal

namespace Convex

open TauCeti

/-! ### 1. Weak and strict multivariate Schur–Ostrowski inequalities -/

section SchurOstrowski

variable {n : ℕ}

/-- Every antitone-preserving Robin Hood step decreases any permutation-invariant convex function
on `Fin n → ℝ`. -/
theorem le_of_convexOn_of_antitoneRobinHoodStep {x y : Fin n → ℝ}
    (hstep : IsAntitoneRobinHoodStep x y) {f : (Fin n → ℝ) → ℝ}
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ), f (z ∘ σ) = f z)
    (hf : ConvexOn ℝ univ f) : f y ≤ f x := by
  obtain ⟨i, j, t, ⟨ht0, ht1⟩, rfl⟩ := hstep.exists_convex_swap
  calc f (t • x + (1 - t) • (x ∘ Equiv.swap i j))
      ≤ t * f x + (1 - t) * f (x ∘ Equiv.swap i j) :=
        hf.2 (mem_univ x) (mem_univ _) ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    _ = f x := by rw [hperm]; ring

/-- Every nontrivial antitone-preserving Robin Hood step (`y ≠ x`) strictly decreases any
permutation-invariant strictly convex function on `Fin n → ℝ`. -/
theorem lt_of_strictConvexOn_of_antitoneRobinHoodStep {x y : Fin n → ℝ}
    (hstep : IsAntitoneRobinHoodStep x y) (hne : y ≠ x) {f : (Fin n → ℝ) → ℝ}
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ), f (z ∘ σ) = f z)
    (hf : StrictConvexOn ℝ univ f) : f y < f x := by
  rcases isAntitoneRobinHoodStep_iff.mp hstep with ⟨_, hy, i, j, δ, hij, hδ, _, rfl⟩
  have hij_ne : i ≠ j := hij.ne
  have hδ_pos : 0 < δ := by
    refine lt_of_le_of_ne hδ fun h0 ↦ hne ?_
    ext k
    by_cases hki : k = i
    · subst hki; simp [robinHood_apply_left x hij_ne, ← h0]
    · by_cases hkj : k = j
      · subst hkj; simp [robinHood_apply_right x hij_ne, ← h0]
      · exact robinHood_apply_of_ne x hki hkj δ
  have h2δ : 2 * δ ≤ x i - x j := by
    have hyij : robinHood x i j δ j ≤ robinHood x i j δ i := hy hij.le
    rw [robinHood_apply_left x hij_ne, robinHood_apply_right x hij_ne] at hyij
    linarith
  have hdiff_pos : 0 < x i - x j := by linarith
  have hswap_ne : x ≠ x ∘ Equiv.swap i j := fun h ↦ by
    have hi := congr_fun h i
    simp only [comp_apply, Equiv.swap_apply_left] at hi
    linarith
  set t : ℝ := 1 - δ / (x i - x j)
  have ht_pos : 0 < t := by
    have hdiv : δ / (x i - x j) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hdiff_pos zero_lt_two]
      linarith
    linarith
  have h1t_pos : 0 < 1 - t := by
    simp only [t, sub_sub_cancel]
    exact div_pos hδ_pos hdiff_pos
  have hcomb : robinHood x i j δ = t • x + (1 - t) • (x ∘ Equiv.swap i j) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, comp_apply, t]
    by_cases hki : k = i
    · subst hki; rw [robinHood_apply_left x hij_ne, Equiv.swap_apply_left]; field_simp; ring
    · by_cases hkj : k = j
      · subst hkj; rw [robinHood_apply_right x hij_ne, Equiv.swap_apply_right]; field_simp; ring
      · rw [robinHood_apply_of_ne x hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]; ring
  rw [hcomb]
  calc f (t • x + (1 - t) • (x ∘ Equiv.swap i j))
      < t * f x + (1 - t) * f (x ∘ Equiv.swap i j) :=
        hf.2 (mem_univ x) (mem_univ _) hswap_ne ht_pos h1t_pos (add_sub_cancel t 1)
    _ = f x := by rw [hperm]; ring

private lemma chain_apply_le_of_step_le {m : ℕ} {c : Fin (m + 1) → Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hstep : ∀ k : Fin m, f (c k.succ) ≤ f (c k.castSucc)) :
    ∀ {a b : Fin (m + 1)}, a ≤ b → f (c b) ≤ f (c a) := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + d := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hba : b = a := Fin.ext (by omega)
    rw [hba]
  | succ d ih =>
    have hk_lt : a.val + d < m := by omega
    set k : Fin m := ⟨a.val + d, hk_lt⟩
    have hb_eq : b = k.succ := Fin.ext (by simp [k, hd]; omega)
    rw [hb_eq]
    exact (hstep k).trans (ih (Fin.le_def.mpr (Nat.le_add_right a.val d)) rfl)

/-- **Weak Schur–Ostrowski inequality:** every permutation-invariant convex function
`f : (Fin n → ℝ) → ℝ` is Schur-convex (`u ≺ v → f u ≤ f v`). -/
theorem convexOn_decSort_le_of_majorizedBy {f : (Fin n → ℝ) → ℝ}
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (hf : ConvexOn ℝ univ f) {u v : Fin n → ℝ} (huv : MajorizedBy u v) :
    f u ≤ f v := by
  obtain ⟨σu, hσu⟩ := exists_perm_decSort u
  obtain ⟨σv, hσv⟩ := exists_perm_decSort v
  have hmaj : MajorizedBy (decSort u) (decSort v) := by
    rw [hσu, hσv]
    exact (huv.comp_perm_left σu).comp_perm_right σv
  obtain ⟨m, c, -, -, hc0, hclast, -, hcstep⟩ :=
    exists_antitone_robinHood_chain_of_majorizedBy (decSort_antitone u) (decSort_antitone v) hmaj
  have hle := chain_apply_le_of_step_le
    (fun k ↦ le_of_convexOn_of_antitoneRobinHoodStep (hcstep k) hperm hf)
    (Fin.zero_le (Fin.last m))
  rw [hc0, hclast, hσu, hσv, hperm, hperm] at hle
  exact hle

/-- **Strict Schur–Ostrowski inequality:** if `f : (Fin n → ℝ) → ℝ` is permutation-invariant and
strictly convex on `Set.univ`, and `u, v : Fin n → ℝ` satisfy `u ≺ v` with
`decSort u ≠ decSort v`, then `f u < f v`. -/
theorem strictConvexOn_decSort_lt_of_majorizedBy {f : (Fin n → ℝ) → ℝ}
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (hf : StrictConvexOn ℝ univ f) {u v : Fin n → ℝ} (huv : MajorizedBy u v)
    (hne : decSort u ≠ decSort v) :
    f u < f v := by
  obtain ⟨σu, hσu⟩ := exists_perm_decSort u
  obtain ⟨σv, hσv⟩ := exists_perm_decSort v
  have hmaj : MajorizedBy (decSort u) (decSort v) := by
    rw [hσu, hσv]
    exact (huv.comp_perm_left σu).comp_perm_right σv
  obtain ⟨m, c, -, -, hc0, hclast, -, hcstep⟩ :=
    exists_antitone_robinHood_chain_of_majorizedBy (decSort_antitone u) (decSort_antitone v) hmaj
  have hex_step : ∃ k : Fin m, c k.succ ≠ c k.castSucc := by
    by_contra! hall
    have hconst : ∀ s : Fin (m + 1), c s = c 0 := by
      intro s
      obtain ⟨d, hd⟩ : ∃ d : ℕ, s.val = d := ⟨s.val, rfl⟩
      induction d generalizing s with
      | zero => exact congr_arg c (Fin.ext hd)
      | succ d ih =>
        have hd_lt : d < m := by omega
        set k : Fin m := ⟨d, hd_lt⟩
        have hs : s = k.succ := Fin.ext (by simp [k, hd])
        rw [hs, hall k]
        exact ih k.castSucc rfl
    exact hne (by rw [← hclast, ← hc0, hconst (Fin.last m)])
  obtain ⟨k₀, hk₀⟩ := hex_step
  have hstep_le : ∀ k : Fin m, f (c k.succ) ≤ f (c k.castSucc) :=
    fun k ↦ le_of_convexOn_of_antitoneRobinHoodStep (hcstep k) hperm hf.convexOn
  have htail : f (c (Fin.last m)) ≤ f (c k₀.succ) :=
    chain_apply_le_of_step_le hstep_le (Fin.le_last k₀.succ)
  have hmid : f (c k₀.succ) < f (c k₀.castSucc) :=
    lt_of_strictConvexOn_of_antitoneRobinHoodStep (hcstep k₀) hk₀ hperm hf
  have hhead : f (c k₀.castSucc) ≤ f (c 0) :=
    chain_apply_le_of_step_le hstep_le (Fin.zero_le k₀.castSucc)
  have hlt : f (c (Fin.last m)) < f (c 0) := (htail.trans_lt hmid).trans_le hhead
  rwa [hc0, hclast, hσu, hσv, hperm, hperm] at hlt

/-- **Additive majorization by decreasing rearrangements:** for any tuples `u, v : Fin n → ℝ`,
`u + v ≺ decSort u + decSort v`. -/
theorem majorizedBy_add_decSort (u v : Fin n → ℝ) :
    MajorizedBy (u + v) (decSort u + decSort v) := by
  obtain ⟨σu, hσu⟩ := exists_perm_decSort u
  obtain ⟨σv, hσv⟩ := exists_perm_decSort v
  have hu : MajorizedBy u (decSort u) := hσu ▸ (MajorizedBy.refl u).comp_perm_right σu
  have hv : MajorizedBy v (decSort v) := hσv ▸ (MajorizedBy.refl v).comp_perm_right σv
  exact MajorizedBy.add_of_antitone (decSort_antitone u) (decSort_antitone v) hu hv

/-- **Decreasing-rearrangement additive majorization:** for any tuples `u, v : Fin n → ℝ`,
`decSort (u + v) ≺ decSort u + decSort v`. -/
theorem majorizedBy_decSort_add_decSort (u v : Fin n → ℝ) :
    MajorizedBy (decSort (u + v)) (decSort u + decSort v) := by
  obtain ⟨σ, hσ⟩ := exists_perm_decSort (u + v)
  exact hσ ▸ (majorizedBy_add_decSort u v).comp_perm_left σ

/-- Every permutation-invariant convex function `f : (Fin n → ℝ) → ℝ` satisfies
`f (u + v) ≤ f (decSort u + decSort v)`. -/
theorem convexOn_add_le_add_decSort {f : (Fin n → ℝ) → ℝ}
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (hf : ConvexOn ℝ univ f) (u v : Fin n → ℝ) :
    f (u + v) ≤ f (decSort u + decSort v) :=
  convexOn_decSort_le_of_majorizedBy hperm hf (majorizedBy_add_decSort u v)

end SchurOstrowski

/-! ### 2. Strictly convex norms on arbitrary real vector spaces -/

section IsStrictlyConvexNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A function `N : E → ℝ` on a real vector space `E` is a *strictly convex norm* if it satisfies
nonnegativity, definiteness, absolute homogeneity, subadditivity, and strict midpoint contraction
on the unit sphere (`N x = 1 → N y = 1 → x ≠ y → N (x + y) < 2`). -/
def IsStrictlyConvexNorm (N : E → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧
    (∀ x, N x = 0 → x = 0) ∧
    (∀ (c : ℝ) (x : E), N (c • x) = |c| * N x) ∧
    (∀ x y, N (x + y) ≤ N x + N y) ∧
    ∀ x y, N x = 1 → N y = 1 → x ≠ y → N (x + y) < 2

theorem isStrictlyConvexNorm_def (N : E → ℝ) :
    IsStrictlyConvexNorm N =
      ((∀ x, 0 ≤ N x) ∧
        (∀ x, N x = 0 → x = 0) ∧
        (∀ (c : ℝ) (x : E), N (c • x) = |c| * N x) ∧
        (∀ x y, N (x + y) ≤ N x + N y) ∧
        ∀ x y, N x = 1 → N y = 1 → x ≠ y → N (x + y) < 2) := rfl

@[simp, grind =]
theorem isStrictlyConvexNorm_iff {N : E → ℝ} :
    IsStrictlyConvexNorm N ↔
      (∀ x, 0 ≤ N x) ∧
        (∀ x, N x = 0 → x = 0) ∧
        (∀ (c : ℝ) (x : E), N (c • x) = |c| * N x) ∧
        (∀ x y, N (x + y) ≤ N x + N y) ∧
        ∀ x y, N x = 1 → N y = 1 → x ≠ y → N (x + y) < 2 := Iff.rfl

namespace IsStrictlyConvexNorm

variable {N : E → ℝ}

/-- Every strictly convex norm is nonnegative everywhere. -/
theorem nonneg (hN : IsStrictlyConvexNorm N) (x : E) : 0 ≤ N x := hN.1 x

/-- Every strictly convex norm vanishes at `0`. -/
theorem norm_zero (hN : IsStrictlyConvexNorm N) : N 0 = 0 := by
  simpa using hN.2.2.1 0 0

/-- Definiteness of a strictly convex norm: `N x = 0 ↔ x = 0`. -/
theorem eq_zero_iff (hN : IsStrictlyConvexNorm N) {x : E} : N x = 0 ↔ x = 0 :=
  ⟨hN.2.1 x, fun hx ↦ hx ▸ hN.norm_zero⟩

/-- Positivity characterization of a strictly convex norm: `0 < N x ↔ x ≠ 0`. -/
theorem pos_iff (hN : IsStrictlyConvexNorm N) {x : E} : 0 < N x ↔ x ≠ 0 :=
  (hN.nonneg x).lt_iff_ne'.trans hN.eq_zero_iff.not

/-- Absolute homogeneity of a strictly convex norm: `N (c • x) = |c| * N x`. -/
theorem map_smul (hN : IsStrictlyConvexNorm N) (c : ℝ) (x : E) : N (c • x) = |c| * N x :=
  hN.2.2.1 c x

/-- Nonnegative homogeneity of a strictly convex norm: `N (c • x) = c * N x` for `0 ≤ c`. -/
theorem map_smul_of_nonneg (hN : IsStrictlyConvexNorm N) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    N (c • x) = c * N x := by
  rw [hN.map_smul, abs_of_nonneg hc]

/-- Symmetry under negation: `N (-x) = N x`. -/
theorem norm_neg (hN : IsStrictlyConvexNorm N) (x : E) : N (-x) = N x := by
  simpa using hN.map_smul (-1) x

/-- Triangle inequality for a strictly convex norm: `N (x + y) ≤ N x + N y`. -/
theorem add_le (hN : IsStrictlyConvexNorm N) (x y : E) : N (x + y) ≤ N x + N y :=
  hN.2.2.2.1 x y

/-- Strict unit-sphere sum bound: distinct `x, y` with `N x = N y = 1` satisfy `N (x + y) < 2`. -/
theorem add_lt_two (hN : IsStrictlyConvexNorm N) {x y : E}
    (hx : N x = 1) (hy : N y = 1) (hxy : x ≠ y) : N (x + y) < 2 :=
  hN.2.2.2.2 x y hx hy hxy

/-- Every strictly convex norm is a convex function on `Set.univ`. -/
theorem convexOn (hN : IsStrictlyConvexNorm N) : ConvexOn ℝ univ N :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (hN.add_le (a • x) (b • y)).trans_eq
      (by rw [hN.map_smul_of_nonneg ha, hN.map_smul_of_nonneg hb]; rfl)⟩

/-- Distinct vectors of equal norm satisfy the strict sum bound `N (x + y) < 2 * N x`. -/
theorem add_lt_two_mul_of_eq_of_ne (hN : IsStrictlyConvexNorm N) {x y : E}
    (heq : N x = N y) (hxy : x ≠ y) : N (x + y) < 2 * N x := by
  have hx0 : x ≠ 0 := fun hx ↦
    hxy (hx.trans (hN.eq_zero_iff.mp (heq.symm.trans (hx ▸ hN.norm_zero))).symm)
  have hx_pos : 0 < N x := hN.pos_iff.mpr hx0
  set r := (N x)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hx_pos
  have hux : N (r • x) = 1 := by
    rw [hN.map_smul_of_nonneg hr_pos.le, inv_mul_cancel₀ hx_pos.ne']
  have huy : N (r • y) = 1 := by
    rw [hN.map_smul_of_nonneg hr_pos.le, ← heq, inv_mul_cancel₀ hx_pos.ne']
  have hune : r • x ≠ r • y := fun h ↦ hxy (smul_right_injective E hr_pos.ne' h)
  have hlt := hN.add_lt_two hux huy hune
  rw [← smul_add, hN.map_smul_of_nonneg hr_pos.le] at hlt
  linarith [(inv_mul_lt_iff₀ hx_pos).mp hlt]

/-- If `x` and `y` do not lie on the same closed ray, then the triangle inequality for `N` is
strict: `N (x + y) < N x + N y`. -/
theorem add_lt_of_not_sameRay (hN : IsStrictlyConvexNorm N) {x y : E}
    (h : ¬ SameRay ℝ x y) : N (x + y) < N x + N y := by
  have hx0 : x ≠ 0 := fun hx ↦ h (hx ▸ SameRay.zero_left y)
  have hy0 : y ≠ 0 := fun hy ↦ h (hy ▸ SameRay.zero_right x)
  set a := N x
  set b := N y
  have ha : 0 < a := hN.pos_iff.mpr hx0
  have hb : 0 < b := hN.pos_iff.mpr hy0
  set u := a⁻¹ • x
  set v := b⁻¹ • y
  have hu : N u = 1 := by
    rw [hN.map_smul_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne']
  have hv : N v = 1 := by
    rw [hN.map_smul_of_nonneg (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne']
  have huv_ne : u ≠ v := fun huv ↦
    h (Or.inr (Or.inr ⟨a⁻¹, b⁻¹, inv_pos.mpr ha, inv_pos.mpr hb, huv⟩))
  have huv_lt : N (u + v) < 2 := hN.add_lt_two hu hv huv_ne
  have hx_eq : x = a • u := (smul_inv_smul₀ ha.ne' x).symm
  have hy_eq : y = b • v := (smul_inv_smul₀ hb.ne' y).symm
  rcases le_total a b with hab | hba
  · have hsplit : x + y = a • (u + v) + (b - a) • v := by
      rw [hx_eq, hy_eq]; module
    calc N (x + y)
        ≤ N (a • (u + v)) + N ((b - a) • v) := by rw [hsplit]; exact hN.add_le _ _
      _ = a * N (u + v) + (b - a) * N v := by
          rw [hN.map_smul_of_nonneg ha.le, hN.map_smul_of_nonneg (sub_nonneg.mpr hab)]
      _ < a * 2 + (b - a) * 1 := by rw [hv]; nlinarith
      _ = a + b := by ring
  · have hsplit : x + y = b • (u + v) + (a - b) • u := by
      rw [hx_eq, hy_eq]; module
    calc N (x + y)
        ≤ N (b • (u + v)) + N ((a - b) • u) := by rw [hsplit]; exact hN.add_le _ _
      _ = b * N (u + v) + (a - b) * N u := by
          rw [hN.map_smul_of_nonneg hb.le, hN.map_smul_of_nonneg (sub_nonneg.mpr hba)]
      _ < b * 2 + (a - b) * 1 := by rw [hu]; nlinarith
      _ = a + b := by ring

/-- For a strictly convex norm `N`, `N (x + y) = N x + N y` holds iff `SameRay ℝ x y`. -/
theorem sameRay_iff_add_eq (hN : IsStrictlyConvexNorm N) {x y : E} :
    SameRay ℝ x y ↔ N (x + y) = N x + N y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by_contra fun hnot ↦ (hN.add_lt_of_not_sameRay hnot).ne h⟩
  rcases h with rfl | rfl | ⟨r₁, r₂, hr₁, hr₂, hr⟩
  · simp [hN.norm_zero]
  · simp [hN.norm_zero]
  · set c := r₁⁻¹ * r₂
    have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr hr₁.le) hr₂.le
    have hx : x = c • y := by
      rw [ show c • y = r₁⁻¹ • (r₂ • y) from mul_smul r₁⁻¹ r₂ y, ← hr, inv_smul_smul₀ hr₁.ne' ]
    rw [hx, show c • y + y = (c + 1) • y by module,
      hN.map_smul_of_nonneg (by linarith), hN.map_smul_of_nonneg hc]
    ring

/-- Open-segment contraction on the unit sphere: for distinct `x, y` with `N x = N y = 1` and
`t ∈ (0, 1)`, one has `N (t • x + (1 - t) • y) < 1`. -/
theorem midpoint_lt (hN : IsStrictlyConvexNorm N) {x y : E} {t : ℝ}
    (hx : N x = 1) (hy : N y = 1) (hxy : x ≠ y) (ht0 : 0 < t) (ht1 : t < 1) :
    N (t • x + (1 - t) • y) < 1 := by
  have hlt2 : N (x + y) < 2 := hN.add_lt_two hx hy hxy
  rcases le_total t (1 - t) with ht | ht
  · have hsplit : t • x + (1 - t) • y = t • (x + y) + (1 - 2 * t) • y := by module
    calc N (t • x + (1 - t) • y)
        ≤ N (t • (x + y)) + N ((1 - 2 * t) • y) := by rw [hsplit]; exact hN.add_le _ _
      _ = t * N (x + y) + (1 - 2 * t) * N y := by
          rw [hN.map_smul_of_nonneg ht0.le, hN.map_smul_of_nonneg (by linarith)]
      _ < t * 2 + (1 - 2 * t) * 1 := by rw [hy]; nlinarith
      _ = 1 := by ring
  · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hsplit : t • x + (1 - t) • y = (1 - t) • (x + y) + (2 * t - 1) • x := by module
    calc N (t • x + (1 - t) • y)
        ≤ N ((1 - t) • (x + y)) + N ((2 * t - 1) • x) := by rw [hsplit]; exact hN.add_le _ _
      _ = (1 - t) * N (x + y) + (2 * t - 1) * N x := by
          rw [hN.map_smul_of_nonneg h1t_pos.le, hN.map_smul_of_nonneg (by linarith)]
      _ < (1 - t) * 2 + (2 * t - 1) * 1 := by rw [hx]; nlinarith
      _ = 1 := by ring

/-- Open-segment ball contraction: if `N x ≤ r`, `N y ≤ r`, `x ≠ y`, `0 < a`, `0 < b`, and
`a + b = 1`, then `N (a • x + b • y) < r`. -/
theorem combo_lt (hN : IsStrictlyConvexNorm N) {x y : E} {a b r : ℝ}
    (hx : N x ≤ r) (hy : N y ≤ r) (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    N (a • x + b • y) < r := by
  rcases hx.eq_or_lt with hxr | hxr
  · rcases hy.eq_or_lt with hyr | hyr
    · have hr_pos : 0 < r := by
        rcases (hxr ▸ hN.nonneg x).eq_or_lt with hr0 | hr_pos
        · exfalso
          exact hxy ((hN.eq_zero_iff.mp (hxr.trans hr0.symm)).trans
            (hN.eq_zero_iff.mp (hyr.trans hr0.symm)).symm)
        · exact hr_pos
      have hux : N (r⁻¹ • x) = 1 := by
        rw [hN.map_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), hxr, inv_mul_cancel₀ hr_pos.ne']
      have huy : N (r⁻¹ • y) = 1 := by
        rw [hN.map_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), hyr, inv_mul_cancel₀ hr_pos.ne']
      have hune : r⁻¹ • x ≠ r⁻¹ • y := fun h ↦
        hxy (smul_right_injective E (inv_ne_zero hr_pos.ne') h)
      have hb_eq : b = 1 - a := by linarith
      have hmid : N (a • (r⁻¹ • x) + b • (r⁻¹ • y)) < 1 := by
        rw [hb_eq]
        exact hN.midpoint_lt hux huy hune ha (by linarith)
      have hscale : a • (r⁻¹ • x) + b • (r⁻¹ • y) = r⁻¹ • (a • x + b • y) := by module
      rw [hscale, hN.map_smul_of_nonneg (inv_nonneg.mpr hr_pos.le)] at hmid
      linarith [(inv_mul_lt_iff₀ hr_pos).mp hmid]
    · calc N (a • x + b • y)
          ≤ a * N x + b * N y := by
            simpa only [smul_eq_mul] using hN.convexOn.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
        _ < a * r + b * r := by nlinarith
        _ = r := by rw [← add_mul, hab, one_mul]
  · calc N (a • x + b • y)
        ≤ a * N x + b * N y := by
          simpa only [smul_eq_mul] using hN.convexOn.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
      _ < a * r + b * r := by nlinarith
      _ = r := by rw [← add_mul, hab, one_mul]

/-- If `N : E → ℝ` is a strictly convex norm, then `x ↦ (N x) ^ 2` is strictly convex on `E`. -/
theorem strictConvexOn_sq (hN : IsStrictlyConvexNorm N) :
    StrictConvexOn ℝ univ (fun x : E ↦ (N x) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hle : N (a • x + b • y) ≤ a * N x + b * N y := by
    simpa only [smul_eq_mul] using hN.convexOn.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
  have h0 : 0 ≤ N (a • x + b • y) := hN.nonneg _
  rcases eq_or_ne (N x) (N y) with heq | hne
  · have hlt : N (a • x + b • y) < N x := hN.combo_lt le_rfl heq.symm.le hxy ha hb hab
    have hsq : (N (a • x + b • y)) ^ 2 < (N x) ^ 2 := by nlinarith
    calc (N (a • x + b • y)) ^ 2 < (N x) ^ 2 := hsq
      _ = a * (N x) ^ 2 + b * (N y) ^ 2 := by rw [← heq, ← add_mul, hab, one_mul]
  · have hdiff_pos : 0 < a * b * (N x - N y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hid : a * (N x) ^ 2 + b * (N y) ^ 2 - (a * N x + b * N y) ^ 2 =
        a * b * (N x - N y) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; ring
    have hsq : (N (a • x + b • y)) ^ 2 ≤ (a * N x + b * N y) ^ 2 := by nlinarith
    linarith

/-- If `N : E → ℝ` is a strictly convex norm and `1 < q`, then `x ↦ (N x) ^ q` is strictly convex
on `E`. -/
theorem strictConvexOn_rpow (hN : IsStrictlyConvexNorm N) {q : ℝ} (hq : 1 < q) :
    StrictConvexOn ℝ univ (fun x : E ↦ (N x) ^ q) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  simp only [smul_eq_mul]
  have hle : N (a • x + b • y) ≤ a * N x + b * N y := by
    simpa only [smul_eq_mul] using hN.convexOn.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
  rcases ne_or_eq (N x) (N y) with hne | heq
  · calc (N (a • x + b • y)) ^ q ≤ (a * N x + b * N y) ^ q :=
          Real.rpow_le_rpow (hN.nonneg _) hle hq0.le
      _ < a * (N x) ^ q + b * (N y) ^ q := by
          simpa only [smul_eq_mul] using
            (_root_.strictConvexOn_rpow hq).2 (mem_Ici.mpr (hN.nonneg x))
              (mem_Ici.mpr (hN.nonneg y)) hne ha hb hab
  · have hlt : N (a • x + b • y) < N x := hN.combo_lt le_rfl heq.symm.le hxy ha hb hab
    calc (N (a • x + b • y)) ^ q < (N x) ^ q := Real.rpow_lt_rpow (hN.nonneg _) hlt hq0
      _ = a * (N x) ^ q + b * (N y) ^ q := by rw [← heq, ← add_mul, hab, one_mul]

end IsStrictlyConvexNorm

end IsStrictlyConvexNorm

namespace IsStrictlyConvexNorm

/-- Every permutation-invariant strictly convex norm on `Fin n → ℝ` is Schur-convex
(`u ≺ v → N u ≤ N v`). -/
theorem le_of_majorizedBy {n : ℕ} {N : (Fin n → ℝ) → ℝ} (hN : IsStrictlyConvexNorm N)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x)
    {u v : Fin n → ℝ} (huv : MajorizedBy u v) :
    N u ≤ N v :=
  convexOn_decSort_le_of_majorizedBy hperm hN.convexOn huv

/-- **Strict Schur–Ostrowski inequality for strictly convex norms:** if `N : (Fin n → ℝ) → ℝ` is a
permutation-invariant strictly convex norm and `u ≺ v` with `decSort u ≠ decSort v`, then
`N u < N v`. -/
theorem lt_of_majorizedBy {n : ℕ} {N : (Fin n → ℝ) → ℝ} (hN : IsStrictlyConvexNorm N)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x)
    {u v : Fin n → ℝ} (huv : MajorizedBy u v) (hne : decSort u ≠ decSort v) :
    N u < N v := by
  have hsq_lt : (N u) ^ 2 < (N v) ^ 2 :=
    strictConvexOn_decSort_lt_of_majorizedBy
      (f := fun x ↦ (N x) ^ 2) (fun σ x ↦ by simp [hperm σ x]) hN.strictConvexOn_sq huv hne
  nlinarith [hN.nonneg u, hN.nonneg v]

end IsStrictlyConvexNorm

end Convex

namespace LinearEquiv

open Convex

/-- Pullback of a strictly convex norm along a real linear equivalence is a strictly convex
norm. -/
theorem isStrictlyConvexNorm_comp
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) {N : E₂ → ℝ} (hN : IsStrictlyConvexNorm N) :
    IsStrictlyConvexNorm (fun x ↦ N (e x)) :=
  isStrictlyConvexNorm_iff.mpr
    ⟨fun x ↦ hN.nonneg (e x),
      fun x hx ↦ e.map_eq_zero_iff.mp (hN.eq_zero_iff.mp hx),
      fun c x ↦ by rw [e.map_smul, hN.map_smul],
      fun x y ↦ by rw [e.map_add]; exact hN.add_le (e x) (e y),
      fun x y hx hy hxy ↦ by
        rw [e.map_add]
        exact hN.add_lt_two hx hy (e.injective.ne hxy)⟩

/-- A real linear equivalence preserves `IsStrictlyConvexNorm` under right composition. -/
theorem isStrictlyConvexNorm_comp_iff
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) {N : E₂ → ℝ} :
    IsStrictlyConvexNorm (N ∘ e) ↔ IsStrictlyConvexNorm N :=
  ⟨fun h ↦ by simpa [Function.comp_def] using e.symm.isStrictlyConvexNorm_comp h,
    e.isStrictlyConvexNorm_comp⟩

end LinearEquiv

namespace Convex

open TauCeti

/-- A real normed space `(E, ‖·‖)` satisfies `StrictConvexSpace ℝ E` iff `x ↦ ‖x‖` satisfies
`IsStrictlyConvexNorm`. -/
theorem strictConvexSpace_iff_isStrictlyConvexNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StrictConvexSpace ℝ E ↔ IsStrictlyConvexNorm (fun x : E ↦ ‖x‖) := by
  refine ⟨fun _ ↦ isStrictlyConvexNorm_iff.mpr
      ⟨norm_nonneg, fun _ ↦ norm_eq_zero.mp,
        fun c x ↦ by rw [norm_smul, Real.norm_eq_abs], norm_add_le,
        fun x y hx hy hxy ↦ ?_⟩,
    fun hN ↦ StrictConvexSpace.of_norm_add_ne_two fun _ _ hx hy hxy ↦
      (hN.add_lt_two hx hy hxy).ne⟩
  have hnot_ray : ¬ SameRay ℝ x y := (not_sameRay_iff_of_norm_eq (hx.trans hy.symm)).mpr hxy
  linarith [norm_add_lt_of_not_sameRay hnot_ray]

/-! ### 3. Finite `ℓᵖ` strictly convex norms and Schur monotonicity -/

section PiLpModels

/-- Permutation invariance of the `WithLp.toLp p` norm across all exponents `p : ℝ≥0∞`. -/
theorem norm_toLp_comp_perm {ι E : Type*} [Fintype ι] [Norm E]
    (p : ℝ≥0∞) (σ : Equiv.Perm ι) (x : ι → E) :
    ‖WithLp.toLp p (x ∘ σ)‖ = ‖WithLp.toLp p x‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · classical
    rw [PiLp.norm_eq_card, PiLp.norm_eq_card]
    congr 1
    exact card_equiv σ fun i ↦ by simp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact Equiv.iSup_comp (g := fun i ↦ ‖x i‖) σ
  · rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
    congr 1
    exact Equiv.sum_comp σ (fun i ↦ ‖x i‖ ^ p.toReal)

/-- For `1 < p < ⊤` and any strictly convex real normed fiber `E`, the `ℓᵖ` norm on
`PiLp p (fun _ : ι ↦ E)` is a strictly convex norm. -/
theorem isStrictlyConvexNorm_norm_piLp {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    IsStrictlyConvexNorm (fun x : PiLp p (fun _ : ι ↦ E) ↦ ‖x‖) := by
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  refine isStrictlyConvexNorm_iff.mpr
    ⟨norm_nonneg, fun _ ↦ norm_eq_zero.mp,
      fun c x ↦ by rw [norm_smul, Real.norm_eq_abs], norm_add_le,
      fun f g hf hg hfg ↦ ?_⟩
  have hle2 : ‖f + g‖ ≤ 2 := by linarith [norm_add_le f g]
  refine lt_of_le_of_ne hle2 fun h2 ↦ hfg ?_
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  have hsp (u : PiLp p (fun _ : ι ↦ E)) : ∑ i : ι, ‖u i‖ ^ p.toReal = ‖u‖ ^ p.toReal := by
    rw [PiLp.norm_eq_sum hq0, one_div,
      Real.rpow_inv_rpow (sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq0.ne']
  have hmid : ‖(2⁻¹ : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, h2, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hconv := strictConvexOn_norm_rpow (E := E) hq
  have hle_pt (i : ι) :
      ‖((2⁻¹ : ℝ) • (f + g)) i‖ ^ p.toReal ≤ 2⁻¹ * ‖f i‖ ^ p.toReal + 2⁻¹ * ‖g i‖ ^ p.toReal := by
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] using
      hconv.convexOn.2 (mem_univ (f i)) (mem_univ (g i)) (by norm_num) (by norm_num) (by norm_num)
  have heq_pt := (sum_eq_sum_iff_of_le fun i _ ↦ hle_pt i).mp <| by
    rw [hsp, hmid, Real.one_rpow, sum_add_distrib, ← mul_sum, ← mul_sum,
      hsp, hsp, hf, hg, Real.one_rpow]
    norm_num
  ext i
  by_contra hne
  have hlt := hconv.2 (mem_univ (f i)) (mem_univ (g i)) hne (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hpt := heq_pt i (Finset.mem_univ i)
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] at hpt hlt
  linarith

/-- For `1 < p < ⊤` and any strictly convex real normed fiber `E`, `x ↦ ‖WithLp.toLp p x‖` is a
strictly convex norm on `ι → E`. -/
theorem isStrictlyConvexNorm_norm_toLp {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    IsStrictlyConvexNorm (fun x : ι → E ↦ ‖WithLp.toLp p x‖) :=
  (WithLp.linearEquiv p ℝ (ι → E)).symm.isStrictlyConvexNorm_comp
    (isStrictlyConvexNorm_norm_piLp hp hp_top)

/-- For `1 ≤ p ≤ ⊤`, the `ℓᵖ` norm on `Fin n → ℝ` is Schur-convex (`u ≺ v → ‖u‖_p ≤ ‖v‖_p`). -/
theorem norm_toLp_le_of_majorizedBy {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : Fin n → ℝ} (huv : MajorizedBy u v) :
    ‖WithLp.toLp p u‖ ≤ ‖WithLp.toLp p v‖ := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hconv : ConvexOn ℝ univ (fun x : Fin n → ℝ ↦ ‖WithLp.toLp p x‖) :=
    (convexOn_univ_norm (E := PiLp p (fun _ : Fin n ↦ ℝ))).comp_linearMap
      (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm.toLinearMap
  exact convexOn_decSort_le_of_majorizedBy (norm_toLp_comp_perm p) hconv huv

/-- For `1 < p < ⊤`, the `ℓᵖ` norm on `Fin n → ℝ` is strictly Schur-convex: if `u ≺ v` and
`decSort u ≠ decSort v`, then `‖WithLp.toLp p u‖ < ‖WithLp.toLp p v‖`. -/
theorem norm_toLp_lt_of_majorizedBy {n : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {u v : Fin n → ℝ} (huv : MajorizedBy u v) (hne : decSort u ≠ decSort v) :
    ‖WithLp.toLp p u‖ < ‖WithLp.toLp p v‖ :=
  (isStrictlyConvexNorm_norm_toLp hp hp_top).lt_of_majorizedBy (norm_toLp_comp_perm p) huv hne

end PiLpModels

/-! ### 4. Concrete `[Nontrivial]` witnesses and endpoint sharpness -/

section Witnesses

/-- Positive witness on `ℝ`: the standard absolute-value norm on `ℝ` is a strictly convex norm. -/
theorem isStrictlyConvexNorm_norm_real :
    IsStrictlyConvexNorm (fun x : ℝ ↦ ‖x‖) :=
  strictConvexSpace_iff_isStrictlyConvexNorm.mp Real.instStrictConvexSpace

/-- Positive `[Nontrivial]` witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`: the planar Euclidean `ℓ²` norm
is a strictly convex norm. -/
theorem isStrictlyConvexNorm_norm_piLp_two_fin2 :
    IsStrictlyConvexNorm (fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ ‖x‖) :=
  isStrictlyConvexNorm_norm_piLp (by norm_num) ENNReal.ofNat_ne_top

/-- Boundary sharpness witness for `PiLp 1`: on the one-dimensional nontrivial space
`PiLp 1 (fun _ : Fin 1 ↦ ℝ)`, the `ℓ¹` norm IS a strictly convex norm. -/
theorem isStrictlyConvexNorm_norm_piLp_one_fin1 :
    IsStrictlyConvexNorm (fun x : PiLp 1 (fun _ : Fin 1 ↦ ℝ) ↦ ‖x‖) := by
  let e : PiLp 1 (fun _ : Fin 1 ↦ ℝ) ≃ₗ[ℝ] ℝ :=
    (WithLp.linearEquiv 1 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have h := e.isStrictlyConvexNorm_comp isStrictlyConvexNorm_norm_real
  convert h using 1
  ext x
  simp [e, PiLp.norm_eq_of_L1]

/-- Negative `[Nontrivial]` witness for `p = 1`: whenever `2 ≤ Fintype.card ι`, the `ℓ¹` norm on
`PiLp 1 (fun _ : ι ↦ ℝ)` is NOT a strictly convex norm. -/
theorem not_isStrictlyConvexNorm_norm_piLp_one {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) :
    ¬ IsStrictlyConvexNorm (fun x : PiLp 1 (fun _ : ι ↦ ℝ) ↦ ‖x‖) := by
  intro hN
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  set x : PiLp 1 (fun _ : ι ↦ ℝ) := PiLp.single 1 i 1
  set y : PiLp 1 (fun _ : ι ↦ ℝ) := PiLp.single 1 j 1
  have hxy : x ≠ y := fun h ↦ by
    have hi : x i = y i := congr_arg (fun z : PiLp 1 (fun _ : ι ↦ ℝ) ↦ z i) h
    simp [x, y, hij.symm] at hi
  have hx1 : ‖x‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, sum_eq_single i
      (fun k _ hki ↦ by simp [x, ite_eq_right hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [x]
  have hy1 : ‖y‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, sum_eq_single j
      (fun k _ hkj ↦ by simp [y, ite_eq_right hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [y]
  have hsum2 : ‖x + y‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, ← add_sum_erase _ _ (Finset.mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, ‖(x + y) k‖ = 0 :=
      sum_eq_zero fun k hk ↦ by
        have hkj : k ≠ j := (mem_erase.mp hk).1
        have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
        simp [x, y, hki, hkj]
    rw [hrest]
    simp [x, y, hij, hij.symm]
    norm_num
  exact (hN.add_lt_two hx1 hy1 hxy).ne hsum2

/-- Negative `[Nontrivial]` witness for `p = ⊤`: whenever `2 ≤ Fintype.card ι`, the `ℓ^∞` norm on
`PiLp ⊤ (fun _ : ι ↦ ℝ)` is NOT a strictly convex norm. -/
theorem not_isStrictlyConvexNorm_norm_piLp_top {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) :
    ¬ IsStrictlyConvexNorm (fun x : PiLp ⊤ (fun _ : ι ↦ ℝ) ↦ ‖x‖) := by
  intro hN
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  set f : ι → ℝ := Pi.single i 1 + Pi.single j 1
  set g : ι → ℝ := Pi.single i 1 - Pi.single j 1
  set x : PiLp ⊤ (fun _ : ι ↦ ℝ) := WithLp.toLp ⊤ f
  set y : PiLp ⊤ (fun _ : ι ↦ ℝ) := WithLp.toLp ⊤ g
  have hxy : x ≠ y := fun h ↦ by
    have hj : x j = y j := congr_arg (fun z : PiLp ⊤ (fun _ : ι ↦ ℝ) ↦ z j) h
    simp [x, y, f, g, hij.symm] at hj
    linarith
  have hf_le : ‖f‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [f, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [f, hij.symm]
      · simp [f, hki, hkj]
  have hf_ge : 1 ≤ ‖f‖ := by
    have hfi : ‖f i‖ = 1 := by simp [f, hij]
    exact hfi ▸ norm_le_pi_norm f i
  have hg_le : ‖g‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [g, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [g, hij.symm]
      · simp [g, hki, hkj]
  have hg_ge : 1 ≤ ‖g‖ := by
    have hgi : ‖g i‖ = 1 := by simp [g, hij]
    exact hgi ▸ norm_le_pi_norm g i
  have hx1 : ‖x‖ = 1 := by simp [x, le_antisymm hf_le hf_ge]
  have hy1 : ‖y‖ = 1 := by simp [y, le_antisymm hg_le hg_ge]
  have hfg2 : 2 ≤ ‖x + y‖ := by
    have hadd : x + y = WithLp.toLp ⊤ (f + g) := rfl
    rw [hadd, PiLp.norm_toLp]
    have hfgi : ‖(f + g) i‖ = 2 := by
      simp [f, g, hij]
      norm_num
    exact hfgi ▸ norm_le_pi_norm (f + g) i
  exact not_lt_of_ge hfg2 (hN.add_lt_two hx1 hy1 hxy)

/-- Concrete strict majorization witness on `Fin 2`: `![1, 1] ≺ ![2, 0]` with
`decSort ![1, 1] ≠ decSort ![2, 0]`, strict Euclidean `ℓ²` decrease
(`‖(1, 1)‖₂ = √2 < 2 = ‖(2, 0)‖₂`), and `ℓ¹` equality (`‖(1, 1)‖₁ = 2 = ‖(2, 0)‖₁`). -/
theorem exists_majorizedBy_strict_toLp_two_eq_one_fin2 :
    ∃ u v : Fin 2 → ℝ,
      MajorizedBy u v ∧ decSort u ≠ decSort v ∧
        ‖WithLp.toLp 2 u‖ = Real.sqrt 2 ∧ ‖WithLp.toLp 2 v‖ = 2 ∧
        ‖WithLp.toLp 2 u‖ < ‖WithLp.toLp 2 v‖ ∧
        ‖WithLp.toLp 1 u‖ = 2 ∧ ‖WithLp.toLp 1 v‖ = 2 := by
  refine ⟨![1, 1], ![2, 0], by rw [majorizedBy_fin2_iff]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    rw [decSort_fin2, decSort_fin2] at h0
    norm_num at h0
  · rw [PiLp.norm_eq_of_nat 2 (by norm_num)]
    simp [Fin.sum_univ_two, Real.sqrt_eq_rpow]
    norm_num
  · rw [PiLp.norm_eq_of_nat 2 (by norm_num)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  · refine norm_toLp_lt_of_majorizedBy (by norm_num) ENNReal.ofNat_ne_top
      (by rw [majorizedBy_fin2_iff]; norm_num) fun h ↦ ?_
    have h0 := congr_fun h 0
    rw [decSort_fin2, decSort_fin2] at h0
    norm_num at h0
  · simp [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    norm_num
  · simp [PiLp.norm_eq_of_L1, Fin.sum_univ_two]

end Witnesses

end Convex
