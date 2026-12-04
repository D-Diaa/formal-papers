module

public import PaperLib.Combinatorics.FiniteFieldIncidence.Configurations
public import PaperLib.Combinatorics.FiniteFieldIncidence.LundPhamVinh
public import PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Prime-Field Planar Rectangle Bounds

Unconditional upper bounds on the number of ordered rectangles in planar point sets over prime
fields `ZMod p` where `-1` is not a square (`p ≡ 3 (mod 4)`): the sharp `41 / 17` exponent bound
`R(A) ≤ C_ε * |A| ^ (41 / 17 + ε)` for `|A| ≤ p ^ (41 / 34)` and the log-free `99 / 41` bound
(and its `+ ε` corollary) on `|A| ≤ p ^ (26 / 21)`.

## Main declarations
- `FiniteFieldIncidence.exists_const_rectangleCount_le_rpow_41_17`
- `FiniteFieldIncidence.exists_const_rectangleCount_le_rpow_99_41`
- `FiniteFieldIncidence.exists_const_rectangleCount_le_rpow_99_41_add`
-/

public section

namespace FiniteFieldIncidence

open Finset Real

/-! ### 1. Orthogonal-frame bijection and grid incidence transfer -/

section OrthoFrame

variable {F : Type*} [Field F]

private lemma one_add_sq_ne_zero (hns : ¬ IsSquare (-1 : F)) (m : F) : 1 + m ^ 2 ≠ 0 :=
  fun h0 ↦ hns ⟨m, by linear_combination -h0⟩

private def orthoTransform : Direction F → F × F → F × F
  | .vertical, p => p
  | .slope m, p => (-m * p.1 + p.2, p.1 + m * p.2)

private lemma orthoTransform_injective (hns : ¬ IsSquare (-1 : F)) (θ : Direction F) :
    Function.Injective (orthoTransform θ) := by
  cases θ with
  | vertical => exact fun _ _ h ↦ h
  | slope m =>
    intro p q h; have hD := one_add_sq_ne_zero hns m; have ⟨h1, h2⟩ := Prod.mk.inj h
    have hx : (1 + m ^ 2) * (p.1 - q.1) = 0 := by linear_combination -m * h1 + h2
    have hy : (1 + m ^ 2) * (p.2 - q.2) = 0 := by linear_combination h1 + m * h2
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hD))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hD))

private def lineOfEq [DecidableEq F] (A B C : F) : AffineLine F :=
  if B = 0 then .vertical (-C / A) else .nonVertical (-A / B) (-C / B)

private lemma mem_lineOfEq_iff [DecidableEq F] {A B C : F} (hAB : A ≠ 0 ∨ B ≠ 0) (p : F × F) :
    AffineLine.mem p (lineOfEq A B C) ↔ A * p.1 + B * p.2 + C = 0 := by
  unfold lineOfEq; split_ifs with hB
  · have hA := hAB.resolve_right (not_not.mpr hB)
    simp only [AffineLine.mem_vertical, hB, zero_mul, add_zero]
    exact ⟨fun hp ↦ by rw [hp]; field_simp [hA]; ring,
      fun h ↦ by field_simp [hA]; linear_combination h⟩
  · simp only [AffineLine.mem_nonVertical]
    exact ⟨fun hp ↦ by
        have h := congrArg (B * ·) hp; field_simp [hB] at h; linear_combination h,
      fun h ↦ by field_simp [hB]; linear_combination h⟩

private def orthoMapLine [DecidableEq F] : Direction F → AffineLine F → AffineLine F
  | .vertical, ℓ => ℓ
  | .slope m, .vertical x₀ => lineOfEq (-m) 1 (-x₀ * (1 + m ^ 2))
  | .slope m, .nonVertical s b => lineOfEq (-s * m - 1) (s - m) (b * (1 + m ^ 2))

private lemma mem_orthoMapLine_iff [DecidableEq F] (hns : ¬ IsSquare (-1 : F)) (θ : Direction F)
    (ℓ : AffineLine F) (p : F × F) :
    (orthoMapLine θ ℓ).mem (orthoTransform θ p) ↔ ℓ.mem p := by
  cases θ with
  | vertical => rfl
  | slope m =>
    have hD := one_add_sq_ne_zero hns m; cases ℓ with
    | vertical x₀ =>
      rw [orthoMapLine, mem_lineOfEq_iff (Or.inr one_ne_zero), orthoTransform,
        AffineLine.mem_vertical, show -m * (-m * p.1 + p.2) + 1 * (p.1 + m * p.2) +
          -x₀ * (1 + m ^ 2) = (1 + m ^ 2) * (p.1 - x₀) by ring,
        mul_eq_zero, or_iff_right hD, sub_eq_zero]
    | nonVertical s b =>
      have hAB : -s * m - 1 ≠ 0 ∨ s - m ≠ 0 := by
        by_cases hsm : s - m = 0
        · rw [sub_eq_zero.mp hsm]; exact Or.inl fun h0 ↦ hD (by linear_combination -h0)
        · exact Or.inr hsm
      rw [orthoMapLine, mem_lineOfEq_iff hAB, orthoTransform, AffineLine.mem_nonVertical,
        show (-s * m - 1) * (-m * p.1 + p.2) + (s - m) * (p.1 + m * p.2) + b * (1 + m ^ 2) =
          (1 + m ^ 2) * (s * p.1 + b - p.2) by ring,
        mul_eq_zero, or_iff_right hD, sub_eq_zero, eq_comm]

private lemma affineLine_eq_of_mem_iff {ℓ₁ ℓ₂ : AffineLine F}
    (h : ∀ p : F × F, AffineLine.mem p ℓ₁ ↔ AffineLine.mem p ℓ₂) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ with
  | vertical x₀ =>
    exact eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).2)
      rfl rfl ((h (x₀, 0)).mp rfl) ((h (x₀, 1)).mp rfl)
  | nonVertical m b =>
    exact eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).1)
      (by simp) (by simp) ((h (0, b)).mp (by simp)) ((h (1, m + b)).mp (by simp))

private lemma orthoMapLine_injective [DecidableEq F] (hns : ¬ IsSquare (-1 : F))
    (θ : Direction F) : Function.Injective (orthoMapLine θ) := fun ℓ₁ ℓ₂ h ↦
  affineLine_eq_of_mem_iff fun p ↦ by
    rw [← mem_orthoMapLine_iff hns θ ℓ₁ p, ← mem_orthoMapLine_iff hns θ ℓ₂ p, h]

private lemma pointLineIncidences_ortho_image [Fintype F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (θ : Direction F) (P : Finset (F × F))
    (L : Finset (AffineLine F)) :
    pointLineIncidences (P.image (orthoTransform θ)) (L.image (orthoMapLine θ)) =
      pointLineIncidences P L := by
  rw [pointLineIncidences_eq_card_filter, pointLineIncidences_eq_card_filter]
  symm; refine Finset.card_bij (fun q _ ↦ (orthoTransform θ q.1, orthoMapLine θ q.2)) ?_ ?_ ?_
  · intro q hq; rcases mem_filter.mp hq with ⟨hpℓ, hm⟩; rcases mem_product.mp hpℓ with ⟨hp, hℓ⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hℓ⟩,
      (mem_orthoMapLine_iff hns θ q.2 q.1).mpr hm⟩
  · exact fun _ _ _ _ heq ↦ Prod.ext (orthoTransform_injective hns θ (Prod.mk.inj heq).1)
      (orthoMapLine_injective hns θ (Prod.mk.inj heq).2)
  · intro q hq; rcases mem_filter.mp hq with ⟨hpℓ, hm⟩; rcases mem_product.mp hpℓ with ⟨hp, hℓ⟩
    rcases mem_image.mp hp with ⟨p₀, hp₀, hp₀e⟩; rcases mem_image.mp hℓ with ⟨ℓ₀, hℓ₀, hℓ₀e⟩
    exact ⟨(p₀, ℓ₀), mem_filter.mpr ⟨mem_product.mpr ⟨hp₀, hℓ₀⟩,
      (mem_orthoMapLine_iff hns θ ℓ₀ p₀).mp (hp₀e ▸ hℓ₀e ▸ hm)⟩, Prod.ext hp₀e hℓ₀e⟩

private def coordAlongPerp : Direction F → AffineLine F → F
  | .vertical, .vertical x₀ => x₀
  | .slope _, .nonVertical _ b => b
  | _, _ => 0

private def coordAlongDir : Direction F → AffineLine F → F
  | .vertical, .nonVertical _ b => b
  | .slope _, .vertical x₀ => x₀
  | .slope m, .nonVertical _ b => m * b
  | .vertical, .vertical _ => 0

private lemma orthoTransform_eq_coords [DecidableEq F] (θ : Direction F) {ℓ₁ ℓ₂ : AffineLine F}
    {x : F × F} (h₁ : ℓ₁.direction = θ) (hm₁ : ℓ₁.mem x) (h₂ : ℓ₂.direction = θ.perp)
    (hm₂ : ℓ₂.mem x) : orthoTransform θ x = (coordAlongPerp θ ℓ₁, coordAlongDir θ ℓ₂) := by
  cases θ with
  | vertical =>
    cases ℓ₁ with
    | nonVertical _ _ => simp at h₁
    | vertical x₀ =>
      cases ℓ₂ with
      | vertical _ => simp at h₂
      | nonVertical s b =>
        have hs : s = 0 := Direction.slope.inj (by simpa using h₂); subst s
        exact Prod.ext hm₁ (by simpa [orthoTransform, coordAlongDir] using hm₂)
  | slope m =>
    cases ℓ₁ with
    | vertical _ => simp at h₁
    | nonVertical s b =>
      have hs : s = m := Direction.slope.inj (by simpa using h₁); subst s
      have hfst : -m * x.1 + x.2 = b := by
        simp only [AffineLine.mem_nonVertical] at hm₁; linear_combination hm₁
      by_cases hm : m = 0
      · subst m; cases ℓ₂ with
        | nonVertical _ _ => simp at h₂
        | vertical x₀ =>
          exact Prod.ext (by simpa [orthoTransform, coordAlongPerp] using hfst)
            (by simpa [orthoTransform, coordAlongDir] using hm₂)
      · rw [Direction.perp_slope_of_ne_zero hm] at h₂
        cases ℓ₂ with
        | vertical _ => simp at h₂
        | nonVertical s' b' =>
          have hs' : s' = -m⁻¹ := Direction.slope.inj (by simpa using h₂); subst s'
          refine Prod.ext hfst ?_
          simp only [AffineLine.mem_nonVertical] at hm₂; simp only [orthoTransform, coordAlongDir]
          have hmul := congrArg (m * ·) hm₂; field_simp [hm] at hmul; linear_combination hmul

private def gridInter [DecidableEq F] (A : Finset (F × F)) (L₁ L₂ : Finset (AffineLine F)) :
    Finset (F × F) := A.filter fun x ↦ (∃ ℓ ∈ L₁, ℓ.mem x) ∧ (∃ ℓ' ∈ L₂, ℓ'.mem x)

private lemma mem_gridInter_iff [DecidableEq F] {A : Finset (F × F)}
    {L₁ L₂ : Finset (AffineLine F)} {x : F × F} :
    x ∈ gridInter A L₁ L₂ ↔ x ∈ A ∧ (∃ ℓ ∈ L₁, ℓ.mem x) ∧ (∃ ℓ' ∈ L₂, ℓ'.mem x) := by
  simp [gridInter]

private lemma gridInter_comm [DecidableEq F] (A : Finset (F × F)) (L₁ L₂ : Finset (AffineLine F)) :
    gridInter A L₁ L₂ = gridInter A L₂ L₁ := by ext x; simp [gridInter, and_comm]

private lemma pointLineIncidences_gridInter_le_of_sdz {p : ℕ} [Fact p.Prime]
    (hns : ¬ IsSquare (-1 : ZMod p)) {C₀ C : ℝ} (hC : 0 ≤ C)
    (hSdZ : ∀ (X Y : Finset (ZMod p)) (L : Finset (AffineLine (ZMod p))),
      (min X.card Y.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
      (pointLineIncidences (X ×ˢ Y) L : ℝ) ≤
        C * (min ((X.card : ℝ) ^ (3 / 4 : ℝ) * (Y.card : ℝ) ^ (1 / 2 : ℝ))
              ((X.card : ℝ) ^ (1 / 2 : ℝ) * (Y.card : ℝ) ^ (3 / 4 : ℝ)) *
            (L.card : ℝ) ^ (3 / 4 : ℝ) + (X.card : ℝ) * (Y.card : ℝ) + (L.card : ℝ)))
    (θ : Direction (ZMod p)) (A : Finset (ZMod p × ZMod p))
    (L₁ L₂ L : Finset (AffineLine (ZMod p)))
    (hL₁ : ∀ ℓ ∈ L₁, ℓ.direction = θ) (hL₂ : ∀ ℓ' ∈ L₂, ℓ'.direction = θ.perp)
    (hcut : (L₁.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (pointLineIncidences (gridInter A L₁ L₂) L : ℝ) ≤
      C * ((L₁.card : ℝ) ^ (3 / 4 : ℝ) * (L₂.card : ℝ) ^ (1 / 2 : ℝ) *
          (L.card : ℝ) ^ (3 / 4 : ℝ) + (L₁.card : ℝ) * (L₂.card : ℝ) + (L.card : ℝ)) := by
  let X := L₁.image (coordAlongPerp θ); let Y := L₂.image (coordAlongDir θ)
  let L' := L.image (orthoMapLine θ)
  have hXc : (X.card : ℝ) ≤ (L₁.card : ℝ) := Nat.cast_le.mpr card_image_le
  have hYc : (Y.card : ℝ) ≤ (L₂.card : ℝ) := Nat.cast_le.mpr card_image_le
  have hL'c : L'.card = L.card := card_image_of_injective L (orthoMapLine_injective hns θ)
  have hsub : (gridInter A L₁ L₂).image (orthoTransform θ) ⊆ X ×ˢ Y := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases (mem_gridInter_iff.mp hx).2 with ⟨⟨ℓ₁, hℓ₁, hm₁⟩, ⟨ℓ₂, hℓ₂, hm₂⟩⟩
    rw [orthoTransform_eq_coords θ (hL₁ ℓ₁ hℓ₁) hm₁ (hL₂ ℓ₂ hℓ₂) hm₂]
    exact mem_product.mpr ⟨mem_image_of_mem _ hℓ₁, mem_image_of_mem _ hℓ₂⟩
  have hinc : pointLineIncidences (gridInter A L₁ L₂) L ≤ pointLineIncidences (X ×ˢ Y) L' := by
    rw [← pointLineIncidences_ortho_image hns θ]; exact pointLineIncidences_mono hsub Subset.rfl
  refine ((Nat.cast_le (α := ℝ)).mpr hinc).trans ((hSdZ X Y L' (by
    rw [hL'c]; exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hXc)
      (Nat.cast_nonneg _)).trans hcut)).trans ?_)
  rw [hL'c]; refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by gcongr)) (by positivity))
    (mul_le_mul hXc hYc (Nat.cast_nonneg _) (Nat.cast_nonneg _))) le_rfl) hC

end OrthoFrame

/-! ### 2. Exact algebraic `rpow` inequalities -/

section Algebra

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← rpow_add hx, h]

private lemma rpow_pow_eq {x r : ℝ} {k m : ℕ} (hx : 0 ≤ x) (h : r * (k : ℝ) = m) :
    (x ^ r) ^ k = x ^ m := by rw [← rpow_natCast, ← rpow_mul hx, h, rpow_natCast]

private lemma rpow_le_of_le_rpow {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hab : a * b = 1) (h : x ≤ y ^ a) : x ^ b ≤ y := by
  have h1 := rpow_le_rpow hx h hb; rwa [← rpow_mul hy, hab, rpow_one] at h1

private lemma pow_le_rpow_of_pow_le {x M : ℝ} {k : ℕ} (hx : 0 ≤ x) (hk : 0 < k)
    (h : x ^ k ≤ M) : x ≤ M ^ ((k : ℝ)⁻¹) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 := rpow_le_rpow (pow_nonneg hx k) h (inv_nonneg.mpr hkpos.le)
  rwa [← rpow_natCast x k, ← rpow_mul hx, mul_inv_cancel₀ hkpos.ne', rpow_one] at h1

private lemma rpow_bound_of_pow_le {x C n e : ℝ} {k m : ℕ} (hx : 0 ≤ x) (hC : 0 ≤ C) (hn : 1 ≤ n)
    (hk : 0 < k) (hm : (m : ℝ) * (k : ℝ)⁻¹ ≤ e) (h : x ^ k ≤ C * n ^ m) :
    x ≤ C ^ ((k : ℝ)⁻¹) * n ^ e := by
  have hn0 : 0 < n := (by linarith); have hr := pow_le_rpow_of_pow_le hx hk h
  rw [mul_rpow hC (pow_nonneg hn0.le _), ← rpow_natCast n m, ← rpow_mul hn0.le] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn hm) (by positivity))

private lemma ab_lower {n a b : ℝ} (hn0 : 0 < n) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a)
    (hb : n ^ (7 / 17 : ℝ) / 2 ≤ b) : n ^ (14 / 17 : ℝ) / 4 ≤ a * b := by
  have h := mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha)
  rwa [show n ^ (7 / 17 : ℝ) / 2 * (n ^ (7 / 17 : ℝ) / 2) =
    (n ^ (7 / 17 : ℝ) * n ^ (7 / 17 : ℝ)) / 4 by ring,
    rpow_mul_rpow_eq hn0 (by norm_num : (7 / 17 : ℝ) + 7 / 17 = 14 / 17)] at h

private lemma alg_case_vinh {n p t s₁ s₂ a b u : ℝ} (hn : 1 ≤ n) (hp : 0 < p) (ht : 0 < t)
    (hs₂ : 0 < s₂) (hu0 : 0 < u) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a)
    (hb : n ^ (7 / 17 : ℝ) / 2 ≤ b) (hu : u ≤ 4 * s₁ * s₂) (hcut : p ^ 2 < t * n)
    (hv₁ : t * s₁ * a ^ 2 ≤ 4 * p * n) (hv₂ : t * s₂ * b ^ 2 ≤ 4 * p * n) :
    t * u * a * b ≤ 256 * n ^ (41 / 17 : ℝ) := by
  have hn0 : 0 < n := (by linarith); have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hmul : (t * u * a * b) * (t * a * b) ≤ 64 * p ^ 2 * n ^ 2 :=
    ((by gcongr : _ ≤ (t * (4 * s₁ * s₂) * a * b) * (t * a * b)).trans_eq
      (by ring : _ = 4 * ((t * s₁ * a ^ 2) * (t * s₂ * b ^ 2)))).trans
      ((by gcongr : _ ≤ 4 * ((4 * p * n) * (4 * p * n))).trans_eq (by ring))
  have hden : p ^ 2 * (n ^ (14 / 17 : ℝ) / (4 * n)) ≤ t * a * b :=
    (by ring : _ = (p ^ 2 / n) * (n ^ (14 / 17 : ℝ) / 4)).trans_le
      ((mul_le_mul ((div_lt_iff₀ hn0).mpr hcut).le (ab_lower hn0 ha hb)
        (by positivity) ht.le).trans_eq (by ring))
  have h2 : (256 * n ^ (37 / 17 : ℝ)) * (p ^ 2 * (n ^ (14 / 17 : ℝ) / (4 * n))) =
      64 * p ^ 2 * n ^ 2 :=
    (by ring : _ = 64 * p ^ 2 * ((n ^ (37 / 17 : ℝ) * n ^ (14 / 17 : ℝ)) / n)).trans (by
      rw [rpow_mul_rpow_eq hn0 (by norm_num : (37 / 17 : ℝ) + 14 / 17 = (3 : ℕ)), rpow_natCast]
      field_simp [hn0.ne'])
  exact (le_of_mul_le_mul_right (((mul_le_mul_of_nonneg_left hden
    (by positivity : 0 ≤ t * u * a * b)).trans hmul).trans_eq h2.symm) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity))

private lemma alg_branch_L1b {n t s₁ s₂ a b u K₁ : ℝ} (hn : 1 ≤ n) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hu0 : 0 < u) (hK₁ : 0 < K₁) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a)
    (hb : n ^ (7 / 17 : ℝ) / 2 ≤ b) (hu : u ≤ 4 * s₁ * s₂) (hcs₂ : t * s₂ * b ^ 2 ≤ 4 * n ^ 2)
    (hb_lpv : t * s₁ * a ≤ K₁ * (t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ))) :
    t * u * a * b ≤ 64 * K₁ ^ 2 * n ^ (41 / 17 : ℝ) := by
  have hn0 : 0 < n := (by linarith); have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hsa : s₁ * a ^ 2 ≤ K₁ ^ 2 * n := by
    have hsq := pow_le_pow_left₀ (by positivity)
      (le_of_mul_le_mul_left (by linarith : t * (s₁ * a) ≤
        t * (K₁ * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ))) ht) 2; simp only [mul_pow] at hsq
    rw [rpow_pow_eq hs₁.le (by norm_num : (1 / 2 : ℝ) * (2 : ℕ) = (1 : ℕ)),
      rpow_pow_eq hn0.le (by norm_num : (1 / 2 : ℝ) * (2 : ℕ) = (1 : ℕ)), pow_one, pow_one] at hsq
    exact le_of_mul_le_mul_left (by nlinarith : s₁ * (s₁ * a ^ 2) ≤ s₁ * (K₁ ^ 2 * n)) hs₁
  have hmul : (t * u * a * b) * (a * b) ≤ 16 * K₁ ^ 2 * n ^ 3 :=
    ((by gcongr : _ ≤ (t * (4 * s₁ * s₂) * a * b) * (a * b)).trans_eq
      (by ring : _ = 4 * ((s₁ * a ^ 2) * (t * s₂ * b ^ 2)))).trans
      ((by gcongr : _ ≤ 4 * ((K₁ ^ 2 * n) * (4 * n ^ 2))).trans_eq (by ring))
  have h2 : (64 * K₁ ^ 2 * n ^ (37 / 17 : ℝ)) * (n ^ (14 / 17 : ℝ) / 4) = 16 * K₁ ^ 2 * n ^ 3 :=
    (by ring : _ = 16 * K₁ ^ 2 * (n ^ (37 / 17 : ℝ) * n ^ (14 / 17 : ℝ))).trans (by
      rw [rpow_mul_rpow_eq hn0 (by norm_num : (37 / 17 : ℝ) + 14 / 17 = (3 : ℕ)), rpow_natCast])
  exact (le_of_mul_le_mul_right (((mul_le_mul_of_nonneg_left (ab_lower hn0 ha hb)
    (by positivity : 0 ≤ t * u * a * b)).trans hmul).trans_eq h2.symm) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity))

private lemma alg_branch_L1c {n t s₁ a b u K₁ : ℝ} (hn : 1 ≤ n) (ht : 0 < t) (hs₁ : 0 < s₁)
    (hK₁ : 0 < K₁) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a) (hb_hi : b ≤ n ^ (1 / 2 : ℝ))
    (hu : u ≤ 4 * s₁ * a) (hb0 : 0 < b)
    (hc_lpv : t * s₁ * a ≤ K₁ * (t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ))) :
    t * u * a * b ≤ 8 * K₁ ^ 3 * n ^ (41 / 17 : ℝ) := by
  have hn0 : 0 < n := (by linarith); have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have htsa3 : t * s₁ * a ^ 3 ≤ K₁ ^ 3 * n ^ 2 := by
    have h3 := pow_le_pow_left₀ (by positivity) hc_lpv 3; simp only [mul_pow] at h3
    rw [rpow_pow_eq ht.le (by norm_num : (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ)),
      rpow_pow_eq hs₁.le (by norm_num : (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ)),
      rpow_pow_eq hn0.le (by norm_num : (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ))] at h3
    exact le_of_mul_le_mul_left (by nlinarith : (t ^ 2 * s₁ ^ 2) * (t * s₁ * a ^ 3) ≤
      (t ^ 2 * s₁ ^ 2) * (K₁ ^ 3 * n ^ 2)) (by positivity)
  have hmul : (t * u * a * b) * (n ^ (7 / 17 : ℝ) / 2) ≤ 4 * K₁ ^ 3 * n ^ (5 / 2 : ℝ) :=
    ((by gcongr : _ ≤ (t * (4 * s₁ * a) * a * b) * a).trans_eq
      (by ring : _ = 4 * (t * s₁ * a ^ 3) * b)).trans
      ((by gcongr : _ ≤ 4 * (K₁ ^ 3 * n ^ 2) * n ^ (1 / 2 : ℝ)).trans_eq
        ((by ring : _ = 4 * K₁ ^ 3 * (n ^ (2 : ℕ) * n ^ (1 / 2 : ℝ))).trans (by
          rw [← rpow_natCast n 2,
            rpow_mul_rpow_eq hn0 (by norm_num : ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2)])))
  have h2 : (8 * K₁ ^ 3 * n ^ (71 / 34 : ℝ)) * (n ^ (7 / 17 : ℝ) / 2) =
      4 * K₁ ^ 3 * n ^ (5 / 2 : ℝ) :=
    (by ring : _ = 4 * K₁ ^ 3 * (n ^ (71 / 34 : ℝ) * n ^ (7 / 17 : ℝ))).trans (by
      rw [rpow_mul_rpow_eq hn0 (by norm_num : (71 / 34 : ℝ) + 7 / 17 = 5 / 2)])
  exact (le_of_mul_le_mul_right (hmul.trans_eq h2.symm) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity))

private lemma alg_branch_L1d {n t s₁ s₂ a b u K₁ : ℝ} (hn : 1 ≤ n) (ht : 0 < t) (hs₂ : 0 < s₂)
    (ha0 : 0 < a) (hb0 : 0 < b) (hK₁ : 0 < K₁) (hu : u ≤ 4 * s₁ * s₂) (hs₂b : s₂ * b ≤ n)
    (hd_lpv : t * s₁ * a ≤ K₁ * n) : t * u * a * b ≤ 4 * K₁ * n ^ (41 / 17 : ℝ) :=
  (((by gcongr : _ ≤ t * (4 * s₁ * s₂) * a * b).trans_eq
    (by ring : _ = 4 * ((t * s₁ * a) * (s₂ * b)))).trans
    ((by gcongr : _ ≤ 4 * ((K₁ * n) * n)).trans_eq (by ring : _ = 4 * K₁ * n ^ 2))).trans
    (mul_le_mul_of_nonneg_left (by
      rw [← rpow_natCast n 2]; exact rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity))

private lemma alg_L1a_pow9 {n t s₁ a K₁ : ℝ} (hn0 : 0 < n) (ht : 0 < t) (hs₁ : 0 < s₁)
    (ha0 : 0 < a)
    (ha_lpv : t * s₁ * a ≤ K₁ * (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ))) :
    t ^ 2 * s₁ ^ 4 * a ^ 9 ≤ K₁ ^ 9 * n ^ 7 := by
  have h9 := pow_le_pow_left₀ (by positivity) ha_lpv 9; simp only [mul_pow] at h9
  rw [rpow_pow_eq ht.le (by norm_num : (7 / 9 : ℝ) * (9 : ℕ) = (7 : ℕ)),
    rpow_pow_eq hs₁.le (by norm_num : (5 / 9 : ℝ) * (9 : ℕ) = (5 : ℕ)),
    rpow_pow_eq hn0.le (by norm_num : (7 / 9 : ℝ) * (9 : ℕ) = (7 : ℕ))] at h9
  exact le_of_mul_le_mul_left (by nlinarith : (t ^ 7 * s₁ ^ 5) * (t ^ 2 * s₁ ^ 4 * a ^ 9) ≤
    (t ^ 7 * s₁ ^ 5) * (K₁ ^ 9 * n ^ 7)) (by positivity)

private lemma alg_grid_cutoff {n p t s₁ a K₁ : ℝ} (hn : 1 ≤ n) (hp : 0 < p) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hK₁ : 0 < K₁) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a) (hnp : n ≤ p ^ (41 / 34 : ℝ))
    (hL1a : t ^ 2 * s₁ ^ 4 * a ^ 9 ≤ K₁ ^ 9 * n ^ 7) :
    4 * t * s₁ ^ 2 ≤ 4 * (512 * K₁ ^ 9) ^ (1 / 2 : ℝ) * p ^ 2 := by
  have hn0 : 0 < n := by linarith
  have ha9 : n ^ (63 / 17 : ℝ) / 512 ≤ a ^ 9 := by
    have h1 := pow_le_pow_left₀ (by positivity) ha 9
    rwa [div_pow, show (2 : ℝ) ^ 9 = 512 by norm_num, ← rpow_natCast, ← rpow_mul hn0.le,
      show (7 / 17 : ℝ) * (9 : ℕ) = 63 / 17 by norm_num] at h1
  have hts_sq : (t * s₁ ^ 2) ^ 2 ≤ 512 * K₁ ^ 9 * n ^ (56 / 17 : ℝ) := by
    have h1 : (t * s₁ ^ 2) ^ 2 * (n ^ (63 / 17 : ℝ) / 512) ≤ K₁ ^ 9 * n ^ 7 :=
      ((by gcongr : _ ≤ (t * s₁ ^ 2) ^ 2 * a ^ 9).trans_eq (by ring)).trans hL1a
    have h2 : (512 * K₁ ^ 9 * n ^ (56 / 17 : ℝ)) * (n ^ (63 / 17 : ℝ) / 512) = K₁ ^ 9 * n ^ 7 :=
      (by ring : _ = K₁ ^ 9 * (n ^ (56 / 17 : ℝ) * n ^ (63 / 17 : ℝ))).trans (by
        rw [rpow_mul_rpow_eq hn0 (by norm_num : (56 / 17 : ℝ) + 63 / 17 = (7 : ℕ)), rpow_natCast])
    exact le_of_mul_le_mul_right (h1.trans_eq h2.symm) (by positivity)
  have hts : t * s₁ ^ 2 ≤ (512 * K₁ ^ 9) ^ (1 / 2 : ℝ) * n ^ (28 / 17 : ℝ) := by
    have h := pow_le_rpow_of_pow_le (by positivity) (by norm_num : 0 < 2) hts_sq
    rwa [show ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, mul_rpow (by positivity) (by positivity),
      ← rpow_mul hn0.le, show (56 / 17 : ℝ) * (1 / 2 : ℝ) = 28 / 17 by norm_num] at h
  have hnp2 : n ^ (28 / 17 : ℝ) ≤ p ^ 2 := by
    have h2 := rpow_le_rpow hn0.le hnp (by norm_num : (0 : ℝ) ≤ 68 / 41)
    rw [← rpow_mul hp.le, show (41 / 34 : ℝ) * (68 / 41 : ℝ) = (2 : ℕ) by norm_num,
      rpow_natCast] at h2
    exact (rpow_le_rpow_of_exponent_le hn (by norm_num)).trans h2
  exact (by ring : 4 * t * s₁ ^ 2 = 4 * (t * s₁ ^ 2)).trans_le
    ((mul_le_mul_of_nonneg_left (hts.trans (mul_le_mul_of_nonneg_left hnp2 (by positivity)))
      (by norm_num)).trans_eq (by ring))

private lemma alg_branch_g1 {n t s₁ s₂ a b u K₁ K₂ : ℝ} (hn : 1 ≤ n) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha0 : 0 < a) (hb0 : 0 < b) (hu0 : 0 < u) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hs12 : s₁ ≤ s₂) (hu_a : u ≤ 4 * s₁ * a) (hcs₁ : t * s₁ * a ^ 2 ≤ 4 * n ^ 2)
    (hcs₂ : t * s₂ * b ^ 2 ≤ 4 * n ^ 2) (hL1a : t ^ 2 * s₁ ^ 4 * a ^ 9 ≤ K₁ ^ 9 * n ^ 7)
    (hg1 : t * u ^ 2 ≤ K₂ * n * (t ^ (3 / 4 : ℝ) * s₁ ^ (3 / 2 : ℝ) * s₂ ^ (1 / 2 : ℝ))) :
    t * u * a * b ≤ (4 ^ 28 * K₁ ^ 18 * K₂ ^ 16) ^ (1 / 34 : ℝ) * n ^ (41 / 17 : ℝ) := by
  have htu8 : t * u ^ 8 ≤ K₂ ^ 4 * n ^ 4 * s₁ ^ 6 * s₂ ^ 2 := by
    have h4 := pow_le_pow_left₀ (by positivity) hg1 4; simp only [mul_pow] at h4
    rw [rpow_pow_eq ht.le (by norm_num : (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ)),
      rpow_pow_eq hs₁.le (by norm_num : (3 / 2 : ℝ) * (4 : ℕ) = (6 : ℕ)),
      rpow_pow_eq hs₂.le (by norm_num : (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ))] at h4
    exact le_of_mul_le_mul_left (by nlinarith : t ^ 3 * (t * u ^ 8) ≤
      t ^ 3 * (K₂ ^ 4 * n ^ 4 * s₁ ^ 6 * s₂ ^ 2)) (by positivity)
  have h34 : (t * u * a * b) ^ 34 ≤ (4 ^ 28 * K₁ ^ 18 * K₂ ^ 16) * n ^ 82 :=
    le_of_mul_le_mul_right ((by ring : (t * u * a * b) ^ 34 * (s₁ ^ 26 * s₂ ^ 17 * a ^ 2) =
      u ^ 2 * s₁ ^ 9 * (t * s₁ * a ^ 2) ^ 9 * (t * s₂ * b ^ 2) ^ 17 *
        (t ^ 2 * s₁ ^ 4 * a ^ 9) ^ 2 * (t * u ^ 8) ^ 4).trans_le ((by gcongr : _ ≤
      (4 * s₁ * a) ^ 2 * s₂ ^ 9 * (4 * n ^ 2) ^ 9 * (4 * n ^ 2) ^ 17 *
        (K₁ ^ 9 * n ^ 7) ^ 2 * (K₂ ^ 4 * n ^ 4 * s₁ ^ 6 * s₂ ^ 2) ^ 4).trans_eq (by ring)))
      (by positivity)
  simpa only [show ((34 : ℕ) : ℝ)⁻¹ = (1 / 34 : ℝ) by norm_num] using
    rpow_bound_of_pow_le (by positivity) (by positivity) hn (by norm_num : 0 < 34) (by norm_num) h34

private lemma alg_branch_g2 {n t s₁ s₂ a b u K₁ K₂ : ℝ} (hn : 1 ≤ n) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha0 : 0 < a) (hb0 : 0 < b) (hu0 : 0 < u) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hs12 : s₁ ≤ s₂) (hs₂b : s₂ * b ≤ n) (hb_hi : b ≤ n ^ (1 / 2 : ℝ))
    (hcs₂ : t * s₂ * b ^ 2 ≤ 4 * n ^ 2) (hL1a : t ^ 2 * s₁ ^ 4 * a ^ 9 ≤ K₁ ^ 9 * n ^ 7)
    (hg2 : t * u ^ 2 ≤ K₂ * n * (s₁ * s₂)) :
    t * u * a * b ≤ (4 ^ 10 * K₁ ^ 36 * K₂ ^ 18) ^ (1 / 36 : ℝ) * n ^ (41 / 17 : ℝ) := by
  have hb2 : b ^ 2 ≤ n := by
    have h1 := pow_le_pow_left₀ hb0.le hb_hi 2
    rwa [rpow_pow_eq (by linarith) (by norm_num : (1 / 2 : ℝ) * (2 : ℕ) = (1 : ℕ)), pow_one] at h1
  have h36 : (t * u * a * b) ^ 36 ≤ (4 ^ 10 * K₁ ^ 36 * K₂ ^ 18) * n ^ 79 :=
    le_of_mul_le_mul_right ((by ring : (t * u * a * b) ^ 36 * (s₁ ^ 18 * s₂ ^ 20) =
      s₁ ^ 2 * (s₂ * b) ^ 10 * (t * s₂ * b ^ 2) ^ 10 * (b ^ 2) ^ 3 *
        (t ^ 2 * s₁ ^ 4 * a ^ 9) ^ 4 * (t * u ^ 2) ^ 18).trans_le ((by gcongr : _ ≤
      s₂ ^ 2 * n ^ 10 * (4 * n ^ 2) ^ 10 * n ^ 3 *
        (K₁ ^ 9 * n ^ 7) ^ 4 * (K₂ * n * (s₁ * s₂)) ^ 18).trans_eq (by ring))) (by positivity)
  simpa only [show ((36 : ℕ) : ℝ)⁻¹ = (1 / 36 : ℝ) by norm_num] using
    rpow_bound_of_pow_le (by positivity) (by positivity) hn (by norm_num : 0 < 36) (by norm_num) h36

private lemma alg_branch_g3 {n t s₁ s₂ a b u K₂ : ℝ} (hn : 1 ≤ n) (ht : 0 < t) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (ha0 : 0 < a) (hb0 : 0 < b) (hu0 : 0 < u) (hK₂ : 0 < K₂) (hs12 : s₁ ≤ s₂)
    (hu_ss : u ≤ 4 * s₁ * s₂) (hcs₁ : t * s₁ * a ^ 2 ≤ 4 * n ^ 2)
    (hcs₂ : t * s₂ * b ^ 2 ≤ 4 * n ^ 2) (hg3 : t * u ^ 2 ≤ K₂ * n * (t * s₁)) :
    t * u * a * b ≤ (65536 * K₂ ^ 2) ^ (1 / 6 : ℝ) * n ^ (41 / 17 : ℝ) := by
  have hu2 : u ^ 2 ≤ K₂ * n * s₁ := le_of_mul_le_mul_left (by linarith) ht
  have h6 : (t * u * a * b) ^ 6 ≤ (65536 * K₂ ^ 2) * n ^ 14 :=
    le_of_mul_le_mul_right ((by ring : (t * u * a * b) ^ 6 * (s₁ ^ 4 * s₂ ^ 3) =
      u ^ 2 * s₁ * (t * s₁ * a ^ 2) ^ 3 * (t * s₂ * b ^ 2) ^ 3 * (u ^ 2) ^ 2).trans_le
      ((by gcongr : _ ≤ (4 * s₁ * s₂) ^ 2 * s₂ * (4 * n ^ 2) ^ 3 * (4 * n ^ 2) ^ 3 *
        (K₂ * n * s₁) ^ 2).trans_eq (by ring))) (by positivity)
  simpa only [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] using
    rpow_bound_of_pow_le (by positivity) (by positivity) hn (by norm_num : 0 < 6) (by norm_num) h6

end Algebra

/-! ### 3. Dyadic grid incidence estimate -/

section DyadicGrid

private structure IncidencePack where
  C_lpv : ℝ
  C_sdz : ℝ
  hC_lpv : 0 < C_lpv
  hC_sdz : 0 < C_sdz
  hLPV : ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p × ZMod p))
    (L : Finset (AffineLine (ZMod p))),
    ((L.image AffineLine.direction).card : ℝ) * (A.card : ℝ) ≤ 1 * (p : ℝ) ^ 2 →
    (pointLineIncidences A L : ℝ) ≤
      C_lpv * (((L.image AffineLine.direction).card : ℝ) ^ (2 / 9 : ℝ) *
        (L.card : ℝ) ^ (5 / 9 : ℝ) * (A.card : ℝ) ^ (7 / 9 : ℝ) +
        ((L.image AffineLine.direction).card : ℝ) ^ (1 / 2 : ℝ) *
        (L.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) +
        (L.card : ℝ) ^ (2 / 3 : ℝ) * (A.card : ℝ) ^ (2 / 3 : ℝ) + (L.card : ℝ) + (A.card : ℝ))
  hSdZ : ∀ (p : ℕ) [Fact p.Prime] (X Y : Finset (ZMod p)) (L : Finset (AffineLine (ZMod p))),
    (min X.card Y.card : ℝ) * (L.card : ℝ) ≤
      (4 * (512 * (16 * C_lpv) ^ 9) ^ (1 / 2 : ℝ)) * (p : ℝ) ^ 2 →
    (pointLineIncidences (X ×ˢ Y) L : ℝ) ≤
      C_sdz * (min ((X.card : ℝ) ^ (3 / 4 : ℝ) * (Y.card : ℝ) ^ (1 / 2 : ℝ))
            ((X.card : ℝ) ^ (1 / 2 : ℝ) * (Y.card : ℝ) ^ (3 / 4 : ℝ)) *
          (L.card : ℝ) ^ (3 / 4 : ℝ) + (X.card : ℝ) * (Y.card : ℝ) + (L.card : ℝ))

private noncomputable def IncidencePack.minCard (P : IncidencePack) : ℝ :=
  max 1024 ((max 1 (8 * P.C_lpv)) ^ (17 / 7 : ℝ))

private noncomputable def IncidencePack.classConst (P : IncidencePack) : ℝ :=
  let K₁ := 16 * P.C_lpv; let K₂ := 12 * P.C_sdz
  max 256 (max (64 * K₁ ^ 2) (max (8 * K₁ ^ 3) (max (4 * K₁)
    (max ((4 ^ 28 * K₁ ^ 18 * K₂ ^ 16) ^ (1 / 34 : ℝ))
      (max ((4 ^ 10 * K₁ ^ 36 * K₂ ^ 18) ^ (1 / 36 : ℝ)) ((65536 * K₂ ^ 2) ^ (1 / 6 : ℝ)))))))

private lemma IncidencePack.classConst_pos (P : IncidencePack) : 0 < P.classConst :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private def dyadicLines {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (a : ℕ) (θ : Direction F) : Finset (AffineLine F) :=
  Finset.univ.filter fun ℓ ↦
    ℓ.direction = θ ∧ a ≤ (A ∩ lineFinset ℓ).card ∧ (A ∩ lineFinset ℓ).card < 2 * a

private lemma mem_dyadicLines_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {A : Finset (F × F)} {a : ℕ} {θ : Direction F} {ℓ : AffineLine F} : ℓ ∈ dyadicLines A a θ ↔
      ℓ.direction = θ ∧ a ≤ (A ∩ lineFinset ℓ).card ∧ (A ∩ lineFinset ℓ).card < 2 * a := by
  simp [dyadicLines]

private lemma mem_dyadic_log {r N : ℕ} (hr : 0 < r) (hN : r ≤ N) :
    Nat.log 2 r ∈ Finset.range (Nat.log 2 N + 1) ∧
      2 ^ Nat.log 2 r ≤ r ∧ r < 2 * 2 ^ Nat.log 2 r :=
  ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hN)), Nat.pow_log_le_self 2 hr.ne',
    by simpa [pow_succ', mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r⟩

private lemma card_dyadicLines_mul_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (a : ℕ) (θ : Direction F) : (dyadicLines A a θ).card * a ≤ A.card := by
  rw [← smul_eq_mul, ← sum_const]
  exact (sum_le_sum fun ℓ hℓ ↦ (mem_dyadicLines_iff.mp hℓ).2.1).trans
    ((sum_le_sum_of_subset fun ℓ hℓ ↦
      mem_filter.mpr ⟨mem_univ _, (mem_dyadicLines_iff.mp hℓ).1⟩).trans_eq
      (sum_card_inter_lineFinset_direction A θ))

private lemma card_mul_sq_le_two_sq_of_rich {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (L : Finset (AffineLine F)) {a : ℕ} (ha : 2 ≤ a)
    (hrich : ∀ ℓ ∈ L, a ≤ (A ∩ lineFinset ℓ).card) :
    (L.card : ℝ) * (a : ℝ) ^ 2 ≤ 2 * (A.card : ℝ) ^ 2 := by
  have hall : ∑ ℓ : AffineLine F,
      ((A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1) + (A ∩ lineFinset ℓ).card) =
      A.card ^ 2 + Fintype.card F * A.card := by
    rw [← sum_card_inter_lineFinset_sq A]; refine sum_congr rfl fun ℓ _ ↦ ?_
    cases (A ∩ lineFinset ℓ).card with | zero => simp | succ k => simp [sq]; ring
  rw [sum_add_distrib, sum_card_inter_lineFinset A, add_mul, one_mul] at hall
  have hLsum : L.card * (a * (a - 1)) ≤ A.card ^ 2 := by
    have h1 : L.card * (a * (a - 1)) ≤
        ∑ ℓ ∈ L, (A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1) := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun ℓ hℓ ↦ Nat.mul_le_mul (hrich ℓ hℓ) (Nat.sub_le_sub_right (hrich ℓ hℓ) 1)
    have h2 := sum_le_univ_sum_of_nonneg (s := L)
      (f := fun ℓ : AffineLine F ↦ (A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1))
      fun _ ↦ Nat.zero_le _
    omega
  have h2a : (a : ℝ) ≤ 2 * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ 2 * (a - 1))
  have hR : (L.card : ℝ) * ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) ≤ (A.card : ℝ) ^ 2 :=
    by exact_mod_cast hLsum
  nlinarith [mul_nonneg (Nat.cast_nonneg L.card : (0 : ℝ) ≤ _) (Nat.cast_nonneg a)]

private lemma card_gridInter_le_mul_card {F : Type*} [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) (θ : Direction F)
    (L₁ L₂ : Finset (AffineLine F))
    (hL₁ : ∀ ℓ ∈ L₁, ℓ.direction = θ) (hL₂ : ∀ ℓ' ∈ L₂, ℓ'.direction = θ.perp) :
    (gridInter A L₁ L₂).card ≤ L₁.card * L₂.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun x ↦ (lineAtDir x θ, lineAtDir x θ.perp)) ?_ ?_
  · intro x hx; rcases (mem_gridInter_iff.mp hx).2 with ⟨⟨ℓ₁, hℓ₁, hm₁⟩, ⟨ℓ₂, hℓ₂, hm₂⟩⟩
    have e₁ : lineAtDir x θ = ℓ₁ := by rw [← hL₁ ℓ₁ hℓ₁, ← eq_lineAtDir_of_mem hm₁]
    have e₂ : lineAtDir x θ.perp = ℓ₂ := by rw [← hL₂ ℓ₂ hℓ₂, ← eq_lineAtDir_of_mem hm₂]
    exact mem_coe.mpr (mem_product.mpr
      ⟨show lineAtDir x θ ∈ L₁ from e₁ ▸ hℓ₁, show lineAtDir x θ.perp ∈ L₂ from e₂ ▸ hℓ₂⟩)
  · intro x _ y _ heq
    obtain ⟨_, _, huniq⟩ := exists_unique_inter_of_direction_ne (ℓ₁ := lineAtDir y θ)
      (ℓ₂ := lineAtDir y θ.perp) (by simp [(Direction.perp_ne_self hns θ).symm])
    exact (huniq x ⟨(Prod.mk.inj heq).1 ▸ mem_lineAtDir x θ,
      (Prod.mk.inj heq).2 ▸ mem_lineAtDir x θ.perp⟩).trans
      (huniq y ⟨mem_lineAtDir y θ, mem_lineAtDir y θ.perp⟩).symm

private lemma card_gridInter_le_sum_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (L₁ L₂ : Finset (AffineLine F)) :
    (gridInter A L₁ L₂).card ≤ ∑ ℓ ∈ L₁, (A ∩ lineFinset ℓ).card := by
  refine (card_le_card (fun x hx ↦ ?_)).trans card_biUnion_le
  rcases mem_gridInter_iff.mp hx with ⟨hxA, ⟨ℓ, hℓ, hm⟩, _⟩
  exact mem_biUnion.mpr ⟨ℓ, hℓ, mem_inter.mpr ⟨hxA, mem_lineFinset_iff.mpr hm⟩⟩

private lemma sq_sum_gridInter_le_card_mul_sum_incidences {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (A : Finset (F × F)) (Θ : Finset (Direction F))
    (L_a L_b : Direction F → Finset (AffineLine F))
    (hdir : ∀ θ ∈ Θ, ∀ ℓ ∈ L_a θ, ℓ.direction = θ) :
    ((∑ θ ∈ Θ, (gridInter A (L_a θ) (L_b θ)).card : ℕ) : ℝ) ^ 2 ≤
      (A.card : ℝ) * ∑ θ ∈ Θ, (pointLineIncidences (gridInter A (L_a θ) (L_b θ))
        (Θ.biUnion L_a) : ℝ) := by
  let L₁ := Θ.biUnion L_a
  let d : F × F → ℕ := fun x ↦ (Θ.filter fun θ ↦ x ∈ gridInter A (L_a θ) (L_b θ)).card
  have hfilt : ∀ θ, A.filter (fun x ↦ x ∈ gridInter A (L_a θ) (L_b θ)) =
      gridInter A (L_a θ) (L_b θ) := fun θ ↦ by
    ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hx ↦ (mem_gridInter_iff.mp hx).1
  have hsum_d : ∑ x ∈ A, d x = ∑ θ ∈ Θ, (gridInter A (L_a θ) (L_b θ)).card := by
    simp only [d, card_filter]; rw [sum_comm]
    exact sum_congr rfl fun θ _ ↦ by rw [← card_filter, hfilt θ]
  have hd_le : ∀ x ∈ A, d x ≤ (L₁.filter fun ℓ ↦ ℓ.mem x).card := fun x _ ↦ by
    refine card_le_card_of_injOn (lineAtDir x) (fun θ hθ ↦ ?_)
      (fun _ _ _ _ h ↦ by simpa [direction_lineAtDir] using congrArg AffineLine.direction h)
    rcases mem_filter.mp hθ with ⟨hθΘ, hx⟩; rcases (mem_gridInter_iff.mp hx).2.1 with ⟨ℓ, hℓ, hm⟩
    have heq : lineAtDir x θ = ℓ := by rw [← hdir θ hθΘ ℓ hℓ, ← eq_lineAtDir_of_mem hm]
    exact mem_coe.mpr (mem_filter.mpr ⟨heq ▸ mem_biUnion.mpr ⟨θ, hθΘ, hℓ⟩, mem_lineAtDir x θ⟩)
  have hsum_inc : ∑ x ∈ A, d x ^ 2 ≤
      ∑ θ ∈ Θ, pointLineIncidences (gridInter A (L_a θ) (L_b θ)) L₁ := by
    refine (sum_le_sum (g := fun x ↦ d x * (L₁.filter fun ℓ ↦ ℓ.mem x).card)
      fun x hx ↦ by rw [sq]; exact Nat.mul_le_mul_left _ (hd_le x hx)).trans_eq ?_
    rw [sum_congr rfl fun x _ ↦ (by
      dsimp only [d]; rw [← smul_eq_mul, ← sum_const, sum_filter] :
      d x * (L₁.filter fun ℓ ↦ ℓ.mem x).card = ∑ θ ∈ Θ, if x ∈ gridInter A (L_a θ) (L_b θ)
        then (L₁.filter fun ℓ ↦ ℓ.mem x).card else 0), sum_comm]
    exact sum_congr rfl fun θ _ ↦ by
      rw [pointLineIncidences_eq_sum_points, ← sum_filter, hfilt θ]
  have hcs : (∑ x ∈ A, (d x : ℝ)) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, (d x : ℝ) ^ 2 := by
    simpa [sum_const, nsmul_eq_mul] using
      sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) (fun x ↦ (d x : ℝ))
  rw [← hsum_d, Nat.cast_sum]
  exact hcs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_inc) (Nat.cast_nonneg _))

private lemma lpv_four_way {C d L t s₁ a n : ℝ} (hC : 0 < C) (ht : 0 < t) (hs₁ : 0 < s₁)
    (hn : 0 < n) (hd0 : 0 ≤ d) (hL0 : 0 ≤ L) (hd : d ≤ t) (hL : L ≤ 2 * t * s₁) (ha4 : 4 * C ≤ a)
    (hinc : t * s₁ * a ≤ C * (d ^ (2 / 9 : ℝ) * L ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ) +
      d ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) +
      L ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) + L + n)) :
    t * s₁ * a ≤ 16 * C * (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ)) ∨
    t * s₁ * a ≤ 16 * C * (t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) ∨
    t * s₁ * a ≤ 16 * C * (t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ)) ∨
    t * s₁ * a ≤ 16 * C * n := by
  have hLpow : ∀ {e : ℝ}, 0 ≤ e → e ≤ 1 → L ^ e ≤ 2 * t ^ e * s₁ ^ e := fun {e} he0 he1 ↦
    (rpow_le_rpow hL0 hL he0).trans ((by rw [mul_rpow (by positivity) hs₁.le,
      mul_rpow (by norm_num) ht.le] : (2 * t * s₁) ^ e = (2 : ℝ) ^ e * t ^ e * s₁ ^ e).trans_le (by
      have h2 : (2 : ℝ) ^ e ≤ 2 := by
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he1
      gcongr))
  have hT1 : d ^ (2 / 9 : ℝ) * L ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ) ≤
      2 * (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (rpow_le_rpow hd0 hd (by norm_num))
      (hLpow (by norm_num) (by norm_num)) (by positivity) (by positivity)) (by positivity)).trans_eq
      (by rw [show t ^ (2 / 9 : ℝ) * (2 * t ^ (5 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ)) * n ^ (7 / 9 : ℝ) =
        2 * ((t ^ (2 / 9 : ℝ) * t ^ (5 / 9 : ℝ)) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ)) by ring,
        rpow_mul_rpow_eq ht (by norm_num : (2 / 9 : ℝ) + 5 / 9 = 7 / 9)])
  have hT2 : d ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) ≤
      2 * (t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (rpow_le_rpow hd0 hd (by norm_num))
      (hLpow (by norm_num) (by norm_num)) (by positivity) (by positivity)) (by positivity)).trans_eq
      (by rw [show t ^ (1 / 2 : ℝ) * (2 * t ^ (1 / 2 : ℝ) * s₁ ^ (1 / 2 : ℝ)) * n ^ (1 / 2 : ℝ) =
        2 * ((t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) by ring,
        rpow_mul_rpow_eq ht (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), rpow_one])
  have hT3 : L ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) ≤
      2 * (t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (hLpow (by norm_num) (by norm_num)) (by positivity)).trans_eq
      (by ring)
  have hCL : C * L ≤ (1 / 2) * (t * s₁ * a) := by
    have := mul_le_mul_of_nonneg_left hL hC.le; nlinarith [mul_pos ht hs₁]
  have hcomb : t * s₁ * a ≤ 4 * C *
      (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ) +
        t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) +
        t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) + n) := by
    have h1 := hinc.trans (mul_le_mul_of_nonneg_left (by linarith :
      _ ≤ 2 * (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ) +
        t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) +
        t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) + n) + L) hC.le)
    rw [mul_add] at h1; linarith
  by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4⟩; linarith

private lemma sdz_term_bound {C c1 c2 cL t s₁ s₂ : ℝ} (hC : 0 < C) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hc10 : 0 ≤ c1) (hc20 : 0 ≤ c2) (hcL0 : 0 ≤ cL)
    (hc1 : c1 ≤ 2 * s₁) (hc2 : c2 ≤ 2 * s₂) (hcL : cL ≤ 2 * t * s₁) :
    C * (c1 ^ (3 / 4 : ℝ) * c2 ^ (1 / 2 : ℝ) * cL ^ (3 / 4 : ℝ) + c1 * c2 + cL) ≤
      4 * C * (t ^ (3 / 4 : ℝ) * s₁ ^ (3 / 2 : ℝ) * s₂ ^ (1 / 2 : ℝ) + s₁ * s₂ + t * s₁) := by
  have h1 : c1 ^ (3 / 4 : ℝ) * c2 ^ (1 / 2 : ℝ) * cL ^ (3 / 4 : ℝ) ≤
      4 * (t ^ (3 / 4 : ℝ) * s₁ ^ (3 / 2 : ℝ) * s₂ ^ (1 / 2 : ℝ)) :=
    (by gcongr : _ ≤ (2 * s₁) ^ (3 / 4 : ℝ) * (2 * s₂) ^ (1 / 2 : ℝ) *
      (2 * t * s₁) ^ (3 / 4 : ℝ)).trans_eq (by
      rw [mul_rpow (by norm_num) hs₁.le, mul_rpow (by norm_num) hs₂.le,
        mul_rpow (by positivity) hs₁.le, mul_rpow (by norm_num) ht.le]
      refine (by ring : _ =
        ((2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) *
        t ^ (3 / 4 : ℝ) * (s₁ ^ (3 / 4 : ℝ) * s₁ ^ (3 / 4 : ℝ)) * s₂ ^ (1 / 2 : ℝ)).trans (by
        rw [rpow_mul_rpow_eq (by norm_num : (0 : ℝ) < 2)
            (by norm_num : (3 / 4 : ℝ) + 1 / 2 = 5 / 4),
          rpow_mul_rpow_eq (by norm_num : (0 : ℝ) < 2)
            (by norm_num : (5 / 4 : ℝ) + 3 / 4 = (2 : ℕ)),
          rpow_natCast, rpow_mul_rpow_eq hs₁ (by norm_num : (3 / 4 : ℝ) + 3 / 4 = 3 / 2)]; ring))
  nlinarith [mul_le_mul hc1 hc2 hc20 (by positivity), mul_pos ht hs₁]

private lemma sum_card_gridInter_class_le (P : IncidencePack) {p : ℕ} [Fact p.Prime]
    (hns : ¬ IsSquare (-1 : ZMod p)) (A : Finset (ZMod p × ZMod p))
    (hN₀ : P.minCard ≤ (A.card : ℝ)) (hAp : (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ))
    {a b s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs12 : s₁ ≤ s₂)
    (ha_lo : (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (a : ℝ))
    (hb_lo : (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (b : ℝ))
    (hb_hi : (b : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ)) :
    let Θ := Finset.univ.filter fun θ : Direction (ZMod p) ↦
      s₁ ≤ (dyadicLines A a θ).card ∧ (dyadicLines A a θ).card < 2 * s₁ ∧
      s₂ ≤ (dyadicLines A b θ.perp).card ∧ (dyadicLines A b θ.perp).card < 2 * s₂
    (∑ θ ∈ Θ, ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
      (a : ℝ) * (b : ℝ) ≤ P.classConst * (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  intro Θ; set n : ℝ := (A.card : ℝ); set pr : ℝ := (p : ℝ); set t : ℝ := (Θ.card : ℝ)
  set ar : ℝ := (a : ℝ); set br : ℝ := (b : ℝ); set s₁r : ℝ := (s₁ : ℝ); set s₂r : ℝ := (s₂ : ℝ)
  set K₁ : ℝ := 16 * P.C_lpv; set K₂ : ℝ := 12 * P.C_sdz
  set U : ℝ := ∑ θ ∈ Θ, ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)
  have hn1024 : 1024 ≤ n := (le_max_left _ _).trans hN₀
  have hn1 : 1 ≤ n := (by linarith); have hn0 : 0 < n := (by linarith)
  have hp0 : 0 < pr := by dsimp only [pr]; exact_mod_cast (Fact.out : p.Prime).pos
  have hK₁ : 0 < K₁ := mul_pos (by norm_num) P.hC_lpv
  have hK₂ : 0 < K₂ := mul_pos (by norm_num) P.hC_sdz
  by_cases hU0 : U = 0
  · rw [hU0, zero_mul, zero_mul]; exact mul_nonneg P.classConst_pos.le (rpow_nonneg hn0.le _)
  have hUpos : 0 < U := lt_of_le_of_ne (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Ne.symm hU0)
  have hΘne : Θ.Nonempty := by
    by_contra h; dsimp only [U] at hUpos; simp [not_nonempty_iff_eq_empty.mp h] at hUpos
  have ht0 : 0 < t := by dsimp only [t]; exact_mod_cast hΘne.card_pos
  set u : ℝ := U / t; have hu0 : 0 < u := div_pos hUpos ht0
  rw [show U * ar * br = t * u * ar * br by rw [show t * u = U from mul_div_cancel₀ U ht0.ne']]
  have hs₁0 : 0 < s₁r := Nat.cast_pos.mpr hs₁; have hs12r : s₁r ≤ s₂r := Nat.cast_le.mpr hs12
  have hs₂0 : 0 < s₂r := hs₁0.trans_le hs12r
  have ha0 : 0 < ar := lt_of_lt_of_le (by positivity) ha_lo
  have hb0 : 0 < br := lt_of_lt_of_le (by positivity) hb_lo
  have h2pow : ∀ {k : ℕ} {e : ℝ}, (k : ℝ) ≤ 10 * e → 0 ≤ e → (2 : ℝ) ^ k ≤ n ^ e :=
    fun {k e} hke he ↦ by
      rw [← rpow_natCast (2 : ℝ) k]
      exact (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hke).trans
        (by rw [rpow_mul (by norm_num), show (2 : ℝ) ^ (10 : ℝ) = 1024 by
              rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num]
            exact rpow_le_rpow (by norm_num) hn1024 he)
  have hn7_ge : 8 ≤ n ^ (7 / 17 : ℝ) := by
    simpa [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using h2pow (k := 3) (by norm_num) (by norm_num)
  have ha_ge2 : 2 ≤ a := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (a : ℝ))
  have hb_ge2 : 2 ≤ b := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (b : ℝ))
  obtain ⟨θ₀, hθ₀⟩ := hΘne; have hs₂b_le : s₂r * br ≤ n := by
    dsimp only [s₂r, br, n]; exact_mod_cast (Nat.mul_le_mul_right b
      (mem_filter.mp hθ₀).2.2.2.1).trans (card_dyadicLines_mul_le A b θ₀.perp)
  have hu_le : ∀ {B : ℝ},
      (∀ θ ∈ Θ, ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ) ≤ B) →
      u ≤ B := fun hB ↦ (div_le_iff₀ ht0).mpr
    ((sum_le_sum hB).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring))
  have hu_ss : u ≤ 4 * s₁r * s₂r := hu_le fun θ hθ ↦ by
    have hθ' := (mem_filter.mp hθ).2
    have hcard := card_gridInter_le_mul_card hns A θ (dyadicLines A a θ) (dyadicLines A b θ.perp)
      (fun _ h ↦ (mem_dyadicLines_iff.mp h).1) (fun _ h ↦ (mem_dyadicLines_iff.mp h).1)
    dsimp only [s₁r, s₂r]; exact_mod_cast hcard.trans (by nlinarith : _ ≤ 4 * s₁ * s₂)
  have hu_sa : u ≤ 4 * s₁r * ar := hu_le fun θ hθ ↦ by
    have hθ' := (mem_filter.mp hθ).2
    have h1 := (card_gridInter_le_sum_left A (dyadicLines A a θ) (dyadicLines A b θ.perp)).trans
      (sum_le_sum fun ℓ hℓ ↦ Nat.le_of_lt (mem_dyadicLines_iff.mp hℓ).2.2)
    rw [sum_const, smul_eq_mul] at h1
    dsimp only [s₁r, ar]; exact_mod_cast h1.trans (by nlinarith : _ ≤ 4 * s₁ * a)
  let L₁ := Θ.biUnion (dyadicLines A a)
  let L₂ := (Θ.image Direction.perp).biUnion (dyadicLines A b)
  have hdisj : ∀ (S : Finset (Direction (ZMod p))) (c : ℕ),
      (S : Set (Direction (ZMod p))).PairwiseDisjoint (dyadicLines A c) :=
    fun _ _ _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
      hne ((mem_dyadicLines_iff.mp h1).1.symm.trans (mem_dyadicLines_iff.mp h2).1)
  have hL₁_lo : t * s₁r ≤ (L₁.card : ℝ) := by
    dsimp only [t, s₁r]; exact_mod_cast (by
      rw [card_biUnion (hdisj Θ a), ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun θ hθ ↦ (mem_filter.mp hθ).2.1 : Θ.card * s₁ ≤ L₁.card)
  have hL₁_hi : (L₁.card : ℝ) ≤ 2 * t * s₁r := by
    dsimp only [t, s₁r]; exact_mod_cast (by
      rw [card_biUnion (hdisj Θ a)]
      exact (sum_le_sum fun θ hθ ↦ (mem_filter.mp hθ).2.2.1.le).trans_eq
        (by rw [sum_const, smul_eq_mul]; ring) : L₁.card ≤ 2 * Θ.card * s₁)
  have hL₂_lo : t * s₂r ≤ (L₂.card : ℝ) := by
    dsimp only [t, s₂r]; exact_mod_cast (by
      rw [card_biUnion (hdisj _ b), sum_image (fun _ _ _ _ h ↦ Direction.perp_injective h),
        ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun θ hθ ↦ (mem_filter.mp hθ).2.2.2.1 : Θ.card * s₂ ≤ L₂.card)
  have hrich : ∀ (S : Finset (Direction (ZMod p))) (c : ℕ),
      ∀ ℓ ∈ S.biUnion (dyadicLines A c), c ≤ (A ∩ lineFinset ℓ).card :=
    fun _ _ _ hℓ ↦ let ⟨_, _, h⟩ := mem_biUnion.mp hℓ; (mem_dyadicLines_iff.mp h).2.1
  have hcs : ∀ {L : Finset (AffineLine (ZMod p))} {c : ℕ} {sr : ℝ}, 2 ≤ c → t * sr ≤ (L.card : ℝ) →
      (∀ ℓ ∈ L, c ≤ (A ∩ lineFinset ℓ).card) → t * sr * (c : ℝ) ^ 2 ≤ 4 * n ^ 2 :=
    fun {L c _} hc hL hrc ↦ by
      have := card_mul_sq_le_two_sq_of_rich A L hc hrc
      have := mul_le_mul_of_nonneg_right hL (sq_nonneg (c : ℝ)); nlinarith
  have hcs₁ := hcs ha_ge2 hL₁_lo (hrich Θ a); have hcs₂ := hcs hb_ge2 hL₂_lo (hrich _ b)
  by_cases hcut : pr ^ 2 < t * n
  · -- Case B: Vinh rich-line bound
    have havg : 2 * n / pr ≤ n ^ (7 / 17 : ℝ) / 2 := by
      have hp_lo := rpow_le_of_le_rpow hn0.le hp0.le (by norm_num)
        (by norm_num : (41 / 34 : ℝ) * (34 / 41 : ℝ) = 1) hAp
      have h4_le : (4 : ℝ) ≤ n ^ (168 / 697 : ℝ) := by
        simpa [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
          h2pow (k := 2) (by norm_num) (by norm_num)
      rw [div_le_div_iff₀ hp0 (by norm_num)]
      exact ((by ring : 2 * n * 2 = 4 * n).trans_le (by gcongr : 4 * n ≤
        n ^ (168 / 697 : ℝ) * n)).trans ((by
          rw [rpow_mul_rpow_eq hn0 (by norm_num : (7 / 17 : ℝ) + 34 / 41 = 865 / 697),
            show n ^ (168 / 697 : ℝ) * n = n ^ (168 / 697 : ℝ) * n ^ (1 : ℝ) by rw [rpow_one],
            rpow_mul_rpow_eq hn0 (by norm_num : (168 / 697 : ℝ) + 1 = 865 / 697)] :
          _ = n ^ (7 / 17 : ℝ) * n ^ (34 / 41 : ℝ)).trans_le (by gcongr))
    have hv : ∀ {L : Finset (AffineLine (ZMod p))} {c : ℕ} {sr : ℝ},
        n ^ (7 / 17 : ℝ) / 2 ≤ (c : ℝ) → t * sr ≤ (L.card : ℝ) →
        (∀ ℓ ∈ L, c ≤ (A ∩ lineFinset ℓ).card) → t * sr * (c : ℝ) ^ 2 ≤ 4 * pr * n :=
      fun {L c sr} hc_lo hL_lo hrc ↦ by
        have hc0 : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le (by positivity) hc_lo
        have h := card_richLines_le_vinh A L hc0
          (by simpa [ZMod.card, n, pr] using havg.trans hc_lo)
          (fun ℓ hℓ ↦ Nat.cast_le.mpr (hrc ℓ hℓ))
        simp only [ZMod.card] at h; rw [le_div_iff₀ (sq_pos_of_pos hc0)] at h
        exact (mul_le_mul_of_nonneg_right hL_lo (sq_nonneg _)).trans h
    exact (alg_case_vinh hn1 hp0 ht0 hs₂0 hu0 ha_lo hb_lo hu_ss hcut
      (hv ha_lo hL₁_lo (hrich Θ a)) (hv hb_lo hL₂_lo (hrich _ b))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hn0.le _))
  · push Not at hcut -- Case A: Lund–Pham–Vinh on L₁
    have hdir_le : ((L₁.image AffineLine.direction).card : ℝ) ≤ t := by
      dsimp only [t]; exact_mod_cast card_le_card (fun θ hθ ↦ by
        rcases mem_image.mp hθ with ⟨ℓ, hℓ, rfl⟩; rcases mem_biUnion.mp hℓ with ⟨_, hθ', hℓ'⟩
        rwa [(mem_dyadicLines_iff.mp hℓ').1])
    have hinc_lo : t * s₁r * ar ≤ (pointLineIncidences A L₁ : ℝ) :=
      (mul_le_mul_of_nonneg_right hL₁_lo ha0.le).trans (by
        rw [pointLineIncidences_def, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun ℓ hℓ ↦ by dsimp only [ar]; exact_mod_cast hrich Θ a ℓ hℓ)
    have ha_ge_4C : 4 * P.C_lpv ≤ ar := by
      have h2 := rpow_le_rpow (by positivity) ((le_max_right _ _).trans hN₀)
        (by norm_num : (0 : ℝ) ≤ 7 / 17)
      rw [← rpow_mul (by positivity), show (17 / 7 : ℝ) * (7 / 17 : ℝ) = 1 by norm_num,
        rpow_one] at h2
      linarith [(le_max_right _ _).trans h2]
    have h4case := lpv_four_way P.hC_lpv ht0 hs₁0 hn0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hdir_le hL₁_hi ha_ge_4C (hinc_lo.trans (P.hLPV p A L₁
        ((mul_le_mul_of_nonneg_right hdir_le hn0.le).trans (by linarith))))
    have hM : ∀ {c : ℝ}, c ≤ P.classConst → t * u * ar * br ≤ c * n ^ (41 / 17 : ℝ) →
        t * u * ar * br ≤ P.classConst * n ^ (41 / 17 : ℝ) :=
      fun hc h ↦ h.trans (mul_le_mul_of_nonneg_right hc (rpow_nonneg hn0.le _))
    let R : ∀ {x y z : ℝ}, x ≤ z → x ≤ max y z := fun h ↦ le_max_of_le_right h
    rcases h4case with hL1a_raw | hL1b | hL1c | hL1d
    · have hL1a := alg_L1a_pow9 hn0 ht0 hs₁0 ha0 hL1a_raw -- Branch L1a: grid Stevens–de Zeeuw
      have hgrid_cut := alg_grid_cutoff hn1 hp0 ht0 hs₁0 hK₁ ha_lo hAp hL1a
      have hsum_inc : ∑ θ ∈ Θ, (pointLineIncidences (gridInter A (dyadicLines A a θ)
          (dyadicLines A b θ.perp)) L₁ : ℝ) ≤
          4 * P.C_sdz * t * (t ^ (3 / 4 : ℝ) * s₁r ^ (3 / 2 : ℝ) * s₂r ^ (1 / 2 : ℝ) +
            s₁r * s₂r + t * s₁r) :=
        (sum_le_sum fun θ hθ ↦ by
          have hθ' := (mem_filter.mp hθ).2
          have h1c : ((dyadicLines A a θ).card : ℝ) ≤ 2 * s₁r := by
            dsimp only [s₁r]; exact_mod_cast hθ'.2.1.le
          have h2c : ((dyadicLines A b θ.perp).card : ℝ) ≤ 2 * s₂r := by
            dsimp only [s₂r]; exact_mod_cast hθ'.2.2.2.le
          have hcut_θ : ((dyadicLines A a θ).card : ℝ) * (L₁.card : ℝ) ≤
              (4 * (512 * K₁ ^ 9) ^ (1 / 2 : ℝ)) * pr ^ 2 :=
            ((mul_le_mul h1c hL₁_hi (Nat.cast_nonneg _)
              (mul_nonneg (by norm_num) hs₁0.le)).trans_eq (by ring)).trans hgrid_cut
          exact (pointLineIncidences_gridInter_le_of_sdz hns P.hC_sdz.le (P.hSdZ p) θ A
            (dyadicLines A a θ) (dyadicLines A b θ.perp) L₁
            (fun _ h ↦ (mem_dyadicLines_iff.mp h).1) (fun _ h ↦ (mem_dyadicLines_iff.mp h).1)
            hcut_θ).trans (sdz_term_bound P.hC_sdz ht0 hs₁0 hs₂0 (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1c h2c hL₁_hi)).trans_eq
          (by rw [sum_const, nsmul_eq_mul]; ring)
      have hcsU : t * u ^ 2 ≤ 4 * P.C_sdz * n *
          (t ^ (3 / 4 : ℝ) * s₁r ^ (3 / 2 : ℝ) * s₂r ^ (1 / 2 : ℝ) + s₁r * s₂r + t * s₁r) := by
        have hsq := sq_sum_gridInter_le_card_mul_sum_incidences A Θ (dyadicLines A a)
          (fun θ ↦ dyadicLines A b θ.perp) (fun _ _ _ h ↦ (mem_dyadicLines_iff.mp h).1)
        rw [show ((∑ θ ∈ Θ, (gridInter A (dyadicLines A a θ)
            (dyadicLines A b θ.perp)).card : ℕ) : ℝ) = t * u by
          rw [Nat.cast_sum]; exact (mul_div_cancel₀ U ht0.ne').symm] at hsq
        exact le_of_mul_le_mul_left ((by ring : t * (t * u ^ 2) = (t * u) ^ 2).trans_le
          ((hsq.trans (mul_le_mul_of_nonneg_left hsum_inc hn0.le)).trans_eq (by ring))) ht0
      have h3case :
          t * u ^ 2 ≤ K₂ * n * (t ^ (3 / 4 : ℝ) * s₁r ^ (3 / 2 : ℝ) * s₂r ^ (1 / 2 : ℝ)) ∨
          t * u ^ 2 ≤ K₂ * n * (s₁r * s₂r) ∨ t * u ^ 2 ≤ K₂ * n * (t * s₁r) := by
        by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3⟩
        dsimp only [K₂] at h1 h2 h3; linarith
      rcases h3case with hg1 | hg2 | hg3
      · exact hM (R (R (R (R (le_max_left _ _)))))
          (alg_branch_g1 hn1 ht0 hs₁0 hs₂0 ha0 hb0 hu0 hK₁ hK₂ hs12r hu_sa hcs₁ hcs₂ hL1a hg1)
      · exact hM (R (R (R (R (R (le_max_left _ _))))))
          (alg_branch_g2 hn1 ht0 hs₁0 hs₂0 ha0 hb0 hu0 hK₁ hK₂ hs12r hs₂b_le hb_hi hcs₂ hL1a hg2)
      · exact hM (R (R (R (R (R (le_max_right _ _))))))
          (alg_branch_g3 hn1 ht0 hs₁0 hs₂0 ha0 hb0 hu0 hK₂ hs12r hu_ss hcs₁ hcs₂ hg3)
    · exact hM (R (le_max_left _ _))
        (alg_branch_L1b hn1 ht0 hs₁0 hs₂0 hu0 hK₁ ha_lo hb_lo hu_ss hcs₂ hL1b)
    · exact hM (R (R (le_max_left _ _)))
        (alg_branch_L1c hn1 ht0 hs₁0 hK₁ ha_lo hb_hi hu_sa hb0 hL1c)
    · exact hM (R (R (R (le_max_left _ _))))
        (alg_branch_L1d hn1 ht0 hs₂0 ha0 hb0 hK₁ hu_ss hs₂b_le hL1d)

private lemma sum_card_gridInter_le (P : IncidencePack) {p : ℕ} [Fact p.Prime]
    (hns : ¬ IsSquare (-1 : ZMod p)) (A : Finset (ZMod p × ZMod p))
    (hN₀ : P.minCard ≤ (A.card : ℝ)) (hAp : (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ))
    {a b : ℕ} (ha_lo : (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ))
    (hb_lo : (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (b : ℝ))
    (hb_hi : (b : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ)) :
    (∑ θ : Direction (ZMod p),
        ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
      (a : ℝ) * (b : ℝ) ≤
      P.classConst * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) ^ 2 * (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  have hn0 : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hN₀)
  have ha_pos : 0 < a := by exact_mod_cast (lt_of_lt_of_le (by positivity) ha_lo : (0 : ℝ) < a)
  have hb_pos : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity) hb_lo : (0 : ℝ) < b)
  let idx := Finset.range (Nat.log 2 A.card + 1)
  let Θij : ℕ × ℕ → Finset (Direction (ZMod p)) := fun ij ↦
    Finset.univ.filter fun θ ↦
      2 ^ ij.1 ≤ (dyadicLines A a θ).card ∧ (dyadicLines A a θ).card < 2 * 2 ^ ij.1 ∧
      2 ^ ij.2 ≤ (dyadicLines A b θ.perp).card ∧ (dyadicLines A b θ.perp).card < 2 * 2 ^ ij.2
  let act := Finset.univ.filter fun θ : Direction (ZMod p) ↦
    0 < (dyadicLines A a θ).card ∧ 0 < (dyadicLines A b θ.perp).card
  have hsum_le : ∑ θ : Direction (ZMod p),
      ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ) ≤
      ∑ ij ∈ idx ×ˢ idx, ∑ θ ∈ Θij ij,
        ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ) := by
    have hsum_act : ∑ θ : Direction (ZMod p),
        (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card =
        ∑ θ ∈ act, (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card := by
      symm; refine sum_subset (subset_univ act) fun θ _ hnot ↦ ?_
      simp only [act, mem_filter, mem_univ, true_and, not_and_or, not_lt, Nat.le_zero] at hnot
      rcases hnot with h0 | h0 <;> (rw [card_eq_zero.mp h0]; simp [gridInter])
    have hact_sub : act ⊆ (idx ×ˢ idx).biUnion Θij := fun θ hθ ↦ by
      rcases (mem_filter.mp hθ).2 with ⟨h1pos, h2pos⟩
      obtain ⟨h1m, h1l, h1u⟩ := mem_dyadic_log (N := A.card) h1pos
        (by have := card_dyadicLines_mul_le A a θ; nlinarith)
      obtain ⟨h2m, h2l, h2u⟩ := mem_dyadic_log (N := A.card) h2pos
        (by have := card_dyadicLines_mul_le A b θ.perp; nlinarith)
      exact mem_biUnion.mpr ⟨(_, _), mem_product.mpr ⟨h1m, h2m⟩,
        mem_filter.mpr ⟨mem_univ _, h1l, h1u, h2l, h2u⟩⟩
    have hbi : ∀ S : Finset (ℕ × ℕ),
        ∑ θ ∈ S.biUnion Θij, (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card ≤
          ∑ ij ∈ S, ∑ θ ∈ Θij ij,
            (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card := fun S ↦ by
      induction S using Finset.induction_on with | empty => simp | insert k s hk ih =>
        rw [biUnion_insert, sum_insert hk]
        have := sum_union_inter (s₁ := Θij k) (s₂ := s.biUnion Θij)
          (f := fun θ ↦ (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card); omega
    exact_mod_cast hsum_act.le.trans ((sum_le_sum_of_subset hact_sub).trans (hbi (idx ×ˢ idx)))
  have hterm_le : ∀ ij ∈ idx ×ˢ idx,
      (∑ θ ∈ Θij ij, ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
        (a : ℝ) * (b : ℝ) ≤ P.classConst * (A.card : ℝ) ^ (41 / 17 : ℝ) := fun ⟨i, j⟩ _ ↦ by
    rcases le_total i j with hij | hji
    · exact sum_card_gridInter_class_le P hns A hN₀ hAp Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by norm_num) hij) ha_lo hb_lo hb_hi
    · have hswap := sum_card_gridInter_class_le P hns A hN₀ hAp (a := b) (b := a)
        (s₁ := 2 ^ j) (s₂ := 2 ^ i) Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) hji)
        hb_lo ha_lo ha_hi
      have hsum_eq : ∑ θ ∈ Θij (i, j),
          ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ) =
          ∑ θ ∈ Finset.univ.filter (fun θ : Direction (ZMod p) ↦
            2 ^ j ≤ (dyadicLines A b θ).card ∧ (dyadicLines A b θ).card < 2 * 2 ^ j ∧
            2 ^ i ≤ (dyadicLines A a θ.perp).card ∧ (dyadicLines A a θ.perp).card < 2 * 2 ^ i),
            ((gridInter A (dyadicLines A b θ) (dyadicLines A a θ.perp)).card : ℝ) :=
        sum_bij (fun θ _ ↦ θ.perp)
          (fun θ hθ ↦ let h := (mem_filter.mp hθ).2; mem_filter.mpr
            ⟨mem_univ _, h.2.2.1, h.2.2.2, by simpa using h.1, by simpa using h.2.1⟩)
          (fun _ _ _ _ h ↦ Direction.perp_injective h)
          (fun θ hθ ↦ let h := (mem_filter.mp hθ).2; ⟨θ.perp, mem_filter.mpr
            ⟨mem_univ _, h.2.2.1, h.2.2.2, by simpa using h.1, by simpa using h.2.1⟩,
            Direction.perp_perp θ⟩)
          (fun θ _ ↦ by rw [Direction.perp_perp, gridInter_comm])
      rw [hsum_eq, show (∑ θ ∈ _, _) * (a : ℝ) * (b : ℝ) = (∑ θ ∈ _, _) * (b : ℝ) * (a : ℝ) by ring]
      exact hswap
  exact ((by gcongr : _ ≤ (∑ ij ∈ idx ×ˢ idx, ∑ θ ∈ Θij ij,
      ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
        (a : ℝ) * (b : ℝ)).trans_eq (by rw [sum_mul, sum_mul])).trans
    ((sum_le_sum hterm_le).trans_eq
      (by rw [sum_const, nsmul_eq_mul, card_product, card_range, Nat.cast_mul, ← sq]; ring))

end DyadicGrid

/-! ### 4. Rectangle decomposition and prime-field `41 / 17` and `99 / 41` bounds -/

section RectangleDecomposition

private abbrev Quad (F : Type*) := (F × F) × (F × F) × (F × F) × (F × F)

private def rectRot {F : Type*} (q : Quad F) : Quad F := (q.2.1, q.2.2.1, q.2.2.2, q.1)

private lemma isRectangle_rectRot {F : Type*} [Ring F] (q : Quad F) :
    IsRectangle (rectRot q) ↔ IsRectangle q := by
  rcases q with ⟨x₀, x₁, x₂, x₃⟩; simp only [rectRot, isRectangle_iff]; tauto

private def nondegRects {F : Type*} [Ring F] [DecidableEq F] (A : Finset (F × F)) :
    Finset (Quad F) := (rectangleFinset A).filter fun q ↦ q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1

private lemma nondegRects_props {F : Type*} [Field F] [DecidableEq F] (hns : ¬ IsSquare (-1 : F))
    {A : Finset (F × F)} {q : Quad F} (hq : q ∈ nondegRects A) :
    q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧ IsRectangle q ∧
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧ q.2.2.2 ≠ q.1 ∧
      q.2.2.2 = q.1 + q.2.2.1 - q.2.1 := by
  rcases mem_filter.mp hq with ⟨hrect, h01, h12⟩
  rcases mem_rectangleFinset_iff.mp hrect with ⟨h0, h1, h2, h3, hr⟩
  have hq3 := eq_add_sub_of_isRectangle hns hr h01 h12
  exact ⟨h0, h1, h2, h3, hr, h01, h12,
    fun h ↦ h01 (sub_eq_zero.mp (by rw [← sub_self q.2.2.1]; nth_rw 2 [h]; rw [hq3]; abel)).symm,
    fun h ↦ h12 (sub_eq_zero.mp (by rw [← sub_self q.2.2.2]; nth_rw 2 [h]; rw [hq3]; abel)).symm,
    hq3⟩

private lemma nondegRects_eq_of_three {F : Type*} [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) {A : Finset (F × F)} {q r : Quad F}
    (hq : q ∈ nondegRects A) (hr : r ∈ nondegRects A)
    (h0 : q.1 = r.1) (h1 : q.2.1 = r.2.1) (h2 : q.2.2.1 = r.2.2.1) : q = r := by
  have hq3 := (nondegRects_props hns hq).2.2.2.2.2.2.2.2.2
  have hr3 := (nondegRects_props hns hr).2.2.2.2.2.2.2.2.2
  rcases q with ⟨q0, q1, q2, q3⟩; rcases r with ⟨r0, r1, r2, r3⟩
  simp only at h0 h1 h2 hq3 hr3; subst h0; subst h1; subst h2; rw [hq3, hr3]

private lemma rectRot_mem_nondegRects {F : Type*} [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) {A : Finset (F × F)} {q : Quad F} (hq : q ∈ nondegRects A) :
    rectRot q ∈ nondegRects A := by
  rcases nondegRects_props hns hq with ⟨h0, h1, h2, h3, hr, _, h12, h23, _, _⟩
  exact mem_filter.mpr ⟨mem_rectangleFinset_iff.mpr
    ⟨h1, h2, h3, h0, (isRectangle_rectRot q).mpr hr⟩, h12, h23⟩

private lemma rectRot_injective {F : Type*} : Function.Injective (rectRot (F := F)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma lineThrough_side2_eq_perpLineAt {F : Type*} [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) {A : Finset (F × F)} {q : Quad F} (hq : q ∈ nondegRects A) :
    lineThrough q.2.1 q.2.2.1 = perpLineAt q.1 q.2.1 := by
  rcases nondegRects_props hns hq with ⟨_, _, _, _, hr, h01, h12, _, _, _⟩
  exact (eq_lineThrough_of_mem h12 (self_mem_perpLineAt_mem q.1 q.2.1)
    ((mem_perpLineAt_mem_iff h01).mpr (by
      rw [show q.1 - q.2.1 = -(q.2.1 - q.1) by abel, dotProd2_neg_left, neg_eq_zero]
      exact hr.1))).symm

private def sideRich {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (x y : F × F) : ℕ := (A ∩ lineFinset (lineThrough x y)).card

private lemma card_corner_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) (j₁ j₂ : ℕ) (θ : Direction F)
    (R : Finset (Quad F))
    (hR : ∀ q ∈ R, q ∈ nondegRects A ∧ dirOfDiff q.1 q.2.1 = θ ∧
      j₁ ≤ sideRich A q.1 q.2.1 ∧ sideRich A q.1 q.2.1 < 2 * j₁ ∧
      j₂ ≤ sideRich A q.2.1 q.2.2.1 ∧ sideRich A q.2.1 q.2.2.1 < 2 * j₂) :
    R.card ≤ 4 * (gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)).card * j₁ * j₂ := by
  let G := gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)
  let target : Finset (Σ _ : F × F, (F × F) × (F × F)) :=
    G.sigma fun x₁ ↦ (A ∩ lineFinset (lineAtDir x₁ θ)) ×ˢ (A ∩ lineFinset (lineAtDir x₁ θ.perp))
  have htarget : target.card ≤ 4 * G.card * j₁ * j₂ := by
    rw [card_sigma]
    refine (sum_le_sum (g := fun _ ↦ 2 * j₁ * (2 * j₂)) fun x₁ hx₁ ↦ ?_).trans_eq
      (by rw [sum_const, smul_eq_mul]; ring)
    rw [card_product]; rcases (mem_gridInter_iff.mp hx₁).2 with ⟨⟨ℓ₁, hℓ₁, hm₁⟩, ⟨ℓ₂, hℓ₂, hm₂⟩⟩
    have e₁ : lineAtDir x₁ θ = ℓ₁ := by
      rw [← (mem_dyadicLines_iff.mp hℓ₁).1, ← eq_lineAtDir_of_mem hm₁]
    have e₂ : lineAtDir x₁ θ.perp = ℓ₂ := by
      rw [← (mem_dyadicLines_iff.mp hℓ₂).1, ← eq_lineAtDir_of_mem hm₂]
    exact Nat.mul_le_mul (e₁ ▸ (mem_dyadicLines_iff.mp hℓ₁).2.2.le)
      (e₂ ▸ (mem_dyadicLines_iff.mp hℓ₂).2.2.le)
  refine (card_le_card_of_injOn (fun q ↦ (⟨q.2.1, (q.1, q.2.2.1)⟩ :
      Σ _ : F × F, (F × F) × (F × F))) ?_ ?_).trans htarget
  · intro q hq; rcases hR q hq with ⟨hnd, hθ, hj1l, hj1u, hj2l, hj2u⟩
    rcases nondegRects_props hns hnd with ⟨h0, h1, h2, _, _, h01, _, _, _, _⟩
    have hd2 : dirOfDiff q.2.1 q.2.2.1 = θ.perp := by
      rw [← direction_lineThrough, lineThrough_side2_eq_perpLineAt hns hnd,
        direction_perpLineAt h01, hθ]
    have e₁ : lineAtDir q.2.1 θ = lineThrough q.1 q.2.1 := by
      rw [← hθ, ← direction_lineThrough, ← eq_lineAtDir_of_mem (right_mem_lineThrough q.1 q.2.1)]
    have e₂ : lineAtDir q.2.1 θ.perp = lineThrough q.2.1 q.2.2.1 := by
      rw [← hd2, ← direction_lineThrough, ← eq_lineAtDir_of_mem (left_mem_lineThrough _ _)]
    exact mem_coe.mpr (mem_sigma.mpr ⟨mem_gridInter_iff.mpr ⟨h1,
      ⟨lineThrough q.1 q.2.1, mem_dyadicLines_iff.mpr ⟨by rw [direction_lineThrough, hθ],
        hj1l, hj1u⟩, right_mem_lineThrough _ _⟩,
      ⟨lineThrough q.2.1 q.2.2.1, mem_dyadicLines_iff.mpr ⟨by rw [direction_lineThrough, hd2],
        hj2l, hj2u⟩, left_mem_lineThrough _ _⟩⟩, mem_product.mpr
      ⟨mem_inter.mpr ⟨h0, mem_lineFinset_iff.mpr (e₁ ▸ left_mem_lineThrough _ _)⟩,
       mem_inter.mpr ⟨h2, mem_lineFinset_iff.mpr (e₂ ▸ right_mem_lineThrough _ _)⟩⟩⟩)
  · intro q hq r hr heq
    have hp : (q.1, q.2.2.1) = (r.1, r.2.2.1) := eq_of_heq (Sigma.mk.inj heq).2
    exact nondegRects_eq_of_three hns (hR q hq).1 (hR r hr).1
      (Prod.mk.inj hp).1 (congrArg Sigma.fst heq) (Prod.mk.inj hp).2

private lemma card_highRich_side1_le {C_rich : ℝ} (hC_rich : 0 < C_rich)
    (hRich : ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (L : Finset (AffineLine (ZMod p))) (k : ℕ), 2 ≤ k →
      (∀ ℓ ∈ L, k ≤ (P ∩ lineFinset ℓ).card) →
      (L.card : ℝ) ≤ C_rich * ((P.card : ℝ) ^ (11 / 4 : ℝ) * (k : ℝ) ^ (-15 / 4 : ℝ) +
        (P.card : ℝ) * (k : ℝ) ^ (-1 : ℝ) +
        (P.card : ℝ) ^ (13 / 2 : ℝ) * (p : ℝ) ^ (-15 / 2 : ℝ)))
    {p : ℕ} [Fact p.Prime] (hns : ¬ IsSquare (-1 : ZMod p)) (A : Finset (ZMod p × ZMod p))
    (h16 : (16 : ℝ) ≤ (A.card : ℝ)) (hAp : (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ)) :
    (((nondegRects A).filter fun q ↦ (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ (sideRich A q.1 q.2.1 : ℝ)).card :
      ℝ) ≤ 20 * C_rich * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) * (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  set n : ℝ := (A.card : ℝ); set pr : ℝ := (p : ℝ)
  have hn1 : 1 ≤ n := (by linarith); have hn0 : 0 < n := (by linarith)
  have hp0 : 0 < pr := by dsimp only [pr]; exact_mod_cast (Fact.out : p.Prime).pos
  let S := (nondegRects A).filter fun q ↦ n ^ (1 / 2 : ℝ) ≤ (sideRich A q.1 q.2.1 : ℝ)
  let fib : ℕ → Finset (Quad (ZMod p)) := fun m ↦
    S.filter fun q ↦ 2 ^ m ≤ sideRich A q.1 q.2.1 ∧ sideRich A q.1 q.2.1 < 2 * 2 ^ m
  have hSsub : S ⊆ (Finset.range (Nat.log 2 A.card + 1)).biUnion fib := fun q hq ↦ by
    obtain ⟨hm, hl, hu⟩ := mem_dyadic_log
      (by exact_mod_cast lt_of_lt_of_le (rpow_pos_of_pos hn0 _) (mem_filter.mp hq).2)
      (card_le_card inter_subset_left)
    exact mem_biUnion.mpr ⟨_, hm, mem_filter.mpr ⟨hq, hl, hu⟩⟩
  have hfib_le : ∀ m ∈ Finset.range (Nat.log 2 A.card + 1),
      ((fib m).card : ℝ) ≤ 20 * C_rich * n ^ (41 / 17 : ℝ) := fun m _ ↦ by
    by_cases hempty : (fib m).card = 0
    · rw [hempty, Nat.cast_zero]; positivity
    obtain ⟨q₀, hq₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hempty)
    set k : ℕ := 2 ^ m; set kr : ℝ := (k : ℝ)
    have hkr_lo : n ^ (1 / 2 : ℝ) / 2 ≤ kr := by
      have h2 : (sideRich A q₀.1 q₀.2.1 : ℝ) ≤ 2 * kr := by
        dsimp only [kr, k]; exact_mod_cast (mem_filter.mp hq₀).2.2.le
      linarith [(mem_filter.mp (mem_filter.mp hq₀).1).2]
    have hk_ge2 : 2 ≤ k := by
      have h4 : (4 : ℝ) ≤ n ^ (1 / 2 : ℝ) :=
        (Real.le_sqrt_of_sq_le (by linarith)).trans_eq (Real.sqrt_eq_rpow n)
      exact_mod_cast (by linarith : (2 : ℝ) ≤ (k : ℝ))
    have hk0 : 0 < kr := by dsimp only [kr]; exact_mod_cast (by omega : 0 < k)
    let L_k := Finset.univ.filter fun ℓ : AffineLine (ZMod p) ↦
      k ≤ (A ∩ lineFinset ℓ).card ∧ (A ∩ lineFinset ℓ).card < 2 * k
    have hcard_fib : (fib m).card ≤ L_k.card * (2 * k * A.card) := by
      have htarget : (L_k.sigma fun ℓ ↦ (A ∩ lineFinset ℓ) ×ˢ A).card ≤
          L_k.card * (2 * k * A.card) := by
        rw [card_sigma, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun ℓ hℓ ↦ by
          rw [card_product]; exact Nat.mul_le_mul_right _ (mem_filter.mp hℓ).2.2.le
      refine (card_le_card_of_injOn (fun q ↦ (⟨lineThrough q.1 q.2.1, (q.1, q.2.2.1)⟩ :
          Σ _ : AffineLine (ZMod p), (ZMod p × ZMod p) × (ZMod p × ZMod p))) ?_ ?_).trans htarget
      · intro q hq; rcases nondegRects_props hns (mem_filter.mp (mem_filter.mp hq).1).1 with
          ⟨h0, _, h2, _, _, _, _, _, _, _⟩
        have hb := (mem_filter.mp hq).2
        exact mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hb.1, hb.2⟩,
          mem_product.mpr ⟨mem_inter.mpr ⟨h0, mem_lineFinset_iff.mpr (left_mem_lineThrough _ _)⟩,
            h2⟩⟩)
      · intro q hq r hr heq
        have hqnd := (mem_filter.mp (mem_filter.mp hq).1).1
        have hrnd := (mem_filter.mp (mem_filter.mp hr).1).1
        rcases nondegRects_props hns hqnd with ⟨_, _, _, _, hqr, hq01, _, _, _, _⟩
        rcases nondegRects_props hns hrnd with ⟨_, _, _, _, hrr, hr01, _, _, _, _⟩
        have hp : (q.1, q.2.2.1) = (r.1, r.2.2.1) := eq_of_heq (Sigma.mk.inj heq).2
        have ⟨h0eq, h2eq⟩ := Prod.mk.inj hp
        have hℓeq : lineThrough q.1 q.2.1 = lineThrough r.1 r.2.1 := congrArg Sigma.fst heq
        have hperp_eq : perpLineAt q.1 q.2.1 = perpLineAt r.1 r.2.1 := by
          rw [eq_lineAtDir_of_mem (mem_lineFinset_iff.mp (hqr.1.mem_perpLineAt hq01)),
            eq_lineAtDir_of_mem (mem_lineFinset_iff.mp (hrr.1.mem_perpLineAt hr01)),
            h2eq, direction_perpLineAt hq01, direction_perpLineAt hr01,
            ← direction_lineThrough, ← direction_lineThrough, hℓeq]
        exact nondegRects_eq_of_three hns hqnd hrnd h0eq
          (perpLineAt_injOn_of_not_isSquare_neg_one hns q.1 (Ne.symm hq01)
            (h0eq ▸ Ne.symm hr01) (h0eq ▸ hperp_eq)) h2eq
    have hL_bound := hRich p A L_k k hk_ge2 (fun ℓ hℓ ↦ (mem_filter.mp hℓ).2.1)
    have hkp : kr ≤ pr := by
      dsimp only [kr, pr]; exact_mod_cast (mem_filter.mp hq₀).2.1.trans
        ((card_le_card inter_subset_right).trans_eq (by rw [card_lineFinset, ZMod.card]))
    have h1 : n ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) * (2 * kr * n) ≤ 16 * n ^ (41 / 17 : ℝ) := by
      have hk_neg : kr ^ (-11 / 4 : ℝ) ≤ 8 * n ^ (-11 / 8 : ℝ) := by
        have h1' := rpow_le_rpow_of_nonpos (by positivity) hkr_lo (by norm_num : (-11 / 4 : ℝ) ≤ 0)
        rw [div_rpow (by positivity) (by norm_num), ← rpow_mul hn0.le,
          show (1 / 2 : ℝ) * (-11 / 4 : ℝ) = -11 / 8 by norm_num,
          show (-11 / 4 : ℝ) = -(11 / 4 : ℝ) by norm_num, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul] at h1'
        have h2pow : (2 : ℝ) ^ (11 / 4 : ℝ) ≤ 8 :=
          (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (11 / 4 : ℝ) ≤ (3 : ℕ))).trans_eq (by rw [rpow_natCast]; norm_num)
        rw [show (-11 / 4 : ℝ) = -(11 / 4 : ℝ) by norm_num]
        exact h1'.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2pow (by positivity))
      exact ((by
          rw [show n ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) * (2 * kr * n) =
            2 * ((n ^ (11 / 4 : ℝ) * n ^ (1 : ℝ)) * (kr ^ (-15 / 4 : ℝ) * kr ^ (1 : ℝ))) by
            rw [rpow_one, rpow_one]; ring,
            rpow_mul_rpow_eq hn0 (by norm_num : (11 / 4 : ℝ) + 1 = 15 / 4),
            rpow_mul_rpow_eq hk0 (by norm_num : (-15 / 4 : ℝ) + 1 = -11 / 4)] :
          _ = 2 * (n ^ (15 / 4 : ℝ) * kr ^ (-11 / 4 : ℝ))).trans_le
        ((by gcongr : _ ≤ 2 * (n ^ (15 / 4 : ℝ) * (8 * n ^ (-11 / 8 : ℝ)))).trans_eq
          ((by ring : _ = 16 * (n ^ (15 / 4 : ℝ) * n ^ (-11 / 8 : ℝ))).trans (by
            rw [rpow_mul_rpow_eq hn0 (by norm_num : (15 / 4 : ℝ) + -11 / 8 = 19 / 8)])))).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
    have h2 : n * kr ^ (-1 : ℝ) * (2 * kr * n) ≤ 2 * n ^ (41 / 17 : ℝ) :=
      (by rw [show n * kr ^ (-1 : ℝ) * (2 * kr * n) = 2 * n ^ 2 * (kr ^ (-1 : ℝ) * kr) by ring,
        rpow_neg_one, inv_mul_cancel₀ hk0.ne', mul_one, rpow_two] : _ = 2 * n ^ (2 : ℝ)).trans_le
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
    have h3 : n ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) * (2 * kr * n) ≤ 2 * n ^ (41 / 17 : ℝ) := by
      have hp_lo := rpow_le_of_le_rpow hn0.le hp0.le (by norm_num)
        (by norm_num : (41 / 34 : ℝ) * (34 / 41 : ℝ) = 1) hAp
      have hp_neg : pr ^ (-13 / 2 : ℝ) ≤ n ^ (-221 / 41 : ℝ) := by
        have h := rpow_le_rpow_of_nonpos (by positivity) hp_lo (by norm_num : (-13 / 2 : ℝ) ≤ 0)
        rwa [← rpow_mul hn0.le, show (34 / 41 : ℝ) * (-13 / 2 : ℝ) = -221 / 41 by norm_num] at h
      exact (((by gcongr : _ ≤ n ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) * (2 * pr * n)).trans_eq
          ((by rw [rpow_one, rpow_one]; ring :
              _ = 2 * ((n ^ (13 / 2 : ℝ) * n ^ (1 : ℝ)) *
                (pr ^ (-15 / 2 : ℝ) * pr ^ (1 : ℝ)))).trans (by
            rw [rpow_mul_rpow_eq hn0 (by norm_num : (13 / 2 : ℝ) + 1 = 15 / 2),
              rpow_mul_rpow_eq hp0 (by norm_num : (-15 / 2 : ℝ) + 1 = -13 / 2)]))).trans
        ((by gcongr : _ ≤ 2 * (n ^ (15 / 2 : ℝ) * n ^ (-221 / 41 : ℝ))).trans_eq
          (by rw [rpow_mul_rpow_eq hn0 (by norm_num : (15 / 2 : ℝ) + -221 / 41 = 173 / 82)]))).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
    exact (by dsimp only [kr, n]; exact_mod_cast hcard_fib :
      ((fib m).card : ℝ) ≤ (L_k.card : ℝ) * (2 * kr * n)).trans
      ((mul_le_mul_of_nonneg_right hL_bound (by positivity)).trans (by nlinarith [hC_rich]))
  exact (by exact_mod_cast (card_le_card hSsub).trans card_biUnion_le :
      (S.card : ℝ) ≤ ∑ m ∈ Finset.range (Nat.log 2 A.card + 1), ((fib m).card : ℝ)).trans
    ((sum_le_sum hfib_le).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]; ring))

private lemma card_lowRich_side2_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) (hA : 1 ≤ A.card) :
    (((nondegRects A).filter fun q ↦
        (sideRich A q.2.1 q.2.2.1 : ℝ) ≤ (A.card : ℝ) ^ (7 / 17 : ℝ)).card : ℝ) ≤
      (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  set n : ℝ := (A.card : ℝ)
  have hn0 : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < A.card)
  let base := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2 ∧
    ((A ∩ lineFinset (perpLineAt p.1 p.2)).card : ℝ) ≤ n ^ (7 / 17 : ℝ)
  have hcard_le : ((nondegRects A).filter fun q ↦
      (sideRich A q.2.1 q.2.2.1 : ℝ) ≤ n ^ (7 / 17 : ℝ)).card ≤
      (base.sigma fun p ↦ A ∩ lineFinset (perpLineAt p.1 p.2)).card := by
    refine card_le_card_of_injOn (fun q ↦ (⟨(q.1, q.2.1), q.2.2.1⟩ :
        Σ _ : (F × F) × (F × F), F × F)) ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hnd, hlow⟩
      rcases nondegRects_props hns hnd with ⟨h0, h1, h2, _, hr, h01, _, _, _, _⟩
      exact mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h0, h1⟩, h01,
        by simpa [sideRich, lineThrough_side2_eq_perpLineAt hns hnd] using hlow⟩,
        mem_inter.mpr ⟨h2, hr.1.mem_perpLineAt h01⟩⟩)
    · intro q hq r hr heq
      have hp := congrArg Sigma.fst heq
      exact nondegRects_eq_of_three hns (mem_filter.mp hq).1 (mem_filter.mp hr).1
        (Prod.mk.inj hp).1 (Prod.mk.inj hp).2 (eq_of_heq (Sigma.mk.inj heq).2)
  refine (Nat.cast_le.mpr hcard_le).trans ?_; rw [card_sigma, Nat.cast_sum]
  have hbase : (base.card : ℝ) ≤ n ^ 2 := by
    dsimp only [n]; exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_product, sq])
  exact ((sum_le_sum fun p hp ↦ (mem_filter.mp hp).2.2).trans_eq
      (by rw [sum_const, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right hbase (by positivity)).trans_eq
      (by rw [← rpow_natCast n 2, rpow_mul_rpow_eq hn0
        (by norm_num : ((2 : ℕ) : ℝ) + 7 / 17 = 41 / 17)]))

private lemma card_mediumRich_nondegRects_le (P : IncidencePack) {p : ℕ} [Fact p.Prime]
    (hns : ¬ IsSquare (-1 : ZMod p)) (A : Finset (ZMod p × ZMod p))
    (hN₀ : P.minCard ≤ (A.card : ℝ)) (hAp : (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ)) :
    (((nondegRects A).filter fun q ↦
        (A.card : ℝ) ^ (7 / 17 : ℝ) < (sideRich A q.1 q.2.1 : ℝ) ∧
        (sideRich A q.1 q.2.1 : ℝ) < (A.card : ℝ) ^ (1 / 2 : ℝ) ∧
        (A.card : ℝ) ^ (7 / 17 : ℝ) < (sideRich A q.2.1 q.2.2.1 : ℝ) ∧
        (sideRich A q.2.1 q.2.2.1 : ℝ) < (A.card : ℝ) ^ (1 / 2 : ℝ)).card : ℝ) ≤
      4 * P.classConst * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) ^ 4 * (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  set n : ℝ := (A.card : ℝ); have hCcl_pos := P.classConst_pos
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hN₀)
  let M := (nondegRects A).filter fun q ↦
    n ^ (7 / 17 : ℝ) < (sideRich A q.1 q.2.1 : ℝ) ∧ (sideRich A q.1 q.2.1 : ℝ) < n ^ (1 / 2 : ℝ) ∧
    n ^ (7 / 17 : ℝ) < (sideRich A q.2.1 q.2.2.1 : ℝ) ∧
      (sideRich A q.2.1 q.2.2.1 : ℝ) < n ^ (1 / 2 : ℝ)
  let idx := Finset.range (Nat.log 2 A.card + 1); let I2 := idx ×ˢ idx
  let fib2 : ℕ × ℕ → Finset (Quad (ZMod p)) := fun m ↦
    M.filter fun q ↦
      2 ^ m.1 ≤ sideRich A q.1 q.2.1 ∧ sideRich A q.1 q.2.1 < 2 * 2 ^ m.1 ∧
      2 ^ m.2 ≤ sideRich A q.2.1 q.2.2.1 ∧ sideRich A q.2.1 q.2.2.1 < 2 * 2 ^ m.2
  have hMsub : M ⊆ I2.biUnion fib2 := fun q hq ↦ by
    have hm := (mem_filter.mp hq).2
    obtain ⟨h1m, h1l, h1u⟩ := mem_dyadic_log
      (by exact_mod_cast lt_trans (rpow_pos_of_pos hn0 _) hm.1) (card_le_card inter_subset_left)
    obtain ⟨h2m, h2l, h2u⟩ := mem_dyadic_log
      (by exact_mod_cast lt_trans (rpow_pos_of_pos hn0 _) hm.2.2.1) (card_le_card inter_subset_left)
    exact mem_biUnion.mpr ⟨(_, _), mem_product.mpr ⟨h1m, h2m⟩,
      mem_filter.mpr ⟨hq, h1l, h1u, h2l, h2u⟩⟩
  have hfib2_le : ∀ m ∈ I2, ((fib2 m).card : ℝ) ≤
      4 * P.classConst * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) ^ 2 * n ^ (41 / 17 : ℝ) := fun m _ ↦ by
    by_cases hempty : (fib2 m).card = 0
    · rw [hempty, Nat.cast_zero]; positivity
    obtain ⟨q₀, hq₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hempty)
    set j₁ := 2 ^ m.1; set j₂ := 2 ^ m.2
    have hjm : ∀ {j r : ℕ}, n ^ (7 / 17 : ℝ) < (r : ℝ) → (r : ℝ) < n ^ (1 / 2 : ℝ) →
        j ≤ r → r < 2 * j → n ^ (7 / 17 : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ n ^ (1 / 2 : ℝ) :=
      fun {j r} hlo hhi hjl hju ↦ ⟨by linarith [show (r : ℝ) ≤ 2 * j by exact_mod_cast hju.le],
        by linarith [Nat.cast_le (α := ℝ).mpr hjl]⟩
    have hm0 := (mem_filter.mp (mem_filter.mp hq₀).1).2; have hb0 := (mem_filter.mp hq₀).2
    obtain ⟨hj1_lo, hj1_hi⟩ := hjm hm0.1 hm0.2.1 hb0.1 hb0.2.1
    obtain ⟨hj2_lo, hj2_hi⟩ := hjm hm0.2.2.1 hm0.2.2.2 hb0.2.2.1 hb0.2.2.2
    have hcard_le : (fib2 m).card ≤ ∑ θ : Direction (ZMod p),
        4 * (gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)).card * j₁ * j₂ := by
      rw [card_eq_sum_card_fiberwise (f := fun q ↦ dirOfDiff q.1 q.2.1)
        (t := Finset.univ) (fun _ _ ↦ mem_univ _)]
      refine sum_le_sum fun θ _ ↦ card_corner_bound hns A j₁ j₂ θ _ fun q hq ↦ ?_
      rcases mem_filter.mp hq with ⟨hqf, hθ⟩; have hfb := (mem_filter.mp hqf).2
      exact ⟨(mem_filter.mp (mem_filter.mp hqf).1).1, hθ, hfb.1, hfb.2.1, hfb.2.2.1, hfb.2.2.2⟩
    have hR : ((fib2 m).card : ℝ) ≤ 4 * ((∑ θ : Direction (ZMod p),
        ((gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)).card : ℝ)) *
          (j₁ : ℝ) * (j₂ : ℝ)) :=
      (by exact_mod_cast hcard_le : ((fib2 m).card : ℝ) ≤ ∑ θ : Direction (ZMod p),
        4 * ((gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)).card : ℝ) *
          (j₁ : ℝ) * (j₂ : ℝ)).trans_eq (by simp only [← mul_sum, ← sum_mul]; ring)
    linarith [sum_card_gridInter_le P hns A hN₀ hAp hj1_lo hj1_hi hj2_lo hj2_hi]
  exact (by exact_mod_cast (card_le_card hMsub).trans card_biUnion_le :
      (M.card : ℝ) ≤ ∑ m ∈ I2, ((fib2 m).card : ℝ)).trans
    ((sum_le_sum hfib2_le).trans_eq
      (by rw [sum_const, nsmul_eq_mul, card_product, card_range]; push_cast; ring))

private lemma natLog_add_one_le_rpow {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (1 / (δ * Real.log 2) + 1) * (n : ℝ) ^ δ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hlog_rpow : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    rw [← Real.log_rpow hn0]; linarith [Real.log_le_sub_one_of_pos (rpow_pos_of_pos hn0 δ)]
  have hlogn : (Nat.log 2 n : ℝ) ≤ 1 / (δ * Real.log 2) * (n : ℝ) ^ δ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos hδ hlog2),
      show (Nat.log 2 n : ℝ) * (δ * Real.log 2) = δ * ((Nat.log 2 n : ℝ) * Real.log 2) by ring]
    exact (mul_le_mul_of_nonneg_left hlog_le hδ.le).trans hlog_rpow
  push_cast; linarith [Real.one_le_rpow hn1 hδ.le]

/-- **Prime-field planar rectangle bound (`41 / 17` exponent)**: for every `ε > 0`, there exists a
constant `C > 0` depending only on `ε` such that for every prime `p` with `-1` not a square in
`ZMod p` and every finite point set `A ⊆ (ZMod p) × (ZMod p)` satisfying `|A| ≤ p ^ (41 / 34)`,
the number of ordered rectangles with vertices in `A` obeys `R(A) ≤ C * |A| ^ (41 / 17 + ε)`. -/
theorem exists_const_rectangleCount_le_rpow_41_17 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ IsSquare (-1 : ZMod p) →
        ∀ A : Finset (ZMod p × ZMod p),
          (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ) →
            (rectangleCount A : ℝ) ≤ C * (A.card : ℝ) ^ (41 / 17 + ε) := by
  obtain ⟨C_lpv, hC_lpv, hLPV⟩ :=
    exists_const_pointLineIncidences_le_lundPhamVinh (C₀ := 1) zero_le_one
  obtain ⟨C_sdz, hC_sdz, hSdZ⟩ :=
    exists_const_pointLineIncidences_product_le_zmod_symm
      (C₀ := 4 * (512 * (16 * C_lpv) ^ 9) ^ (1 / 2 : ℝ)) (by positivity)
  obtain ⟨C_rich, hC_rich, hRich⟩ := exists_const_card_richLines_le_stevensDeZeeuw
  let P : IncidencePack := ⟨C_lpv, C_sdz, hC_lpv, hC_sdz, hLPV, hSdZ⟩
  let C_log : ℝ := (1 / ((ε / 4) * Real.log 2) + 1) ^ 4
  let C_big : ℝ := (4 + 40 * C_rich + 4 * P.classConst) * C_log
  have hCcl_pos := P.classConst_pos; have hN₀_ge : 1024 ≤ P.minCard := le_max_left _ _
  refine ⟨max (P.minCard ^ 4) C_big, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun p _ hns A hAp ↦ ?_⟩
  set n : ℝ := (A.card : ℝ)
  by_cases hA0 : A.card = 0
  · rw [card_eq_zero.mp hA0, rectangleCount_empty, Nat.cast_zero]; positivity
  have hA1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hA0
  have hn1 : 1 ≤ n := (by dsimp only [n]; exact_mod_cast hA1); have hn0 : 0 < n := (by linarith)
  by_cases hsmall : n < P.minCard
  · have htriv : (rectangleCount A : ℝ) ≤ n ^ 4 := by
      rw [rectangleCount_def]; have hc := card_filter_le (A ×ˢ A ×ˢ A ×ˢ A) IsRectangle
      simp only [card_product] at hc
      exact (by dsimp only [n]; exact_mod_cast hc : _ ≤ n * (n * (n * n))).trans_eq (by ring)
    exact htriv.trans ((pow_le_pow_left₀ hn0.le hsmall.le 4).trans
      ((le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn1 (by positivity))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  push Not at hsmall
  have hrect_split : rectangleCount A ≤ 2 * A.card ^ 2 + (nondegRects A).card := by
    rw [rectangleCount_def, nondegRects, ← card_filter_add_card_filter_not (s := rectangleFinset A)
      (p := fun q ↦ q.1 = q.2.1 ∨ q.2.1 = q.2.2.1)]
    exact Nat.add_le_add (card_degenerate_rectangles_le hns A)
      (card_le_card fun q hq ↦ by simp only [mem_filter, not_or] at hq ⊢; exact hq)
  let H1 := (nondegRects A).filter fun q ↦ (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ (sideRich A q.1 q.2.1 : ℝ)
  let H2 := (nondegRects A).filter fun q ↦
    (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ (sideRich A q.2.1 q.2.2.1 : ℝ)
  let L1 := (nondegRects A).filter fun q ↦ (sideRich A q.1 q.2.1 : ℝ) ≤ (A.card : ℝ) ^ (7 / 17 : ℝ)
  let L2 := (nondegRects A).filter fun q ↦
    (sideRich A q.2.1 q.2.2.1 : ℝ) ≤ (A.card : ℝ) ^ (7 / 17 : ℝ)
  let M := (nondegRects A).filter fun q ↦
    (A.card : ℝ) ^ (7 / 17 : ℝ) < (sideRich A q.1 q.2.1 : ℝ) ∧
    (sideRich A q.1 q.2.1 : ℝ) < (A.card : ℝ) ^ (1 / 2 : ℝ) ∧
    (A.card : ℝ) ^ (7 / 17 : ℝ) < (sideRich A q.2.1 q.2.2.1 : ℝ) ∧
    (sideRich A q.2.1 q.2.2.1 : ℝ) < (A.card : ℝ) ^ (1 / 2 : ℝ)
  have hH2 : H2.card ≤ H1.card := card_le_card_of_injOn rectRot
    (fun _ hq ↦ mem_coe.mpr (mem_filter.mpr
      ⟨rectRot_mem_nondegRects hns (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩))
    (fun _ _ _ _ h ↦ rectRot_injective h)
  have hL1 : L1.card ≤ L2.card := card_le_card_of_injOn (rectRot ∘ rectRot ∘ rectRot)
    (fun _ hq ↦ mem_coe.mpr (mem_filter.mpr ⟨rectRot_mem_nondegRects hns
      (rectRot_mem_nondegRects hns (rectRot_mem_nondegRects hns (mem_filter.mp hq).1)),
      (mem_filter.mp hq).2⟩))
    (fun _ _ _ _ h ↦ rectRot_injective (rectRot_injective (rectRot_injective h)))
  have hcov : nondegRects A ⊆ (((H1 ∪ H2) ∪ L1) ∪ L2) ∪ M := fun q hq ↦ by
    simp only [mem_union, mem_filter, H1, H2, L1, L2, M]
    rcases le_or_gt ((A.card : ℝ) ^ (1 / 2 : ℝ)) (sideRich A q.1 q.2.1 : ℝ) with h1 | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hq, h1⟩)))
    rcases le_or_gt ((A.card : ℝ) ^ (1 / 2 : ℝ)) (sideRich A q.2.1 q.2.2.1 : ℝ) with h2 | h2
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, h2⟩)))
    rcases le_or_gt (sideRich A q.1 q.2.1 : ℝ) ((A.card : ℝ) ^ (7 / 17 : ℝ)) with h3 | h3
    · exact Or.inl (Or.inl (Or.inr ⟨hq, h3⟩))
    rcases le_or_gt (sideRich A q.2.1 q.2.2.1 : ℝ) ((A.card : ℝ) ^ (7 / 17 : ℝ)) with h4 | h4
    · exact Or.inl (Or.inr ⟨hq, h4⟩)
    exact Or.inr ⟨hq, h3, h1, h4, h2⟩
  have hnd_card : (nondegRects A).card ≤ 2 * H1.card + 2 * L2.card + M.card := by
    have := (card_le_card hcov).trans (card_union_le _ _)
    have := card_union_le ((H1 ∪ H2) ∪ L1) L2; have := card_union_le (H1 ∪ H2) L1
    have := card_union_le H1 H2; omega
  set Lg : ℝ := ((Nat.log 2 A.card + 1 : ℕ) : ℝ)
  have hLg1 : 1 ≤ Lg := by dsimp only [Lg]; exact_mod_cast Nat.succ_pos _
  have hlog4 : Lg ^ 4 ≤ C_log * n ^ ε := by
    have h1 := pow_le_pow_left₀ (by linarith)
      (natLog_add_one_le_rpow (δ := ε / 4) (by linarith) hA1) 4
    rwa [mul_pow, ← rpow_natCast (n ^ (ε / 4 : ℝ)) 4, ← rpow_mul hn0.le,
      show (ε / 4 : ℝ) * (4 : ℕ) = ε by ring] at h1
  have htot : (rectangleCount A : ℝ) ≤
      (4 + 40 * C_rich + 4 * P.classConst) * Lg ^ 4 * n ^ (41 / 17 : ℝ) := by
    have hH1 : (H1.card : ℝ) ≤ 20 * C_rich * Lg * n ^ (41 / 17 : ℝ) :=
      card_highRich_side1_le hC_rich hRich hns A (by linarith) hAp
    have hL2 : (L2.card : ℝ) ≤ n ^ (41 / 17 : ℝ) := card_lowRich_side2_le hns A hA1
    have hM : (M.card : ℝ) ≤ 4 * P.classConst * Lg ^ 4 * n ^ (41 / 17 : ℝ) :=
      card_mediumRich_nondegRects_le P hns A hsmall hAp
    have hsq : n ^ 2 ≤ n ^ (41 / 17 : ℝ) := by
      rw [← rpow_natCast n 2]; exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hcast : (rectangleCount A : ℝ) ≤
        2 * n ^ 2 + 2 * (H1.card : ℝ) + 2 * (L2.card : ℝ) + (M.card : ℝ) := by
      dsimp only [n]; exact_mod_cast (by omega :
        rectangleCount A ≤ 2 * A.card ^ 2 + 2 * H1.card + 2 * L2.card + M.card)
    have hnn : 0 ≤ n ^ (41 / 17 : ℝ) := rpow_nonneg hn0.le _
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hLg1 : 1 ≤ Lg ^ 4) hnn,
      mul_le_mul_of_nonneg_right ((pow_one Lg).symm.trans_le
        (pow_le_pow_right₀ hLg1 (by norm_num)) : Lg ≤ Lg ^ 4) hnn,
      mul_pos hC_rich (rpow_pos_of_pos hn0 (41 / 17))]
  exact ((htot.trans (by gcongr : _ ≤ (4 + 40 * C_rich + 4 * P.classConst) * (C_log * n ^ ε) *
      n ^ (41 / 17 : ℝ))).trans_eq (by dsimp only [C_big]; rw [rpow_add hn0]; ring)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Log-free prime-field planar rectangle bound (`99 / 41` exponent)**: there exists an absolute
constant `C > 0` such that for every prime `p` with `-1` not a square in `ZMod p` and every finite
point set `A ⊆ (ZMod p) × (ZMod p)` satisfying `|A| ≤ p ^ (26 / 21)`,
`R(A) ≤ C * |A| ^ (99 / 41)`. -/
theorem exists_const_rectangleCount_le_rpow_99_41 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ IsSquare (-1 : ZMod p) →
        ∀ A : Finset (ZMod p × ZMod p),
          (A.card : ℝ) ≤ (p : ℝ) ^ (26 / 21 : ℝ) →
            (rectangleCount A : ℝ) ≤ C * (A.card : ℝ) ^ (99 / 41 : ℝ) := by
  obtain ⟨C₁, _, h41⟩ := exists_const_rectangleCount_le_rpow_41_17 (ε := 2 / 697) (by norm_num)
  refine ⟨max C₁ 4, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun p _ hns A hAp ↦ ?_⟩
  set n : ℝ := (A.card : ℝ); set pr : ℝ := (p : ℝ)
  by_cases hA0 : A.card = 0
  · rw [card_eq_zero.mp hA0, rectangleCount_empty, Nat.cast_zero]; positivity
  have hn1 : 1 ≤ n := (by dsimp only [n]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA0)
  have hn0 : 0 < n := (by linarith)
  have hp0 : 0 < pr := by dsimp only [pr]; exact_mod_cast (Fact.out : p.Prime).pos
  by_cases hlow : n ≤ pr ^ (41 / 34 : ℝ)
  · have h := h41 p hns A hlow
    rw [show (41 / 17 + 2 / 697 : ℝ) = 99 / 41 by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hlow
    have hvinh : (rectangleCount A : ℝ) ≤ pr⁻¹ * n ^ 3 + 3 * pr ^ (1 / 2 : ℝ) * n ^ 2 := by
      simpa [ZMod.card, n, pr] using rectangleCount_le_vinh hns A
    have hinv : pr⁻¹ ≤ n ^ (-21 / 26 : ℝ) := by
      rw [show (-21 / 26 : ℝ) = -(21 / 26 : ℝ) by norm_num, rpow_neg hn0.le]
      exact inv_anti₀ (by positivity) (rpow_le_of_le_rpow hn0.le hp0.le (by norm_num)
        (by norm_num : (26 / 21 : ℝ) * (21 / 26 : ℝ) = 1) hAp)
    have ht1 : pr⁻¹ * n ^ 3 ≤ n ^ (99 / 41 : ℝ) :=
      (mul_le_mul_of_nonneg_right hinv (by positivity)).trans
        ((by rw [← rpow_natCast n 3, rpow_mul_rpow_eq hn0
          (by norm_num : (-21 / 26 : ℝ) + (3 : ℕ) = 57 / 26)] :
          _ = n ^ (57 / 26 : ℝ)).trans_le (rpow_le_rpow_of_exponent_le hn1 (by norm_num)))
    have hp_hi : pr ^ (1 / 2 : ℝ) ≤ n ^ (17 / 41 : ℝ) := by
      have h := rpow_le_rpow (by positivity) hlow.le (by norm_num : (0 : ℝ) ≤ 17 / 41)
      rwa [← rpow_mul hp0.le, show (41 / 34 : ℝ) * (17 / 41 : ℝ) = 1 / 2 by norm_num] at h
    have ht2 : pr ^ (1 / 2 : ℝ) * n ^ 2 ≤ n ^ (99 / 41 : ℝ) :=
      (mul_le_mul_of_nonneg_right hp_hi (by positivity)).trans_eq
        (by rw [← rpow_natCast n 2, rpow_mul_rpow_eq hn0
          (by norm_num : (17 / 41 : ℝ) + (2 : ℕ) = 99 / 41)])
    exact (by linarith : (rectangleCount A : ℝ) ≤ 4 * n ^ (99 / 41 : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Prime-field planar rectangle bound (`99 / 41 + ε` corollary)**: for every `ε > 0`, there
exists a constant `C > 0` such that for every prime `p` with `-1` not a square in `ZMod p` and
every finite point set `A ⊆ (ZMod p) × (ZMod p)` with `|A| ≤ p ^ (26 / 21)`,
`R(A) ≤ C * |A| ^ (99 / 41 + ε)`. -/
theorem exists_const_rectangleCount_le_rpow_99_41_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ IsSquare (-1 : ZMod p) →
        ∀ A : Finset (ZMod p × ZMod p),
          (A.card : ℝ) ≤ (p : ℝ) ^ (26 / 21 : ℝ) →
            (rectangleCount A : ℝ) ≤ C * (A.card : ℝ) ^ (99 / 41 + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_rectangleCount_le_rpow_99_41
  refine ⟨C, hC, fun p _ hns A hAp ↦ ?_⟩
  by_cases hA0 : A.card = 0
  · rw [card_eq_zero.mp hA0, rectangleCount_empty, Nat.cast_zero]; positivity
  have hn1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA0
  exact (hbound p hns A hAp).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hn1 (by linarith)) hC.le)

end RectangleDecomposition

/-! ### 5. Prime-field witness on `ZMod 3` -/

section Witnesses

/-- Concrete nontrivial witness on `ZMod 3` certifying non-vacuity of the hypotheses of
`exists_const_rectangleCount_le_rpow_41_17`, `exists_const_rectangleCount_le_rpow_99_41`, and
`exists_const_rectangleCount_le_rpow_99_41_add`, with `|A| = 3 ≤ 3 ^ (41 / 34) ≤ 3 ^ (26 / 21)`
and positive rectangle count. -/
theorem witness_zmod3_primeRectangles :
    let A : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (0, 1)}
    Nat.Prime 3 ∧ ¬ IsSquare (-1 : ZMod 3) ∧
      (A.card : ℝ) ≤ (3 : ℝ) ^ (41 / 34 : ℝ) ∧
      (A.card : ℝ) ≤ (3 : ℝ) ^ (26 / 21 : ℝ) ∧ 0 < rectangleCount A := by
  intro A; have hcard : A.card = 3 := by decide
  refine ⟨by decide, by rintro ⟨r, hr⟩; fin_cases r <;> (revert hr; decide),
    by rw [hcard]; simpa [rpow_one] using
      rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 41 / 34),
    by rw [hcard]; simpa [rpow_one] using
      rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 26 / 21),
    by decide⟩

end Witnesses

end FiniteFieldIncidence
