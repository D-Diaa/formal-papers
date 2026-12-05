module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-! # Fenchel–Moreau Dualization, Augmented Lagrangian Splitting, and Modified ALG2 -/
@[expose] public section
noncomputable section
open Set TauCeti
open scoped NNReal InnerProductSpace
namespace AugmentedLagrangian
local notation "fc" => fenchelConjugate (innerₗ _)
private lemma add_coe_le_add_coe_iff {a b : EReal} (ha0 : a ≠ ⊥) (ha1 : a ≠ ⊤) (c d : ℝ) :
    a + (c : EReal) ≤ b + (d : EReal) ↔ a + ((c - d : ℝ) : EReal) ≤ b := by
  rw [← EReal.coe_toReal ha1 ha0]; induction b using EReal.rec <;>
    simp [-EReal.coe_sub, ← EReal.coe_add, ← add_sub_assoc]

private lemma add_coe_ne_bot {a : EReal} {c : ℝ} : a + (c : EReal) ≠ ⊥ ↔ a ≠ ⊥ :=
  EReal.add_ne_bot_iff.trans (and_iff_left (EReal.coe_ne_bot _))

private lemma add_coe_ne_top {a : EReal} {c : ℝ} : a + (c : EReal) ≠ ⊤ ↔ a ≠ ⊤ :=
  EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

private lemma eq_zero_of_quad_le_real {a c : ℝ} (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * c) : a = 0 := by
  by_contra ha; have ht := mul_nonneg (sq_nonneg (|c| + 1)) (h (-a / (|c| + 1)))
  field_simp at ht; nlinarith [sq_pos_iff.2 ha, le_abs_self c]
section NormedDomain
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
/-! ### 1. Lagrangians and saddle predicates -/
section ExplicitLags
variable (Φ : H₂ → EReal) (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁)
/-- Primal Lagrangian $\Phi(u) - (\langle u, \Lambda p \rangle - \ell(p))$. -/
def primalLag (u : H₂) (p : H₁) : EReal := Φ u - ((⟪u, Λ p⟫_ℝ - ℓ p : ℝ) : EReal)

theorem primalLag_def u p : primalLag Φ Λ ℓ u p = Φ u - ((⟪u, Λ p⟫_ℝ - ℓ p : ℝ) : EReal) := rfl

@[simp, grind =] theorem primalLag_zero u : primalLag Φ Λ ℓ u 0 = Φ u := by simp [primalLag_def]

/-- Dual-split Lagrangian $\Phi^*(u^*) + (\langle u, \Lambda p - u^* \rangle - \ell(p))$. -/
def dualSplitLag (u : H₂) (p : H₁) (uStar : H₂) : EReal :=
  fc Φ uStar + ((⟪u, Λ p - uStar⟫_ℝ - ℓ p : ℝ) : EReal)

theorem dualSplitLag_def u p uStar : dualSplitLag Φ Λ ℓ u p uStar =
    fc Φ uStar + ((⟪u, Λ p - uStar⟫_ℝ - ℓ p : ℝ) : EReal) := rfl

@[simp, grind =] theorem dualSplitLag_apply_map u p :
    dualSplitLag Φ Λ ℓ u p (Λ p) = fc Φ (Λ p) + ((-ℓ p : ℝ) : EReal) := by simp [dualSplitLag_def]

/-- Augmented split Lagrangian with quadratic penalty $\frac{r}{2}\|\Lambda p - u^*\|^2$. -/
def augSplitLag (r : ℝ) (u : H₂) (p : H₁) (uStar : H₂) : EReal :=
  dualSplitLag Φ Λ ℓ u p uStar + (((r / 2) * ‖Λ p - uStar‖ ^ 2 : ℝ) : EReal)

theorem augSplitLag_def r u p uStar : augSplitLag Φ Λ ℓ r u p uStar =
    dualSplitLag Φ Λ ℓ u p uStar + (((r / 2) * ‖Λ p - uStar‖ ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =] theorem augSplitLag_zero u p uStar :
    augSplitLag Φ Λ ℓ 0 u p uStar = dualSplitLag Φ Λ ℓ u p uStar := by simp [augSplitLag_def]

@[simp, grind =] theorem augSplitLag_apply_map r u p :
    augSplitLag Φ Λ ℓ r u p (Λ p) = fc Φ (Λ p) + ((-ℓ p : ℝ) : EReal) := by simp [augSplitLag_def]
local notation "Lₚ" => primalLag Φ Λ ℓ
local notation "Lₛ" => dualSplitLag Φ Λ ℓ
local notation "Lᵣ" => augSplitLag Φ Λ ℓ
/-- Saddle-point predicate for `primalLag`. -/
def IsPrimalSaddle (u : H₂) (p : H₁) : Prop :=
  Lₚ u p ≠ ⊥ ∧ Lₚ u p ≠ ⊤ ∧ (∀ u', Lₚ u p ≤ Lₚ u' p) ∧ (∀ p', Lₚ u p' ≤ Lₚ u p)

theorem isPrimalSaddle_def u p : IsPrimalSaddle Φ Λ ℓ u p ↔
    Lₚ u p ≠ ⊥ ∧ Lₚ u p ≠ ⊤ ∧ (∀ u', Lₚ u p ≤ Lₚ u' p) ∧ (∀ p', Lₚ u p' ≤ Lₚ u p) := Iff.rfl

/-- Saddle-point predicate for `dualSplitLag`. -/
def IsDualSplitSaddle (u : H₂) (p : H₁) (uStar : H₂) : Prop := Lₛ u p uStar ≠ ⊥ ∧
  Lₛ u p uStar ≠ ⊤ ∧ (∀ u', Lₛ u' p uStar ≤ Lₛ u p uStar) ∧ ∀ p' z, Lₛ u p uStar ≤ Lₛ u p' z

theorem isDualSplitSaddle_def u p uStar : IsDualSplitSaddle Φ Λ ℓ u p uStar ↔
    Lₛ u p uStar ≠ ⊥ ∧ Lₛ u p uStar ≠ ⊤ ∧ (∀ u', Lₛ u' p uStar ≤ Lₛ u p uStar) ∧
    (∀ p' uStar', Lₛ u p uStar ≤ Lₛ u p' uStar') := Iff.rfl

/-- Saddle-point predicate for `augSplitLag`. -/
def IsAugSplitSaddle (r : ℝ) (u : H₂) (p : H₁) (uStar : H₂) : Prop := Lᵣ r u p uStar ≠ ⊥ ∧
  Lᵣ r u p uStar ≠ ⊤ ∧ (∀ u', Lᵣ r u' p uStar ≤ Lᵣ r u p uStar) ∧
  ∀ p' uStar', Lᵣ r u p uStar ≤ Lᵣ r u p' uStar'

theorem isAugSplitSaddle_def r u p uStar : IsAugSplitSaddle Φ Λ ℓ r u p uStar ↔
    Lᵣ r u p uStar ≠ ⊥ ∧ Lᵣ r u p uStar ≠ ⊤ ∧ (∀ u', Lᵣ r u' p uStar ≤ Lᵣ r u p uStar) ∧
    (∀ p' uStar', Lᵣ r u p uStar ≤ Lᵣ r u p' uStar') := Iff.rfl
end ExplicitLags
section ImplicitLags
variable {Φ : H₂ → EReal} {Λ : H₁ →L[ℝ] H₂} {ℓ : StrongDual ℝ H₁} {r : ℝ} {u uStar : H₂} {p : H₁}
@[simp, grind =] theorem primalLag_ne_bot_iff : primalLag Φ Λ ℓ u p ≠ ⊥ ↔ Φ u ≠ ⊥ := by
  rw [primalLag_def, sub_eq_add_neg, ← EReal.coe_neg, add_coe_ne_bot]

@[simp, grind =] theorem primalLag_ne_top_iff : primalLag Φ Λ ℓ u p ≠ ⊤ ↔ Φ u ≠ ⊤ := by
  rw [primalLag_def, sub_eq_add_neg, ← EReal.coe_neg, add_coe_ne_top]

@[simp, grind =] theorem dualSplitLag_ne_bot_iff :
    dualSplitLag Φ Λ ℓ u p uStar ≠ ⊥ ↔ fc Φ uStar ≠ ⊥ := by rw [dualSplitLag_def, add_coe_ne_bot]

@[simp, grind =] theorem dualSplitLag_ne_top_iff :
    dualSplitLag Φ Λ ℓ u p uStar ≠ ⊤ ↔ fc Φ uStar ≠ ⊤ := by rw [dualSplitLag_def, add_coe_ne_top]

@[simp, grind =] theorem augSplitLag_ne_bot_iff : augSplitLag Φ Λ ℓ r u p uStar ≠ ⊥ ↔
    fc Φ uStar ≠ ⊥ := by rw [augSplitLag_def, add_coe_ne_bot]; simp

@[simp, grind =] theorem augSplitLag_ne_top_iff : augSplitLag Φ Λ ℓ r u p uStar ≠ ⊤ ↔
    fc Φ uStar ≠ ⊤ := by rw [augSplitLag_def, add_coe_ne_top]; simp

@[simp, grind =] theorem isPrimalSaddle_iff : IsPrimalSaddle Φ Λ ℓ u p ↔ Φ u ≠ ⊥ ∧ Φ u ≠ ⊤ ∧
    (∀ u', primalLag Φ Λ ℓ u p ≤ primalLag Φ Λ ℓ u' p) ∧
    (∀ p', primalLag Φ Λ ℓ u p' ≤ primalLag Φ Λ ℓ u p) := by simp [isPrimalSaddle_def]

@[simp, grind =] theorem isDualSplitSaddle_iff : IsDualSplitSaddle Φ Λ ℓ u p uStar ↔
    fc Φ uStar ≠ ⊥ ∧ fc Φ uStar ≠ ⊤ ∧ (∀ u', dualSplitLag Φ Λ ℓ u' p uStar ≤
    dualSplitLag Φ Λ ℓ u p uStar) ∧ ∀ p' uStar', dualSplitLag Φ Λ ℓ u p uStar ≤
    dualSplitLag Φ Λ ℓ u p' uStar' := by simp [isDualSplitSaddle_def]

@[simp, grind =] theorem isAugSplitSaddle_iff : IsAugSplitSaddle Φ Λ ℓ r u p uStar ↔
    fc Φ uStar ≠ ⊥ ∧ fc Φ uStar ≠ ⊤ ∧ (∀ u', augSplitLag Φ Λ ℓ r u' p uStar ≤
    augSplitLag Φ Λ ℓ r u p uStar) ∧ ∀ p' uStar', augSplitLag Φ Λ ℓ r u p uStar ≤
    augSplitLag Φ Λ ℓ r u p' uStar' := by simp [isAugSplitSaddle_def]

private lemma augSplitLag_coe (h0 : fc Φ uStar ≠ ⊥) (h1 : fc Φ uStar ≠ ⊤) :
    augSplitLag Φ Λ ℓ r u p uStar = (((fc Φ uStar).toReal + (⟪u, Λ p - uStar⟫_ℝ - ℓ p) +
      (r / 2) * ‖Λ p - uStar‖ ^ 2 : ℝ) : EReal) := by
  rw [augSplitLag_def, dualSplitLag_def]
  nth_rw 1 [← EReal.coe_toReal h1 h0]; simp only [← EReal.coe_add]

theorem primalLag_ne_bot (hΦ : IsProper Φ) (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) (u : H₂)
    (p : H₁) : primalLag Φ Λ ℓ u p ≠ ⊥ := primalLag_ne_bot_iff.2 (hΦ.ne_bot u)

theorem primalLag_ne_top {u : H₂} (hu : Φ u ≠ ⊤) (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) (p : H₁) :
    primalLag Φ Λ ℓ u p ≠ ⊤ := primalLag_ne_top_iff.2 hu

theorem dualSplitLag_ne_bot (hΦ : IsProper Φ) (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) (u : H₂)
    (p : H₁) (uStar : H₂) : dualSplitLag Φ Λ ℓ u p uStar ≠ ⊥ := dualSplitLag_ne_bot_iff.2
  (hΦ.exists_ne_top.elim fun _ hz ↦ fenchelConjugate_ne_bot (innerₗ H₂) hz uStar)

theorem dualSplitLag_ne_top {uStar : H₂} (hu : fc Φ uStar ≠ ⊤) (Λ : H₁ →L[ℝ] H₂)
    (ℓ : StrongDual ℝ H₁) u p : dualSplitLag Φ Λ ℓ u p uStar ≠ ⊤ := dualSplitLag_ne_top_iff.2 hu

theorem augSplitLag_ne_bot (hΦ : IsProper Φ) (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) (r : ℝ)
    (u : H₂) (p : H₁) (uStar : H₂) : augSplitLag Φ Λ ℓ r u p uStar ≠ ⊥ :=
  augSplitLag_ne_bot_iff.2 (dualSplitLag_ne_bot_iff.1 (dualSplitLag_ne_bot hΦ Λ ℓ u p uStar))

theorem augSplitLag_ne_top {uStar : H₂} (hu : fc Φ uStar ≠ ⊤) (Λ : H₁ →L[ℝ] H₂)
    (ℓ : StrongDual ℝ H₁) r u p : augSplitLag Φ Λ ℓ r u p uStar ≠ ⊤ := augSplitLag_ne_top_iff.2 hu

theorem augSplitLag_of_eq_map (r : ℝ) (u : H₂) {p : H₁} {uStar : H₂} (h : uStar = Λ p) :
    augSplitLag Φ Λ ℓ r u p uStar = dualSplitLag Φ Λ ℓ u p uStar := by subst h; simp

/-! ### 2. Fenchel–Moreau dualization, KKT equivalence, and saddle-point transfer -/

theorem isPrimalSaddle_iff_kkt {u : H₂} {p : H₁} : IsPrimalSaddle Φ Λ ℓ u p ↔
    Λ p ∈ subdifferential (innerₗ H₂) Φ u ∧ (∀ ψ : H₁, ⟪u, Λ ψ⟫_ℝ = ℓ ψ) := by
  rw [isPrimalSaddle_iff, mem_subdifferential_iff, and_assoc, and_assoc]
  refine and_congr_right fun h0 ↦ and_congr_right fun h1 ↦ and_congr (forall_congr' fun u' ↦ by
    rw [primalLag_def, primalLag_def, sub_eq_add_neg (Φ u), sub_eq_add_neg (Φ u'), ← EReal.coe_neg,
      ← EReal.coe_neg, add_coe_le_add_coe_iff h0 h1, neg_sub_neg, innerₗ_apply_apply,
      inner_sub_left, sub_sub_sub_cancel_right]) ?_
  simp only [primalLag_def]; rw [← EReal.coe_toReal h1 h0]
  simp_rw [← EReal.coe_sub, EReal.coe_le_coe_iff, sub_le_sub_iff_left]
  exact ⟨fun h ψ ↦ by have hp := h (p + ψ); have hm := h (p - ψ); simp only [map_add,
    inner_add_right, map_sub, inner_sub_right] at hp hm; linarith, fun h p' ↦ by
    have hψ := h (p' - p); simp only [map_sub, inner_sub_right] at hψ; linarith⟩

private lemma isAugSplitSaddle_iff_kkt {r : ℝ} (hr : 0 ≤ r) {u : H₂} {p : H₁} {uStar : H₂} :
    IsAugSplitSaddle Φ Λ ℓ r u p uStar ↔
      u ∈ subdifferential (innerₗ H₂) (fc Φ) uStar ∧ uStar = Λ p ∧ ∀ ψ, ⟪u, Λ ψ⟫_ℝ = ℓ ψ := by
  refine ⟨fun h ↦ ?_, fun ⟨hsub, hEq, hlin⟩ ↦ ?_⟩
  · obtain ⟨h0, h1, hmax, hmin⟩ := isAugSplitSaddle_iff.1 h
    have huStar : uStar = Λ p := (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by
      have hle := hmax (u + (Λ p - uStar)); rw [augSplitLag_coe h0 h1, augSplitLag_coe h0 h1,
        EReal.coe_le_coe_iff, inner_add_left, real_inner_self_eq_norm_sq] at hle; linarith)
      (sq_nonneg _))))).symm
    subst huStar; refine ⟨?_, rfl, fun ψ ↦ sub_eq_zero.1 (eq_zero_of_quad_le_real (c := r / 2 *
      ‖Λ ψ‖ ^ 2) fun t ↦ by
        have hle := hmin (p + t • ψ) (Λ p); rw [augSplitLag_apply_map, ← EReal.coe_toReal h1 h0,
          ← EReal.coe_add, augSplitLag_coe h0 h1, EReal.coe_le_coe_iff] at hle
        simp [add_sub_cancel_left, real_inner_smul_right, norm_smul, mul_pow] at hle; linarith)⟩
    rw [mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₂) (fun w hw ↦
      (augSplitLag_ne_bot_iff.2 h0 : augSplitLag Φ Λ ℓ r u p (Λ p) ≠ ⊥) (le_bot_iff.1 <| by
        simpa [augSplitLag_def, dualSplitLag_def, hw] using hmin p w)) h1]; intro w hw1
    rw [innerₗ_apply_apply]; by_contra! hgt; set d := (fc Φ (Λ p)).toReal + ⟪w - Λ p, u⟫_ℝ -
      (fc Φ w).toReal; set t := min 1 (d / (r * ‖w - Λ p‖ ^ 2 + 2))
    have hd : 0 < d := sub_pos.2 hgt; have ht : 0 < t := lt_min zero_lt_one (by positivity)
    have htc : t * (r * ‖w - Λ p‖ ^ 2 + 2) ≤ d := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have hle := (hmin p ((1 - t) • Λ p + t • w)).trans (add_le_add (add_le_add
      (le_coe_of_convex_epigraph (convex_epigraph_fenchelConjugate (innerₗ H₂) Φ) h1 hw1
        (sub_nonneg.2 (min_le_left _ _)) ht.le (sub_add_cancel 1 t)) le_rfl) le_rfl)
    rw [augSplitLag_apply_map, ← EReal.coe_toReal h1 h0] at hle
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.toReal_coe, show Λ p - ((1 - t) • Λ p +
      t • w) = -(t • (w - Λ p)) by module, inner_neg_right, real_inner_smul_right, norm_neg,
      norm_smul, Real.norm_of_nonneg ht.le, mul_pow, real_inner_comm (w - Λ p) u] at hle
    dsimp only [d] at hd htc; nlinarith [sq_nonneg t, mul_pos ht hd]
  · subst hEq; obtain ⟨h0, h1, hs⟩ := (mem_subdifferential_iff (innerₗ H₂)).1 hsub
    refine isAugSplitSaddle_iff.2 ⟨h0, h1, fun _ ↦ by simp [augSplitLag_def, dualSplitLag_def],
      fun p' uStar' ↦ (augSplitLag_def Φ Λ ℓ r u p' uStar').symm ▸ le_trans ?_
        (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))⟩
    rw [augSplitLag_apply_map, dualSplitLag_def, add_coe_le_add_coe_iff h0 h1]
    have hψ := hlin (p' - p); simp only [map_sub, inner_sub_right] at hψ
    convert hs uStar' using 3; rw [innerₗ_apply_apply, inner_sub_right, inner_sub_left]
    linarith [real_inner_comm u uStar', real_inner_comm u (Λ p)]

theorem isDualSplitSaddle_iff_kkt {u : H₂} {p : H₁} {uStar : H₂} : IsDualSplitSaddle Φ Λ ℓ u p
    uStar ↔ u ∈ subdifferential (innerₗ H₂) (fc Φ) uStar ∧ uStar = Λ p ∧
    ∀ ψ : H₁, ⟪u, Λ ψ⟫_ℝ = ℓ ψ := by
  simpa using (isAugSplitSaddle_iff_kkt le_rfl : IsAugSplitSaddle Φ Λ ℓ 0 u p uStar ↔ _)

theorem IsDualSplitSaddle.eq_map {u : H₂} {p : H₁} {uStar : H₂}
    (h : IsDualSplitSaddle Φ Λ ℓ u p uStar) : uStar = Λ p := (isDualSplitSaddle_iff_kkt.1 h).2.1

theorem isDualSplitSaddle_iff_isAugSplitSaddle {r : ℝ} (hr : 0 ≤ r) (u : H₂) (p : H₁)
    (uStar : H₂) : IsDualSplitSaddle Φ Λ ℓ u p uStar ↔ IsAugSplitSaddle Φ Λ ℓ r u p uStar := by
  rw [isDualSplitSaddle_iff_kkt, isAugSplitSaddle_iff_kkt hr]

theorem IsAugSplitSaddle.eq_map {r : ℝ} (hr : 0 ≤ r) {u : H₂} {p : H₁} {uStar : H₂}
    (h : IsAugSplitSaddle Φ Λ ℓ r u p uStar) : uStar = Λ p :=
  ((isDualSplitSaddle_iff_isAugSplitSaddle hr u p uStar).2 h).eq_map
end ImplicitLags
section BiconjugateDuality
variable [CompleteSpace H₂] {Φ : H₂ → EReal} (hΦ : IsProper Φ)
  (hconv : Convex ℝ {q : H₂ × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
  (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁)
include hΦ hconv hlsc
theorem primalLag_eq_neg_iInf_dualSplitLag (u : H₂) (p : H₁) :
    primalLag Φ Λ ℓ u p = - (⨅ uStar : H₂, dualSplitLag Φ Λ ℓ u p uStar) := by
  have hneg : -(⨅ z : H₂, dualSplitLag Φ Λ ℓ u p z) = ⨆ z : H₂, -dualSplitLag Φ Λ ℓ u p z :=
    le_antisymm (EReal.neg_le.1 (le_iInf fun i ↦ EReal.neg_le.1 (le_iSup (fun j ↦
      -dualSplitLag Φ Λ ℓ u p j) i))) (iSup_le fun i ↦ EReal.neg_le_neg_iff.2 (iInf_le _ i))
  have hterm z : -dualSplitLag Φ Λ ℓ u p z =
      ((innerₗ H₂ z u : EReal) - fc Φ z) - ((⟪u, Λ p⟫_ℝ - ℓ p : ℝ) : EReal) := by
    rw [dualSplitLag_def]; induction fc Φ z using EReal.rec <;> simp [← EReal.coe_add,
      ← EReal.coe_neg, ← EReal.coe_sub, inner_sub_right, real_inner_comm u z]; ring
  rw [hneg]; simp_rw [hterm, EReal.iSup_sub_coe]; rw [← fenchelConjugate_apply, congrFun
    (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hΦ.ne_bot) u, primalLag_def]

theorem isPrimalSaddle_and_eq_iff_isDualSplitSaddle (u : H₂) (p : H₁) (uStar : H₂) :
    (IsPrimalSaddle Φ Λ ℓ u p ∧ uStar = Λ p) ↔ IsDualSplitSaddle Φ Λ ℓ u p uStar := by
  have hrec := mem_subdifferential_fenchelConjugate_iff (innerₗ H₂) (f := Φ) (y := Λ p) (by
    rw [flip_innerₗ]
    exact congrFun (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hΦ.ne_bot) u)
  rw [flip_innerₗ] at hrec; rw [isPrimalSaddle_iff_kkt, isDualSplitSaddle_iff_kkt]
  exact ⟨by rintro ⟨⟨hs, hl⟩, rfl⟩; exact ⟨hrec.2 hs, rfl, hl⟩,
    by rintro ⟨hs, rfl, hl⟩; exact ⟨⟨hrec.1 hs, hl⟩, rfl⟩⟩

theorem isPrimalSaddle_tfae {r : ℝ} (hr : 0 ≤ r) (u : H₂) (p : H₁) (uStar : H₂) :
    List.TFAE [IsPrimalSaddle Φ Λ ℓ u p ∧ uStar = Λ p,
      IsDualSplitSaddle Φ Λ ℓ u p uStar, IsAugSplitSaddle Φ Λ ℓ r u p uStar] := by
  tfae_have 1 ↔ 2 := isPrimalSaddle_and_eq_iff_isDualSplitSaddle hΦ hconv hlsc Λ ℓ u p uStar
  tfae_have 2 ↔ 3 := isDualSplitSaddle_iff_isAugSplitSaddle hr u p uStar; tfae_finish
end BiconjugateDuality
/-! ### 3. ALG2 Step A and variational characterizations -/
/-- Variational equation defining ALG2 Step A. -/
def IsAlg2StepA (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) (r : ℝ) (u uStar : H₂) (pNext : H₁) :
    Prop := ∀ ψ : H₁, r * ⟪Λ pNext, Λ ψ⟫_ℝ = r * ⟪uStar - r⁻¹ • u, Λ ψ⟫_ℝ + ℓ ψ

theorem isAlg2StepA_def (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) (r : ℝ) (u uStar : H₂)
    (pNext : H₁) : IsAlg2StepA Λ ℓ r u uStar pNext ↔
      ∀ ψ : H₁, r * ⟪Λ pNext, Λ ψ⟫_ℝ = r * ⟪uStar - r⁻¹ • u, Λ ψ⟫_ℝ + ℓ ψ := Iff.rfl

@[simp, grind =] theorem isAlg2StepA_iff {Λ : H₁ →L[ℝ] H₂} {ℓ : StrongDual ℝ H₁} {r : ℝ}
    {u uStar : H₂} {pNext : H₁} : IsAlg2StepA Λ ℓ r u uStar pNext ↔
      ∀ ψ : H₁, r * ⟪Λ pNext, Λ ψ⟫_ℝ = r * ⟪uStar - r⁻¹ • u, Λ ψ⟫_ℝ + ℓ ψ := Iff.rfl

theorem isAlg2StepA_iff_isMinOn {Λ : H₁ →L[ℝ] H₂} {ℓ : StrongDual ℝ H₁} {r : ℝ} (hr : 0 < r)
    (u uStar : H₂) (pNext : H₁) : IsAlg2StepA Λ ℓ r u uStar pNext ↔ IsMinOn
      (fun p' : H₁ ↦ ⟪u, Λ p' - uStar⟫_ℝ - ℓ p' + (r / 2) * ‖Λ p' - uStar‖ ^ 2) univ pNext := by
  let F (p' : H₁) : ℝ := ⟪u, Λ p' - uStar⟫_ℝ - ℓ p' + (r / 2) * ‖Λ p' - uStar‖ ^ 2
  have hd (ψ : H₁) : F (pNext + ψ) - F pNext = (r * ⟪Λ pNext, Λ ψ⟫_ℝ -
      (r * ⟪uStar - r⁻¹ • u, Λ ψ⟫_ℝ + ℓ ψ)) + (r / 2) * ‖Λ ψ‖ ^ 2 := by
    simp only [F, map_add, show Λ pNext + Λ ψ - uStar = (Λ pNext - uStar) + Λ ψ by abel,
      norm_add_sq_real, inner_add_right, inner_sub_left, real_inner_smul_left, mul_sub,
      ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]; ring
  rw [isMinOn_univ_iff]; change _ ↔ ∀ p', F pNext ≤ F p'
  refine ⟨fun h p' ↦ by
    have hψ := hd (p' - pNext); rw [add_sub_cancel] at hψ
    nlinarith [h (p' - pNext), sq_nonneg ‖Λ (p' - pNext)‖],
  fun hm ψ ↦ sub_eq_zero.1 (eq_zero_of_quad_le_real (c := (r / 2) * ‖Λ ψ‖ ^ 2) fun t ↦ by
    have h2 := hd (t • ψ); simp only [map_smul, inner_smul_right, smul_eq_mul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at h2; linarith [hm (pNext + t • ψ)])⟩

theorem isAlg2StepA_iff_forall_augSplitLag_le {Φ : H₂ → EReal} {Λ : H₁ →L[ℝ] H₂}
    {ℓ : StrongDual ℝ H₁} {r : ℝ} (hr : 0 < r) {uStar : H₂} (h0 : fc Φ uStar ≠ ⊥)
    (h1 : fc Φ uStar ≠ ⊤) (u : H₂) (pNext : H₁) : IsAlg2StepA Λ ℓ r u uStar pNext ↔
      ∀ p' : H₁, augSplitLag Φ Λ ℓ r u pNext uStar ≤ augSplitLag Φ Λ ℓ r u p' uStar := by
  rw [isAlg2StepA_iff_isMinOn hr, isMinOn_univ_iff]; exact forall_congr' fun p' ↦ by
    simp only [augSplitLag_coe h0 h1, EReal.coe_le_coe_iff, add_assoc, add_le_add_iff_left]

/-- Unique Step A solution chosen via `∃!` (`0` outside the unique-solvability locus). -/
def alg2StepA (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) (r : ℝ) (u uStar : H₂) : H₁ :=
  @dite H₁ (∃! pNext : H₁, IsAlg2StepA Λ ℓ r u uStar pNext)
    (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0)

theorem alg2StepA_def (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) (r : ℝ) (u uStar : H₂) :
    alg2StepA Λ ℓ r u uStar = @dite H₁ (∃! pNext : H₁, IsAlg2StepA Λ ℓ r u uStar pNext)
      (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0) := rfl
/-! ### 4. ALG2, modified ALG2, and Moreau equivalence -/
section Alg2Defs
variable (Φ : H₂ → EReal) (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) (r : ℝ)
/-- Auxiliary ALG2 residual center `Λ pNext + r⁻¹ • u`. -/
def alg2Bar (u : H₂) (pNext : H₁) : H₂ := Λ pNext + r⁻¹ • u

theorem alg2Bar_def (u : H₂) (pNext : H₁) : alg2Bar Λ r u pNext = Λ pNext + r⁻¹ • u := rfl

@[simp, grind =] theorem alg2Bar_zero_u p : alg2Bar Λ r 0 p = Λ p := by simp [alg2Bar_def]

@[simp, grind =] theorem alg2Bar_zero_p u : alg2Bar Λ r u 0 = r⁻¹ • u := by simp [alg2Bar_def]

/-- Standard ALG2 Step B update `prox_{r⁻¹ Φ*}(uBar)`. -/
def alg2StepB (uBar : H₂) : H₂ := proximalMap (fc Φ) (Real.toNNReal r⁻¹) uBar

theorem alg2StepB_def uBar : alg2StepB Φ r uBar = proximalMap (fc Φ) (Real.toNNReal r⁻¹) uBar := rfl

/-- Standard ALG2 Step C dual update `u + r • (Λ pNext - uStarNext)`. -/
def alg2StepC (u : H₂) (pNext : H₁) (uStarNext : H₂) : H₂ := u + r • (Λ pNext - uStarNext)

theorem alg2StepC_def (u : H₂) (pNext : H₁) (uStarNext : H₂) :
    alg2StepC Λ r u pNext uStarNext = u + r • (Λ pNext - uStarNext) := rfl

@[simp, grind =] theorem alg2StepC_map u p : alg2StepC Λ r u p (Λ p) = u := by simp [alg2StepC_def]

/-- Modified ALG2 Step B update `prox_{r Φ}(r • uBar)`. -/
def modifiedAlg2StepB (uBar : H₂) : H₂ := proximalMap Φ (Real.toNNReal r) (r • uBar)

theorem modifiedAlg2StepB_def (uBar : H₂) :
    modifiedAlg2StepB Φ r uBar = proximalMap Φ (Real.toNNReal r) (r • uBar) := rfl

/-- Modified ALG2 Step C update `uBar - r⁻¹ • uNext`. -/
def modifiedAlg2StepC (uBar uNext : H₂) : H₂ := uBar - r⁻¹ • uNext

theorem modifiedAlg2StepC_def (b v : H₂) : modifiedAlg2StepC r b v = b - r⁻¹ • v := rfl

@[simp, grind =] theorem modifiedAlg2StepC_zero (uBar : H₂) :
    modifiedAlg2StepC r uBar 0 = uBar := by simp [modifiedAlg2StepC_def]

/-- Full single iteration of standard ALG2 on `(u, p, uStar) : H₂ × H₁ × H₂`. -/
def alg2Step (s : H₂ × H₁ × H₂) : H₂ × H₁ × H₂ := let p := alg2StepA Λ ℓ r s.1 s.2.2
  let uStar := alg2StepB Φ r (alg2Bar Λ r s.1 p); (alg2StepC Λ r s.1 p uStar, p, uStar)

theorem alg2Step_def (s : H₂ × H₁ × H₂) : alg2Step Φ Λ ℓ r s = (alg2StepC Λ r s.1
    (alg2StepA Λ ℓ r s.1 s.2.2) (alg2StepB Φ r (alg2Bar Λ r s.1 (alg2StepA Λ ℓ r s.1 s.2.2))),
    alg2StepA Λ ℓ r s.1 s.2.2, alg2StepB Φ r (alg2Bar Λ r s.1 (alg2StepA Λ ℓ r s.1 s.2.2))) := rfl

@[simp, grind =] theorem alg2Step_snd_fst (s : H₂ × H₁ × H₂) :
    (alg2Step Φ Λ ℓ r s).2.1 = alg2StepA Λ ℓ r s.1 s.2.2 := rfl

/-- Full single iteration of modified ALG2 on `(u, p, uStar) : H₂ × H₁ × H₂`. -/
def modifiedAlg2Step (s : H₂ × H₁ × H₂) : H₂ × H₁ × H₂ := let p := alg2StepA Λ ℓ r s.1 s.2.2
  let b := alg2Bar Λ r s.1 p; let v := modifiedAlg2StepB Φ r b; (v, p, modifiedAlg2StepC r b v)

theorem modifiedAlg2Step_def (s : H₂ × H₁ × H₂) : modifiedAlg2Step Φ Λ ℓ r s =
    (modifiedAlg2StepB Φ r (alg2Bar Λ r s.1 (alg2StepA Λ ℓ r s.1 s.2.2)),
    alg2StepA Λ ℓ r s.1 s.2.2, modifiedAlg2StepC r (alg2Bar Λ r s.1 (alg2StepA Λ ℓ r s.1 s.2.2))
      (modifiedAlg2StepB Φ r (alg2Bar Λ r s.1 (alg2StepA Λ ℓ r s.1 s.2.2)))) := rfl

@[simp, grind =] theorem modifiedAlg2Step_snd_fst (s : H₂ × H₁ × H₂) :
    (modifiedAlg2Step Φ Λ ℓ r s).2.1 = alg2StepA Λ ℓ r s.1 s.2.2 := rfl
end Alg2Defs
section MoreauSection
variable [CompleteSpace H₂] {Φ : H₂ → EReal} (hΦ : IsProper Φ)
  (hconv : Convex ℝ {q : H₂ × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
include hΦ hconv hlsc
theorem modifiedAlg2_eq_alg2 (Λ : H₁ →L[ℝ] H₂) {r : ℝ} (hr : 0 < r) (u : H₂) (pNext : H₁) :
    modifiedAlg2StepB Φ r (alg2Bar Λ r u pNext) = alg2StepC Λ r u pNext (alg2StepB Φ r
      (alg2Bar Λ r u pNext)) ∧ modifiedAlg2StepC r (alg2Bar Λ r u pNext) (modifiedAlg2StepB Φ r
      (alg2Bar Λ r u pNext)) = alg2StepB Φ r (alg2Bar Λ r u pNext) := by
  have hdec := eq_proximalMap_add_smul_proximalMap_fenchelConjugate hΦ hconv hlsc
    (Real.toNNReal_pos.2 hr) (r • alg2Bar Λ r u pNext)
  rw [Real.coe_toNNReal r hr.le, inv_smul_smul₀ hr.ne', ← Real.toNNReal_inv,
    ← modifiedAlg2StepB_def, ← alg2StepB_def] at hdec; have hsub := eq_sub_of_add_eq hdec.symm
  exact ⟨by rw [alg2StepC_def, hsub, alg2Bar_def, smul_add, smul_inv_smul₀ hr.ne']; module,
    by simp only [modifiedAlg2StepC_def, hsub, smul_sub, inv_smul_smul₀ hr.ne', sub_sub_cancel]⟩

theorem modifiedAlg2Step_eq_alg2Step (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) {r : ℝ}
    (hr : 0 < r) (s : H₂ × H₁ × H₂) : modifiedAlg2Step Φ Λ ℓ r s = alg2Step Φ Λ ℓ r s := by
  obtain ⟨hu, huStar⟩ := modifiedAlg2_eq_alg2 hΦ hconv hlsc Λ hr s.1 (alg2StepA Λ ℓ r s.1 s.2.2)
  rw [modifiedAlg2Step_def, alg2Step_def]; exact Prod.ext hu (Prod.ext rfl (by rw [← hu, huStar]))

theorem eq_modifiedAlg2StepB_iff_isMin {r : ℝ} (hr : 0 < r) (uBar v : H₂) :
    v = modifiedAlg2StepB Φ r uBar ↔ ∀ z : H₂, Φ v + ((‖v - r • uBar‖ ^ 2 / (2 * r) : ℝ) :
      EReal) ≤ Φ z + ((‖z - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) := by
  have hτ := Real.toNNReal_pos.2 hr; rw [modifiedAlg2StepB_def,
    eq_proximalMap_iff_mem_moreauYosidaResolvent hΦ hconv hlsc hτ,
    mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  simp only [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, Real.coe_toNNReal r hr.le,
    norm_sub_rev (r • uBar)]

theorem isMin_modifiedAlg2StepB {r : ℝ} (hr : 0 < r) (uBar : H₂) : IsMinOn (fun z : H₂ ↦ Φ z +
    ((‖z - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal)) univ (modifiedAlg2StepB Φ r uBar) :=
  isMinOn_univ_iff.2 ((eq_modifiedAlg2StepB_iff_isMin hΦ hconv hlsc hr uBar _).1 rfl)

theorem eq_modifiedAlg2StepB_iff_isMin_scaled {r : ℝ} (hr : 0 < r) (uBar v : H₂) :
    v = modifiedAlg2StepB Φ r uBar ↔ IsMinOn
      (fun z : H₂ ↦ (2 : EReal) * Φ z + ((r⁻¹ * ‖z - r • uBar‖ ^ 2 : ℝ) : EReal)) univ v := by
  have h2 (w : H₂) : ((2 : ℝ) : EReal) * (Φ w + ((‖w - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal)) =
      ((2 : ℝ) : EReal) * Φ w + ((r⁻¹ * ‖w - r • uBar‖ ^ 2 : ℝ) : EReal) := by
    induction Φ w using EReal.rec <;> simp [EReal.coe_mul_bot_of_pos two_pos,
      EReal.coe_mul_top_of_pos two_pos, ← EReal.coe_add, ← EReal.coe_mul]; field_simp [hr.ne']
  rw [eq_modifiedAlg2StepB_iff_isMin hΦ hconv hlsc hr uBar v, isMinOn_univ_iff]
  exact forall_congr' fun z ↦ by rw [← EReal.coe_mul_le_coe_mul_iff two_pos, h2, h2]; rfl

theorem alg2_fixed_iff_isAugSplitSaddle (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) {r : ℝ}
    (hr : 0 < r) (u : H₂) (p : H₁) (uStar : H₂) : (IsAlg2StepA Λ ℓ r u uStar p ∧
      uStar = alg2StepB Φ r (alg2Bar Λ r u p) ∧ u = alg2StepC Λ r u p uStar) ↔
      IsAugSplitSaddle Φ Λ ℓ r u p uStar := by
  have hτ := Real.toNNReal_pos.2 (inv_pos.2 hr)
  have hp := isProper_fenchelConjugate_innerₗ hΦ hconv hlsc
  have hc := convex_epigraph_fenchelConjugate (innerₗ H₂) Φ
  have hprox (hv : uStar = Λ p) :
      uStar = alg2StepB Φ r (alg2Bar Λ r u p) ↔ u ∈ subdifferential (innerₗ H₂) (fc Φ) uStar := by
    rw [hv, alg2StepB_def, eq_proximalMap_iff_mem_moreauYosidaResolvent hp hc
      (lowerSemicontinuous_fenchelConjugate_innerₗ Φ) hτ,
      mem_moreauYosidaResolvent_iff_mem_subdifferential hp hc hτ, alg2Bar_def,
      add_sub_cancel_left, Real.coe_toNNReal r⁻¹ (inv_nonneg.2 hr.le), inv_inv,
      smul_inv_smul₀ hr.ne']
  have hid ψ : r * ⟪Λ p - r⁻¹ • u, Λ ψ⟫_ℝ = r * ⟪Λ p, Λ ψ⟫_ℝ - ⟪u, Λ ψ⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, mul_sub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [← isDualSplitSaddle_iff_isAugSplitSaddle hr.le, isDualSplitSaddle_iff_kkt]
  refine ⟨fun ⟨hA, hB, hC⟩ ↦ ?_, fun ⟨hsub, hu, hl⟩ ↦ ⟨fun ψ ↦ by rw [hu, hid, hl]; ring,
    (hprox hu).2 hsub, by simp [hu]⟩⟩
  have hu : uStar = Λ p := (sub_eq_zero.1 ((smul_eq_zero.1 (left_eq_add.1 hC)).resolve_left
    hr.ne')).symm; exact ⟨(hprox hu).1 hB, hu, fun ψ ↦ by
    have hp := hA ψ; rw [hu, hid] at hp; linarith⟩

theorem modifiedAlg2_fixed_iff_isAugSplitSaddle (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁) {r : ℝ}
    (hr : 0 < r) (u : H₂) (p : H₁) (uStar : H₂) : (IsAlg2StepA Λ ℓ r u uStar p ∧
      u = modifiedAlg2StepB Φ r (alg2Bar Λ r u p) ∧
      uStar = modifiedAlg2StepC r (alg2Bar Λ r u p) u) ↔ IsAugSplitSaddle Φ Λ ℓ r u p uStar := by
  obtain ⟨hu, huStar⟩ := modifiedAlg2_eq_alg2 hΦ hconv hlsc Λ hr u p
  rw [← alg2_fixed_iff_isAugSplitSaddle hΦ hconv hlsc Λ ℓ hr u p uStar]
  refine ⟨fun ⟨hA, hB, hC⟩ ↦ ?_, fun ⟨hA, hB, hC⟩ ↦ ?_⟩
  · have hst : uStar = alg2StepB Φ r (alg2Bar Λ r u p) := by rw [hC]; nth_rw 2 [hB]; rw [huStar]
    exact ⟨hA, hst, by nth_rw 1 [hB]; rw [hu, ← hst]⟩
  · have hB' : u = modifiedAlg2StepB Φ r (alg2Bar Λ r u p) := by nth_rw 1 [hC]; rw [hB, ← hu]
    exact ⟨hA, hB', by rw [hB, ← huStar, ← hB']⟩
end MoreauSection
end NormedDomain
section HilbertDomain
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
theorem isAlg2StepA_iff_adjoint_eq [CompleteSpace H₂] (Λ : H₁ →L[ℝ] H₂) (ℓ : StrongDual ℝ H₁)
    (r : ℝ) (u uStar : H₂) (pNext : H₁) : IsAlg2StepA Λ ℓ r u uStar pNext ↔
      r • Λ.adjoint (Λ pNext) = r • Λ.adjoint (uStar - r⁻¹ • u) +
        (InnerProductSpace.toDual ℝ H₁).symm ℓ := by
  rw [isAlg2StepA_iff]; simp only [← ContinuousLinearMap.adjoint_inner_left,
    ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← real_inner_smul_left, ← inner_add_left]
  exact ⟨ext_inner_right ℝ, fun h ψ ↦ congrArg (⟪·, ψ⟫_ℝ) h⟩
section CoerciveStepA
variable {Λ : H₁ →L[ℝ] H₂} (ℓ : StrongDual ℝ H₁) {r : ℝ} (hr : 0 < r)
  (hc : ∃ c : ℝ, 0 < c ∧ ∀ p : H₁, c * ‖p‖ ≤ ‖Λ p‖)
include hr hc
/-- **Existence and uniqueness for ALG2 Step A via Lax–Milgram.** -/
theorem existsUnique_isAlg2StepA (u uStar : H₂) :
    ∃! pNext : H₁, IsAlg2StepA Λ ℓ r u uStar pNext := by
  obtain ⟨c, hcp, hcb⟩ := hc
  have hcoerc : IsCoercive (r • ((innerSL ℝ (E := H₂)).bilinearComp Λ Λ)) :=
    ⟨r * c ^ 2, mul_pos hr (sq_pos_of_pos hcp), fun p ↦ by
      change r * ⟪Λ p, Λ p⟫_ℝ ≥ r * c ^ 2 * ‖p‖ * ‖p‖; rw [real_inner_self_eq_norm_sq]
      nlinarith [mul_self_le_mul_self (mul_nonneg hcp.le (norm_nonneg p)) (hcb p)]⟩
  let e := hcoerc.continuousLinearEquivOfBilin; let rhs := (InnerProductSpace.toDual ℝ H₁).symm
    (r • ((innerSL ℝ (uStar - r⁻¹ • u)).comp Λ) + ℓ)
  have hrhs (ψ : H₁) : ⟪rhs, ψ⟫_ℝ = r * ⟪uStar - r⁻¹ • u, Λ ψ⟫_ℝ + ℓ ψ := by
    dsimp only [rhs]; rw [InnerProductSpace.toDual_symm_apply]
    simp [inner_sub_left, real_inner_smul_left]
  refine ⟨e.symm rhs, fun ψ ↦ (hcoerc.continuousLinearEquivOfBilin_apply (e.symm rhs) ψ).symm.trans
    ((congrArg (⟪·, ψ⟫_ℝ) (e.apply_symm_apply rhs)).trans (hrhs ψ)), fun p hp ↦ e.injective (by
      rw [e.apply_symm_apply]; exact ext_inner_right ℝ fun ψ ↦
        (hcoerc.continuousLinearEquivOfBilin_apply p ψ).trans ((hp ψ).trans (hrhs ψ).symm))⟩

theorem isAlg2StepA_alg2StepA u uStar : IsAlg2StepA Λ ℓ r u uStar (alg2StepA Λ ℓ r u uStar) := by
  have hex := existsUnique_isAlg2StepA ℓ hr hc u uStar
  rw [alg2StepA_def]; simp only [hex, ↓reduceDIte]; exact hex.exists.choose_spec

theorem eq_alg2StepA_iff u uStar pNext : pNext = alg2StepA Λ ℓ r u uStar ↔
    IsAlg2StepA Λ ℓ r u uStar pNext := have hA := isAlg2StepA_alg2StepA ℓ hr hc u uStar
  ⟨fun h ↦ h ▸ hA, fun h ↦ (existsUnique_isAlg2StepA ℓ hr hc u uStar).unique h hA⟩
end CoerciveStepA
section HilbertFixed
variable [CompleteSpace H₂] {Φ : H₂ → EReal} (hΦ : IsProper Φ)
  (hconv : Convex ℝ {q : H₂ × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ) {Λ : H₁ →L[ℝ] H₂}
  (ℓ : StrongDual ℝ H₁) {r : ℝ} (hr : 0 < r) (hc : ∃ c : ℝ, 0 < c ∧ ∀ p : H₁, c * ‖p‖ ≤ ‖Λ p‖)
include hΦ hconv hlsc hr hc
theorem alg2Step_eq_self_iff_isAugSplitSaddle (s : H₂ × H₁ × H₂) :
    alg2Step Φ Λ ℓ r s = s ↔ IsAugSplitSaddle Φ Λ ℓ r s.1 s.2.1 s.2.2 := by
  rw [← alg2_fixed_iff_isAugSplitSaddle hΦ hconv hlsc Λ ℓ hr s.1 s.2.1 s.2.2, alg2Step_def,
    Prod.ext_iff, Prod.ext_iff]; refine ⟨fun ⟨hC, hA, hB⟩ ↦ ?_, fun ⟨hA, hB, hC⟩ ↦ ?_⟩
  · dsimp only at hC hA hB; rw [hA] at hB hC; rw [hB] at hC
    exact ⟨(eq_alg2StepA_iff ℓ hr hc _ _ _).1 hA.symm, hB.symm, hC.symm⟩
  · rw [← (eq_alg2StepA_iff ℓ hr hc _ _ _).2 hA, ← hB, ← hC]; exact ⟨rfl, rfl, rfl⟩

theorem modifiedAlg2Step_eq_self_iff_isAugSplitSaddle (s : H₂ × H₁ × H₂) :
    modifiedAlg2Step Φ Λ ℓ r s = s ↔ IsAugSplitSaddle Φ Λ ℓ r s.1 s.2.1 s.2.2 := by
  rw [modifiedAlg2Step_eq_alg2Step hΦ hconv hlsc Λ ℓ hr s,
    alg2Step_eq_self_iff_isAugSplitSaddle hΦ hconv hlsc ℓ hr hc s]
end HilbertFixed
end HilbertDomain
/-! ### 5. Two-dimensional Euclidean non-vacuity and sharpness witness -/
/-- **Concrete two-dimensional Euclidean non-vacuity and sharpness witness.** -/
theorem exists_nontrivial_primalDualSplitting : ∃ (Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2)) (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (Φ : EuclideanSpace ℝ (Fin 2) → EReal) (r : ℝ) (u₀ p₀ uStar₀ : EuclideanSpace ℝ (Fin 2)),
    Λ ≠ 0 ∧ (∃ c : ℝ, 0 < c ∧ ∀ p, c * ‖p‖ ≤ ‖Λ p‖) ∧ ℓ ≠ 0 ∧ IsProper Φ ∧
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | Φ q.1 ≤ q.2} ∧ LowerSemicontinuous Φ ∧
    0 < r ∧ u₀ ≠ 0 ∧ p₀ ≠ 0 ∧ uStar₀ ≠ 0 ∧ IsPrimalSaddle Φ Λ ℓ u₀ p₀ ∧
    IsDualSplitSaddle Φ Λ ℓ u₀ p₀ uStar₀ ∧ IsAugSplitSaddle Φ Λ ℓ r u₀ p₀ uStar₀ ∧
    ¬ IsPrimalSaddle Φ Λ ℓ 0 p₀ ∧ ¬ IsAugSplitSaddle Φ Λ ℓ r 0 p₀ uStar₀ ∧
    alg2Step Φ Λ ℓ r (u₀, p₀, uStar₀) = (u₀, p₀, uStar₀) ∧ alg2StepA Λ ℓ r 0 0 = u₀ ∧
    modifiedAlg2Step Φ Λ ℓ r (0, p₀, 0) = alg2Step Φ Λ ℓ r (0, p₀, 0) ∧
    modifiedAlg2StepB Φ r (alg2Bar Λ r 0 p₀) ≠ alg2StepB Φ r (alg2Bar Λ r 0 p₀) := by
  let E := EuclideanSpace ℝ (Fin 2); let Λ := ContinuousLinearMap.id ℝ E
  let u₀ : E := WithLp.toLp 2 ![1, 2]; let p₀ : E := (2 : ℝ) • u₀
  let ℓ := InnerProductSpace.toDual ℝ E u₀; let Φ : E → EReal := fun z ↦ ((‖z‖ ^ 2 : ℝ) : EReal)
  have hu₀ : u₀ ≠ 0 := fun h ↦ by simpa [u₀] using congrArg (fun x : E ↦ x 0) h
  have hprop : IsProper Φ := isProper_coe _; have hlsc : LowerSemicontinuous Φ :=
    (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous
  have hconv : Convex ℝ {q : E × ℝ | Φ q.1 ≤ q.2} := by
    convert (convex_epigraph_coe_mul_iff (zero_lt_two' ℝ)
      (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal))).2 convex_epigraph_half_norm_sq using 4 with q
    dsimp only [Φ]; rw [← EReal.coe_mul]; congr 1; ring
  have hprimal : IsPrimalSaddle Φ Λ ℓ u₀ p₀ := isPrimalSaddle_iff_kkt.2 ⟨by
    rw [mem_subdifferential_coe_iff]; intro z; simp [Λ, p₀]
    linarith [sq_nonneg ‖z - u₀‖, norm_sub_sq_real z u₀], fun _ ↦ by simp [Λ, ℓ]⟩
  have hdual := (isPrimalSaddle_and_eq_iff_isDualSplitSaddle hprop hconv hlsc Λ ℓ u₀ p₀ p₀).1
    ⟨hprimal, rfl⟩
  have haug := (isDualSplitSaddle_iff_isAugSplitSaddle zero_le_one u₀ p₀ p₀).1 hdual
  have hco : ∃ c : ℝ, 0 < c ∧ ∀ p : E, c * ‖p‖ ≤ ‖Λ p‖ := ⟨1, zero_lt_one, fun p ↦ by simp [Λ]⟩
  have hℓu : ℓ u₀ ≠ 0 := ne_of_eq_of_ne (real_inner_self_eq_norm_sq u₀)
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hu₀))
  refine ⟨Λ, ℓ, Φ, 1, u₀, p₀, p₀, fun h ↦ hu₀ (congrArg (· u₀) h), hco, fun h ↦ hℓu (by simp [h]),
    hprop, hconv, hlsc, zero_lt_one, hu₀, smul_ne_zero two_ne_zero hu₀,
    smul_ne_zero two_ne_zero hu₀, hprimal, hdual, haug,
    fun h ↦ hℓu (by simpa [Λ] using ((isPrimalSaddle_iff_kkt.1 h).2 u₀).symm),
    fun h ↦ hℓu (by simpa [Λ] using ((isAugSplitSaddle_iff_kkt zero_le_one).1 h).2.2 u₀ |>.symm),
    (alg2Step_eq_self_iff_isAugSplitSaddle hprop hconv hlsc ℓ zero_lt_one hco (u₀, p₀, p₀)).2 haug,
    ((eq_alg2StepA_iff ℓ zero_lt_one hco 0 0 u₀).2 (fun _ ↦ by simp [Λ, ℓ])).symm,
    modifiedAlg2Step_eq_alg2Step hprop hconv hlsc Λ ℓ zero_lt_one (0, p₀, 0), fun heq ↦ ?_⟩
  have h2 := (modifiedAlg2_eq_alg2 hprop hconv hlsc Λ zero_lt_one 0 p₀).2
  rw [← heq, show alg2Bar Λ 1 0 p₀ = p₀ by simp [Λ], modifiedAlg2StepC_def, inv_one, one_smul] at h2
  have hmin := (eq_modifiedAlg2StepB_iff_isMin hprop hconv hlsc zero_lt_one p₀ u₀).1
    (smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0) ((eq_add_of_sub_eq h2).trans
      (two_smul ℝ _).symm)) ((2 / 3 : ℝ) • u₀)
  simp only [Φ, p₀, one_smul, mul_one, show u₀ - (2 : ℝ) • u₀ = -u₀ by module, norm_neg, ← sub_smul,
    ← EReal.coe_add, EReal.coe_le_coe_iff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hmin
  norm_num at hmin; nlinarith [sq_pos_of_pos (norm_pos_iff.2 hu₀)]
end AugmentedLagrangian
end
