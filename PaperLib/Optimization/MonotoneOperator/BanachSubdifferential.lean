/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BrondstedRockafellar

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Maximal Monotonicity of Convex Subdifferentials on Banach Spaces

Set-valued operators $T : E \to \mathcal{P}(E^*)$ from a real topological vector space $E$ into
its continuous dual $E^* = \mathrm{StrongDual}\;\mathbb{R}\;E$ carry the canonical dual monotonicity
relation $0 \le (p_2 - p_1)(x_2 - x_1)$ whenever $p_1 \in T(x_1)$ and $p_2 \in T(x_2)$. The
convex subdifferential $\partial f$ of any extended-real functional
$f : E \to \overline{\mathbb{R}}$ is unconditionally monotone
(`MonotoneOperator.isDualSetMonotone_subdifferential`), and maximality cannot be strictly enlarged
by any monotone operator (`MonotoneOperator.IsDualMaximalMonotone.eq_of_subset`).

On any real Banach space $E$, Rockafellar's (1970) theorem establishes that $\partial f$ is
maximally monotone whenever $f$ is proper, lower semicontinuous, and has convex real epigraph
(`MonotoneOperator.isDualMaximalMonotone_subdifferential`). The proof reduces to $(0, 0)$ by
primal-dual translation, regularizes by $\varphi(z) = h(z) + \|z\|^2 / 2$, proves $\varphi$ is
bounded below via `TauCeti.exists_affine_le_of_lt`, locates a sub-level gap
$\inf \varphi < \varphi(0)$ separated by an open ball $B(0, r)$ from lower semicontinuity,
extracts a small-slope exact subgradient $w \in \partial \varphi(y)$ with $\|w\| < r \le \|y\|$ via
`TauCeti.brondsted_rockafellar`, and splits $w = q + \xi$ via
`TauCeti.subdifferential_add_coe_of_continuous` to derive $0 \le q(y) < 0$.

## Main declarations

- `MonotoneOperator.IsDualSetMonotone`, `MonotoneOperator.isDualSetMonotone_def`,
  `MonotoneOperator.isDualSetMonotone_iff`, `MonotoneOperator.isDualSetMonotone_subdifferential`:
  duality-paired monotonicity for $T : E \to \mathcal{P}(E^*)$ and unconditional monotonicity of
  convex subdifferentials.
- `MonotoneOperator.IsDualMaximalMonotone`, `MonotoneOperator.isDualMaximalMonotone_def`,
  `MonotoneOperator.isDualMaximalMonotone_iff`,
  `MonotoneOperator.IsDualMaximalMonotone.isDualSetMonotone`,
  `MonotoneOperator.IsDualMaximalMonotone.mem_of_monotone`,
  `MonotoneOperator.IsDualMaximalMonotone.eq_of_subset`:
  maximal monotonicity into `StrongDual ℝ E` and non-extendability among monotone operators.
- `MonotoneOperator.isDualMaximalMonotone_subdifferential`:
  Rockafellar's (1970) Banach-space maximal monotonicity theorem for proper, lower semicontinuous,
  convex-epigraph functionals.
- `MonotoneOperator.subdifferential_eq_of_subset_subdifferential`:
  equality of subdifferentials under pointwise inclusion.
- `MonotoneOperator.isDualMaximalMonotone_subdifferential_half_norm_sq`,
  `MonotoneOperator.jumpNonposRay`, `MonotoneOperator.isProper_jumpNonposRay`,
  `MonotoneOperator.convex_epigraph_jumpNonposRay`,
  `MonotoneOperator.not_lowerSemicontinuous_jumpNonposRay`,
  `MonotoneOperator.not_isDualMaximalMonotone_subdifferential_jumpNonposRay`:
  positive Banach-space quadratic-energy witness and sharpness counterexample on $\mathbb{R}$ when
  lower semicontinuity is omitted.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace MonotoneOperator

/-! ### Dual-Paired Monotonicity and Maximal Monotonicity -/

section DualMonotonicity

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- A set-valued operator `T : E → Set (StrongDual ℝ E)` on a real topological vector space is
*monotone* if `0 ≤ (p₂ - p₁) (x₂ - x₁)` for all `p₁ ∈ T x₁` and `p₂ ∈ T x₂`. -/
def IsDualSetMonotone (T : E → Set (StrongDual ℝ E)) : Prop :=
  ∀ ⦃x₁ x₂ : E⦄ ⦃p₁ p₂ : StrongDual ℝ E⦄,
    p₁ ∈ T x₁ → p₂ ∈ T x₂ → 0 ≤ (p₂ - p₁) (x₂ - x₁)

/-- Definitional unfolding of `MonotoneOperator.IsDualSetMonotone`. -/
theorem isDualSetMonotone_def (T : E → Set (StrongDual ℝ E)) :
    IsDualSetMonotone T ↔
      ∀ ⦃x₁ x₂ : E⦄ ⦃p₁ p₂ : StrongDual ℝ E⦄,
        p₁ ∈ T x₁ → p₂ ∈ T x₂ → 0 ≤ (p₂ - p₁) (x₂ - x₁) :=
  Iff.rfl

/-- Characterization of `MonotoneOperator.IsDualSetMonotone`. -/
@[simp, grind =]
theorem isDualSetMonotone_iff {T : E → Set (StrongDual ℝ E)} :
    IsDualSetMonotone T ↔
      ∀ ⦃x₁ x₂ : E⦄ ⦃p₁ p₂ : StrongDual ℝ E⦄,
        p₁ ∈ T x₁ → p₂ ∈ T x₂ → 0 ≤ (p₂ - p₁) (x₂ - x₁) :=
  Iff.rfl

/-- The convex subdifferential `TauCeti.subdifferential (topDualPairing ℝ E).flip f` of any
extended-real function `f : E → EReal` is unconditionally monotone into `StrongDual ℝ E`. -/
theorem isDualSetMonotone_subdifferential (f : E → EReal) :
    IsDualSetMonotone (TauCeti.subdifferential (topDualPairing ℝ E).flip f) := by
  intro x₁ x₂ p₁ p₂ hp₁ hp₂
  have hle := TauCeti.apply_le_apply_of_mem_subdifferential (topDualPairing ℝ E).flip hp₁ hp₂
  simp only [LinearMap.flip_apply, topDualPairing_apply, sub_apply] at hle ⊢
  linarith

/-- A set-valued operator `T : E → Set (StrongDual ℝ E)` is *maximally monotone* if it is
monotone and every pair `(x₀, p₀)` monotonically related to the graph of `T` belongs to `T x₀`. -/
def IsDualMaximalMonotone (T : E → Set (StrongDual ℝ E)) : Prop :=
  IsDualSetMonotone T ∧
    ∀ ⦃x₀ : E⦄ ⦃p₀ : StrongDual ℝ E⦄,
      (∀ ⦃y : E⦄ ⦃q : StrongDual ℝ E⦄, q ∈ T y → 0 ≤ (q - p₀) (y - x₀)) → p₀ ∈ T x₀

/-- Definitional unfolding of `MonotoneOperator.IsDualMaximalMonotone`. -/
theorem isDualMaximalMonotone_def (T : E → Set (StrongDual ℝ E)) :
    IsDualMaximalMonotone T ↔
      IsDualSetMonotone T ∧
        ∀ ⦃x₀ : E⦄ ⦃p₀ : StrongDual ℝ E⦄,
          (∀ ⦃y : E⦄ ⦃q : StrongDual ℝ E⦄, q ∈ T y → 0 ≤ (q - p₀) (y - x₀)) → p₀ ∈ T x₀ :=
  Iff.rfl

/-- Characterization of `MonotoneOperator.IsDualMaximalMonotone`. -/
@[simp, grind =]
theorem isDualMaximalMonotone_iff {T : E → Set (StrongDual ℝ E)} :
    IsDualMaximalMonotone T ↔
      IsDualSetMonotone T ∧
        ∀ ⦃x₀ : E⦄ ⦃p₀ : StrongDual ℝ E⦄,
          (∀ ⦃y : E⦄ ⦃q : StrongDual ℝ E⦄, q ∈ T y → 0 ≤ (q - p₀) (y - x₀)) → p₀ ∈ T x₀ :=
  Iff.rfl

/-- Every maximally monotone operator into `StrongDual ℝ E` is monotone. -/
theorem IsDualMaximalMonotone.isDualSetMonotone {T : E → Set (StrongDual ℝ E)}
    (hT : IsDualMaximalMonotone T) : IsDualSetMonotone T :=
  hT.1

/-- Maximality criterion for `MonotoneOperator.IsDualMaximalMonotone`: if `(x₀, p₀)` is
monotonically related to every pair in the graph of `T`, then `p₀ ∈ T x₀`. -/
theorem IsDualMaximalMonotone.mem_of_monotone {T : E → Set (StrongDual ℝ E)}
    (hT : IsDualMaximalMonotone T) {x₀ : E} {p₀ : StrongDual ℝ E}
    (h : ∀ ⦃y : E⦄ ⦃q : StrongDual ℝ E⦄, q ∈ T y → 0 ≤ (q - p₀) (y - x₀)) : p₀ ∈ T x₀ :=
  hT.2 h

/-- A maximally monotone operator `T₁ : E → Set (StrongDual ℝ E)` cannot be strictly extended by
any monotone operator `T₂`: if `T₁ x ⊆ T₂ x` for every `x`, then `T₁ = T₂`. -/
theorem IsDualMaximalMonotone.eq_of_subset {T₁ T₂ : E → Set (StrongDual ℝ E)}
    (hT₁ : IsDualMaximalMonotone T₁) (hT₂ : IsDualSetMonotone T₂)
    (hsub : ∀ x, T₁ x ⊆ T₂ x) : T₁ = T₂ := by
  funext x
  ext p
  exact ⟨fun hp ↦ hsub x hp, fun hp ↦ hT₁.2 fun _ _ hq ↦ hT₂ hp (hsub _ hq)⟩

end DualMonotonicity

/-! ### Private Helpers for Rockafellar's Banach-Space Proof -/

section PrivateHelpers

private lemma convex_epigraph_comp_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (x₀ : E) :
    Convex ℝ {p : E × ℝ | f (x₀ + p.1) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hcomb : x₀ + (a • p.1 + b • q.1) = a • (x₀ + p.1) + b • (x₀ + q.1) := by
    calc x₀ + (a • p.1 + b • q.1)
        = (a + b) • x₀ + (a • p.1 + b • q.1) := by rw [hab, one_smul]
      _ = a • (x₀ + p.1) + b • (x₀ + q.1) := by module
  rw [hcomb]
  simpa only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] using hf (x := (x₀ + p.1, p.2)) (y := (x₀ + q.1, q.2)) hp hq ha hb hab

private lemma mem_subdifferential_comp_add_iff {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] {f : E → EReal} {x₀ y : E} {r : StrongDual ℝ E} :
    r ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ f (x₀ + z)) y ↔
      r ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip f (x₀ + y) := by
  simp only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x' ↦ ?_, fun h z ↦ ?_⟩
  · simpa only [sub_sub, add_comm x₀ y, add_sub_cancel] using h (x' - x₀)
  · simpa only [add_sub_add_left_eq_sub] using h (x₀ + z)

private lemma convexOn_half_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun z : E ↦ ‖z‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  have hconv_sq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  linarith

private lemma convex_epigraph_add_coe_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → EReal} {u : E → ℝ} (hh_bot : ∀ z, h z ≠ ⊥)
    (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hu_conv : ConvexOn ℝ Set.univ u) :
    Convex ℝ {p : E × ℝ | h p.1 + (u p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hp_top : h p.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hp
    exact EReal.coe_ne_top p.2 (top_le_iff.1 hp)
  have hq_top : h q.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hq
    exact EReal.coe_ne_top q.2 (top_le_iff.1 hq)
  have hp_real : (h p.1).toReal + u p.1 ≤ p.2 := by
    rw [← EReal.coe_toReal hp_top (hh_bot p.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
    exact hp
  have hq_real : (h q.1).toReal + u q.1 ≤ q.2 := by
    rw [← EReal.coe_toReal hq_top (hh_bot q.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
    exact hq
  have hh_comb := TauCeti.le_coe_of_convex_epigraph hh_conv hp_top hq_top ha hb hab
  have hu_comb : u (a • p.1 + b • q.1) ≤ a * u p.1 + b * u q.1 := by
    simpa only [smul_eq_mul] using hu_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  refine le_trans (add_le_add hh_comb (EReal.coe_le_coe_iff.2 hu_comb)) ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith

private lemma subdifferential_half_norm_sq_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {y : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) y) :
    ξ y = ‖y‖ ^ 2 := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip
    (fun z : E ↦ ‖z‖ ^ 2 / 2)).1 hξ
  simp only [LinearMap.flip_apply, topDualPairing_apply] at hsub
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := ε / (‖y‖ ^ 2 + 1)
    have ht_pos : 0 < t := by positivity
    have htest := hsub ((1 + t) • y)
    have hdiff : (1 + t) • y - y = t • y := by module
    have hnorm : ‖(1 + t) • y‖ = (1 + t) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    rw [hdiff, map_smul, smul_eq_mul, hnorm] at htest
    have hquad : t * ξ y ≤ t * ‖y‖ ^ 2 + t ^ 2 / 2 * ‖y‖ ^ 2 := by linarith
    have hdiv : ξ y ≤ ‖y‖ ^ 2 + t / 2 * ‖y‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hquad (inv_nonneg.2 ht_pos.le),
        mul_inv_cancel₀ ht_pos.ne']
    have htail : t / 2 * ‖y‖ ^ 2 ≤ ε := by
      have hle : t * ‖y‖ ^ 2 ≤ ε := by
        simp only [t, div_mul_eq_mul_div]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖y‖]
      nlinarith [sq_nonneg ‖y‖]
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min 1 (ε / (‖y‖ ^ 2 + 1))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    have hδ_le : δ ≤ 1 := min_le_left _ _
    have htest := hsub ((1 - δ) • y)
    have hdiff : (1 - δ) • y - y = (-δ) • y := by module
    have hnorm : ‖(1 - δ) • y‖ = (1 - δ) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hδ_le)]
    rw [hdiff, map_smul, smul_eq_mul, hnorm] at htest
    have hquad : δ * ‖y‖ ^ 2 - δ ^ 2 / 2 * ‖y‖ ^ 2 ≤ δ * ξ y := by linarith
    have hdiv : ‖y‖ ^ 2 - δ / 2 * ‖y‖ ^ 2 ≤ ξ y := by
      have hm := mul_le_mul_of_nonneg_left hquad (inv_nonneg.2 hδ_pos.le)
      have h1 : δ⁻¹ * (δ * ‖y‖ ^ 2 - δ ^ 2 / 2 * ‖y‖ ^ 2) = ‖y‖ ^ 2 - δ / 2 * ‖y‖ ^ 2 := by
        field_simp [hδ_pos.ne']
      have h2 : δ⁻¹ * (δ * ξ y) = ξ y := by field_simp [hδ_pos.ne']
      linarith
    have htail : δ / 2 * ‖y‖ ^ 2 ≤ ε := by
      have hle1 : δ ≤ ε / (‖y‖ ^ 2 + 1) := min_le_right _ _
      have hle2 : δ * ‖y‖ ^ 2 ≤ ε := by
        calc δ * ‖y‖ ^ 2 ≤ (ε / (‖y‖ ^ 2 + 1)) * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
          _ ≤ ε := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
      nlinarith [sq_nonneg ‖y‖]
    linarith

end PrivateHelpers

/-! ### Rockafellar's (1970) Banach-Space Maximal Monotonicity Theorem -/

section BanachMaximalMonotonicity

/-- **Rockafellar's (1970) Banach-space maximal monotonicity theorem.** On a real Banach space `E`,
the convex subdifferential `TauCeti.subdifferential (topDualPairing ℝ E).flip f` of any proper,
lower semicontinuous functional `f : E → EReal` with convex real epigraph is maximally monotone. -/
theorem isDualMaximalMonotone_subdifferential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → EReal} (hf_prop : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    IsDualMaximalMonotone (TauCeti.subdifferential (topDualPairing ℝ E).flip f) := by
  refine ⟨isDualSetMonotone_subdifferential f, fun x₀ p₀ hmono ↦ ?_⟩
  by_contra hp₀
  -- Step 1: reduce `(x₀, p₀)` to `(0, 0)` via `h z := f (x₀ + z) - p₀ z`.
  let h : E → EReal := fun z ↦ f (x₀ + z) - (p₀ z : EReal)
  have hh_bot : ∀ z, h z ≠ ⊥ := fun z ↦ by
    simpa only [h, sub_eq_add_neg, ← EReal.coe_neg, ne_eq, EReal.add_eq_bot_iff,
      EReal.coe_ne_bot, or_false] using hf_prop.ne_bot (x₀ + z)
  have hh_prop : TauCeti.IsProper h := by
    obtain ⟨x₁, hx₁⟩ := hf_prop.exists_ne_top
    refine TauCeti.isProper_iff.2 ⟨hh_bot, x₁ - x₀, ?_⟩
    dsimp only [h]
    rw [show x₀ + (x₁ - x₀) = x₁ by abel, sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top hx₁ (EReal.coe_ne_top _)
  have hh_lsc : LowerSemicontinuous h := by
    have hlsc_shift : LowerSemicontinuous (fun z ↦ f (x₀ + z)) :=
      hlsc.comp (continuous_const.add continuous_id)
    simpa only [h, Function.comp_apply, Pi.neg_apply, EReal.coe_neg, ← sub_eq_add_neg] using
      hlsc_shift.add' (continuous_coe_real_ereal.comp p₀.continuous.neg).lowerSemicontinuous
        fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2} :=
    (TauCeti.convex_epigraph_sub_dual_iff (fun z ↦ f (x₀ + z)) p₀).2
      (convex_epigraph_comp_add hf_conv x₀)
  have hh_sub_iff (y : E) (q : StrongDual ℝ E) :
      q ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip h y ↔
        q + p₀ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip f (x₀ + y) :=
    (TauCeti.mem_subdifferential_sub_dual_iff (f := fun z ↦ f (x₀ + z))).trans
      mem_subdifferential_comp_add_iff
  have hh_mono : ∀ ⦃y : E⦄ ⦃q : StrongDual ℝ E⦄,
      q ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip h y → 0 ≤ q y := fun y q hq ↦ by
    have hq' := hmono ((hh_sub_iff y q).1 hq)
    simpa only [add_sub_cancel_right, add_sub_cancel_left] using hq'
  have hzero_not_mem : (0 : StrongDual ℝ E) ∉
      TauCeti.subdifferential (topDualPairing ℝ E).flip h 0 := fun h0 ↦
    hp₀ (by simpa only [zero_add, add_zero] using (hh_sub_iff 0 0).1 h0)
  -- Step 2: quadratic regularization `φ z := h z + ‖z‖ ^ 2 / 2` and global lower bound.
  let φ : E → EReal := fun z ↦ h z + ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
  have hφ_bot : ∀ z, φ z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hh_bot z, EReal.coe_ne_bot _⟩
  have hφ_prop : TauCeti.IsProper φ := by
    obtain ⟨z₁, hz₁⟩ := hh_prop.exists_ne_top
    exact TauCeti.isProper_iff.2 ⟨hφ_bot, z₁, EReal.add_ne_top hz₁ (EReal.coe_ne_top _)⟩
  have hφ_lsc : LowerSemicontinuous φ :=
    hh_lsc.add' TauCeti.lowerSemicontinuous_half_norm_sq
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} :=
    convex_epigraph_add_coe_of_convexOn hh_bot hh_conv convexOn_half_norm_sq
  have hφ_bdd : ∃ m : ℝ, ∀ z : E, (m : EReal) ≤ φ z := by
    obtain ⟨z₁, r₁, hz₁⟩ := hh_prop.exists_eq_coe
    have hlt : ((r₁ - 1 : ℝ) : EReal) < h z₁ := by
      rw [hz₁, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨ℓ, c₀, hle, -⟩ := TauCeti.exists_affine_le_of_lt hh_conv hh_lsc hh_bot hlt
    refine ⟨c₀ - ‖ℓ‖ ^ 2 / 2, fun z ↦ ?_⟩
    refine le_trans ?_ (add_le_add (hle z) le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hℓ_bound : -‖ℓ‖ * ‖z‖ ≤ ℓ z := by
      have := (neg_le_abs (ℓ z)).trans (ℓ.le_opNorm z)
      linarith [abs_le.1 (ℓ.le_opNorm z)]
    nlinarith [sq_nonneg (‖z‖ - ‖ℓ‖)]
  obtain ⟨m, hm_le⟩ := hφ_bdd
  have hinf_ne_bot : (⨅ z : E, φ z) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (le_iInf hm_le)
  have hinf_ne_top : (⨅ z : E, φ z) ≠ ⊤ := by
    obtain ⟨z₁, hz₁⟩ := hφ_prop.exists_ne_top
    exact ne_top_of_le_ne_top hz₁ (iInf_le φ z₁)
  set infPhi : ℝ := (⨅ z : E, φ z).toReal
  have hinf_coe : (infPhi : EReal) = ⨅ z : E, φ z := EReal.coe_toReal hinf_ne_top hinf_ne_bot
  -- Step 3: strict descent `⨅ z, φ z < φ 0`.
  have hinf_lt_zero : (⨅ z : E, φ z) < φ 0 := by
    rcases eq_or_ne (h 0) ⊤ with h0_top | h0_top
    · have hφ0 : φ 0 = ⊤ := by simp [φ, h0_top]
      exact hφ0 ▸ lt_top_iff_ne_top.2 hinf_ne_top
    · have hnot_all : ¬ ∀ z : E, h 0 ≤ h z := by
        rwa [← TauCeti.zero_mem_subdifferential_iff_forall_le (topDualPairing ℝ E).flip hh_prop 0]
      push Not at hnot_all
      obtain ⟨u, hu⟩ := hnot_all
      have hu_top : h u ≠ ⊤ := ne_top_of_lt hu
      set r₀ : ℝ := (h 0).toReal
      set ru : ℝ := (h u).toReal
      have hr₀ : (r₀ : EReal) = h 0 := EReal.coe_toReal h0_top (hh_bot 0)
      have hru : (ru : EReal) = h u := EReal.coe_toReal hu_top (hh_bot u)
      have hru_lt : ru < r₀ := by rwa [← hr₀, ← hru, EReal.coe_lt_coe_iff] at hu
      set t : ℝ := min (1 / 2 : ℝ) ((r₀ - ru) / (‖u‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.2 hru_lt) (by positivity))
      have ht_le : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have h_tu : h (t • u) ≤ ((r₀ - t * (r₀ - ru) : ℝ) : EReal) := by
        have hconv_tu := TauCeti.le_coe_of_convex_epigraph hh_conv h0_top hu_top
          (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
        have hrhs : (1 - t) * (h 0).toReal + t * (h u).toReal = r₀ - t * (r₀ - ru) := by
          simp only [r₀, ru]; ring
        simpa only [smul_zero, zero_add, hrhs] using hconv_tu
      have hnorm_tu : ‖t • u‖ ^ 2 / 2 = t ^ 2 * (‖u‖ ^ 2 / 2) := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]; ring
      have hφ_tu : φ (t • u) < φ 0 := by
        have hφ0_eq : φ 0 = (r₀ : EReal) := by simp [φ, hr₀]
        rw [hφ0_eq]
        refine (add_le_add h_tu le_rfl).trans_lt ?_
        rw [hnorm_tu, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        have hbound : t * (‖u‖ ^ 2 + 1) ≤ r₀ - ru :=
          (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        nlinarith [sq_nonneg ‖u‖]
      exact (iInf_le φ (t • u)).trans_lt hφ_tu
  -- Step 4: separate the sublevel threshold `c ∈ (infPhi, φ 0)` from `0` by an open ball `B(0, r)`.
  have hinf_lt' : (infPhi : EReal) < φ 0 := hinf_coe.symm ▸ hinf_lt_zero
  obtain ⟨c, hc_gt, hc_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hinf_lt'
  have hc_gt_real : infPhi < c := EReal.coe_lt_coe_iff.1 hc_gt
  have hopen_c : IsOpen (φ ⁻¹' Set.Ioi (c : EReal)) := hφ_lsc.isOpen_preimage (c : EReal)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hopen_c 0 hc_lt
  have hr_norm : ∀ x : E, φ x ≤ (c : EReal) → r ≤ ‖x‖ := fun x hx ↦ by
    by_contra! hlt
    have hmem : x ∈ Metric.ball (0 : E) r := by rwa [Metric.mem_ball, dist_zero_right]
    exact (not_le_of_gt (hr_ball hmem)) hx
  -- Step 5: apply `brondsted_rockafellar` at an `ε`-minimizer `y₀` with `lam = √ε`.
  set ε : ℝ := min ((c - infPhi) / 3) ((r / 2) ^ 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hinf_lt_eps : (⨅ z : E, φ z) < ((infPhi + ε : ℝ) : EReal) := by
    rw [← hinf_coe, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨y₀, hy₀⟩ := iInf_lt_iff.1 hinf_lt_eps
  have hy₀_top : φ y₀ ≠ ⊤ := ne_top_of_lt hy₀
  have hy₀_eps : (0 : StrongDual ℝ E) ∈
      TauCeti.epsSubdifferential (topDualPairing ℝ E).flip φ ε y₀ := by
    refine (TauCeti.zero_mem_epsSubdifferential_iff_isProper (topDualPairing ℝ E).flip
      hφ_prop).2 ⟨hy₀_top, ?_⟩
    rw [← hinf_coe, ← EReal.coe_toReal hy₀_top (hφ_bot y₀), ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hy₀_real : (φ y₀).toReal < infPhi + ε := by
      rwa [← EReal.coe_toReal hy₀_top (hφ_bot y₀), EReal.coe_lt_coe_iff] at hy₀
    linarith
  obtain ⟨y, w, hy_top, hw_sub, -, hw_norm, hy_val⟩ :=
    TauCeti.brondsted_rockafellar hφ_prop hφ_lsc hφ_conv hε_pos (Real.sqrt_pos.2 hε_pos) hy₀_eps
  rw [Real.div_sqrt, sub_zero] at hw_norm
  rw [norm_zero, mul_zero, add_zero] at hy_val
  have hw_lt_r : ‖w‖ < r := by
    have hsq : Real.sqrt ε ≤ r / 2 := by
      calc Real.sqrt ε ≤ Real.sqrt ((r / 2) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = r / 2 := Real.sqrt_sq (by positivity)
    linarith
  have hy_le_c : φ y ≤ (c : EReal) := by
    have hy₀_real : (φ y₀).toReal < infPhi + ε := by
      rwa [← EReal.coe_toReal hy₀_top (hφ_bot y₀), EReal.coe_lt_coe_iff] at hy₀
    have hy_real : (φ y).toReal < c := by
      have h1 := (abs_le.1 hy_val).2
      have h2 : ε ≤ (c - infPhi) / 3 := min_le_left _ _
      linarith
    rw [← EReal.coe_toReal hy_top (hφ_bot y), EReal.coe_le_coe_iff]
    exact hy_real.le
  have hr_le_y : r ≤ ‖y‖ := hr_norm y hy_le_c
  -- Step 6: split `w = q + ξ` via Moreau–Rockafellar and derive `0 ≤ q y < 0`.
  have hsum := TauCeti.subdifferential_add_coe_of_continuous hh_prop hh_conv convexOn_half_norm_sq
    ((continuous_norm.pow 2).div_const 2) y
  have hw_sum : w ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip h y +
      TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) y :=
    hsum ▸ hw_sub
  obtain ⟨q, hq, ξ, hξ, hqξ⟩ := Set.mem_add.1 hw_sum
  have hξy : ξ y = ‖y‖ ^ 2 := subdifferential_half_norm_sq_apply hξ
  have hqy_nonneg : 0 ≤ q y := hh_mono hq
  have hqy_eq : q y = w y - ‖y‖ ^ 2 := by
    have hq_eq : q = w - ξ := eq_sub_of_add_eq hqξ
    rw [hq_eq, sub_apply, hξy]
  have hwy_le : w y ≤ ‖w‖ * ‖y‖ := (le_abs_self (w y)).trans (w.le_opNorm y)
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hr_pos hr_le_y
  nlinarith

/-- **Subdifferential graph equality under inclusion.** On a real Banach space `E`, if
`g : E → EReal` is proper, lower semicontinuous, and has convex real epigraph, and
`f : E → EReal` satisfies `∂g(x) ⊆ ∂f(x)` for all `x : E`, then `∂g = ∂f`. In particular, two
proper, lower semicontinuous, convex-epigraph functionals cannot have strictly nested
subdifferentials. -/
theorem subdifferential_eq_of_subset_subdifferential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : E → EReal}
    (hg_prop : TauCeti.IsProper g) (hlsc_g : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hsub : ∀ x, TauCeti.subdifferential (topDualPairing ℝ E).flip g x ⊆
      TauCeti.subdifferential (topDualPairing ℝ E).flip f x) :
    TauCeti.subdifferential (topDualPairing ℝ E).flip g =
      TauCeti.subdifferential (topDualPairing ℝ E).flip f :=
  (isDualMaximalMonotone_subdifferential hg_prop hlsc_g hg_conv).eq_of_subset
    (isDualSetMonotone_subdifferential f) hsub

end BanachMaximalMonotonicity

/-! ### Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive Banach-space witness:** on any real Banach space `E`, the subdifferential of the
quadratic energy `z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)` is maximally monotone into `StrongDual ℝ E`.
-/
theorem isDualMaximalMonotone_subdifferential_half_norm_sq (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    IsDualMaximalMonotone
      (TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal))) := by
  refine isDualMaximalMonotone_subdifferential
    TauCeti.isProper_half_norm_sq TauCeti.lowerSemicontinuous_half_norm_sq ?_
  convert convexOn_half_norm_sq.convex_epigraph using 1
  ext ⟨z, r⟩
  simp [EReal.coe_le_coe_iff]

/-- Convex function on `ℝ` equal to `0` on `(-∞, 0)`, `1` at `0`, and `⊤` on `(0, ∞)`. This
functional is proper and has convex real epigraph, yet fails lower semicontinuity at `0`. -/
def jumpNonposRay (x : ℝ) : EReal :=
  if x < 0 then (0 : EReal) else if x = 0 then (1 : EReal) else ⊤

/-- Explicit piecewise defining formula for `MonotoneOperator.jumpNonposRay`. -/
theorem jumpNonposRay_def (x : ℝ) :
    jumpNonposRay x = if x < 0 then (0 : EReal) else if x = 0 then (1 : EReal) else ⊤ :=
  rfl

/-- For `x < 0`, `MonotoneOperator.jumpNonposRay x = 0`. -/
@[simp, grind =]
theorem jumpNonposRay_of_neg {x : ℝ} (hx : x < 0) : jumpNonposRay x = 0 :=
  ite_eq_left hx

/-- At `x = 0`, `MonotoneOperator.jumpNonposRay 0 = 1`. -/
@[simp, grind =]
theorem jumpNonposRay_zero : jumpNonposRay 0 = 1 := by
  simp [jumpNonposRay_def]

/-- For `0 < x`, `MonotoneOperator.jumpNonposRay x = ⊤`. -/
@[simp, grind =]
theorem jumpNonposRay_of_pos {x : ℝ} (hx : 0 < x) : jumpNonposRay x = ⊤ := by
  rw [jumpNonposRay_def, ite_eq_right (not_lt.2 hx.le), ite_eq_right hx.ne']

/-- `MonotoneOperator.jumpNonposRay` is proper on `ℝ`. -/
theorem isProper_jumpNonposRay : TauCeti.IsProper jumpNonposRay := by
  refine TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, -1, ?_⟩
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hx]
    · rw [jumpNonposRay_zero, ← EReal.coe_one]; exact EReal.coe_ne_bot 1
    · simp [hx]
  · simp

/-- `MonotoneOperator.jumpNonposRay` has a convex real epigraph in `ℝ × ℝ`. -/
theorem convex_epigraph_jumpNonposRay : Convex ℝ {p : ℝ × ℝ | jumpNonposRay p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hp_le : p.1 ≤ 0 := by
    by_contra! hp_pos
    rw [jumpNonposRay_of_pos hp_pos] at hp
    exact EReal.coe_ne_top p.2 (top_le_iff.1 hp)
  have hq_le : q.1 ≤ 0 := by
    by_contra! hq_pos
    rw [jumpNonposRay_of_pos hq_pos] at hq
    exact EReal.coe_ne_top q.2 (top_le_iff.1 hq)
  have hp_nonneg : 0 ≤ p.2 := by
    rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
    · rw [jumpNonposRay_of_neg hp_lt, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp; exact hp
    · rw [hp_eq, jumpNonposRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at hp; linarith
  have hq_nonneg : 0 ≤ q.2 := by
    rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
    · rw [jumpNonposRay_of_neg hq_lt, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hq; exact hq
    · rw [hq_eq, jumpNonposRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at hq; linarith
  have hx_le : a * p.1 + b * q.1 ≤ 0 := by nlinarith
  rcases lt_or_eq_of_le hx_le with hx_lt | hx_eq
  · rw [jumpNonposRay_of_neg hx_lt, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    nlinarith
  · rw [hx_eq, jumpNonposRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff]
    have hap : a * p.1 = 0 := by nlinarith
    have hbq : b * q.1 = 0 := by nlinarith
    have hp1 : a = 0 ∨ p.1 = 0 := mul_eq_zero.1 hap
    have hq1 : b = 0 ∨ q.1 = 0 := mul_eq_zero.1 hbq
    rcases hp1 with rfl | hp0
    · have hb1 : b = 1 := by linarith
      rw [hb1, one_mul, zero_mul, zero_add] at hx_eq ⊢
      rw [hx_eq, jumpNonposRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at hq
      exact hq
    · rcases hq1 with rfl | hq0
      · have ha1 : a = 1 := by linarith
        rw [ha1, one_mul, zero_mul, add_zero]
        rw [hp0, jumpNonposRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at hp
        exact hp
      · rw [hp0, jumpNonposRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at hp
        rw [hq0, jumpNonposRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at hq
        nlinarith

/-- `MonotoneOperator.jumpNonposRay` is not lower semicontinuous on `ℝ` (failing at `0`). -/
theorem not_lowerSemicontinuous_jumpNonposRay : ¬ LowerSemicontinuous jumpNonposRay := by
  intro hlsc
  have h0 : ((1 / 2 : ℝ) : EReal) < jumpNonposRay 0 := by
    rw [jumpNonposRay_zero, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    norm_num
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.isOpen_iff.1 (hlsc.isOpen_preimage ((1 / 2 : ℝ) : EReal)) 0 h0
  have hmem : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr_pos)]
    linarith
  have hlt := hr_ball hmem
  rw [mem_preimage, mem_Ioi, jumpNonposRay_of_neg (by linarith), ← EReal.coe_zero,
    EReal.coe_lt_coe_iff] at hlt
  norm_num at hlt

/-- **Sharpness counterexample (omitting `LowerSemicontinuous`):** although `jumpNonposRay` is
proper and has convex real epigraph on `ℝ`, its subdifferential fails maximal monotonicity into
`StrongDual ℝ ℝ` because `(0, 0)` is monotonically related to its graph yet `0 ∉ ∂f(0)`. -/
theorem not_isDualMaximalMonotone_subdifferential_jumpNonposRay :
    ¬ IsDualMaximalMonotone
      (TauCeti.subdifferential (topDualPairing ℝ ℝ).flip jumpNonposRay) := by
  intro hmax
  have h0_mem : (0 : StrongDual ℝ ℝ) ∈
      TauCeti.subdifferential (topDualPairing ℝ ℝ).flip jumpNonposRay 0 := by
    refine hmax.mem_of_monotone fun y q hq ↦ ?_
    have hy_le : y ≤ 0 := by
      by_contra! hy_pos
      exact TauCeti.ne_top_of_mem_subdifferential _ hq (jumpNonposRay_of_pos hy_pos)
    have hq_eq : q = 0 := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      have hsub := (TauCeti.mem_subdifferential_iff (topDualPairing ℝ ℝ).flip).1 hq
      have hqm : ∀ w : ℝ, w * q 1 = q w := fun w ↦ by
        conv_rhs => rw [show w = w • (1 : ℝ) by simp, map_smul, smul_eq_mul]
      rcases lt_or_eq_of_le hy_le with hy_lt | rfl
      · have h1 := hsub.2.2 (y - 1)
        have h2 := hsub.2.2 (y / 2)
        rw [jumpNonposRay_of_neg hy_lt, jumpNonposRay_of_neg (by linarith)] at h1
        rw [jumpNonposRay_of_neg hy_lt, jumpNonposRay_of_neg (by linarith)] at h2
        simp only [LinearMap.flip_apply, topDualPairing_apply, sub_sub_cancel_left] at h1 h2
        rw [← hqm (-1)] at h1
        rw [← hqm (y / 2 - y)] at h2
        rw [← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
        have hq1_nonneg : 0 ≤ q 1 := by linarith
        have hq1_nonpos : q 1 ≤ 0 := by nlinarith
        have hq1 : q 1 = 0 := le_antisymm hq1_nonpos hq1_nonneg
        simp [← hqm z, hq1]
      · exfalso
        set ε : ℝ := 1 / (|q 1| + 1)
        have hε_pos : 0 < ε := by positivity
        have h1 := hsub.2.2 (-ε)
        rw [jumpNonposRay_zero, jumpNonposRay_of_neg (neg_lt_zero.2 hε_pos)] at h1
        simp only [LinearMap.flip_apply, topDualPairing_apply, sub_zero] at h1
        rw [← hqm (-ε), ← EReal.coe_one, ← EReal.coe_zero, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1
        have hbound : ε * q 1 ≤ ε * |q 1| :=
          mul_le_mul_of_nonneg_left (le_abs_self (q 1)) hε_pos.le
        have hε_abs : ε * |q 1| < 1 := by
          simp only [ε, one_div]
          rw [inv_mul_lt_one₀ (by positivity)]
          linarith [abs_nonneg (q 1)]
        linarith
    simp [hq_eq]
  have hsub0 := ((TauCeti.mem_subdifferential_iff (topDualPairing ℝ ℝ).flip).1 h0_mem).2.2 (-1)
  rw [jumpNonposRay_zero, jumpNonposRay_of_neg (by norm_num : (-1 : ℝ) < 0),
    LinearMap.flip_apply, topDualPairing_apply, zero_apply,
    EReal.coe_zero, add_zero, ← EReal.coe_one, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub0
  norm_num at hsub0

end Witnesses

end MonotoneOperator

end
