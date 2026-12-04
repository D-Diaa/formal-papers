/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PolyhedralProximal
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.FirstOrder.ProximalGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Strong

/-!
# Operator-Relative Convex Interpolation and Conjugate Smoothness Duality

Point-set first-order interpolation for operator-relative strongly convex functionals on real inner
product and Hilbert spaces (Drori–Teboulle; Taylor–Hendrickx–Glineur; Bousselmi–Hendrickx–Glineur),
coercive minimizer attainment under operator lower bounds, and Baillon–Haddad / Moreau–Yosida
Legendre–Fenchel conjugate duality:

1. **Operator-relative strong convexity (`Optimization.IsOperatorStronglyConvex`)**:
   seminorm-relative strong convexity `f - (c / 2) ‖T ·‖² ∈ Γ₀(H)`, properness, lower
   semicontinuity, operator dominance (`of_norm_sq_le`, `mono`), `StrongConvexOn` equivalence, and
   Hilbert-adjoint shifted subdifferential calculus.
2. **Exact `(T, c)`-interpolation (`Optimization.IsOperatorInterpolable`,
   `Optimization.operatorInterpEnvelope`) and coercive minimizer attainment**:
   exact `(T, c)`-interpolation (`0 ≤ c`), canonical minimal envelope and minimality, isotropic and
   `Γ₀(H)` specializations, and unique minimizer attainment under `α * ‖v‖ ≤ ‖T v‖`.
3. **Baillon–Haddad co-coercivity and Legendre–Fenchel / Moreau–Yosida conjugate duality**:
   co-coercivity, `(1 / L)`-strong convexity of `fenchelConjugate`, Moreau–Yosida representation
   `φ^*(x) = (L / 2) ‖x‖² - e_L ψ (L • x)`, and primal–dual Fenchel-conjugate interpolation.
4. **Witnesses**: nontrivial positive/`Γ₀(H)` negative witnesses, projection vs. isotropic
   separation on `EuclideanSpace ℝ (Fin 2)`, and primal–dual sharpness.

## Main declarations

- **Operator-relative strong convexity**: `Optimization.IsOperatorStronglyConvex`,
  `Optimization.isOperatorStronglyConvex_def`, `Optimization.isOperatorStronglyConvex_iff`,
  `Optimization.IsOperatorStronglyConvex.isProper`, `.lowerSemicontinuous`, `.of_norm_sq_le`,
  `.mono`, `.inGamma0`, `Optimization.isOperatorStronglyConvex_zero_iff`,
  `Optimization.isOperatorStronglyConvex_zero_op_iff`,
  `Optimization.isOperatorStronglyConvex_coe_iff_strongConvexOn`,
  `Optimization.sub_adjoint_mem_subdifferential_shift_iff`,
  `Optimization.IsOperatorStronglyConvex.toReal_add_inner_add_le`, `.mem_subdifferential_iff`.
- **Interpolation & coercive minimizers**: `Optimization.IsOperatorInterpolable`,
  `Optimization.isOperatorInterpolable_def`, `Optimization.isOperatorInterpolable_iff`,
  `Optimization.IsOperatorInterpolable.of_norm_sq_le`, `Optimization.operatorInterpEnvelope`,
  `Optimization.operatorInterpEnvelope_def`, `Optimization.operatorInterpEnvelope_apply`,
  `Optimization.operatorInterpEnvelope_eq_iSup`, `Optimization.isOperatorInterpolable_iff_forall`,
  `Optimization.operatorInterpEnvelope_interpolates_iff`,
  `Optimization.operatorInterpEnvelope_le_of_interpolates`,
  `Optimization.isStronglyConvexInterpolable_iff_forall`,
  `Optimization.isInGamma0Interpolable_iff_forall`,
  `Optimization.IsOperatorStronglyConvex.exists_minimizer_of_boundedBelow`,
  `Optimization.IsOperatorStronglyConvex.existsUnique_minimizer_of_boundedBelow`,
  `Optimization.existsUnique_minimizer_operatorInterpEnvelope`.
- **Conjugate duality**: `Optimization.add_inner_add_div_norm_grad_sub_sq_le`,
  `Optimization.div_norm_grad_sub_sq_le_inner`,
  `Optimization.mem_subdifferential_fenchelConjugate_grad`,
  `Optimization.isOperatorStronglyConvex_fenchelConjugate_of_smooth_convex`,
  `Optimization.fenchelConjugate_eq_coe_sub_moreauEnvelope`,
  `Optimization.convexOn_sub_moreauEnvelope_of_inv_stronglyConvex`,
  `Optimization.hasGradientAt_sub_moreauEnvelope_of_inv_stronglyConvex`,
  `Optimization.lipschitzWith_proximalMap_smul`,
  `Optimization.eq_proximalMap_smul_iff_mem_subdifferential`,
  `Optimization.isOperatorInterpolable_dual_of_smooth_convex`,
  `Optimization.fenchelConjugate_toReal_interpolates_of_inv_stronglyConvex`.
- **Witnesses**: `Optimization.exists_nontrivial_isOperatorStronglyConvex_and_not`,
  `Optimization.exists_operatorInterpolable_not_id_fin2`,
  `Optimization.exists_operatorInterpolable_not_dual_inv`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti
open scoped BigOperators NNReal RealInnerProductSpace InnerProduct Gradient

namespace Optimization

/-! ### Operator-relative strong convexity and shifted subdifferential calculus -/

section OperatorStrongConvexity

variable {H K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K']

/-- `f : H → EReal` is `c`-strongly convex relative to `T : H →L[ℝ] K` if
`x ↦ f x - ((c / 2 * ‖T x‖ ^ 2 : ℝ) : EReal)` belongs to `TauCeti.InGamma0`. -/
def IsOperatorStronglyConvex (T : H →L[ℝ] K) (c : ℝ) (f : H → EReal) : Prop :=
  InGamma0 fun x ↦ f x - ((c / 2 * ‖T x‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.IsOperatorStronglyConvex`. -/
theorem isOperatorStronglyConvex_def (T : H →L[ℝ] K) (c : ℝ) (f : H → EReal) :
    IsOperatorStronglyConvex T c f ↔
      InGamma0 fun x ↦ f x - ((c / 2 * ‖T x‖ ^ 2 : ℝ) : EReal) := Iff.rfl

/-- Characterization of `Optimization.IsOperatorStronglyConvex` via `TauCeti.InGamma0`. -/
@[simp, grind =]
theorem isOperatorStronglyConvex_iff {T : H →L[ℝ] K} {c : ℝ} {f : H → EReal} :
    IsOperatorStronglyConvex T c f ↔
      InGamma0 fun x ↦ f x - ((c / 2 * ‖T x‖ ^ 2 : ℝ) : EReal) := Iff.rfl

private lemma ereal_top_sub_coe (r : ℝ) : (⊤ : EReal) - (r : EReal) = ⊤ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]

private lemma toReal_sub_coe {z : EReal} (ht : z ≠ ⊤) (hb : z ≠ ⊥) (r : ℝ) :
    (z - (r : EReal)).toReal = z.toReal - r := by
  conv_lhs => rw [← EReal.coe_toReal ht hb, ← EReal.coe_sub, EReal.toReal_coe]

private lemma ereal_iSup_coe_add {ι : Type*} (b : ι → ℝ) (r : ℝ) :
    (⨆ j : ι, ((b j + r : ℝ) : EReal)) = (⨆ j : ι, (b j : EReal)) + (r : EReal) := by
  simpa only [sub_eq_add_neg, EReal.coe_neg, neg_neg, EReal.coe_add] using
    EReal.iSup_sub_coe (fun j : ι ↦ (b j : EReal)) (-r)

private lemma norm_map_combo_sq_sub (L : H →L[ℝ] K) (x y : H) {a b : ℝ} (hab : a + b = 1) :
    a * ‖L x‖ ^ 2 + b * ‖L y‖ ^ 2 - ‖L (a • x + b • y)‖ ^ 2 = a * b * ‖L (x - y)‖ ^ 2 := by
  rw [map_add, map_smul, map_smul, map_sub, norm_add_sq_real, norm_sub_sq_real,
    real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  conv_lhs => rw [← mul_one (a * ‖L x‖ ^ 2), ← mul_one (b * ‖L y‖ ^ 2), ← hab]
  ring

private lemma lowerSemicontinuous_add_real_cont {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) {q : X → ℝ} (hq : Continuous q) :
    LowerSemicontinuous fun x ↦ φ x + (q x : EReal) :=
  hlsc.add' (continuous_coe_real_ereal.comp hq).lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

private lemma convexOn_sub_norm_map_sq {T : H →L[ℝ] K} {S : H →L[ℝ] K'} {c d : ℝ}
    (h : ∀ v : H, d * ‖S v‖ ^ 2 ≤ c * ‖T v‖ ^ 2) :
    ConvexOn ℝ univ fun x ↦ c / 2 * ‖T x‖ ^ 2 - d / 2 * ‖S x‖ ^ 2 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * (c / 2 * ‖T x‖ ^ 2 - d / 2 * ‖S x‖ ^ 2) +
      b * (c / 2 * ‖T y‖ ^ 2 - d / 2 * ‖S y‖ ^ 2) -
      (c / 2 * ‖T (a • x + b • y)‖ ^ 2 - d / 2 * ‖S (a • x + b • y)‖ ^ 2) =
      a * b / 2 * (c * ‖T (x - y)‖ ^ 2 - d * ‖S (x - y)‖ ^ 2) := by
    linear_combination (c / 2) * norm_map_combo_sq_sub T x y hab -
      (d / 2) * norm_map_combo_sq_sub S x y hab
  nlinarith [mul_nonneg ha hb, h (x - y)]

private lemma inGamma0_add_convex_cont {φ : H → EReal} (hφ : InGamma0 φ) {q : H → ℝ}
    (hq_conv : ConvexOn ℝ univ q) (hq_cont : Continuous q) :
    InGamma0 fun x ↦ φ x + (q x : EReal) := by
  obtain ⟨x₀, hx₀⟩ := hφ.isProper.exists_ne_top
  refine inGamma0_iff.2 ⟨isProper_iff.2 ⟨fun x h ↦ (EReal.add_eq_bot_iff.1 h).elim
      (hφ.isProper.ne_bot x) (EReal.coe_ne_bot _), x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩,
    fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_,
    lowerSemicontinuous_add_real_cont hφ.lowerSemicontinuous hq_cont⟩
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have hsh : ∀ p : H × ℝ, φ p.1 + (q p.1 : EReal) ≤ p.2 → φ p.1 ≤ ((p.2 - q p.1 : ℝ) : EReal) :=
    fun p hp ↦ by
      rcases eq_or_ne (φ p.1) ⊤ with ht | ht
      · rw [ht, EReal.top_add_coe] at hp; exact absurd hp (not_le.2 (EReal.coe_lt_top _))
      · rw [← EReal.coe_toReal ht (hφ.isProper.ne_bot _), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hp
        rw [← EReal.coe_toReal ht (hφ.isProper.ne_bot _), EReal.coe_le_coe_iff]; linarith
  have hmid := hφ.convex_epigraph (x := (p₁.1, p₁.2 - q p₁.1)) (y := (p₂.1, p₂.2 - q p₂.1))
    (hsh p₁ hp₁) (hsh p₂ hp₂) ha hb hab
  have hq_mid := hq_conv.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hmid hq_mid
  simpa only [← EReal.coe_add] using (add_le_add hmid (EReal.coe_le_coe_iff.2 hq_mid)).trans
    (EReal.coe_le_coe_iff.2 (by linarith))

/-- Every functional that is `c`-strongly convex relative to `T` is proper (`IsProper`). -/
theorem IsOperatorStronglyConvex.isProper {T : H →L[ℝ] K} {c : ℝ} {f : H → EReal}
    (hf : IsOperatorStronglyConvex T c f) : IsProper f := by
  have hφ := (isOperatorStronglyConvex_iff.1 hf).isProper
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  refine isProper_iff.2 ⟨fun x hx ↦ hφ.ne_bot x (by simp [hx]), x₀, ?_⟩
  rw [← @EReal.sub_add_cancel (f x₀) (c / 2 * ‖T x₀‖ ^ 2)]
  exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)

/-- Every functional that is `c`-strongly convex relative to `T` is lower semicontinuous. -/
theorem IsOperatorStronglyConvex.lowerSemicontinuous {T : H →L[ℝ] K} {c : ℝ} {f : H → EReal}
    (hf : IsOperatorStronglyConvex T c f) : LowerSemicontinuous f := by
  simpa only [EReal.sub_add_cancel] using
    lowerSemicontinuous_add_real_cont (isOperatorStronglyConvex_iff.1 hf).lowerSemicontinuous
      (by fun_prop : Continuous fun x : H ↦ c / 2 * ‖T x‖ ^ 2)

/-- **Operator-dominance monotonicity** (`d * ‖S v‖² ≤ c * ‖T v‖²`) on inner product spaces. -/
theorem IsOperatorStronglyConvex.of_norm_sq_le {T : H →L[ℝ] K} {S : H →L[ℝ] K'} {c d : ℝ}
    {f : H → EReal} (h : ∀ v : H, d * ‖S v‖ ^ 2 ≤ c * ‖T v‖ ^ 2)
    (hf : IsOperatorStronglyConvex T c f) : IsOperatorStronglyConvex S d f := by
  rw [isOperatorStronglyConvex_iff] at hf ⊢
  convert inGamma0_add_convex_cont hf (convexOn_sub_norm_map_sq h) (by fun_prop) using 1
  ext x; rw [EReal.sub_coe_eq_iff_eq_add_coe, add_assoc, ← EReal.coe_add, sub_add_cancel,
    EReal.sub_add_cancel]

/-- Modulus monotonicity (`c₁ ≤ c₂`) for `IsOperatorStronglyConvex`. -/
theorem IsOperatorStronglyConvex.mono {T : H →L[ℝ] K} {c₁ c₂ : ℝ} {f : H → EReal}
    (hc : c₁ ≤ c₂) (hf : IsOperatorStronglyConvex T c₂ f) : IsOperatorStronglyConvex T c₁ f :=
  hf.of_norm_sq_le fun v ↦ mul_le_mul_of_nonneg_right hc (sq_nonneg ‖T v‖)

/-- `0`-strong convexity relative to `T` coincides with `InGamma0`. -/
@[grind =]
theorem isOperatorStronglyConvex_zero_iff {T : H →L[ℝ] K} {f : H → EReal} :
    IsOperatorStronglyConvex T 0 f ↔ InGamma0 f := by simp [isOperatorStronglyConvex_iff]

/-- `c`-strong convexity relative to `0 : H →L[ℝ] K` coincides with `InGamma0`. -/
@[grind =]
theorem isOperatorStronglyConvex_zero_op_iff {c : ℝ} {f : H → EReal} :
    IsOperatorStronglyConvex (0 : H →L[ℝ] K) c f ↔ InGamma0 f := by
  simp [isOperatorStronglyConvex_iff]

/-- For `0 ≤ c`, every `(T, c)`-strongly convex functional belongs to `InGamma0`. -/
theorem IsOperatorStronglyConvex.inGamma0 {T : H →L[ℝ] K} {c : ℝ} {f : H → EReal}
    (hf : IsOperatorStronglyConvex T c f) (hc : 0 ≤ c) : InGamma0 f :=
  isOperatorStronglyConvex_zero_iff.1 (hf.mono hc)

/-- **Equivalence with `StrongConvexOn univ c f`** for continuous `f : H → ℝ`. -/
theorem isOperatorStronglyConvex_coe_iff_strongConvexOn {c : ℝ} {f : H → ℝ} (hcont : Continuous f) :
    IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) c (fun x ↦ (f x : EReal)) ↔
      StrongConvexOn univ c f := by
  rw [isOperatorStronglyConvex_iff, strongConvexOn_iff_convex, show (fun x : H ↦ (f x : EReal) -
      ((c / 2 * ‖(ContinuousLinearMap.id ℝ H) x‖ ^ 2 : ℝ) : EReal)) =
      fun x ↦ ((f x - c / 2 * ‖x‖ ^ 2 : ℝ) : EReal) by ext x; simp [EReal.coe_sub]]
  refine ⟨fun h ↦ ?_, fun h ↦ inGamma0_coe_of_convexOn h (by fun_prop)⟩
  have hconv := convexOn_toReal h.convex_epigraph h.isProper.ne_bot
  have hset : {x : H | (((f x - c / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) ≠ ⊤} = univ :=
    eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
  simpa only [hset, EReal.toReal_coe] using hconv

/-- **Shifted subdifferential identity** on Hilbert spaces `H, K` when `∀ z, f z ≠ ⊥`. -/
theorem sub_adjoint_mem_subdifferential_shift_iff [CompleteSpace H] [CompleteSpace K]
    (T : H →L[ℝ] K) (c : ℝ) {f : H → EReal} (hbot : ∀ z, f z ≠ ⊥) (x g : H) :
    g - c • (T†) (T x) ∈
        subdifferential (innerₗ H) (fun z ↦ f z - ((c / 2 * ‖T z‖ ^ 2 : ℝ) : EReal)) x ↔
      f x ≠ ⊤ ∧ ∀ y : H, f y ≠ ⊤ →
        (f x).toReal + ⟪g, y - x⟫ + c / 2 * ‖T (y - x)‖ ^ 2 ≤ (f y).toReal := by
  set φ : H → EReal := fun z ↦ f z - ((c / 2 * ‖T z‖ ^ 2 : ℝ) : EReal)
  have hφ_bot : ∀ z, φ z ≠ ⊥ := fun z h ↦
    hbot z ((EReal.sub_coe_eq_iff_eq_add_coe.1 h).trans (EReal.bot_add _))
  have hφ_top_iff : ∀ z, φ z ≠ ⊤ ↔ f z ≠ ⊤ := fun z ↦
    ⟨fun hz ht ↦ hz (by dsimp only [φ]; rw [ht, ereal_top_sub_coe]),
      fun hz ht ↦ hz ((EReal.sub_coe_eq_iff_eq_add_coe.1 ht).trans (EReal.top_add_coe _))⟩
  have hφ_toReal : ∀ z, f z ≠ ⊤ → (φ z).toReal = (f z).toReal - c / 2 * ‖T z‖ ^ 2 :=
    fun z hz ↦ toReal_sub_coe hz (hbot z) _
  have hquad_id (y : H) : ‖T y‖ ^ 2 = ‖T x‖ ^ 2 + 2 * ⟪T x, T (y - x)⟫ + ‖T (y - x)‖ ^ 2 := by
    rw [show T y = T x + T (y - x) by rw [← map_add, add_sub_cancel], norm_add_sq_real]
  have hadj (y : H) : ⟪y - x, g - c • (T†) (T x)⟫ = ⟪g, y - x⟫ - c * ⟪T x, T (y - x)⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm g (y - x),
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm (T x) (T (y - x))]
  by_cases hx : f x = ⊤
  · exact ⟨fun h ↦ False.elim ((hφ_top_iff x).1 (ne_top_of_mem_subdifferential (innerₗ H) h) hx),
      fun h ↦ False.elim (h.1 hx)⟩
  rw [mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hφ_bot ((hφ_top_iff x).2 hx)]
  refine ⟨fun h ↦ ⟨hx, fun y hy ↦ ?_⟩, fun ⟨_, h⟩ y hy_φ ↦ ?_⟩
  · have hi := h y ((hφ_top_iff y).2 hy)
    rw [innerₗ_apply_apply, hadj y, hφ_toReal x hx, hφ_toReal y hy, hquad_id y] at hi; linarith
  · have hy := (hφ_top_iff y).1 hy_φ
    rw [innerₗ_apply_apply, hadj y, hφ_toReal x hx, hφ_toReal y hy, hquad_id y]; linarith [h y hy]

/-- **Subdifferential quadratic lower bound** for operator-relative strongly convex functionals:
if `f` is `c`-strongly convex relative to `T` (`c : ℝ`) and `g ∈ ∂f(x)`, then
`(f x).toReal + ⟪g, y - x⟫ + c / 2 * ‖T (y - x)‖ ^ 2 ≤ (f y).toReal` whenever `f y ≠ ⊤`. -/
theorem IsOperatorStronglyConvex.toReal_add_inner_add_le {T : H →L[ℝ] K} {c : ℝ} {f : H → EReal}
    (hf : IsOperatorStronglyConvex T c f) {x g : H}
    (hg : g ∈ subdifferential (innerₗ H) f x) {y : H} (hy : f y ≠ ⊤) :
    (f x).toReal + ⟪g, y - x⟫ + c / 2 * ‖T (y - x)‖ ^ 2 ≤ (f y).toReal := by
  have hφ := isOperatorStronglyConvex_iff.1 hf
  have hbot := hf.isProper.ne_bot
  have hx : f x ≠ ⊤ := ne_top_of_mem_subdifferential (innerₗ H) hg
  set φ : H → EReal := fun z ↦ f z - ((c / 2 * ‖T z‖ ^ 2 : ℝ) : EReal)
  have hφ_ne_top : ∀ z, f z ≠ ⊤ → φ z ≠ ⊤ := fun z hz ht ↦
    hz ((EReal.sub_coe_eq_iff_eq_add_coe.1 ht).trans (EReal.top_add_coe _))
  have hφ_toReal : ∀ z, f z ≠ ⊤ → (φ z).toReal = (f z).toReal - c / 2 * ‖T z‖ ^ 2 :=
    fun z hz ↦ toReal_sub_coe hz (hbot z) _
  have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one]; simp)
  have hcont_t : Continuous fun t : ℝ ↦
      (f x).toReal + ⟪g, y - x⟫ + (1 - t) * (c / 2 * ‖T (y - x)‖ ^ 2) := by fun_prop
  have hlim : Tendsto
      (fun t : ℝ ↦ (f x).toReal + ⟪g, y - x⟫ + (1 - t) * (c / 2 * ‖T (y - x)‖ ^ 2))
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 ((f x).toReal + ⟪g, y - x⟫ + c / 2 * ‖T (y - x)‖ ^ 2)) := by
    simpa only [sub_zero, one_mul] using tendsto_nhdsWithin_of_tendsto_nhds (hcont_t.tendsto 0)
  refine le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  set zt := (1 - t) • x + t • y
  have hcomb := le_coe_of_convex_epigraph hφ.convex_epigraph (hφ_ne_top x hx) (hφ_ne_top y hy)
    (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hzt_top : f zt ≠ ⊤ := fun htop ↦ ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    (by dsimp only [φ]; rw [htop, ereal_top_sub_coe])
  have hcomb_real := EReal.toReal_le_toReal hcomb (hφ.isProper.ne_bot zt) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe, hφ_toReal zt hzt_top, hφ_toReal x hx, hφ_toReal y hy] at hcomb_real
  have hpar : (1 - t) * ‖T x‖ ^ 2 + t * ‖T y‖ ^ 2 - ‖T zt‖ ^ 2 =
      t * (1 - t) * ‖T (y - x)‖ ^ 2 := by
    have hp := norm_map_combo_sq_sub T x y (sub_add_cancel 1 t)
    rwa [map_sub, norm_sub_rev, ← map_sub, mul_comm (1 - t) t] at hp
  have hc_par : (1 - t) * (c / 2 * ‖T x‖ ^ 2) + t * (c / 2 * ‖T y‖ ^ 2) - c / 2 * ‖T zt‖ ^ 2 =
      t * (1 - t) * (c / 2 * ‖T (y - x)‖ ^ 2) := by linear_combination (c / 2) * hpar
  have hsub_zt := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hg hzt_top
  rw [innerₗ_apply_apply, show zt - x = t • (y - x) by simp only [zt]; module,
    real_inner_smul_left, real_inner_comm g (y - x)] at hsub_zt
  have hdiv : ⟪g, y - x⟫ + (1 - t) * (c / 2 * ‖T (y - x)‖ ^ 2) ≤ (f y).toReal - (f x).toReal :=
    le_of_mul_le_mul_left (by linarith : t * (⟪g, y - x⟫ + (1 - t) * (c / 2 * ‖T (y - x)‖ ^ 2)) ≤
      t * ((f y).toReal - (f x).toReal)) ht.1
  linarith

/-- For `0 ≤ c` and `f` `c`-strongly convex relative to `T`, `g ∈ ∂f(x)` iff `f x ≠ ⊤` and the
operator-relative quadratic subgradient inequality holds across `{y | f y ≠ ⊤}`. -/
theorem IsOperatorStronglyConvex.mem_subdifferential_iff {T : H →L[ℝ] K} {c : ℝ} {f : H → EReal}
    (hf : IsOperatorStronglyConvex T c f) (hc : 0 ≤ c) (x g : H) :
    g ∈ subdifferential (innerₗ H) f x ↔
      f x ≠ ⊤ ∧ ∀ y : H, f y ≠ ⊤ →
        (f x).toReal + ⟪g, y - x⟫ + c / 2 * ‖T (y - x)‖ ^ 2 ≤ (f y).toReal := by
  refine ⟨fun hg ↦ ⟨ne_top_of_mem_subdifferential (innerₗ H) hg,
      fun y hy ↦ hf.toReal_add_inner_add_le hg hy⟩, fun ⟨hx, hle⟩ ↦ ?_⟩
  refine (mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf.isProper.ne_bot hx).2
    fun y hy ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm g (y - x)]
  linarith [hle y hy, show 0 ≤ c / 2 * ‖T (y - x)‖ ^ 2 by positivity]

private lemma eq_proximalMap_iff_mem_subdifferential_id [CompleteSpace H] {φ : H → EReal}
    {μ : ℝ} (hμ : 0 < μ) (hφ : IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) μ φ)
    (g u : H) :
    u = proximalMap (fun y ↦ φ y - ((μ / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
        ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩ (μ⁻¹ • g) ↔
      g ∈ subdifferential (innerₗ H) φ u := by
  set ψ : H → EReal := fun y ↦ φ y - ((μ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
  have hψ : InGamma0 ψ := by simpa [ψ] using isOperatorStronglyConvex_iff.1 hφ
  let τ : ℝ≥0 := ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 (inv_pos.2 hμ)
  rw [eq_proximalMap_iff_mem_moreauYosidaResolvent hψ.isProper hψ.convex_epigraph
    hψ.lowerSemicontinuous hτ,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hψ.isProper hψ.convex_epigraph hτ]
  have hvec : (τ : ℝ)⁻¹ • (μ⁻¹ • g - u) =
      g - μ • ((ContinuousLinearMap.id ℝ H)†) ((ContinuousLinearMap.id ℝ H) u) := by
    change (μ⁻¹)⁻¹ • (μ⁻¹ • g - u) = _
    rw [inv_inv, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, smul_sub, smul_inv_smul₀ hμ.ne']
  have hψ_id : ψ = fun z ↦
      φ z - ((μ / 2 * ‖(ContinuousLinearMap.id ℝ H) z‖ ^ 2 : ℝ) : EReal) := rfl
  rw [hvec, hψ_id, sub_adjoint_mem_subdifferential_shift_iff (ContinuousLinearMap.id ℝ H) μ
    hφ.isProper.ne_bot u g, ← hφ.mem_subdifferential_iff hμ.le u g]

end OperatorStrongConvexity

/-! ### Exact operator-relative strongly convex interpolation and coercive minimizers -/

section OperatorInterpolation

variable {ι H K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K']

/-- Point-set `(T, c)`-interpolability of `{(x i, g i, fval i)}_{i ∈ ι}`. -/
def IsOperatorInterpolable (T : H →L[ℝ] K) (c : ℝ) (x g : ι → H) (fval : ι → ℝ) : Prop :=
  ∃ f : H → EReal, IsOperatorStronglyConvex T c f ∧
    ∀ i : ι, f (x i) = (fval i : EReal) ∧ g i ∈ subdifferential (innerₗ H) f (x i)

/-- Definitional unfolding of `Optimization.IsOperatorInterpolable`. -/
theorem isOperatorInterpolable_def (T : H →L[ℝ] K) (c : ℝ) (x g : ι → H) (fval : ι → ℝ) :
    IsOperatorInterpolable T c x g fval ↔ ∃ f : H → EReal, IsOperatorStronglyConvex T c f ∧
      ∀ i : ι, f (x i) = (fval i : EReal) ∧ g i ∈ subdifferential (innerₗ H) f (x i) := Iff.rfl

/-- Characterization of `Optimization.IsOperatorInterpolable`. -/
@[simp, grind =]
theorem isOperatorInterpolable_iff {T : H →L[ℝ] K} {c : ℝ} {x g : ι → H} {fval : ι → ℝ} :
    IsOperatorInterpolable T c x g fval ↔ ∃ f : H → EReal, IsOperatorStronglyConvex T c f ∧
      ∀ i : ι, f (x i) = (fval i : EReal) ∧ g i ∈ subdifferential (innerₗ H) f (x i) := Iff.rfl

/-- Operator-dominance monotonicity (`d * ‖S v‖² ≤ c * ‖T v‖²`) for `IsOperatorInterpolable`. -/
theorem IsOperatorInterpolable.of_norm_sq_le {T : H →L[ℝ] K} {S : H →L[ℝ] K'} {c d : ℝ}
    {x g : ι → H} {fval : ι → ℝ} (h : ∀ v : H, d * ‖S v‖ ^ 2 ≤ c * ‖T v‖ ^ 2)
    (hint : IsOperatorInterpolable T c x g fval) : IsOperatorInterpolable S d x g fval := by
  rcases hint with ⟨f, hf, hfg⟩; exact ⟨f, hf.of_norm_sq_le h, hfg⟩

/-- Canonical minimal `(T, c)`-interpolating envelope on Hilbert spaces `H` and `K`. -/
def operatorInterpEnvelope [CompleteSpace H] [CompleteSpace K]
    (T : H →L[ℝ] K) (c : ℝ) (x g : ι → H) (fval : ι → ℝ) (u : H) : EReal :=
  ((c / 2 * ‖T u‖ ^ 2 : ℝ) : EReal) +
    ⨆ j : ι, ((fval j - c / 2 * ‖T (x j)‖ ^ 2 +
      ⟪g j - c • (T†) (T (x j)), u - x j⟫ : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.operatorInterpEnvelope`. -/
theorem operatorInterpEnvelope_def [CompleteSpace H] [CompleteSpace K]
    (T : H →L[ℝ] K) (c : ℝ) (x g : ι → H) (fval : ι → ℝ) (u : H) :
    operatorInterpEnvelope T c x g fval u = ((c / 2 * ‖T u‖ ^ 2 : ℝ) : EReal) +
      ⨆ j : ι, ((fval j - c / 2 * ‖T (x j)‖ ^ 2 +
        ⟪g j - c • (T†) (T (x j)), u - x j⟫ : ℝ) : EReal) := rfl

/-- Evaluation formula for `Optimization.operatorInterpEnvelope`. -/
@[simp, grind =]
theorem operatorInterpEnvelope_apply [CompleteSpace H] [CompleteSpace K]
    (T : H →L[ℝ] K) (c : ℝ) (x g : ι → H) (fval : ι → ℝ) (u : H) :
    operatorInterpEnvelope T c x g fval u = ((c / 2 * ‖T u‖ ^ 2 : ℝ) : EReal) +
      ⨆ j : ι, ((fval j - c / 2 * ‖T (x j)‖ ^ 2 +
        ⟪g j - c • (T†) (T (x j)), u - x j⟫ : ℝ) : EReal) := rfl

/-- Pointwise Taylor-model supremum representation of `operatorInterpEnvelope`. -/
theorem operatorInterpEnvelope_eq_iSup [CompleteSpace H] [CompleteSpace K]
    (T : H →L[ℝ] K) (c : ℝ) (x g : ι → H) (fval : ι → ℝ) (u : H) :
    operatorInterpEnvelope T c x g fval u =
      ⨆ j : ι, ((fval j + ⟪g j, u - x j⟫ + c / 2 * ‖T (u - x j)‖ ^ 2 : ℝ) : EReal) := by
  have hbranch (j : ι) :
      fval j + ⟪g j, u - x j⟫ + c / 2 * ‖T (u - x j)‖ ^ 2 =
        (fval j - c / 2 * ‖T (x j)‖ ^ 2 + ⟪g j - c • (T†) (T (x j)), u - x j⟫) +
          c / 2 * ‖T u‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      map_sub T u (x j), norm_sub_sq_real, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm (T (x j)) (T u)]; ring
  simp_rw [hbranch, ereal_iSup_coe_add, operatorInterpEnvelope_apply, add_comm]

private lemma interpolates_iSup_taylor [Nonempty ι] {T : H →L[ℝ] K} {c : ℝ} (hc : 0 ≤ c)
    {x g : ι → H} {fval : ι → ℝ}
    (hpair : ∀ i j : ι, fval j + ⟪g j, x i - x j⟫ + c / 2 * ‖T (x i - x j)‖ ^ 2 ≤ fval i) :
    let E : H → EReal := fun u ↦
      ⨆ j : ι, ((fval j + ⟪g j, u - x j⟫ + c / 2 * ‖T (u - x j)‖ ^ 2 : ℝ) : EReal)
    IsOperatorStronglyConvex T c E ∧
      ∀ i : ι, E (x i) = (fval i : EReal) ∧ g i ∈ subdifferential (innerₗ H) E (x i) := by
  intro E
  let a : ι → H → ℝ := fun j u ↦
    fval j + c / 2 * ‖T (x j)‖ ^ 2 - ⟪g j, x j⟫ + ⟪g j, u⟫ - c * ⟪T (x j), T u⟫
  have ha_id (j : ι) (u : H) :
      fval j + ⟪g j, u - x j⟫ + c / 2 * ‖T (u - x j)‖ ^ 2 = a j u + c / 2 * ‖T u‖ ^ 2 := by
    dsimp only [a]; rw [map_sub T u (x j), norm_sub_sq_real, inner_sub_right,
      real_inner_comm (T u) (T (x j))]; ring
  have ha_aff (j : ι) (u₁ u₂ : H) {s t : ℝ} (hst : s + t = 1) :
      a j (s • u₁ + t • u₂) = s * a j u₁ + t * a j u₂ := by
    dsimp only [a]; simp only [inner_add_right, real_inner_smul_right, map_add, map_smul]
    linear_combination (fval j + c / 2 * ‖T (x j)‖ ^ 2 - ⟪g j, x j⟫) * hst.symm
  have hE_eq (u : H) : E u = (⨆ j : ι, (a j u : EReal)) + ((c / 2 * ‖T u‖ ^ 2 : ℝ) : EReal) := by
    dsimp only [E]; simp_rw [ha_id, ereal_iSup_coe_add]
  have hE_val (i : ι) : E (x i) = (fval i : EReal) := by
    dsimp only [E]
    refine le_antisymm (iSup_le fun j ↦ EReal.coe_le_coe_iff.2 (hpair i j)) ?_
    refine le_trans (EReal.coe_le_coe_iff.2 (by simp))
      (le_iSup (fun j : ι ↦
        ((fval j + ⟪g j, x i - x j⟫ + c / 2 * ‖T (x i - x j)‖ ^ 2 : ℝ) : EReal)) i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hS_gamma : InGamma0 fun u : H ↦ ⨆ j : ι, (a j u : EReal) := by
    refine inGamma0_iff.2 ⟨isProper_iff.2 ⟨fun u ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
        (le_iSup (fun j ↦ (a j u : EReal)) i₀), x i₀, fun ht ↦ EReal.coe_ne_top (fval i₀)
          (by rw [← hE_val i₀, hE_eq (x i₀), ht, EReal.top_add_coe])⟩,
      fun p₁ hp₁ p₂ hp₂ s t hs ht hst ↦ ?_,
      lowerSemicontinuous_iSup fun j ↦
        (continuous_coe_real_ereal.comp (by fun_prop : Continuous (a j))).lowerSemicontinuous⟩
    simp only [mem_ofPred_eq, iSup_le_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    exact fun j ↦ by rw [ha_aff j p₁.1 p₂.1 hst]; nlinarith [hp₁ j, hp₂ j]
  have hE_sc : IsOperatorStronglyConvex T c E := by
    rw [isOperatorStronglyConvex_iff]; simpa only [hE_eq, EReal.add_sub_cancel_right] using hS_gamma
  refine ⟨hE_sc, fun i ↦ ⟨hE_val i,
    (hE_sc.mem_subdifferential_iff hc (x i) (g i)).2 ⟨by rw [hE_val i]; simp, fun u hu ↦ ?_⟩⟩⟩
  rw [hE_val i, EReal.toReal_coe]
  have hle_u : ((fval i + ⟪g i, u - x i⟫ + c / 2 * ‖T (u - x i)‖ ^ 2 : ℝ) : EReal) ≤ E u :=
    le_iSup (fun j : ι ↦ ((fval j + ⟪g j, u - x j⟫ + c / 2 * ‖T (u - x j)‖ ^ 2 : ℝ) : EReal)) i
  simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hle_u (EReal.coe_ne_bot _) hu

/-- **Exact operator-relative strongly convex interpolation theorem** (`0 ≤ c`, on arbitrary real
inner product spaces `H` and `K`): `{(x_i, g_i, f_i)}` is `(T, c)`-interpolable iff
`f_j + ⟪g_j, x_i - x_j⟫ + c / 2 * ‖T (x_i - x_j)‖ ^ 2 ≤ f_i` for all `i, j : ι`. -/
theorem isOperatorInterpolable_iff_forall {T : H →L[ℝ] K} {c : ℝ} (hc : 0 ≤ c)
    (x g : ι → H) (fval : ι → ℝ) :
    IsOperatorInterpolable T c x g fval ↔
      ∀ i j : ι, fval j + ⟪g j, x i - x j⟫ + c / 2 * ‖T (x i - x j)‖ ^ 2 ≤ fval i := by
  constructor
  · rintro ⟨f, hf, hint⟩ i j
    have hle := hf.toReal_add_inner_add_le (hint j).2 (by rw [(hint i).1]; exact EReal.coe_ne_top _)
    rwa [(hint i).1, (hint j).1, EReal.toReal_coe, EReal.toReal_coe] at hle
  · intro hpair
    rcases isEmpty_or_nonempty ι with hEmpty | hne
    · refine ⟨fun u ↦ ((c / 2 * ‖T u‖ ^ 2 : ℝ) : EReal), ?_, fun i ↦ hEmpty.elim i⟩
      rw [isOperatorStronglyConvex_iff, show (fun u : H ↦ ((c / 2 * ‖T u‖ ^ 2 : ℝ) : EReal) -
          ((c / 2 * ‖T u‖ ^ 2 : ℝ) : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) by
        ext u; rw [← EReal.coe_sub, sub_self]]
      exact inGamma0_coe_of_convexOn (convexOn_const 0 convex_univ) continuous_const
    · exact ⟨_, interpolates_iSup_taylor hc hpair⟩

/-- **Optimality and interpolation of `operatorInterpEnvelope`** (`0 ≤ c`, `[Nonempty ι]`). -/
theorem operatorInterpEnvelope_interpolates_iff [CompleteSpace H] [CompleteSpace K] [Nonempty ι]
    {T : H →L[ℝ] K} {c : ℝ} (hc : 0 ≤ c) (x g : ι → H) (fval : ι → ℝ) :
    (IsOperatorStronglyConvex T c (operatorInterpEnvelope T c x g fval) ∧
      ∀ i : ι, operatorInterpEnvelope T c x g fval (x i) = (fval i : EReal) ∧
        g i ∈ subdifferential (innerₗ H) (operatorInterpEnvelope T c x g fval) (x i)) ↔
      ∀ i j : ι, fval j + ⟪g j, x i - x j⟫ + c / 2 * ‖T (x i - x j)‖ ^ 2 ≤ fval i := by
  refine ⟨fun ⟨hf, hint⟩ ↦ (isOperatorInterpolable_iff_forall hc x g fval).1 ⟨_, hf, hint⟩,
    fun hpair ↦ ?_⟩
  rw [funext (operatorInterpEnvelope_eq_iSup T c x g fval)]
  exact interpolates_iSup_taylor hc hpair

/-- **Minimality of `operatorInterpEnvelope`** among all `(T, c)`-interpolating functionals. -/
theorem operatorInterpEnvelope_le_of_interpolates [CompleteSpace H] [CompleteSpace K]
    {T : H →L[ℝ] K} {c : ℝ} {x g : ι → H} {fval : ι → ℝ} {f : H → EReal}
    (hf : IsOperatorStronglyConvex T c f)
    (hint : ∀ i : ι, f (x i) = (fval i : EReal) ∧ g i ∈ subdifferential (innerₗ H) f (x i))
    (u : H) : operatorInterpEnvelope T c x g fval u ≤ f u := by
  rcases eq_or_ne (f u) ⊤ with hut | hut
  · exact hut ▸ le_top
  rw [operatorInterpEnvelope_eq_iSup]; refine iSup_le fun j ↦ ?_
  have hle := hf.toReal_add_inner_add_le (hint j).2 hut
  rw [(hint j).1, EReal.toReal_coe] at hle
  exact (EReal.coe_le_coe_iff.2 hle).trans_eq (EReal.coe_toReal hut (hf.isProper.ne_bot u))

/-- **Isotropic `μ`-strongly convex point-set interpolation** (`0 ≤ μ`). -/
theorem isStronglyConvexInterpolable_iff_forall {μ : ℝ} (hμ : 0 ≤ μ)
    (x g : ι → H) (fval : ι → ℝ) :
    IsOperatorInterpolable (ContinuousLinearMap.id ℝ H) μ x g fval ↔
      ∀ i j : ι, fval j + ⟪g j, x i - x j⟫ + μ / 2 * ‖x i - x j‖ ^ 2 ≤ fval i := by
  simpa using isOperatorInterpolable_iff_forall (T := ContinuousLinearMap.id ℝ H) hμ x g fval

/-- **Plain convex `Γ₀(H)` point-set interpolation**. -/
theorem isInGamma0Interpolable_iff_forall (x g : ι → H) (fval : ι → ℝ) :
    (∃ f : H → EReal, InGamma0 f ∧
      ∀ i : ι, f (x i) = (fval i : EReal) ∧ g i ∈ subdifferential (innerₗ H) f (x i)) ↔
      ∀ i j : ι, fval j + ⟪g j, x i - x j⟫ ≤ fval i := by
  simpa [isOperatorInterpolable_def] using
    isOperatorInterpolable_iff_forall (T := ContinuousLinearMap.id ℝ H) (le_refl (0 : ℝ)) x g fval

/-- **Coercive stationary-point attainment and operator-relative quadratic growth** (`0 < c`,
`0 < α`, `∀ v, α * ‖v‖ ≤ ‖T v‖`) on a Hilbert space `H`. -/
theorem IsOperatorStronglyConvex.exists_minimizer_of_boundedBelow [CompleteSpace H]
    {T : H →L[ℝ] K} {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hT : ∀ v : H, α * ‖v‖ ≤ ‖T v‖)
    {f : H → EReal} (hf : IsOperatorStronglyConvex T c f) :
    ∃ xStar : H, (0 : H) ∈ subdifferential (innerₗ H) f xStar ∧
      (∀ y : H, f y ≠ ⊤ → (f xStar).toReal + c / 2 * ‖T (y - xStar)‖ ^ 2 ≤ (f y).toReal) ∧
      (∀ y : H, f xStar ≤ f y) ∧ ∀ y : H, f y ≤ f xStar → y = xStar := by
  set μ : ℝ := c * α ^ 2
  have hμ : 0 < μ := by positivity
  have hf_id : IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) μ f :=
    hf.of_norm_sq_le fun v ↦ by
      simpa only [μ, ContinuousLinearMap.id_apply, mul_pow, mul_assoc] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hT v) 2) hc.le
  set xStar : H := proximalMap (fun y ↦ f y - ((μ / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
    ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩ 0
  have h0_mem : (0 : H) ∈ subdifferential (innerₗ H) f xStar :=
    (eq_proximalMap_iff_mem_subdifferential_id hμ hf_id 0 xStar).1 (by simp [xStar])
  have hx_top : f xStar ≠ ⊤ := ne_top_of_mem_subdifferential (innerₗ H) h0_mem
  have hqg : ∀ y : H, f y ≠ ⊤ → (f xStar).toReal + c / 2 * ‖T (y - xStar)‖ ^ 2 ≤ (f y).toReal :=
    fun y hy ↦ by simpa only [inner_zero_left, add_zero] using hf.toReal_add_inner_add_le h0_mem hy
  have hmin : ∀ y : H, f xStar ≤ f y := fun y ↦ by
    rcases eq_or_ne (f y) ⊤ with hyt | hyt
    · exact hyt ▸ le_top
    · rw [← EReal.coe_toReal hx_top (hf.isProper.ne_bot xStar),
        ← EReal.coe_toReal hyt (hf.isProper.ne_bot y), EReal.coe_le_coe_iff]
      linarith [hqg y hyt, show 0 ≤ c / 2 * ‖T (y - xStar)‖ ^ 2 by positivity]
  refine ⟨xStar, h0_mem, hqg, hmin, fun y hle ↦ ?_⟩
  have hy_top : f y ≠ ⊤ := ne_top_of_le_ne_top hx_top hle
  have hy_real := EReal.toReal_le_toReal hle (hf.isProper.ne_bot y) hx_top
  have hsq_le : ‖T (y - xStar)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith [hqg y hy_top]) (half_pos hc)
  have hT_zero : ‖T (y - xStar)‖ = 0 := sq_eq_zero_iff.1 (le_antisymm hsq_le (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (nonpos_of_mul_nonpos_right (by linarith [hT (y - xStar)]) hα) (norm_nonneg _)))

/-- Unique global minimizer existence under `α * ‖v‖ ≤ ‖T v‖` (`0 < c`, `0 < α`). -/
theorem IsOperatorStronglyConvex.existsUnique_minimizer_of_boundedBelow [CompleteSpace H]
    {T : H →L[ℝ] K} {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hT : ∀ v : H, α * ‖v‖ ≤ ‖T v‖)
    {f : H → EReal} (hf : IsOperatorStronglyConvex T c f) :
    ∃! xStar : H, ∀ y : H, f xStar ≤ f y := by
  obtain ⟨xStar, _, _, hmin, huniq⟩ := hf.exists_minimizer_of_boundedBelow hc hα hT
  exact ⟨xStar, hmin, fun y hy ↦ huniq y (hy xStar)⟩

/-- Unique global minimizer of `operatorInterpEnvelope` when `T` is bounded below. -/
theorem existsUnique_minimizer_operatorInterpEnvelope [CompleteSpace H] [CompleteSpace K]
    [Nonempty ι] {T : H →L[ℝ] K} {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hT : ∀ v : H, α * ‖v‖ ≤ ‖T v‖) {x g : ι → H} {fval : ι → ℝ}
    (hpair : ∀ i j : ι, fval j + ⟪g j, x i - x j⟫ + c / 2 * ‖T (x i - x j)‖ ^ 2 ≤ fval i) :
    ∃! xStar : H, ∀ y : H,
      operatorInterpEnvelope T c x g fval xStar ≤ operatorInterpEnvelope T c x g fval y :=
  ((operatorInterpEnvelope_interpolates_iff hc.le x g fval).2
    hpair).1.existsUnique_minimizer_of_boundedBelow hc hα hT

end OperatorInterpolation

/-! ### Baillon–Haddad co-coercivity and Legendre–Fenchel / Moreau–Yosida conjugate duality -/

section ConjugateDuality

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Smooth convex gradient inequality:** if `f : H → ℝ` is convex with Fréchet derivative
`innerSL ℝ (g x)` and `g` is `L`-Lipschitz (`0 < L`), then
`f x + ⟪g x, y - x⟫ + 1 / (2 * L) * ‖g x - g y‖ ^ 2 ≤ f y` for all `x y : H`. -/
theorem add_inner_add_div_norm_grad_sub_sq_le {f : H → ℝ} {g : H → H} {L : ℝ}
    (hL : 0 < L) (hconv : ConvexOn ℝ univ f)
    (hderiv : ∀ u, HasFDerivAt f (innerSL ℝ (g u)) u)
    (hlip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x y : H) :
    f x + ⟪g x, y - x⟫ + 1 / (2 * L) * ‖g x - g y‖ ^ 2 ≤ f y := by
  set z := y - (1 / L) • (g y - g x)
  have hf_xz : f x + ⟪g x, z - x⟫ ≤ f z := by
    simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using
      (strongConvexOn_zero.2 hconv).add_add_le_of_hasFDerivWithinAt
        (mem_univ x) (mem_univ z) (hderiv x).hasFDerivWithinAt
  have hf_yz := apply_le_add_inner_add_div_norm_sq hderiv hlip y z
  rw [show z - x = (y - x) - (1 / L) • (g y - g x) by simp only [z]; abel, inner_sub_right,
    real_inner_smul_right] at hf_xz
  rw [show z - y = -((1 / L) • (g y - g x)) by simp only [z]; abel, inner_neg_right,
    real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow] at hf_yz
  have hsub : ⟪g y, g y - g x⟫ - ⟪g x, g y - g x⟫ = ‖g y - g x‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hL_ne : L ≠ 0 := hL.ne'
  have hcomb : -(1 / L * ⟪g y, g y - g x⟫) + 1 / L * ⟪g x, g y - g x⟫ +
      L / 2 * ((1 / L) ^ 2 * ‖g y - g x‖ ^ 2) = -(1 / (2 * L) * ‖g y - g x‖ ^ 2) := by
    linear_combination -(1 / L) * hsub +
      (by field_simp; ring : -(1 / L * ‖g y - g x‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖g y - g x‖ ^ 2) =
        -(1 / (2 * L) * ‖g y - g x‖ ^ 2))
  rw [norm_sub_rev (g x) (g y)]; linarith

/-- **Baillon–Haddad co-coercivity:** for convex `L`-smooth `f` (`0 < L`),
`1 / L * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫`. -/
theorem div_norm_grad_sub_sq_le_inner {f : H → ℝ} {g : H → H} {L : ℝ}
    (hL : 0 < L) (hconv : ConvexOn ℝ univ f)
    (hderiv : ∀ u, HasFDerivAt f (innerSL ℝ (g u)) u)
    (hlip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x y : H) :
    1 / L * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ := by
  have h1 := add_inner_add_div_norm_grad_sub_sq_le hL hconv hderiv hlip x y
  have h2 := add_inner_add_div_norm_grad_sub_sq_le hL hconv hderiv hlip y x
  rw [norm_sub_rev (g y) (g x)] at h2
  have hin : ⟪g x, y - x⟫ + ⟪g y, x - y⟫ = -⟪g x - g y, x - y⟫ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
  have hL_ne : L ≠ 0 := hL.ne'
  have hadd : 1 / (2 * L) * ‖g x - g y‖ ^ 2 + 1 / (2 * L) * ‖g x - g y‖ ^ 2 =
      1 / L * ‖g x - g y‖ ^ 2 := by field_simp; ring
  linarith

/-- Reciprocity and Fenchel–Young identity at `g x` for a convex differentiable function `f`. -/
theorem mem_subdifferential_fenchelConjugate_grad {f : H → ℝ} {g : H → H}
    (hconv : ConvexOn ℝ univ f) (hderiv : ∀ u, HasFDerivAt f (innerSL ℝ (g u)) u) (x : H) :
    x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) (g x) ∧
      fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x) =
        ((⟪g x, x⟫ - f x : ℝ) : EReal) := by
  have hgx_mem : g x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x := by
    rw [mem_subdifferential_coe_iff]; intro z
    have h := (strongConvexOn_zero.2 hconv).add_add_le_of_hasFDerivWithinAt
      (mem_univ x) (mem_univ z) (hderiv x).hasFDerivWithinAt
    simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at h
    rwa [innerₗ_apply_apply, real_inner_comm (g x) (z - x)]
  have hrec := mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hgx_mem
  rw [flip_innerₗ] at hrec
  have hfy := fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hgx_mem
  rw [innerₗ_apply_apply, real_inner_comm (g x) x, ← EReal.coe_sub] at hfy
  exact ⟨hrec, hfy⟩

/-- **`(1 / L)`-strong convexity of the Legendre–Fenchel conjugate** of an `L`-smooth convex real
function `f` (`0 < L`) on any real inner product space `H`. -/
theorem isOperatorStronglyConvex_fenchelConjugate_of_smooth_convex {f : H → ℝ} {g : H → H}
    {L : ℝ} (hL : 0 < L) (hconv : ConvexOn ℝ univ f)
    (hderiv : ∀ u, HasFDerivAt f (innerSL ℝ (g u)) u)
    (hlip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) (1 / L)
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) := by
  set fStar := fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))
  let a : H → H → ℝ := fun x y ↦ ⟪x - (1 / L) • g x, y⟫ + 1 / (2 * L) * ‖g x‖ ^ 2 - f x
  have hL_ne : L ≠ 0 := hL.ne'
  have ha_id (x y : H) :
      a x y + (1 / L) / 2 * ‖y‖ ^ 2 = ⟪x, y⟫ - f x + 1 / (2 * L) * ‖y - g x‖ ^ 2 := by
    dsimp only [a]; rw [inner_sub_left, real_inner_smul_left, norm_sub_sq_real,
      real_inner_comm y (g x)]; field_simp; ring
  have hfStar_eq (y : H) :
      fStar y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) = ⨆ x : H, (a x y : EReal) := by
    have hsup_eq : fStar y = ⨆ x : H, ((a x y + (1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by
      refine le_antisymm ?_ (iSup_le fun x ↦ ?_)
      · rw [fenchelConjugate_le_iff]; intro x; rw [innerₗ_apply_apply, ← EReal.coe_sub]
        have hle : ⟪x, y⟫ - f x ≤ a x y + (1 / L) / 2 * ‖y‖ ^ 2 := by
          rw [ha_id]
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * L)) (sq_nonneg ‖y - g x‖)]
        exact (EReal.coe_le_coe_iff.2 hle).trans
          (le_iSup (fun z : H ↦ ((a z y + (1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) x)
      · set z := x + (1 / L) • (y - g x)
        have hsm := apply_le_add_inner_add_div_norm_sq hderiv hlip x z
        rw [show z - x = (1 / L) • (y - g x) by simp only [z]; abel, real_inner_smul_right,
          norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hsm
        have hdiff_in : ⟪y - g x, y⟫ - ⟪g x, y - g x⟫ = ‖y - g x‖ ^ 2 := by
          rw [real_inner_comm (y - g x) (g x), ← inner_sub_right, real_inner_self_eq_norm_sq]
        have hbound : a x y + (1 / L) / 2 * ‖y‖ ^ 2 ≤ ⟪z, y⟫ - f z := by
          rw [ha_id, show ⟪z, y⟫ = ⟪x, y⟫ + (1 / L) * ⟪y - g x, y⟫ by
            simp only [z, inner_add_left, real_inner_smul_left]]
          have hc : 1 / L * ⟪y - g x, y⟫ - 1 / L * ⟪g x, y - g x⟫ -
              L / 2 * ((1 / L) ^ 2 * ‖y - g x‖ ^ 2) = 1 / (2 * L) * ‖y - g x‖ ^ 2 := by
            linear_combination (1 / L) * hdiff_in +
              (by field_simp; ring : 1 / L * ‖y - g x‖ ^ 2 - L / 2 * ((1 / L) ^ 2 * ‖y - g x‖ ^ 2) =
                1 / (2 * L) * ‖y - g x‖ ^ 2)
          linarith
        have hfz := sub_le_fenchelConjugate (innerₗ H) (fun u ↦ (f u : EReal)) z y
        rw [innerₗ_apply_apply, ← EReal.coe_sub] at hfz
        exact (EReal.coe_le_coe_iff.2 hbound).trans hfz
    rw [hsup_eq, ereal_iSup_coe_add, EReal.add_sub_cancel_right]
  rw [isOperatorStronglyConvex_iff]; simp only [ContinuousLinearMap.id_apply, hfStar_eq]
  rw [inGamma0_iff]
  have hne_bot : ∀ y : H, (⨆ x : H, (a x y : EReal)) ≠ ⊥ := fun y ↦
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iSup (fun x : H ↦ (a x y : EReal)) 0)
  have hg0_fin : (⨆ x : H, (a x (g 0) : EReal)) ≠ ⊤ := by
    rw [← hfStar_eq (g 0)]
    dsimp only [fStar]
    rw [(mem_subdifferential_fenchelConjugate_grad hconv hderiv 0).2, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  refine ⟨isProper_iff.2 ⟨hne_bot, g 0, hg0_fin⟩, fun p₁ hp₁ p₂ hp₂ s t hs ht hst ↦ ?_,
    lowerSemicontinuous_iSup fun x ↦
      (continuous_coe_real_ereal.comp (by fun_prop : Continuous (a x))).lowerSemicontinuous⟩
  simp only [mem_ofPred_eq, iSup_le_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  intro x
  have haff : a x (s • p₁.1 + t • p₂.1) = s * a x p₁.1 + t * a x p₂.1 := by
    dsimp only [a]; simp only [inner_add_right, real_inner_smul_right]
    linear_combination (1 / (2 * L) * ‖g x‖ ^ 2 - f x) * hst.symm
  rw [haff]; nlinarith [hp₁ x, hp₂ x]

/-- **Moreau–Yosida conjugate representation** on a Hilbert space `H` for `(1 / L)`-strongly convex
`φ : H → EReal` (`0 < L`). -/
theorem fenchelConjugate_eq_coe_sub_moreauEnvelope [CompleteSpace H] {φ : H → EReal} {L : ℝ}
    (hL : 0 < L) (hφ : IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) (1 / L) φ) (x : H) :
    fenchelConjugate (innerₗ H) φ x = ((L / 2 * ‖x‖ ^ 2 -
      moreauEnvelope (fun y ↦ φ y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
        ⟨L, hL.le⟩ (L • x) : ℝ) : EReal) := by
  set ψ : H → EReal := fun y ↦ φ y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
  have hψ : InGamma0 ψ := by simpa [ψ] using isOperatorStronglyConvex_iff.1 hφ
  let τ : ℝ≥0 := ⟨L, hL.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hL
  have hφ_eq (y : H) : φ y = ψ y + (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) :=
    EReal.sub_add_cancel.symm
  have hsq (y : H) :
      ⟪y, x⟫ - (1 / L) / 2 * ‖y‖ ^ 2 = L / 2 * ‖x‖ ^ 2 - ‖L • x - y‖ ^ 2 / (2 * L) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hL.le, mul_pow, real_inner_smul_left,
      real_inner_comm x y]
    have hL_ne : L ≠ 0 := hL.ne'; field_simp; ring
  refine le_antisymm ?_ ?_
  · rw [fenchelConjugate_le_iff]; intro y
    rcases eq_or_ne (ψ y) ⊤ with hyt | hyt
    · rw [hφ_eq y, hyt, EReal.top_add_coe]; simp
    · have hme := moreauEnvelope_le_toReal_add_div hψ.isProper hψ.convex_epigraph
        hψ.lowerSemicontinuous hτ (L • x) hyt
      change moreauEnvelope ψ τ (L • x) ≤ (ψ y).toReal + ‖L • x - y‖ ^ 2 / (2 * L) at hme
      rw [hφ_eq y, ← EReal.coe_toReal hyt (hψ.isProper.ne_bot y), ← EReal.coe_add,
        innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith [hsq y]
  · set p := proximalMap ψ τ (L • x)
    have hp_top := apply_proximalMap_ne_top hψ.isProper hψ.convex_epigraph hψ.lowerSemicontinuous
      hτ (L • x)
    have hme_eq := moreauEnvelope_eq_toReal_add_div hψ.isProper hψ.convex_epigraph
      hψ.lowerSemicontinuous hτ (L • x)
    change moreauEnvelope ψ τ (L • x) = (ψ p).toReal + ‖L • x - p‖ ^ 2 / (2 * L) at hme_eq
    have hterm := sub_le_fenchelConjugate (innerₗ H) φ p x
    rw [hφ_eq p, ← EReal.coe_toReal hp_top (hψ.isProper.ne_bot p), ← EReal.coe_add,
      innerₗ_apply_apply, ← EReal.coe_sub] at hterm
    exact (EReal.coe_le_coe_iff.2 (by linarith [hsq p])).trans hterm

/-- Convexity of `x ↦ L / 2 * ‖x‖ ^ 2 - moreauEnvelope ψ ⟨L, hL.le⟩ (L • x)` (`0 < L`). -/
theorem convexOn_sub_moreauEnvelope_of_inv_stronglyConvex [CompleteSpace H] {φ : H → EReal}
    {L : ℝ} (hL : 0 < L) (hφ : IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) (1 / L) φ) :
    ConvexOn ℝ univ (fun x : H ↦ L / 2 * ‖x‖ ^ 2 -
      moreauEnvelope (fun y ↦ φ y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) ⟨L, hL.le⟩ (L • x)) := by
  set F : H → ℝ := fun x ↦ L / 2 * ‖x‖ ^ 2 -
    moreauEnvelope (fun y ↦ φ y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) ⟨L, hL.le⟩ (L • x)
  have hepi : Convex ℝ {p : H × ℝ | ((F p.1 : ℝ) : EReal) ≤ p.2} := by
    rw [show {p : H × ℝ | ((F p.1 : ℝ) : EReal) ≤ p.2} =
        {p : H × ℝ | fenchelConjugate (innerₗ H) φ p.1 ≤ p.2} by
      ext p; simp [F, fenchelConjugate_eq_coe_sub_moreauEnvelope hL hφ p.1]]
    exact convex_epigraph_fenchelConjugate (innerₗ H) φ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  simpa only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] using
    hepi (x := (x, F x)) (y := (y, F y)) (by simp) (by simp) ha hb hab

private lemma hasFDerivAt_half_mul_norm_sq (c : ℝ) (u : H) :
    HasFDerivAt (fun z : H ↦ c / 2 * ‖z‖ ^ 2) (innerSL ℝ (c • u)) u := by
  have hd : HasFDerivAt (fun z : H ↦ (c / 2) • ‖z‖ ^ 2) ((c / 2) • (2 • innerSL ℝ u)) u :=
    ((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_smul (c / 2)
  refine (show HasFDerivAt (fun z : H ↦ c / 2 * ‖z‖ ^ 2) _ u by convert hd using 1).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul,
    smul_eq_mul]; ring

/-- Fréchet gradient `proximalMap ψ ⟨L, hL.le⟩ (L • x)` of the Moreau–Yosida conjugate (`0 < L`). -/
theorem hasGradientAt_sub_moreauEnvelope_of_inv_stronglyConvex [CompleteSpace H] {φ : H → EReal}
    {L : ℝ} (hL : 0 < L)
    (hφ : IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) (1 / L) φ) (x : H) :
    HasGradientAt (fun z : H ↦ L / 2 * ‖z‖ ^ 2 -
        moreauEnvelope (fun y ↦ φ y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) ⟨L, hL.le⟩ (L • z))
      (proximalMap (fun y ↦ φ y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) ⟨L, hL.le⟩ (L • x)) x := by
  set ψ : H → EReal := fun y ↦ φ y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
  have hψ : InGamma0 ψ := by simpa [ψ] using isOperatorStronglyConvex_iff.1 hφ
  let τ : ℝ≥0 := ⟨L, hL.le⟩
  have hme_comp := (hasGradientAt_moreauEnvelope hψ.isProper hψ.convex_epigraph
    hψ.lowerSemicontinuous (NNReal.coe_pos.1 hL : 0 < τ) (L • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul L)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_half_mul_norm_sq L x).sub hme_comp).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  change (innerSL ℝ (L • x)) v -
      (((InnerProductSpace.toDual ℝ H) (L⁻¹ • (L • x - proximalMap ψ τ (L • x)))) (L • v)) =
    ((InnerProductSpace.toDual ℝ H) (proximalMap ψ τ (L • x))) v
  rw [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, mul_inv_cancel_left₀ hL.ne', inner_sub_left, real_inner_smul_left]; ring

/-- `L`-Lipschitz continuity of `x ↦ proximalMap ψ ⟨L, hL.le⟩ (L • x)` for `ψ ∈ Γ₀(H)`. -/
theorem lipschitzWith_proximalMap_smul [CompleteSpace H] {ψ : H → EReal} (hψ : InGamma0 ψ)
    {L : ℝ} (hL : 0 < L) :
    LipschitzWith ⟨L, hL.le⟩ (fun x : H ↦ proximalMap ψ ⟨L, hL.le⟩ (L • x)) := by
  have h1 := lipschitzWith_proximalMap hψ.isProper hψ.convex_epigraph hψ.lowerSemicontinuous
    (NNReal.coe_pos.1 hL : 0 < (⟨L, hL.le⟩ : ℝ≥0))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hxy := h1.dist_le_mul (L • x) (L • y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hL.le] at hxy ⊢
  exact hxy

/-- Primal–dual gradient/subdifferential equivalence for `(1 / L)`-strongly convex `φ` (`0 < L`). -/
theorem eq_proximalMap_smul_iff_mem_subdifferential [CompleteSpace H] {φ : H → EReal} {L : ℝ}
    (hL : 0 < L) (hφ : IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) (1 / L) φ) (x u : H) :
    u = proximalMap (fun y ↦ φ y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) ⟨L, hL.le⟩ (L • x) ↔
      x ∈ subdifferential (innerₗ H) φ u := by
  simpa only [one_div, inv_inv] using
    eq_proximalMap_iff_mem_subdifferential_id (one_div_pos.2 hL) hφ x u

/-- **Fenchel-dual `(id, 1 / L)`-interpolability** of `L`-smooth convex functions (`0 < L`). -/
theorem isOperatorInterpolable_dual_of_smooth_convex {f : H → ℝ} {gfn : H → H} {L : ℝ}
    (hL : 0 < L) (hconv : ConvexOn ℝ univ f) (hderiv : ∀ u, HasFDerivAt f (innerSL ℝ (gfn u)) u)
    (hlip : ∀ u v, ‖gfn u - gfn v‖ ≤ L * ‖u - v‖) {x g : ι → H} {fval : ι → ℝ}
    (hint : ∀ i : ι, f (x i) = fval i ∧ gfn (x i) = g i) :
    IsOperatorInterpolable (ContinuousLinearMap.id ℝ H) (1 / L) g x
      (fun i ↦ ⟪g i, x i⟫ - fval i) := by
  refine ⟨fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)),
    isOperatorStronglyConvex_fenchelConjugate_of_smooth_convex hL hconv hderiv hlip, fun i ↦ ?_⟩
  obtain ⟨hmem, hfy⟩ := mem_subdifferential_fenchelConjugate_grad hconv hderiv (x i)
  rw [(hint i).2] at hmem; rw [(hint i).2, (hint i).1] at hfy; exact ⟨hfy, hmem⟩

/-- **Primal `L`-smooth convex interpolation via Fenchel conjugation** (`0 < L`). -/
theorem fenchelConjugate_toReal_interpolates_of_inv_stronglyConvex [CompleteSpace H]
    {φ : H → EReal} {L : ℝ} (hL : 0 < L)
    (hφ : IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) (1 / L) φ)
    {x g : ι → H} {fval : ι → ℝ}
    (hint : ∀ i : ι, φ (g i) = ((⟪g i, x i⟫ - fval i : ℝ) : EReal) ∧
      x i ∈ subdifferential (innerₗ H) φ (g i)) :
    (∀ z : H, fenchelConjugate (innerₗ H) φ z =
        (((fenchelConjugate (innerₗ H) φ z).toReal : ℝ) : EReal)) ∧
      ConvexOn ℝ univ (fun z : H ↦ (fenchelConjugate (innerₗ H) φ z).toReal) ∧
      Differentiable ℝ (fun z : H ↦ (fenchelConjugate (innerₗ H) φ z).toReal) ∧
      LipschitzWith ⟨L, hL.le⟩ (∇ fun z : H ↦ (fenchelConjugate (innerₗ H) φ z).toReal) ∧
      ∀ i : ι, (fenchelConjugate (innerₗ H) φ (x i)).toReal = fval i ∧
        (∇ fun z : H ↦ (fenchelConjugate (innerₗ H) φ z).toReal) (x i) = g i := by
  set ψ : H → EReal := fun y ↦ φ y - (((1 / L) / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
  set F : H → ℝ := fun z ↦ L / 2 * ‖z‖ ^ 2 - moreauEnvelope ψ ⟨L, hL.le⟩ (L • z)
  have hconj (z : H) : fenchelConjugate (innerₗ H) φ z = (F z : EReal) :=
    fenchelConjugate_eq_coe_sub_moreauEnvelope hL hφ z
  have htoReal : (fun z : H ↦ (fenchelConjugate (innerₗ H) φ z).toReal) = F := by
    ext z; rw [hconj z, EReal.toReal_coe]
  set gradF : H → H := fun z ↦ proximalMap ψ ⟨L, hL.le⟩ (L • z)
  have hF_grad : ∀ z : H, HasGradientAt F (gradF z) z :=
    hasGradientAt_sub_moreauEnvelope_of_inv_stronglyConvex hL hφ
  have hgrad_eq : ∇ F = gradF := funext fun z ↦ (hF_grad z).gradient
  have hlipF : LipschitzWith ⟨L, hL.le⟩ (∇ F) :=
    hgrad_eq ▸ lipschitzWith_proximalMap_smul (isOperatorStronglyConvex_iff.1 hφ) hL
  refine ⟨fun z ↦ by rw [hconj z, EReal.toReal_coe],
    htoReal ▸ convexOn_sub_moreauEnvelope_of_inv_stronglyConvex hL hφ,
    htoReal ▸ fun z ↦ (hF_grad z).differentiableAt, htoReal ▸ hlipF, fun i ↦ ?_⟩
  have hgi : gradF (x i) = g i :=
    ((eq_proximalMap_smul_iff_mem_subdifferential hL hφ (x i) (g i)).2 (hint i).2).symm
  have hfy := fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) (hint i).2
  rw [hconj (x i), innerₗ_apply_apply, (hint i).1, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hfy
  rw [hconj (x i), EReal.toReal_coe]
  exact ⟨by linarith, by rw [htoReal, hgrad_eq, hgi]⟩

end ConjugateDuality

/-! ### Non-vacuity, operator separation, and primal–dual sharpness witnesses -/

section Witnesses

/-- **Nontrivial positive and `Γ₀(H)` negative witnesses for `IsOperatorStronglyConvex`**. -/
theorem exists_nontrivial_isOperatorStronglyConvex_and_not
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] {c : ℝ} (hc : 0 < c) :
    ∃ (fPos fNeg : H → EReal) (u : H),
      u ≠ 0 ∧ IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) c fPos ∧
        0 < (fPos u).toReal ∧ InGamma0 fNeg ∧
        ¬ IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) c fNeg := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
  let fPos : H → EReal := fun z ↦ ((c / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  let fNeg : H → EReal := fun _ ↦ ((0 : ℝ) : EReal)
  have hfPos : IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) c fPos := by
    rw [isOperatorStronglyConvex_coe_iff_strongConvexOn (by fun_prop), strongConvexOn_iff_convex]
    convert convexOn_const (0 : ℝ) convex_univ using 1; ext z; ring
  have hfNeg_not : ¬ IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) c fNeg := by
    rw [isOperatorStronglyConvex_coe_iff_strongConvexOn continuous_const, strongConvexOn_iff_convex]
    intro hconv
    have hmid := hconv.2 (mem_univ u) (mem_univ (-u))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) = 0 := by module
    simp only [hcomb, smul_eq_mul, norm_zero, norm_neg] at hmid; nlinarith
  refine ⟨fPos, fNeg, u, hu, hfPos, ?_,
    inGamma0_coe_of_convexOn (convexOn_const 0 convex_univ) continuous_const, hfNeg_not⟩
  dsimp only [fPos]; rw [EReal.toReal_coe]; positivity

/-- **Separation between projection-relative and isotropic strong convexity on `ℝ²`**. -/
theorem exists_operatorInterpolable_not_id_fin2 :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (x g : Fin 2 → EuclideanSpace ℝ (Fin 2)) (fval : Fin 2 → ℝ),
      x 0 ≠ x 1 ∧ IsOperatorInterpolable T 1 x g fval ∧
        ¬ IsOperatorInterpolable (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          1 x g fval := by
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [e1] at h1
  refine ⟨EuclideanSpace.proj (0 : Fin 2), ![0, e1], ![0, 0], ![0, 0], Ne.symm he1_ne, ?_, ?_⟩
  · rw [isOperatorInterpolable_iff_forall zero_le_one]
    intro i j; fin_cases i <;> fin_cases j <;> simp [e1]
  · rw [isStronglyConvexInterpolable_iff_forall zero_le_one]
    intro hall; have h10 := hall 1 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_left, sub_zero, add_zero,
      zero_add] at h10
    linarith [sq_pos_of_pos (norm_pos_iff.2 he1_ne)]

/-- **Primal–dual sharpness witness**: `(id, 1)`-interpolable yet dual fails `(id, 1 / 2)`. -/
theorem exists_operatorInterpolable_not_dual_inv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (x g : Fin 2 → H) (fval : Fin 2 → ℝ),
      x 0 ≠ x 1 ∧ IsOperatorInterpolable (ContinuousLinearMap.id ℝ H) 1 x g fval ∧
        ¬ IsOperatorInterpolable (ContinuousLinearMap.id ℝ H) (1 / 2) g x
          (fun i ↦ ⟪g i, x i⟫ - fval i) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  let x : Fin 2 → H := ![0, v]
  let g : Fin 2 → H := ![0, (3 : ℝ) • v]
  let fval : Fin 2 → ℝ := ![0, 3 / 2 * ‖v‖ ^ 2]
  have hnorm_3 : ‖(3 : ℝ) • v‖ ^ 2 = 9 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
  have hin_3 : ⟪(3 : ℝ) • v, v⟫ = 3 * ‖v‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  refine ⟨x, g, fval, Ne.symm hv, ?_, ?_⟩
  · rw [isStronglyConvexInterpolable_iff_forall zero_le_one]
    intro i j; fin_cases i <;> fin_cases j <;> simp [x, g, fval, hin_3] <;> linarith
  · rw [isStronglyConvexInterpolable_iff_forall (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro hall; have h01 := hall 0 1
    simp only [x, g, fval, Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_left, sub_zero,
      zero_sub, inner_neg_right, norm_neg, hin_3, hnorm_3] at h01
    have hinner_v : ⟪v, (3 : ℝ) • v⟫ = 3 * ‖v‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hinner_v] at h01; linarith

end Witnesses

end Optimization

end
