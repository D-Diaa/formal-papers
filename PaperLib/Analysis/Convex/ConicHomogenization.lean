/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Data.EReal.PosPartClosure
public import TauCeti.Analysis.Convex.FenchelMoreau

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Positive-Part Conic Homogenization, Scaled Fenchel Conjugates, and Maréchal Duality

This module introduces the `ℝ≥0∞`-valued positive-part conic homogenization
`PaperLib.ennrealHomogenization` of an extended-real functional `f : E → EReal`, relates its
`EReal` lift to `PaperLib.posPartClosure`, establishes positive-scaling and homogenization-slice
laws for Legendre–Fenchel conjugates, proves unconditional and homogenized `ℝ≥0∞` Fenchel–Young
inequalities, and derives Maréchal indicator conjugate formulas and Fenchel–Moreau biconjugate
recovery for `posPartClosure ∘ f`.

## Main definitions

- `PaperLib.ennrealHomogenization`: for `f : E → EReal` and `p = (x, t) : E × ℝ`, returns
  `ENNReal.ofReal t * (f (t⁻¹ • x)).toENNReal` when `0 < t`, and `⊤` when `t ≤ 0`.

## Main results

- `PaperLib.coe_ennrealHomogenization_eq_posPartClosure_comp`,
  `PaperLib.convex_epigraph_coe_ennrealHomogenization`: lifting `ennrealHomogenization f` to
  `EReal` coincides with conic homogenization of `posPartClosure ∘ f` and preserves epigraph
  convexity.
- `PaperLib.fenchelConjugate_coe_mul_smul`, `PaperLib.fenchelConjugate_homogenizationSlice`,
  `PaperLib.toENNReal_fenchelConjugate_eq_iSup`,
  `PaperLib.toENNReal_fenchelConjugate_coe_mul_smul`,
  `PaperLib.toENNReal_fenchelConjugate_coe_mul`,
  `PaperLib.toENNReal_fenchelConjugate_homogenizationSlice`: joint positive scaling,
  homogenization-slice scaling, and `ℝ≥0∞` supremum formulas for Legendre–Fenchel conjugates.
- `PaperLib.ennreal_fenchelYoung_le`, `PaperLib.ennreal_fenchelYoung_homogenization_le`:
  unconditional `ℝ≥0∞` Fenchel–Young inequalities.
- `PaperLib.fenchelConjugate_coe_ennrealHomogenization_ite`,
  `PaperLib.toENNReal_fenchelConjugate_scaledHomogenization_ite`,
  `PaperLib.fenchelConjugate_flip_fenchelConjugate_posPartClosure_eq`: Maréchal conjugate indicator
  formulas and Fenchel–Moreau biconjugate recovery for `posPartClosure ∘ f`.

## References

- Pierre Maréchal (2005), *On a functional operation generating convex functions, Part 1: Duality*,
  Journal of Optimization Theory and Applications 126(1), pp. 175–189,
  `doi:10.1007/s10957-005-2667-0`.
- R. Tyrrell Rockafellar (1970), *Convex Analysis*, Princeton Mathematical Series, Vol. 28,
  Princeton University Press, `doi:10.1515/9781400873173`.
- R. Tyrrell Rockafellar and Roger J.-B. Wets (1998), *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften, Vol. 317, Springer, `doi:10.1007/978-3-642-02431-3`.
-/

public section

noncomputable section

open Set

namespace PaperLib

/-! ### Positive-part conic homogenization in `ℝ≥0∞` -/

section HomogenizationBasic

variable {E : Type*} [SMul ℝ E]

/-- Positive-part conic homogenization `ENNReal.ofReal t * (f (t⁻¹ • x)).toENNReal` for `0 < t`,
and `⊤` for `t ≤ 0`. -/
def ennrealHomogenization (f : E → EReal) (p : E × ℝ) : ENNReal :=
  if 0 < p.2 then ENNReal.ofReal p.2 * (f (p.2⁻¹ • p.1)).toENNReal else ⊤

/-- `ennrealHomogenization f p` equals the nonnegative truncation of the extended-real conic
homogenization of `f` at `p`. -/
theorem ennrealHomogenization_eq_toENNReal (f : E → EReal) (p : E × ℝ) :
    ennrealHomogenization f p = (TauCeti.erealPerspective f p).toENNReal := by
  unfold ennrealHomogenization
  by_cases hp : 0 < p.2
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hp).elim), TauCeti.erealPerspective_of_pos f hp,
      toENNReal_coe_mul_of_pos hp]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hp h).elim),
      TauCeti.erealPerspective_of_nonpos f (not_lt.1 hp), EReal.toENNReal_top]

/-- On `0 < p.2`, `ennrealHomogenization f p = ENNReal.ofReal p.2 * (f (p.2⁻¹ • p.1)).toENNReal`. -/
@[simp, grind =] theorem ennrealHomogenization_of_pos (f : E → EReal) {p : E × ℝ} (hp : 0 < p.2) :
    ennrealHomogenization f p = ENNReal.ofReal p.2 * (f (p.2⁻¹ • p.1)).toENNReal := by
  unfold ennrealHomogenization
  exact ite_eq_left_iff.mpr (fun h ↦ (h hp).elim)

/-- On `p.2 ≤ 0`, `ennrealHomogenization f p` evaluates to `⊤`. -/
@[simp, grind =] theorem ennrealHomogenization_of_nonpos (f : E → EReal) {p : E × ℝ}
    (hp : p.2 ≤ 0) : ennrealHomogenization f p = ⊤ := by
  unfold ennrealHomogenization
  exact ite_eq_right_iff.mpr (fun h ↦ (not_lt.2 hp h).elim)

/-- At height `0`, `ennrealHomogenization f` evaluates to `⊤`. -/
@[grind =] theorem ennrealHomogenization_zero_right (f : E → EReal) (x : E) :
    ennrealHomogenization f (x, 0) = ⊤ := ennrealHomogenization_of_nonpos f le_rfl

/-- Monotonicity of `ennrealHomogenization` with respect to pointwise order on `E → EReal`. -/
theorem ennrealHomogenization_mono {f g : E → EReal} (hfg : f ≤ g) :
    ennrealHomogenization f ≤ ennrealHomogenization g := by
  intro p
  rw [ennrealHomogenization_eq_toENNReal, ennrealHomogenization_eq_toENNReal]
  by_cases hp : 0 < p.2
  · rw [TauCeti.erealPerspective_of_pos f hp, TauCeti.erealPerspective_of_pos g hp]
    exact EReal.toENNReal_le_toENNReal
      (mul_le_mul_of_nonneg_left (hfg _) (EReal.coe_nonneg.2 hp.le))
  · rw [TauCeti.erealPerspective_of_nonpos f (not_lt.1 hp),
      TauCeti.erealPerspective_of_nonpos g (not_lt.1 hp)]

/-- On `0 < p.2`, `ennrealHomogenization` of a real-valued map agrees with `ENNReal.ofReal` of its
real conic homogenization. -/
theorem ennrealHomogenization_coe_real_of_pos (f : E → ℝ) {p : E × ℝ} (hp : 0 < p.2) :
    ennrealHomogenization (fun x ↦ (f x : EReal)) p =
      ENNReal.ofReal (TauCeti.realPerspective f p) := by
  rw [ennrealHomogenization_eq_toENNReal, TauCeti.erealPerspective_coe_of_pos f hp,
    EReal.real_coe_toENNReal]

/-- Lifting `ennrealHomogenization f p` to `EReal` applies `posPartClosure` after homogenization. -/
theorem coe_ennrealHomogenization_eq_posPartClosure (f : E → EReal) (p : E × ℝ) :
    ((ennrealHomogenization f p : ENNReal) : EReal) =
      posPartClosure (TauCeti.erealPerspective f p) := by
  rw [ennrealHomogenization_eq_toENNReal, posPartClosure_apply]

/-- Lifting `ennrealHomogenization f p` to `EReal` homogenizes `posPartClosure ∘ f`. -/
theorem coe_ennrealHomogenization_eq_posPartClosure_comp (f : E → EReal) (p : E × ℝ) :
    ((ennrealHomogenization f p : ENNReal) : EReal) =
      TauCeti.erealPerspective (fun x ↦ posPartClosure (f x)) p := by
  by_cases hp : 0 < p.2
  · rw [ennrealHomogenization_of_pos f hp, TauCeti.erealPerspective_of_pos _ hp,
      coe_ennreal_ofReal_mul_of_nonneg hp.le, posPartClosure_apply]
  · rw [ennrealHomogenization_of_nonpos f (not_lt.1 hp),
      TauCeti.erealPerspective_of_nonpos _ (not_lt.1 hp), EReal.coe_ennreal_top]

/-- When `f ≥ 0` everywhere, `(ennrealHomogenization f p : EReal)` agrees with extended-real
homogenization of `f`. -/
theorem coe_ennrealHomogenization_of_nonneg {f : E → EReal} (hf : ∀ x, 0 ≤ f x) (p : E × ℝ) :
    ((ennrealHomogenization f p : ENNReal) : EReal) = TauCeti.erealPerspective f p := by
  rw [coe_ennrealHomogenization_eq_posPartClosure_comp]
  congr 1; ext x; exact posPartClosure_of_nonneg (hf x)

end HomogenizationBasic

section HomogenizationAction

variable {E : Type*} [MulAction ℝ E]

/-- At height `1`, `ennrealHomogenization f (x, 1)` recovers `(f x).toENNReal`. -/
@[grind =] theorem ennrealHomogenization_one (f : E → EReal) (x : E) :
    ennrealHomogenization f (x, 1) = (f x).toENNReal := by
  rw [ennrealHomogenization_eq_toENNReal, TauCeti.erealPerspective_one]

/-- Positive homogeneity of degree `1` for `ennrealHomogenization` under `0 < c`. -/
theorem ennrealHomogenization_smul_of_pos (f : E → EReal) {c : ℝ} (hc : 0 < c) (p : E × ℝ) :
    ennrealHomogenization f (c • p) = ENNReal.ofReal c * ennrealHomogenization f p := by
  by_cases hp : 0 < p.2
  · rw [ennrealHomogenization_eq_toENNReal,
      TauCeti.erealPerspective_smul_of_pos f hc hp, toENNReal_coe_mul_of_pos hc,
      ← ennrealHomogenization_eq_toENNReal]
  · have hcp : (c • p).2 ≤ 0 := by
      simpa [Prod.smul_snd, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hp)
    rw [ennrealHomogenization_of_nonpos f hcp, ennrealHomogenization_of_nonpos f (not_lt.1 hp),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']

end HomogenizationAction

section HomogenizationConvex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Epigraph convexity of `posPartClosure ∘ f` is invariant under positive real scaling. -/
theorem convex_epigraph_coe_mul_posPartClosure_iff {c : ℝ} (hc : 0 < c) (f : E → EReal) :
    Convex ℝ {p : E × ℝ | (c : EReal) * posPartClosure (f p.1) ≤ p.2} ↔
      Convex ℝ {p : E × ℝ | posPartClosure (f p.1) ≤ p.2} :=
  TauCeti.convex_epigraph_coe_mul_iff hc (fun x ↦ posPartClosure (f x))

/-- Epigraph convexity of `f` lifts to epigraph convexity of `(ennrealHomogenization f · : EReal)`.
-/
theorem convex_epigraph_coe_ennrealHomogenization {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {q : (E × ℝ) × ℝ | ((ennrealHomogenization f q.1 : ENNReal) : EReal) ≤ q.2} := by
  have heq : {q : (E × ℝ) × ℝ | ((ennrealHomogenization f q.1 : ENNReal) : EReal) ≤ q.2} =
      {q : (E × ℝ) × ℝ | (0 : ℝ) ≤ q.2} ∩
        {q : (E × ℝ) × ℝ | TauCeti.erealPerspective f q.1 ≤ q.2} := by
    ext q; simp only [mem_ofPred_eq, mem_inter_iff, coe_ennrealHomogenization_eq_posPartClosure,
      posPartClosure_eq_max, max_le_iff, EReal.coe_nonneg]
  rw [heq]
  refine Convex.inter (fun q₁ hq₁ q₂ hq₂ a b ha hb _ ↦ ?_)
    (TauCeti.convex_epigraph_erealPerspective hf)
  simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
  exact add_nonneg (mul_nonneg ha hq₁) (mul_nonneg hb hq₂)

end HomogenizationConvex

/-! ### Scaled Fenchel conjugates, Fenchel–Young inequalities, and Maréchal duality -/

section ConjugateAndMarechal

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- Nonnegative truncation of the Fenchel conjugate expressed as an `ℝ≥0∞` supremum. -/
theorem toENNReal_fenchelConjugate_eq_iSup (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (y : F) :
    (TauCeti.fenchelConjugate B f y).toENNReal = ⨆ x : E, ((B x y : EReal) - f x).toENNReal := by
  rw [TauCeti.fenchelConjugate_apply, EReal.toENNReal_iSup]

/-- Scaling functional and dual variable by `0 < c` scales the Fenchel conjugate by `c`. -/
theorem fenchelConjugate_coe_mul_smul (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) {c : ℝ}
    (hc : 0 < c) (y : F) :
    TauCeti.fenchelConjugate B (fun x ↦ (c : EReal) * f x) (c • y) =
      (c : EReal) * TauCeti.fenchelConjugate B f y := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, EReal.coe_mul_iSup_of_pos hc]
  refine iSup_congr fun x ↦ ?_
  rw [map_smul, smul_eq_mul, EReal.coe_mul,
    ← EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c)]

/-- Scaling the functional by `0 < c` satisfies `(c f)⋆ y = c * f⋆ (c⁻¹ • y)`. -/
theorem fenchelConjugate_coe_mul (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) {c : ℝ} (hc : 0 < c)
    (y : F) :
    TauCeti.fenchelConjugate B (fun x ↦ (c : EReal) * f x) y =
      (c : EReal) * TauCeti.fenchelConjugate B f (c⁻¹ • y) := by
  have h := fenchelConjugate_coe_mul_smul B f hc (c⁻¹ • y); rwa [smul_inv_smul₀ hc.ne'] at h

/-- Homogenization of `fenchelConjugate` along the slice `x ↦ (c : EReal) * f (c⁻¹ • x)`. -/
theorem fenchelConjugate_homogenizationSlice (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) {c : ℝ}
    (hc : 0 < c) (y : F) :
    TauCeti.fenchelConjugate B (fun x ↦ (c : EReal) * f (c⁻¹ • x)) y =
      (c : EReal) * TauCeti.fenchelConjugate B f y := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, EReal.coe_mul_iSup_of_pos hc]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun u ↦ ?_)
  · have hpair : (B x y : EReal) = (c : EReal) * (B (c⁻¹ • x) y : EReal) := by
      rw [← EReal.coe_mul, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, smul_inv_smul₀ hc.ne']
    rw [hpair, ← EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c),
      ← EReal.coe_mul_iSup_of_pos hc]
    exact mul_le_mul_of_nonneg_left (le_iSup (fun u ↦ (B u y : EReal) - f u) (c⁻¹ • x))
      (EReal.coe_nonneg.2 hc.le)
  · have hpair : (c : EReal) * (B u y : EReal) = (B (c • u) y : EReal) := by
      rw [← EReal.coe_mul, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul]
    rw [EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c), hpair]
    have hinv : f u = f (c⁻¹ • (c • u)) := by rw [inv_smul_smul₀ hc.ne']
    conv_lhs => rhs; rhs; rw [hinv]
    exact le_iSup (fun x ↦ (B x y : EReal) - (c : EReal) * f (c⁻¹ • x)) (c • u)

/-- Nonnegative-truncated Fenchel conjugate scaling at `(c f)⋆ (c • y)`. -/
theorem toENNReal_fenchelConjugate_coe_mul_smul (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) {c : ℝ}
    (hc : 0 < c) (y : F) :
    (TauCeti.fenchelConjugate B (fun x ↦ (c : EReal) * f x) (c • y)).toENNReal =
      ENNReal.ofReal c * (TauCeti.fenchelConjugate B f y).toENNReal := by
  rw [fenchelConjugate_coe_mul_smul B f hc y, toENNReal_coe_mul_of_pos hc]

/-- Nonnegative-truncated Fenchel conjugate scaling `(c f)⋆ y`. -/
theorem toENNReal_fenchelConjugate_coe_mul (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) {c : ℝ}
    (hc : 0 < c) (y : F) :
    (TauCeti.fenchelConjugate B (fun x ↦ (c : EReal) * f x) y).toENNReal =
      ENNReal.ofReal c * (TauCeti.fenchelConjugate B f (c⁻¹ • y)).toENNReal := by
  rw [fenchelConjugate_coe_mul B f hc y, toENNReal_coe_mul_of_pos hc]

/-- Nonnegative-truncated Fenchel conjugate along the slice `x ↦ (c : EReal) * f (c⁻¹ • x)`. -/
theorem toENNReal_fenchelConjugate_homogenizationSlice (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    {c : ℝ} (hc : 0 < c) (y : F) :
    (TauCeti.fenchelConjugate B (fun x ↦ (c : EReal) * f (c⁻¹ • x)) y).toENNReal =
      ENNReal.ofReal c * (TauCeti.fenchelConjugate B f y).toENNReal := by
  rw [fenchelConjugate_homogenizationSlice B f hc y, toENNReal_coe_mul_of_pos hc]

/-- Nonnegative-truncated Fenchel conjugate division cancellation. -/
theorem toENNReal_fenchelConjugate_div_coe_cancel (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    {c : ℝ} (hc : 0 < c) (y : F) :
    (TauCeti.fenchelConjugate B (fun x ↦ f x / (c : EReal)) y).toENNReal * ENNReal.ofReal c =
      (TauCeti.fenchelConjugate B f (c • y)).toENNReal := by
  have hdiv : (fun x ↦ f x / (c : EReal)) = fun x ↦ ((c⁻¹ : ℝ) : EReal) * f x := by
    ext x; rw [EReal.div_eq_inv_mul, EReal.coe_inv]
  rw [hdiv, toENNReal_fenchelConjugate_coe_mul B f (inv_pos.2 hc) y, inv_inv, mul_comm,
    ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- Unconditional `ℝ≥0∞` Fenchel–Young inequality. -/
theorem ennreal_fenchelYoung_le (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (x : E) (y : F) :
    ENNReal.ofReal (B x y) ≤ (f x).toENNReal + (TauCeti.fenchelConjugate B f y).toENNReal := by
  by_cases hx_bot : f x = ⊥
  · rw [TauCeti.fenchelConjugate_eq_top_of_eq_bot B hx_bot y, EReal.toENNReal_top, add_top]
    exact le_top
  · by_cases hx_top : f x = ⊤
    · rw [hx_top, EReal.toENNReal_top, top_add]; exact le_top
    · have hfy_le :=
        TauCeti.le_add_fenchelConjugate B hx_bot (TauCeti.fenchelConjugate_ne_bot B hx_top y)
      have hpos : (B x y : EReal) ≤
          ((f x).toENNReal : EReal) + ((TauCeti.fenchelConjugate B f y).toENNReal : EReal) :=
        hfy_le.trans (add_le_add (by rw [EReal.coe_toENNReal_eq_max]; exact le_max_right _ _)
          (by rw [EReal.coe_toENNReal_eq_max]; exact le_max_right _ _))
      rwa [← EReal.coe_ennreal_add, ← EReal.toENNReal_le_iff, EReal.real_coe_toENNReal] at hpos

/-- Homogenized `ℝ≥0∞` Fenchel–Young inequality valid for all `t : ℝ`. -/
theorem ennreal_fenchelYoung_homogenization_le (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (x : E) (t : ℝ) (y : F) :
    ENNReal.ofReal (B x y) ≤
      ennrealHomogenization f (x, t) +
        ENNReal.ofReal t * (TauCeti.fenchelConjugate B f y).toENNReal := by
  by_cases ht : 0 < t
  · have hmul := mul_le_mul_of_nonneg_left (ennreal_fenchelYoung_le B f (t⁻¹ • x) y)
      (zero_le : (0 : ENNReal) ≤ ENNReal.ofReal t)
    rw [mul_add, ← ENNReal.ofReal_mul ht.le] at hmul
    have hpair : t * B (t⁻¹ • x) y = B x y := by
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, smul_inv_smul₀ ht.ne']
    rw [hpair] at hmul; rwa [ennrealHomogenization_of_pos f (p := (x, t)) ht]
  · rw [ennrealHomogenization_of_nonpos f (not_lt.1 ht), top_add]; exact le_top

/-- Nonnegative-truncated Maréchal conjugate indicator formula for proper `f`. -/
theorem toENNReal_fenchelConjugate_homogenization_ite (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf : TauCeti.IsProper f) (y : F) (τ : ℝ) :
    (TauCeti.fenchelConjugate (TauCeti.prodPairing B) (TauCeti.erealPerspective f)
      (y, τ)).toENNReal = if TauCeti.fenchelConjugate B f y ≤ (-τ : ℝ) then 0 else ⊤ := by
  rw [TauCeti.fenchelConjugate_erealPerspective_ite B hf y τ]; split_ifs <;> simp

/-- Maréchal conjugate indicator formula for the `EReal`-lifted positive-part homogenization. -/
theorem fenchelConjugate_coe_ennrealHomogenization_ite (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf : TauCeti.IsProper f) (y : F) (τ : ℝ) :
    TauCeti.fenchelConjugate (TauCeti.prodPairing B)
      (fun p ↦ ((ennrealHomogenization f p : ENNReal) : EReal)) (y, τ) =
      if TauCeti.fenchelConjugate B (fun x ↦ posPartClosure (f x)) y ≤ (-τ : ℝ) then 0 else ⊤ := by
  have hprop : TauCeti.IsProper (fun x ↦ posPartClosure (f x)) := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun x ↦ by rw [posPartClosure_apply]; exact EReal.coe_ennreal_ne_bot _, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top; refine ⟨x₀, ?_⟩
    rw [posPartClosure_apply]
    exact mt EReal.coe_ennreal_eq_top_iff.1 (EReal.toENNReal_ne_top_iff.2 hx₀)
  rw [show (fun p : E × ℝ ↦ ((ennrealHomogenization f p : ENNReal) : EReal)) =
    TauCeti.erealPerspective (fun x ↦ posPartClosure (f x)) from
    funext (coe_ennrealHomogenization_eq_posPartClosure_comp f),
    TauCeti.fenchelConjugate_erealPerspective_ite B hprop y τ]

/-- `ℝ≥0∞` Maréchal conjugate indicator formula for `ennrealHomogenization`. -/
theorem toENNReal_fenchelConjugate_coe_ennrealHomogenization_ite (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {f : E → EReal} (hf : TauCeti.IsProper f) (y : F) (τ : ℝ) :
    (TauCeti.fenchelConjugate (TauCeti.prodPairing B)
      (fun p ↦ ((ennrealHomogenization f p : ENNReal) : EReal)) (y, τ)).toENNReal =
      if TauCeti.fenchelConjugate B (fun x ↦ posPartClosure (f x)) y ≤ (-τ : ℝ) then 0 else ⊤ := by
  rw [fenchelConjugate_coe_ennrealHomogenization_ite B hf y τ]; split_ifs <;> simp

/-- Scaled Maréchal homogenization-conjugate threshold formula on `τ ≤ 0` in `ℝ≥0∞`. -/
theorem toENNReal_fenchelConjugate_scaledHomogenization_ite (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {f : E → EReal} (hf : TauCeti.IsProper f) {c : ℝ} (hc : 0 < c) (y : F) {τ : ℝ}
    (hτ : τ ≤ 0) :
    (TauCeti.fenchelConjugate (TauCeti.prodPairing B)
      (TauCeti.erealPerspective (fun x ↦ (c : EReal) * f x)) (c • y, τ)).toENNReal =
      if ENNReal.ofReal c * (TauCeti.fenchelConjugate B f y).toENNReal ≤ ENNReal.ofReal (-τ) then 0
      else ⊤ := by
  have hprop : TauCeti.IsProper (fun x ↦ (c : EReal) * f x) := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun x ↦ (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hf.ne_bot x),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hc.le)⟩, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
    exact ⟨x₀, (EReal.mul_ne_top _ _).2 ⟨.inl (EReal.coe_ne_bot _),
      .inl (EReal.coe_nonneg.2 hc.le), .inl (EReal.coe_ne_top _), .inr hx₀⟩⟩
  rw [toENNReal_fenchelConjugate_homogenization_ite B hprop (c • y) τ,
    fenchelConjugate_coe_mul_smul B f hc y]
  have hiff : (c : EReal) * TauCeti.fenchelConjugate B f y ≤ ((-τ : ℝ) : EReal) ↔
      ENNReal.ofReal c * (TauCeti.fenchelConjugate B f y).toENNReal ≤ ENNReal.ofReal (-τ) := by
    rw [← toENNReal_coe_mul_of_pos hc, EReal.toENNReal_le_iff, EReal.coe_ennreal_ofReal,
      max_eq_left (neg_nonneg.2 hτ)]
  simp only [hiff]

end ConjugateAndMarechal

section Biconjugate

/-- Fenchel–Moreau biconjugate recovery for `posPartClosure ∘ f` when epigraph-convex and lower
semicontinuous. -/
theorem fenchelConjugate_flip_fenchelConjugate_posPartClosure_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | posPartClosure (f p.1) ≤ p.2})
    (hlsc : LowerSemicontinuous (fun x ↦ posPartClosure (f x))) :
    TauCeti.fenchelConjugate B.flip
      (TauCeti.fenchelConjugate B (fun x ↦ posPartClosure (f x))) =
      fun x ↦ posPartClosure (f x) :=
  TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := B) hB hf hlsc
    (fun x ↦ by rw [posPartClosure_apply]; exact EReal.coe_ennreal_ne_bot _)

end Biconjugate

end PaperLib
end
end
