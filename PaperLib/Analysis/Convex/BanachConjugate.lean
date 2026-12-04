module

public import PaperLib.Analysis.Convex.BanachStrongConvex
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Conjugate Smoothness and Dual Gradient Mapping on Banach Spaces

This module formalizes Zălinescu's Banach-space duality between primal strong convexity and dual
$C^{1,1}$ Fréchet smoothness (*Convex Analysis in General Vector Spaces*, 2002, Corollary 3.5.11),
valid on arbitrary real Banach spaces $X$ without any reflexivity or Hilbert-space assumption.

For any proper, lower semicontinuous, $c_0$-strongly convex extended-real functional
$f : X \to (-\infty, +\infty]$ with $c_0 > 0$:

* the Legendre--Fenchel conjugate $f^* : X^* \to \overline{\mathbb{R}}$ with respect to
  `(topDualPairing ℝ X).flip` is finite everywhere on $X^*$ and its real representative is convex
  on `Set.univ`;
* when $X$ is complete, every $\xi \in X^*$ admits a unique primal subgradient preimage
  `conjGrad f ξ : X` satisfying $\xi \in \partial f(\mathrm{conjGrad}\,f\,\xi)$ and realizing
  $f^*(\xi) = \langle \xi, \mathrm{conjGrad}\,f\,\xi \rangle - f(\mathrm{conjGrad}\,f\,\xi)$;
* `conjGrad f : StrongDual ℝ X → X` is globally $\frac{1}{2 c_0}$-Lipschitz continuous;
* the finite conjugate $\xi \mapsto (f^*(\xi)).\mathrm{toReal}$ satisfies global quadratic sandwich
  bounds around every $\xi \in X^*$, is continuously Fréchet differentiable of class $C^1$ on $X^*$,
  and has Fréchet derivative at $\xi$ represented in $X^{**}$ by the primal element
  `NormedSpace.inclusionInDoubleDual ℝ X (conjGrad f ξ)`.

## Main declarations

* `ConvexAnalysis.IsBanachStronglyConvexWith.fenchelConjugate_ne_bot`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.fenchelConjugate_ne_top`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.setOf_fenchelConjugate_ne_top_eq_univ`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.convexOn_toReal_fenchelConjugate`: finiteness of $f^*$
  on all
  of `StrongDual ℝ X` and convexity of $\xi \mapsto (f^*(\xi)).\mathrm{toReal}$ on `Set.univ`.
* `ConvexAnalysis.conjGrad`, `ConvexAnalysis.conjGrad_def`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.existsUnique_min_sub_dual`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.conjGrad_ne_top`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.sub_dual_conjGrad_le`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.eq_conjGrad_iff_forall_sub_le`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.mem_subdifferential_conjGrad`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.eq_conjGrad_iff_mem_subdifferential`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.fenchelConjugate_eq_coe_conjGrad`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.toReal_fenchelConjugate_eq_conjGrad`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.mem_subdifferential_fenchelConjugate_conjGrad`: the
  canonical
  dual gradient mapping `conjGrad f : StrongDual ℝ X → X`, unique tilted-minimization attainment,
  subgradient reciprocity, and conjugate evaluation.
* `ConvexAnalysis.IsBanachStronglyConvexWith.norm_conjGrad_sub_le`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.lipschitzWith_conjGrad`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.continuous_conjGrad`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.sub_apply_conjGrad_nonneg`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.sub_apply_conjGrad_le`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.hasFDerivAt_toReal_fenchelConjugate`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.fderiv_toReal_fenchelConjugate`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.lipschitzWith_fderiv_toReal_fenchelConjugate`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.contDiff_one_toReal_fenchelConjugate`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.hasFDerivAt_toReal_fenchelConjugate_comp`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.contDiff_one_toReal_fenchelConjugate_comp`: $\frac{1}{2
  c_0}$
  Lipschitz continuity of `conjGrad f`, quadratic sandwich bounds, $C^1$ Fréchet differentiability
  of $(f^*(\cdot)).\mathrm{toReal}$, and bounded-linear composition chain rules.
* `ConvexAnalysis.isBanachStronglyConvexWith_mul_norm_sq`,
  `ConvexAnalysis.conjGrad_mul_norm_sq`, `ConvexAnalysis.fenchelConjugate_mul_norm_sq`,
  `ConvexAnalysis.toReal_fenchelConjugate_mul_norm_sq`,
  `ConvexAnalysis.norm_conjGrad_mul_norm_sq_sub`,
  `ConvexAnalysis.conjGrad_half_norm_sq`, `ConvexAnalysis.fenchelConjugate_half_norm_sq`,
  `ConvexAnalysis.toReal_fenchelConjugate_half_norm_sq`, `ConvexAnalysis.conjGrad_mul_sq_real`,
  `ConvexAnalysis.abs_conjGrad_mul_sq_real_sub`,
  `ConvexAnalysis.not_lipschitzWith_conjGrad_mul_sq_real_of_lt`,
  `ConvexAnalysis.not_differentiableAt_toReal_fenchelConjugate_indicator_Icc_zero`,
  `ConvexAnalysis.fenchelConjugate_abs_real_ne_univ`: closed-form Hilbert witnesses, sharpness of
  the
  Lipschitz constant $\frac{1}{2 c_0}$, and counterexamples at $c_0 = 0$.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology NNReal

open TauCeti

namespace ConvexAnalysis

/-! ### Conjugate finiteness and global dual convexity -/

section ConjugateFiniteness

/-- If `f : X → EReal` is not identically `⊤` (`∃ x₀, f x₀ ≠ ⊤`), then its Legendre--Fenchel
conjugate `fenchelConjugate (topDualPairing ℝ X).flip f` never takes the value `⊥`. -/
theorem IsBanachStronglyConvexWith.fenchelConjugate_ne_bot
    {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X] {f : X → EReal}
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    fenchelConjugate (topDualPairing ℝ X).flip f ξ ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hdom
  exact TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip hx₀ ξ

private lemma lowerSemicontinuous_sub_dual
    {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (ξ : StrongDual ℝ X) :
    LowerSemicontinuous (fun x : X ↦ f x - (ξ x : EReal)) := by
  have hfun : (fun x : X ↦ f x - (ξ x : EReal)) = fun x ↦ f x + ((-(ξ x) : ℝ) : EReal) := by
    ext x
    rw [EReal.coe_neg, sub_eq_add_neg]
  rw [hfun]
  refine hlsc.add' (continuous_coe_real_ereal.comp ξ.continuous.neg).lowerSemicontinuous fun x ↦ ?_
  exact EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

private lemma sub_dual_ne_top_iff
    {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    (f : X → EReal) (ξ : StrongDual ℝ X) (x : X) :
    f x - (ξ x : EReal) ≠ ⊤ ↔ f x ≠ ⊤ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  refine ⟨fun h hx ↦ ?_, fun hx ↦ EReal.add_ne_top hx (EReal.coe_ne_top _)⟩
  rw [hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
  exact h rfl

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Full dual domain under strong convexity**: if `0 < c₀` and `f : X → EReal` is proper, lower
semicontinuous, and `c₀`-strongly convex on a real seminormed space `X`, then
`fenchelConjugate (topDualPairing ℝ X).flip f ξ ≠ ⊤` for every `ξ : StrongDual ℝ X`. -/
theorem IsBanachStronglyConvexWith.fenchelConjugate_ne_top {c₀ : ℝ} (hc₀ : 0 < c₀) {f : X → EReal}
    (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    fenchelConjugate (topDualPairing ℝ X).flip f ξ ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hdom
  obtain ⟨M, hM⟩ := (hf.sub_dual ξ).exists_forall_coe_le hc₀
    (lowerSemicontinuous_sub_dual hlsc ξ) ⟨x₀, (sub_dual_ne_top_iff f ξ x₀).2 hx₀⟩
  have hle : fenchelConjugate (topDualPairing ℝ X).flip f ξ ≤ ((-M : ℝ) : EReal) := by
    refine fenchelConjugate_le (topDualPairing ℝ X).flip fun x ↦ ?_
    change (ξ x : EReal) - f x ≤ ((-M : ℝ) : EReal)
    rw [← EReal.neg_sub_coe, EReal.coe_neg, EReal.neg_le_neg_iff]
    exact hM x
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Under `0 < c₀`, lower semicontinuity, `c₀`-strong convexity, and nonemptiness of the primal
effective domain, the effective domain of `fenchelConjugate (topDualPairing ℝ X).flip f` is all of
`StrongDual ℝ X`. -/
theorem IsBanachStronglyConvexWith.setOf_fenchelConjugate_ne_top_eq_univ {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) :
    {ξ : StrongDual ℝ X | fenchelConjugate (topDualPairing ℝ X).flip f ξ ≠ ⊤} = Set.univ :=
  Set.eq_univ_of_forall (hf.fenchelConjugate_ne_top hc₀ hlsc hdom)

/-- Under `0 < c₀`, lower semicontinuity, `c₀`-strong convexity, and `∃ x₀, f x₀ ≠ ⊤`, the real
representative `ξ ↦ (fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal` is convex on
`Set.univ`. -/
theorem IsBanachStronglyConvexWith.convexOn_toReal_fenchelConjugate {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) :
    ConvexOn ℝ Set.univ
      (fun ξ : StrongDual ℝ X ↦ (fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal) := by
  rw [← hf.setOf_fenchelConjugate_ne_top_eq_univ hc₀ hlsc hdom]
  exact TauCeti.convexOn_toReal (convex_epigraph_fenchelConjugate (topDualPairing ℝ X).flip f)
    (IsBanachStronglyConvexWith.fenchelConjugate_ne_bot hdom)

end Seminormed

end ConjugateFiniteness

/-! ### Canonical dual gradient mapping and subgradient reciprocity -/

section ConjGradGeneral

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- The *dual gradient mapping* (primal subgradient selector) associated with `f : X → EReal` at
`ξ : StrongDual ℝ X`, selecting the unique point `x : X` with `f x ≠ ⊤` that globally minimizes
the tilted functional `z ↦ f z - ξ z` when such a unique minimizer exists, and returning `0`
otherwise. -/
def conjGrad (f : X → EReal) (ξ : StrongDual ℝ X) : X := by
  classical
  exact if h : ∃! x : X, f x ≠ ⊤ ∧ ∀ z : X, f x - (ξ x : EReal) ≤ f z - (ξ z : EReal)
    then h.choose else 0

/-- Defining `dite` formula for `ConvexAnalysis.conjGrad`. -/
theorem conjGrad_def (f : X → EReal) (ξ : StrongDual ℝ X) :
    conjGrad f ξ =
      @dite X (∃! x : X, f x ≠ ⊤ ∧ ∀ z : X, f x - (ξ x : EReal) ≤ f z - (ξ z : EReal))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem conjGrad_top (ξ : StrongDual ℝ X) : conjGrad (⊤ : X → EReal) ξ = 0 := by
  rw [conjGrad_def]
  split_ifs with h
  · rcases h with ⟨x, ⟨hx, -⟩, -⟩
    exact absurd rfl hx
  · rfl

@[simp, grind =]
theorem conjGrad_bot (ξ : StrongDual ℝ X) : conjGrad (⊥ : X → EReal) ξ = 0 := by
  rw [conjGrad_def]
  split_ifs with h
  · rcases subsingleton_or_nontrivial X with hsub | hnontriv
    · exact Subsingleton.elim _ _
    · obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
      have h12 : x₁ = x₂ :=
        h.unique ⟨bot_ne_top, fun z ↦ by simp⟩ ⟨bot_ne_top, fun z ↦ by simp⟩
      exact absurd h12 hne
  · rfl

/-- Whenever `z ↦ f z - ξ z` has a unique global minimizer in `{x | f x ≠ ⊤}`, `conjGrad f ξ`
belongs to `{x | f x ≠ ⊤}` and minimizes `z ↦ f z - ξ z`. -/
theorem conjGrad_spec_of_existsUnique {f : X → EReal} {ξ : StrongDual ℝ X}
    (h : ∃! x : X, f x ≠ ⊤ ∧ ∀ z : X, f x - (ξ x : EReal) ≤ f z - (ξ z : EReal)) :
    f (conjGrad f ξ) ≠ ⊤ ∧
      ∀ z : X, f (conjGrad f ξ) - (ξ (conjGrad f ξ) : EReal) ≤ f z - (ξ z : EReal) := by
  rw [conjGrad_def, dite_eq_left h]
  exact h.choose_spec.1

/-- Whenever `z ↦ f z - ξ z` has a unique global minimizer in `{x | f x ≠ ⊤}`, any point `x` with
`f x ≠ ⊤` minimizing `z ↦ f z - ξ z` equals `conjGrad f ξ`. -/
theorem eq_conjGrad_of_existsUnique {f : X → EReal} {ξ : StrongDual ℝ X}
    (h : ∃! x : X, f x ≠ ⊤ ∧ ∀ z : X, f x - (ξ x : EReal) ≤ f z - (ξ z : EReal))
    {x : X} (hx_top : f x ≠ ⊤) (hx_min : ∀ z : X, f x - (ξ x : EReal) ≤ f z - (ξ z : EReal)) :
    x = conjGrad f ξ := by
  rw [conjGrad_def, dite_eq_left h]
  exact h.unique ⟨hx_top, hx_min⟩ h.choose_spec.1

/-- A continuous linear functional `ξ : StrongDual ℝ X` belongs to
`subdifferential (topDualPairing ℝ X).flip f x` if and only if `f x` is finite and `x` globally
minimizes the tilted functional `z ↦ f z - ξ z`. -/
theorem mem_subdifferential_topDualPairing_flip_iff {f : X → EReal} {x : X}
    {ξ : StrongDual ℝ X} :
    ξ ∈ subdifferential (topDualPairing ℝ X).flip f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ z : X, f x - (ξ x : EReal) ≤ f z - (ξ z : EReal) := by
  rw [mem_subdifferential_iff]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ forall_congr' fun z ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [hr]
  change ((r : EReal) + (ξ (z - x) : EReal) ≤ f z) ↔
    (r : EReal) - (ξ x : EReal) ≤ f z - (ξ z : EReal)
  generalize f z = w
  induction w with
  | bot => simp [← EReal.coe_add, ← EReal.coe_sub]
  | top => simp [← EReal.coe_add, ← EReal.coe_sub]
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff, map_sub]
    constructor <;> intro h <;> linarith

end ConjGradGeneral

section ConjGradNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `0 < c₀` and `f : X → EReal` is `c₀`-strongly convex on a real normed space `X`, then
`subdifferential (topDualPairing ℝ X).flip f` is injective in the primal point: a dual element `ξ`
cannot belong to the subdifferential at two distinct points. -/
theorem IsBanachStronglyConvexWith.eq_of_mem_subdifferential {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hf : IsBanachStronglyConvexWith c₀ f) {x x' : X} {ξ : StrongDual ℝ X}
    (hx : ξ ∈ subdifferential (topDualPairing ℝ X).flip f x)
    (hx' : ξ ∈ subdifferential (topDualPairing ℝ X).flip f x') :
    x = x' := by
  have hmono := hf.two_mul_norm_sub_sq_le_sub_apply hx hx'
  rw [sub_self, zero_apply] at hmono
  have hsq : ‖x - x'‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖x - x'‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - x')]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

/-- On any real normed space `X` (without assuming completeness or lower semicontinuity), if
`0 < c₀`, `f` is `c₀`-strongly convex, and `ξ ∈ subdifferential (topDualPairing ℝ X).flip f x`,
then `conjGrad f ξ = x`. -/
theorem IsBanachStronglyConvexWith.conjGrad_eq_of_mem_subdifferential {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hf : IsBanachStronglyConvexWith c₀ f) {x : X} {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ subdifferential (topDualPairing ℝ X).flip f x) :
    conjGrad f ξ = x := by
  obtain ⟨-, hx_top, hx_min⟩ := mem_subdifferential_topDualPairing_flip_iff.1 hξ
  have hexu : ∃! y : X, f y ≠ ⊤ ∧ ∀ z : X, f y - (ξ y : EReal) ≤ f z - (ξ z : EReal) := by
    refine ⟨x, ⟨hx_top, hx_min⟩, fun y ⟨hy_top, hy_min⟩ ↦ ?_⟩
    have hy_sub : ξ ∈ subdifferential (topDualPairing ℝ X).flip f y :=
      mem_subdifferential_topDualPairing_flip_iff.2 ⟨hf.ne_bot y, hy_top, hy_min⟩
    exact hf.eq_of_mem_subdifferential hc₀ hy_sub hξ
  exact (eq_conjGrad_of_existsUnique hexu hx_top hx_min).symm

end ConjGradNormed

section BanachSmoothness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Existence and uniqueness of tilted global minimizers on Banach spaces**: for `0 < c₀` and a
proper, lower semicontinuous, `c₀`-strongly convex functional `f : X → EReal` on a real Banach
space `X`, every `ξ : StrongDual ℝ X` admits a unique `x : X` with `f x ≠ ⊤` minimizing
`z ↦ f z - ξ z`. -/
theorem IsBanachStronglyConvexWith.existsUnique_min_sub_dual {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    ∃! x : X, f x ≠ ⊤ ∧ ∀ z : X, f x - (ξ x : EReal) ≤ f z - (ξ z : EReal) := by
  obtain ⟨x₀, hx₀⟩ := hdom
  have hex := (hf.sub_dual ξ).existsUnique_isMinOn hc₀ (lowerSemicontinuous_sub_dual hlsc ξ)
    isClosed_univ convex_univ ⟨x₀, Set.mem_univ x₀, (sub_dual_ne_top_iff f ξ x₀).2 hx₀⟩
  simpa [sub_dual_ne_top_iff f ξ] using hex

/-- Under `0 < c₀`, lower semicontinuity, `c₀`-strong convexity, and `∃ x₀, f x₀ ≠ ⊤` on a real
Banach space `X`, `conjGrad f ξ` belongs to the effective domain `{x | f x ≠ ⊤}`. -/
theorem IsBanachStronglyConvexWith.conjGrad_ne_top {c₀ : ℝ} (hc₀ : 0 < c₀) {f : X → EReal}
    (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    f (conjGrad f ξ) ≠ ⊤ :=
  (conjGrad_spec_of_existsUnique (hf.existsUnique_min_sub_dual hc₀ hlsc hdom ξ)).1

/-- Under `0 < c₀`, lower semicontinuity, `c₀`-strong convexity, and `∃ x₀, f x₀ ≠ ⊤` on a real
Banach space `X`, `conjGrad f ξ` globally minimizes `z ↦ f z - ξ z`. -/
theorem IsBanachStronglyConvexWith.sub_dual_conjGrad_le {c₀ : ℝ} (hc₀ : 0 < c₀) {f : X → EReal}
    (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) (z : X) :
    f (conjGrad f ξ) - (ξ (conjGrad f ξ) : EReal) ≤ f z - (ξ z : EReal) :=
  (conjGrad_spec_of_existsUnique (hf.existsUnique_min_sub_dual hc₀ hlsc hdom ξ)).2 z

/-- Variational characterization of `conjGrad f ξ`: `x = conjGrad f ξ` if and only if `f x ≠ ⊤`
and `x` globally minimizes `z ↦ f z - ξ z`. -/
theorem IsBanachStronglyConvexWith.eq_conjGrad_iff_forall_sub_le {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) {ξ : StrongDual ℝ X} {x : X} :
    x = conjGrad f ξ ↔ f x ≠ ⊤ ∧ ∀ z : X, f x - (ξ x : EReal) ≤ f z - (ξ z : EReal) := by
  refine ⟨?_, fun ⟨hx_top, hx_min⟩ ↦
    eq_conjGrad_of_existsUnique (hf.existsUnique_min_sub_dual hc₀ hlsc hdom ξ) hx_top hx_min⟩
  rintro rfl
  exact ⟨hf.conjGrad_ne_top hc₀ hlsc hdom ξ, hf.sub_dual_conjGrad_le hc₀ hlsc hdom ξ⟩

/-- Every dual functional `ξ : StrongDual ℝ X` belongs to the primal subdifferential
`subdifferential (topDualPairing ℝ X).flip f (conjGrad f ξ)`. -/
theorem IsBanachStronglyConvexWith.mem_subdifferential_conjGrad {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    ξ ∈ subdifferential (topDualPairing ℝ X).flip f (conjGrad f ξ) :=
  mem_subdifferential_topDualPairing_flip_iff.2
    ⟨hf.ne_bot _, hf.conjGrad_ne_top hc₀ hlsc hdom ξ, hf.sub_dual_conjGrad_le hc₀ hlsc hdom ξ⟩

/-- **Primal subgradient inversion on Banach spaces**: for `0 < c₀` and a proper, lower
semicontinuous, `c₀`-strongly convex functional `f : X → EReal`, `x = conjGrad f ξ` holds if and
only if `ξ ∈ subdifferential (topDualPairing ℝ X).flip f x`. -/
theorem IsBanachStronglyConvexWith.eq_conjGrad_iff_mem_subdifferential {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) {ξ : StrongDual ℝ X} {x : X} :
    x = conjGrad f ξ ↔ ξ ∈ subdifferential (topDualPairing ℝ X).flip f x := by
  refine ⟨?_, fun hξ ↦ (hf.conjGrad_eq_of_mem_subdifferential hc₀ hξ).symm⟩
  rintro rfl
  exact hf.mem_subdifferential_conjGrad hc₀ hlsc hdom ξ

/-- **Legendre--Fenchel attainment by `conjGrad`**: `fenchelConjugate (topDualPairing ℝ X).flip f ξ`
equals the finite real value `((ξ (conjGrad f ξ) - (f (conjGrad f ξ)).toReal : ℝ) : EReal)`. -/
theorem IsBanachStronglyConvexWith.fenchelConjugate_eq_coe_conjGrad {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    fenchelConjugate (topDualPairing ℝ X).flip f ξ =
      ((ξ (conjGrad f ξ) - (f (conjGrad f ξ)).toReal : ℝ) : EReal) := by
  have hsub := hf.mem_subdifferential_conjGrad hc₀ hlsc hdom ξ
  rw [fenchelConjugate_eq_of_mem_subdifferential (topDualPairing ℝ X).flip hsub]
  conv_lhs => rw [← EReal.coe_toReal (hf.conjGrad_ne_top hc₀ hlsc hdom ξ) (hf.ne_bot _)]
  rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_sub]

/-- Real-representative attainment formula for the Legendre--Fenchel conjugate:
`(fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal =
ξ (conjGrad f ξ) - (f (conjGrad f ξ)).toReal`. -/
theorem IsBanachStronglyConvexWith.toReal_fenchelConjugate_eq_conjGrad {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    (fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal =
      ξ (conjGrad f ξ) - (f (conjGrad f ξ)).toReal := by
  rw [hf.fenchelConjugate_eq_coe_conjGrad hc₀ hlsc hdom ξ, EReal.toReal_coe]

/-- **Dual subgradient reciprocity**: `conjGrad f ξ` belongs to the subdifferential of the
conjugate `fenchelConjugate (topDualPairing ℝ X).flip f` at `ξ` with respect to
`topDualPairing ℝ X`. -/
theorem IsBanachStronglyConvexWith.mem_subdifferential_fenchelConjugate_conjGrad {c₀ : ℝ}
    (hc₀ : 0 < c₀) {f : X → EReal} (hlsc : LowerSemicontinuous f)
    (hf : IsBanachStronglyConvexWith c₀ f) (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    conjGrad f ξ ∈
      subdifferential (topDualPairing ℝ X) (fenchelConjugate (topDualPairing ℝ X).flip f) ξ :=
  mem_subdifferential_fenchelConjugate_of_mem_subdifferential (topDualPairing ℝ X).flip
    (hf.mem_subdifferential_conjGrad hc₀ hlsc hdom ξ)

/-! ### Lipschitz continuity and $C^1$ Fréchet differentiability of the conjugate -/

/-- **Global `(1 / (2 * c₀))`-Lipschitz bound for `conjGrad`**: for all `ξ', ξ : StrongDual ℝ X`,
`‖conjGrad f ξ' - conjGrad f ξ‖ ≤ ‖ξ' - ξ‖ / (2 * c₀)`. -/
theorem IsBanachStronglyConvexWith.norm_conjGrad_sub_le {c₀ : ℝ} (hc₀ : 0 < c₀) {f : X → EReal}
    (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ' ξ : StrongDual ℝ X) :
    ‖conjGrad f ξ' - conjGrad f ξ‖ ≤ ‖ξ' - ξ‖ / (2 * c₀) := by
  set d : ℝ := ‖conjGrad f ξ' - conjGrad f ξ‖
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · rw [← hd0]
    positivity
  · have hmono := hf.two_mul_norm_sub_sq_le_sub_apply
      (hf.mem_subdifferential_conjGrad hc₀ hlsc hdom ξ')
      (hf.mem_subdifferential_conjGrad hc₀ hlsc hdom ξ)
    have hop : (ξ' - ξ) (conjGrad f ξ' - conjGrad f ξ) ≤ ‖ξ' - ξ‖ * d :=
      (le_abs_self _).trans ((ξ' - ξ).le_opNorm _)
    have hmul : d * (2 * c₀ * d) ≤ d * ‖ξ' - ξ‖ := by
      nlinarith
    have h2c : 2 * c₀ * d ≤ ‖ξ' - ξ‖ := le_of_mul_le_mul_left hmul hd_pos
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- The dual gradient mapping `conjGrad f : StrongDual ℝ X → X` is globally Lipschitz with constant
`Real.toNNReal (1 / (2 * c₀))`. -/
theorem IsBanachStronglyConvexWith.lipschitzWith_conjGrad {c₀ : ℝ} (hc₀ : 0 < c₀) {f : X → EReal}
    (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) :
    LipschitzWith (Real.toNNReal (1 / (2 * c₀))) (conjGrad f) := by
  refine LipschitzWith.of_dist_le' fun ξ' ξ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, one_div, inv_mul_eq_div]
  exact hf.norm_conjGrad_sub_le hc₀ hlsc hdom ξ' ξ

/-- The dual gradient mapping `conjGrad f : StrongDual ℝ X → X` is norm-to-norm continuous. -/
theorem IsBanachStronglyConvexWith.continuous_conjGrad {c₀ : ℝ} (hc₀ : 0 < c₀) {f : X → EReal}
    (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) :
    Continuous (conjGrad f) :=
  (hf.lipschitzWith_conjGrad hc₀ hlsc hdom).continuous

/-- **Lower Taylor bound for the conjugate**: for all `η, ξ : StrongDual ℝ X`,
`0 ≤ (f* η).toReal - (f* ξ).toReal - (η - ξ) (conjGrad f ξ)`. -/
theorem IsBanachStronglyConvexWith.sub_apply_conjGrad_nonneg {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (η ξ : StrongDual ℝ X) :
    0 ≤ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal -
      (fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal - (η - ξ) (conjGrad f ξ) := by
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (topDualPairing ℝ X)
    (hf.mem_subdifferential_fenchelConjugate_conjGrad hc₀ hlsc hdom ξ)
    (hf.fenchelConjugate_ne_top hc₀ hlsc hdom η)
  rw [topDualPairing_apply] at hsub
  linarith

/-- **Quadratic upper Taylor bound ($L$-smoothness) for the conjugate**: for all
`η, ξ : StrongDual ℝ X`,
`(f* η).toReal - (f* ξ).toReal - (η - ξ) (conjGrad f ξ) ≤ ‖η - ξ‖ ^ 2 / (2 * c₀)`. -/
theorem IsBanachStronglyConvexWith.sub_apply_conjGrad_le {c₀ : ℝ} (hc₀ : 0 < c₀) {f : X → EReal}
    (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (η ξ : StrongDual ℝ X) :
    (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal -
      (fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal - (η - ξ) (conjGrad f ξ) ≤
      ‖η - ξ‖ ^ 2 / (2 * c₀) := by
  have hrev := hf.sub_apply_conjGrad_nonneg hc₀ hlsc hdom ξ η
  have hdiff_le : (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal -
      (fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal - (η - ξ) (conjGrad f ξ) ≤
      (η - ξ) (conjGrad f η - conjGrad f ξ) := by
    have hneg : (ξ - η) (conjGrad f η) = -(η - ξ) (conjGrad f η) := by
      rw [← neg_sub η ξ, neg_apply]
    rw [hneg] at hrev
    rw [map_sub]
    linarith
  have hop : (η - ξ) (conjGrad f η - conjGrad f ξ) ≤
      ‖η - ξ‖ * ‖conjGrad f η - conjGrad f ξ‖ :=
    (le_abs_self _).trans ((η - ξ).le_opNorm _)
  have hlip := mul_le_mul_of_nonneg_left (hf.norm_conjGrad_sub_le hc₀ hlsc hdom η ξ)
    (norm_nonneg (η - ξ))
  refine hdiff_le.trans (hop.trans (hlip.trans_eq ?_))
  ring

/-- Increment form of the lower Taylor bound:
`0 ≤ (f* (ξ + η)).toReal - (f* ξ).toReal - η (conjGrad f ξ)`. -/
theorem IsBanachStronglyConvexWith.add_sub_apply_conjGrad_nonneg {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ η : StrongDual ℝ X) :
    0 ≤ (fenchelConjugate (topDualPairing ℝ X).flip f (ξ + η)).toReal -
      (fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal - η (conjGrad f ξ) := by
  simpa only [add_sub_cancel_left] using hf.sub_apply_conjGrad_nonneg hc₀ hlsc hdom (ξ + η) ξ

/-- Increment form of the quadratic upper Taylor bound:
`(f* (ξ + η)).toReal - (f* ξ).toReal - η (conjGrad f ξ) ≤ ‖η‖ ^ 2 / (2 * c₀)`. -/
theorem IsBanachStronglyConvexWith.add_sub_apply_conjGrad_le {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ η : StrongDual ℝ X) :
    (fenchelConjugate (topDualPairing ℝ X).flip f (ξ + η)).toReal -
      (fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal - η (conjGrad f ξ) ≤
      ‖η‖ ^ 2 / (2 * c₀) := by
  simpa only [add_sub_cancel_left] using hf.sub_apply_conjGrad_le hc₀ hlsc hdom (ξ + η) ξ

/-- **Zălinescu's Banach conjugate differentiability theorem**: for `0 < c₀` and a proper, lower
semicontinuous, `c₀`-strongly convex functional `f : X → EReal` on a real Banach space `X`, the
real conjugate `η ↦ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal` has Fréchet
derivative `NormedSpace.inclusionInDoubleDual ℝ X (conjGrad f ξ)` at every `ξ : StrongDual ℝ X`. -/
theorem IsBanachStronglyConvexWith.hasFDerivAt_toReal_fenchelConjugate {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    HasFDerivAt
      (fun η : StrongDual ℝ X ↦ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal)
      (NormedSpace.inclusionInDoubleDual ℝ X (conjGrad f ξ)) ξ := by
  rw [hasFDerivAt_iff_tendsto]
  have hlim : Tendsto (fun η : StrongDual ℝ X ↦ ‖η - ξ‖ / (2 * c₀)) (𝓝 ξ) (𝓝 0) := by
    have hcont : Continuous (fun η : StrongDual ℝ X ↦ ‖η - ξ‖ / (2 * c₀)) :=
      ((continuous_id.sub continuous_const).norm).div_const (2 * c₀)
    simpa using hcont.tendsto ξ
  refine squeeze_zero (fun η ↦ by positivity) (fun η ↦ ?_) hlim
  have hlo := hf.sub_apply_conjGrad_nonneg hc₀ hlsc hdom η ξ
  have hhi := hf.sub_apply_conjGrad_le hc₀ hlsc hdom η ξ
  rw [NormedSpace.dual_def, Real.norm_of_nonneg hlo]
  rcases eq_or_lt_of_le (norm_nonneg (η - ξ)) with h0 | hpos
  · rw [← h0, inv_zero, zero_mul, zero_div]
  · calc
      ‖η - ξ‖⁻¹ * ((fenchelConjugate (topDualPairing ℝ X).flip f η).toReal -
          (fenchelConjugate (topDualPairing ℝ X).flip f ξ).toReal - (η - ξ) (conjGrad f ξ))
        ≤ ‖η - ξ‖⁻¹ * (‖η - ξ‖ ^ 2 / (2 * c₀)) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.2 hpos.le)
      _ = ‖η - ξ‖ / (2 * c₀) := by
          field_simp [hpos.ne']

/-- The real conjugate `η ↦ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal` is Fréchet
differentiable everywhere on `StrongDual ℝ X`. -/
theorem IsBanachStronglyConvexWith.differentiable_toReal_fenchelConjugate {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) :
    Differentiable ℝ
      (fun η : StrongDual ℝ X ↦ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal) :=
  fun ξ ↦ (hf.hasFDerivAt_toReal_fenchelConjugate hc₀ hlsc hdom ξ).differentiableAt

/-- Explicit formula for `fderiv` of the real conjugate: at every `ξ : StrongDual ℝ X`,
`fderiv ℝ (fun η ↦ (f* η).toReal) ξ = NormedSpace.inclusionInDoubleDual ℝ X (conjGrad f ξ)`. -/
theorem IsBanachStronglyConvexWith.fderiv_toReal_fenchelConjugate {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ : StrongDual ℝ X) :
    fderiv ℝ
        (fun η : StrongDual ℝ X ↦ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal) ξ =
      NormedSpace.inclusionInDoubleDual ℝ X (conjGrad f ξ) :=
  (hf.hasFDerivAt_toReal_fenchelConjugate hc₀ hlsc hdom ξ).fderiv

/-- Directional evaluation of the Fréchet derivative of the real conjugate:
`fderiv ℝ (fun η ↦ (f* η).toReal) ξ η' = η' (conjGrad f ξ)`. -/
theorem IsBanachStronglyConvexWith.fderiv_toReal_fenchelConjugate_apply {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) (ξ η' : StrongDual ℝ X) :
    fderiv ℝ
        (fun η : StrongDual ℝ X ↦ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal) ξ η' =
      η' (conjGrad f ξ) := by
  rw [hf.fderiv_toReal_fenchelConjugate hc₀ hlsc hdom ξ, NormedSpace.dual_def]

/-- **$C^{1,1}$ Lipschitz regularity of the Fréchet derivative of the conjugate**:
`ξ ↦ fderiv ℝ (fun η ↦ (f* η).toReal) ξ` is globally Lipschitz with constant
`Real.toNNReal (1 / (2 * c₀))`. -/
theorem IsBanachStronglyConvexWith.lipschitzWith_fderiv_toReal_fenchelConjugate {c₀ : ℝ}
    (hc₀ : 0 < c₀) {f : X → EReal} (hlsc : LowerSemicontinuous f)
    (hf : IsBanachStronglyConvexWith c₀ f) (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) :
    LipschitzWith (Real.toNNReal (1 / (2 * c₀)))
      (fderiv ℝ
        (fun η : StrongDual ℝ X ↦ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal)) := by
  refine LipschitzWith.of_dist_le' fun ξ' ξ ↦ ?_
  rw [hf.fderiv_toReal_fenchelConjugate hc₀ hlsc hdom ξ',
    hf.fderiv_toReal_fenchelConjugate hc₀ hlsc hdom ξ, dist_eq_norm, dist_eq_norm, ← map_sub]
  calc
    ‖NormedSpace.inclusionInDoubleDual ℝ X (conjGrad f ξ' - conjGrad f ξ)‖
      ≤ ‖conjGrad f ξ' - conjGrad f ξ‖ := NormedSpace.double_dual_bound ℝ X _
    _ ≤ ‖ξ' - ξ‖ / (2 * c₀) := hf.norm_conjGrad_sub_le hc₀ hlsc hdom ξ' ξ
    _ = 1 / (2 * c₀) * ‖ξ' - ξ‖ := by ring

/-- **$C^1$ smoothness of the Legendre--Fenchel conjugate on Banach spaces**: for `0 < c₀` and a
proper, lower semicontinuous, `c₀`-strongly convex functional `f : X → EReal` on a real Banach
space `X`, `η ↦ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal` is of class `ContDiff ℝ 1`
on `StrongDual ℝ X`. -/
theorem IsBanachStronglyConvexWith.contDiff_one_toReal_fenchelConjugate {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) :
    ContDiff ℝ 1
      (fun η : StrongDual ℝ X ↦ (fenchelConjugate (topDualPairing ℝ X).flip f η).toReal) :=
  contDiff_one_iff_hasFDerivAt.2
    ⟨fun ξ ↦ NormedSpace.inclusionInDoubleDual ℝ X (conjGrad f ξ),
      (NormedSpace.inclusionInDoubleDual ℝ X).continuous.comp
        (hf.continuous_conjGrad hc₀ hlsc hdom),
      hf.hasFDerivAt_toReal_fenchelConjugate hc₀ hlsc hdom⟩

/-- **Chain rule for bounded linear dual compositions**: if `Y` is a real normed space and
`B : Y →L[ℝ] StrongDual ℝ X`, then `ν ↦ (fenchelConjugate (topDualPairing ℝ X).flip f (B ν)).toReal`
has Fréchet derivative `(NormedSpace.inclusionInDoubleDual ℝ X (conjGrad f (B μ))).comp B` at `μ`,
which maps `v : Y` to `(B v) (conjGrad f (B μ))`. -/
theorem IsBanachStronglyConvexWith.hasFDerivAt_toReal_fenchelConjugate_comp {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : Y →L[ℝ] StrongDual ℝ X) (μ : Y) :
    HasFDerivAt
      (fun ν : Y ↦ (fenchelConjugate (topDualPairing ℝ X).flip f (B ν)).toReal)
      ((NormedSpace.inclusionInDoubleDual ℝ X (conjGrad f (B μ))).comp B) μ :=
  (hf.hasFDerivAt_toReal_fenchelConjugate hc₀ hlsc hdom (B μ)).comp μ B.hasFDerivAt

/-- **$C^1` smoothness of bounded linear dual compositions**: for any real normed space `Y` and
`B : Y →L[ℝ] StrongDual ℝ X`, `ν ↦ (fenchelConjugate (topDualPairing ℝ X).flip f (B ν)).toReal` is
of class `ContDiff ℝ 1` on `Y`. -/
theorem IsBanachStronglyConvexWith.contDiff_one_toReal_fenchelConjugate_comp {c₀ : ℝ}
    (hc₀ : 0 < c₀) {f : X → EReal} (hlsc : LowerSemicontinuous f)
    (hf : IsBanachStronglyConvexWith c₀ f) (hdom : ∃ x₀ : X, f x₀ ≠ ⊤)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : Y →L[ℝ] StrongDual ℝ X) :
    ContDiff ℝ 1 (fun ν : Y ↦ (fenchelConjugate (topDualPairing ℝ X).flip f (B ν)).toReal) :=
  (hf.contDiff_one_toReal_fenchelConjugate hc₀ hlsc hdom).comp B.contDiff

end BanachSmoothness

/-! ### Concrete Hilbert witnesses, Lipschitz sharpness, and $c_0 = 0$ counterexamples -/

section HilbertWitnesses

/-- On any real inner product space `H`, for `0 < c₀`, the scaled squared-norm functional
`x ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)` is `c₀`-strongly convex. -/
theorem isBanachStronglyConvexWith_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsBanachStronglyConvexWith c₀ (fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  have hscale := isBanachStronglyConvexWith_half_norm_sq (H := H).const_mul
    (show 0 < 2 * c₀ by positivity)
  have hc : 2 * c₀ * (1 / 2) = c₀ := by ring
  have hfun : (fun x : H ↦ ((2 * c₀ : ℝ) : EReal) * (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) =
      fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x
    rw [← EReal.coe_mul]
    congr 1
    ring
  rwa [hc, hfun] at hscale

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma mem_subdifferential_mul_norm_sq {c₀ : ℝ} (hc₀ : 0 < c₀) (ξ : StrongDual ℝ H) :
    ξ ∈ subdifferential (topDualPairing ℝ H).flip
      (fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal))
      ((1 / (2 * c₀)) • (InnerProductSpace.toDual ℝ H).symm ξ) := by
  rw [mem_subdifferential_coe_iff (topDualPairing ℝ H).flip (fun x : H ↦ c₀ * ‖x‖ ^ 2)]
  intro x'
  set u : H := (InnerProductSpace.toDual ℝ H).symm ξ
  set x₀ : H := (1 / (2 * c₀)) • u
  change c₀ * ‖x₀‖ ^ 2 + ξ (x' - x₀) ≤ c₀ * ‖x'‖ ^ 2
  have hξ_apply : ξ (x' - x₀) = inner ℝ u (x' - x₀) :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)).symm
  have hinner : 2 * c₀ * inner ℝ x₀ (x' - x₀) = ξ (x' - x₀) := by
    rw [hξ_apply]
    simp only [x₀, real_inner_smul_left]
    field_simp [hc₀.ne']
  have hnorm : ‖x'‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * inner ℝ x₀ (x' - x₀) + ‖x' - x₀‖ ^ 2 := by
    have hsplit : x' = x₀ + (x' - x₀) := (add_sub_cancel x₀ x').symm
    conv_lhs => rw [hsplit]
    exact norm_add_sq_real x₀ (x' - x₀)
  have hnn : 0 ≤ c₀ * ‖x' - x₀‖ ^ 2 := by positivity
  nlinarith

/-- **Closed-form dual gradient of `x ↦ c₀ * ‖x‖ ^ 2` on a real Hilbert space**: for `0 < c₀`,
`conjGrad (fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)) ξ =
(1 / (2 * c₀)) • (InnerProductSpace.toDual ℝ H).symm ξ`. -/
theorem conjGrad_mul_norm_sq {c₀ : ℝ} (hc₀ : 0 < c₀) (ξ : StrongDual ℝ H) :
    conjGrad (fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)) ξ =
      (1 / (2 * c₀)) • (InnerProductSpace.toDual ℝ H).symm ξ :=
  (isBanachStronglyConvexWith_mul_norm_sq hc₀).conjGrad_eq_of_mem_subdifferential hc₀
    (mem_subdifferential_mul_norm_sq hc₀ ξ)

/-- **Closed-form Legendre--Fenchel conjugate of `x ↦ c₀ * ‖x‖ ^ 2` on a real Hilbert space**:
for `0 < c₀`, `fenchelConjugate (topDualPairing ℝ H).flip (fun x ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)) ξ`
equals `((‖ξ‖ ^ 2 / (4 * c₀) : ℝ) : EReal)`. -/
theorem fenchelConjugate_mul_norm_sq {c₀ : ℝ} (hc₀ : 0 < c₀) (ξ : StrongDual ℝ H) :
    fenchelConjugate (topDualPairing ℝ H).flip (fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)) ξ =
      ((‖ξ‖ ^ 2 / (4 * c₀) : ℝ) : EReal) := by
  have hlsc : LowerSemicontinuous (fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
  rw [(isBanachStronglyConvexWith_mul_norm_sq hc₀).fenchelConjugate_eq_coe_conjGrad hc₀ hlsc
    ⟨0, EReal.coe_ne_top _⟩ ξ, conjGrad_mul_norm_sq hc₀ ξ, EReal.toReal_coe]
  set u : H := (InnerProductSpace.toDual ℝ H).symm ξ
  have hu_norm : ‖u‖ = ‖ξ‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map ξ
  have hξu : ξ ((1 / (2 * c₀)) • u) = ‖ξ‖ ^ 2 / (2 * c₀) := by
    rw [map_smul, smul_eq_mul, ← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
      hu_norm]
    ring
  have hnorm_sq : ‖(1 / (2 * c₀)) • u‖ ^ 2 = ‖ξ‖ ^ 2 / (4 * c₀ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * c₀)), hu_norm]
    ring
  congr 1
  rw [hξu, hnorm_sq]
  field_simp [hc₀.ne']
  ring

/-- Real-representative conjugate formula for `x ↦ c₀ * ‖x‖ ^ 2` on a real Hilbert space:
`(f* ξ).toReal = ‖ξ‖ ^ 2 / (4 * c₀)`. -/
theorem toReal_fenchelConjugate_mul_norm_sq {c₀ : ℝ} (hc₀ : 0 < c₀) (ξ : StrongDual ℝ H) :
    (fenchelConjugate (topDualPairing ℝ H).flip
      (fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)) ξ).toReal = ‖ξ‖ ^ 2 / (4 * c₀) := by
  rw [fenchelConjugate_mul_norm_sq hc₀ ξ, EReal.toReal_coe]

/-- **Exact Lipschitz norm equality on a real Hilbert space**: for `0 < c₀` and
`f(x) = ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)`, `conjGrad f` attains equality
`‖conjGrad f ξ' - conjGrad f ξ‖ = ‖ξ' - ξ‖ / (2 * c₀)` for all `ξ', ξ : StrongDual ℝ H`. -/
theorem norm_conjGrad_mul_norm_sq_sub {c₀ : ℝ} (hc₀ : 0 < c₀) (ξ' ξ : StrongDual ℝ H) :
    ‖conjGrad (fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)) ξ' -
      conjGrad (fun x : H ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal)) ξ‖ = ‖ξ' - ξ‖ / (2 * c₀) := by
  rw [conjGrad_mul_norm_sq hc₀ ξ', conjGrad_mul_norm_sq hc₀ ξ, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * c₀)),
    (InnerProductSpace.toDual ℝ H).symm.norm_map]
  ring

/-- **Canonical Hilbert dual gradient of `x ↦ (1 / 2) * ‖x‖ ^ 2`**: `conjGrad` equals the inverse
Fréchet--Riesz isometry `(InnerProductSpace.toDual ℝ H).symm`. -/
theorem conjGrad_half_norm_sq (ξ : StrongDual ℝ H) :
    conjGrad (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) ξ =
      (InnerProductSpace.toDual ℝ H).symm ξ := by
  simpa using conjGrad_mul_norm_sq (H := H) (by norm_num : (0 : ℝ) < 1 / 2) ξ

/-- **Self-duality of `x ↦ (1 / 2) * ‖x‖ ^ 2` on a real Hilbert space**:
`fenchelConjugate (topDualPairing ℝ H).flip (fun x ↦ (((1 / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) ξ =
(((1 / 2) * ‖ξ‖ ^ 2 : ℝ) : EReal)`. -/
theorem fenchelConjugate_half_norm_sq (ξ : StrongDual ℝ H) :
    fenchelConjugate (topDualPairing ℝ H).flip
        (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) ξ =
      (((1 / 2 : ℝ) * ‖ξ‖ ^ 2 : ℝ) : EReal) := by
  have h := fenchelConjugate_mul_norm_sq (H := H) (by norm_num : (0 : ℝ) < 1 / 2) ξ
  have hnum : ‖ξ‖ ^ 2 / (4 * (1 / 2 : ℝ)) = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by ring
  rwa [hnum] at h

/-- Real-representative self-duality of `x ↦ (1 / 2) * ‖x‖ ^ 2` on a real Hilbert space:
`(f* ξ).toReal = (1 / 2) * ‖ξ‖ ^ 2`. -/
theorem toReal_fenchelConjugate_half_norm_sq (ξ : StrongDual ℝ H) :
    (fenchelConjugate (topDualPairing ℝ H).flip
      (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) ξ).toReal =
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
  rw [fenchelConjugate_half_norm_sq ξ, EReal.toReal_coe]

end CompleteHilbert

end HilbertWitnesses

section RealSharpnessAndCounterexamples

/-- On `ℝ`, for `0 < c₀`, the dual gradient of `x ↦ ((c₀ * x ^ 2 : ℝ) : EReal)` is
`conjGrad f ξ = ξ 1 / (2 * c₀)`. -/
theorem conjGrad_mul_sq_real {c₀ : ℝ} (hc₀ : 0 < c₀) (ξ : StrongDual ℝ ℝ) :
    conjGrad (fun x : ℝ ↦ ((c₀ * x ^ 2 : ℝ) : EReal)) ξ = ξ 1 / (2 * c₀) := by
  have hfun : (fun x : ℝ ↦ ((c₀ * x ^ 2 : ℝ) : EReal)) =
      fun x : ℝ ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x
    simp [Real.norm_eq_abs, sq_abs]
  have hriesz : (InnerProductSpace.toDual ℝ ℝ).symm ξ = ξ 1 := by
    have h : inner ℝ ((InnerProductSpace.toDual ℝ ℝ).symm ξ) (1 : ℝ) = ξ 1 :=
      InnerProductSpace.toDual_symm_apply
    simpa using h
  rw [hfun, conjGrad_mul_norm_sq hc₀ ξ, hriesz, smul_eq_mul]
  ring

/-- On `ℝ`, for `0 < c₀` and `f(x) = ((c₀ * x ^ 2 : ℝ) : EReal)`, `conjGrad f` attains exact slope
`1 / (2 * c₀)`: `|conjGrad f ξ' - conjGrad f ξ| = ‖ξ' - ξ‖ / (2 * c₀)` for all
`ξ', ξ : StrongDual ℝ ℝ`. -/
theorem abs_conjGrad_mul_sq_real_sub {c₀ : ℝ} (hc₀ : 0 < c₀) (ξ' ξ : StrongDual ℝ ℝ) :
    |conjGrad (fun x : ℝ ↦ ((c₀ * x ^ 2 : ℝ) : EReal)) ξ' -
      conjGrad (fun x : ℝ ↦ ((c₀ * x ^ 2 : ℝ) : EReal)) ξ| = ‖ξ' - ξ‖ / (2 * c₀) := by
  have hfun : (fun x : ℝ ↦ ((c₀ * x ^ 2 : ℝ) : EReal)) =
      fun x : ℝ ↦ ((c₀ * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x
    simp [Real.norm_eq_abs, sq_abs]
  simpa only [hfun, Real.norm_eq_abs] using norm_conjGrad_mul_norm_sq_sub (H := ℝ) hc₀ ξ' ξ

/-- **Sharpness of the Lipschitz constant `1 / (2 * c₀)`**: on `ℝ`, for `0 < c₀` and
`f(x) = ((c₀ * x ^ 2 : ℝ) : EReal)`, no constant `K : ℝ≥0` with `(K : ℝ) < 1 / (2 * c₀)` satisfies
`LipschitzWith K (conjGrad f)`. -/
theorem not_lipschitzWith_conjGrad_mul_sq_real_of_lt {c₀ : ℝ} (hc₀ : 0 < c₀) {K : ℝ≥0}
    (hK : (K : ℝ) < 1 / (2 * c₀)) :
    ¬ LipschitzWith K (conjGrad (fun x : ℝ ↦ ((c₀ * x ^ 2 : ℝ) : EReal))) := by
  intro hlip
  have hdist := hlip.dist_le_mul (ContinuousLinearMap.id ℝ ℝ) 0
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, abs_conjGrad_mul_sq_real_sub hc₀,
    sub_zero, ContinuousLinearMap.norm_id] at hdist
  linarith

private lemma dual_real_apply_eq_mul_one (ξ : StrongDual ℝ ℝ) (x : ℝ) : ξ x = x * ξ 1 := by
  conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul]

/-- **Sharpness of `0 < c₀` for conjugate differentiability**: on `ℝ`, the convex indicator
`(Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun _ ↦ (⊤ : EReal))` of `[-1, 1]` is proper, lower
semicontinuous, and `0`-strongly convex with finite conjugate `(f* ξ).toReal = |ξ 1|` everywhere on
`StrongDual ℝ ℝ`, yet `ξ ↦ (f* ξ).toReal` fails to be Fréchet differentiable at `0`. -/
theorem not_differentiableAt_toReal_fenchelConjugate_indicator_Icc_zero :
    let f : ℝ → EReal := (Set.Icc (-1 : ℝ) 1)ᶜ.indicator fun _ ↦ (⊤ : EReal)
    LowerSemicontinuous f ∧
      IsBanachStronglyConvexWith 0 f ∧
      (∃ x₀ : ℝ, f x₀ ≠ ⊤) ∧
      (∀ ξ : StrongDual ℝ ℝ, fenchelConjugate (topDualPairing ℝ ℝ).flip f ξ ≠ ⊤) ∧
      ¬ DifferentiableAt ℝ
        (fun ξ : StrongDual ℝ ℝ ↦ (fenchelConjugate (topDualPairing ℝ ℝ).flip f ξ).toReal) 0 := by
  intro f
  have hf_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : f x = 0 :=
    Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx) _
  have hf_notMem {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) : f x = ⊤ :=
    Set.indicator_of_mem hx _
  have hbot : ∀ x : ℝ, f x ≠ ⊥ := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp [hf_mem hx]
    · simp [hf_notMem hx]
  have hlsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · convert isClosed_univ using 1
      ext x
      simp
    · rcases lt_or_ge y 0 with hy_neg | hy_nonneg
      · convert isClosed_empty using 1
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
        · simpa [hf_mem hx] using hy_neg
        · rw [hf_notMem hx]
          exact hy_neg.trans_le le_top
      · convert isClosed_Icc (a := (-1 : ℝ)) (b := 1) using 1
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic]
        by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
        · simp [hx, hf_mem hx, hy_nonneg]
        · simp [hx, hf_notMem hx, hy_top]
  have hepi : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    have hset : {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} =
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨x, r⟩
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · simp [hx, hf_mem hx]
      · simp [hx, hf_notMem hx]
    rw [hset]
    exact (convex_Icc (-1) 1).prod (convex_Ici 0)
  have hf_conj (ξ : StrongDual ℝ ℝ) :
      fenchelConjugate (topDualPairing ℝ ℝ).flip f ξ = ((|ξ 1| : ℝ) : EReal) := by
    refine le_antisymm (fenchelConjugate_le (topDualPairing ℝ ℝ).flip fun x ↦ ?_) ?_
    · by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · rw [hf_mem hx, sub_zero, LinearMap.flip_apply, topDualPairing_apply, EReal.coe_le_coe_iff,
          dual_real_apply_eq_mul_one]
        have hx_abs : |x| ≤ 1 := abs_le.2 hx
        calc
          x * ξ 1 ≤ |x * ξ 1| := le_abs_self _
          _ = |x| * |ξ 1| := abs_mul x (ξ 1)
          _ ≤ 1 * |ξ 1| := mul_le_mul_of_nonneg_right hx_abs (abs_nonneg _)
          _ = |ξ 1| := one_mul _
      · rw [hf_notMem hx, EReal.sub_top]
        exact bot_le
    · rcases le_total 0 (ξ 1) with hξ0 | hξ0
      · have h1 := sub_le_fenchelConjugate (topDualPairing ℝ ℝ).flip f 1 ξ
        have hmem1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
        simpa [hf_mem hmem1, abs_of_nonneg hξ0] using h1
      · have hm1 := sub_le_fenchelConjugate (topDualPairing ℝ ℝ).flip f (-1) ξ
        have hmem_m1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
        simpa [hf_mem hmem_m1, abs_of_nonpos hξ0] using hm1
  refine ⟨hlsc, IsBanachStronglyConvexWith.of_convex_epigraph hbot hepi,
    ⟨0, by rw [hf_mem ⟨by norm_num, by norm_num⟩]; exact EReal.coe_ne_top 0⟩,
    fun ξ ↦ by rw [hf_conj ξ]; exact EReal.coe_ne_top _, fun hdiff ↦ ?_⟩
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ t • ContinuousLinearMap.id ℝ ℝ) 0 :=
    differentiableAt_id.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have hcomp : DifferentiableAt ℝ
      ((fun ξ : StrongDual ℝ ℝ ↦ (fenchelConjugate (topDualPairing ℝ ℝ).flip f ξ).toReal) ∘
        fun t : ℝ ↦ t • ContinuousLinearMap.id ℝ ℝ) 0 := by
    refine DifferentiableAt.comp 0 ?_ hline
    simpa using hdiff
  have heq : ((fun ξ : StrongDual ℝ ℝ ↦ (fenchelConjugate (topDualPairing ℝ ℝ).flip f ξ).toReal) ∘
      fun t : ℝ ↦ t • ContinuousLinearMap.id ℝ ℝ) = abs := by
    ext t
    simp [hf_conj]
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- **Sharpness of `0 < c₀` for full dual domain**: on `ℝ`, `x ↦ ((|x| : ℝ) : EReal)` is proper,
lower semicontinuous, and `0`-strongly convex, yet the effective domain of its Legendre--Fenchel
conjugate is not all of `StrongDual ℝ ℝ`. -/
theorem fenchelConjugate_abs_real_ne_univ :
    LowerSemicontinuous (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) ∧
      IsBanachStronglyConvexWith 0 (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) ∧
      (∃ x₀ : ℝ, ((|x₀| : ℝ) : EReal) ≠ ⊤) ∧
      {ξ : StrongDual ℝ ℝ |
        fenchelConjugate (topDualPairing ℝ ℝ).flip (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) ξ ≠ ⊤} ≠
        Set.univ := by
  have hlsc : LowerSemicontinuous (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  have hsc : IsBanachStronglyConvexWith 0 (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) := by
    rw [isBanachStronglyConvexWith_coe_iff le_rfl, mul_zero, strongConvexOn_zero]
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    calc
      |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨hlsc, hsc, ⟨0, EReal.coe_ne_top _⟩, fun huniv ↦ ?_⟩
  set g : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  set ξ₂ : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hne_top : fenchelConjugate (topDualPairing ℝ ℝ).flip g ξ₂ ≠ ⊤ := by
    have hmem : ξ₂ ∈ {ξ : StrongDual ℝ ℝ | fenchelConjugate (topDualPairing ℝ ℝ).flip g ξ ≠ ⊤} :=
      huniv ▸ Set.mem_univ ξ₂
    exact hmem
  have hne_bot : fenchelConjugate (topDualPairing ℝ ℝ).flip g ξ₂ ≠ ⊥ :=
    IsBanachStronglyConvexWith.fenchelConjugate_ne_bot (f := g) ⟨0, EReal.coe_ne_top _⟩ ξ₂
  set c : ℝ := (fenchelConjugate (topDualPairing ℝ ℝ).flip g ξ₂).toReal
  set t : ℝ := max c 0 + 1
  have ht_pos : 0 < t := by positivity
  have hle := sub_le_fenchelConjugate (topDualPairing ℝ ℝ).flip g t ξ₂
  have hval : ((topDualPairing ℝ ℝ).flip t ξ₂ : EReal) - g t = (t : EReal) := by
    simp only [LinearMap.flip_apply, topDualPairing_apply, g, ξ₂, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, abs_of_pos ht_pos, ← EReal.coe_sub]
    congr 1
    ring
  rw [hval, ← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
  linarith [le_max_left c 0]

end RealSharpnessAndCounterexamples

end ConvexAnalysis

end
