module

public import PaperLib.Analysis.Asymptotics.PoincareScale

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hadamard Finite-Part Limits, Algebraic Dual Maps, Rescaling, and Logarithmic Growth

Building on `PaperLib.Analysis.Asymptotics.PoincareScale`, this module develops the algebraic,
linear, order-enumerative, rescaling, and logarithmic-growth API for Hadamard finite-part
decompositions and finite-part limits along totally ordered infinite asymptotic scales.

## Main declarations

- **Algebra, linearity, and ordered support of `finitePartComb`**:
  `Asymptotics.finitePartComb_sum_support`, `Asymptotics.finitePartComb_single`,
  `Asymptotics.finitePartComb_add`, `Asymptotics.finitePartComb_neg`,
  `Asymptotics.finitePartComb_sub`, `Asymptotics.finitePartComb_smul`,
  `Asymptotics.finitePartComb_finsetSum`, `Asymptotics.map_finitePartComb`,
  `Asymptotics.finitePartComb_congr`, `Asymptotics.finitePartComb_eventuallyEq`,
  `Asymptotics.orderedSupportIso`, `Asymptotics.orderedSupportExp`,
  `Asymptotics.orderedSupportCoeff`, `Asymptotics.strictAnti_orderedSupportExp`,
  `Asymptotics.finitePartComb_eq_sum_orderedSupport`.
- **Closure, extraction, and neutrix bridge for `HasFinitePartDecomp`**:
  `Asymptotics.HasFinitePartDecomp.zero`, `Asymptotics.HasFinitePartDecomp.const`,
  `Asymptotics.HasFinitePartDecomp.of_tendsto`, `Asymptotics.hasFinitePartDecomp_zero_iff`,
  `Asymptotics.HasFinitePartDecomp.single`, `Asymptotics.HasFinitePartDecomp.add`,
  `Asymptotics.HasFinitePartDecomp.neg`, `Asymptotics.HasFinitePartDecomp.sub`,
  `Asymptotics.HasFinitePartDecomp.sub_single`, `Asymptotics.HasFinitePartDecomp.const_smul`,
  `Asymptotics.HasFinitePartDecomp.congr_left`, `Asymptotics.HasFinitePartDecomp.congr_scale`,
  `Asymptotics.HasFinitePartDecomp.comp_tendsto`,
  `ContinuousLinearMap.comp_hasFinitePartDecomp`,
  `Asymptotics.HasFinitePartDecomp.tendsto_inv_smul_of_forall_le`,
  `Asymptotics.HasFinitePartDecomp.hasNeutrixLimit`.
- **Finite-part limits, canonical extractors, and algebraic dual maps**:
  `Asymptotics.HasFinitePartLimit`, `Asymptotics.AdmitsFinitePart`,
  `Asymptotics.fpLimit`, `Asymptotics.fpCoeffs`, `Asymptotics.fpInfinitePart`,
  `Asymptotics.fpFinitePart`, `Asymptotics.activeExponentSet`,
  `Asymptotics.fpLimitLinearMap`, `Asymptotics.fpCoeffLinearMap`,
  `Asymptotics.fpInfinitePartLinearMap`, `Asymptotics.fpFinitePartLinearMap`.
- **Concrete infinite scales, rescaling, and logarithmic growth rates**:
  `Asymptotics.IsInfiniteAsymptoticScale.comp_tendsto`, `Asymptotics.rpowScale`,
  `Asymptotics.isInfiniteAsymptoticScale_rpowScale_atTop`, `Asymptotics.invSmallScale`,
  `Asymptotics.isInfiniteAsymptoticScale_invSmallScale`, `Asymptotics.hadamardInvSmallScale`,
  `Asymptotics.isInfiniteAsymptoticScale_hadamardInvSmallScale`,
  `Asymptotics.rescalePositiveCoeffs`, `Asymptotics.HasFinitePartDecomp.rescale_rpow`,
  `Asymptotics.leadingExponent`, `Asymptotics.tendsto_log_norm_add_one_div_log_of_tendsto`,
  `Asymptotics.HasFinitePartDecomp.tendsto_log_norm_add_one_div_log_rpow`.
-/

@[expose] public section

open Filter Finset
open scoped Topology BigOperators

namespace Asymptotics

/-! ### 1. Algebra, Linearity, and Ordered-Support Enumeration of `finitePartComb` -/

section FinitePartCombAlgebra

variable {α I E : Type*}

lemma finitePartComb_sum_support [AddCommMonoid E] [Module ℝ E]
    (B : I → α → ℝ) (c : I →₀ E) (x : α) :
    finitePartComb B c x = ∑ i ∈ c.support, B i x • c i := rfl

lemma finitePartComb_single [AddCommMonoid E] [Module ℝ E]
    (B : I → α → ℝ) (i : I) (v : E) (x : α) :
    finitePartComb B (Finsupp.single i v) x = B i x • v :=
  Finsupp.sum_single_index (smul_zero _)

lemma finitePartComb_add [AddCommMonoid E] [Module ℝ E]
    (B : I → α → ℝ) (c₁ c₂ : I →₀ E) (x : α) :
    finitePartComb B (c₁ + c₂) x = finitePartComb B c₁ x + finitePartComb B c₂ x :=
  Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)

lemma finitePartComb_neg [AddCommGroup E] [Module ℝ E]
    (B : I → α → ℝ) (c : I →₀ E) (x : α) :
    finitePartComb B (-c) x = -finitePartComb B c x := by
  rw [finitePartComb_apply, finitePartComb_apply, Finsupp.sum_neg_index (fun _ ↦ smul_zero _)]
  simp [Finsupp.sum]

lemma finitePartComb_sub [AddCommGroup E] [Module ℝ E]
    (B : I → α → ℝ) (c₁ c₂ : I →₀ E) (x : α) :
    finitePartComb B (c₁ - c₂) x = finitePartComb B c₁ x - finitePartComb B c₂ x := by
  rw [sub_eq_add_neg, finitePartComb_add, finitePartComb_neg, sub_eq_add_neg]

lemma finitePartComb_smul {K : Type*} [Semiring K] [AddCommMonoid E] [Module ℝ E] [Module K E]
    [SMulCommClass ℝ K E] (B : I → α → ℝ) (a : K) (c : I →₀ E) (x : α) :
    finitePartComb B (a • c) x = a • finitePartComb B c x := by
  rw [finitePartComb_apply, finitePartComb_apply, Finsupp.sum_smul_index' (fun _ ↦ smul_zero _)]
  simp only [Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ a _

lemma finitePartComb_finsetSum {κ : Type*} [AddCommMonoid E] [Module ℝ E]
    (B : I → α → ℝ) (s : Finset κ) (g : κ → I →₀ E) (x : α) :
    finitePartComb B (∑ k ∈ s, g k) x = ∑ k ∈ s, finitePartComb B (g k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, finitePartComb_add, ih]

/-- Pushing `finitePartComb` forward through an `ℝ`-linear map `L : E →ₗ[ℝ] F`. -/
theorem map_finitePartComb {F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) (B : I → α → ℝ) (c : I →₀ E) (x : α) :
    L (finitePartComb B c x) = finitePartComb B (c.mapRange L (map_zero L)) x := by
  rw [finitePartComb_apply, finitePartComb_apply,
    Finsupp.sum_mapRange_index (fun _ ↦ smul_zero _)]
  simp only [Finsupp.sum, map_sum, map_smul]

lemma finitePartComb_congr [AddCommMonoid E] [Module ℝ E] {B₁ B₂ : I → α → ℝ} {c : I →₀ E}
    {x : α} (hB : ∀ i ∈ c.support, B₁ i x = B₂ i x) :
    finitePartComb B₁ c x = finitePartComb B₂ c x :=
  Finset.sum_congr rfl fun i hi ↦ by dsimp only; rw [hB i hi]

lemma finitePartComb_eventuallyEq [AddCommMonoid E] [Module ℝ E] {l : Filter α}
    {B₁ B₂ : I → α → ℝ} {c : I →₀ E} (hB : ∀ i ∈ c.support, B₁ i =ᶠ[l] B₂ i) :
    finitePartComb B₁ c =ᶠ[l] finitePartComb B₂ c :=
  ((Finset.eventually_all c.support).mpr hB).mono fun _ hx ↦ finitePartComb_congr hx

end FinitePartCombAlgebra

section OrderedSupport

variable {I E : Type*} [LinearOrder I]

section Zero

variable [Zero E]

/-- Order-reversing isomorphism between `Fin c.support.card` and `(c.support)ᵒᵈ`, enumerating the
support in strictly decreasing order. -/
def orderedSupportIso (c : I →₀ E) : Fin c.support.card ≃o (c.support)ᵒᵈ :=
  Fin.revOrderIso.symm.trans (c.support.orderIsoOfFin rfl).dual

@[simp]
lemma orderedSupportIso_apply (c : I →₀ E) (j : Fin c.support.card) :
    orderedSupportIso c j = OrderDual.toDual (c.support.orderIsoOfFin rfl j.rev) := rfl

@[simp]
lemma orderedSupportIso_symm_apply (c : I →₀ E) (x : (c.support)ᵒᵈ) :
    (orderedSupportIso c).symm x =
      ((c.support.orderIsoOfFin rfl).symm (OrderDual.ofDual x)).rev := rfl

/-- The `j`-th exponent in the strictly decreasing enumeration of `c.support`. -/
def orderedSupportExp (c : I →₀ E) (j : Fin c.support.card) : I :=
  (OrderDual.ofDual (orderedSupportIso c j)).1

lemma orderedSupportExp_def (c : I →₀ E) (j : Fin c.support.card) :
    orderedSupportExp c j = (OrderDual.ofDual (orderedSupportIso c j)).1 := rfl

/-- The coefficient of `c` at the `j`-th strictly decreasing support exponent. -/
def orderedSupportCoeff (c : I →₀ E) (j : Fin c.support.card) : E :=
  c (orderedSupportExp c j)

lemma orderedSupportCoeff_def (c : I →₀ E) (j : Fin c.support.card) :
    orderedSupportCoeff c j = c (orderedSupportExp c j) := rfl

lemma orderedSupportExp_mem_support (c : I →₀ E) (j : Fin c.support.card) :
    orderedSupportExp c j ∈ c.support :=
  (OrderDual.ofDual (orderedSupportIso c j)).2

lemma orderedSupportCoeff_ne_zero (c : I →₀ E) (j : Fin c.support.card) :
    orderedSupportCoeff c j ≠ 0 :=
  Finsupp.mem_support_iff.mp (orderedSupportExp_mem_support c j)

/-- The ordered support exponent map `orderedSupportExp c` is strictly decreasing. -/
theorem strictAnti_orderedSupportExp (c : I →₀ E) : StrictAnti (orderedSupportExp c) :=
  fun _ _ hj ↦ (orderedSupportIso c).strictMono hj

lemma orderedSupportExp_injective (c : I →₀ E) : Function.Injective (orderedSupportExp c) :=
  (strictAnti_orderedSupportExp c).injective

lemma orderedSupportExp_lt_iff (c : I →₀ E) {i j : Fin c.support.card} :
    orderedSupportExp c i < orderedSupportExp c j ↔ j < i :=
  (strictAnti_orderedSupportExp c).lt_iff_gt

lemma orderedSupportExp_le_iff (c : I →₀ E) {i j : Fin c.support.card} :
    orderedSupportExp c i ≤ orderedSupportExp c j ↔ j ≤ i :=
  (strictAnti_orderedSupportExp c).le_iff_ge

lemma orderedSupportExp_zero (c : I →₀ E) (h : 0 < c.support.card) :
    orderedSupportExp c ⟨0, h⟩ = c.support.max' (Finset.card_pos.mp h) := by
  have hrev : (⟨0, h⟩ : Fin c.support.card).rev =
      ⟨c.support.card - 1, Nat.sub_lt h Nat.zero_lt_one⟩ := Fin.ext (by simp [Fin.rev])
  rw [orderedSupportExp_def, orderedSupportIso_apply, hrev]
  exact Finset.orderEmbOfFin_last rfl h

lemma orderedSupportExp_last (c : I →₀ E) (h : 0 < c.support.card) :
    orderedSupportExp c ⟨c.support.card - 1, Nat.sub_lt h Nat.zero_lt_one⟩ =
      c.support.min' (Finset.card_pos.mp h) := by
  have hrev : (⟨c.support.card - 1, Nat.sub_lt h Nat.zero_lt_one⟩ : Fin c.support.card).rev =
      ⟨0, h⟩ := Fin.ext (by simp [Fin.rev]; omega)
  rw [orderedSupportExp_def, orderedSupportIso_apply, hrev]
  exact Finset.orderEmbOfFin_zero rfl h

lemma sum_support_eq_sum_orderedSupport {M : Type*} [AddCommMonoid M] (c : I →₀ E) (g : I → M) :
    ∑ i ∈ c.support, g i = ∑ j : Fin c.support.card, g (orderedSupportExp c j) := by
  rw [← Finset.sum_coe_sort c.support g]
  let e : Fin c.support.card ≃ c.support := (orderedSupportIso c).toEquiv.trans OrderDual.ofDual
  exact (Equiv.sum_comp e (fun x : c.support ↦ g x.1)).symm

end Zero

/-- Rewriting `finitePartComb B c x` as a finite sum in strictly decreasing exponent order. -/
theorem finitePartComb_eq_sum_orderedSupport {α : Type*} [AddCommMonoid E] [Module ℝ E]
    (B : I → α → ℝ) (c : I →₀ E) (x : α) :
    finitePartComb B c x =
      ∑ j : Fin c.support.card, B (orderedSupportExp c j) x • orderedSupportCoeff c j :=
  sum_support_eq_sum_orderedSupport c fun i ↦ B i x • c i

end OrderedSupport

/-! ### 2. Closure Rules, Coefficient Extraction, and Neutrix Bridge for `HasFinitePartDecomp` -/

section FinitePartDecompAPI

variable {α I E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zero function admits a trivial finite-part decomposition `(0, 0)`. -/
theorem HasFinitePartDecomp.zero (l : Filter α) (B : I → α → ℝ) :
    HasFinitePartDecomp l B (0 : α → E) (0 : I →₀ E) (0 : E) := by
  rw [hasFinitePartDecomp_iff, isLittleO_one_iff]
  simp only [Pi.zero_apply, finitePartComb_zero, add_zero, sub_self, tendsto_const_nhds]

/-- Every constant function `x ↦ c₀` admits a finite-part decomposition `(0, c₀)`. -/
theorem HasFinitePartDecomp.const (l : Filter α) (B : I → α → ℝ) (c₀ : E) :
    HasFinitePartDecomp l B (fun _ ↦ c₀) (0 : I →₀ E) c₀ := by
  rw [hasFinitePartDecomp_iff, isLittleO_one_iff]
  simp only [finitePartComb_zero, zero_add, sub_self, tendsto_const_nhds]

/-- Any function converging to `c₀` along `l` admits a finite-part decomposition `(0, c₀)`. -/
theorem HasFinitePartDecomp.of_tendsto {l : Filter α} {B : I → α → ℝ} {f : α → E} {c₀ : E}
    (h : Tendsto f l (𝓝 c₀)) : HasFinitePartDecomp l B f (0 : I →₀ E) c₀ := by
  rw [hasFinitePartDecomp_iff]
  simpa [finitePartComb_zero, zero_add] using
    (isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr h)

lemma hasFinitePartDecomp_zero_iff {l : Filter α} {B : I → α → ℝ} {f : α → E} {c₀ : E} :
    HasFinitePartDecomp l B f (0 : I →₀ E) c₀ ↔ Tendsto f l (𝓝 c₀) := by
  rw [hasFinitePartDecomp_iff]
  simp only [finitePartComb_zero, zero_add, isLittleO_one_iff, tendsto_sub_nhds_zero_iff]

/-- A single scale term `x ↦ B i x • v` has finite-part decomposition `(Finsupp.single i v, 0)`.
-/
theorem HasFinitePartDecomp.single (l : Filter α) (B : I → α → ℝ) (i : I) (v : E) :
    HasFinitePartDecomp l B (fun x ↦ B i x • v) (Finsupp.single i v) (0 : E) := by
  rw [hasFinitePartDecomp_iff, isLittleO_one_iff]
  simp only [finitePartComb_single, add_zero, sub_self, tendsto_const_nhds]

/-- Addition of finite-part decompositions along `(l, B)`. -/
theorem HasFinitePartDecomp.add {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E} {c₁ c₂ : I →₀ E}
    {a₁ a₂ : E} (h₁ : HasFinitePartDecomp l B f₁ c₁ a₁)
    (h₂ : HasFinitePartDecomp l B f₂ c₂ a₂) :
    HasFinitePartDecomp l B (f₁ + f₂) (c₁ + c₂) (a₁ + a₂) := by
  rw [hasFinitePartDecomp_iff] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr_left fun x ↦ ?_
  simp only [Pi.add_apply, finitePartComb_add]; abel

/-- Negation of a finite-part decomposition along `(l, B)`. -/
theorem HasFinitePartDecomp.neg {l : Filter α} {B : I → α → ℝ} {f : α → E} {c : I →₀ E} {a : E}
    (h : HasFinitePartDecomp l B f c a) : HasFinitePartDecomp l B (-f) (-c) (-a) := by
  rw [hasFinitePartDecomp_iff] at h ⊢
  refine h.neg_left.congr_left fun x ↦ ?_
  simp only [Pi.neg_apply, finitePartComb_neg]; abel

/-- Subtraction of finite-part decompositions along `(l, B)`. -/
theorem HasFinitePartDecomp.sub {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E} {c₁ c₂ : I →₀ E}
    {a₁ a₂ : E} (h₁ : HasFinitePartDecomp l B f₁ c₁ a₁)
    (h₂ : HasFinitePartDecomp l B f₂ c₂ a₂) :
    HasFinitePartDecomp l B (f₁ - f₂) (c₁ - c₂) (a₁ - a₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Subtracting a single basis term `B i x • v` updates the coefficient vector without changing
`c₀`. -/
theorem HasFinitePartDecomp.sub_single {l : Filter α} {B : I → α → ℝ} {f : α → E} {c : I →₀ E}
    {c₀ : E} (h : HasFinitePartDecomp l B f c c₀) (i : I) (v : E) :
    HasFinitePartDecomp l B (fun x ↦ f x - B i x • v) (c - Finsupp.single i v) c₀ := by
  have hs := h.sub (HasFinitePartDecomp.single l B i v)
  rw [sub_zero] at hs
  exact hs

/-- Constant scalar multiplication of a finite-part decomposition over a commuting bounded-SMul
ring `K`. -/
theorem HasFinitePartDecomp.const_smul {K : Type*} [SeminormedRing K] [Module K E]
    [IsBoundedSMul K E] [SMulCommClass ℝ K E] {l : Filter α} {B : I → α → ℝ} {f : α → E}
    {c : I →₀ E} {c₀ : E} (a : K) (h : HasFinitePartDecomp l B f c c₀) :
    HasFinitePartDecomp l B (fun x ↦ a • f x) (a • c) (a • c₀) := by
  rw [hasFinitePartDecomp_iff] at h ⊢
  refine (h.const_smul_left a).congr_left fun x ↦ ?_
  simp only [Pi.smul_apply, finitePartComb_smul, smul_sub, smul_add]

/-- Eventual congruence of `f` along `l` preserves `HasFinitePartDecomp`. -/
theorem HasFinitePartDecomp.congr_left {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E}
    {c : I →₀ E} {c₀ : E} (h : HasFinitePartDecomp l B f₁ c c₀) (hf : f₁ =ᶠ[l] f₂) :
    HasFinitePartDecomp l B f₂ c c₀ := by
  rw [hasFinitePartDecomp_iff] at h ⊢
  exact h.congr' (hf.mono fun _ hx ↦ by dsimp only; rw [hx]) EventuallyEq.rfl

/-- Eventual congruence of the scale functions on `c.support` preserves `HasFinitePartDecomp`. -/
theorem HasFinitePartDecomp.congr_scale {l : Filter α} {B₁ B₂ : I → α → ℝ} {f : α → E}
    {c : I →₀ E} {c₀ : E} (h : HasFinitePartDecomp l B₁ f c c₀)
    (hB : ∀ i ∈ c.support, B₁ i =ᶠ[l] B₂ i) : HasFinitePartDecomp l B₂ f c c₀ := by
  rw [hasFinitePartDecomp_iff] at h ⊢
  exact h.congr' ((finitePartComb_eventuallyEq hB).mono fun _ hx ↦ by dsimp only; rw [hx])
    EventuallyEq.rfl

/-- Pulling back a finite-part decomposition along `Tendsto g l₀ l`. -/
theorem HasFinitePartDecomp.comp_tendsto {α₀ : Type*} {l₀ : Filter α₀} {l : Filter α}
    {g : α₀ → α} (hg : Tendsto g l₀ l) {B : I → α → ℝ} {f : α → E} {c : I →₀ E} {c₀ : E}
    (h : HasFinitePartDecomp l B f c c₀) :
    HasFinitePartDecomp l₀ (fun i x ↦ B i (g x)) (f ∘ g) c c₀ := by
  rw [hasFinitePartDecomp_iff] at h ⊢
  exact h.comp_tendsto hg

/-- Postcomposition with a continuous `ℝ`-linear map preserves `HasFinitePartDecomp`. -/
theorem _root_.ContinuousLinearMap.comp_hasFinitePartDecomp {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {l : Filter α}
    {B : I → α → ℝ} {f : α → E} {c : I →₀ E} {c₀ : E} (h : HasFinitePartDecomp l B f c c₀) :
    HasFinitePartDecomp l B (fun x ↦ L (f x)) (c.mapRange L (map_zero L)) (L c₀) := by
  rw [hasFinitePartDecomp_iff] at h ⊢
  refine ((L.isBigO_comp _ l).trans_isLittleO h).congr_left fun x ↦ ?_
  rw [map_sub, map_add]
  exact congrArg (fun y ↦ L (f x) - (y + L c₀)) (map_finitePartComb L.toLinearMap B c x)

/-- Leading-exponent coefficient extraction: if `B` is an infinite asymptotic scale along `l` and
every exponent in `c.support` satisfies `j ≤ i`, then `(B i x)⁻¹ • f x → c i` along `l`. -/
theorem HasFinitePartDecomp.tendsto_inv_smul_of_forall_le [LinearOrder I] {l : Filter α}
    {B : I → α → ℝ} (hB : IsInfiniteAsymptoticScale l B) {f : α → E} {c : I →₀ E} {c₀ : E}
    (h : HasFinitePartDecomp l B f c c₀) {i : I} (hi : ∀ j ∈ c.support, j ≤ i) :
    Tendsto (fun x ↦ (B i x)⁻¹ • f x) l (𝓝 (c i)) := by
  rw [hasFinitePartDecomp_iff] at h
  have hsum_erase : (fun x ↦ ∑ j ∈ c.support.erase i, B j x • c j) =o[l] B i :=
    IsLittleO.fun_sum fun j hj ↦
      ((hB.isLittleO (lt_of_le_of_ne (hi j (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj))).smul_isBigO
        (isBigO_const_one ℝ (c j) l)).congr_right fun x ↦ mul_one (B i x)
  have hc₀_o : (fun _ : α ↦ c₀) =o[l] B i :=
    (isBigO_const_one ℝ c₀ l).trans_isLittleO (hB.one_isLittleO i)
  have hr_o : (fun x ↦ f x - (finitePartComb B c x + c₀)) =o[l] B i :=
    h.trans (hB.one_isLittleO i)
  have hmain : (fun x ↦ f x - B i x • c i) =o[l] B i := by
    refine ((hr_o.add hc₀_o).add hsum_erase).congr_left fun x ↦ ?_
    have hcomb : finitePartComb B c x =
        B i x • c i + ∑ j ∈ c.support.erase i, B j x • c j := by
      rw [finitePartComb_sum_support]
      by_cases him : i ∈ c.support
      · exact (Finset.add_sum_erase c.support (fun j ↦ B j x • c j) him).symm
      · rw [Finsupp.notMem_support_iff.mp him, smul_zero, zero_add, Finset.erase_eq_of_notMem him]
    rw [hcomb]; abel
  have hzero := hmain.tendsto_inv_smul_nhds_zero.add (tendsto_const_nhds (x := c i))
  rw [zero_add] at hzero
  refine hzero.congr' ((hB.eventually_ne_zero i).mono fun x hx ↦ ?_)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hx, one_smul, sub_add_cancel]

/-- A finite-part decomposition `(c, c₀)` induces a neutrix limit `c₀` modulo
`asymptoticNeutrix l B`. -/
theorem HasFinitePartDecomp.hasNeutrixLimit {K : Type*} [SeminormedCommRing K]
    [NormedAlgebra ℝ K] {l : Filter α} {B : I → α → ℝ} {f : α → K} {c : I →₀ K} {c₀ : K}
    (h : HasFinitePartDecomp l B f c c₀) :
    HasNeutrixLimit (asymptoticNeutrix l B) f c₀ :=
  hasNeutrixLimit_asymptoticNeutrix_iff.mpr ⟨c, h⟩

end FinitePartDecompAPI

/-! ### 3. `HasFinitePartLimit`, `AdmitsFinitePart`, Extractors, and Algebraic Dual Maps -/

section FinitePartLimitAndExtractors

variable {α I E : Type*}

section Weak

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `HasFinitePartLimit l B f Y` holds when `f` admits a Hadamard finite-part decomposition along
`(l, B)` with finite-part limit `Y`. -/
def HasFinitePartLimit (l : Filter α) (B : I → α → ℝ) (f : α → E) (Y : E) : Prop :=
  ∃ c : I →₀ E, HasFinitePartDecomp l B f c Y

@[simp, grind =]
lemma hasFinitePartLimit_iff {l : Filter α} {B : I → α → ℝ} {f : α → E} {Y : E} :
    HasFinitePartLimit l B f Y ↔ ∃ c : I →₀ E, HasFinitePartDecomp l B f c Y := Iff.rfl

lemma hasFinitePartLimit_def (l : Filter α) (B : I → α → ℝ) (f : α → E) (Y : E) :
    HasFinitePartLimit l B f Y = ∃ c : I →₀ E, HasFinitePartDecomp l B f c Y := rfl

/-- `AdmitsFinitePart l B f` holds when `f` admits a finite-part limit along `(l, B)`. -/
def AdmitsFinitePart (l : Filter α) (B : I → α → ℝ) (f : α → E) : Prop :=
  ∃ Y : E, HasFinitePartLimit l B f Y

@[simp, grind =]
lemma admitsFinitePart_iff {l : Filter α} {B : I → α → ℝ} {f : α → E} :
    AdmitsFinitePart l B f ↔ ∃ Y : E, HasFinitePartLimit l B f Y := Iff.rfl

lemma admitsFinitePart_iff_exists {l : Filter α} {B : I → α → ℝ} {f : α → E} :
    AdmitsFinitePart l B f ↔ ∃ (c : I →₀ E) (Y : E), HasFinitePartDecomp l B f c Y :=
  ⟨fun ⟨Y, c, h⟩ ↦ ⟨c, Y, h⟩, fun ⟨c, Y, h⟩ ↦ ⟨Y, c, h⟩⟩

lemma HasFinitePartDecomp.hasFinitePartLimit {l : Filter α} {B : I → α → ℝ} {f : α → E}
    {c : I →₀ E} {Y : E} (h : HasFinitePartDecomp l B f c Y) : HasFinitePartLimit l B f Y :=
  ⟨c, h⟩

lemma HasFinitePartDecomp.admitsFinitePart {l : Filter α} {B : I → α → ℝ} {f : α → E}
    {c : I →₀ E} {Y : E} (h : HasFinitePartDecomp l B f c Y) : AdmitsFinitePart l B f :=
  ⟨Y, c, h⟩

lemma HasFinitePartLimit.admitsFinitePart {l : Filter α} {B : I → α → ℝ} {f : α → E} {Y : E}
    (h : HasFinitePartLimit l B f Y) : AdmitsFinitePart l B f := ⟨Y, h⟩

/-- The zero function has finite-part limit `0`. -/
theorem HasFinitePartLimit.zero (l : Filter α) (B : I → α → ℝ) :
    HasFinitePartLimit l B (0 : α → E) (0 : E) := ⟨0, HasFinitePartDecomp.zero l B⟩

/-- Constant functions have themselves as finite-part limit. -/
theorem HasFinitePartLimit.const (l : Filter α) (B : I → α → ℝ) (Y : E) :
    HasFinitePartLimit l B (fun _ ↦ Y) Y := ⟨0, HasFinitePartDecomp.const l B Y⟩

/-- Ordinary limits are finite-part limits. -/
theorem HasFinitePartLimit.of_tendsto {l : Filter α} {B : I → α → ℝ} {f : α → E} {Y : E}
    (h : Tendsto f l (𝓝 Y)) : HasFinitePartLimit l B f Y := ⟨0, HasFinitePartDecomp.of_tendsto h⟩

/-- Addition of finite-part limits. -/
theorem HasFinitePartLimit.add {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E} {Y₁ Y₂ : E}
    (h₁ : HasFinitePartLimit l B f₁ Y₁) (h₂ : HasFinitePartLimit l B f₂ Y₂) :
    HasFinitePartLimit l B (f₁ + f₂) (Y₁ + Y₂) :=
  let ⟨c₁, hc₁⟩ := h₁; let ⟨c₂, hc₂⟩ := h₂; ⟨c₁ + c₂, hc₁.add hc₂⟩

/-- Negation of a finite-part limit. -/
theorem HasFinitePartLimit.neg {l : Filter α} {B : I → α → ℝ} {f : α → E} {Y : E}
    (h : HasFinitePartLimit l B f Y) : HasFinitePartLimit l B (-f) (-Y) :=
  let ⟨c, hc⟩ := h; ⟨-c, hc.neg⟩

/-- Subtraction of finite-part limits. -/
theorem HasFinitePartLimit.sub {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E} {Y₁ Y₂ : E}
    (h₁ : HasFinitePartLimit l B f₁ Y₁) (h₂ : HasFinitePartLimit l B f₂ Y₂) :
    HasFinitePartLimit l B (f₁ - f₂) (Y₁ - Y₂) :=
  let ⟨c₁, hc₁⟩ := h₁; let ⟨c₂, hc₂⟩ := h₂; ⟨c₁ - c₂, hc₁.sub hc₂⟩

/-- Constant scalar multiplication of a finite-part limit. -/
theorem HasFinitePartLimit.const_smul {K : Type*} [SeminormedRing K] [Module K E]
    [IsBoundedSMul K E] [SMulCommClass ℝ K E] {l : Filter α} {B : I → α → ℝ} {f : α → E}
    {Y : E} (a : K) (h : HasFinitePartLimit l B f Y) :
    HasFinitePartLimit l B (fun x ↦ a • f x) (a • Y) :=
  let ⟨c, hc⟩ := h; ⟨a • c, hc.const_smul a⟩

/-- Eventual congruence preserves `HasFinitePartLimit`. -/
theorem HasFinitePartLimit.congr_left {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E} {Y : E}
    (h : HasFinitePartLimit l B f₁ Y) (hf : f₁ =ᶠ[l] f₂) : HasFinitePartLimit l B f₂ Y :=
  let ⟨c, hc⟩ := h; ⟨c, hc.congr_left hf⟩

/-- Pulling back a finite-part limit along `Tendsto g l₀ l`. -/
theorem HasFinitePartLimit.comp_tendsto {α₀ : Type*} {l₀ : Filter α₀} {l : Filter α}
    {g : α₀ → α} (hg : Tendsto g l₀ l) {B : I → α → ℝ} {f : α → E} {Y : E}
    (h : HasFinitePartLimit l B f Y) :
    HasFinitePartLimit l₀ (fun i x ↦ B i (g x)) (f ∘ g) Y :=
  let ⟨c, hc⟩ := h; ⟨c, hc.comp_tendsto hg⟩

/-- Neutrix limit equivalence with `HasFinitePartLimit` modulo `asymptoticNeutrix l B`. -/
theorem hasNeutrixLimit_asymptoticNeutrix_iff_hasFinitePartLimit {K : Type*}
    [SeminormedCommRing K] [NormedAlgebra ℝ K] {l : Filter α} {B : I → α → ℝ} {f : α → K}
    {Y : K} : HasNeutrixLimit (asymptoticNeutrix l B) f Y ↔ HasFinitePartLimit l B f Y :=
  hasNeutrixLimit_asymptoticNeutrix_iff

/-- Projecting `HasFinitePartLimit` to `HasNeutrixLimit` modulo `asymptoticNeutrix l B`. -/
theorem HasFinitePartLimit.hasNeutrixLimit {K : Type*} [SeminormedCommRing K] [NormedAlgebra ℝ K]
    {l : Filter α} {B : I → α → ℝ} {f : α → K} {Y : K} (h : HasFinitePartLimit l B f Y) :
    HasNeutrixLimit (asymptoticNeutrix l B) f Y :=
  hasNeutrixLimit_asymptoticNeutrix_iff_hasFinitePartLimit.mpr h

/-- The zero function admits a finite-part limit along any `(l, B)`. -/
theorem AdmitsFinitePart.zero (l : Filter α) (B : I → α → ℝ) :
    AdmitsFinitePart l B (0 : α → E) := (HasFinitePartLimit.zero l B).admitsFinitePart

/-- Every constant function admits a finite-part limit along any `(l, B)`. -/
theorem AdmitsFinitePart.const (l : Filter α) (B : I → α → ℝ) (Y : E) :
    AdmitsFinitePart l B (fun _ ↦ Y) := (HasFinitePartLimit.const l B Y).admitsFinitePart

/-- Every convergent function along `l` admits a finite-part limit along `(l, B)`. -/
theorem AdmitsFinitePart.of_tendsto {l : Filter α} {B : I → α → ℝ} {f : α → E} {Y : E}
    (h : Tendsto f l (𝓝 Y)) : AdmitsFinitePart l B f :=
  (HasFinitePartLimit.of_tendsto h).admitsFinitePart

/-- Pointwise sum of two functions admitting finite-part limits admits a finite-part limit. -/
theorem AdmitsFinitePart.add {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E}
    (h₁ : AdmitsFinitePart l B f₁) (h₂ : AdmitsFinitePart l B f₂) :
    AdmitsFinitePart l B (f₁ + f₂) :=
  let ⟨_, hY₁⟩ := h₁; let ⟨_, hY₂⟩ := h₂; (hY₁.add hY₂).admitsFinitePart

/-- Pointwise negation preserves `AdmitsFinitePart`. -/
theorem AdmitsFinitePart.neg {l : Filter α} {B : I → α → ℝ} {f : α → E}
    (h : AdmitsFinitePart l B f) : AdmitsFinitePart l B (-f) :=
  let ⟨_, hY⟩ := h; hY.neg.admitsFinitePart

/-- Pointwise difference of two functions admitting finite-part limits admits a finite-part limit.
-/
theorem AdmitsFinitePart.sub {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E}
    (h₁ : AdmitsFinitePart l B f₁) (h₂ : AdmitsFinitePart l B f₂) :
    AdmitsFinitePart l B (f₁ - f₂) :=
  let ⟨_, hY₁⟩ := h₁; let ⟨_, hY₂⟩ := h₂; (hY₁.sub hY₂).admitsFinitePart

/-- Constant scalar multiplication preserves `AdmitsFinitePart`. -/
theorem AdmitsFinitePart.const_smul {K : Type*} [SeminormedRing K] [Module K E]
    [IsBoundedSMul K E] [SMulCommClass ℝ K E] {l : Filter α} {B : I → α → ℝ} {f : α → E}
    (a : K) (h : AdmitsFinitePart l B f) : AdmitsFinitePart l B (fun x ↦ a • f x) :=
  let ⟨_, hY⟩ := h; (hY.const_smul a).admitsFinitePart

/-- `AdmitsFinitePart` is invariant under eventual equality along `l`. -/
theorem AdmitsFinitePart.congr_left {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E}
    (h : AdmitsFinitePart l B f₁) (hf : f₁ =ᶠ[l] f₂) : AdmitsFinitePart l B f₂ :=
  let ⟨_, hY⟩ := h; (hY.congr_left hf).admitsFinitePart

lemma admitsFinitePart_congr_iff {l : Filter α} {B : I → α → ℝ} {f₁ f₂ : α → E}
    (hf : f₁ =ᶠ[l] f₂) : AdmitsFinitePart l B f₁ ↔ AdmitsFinitePart l B f₂ :=
  ⟨fun h ↦ h.congr_left hf, fun h ↦ h.congr_left hf.symm⟩

/-- Pullback of `AdmitsFinitePart` along a map `g : α₀ → α` tending from `l₀` to `l`. -/
theorem AdmitsFinitePart.comp_tendsto {α₀ : Type*} {l₀ : Filter α₀} {l : Filter α}
    {g : α₀ → α} (hg : Tendsto g l₀ l) {B : I → α → ℝ} {f : α → E}
    (h : AdmitsFinitePart l B f) : AdmitsFinitePart l₀ (fun i x ↦ B i (g x)) (f ∘ g) :=
  let ⟨_, hY⟩ := h; (hY.comp_tendsto hg).admitsFinitePart

/-- Canonical finite-part limit of `f` along `(l, B)` (totalized to `0` when `f` does not admit
a finite-part limit). -/
noncomputable def fpLimit (l : Filter α) (B : I → α → ℝ) (f : α → E) : E := by
  classical
  exact if h : AdmitsFinitePart l B f then Classical.choose h else 0

/-- Canonical finitely supported singular coefficient family of `f` along `(l, B)` (totalized to
`0` when `f` does not admit a finite-part limit). -/
noncomputable def fpCoeffs (l : Filter α) (B : I → α → ℝ) (f : α → E) : I →₀ E := by
  classical
  exact if h : AdmitsFinitePart l B f then Classical.choose (Classical.choose_spec h) else 0

/-- Canonical infinite-part function `x ↦ finitePartComb B (fpCoeffs l B f) x`. -/
noncomputable def fpInfinitePart (l : Filter α) (B : I → α → ℝ) (f : α → E) (x : α) : E :=
  finitePartComb B (fpCoeffs l B f) x

/-- Canonical finite-part function `x ↦ f x - fpInfinitePart l B f x`. -/
noncomputable def fpFinitePart (l : Filter α) (B : I → α → ℝ) (f : α → E) (x : α) : E :=
  f x - fpInfinitePart l B f x

@[simp, grind =]
lemma fpInfinitePart_apply (l : Filter α) (B : I → α → ℝ) (f : α → E) (x : α) :
    fpInfinitePart l B f x = finitePartComb B (fpCoeffs l B f) x := rfl

lemma fpInfinitePart_def (l : Filter α) (B : I → α → ℝ) (f : α → E) :
    fpInfinitePart l B f = fun x ↦ finitePartComb B (fpCoeffs l B f) x := rfl

@[simp, grind =]
lemma fpFinitePart_apply (l : Filter α) (B : I → α → ℝ) (f : α → E) (x : α) :
    fpFinitePart l B f x = f x - fpInfinitePart l B f x := rfl

lemma fpFinitePart_def (l : Filter α) (B : I → α → ℝ) (f : α → E) :
    fpFinitePart l B f = fun x ↦ f x - fpInfinitePart l B f x := rfl

/-- Totalization guard: if `¬ AdmitsFinitePart l B f`, then `fpLimit l B f = 0`. -/
theorem fpLimit_eq_zero_of_not_admitsFinitePart {l : Filter α} {B : I → α → ℝ} {f : α → E}
    (h : ¬ AdmitsFinitePart l B f) : fpLimit l B f = 0 := by
  classical
  rw [fpLimit, dite_eq_right h]

/-- Totalization guard: if `¬ AdmitsFinitePart l B f`, then `fpCoeffs l B f = 0`. -/
theorem fpCoeffs_eq_zero_of_not_admitsFinitePart {l : Filter α} {B : I → α → ℝ} {f : α → E}
    (h : ¬ AdmitsFinitePart l B f) : fpCoeffs l B f = 0 := by
  classical
  rw [fpCoeffs, dite_eq_right h]

/-- When `f` admits a finite-part limit, `(fpCoeffs l B f, fpLimit l B f)` is a valid
`HasFinitePartDecomp`. -/
theorem AdmitsFinitePart.hasFinitePartDecomp {l : Filter α} {B : I → α → ℝ} {f : α → E}
    (h : AdmitsFinitePart l B f) :
    HasFinitePartDecomp l B f (fpCoeffs l B f) (fpLimit l B f) := by
  classical
  rw [fpLimit, fpCoeffs, dite_eq_left h, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- When `f` admits a finite-part limit, `fpLimit l B f` satisfies `HasFinitePartLimit`. -/
theorem AdmitsFinitePart.hasFinitePartLimit {l : Filter α} {B : I → α → ℝ} {f : α → E}
    (h : AdmitsFinitePart l B f) : HasFinitePartLimit l B f (fpLimit l B f) :=
  ⟨fpCoeffs l B f, h.hasFinitePartDecomp⟩

/-- When `f` admits a finite-part limit, `fpFinitePart l B f` converges to `fpLimit l B f`. -/
theorem AdmitsFinitePart.tendsto_fpFinitePart {l : Filter α} {B : I → α → ℝ} {f : α → E}
    (h : AdmitsFinitePart l B f) : Tendsto (fpFinitePart l B f) l (𝓝 (fpLimit l B f)) := by
  have hd := h.hasFinitePartDecomp
  rw [hasFinitePartDecomp_iff] at hd
  rw [← tendsto_sub_nhds_zero_iff, ← isLittleO_one_iff ℝ]
  refine hd.congr_left fun x ↦ ?_
  rw [fpFinitePart_apply, fpInfinitePart_apply]; abel

end Weak

section UniquenessAndAlgebra

variable [LinearOrder I] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness of `HasFinitePartLimit` along `[l.NeBot]` and an ordered infinite asymptotic scale
`B`. -/
theorem HasFinitePartLimit.unique {l : Filter α} [l.NeBot] {B : I → α → ℝ}
    (hB : IsInfiniteAsymptoticScale l B) {f : α → E} {Y₁ Y₂ : E}
    (h₁ : HasFinitePartLimit l B f Y₁) (h₂ : HasFinitePartLimit l B f Y₂) : Y₁ = Y₂ :=
  let ⟨_, hc₁⟩ := h₁; let ⟨_, hc₂⟩ := h₂; (hc₁.unique hB hc₂).2

/-- On an infinite asymptotic scale along `[l.NeBot]`, `fpCoeffs` recovers `c`. -/
theorem HasFinitePartDecomp.fpCoeffs_eq {l : Filter α} [l.NeBot] {B : I → α → ℝ}
    (hB : IsInfiniteAsymptoticScale l B) {f : α → E} {c : I →₀ E} {Y : E}
    (h : HasFinitePartDecomp l B f c Y) : fpCoeffs l B f = c :=
  (h.admitsFinitePart.hasFinitePartDecomp.unique hB h).1

/-- On an infinite asymptotic scale along `[l.NeBot]`, `fpLimit` recovers `Y`. -/
theorem HasFinitePartDecomp.fpLimit_eq {l : Filter α} [l.NeBot] {B : I → α → ℝ}
    (hB : IsInfiniteAsymptoticScale l B) {f : α → E} {c : I →₀ E} {Y : E}
    (h : HasFinitePartDecomp l B f c Y) : fpLimit l B f = Y :=
  (h.admitsFinitePart.hasFinitePartDecomp.unique hB h).2

/-- On an infinite asymptotic scale along `[l.NeBot]`, `fpInfinitePart` equals `finitePartComb B c`.
-/
theorem HasFinitePartDecomp.fpInfinitePart_eq {l : Filter α} [l.NeBot] {B : I → α → ℝ}
    (hB : IsInfiniteAsymptoticScale l B) {f : α → E} {c : I →₀ E} {Y : E}
    (h : HasFinitePartDecomp l B f c Y) (x : α) :
    fpInfinitePart l B f x = finitePartComb B c x := by
  rw [fpInfinitePart_apply, h.fpCoeffs_eq hB]

/-- On an infinite asymptotic scale along `[l.NeBot]`, `fpFinitePart` equals
`f x - finitePartComb B c x`. -/
theorem HasFinitePartDecomp.fpFinitePart_eq {l : Filter α} [l.NeBot] {B : I → α → ℝ}
    (hB : IsInfiniteAsymptoticScale l B) {f : α → E} {c : I →₀ E} {Y : E}
    (h : HasFinitePartDecomp l B f c Y) (x : α) :
    fpFinitePart l B f x = f x - finitePartComb B c x := by
  rw [fpFinitePart_apply, h.fpInfinitePart_eq hB]

/-- On an infinite asymptotic scale along `[l.NeBot]`, `fpLimit` recovers the unique
`HasFinitePartLimit` value `Y`. -/
theorem HasFinitePartLimit.fpLimit_eq {l : Filter α} [l.NeBot] {B : I → α → ℝ}
    (hB : IsInfiniteAsymptoticScale l B) {f : α → E} {Y : E}
    (h : HasFinitePartLimit l B f Y) : fpLimit l B f = Y :=
  let ⟨_, hc⟩ := h; hc.fpLimit_eq hB

/-- On an infinite asymptotic scale along `[l.NeBot]`, `fpLimit` equals any van der Corput neutrix
limit modulo `asymptoticNeutrix l B`. -/
theorem fpLimit_eq_of_hasNeutrixLimit {K : Type*} [NormedCommRing K] [NormedAlgebra ℝ K]
    {l : Filter α} [l.NeBot] {B : I → α → ℝ} (hB : IsInfiniteAsymptoticScale l B) {f : α → K}
    {Y : K} (h : HasNeutrixLimit (asymptoticNeutrix l B) f Y) : fpLimit l B f = Y :=
  (hasNeutrixLimit_asymptoticNeutrix_iff_hasFinitePartLimit.mp h).fpLimit_eq hB

section ExtractorOps

variable {l : Filter α} [l.NeBot] {B : I → α → ℝ} (hB : IsInfiniteAsymptoticScale l B)
include hB

lemma fpCoeffs_zero : fpCoeffs l B (0 : α → E) = 0 :=
  (HasFinitePartDecomp.zero l B).fpCoeffs_eq hB

lemma fpLimit_zero : fpLimit l B (0 : α → E) = 0 :=
  (HasFinitePartDecomp.zero l B).fpLimit_eq hB

lemma fpCoeffs_const (c₀ : E) : fpCoeffs l B (fun _ ↦ c₀) = 0 :=
  (HasFinitePartDecomp.const l B c₀).fpCoeffs_eq hB

lemma fpLimit_const (c₀ : E) : fpLimit l B (fun _ ↦ c₀) = c₀ :=
  (HasFinitePartDecomp.const l B c₀).fpLimit_eq hB

lemma fpCoeffs_of_tendsto {f : α → E} {c₀ : E} (hf : Tendsto f l (𝓝 c₀)) :
    fpCoeffs l B f = 0 := (HasFinitePartDecomp.of_tendsto hf).fpCoeffs_eq hB

lemma fpLimit_of_tendsto {f : α → E} {c₀ : E} (hf : Tendsto f l (𝓝 c₀)) :
    fpLimit l B f = c₀ := (HasFinitePartDecomp.of_tendsto hf).fpLimit_eq hB

/-- Additivity of the canonical singular coefficient extractor `fpCoeffs`. -/
theorem fpCoeffs_add {f g : α → E} (hf : AdmitsFinitePart l B f) (hg : AdmitsFinitePart l B g) :
    fpCoeffs l B (f + g) = fpCoeffs l B f + fpCoeffs l B g :=
  (hf.hasFinitePartDecomp.add hg.hasFinitePartDecomp).fpCoeffs_eq hB

/-- Additivity of the canonical finite-part limit extractor `fpLimit`. -/
theorem fpLimit_add {f g : α → E} (hf : AdmitsFinitePart l B f) (hg : AdmitsFinitePart l B g) :
    fpLimit l B (f + g) = fpLimit l B f + fpLimit l B g :=
  (hf.hasFinitePartDecomp.add hg.hasFinitePartDecomp).fpLimit_eq hB

lemma fpCoeffs_neg {f : α → E} (hf : AdmitsFinitePart l B f) :
    fpCoeffs l B (-f) = -fpCoeffs l B f := hf.hasFinitePartDecomp.neg.fpCoeffs_eq hB

lemma fpLimit_neg {f : α → E} (hf : AdmitsFinitePart l B f) :
    fpLimit l B (-f) = -fpLimit l B f := hf.hasFinitePartDecomp.neg.fpLimit_eq hB

lemma fpCoeffs_sub {f g : α → E} (hf : AdmitsFinitePart l B f) (hg : AdmitsFinitePart l B g) :
    fpCoeffs l B (f - g) = fpCoeffs l B f - fpCoeffs l B g :=
  (hf.hasFinitePartDecomp.sub hg.hasFinitePartDecomp).fpCoeffs_eq hB

lemma fpLimit_sub {f g : α → E} (hf : AdmitsFinitePart l B f) (hg : AdmitsFinitePart l B g) :
    fpLimit l B (f - g) = fpLimit l B f - fpLimit l B g :=
  (hf.hasFinitePartDecomp.sub hg.hasFinitePartDecomp).fpLimit_eq hB

/-- Homogeneity of the canonical singular coefficient extractor `fpCoeffs` under scalar
multiplication. -/
theorem fpCoeffs_smul {K : Type*} [SeminormedRing K] [Module K E] [IsBoundedSMul K E]
    [SMulCommClass ℝ K E] {f : α → E} (a : K) (hf : AdmitsFinitePart l B f) :
    fpCoeffs l B (fun x ↦ a • f x) = a • fpCoeffs l B f :=
  (hf.hasFinitePartDecomp.const_smul a).fpCoeffs_eq hB

/-- Homogeneity of the canonical finite-part limit extractor `fpLimit` under scalar multiplication.
-/
theorem fpLimit_smul {K : Type*} [SeminormedRing K] [Module K E] [IsBoundedSMul K E]
    [SMulCommClass ℝ K E] {f : α → E} (a : K) (hf : AdmitsFinitePart l B f) :
    fpLimit l B (fun x ↦ a • f x) = a • fpLimit l B f :=
  (hf.hasFinitePartDecomp.const_smul a).fpLimit_eq hB

lemma fpInfinitePart_add {f g : α → E} (hf : AdmitsFinitePart l B f)
    (hg : AdmitsFinitePart l B g) (x : α) :
    fpInfinitePart l B (f + g) x = fpInfinitePart l B f x + fpInfinitePart l B g x := by
  rw [fpInfinitePart_apply, fpCoeffs_add hB hf hg, finitePartComb_add, fpInfinitePart_apply,
    fpInfinitePart_apply]

lemma fpInfinitePart_smul {K : Type*} [SeminormedRing K] [Module K E] [IsBoundedSMul K E]
    [SMulCommClass ℝ K E] {f : α → E} (a : K) (hf : AdmitsFinitePart l B f) (x : α) :
    fpInfinitePart l B (fun t ↦ a • f t) x = a • fpInfinitePart l B f x := by
  rw [fpInfinitePart_apply, fpCoeffs_smul hB a hf, finitePartComb_smul, fpInfinitePart_apply]

lemma fpFinitePart_add {f g : α → E} (hf : AdmitsFinitePart l B f)
    (hg : AdmitsFinitePart l B g) (x : α) :
    fpFinitePart l B (f + g) x = fpFinitePart l B f x + fpFinitePart l B g x := by
  rw [fpFinitePart_apply, fpInfinitePart_add hB hf hg, Pi.add_apply, fpFinitePart_apply,
    fpFinitePart_apply]; abel

lemma fpFinitePart_smul {K : Type*} [SeminormedRing K] [Module K E] [IsBoundedSMul K E]
    [SMulCommClass ℝ K E] {f : α → E} (a : K) (hf : AdmitsFinitePart l B f) (x : α) :
    fpFinitePart l B (fun t ↦ a • f t) x = a • fpFinitePart l B f x := by
  rw [fpFinitePart_apply, fpInfinitePart_smul hB a hf, fpFinitePart_apply, smul_sub]

lemma fpCoeffs_congr {f₁ f₂ : α → E} (hf : f₁ =ᶠ[l] f₂) : fpCoeffs l B f₁ = fpCoeffs l B f₂ := by
  by_cases h₁ : AdmitsFinitePart l B f₁
  · exact ((h₁.hasFinitePartDecomp.congr_left hf).fpCoeffs_eq hB).symm
  · rw [fpCoeffs_eq_zero_of_not_admitsFinitePart h₁,
      fpCoeffs_eq_zero_of_not_admitsFinitePart fun h ↦ h₁ (h.congr_left hf.symm)]

lemma fpLimit_congr {f₁ f₂ : α → E} (hf : f₁ =ᶠ[l] f₂) : fpLimit l B f₁ = fpLimit l B f₂ := by
  by_cases h₁ : AdmitsFinitePart l B f₁
  · exact ((h₁.hasFinitePartDecomp.congr_left hf).fpLimit_eq hB).symm
  · rw [fpLimit_eq_zero_of_not_admitsFinitePart h₁,
      fpLimit_eq_zero_of_not_admitsFinitePart fun h ↦ h₁ (h.congr_left hf.symm)]

end ExtractorOps

end UniquenessAndAlgebra

section AlgebraicDualMaps

/-- Set of active exponents `i : I` for which the `i`-th singular coefficient of `t ↦ y t x` is
nonzero for at least one `x : X`. -/
def activeExponentSet {α I X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter α) (B : I → α → ℝ) (y : α → X → E) : Set I :=
  {i : I | ∃ x : X, fpCoeffs l B (fun t ↦ y t x) i ≠ 0}

lemma activeExponentSet_def {α I X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter α) (B : I → α → ℝ) (y : α → X → E) :
    activeExponentSet l B y = {i : I | ∃ x : X, fpCoeffs l B (fun t ↦ y t x) i ≠ 0} := rfl

@[simp, grind =]
lemma mem_activeExponentSet_iff {α I X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter α} {B : I → α → ℝ} {y : α → X → E} {i : I} :
    i ∈ activeExponentSet l B y ↔ ∃ x : X, fpCoeffs l B (fun t ↦ y t x) i ≠ 0 := Iff.rfl

lemma activeExponentSet_eq_iUnion {α I X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter α) (B : I → α → ℝ) (y : α → X → E) :
    activeExponentSet l B y = ⋃ x : X, ((fpCoeffs l B (fun t ↦ y t x)).support : Set I) := by
  ext i; simp [mem_activeExponentSet_iff]

variable {α I X K E : Type*} [LinearOrder I] [NormedField K] [AddCommMonoid X] [Module K X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace K E] [SMulCommClass ℝ K E]

/-- The finite-part limit functional `x ↦ fpLimit l B (fun t ↦ y t x)` bundled as a `K`-linear
map `X →ₗ[K] E`. -/
noncomputable def fpLimitLinearMap (l : Filter α) [l.NeBot] (B : I → α → ℝ)
    (hB : IsInfiniteAsymptoticScale l B) (y : α → X →ₗ[K] E)
    (hy : ∀ x : X, AdmitsFinitePart l B (fun t ↦ y t x)) : X →ₗ[K] E where
  toFun x := fpLimit l B (fun t ↦ y t x)
  map_add' x₁ x₂ := by
    have heq : (fun t ↦ y t (x₁ + x₂)) = (fun t ↦ y t x₁) + (fun t ↦ y t x₂) :=
      funext fun t ↦ map_add (y t) x₁ x₂
    rw [heq, fpLimit_add hB (hy x₁) (hy x₂)]
  map_smul' a x := by
    have heq : (fun t ↦ y t (a • x)) = (fun t ↦ a • y t x) :=
      funext fun t ↦ map_smul (y t) a x
    rw [heq, RingHom.id_apply, fpLimit_smul hB a (hy x)]

@[simp]
lemma fpLimitLinearMap_apply (l : Filter α) [l.NeBot] (B : I → α → ℝ)
    (hB : IsInfiniteAsymptoticScale l B) (y : α → X →ₗ[K] E)
    (hy : ∀ x : X, AdmitsFinitePart l B (fun t ↦ y t x)) (x : X) :
    fpLimitLinearMap l B hB y hy x = fpLimit l B (fun t ↦ y t x) := rfl

/-- The `i`-th singular coefficient functional `x ↦ fpCoeffs l B (fun t ↦ y t x) i` bundled as a
`K`-linear map `X →ₗ[K] E`. -/
noncomputable def fpCoeffLinearMap (l : Filter α) [l.NeBot] (B : I → α → ℝ)
    (hB : IsInfiniteAsymptoticScale l B) (y : α → X →ₗ[K] E)
    (hy : ∀ x : X, AdmitsFinitePart l B (fun t ↦ y t x)) (i : I) : X →ₗ[K] E where
  toFun x := fpCoeffs l B (fun t ↦ y t x) i
  map_add' x₁ x₂ := by
    have heq : (fun t ↦ y t (x₁ + x₂)) = (fun t ↦ y t x₁) + (fun t ↦ y t x₂) :=
      funext fun t ↦ map_add (y t) x₁ x₂
    rw [heq, fpCoeffs_add hB (hy x₁) (hy x₂), Finsupp.add_apply]
  map_smul' a x := by
    have heq : (fun t ↦ y t (a • x)) = (fun t ↦ a • y t x) :=
      funext fun t ↦ map_smul (y t) a x
    rw [heq, RingHom.id_apply, fpCoeffs_smul hB a (hy x), Finsupp.smul_apply]

@[simp]
lemma fpCoeffLinearMap_apply (l : Filter α) [l.NeBot] (B : I → α → ℝ)
    (hB : IsInfiniteAsymptoticScale l B) (y : α → X →ₗ[K] E)
    (hy : ∀ x : X, AdmitsFinitePart l B (fun t ↦ y t x)) (i : I) (x : X) :
    fpCoeffLinearMap l B hB y hy i x = fpCoeffs l B (fun t ↦ y t x) i := rfl

/-- At `t : α`, the infinite-part functional `x ↦ fpInfinitePart l B (fun s ↦ y s x) t` bundled
as a `K`-linear map `X →ₗ[K] E`. -/
noncomputable def fpInfinitePartLinearMap (l : Filter α) [l.NeBot] (B : I → α → ℝ)
    (hB : IsInfiniteAsymptoticScale l B) (y : α → X →ₗ[K] E)
    (hy : ∀ x : X, AdmitsFinitePart l B (fun s ↦ y s x)) (t : α) : X →ₗ[K] E where
  toFun x := fpInfinitePart l B (fun s ↦ y s x) t
  map_add' x₁ x₂ := by
    have heq : (fun s ↦ y s (x₁ + x₂)) = (fun s ↦ y s x₁) + (fun s ↦ y s x₂) :=
      funext fun s ↦ map_add (y s) x₁ x₂
    rw [heq, fpInfinitePart_add hB (hy x₁) (hy x₂)]
  map_smul' a x := by
    have heq : (fun s ↦ y s (a • x)) = (fun s ↦ a • y s x) :=
      funext fun s ↦ map_smul (y s) a x
    rw [heq, RingHom.id_apply, fpInfinitePart_smul hB a (hy x)]

@[simp]
lemma fpInfinitePartLinearMap_apply (l : Filter α) [l.NeBot] (B : I → α → ℝ)
    (hB : IsInfiniteAsymptoticScale l B) (y : α → X →ₗ[K] E)
    (hy : ∀ x : X, AdmitsFinitePart l B (fun s ↦ y s x)) (t : α) (x : X) :
    fpInfinitePartLinearMap l B hB y hy t x = fpInfinitePart l B (fun s ↦ y s x) t := rfl

/-- At `t : α`, the finite-part functional `x ↦ fpFinitePart l B (fun s ↦ y s x) t` bundled as a
`K`-linear map `X →ₗ[K] E`. -/
noncomputable def fpFinitePartLinearMap (l : Filter α) [l.NeBot] (B : I → α → ℝ)
    (hB : IsInfiniteAsymptoticScale l B) (y : α → X →ₗ[K] E)
    (hy : ∀ x : X, AdmitsFinitePart l B (fun s ↦ y s x)) (t : α) : X →ₗ[K] E where
  toFun x := fpFinitePart l B (fun s ↦ y s x) t
  map_add' x₁ x₂ := by
    have heq : (fun s ↦ y s (x₁ + x₂)) = (fun s ↦ y s x₁) + (fun s ↦ y s x₂) :=
      funext fun s ↦ map_add (y s) x₁ x₂
    rw [heq, fpFinitePart_add hB (hy x₁) (hy x₂)]
  map_smul' a x := by
    have heq : (fun s ↦ y s (a • x)) = (fun s ↦ a • y s x) :=
      funext fun s ↦ map_smul (y s) a x
    rw [heq, RingHom.id_apply, fpFinitePart_smul hB a (hy x)]

@[simp]
lemma fpFinitePartLinearMap_apply (l : Filter α) [l.NeBot] (B : I → α → ℝ)
    (hB : IsInfiniteAsymptoticScale l B) (y : α → X →ₗ[K] E)
    (hy : ∀ x : X, AdmitsFinitePart l B (fun s ↦ y s x)) (t : α) (x : X) :
    fpFinitePartLinearMap l B hB y hy t x = fpFinitePart l B (fun s ↦ y s x) t := rfl

/-- Pointwise convergence of `fpFinitePartLinearMap` to `fpLimitLinearMap`. -/
theorem tendsto_fpFinitePartLinearMap (l : Filter α) [l.NeBot] (B : I → α → ℝ)
    (hB : IsInfiniteAsymptoticScale l B) (y : α → X →ₗ[K] E)
    (hy : ∀ x : X, AdmitsFinitePart l B (fun s ↦ y s x)) (x : X) :
    Tendsto (fun t ↦ fpFinitePartLinearMap l B hB y hy t x) l
      (𝓝 (fpLimitLinearMap l B hB y hy x)) := (hy x).tendsto_fpFinitePart

end AlgebraicDualMaps

end FinitePartLimitAndExtractors

/-! ### 4. Concrete Scales, Composition, Rescaling, and Logarithmic Growth Rates -/

section InfiniteScaleCombinators

/-- Pulling back an infinite asymptotic scale `B` along `Tendsto g l₁ l₂` yields an infinite
asymptotic scale along `l₁`. -/
theorem IsInfiniteAsymptoticScale.comp_tendsto {α₁ α₂ I : Type*} [LinearOrder I]
    {l₁ : Filter α₁} {l₂ : Filter α₂} {B : I → α₂ → ℝ}
    (hB : IsInfiniteAsymptoticScale l₂ B) {g : α₁ → α₂} (hg : Tendsto g l₁ l₂) :
    IsInfiniteAsymptoticScale l₁ (fun i x ↦ B i (g x)) :=
  ⟨fun i ↦ (hB.one_isLittleO i).comp_tendsto hg, fun _ _ hij ↦ (hB.isLittleO hij).comp_tendsto hg⟩

/-- Eventual termwise congruence preserves `IsInfiniteAsymptoticScale`. -/
theorem IsInfiniteAsymptoticScale.congr {α I : Type*} [LinearOrder I] {l : Filter α}
    {B₁ B₂ : I → α → ℝ} (hB : IsInfiniteAsymptoticScale l B₁) (heq : ∀ i, B₁ i =ᶠ[l] B₂ i) :
    IsInfiniteAsymptoticScale l B₂ :=
  ⟨fun i ↦ (hB.one_isLittleO i).congr' EventuallyEq.rfl (heq i),
   fun i j hij ↦ (hB.isLittleO hij).congr' (heq i) (heq j)⟩

/-- Reindexing an infinite asymptotic scale along a strictly increasing map `u : J → I` yields an
infinite asymptotic scale. -/
theorem IsInfiniteAsymptoticScale.comp_strictMono {α I J : Type*} [LinearOrder I] [LinearOrder J]
    {l : Filter α} {B : I → α → ℝ} (hB : IsInfiniteAsymptoticScale l B) {u : J → I}
    (hu : StrictMono u) : IsInfiniteAsymptoticScale l (fun j x ↦ B (u j) x) :=
  ⟨fun j ↦ hB.one_isLittleO (u j), fun _ _ hij ↦ hB.isLittleO (hu hij)⟩

/-- A constant family `fun _ _ ↦ 1` with index witness `i : I` is never an infinite asymptotic
scale along any nontrivial filter. -/
theorem not_isInfiniteAsymptoticScale_const_one {α I : Type*} [LinearOrder I]
    (l : Filter α) [l.NeBot] (i : I) :
    ¬ IsInfiniteAsymptoticScale l (fun (_ : I) (_ : α) ↦ (1 : ℝ)) :=
  fun h ↦ one_ne_zero (isLittleO_const_const_iff.mp (h.one_isLittleO i))

end InfiniteScaleCombinators

section ConcreteInfiniteScales

/-- Standard real-power infinite scale `x ↦ x ^ α` indexed by `α ∈ (0, ∞)`. -/
noncomputable def rpowScale (α : Set.Ioi (0 : ℝ)) (x : ℝ) : ℝ := x ^ (α : ℝ)

@[simp, grind =]
lemma rpowScale_apply (α : Set.Ioi (0 : ℝ)) (x : ℝ) : rpowScale α x = x ^ (α : ℝ) := rfl

lemma rpowScale_def : rpowScale = fun (α : Set.Ioi (0 : ℝ)) (x : ℝ) ↦ x ^ (α : ℝ) := rfl

/-- The positive real power family `rpowScale` is an ordered infinite asymptotic scale on `ℝ`
along `atTop`. -/
theorem isInfiniteAsymptoticScale_rpowScale_atTop :
    IsInfiniteAsymptoticScale (atTop : Filter ℝ) rpowScale := by
  refine ⟨fun α ↦ ?_, fun α β hlt ↦ ?_⟩
  · rw [isLittleO_one_left_iff ℝ]
    have hnonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ rpowScale α x :=
      (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ Real.rpow_nonneg hx.le _
    exact (tendsto_rpow_atTop α.2).congr' (hnonneg.mono fun x hx ↦ (Real.norm_of_nonneg hx).symm)
  · refine isLittleO_of_tendsto'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx h0 ↦
        absurd h0 (Real.rpow_pos_of_pos hx _).ne') ?_
    refine (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only; rw [rpowScale_apply, rpowScale_apply, neg_sub, Real.rpow_sub hx]

/-- Pulling back `rpowScale` along `Tendsto φ l atTop` yields an infinite asymptotic scale. -/
theorem isInfiniteAsymptoticScale_rpow_comp {α : Type*} {l : Filter α} {φ : α → ℝ}
    (hφ : Tendsto φ l atTop) :
    IsInfiniteAsymptoticScale l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) :=
  isInfiniteAsymptoticScale_rpowScale_atTop.comp_tendsto hφ

/-- Reciprocal small-parameter power scale `ε ↦ ε ^ (-α)` indexed by `α ∈ (0, ∞)` near `0⁺`. -/
noncomputable def invSmallScale (α : Set.Ioi (0 : ℝ)) (ε : ℝ) : ℝ := ε ^ (-(α : ℝ))

@[simp, grind =]
lemma invSmallScale_apply (α : Set.Ioi (0 : ℝ)) (ε : ℝ) : invSmallScale α ε = ε ^ (-(α : ℝ)) := rfl

lemma invSmallScale_def : invSmallScale = fun (α : Set.Ioi (0 : ℝ)) (ε : ℝ) ↦ ε ^ (-(α : ℝ)) := rfl

/-- `invSmallScale` is an ordered infinite asymptotic scale on `ℝ` along `𝓝[>] 0`. -/
theorem isInfiniteAsymptoticScale_invSmallScale :
    IsInfiniteAsymptoticScale (𝓝[>] (0 : ℝ)) invSmallScale := by
  refine (isInfiniteAsymptoticScale_rpowScale_atTop.comp_tendsto tendsto_inv_nhdsGT_zero).congr
    fun α ↦ ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [rpowScale_apply, invSmallScale_apply, Real.rpow_neg_eq_inv_rpow]

/-- Hadamard small-parameter power-logarithm scale `ε ↦ ε ^ (-α) * |Real.log ε| ^ β` near `0⁺`.
-/
noncomputable def hadamardInvSmallScale (p : HadamardExponent) (ε : ℝ) : ℝ :=
  ε ^ (-(ofLex p.1).1) * |Real.log ε| ^ (ofLex p.1).2

@[simp, grind =]
lemma hadamardInvSmallScale_apply (p : HadamardExponent) (ε : ℝ) :
    hadamardInvSmallScale p ε = ε ^ (-(ofLex p.1).1) * |Real.log ε| ^ (ofLex p.1).2 := rfl

lemma hadamardInvSmallScale_def :
    hadamardInvSmallScale = fun (p : HadamardExponent) (ε : ℝ) ↦
      ε ^ (-(ofLex p.1).1) * |Real.log ε| ^ (ofLex p.1).2 := rfl

/-- `hadamardInvSmallScale` is an ordered infinite asymptotic scale on `ℝ` along `𝓝[>] 0`. -/
theorem isInfiniteAsymptoticScale_hadamardInvSmallScale :
    IsInfiniteAsymptoticScale (𝓝[>] (0 : ℝ)) hadamardInvSmallScale := by
  refine (isInfiniteAsymptoticScale_hadamardScale.comp_tendsto tendsto_inv_nhdsGT_zero).congr
    fun p ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hlog : Real.log ε < 0 := Real.log_neg hε.1 hε.2
  rw [hadamardScale_apply, hadamardInvSmallScale_apply, ← Real.rpow_neg_eq_inv_rpow,
    Real.log_inv, abs_of_neg hlog]

end ConcreteInfiniteScales

section RescalingPositiveRpow

/-- Shifts positive-exponent coefficients `c : Set.Ioi (0 : ℝ) →₀ E` down by `α`:
`rescalePositiveCoeffs c α γ = c (γ + α)` when `γ + α > 0`, and `0` otherwise. -/
noncomputable def rescalePositiveCoeffs {E : Type*} [AddCommMonoid E]
    (c : Set.Ioi (0 : ℝ) →₀ E) (α : ℝ) : Set.Ioi (0 : ℝ) →₀ E := by
  classical
  refine Finsupp.onFinset
    (c.support.image fun β : Set.Ioi (0 : ℝ) ↦
      if h : 0 < (β : ℝ) - α then (⟨(β : ℝ) - α, h⟩ : Set.Ioi (0 : ℝ)) else ⟨1, zero_lt_one⟩)
    (fun (γ : Set.Ioi (0 : ℝ)) ↦ if h : 0 < (γ : ℝ) + α then c ⟨(γ : ℝ) + α, h⟩ else 0)
    fun γ hγ ↦ ?_
  split_ifs at hγ with hpos
  · refine Finset.mem_image.mpr ⟨⟨(γ : ℝ) + α, hpos⟩, Finsupp.mem_support_iff.mpr hγ, ?_⟩
    have hsub : 0 < ((⟨(γ : ℝ) + α, hpos⟩ : Set.Ioi (0 : ℝ)) : ℝ) - α := by
      simp only [add_sub_cancel_right]
      exact Set.mem_Ioi.mp γ.2
    rw [dite_eq_left hsub]
    exact Subtype.ext (by simp)
  · exact absurd rfl hγ

@[simp]
lemma rescalePositiveCoeffs_apply_of_pos {E : Type*} [AddCommMonoid E]
    (c : Set.Ioi (0 : ℝ) →₀ E) {α : ℝ} {γ : Set.Ioi (0 : ℝ)} (h : 0 < (γ : ℝ) + α) :
    rescalePositiveCoeffs c α γ = c ⟨(γ : ℝ) + α, h⟩ := by
  classical
  simp [rescalePositiveCoeffs, h]

lemma rescalePositiveCoeffs_apply_of_nonneg {E : Type*} [AddCommMonoid E]
    (c : Set.Ioi (0 : ℝ) →₀ E) {α : ℝ} (hα : 0 ≤ α) (γ : Set.Ioi (0 : ℝ)) :
    rescalePositiveCoeffs c α γ = c ⟨(γ : ℝ) + α, add_pos_of_pos_of_nonneg γ.2 hα⟩ :=
  rescalePositiveCoeffs_apply_of_pos c _

@[simp]
lemma rescalePositiveCoeffs_apply_of_nonpos {E : Type*} [AddCommMonoid E]
    (c : Set.Ioi (0 : ℝ) →₀ E) {α : ℝ} {γ : Set.Ioi (0 : ℝ)} (h : (γ : ℝ) + α ≤ 0) :
    rescalePositiveCoeffs c α γ = 0 := by
  classical
  simp [rescalePositiveCoeffs, not_lt.mpr h]

@[simp]
lemma rescalePositiveCoeffs_zero {E : Type*} [AddCommMonoid E] (α : ℝ) :
    rescalePositiveCoeffs (0 : Set.Ioi (0 : ℝ) →₀ E) α = 0 := by
  ext γ; by_cases h : 0 < (γ : ℝ) + α <;> simp [h, not_lt.mp]

lemma rescalePositiveCoeffs_add {E : Type*} [AddCommMonoid E]
    (c₁ c₂ : Set.Ioi (0 : ℝ) →₀ E) (α : ℝ) :
    rescalePositiveCoeffs (c₁ + c₂) α =
      rescalePositiveCoeffs c₁ α + rescalePositiveCoeffs c₂ α := by
  ext γ; by_cases h : 0 < (γ : ℝ) + α <;> simp [h, not_lt.mp]

lemma rescalePositiveCoeffs_smul {K E : Type*} [Semiring K] [AddCommMonoid E] [Module K E]
    (a : K) (c : Set.Ioi (0 : ℝ) →₀ E) (α : ℝ) :
    rescalePositiveCoeffs (a • c) α = a • rescalePositiveCoeffs c α := by
  ext γ; by_cases h : 0 < (γ : ℝ) + α <;> simp [h, not_lt.mp]

private lemma finitePartComb_rpow_rescalePositiveCoeffs {α₀ E : Type*} [AddCommGroup E]
    [Module ℝ E] {φ : α₀ → ℝ} {c : Set.Ioi (0 : ℝ) →₀ E} {α : ℝ} (hα : 0 ≤ α)
    {x : α₀} (hx : 0 < φ x) :
    finitePartComb (fun (i : Set.Ioi (0 : ℝ)) y ↦ (φ y) ^ (i : ℝ))
        (rescalePositiveCoeffs c α) x =
      (φ x) ^ (-α) •
        ∑ β ∈ c.support.filter (fun β : Set.Ioi (0 : ℝ) ↦ α < (β : ℝ)), (φ x) ^ (β : ℝ) • c β := by
  classical
  rw [finitePartComb_sum_support, Finset.smul_sum]
  refine Finset.sum_bij
    (fun (γ : Set.Ioi (0 : ℝ)) _ ↦
      (⟨(γ : ℝ) + α, Set.mem_Ioi.mpr (add_pos_of_pos_of_nonneg γ.2 hα)⟩ : Set.Ioi (0 : ℝ)))
    (fun γ hγ ↦ ?_) (fun _ _ _ _ heq ↦ Subtype.ext (by linarith [congrArg Subtype.val heq]))
    (fun β hβ ↦ ?_) (fun γ _ ↦ ?_)
  · simp only [Finset.mem_filter, Finsupp.mem_support_iff,
      rescalePositiveCoeffs_apply_of_nonneg c hα] at hγ ⊢
    exact ⟨hγ, by linarith [Set.mem_Ioi.mp γ.2]⟩
  · simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hβ
    refine ⟨⟨(β : ℝ) - α, Set.mem_Ioi.mpr (sub_pos.mpr hβ.2)⟩, ?_, Subtype.ext (by simp)⟩
    rw [Finsupp.mem_support_iff, rescalePositiveCoeffs_apply_of_nonneg c hα]
    convert hβ.1 using 2
    exact Subtype.ext (by simp)
  · rw [rescalePositiveCoeffs_apply_of_nonneg c hα, smul_smul, ← Real.rpow_add hx]
    congr 2; ring

/-- Rescaling a positive-power finite-part decomposition by `(φ x) ^ (-α)` (`α > 0`) shifts the
singular exponents down by `α` and produces `c ⟨α, hα⟩` as the new finite-part limit. -/
theorem HasFinitePartDecomp.rescale_rpow {α₀ E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter α₀} {φ : α₀ → ℝ} (hφ : Tendsto φ l atTop)
    {f : α₀ → E} {c : Set.Ioi (0 : ℝ) →₀ E} {c₀ : E}
    (h : HasFinitePartDecomp l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) f c c₀)
    {α : ℝ} (hα : 0 < α) :
    HasFinitePartDecomp l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ))
      (fun x ↦ (φ x) ^ (-α) • f x) (rescalePositiveCoeffs c α) (c ⟨α, hα⟩) := by
  classical
  rw [hasFinitePartDecomp_iff, isLittleO_one_iff] at h ⊢
  have hpow_zero : Tendsto (fun x ↦ (φ x) ^ (-α)) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp hφ
  have hrem : Tendsto (fun x ↦ (φ x) ^ (-α) •
      (f x - (finitePartComb (fun (i : Set.Ioi (0 : ℝ)) y ↦ (φ y) ^ (i : ℝ)) c x + c₀)))
      l (𝓝 0) := by simpa only [zero_smul] using hpow_zero.smul h
  have hc₀_lim : Tendsto (fun x ↦ (φ x) ^ (-α) • c₀) l (𝓝 0) := by
    simpa only [zero_smul] using hpow_zero.smul_const c₀
  have hlow : Tendsto (fun x ↦ ∑ β ∈ c.support.filter (fun (β : Set.Ioi (0 : ℝ)) ↦ (β : ℝ) < α),
      (φ x) ^ ((β : ℝ) - α) • c β) l (𝓝 0) := by
    have hsum : ∀ s : Finset (Set.Ioi (0 : ℝ)), (∀ β ∈ s, (β : ℝ) < α) →
        Tendsto (fun x ↦ ∑ β ∈ s, (φ x) ^ ((β : ℝ) - α) • c β) l (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simpa using tendsto_const_nhds
      | insert β s hβ ih =>
        intro hs
        have hsub : Tendsto (fun x ↦ (φ x) ^ ((β : ℝ) - α)) l (𝓝 0) := by
          simpa only [Function.comp_def, neg_sub] using
            (tendsto_rpow_neg_atTop (sub_pos.mpr (hs β (Finset.mem_insert_self _ _)))).comp hφ
        have hterm : Tendsto (fun x ↦ (φ x) ^ ((β : ℝ) - α) • c β) l (𝓝 0) := by
          simpa only [zero_smul] using hsub.smul_const (c β)
        simpa only [Finset.sum_insert hβ, zero_add] using
          hterm.add (ih fun γ hγ ↦ hs γ (Finset.mem_insert_of_mem hγ))
    exact hsum _ fun _ hβ ↦ (Finset.mem_filter.mp hβ).2
  have hsum_zero : Tendsto (fun x ↦ (φ x) ^ (-α) •
      (f x - (finitePartComb (fun (i : Set.Ioi (0 : ℝ)) y ↦ (φ y) ^ (i : ℝ)) c x + c₀)) +
      (φ x) ^ (-α) • c₀ +
      ∑ β ∈ c.support.filter (fun (β : Set.Ioi (0 : ℝ)) ↦ (β : ℝ) < α),
        (φ x) ^ ((β : ℝ) - α) • c β) l (𝓝 0) := by
    simpa only [add_zero] using (hrem.add hc₀_lim).add hlow
  refine hsum_zero.congr' ?_
  filter_upwards [hφ.eventually_gt_atTop 0] with x hx
  let sgt := c.support.filter (fun β : Set.Ioi (0 : ℝ) ↦ α < (β : ℝ))
  let sle := c.support.filter (fun β : Set.Ioi (0 : ℝ) ↦ ¬ α < (β : ℝ))
  let seq := sle.filter (fun β : Set.Ioi (0 : ℝ) ↦ (β : ℝ) = α)
  let slt := c.support.filter (fun β : Set.Ioi (0 : ℝ) ↦ (β : ℝ) < α)
  have hfilt_lt : sle.filter (fun β : Set.Ioi (0 : ℝ) ↦ ¬ (β : ℝ) = α) = slt := by
    ext β; simp only [sle, slt, Finset.mem_filter, not_lt]
    exact ⟨fun ⟨⟨hm, hle⟩, hne⟩ ↦ ⟨hm, lt_of_le_of_ne hle hne⟩,
      fun ⟨hm, hlt⟩ ↦ ⟨⟨hm, hlt.le⟩, hlt.ne⟩⟩
  have hcomb : finitePartComb (fun (i : Set.Ioi (0 : ℝ)) y ↦ (φ y) ^ (i : ℝ)) c x =
      (∑ β ∈ sgt, (φ x) ^ (β : ℝ) • c β) +
      ((∑ β ∈ seq, (φ x) ^ (β : ℝ) • c β) + ∑ β ∈ slt, (φ x) ^ (β : ℝ) • c β) := by
    rw [finitePartComb_sum_support, ← Finset.sum_filter_add_sum_filter_not c.support
      (fun β : Set.Ioi (0 : ℝ) ↦ α < (β : ℝ)), ← hfilt_lt,
      ← Finset.sum_filter_add_sum_filter_not sle (fun β : Set.Ioi (0 : ℝ) ↦ (β : ℝ) = α)]
  have heq_term : (φ x) ^ (-α) • ∑ β ∈ seq, (φ x) ^ (β : ℝ) • c β = c ⟨α, hα⟩ := by
    rw [Finset.smul_sum, Finset.sum_eq_single ⟨α, hα⟩]
    · rw [smul_smul, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_smul]
    · exact fun β hβ hne ↦ absurd (Subtype.ext (Finset.mem_filter.mp hβ).2) hne
    · intro hnot
      have hnot_mem : ⟨α, hα⟩ ∉ c.support := fun hm ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm, not_lt.mpr le_rfl⟩, rfl⟩)
      rw [Finsupp.notMem_support_iff.mp hnot_mem, smul_zero, smul_zero]
  have hlow_smul : (φ x) ^ (-α) • ∑ β ∈ slt, (φ x) ^ (β : ℝ) • c β =
      ∑ β ∈ slt, (φ x) ^ ((β : ℝ) - α) • c β := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_smul, ← Real.rpow_add hx, neg_add_eq_sub]
  rw [finitePartComb_rpow_rescalePositiveCoeffs hα.le hx]
  calc (φ x) ^ (-α) • (f x -
        (finitePartComb (fun (i : Set.Ioi (0 : ℝ)) y ↦ (φ y) ^ (i : ℝ)) c x + c₀)) +
        (φ x) ^ (-α) • c₀ + ∑ β ∈ slt, (φ x) ^ ((β : ℝ) - α) • c β
      = (φ x) ^ (-α) • f x -
          (φ x) ^ (-α) • finitePartComb (fun (i : Set.Ioi (0 : ℝ)) y ↦ (φ y) ^ (i : ℝ)) c x +
          ∑ β ∈ slt, (φ x) ^ ((β : ℝ) - α) • c β := by rw [smul_sub, smul_add]; abel
    _ = (φ x) ^ (-α) • f x - ((φ x) ^ (-α) • ∑ β ∈ sgt, (φ x) ^ (β : ℝ) • c β + c ⟨α, hα⟩) := by
        rw [hcomb, smul_add, smul_add, heq_term, hlow_smul]; abel

/-- Rescaling by `(φ x) ^ (-α)` extracts the `α`-th singular coefficient `c ⟨α, hα⟩` as a
`HasFinitePartLimit` along the positive-power scale `φ ^ i`. -/
theorem HasFinitePartDecomp.hasFinitePartLimit_rescale_rpow {α₀ E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter α₀} {φ : α₀ → ℝ}
    (hφ : Tendsto φ l atTop) {f : α₀ → E} {c : Set.Ioi (0 : ℝ) →₀ E} {c₀ : E}
    (h : HasFinitePartDecomp l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) f c c₀)
    {α : ℝ} (hα : 0 < α) :
    HasFinitePartLimit l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ))
      (fun x ↦ (φ x) ^ (-α) • f x) (c ⟨α, hα⟩) := (h.rescale_rpow hφ hα).hasFinitePartLimit

/-- On a nontrivial filter `l`, rescaling by `(φ x) ^ (-α)` turns `fpLimit` into the `α`-th
singular coefficient `c ⟨α, hα⟩`. -/
theorem HasFinitePartDecomp.fpLimit_rescale_rpow {α₀ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter α₀} [l.NeBot] {φ : α₀ → ℝ} (hφ : Tendsto φ l atTop)
    {f : α₀ → E} {c : Set.Ioi (0 : ℝ) →₀ E} {c₀ : E}
    (h : HasFinitePartDecomp l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) f c c₀)
    {α : ℝ} (hα : 0 < α) :
    fpLimit l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) (fun x ↦ (φ x) ^ (-α) • f x) =
      c ⟨α, hα⟩ := (h.rescale_rpow hφ hα).fpLimit_eq (isInfiniteAsymptoticScale_rpow_comp hφ)

/-- Rescaling identity for `AdmitsFinitePart`: `fpLimit` of `(φ x) ^ (-α) • f x` equals
`fpCoeffs ... f ⟨α, hα⟩`. -/
theorem AdmitsFinitePart.fpLimit_rescale_rpow {α₀ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter α₀} [l.NeBot] {φ : α₀ → ℝ} (hφ : Tendsto φ l atTop)
    {f : α₀ → E} (h : AdmitsFinitePart l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) f)
    {α : ℝ} (hα : 0 < α) :
    fpLimit l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) (fun x ↦ (φ x) ^ (-α) • f x) =
      fpCoeffs l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) f ⟨α, hα⟩ :=
  h.hasFinitePartDecomp.fpLimit_rescale_rpow hφ hα

end RescalingPositiveRpow

section LogarithmicGrowth

/-- Leading positive exponent of `c : Set.Ioi (0 : ℝ) →₀ E`, equal to the maximum element of
`c.support` when `c ≠ 0` and `0` when `c = 0`. -/
noncomputable def leadingExponent {E : Type*} [Zero E] (c : Set.Ioi (0 : ℝ) →₀ E) : ℝ := by
  classical
  exact if h : c.support.Nonempty then (c.support.max' h : ℝ) else 0

lemma leadingExponent_eq_of_support_nonempty {E : Type*} [Zero E] {c : Set.Ioi (0 : ℝ) →₀ E}
    (h : c.support.Nonempty) : leadingExponent c = (c.support.max' h : ℝ) := by
  classical
  rw [leadingExponent, dite_eq_left h]

lemma leadingExponent_eq_zero_of_not_nonempty {E : Type*} [Zero E] {c : Set.Ioi (0 : ℝ) →₀ E}
    (h : ¬ c.support.Nonempty) : leadingExponent c = 0 := by
  classical
  rw [leadingExponent, dite_eq_right h]

@[simp]
lemma leadingExponent_zero {E : Type*} [Zero E] :
    leadingExponent (0 : Set.Ioi (0 : ℝ) →₀ E) = 0 :=
  leadingExponent_eq_zero_of_not_nonempty (by simp)

lemma leadingExponent_nonneg {E : Type*} [Zero E] (c : Set.Ioi (0 : ℝ) →₀ E) :
    0 ≤ leadingExponent c := by
  by_cases h : c.support.Nonempty
  · rw [leadingExponent_eq_of_support_nonempty h]; exact (c.support.max' h).2.le
  · rw [leadingExponent_eq_zero_of_not_nonempty h]

lemma leadingExponent_eq_zero_iff {E : Type*} [Zero E] {c : Set.Ioi (0 : ℝ) →₀ E} :
    leadingExponent c = 0 ↔ c = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ leadingExponent_zero⟩
  by_contra hne
  have hsup : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  rw [leadingExponent_eq_of_support_nonempty hsup] at h0
  exact (c.support.max' hsup).2.ne' h0

lemma leadingExponent_pos_iff {E : Type*} [Zero E] {c : Set.Ioi (0 : ℝ) →₀ E} :
    0 < leadingExponent c ↔ c ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ hc ↦ hne (leadingExponent_eq_zero_iff.mpr hc).symm,
    fun hne ↦ ⟨leadingExponent_nonneg c, Ne.symm (mt leadingExponent_eq_zero_iff.mp hne)⟩⟩

lemma le_leadingExponent_of_mem_support {E : Type*} [Zero E] {c : Set.Ioi (0 : ℝ) →₀ E}
    {i : Set.Ioi (0 : ℝ)} (hi : i ∈ c.support) : (i : ℝ) ≤ leadingExponent c := by
  rw [leadingExponent_eq_of_support_nonempty ⟨i, hi⟩]
  exact Finset.le_max' c.support i hi

lemma leadingExponent_single_of_ne_zero {E : Type*} [Zero E] (i : Set.Ioi (0 : ℝ)) {v : E}
    (hv : v ≠ 0) : leadingExponent (Finsupp.single i v) = i := by
  have hsup : (Finsupp.single i v).support = {i} := Finsupp.support_single _ hv
  have hne : (Finsupp.single i v).support.Nonempty := by simp [hsup]
  rw [leadingExponent_eq_of_support_nonempty hne]; simp [hsup]

lemma leadingExponent_add_le_max {E : Type*} [AddMonoid E] (c₁ c₂ : Set.Ioi (0 : ℝ) →₀ E) :
    leadingExponent (c₁ + c₂) ≤ max (leadingExponent c₁) (leadingExponent c₂) := by
  classical
  by_cases h : (c₁ + c₂).support.Nonempty
  · rw [leadingExponent_eq_of_support_nonempty h]
    rcases Finset.mem_union.mp (Finsupp.support_add (Finset.max'_mem _ h)) with h1 | h2
    · exact (le_leadingExponent_of_mem_support h1).trans (le_max_left _ _)
    · exact (le_leadingExponent_of_mem_support h2).trans (le_max_right _ _)
  · rw [leadingExponent_eq_zero_of_not_nonempty h]
    exact le_max_of_le_left (leadingExponent_nonneg c₁)

lemma leadingExponent_smul {K E : Type*} [Semiring K] [AddCommMonoid E] [Module K E]
    [NoZeroSMulDivisors K E] {a : K} (ha : a ≠ 0) (c : Set.Ioi (0 : ℝ) →₀ E) :
    leadingExponent (a • c) = leadingExponent c := by
  have hsup : (a • c).support = c.support := by
    ext i
    simp only [Finsupp.mem_support_iff, Finsupp.smul_apply]
    exact ⟨fun h h0 ↦ h (by rw [h0, smul_zero]),
      fun hi h0 ↦ (eq_zero_or_eq_zero_of_smul_eq_zero h0).elim ha hi⟩
  by_cases h : c.support.Nonempty
  · have h' : (a • c).support.Nonempty := hsup ▸ h
    rw [leadingExponent_eq_of_support_nonempty h, leadingExponent_eq_of_support_nonempty h']
    congr 1; simp [hsup]
  · have h' : ¬ (a • c).support.Nonempty := hsup ▸ h
    rw [leadingExponent_eq_zero_of_not_nonempty h', leadingExponent_eq_zero_of_not_nonempty h]

/-- Pure-limit vanishing of normalized logarithmic growth: if `φ → +∞` and `‖z x‖` is eventually
bounded above along `l`, then `Real.log (‖z x‖ + 1) / Real.log (φ x) → 0`. -/
theorem tendsto_log_norm_add_one_div_log_of_isBoundedUnder {α E : Type*}
    [SeminormedAddCommGroup E] {l : Filter α} {φ : α → ℝ} (hφ : Tendsto φ l atTop) {z : α → E}
    (hz : IsBoundedUnder (· ≤ ·) l fun x ↦ ‖z x‖) :
    Tendsto (fun x ↦ Real.log (‖z x‖ + 1) / Real.log (φ x)) l (𝓝 0) := by
  by_cases hl : l = ⊥
  · simp [hl]
  · have : l.NeBot := ⟨hl⟩
    obtain ⟨M, hM⟩ := hz
    rw [Filter.eventually_map] at hM
    have hM0 : 0 ≤ M := by
      obtain ⟨x, hx⟩ := hM.exists
      exact (norm_nonneg (z x)).trans hx
    have hconst : Tendsto (fun x ↦ Real.log (M + 1) / Real.log (φ x)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hφ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst ?_ ?_
    · filter_upwards [hφ.eventually_gt_atTop 1] with x hx
      exact div_nonneg (Real.log_nonneg (by linarith [norm_nonneg (z x)])) (Real.log_pos hx).le
    · filter_upwards [hφ.eventually_gt_atTop 1, hM] with x hx hzx
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by linarith)) (Real.log_pos hx).le

/-- Pure-limit vanishing of normalized logarithmic growth: if `φ → +∞` and `z x → L` along `l`,
then `Real.log (‖z x‖ + 1) / Real.log (φ x) → 0`. -/
theorem tendsto_log_norm_add_one_div_log_of_tendsto {α E : Type*} [SeminormedAddCommGroup E]
    {l : Filter α} {φ : α → ℝ} (hφ : Tendsto φ l atTop) {z : α → E} {L : E}
    (hz : Tendsto z l (𝓝 L)) :
    Tendsto (fun x ↦ Real.log (‖z x‖ + 1) / Real.log (φ x)) l (𝓝 0) :=
  tendsto_log_norm_add_one_div_log_of_isBoundedUnder hφ hz.norm.isBoundedUnder_le

/-- Logarithmic growth rate formula for positive-power finite-part decompositions: if `φ → +∞`
along `l` and `f` admits `HasFinitePartDecomp l (fun i x ↦ (φ x) ^ (i : ℝ)) f c c₀`, then
`Real.log (‖f x‖ + 1) / Real.log (φ x) → leadingExponent c`. -/
theorem HasFinitePartDecomp.tendsto_log_norm_add_one_div_log_rpow {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter α} {φ : α → ℝ}
    (hφ : Tendsto φ l atTop) {f : α → E} {c : Set.Ioi (0 : ℝ) →₀ E} {c₀ : E}
    (h : HasFinitePartDecomp l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) f c c₀) :
    Tendsto (fun x ↦ Real.log (‖f x‖ + 1) / Real.log (φ x)) l (𝓝 (leadingExponent c)) := by
  by_cases hc : c = 0
  · subst hc; rw [leadingExponent_zero]
    exact tendsto_log_norm_add_one_div_log_of_tendsto hφ (hasFinitePartDecomp_zero_iff.mp h)
  · have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc
    let i₀ : Set.Ioi (0 : ℝ) := c.support.max' hne
    have hlead : leadingExponent c = (i₀ : ℝ) := leadingExponent_eq_of_support_nonempty hne
    have hnorm_pos : 0 < ‖c i₀‖ :=
      norm_pos_iff.mpr (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne))
    have hlim := h.tendsto_inv_smul_of_forall_le (i := i₀) (isInfiniteAsymptoticScale_rpow_comp hφ)
      fun j hj ↦ Finset.le_max' c.support j hj
    have hnorm : Tendsto (fun x ↦ ‖f x‖ / (φ x) ^ (i₀ : ℝ)) l (𝓝 ‖c i₀‖) := by
      refine hlim.norm.congr' ((hφ.eventually_gt_atTop 0).mono fun x hx ↦ ?_)
      have hp_pos : 0 < (φ x) ^ (i₀ : ℝ) := Real.rpow_pos_of_pos hx _
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hp_pos.le, inv_mul_eq_div]
    have hpow_top : Tendsto (fun x ↦ (φ x) ^ (i₀ : ℝ)) l atTop :=
      (tendsto_rpow_atTop i₀.2).comp hφ
    have hu : Tendsto (fun x ↦ ‖f x‖ / (φ x) ^ (i₀ : ℝ) + ((φ x) ^ (i₀ : ℝ))⁻¹) l (𝓝 ‖c i₀‖) := by
      simpa only [add_zero, Pi.inv_apply] using hnorm.add hpow_top.inv_tendsto_atTop
    have hlog_u : Tendsto (fun x ↦ Real.log (‖f x‖ / (φ x) ^ (i₀ : ℝ) + ((φ x) ^ (i₀ : ℝ))⁻¹)) l
        (𝓝 (Real.log ‖c i₀‖)) := (Real.continuousAt_log hnorm_pos.ne').tendsto.comp hu
    have hlog_top : Tendsto (fun x ↦ Real.log (φ x)) l atTop := Real.tendsto_log_atTop.comp hφ
    have hsum : Tendsto (fun x ↦ (i₀ : ℝ) +
        Real.log (‖f x‖ / (φ x) ^ (i₀ : ℝ) + ((φ x) ^ (i₀ : ℝ))⁻¹) / Real.log (φ x)) l
        (𝓝 (leadingExponent c)) := by
      simpa only [hlead, add_zero] using tendsto_const_nhds.add (hlog_u.div_atTop hlog_top)
    refine hsum.congr' ?_
    filter_upwards [hφ.eventually_gt_atTop 1, hu.eventually (lt_mem_nhds hnorm_pos)] with x hx1 hux
    have hx0 : 0 < φ x := zero_lt_one.trans hx1
    have hp_pos : 0 < (φ x) ^ (i₀ : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hlog_ne : Real.log (φ x) ≠ 0 := (Real.log_pos hx1).ne'
    have hmul : ‖f x‖ + 1 =
        (φ x) ^ (i₀ : ℝ) * (‖f x‖ / (φ x) ^ (i₀ : ℝ) + ((φ x) ^ (i₀ : ℝ))⁻¹) := by
      field_simp [hp_pos.ne']
    rw [hmul, Real.log_mul hp_pos.ne' hux.ne', Real.log_rpow hx0]
    field_simp [hlog_ne]

/-- Logarithmic growth rate formula for `AdmitsFinitePart` along the positive-power scale `φ ^ i`.
-/
theorem AdmitsFinitePart.tendsto_log_norm_add_one_div_log_rpow {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter α} {φ : α → ℝ}
    (hφ : Tendsto φ l atTop) {f : α → E}
    (h : AdmitsFinitePart l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) f) :
    Tendsto (fun x ↦ Real.log (‖f x‖ + 1) / Real.log (φ x)) l
      (𝓝 (leadingExponent (fpCoeffs l (fun (i : Set.Ioi (0 : ℝ)) x ↦ (φ x) ^ (i : ℝ)) f))) :=
  h.hasFinitePartDecomp.tendsto_log_norm_add_one_div_log_rpow hφ

end LogarithmicGrowth

section Witnesses

private lemma hasFinitePartDecomp_rpow_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E) :
    HasFinitePartDecomp atTop rpowScale (fun x : ℝ ↦ x • v + (2 : ℝ) • v + x⁻¹ • v)
      (Finsupp.single ⟨1, zero_lt_one⟩ v) ((2 : ℝ) • v) := by
  rw [hasFinitePartDecomp_iff, isLittleO_one_iff]
  have h0 : Tendsto (fun x : ℝ ↦ x⁻¹ • v) atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [finitePartComb_single, rpowScale_apply, Real.rpow_one]; abel

/-- Non-vacuity witness for `IsInfiniteAsymptoticScale` on `Set.Ioi (0 : ℝ)` at `atTop`. -/
theorem exists_isInfiniteAsymptoticScale_rpow_atTop :
    ∃ B : Set.Ioi (0 : ℝ) → ℝ → ℝ, IsInfiniteAsymptoticScale atTop B :=
  ⟨rpowScale, isInfiniteAsymptoticScale_rpowScale_atTop⟩

/-- Non-tautology witness for `IsInfiniteAsymptoticScale` on `Set.Ioi (0 : ℝ)` at `atTop`. -/
theorem exists_not_isInfiniteAsymptoticScale_rpow_atTop :
    ∃ B : Set.Ioi (0 : ℝ) → ℝ → ℝ, ¬ IsInfiniteAsymptoticScale atTop B :=
  ⟨fun _ _ ↦ 1, not_isInfiniteAsymptoticScale_const_one atTop ⟨1, zero_lt_one⟩⟩

/-- Non-vacuity witness for `IsInfiniteAsymptoticScale` on `Set.Ioi (0 : ℝ)` along `𝓝[>] 0`. -/
theorem exists_isInfiniteAsymptoticScale_invSmall_nhdsGT_zero :
    ∃ B : Set.Ioi (0 : ℝ) → ℝ → ℝ, IsInfiniteAsymptoticScale (𝓝[>] (0 : ℝ)) B :=
  ⟨invSmallScale, isInfiniteAsymptoticScale_invSmallScale⟩

/-- Non-tautology witness for `IsInfiniteAsymptoticScale` on `Set.Ioi (0 : ℝ)` along `𝓝[>] 0`. -/
theorem exists_not_isInfiniteAsymptoticScale_invSmall_nhdsGT_zero :
    ∃ B : Set.Ioi (0 : ℝ) → ℝ → ℝ, ¬ IsInfiniteAsymptoticScale (𝓝[>] (0 : ℝ)) B :=
  ⟨fun _ _ ↦ 1, not_isInfiniteAsymptoticScale_const_one (𝓝[>] 0) ⟨1, zero_lt_one⟩⟩

/-- Non-vacuity witness for `IsInfiniteAsymptoticScale` on `HadamardExponent` along `𝓝[>] 0`. -/
theorem exists_isInfiniteAsymptoticScale_hadamard_nhdsGT_zero :
    ∃ B : HadamardExponent → ℝ → ℝ, IsInfiniteAsymptoticScale (𝓝[>] (0 : ℝ)) B :=
  ⟨hadamardInvSmallScale, isInfiniteAsymptoticScale_hadamardInvSmallScale⟩

/-- Non-tautology witness for `IsInfiniteAsymptoticScale` on `HadamardExponent` along `𝓝[>] 0`. -/
theorem exists_not_isInfiniteAsymptoticScale_hadamard_nhdsGT_zero :
    ∃ B : HadamardExponent → ℝ → ℝ, ¬ IsInfiniteAsymptoticScale (𝓝[>] (0 : ℝ)) B :=
  ⟨fun _ _ ↦ 1, not_isInfiniteAsymptoticScale_const_one (𝓝[>] 0)
    ⟨toLex (1, 0), Or.inl zero_lt_one⟩⟩

/-- Non-vacuity witness for `HasFinitePartLimit` on any nontrivial normed space `E`. -/
theorem exists_hasFinitePartLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ (f : ℝ → E) (Y : E), HasFinitePartLimit atTop rpowScale f Y := by
  obtain ⟨v, _⟩ := exists_ne (0 : E)
  exact ⟨_, _, (hasFinitePartDecomp_rpow_witness v).hasFinitePartLimit⟩

/-- Non-tautology witness for `HasFinitePartLimit` on any nontrivial normed space `E`. -/
theorem exists_not_hasFinitePartLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ (f : ℝ → E) (Y : E), ¬ HasFinitePartLimit atTop rpowScale f Y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x : ℝ ↦ x • v + (2 : ℝ) • v + x⁻¹ • v, 0, fun h ↦ ?_⟩
  have heq := h.unique isInfiniteAsymptoticScale_rpowScale_atTop
    (hasFinitePartDecomp_rpow_witness v).hasFinitePartLimit
  exact hv ((smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp heq.symm)

/-- Non-vacuity witness for `AdmitsFinitePart` on any nontrivial normed space `E`. -/
theorem exists_admitsFinitePart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ f : ℝ → E, AdmitsFinitePart atTop rpowScale f := by
  obtain ⟨v, _⟩ := exists_ne (0 : E)
  exact ⟨_, (hasFinitePartDecomp_rpow_witness v).admitsFinitePart⟩

/-- Non-tautology witness for `AdmitsFinitePart` on any nontrivial normed space `E`:
`x ↦ Real.exp x • v` (`v ≠ 0`) admits no finite-part limit along `rpowScale`. -/
theorem exists_not_admitsFinitePart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ f : ℝ → E, ¬ AdmitsFinitePart atTop rpowScale f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x : ℝ ↦ Real.exp x • v, fun ⟨Y, c, h⟩ ↦ ?_⟩
  let i : Set.Ioi (0 : ℝ) :=
    ⟨leadingExponent c + 1, Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos (leadingExponent_nonneg c)
      zero_lt_one)⟩
  have hle : ∀ j ∈ c.support, j ≤ i := fun j hj ↦
    (le_leadingExponent_of_mem_support hj).trans (by change _ ≤ leadingExponent c + 1; linarith)
  have hci : c i = 0 := by
    by_contra hne
    have hlt := le_leadingExponent_of_mem_support (Finsupp.mem_support_iff.mpr hne)
    change leadingExponent c + 1 ≤ leadingExponent c at hlt; linarith
  have hlim := (h.tendsto_inv_smul_of_forall_le isInfiniteAsymptoticScale_rpowScale_atTop hle).norm
  rw [hci, norm_zero] at hlim
  have htop : Tendsto (fun x : ℝ ↦ ‖(rpowScale i x)⁻¹ • (Real.exp x • v)‖) atTop atTop := by
    refine ((tendsto_exp_div_rpow_atTop (i : ℝ)).atTop_mul_const (norm_pos_iff.mpr hv)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hp : 0 < x ^ (i : ℝ) := Real.rpow_pos_of_pos hx _
    rw [rpowScale_apply, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg (Real.exp_pos x).le, inv_mul_eq_div, div_mul_eq_mul_div]
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 hlim

end Witnesses

end Asymptotics
