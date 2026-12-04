/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Ordinal.HyperlogPrime

/-!
# Initial Functions, Hyperlogarithm Families, and Limit Stabilization

This module characterizes the transfinite hyperlogarithm hierarchy `Ordinal.hyperlog`
($\langle \ell^\xi \rangle_{\xi \in \mathrm{On}}$) via initial ordinal functions
(`PaperLib.SetTheory.Ordinal.IsInitialFunction`) and hyperlogarithm families
(`PaperLib.SetTheory.Ordinal.IsHyperlogFamily`), proves stagewise pointwise maximality and
uniqueness at additively indecomposable indices $\omega^\gamma$, constructs
`PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily` refuting naive global maximality at the
composite index $\omega + 1$, evaluates the hyperlogarithm sequence of
$\varepsilon_{\omega \cdot 3} + \varepsilon_{\omega \cdot 2}$, and establishes limit stabilization
and interval drop bounds below additively indecomposable limit ordinals $\omega^\beta$
($\beta > 0$), all unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.SetTheory.Ordinal.IsInitialFunction`: predicate for an ordinal function mapping every
  initial segment $[0, \alpha)$ to a downward-closed subset of $\mathrm{On}$.
* `PaperLib.SetTheory.Ordinal.IsHyperlogFamily`: predicate for a family
  $\langle L^\xi \rangle_{\xi \in \mathrm{On}}$ of initial functions satisfying $L^0 = \mathrm{id}$,
  $L^1 = \ell$, and $L^{\xi + \zeta} = L^\zeta \circ L^\xi$.
* `PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily`: explicit hyperlogarithm family
  exceeding `Ordinal.hyperlog` at index $\omega + 1$ and argument $e^\omega(\omega + 1)$.

## Main results

* `PaperLib.SetTheory.Ordinal.isInitialFunction_iff_forall_lt`,
  `PaperLib.SetTheory.Ordinal.IsInitialFunction.le_self`,
  `PaperLib.SetTheory.Ordinal.IsInitialFunction.comp`,
  `PaperLib.SetTheory.Ordinal.IsInitialFunction.min_const`,
  `PaperLib.SetTheory.Ordinal.isInitialFunction_hyperlog`: elementwise characterization,
  deflationary bound $f(\alpha) \le \alpha$, and closure properties of initial functions.
* `PaperLib.SetTheory.Ordinal.le_hyperlog_omega0_opow_of_isInitialFunction`,
  `PaperLib.SetTheory.Ordinal.le_hyperlog_omega0_opow_of_isHyperlogFamily`,
  `PaperLib.SetTheory.Ordinal.eq_hyperlog_of_isHyperlogFamily`: stagewise pointwise maximality
  and uniqueness of `Ordinal.hyperlog` at additively indecomposable stages $\omega^\gamma$.
* `PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily_isHyperlogFamily`,
  `PaperLib.SetTheory.Ordinal.hyperlog_lt_counterexampleHyperlogFamily`: verification that
  `PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily` is a hyperlogarithm family strictly
  exceeding `Ordinal.hyperlog` at $(\omega + 1, e^\omega(\omega + 1))$.
* `PaperLib.SetTheory.Ordinal.iterate_hyperlog`,
  `PaperLib.SetTheory.Ordinal.exists_lt_forall_hyperlog_eq_hyperexp_omega0_opow`: finite-iteration
  index multiplication $(\ell^\zeta)^{[n]}(\alpha) = \ell^{\zeta \cdot n}\alpha$ and
  stabilization of $\ell^\vartheta \xi$ to $e^{\omega^\beta}\ell^{\alpha + \omega^\beta}\xi$ below
  $\alpha + \omega^\beta$ ($\beta > 0$).
* `PaperLib.SetTheory.Ordinal.exists_lt_hyperlog_le_hyperexp_of_lt`,
  `PaperLib.SetTheory.Ordinal.exists_lt_hyperlog_le_hyperexp_of_mem_Ioo`,
  `PaperLib.SetTheory.Ordinal.not_exists_lt_one_hyperlog_le_hyperexp_one`: interval drop bounds for
  hyperlogarithms on $(e^{\omega^\beta}\gamma, e^{\omega^\beta}(\gamma + 1))$ when $\beta > 0$,
  together with the $\beta = 0$ sharpness counterexample.

## References

* [L. W. Miller, *Normal functions and constructive ordinal notations*][Miller_1976] (1976), The
  Journal of Symbolic Logic 41(2), 439--459, Sections 1--2, doi:10.2307/2272243.
* T. Jech, *Set Theory* (2003), Springer Monographs in Mathematics, Chapter 2 (Ordinal Numbers),
  ISBN 978-3-540-44085-7.

## Tags

set theory, ordinals, hyperlogarithm, hyperexponential, initial function, Veblen hierarchy
-/

public section

universe u

namespace PaperLib.SetTheory.Ordinal

open _root_.Ordinal

/-! ### Initial Functions and Hyperlogarithm Families -/

/-- An ordinal function $f$ is an *initial function* if for every ordinal $\alpha$, the image of
the initial segment $[0, \alpha)$ under $f$ is a downward-closed subset of the ordinals. -/
def IsInitialFunction (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) : Prop :=
  ∀ α, IsLowerSet (f '' Set.Iio α)

/-- Unfolding characterization of `PaperLib.SetTheory.Ordinal.IsInitialFunction`. -/
theorem isInitialFunction_iff (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    IsInitialFunction f ↔ ∀ α, IsLowerSet (f '' Set.Iio α) :=
  Iff.rfl

/-- If $f$ is an initial function and $\beta < f(\alpha)$, there exists $\gamma < \alpha$ such that
$f(\gamma) = \beta$. -/
theorem IsInitialFunction.exists_lt_of_lt {f : _root_.Ordinal.{u} → _root_.Ordinal.{u}}
    (hf : IsInitialFunction f) {α β : _root_.Ordinal.{u}} (h : β < f α) :
    ∃ γ < α, f γ = β := by
  have hmem : f α ∈ f '' Set.Iio (α + 1) := ⟨α, lt_add_one α, rfl⟩
  obtain ⟨γ, hγ, hγ_eq⟩ := hf (α + 1) h.le hmem
  refine ⟨γ, (Order.lt_add_one_iff.1 hγ).lt_of_ne ?_, hγ_eq⟩
  rintro rfl
  exact h.ne hγ_eq.symm

/-- Every initial function maps $0$ to $0$: $f(0) = 0$. -/
theorem IsInitialFunction.map_zero {f : _root_.Ordinal.{u} → _root_.Ordinal.{u}}
    (hf : IsInitialFunction f) :
    f 0 = 0 := by
  by_contra hne
  obtain ⟨γ, hγ, -⟩ := hf.exists_lt_of_lt (pos_iff_ne_zero.2 hne)
  exact not_lt_zero hγ

/-- Elementwise characterization of initial functions: $f$ maps every initial segment $[0, \alpha)$
to a downward-closed subset if and only if for all $\alpha$ and $\beta < f(\alpha)$, there exists
$\gamma < \alpha$ with $f(\gamma) = \beta$. -/
theorem isInitialFunction_iff_forall_lt (f : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    IsInitialFunction f ↔ ∀ α β, β < f α → ∃ γ < α, f γ = β := by
  refine ⟨fun hf _ _ h ↦ hf.exists_lt_of_lt h, fun h α a b hab ↦ ?_⟩
  rintro ⟨γ, hγ, rfl⟩
  rcases hab.lt_or_eq with hlt | rfl
  · obtain ⟨δ, hδ, rfl⟩ := h γ b hlt
    exact ⟨δ, lt_trans hδ hγ, rfl⟩
  · exact ⟨γ, hγ, rfl⟩

/-- Every initial function is deflationary: $f(\alpha) \le \alpha$. -/
theorem IsInitialFunction.le_self {f : _root_.Ordinal.{u} → _root_.Ordinal.{u}}
    (hf : IsInitialFunction f) (α : _root_.Ordinal.{u}) : f α ≤ α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    refine le_of_forall_lt fun β hβ ↦ ?_
    obtain ⟨γ, hγ, rfl⟩ := hf.exists_lt_of_lt hβ
    exact (ih γ hγ).trans_lt hγ

/-- The composition of two initial functions is an initial function. -/
theorem IsInitialFunction.comp {f g : _root_.Ordinal.{u} → _root_.Ordinal.{u}}
    (hf : IsInitialFunction f) (hg : IsInitialFunction g) :
    IsInitialFunction (f ∘ g) := by
  rw [isInitialFunction_iff_forall_lt]
  intro α β hβ
  obtain ⟨δ, hδ, rfl⟩ := hf.exists_lt_of_lt hβ
  obtain ⟨γ, hγ, rfl⟩ := hg.exists_lt_of_lt hδ
  exact ⟨γ, hγ, rfl⟩

/-- Truncating an initial function $f$ from above at a constant $c$ via
$\alpha \mapsto \min(f(\alpha), c)$ yields an initial function. -/
theorem IsInitialFunction.min_const {f : _root_.Ordinal.{u} → _root_.Ordinal.{u}}
    (hf : IsInitialFunction f) (c : _root_.Ordinal.{u}) :
    IsInitialFunction (fun α ↦ min (f α) c) := by
  rw [isInitialFunction_iff_forall_lt]
  intro α β hβ
  obtain ⟨γ, hγ, rfl⟩ := hf.exists_lt_of_lt (lt_of_lt_of_le hβ (min_le_left _ _))
  exact ⟨γ, hγ, min_eq_left (lt_of_lt_of_le hβ (min_le_right _ _)).le⟩

/-- The constant-zero function $\alpha \mapsto 0$ is an initial function. -/
@[simp]
theorem isInitialFunction_const_zero :
    IsInitialFunction (fun _ : _root_.Ordinal.{u} ↦ (0 : _root_.Ordinal.{u})) := by
  rw [isInitialFunction_iff_forall_lt]
  intro _ _ hβ
  exact (not_lt_zero hβ).elim

/-- Every hyperlogarithm $\ell^\xi$ is an initial function. -/
@[simp]
theorem isInitialFunction_hyperlog (ξ : _root_.Ordinal.{u}) :
    IsInitialFunction (hyperlog ξ) := by
  rw [isInitialFunction_iff_forall_lt]
  intro α β hβ
  exact ⟨hyperexp ξ β, hyperexp_lt_of_lt_hyperlog hβ, hyperlog_hyperexp_self ξ β⟩

/-- The end-logarithm $\ell = \ell^1$ is an initial function. -/
@[simp]
theorem isInitialFunction_endLog : IsInitialFunction endLog.{u} := by
  rw [← funext hyperlog_one]
  exact isInitialFunction_hyperlog 1

/-- Existential witness that `PaperLib.SetTheory.Ordinal.IsInitialFunction` is satisfiable. -/
theorem exists_isInitialFunction :
    ∃ f : _root_.Ordinal.{u} → _root_.Ordinal.{u}, IsInitialFunction f :=
  ⟨endLog, isInitialFunction_endLog⟩

/-- Witness that `PaperLib.SetTheory.Ordinal.IsInitialFunction` is non-tautological:
`Order.succ` is not an initial function. -/
theorem not_isInitialFunction_succ :
    ¬ IsInitialFunction (Order.succ : _root_.Ordinal.{u} → _root_.Ordinal.{u}) :=
  fun h ↦ (Order.lt_succ 0).ne' h.map_zero

/-- Existential witness that `PaperLib.SetTheory.Ordinal.IsInitialFunction` is non-tautological. -/
theorem exists_not_isInitialFunction :
    ∃ f : _root_.Ordinal.{u} → _root_.Ordinal.{u}, ¬ IsInitialFunction f :=
  ⟨Order.succ, not_isInitialFunction_succ⟩

/-- A family of ordinal functions $\langle L^\xi \rangle_{\xi \in \mathrm{On}}$ is a
*hyperlogarithm family* if:
1. $L^0$ is the identity function;
2. $L^1 = \ell$ is the end-logarithm `Ordinal.endLog`;
3. $L^{\xi + \zeta} = L^\zeta \circ L^\xi$ for all $\xi, \zeta$; and
4. each $L^\xi$ is an initial function. -/
def IsHyperlogFamily (L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}) : Prop :=
  (∀ α, L 0 α = α) ∧
  (∀ α, L 1 α = endLog α) ∧
  (∀ ξ ζ α, L (ξ + ζ) α = L ζ (L ξ α)) ∧
  (∀ ξ, IsInitialFunction (L ξ))

/-- Unfolding characterization of `PaperLib.SetTheory.Ordinal.IsHyperlogFamily`. -/
theorem isHyperlogFamily_iff (L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}) :
    IsHyperlogFamily L ↔
      (∀ α, L 0 α = α) ∧
      (∀ α, L 1 α = endLog α) ∧
      (∀ ξ ζ α, L (ξ + ζ) α = L ζ (L ξ α)) ∧
      (∀ ξ, IsInitialFunction (L ξ)) :=
  Iff.rfl

/-- For any hyperlogarithm family $L$, $L^0$ is the identity function. -/
theorem IsHyperlogFamily.zero_left
    {L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}}
    (hL : IsHyperlogFamily L) (α : _root_.Ordinal.{u}) :
    L 0 α = α :=
  hL.1 α

/-- For any hyperlogarithm family $L$, $L^1$ equals `Ordinal.endLog`. -/
theorem IsHyperlogFamily.one_left
    {L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}}
    (hL : IsHyperlogFamily L) (α : _root_.Ordinal.{u}) :
    L 1 α = endLog α :=
  hL.2.1 α

/-- Any hyperlogarithm family $L$ satisfies $L^{\xi + \zeta}\alpha = L^\zeta(L^\xi\alpha)$. -/
theorem IsHyperlogFamily.add_left
    {L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}}
    (hL : IsHyperlogFamily L) (ξ ζ α : _root_.Ordinal.{u}) :
    L (ξ + ζ) α = L ζ (L ξ α) :=
  hL.2.2.1 ξ ζ α

/-- Every member $L^\xi$ of a hyperlogarithm family is an initial function. -/
theorem IsHyperlogFamily.isInitialFunction
    {L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}}
    (hL : IsHyperlogFamily L) (ξ : _root_.Ordinal.{u}) :
    IsInitialFunction (L ξ) :=
  hL.2.2.2 ξ

/-- The canonical hyperlogarithm family `Ordinal.hyperlog` satisfies
`PaperLib.SetTheory.Ordinal.IsHyperlogFamily`. -/
@[simp]
theorem hyperlog_isHyperlogFamily : IsHyperlogFamily hyperlog.{u} :=
  ⟨hyperlog_zero, hyperlog_one, hyperlog_add, isInitialFunction_hyperlog⟩

/-- Existential witness that `PaperLib.SetTheory.Ordinal.IsHyperlogFamily` is satisfiable. -/
theorem exists_isHyperlogFamily :
    ∃ L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}, IsHyperlogFamily L :=
  ⟨hyperlog, hyperlog_isHyperlogFamily⟩

/-- Witness that `PaperLib.SetTheory.Ordinal.IsHyperlogFamily` is non-tautological: the
constant-zero family is not a hyperlogarithm family. -/
theorem not_isHyperlogFamily_const_zero :
    ¬ IsHyperlogFamily (fun _ _ : _root_.Ordinal.{u} ↦ (0 : _root_.Ordinal.{u})) := by
  rintro ⟨h0, -⟩
  exact one_ne_zero (h0 1).symm

/-- Existential witness that `PaperLib.SetTheory.Ordinal.IsHyperlogFamily` is non-tautological. -/
theorem exists_not_isHyperlogFamily :
    ∃ L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}, ¬ IsHyperlogFamily L :=
  ⟨fun _ _ ↦ 0, not_isHyperlogFamily_const_zero⟩

/-! ### Stagewise Maximality, Uniqueness, and Counterexample Family -/

private lemma veblenWith_baseHyperexp_le_of_isInitialFunction {γ : _root_.Ordinal.{u}}
    (hγ : 0 < γ) {g : _root_.Ordinal.{u} → _root_.Ordinal.{u}} (hg : IsInitialFunction g)
    (hinv : ∀ δ < γ, ∀ α, g (hyperlog (ω ^ δ) α) = g α) :
    ∀ β x, β ≤ g x → veblenWith baseHyperexp γ β ≤ x := by
  intro β
  induction β using limitRecOn with
  | zero =>
    intro x _
    simp
  | add_one β ih =>
    intro x hx
    rw [Order.add_one_le_iff] at hx
    rw [veblenWith_of_ne_zero _ hγ.ne', derivFamily_add_one, ← veblenWith_of_ne_zero _ hγ.ne']
    refine nfpFamily_le fun l ↦ ?_
    induction l generalizing x with
    | nil =>
      obtain ⟨y, hyx, hgy⟩ := hg.exists_lt_of_lt hx
      exact Order.add_one_le_iff.2 ((ih y hgy.ge).trans_lt hyx)
    | cons δ l ihl =>
      have hx' : β < g (hyperlog (ω ^ δ.1) x) := (hinv δ.1 δ.2 x).symm ▸ hx
      have hfold := ihl (hyperlog (ω ^ δ.1) x) hx'
      simpa [hyperexp_omega0_opow] using hyperexp_le_of_le_hyperlog hfold
  | limit β hβ ih =>
    intro x hx
    rw [veblenWith_of_ne_zero _ hγ.ne', derivFamily_limit _ hβ]
    refine _root_.Ordinal.iSup_le fun δ ↦ ?_
    rw [← veblenWith_of_ne_zero _ hγ.ne']
    exact ih δ.1 δ.2 x (δ.2.le.trans hx)

/-- Stagewise pointwise maximality of the indecomposable hyperlogarithm $\ell^{\omega^\gamma}$:
for any $\gamma > 0$, any initial function $g$ invariant under $\ell^{\omega^\delta}$ for all
$\delta < \gamma$ satisfies $g(\alpha) \le \ell^{\omega^\gamma} \alpha$. -/
theorem le_hyperlog_omega0_opow_of_isInitialFunction {γ : _root_.Ordinal.{u}} (hγ : 0 < γ)
    {g : _root_.Ordinal.{u} → _root_.Ordinal.{u}} (hg : IsInitialFunction g)
    (hinv : ∀ δ < γ, ∀ α, g (hyperlog (ω ^ δ) α) = g α) (α : _root_.Ordinal.{u}) :
    g α ≤ hyperlog (ω ^ γ) α := by
  -- Step 1: Lower bound `veblenWith baseHyperexp γ (g α)` via invariance on finite folds.
  have hveb := veblenWith_baseHyperexp_le_of_isInitialFunction hγ hg hinv
  rw [hyperlog_omega0_opow]
  have hinv' : ∀ δ : Set.Iio γ, ∀ x, g (hyperlogPrime δ.1 x) = g x := by
    intro δ x
    simpa [hyperlog_omega0_opow] using hinv δ.1 δ.2 x
  have hfold_g : ∀ l : List (Set.Iio γ),
      g (List.foldr (fun δ : Set.Iio γ ↦ hyperlogPrime δ.1) α l) = g α := by
    intro l
    induction l with
    | nil => rfl
    | cons δ l ihl => rw [List.foldr_cons, hinv' δ, ihl]
  -- Step 2: Evaluate `hveb` at the stabilized ordinal attaining `hyperlogStabilize`.
  obtain ⟨l, hl⟩ := exists_foldr_eq_hyperlogStabilize γ (fun δ ↦ hyperlogPrime δ.1) α
  have hgs : g (hyperlogStabilize γ (fun δ ↦ hyperlogPrime δ.1) α) = g α := by
    rw [← hl, hfold_g l]
  have hle : veblenWith baseHyperexp γ (g α) ≤ veblenWith baseHyperexp γ (hyperlogPrime γ α) := by
    rw [veblenWith_baseHyperexp_hyperlogPrime hγ.ne']
    exact hveb (g α) _ hgs.symm.le
  exact (veblenWith_le_veblenWith_iff_right isNormal_baseHyperexp).1 hle

/-- Stagewise pointwise maximality of $\ell^{\omega^\gamma}$ among all hyperlogarithm families:
if $L$ satisfies `PaperLib.SetTheory.Ordinal.IsHyperlogFamily` and agrees with `Ordinal.hyperlog`
at lower additively indecomposable powers $\omega^\delta$ ($\delta < \gamma$), then
$L^{\omega^\gamma} \alpha \le \ell^{\omega^\gamma} \alpha$ for all $\alpha$. -/
theorem le_hyperlog_omega0_opow_of_isHyperlogFamily
    {L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}} (hL : IsHyperlogFamily L)
    {γ : _root_.Ordinal.{u}} (hlow : ∀ δ < γ, ∀ α, L (ω ^ δ) α = hyperlog (ω ^ δ) α)
    (α : _root_.Ordinal.{u}) :
    L (ω ^ γ) α ≤ hyperlog (ω ^ γ) α := by
  obtain rfl | hγ := eq_zero_or_pos γ
  · rw [opow_zero, hL.one_left, hyperlog_one]
  · refine le_hyperlog_omega0_opow_of_isInitialFunction hγ (hL.isInitialFunction (ω ^ γ))
      (fun δ hδ x ↦ ?_) α
    have habs : ω ^ δ + ω ^ γ = ω ^ γ := by
      refine add_of_omega0_opow_le ?_ le_rfl
      simpa [log_opow one_lt_omega0] using (isNormal_opow one_lt_omega0).strictMono hδ
    rw [← hlow δ hδ x, ← hL.add_left, habs]

/-- Any hyperlogarithm family $L$ that agrees with `Ordinal.hyperlog` at all additively
indecomposable stages $\omega^\gamma$ coincides with `Ordinal.hyperlog` everywhere. -/
theorem eq_hyperlog_of_isHyperlogFamily_of_omega0_opow
    {L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}} (hL : IsHyperlogFamily L)
    (hopow : ∀ γ α : _root_.Ordinal.{u}, L (ω ^ γ) α = hyperlog (ω ^ γ) α)
    (ξ α : _root_.Ordinal.{u}) :
    L ξ α = hyperlog ξ α := by
  induction ξ using WellFoundedLT.induction generalizing α with
  | ind ξ ih =>
    obtain rfl | hξ := eq_or_ne ξ 0
    · rw [hL.zero_left, hyperlog_zero]
    · have hdecomp : ω ^ log ω ξ + (ξ - ω ^ log ω ξ) = ξ :=
        _root_.Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hξ)
      conv_lhs => rw [← hdecomp, hL.add_left]
      conv_rhs => rw [← hdecomp, hyperlog_add]
      rw [hopow (log ω ξ) α, ih (ξ - ω ^ log ω ξ) (sub_omega0_opow_log_lt hξ)]

/-- Uniqueness of `Ordinal.hyperlog` as the stagewise maximal hyperlogarithm family: any family $L$
satisfying `PaperLib.SetTheory.Ordinal.IsHyperlogFamily` such that
$\ell^{\omega^\gamma} \alpha \le L^{\omega^\gamma} \alpha$ at all additively indecomposable stages
$\omega^\gamma$ equals `Ordinal.hyperlog` everywhere. -/
theorem eq_hyperlog_of_isHyperlogFamily
    {L : _root_.Ordinal.{u} → _root_.Ordinal.{u} → _root_.Ordinal.{u}} (hL : IsHyperlogFamily L)
    (hmax : ∀ γ α : _root_.Ordinal.{u}, hyperlog (ω ^ γ) α ≤ L (ω ^ γ) α)
    (ξ α : _root_.Ordinal.{u}) :
    L ξ α = hyperlog ξ α := by
  refine eq_hyperlog_of_isHyperlogFamily_of_omega0_opow hL (fun γ ↦ ?_) ξ α
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro β
    exact le_antisymm (le_hyperlog_omega0_opow_of_isHyperlogFamily hL ih β) (hmax γ β)

/-- For every ordinal $\beta \le \omega$, $\ell^\omega \beta = 0$. -/
theorem hyperlog_omega0_eq_zero_of_le_omega0 {β : _root_.Ordinal.{u}} (hβ : β ≤ ω) :
    hyperlog ω β = 0 := by
  have hω : (ω : _root_.Ordinal.{u}) < hyperexp ω 1 := by
    simpa [hyperexp_omega0_one] using omega0_lt_epsilon 0
  exact Order.lt_one_iff.1 (hyperlog_lt_of_lt_hyperexp (hβ.trans_lt hω))

/-- Counterexample hyperlogarithm family showing that global pointwise maximality across all
indices $\xi$ (as opposed to stagewise maximality at additively indecomposable indices
$\omega^\gamma$) fails at $\xi = \omega + 1$ because $\ell$ is not monotone:
$L_{\mathrm{ce}}^\xi \alpha = \ell^\xi \alpha$ for $\xi < \omega$,
$L_{\mathrm{ce}}^\xi \alpha = \ell^{\xi - \omega}(\min(\ell^\omega \alpha, \omega))$ for
$\omega \le \xi < \omega + \omega$, and $L_{\mathrm{ce}}^\xi \alpha = 0$ for
$\xi \ge \omega + \omega$. -/
noncomputable def counterexampleHyperlogFamily (ξ α : _root_.Ordinal.{u}) : _root_.Ordinal.{u} :=
  if ξ < ω then hyperlog ξ α
  else if ξ < ω + ω then hyperlog (ξ - ω) (min (hyperlog ω α) ω)
  else 0

/-- Unfolding identity for `PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily`. -/
theorem counterexampleHyperlogFamily_def (ξ α : _root_.Ordinal.{u}) :
    counterexampleHyperlogFamily ξ α =
      if ξ < ω then hyperlog ξ α
      else if ξ < ω + ω then hyperlog (ξ - ω) (min (hyperlog ω α) ω)
      else 0 := by
  rw [counterexampleHyperlogFamily]

/-- Below $\omega$, `PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily ξ` agrees with
`Ordinal.hyperlog ξ`. -/
@[simp, grind =]
theorem counterexampleHyperlogFamily_of_lt_omega0 {ξ : _root_.Ordinal.{u}} (hξ : ξ < ω)
    (α : _root_.Ordinal.{u}) :
    counterexampleHyperlogFamily ξ α = hyperlog ξ α :=
  ite_eq_left hξ

/-- On the half-open interval $[\omega, \omega + \omega)$,
`PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily ξ` applies $\ell^{\xi - \omega}$ to
$\min(\ell^\omega \alpha, \omega)$. -/
@[simp, grind =]
theorem counterexampleHyperlogFamily_of_ge_of_lt {ξ : _root_.Ordinal.{u}} (h₁ : ω ≤ ξ)
    (h₂ : ξ < ω + ω) (α : _root_.Ordinal.{u}) :
    counterexampleHyperlogFamily ξ α = hyperlog (ξ - ω) (min (hyperlog ω α) ω) := by
  rw [counterexampleHyperlogFamily_def, ite_eq_right h₁.not_gt, ite_eq_left h₂]

/-- From $\omega + \omega$ onward, `PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily ξ`
vanishes identically. -/
@[simp, grind =]
theorem counterexampleHyperlogFamily_of_omega0_add_omega0_le {ξ : _root_.Ordinal.{u}}
    (h : ω + ω ≤ ξ) (α : _root_.Ordinal.{u}) :
    counterexampleHyperlogFamily ξ α = 0 := by
  rw [counterexampleHyperlogFamily_def,
    ite_eq_right ((le_self_add : ω ≤ ω + ω).trans h).not_gt, ite_eq_right h.not_gt]

/-- For every ordinal $\xi$, `PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily ξ` is an
initial function. -/
@[simp]
theorem isInitialFunction_counterexampleHyperlogFamily (ξ : _root_.Ordinal.{u}) :
    IsInitialFunction (counterexampleHyperlogFamily ξ) := by
  by_cases h1 : ξ < ω
  · have heq : counterexampleHyperlogFamily ξ = hyperlog ξ := by
      ext α
      exact counterexampleHyperlogFamily_of_lt_omega0 h1 α
    rw [heq]
    exact isInitialFunction_hyperlog ξ
  · have h1' : ω ≤ ξ := le_of_not_gt h1
    by_cases h2 : ξ < ω + ω
    · have heq : counterexampleHyperlogFamily ξ =
          hyperlog (ξ - ω) ∘ fun α ↦ min (hyperlog ω α) ω := by
        ext α
        exact counterexampleHyperlogFamily_of_ge_of_lt h1' h2 α
      rw [heq]
      exact (isInitialFunction_hyperlog (ξ - ω)).comp ((isInitialFunction_hyperlog ω).min_const ω)
    · have h2' : ω + ω ≤ ξ := le_of_not_gt h2
      have heq : counterexampleHyperlogFamily ξ = fun _ ↦ 0 := by
        ext α
        exact counterexampleHyperlogFamily_of_omega0_add_omega0_le h2' α
      rw [heq]
      exact isInitialFunction_const_zero

private lemma counterexampleHyperlogFamily_add_of_lt_omega0 {ξ : _root_.Ordinal.{u}}
    (hξ : ξ < ω) (ζ α : _root_.Ordinal.{u}) :
    counterexampleHyperlogFamily (ξ + ζ) α =
      counterexampleHyperlogFamily ζ (counterexampleHyperlogFamily ξ α) := by
  rw [counterexampleHyperlogFamily_of_lt_omega0 hξ]
  by_cases hζ1 : ζ < ω
  · have hsum : ξ + ζ < ω := by
      simpa using isPrincipal_add_omega0_opow 1 (by simpa using hξ) (by simpa using hζ1)
    rw [counterexampleHyperlogFamily_of_lt_omega0 hsum,
      counterexampleHyperlogFamily_of_lt_omega0 hζ1, hyperlog_add]
  · have hωζ : ω ≤ ζ := le_of_not_gt hζ1
    have hξ_ω : ξ + ω = ω := by
      simpa only [opow_one] using add_of_omega0_opow_le (b := 1) (by rwa [opow_one]) le_rfl
    have hsum_eq : ξ + ζ = ζ := by
      conv_lhs =>
        rw [← _root_.Ordinal.add_sub_cancel_of_le hωζ, ← add_assoc, hξ_ω,
          _root_.Ordinal.add_sub_cancel_of_le hωζ]
    have hlog_eq : hyperlog ω (hyperlog ξ α) = hyperlog ω α := by
      rw [← hyperlog_add, hξ_ω]
    rw [hsum_eq]
    by_cases hζ2 : ζ < ω + ω
    · rw [counterexampleHyperlogFamily_of_ge_of_lt hωζ hζ2,
        counterexampleHyperlogFamily_of_ge_of_lt hωζ hζ2, hlog_eq]
    · have hζ2' : ω + ω ≤ ζ := le_of_not_gt hζ2
      rw [counterexampleHyperlogFamily_of_omega0_add_omega0_le hζ2',
        counterexampleHyperlogFamily_of_omega0_add_omega0_le hζ2']

private lemma counterexampleHyperlogFamily_add_of_ge_of_lt {ξ : _root_.Ordinal.{u}}
    (hωξ : ω ≤ ξ) (hξ2 : ξ < ω + ω) (ζ α : _root_.Ordinal.{u}) :
    counterexampleHyperlogFamily (ξ + ζ) α =
      counterexampleHyperlogFamily ζ (counterexampleHyperlogFamily ξ α) := by
  rw [counterexampleHyperlogFamily_of_ge_of_lt hωξ hξ2]
  by_cases hζ1 : ζ < ω
  · have hsub_lt : ξ - ω < ω := by
      have hlt : ω + (ξ - ω) < ω + ω := by
        rwa [_root_.Ordinal.add_sub_cancel_of_le hωξ]
      exact (add_lt_add_iff_left ω).1 hlt
    have hsub_ζ : (ξ - ω) + ζ < ω := by
      simpa using isPrincipal_add_omega0_opow 1 (by simpa using hsub_lt) (by simpa using hζ1)
    have hsum_eq : ξ + ζ = ω + ((ξ - ω) + ζ) := by
      rw [← add_assoc, _root_.Ordinal.add_sub_cancel_of_le hωξ]
    have hsum_ge : ω ≤ ξ + ζ := hωξ.trans le_self_add
    have hsum_lt2 : ξ + ζ < ω + ω := by
      rw [hsum_eq]
      exact (add_lt_add_iff_left ω).2 hsub_ζ
    have hsum_sub : (ξ + ζ) - ω = (ξ - ω) + ζ := by
      rw [hsum_eq, _root_.Ordinal.add_sub_cancel]
    rw [counterexampleHyperlogFamily_of_ge_of_lt hsum_ge hsum_lt2, hsum_sub,
      counterexampleHyperlogFamily_of_lt_omega0 hζ1, hyperlog_add]
  · have hωζ : ω ≤ ζ := le_of_not_gt hζ1
    have hsum_ge : ω + ω ≤ ξ + ζ := add_le_add hωξ hωζ
    set β := hyperlog (ξ - ω) (min (hyperlog ω α) ω)
    have hβ : β ≤ ω := (hyperlog_le_self _ _).trans (min_le_right _ _)
    have hlogβ : hyperlog ω β = 0 := hyperlog_omega0_eq_zero_of_le_omega0 hβ
    rw [counterexampleHyperlogFamily_of_omega0_add_omega0_le hsum_ge]
    by_cases hζ2 : ζ < ω + ω
    · simp [counterexampleHyperlogFamily_of_ge_of_lt hωζ hζ2, hlogβ]
    · rw [counterexampleHyperlogFamily_of_omega0_add_omega0_le (le_of_not_gt hζ2)]

/-- The family `PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily` satisfies
`PaperLib.SetTheory.Ordinal.IsHyperlogFamily`. -/
@[simp]
theorem counterexampleHyperlogFamily_isHyperlogFamily :
    IsHyperlogFamily counterexampleHyperlogFamily.{u} := by
  refine ⟨fun α ↦ ?_, fun α ↦ ?_, fun ξ ζ α ↦ ?_, isInitialFunction_counterexampleHyperlogFamily⟩
  · simp
  · simp
  · by_cases hξ1 : ξ < ω
    · exact counterexampleHyperlogFamily_add_of_lt_omega0 hξ1 ζ α
    · have hωξ : ω ≤ ξ := le_of_not_gt hξ1
      by_cases hξ2 : ξ < ω + ω
      · exact counterexampleHyperlogFamily_add_of_ge_of_lt hωξ hξ2 ζ α
      · have hξ2' : ω + ω ≤ ξ := le_of_not_gt hξ2
        have hsum_ge : ω + ω ≤ ξ + ζ := hξ2'.trans le_self_add
        rw [counterexampleHyperlogFamily_of_omega0_add_omega0_le hξ2',
          (isInitialFunction_counterexampleHyperlogFamily ζ).map_zero,
          counterexampleHyperlogFamily_of_omega0_add_omega0_le hsum_ge]

/-- At $\xi = \omega + 1$ and $\alpha = e^\omega(\omega + 1)$, the canonical hyperlogarithm gives
$\ell^{\omega + 1}(e^\omega(\omega + 1)) = \ell(\omega + 1) = 0$, whereas
`PaperLib.SetTheory.Ordinal.counterexampleHyperlogFamily` gives
$L_{\mathrm{ce}}^{\omega + 1}(e^\omega(\omega + 1)) = \ell(\min(\omega + 1, \omega)) =
\ell(\omega) = 1$, refuting global pointwise maximality across all indices $\xi$. -/
theorem hyperlog_lt_counterexampleHyperlogFamily :
    hyperlog (ω + 1) (hyperexp ω ((ω : _root_.Ordinal.{u}) + 1)) <
      counterexampleHyperlogFamily (ω + 1) (hyperexp ω ((ω : _root_.Ordinal.{u}) + 1)) := by
  have h1 : (ω : _root_.Ordinal.{u}) ≤ ω + 1 := le_self_add
  have h2 : (ω : _root_.Ordinal.{u}) + 1 < ω + ω := (add_lt_add_iff_left ω).2 one_lt_omega0
  have hmin : min ((ω : _root_.Ordinal.{u}) + 1) ω = ω := min_eq_right le_self_add
  have hL : counterexampleHyperlogFamily (ω + 1) (hyperexp ω ((ω : _root_.Ordinal.{u}) + 1)) = 1 :=
    by
      rw [counterexampleHyperlogFamily_of_ge_of_lt h1 h2, _root_.Ordinal.add_sub_cancel,
        hyperlog_hyperexp_self, hmin, hyperlog_one]
      simpa using endLog_omega0_opow (1 : _root_.Ordinal.{u})
  have hhyp : hyperlog (ω + 1) (hyperexp ω ((ω : _root_.Ordinal.{u}) + 1)) = 0 := by
    rw [hyperlog_add, hyperlog_hyperexp_self, hyperlog_one]
    simpa using endLog_add_omega0_opow (ω : _root_.Ordinal.{u}) 0
  rw [hhyp, hL]
  exact zero_lt_one

/-! ### Explicit Hyperlogarithm Sequence Evaluation -/

/-- The sum $e^\omega(\omega \cdot 3) + e^\omega(\omega \cdot 2)$ coincides with
$\varepsilon_{\omega \cdot 3} + \varepsilon_{\omega \cdot 2}$. -/
theorem hyperexp_omega0_mul_three_add_mul_two_eq_epsilon :
    hyperexp (ω : _root_.Ordinal.{u}) (ω * 3) + hyperexp ω (ω * 2) =
      ε_ (ω * 3) + ε_ (ω * 2) := by
  have h3 : (ω : _root_.Ordinal.{u}) ≤ ω * 3 :=
    le_mul_of_one_le_right' (by exact_mod_cast Nat.succ_pos 2)
  have h2 : (ω : _root_.Ordinal.{u}) ≤ ω * 2 :=
    le_mul_of_one_le_right' one_le_two
  rw [hyperexp_omega0_of_omega0_le h3, hyperexp_omega0_of_omega0_le h2]

/-- For $\gamma = e^\omega (\omega \cdot 3) + e^\omega (\omega \cdot 2)$, we have
$\ell^0 \gamma = \gamma$. -/
theorem hyperlog_zero_hyperexp_omega0_mul_three_add_mul_two :
    hyperlog 0 (hyperexp (ω : _root_.Ordinal.{u}) (ω * 3) + hyperexp ω (ω * 2)) =
      hyperexp ω (ω * 3) + hyperexp ω (ω * 2) :=
  hyperlog_zero _

/-- For $\gamma = \varepsilon_{\omega \cdot 3} + \varepsilon_{\omega \cdot 2}$, we have
$\ell^0 \gamma = \varepsilon_{\omega \cdot 3} + \varepsilon_{\omega \cdot 2}$. -/
theorem hyperlog_zero_epsilon_omega0_mul_three_add_mul_two :
    hyperlog 0 (ε_ ((ω : _root_.Ordinal.{u}) * 3) + ε_ (ω * 2)) =
      ε_ (ω * 3) + ε_ (ω * 2) :=
  hyperlog_zero _

/-- For every natural number $n > 0$ and
$\gamma = e^\omega (\omega \cdot 3) + e^\omega (\omega \cdot 2)$, we have
$\ell^n \gamma = e^\omega (\omega \cdot 2)$. -/
theorem hyperlog_natCast_hyperexp_omega0_mul_three_add_mul_two {n : ℕ} (hn : 0 < n) :
    hyperlog n (hyperexp (ω : _root_.Ordinal.{u}) (ω * 3) + hyperexp ω (ω * 2)) =
      hyperexp ω (ω * 2) := by
  have heq : hyperexp (ω : _root_.Ordinal.{u}) (ω * 2) = ω ^ hyperexp ω (ω * 2) := by
    have hne : hyperexp (ω : _root_.Ordinal.{u}) (ω * 2) ≠ 0 :=
      (hyperexp_pos_iff.2 (mul_pos omega0_pos zero_lt_two)).ne'
    calc hyperexp (ω : _root_.Ordinal.{u}) (ω * 2)
        = hyperexp (1 + ω) (ω * 2) := by rw [one_add_omega0]
      _ = baseHyperexp (hyperexp ω (ω * 2)) := by rw [hyperexp_add, hyperexp_one]
      _ = ω ^ hyperexp ω (ω * 2) := baseHyperexp_of_ne_zero hne
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, hyperlog_one]
    exact (congrArg (fun x ↦ endLog (hyperexp ω (ω * 3) + x)) heq).trans
      (endLog_add_omega0_opow (hyperexp ω (ω * 3)) (hyperexp ω (ω * 2)))
  | succ k _ ih =>
    push_cast
    rw [hyperlog_add, ih, hyperlog_one]
    exact (congrArg endLog heq).trans (endLog_omega0_opow (hyperexp ω (ω * 2)))

/-- For every natural number $n > 0$ and
$\gamma = \varepsilon_{\omega \cdot 3} + \varepsilon_{\omega \cdot 2}$, we have
$\ell^n \gamma = \varepsilon_{\omega \cdot 2}$. -/
theorem hyperlog_natCast_epsilon_omega0_mul_three_add_mul_two {n : ℕ} (hn : 0 < n) :
    hyperlog n (ε_ ((ω : _root_.Ordinal.{u}) * 3) + ε_ (ω * 2)) = ε_ (ω * 2) := by
  have h2 : (ω : _root_.Ordinal.{u}) ≤ ω * 2 := le_mul_of_one_le_right' one_le_two
  rw [← hyperexp_omega0_mul_three_add_mul_two_eq_epsilon,
    hyperlog_natCast_hyperexp_omega0_mul_three_add_mul_two hn,
    hyperexp_omega0_of_omega0_le h2]

/-- For $\gamma = e^\omega (\omega \cdot 3) + e^\omega (\omega \cdot 2)$, we have
$\ell^\omega \gamma = \omega \cdot 2$. -/
theorem hyperlog_omega0_hyperexp_omega0_mul_three_add_mul_two :
    hyperlog (ω : _root_.Ordinal.{u}) (hyperexp ω (ω * 3) + hyperexp ω (ω * 2)) = ω * 2 := by
  have h1 : hyperlog (ω : _root_.Ordinal.{u}) (hyperexp ω (ω * 3) + hyperexp ω (ω * 2)) =
      hyperlog (1 + ω) (hyperexp ω (ω * 3) + hyperexp ω (ω * 2)) := by
    rw [one_add_omega0]
  rw [h1, hyperlog_add]
  have hstep1 : hyperlog 1 (hyperexp (ω : _root_.Ordinal.{u}) (ω * 3) + hyperexp ω (ω * 2)) =
      hyperexp ω (ω * 2) := by
    simpa using hyperlog_natCast_hyperexp_omega0_mul_three_add_mul_two Nat.one_pos
  rw [hstep1, hyperlog_hyperexp_self]

/-- For $\gamma = \varepsilon_{\omega \cdot 3} + \varepsilon_{\omega \cdot 2}$, we have
$\ell^\omega \gamma = \omega \cdot 2$. -/
theorem hyperlog_omega0_epsilon_omega0_mul_three_add_mul_two :
    hyperlog (ω : _root_.Ordinal.{u}) (ε_ (ω * 3) + ε_ (ω * 2)) = ω * 2 := by
  rw [← hyperexp_omega0_mul_three_add_mul_two_eq_epsilon,
    hyperlog_omega0_hyperexp_omega0_mul_three_add_mul_two]

/-- For $\gamma = e^\omega (\omega \cdot 3) + e^\omega (\omega \cdot 2)$, we have
$\ell^{\omega + 1} \gamma = 1$. -/
theorem hyperlog_omega0_add_one_hyperexp_omega0_mul_three_add_mul_two :
    hyperlog ((ω : _root_.Ordinal.{u}) + 1) (hyperexp ω (ω * 3) + hyperexp ω (ω * 2)) = 1 := by
  rw [hyperlog_add, hyperlog_omega0_hyperexp_omega0_mul_three_add_mul_two, hyperlog_one]
  have hmul : (ω : _root_.Ordinal.{u}) * 2 = ω + ω ^ (1 : _root_.Ordinal.{u}) := by
    rw [_root_.Ordinal.mul_two, opow_one]
  exact (congrArg endLog hmul).trans (endLog_add_omega0_opow ω 1)

/-- For $\gamma = \varepsilon_{\omega \cdot 3} + \varepsilon_{\omega \cdot 2}$, we have
$\ell^{\omega + 1} \gamma = 1$. -/
theorem hyperlog_omega0_add_one_epsilon_omega0_mul_three_add_mul_two :
    hyperlog ((ω : _root_.Ordinal.{u}) + 1) (ε_ (ω * 3) + ε_ (ω * 2)) = 1 := by
  rw [← hyperexp_omega0_mul_three_add_mul_two_eq_epsilon,
    hyperlog_omega0_add_one_hyperexp_omega0_mul_three_add_mul_two]

/-- For $\gamma = e^\omega (\omega \cdot 3) + e^\omega (\omega \cdot 2)$ and every
$\zeta > \omega + 1$, we have $\ell^\zeta \gamma = 0$. -/
theorem hyperlog_of_omega0_add_one_lt_hyperexp_omega0_mul_three_add_mul_two
    {ζ : _root_.Ordinal.{u}} (hζ : ω + 1 < ζ) :
    hyperlog ζ (hyperexp ω (ω * 3) + hyperexp ω (ω * 2)) = 0 := by
  rw [← _root_.Ordinal.add_sub_cancel_of_le hζ.le, hyperlog_add,
    hyperlog_omega0_add_one_hyperexp_omega0_mul_three_add_mul_two]
  have h1 : 1 ≤ ζ - (ω + 1) :=
    Order.one_le_iff_ne_zero.mpr (mt _root_.Ordinal.sub_eq_zero_iff_le.mp hζ.not_ge)
  rw [← _root_.Ordinal.add_sub_cancel_of_le h1, hyperlog_add, hyperlog_one, endLog_one,
    hyperlog_zero_right]

/-- For $\gamma = \varepsilon_{\omega \cdot 3} + \varepsilon_{\omega \cdot 2}$ and every
$\zeta > \omega + 1$, we have $\ell^\zeta \gamma = 0$. -/
theorem hyperlog_of_omega0_add_one_lt_epsilon_omega0_mul_three_add_mul_two
    {ζ : _root_.Ordinal.{u}} (hζ : ω + 1 < ζ) :
    hyperlog ζ (ε_ (ω * 3) + ε_ (ω * 2)) = 0 := by
  rw [← hyperexp_omega0_mul_three_add_mul_two_eq_epsilon,
    hyperlog_of_omega0_add_one_lt_hyperexp_omega0_mul_three_add_mul_two hζ]

/-! ### Limit Stabilization and Interval Drop Bounds -/

/-- Iterating `Ordinal.hyperlog ζ` $n$ times equals `Ordinal.hyperlog (ζ * n)`. -/
theorem iterate_hyperlog (ζ : _root_.Ordinal.{u}) (n : ℕ) (α : _root_.Ordinal.{u}) :
    (hyperlog ζ)^[n] α = hyperlog (ζ * n) α := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← hyperlog_add]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- If $\beta > 0$ (so $\alpha + \omega^\beta$ is a limit ordinal) and $\xi$ is any ordinal, then
there exists $\mu < \alpha + \omega^\beta$ such that for all
$\vartheta \in [\mu, \alpha + \omega^\beta)$,
$\ell^\vartheta \xi = e^{\omega^\beta} \ell^{\alpha + \omega^\beta} \xi$. -/
theorem exists_lt_forall_hyperlog_eq_hyperexp_omega0_opow (α : _root_.Ordinal.{u})
    {β : _root_.Ordinal.{u}} (hβ : 0 < β) (ξ : _root_.Ordinal.{u}) :
    ∃ μ < α + ω ^ β, ∀ ϑ, μ ≤ ϑ → ϑ < α + ω ^ β →
      hyperlog ϑ ξ = hyperexp (ω ^ β) (hyperlog (α + ω ^ β) ξ) := by
  -- Step 1: Realize the stabilized value at `hyperlog α ξ` by iterating a maximal index `δ < β`.
  set f : Set.Iio β → _root_.Ordinal.{u} → _root_.Ordinal.{u} := fun x ↦ hyperlogPrime x.1
  let d : Set.Iio β := ⟨0, hβ⟩
  obtain ⟨l₀, hl₀⟩ := exists_foldr_eq_hyperlogStabilize β f (hyperlog α ξ)
  let δ : Set.Iio β := l₀.foldr max d
  have hl₀δ : ∀ η ∈ l₀, η ≤ δ := fun _ hη ↦ le_foldr_max_of_mem d hη
  have habs : ∀ η < δ, ∀ x, f δ (f η x) = f δ x :=
    fun η hη x ↦ hyperlogPrime_comp_of_lt hη x
  obtain ⟨k, hk⟩ := exists_iterate_eq_foldr f δ habs l₀ hl₀δ 0 (hyperlog α ξ)
  have hfp : (f δ)^[0 + 1] (List.foldr f (hyperlog α ξ) l₀) =
      hyperlogStabilize β f (hyperlog α ξ) := by
    simpa [hl₀] using
      hyperlogStabilize_fp β f (fun x y ↦ hyperlogPrime_le_self x.1 y) (hyperlog α ξ) δ
  have hstab : (hyperlog (ω ^ δ.1))^[k + 1] (hyperlog α ξ) =
      hyperexp (ω ^ β) (hyperlog (α + ω ^ β) ξ) := by
    have hfδ : f δ = hyperlog (ω ^ δ.1) := by
      ext x
      exact (hyperlog_omega0_opow δ.1 x).symm
    rw [← hfδ, ← hk, hfp, ← veblenWith_baseHyperexp_hyperlogPrime hβ.ne',
      ← hyperexp_omega0_opow, ← hyperlog_omega0_opow, ← hyperlog_add]
  rw [iterate_hyperlog, ← hyperlog_add] at hstab
  -- Step 2: Bound the stabilizing index `μ = α + ω ^ δ * (k + 1)` strictly below `α + ω ^ β`.
  set ζ₀ := ω ^ δ.1 * (k + 1 : ℕ)
  have hζ₀ : ζ₀ < ω ^ β := by
    calc ω ^ δ.1 * (k + 1 : ℕ)
        < ω ^ δ.1 * ω :=
          mul_lt_mul_of_pos_left (natCast_lt_omega0 (k + 1)) (opow_pos δ.1 omega0_pos)
      _ = ω ^ (δ.1 + 1) := (opow_add_one ω δ.1).symm
      _ ≤ ω ^ β := opow_le_opow_right omega0_pos (Order.add_one_le_of_lt δ.2)
  -- Step 3: Sandwich `hyperlog ϑ ξ` on `[α + ζ₀, α + ω ^ β)` via antitonicity and absorption.
  refine ⟨α + ζ₀, (add_lt_add_iff_left α).2 hζ₀, fun ϑ hμϑ hϑ ↦ ?_⟩
  apply le_antisymm
  · rw [← hstab]
    exact hyperlog_anti_left ξ hμϑ
  · apply hyperexp_le_of_le_hyperlog
    rw [← hyperlog_add]
    have hαϑ : α ≤ ϑ := le_self_add.trans hμϑ
    have hsub_lt : ϑ - α < ω ^ β := by
      have h1 : α + (ϑ - α) < α + ω ^ β := by
        rwa [_root_.Ordinal.add_sub_cancel_of_le hαϑ]
      exact (add_lt_add_iff_left α).1 h1
    have hadd_eq : ϑ + ω ^ β = α + ω ^ β := by
      conv_lhs => rw [← _root_.Ordinal.add_sub_cancel_of_le hαϑ]
      rw [add_assoc, add_of_omega0_opow_le hsub_lt le_rfl]
    rw [hadd_eq]

/-- Suppose $\beta > 0$ (so $\omega^\beta$ is an infinite additively indecomposable ordinal) and
$\vartheta < e^{\omega^\beta}(\gamma + 1)$. Then there exists $\mu < \omega^\beta$ such that
$\ell^\mu \vartheta \le e^{\omega^\beta} \gamma$. -/
theorem exists_lt_hyperlog_le_hyperexp_of_lt {β : _root_.Ordinal.{u}} (hβ : 0 < β)
    {ϑ γ : _root_.Ordinal.{u}} (h : ϑ < hyperexp (ω ^ β) (γ + 1)) :
    ∃ μ < ω ^ β, hyperlog μ ϑ ≤ hyperexp (ω ^ β) γ := by
  obtain ⟨μ, hμ, hμ_eq⟩ := exists_lt_forall_hyperlog_eq_hyperexp_omega0_opow 0 hβ ϑ
  rw [zero_add] at hμ hμ_eq
  refine ⟨μ, hμ, ?_⟩
  rw [hμ_eq μ le_rfl hμ]
  have hlt : hyperlog (ω ^ β) ϑ < γ + 1 := hyperlog_lt_of_lt_hyperexp h
  have hle : hyperlog (ω ^ β) ϑ ≤ γ := Order.lt_add_one_iff.1 hlt
  exact hyperexp_le_hyperexp_iff_right.2 hle

/-- Suppose $\beta > 0$ (so $\omega^\beta$ is an infinite additively indecomposable ordinal) and
$\vartheta \in (e^{\omega^\beta} \gamma, e^{\omega^\beta}(\gamma + 1))$. Then there exists
$\mu \in (0, \omega^\beta)$ such that $\ell^\mu \vartheta \le e^{\omega^\beta} \gamma < \vartheta$.
-/
theorem exists_lt_hyperlog_le_hyperexp_of_mem_Ioo {β : _root_.Ordinal.{u}} (hβ : 0 < β)
    {ϑ γ : _root_.Ordinal.{u}} (h₁ : hyperexp (ω ^ β) γ < ϑ)
    (h₂ : ϑ < hyperexp (ω ^ β) (γ + 1)) :
    ∃ μ, 0 < μ ∧ μ < ω ^ β ∧ hyperlog μ ϑ ≤ hyperexp (ω ^ β) γ ∧ hyperlog μ ϑ < ϑ := by
  obtain ⟨μ, hμ, hle⟩ := exists_lt_hyperlog_le_hyperexp_of_lt hβ h₂
  have hlt : hyperlog μ ϑ < ϑ := hle.trans_lt h₁
  have hμ_pos : 0 < μ := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    exact hlt.ne (hyperlog_zero ϑ)
  exact ⟨μ, hμ_pos, hμ, hle, hlt⟩

/-- At $\Lambda = \omega^0 = 1$ and $\gamma = 1$, we have $e^1 1 = \omega < \omega + 1$. -/
theorem hyperexp_one_one_lt_omega0_add_one :
    hyperexp 1 1 < (ω : _root_.Ordinal.{u}) + 1 := by
  rw [hyperexp_one, baseHyperexp_one]
  exact lt_add_one ω

/-- At $\Lambda = \omega^0 = 1$ and $\gamma = 1$, we have
$\omega + 1 < \omega^2 = e^1 (1 + 1)$. -/
theorem omega0_add_one_lt_hyperexp_one_two :
    (ω : _root_.Ordinal.{u}) + 1 < hyperexp 1 (1 + 1) := by
  rw [hyperexp_one, baseHyperexp_of_ne_zero (zero_lt_one.trans (lt_add_one 1)).ne',
    opow_add, opow_one]
  calc (ω : _root_.Ordinal.{u}) + 1
      < ω + ω := (add_lt_add_iff_left ω).2 one_lt_omega0
    _ = ω * 2 := (_root_.Ordinal.mul_two _).symm
    _ ≤ ω * ω := mul_le_mul_right (natCast_lt_omega0 2).le ω

/-- At $\Lambda = \omega^0 = 1$, $\gamma = 1$, and $\vartheta = \omega + 1 \in (e^1 1, e^1(1 + 1))$,
no $\mu < 1$ satisfies $\ell^\mu (\omega + 1) \le e^1 1$, showing that $\beta > 0$ ($\Lambda > 1$)
is required in `PaperLib.SetTheory.Ordinal.exists_lt_hyperlog_le_hyperexp_of_mem_Ioo`. -/
theorem not_exists_lt_one_hyperlog_le_hyperexp_one :
    ¬ ∃ μ < (1 : _root_.Ordinal.{u}), hyperlog μ (ω + 1) ≤ hyperexp 1 1 := by
  rintro ⟨μ, hμ, hle⟩
  rw [Order.lt_one_iff] at hμ
  subst hμ
  rw [hyperlog_zero, hyperexp_one, baseHyperexp_one] at hle
  exact (lt_add_one ω).not_ge hle

end PaperLib.SetTheory.Ordinal
