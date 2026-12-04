/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Pessimistic Bilevel Value Functions, Weak Sharp Minima, and First-Order Optimality

Reusable optimization infrastructure for constrained and unconstrained pessimistic
(strong/two-level) bilevel programs
$$\min_{w \in E_1} \varphi_{p,C}(w), \quad
  \varphi_{p,C}(w) := \sup_{\theta \in S_C(w)} F(w, \theta), \quad
  S_C(w) := \arg\min_{\theta' \in C(w)} f(w, \theta'),$$
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Constrained and unconstrained solution maps, value functions, and saddle points**:
   `lowerSolutionMapOn`, `lowerSolutionMap`, `lowerValueFnOn`, `lowerValueFn`,
   `pessimisticSolutionMapOn`, `pessimisticSolutionMap`, `twoLevelValueFnOn`, `twoLevelValueFn`,
   `IsPessimisticSaddlePointOn`, and `IsPessimisticSaddlePoint`, together with sublevel
   reformulations and minimax saddle-value equivalences.
2. **Topological inner semicontinuity and lower-level error bounds**:
   neighborhood-based `IsInnerSemicontinuousAt` on general topological spaces (with
   monotonicity, graph-closure membership, metric, and first-countable sequential
   characterizations), together with `HasWeakSharpMinOnAt`, `HasUniformWeakSharpMinOnAt`,
   `HasUniformWeakSharpMinAt`, and `HasUniformQuadraticGrowthOnAt`.
3. **Stability, exact penalization, and first-order optimality**:
   lower semicontinuity of `twoLevelValueFnOn` (`lowerSemicontinuousAt_twoLevelValueFnOn`), exact
   penalization of the inner pessimistic problem under weak sharp minima
   (`isLocalMaxOn_sub_mul_of_hasWeakSharpMinOn`), non-degenerate constrained smooth KKT and
   unconstrained nonsmooth subdifferential stationarity
   (`frechetNormalCone_sub_smul_of_mem_pessimisticSolutionMapOn`,
   `exists_pos_mem_frechetSubdiff_of_mem_pessimisticSolutionMap`), coderivative and KKT necessary
   optimality (`coderivative_necessary_optimality_pessimisticOn`,
   `necessary_optimality_pessimisticOn`, `necessary_optimality_pessimistic_nonsmooth`,
   `gradient_necessary_optimality_pessimisticOn`), and envelope Fréchet differentiability under
   locally stable lower-level solution sets
   (`hasFDerivAt_twoLevelValueFnOn_of_locallyConstant`).

## Main definitions

- `PaperLib.Optimization.Bilevel.lowerSolutionMapOn`,
  `PaperLib.Optimization.Bilevel.lowerSolutionMap`,
  `PaperLib.Optimization.Bilevel.lowerValueFnOn`, `PaperLib.Optimization.Bilevel.lowerValueFn`,
  `PaperLib.Optimization.Bilevel.pessimisticSolutionMapOn`,
  `PaperLib.Optimization.Bilevel.pessimisticSolutionMap`,
  `PaperLib.Optimization.Bilevel.twoLevelValueFnOn`,
  `PaperLib.Optimization.Bilevel.twoLevelValueFn`,
  `PaperLib.Optimization.Bilevel.IsPessimisticSaddlePointOn`,
  `PaperLib.Optimization.Bilevel.IsPessimisticSaddlePoint`.
- `PaperLib.Optimization.Bilevel.IsInnerSemicontinuousAt`,
  `PaperLib.Optimization.Bilevel.HasWeakSharpMinOnAt`,
  `PaperLib.Optimization.Bilevel.HasUniformWeakSharpMinOnAt`,
  `PaperLib.Optimization.Bilevel.HasUniformWeakSharpMinAt`,
  `PaperLib.Optimization.Bilevel.HasUniformQuadraticGrowthOnAt`.

## Main results

- `PaperLib.Optimization.Bilevel.lowerSolutionMapOn_eq_sublevel`,
  `PaperLib.Optimization.Bilevel.isPessimisticSaddlePointOn_iff_min_max_eq`,
  `PaperLib.Optimization.Bilevel.isInnerSemicontinuousAt_iff_seq`,
  `PaperLib.Optimization.Bilevel.lowerSemicontinuousAt_twoLevelValueFnOn`,
  `PaperLib.Optimization.Bilevel.isLocalMaxOn_sub_mul_of_hasWeakSharpMinOn`,
  `PaperLib.Optimization.Bilevel.frechetNormalCone_sub_smul_of_mem_pessimisticSolutionMapOn`,
  `PaperLib.Optimization.Bilevel.exists_pos_mem_frechetSubdiff_of_mem_pessimisticSolutionMap`,
  `PaperLib.Optimization.Bilevel.coderivative_necessary_optimality_pessimisticOn`,
  `PaperLib.Optimization.Bilevel.necessary_optimality_pessimisticOn`,
  `PaperLib.Optimization.Bilevel.necessary_optimality_pessimistic_nonsmooth`,
  `PaperLib.Optimization.Bilevel.gradient_necessary_optimality_pessimisticOn`,
  `PaperLib.Optimization.Bilevel.hasFDerivAt_twoLevelValueFnOn_of_locallyConstant`.

## References

- S. Dempe, *Foundations of Bilevel Programming*, Springer, 2002,
  doi:10.1007/b101970.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
- W. Wiesemann, A. Tsoukalas, P.-M. Kleniati, and B. Rustem, *Pessimistic Bilevel Optimization*,
  SIAM J. Optim. **23** (2013), 353–380, doi:10.1137/120864015.
- J. V. Burke and M. C. Ferris, *Weak Sharp Minima in Mathematical Programming*,
  SIAM J. Control Optim. **31** (1993), 1340–1359, doi:10.1137/0331063.
- P. Loridan and J. Morgan, *Weak via strong Stackelberg problem: New results*,
  J. Global Optim. **8** (1996), 263–287, doi:10.1007/bf00121269.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace PaperLib.Optimization.Bilevel

/-! ### Solution Maps, Value Functions, and Pessimistic Saddle Points -/

section MapsAndValues

variable {E₁ E₂ : Type*}

/-- The constrained lower-level solution map $S_C(w) = \arg\min_{\theta \in C(w)} f(w, \theta)$
of a bilevel problem with lower-level objective `f : E₁ → E₂ → ℝ` and constraint map
`C : E₁ → Set E₂`. -/
@[expose] def lowerSolutionMapOn (f : E₁ → E₂ → ℝ) (C : E₁ → Set E₂) (w : E₁) : Set E₂ :=
  {θ ∈ C w | IsMinOn (f w) (C w) θ}

/-- Membership characterization for `PaperLib.Optimization.Bilevel.lowerSolutionMapOn`. -/
theorem mem_lowerSolutionMapOn_iff {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂} :
    θ ∈ lowerSolutionMapOn f C w ↔ θ ∈ C w ∧ IsMinOn (f w) (C w) θ := Iff.rfl

/-- Pointwise optimality characterization for `PaperLib.Optimization.Bilevel.lowerSolutionMapOn`. -/
theorem mem_lowerSolutionMapOn_iff_forall {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂} :
    θ ∈ lowerSolutionMapOn f C w ↔ θ ∈ C w ∧ ∀ θ' ∈ C w, f w θ ≤ f w θ' :=
  Iff.rfl

/-- The unconstrained lower-level solution map $S(w) = \arg\min_{\theta \in E_2} f(w, \theta)$. -/
@[expose] def lowerSolutionMap (f : E₁ → E₂ → ℝ) (w : E₁) : Set E₂ :=
  {θ | IsMinOn (f w) Set.univ θ}

/-- Unconstrained `lowerSolutionMap` agrees with `lowerSolutionMapOn` over `fun _ ↦ Set.univ`. -/
theorem lowerSolutionMap_eq_lowerSolutionMapOn_univ (f : E₁ → E₂ → ℝ) (w : E₁) :
    lowerSolutionMap f w = lowerSolutionMapOn f (fun _ ↦ Set.univ) w := by
  ext θ; simp [lowerSolutionMap, lowerSolutionMapOn]

/-- Membership characterization for `PaperLib.Optimization.Bilevel.lowerSolutionMap`. -/
@[simp, grind =]
theorem mem_lowerSolutionMap_iff {f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂} :
    θ ∈ lowerSolutionMap f w ↔ IsMinOn (f w) Set.univ θ := Iff.rfl

/-- Pointwise optimality characterization of `PaperLib.Optimization.Bilevel.lowerSolutionMap`. -/
theorem mem_lowerSolutionMap_iff_forall {f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂} :
    θ ∈ lowerSolutionMap f w ↔ ∀ θ', f w θ ≤ f w θ' :=
  ⟨fun h θ' ↦ h (Set.mem_univ θ'), fun h θ' _ ↦ h θ'⟩

/-- The constrained lower-level optimal value function
$v_C(w) = \inf_{\theta \in C(w)} f(w, \theta)$. -/
@[expose] noncomputable def lowerValueFnOn (f : E₁ → E₂ → ℝ) (C : E₁ → Set E₂) (w : E₁) : ℝ :=
  sInf (f w '' C w)

/-- When `f w '' C w` is bounded below, `lowerValueFnOn f C w ≤ f w θ` for every `θ ∈ C w`. -/
theorem lowerValueFnOn_le {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁}
    (hbdd : BddBelow (f w '' C w)) {θ : E₂} (hθ : θ ∈ C w) :
    lowerValueFnOn f C w ≤ f w θ :=
  csInf_le hbdd (Set.mem_image_of_mem (f w) hθ)

/-- When `C w` is nonempty and `m ≤ f w θ` for all `θ ∈ C w`, `m ≤ lowerValueFnOn f C w`. -/
theorem le_lowerValueFnOn {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁}
    (hne : (C w).Nonempty) {m : ℝ} (hm : ∀ θ ∈ C w, m ≤ f w θ) :
    m ≤ lowerValueFnOn f C w :=
  le_csInf (hne.image (f w)) (by rintro y ⟨θ, hθ, rfl⟩; exact hm θ hθ)

/-- At any `θ ∈ lowerSolutionMapOn f C w`, `lowerValueFnOn f C w` equals `f w θ`. -/
theorem lowerValueFnOn_eq_of_mem {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (hθ : θ ∈ lowerSolutionMapOn f C w) :
    lowerValueFnOn f C w = f w θ := by
  have hlb : f w θ ∈ lowerBounds (f w '' C w) := by
    rintro y ⟨θ', hθ', rfl⟩; exact hθ.2 hθ'
  exact le_antisymm (lowerValueFnOn_le ⟨f w θ, hlb⟩ hθ.1)
    (le_csInf ⟨f w θ, θ, hθ.1, rfl⟩ hlb)

/-- When `f w '' C w` is bounded below, `lowerSolutionMapOn f C w` equals the sublevel set
`{θ ∈ C w | f w θ ≤ lowerValueFnOn f C w}`. -/
theorem lowerSolutionMapOn_eq_sublevel {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁}
    (hbdd : BddBelow (f w '' C w)) :
    lowerSolutionMapOn f C w = {θ ∈ C w | f w θ ≤ lowerValueFnOn f C w} := by
  ext θ; constructor
  · intro hθ; exact ⟨hθ.1, (lowerValueFnOn_eq_of_mem hθ).symm.le⟩
  · rintro ⟨hθC, hle⟩
    exact ⟨hθC, fun θ' hθ'C ↦ le_trans hle (lowerValueFnOn_le hbdd hθ'C)⟩

/-- The unconstrained lower-level optimal value function $v(w) = \inf_{\theta} f(w, \theta)$. -/
@[expose] noncomputable def lowerValueFn (f : E₁ → E₂ → ℝ) (w : E₁) : ℝ :=
  sInf (Set.range (f w))

/-- Unconstrained `lowerValueFn` agrees with `lowerValueFnOn` over `fun _ ↦ Set.univ`. -/
theorem lowerValueFn_eq_lowerValueFnOn_univ (f : E₁ → E₂ → ℝ) (w : E₁) :
    lowerValueFn f w = lowerValueFnOn f (fun _ ↦ Set.univ) w := by
  simp [lowerValueFn, lowerValueFnOn]

/-- When `f w` is bounded below, `lowerValueFn f w ≤ f w θ` for every `θ : E₂`. -/
theorem lowerValueFn_le {f : E₁ → E₂ → ℝ} {w : E₁}
    (hbdd : BddBelow (Set.range (f w))) (θ : E₂) :
    lowerValueFn f w ≤ f w θ :=
  csInf_le hbdd (Set.mem_range_self θ)

/-- At any `θ ∈ lowerSolutionMap f w`, `lowerValueFn f w` equals `f w θ`. -/
theorem lowerValueFn_eq_of_mem {f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂}
    (hθ : θ ∈ lowerSolutionMap f w) :
    lowerValueFn f w = f w θ := by
  rw [lowerValueFn_eq_lowerValueFnOn_univ]
  exact lowerValueFnOn_eq_of_mem (by rwa [← lowerSolutionMap_eq_lowerSolutionMapOn_univ])

/-- When `f w` is bounded below, `lowerSolutionMap f w` is the sublevel set
`{θ | f w θ ≤ lowerValueFn f w}`. -/
theorem lowerSolutionMap_eq_sublevel {f : E₁ → E₂ → ℝ} {w : E₁}
    (hbdd : BddBelow (Set.range (f w))) :
    lowerSolutionMap f w = {θ | f w θ ≤ lowerValueFn f w} := by
  rw [lowerSolutionMap_eq_lowerSolutionMapOn_univ, lowerValueFn_eq_lowerValueFnOn_univ]
  simpa using lowerSolutionMapOn_eq_sublevel (C := fun _ ↦ Set.univ) (by simpa using hbdd)

/-- The constrained pessimistic lower-level solution map
$S_{p,C}(w) = \{\theta \in S_C(w) \mid \theta \in \arg\max_{\theta' \in S_C(w)} F(w, \theta')\}$. -/
@[expose] def pessimisticSolutionMapOn (F f : E₁ → E₂ → ℝ) (C : E₁ → Set E₂) (w : E₁) :
    Set E₂ :=
  {θ ∈ lowerSolutionMapOn f C w | IsMaxOn (F w) (lowerSolutionMapOn f C w) θ}

/-- Membership characterization for `PaperLib.Optimization.Bilevel.pessimisticSolutionMapOn`. -/
theorem mem_pessimisticSolutionMapOn_iff {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂}
    {w : E₁} {θ : E₂} :
    θ ∈ pessimisticSolutionMapOn F f C w ↔
      θ ∈ lowerSolutionMapOn f C w ∧ IsMaxOn (F w) (lowerSolutionMapOn f C w) θ := Iff.rfl

/-- Every constrained pessimistic solution belongs to `lowerSolutionMapOn f C w`. -/
theorem pessimisticSolutionMapOn_subset (F f : E₁ → E₂ → ℝ) (C : E₁ → Set E₂) (w : E₁) :
    pessimisticSolutionMapOn F f C w ⊆ lowerSolutionMapOn f C w := fun _ h ↦ h.1

/-- The unconstrained pessimistic lower-level solution map
$S_p(w) = \{\theta \in S(w) \mid \theta \in \arg\max_{\theta' \in S(w)} F(w, \theta')\}$. -/
@[expose] def pessimisticSolutionMap (F f : E₁ → E₂ → ℝ) (w : E₁) : Set E₂ :=
  {θ ∈ lowerSolutionMap f w | IsMaxOn (F w) (lowerSolutionMap f w) θ}

/-- Unconstrained `pessimisticSolutionMap` agrees with `pessimisticSolutionMapOn` over
`fun _ ↦ Set.univ`. -/
theorem pessimisticSolutionMap_eq_pessimisticSolutionMapOn_univ (F f : E₁ → E₂ → ℝ) (w : E₁) :
    pessimisticSolutionMap F f w = pessimisticSolutionMapOn F f (fun _ ↦ Set.univ) w := by
  simp [pessimisticSolutionMap, pessimisticSolutionMapOn,
    lowerSolutionMap_eq_lowerSolutionMapOn_univ]

/-- Membership characterization for `PaperLib.Optimization.Bilevel.pessimisticSolutionMap`. -/
theorem mem_pessimisticSolutionMap_iff {F f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂} :
    θ ∈ pessimisticSolutionMap F f w ↔
      θ ∈ lowerSolutionMap f w ∧ IsMaxOn (F w) (lowerSolutionMap f w) θ := Iff.rfl

/-- Every pessimistic solution belongs to `lowerSolutionMap f w`. -/
theorem pessimisticSolutionMap_subset (F f : E₁ → E₂ → ℝ) (w : E₁) :
    pessimisticSolutionMap F f w ⊆ lowerSolutionMap f w := fun _ h ↦ h.1

/-- The constrained pessimistic two-level value function
$\varphi_{p,C}(w) = \sup_{\theta \in S_C(w)} F(w, \theta)$. -/
@[expose] noncomputable def twoLevelValueFnOn (F f : E₁ → E₂ → ℝ) (C : E₁ → Set E₂) (w : E₁) :
    ℝ :=
  sSup (F w '' lowerSolutionMapOn f C w)

/-- When `F w '' lowerSolutionMapOn f C w` is bounded above, `F w θ ≤ twoLevelValueFnOn F f C w`
for every `θ ∈ lowerSolutionMapOn f C w`. -/
theorem le_twoLevelValueFnOn_of_mem {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (hbdd : BddAbove (F w '' lowerSolutionMapOn f C w))
    (hθ : θ ∈ lowerSolutionMapOn f C w) :
    F w θ ≤ twoLevelValueFnOn F f C w :=
  le_csSup hbdd (Set.mem_image_of_mem (F w) hθ)

/-- When `lowerSolutionMapOn f C w` is nonempty and `F w θ ≤ M` for all
`θ ∈ lowerSolutionMapOn f C w`, `twoLevelValueFnOn F f C w ≤ M`. -/
theorem twoLevelValueFnOn_le {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁}
    (hne : (lowerSolutionMapOn f C w).Nonempty) {M : ℝ}
    (hM : ∀ θ ∈ lowerSolutionMapOn f C w, F w θ ≤ M) :
    twoLevelValueFnOn F f C w ≤ M :=
  csSup_le (hne.image (F w)) (by rintro y ⟨θ, hθ, rfl⟩; exact hM θ hθ)

/-- At any `θ ∈ pessimisticSolutionMapOn F f C w`, `twoLevelValueFnOn F f C w` equals `F w θ`. -/
theorem twoLevelValueFnOn_eq_of_mem {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (hθ : θ ∈ pessimisticSolutionMapOn F f C w) :
    twoLevelValueFnOn F f C w = F w θ := by
  have hub : F w θ ∈ upperBounds (F w '' lowerSolutionMapOn f C w) := by
    rintro y ⟨θ', hθ', rfl⟩; exact hθ.2 hθ'
  exact le_antisymm (csSup_le ⟨F w θ, θ, hθ.1, rfl⟩ hub)
    (le_twoLevelValueFnOn_of_mem ⟨F w θ, hub⟩ hθ.1)

/-- The unconstrained pessimistic two-level value function
$\varphi_p(w) = \sup_{\theta \in S(w)} F(w, \theta)$. -/
@[expose] noncomputable def twoLevelValueFn (F f : E₁ → E₂ → ℝ) (w : E₁) : ℝ :=
  sSup (F w '' lowerSolutionMap f w)

/-- Unconstrained `twoLevelValueFn` agrees with `twoLevelValueFnOn` over `fun _ ↦ Set.univ`. -/
theorem twoLevelValueFn_eq_twoLevelValueFnOn_univ (F f : E₁ → E₂ → ℝ) (w : E₁) :
    twoLevelValueFn F f w = twoLevelValueFnOn F f (fun _ ↦ Set.univ) w := by
  simp [twoLevelValueFn, twoLevelValueFnOn, lowerSolutionMap_eq_lowerSolutionMapOn_univ]

/-- When `F w '' lowerSolutionMap f w` is bounded above, `F w θ ≤ twoLevelValueFn F f w` for
every `θ ∈ lowerSolutionMap f w`. -/
theorem le_twoLevelValueFn_of_mem {F f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂}
    (hbdd : BddAbove (F w '' lowerSolutionMap f w)) (hθ : θ ∈ lowerSolutionMap f w) :
    F w θ ≤ twoLevelValueFn F f w :=
  le_csSup hbdd (Set.mem_image_of_mem (F w) hθ)

/-- At any `θ ∈ pessimisticSolutionMap F f w`, `twoLevelValueFn F f w` equals `F w θ`. -/
theorem twoLevelValueFn_eq_of_mem {F f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂}
    (hθ : θ ∈ pessimisticSolutionMap F f w) :
    twoLevelValueFn F f w = F w θ := by
  rw [twoLevelValueFn_eq_twoLevelValueFnOn_univ]
  exact twoLevelValueFnOn_eq_of_mem
    (by rwa [← pessimisticSolutionMap_eq_pessimisticSolutionMapOn_univ])

/-- A pair `(w, θ)` is a constrained *pessimistic saddle point* for `(F, f, C)` if
`θ ∈ lowerSolutionMapOn f C w`, `w` globally minimizes `w' ↦ F w' θ`, and `θ` maximizes `F w`
over `lowerSolutionMapOn f C w`. -/
@[expose] def IsPessimisticSaddlePointOn (F f : E₁ → E₂ → ℝ) (C : E₁ → Set E₂)
    (w : E₁) (θ : E₂) : Prop :=
  θ ∈ lowerSolutionMapOn f C w ∧
    IsMinOn (fun w' ↦ F w' θ) Set.univ w ∧
    IsMaxOn (F w) (lowerSolutionMapOn f C w) θ

/-- Logical characterization of `PaperLib.Optimization.Bilevel.IsPessimisticSaddlePointOn`. -/
theorem isPessimisticSaddlePointOn_iff {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂}
    {w : E₁} {θ : E₂} :
    IsPessimisticSaddlePointOn F f C w θ ↔
      θ ∈ lowerSolutionMapOn f C w ∧
        IsMinOn (fun w' ↦ F w' θ) Set.univ w ∧
        IsMaxOn (F w) (lowerSolutionMapOn f C w) θ := Iff.rfl

/-- Under lower boundedness of `w' ↦ F w' θ` and upper boundedness of
`F w '' lowerSolutionMapOn f C w`, `IsPessimisticSaddlePointOn F f C w θ` holds if and only if
`θ ∈ lowerSolutionMapOn f C w` and `sInf (Set.range (fun w' ↦ F w' θ)) = twoLevelValueFnOn F f C w`.
-/
theorem isPessimisticSaddlePointOn_iff_min_max_eq {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂}
    {w : E₁} {θ : E₂}
    (hbdd_inf : BddBelow (Set.range (fun w' ↦ F w' θ)))
    (hbdd_sup : BddAbove (F w '' lowerSolutionMapOn f C w)) :
    IsPessimisticSaddlePointOn F f C w θ ↔
      θ ∈ lowerSolutionMapOn f C w ∧
        sInf (Set.range (fun w' ↦ F w' θ)) = twoLevelValueFnOn F f C w := by
  constructor
  · rintro ⟨hθ, hmin, hmax⟩
    have hinf_eq : sInf (Set.range (fun w' ↦ F w' θ)) = F w θ :=
      le_antisymm (csInf_le hbdd_inf (Set.mem_range_self w))
        (le_csInf ⟨F w θ, w, rfl⟩ fun y ⟨w', hy⟩ ↦ hy ▸ hmin (Set.mem_univ w'))
    exact ⟨hθ, hinf_eq.trans (twoLevelValueFnOn_eq_of_mem ⟨hθ, hmax⟩).symm⟩
  · rintro ⟨hθ, heq⟩
    have hinf_le : sInf (Set.range (fun w' ↦ F w' θ)) ≤ F w θ :=
      csInf_le hbdd_inf (Set.mem_range_self w)
    have hle_sup : F w θ ≤ twoLevelValueFnOn F f C w :=
      le_twoLevelValueFnOn_of_mem hbdd_sup hθ
    have hinf_eq : sInf (Set.range (fun w' ↦ F w' θ)) = F w θ := by linarith
    have hsup_eq : twoLevelValueFnOn F f C w = F w θ := by linarith
    refine ⟨hθ, fun w' _ ↦ ?_, fun θ' hθ' ↦ ?_⟩
    · change F w θ ≤ F w' θ; rw [← hinf_eq]; exact csInf_le hbdd_inf (Set.mem_range_self w')
    · change F w θ' ≤ F w θ; rw [← hsup_eq]; exact le_twoLevelValueFnOn_of_mem hbdd_sup hθ'

/-- A pair `(w, θ)` is an unconstrained *pessimistic saddle point* for `(F, f)` if
`θ ∈ lowerSolutionMap f w`, `w` globally minimizes `w' ↦ F w' θ`, and `θ` maximizes `F w` over
`lowerSolutionMap f w`. -/
@[expose] def IsPessimisticSaddlePoint (F f : E₁ → E₂ → ℝ) (w : E₁) (θ : E₂) : Prop :=
  θ ∈ lowerSolutionMap f w ∧
    IsMinOn (fun w' ↦ F w' θ) Set.univ w ∧
    IsMaxOn (F w) (lowerSolutionMap f w) θ

/-- Logical characterization of `PaperLib.Optimization.Bilevel.IsPessimisticSaddlePoint`. -/
theorem isPessimisticSaddlePoint_iff {F f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂} :
    IsPessimisticSaddlePoint F f w θ ↔
      θ ∈ lowerSolutionMap f w ∧
        IsMinOn (fun w' ↦ F w' θ) Set.univ w ∧
        IsMaxOn (F w) (lowerSolutionMap f w) θ := Iff.rfl

/-- Under lower boundedness of `w' ↦ F w' θ` and upper boundedness of
`F w '' lowerSolutionMap f w`, `IsPessimisticSaddlePoint F f w θ` holds if and only if
`θ ∈ lowerSolutionMap f w` and `sInf (Set.range (fun w' ↦ F w' θ)) = twoLevelValueFn F f w`. -/
theorem isPessimisticSaddlePoint_iff_min_max_eq {F f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂}
    (hbdd_inf : BddBelow (Set.range (fun w' ↦ F w' θ)))
    (hbdd_sup : BddAbove (F w '' lowerSolutionMap f w)) :
    IsPessimisticSaddlePoint F f w θ ↔
      θ ∈ lowerSolutionMap f w ∧
        sInf (Set.range (fun w' ↦ F w' θ)) = twoLevelValueFn F f w := by
  have h1 : IsPessimisticSaddlePoint F f w θ ↔
      IsPessimisticSaddlePointOn F f (fun _ ↦ Set.univ) w θ := by
    simp [IsPessimisticSaddlePoint, IsPessimisticSaddlePointOn,
      lowerSolutionMap_eq_lowerSolutionMapOn_univ]
  rw [h1, isPessimisticSaddlePointOn_iff_min_max_eq hbdd_inf
      (by simpa [lowerSolutionMap_eq_lowerSolutionMapOn_univ] using hbdd_sup),
    twoLevelValueFn_eq_twoLevelValueFnOn_univ, lowerSolutionMap_eq_lowerSolutionMapOn_univ]

end MapsAndValues

/-! ### Topological Inner Semicontinuity and Lower-Level Error Bounds -/

section RegularityPredicates

/-- A set-valued map `S : E₁ → Set E₂` is *inner semicontinuous at `(w, θ)`* (in the topological
neighborhood sense) if for every neighborhood `V ∈ 𝓝 θ` in `E₂`, there exists a neighborhood
`U ∈ 𝓝 w` in `E₁` such that `(S w' ∩ V).Nonempty` for all `w' ∈ U`. -/
@[expose] def IsInnerSemicontinuousAt {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] (S : E₁ → Set E₂) (w : E₁) (θ : E₂) : Prop :=
  ∀ V ∈ 𝓝 θ, ∃ U ∈ 𝓝 w, ∀ w' ∈ U, (S w' ∩ V).Nonempty

/-- Topological neighborhood characterization of
`PaperLib.Optimization.Bilevel.IsInnerSemicontinuousAt`. -/
theorem isInnerSemicontinuousAt_iff {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {S : E₁ → Set E₂} {w : E₁} {θ : E₂} :
    IsInnerSemicontinuousAt S w θ ↔
      ∀ V ∈ 𝓝 θ, ∃ U ∈ 𝓝 w, ∀ w' ∈ U, (S w' ∩ V).Nonempty := Iff.rfl

/-- Inner semicontinuity at `(w, θ)` is monotone with respect to pointwise set inclusion. -/
theorem IsInnerSemicontinuousAt.mono {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {S₁ S₂ : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (h : IsInnerSemicontinuousAt S₁ w θ) (hsub : ∀ w', S₁ w' ⊆ S₂ w') :
    IsInnerSemicontinuousAt S₂ w θ := fun V hV ↦
  let ⟨U, hU, hmem⟩ := h V hV
  ⟨U, hU, fun w' hw' ↦ let ⟨y, hyS, hyV⟩ := hmem w' hw'; ⟨y, hsub w' hyS, hyV⟩⟩

/-- Inner semicontinuity at `(w, θ)` is monotone with respect to eventual set inclusion near `w`. -/
theorem IsInnerSemicontinuousAt.mono_eventually {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] {S₁ S₂ : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (h : IsInnerSemicontinuousAt S₁ w θ) (hsub : ∀ᶠ w' in 𝓝 w, S₁ w' ⊆ S₂ w') :
    IsInnerSemicontinuousAt S₂ w θ := fun V hV ↦ by
  obtain ⟨U₁, hU₁, hmem⟩ := h V hV
  obtain ⟨U₂, hU₂, hsub₂⟩ := eventually_iff_exists_mem.1 hsub
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun w' hw' ↦ ?_⟩
  obtain ⟨y, hyS, hyV⟩ := hmem w' hw'.1
  exact ⟨y, hsub₂ w' hw'.2 hyS, hyV⟩

/-- If `S` is inner semicontinuous at `(w, θ)`, then `(w, θ)` lies in the closure of
`SetValuedMap.graph S`. -/
theorem IsInnerSemicontinuousAt.mem_closure_graph {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] {S : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (h : IsInnerSemicontinuousAt S w θ) :
    (w, θ) ∈ closure (SetValuedMap.graph S) := by
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨U', hU', hmem⟩ := h V hV
  obtain ⟨w', hw'U, hw'U'⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU hU')
  obtain ⟨θ', hθ'S, hθ'V⟩ := hmem w' hw'U'
  exact ⟨(w', θ'), hUV ⟨hw'U, hθ'V⟩, hθ'S⟩

/-- If `S` is inner semicontinuous at `(w, θ)` and `SetValuedMap.graph S` is closed, then
`θ ∈ S w`. -/
theorem IsInnerSemicontinuousAt.mem_of_isClosed {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] {S : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (h : IsInnerSemicontinuousAt S w θ) (hclosed : IsClosed (SetValuedMap.graph S)) :
    θ ∈ S w := by
  have hmem := h.mem_closure_graph
  rw [hclosed.closure_eq, SetValuedMap.mem_graph_iff] at hmem
  exact hmem

/-- Metric `ε`-`δ` characterization of `PaperLib.Optimization.Bilevel.IsInnerSemicontinuousAt` on
pseudometric spaces. -/
theorem isInnerSemicontinuousAt_iff_metric {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {S : E₁ → Set E₂} {w : E₁} {θ : E₂} :
    IsInnerSemicontinuousAt S w θ ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ w' ∈ Metric.ball w δ, ∃ θ' ∈ S w', dist θ' θ < ε := by
  constructor
  · intro h ε hε
    obtain ⟨U, hU, hmem⟩ := h (Metric.ball θ ε) (Metric.ball_mem_nhds θ hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨δ, hδ, fun w' hw' ↦ ?_⟩
    obtain ⟨θ', hθ'S, hθ'V⟩ := hmem w' (hball hw')
    exact ⟨θ', hθ'S, Metric.mem_ball.1 hθ'V⟩
  · intro h V hV
    obtain ⟨ε, hε, hVball⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨δ, hδ, hmem⟩ := h ε hε
    refine ⟨Metric.ball w δ, Metric.ball_mem_nhds w hδ, fun w' hw' ↦ ?_⟩
    obtain ⟨θ', hθ'S, hθ'dist⟩ := hmem w' hw'
    exact ⟨θ', hθ'S, hVball (Metric.mem_ball.2 hθ'dist)⟩

/-- Sequential characterization of `PaperLib.Optimization.Bilevel.IsInnerSemicontinuousAt` on
first-countable topological spaces. -/
theorem isInnerSemicontinuousAt_iff_seq {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [FirstCountableTopology E₁] [TopologicalSpace E₂] [FirstCountableTopology E₂]
    {S : E₁ → Set E₂} {w : E₁} {θ : E₂} :
    IsInnerSemicontinuousAt S w θ ↔
      ∀ u : ℕ → E₁, Tendsto u atTop (𝓝 w) →
        ∃ v : ℕ → E₂, (∀ᶠ k in atTop, v k ∈ S (u k)) ∧ Tendsto v atTop (𝓝 θ) := by
  constructor
  · intro h u hu
    obtain ⟨B, hB_basis, hB_anti⟩ := exists_antitone_basis (𝓝 θ)
    have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, (S (u n) ∩ B k).Nonempty := fun k ↦ by
      obtain ⟨U, hU, hmem⟩ := h (B k) (hB_basis.mem_iff.2 ⟨k, trivial, Subset.rfl⟩)
      exact eventually_atTop.1 ((hu.eventually hU).mono fun _ hn ↦ hmem _ hn)
    choose N hN using hex
    let Mseq : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    have hM_mono : StrictMono Mseq := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hM_ge : ∀ k, N k ≤ Mseq k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    let idx : ℕ → ℕ := Nat.rec 0 fun n k ↦ if Mseq (k + 1) ≤ n + 1 then k + 1 else k
    have hidx_eq_zero : ∀ m, m < Mseq 0 → idx m = 0 := fun m hm ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp only [idx]
        split_ifs with hle
        · change Mseq (idx m + 1) ≤ m + 1 at hle
          have hlt : Mseq 0 < Mseq (idx m + 1) := hM_mono (Nat.succ_pos _)
          omega
        · exact ih (Nat.lt_of_succ_lt hm)
    have hidx_le : ∀ n, Mseq 0 ≤ n → Mseq (idx n) ≤ n := fun n hn0 ↦ by
      induction n with
      | zero =>
        have hM0 : Mseq 0 = 0 := Nat.eq_zero_of_le_zero hn0
        simp [idx, hM0]
      | succ n ih =>
        dsimp only [idx]
        split_ifs with hle
        · exact hle
        · obtain hle0 | hgt0 := le_or_gt (Mseq 0) n
          · exact Nat.le_succ_of_le (ih hle0)
          · change Mseq (idx n) ≤ n + 1
            rw [hidx_eq_zero n hgt0]
            exact hn0
    have hidx_lt : ∀ n : ℕ, n < Mseq (idx n + 1) := fun n ↦ by
      induction n with
      | zero => exact lt_of_le_of_lt (Nat.zero_le _) (hM_mono Nat.zero_lt_one)
      | succ n ih =>
        dsimp only [idx]
        split_ifs with hle
        · have hle' : Mseq (idx n + 1) ≤ n + 1 := hle
          have hstep : Mseq (idx n + 1) < Mseq (idx n + 1 + 1) :=
            hM_mono (Nat.lt_succ_self (idx n + 1))
          change n + 1 < Mseq (idx n + 1 + 1)
          omega
        · exact Nat.lt_of_not_le hle
    have hidx_ge : ∀ k n : ℕ, Mseq k ≤ n → k ≤ idx n := fun k n hkn ↦
      Nat.lt_succ_iff.1 (hM_mono.lt_iff_lt.1 (lt_of_le_of_lt hkn (hidx_lt n)))
    have hmem_ex : ∀ n, Mseq 0 ≤ n → (S (u n) ∩ B (idx n)).Nonempty := fun n hn0 ↦
      hN (idx n) n (le_trans (hM_ge (idx n)) (hidx_le n hn0))
    let v : ℕ → E₂ := fun n ↦
      @dite _ (Mseq 0 ≤ n) (Nat.decLe (Mseq 0) n) (fun hn0 ↦ (hmem_ex n hn0).choose)
        (fun _ ↦ θ)
    refine ⟨v, eventually_atTop.2 ⟨Mseq 0, fun n hn0 ↦ ?_⟩, ?_⟩
    · dsimp only [v]; rw [dite_eq_left hn0]; exact (hmem_ex n hn0).choose_spec.1
    · rw [hB_basis.tendsto_right_iff]
      intro k _
      refine eventually_atTop.2 ⟨max (Mseq 0) (Mseq k), fun n hn ↦ ?_⟩
      have hn0 : Mseq 0 ≤ n := le_of_max_le_left hn
      have hnk : k ≤ idx n := hidx_ge k n (le_of_max_le_right hn)
      have hv_mem : v n ∈ B (idx n) := by
        dsimp only [v]; rw [dite_eq_left hn0]; exact (hmem_ex n hn0).choose_spec.2
      exact hB_anti hnk hv_mem
  · intro h V hV
    by_contra hnot
    obtain ⟨U, hU_basis, hU_anti⟩ := exists_antitone_basis (𝓝 w)
    have hex : ∀ n : ℕ, ∃ w' ∈ U n, ¬ (S w' ∩ V).Nonempty := fun n ↦ by
      by_contra hall; push Not at hall
      exact hnot ⟨U n, hU_basis.mem_iff.2 ⟨n, trivial, Subset.rfl⟩, hall⟩
    choose u huU hu_disj using hex
    have hu_lim : Tendsto u atTop (𝓝 w) := by
      rw [hU_basis.tendsto_right_iff]
      intro k _
      exact eventually_atTop.2 ⟨k, fun n hn ↦ hU_anti hn (huU n)⟩
    obtain ⟨v, hv_mem, hv_lim⟩ := h u hu_lim
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hv_mem
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hv_lim.eventually hV)
    exact hu_disj (max N₁ N₂) ⟨v (max N₁ N₂), hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩

/-- Sequential characterization of `IsInnerSemicontinuousAt` with global membership `∀ k` when `S`
is everywhere nonempty. -/
theorem isInnerSemicontinuousAt_iff_seq_of_nonempty {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [FirstCountableTopology E₁] [TopologicalSpace E₂] [FirstCountableTopology E₂]
    {S : E₁ → Set E₂} {w : E₁} {θ : E₂} (hne : ∀ w', (S w').Nonempty) :
    IsInnerSemicontinuousAt S w θ ↔
      ∀ u : ℕ → E₁, Tendsto u atTop (𝓝 w) →
        ∃ v : ℕ → E₂, (∀ k, v k ∈ S (u k)) ∧ Tendsto v atTop (𝓝 θ) := by
  classical
  rw [isInnerSemicontinuousAt_iff_seq]
  constructor
  · intro h u hu
    obtain ⟨v, hv_mem, hv_lim⟩ := h u hu
    let v' : ℕ → E₂ := fun k ↦ if v k ∈ S (u k) then v k else (hne (u k)).choose
    refine ⟨v', fun k ↦ ?_, hv_lim.congr' (hv_mem.mono fun k hk ↦ ?_)⟩
    · dsimp only [v']; split_ifs with hmem
      · exact hmem
      · exact (hne (u k)).choose_spec
    · dsimp only [v']; exact (ite_eq_left hk).symm
  · intro h u hu
    obtain ⟨v, hv_mem, hv_lim⟩ := h u hu
    exact ⟨v, Eventually.of_forall hv_mem, hv_lim⟩

/-- A function `g : E₂ → ℝ` has a pointwise *weak sharp minimum on `C₀ : Set E₂` at `θ`* if
there exist `ρ ≥ 0` and `δ > 0` such that
`Metric.infDist θ' {y ∈ C₀ | IsMinOn g C₀ y} ≤ ρ * (g θ' - sInf (g '' C₀))`
for all `θ' ∈ C₀` with `dist θ' θ < δ`. -/
@[expose] def HasWeakSharpMinOnAt {E₂ : Type*} [PseudoMetricSpace E₂]
    (g : E₂ → ℝ) (C₀ : Set E₂) (θ : E₂) : Prop :=
  ∃ ρ : ℝ, 0 ≤ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ θ' ∈ C₀, dist θ' θ < δ →
      Metric.infDist θ' {y ∈ C₀ | IsMinOn g C₀ y} ≤ ρ * (g θ' - sInf (g '' C₀))

/-- Characterization of `PaperLib.Optimization.Bilevel.HasWeakSharpMinOnAt`. -/
theorem hasWeakSharpMinOnAt_iff {E₂ : Type*} [PseudoMetricSpace E₂]
    {g : E₂ → ℝ} {C₀ : Set E₂} {θ : E₂} :
    HasWeakSharpMinOnAt g C₀ θ ↔
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ θ' ∈ C₀, dist θ' θ < δ →
          Metric.infDist θ' {y ∈ C₀ | IsMinOn g C₀ y} ≤ ρ * (g θ' - sInf (g '' C₀)) := Iff.rfl

/-- The parametric lower-level problem `f : E₁ → E₂ → ℝ` constrained to `C : E₁ → Set E₂` has a
*uniform weak sharp minimum at `(w, θ)`* if there exist `ρ ≥ 0` and `δ > 0` such that for all
`w' : E₁` and `θ' ∈ C w'` with `dist (w', θ') (w, θ) < δ`,
`Metric.infDist θ' (lowerSolutionMapOn f C w') ≤ ρ * (f w' θ' - lowerValueFnOn f C w')`. -/
@[expose] def HasUniformWeakSharpMinOnAt {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] (f : E₁ → E₂ → ℝ) (C : E₁ → Set E₂) (w : E₁) (θ : E₂) : Prop :=
  ∃ ρ : ℝ, 0 ≤ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ w' : E₁, ∀ θ' ∈ C w', dist (w', θ') (w, θ) < δ →
      Metric.infDist θ' (lowerSolutionMapOn f C w') ≤ ρ * (f w' θ' - lowerValueFnOn f C w')

/-- Characterization of `PaperLib.Optimization.Bilevel.HasUniformWeakSharpMinOnAt`. -/
theorem hasUniformWeakSharpMinOnAt_iff {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂} :
    HasUniformWeakSharpMinOnAt f C w θ ↔
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ w' : E₁, ∀ θ' ∈ C w', dist (w', θ') (w, θ) < δ →
          Metric.infDist θ' (lowerSolutionMapOn f C w') ≤
            ρ * (f w' θ' - lowerValueFnOn f C w') := Iff.rfl

/-- A uniform weak sharp minimum on `C` at `(w, θ)` implies a pointwise weak sharp minimum of
`f w` on `C w` at `θ`. -/
theorem HasUniformWeakSharpMinOnAt.hasWeakSharpMinOnAt {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (hwsm : HasUniformWeakSharpMinOnAt f C w θ) :
    HasWeakSharpMinOnAt (f w) (C w) θ := by
  obtain ⟨ρ, hρ, δ, hδ, hsharp⟩ := hwsm
  refine ⟨ρ, hρ, δ, hδ, fun θ' hθ' hdist ↦ ?_⟩
  have hprod : dist (w, θ') (w, θ) < δ :=
    Prod.dist_eq.trans_lt (max_lt (by simp [hδ]) hdist)
  exact hsharp w θ' hθ' hprod

/-- The unconstrained lower-level problem `f : E₁ → E₂ → ℝ` has a *uniform weak sharp minimum at
`(w, θ)`* if there exist `ρ ≥ 0` and `δ > 0` such that for all `(w', θ')` within distance `δ` of
`(w, θ)`, `Metric.infDist θ' (lowerSolutionMap f w') ≤ ρ * (f w' θ' - lowerValueFn f w')`. -/
@[expose] def HasUniformWeakSharpMinAt {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] (f : E₁ → E₂ → ℝ) (w : E₁) (θ : E₂) : Prop :=
  ∃ ρ : ℝ, 0 ≤ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ w' : E₁, ∀ θ' : E₂, dist (w', θ') (w, θ) < δ →
      Metric.infDist θ' (lowerSolutionMap f w') ≤ ρ * (f w' θ' - lowerValueFn f w')

/-- Characterization of `PaperLib.Optimization.Bilevel.HasUniformWeakSharpMinAt`. -/
theorem hasUniformWeakSharpMinAt_iff {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂} :
    HasUniformWeakSharpMinAt f w θ ↔
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ w' : E₁, ∀ θ' : E₂, dist (w', θ') (w, θ) < δ →
          Metric.infDist θ' (lowerSolutionMap f w') ≤ ρ * (f w' θ' - lowerValueFn f w') :=
  Iff.rfl

/-- Equivalence between unconstrained `HasUniformWeakSharpMinAt` and `HasUniformWeakSharpMinOnAt`
with `C := fun _ ↦ Set.univ`. -/
theorem hasUniformWeakSharpMinAt_iff_on_univ {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂} :
    HasUniformWeakSharpMinAt f w θ ↔ HasUniformWeakSharpMinOnAt f (fun _ ↦ Set.univ) w θ := by
  simp [HasUniformWeakSharpMinAt, HasUniformWeakSharpMinOnAt,
    lowerSolutionMap_eq_lowerSolutionMapOn_univ, lowerValueFn_eq_lowerValueFnOn_univ]

/-- The parametric lower-level problem `f : E₁ → E₂ → ℝ` constrained to `C : E₁ → Set E₂` has
*uniform quadratic growth at `(w, θ)`* if there exist `c > 0` and `δ > 0` such that for all
`w' : E₁` and `θ' ∈ C w'` with `dist (w', θ') (w, θ) < δ`,
`c * Metric.infDist θ' (lowerSolutionMapOn f C w') ^ 2 ≤ f w' θ' - lowerValueFnOn f C w'`. -/
@[expose] def HasUniformQuadraticGrowthOnAt {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] (f : E₁ → E₂ → ℝ) (C : E₁ → Set E₂) (w : E₁) (θ : E₂) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ w' : E₁, ∀ θ' ∈ C w', dist (w', θ') (w, θ) < δ →
      c * Metric.infDist θ' (lowerSolutionMapOn f C w') ^ 2 ≤ f w' θ' - lowerValueFnOn f C w'

/-- Characterization of `PaperLib.Optimization.Bilevel.HasUniformQuadraticGrowthOnAt`. -/
theorem hasUniformQuadraticGrowthOnAt_iff {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂} :
    HasUniformQuadraticGrowthOnAt f C w θ ↔
      ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ w' : E₁, ∀ θ' ∈ C w', dist (w', θ') (w, θ) < δ →
          c * Metric.infDist θ' (lowerSolutionMapOn f C w') ^ 2 ≤
            f w' θ' - lowerValueFnOn f C w' := Iff.rfl

/-- Under `HasUniformQuadraticGrowthOnAt`, distance to the lower-level solution set is bounded by
`Real.sqrt ((f w' θ' - lowerValueFnOn f C w') / c)` locally near `(w, θ)`. -/
theorem HasUniformQuadraticGrowthOnAt.infDist_le_sqrt {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (hqg : HasUniformQuadraticGrowthOnAt f C w θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ w' : E₁, ∀ θ' ∈ C w', dist (w', θ') (w, θ) < δ →
        Metric.infDist θ' (lowerSolutionMapOn f C w') ≤
          Real.sqrt ((f w' θ' - lowerValueFnOn f C w') / c) := by
  obtain ⟨c, hc, δ, hδ, hbound⟩ := hqg
  refine ⟨c, hc, δ, hδ, fun w' θ' hθ' hdist ↦ ?_⟩
  have hsq : Metric.infDist θ' (lowerSolutionMapOn f C w') ^ 2 ≤
      (f w' θ' - lowerValueFnOn f C w') / c :=
    (le_div_iff₀' hc).2 (hbound w' θ' hθ' hdist)
  simpa [Real.sqrt_sq Metric.infDist_nonneg] using Real.sqrt_le_sqrt hsq

end RegularityPredicates

/-! ### Private Calculus and Variational Helpers -/

private lemma hasFDerivAt_uncurry_left
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) (w : E₁) (θ : E₂) :
    HasFDerivAt (fun w' ↦ g w' θ)
      ((fderiv ℝ (Function.uncurry g) (w, θ)).comp (.inl ℝ E₁ E₂)) w := by
  have h1 := ((hg.differentiable one_ne_zero) (w, θ)).hasFDerivAt.comp w
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) w θ)
  exact h1

private lemma hasFDerivAt_uncurry_right
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) (w : E₁) (θ : E₂) :
    HasFDerivAt (g w)
      ((fderiv ℝ (Function.uncurry g) (w, θ)).comp (.inr ℝ E₁ E₂)) θ := by
  have h1 := ((hg.differentiable one_ne_zero) (w, θ)).hasFDerivAt.comp θ
    (hasFDerivAt_prodMk_right w θ)
  exact h1

private lemma exists_lipschitzOnWith_ball_of_contDiff
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ → E₂ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F)) (w : E₁) (θ : E₂) :
    ∃ L : ℝ≥0, ∃ r > (0 : ℝ), LipschitzOnWith L (F w) (Metric.ball θ r) := by
  let D₂ : E₂ → (E₂ →L[ℝ] ℝ) := fun x ↦ (fderiv ℝ (Function.uncurry F) (w, x)).comp (.inr ℝ E₁ E₂)
  have hD₂_cont : Continuous D₂ :=
    ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip (.inr ℝ E₁ E₂)).continuous.comp
      ((hF.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1 hD₂_cont.continuousAt 1 zero_lt_one
  let L : ℝ≥0 := ⟨‖D₂ θ‖ + 1, by positivity⟩
  refine ⟨L, r, hr_pos, (convex_ball θ r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ (hasFDerivAt_uncurry_right hF w x).differentiableAt) fun x hx ↦ ?_⟩
  rw [(hasFDerivAt_uncurry_right hF w x).fderiv]
  change ‖D₂ x‖ ≤ ‖D₂ θ‖ + 1
  have hdist : dist (D₂ x) (D₂ θ) < 1 := hr hx
  rw [dist_eq_norm] at hdist
  linarith [norm_sub_norm_le (D₂ x) (D₂ θ)]

private lemma frechetNormalCone_comp_coderiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (DF : (E₁ × E₂) →L[ℝ] ℝ) :
    -(DF.comp (.inl ℝ E₁ E₂)).comp (.fst ℝ E₁ E₂) -
      (DF.comp (.inr ℝ E₁ E₂)).comp (.snd ℝ E₁ E₂) = -DF := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [sub_eq_add_neg, ← neg_add, ← DF.map_add]
  simp

/-! ### Value-Function Stability, Exact Penalization, and First-Order Optimality -/

section MainTheorems

/-- **Lower semicontinuity of the pessimistic two-level value function**: if
`θ ∈ pessimisticSolutionMapOn F f C w`, `lowerSolutionMapOn f C` is inner semicontinuous at
`(w, θ)`, `Function.uncurry F` is continuous at `(w, θ)`, and `F w' '' lowerSolutionMapOn f C w'`
is bounded above near `w`, then `twoLevelValueFnOn F f C` is lower semicontinuous at `w`. -/
theorem lowerSemicontinuousAt_twoLevelValueFnOn
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (hmem : θ ∈ pessimisticSolutionMapOn F f C w)
    (hisc : IsInnerSemicontinuousAt (lowerSolutionMapOn f C) w θ)
    (hF : ContinuousAt (Function.uncurry F) (w, θ))
    (hbdd : ∀ᶠ w' in 𝓝 w, BddAbove (F w' '' lowerSolutionMapOn f C w')) :
    LowerSemicontinuousAt (twoLevelValueFnOn F f C) w := by
  intro y hy
  rw [twoLevelValueFnOn_eq_of_mem hmem] at hy
  have hF_ev : ∀ᶠ p in 𝓝 (w, θ), y < Function.uncurry F p := hF.eventually (isOpen_Ioi.mem_nhds hy)
  obtain ⟨U₁, hU₁, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hF_ev
  obtain ⟨U₂, hU₂, hS⟩ := hisc V hV
  filter_upwards [Filter.inter_mem hU₁ hU₂, hbdd] with w' ⟨hw'₁, hw'₂⟩ hw'_bdd
  obtain ⟨θ', hθ'S, hθ'V⟩ := hS w' hw'₂
  exact lt_of_lt_of_le (hUV (Set.mk_mem_prod hw'₁ hθ'V)) (le_twoLevelValueFnOn_of_mem hw'_bdd hθ'S)

/-- **Exact penalization of the inner pessimistic problem** on a proper pseudometric space: if
`S := lowerSolutionMapOn f C w` is closed, `θ ∈ pessimisticSolutionMapOn F f C w`, `F w` is
`L`-Lipschitz on `C w ∩ Metric.ball θ r` (`r > 0`), and `f w` has a weak sharp minimum on `C w`
at `θ` with modulus `ρ ≥ 0`, then for every `lam ≥ L * ρ`, `θ` is a local maximizer of
`θ' ↦ F w θ' - lam * f w θ'` on `C w`. -/
theorem isLocalMaxOn_sub_mul_of_hasWeakSharpMinOn
    {E₁ E₂ : Type*} [PseudoMetricSpace E₂] [ProperSpace E₂]
    {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂} {L : ℝ≥0} {r ρ δ : ℝ} (lam : ℝ)
    (hclosed : IsClosed (lowerSolutionMapOn f C w))
    (hmem : θ ∈ pessimisticSolutionMapOn F f C w)
    (hr : 0 < r) (hLip : LipschitzOnWith L (F w) (C w ∩ Metric.ball θ r))
    (_hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hwsm : ∀ θ' ∈ C w, dist θ' θ < δ →
      Metric.infDist θ' (lowerSolutionMapOn f C w) ≤ ρ * (f w θ' - lowerValueFnOn f C w))
    (hlam : (L : ℝ) * ρ ≤ lam) :
    IsLocalMaxOn (fun θ' ↦ F w θ' - lam * f w θ') (C w) θ := by
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  let ε : ℝ := min (r / 2) δ
  have hε_pos : 0 < ε := lt_min (half_pos hr) hδ
  filter_upwards [Metric.ball_mem_nhds θ hε_pos] with θ' hθ'_ball hθ'C
  rw [Metric.mem_ball] at hθ'_ball
  have hθ'_δ : dist θ' θ < δ := hθ'_ball.trans_le (min_le_right _ _)
  have hθ'_r2 : dist θ' θ < r / 2 := hθ'_ball.trans_le (min_le_left _ _)
  have hθ'_r : θ' ∈ C w ∩ Metric.ball θ r := ⟨hθ'C, Metric.mem_ball.2 (by linarith)⟩
  let S : Set E₂ := lowerSolutionMapOn f C w
  have hS_ne : S.Nonempty := ⟨θ, hmem.1⟩
  obtain ⟨θs, hθs_mem, hθs_dist⟩ := hclosed.exists_infDist_eq_dist hS_ne θ'
  have hθ's_le : dist θ' θs ≤ dist θ' θ := hθs_dist ▸ Metric.infDist_le_dist_of_mem hmem.1
  have hθs_r : θs ∈ C w ∩ Metric.ball θ r := by
    refine ⟨hθs_mem.1, Metric.mem_ball.2 ?_⟩
    calc dist θs θ ≤ dist θs θ' + dist θ' θ := dist_triangle _ _ _
      _ = dist θ' θs + dist θ' θ := by rw [dist_comm]
      _ ≤ dist θ' θ + dist θ' θ := add_le_add hθ's_le le_rfl
      _ < r := by linarith
  have hF_lip : F w θ' - F w θs ≤ (L : ℝ) * Metric.infDist θ' S := by
    have hd := hLip.dist_le_mul θ' hθ'_r θs hθs_r
    rw [Real.dist_eq, ← hθs_dist] at hd
    exact (le_abs_self _).trans hd
  have hF_max : F w θs ≤ F w θ := hmem.2 hθs_mem
  have hf_val : lowerValueFnOn f C w = f w θ := lowerValueFnOn_eq_of_mem hmem.1
  have hf_min : f w θ ≤ f w θ' := hmem.1.2 hθ'C
  have hwsm' : Metric.infDist θ' S ≤ ρ * (f w θ' - f w θ) := by
    simpa [S, hf_val] using hwsm θ' hθ'C hθ'_δ
  have hdiff_F : F w θ' - F w θ ≤ (L : ℝ) * (ρ * (f w θ' - f w θ)) :=
    (sub_le_sub_left hF_max (F w θ')).trans
      (hF_lip.trans (mul_le_mul_of_nonneg_left hwsm' L.coe_nonneg))
  have hdiff_lam : F w θ' - F w θ ≤ lam * (f w θ' - f w θ) := by
    calc F w θ' - F w θ ≤ ((L : ℝ) * ρ) * (f w θ' - f w θ) := by linarith
      _ ≤ lam * (f w θ' - f w θ) := mul_le_mul_of_nonneg_right hlam (sub_nonneg.2 hf_min)
  change F w θ' - lam * f w θ' ≤ F w θ - lam * f w θ
  linarith

section NormedMain

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- **Constrained smooth inner KKT / normal-cone stationarity**: if `lowerSolutionMapOn f C w` is
closed, `θ ∈ pessimisticSolutionMapOn F f C w`, `f` has a weak sharp minimum on `C w` at `θ`
(e.g. from `HasUniformWeakSharpMinOnAt`), `Function.uncurry F` is $C^1$, and `f w` has Fréchet
derivative `Df_θ` at `θ`, then there exists `lam > 0` such that
`D_θ F(w, θ) - lam • Df_θ ∈ frechetNormalCone (C w) θ`. -/
theorem frechetNormalCone_sub_smul_of_mem_pessimisticSolutionMapOn
    [FiniteDimensional ℝ E₂]
    {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂} {Df_θ : E₂ →L[ℝ] ℝ}
    (hclosed : IsClosed (lowerSolutionMapOn f C w))
    (hmem : θ ∈ pessimisticSolutionMapOn F f C w)
    (hwsm : HasWeakSharpMinOnAt (f w) (C w) θ)
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hf_theta : HasFDerivAt (f w) Df_θ θ) :
    ∃ lam : ℝ, 0 < lam ∧
      (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂) - lam • Df_θ ∈
        VariationalAnalysis.frechetNormalCone (C w) θ := by
  obtain ⟨ρ, hρ, δ, hδ, hsharp⟩ := hwsm
  obtain ⟨L, r, hr, hLip⟩ := exists_lipschitzOnWith_ball_of_contDiff hF w θ
  let lam : ℝ := (L : ℝ) * ρ + 1
  have hlam_pos : 0 < lam := by positivity
  have hmax : IsLocalMaxOn (fun θ' ↦ F w θ' - lam * f w θ') (C w) θ :=
    isLocalMaxOn_sub_mul_of_hasWeakSharpMinOn lam hclosed hmem hr
      (hLip.mono Set.inter_subset_right) hρ hδ hsharp (by linarith)
  have hmin : IsLocalMinOn (fun θ' ↦ lam * f w θ' - F w θ') (C w) θ := by
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [hmax] with θ' hθ'
    linarith
  have hderiv : HasFDerivAt (fun θ' ↦ lam * f w θ' - F w θ')
      (lam • Df_θ - (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂)) θ :=
    (hf_theta.const_smul lam).sub (hasFDerivAt_uncurry_right hF w θ)
  have hcone := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    hmem.1.1 hmin hderiv
  rw [neg_sub] at hcone
  exact ⟨lam, hlam_pos, hcone⟩

/-- **Unconstrained nonsmooth inner subdifferential stationarity**: if `lowerSolutionMap f w` is
closed, `θ ∈ pessimisticSolutionMap F f w`, `f` has a uniform weak sharp minimum at `(w, θ)`, and
`Function.uncurry F` is $C^1$ (with no smoothness assumption on `f`), then there exist `lam > 0`
and `ξ ∈ frechetSubdiff (fun θ' ↦ (f w θ' : EReal)) θ` such that `D_θ F(w, θ) = lam • ξ`. -/
theorem exists_pos_mem_frechetSubdiff_of_mem_pessimisticSolutionMap
    [FiniteDimensional ℝ E₂]
    {F f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂}
    (hclosed : IsClosed (lowerSolutionMap f w))
    (hmem : θ ∈ pessimisticSolutionMap F f w)
    (hwsm : HasUniformWeakSharpMinAt f w θ)
    (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    ∃ lam : ℝ, 0 < lam ∧
      ∃ ξ ∈ VariationalAnalysis.frechetSubdiff (fun θ' ↦ (f w θ' : EReal)) θ,
        (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂) = lam • ξ := by
  have hclosed_on : IsClosed (lowerSolutionMapOn f (fun _ ↦ Set.univ) w) := by
    rwa [← lowerSolutionMap_eq_lowerSolutionMapOn_univ]
  have hmem_on : θ ∈ pessimisticSolutionMapOn F f (fun _ ↦ Set.univ) w := by
    rwa [← pessimisticSolutionMap_eq_pessimisticSolutionMapOn_univ]
  obtain ⟨ρ, hρ, δ, hδ, hsharp⟩ :=
    (hasUniformWeakSharpMinAt_iff_on_univ.1 hwsm).hasWeakSharpMinOnAt
  obtain ⟨L, r, hr, hLip⟩ := exists_lipschitzOnWith_ball_of_contDiff hF w θ
  let lam : ℝ := (L : ℝ) * ρ + 1
  have hlam_pos : 0 < lam := by positivity
  have hmax : IsLocalMaxOn (fun θ' ↦ F w θ' - lam * f w θ') Set.univ θ :=
    isLocalMaxOn_sub_mul_of_hasWeakSharpMinOn lam hclosed_on hmem_on hr
      (hLip.mono Set.inter_subset_right) hρ hδ hsharp (by linarith)
  have hmin : IsLocalMin (fun θ' ↦ ((lam * f w θ' : ℝ) : EReal) + ((-F w θ' : ℝ) : EReal)) θ := by
    have hmin_real : IsLocalMin (fun θ' ↦ lam * f w θ' - F w θ') θ := by
      rw [← isLocalMinOn_univ_iff, IsLocalMinOn, IsMinFilter]
      filter_upwards [hmax] with θ' hθ'
      linarith
    filter_upwards [hmin_real] with θ' hθ'
    norm_cast
  have h0 : (0 : E₂ →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff
        (fun θ' ↦ ((lam * f w θ' : ℝ) : EReal) + ((-F w θ' : ℝ) : EReal)) θ :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (by rw [← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [← EReal.coe_add]; exact EReal.coe_ne_top _) hmin
  have hDF_neg : HasFDerivAt (fun θ' ↦ -F w θ')
      (-((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂))) θ :=
    (hasFDerivAt_uncurry_right hF w θ).neg
  rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hDF_neg, zero_sub,
    neg_neg] at h0
  let DF_θ : E₂ →L[ℝ] ℝ := (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂)
  refine ⟨lam, hlam_pos, lam⁻¹ • DF_θ, ?_, ?_⟩
  · rw [VariationalAnalysis.mem_frechetSubdiff_iff]
    refine ⟨by simp, by simp, fun ε hε ↦ ?_⟩
    obtain ⟨-, -, hsub⟩ := VariationalAnalysis.mem_frechetSubdiff_iff.1 h0
    filter_upwards [hsub (lam * ε) (mul_pos hlam_pos hε)] with θ' hθ'
    simp only [EReal.toReal_coe] at hθ' ⊢
    norm_cast at hθ' ⊢
    have hmul : lam * (f w θ + (lam⁻¹ • DF_θ) (θ' - θ) - ε * ‖θ' - θ‖) ≤ lam * f w θ' := by
      calc lam * (f w θ + (lam⁻¹ • DF_θ) (θ' - θ) - ε * ‖θ' - θ‖)
          = lam * f w θ + DF_θ (θ' - θ) - (lam * ε) * ‖θ' - θ‖ := by
            simp only [smul_apply, smul_eq_mul]
            rw [mul_sub, mul_add, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
            ring
        _ ≤ lam * f w θ' := hθ'
    exact le_of_mul_le_mul_left hmul hlam_pos
  · rw [← mul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]

/-- **Unconditional coderivative necessary optimality for pessimistic bilevel minimizers**: if
`w` is a local minimizer of `twoLevelValueFnOn F f C`, `θ ∈ pessimisticSolutionMapOn F f C w`,
and `Function.uncurry F` has Fréchet derivative `DF` at `(w, θ)`, then
`-(DF.comp (.inl ℝ E₁ E₂))` belongs to
`regularCoderivative (pessimisticSolutionMapOn F f C) w θ (DF.comp (.inr ℝ E₁ E₂))`. -/
theorem coderivative_necessary_optimality_pessimisticOn
    {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂} {DF : (E₁ × E₂) →L[ℝ] ℝ}
    (hmem : θ ∈ pessimisticSolutionMapOn F f C w)
    (hF : HasFDerivAt (Function.uncurry F) DF (w, θ))
    (hmin : IsLocalMin (twoLevelValueFnOn F f C) w) :
    -(DF.comp (.inl ℝ E₁ E₂)) ∈
      VariationalAnalysis.regularCoderivative (pessimisticSolutionMapOn F f C) w θ
        (DF.comp (.inr ℝ E₁ E₂)) := by
  have hmin_on : IsLocalMinOn (Function.uncurry F)
      (SetValuedMap.graph (pessimisticSolutionMapOn F f C)) (w, θ) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    obtain ⟨U, hU, hle⟩ := eventually_iff_exists_mem.1 hmin
    refine Filter.mem_of_superset (mem_nhds_prod_iff.2 ⟨U, hU, Set.univ, Filter.univ_mem,
      Subset.rfl⟩) ?_
    rintro ⟨w', θ'⟩ ⟨hw', -⟩ hmem'
    change F w θ ≤ F w' θ'
    rw [← twoLevelValueFnOn_eq_of_mem hmem, ← twoLevelValueFnOn_eq_of_mem hmem']
    exact hle w' hw'
  have hmem_gph : (w, θ) ∈ SetValuedMap.graph (pessimisticSolutionMapOn F f C) := hmem
  have hcone := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    hmem_gph hmin_on hF
  rw [VariationalAnalysis.mem_regularCoderivative_iff]
  change (-(DF.comp (.inl ℝ E₁ E₂))).comp (.fst ℝ E₁ E₂) -
      (DF.comp (.inr ℝ E₁ E₂)).comp (.snd ℝ E₁ E₂) ∈
    VariationalAnalysis.frechetNormalCone (SetValuedMap.graph (pessimisticSolutionMapOn F f C))
      (w, θ)
  rwa [ContinuousLinearMap.neg_comp, frechetNormalCone_comp_coderiv]

/-- **First-order KKT and coderivative necessary optimality for constrained pessimistic bilevel
programs**: at a local minimizer `w` of `twoLevelValueFnOn F f C`, if `lowerSolutionMapOn f C w` is
closed, `θ ∈ pessimisticSolutionMapOn F f C w`, `f` has a uniform weak sharp minimum on `C` at
`(w, θ)`, `Function.uncurry F` is $C^1$, and `f w` has Fréchet derivative `Df_θ` at `θ`, then
`-D_w F(w, θ) ∈ limitingCoderivative (pessimisticSolutionMapOn F f C) w θ (D_θ F(w, θ))` and
there exists `lam > 0` with `D_θ F(w, θ) - lam • Df_θ ∈ limitingNormalCone (C w) θ`. -/
theorem necessary_optimality_pessimisticOn
    [FiniteDimensional ℝ E₂]
    {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂} {Df_θ : E₂ →L[ℝ] ℝ}
    (hclosed : IsClosed (lowerSolutionMapOn f C w))
    (hmem : θ ∈ pessimisticSolutionMapOn F f C w)
    (hwsm : HasUniformWeakSharpMinOnAt f C w θ)
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hf_theta : HasFDerivAt (f w) Df_θ θ)
    (hmin : IsLocalMin (twoLevelValueFnOn F f C) w) :
    -((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ E₁ E₂)) ∈
        VariationalAnalysis.limitingCoderivative (pessimisticSolutionMapOn F f C) w θ
          ((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂)) ∧
      ∃ lam : ℝ, 0 < lam ∧
        (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂) - lam • Df_θ ∈
          VariationalAnalysis.limitingNormalCone (C w) θ := by
  have hcod := VariationalAnalysis.regularCoderivative_subset_limitingCoderivative _ _ _ _
    (coderivative_necessary_optimality_pessimisticOn hmem
      ((hF.differentiable one_ne_zero) (w, θ)).hasFDerivAt hmin)
  obtain ⟨lam, hlam, hnorm⟩ :=
    frechetNormalCone_sub_smul_of_mem_pessimisticSolutionMapOn
      hclosed hmem hwsm.hasWeakSharpMinOnAt hF hf_theta
  exact ⟨hcod, lam, hlam, VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone _ _ hnorm⟩

/-- **First-order subdifferential and coderivative necessary optimality for unconstrained nonsmooth
pessimistic bilevel programs**: at a local minimizer `w` of `twoLevelValueFn F f`, if
`lowerSolutionMap f w` is closed, `θ ∈ pessimisticSolutionMap F f w`, `f` has a uniform weak sharp
minimum at `(w, θ)`, and `Function.uncurry F` is $C^1$, then
`-D_w F(w, θ) ∈ limitingCoderivative (pessimisticSolutionMap F f) w θ (D_θ F(w, θ))` and there
exist `lam > 0` and `ξ ∈ limitingSubdiff (fun θ' ↦ (f w θ' : EReal)) θ` such that
`D_θ F(w, θ) = lam • ξ`. -/
theorem necessary_optimality_pessimistic_nonsmooth
    [FiniteDimensional ℝ E₂]
    {F f : E₁ → E₂ → ℝ} {w : E₁} {θ : E₂}
    (hclosed : IsClosed (lowerSolutionMap f w))
    (hmem : θ ∈ pessimisticSolutionMap F f w)
    (hwsm : HasUniformWeakSharpMinAt f w θ)
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hmin : IsLocalMin (twoLevelValueFn F f) w) :
    -((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ E₁ E₂)) ∈
        VariationalAnalysis.limitingCoderivative (pessimisticSolutionMap F f) w θ
          ((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂)) ∧
      ∃ lam : ℝ, 0 < lam ∧
        ∃ ξ ∈ VariationalAnalysis.limitingSubdiff (fun θ' ↦ (f w θ' : EReal)) θ,
          (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂) = lam • ξ := by
  have hmem_on : θ ∈ pessimisticSolutionMapOn F f (fun _ ↦ Set.univ) w := by
    rwa [← pessimisticSolutionMap_eq_pessimisticSolutionMapOn_univ]
  have hmin_on : IsLocalMin (twoLevelValueFnOn F f (fun _ ↦ Set.univ)) w := by
    have hfn : twoLevelValueFn F f = twoLevelValueFnOn F f (fun _ ↦ Set.univ) :=
      funext (twoLevelValueFn_eq_twoLevelValueFnOn_univ F f)
    rwa [← hfn]
  have hcod := VariationalAnalysis.regularCoderivative_subset_limitingCoderivative _ _ _ _
    (coderivative_necessary_optimality_pessimisticOn hmem_on
      ((hF.differentiable one_ne_zero) (w, θ)).hasFDerivAt hmin_on)
  have hcod' : -((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ E₁ E₂)) ∈
      VariationalAnalysis.limitingCoderivative (pessimisticSolutionMap F f) w θ
        ((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂)) := by
    have hmap : pessimisticSolutionMap F f = pessimisticSolutionMapOn F f (fun _ ↦ Set.univ) :=
      funext (pessimisticSolutionMap_eq_pessimisticSolutionMapOn_univ F f)
    rwa [hmap]
  obtain ⟨lam, hlam, ξ, hξ, heq⟩ :=
    exists_pos_mem_frechetSubdiff_of_mem_pessimisticSolutionMap hclosed hmem hwsm hF
  exact ⟨hcod', lam, hlam, ξ,
    VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ hξ, heq⟩

/-- **Envelope Fréchet differentiability of `twoLevelValueFnOn`** under locally stable lower-level
solution sets: if `θ ∈ pessimisticSolutionMapOn F f C w`, `pessimisticSolutionMapOn F f C` is
inner semicontinuous at `(w, θ)`, `θ ∈ lowerSolutionMapOn f C w'` for `w'` near `w`, every
`(w', θ')` near `(w, θ)` with `θ' ∈ pessimisticSolutionMapOn F f C w'` satisfies
`θ' ∈ lowerSolutionMapOn f C w`, and `Function.uncurry F` is $C^1$, then `twoLevelValueFnOn F f C`
is Fréchet differentiable at `w` with derivative `D_w F(w, θ)`. -/
theorem hasFDerivAt_twoLevelValueFnOn_of_locallyConstant
    {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (hmem : θ ∈ pessimisticSolutionMapOn F f C w)
    (hisc : IsInnerSemicontinuousAt (pessimisticSolutionMapOn F f C) w θ)
    (hθ_near : ∀ᶠ w' in 𝓝 w, θ ∈ lowerSolutionMapOn f C w')
    (hθs_near : ∀ᶠ p in 𝓝 (w, θ),
      p.2 ∈ pessimisticSolutionMapOn F f C p.1 → p.2 ∈ lowerSolutionMapOn f C w)
    (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    HasFDerivAt (twoLevelValueFnOn F f C)
      ((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ E₁ E₂)) w := by
  let DF : (E₁ × E₂) →L[ℝ] ℝ := fderiv ℝ (Function.uncurry F) (w, θ)
  let L₁ : E₁ →L[ℝ] ℝ := DF.comp (.inl ℝ E₁ E₂)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε_pos ↦ ?_
  let G : E₁ × E₂ → ℝ := fun p ↦ Function.uncurry F p - DF p
  have hG_diff : ∀ p, DifferentiableAt ℝ G p :=
    fun p ↦ ((hF.differentiable one_ne_zero) p).sub (DF.differentiable p)
  have hG_fderiv : ∀ p, fderiv ℝ G p = fderiv ℝ (Function.uncurry F) p - DF := fun p ↦
    (((hF.differentiable one_ne_zero) p).hasFDerivAt.sub (DF.hasFDerivAt)).fderiv
  obtain ⟨η, hη_pos, hη_ball⟩ :=
    Metric.continuousAt_iff.1 (hF.continuous_fderiv one_ne_zero).continuousAt ε hε_pos
  have hG_mvt : ∀ p₁ ∈ Metric.ball (w, θ) η, ∀ p₂ ∈ Metric.ball (w, θ) η,
      ‖Function.uncurry F p₂ - Function.uncurry F p₁ - DF (p₂ - p₁)‖ ≤ ε * ‖p₂ - p₁‖ := by
    intro p₁ hp₁ p₂ hp₂
    have hsub_eq : Function.uncurry F p₂ - Function.uncurry F p₁ - DF (p₂ - p₁) = G p₂ - G p₁ := by
      simp [G, map_sub]; ring
    rw [hsub_eq]
    refine (convex_ball (w, θ) η).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ hG_diff p) (fun p hp ↦ ?_) hp₁ hp₂
    rw [hG_fderiv p, ← dist_eq_norm]
    exact (hη_ball hp).le
  obtain ⟨U₁, hU₁, hθ_U₁⟩ := eventually_iff_exists_mem.1 hθ_near
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.1 hU₁
  obtain ⟨U₂, hU₂, V₂, hV₂, hUV₂⟩ := mem_nhds_prod_iff.1 hθs_near
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.1 hU₂
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.1 hV₂
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := (isInnerSemicontinuousAt_iff_metric.1 hisc)
    (min η r₂) (lt_min hη_pos hr₂_pos)
  let r : ℝ := min r₀ (min η (min δ₁ δ₂))
  have hr_pos : 0 < r := lt_min hr₀_pos (lt_min hη_pos (lt_min hδ₁_pos hδ₂_pos))
  filter_upwards [Metric.ball_mem_nhds (0 : E₁) hr_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  let w' : E₁ := w + h
  have hw'w : dist w' w = ‖h‖ := by simp [w', dist_eq_norm]
  have hw'_r₀ : w' ∈ Metric.ball w r₀ :=
    Metric.mem_ball.2 (hw'w ▸ hh.trans_le (min_le_left _ _))
  have hw'_η : dist w' w < η :=
    hw'w ▸ hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hw'_δ₁ : w' ∈ Metric.ball w δ₁ :=
    Metric.mem_ball.2 (hw'w ▸ hh.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hw'_δ₂ : w' ∈ Metric.ball w δ₂ :=
    Metric.mem_ball.2 (hw'w ▸ hh.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨θs, hθs_mem, hθs_dist⟩ := hr₀ w' hw'_r₀
  have hθs_η : dist θs θ < η := hθs_dist.trans_le (min_le_left _ _)
  have hθs_r₂ : θs ∈ Metric.ball θ r₂ := Metric.mem_ball.2 (hθs_dist.trans_le (min_le_right _ _))
  have hval_w : twoLevelValueFnOn F f C w = F w θ := twoLevelValueFnOn_eq_of_mem hmem
  have hval_w' : twoLevelValueFnOn F f C w' = F w' θs := twoLevelValueFnOn_eq_of_mem hθs_mem
  have hθ_low_w' : θ ∈ lowerSolutionMapOn f C w' := hθ_U₁ w' (hδ₁ hw'_δ₁)
  have hθs_low_w : θs ∈ lowerSolutionMapOn f C w :=
    hUV₂ (Set.mk_mem_prod (hδ₂ hw'_δ₂) (hr₂ hθs_r₂)) hθs_mem
  have hbdd_w' : BddAbove (F w' '' lowerSolutionMapOn f C w') :=
    ⟨F w' θs, by rintro y ⟨θ', hθ', rfl⟩; exact hθs_mem.2 hθ'⟩
  have hlow_bd : F w' θ ≤ twoLevelValueFnOn F f C w' :=
    le_twoLevelValueFnOn_of_mem hbdd_w' hθ_low_w'
  have hup_bd : F w θs ≤ F w θ := hmem.2 hθs_low_w
  have hwθ_ball : (w, θ) ∈ Metric.ball (w, θ) η := Metric.mem_ball_self hη_pos
  have hw'θ_ball : (w', θ) ∈ Metric.ball (w, θ) η :=
    Metric.mem_ball.2 (Prod.dist_eq.trans_lt (max_lt hw'_η (by simp [hη_pos])))
  have hwθs_ball : (w, θs) ∈ Metric.ball (w, θ) η :=
    Metric.mem_ball.2 (Prod.dist_eq.trans_lt (max_lt (by simp [hη_pos]) hθs_η))
  have hw'θs_ball : (w', θs) ∈ Metric.ball (w, θ) η :=
    Metric.mem_ball.2 (Prod.dist_eq.trans_lt (max_lt hw'_η hθs_η))
  have hDF_inl : DF (h, (0 : E₂)) = L₁ h := rfl
  have hmvt_low : ‖F w' θ - F w θ - L₁ h‖ ≤ ε * ‖h‖ := by
    have hdiff_p : (w', θ) - (w, θ) = (h, (0 : E₂)) := by ext <;> simp [w']
    have hnorm_p : ‖(w', θ) - (w, θ)‖ = ‖h‖ := by rw [hdiff_p, Prod.norm_def]; simp
    have hm := hG_mvt (w, θ) hwθ_ball (w', θ) hw'θ_ball
    rw [hdiff_p, hDF_inl] at hm
    simpa [Function.uncurry, hnorm_p] using hm
  have hmvt_up : ‖F w' θs - F w θs - L₁ h‖ ≤ ε * ‖h‖ := by
    have hdiff_p : (w', θs) - (w, θs) = (h, (0 : E₂)) := by ext <;> simp [w']
    have hnorm_p : ‖(w', θs) - (w, θs)‖ = ‖h‖ := by rw [hdiff_p, Prod.norm_def]; simp
    have hm := hG_mvt (w, θs) hwθs_ball (w', θs) hw'θs_ball
    rw [hdiff_p, hDF_inl] at hm
    simpa [Function.uncurry, hnorm_p] using hm
  have h1 : -(ε * ‖h‖) ≤ F w' θ - F w θ - L₁ h := by
    linarith [neg_abs_le (F w' θ - F w θ - L₁ h), Real.norm_eq_abs (F w' θ - F w θ - L₁ h)]
  have h2 : F w' θs - F w θs - L₁ h ≤ ε * ‖h‖ := by
    linarith [le_abs_self (F w' θs - F w θs - L₁ h), Real.norm_eq_abs (F w' θs - F w θs - L₁ h)]
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · change -(ε * ‖h‖) ≤ twoLevelValueFnOn F f C w' - twoLevelValueFnOn F f C w - L₁ h
    linarith
  · change twoLevelValueFnOn F f C w' - twoLevelValueFnOn F f C w - L₁ h ≤ ε * ‖h‖
    linarith

/-- **Envelope Fréchet differentiability under local equality of solution sets**: if there exists
`V ∈ 𝓝 θ` such that `lowerSolutionMapOn f C w' ∩ V = lowerSolutionMapOn f C w ∩ V` for `w'` near
`w`, then `twoLevelValueFnOn F f C` is Fréchet differentiable at `w` with derivative
`D_w F(w, θ)` whenever `θ ∈ pessimisticSolutionMapOn F f C w`, `pessimisticSolutionMapOn F f C` is
inner semicontinuous at `(w, θ)`, and `Function.uncurry F` is $C^1$. -/
theorem hasFDerivAt_twoLevelValueFnOn_of_nhds_eq
    {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (hmem : θ ∈ pessimisticSolutionMapOn F f C w)
    (hisc : IsInnerSemicontinuousAt (pessimisticSolutionMapOn F f C) w θ)
    (heq : ∃ V ∈ 𝓝 θ, ∀ᶠ w' in 𝓝 w,
      lowerSolutionMapOn f C w' ∩ V = lowerSolutionMapOn f C w ∩ V)
    (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    HasFDerivAt (twoLevelValueFnOn F f C)
      ((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ E₁ E₂)) w := by
  obtain ⟨V, hV, hV_eq⟩ := heq
  refine hasFDerivAt_twoLevelValueFnOn_of_locallyConstant hmem hisc ?_ ?_ hF
  · filter_upwards [hV_eq] with w' hw'
    have h1 : θ ∈ lowerSolutionMapOn f C w ∩ V := ⟨hmem.1, mem_of_mem_nhds hV⟩
    rw [← hw'] at h1
    exact h1.1
  · obtain ⟨U, hU, hUV⟩ := eventually_iff_exists_mem.1 hV_eq
    refine Filter.mem_of_superset (mem_nhds_prod_iff.2 ⟨U, hU, V, hV, Subset.rfl⟩) ?_
    rintro ⟨w', θ'⟩ ⟨hw', hθ'V⟩ hθ'p
    have h1 : θ' ∈ lowerSolutionMapOn f C w' ∩ V := ⟨hθ'p.1, hθ'V⟩
    rw [hUV w' hw'] at h1
    exact h1.1

/-- **First-order stationarity under locally stable solution sets**: under the hypotheses of
`hasFDerivAt_twoLevelValueFnOn_of_locallyConstant` and local minimality of `w` for
`twoLevelValueFnOn F f C`, we have `D_w F(w, θ) = 0` and
`D_θ F(w, θ) ∈ frechetNormalCone (lowerSolutionMapOn f C w) θ`; if moreover `E₂` is
finite-dimensional, `lowerSolutionMapOn f C w` is closed, `f w` has a weak sharp minimum on
`C w` at `θ`, and `HasFDerivAt (f w) Df_θ θ`, then there exists `lam > 0` with
`D_θ F(w, θ) - lam • Df_θ ∈ frechetNormalCone (C w) θ`. -/
theorem necessary_optimality_pessimisticOn_of_locallyConstant
    [FiniteDimensional ℝ E₂]
    {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂} {Df_θ : E₂ →L[ℝ] ℝ}
    (hclosed : IsClosed (lowerSolutionMapOn f C w))
    (hmem : θ ∈ pessimisticSolutionMapOn F f C w)
    (hisc : IsInnerSemicontinuousAt (pessimisticSolutionMapOn F f C) w θ)
    (hθ_near : ∀ᶠ w' in 𝓝 w, θ ∈ lowerSolutionMapOn f C w')
    (hθs_near : ∀ᶠ p in 𝓝 (w, θ),
      p.2 ∈ pessimisticSolutionMapOn F f C p.1 → p.2 ∈ lowerSolutionMapOn f C w)
    (hwsm : HasWeakSharpMinOnAt (f w) (C w) θ)
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hf_theta : HasFDerivAt (f w) Df_θ θ)
    (hmin : IsLocalMin (twoLevelValueFnOn F f C) w) :
    (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ E₁ E₂) = 0 ∧
      (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂) ∈
        VariationalAnalysis.frechetNormalCone (lowerSolutionMapOn f C w) θ ∧
      ∃ lam : ℝ, 0 < lam ∧
        (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂) - lam • Df_θ ∈
          VariationalAnalysis.frechetNormalCone (C w) θ := by
  have hDF_w : (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ E₁ E₂) = 0 :=
    hmin.hasFDerivAt_eq_zero
      (hasFDerivAt_twoLevelValueFnOn_of_locallyConstant hmem hisc hθ_near hθs_near hF)
  have hmin_negF : IsLocalMinOn (fun θ' ↦ -F w θ') (lowerSolutionMapOn f C w) θ := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun θ' hθ' ↦ ?_
    have hle : F w θ' ≤ F w θ := hmem.2 hθ'
    change -F w θ ≤ -F w θ'
    linarith
  have hDF_θ_cone : (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂) ∈
      VariationalAnalysis.frechetNormalCone (lowerSolutionMapOn f C w) θ := by
    have hneg := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      hmem.1 hmin_negF (hasFDerivAt_uncurry_right hF w θ).neg
    rwa [neg_neg] at hneg
  obtain ⟨lam, hlam, hKKT⟩ :=
    frechetNormalCone_sub_smul_of_mem_pessimisticSolutionMapOn hclosed hmem hwsm hF hf_theta
  exact ⟨hDF_w, hDF_θ_cone, lam, hlam, hKKT⟩

end NormedMain

end MainTheorems

section InnerProduct

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- **Gradient-form necessary optimality conditions for constrained pessimistic bilevel programs**
on real Hilbert spaces (`E₂` finite-dimensional): under the hypotheses of
`necessary_optimality_pessimisticOn`, `-gradient (fun w' ↦ F w' θ) w` lies in the primal inner
limiting coderivative of `pessimisticSolutionMapOn F f C` at `(w, θ)` evaluated at
`gradient (fun θ' ↦ F w θ') θ`, and there exists `lam > 0` such that
`gradient (fun θ' ↦ F w θ') θ - lam • gradient (fun θ' ↦ f w θ') θ` lies in
`innerLimitingNormalCone (C w) θ`. -/
theorem gradient_necessary_optimality_pessimisticOn
    {F f : E₁ → E₂ → ℝ} {C : E₁ → Set E₂} {w : E₁} {θ : E₂}
    (hclosed : IsClosed (lowerSolutionMapOn f C w))
    (hmem : θ ∈ pessimisticSolutionMapOn F f C w)
    (hwsm : HasUniformWeakSharpMinOnAt f C w θ)
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hf_theta : DifferentiableAt ℝ (f w) θ)
    (hmin : IsLocalMin (twoLevelValueFnOn F f C) w) :
    -gradient (fun w' ↦ F w' θ) w ∈
        VariationalAnalysis.innerLimitingCoderivative (pessimisticSolutionMapOn F f C) w θ
          (gradient (fun θ' ↦ F w θ') θ) ∧
      ∃ lam : ℝ, 0 < lam ∧
        gradient (fun θ' ↦ F w θ') θ - lam • gradient (fun θ' ↦ f w θ') θ ∈
          VariationalAnalysis.innerLimitingNormalCone (C w) θ := by
  obtain ⟨hcod, lam, hlam, hcone⟩ := necessary_optimality_pessimisticOn hclosed hmem hwsm hF
    hf_theta.hasFDerivAt hmin
  have hgw_f : fderiv ℝ (fun w' ↦ F w' θ) w =
      (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ E₁ E₂) :=
    (hasFDerivAt_uncurry_left hF w θ).fderiv
  have hgθF_f : fderiv ℝ (fun θ' ↦ F w θ') θ =
      (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂) :=
    (hasFDerivAt_uncurry_right hF w θ).fderiv
  have hgw : innerSL ℝ (gradient (fun w' ↦ F w' θ) w) =
      (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ E₁ E₂) := by
    ext v; simp [gradient, hgw_f]
  have hgθF : innerSL ℝ (gradient (fun θ' ↦ F w θ') θ) =
      (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ E₁ E₂) := by
    ext v; simp [gradient, hgθF_f]
  have hgθf : innerSL ℝ (gradient (fun θ' ↦ f w θ') θ) = fderiv ℝ (f w) θ := by
    ext v; simp [gradient]
  refine ⟨?_, lam, hlam, ?_⟩
  · rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff, map_neg, hgw, hgθF]
    exact hcod
  · rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff, map_sub, map_smul, hgθF, hgθf]
    exact hcone

end InnerProduct

/-! ### Non-Vacuity and Non-Degeneracy Examples -/

section Examples

-- 1. Constrained C¹ boundary minimizer with singleton S(w) = {w} and non-vanishing derivatives
-- (D_w F = -1 ≠ 0, D_θ F = 1 ≠ 0, D_θ f = 1 ≠ 0, lam = 0 fails, lam = 1 > 0 works).
example :
    ∃ (F f : ℝ → ℝ → ℝ) (C : ℝ → Set ℝ) (w θ : ℝ),
      lowerSolutionMapOn f C w = {w} ∧
      IsClosed (lowerSolutionMapOn f C w) ∧
      θ ∈ pessimisticSolutionMapOn F f C w ∧
      HasUniformWeakSharpMinOnAt f C w θ ∧
      ContDiff ℝ 1 (Function.uncurry F) ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧
      IsLocalMin (twoLevelValueFnOn F f C) w ∧
      (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ ℝ ℝ) ≠ 0 ∧
      fderiv ℝ (f w) θ ≠ 0 ∧
      ((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ ℝ ℝ) -
        (0 : ℝ) • fderiv ℝ (f w) θ ∉ VariationalAnalysis.limitingNormalCone (C w) θ) := by
  let F : ℝ → ℝ → ℝ := fun w θ ↦ θ + w ^ 2
  let f : ℝ → ℝ → ℝ := fun w θ ↦ θ - w
  let C : ℝ → Set ℝ := fun w ↦ Set.Ici w
  have hlow_eq : ∀ w', lowerSolutionMapOn f C w' = {w'} := fun w' ↦ by
    ext θ'; simp only [mem_lowerSolutionMapOn_iff_forall, Set.mem_singleton_iff]
    refine ⟨fun ⟨hge, hmin⟩ ↦ le_antisymm (by linarith [hmin w' le_rfl]) hge, fun h ↦ ?_⟩
    subst θ'
    refine ⟨le_rfl, fun θ'' hθ'' ↦ ?_⟩
    change w' ≤ θ'' at hθ''
    dsimp [f]; linarith
  have hval_eq : ∀ w', lowerValueFnOn f C w' = 0 := fun w' ↦ by
    have := lowerValueFnOn_eq_of_mem (by simp [hlow_eq] : w' ∈ lowerSolutionMapOn f C w')
    simpa [f] using this
  have hmem : (-1 / 2 : ℝ) ∈ pessimisticSolutionMapOn F f C (-1 / 2) := by
    refine ⟨by simp [hlow_eq], fun θ' hθ' ↦ ?_⟩
    simp only [hlow_eq, Set.mem_singleton_iff] at hθ'; subst hθ'; exact le_rfl
  have hwsm : HasUniformWeakSharpMinOnAt f C (-1 / 2) (-1 / 2) := by
    refine ⟨1, zero_le_one, 1, zero_lt_one, fun w' θ' hθ' _ ↦ ?_⟩
    rw [hlow_eq, hval_eq, Metric.infDist_singleton, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hθ')]
    simp [f]
  have hF : ContDiff ℝ 1 (Function.uncurry F) := contDiff_snd.add (contDiff_fst.pow 2)
  have hf : ContDiff ℝ 1 (Function.uncurry f) := contDiff_snd.sub contDiff_fst
  have hmin : IsLocalMin (twoLevelValueFnOn F f C) (-1 / 2) :=
    Filter.Eventually.of_forall fun w' ↦ by
      have hp' : w' ∈ pessimisticSolutionMapOn F f C w' := by
        refine ⟨by simp [hlow_eq], fun θ' hθ' ↦ ?_⟩
        simp only [hlow_eq, Set.mem_singleton_iff] at hθ'; subst hθ'; exact le_rfl
      rw [twoLevelValueFnOn_eq_of_mem hmem, twoLevelValueFnOn_eq_of_mem hp']
      dsimp [F]; nlinarith [sq_nonneg (w' + 1 / 2)]
  have hDF_θ : (fderiv ℝ (Function.uncurry F) (-1 / 2, -1 / 2)).comp (.inr ℝ ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    have h1 : HasFDerivAt (F (-1 / 2)) (ContinuousLinearMap.id ℝ ℝ) (-1 / 2) := by
      simpa [F] using (hasFDerivAt_id (-1 / 2 : ℝ)).add_const ((-1 / 2 : ℝ) ^ 2)
    rw [← (hasFDerivAt_uncurry_right hF (-1 / 2) (-1 / 2)).fderiv, h1.fderiv]
  have hDf_θ : fderiv ℝ (f (-1 / 2)) (-1 / 2) = ContinuousLinearMap.id ℝ ℝ := by
    have h1 : HasFDerivAt (f (-1 / 2)) (ContinuousLinearMap.id ℝ ℝ) (-1 / 2) := by
      simpa [f] using (hasFDerivAt_id (-1 / 2 : ℝ)).sub_const (-1 / 2 : ℝ)
    exact h1.fderiv
  refine ⟨F, f, C, -1 / 2, -1 / 2, hlow_eq _, by rw [hlow_eq]; exact isClosed_singleton,
    hmem, hwsm, hF, hf, hmin, by rw [hDF_θ]; exact one_ne_zero, by rw [hDf_θ]; exact one_ne_zero,
    fun hc ↦ ?_⟩
  rw [hDF_θ, zero_smul, sub_zero] at hc
  obtain ⟨u, η, hη, hu, hlim⟩ := VariationalAnalysis.mem_limitingNormalCone_iff.1 hc
  have hle : ∀ n, η n 1 ≤ 0 := fun n ↦ by
    have hn := (VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 (hη n)).2
    have hle1 : ∀ ε > (0 : ℝ), η n 1 ≤ ε := fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := hn ε hε
      let t := min (δ / 2) 1
      have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
      have hmem_C : u n + t ∈ C (-1 / 2) := by
        have := (hη n).1
        change -1 / 2 ≤ u n at this
        change -1 / 2 ≤ u n + t
        linarith
      have hbd := hball (u n + t) hmem_C (by
        rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ht_pos] at hbd
      have h_eta : η n t = t * η n 1 := by
        calc η n t = η n (t • (1 : ℝ)) := by simp
          _ = t * η n 1 := by rw [map_smul, smul_eq_mul]
      have hmul_le : η n 1 * t ≤ ε * t := by linarith
      exact le_of_mul_le_mul_right hmul_le ht_pos
    exact le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle1 ε hε
  have h1 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto' ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _ |>.comp
      hlim) tendsto_const_nhds hle
  linarith

-- 2. Unconstrained nonsmooth weak sharp minimum with singleton S(w) = {w}.
example :
    ∃ (F f : ℝ → ℝ → ℝ) (w θ : ℝ),
      lowerSolutionMap f w = {w} ∧
      IsClosed (lowerSolutionMap f w) ∧
      θ ∈ pessimisticSolutionMap F f w ∧
      HasUniformWeakSharpMinAt f w θ ∧
      ContDiff ℝ 1 (Function.uncurry F) ∧
      IsLocalMin (twoLevelValueFn F f) w := by
  let F : ℝ → ℝ → ℝ := fun w θ ↦ θ + w ^ 2
  let f : ℝ → ℝ → ℝ := fun w θ ↦ |θ - w|
  have hlow_eq : ∀ w', lowerSolutionMap f w' = {w'} := fun w' ↦ by
    ext θ'; rw [mem_lowerSolutionMap_iff_forall, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h θ'' ↦ ?_⟩
    · have hle := h w'; simp only [f, sub_self, abs_zero] at hle
      exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)
    · rw [h]; simp [f, abs_nonneg]
  have hval_eq : ∀ w', lowerValueFn f w' = 0 := fun w' ↦ by
    have := lowerValueFn_eq_of_mem (by simp [hlow_eq] : w' ∈ lowerSolutionMap f w')
    simpa [f] using this
  have hmem : (-1 / 2 : ℝ) ∈ pessimisticSolutionMap F f (-1 / 2) := by
    refine ⟨by simp [hlow_eq], fun θ' hθ' ↦ ?_⟩
    simp only [hlow_eq, Set.mem_singleton_iff] at hθ'; subst hθ'; exact le_rfl
  have hwsm : HasUniformWeakSharpMinAt f (-1 / 2) (-1 / 2) := by
    refine ⟨1, zero_le_one, 1, zero_lt_one, fun w' θ' _ ↦ ?_⟩
    rw [hlow_eq, hval_eq, Metric.infDist_singleton, Real.dist_eq]
    simp [f]
  have hF : ContDiff ℝ 1 (Function.uncurry F) := contDiff_snd.add (contDiff_fst.pow 2)
  have hmin : IsLocalMin (twoLevelValueFn F f) (-1 / 2) := Filter.Eventually.of_forall fun w' ↦ by
    have hp' : w' ∈ pessimisticSolutionMap F f w' := by
      refine ⟨by simp [hlow_eq], fun θ' hθ' ↦ ?_⟩
      simp only [hlow_eq, Set.mem_singleton_iff] at hθ'; subst hθ'; exact le_rfl
    rw [twoLevelValueFn_eq_of_mem hmem, twoLevelValueFn_eq_of_mem hp']
    dsimp [F]; nlinarith [sq_nonneg (w' + 1 / 2)]
  exact ⟨F, f, -1 / 2, -1 / 2, hlow_eq _, by rw [hlow_eq]; exact isClosed_singleton,
    hmem, hwsm, hF, hmin⟩

-- 3. Unconstrained C¹ quadratic growth with singleton S(w) = {w} and non-vanishing D_θ F.
example :
    ∃ (F f : ℝ → ℝ → ℝ) (w θ : ℝ),
      lowerSolutionMap f w = {w} ∧
      θ ∈ pessimisticSolutionMap F f w ∧
      HasUniformQuadraticGrowthOnAt f (fun _ ↦ Set.univ) w θ ∧
      ContDiff ℝ 1 (Function.uncurry F) ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧
      IsLocalMin (twoLevelValueFn F f) w ∧
      (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ ℝ ℝ) ≠ 0 := by
  let F : ℝ → ℝ → ℝ := fun w θ ↦ θ + w ^ 2
  let f : ℝ → ℝ → ℝ := fun w θ ↦ (θ - w) ^ 2
  have hlow_eq : ∀ w', lowerSolutionMap f w' = {w'} := fun w' ↦ by
    ext θ'; rw [mem_lowerSolutionMap_iff_forall, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h θ'' ↦ ?_⟩
    · have hle := h w'; simp only [f, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hle
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _)))
    · rw [h]; simp [f, sq_nonneg]
  have hval_eq : ∀ w', lowerValueFnOn f (fun _ ↦ Set.univ) w' = 0 := fun w' ↦ by
    have := lowerValueFnOn_eq_of_mem
      (by simp [← lowerSolutionMap_eq_lowerSolutionMapOn_univ, hlow_eq] :
        w' ∈ lowerSolutionMapOn f (fun _ ↦ Set.univ) w')
    simpa [f] using this
  have hmem : (-1 / 2 : ℝ) ∈ pessimisticSolutionMap F f (-1 / 2) := by
    refine ⟨by simp [hlow_eq], fun θ' hθ' ↦ ?_⟩
    simp only [hlow_eq, Set.mem_singleton_iff] at hθ'; subst hθ'; exact le_rfl
  have hqg : HasUniformQuadraticGrowthOnAt f (fun _ ↦ Set.univ) (-1 / 2) (-1 / 2) := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun w' θ' _ _ ↦ ?_⟩
    rw [← lowerSolutionMap_eq_lowerSolutionMapOn_univ, hlow_eq, hval_eq, Metric.infDist_singleton,
      Real.dist_eq, one_mul, sq_abs]
    simp [f]
  have hF : ContDiff ℝ 1 (Function.uncurry F) := contDiff_snd.add (contDiff_fst.pow 2)
  have hf : ContDiff ℝ 1 (Function.uncurry f) := (contDiff_snd.sub contDiff_fst).pow 2
  have hmin : IsLocalMin (twoLevelValueFn F f) (-1 / 2) := Filter.Eventually.of_forall fun w' ↦ by
    have hp' : w' ∈ pessimisticSolutionMap F f w' := by
      refine ⟨by simp [hlow_eq], fun θ' hθ' ↦ ?_⟩
      simp only [hlow_eq, Set.mem_singleton_iff] at hθ'; subst hθ'; exact le_rfl
    rw [twoLevelValueFn_eq_of_mem hmem, twoLevelValueFn_eq_of_mem hp']
    dsimp [F]; nlinarith [sq_nonneg (w' + 1 / 2)]
  have hDF_θ : (fderiv ℝ (Function.uncurry F) (-1 / 2, -1 / 2)).comp (.inr ℝ ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    have h1 : HasFDerivAt (F (-1 / 2)) (ContinuousLinearMap.id ℝ ℝ) (-1 / 2) := by
      simpa [F] using (hasFDerivAt_id (-1 / 2 : ℝ)).add_const ((-1 / 2 : ℝ) ^ 2)
    rw [← (hasFDerivAt_uncurry_right hF (-1 / 2) (-1 / 2)).fderiv, h1.fderiv]
  exact ⟨F, f, -1 / 2, -1 / 2, hlow_eq _, hmem, hqg, hF, hf, hmin,
    by rw [hDF_θ]; exact one_ne_zero⟩

-- 4. Locally constant constrained boundary minimizer satisfying envelope differentiability
-- with non-vanishing D_θ f and D_θ F.
example :
    ∃ (F f : ℝ → ℝ → ℝ) (C : ℝ → Set ℝ) (w θ : ℝ),
      θ ∈ pessimisticSolutionMapOn F f C w ∧
      IsInnerSemicontinuousAt (pessimisticSolutionMapOn F f C) w θ ∧
      HasUniformWeakSharpMinOnAt f C w θ ∧
      ContDiff ℝ 1 (Function.uncurry F) ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧
      HasFDerivAt (twoLevelValueFnOn F f C)
        ((fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inl ℝ ℝ ℝ)) w ∧
      (fderiv ℝ (Function.uncurry F) (w, θ)).comp (.inr ℝ ℝ ℝ) ≠ 0 ∧
      (fderiv ℝ (Function.uncurry f) (w, θ)).comp (.inr ℝ ℝ ℝ) ≠ 0 := by
  let F : ℝ → ℝ → ℝ := fun w θ ↦ w ^ 2 + 2 * θ
  let f : ℝ → ℝ → ℝ := fun w θ ↦ (1 + w ^ 2) * θ
  let C : ℝ → Set ℝ := fun _ ↦ Set.Ici 0
  have hlow_eq : ∀ w', lowerSolutionMapOn f C w' = {0} := fun w' ↦ by
    ext θ'; simp only [mem_lowerSolutionMapOn_iff_forall, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hge, hmin⟩
      have hle := hmin 0 le_rfl
      have hpos : 0 < 1 + w' ^ 2 := by positivity
      have h0 : f w' 0 = 0 := by simp [f]
      rw [h0] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hpos) hge
    · rintro rfl
      refine ⟨le_rfl, fun θ'' hθ'' ↦ ?_⟩
      have hpos : 0 ≤ 1 + w' ^ 2 := by positivity
      simpa [f] using mul_nonneg hpos hθ''
  have hval_eq : ∀ w', lowerValueFnOn f C w' = 0 := fun w' ↦ by
    have := lowerValueFnOn_eq_of_mem (by simp [hlow_eq] : (0 : ℝ) ∈ lowerSolutionMapOn f C w')
    simpa [f] using this
  have hpess_eq : ∀ w', (0 : ℝ) ∈ pessimisticSolutionMapOn F f C w' := fun w' ↦ by
    refine ⟨by simp [hlow_eq], fun θ' hθ' ↦ ?_⟩
    simp only [hlow_eq, Set.mem_singleton_iff] at hθ'; subst hθ'; exact le_rfl
  have hisc : IsInnerSemicontinuousAt (pessimisticSolutionMapOn F f C) 0 0 := fun V hV ↦
    ⟨Set.univ, Filter.univ_mem, fun w' _ ↦ ⟨0, hpess_eq w', mem_of_mem_nhds hV⟩⟩
  have hwsm : HasUniformWeakSharpMinOnAt f C 0 0 := by
    refine ⟨1, zero_le_one, 1, zero_lt_one, fun w' θ' hθ' _ ↦ ?_⟩
    rw [hlow_eq, hval_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg hθ']
    dsimp [f]; nlinarith [sq_nonneg w', show (0 : ℝ) ≤ θ' from hθ']
  have hF : ContDiff ℝ 1 (Function.uncurry F) :=
    (contDiff_fst.pow 2).add (contDiff_const.mul contDiff_snd)
  have hf : ContDiff ℝ 1 (Function.uncurry f) :=
    (contDiff_const.add (contDiff_fst.pow 2)).mul contDiff_snd
  have hdiff := hasFDerivAt_twoLevelValueFnOn_of_nhds_eq (hpess_eq 0) hisc
    ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun w' ↦ by simp [hlow_eq]⟩ hF
  have hDF_θ : (fderiv ℝ (Function.uncurry F) (0, 0)).comp (.inr ℝ ℝ ℝ) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    have h1 : HasFDerivAt (F 0) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
      simpa [F] using ((hasFDerivAt_id (0 : ℝ)).const_smul (2 : ℝ)).const_add (0 ^ 2 : ℝ)
    rw [← (hasFDerivAt_uncurry_right hF 0 0).fderiv, h1.fderiv]
  have hDf_θ : (fderiv ℝ (Function.uncurry f) (0, 0)).comp (.inr ℝ ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    have h1 : HasFDerivAt (f 0) (ContinuousLinearMap.id ℝ ℝ) 0 := by
      have h2 : f 0 = id := by ext θ'; simp [f]
      rw [h2]; exact hasFDerivAt_id 0
    rw [← (hasFDerivAt_uncurry_right hf 0 0).fderiv, h1.fderiv]
  exact ⟨F, f, C, 0, 0, hpess_eq 0, hisc, hwsm, hF, hf, hdiff,
    by rw [hDF_θ]; intro h; have := DFunLike.congr_fun h 1; simp at this,
    by rw [hDf_θ]; exact one_ne_zero⟩

end Examples

end PaperLib.Optimization.Bilevel
