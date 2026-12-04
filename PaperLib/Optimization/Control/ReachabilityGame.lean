module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Zero-Sum Reachability Games, Support Functions, and Ellipsoidal Bounds

Perturbation bounds, separable Hamiltonian saddle values, convex-body support-function
representations, ellipsoidal support norms, and empirical Frobenius least-squares means for
two-player zero-sum reachability and robust optimal control games over $\mathbb{R}$:

- **Minimax and maximin perturbation bounds**: uniform $L^\infty$ sensitivity bounds
  (`OptimalControl.abs_minimaxValue_sub_le`, `OptimalControl.abs_maximinValue_sub_le`)
  bounding the shift in upper and lower game values under uniform payoff perturbations.
- **Separable control-disturbance Hamiltonians**: the decoupled Hamiltonian
  (`OptimalControl.separableGameHamiltonian`) and exact minimax/maximin value identities
  (`OptimalControl.minimaxValue_add_eq_separableGameHamiltonian`,
  `OptimalControl.maximinValue_add_eq_separableGameHamiltonian`,
  `OptimalControl.maximinValue_add_eq_minimaxValue`), establishing the Isaacs saddle-value
  condition automatically for additive control and disturbance payoffs.
- **Convex-body support-function evaluation**: infimum support identity
  (`OptimalControl.sInf_inner_eq_neg_innerSupportFun`) and minimax/maximin value formulas on
  compact convex control and disturbance bodies (`OptimalControl.separableInnerGame_eq_supportFun`,
  `OptimalControl.maximinValue_separableInnerGame_eq_supportFun`).
- **Ellipsoids, weighted quadratic norms, and Loewner monotonicity**: inverse-matrix ellipsoidal
  constraint sets (`OptimalControl.matrixEllipsoid`), weighted quadratic seminorms
  (`OptimalControl.weightedQuadNorm`), exact support-function evaluations over positive-definite
  ellipsoids (`OptimalControl.sSup_dotProduct_matrixEllipsoid_eq`,
  `OptimalControl.sInf_dotProduct_matrixEllipsoid_eq`), Loewner-order monotonicity
  (`OptimalControl.weightedQuadNorm_mono_of_posSemidef_sub`), and closed-form ellipsoidal
  bilinear game values (`OptimalControl.minimaxValue_ellipsoidal_bilinear_eq`,
  `OptimalControl.maximinValue_ellipsoidal_bilinear_eq`).
- **Empirical Frobenius least-squares mean optimality**: sample-average matrix estimator
  (`OptimalControl.frobeniusMeanMatrix`), exact bias-variance decomposition
  (`OptimalControl.sum_frobeniusInner_eq_bias_variance`), and global least-squares optimality
  (`OptimalControl.sum_frobeniusInner_frobeniusMeanMatrix_le`).

## Main declarations

- `OptimalControl.abs_minimaxValue_sub_le`, `OptimalControl.abs_maximinValue_sub_le`.
- `OptimalControl.separableGameHamiltonian`, `OptimalControl.separableGameHamiltonian_def`,
  `OptimalControl.minimaxValue_add_eq_separableGameHamiltonian`,
  `OptimalControl.maximinValue_add_eq_separableGameHamiltonian`,
  `OptimalControl.maximinValue_add_eq_minimaxValue`.
- `OptimalControl.sInf_inner_eq_neg_innerSupportFun`,
  `OptimalControl.separableInnerGame_eq_supportFun`,
  `OptimalControl.maximinValue_separableInnerGame_eq_supportFun`.
- `OptimalControl.matrixEllipsoid`, `OptimalControl.matrixEllipsoid_def`,
  `OptimalControl.mem_matrixEllipsoid_iff`, `OptimalControl.zero_mem_matrixEllipsoid`,
  `OptimalControl.nonempty_matrixEllipsoid`, `OptimalControl.weightedQuadNorm`,
  `OptimalControl.weightedQuadNorm_def`, `OptimalControl.weightedQuadNorm_nonneg`,
  `OptimalControl.weightedQuadNorm_zero_right`,
  `OptimalControl.weightedQuadNorm_sq_of_posSemidef`,
  `OptimalControl.weightedQuadNorm_pos_of_posDef`,
  `OptimalControl.sSup_dotProduct_matrixEllipsoid_eq`,
  `OptimalControl.sInf_dotProduct_matrixEllipsoid_eq`,
  `OptimalControl.weightedQuadNorm_mono_of_posSemidef_sub`,
  `OptimalControl.minimaxValue_ellipsoidal_bilinear_eq`,
  `OptimalControl.maximinValue_ellipsoidal_bilinear_eq`.
- `OptimalControl.frobeniusMeanMatrix`, `OptimalControl.frobeniusMeanMatrix_def`,
  `OptimalControl.frobeniusMeanMatrix_apply`,
  `OptimalControl.sum_frobeniusInner_eq_bias_variance`,
  `OptimalControl.sum_frobeniusInner_frobeniusMeanMatrix_le`.
-/

public section

open Set
open scoped Matrix

namespace OptimalControl

section PrivateHelpers

private lemma bddAbove_image_row {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂} {h : E₁ → E₂ → ℝ}
    (hbdd : BddAbove (Function.uncurry h '' (X ×ˢ Y))) {x : E₁} (hx : x ∈ X) :
    BddAbove ((fun y ↦ h x y) '' Y) := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hM ⟨(x, y), ⟨hx, hy⟩, rfl⟩

private lemma bddBelow_image_col {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂} {h : E₁ → E₂ → ℝ}
    (hbdd : BddBelow (Function.uncurry h '' (X ×ˢ Y))) {y : E₂} (hy : y ∈ Y) :
    BddBelow ((fun x ↦ h x y) '' X) := by
  rcases hbdd with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hm ⟨(x, y), ⟨hx, hy⟩, rfl⟩

private lemma bddBelow_sSup_image {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂} (hY : Y.Nonempty)
    {h : E₁ → E₂ → ℝ} (hbdd_below : BddBelow (Function.uncurry h '' (X ×ˢ Y)))
    (hbdd_above : BddAbove (Function.uncurry h '' (X ×ˢ Y))) :
    BddBelow ((fun x ↦ sSup ((fun y ↦ h x y) '' Y)) '' X) := by
  rcases hbdd_below with ⟨m, hm⟩
  rcases hY with ⟨y₀, hy₀⟩
  refine ⟨m, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hm ⟨(x, y₀), ⟨hx, hy₀⟩, rfl⟩).trans
    (le_csSup (bddAbove_image_row hbdd_above hx) ⟨y₀, hy₀, rfl⟩)

private lemma bddAbove_sInf_image {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂} (hX : X.Nonempty)
    {h : E₁ → E₂ → ℝ} (hbdd_below : BddBelow (Function.uncurry h '' (X ×ˢ Y)))
    (hbdd_above : BddAbove (Function.uncurry h '' (X ×ˢ Y))) :
    BddAbove ((fun y ↦ sInf ((fun x ↦ h x y) '' X)) '' Y) := by
  rcases hbdd_above with ⟨M, hM⟩
  rcases hX with ⟨x₀, hx₀⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (csInf_le (bddBelow_image_col hbdd_below hy) ⟨x₀, hx₀, rfl⟩).trans
    (hM ⟨(x₀, y), ⟨hx₀, hy⟩, rfl⟩)

private lemma minimaxValue_sub_le_of_le {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {h₁ h₂ : E₁ → E₂ → ℝ} {C : ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hle : ∀ x ∈ X, ∀ y ∈ Y, h₁ x y ≤ h₂ x y + C)
    (hbdd₁_below : BddBelow (Function.uncurry h₁ '' (X ×ˢ Y)))
    (hbdd₁_above : BddAbove (Function.uncurry h₁ '' (X ×ˢ Y)))
    (hbdd₂_above : BddAbove (Function.uncurry h₂ '' (X ×ˢ Y))) :
    GameTheory.minimaxValue X Y h₁ - GameTheory.minimaxValue X Y h₂ ≤ C := by
  rw [GameTheory.minimaxValue_def, GameTheory.minimaxValue_def]
  have hle_inf : sInf ((fun x' ↦ sSup ((fun y ↦ h₁ x' y) '' Y)) '' X) - C ≤
      sInf ((fun x ↦ sSup ((fun y ↦ h₂ x y) '' Y)) '' X) := by
    refine le_csInf (hX.image (fun x ↦ sSup ((fun y ↦ h₂ x y) '' Y))) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : sInf ((fun x' ↦ sSup ((fun y ↦ h₁ x' y) '' Y)) '' X) ≤
        sSup ((fun y ↦ h₁ x y) '' Y) :=
      csInf_le (bddBelow_sSup_image hY hbdd₁_below hbdd₁_above) ⟨x, hx, rfl⟩
    have h2 : sSup ((fun y ↦ h₁ x y) '' Y) ≤ sSup ((fun y ↦ h₂ x y) '' Y) + C := by
      refine csSup_le (hY.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hsup : h₂ x y ≤ sSup ((fun y' ↦ h₂ x y') '' Y) :=
        le_csSup (bddAbove_image_row hbdd₂_above hx) ⟨y, hy, rfl⟩
      linarith [hle x hx y hy]
    linarith
  linarith

private lemma maximinValue_sub_le_of_le {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {h₁ h₂ : E₁ → E₂ → ℝ} {C : ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hle : ∀ x ∈ X, ∀ y ∈ Y, h₁ x y ≤ h₂ x y + C)
    (hbdd₁_below : BddBelow (Function.uncurry h₁ '' (X ×ˢ Y)))
    (hbdd₂_below : BddBelow (Function.uncurry h₂ '' (X ×ˢ Y)))
    (hbdd₂_above : BddAbove (Function.uncurry h₂ '' (X ×ˢ Y))) :
    GameTheory.maximinValue X Y h₁ - GameTheory.maximinValue X Y h₂ ≤ C := by
  rw [GameTheory.maximinValue_def, GameTheory.maximinValue_def, sub_le_iff_le_add']
  refine csSup_le (hY.image (fun y ↦ sInf ((fun x ↦ h₁ x y) '' X))) ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 : sInf ((fun x ↦ h₁ x y) '' X) - C ≤ sInf ((fun x ↦ h₂ x y) '' X) := by
    refine le_csInf (hX.image (fun x ↦ h₂ x y)) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hinf : sInf ((fun x' ↦ h₁ x' y) '' X) ≤ h₁ x y :=
      csInf_le (bddBelow_image_col hbdd₁_below hy) ⟨x, hx, rfl⟩
    linarith [hle x hx y hy]
  have h2 : sInf ((fun x ↦ h₂ x y) '' X) ≤
      sSup ((fun y' ↦ sInf ((fun x ↦ h₂ x y') '' X)) '' Y) :=
    le_csSup (bddAbove_sInf_image hX hbdd₂_below hbdd₂_above) ⟨y, hy, rfl⟩
  linarith

private lemma sSup_const_add_image {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} (hf : BddAbove (f '' S)) (c : ℝ) :
    sSup ((fun a ↦ c + f a) '' S) = c + sSup (f '' S) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (hS.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    linarith [le_csSup hf ⟨a, ha, rfl⟩]
  · rw [← le_sub_iff_add_le']
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hbdd : BddAbove ((fun b ↦ c + f b) '' S) := by
      rcases hf with ⟨M, hM⟩
      refine ⟨c + M, ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      linarith [hM ⟨b, hb, rfl⟩]
    have hle := le_csSup hbdd ⟨a, ha, rfl⟩
    dsimp only at hle
    linarith

private lemma sInf_const_add_image {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} (hf : BddBelow (f '' S)) (c : ℝ) :
    sInf ((fun a ↦ c + f a) '' S) = c + sInf (f '' S) := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add']
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hbdd : BddBelow ((fun b ↦ c + f b) '' S) := by
      rcases hf with ⟨m, hm⟩
      refine ⟨c + m, ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      linarith [hm ⟨b, hb, rfl⟩]
    have hle := csInf_le hbdd ⟨a, ha, rfl⟩
    dsimp only at hle
    linarith
  · refine le_csInf (hS.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    linarith [csInf_le hf ⟨a, ha, rfl⟩]

private lemma sInf_add_const_image {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} (hf : BddBelow (f '' S)) (c : ℝ) :
    sInf ((fun a ↦ f a + c) '' S) = sInf (f '' S) + c := by
  have heq : (fun a ↦ f a + c) '' S = (fun a ↦ c + f a) '' S := by
    ext x
    simp [add_comm]
  rw [heq, sInf_const_add_image hS hf c, add_comm]

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

private lemma posDef_inv_quad_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) (w : n → ℝ) :
    0 ≤ dotProduct w (R⁻¹ *ᵥ w) := by
  have hdet : IsUnit R.det := hR.det_pos.ne'.isUnit
  have hmul : R *ᵥ (R⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hdet, Matrix.one_mulVec]
  calc
    0 ≤ dotProduct (R⁻¹ *ᵥ w) (R *ᵥ (R⁻¹ *ᵥ w)) := by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (R⁻¹ *ᵥ w)
    _ = dotProduct (R *ᵥ (R⁻¹ *ᵥ w)) (R⁻¹ *ᵥ w) := dotProduct_comm _ _
    _ = dotProduct w (R⁻¹ *ᵥ w) := by rw [hmul]

end PrivateHelpers

/-! ### Minimax and maximin perturbation bounds -/

section PerturbationBounds

/-- Uniform $L^\infty$ perturbation bound for the upper (minimax) value of a two-player zero-sum
game: if $|h_1(x, y) - h_2(x, y)| \le C$ on $X \times Y$ and both payoffs are bounded on
$X \times Y$, then $|\mathrm{minimaxValue}(X, Y, h_1) - \mathrm{minimaxValue}(X, Y, h_2)| \le C$. -/
theorem abs_minimaxValue_sub_le {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {h₁ h₂ : E₁ → E₂ → ℝ} {C : ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hdiff : ∀ x ∈ X, ∀ y ∈ Y, |h₁ x y - h₂ x y| ≤ C)
    (hbdd₁_below : BddBelow (Function.uncurry h₁ '' (X ×ˢ Y)))
    (hbdd₁_above : BddAbove (Function.uncurry h₁ '' (X ×ˢ Y)))
    (hbdd₂_below : BddBelow (Function.uncurry h₂ '' (X ×ˢ Y)))
    (hbdd₂_above : BddAbove (Function.uncurry h₂ '' (X ×ˢ Y))) :
    |GameTheory.minimaxValue X Y h₁ - GameTheory.minimaxValue X Y h₂| ≤ C := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · refine minimaxValue_sub_le_of_le hX hY ?_ hbdd₁_below hbdd₁_above hbdd₂_above
    intro x hx y hy
    linarith [(abs_sub_le_iff.mp (hdiff x hx y hy)).1]
  · refine minimaxValue_sub_le_of_le hX hY ?_ hbdd₂_below hbdd₂_above hbdd₁_above
    intro x hx y hy
    linarith [(abs_sub_le_iff.mp (hdiff x hx y hy)).2]

/-- Uniform $L^\infty$ perturbation bound for the lower (maximin) value of a two-player zero-sum
game: if $|h_1(x, y) - h_2(x, y)| \le C$ on $X \times Y$ and both payoffs are bounded on
$X \times Y$, then $|\mathrm{maximinValue}(X, Y, h_1) - \mathrm{maximinValue}(X, Y, h_2)| \le C$. -/
theorem abs_maximinValue_sub_le {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {h₁ h₂ : E₁ → E₂ → ℝ} {C : ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hdiff : ∀ x ∈ X, ∀ y ∈ Y, |h₁ x y - h₂ x y| ≤ C)
    (hbdd₁_below : BddBelow (Function.uncurry h₁ '' (X ×ˢ Y)))
    (hbdd₁_above : BddAbove (Function.uncurry h₁ '' (X ×ˢ Y)))
    (hbdd₂_below : BddBelow (Function.uncurry h₂ '' (X ×ˢ Y)))
    (hbdd₂_above : BddAbove (Function.uncurry h₂ '' (X ×ˢ Y))) :
    |GameTheory.maximinValue X Y h₁ - GameTheory.maximinValue X Y h₂| ≤ C := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · refine maximinValue_sub_le_of_le hX hY ?_ hbdd₁_below hbdd₂_below hbdd₂_above
    intro x hx y hy
    linarith [(abs_sub_le_iff.mp (hdiff x hx y hy)).1]
  · refine maximinValue_sub_le_of_le hX hY ?_ hbdd₂_below hbdd₁_below hbdd₁_above
    intro x hx y hy
    linarith [(abs_sub_le_iff.mp (hdiff x hx y hy)).2]

end PerturbationBounds

/-! ### Separable control-disturbance Hamiltonian and Isaacs saddle equality -/

section SeparableHamiltonian

/-- Separable control-disturbance Hamiltonian
$\mathrm{drift} + \inf_{u \in U} \mathrm{ctrl}(u) + \sup_{d \in D} \mathrm{disturb}(d)$
for a zero-sum game in which control $u \in U$ minimizes and disturbance $d \in D$ maximizes an
additive running or reachability payoff. -/
@[expose] noncomputable def separableGameHamiltonian {U D : Type*} (Uset : Set U) (Dset : Set D)
    (drift : ℝ) (ctrl : U → ℝ) (disturb : D → ℝ) : ℝ :=
  drift + sInf (ctrl '' Uset) + sSup (disturb '' Dset)

/-- Definitional equality for `OptimalControl.separableGameHamiltonian`. -/
theorem separableGameHamiltonian_def {U D : Type*} (Uset : Set U) (Dset : Set D)
    (drift : ℝ) (ctrl : U → ℝ) (disturb : D → ℝ) :
    separableGameHamiltonian Uset Dset drift ctrl disturb =
      drift + sInf (ctrl '' Uset) + sSup (disturb '' Dset) :=
  rfl

/-- For an additive payoff `drift + ctrl u + disturb d` with nonempty control set `Uset` (`ctrl`
bounded below) and nonempty disturbance set `Dset` (`disturb` bounded above), the upper (minimax)
value equals `separableGameHamiltonian Uset Dset drift ctrl disturb`. -/
theorem minimaxValue_add_eq_separableGameHamiltonian {U D : Type*} {Uset : Set U}
    {Dset : Set D} (hU : Uset.Nonempty) (hD : Dset.Nonempty)
    (drift : ℝ) (ctrl : U → ℝ) (disturb : D → ℝ)
    (hctrl : BddBelow (ctrl '' Uset)) (hdist : BddAbove (disturb '' Dset)) :
    GameTheory.minimaxValue Uset Dset (fun u d ↦ drift + ctrl u + disturb d) =
      separableGameHamiltonian Uset Dset drift ctrl disturb := by
  rw [GameTheory.minimaxValue_def, separableGameHamiltonian_def]
  have hinner : (fun u ↦ sSup ((fun d ↦ drift + ctrl u + disturb d) '' Dset)) '' Uset =
      (fun u ↦ (drift + ctrl u) + sSup (disturb '' Dset)) '' Uset := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (sSup_const_add_image hD hdist (drift + ctrl u)).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, sSup_const_add_image hD hdist (drift + ctrl u)⟩
  have hctrl_shift : BddBelow ((fun u ↦ drift + ctrl u) '' Uset) := by
    rcases hctrl with ⟨m, hm⟩
    refine ⟨drift + m, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    linarith [hm ⟨u, hu, rfl⟩]
  rw [hinner, sInf_add_const_image hU hctrl_shift, sInf_const_add_image hU hctrl]

/-- For an additive payoff `drift + ctrl u + disturb d` with nonempty control set `Uset` (`ctrl`
bounded below) and nonempty disturbance set `Dset` (`disturb` bounded above), the lower (maximin)
value equals `separableGameHamiltonian Uset Dset drift ctrl disturb`. -/
theorem maximinValue_add_eq_separableGameHamiltonian {U D : Type*} {Uset : Set U}
    {Dset : Set D} (hU : Uset.Nonempty) (hD : Dset.Nonempty)
    (drift : ℝ) (ctrl : U → ℝ) (disturb : D → ℝ)
    (hctrl : BddBelow (ctrl '' Uset)) (hdist : BddAbove (disturb '' Dset)) :
    GameTheory.maximinValue Uset Dset (fun u d ↦ drift + ctrl u + disturb d) =
      separableGameHamiltonian Uset Dset drift ctrl disturb := by
  rw [GameTheory.maximinValue_def, separableGameHamiltonian_def]
  have hinner : (fun d ↦ sInf ((fun u ↦ drift + ctrl u + disturb d) '' Uset)) '' Dset =
      (fun d ↦ (drift + sInf (ctrl '' Uset)) + disturb d) '' Dset := by
    ext x
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine ⟨d, hd, ?_⟩
      dsimp only
      have heq : (fun u ↦ drift + ctrl u + disturb d) '' Uset =
          (fun u ↦ (drift + disturb d) + ctrl u) '' Uset := by
        ext y
        simp only [mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by ring⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by ring⟩
      rw [heq, sInf_const_add_image hU hctrl]
      ring
    · rintro ⟨d, hd, rfl⟩
      refine ⟨d, hd, ?_⟩
      dsimp only
      have heq : (fun u ↦ drift + ctrl u + disturb d) '' Uset =
          (fun u ↦ (drift + disturb d) + ctrl u) '' Uset := by
        ext y
        simp only [mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by ring⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by ring⟩
      rw [heq, sInf_const_add_image hU hctrl]
      ring
  rw [hinner, sSup_const_add_image hD hdist]

/-- Automatic Isaacs saddle-value condition for separable control-disturbance games: when control
and disturbance enter additively and are independently bounded, the lower (maximin) and upper
(minimax) values coincide. -/
theorem maximinValue_add_eq_minimaxValue {U D : Type*} {Uset : Set U} {Dset : Set D}
    (hU : Uset.Nonempty) (hD : Dset.Nonempty)
    (drift : ℝ) (ctrl : U → ℝ) (disturb : D → ℝ)
    (hctrl : BddBelow (ctrl '' Uset)) (hdist : BddAbove (disturb '' Dset)) :
    GameTheory.maximinValue Uset Dset (fun u d ↦ drift + ctrl u + disturb d) =
      GameTheory.minimaxValue Uset Dset (fun u d ↦ drift + ctrl u + disturb d) := by
  rw [maximinValue_add_eq_separableGameHamiltonian hU hD drift ctrl disturb hctrl hdist,
    minimaxValue_add_eq_separableGameHamiltonian hU hD drift ctrl disturb hctrl hdist]

end SeparableHamiltonian

/-! ### Support-function formula on convex bodies -/

section ConvexBodySupport

/-- Infimum of a linear inner-product functional `u ↦ ⟪v, u⟫` over a compact convex body `K`
equals the negated inner support function `-K.innerSupportFun (-v)`. -/
theorem sInf_inner_eq_neg_innerSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (v : E) :
    sInf ((fun u ↦ inner ℝ v u) '' (K : Set E)) = -K.innerSupportFun (-v) := by
  have hbdd : BddBelow ((fun u ↦ inner ℝ v u) '' (K : Set E)) := by
    refine ⟨-K.innerSupportFun (-v), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hle : inner ℝ u (-v) ≤ K.innerSupportFun (-v) := K.inner_le_innerSupportFun (-v) hu
    rw [inner_neg_right, real_inner_comm] at hle
    linarith
  refine le_antisymm ?_ ?_
  · rcases K.exists_mem_inner_eq_innerSupportFun (-v) with ⟨u₀, hu₀, hval⟩
    refine (csInf_le hbdd ⟨u₀, hu₀, rfl⟩).trans ?_
    dsimp only
    rw [real_inner_comm, ← neg_neg (inner ℝ u₀ v), ← inner_neg_right, hval]
  · refine le_csInf (K.nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hle : inner ℝ u (-v) ≤ K.innerSupportFun (-v) := K.inner_le_innerSupportFun (-v) hu
    rw [inner_neg_right, real_inner_comm] at hle
    linarith

/-- Minimax value of a bilinear inner-product game `drift + ⟪a, u⟫ + ⟪b, d⟫` over compact convex
control and disturbance bodies `U : ConvexBody E₁` and `D : ConvexBody E₂`. -/
theorem separableInnerGame_eq_supportFun {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (U : ConvexBody E₁) (D : ConvexBody E₂) (drift : ℝ) (a : E₁) (b : E₂) :
    GameTheory.minimaxValue (U : Set E₁) (D : Set E₂)
        (fun u d ↦ drift + inner ℝ a u + inner ℝ b d) =
      drift - U.innerSupportFun (-a) + D.innerSupportFun b := by
  have hctrl : BddBelow ((fun u ↦ inner ℝ a u) '' (U : Set E₁)) := by
    refine ⟨-U.innerSupportFun (-a), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hle : inner ℝ u (-a) ≤ U.innerSupportFun (-a) := U.inner_le_innerSupportFun (-a) hu
    rw [inner_neg_right, real_inner_comm] at hle
    linarith
  have hdist : BddAbove ((fun d ↦ inner ℝ b d) '' (D : Set E₂)) := by
    refine ⟨D.innerSupportFun b, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    dsimp only
    rw [real_inner_comm]
    exact D.inner_le_innerSupportFun b hd
  have hsup : sSup ((fun d ↦ inner ℝ b d) '' (D : Set E₂)) = D.innerSupportFun b := by
    rw [D.innerSupportFun_def b]
    congr 1
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, real_inner_comm b d⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, real_inner_comm d b⟩
  rw [minimaxValue_add_eq_separableGameHamiltonian U.nonempty D.nonempty
      drift (fun u ↦ inner ℝ a u) (fun d ↦ inner ℝ b d) hctrl hdist,
    separableGameHamiltonian_def, sInf_inner_eq_neg_innerSupportFun U a, hsup, sub_eq_add_neg]

/-- Maximin value of a bilinear inner-product game `drift + ⟪a, u⟫ + ⟪b, d⟫` over compact convex
control and disturbance bodies `U : ConvexBody E₁` and `D : ConvexBody E₂`. -/
theorem maximinValue_separableInnerGame_eq_supportFun {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (U : ConvexBody E₁) (D : ConvexBody E₂) (drift : ℝ) (a : E₁) (b : E₂) :
    GameTheory.maximinValue (U : Set E₁) (D : Set E₂)
        (fun u d ↦ drift + inner ℝ a u + inner ℝ b d) =
      drift - U.innerSupportFun (-a) + D.innerSupportFun b := by
  have hctrl : BddBelow ((fun u ↦ inner ℝ a u) '' (U : Set E₁)) := by
    refine ⟨-U.innerSupportFun (-a), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hle : inner ℝ u (-a) ≤ U.innerSupportFun (-a) := U.inner_le_innerSupportFun (-a) hu
    rw [inner_neg_right, real_inner_comm] at hle
    linarith
  have hdist : BddAbove ((fun d ↦ inner ℝ b d) '' (D : Set E₂)) := by
    refine ⟨D.innerSupportFun b, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    dsimp only
    rw [real_inner_comm]
    exact D.inner_le_innerSupportFun b hd
  rw [maximinValue_add_eq_minimaxValue U.nonempty D.nonempty
      drift (fun u ↦ inner ℝ a u) (fun d ↦ inner ℝ b d) hctrl hdist,
    separableInnerGame_eq_supportFun]

end ConvexBodySupport

/-! ### Ellipsoids, quadratic-form weighted seminorms, and Loewner monotonicity -/

section EllipsoidalBounds

/-- Centered matrix ellipsoid $\{u \in \mathbb{R}^n : u \cdot (R^{-1} u) \le 1\}$ determined by
the matrix inverse $R^{-1}$. -/
@[expose] def matrixEllipsoid {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) :
    Set (n → ℝ) :=
  {u | dotProduct u (R⁻¹ *ᵥ u) ≤ 1}

/-- Definitional equality for `OptimalControl.matrixEllipsoid`. -/
theorem matrixEllipsoid_def {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) :
    matrixEllipsoid R = {u | dotProduct u (R⁻¹ *ᵥ u) ≤ 1} :=
  rfl

/-- Membership characterization for `OptimalControl.matrixEllipsoid`. -/
@[simp, grind =]
theorem mem_matrixEllipsoid_iff {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} {u : n → ℝ} :
    u ∈ matrixEllipsoid R ↔ dotProduct u (R⁻¹ *ᵥ u) ≤ 1 :=
  Iff.rfl

/-- The origin belongs to `OptimalControl.matrixEllipsoid R` for every matrix `R`. -/
theorem zero_mem_matrixEllipsoid {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) :
    (0 : n → ℝ) ∈ matrixEllipsoid R := by
  simp

/-- `OptimalControl.matrixEllipsoid R` is always nonempty. -/
theorem nonempty_matrixEllipsoid {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) :
    (matrixEllipsoid R).Nonempty :=
  ⟨0, zero_mem_matrixEllipsoid R⟩

/-- Quadratic-form weighted seminorm $\|y\|_Q := \sqrt{y \cdot (Q y)}$ associated with a real
square matrix `Q`. -/
@[expose] noncomputable def weightedQuadNorm {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (y : n → ℝ) : ℝ :=
  Real.sqrt (dotProduct y (Q *ᵥ y))

/-- Definitional equality for `OptimalControl.weightedQuadNorm`. -/
theorem weightedQuadNorm_def {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (y : n → ℝ) :
    weightedQuadNorm Q y = Real.sqrt (dotProduct y (Q *ᵥ y)) :=
  rfl

/-- Nonnegativity of `OptimalControl.weightedQuadNorm`. -/
theorem weightedQuadNorm_nonneg {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (y : n → ℝ) :
    0 ≤ weightedQuadNorm Q y :=
  Real.sqrt_nonneg _

/-- Evaluation of `OptimalControl.weightedQuadNorm` at the zero vector. -/
@[simp, grind =]
theorem weightedQuadNorm_zero_right {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    weightedQuadNorm Q 0 = 0 := by
  simp [weightedQuadNorm_def]

/-- Squared weighted quadratic norm for a positive semidefinite matrix `Q`. -/
theorem weightedQuadNorm_sq_of_posSemidef {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (y : n → ℝ) :
    (weightedQuadNorm Q y) ^ 2 = dotProduct y (Q *ᵥ y) :=
  Real.sq_sqrt (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg y)

/-- Strict positivity of `OptimalControl.weightedQuadNorm` at nonzero vectors when `R` is positive
definite. -/
theorem weightedQuadNorm_pos_of_posDef {n : Type*} [Fintype n] {R : Matrix n n ℝ}
    (hR : R.PosDef) {y : n → ℝ} (hy : y ≠ 0) :
    0 < weightedQuadNorm R y :=
  Real.sqrt_pos.mpr (by simpa only [star_trivial] using hR.dotProduct_mulVec_pos hy)

private lemma dotProduct_le_weightedQuadNorm_of_mem {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) (y : n → ℝ) {u : n → ℝ} (hu : u ∈ matrixEllipsoid R) :
    dotProduct y u ≤ weightedQuadNorm R y := by
  rw [mem_matrixEllipsoid_iff] at hu
  have hdet : IsUnit R.det := hR.det_pos.ne'.isUnit
  have hsymm : R.IsSymm := hR.isHermitian.isSymm
  have hmul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
  have hinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdet
  set q : ℝ := weightedQuadNorm R y
  have hq_nonneg : 0 ≤ q := weightedQuadNorm_nonneg R y
  have hq_sq : q ^ 2 = dotProduct y (R *ᵥ y) := weightedQuadNorm_sq_of_posSemidef hR.posSemidef y
  set t : ℝ := dotProduct y u
  have hquad_nonneg : 0 ≤ dotProduct (R *ᵥ y - t • u) (R⁻¹ *ᵥ (R *ᵥ y - t • u)) :=
    posDef_inv_quad_nonneg hR (R *ᵥ y - t • u)
  have hinv_vec : R⁻¹ *ᵥ (R *ᵥ y - t • u) = y - t • (R⁻¹ *ᵥ u) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  have hcross : dotProduct (R *ᵥ y) (R⁻¹ *ᵥ u) = t := by
    calc
      dotProduct (R *ᵥ y) (R⁻¹ *ᵥ u) = dotProduct (R⁻¹ *ᵥ u) (R *ᵥ y) := dotProduct_comm _ _
      _ = dotProduct y (R *ᵥ (R⁻¹ *ᵥ u)) := dotProduct_mulVec_symm hsymm _ _
      _ = dotProduct y u := by
        rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  have hexpand : dotProduct (R *ᵥ y - t • u) (R⁻¹ *ᵥ (R *ᵥ y - t • u)) =
      q ^ 2 - 2 * t ^ 2 + t ^ 2 * dotProduct u (R⁻¹ *ᵥ u) := by
    rw [hinv_vec, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, hcross,
      dotProduct_comm (R *ᵥ y) y, ← hq_sq, dotProduct_comm u y]
    dsimp only [t]
    simp only [smul_eq_mul]
    ring
  have hle_sq : t ^ 2 ≤ q ^ 2 := by
    have h1 : t ^ 2 * dotProduct u (R⁻¹ *ᵥ u) ≤ t ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hu (sq_nonneg t)
    linarith
  nlinarith

private lemma neg_weightedQuadNorm_le_dotProduct_of_mem {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) (y : n → ℝ) {u : n → ℝ} (hu : u ∈ matrixEllipsoid R) :
    -weightedQuadNorm R y ≤ dotProduct y u := by
  have hle : dotProduct (-y) u ≤ weightedQuadNorm R (-y) :=
    dotProduct_le_weightedQuadNorm_of_mem hR (-y) hu
  have hq_neg : weightedQuadNorm R (-y) = weightedQuadNorm R y := by
    simp [weightedQuadNorm_def, Matrix.mulVec_neg]
  rw [hq_neg, neg_dotProduct] at hle
  linarith

/-- Exact supremum of the linear functional `u ↦ y ⬝ᵥ u` over the positive-definite matrix
ellipsoid `{u | u ⬝ᵥ (R⁻¹ *ᵥ u) ≤ 1}` equals `weightedQuadNorm R y`. -/
theorem sSup_dotProduct_matrixEllipsoid_eq {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) (y : n → ℝ) :
    sSup ((fun u ↦ dotProduct y u) '' matrixEllipsoid R) = weightedQuadNorm R y := by
  have hbdd : BddAbove ((fun u ↦ dotProduct y u) '' matrixEllipsoid R) := by
    refine ⟨weightedQuadNorm R y, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact dotProduct_le_weightedQuadNorm_of_mem hR y hu
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_matrixEllipsoid R).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact dotProduct_le_weightedQuadNorm_of_mem hR y hu
  · by_cases hy : y = 0
    · subst hy
      rw [weightedQuadNorm_zero_right]
      exact le_csSup hbdd ⟨0, zero_mem_matrixEllipsoid R, by simp⟩
    · set q : ℝ := weightedQuadNorm R y
      have hq_pos : 0 < q := weightedQuadNorm_pos_of_posDef hR hy
      have hq_ne : q ≠ 0 := hq_pos.ne'
      have hq_sq : q ^ 2 = dotProduct y (R *ᵥ y) :=
        weightedQuadNorm_sq_of_posSemidef hR.posSemidef y
      have hdet : IsUnit R.det := hR.det_pos.ne'.isUnit
      have hinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdet
      let u₀ : n → ℝ := (1 / q) • (R *ᵥ y)
      have hu₀_mem : u₀ ∈ matrixEllipsoid R := by
        rw [mem_matrixEllipsoid_iff]
        have hinv_u₀ : R⁻¹ *ᵥ u₀ = (1 / q) • y := by
          dsimp only [u₀]
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
        rw [hinv_u₀]
        dsimp only [u₀]
        rw [smul_dotProduct, dotProduct_smul, dotProduct_comm (R *ᵥ y) y, ← hq_sq]
        simp only [smul_eq_mul]
        field_simp
        nlinarith
      have hu₀_val : dotProduct y u₀ = q := by
        dsimp only [u₀]
        rw [dotProduct_smul, ← hq_sq]
        simp only [smul_eq_mul]
        field_simp
      rw [← hu₀_val]
      exact le_csSup hbdd ⟨u₀, hu₀_mem, rfl⟩

/-- Exact infimum of the linear functional `u ↦ y ⬝ᵥ u` over the positive-definite matrix
ellipsoid `{u | u ⬝ᵥ (R⁻¹ *ᵥ u) ≤ 1}` equals `-weightedQuadNorm R y`. -/
theorem sInf_dotProduct_matrixEllipsoid_eq {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) (y : n → ℝ) :
    sInf ((fun u ↦ dotProduct y u) '' matrixEllipsoid R) = -weightedQuadNorm R y := by
  have hbdd : BddBelow ((fun u ↦ dotProduct y u) '' matrixEllipsoid R) := by
    refine ⟨-weightedQuadNorm R y, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact neg_weightedQuadNorm_le_dotProduct_of_mem hR y hu
  refine le_antisymm ?_ ?_
  · by_cases hy : y = 0
    · subst hy
      rw [weightedQuadNorm_zero_right, neg_zero]
      exact csInf_le hbdd ⟨0, zero_mem_matrixEllipsoid R, by simp⟩
    · set q : ℝ := weightedQuadNorm R y
      have hq_pos : 0 < q := weightedQuadNorm_pos_of_posDef hR hy
      have hq_ne : q ≠ 0 := hq_pos.ne'
      have hq_sq : q ^ 2 = dotProduct y (R *ᵥ y) :=
        weightedQuadNorm_sq_of_posSemidef hR.posSemidef y
      have hdet : IsUnit R.det := hR.det_pos.ne'.isUnit
      have hinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdet
      let u₀ : n → ℝ := (-(1 / q)) • (R *ᵥ y)
      have hu₀_mem : u₀ ∈ matrixEllipsoid R := by
        rw [mem_matrixEllipsoid_iff]
        have hinv_u₀ : R⁻¹ *ᵥ u₀ = (-(1 / q)) • y := by
          dsimp only [u₀]
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
        rw [hinv_u₀]
        dsimp only [u₀]
        rw [smul_dotProduct, dotProduct_smul, dotProduct_comm (R *ᵥ y) y, ← hq_sq]
        simp only [smul_eq_mul]
        field_simp
        nlinarith
      have hu₀_val : dotProduct y u₀ = -q := by
        dsimp only [u₀]
        rw [dotProduct_smul, ← hq_sq]
        simp only [smul_eq_mul]
        field_simp
      rw [← hu₀_val]
      exact csInf_le hbdd ⟨u₀, hu₀_mem, rfl⟩
  · refine le_csInf ((nonempty_matrixEllipsoid R).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact neg_weightedQuadNorm_le_dotProduct_of_mem hR y hu

/-- Loewner-order monotonicity of `OptimalControl.weightedQuadNorm`: if $Q_2 - Q_1 \succeq 0$, then
$\|y\|_{Q_1} \le \|y\|_{Q_2}$ for every vector $y$. -/
theorem weightedQuadNorm_mono_of_posSemidef_sub {n : Type*} [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (h : (Q₂ - Q₁).PosSemidef) (y : n → ℝ) :
    weightedQuadNorm Q₁ y ≤ weightedQuadNorm Q₂ y := by
  rw [weightedQuadNorm_def, weightedQuadNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hnonneg : 0 ≤ dotProduct y ((Q₂ - Q₁) *ᵥ y) := by
    simpa only [star_trivial] using h.dotProduct_mulVec_nonneg y
  rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
  linarith

/-- Minimax value of an ellipsoidal bilinear reachability game
`drift + a ⬝ᵥ u + b ⬝ᵥ d` over positive-definite ellipsoids `matrixEllipsoid R₁` and
`matrixEllipsoid R₂`. -/
theorem minimaxValue_ellipsoidal_bilinear_eq {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {R₁ : Matrix n₁ n₁ ℝ} {R₂ : Matrix n₂ n₂ ℝ}
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (drift : ℝ) (a : n₁ → ℝ) (b : n₂ → ℝ) :
    GameTheory.minimaxValue (matrixEllipsoid R₁) (matrixEllipsoid R₂)
        (fun u d ↦ drift + dotProduct a u + dotProduct b d) =
      drift - weightedQuadNorm R₁ a + weightedQuadNorm R₂ b := by
  have hctrl : BddBelow ((fun u ↦ dotProduct a u) '' matrixEllipsoid R₁) := by
    refine ⟨-weightedQuadNorm R₁ a, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact neg_weightedQuadNorm_le_dotProduct_of_mem hR₁ a hu
  have hdist : BddAbove ((fun d ↦ dotProduct b d) '' matrixEllipsoid R₂) := by
    refine ⟨weightedQuadNorm R₂ b, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact dotProduct_le_weightedQuadNorm_of_mem hR₂ b hd
  rw [minimaxValue_add_eq_separableGameHamiltonian (nonempty_matrixEllipsoid R₁)
      (nonempty_matrixEllipsoid R₂) drift (fun u ↦ dotProduct a u) (fun d ↦ dotProduct b d)
      hctrl hdist, separableGameHamiltonian_def,
    sInf_dotProduct_matrixEllipsoid_eq hR₁ a, sSup_dotProduct_matrixEllipsoid_eq hR₂ b,
    sub_eq_add_neg]

/-- Maximin value of an ellipsoidal bilinear reachability game
`drift + a ⬝ᵥ u + b ⬝ᵥ d` over positive-definite ellipsoids `matrixEllipsoid R₁` and
`matrixEllipsoid R₂`. -/
theorem maximinValue_ellipsoidal_bilinear_eq {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {R₁ : Matrix n₁ n₁ ℝ} {R₂ : Matrix n₂ n₂ ℝ}
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (drift : ℝ) (a : n₁ → ℝ) (b : n₂ → ℝ) :
    GameTheory.maximinValue (matrixEllipsoid R₁) (matrixEllipsoid R₂)
        (fun u d ↦ drift + dotProduct a u + dotProduct b d) =
      drift - weightedQuadNorm R₁ a + weightedQuadNorm R₂ b := by
  have hctrl : BddBelow ((fun u ↦ dotProduct a u) '' matrixEllipsoid R₁) := by
    refine ⟨-weightedQuadNorm R₁ a, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact neg_weightedQuadNorm_le_dotProduct_of_mem hR₁ a hu
  have hdist : BddAbove ((fun d ↦ dotProduct b d) '' matrixEllipsoid R₂) := by
    refine ⟨weightedQuadNorm R₂ b, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact dotProduct_le_weightedQuadNorm_of_mem hR₂ b hd
  rw [maximinValue_add_eq_minimaxValue (nonempty_matrixEllipsoid R₁)
      (nonempty_matrixEllipsoid R₂) drift (fun u ↦ dotProduct a u) (fun d ↦ dotProduct b d)
      hctrl hdist,
    minimaxValue_ellipsoidal_bilinear_eq hR₁ hR₂]

end EllipsoidalBounds

/-! ### Empirical Frobenius least-squares mean optimality -/

section FrobeniusMean

/-- Empirical sample-mean matrix
$\bar M_s := \frac{1}{|s|} \sum_{k \in s} M_k \in M_{n \times m}(\mathbb{R})$
over a finite index set $s$. -/
@[expose] noncomputable def frobeniusMeanMatrix {ι n m : Type*}
    (s : Finset ι) (M : ι → Matrix n m ℝ) : Matrix n m ℝ :=
  (1 / (s.card : ℝ)) • ∑ k ∈ s, M k

/-- Definitional equality for `OptimalControl.frobeniusMeanMatrix`. -/
theorem frobeniusMeanMatrix_def {ι n m : Type*}
    (s : Finset ι) (M : ι → Matrix n m ℝ) :
    frobeniusMeanMatrix s M = (1 / (s.card : ℝ)) • ∑ k ∈ s, M k :=
  rfl

/-- Entrywise evaluation of `OptimalControl.frobeniusMeanMatrix`. -/
@[simp, grind =]
theorem frobeniusMeanMatrix_apply {ι n m : Type*}
    (s : Finset ι) (M : ι → Matrix n m ℝ) (i : n) (j : m) :
    frobeniusMeanMatrix s M i j = (1 / (s.card : ℝ)) * ∑ k ∈ s, M k i j := by
  simp [frobeniusMeanMatrix_def, Matrix.sum_apply]

/-- Exact Frobenius bias-variance decomposition around the empirical sample mean
`frobeniusMeanMatrix s M` for any nonempty sample `s`. -/
theorem sum_frobeniusInner_eq_bias_variance {ι n m : Type*} [Fintype n] [Fintype m]
    {s : Finset ι} (hs : s.Nonempty) (M : ι → Matrix n m ℝ) (B : Matrix n m ℝ) :
    ∑ k ∈ s, ∑ i, ∑ j, (B i j - M k i j) ^ 2 =
      (s.card : ℝ) * ∑ i, ∑ j, (B i j - frobeniusMeanMatrix s M i j) ^ 2 +
        ∑ k ∈ s, ∑ i, ∑ j, (frobeniusMeanMatrix s M i j - M k i j) ^ 2 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  set μ : Matrix n m ℝ := frobeniusMeanMatrix s M
  have hcenter : ∀ i j, ∑ k ∈ s, (μ i j - M k i j) = 0 := by
    intro i j
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [μ]
    rw [frobeniusMeanMatrix_apply]
    field_simp
    ring
  have hentry : ∀ i j, ∑ k ∈ s, (B i j - M k i j) ^ 2 =
      (s.card : ℝ) * (B i j - μ i j) ^ 2 + ∑ k ∈ s, (μ i j - M k i j) ^ 2 := by
    intro i j
    have hsq : ∀ k ∈ s, (B i j - M k i j) ^ 2 =
        (B i j - μ i j) ^ 2 + 2 * (B i j - μ i j) * (μ i j - M k i j) +
          (μ i j - M k i j) ^ 2 := by
      intro k _
      ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcenter i j, mul_zero, add_zero]
  calc
    ∑ k ∈ s, ∑ i, ∑ j, (B i j - M k i j) ^ 2
        = ∑ i, ∑ k ∈ s, ∑ j, (B i j - M k i j) ^ 2 := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k ∈ s, (B i j - M k i j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ((s.card : ℝ) * (B i j - μ i j) ^ 2 + ∑ k ∈ s, (μ i j - M k i j) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hentry i j
    _ = (s.card : ℝ) * ∑ i, ∑ j, (B i j - μ i j) ^ 2 +
          ∑ i, ∑ j, ∑ k ∈ s, (μ i j - M k i j) ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (s.card : ℝ) * ∑ i, ∑ j, (B i j - μ i j) ^ 2 +
          ∑ i, ∑ k ∈ s, ∑ j, (μ i j - M k i j) ^ 2 := by
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (s.card : ℝ) * ∑ i, ∑ j, (B i j - μ i j) ^ 2 +
          ∑ k ∈ s, ∑ i, ∑ j, (μ i j - M k i j) ^ 2 := by
      congr 1
      exact Finset.sum_comm

/-- Global least-squares optimality of `OptimalControl.frobeniusMeanMatrix`: the empirical sample
mean minimizes the sum of squared Frobenius distances over all matrices `B`. -/
theorem sum_frobeniusInner_frobeniusMeanMatrix_le {ι n m : Type*} [Fintype n] [Fintype m]
    {s : Finset ι} (hs : s.Nonempty) (M : ι → Matrix n m ℝ) (B : Matrix n m ℝ) :
    ∑ k ∈ s, ∑ i, ∑ j, (frobeniusMeanMatrix s M i j - M k i j) ^ 2 ≤
      ∑ k ∈ s, ∑ i, ∑ j, (B i j - M k i j) ^ 2 := by
  rw [sum_frobeniusInner_eq_bias_variance hs M B]
  have hbias : 0 ≤ (s.card : ℝ) * ∑ i, ∑ j, (B i j - frobeniusMeanMatrix s M i j) ^ 2 := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end FrobeniusMean

end OptimalControl
