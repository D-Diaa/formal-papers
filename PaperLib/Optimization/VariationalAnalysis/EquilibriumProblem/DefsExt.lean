module

public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import PaperLib.Optimization.VariationalAnalysis.EquilibriumProblem.Defs

/-!
# Equilibrium Problems, Bifunction Monotonicity, and Lipschitz-Type Bounds

Foundations for Fan–Stampacchia equilibrium problems `0 ≤ f x y` for all `y ∈ C` on general
carrier types, (semi)normed additive groups, and real inner product spaces:

1. **Equilibrium solutions (`PaperLib.Optimization.equilibriumSet`)**: nonnegative scaling and
   additive closure on `PaperLib.Optimization.equilibriumSet`, and exact identification of
   variational inequality solutions `VI(C, G)` with equilibria of the gap bifunction
   `(x, y) ↦ ⟪G x, y - x⟫`.
2. **Bifunction monotonicity and Lipschitz-type classes**:
   `PaperLib.Optimization.IsMonotoneBifunctionOn`,
   `PaperLib.Optimization.IsStronglyPseudomonotoneBifunctionOn`,
   `PaperLib.Optimization.IsPseudomonotoneBifunctionOn`, and
   `PaperLib.Optimization.IsLipschitzBifunctionOn`, with definitional unfoldings, subset
   restriction (`.mono`), modulus monotonicity (`.mono_modulus`), nonnegative scaling (`.smul`),
   and additive closure (`.add`).
3. **Hierarchy, uniqueness, and variational inequality bridges**: monotone and `β`-strongly
   pseudomonotone (`0 ≤ β`) bifunctions are pseudomonotone; `β`-strongly pseudomonotone (`0 < β`)
   bifunctions admit at most one equilibrium solution; and the variational inequality bifunction
   bridges operator monotonicity, pseudomonotonicity, strong monotonicity, and Lipschitz continuity
   on `C` to the corresponding bifunction classes.
4. **Domain-authentic separation and nonexistence witnesses**: `(x, y) ↦ (2 - x) * (y - x)` on
   `[0, 1]` separates pseudomonotonicity from monotonicity with unique equilibrium `0`; the zero
   bifunction on any `[Nontrivial E]` normed additive group separates monotonicity from strong
   pseudomonotonicity; `GameTheory.planarSkew` on `Metric.closedBall 0 1` in
   `EuclideanSpace ℝ (Fin 2)` is monotone, `(1 / 2, 1 / 2)`-Lipschitz-type, has unique
   equilibrium `0`, yet fails `β`-strong pseudomonotonicity for every `0 < β`; and
   `(x, y) ↦ -(y - x)` on `Set.univ : Set ℝ` is monotone and `(0, 0)`-Lipschitz-type yet admits
   no equilibrium solution.

## Main declarations

- `PaperLib.Optimization.mem_equilibriumSet_smul`,
  `PaperLib.Optimization.mem_equilibriumSet_add`,
  `PaperLib.Optimization.mem_equilibriumSet_viBifunction_inner_iff`,
  `PaperLib.Optimization.equilibriumSet_viBifunction_inner_eq`: scaling/additive closure of
  `PaperLib.Optimization.equilibriumSet` and inner-product VI bridge.
- `PaperLib.Optimization.IsMonotoneBifunctionOn`,
  `PaperLib.Optimization.isMonotoneBifunctionOn_def`,
  `PaperLib.Optimization.isMonotoneBifunctionOn_iff`,
  `PaperLib.Optimization.IsMonotoneBifunctionOn.mono`,
  `PaperLib.Optimization.IsMonotoneBifunctionOn.smul`,
  `PaperLib.Optimization.IsMonotoneBifunctionOn.add`: monotone bifunctions.
- `PaperLib.Optimization.IsStronglyPseudomonotoneBifunctionOn`,
  `PaperLib.Optimization.isStronglyPseudomonotoneBifunctionOn_def`,
  `PaperLib.Optimization.isStronglyPseudomonotoneBifunctionOn_iff`,
  `PaperLib.Optimization.IsStronglyPseudomonotoneBifunctionOn.mono`,
  `PaperLib.Optimization.IsStronglyPseudomonotoneBifunctionOn.mono_modulus`,
  `PaperLib.Optimization.IsStronglyPseudomonotoneBifunctionOn.smul`: strongly pseudomonotone
  bifunctions.
- `PaperLib.Optimization.IsPseudomonotoneBifunctionOn`,
  `PaperLib.Optimization.isPseudomonotoneBifunctionOn_def`,
  `PaperLib.Optimization.isPseudomonotoneBifunctionOn_iff`,
  `PaperLib.Optimization.IsPseudomonotoneBifunctionOn.mono`,
  `PaperLib.Optimization.IsPseudomonotoneBifunctionOn.smul`: pseudomonotone bifunctions.
- `PaperLib.Optimization.IsLipschitzBifunctionOn`,
  `PaperLib.Optimization.isLipschitzBifunctionOn_def`,
  `PaperLib.Optimization.isLipschitzBifunctionOn_iff`,
  `PaperLib.Optimization.IsLipschitzBifunctionOn.mono`,
  `PaperLib.Optimization.IsLipschitzBifunctionOn.mono_modulus`,
  `PaperLib.Optimization.IsLipschitzBifunctionOn.smul`,
  `PaperLib.Optimization.IsLipschitzBifunctionOn.add`: Lipschitz-type bifunctions.
- `PaperLib.Optimization.IsMonotoneBifunctionOn.isPseudomonotoneBifunctionOn`,
  `PaperLib.Optimization.IsStronglyPseudomonotoneBifunctionOn.isPseudomonotoneBifunctionOn`,
  `PaperLib.Optimization.IsStronglyPseudomonotoneBifunctionOn.eq_of_mem_equilibriumSet`,
  `PaperLib.Optimization.isMonotoneBifunctionOn_viBifunction_iff`,
  `PaperLib.Optimization.isPseudomonotoneBifunctionOn_viBifunction_iff`,
  `PaperLib.Optimization.isStronglyPseudomonotoneBifunctionOn_of_isStronglyMonotoneOperatorOn`,
  `PaperLib.Optimization.isLipschitzBifunctionOn_viBifunction_of_lipschitzOnWith`: hierarchy,
  uniqueness, and VI-operator bridges.
- `PaperLib.Optimization.isPseudomonotoneBifunctionOn_Icc_two_sub`,
  `PaperLib.Optimization.isMonotoneBifunctionOn_zero_not_stronglyPseudomonotone`,
  `PaperLib.Optimization.isMonotoneBifunctionOn_planarSkew_viBifunction`,
  `PaperLib.Optimization.not_exists_mem_equilibriumSet_real_univ_const_neg_one`: positive and
  separation witnesses.

## References

- D. S. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, SIAM, 2000, doi:10.1137/1.9780898719451.
- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, doi:10.1007/b97544.
- A. Tada and W. Takahashi, *Weak and Strong Convergence Theorems for a Nonexpansive Mapping and
  an Equilibrium Problem*, J. Optim. Theory Appl. 133 (2007), 359–370,
  doi:10.1007/s10957-007-9187-z.
- S. Takahashi and W. Takahashi, *Strong convergence theorem for a generalized equilibrium problem
  and a nonexpansive mapping in a Hilbert space*, Nonlinear Anal. 69 (2008), 1025–1033,
  doi:10.1016/j.na.2008.02.042.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, doi:10.1007/978-3-319-48311-5.
-/

public section

open scoped NNReal

namespace PaperLib.Optimization

section EquilibriumAndTypeDefs

variable {E : Type*}

/-- Scaling a bifunction by a nonnegative scalar preserves equilibrium solutions. -/
theorem mem_equilibriumSet_smul {f : E → E → ℝ} {C : Set E} {v : E}
    (h : v ∈ equilibriumSet C f) {c : ℝ} (hc : 0 ≤ c) :
    v ∈ equilibriumSet C (fun x y ↦ c * f x y) :=
  ⟨h.1, fun z hz ↦ mul_nonneg hc (h.2 z hz)⟩

/-- Adding two bifunctions preserves any common equilibrium solution. -/
theorem mem_equilibriumSet_add {f g : E → E → ℝ} {C : Set E} {v : E}
    (hf : v ∈ equilibriumSet C f) (hg : v ∈ equilibriumSet C g) :
    v ∈ equilibriumSet C (fun x y ↦ f x y + g x y) :=
  ⟨hf.1, fun z hz ↦ add_nonneg (hf.2 z hz) (hg.2 z hz)⟩

/-- A bifunction `f : E → E → ℝ` is monotone on `C : Set E` if `f s w + f w s ≤ 0` for all
`s, w ∈ C`. -/
@[expose]
def IsMonotoneBifunctionOn (C : Set E) (f : E → E → ℝ) : Prop :=
  ∀ s ∈ C, ∀ w ∈ C, f s w + f w s ≤ 0

/-- Definitional unfolding of `PaperLib.Optimization.IsMonotoneBifunctionOn`. -/
lemma isMonotoneBifunctionOn_def (C : Set E) (f : E → E → ℝ) :
    IsMonotoneBifunctionOn C f = (∀ s ∈ C, ∀ w ∈ C, f s w + f w s ≤ 0) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsMonotoneBifunctionOn`. -/
@[grind =]
lemma isMonotoneBifunctionOn_iff {C : Set E} {f : E → E → ℝ} :
    IsMonotoneBifunctionOn C f ↔ ∀ s ∈ C, ∀ w ∈ C, f s w + f w s ≤ 0 :=
  Iff.rfl

/-- Monotonicity of a bifunction is hereditary under passing to subsets of `C`. -/
theorem IsMonotoneBifunctionOn.mono {C₁ C₂ : Set E} {f : E → E → ℝ}
    (h : IsMonotoneBifunctionOn C₂ f) (hsub : C₁ ⊆ C₂) :
    IsMonotoneBifunctionOn C₁ f :=
  fun s hs w hw ↦ h s (hsub hs) w (hsub hw)

/-- Scaling a monotone bifunction on `C` by a nonnegative scalar preserves monotonicity. -/
theorem IsMonotoneBifunctionOn.smul {C : Set E} {f : E → E → ℝ}
    (h : IsMonotoneBifunctionOn C f) {c : ℝ} (hc : 0 ≤ c) :
    IsMonotoneBifunctionOn C (fun x y ↦ c * f x y) := by
  intro s hs w hw
  rw [← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos hc (h s hs w hw)

/-- The sum of two monotone bifunctions on `C` is monotone on `C`. -/
theorem IsMonotoneBifunctionOn.add {C : Set E} {f g : E → E → ℝ}
    (hf : IsMonotoneBifunctionOn C f) (hg : IsMonotoneBifunctionOn C g) :
    IsMonotoneBifunctionOn C (fun x y ↦ f x y + g x y) := by
  intro s hs w hw
  linarith [hf s hs w hw, hg s hs w hw]

/-- A bifunction `f : E → E → ℝ` is pseudomonotone on `C : Set E` if `0 ≤ f s w` implies
`f w s ≤ 0` for all `s, w ∈ C`. -/
@[expose]
def IsPseudomonotoneBifunctionOn (C : Set E) (f : E → E → ℝ) : Prop :=
  ∀ s ∈ C, ∀ w ∈ C, 0 ≤ f s w → f w s ≤ 0

/-- Definitional unfolding of `PaperLib.Optimization.IsPseudomonotoneBifunctionOn`. -/
lemma isPseudomonotoneBifunctionOn_def (C : Set E) (f : E → E → ℝ) :
    IsPseudomonotoneBifunctionOn C f = (∀ s ∈ C, ∀ w ∈ C, 0 ≤ f s w → f w s ≤ 0) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsPseudomonotoneBifunctionOn`. -/
@[grind =]
lemma isPseudomonotoneBifunctionOn_iff {C : Set E} {f : E → E → ℝ} :
    IsPseudomonotoneBifunctionOn C f ↔ ∀ s ∈ C, ∀ w ∈ C, 0 ≤ f s w → f w s ≤ 0 :=
  Iff.rfl

/-- Pseudomonotonicity of a bifunction is hereditary under passing to subsets of `C`. -/
theorem IsPseudomonotoneBifunctionOn.mono {C₁ C₂ : Set E} {f : E → E → ℝ}
    (h : IsPseudomonotoneBifunctionOn C₂ f) (hsub : C₁ ⊆ C₂) :
    IsPseudomonotoneBifunctionOn C₁ f :=
  fun s hs w hw hsw ↦ h s (hsub hs) w (hsub hw) hsw

/-- Scaling a pseudomonotone bifunction on `C` by a nonnegative scalar preserves
pseudomonotonicity. -/
theorem IsPseudomonotoneBifunctionOn.smul {C : Set E} {f : E → E → ℝ}
    (h : IsPseudomonotoneBifunctionOn C f) {c : ℝ} (hc : 0 ≤ c) :
    IsPseudomonotoneBifunctionOn C (fun x y ↦ c * f x y) := by
  intro s hs w hw hsw
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le
      (h s hs w hw ((mul_nonneg_iff_of_pos_left hc_pos).mp hsw))

/-- Every monotone bifunction on `C` is pseudomonotone on `C`. -/
theorem IsMonotoneBifunctionOn.isPseudomonotoneBifunctionOn {C : Set E} {f : E → E → ℝ}
    (h : IsMonotoneBifunctionOn C f) : IsPseudomonotoneBifunctionOn C f :=
  fun s hs w hw hsw ↦ by linarith [h s hs w hw]

end EquilibriumAndTypeDefs

section SeminormedBifunctions

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A bifunction `f : E → E → ℝ` is `β`-strongly pseudomonotone on `C : Set E` if `0 ≤ f s w`
implies `f w s + β * ‖s - w‖ ^ 2 ≤ 0` for all `s, w ∈ C`. -/
@[expose]
def IsStronglyPseudomonotoneBifunctionOn (C : Set E) (β : ℝ) (f : E → E → ℝ) : Prop :=
  ∀ s ∈ C, ∀ w ∈ C, 0 ≤ f s w → f w s + β * ‖s - w‖ ^ 2 ≤ 0

/-- Definitional unfolding of `PaperLib.Optimization.IsStronglyPseudomonotoneBifunctionOn`. -/
lemma isStronglyPseudomonotoneBifunctionOn_def (C : Set E) (β : ℝ) (f : E → E → ℝ) :
    IsStronglyPseudomonotoneBifunctionOn C β f =
      (∀ s ∈ C, ∀ w ∈ C, 0 ≤ f s w → f w s + β * ‖s - w‖ ^ 2 ≤ 0) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsStronglyPseudomonotoneBifunctionOn`. -/
@[grind =]
lemma isStronglyPseudomonotoneBifunctionOn_iff {C : Set E} {β : ℝ} {f : E → E → ℝ} :
    IsStronglyPseudomonotoneBifunctionOn C β f ↔
      ∀ s ∈ C, ∀ w ∈ C, 0 ≤ f s w → f w s + β * ‖s - w‖ ^ 2 ≤ 0 :=
  Iff.rfl

/-- Strong pseudomonotonicity is hereditary under passing to subsets of `C`. -/
theorem IsStronglyPseudomonotoneBifunctionOn.mono {C₁ C₂ : Set E} {β : ℝ} {f : E → E → ℝ}
    (h : IsStronglyPseudomonotoneBifunctionOn C₂ β f) (hsub : C₁ ⊆ C₂) :
    IsStronglyPseudomonotoneBifunctionOn C₁ β f :=
  fun s hs w hw hsw ↦ h s (hsub hs) w (hsub hw) hsw

/-- Strong pseudomonotonicity is monotone in the modulus `β`: decreasing `β` preserves the
property. -/
theorem IsStronglyPseudomonotoneBifunctionOn.mono_modulus {C : Set E} {β₁ β₂ : ℝ} {f : E → E → ℝ}
    (h : IsStronglyPseudomonotoneBifunctionOn C β₂ f) (hβ : β₁ ≤ β₂) :
    IsStronglyPseudomonotoneBifunctionOn C β₁ f := fun s hs w hw hsw ↦ by
  nlinarith [h s hs w hw hsw, sq_nonneg ‖s - w‖]

/-- Scaling a `β`-strongly pseudomonotone bifunction by `0 ≤ c` scales the modulus to `c * β`. -/
theorem IsStronglyPseudomonotoneBifunctionOn.smul {C : Set E} {β : ℝ} {f : E → E → ℝ}
    (h : IsStronglyPseudomonotoneBifunctionOn C β f) {c : ℝ} (hc : 0 ≤ c) :
    IsStronglyPseudomonotoneBifunctionOn C (c * β) (fun x y ↦ c * f x y) := by
  intro s hs w hw hsw
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hbase := h s hs w hw ((mul_nonneg_iff_of_pos_left hc_pos).mp hsw)
    have hmul : c * (f w s + β * ‖s - w‖ ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hbase
    linarith

/-- Every `β`-strongly pseudomonotone bifunction on `C` with `0 ≤ β` is pseudomonotone on `C`. -/
theorem IsStronglyPseudomonotoneBifunctionOn.isPseudomonotoneBifunctionOn {C : Set E} {β : ℝ}
    {f : E → E → ℝ} (h : IsStronglyPseudomonotoneBifunctionOn C β f) (hβ : 0 ≤ β) :
    IsPseudomonotoneBifunctionOn C f := fun s hs w hw hsw ↦ by
  nlinarith [h s hs w hw hsw, sq_nonneg ‖s - w‖]

/-- A bifunction `f : E → E → ℝ` satisfies the `(κ₁, κ₂)`-Lipschitz-type condition on `C : Set E`
if `f s z - f s w - f w z ≤ κ₁ * ‖s - w‖ ^ 2 + κ₂ * ‖w - z‖ ^ 2` for all `s, w, z ∈ C`. -/
@[expose]
def IsLipschitzBifunctionOn (C : Set E) (κ₁ κ₂ : ℝ) (f : E → E → ℝ) : Prop :=
  ∀ s ∈ C, ∀ w ∈ C, ∀ z ∈ C, f s z - f s w - f w z ≤ κ₁ * ‖s - w‖ ^ 2 + κ₂ * ‖w - z‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.IsLipschitzBifunctionOn`. -/
lemma isLipschitzBifunctionOn_def (C : Set E) (κ₁ κ₂ : ℝ) (f : E → E → ℝ) :
    IsLipschitzBifunctionOn C κ₁ κ₂ f =
      (∀ s ∈ C, ∀ w ∈ C, ∀ z ∈ C, f s z - f s w - f w z ≤ κ₁ * ‖s - w‖ ^ 2 + κ₂ * ‖w - z‖ ^ 2) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsLipschitzBifunctionOn`. -/
@[grind =]
lemma isLipschitzBifunctionOn_iff {C : Set E} {κ₁ κ₂ : ℝ} {f : E → E → ℝ} :
    IsLipschitzBifunctionOn C κ₁ κ₂ f ↔
      ∀ s ∈ C, ∀ w ∈ C, ∀ z ∈ C, f s z - f s w - f w z ≤ κ₁ * ‖s - w‖ ^ 2 + κ₂ * ‖w - z‖ ^ 2 :=
  Iff.rfl

/-- The Lipschitz-type condition is hereditary under passing to subsets of `C`. -/
theorem IsLipschitzBifunctionOn.mono {C₁ C₂ : Set E} {κ₁ κ₂ : ℝ} {f : E → E → ℝ}
    (h : IsLipschitzBifunctionOn C₂ κ₁ κ₂ f) (hsub : C₁ ⊆ C₂) :
    IsLipschitzBifunctionOn C₁ κ₁ κ₂ f :=
  fun s hs w hw z hz ↦ h s (hsub hs) w (hsub hw) z (hsub hz)

/-- The Lipschitz-type condition is monotone in both constants `κ₁, κ₂`. -/
theorem IsLipschitzBifunctionOn.mono_modulus {C : Set E} {κ₁ κ₂ κ₁' κ₂' : ℝ} {f : E → E → ℝ}
    (h : IsLipschitzBifunctionOn C κ₁ κ₂ f) (h₁ : κ₁ ≤ κ₁') (h₂ : κ₂ ≤ κ₂') :
    IsLipschitzBifunctionOn C κ₁' κ₂' f := fun s hs w hw z hz ↦ by
  nlinarith [h s hs w hw z hz, sq_nonneg ‖s - w‖, sq_nonneg ‖w - z‖]

/-- Scaling a `(κ₁, κ₂)`-Lipschitz-type bifunction by `0 ≤ c` scales the constants to
`(c * κ₁, c * κ₂)`. -/
theorem IsLipschitzBifunctionOn.smul {C : Set E} {κ₁ κ₂ : ℝ} {f : E → E → ℝ}
    (h : IsLipschitzBifunctionOn C κ₁ κ₂ f) {c : ℝ} (hc : 0 ≤ c) :
    IsLipschitzBifunctionOn C (c * κ₁) (c * κ₂) (fun x y ↦ c * f x y) := by
  intro s hs w hw z hz
  have hmul := mul_le_mul_of_nonneg_left (h s hs w hw z hz) hc
  linarith

/-- Adding two Lipschitz-type bifunctions on `C` adds their respective constants. -/
theorem IsLipschitzBifunctionOn.add {C : Set E} {κ₁ κ₂ μ₁ μ₂ : ℝ} {f g : E → E → ℝ}
    (hf : IsLipschitzBifunctionOn C κ₁ κ₂ f) (hg : IsLipschitzBifunctionOn C μ₁ μ₂ g) :
    IsLipschitzBifunctionOn C (κ₁ + μ₁) (κ₂ + μ₂) (fun x y ↦ f x y + g x y) := by
  intro s hs w hw z hz
  linarith [hf s hs w hw z hz, hg s hs w hw z hz]

end SeminormedBifunctions

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E]

/-- Uniqueness of equilibrium solutions for strongly pseudomonotone bifunctions: if `f` is
`β`-strongly pseudomonotone on `C` with `0 < β`, any two solutions in `equilibriumSet C f`
coincide. -/
theorem IsStronglyPseudomonotoneBifunctionOn.eq_of_mem_equilibriumSet {C : Set E} {β : ℝ}
    {f : E → E → ℝ} (h : IsStronglyPseudomonotoneBifunctionOn C β f) (hβ : 0 < β) {u v : E}
    (hu : u ∈ equilibriumSet C f) (hv : v ∈ equilibriumSet C f) : u = v := by
  have hstr := h u hu.1 v hv.1 (hu.2 v hv.1)
  have hvu : 0 ≤ f v u := hv.2 u hu.1
  have hsq : ‖u - v‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖u - v‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end Uniqueness

section VIBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equilibrium solutions of the variational-inequality gap bifunction `(x, y) ↦ ⟪G x, y - x⟫`
coincide with Stampacchia variational inequality solutions of `VI(C, G)`. -/
theorem mem_equilibriumSet_viBifunction_inner_iff {C : Set E} {G : E → E} {v : E} :
    v ∈ equilibriumSet C (fun x y ↦ inner ℝ (G x) (y - x)) ↔
      GameTheory.IsVariationalInequalitySol C G v := by
  rw [mem_equilibriumSet_iff, GameTheory.isVariationalInequalitySol_iff]

/-- Set-level identification of `equilibriumSet` for the variational-inequality gap bifunction
with `{v | GameTheory.IsVariationalInequalitySol C G v}`. -/
theorem equilibriumSet_viBifunction_inner_eq (C : Set E) (G : E → E) :
    equilibriumSet C (fun x y ↦ inner ℝ (G x) (y - x)) =
      {v | GameTheory.IsVariationalInequalitySol C G v} := by
  ext v
  exact mem_equilibriumSet_viBifunction_inner_iff

/-- The gap bifunction `(x, y) ↦ ⟪G x, y - x⟫` is monotone on `C` if and only if `G` is a
monotone operator on `C`. -/
theorem isMonotoneBifunctionOn_viBifunction_iff {C : Set E} {G : E → E} :
    IsMonotoneBifunctionOn C (fun x y ↦ inner ℝ (G x) (y - x)) ↔
      GameTheory.IsMonotoneOperatorOn C G := by
  rw [isMonotoneBifunctionOn_iff, GameTheory.isMonotoneOperatorOn_iff]
  refine forall₂_congr fun s _ ↦ forall₂_congr fun w _ ↦ ?_
  have hrew : inner ℝ (G s) (w - s) + inner ℝ (G w) (s - w) =
      -(inner ℝ (G s - G w) (s - w)) := by
    rw [show w - s = -(s - w) by abel, inner_neg_right, inner_sub_left]
    ring
  rw [hrew, neg_nonpos]

/-- The gap bifunction `(x, y) ↦ ⟪G x, y - x⟫` is pseudomonotone on `C` if and only if `G` is a
pseudo-monotone operator on `C`. -/
theorem isPseudomonotoneBifunctionOn_viBifunction_iff {C : Set E} {G : E → E} :
    IsPseudomonotoneBifunctionOn C (fun x y ↦ inner ℝ (G x) (y - x)) ↔
      GameTheory.IsPseudoMonotoneOperatorOn C G := by
  rw [isPseudomonotoneBifunctionOn_iff, GameTheory.isPseudoMonotoneOperatorOn_iff]
  refine forall₂_congr fun s _ ↦ forall₂_congr fun w _ ↦ imp_congr_right fun _ ↦ ?_
  rw [show s - w = -(w - s) by abel, inner_neg_right, neg_nonpos]

/-- Every `β`-strongly monotone operator `G` on `C` induces a `β`-strongly pseudomonotone gap
bifunction `(x, y) ↦ ⟪G x, y - x⟫` on `C`. -/
theorem isStronglyPseudomonotoneBifunctionOn_of_isStronglyMonotoneOperatorOn {C : Set E} {β : ℝ}
    {G : E → E} (hG : GameTheory.IsStronglyMonotoneOperatorOn C β G) :
    IsStronglyPseudomonotoneBifunctionOn C β (fun x y ↦ inner ℝ (G x) (y - x)) := by
  intro s hs w hw hsw
  have hstr := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hG) s hs w hw
  have hrew : inner ℝ (G s - G w) (s - w) =
      -(inner ℝ (G s) (w - s)) - inner ℝ (G w) (s - w) := by
    rw [inner_sub_left, show s - w = -(w - s) by abel, inner_neg_right]
  rw [hrew] at hstr
  linarith

/-- Every `L`-Lipschitz operator `G` on `C` induces a `(L / 2, L / 2)`-Lipschitz-type gap
bifunction `(x, y) ↦ ⟪G x, y - x⟫` on `C`. -/
theorem isLipschitzBifunctionOn_viBifunction_of_lipschitzOnWith {C : Set E} {L : ℝ≥0} {G : E → E}
    (hG : LipschitzOnWith L G C) :
    IsLipschitzBifunctionOn C ((L : ℝ) / 2) ((L : ℝ) / 2) (fun x y ↦ inner ℝ (G x) (y - x)) := by
  intro s hs w hw z _
  have hid : inner ℝ (G s) (z - s) - inner ℝ (G s) (w - s) - inner ℝ (G w) (z - w) =
      inner ℝ (G s - G w) (z - w) := by
    rw [← inner_sub_right, show (z - s) - (w - s) = z - w by abel, inner_sub_left]
  have hdist : ‖G s - G w‖ ≤ (L : ℝ) * ‖s - w‖ := by
    simpa only [dist_eq_norm] using hG.dist_le_mul s hs w hw
  have hinner : inner ℝ (G s - G w) (z - w) ≤ (L : ℝ) * (‖s - w‖ * ‖w - z‖) := by
    calc inner ℝ (G s - G w) (z - w)
        ≤ ‖G s - G w‖ * ‖z - w‖ := real_inner_le_norm _ _
      _ = ‖G s - G w‖ * ‖w - z‖ := by rw [norm_sub_rev z w]
      _ ≤ ((L : ℝ) * ‖s - w‖) * ‖w - z‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
      _ = (L : ℝ) * (‖s - w‖ * ‖w - z‖) := by ring
  have hsq : ‖s - w‖ * ‖w - z‖ ≤ (1 / 2 : ℝ) * ‖s - w‖ ^ 2 + (1 / 2 : ℝ) * ‖w - z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖s - w‖ - ‖w - z‖)]
  have ham : (L : ℝ) * (‖s - w‖ * ‖w - z‖) ≤
      ((L : ℝ) / 2) * ‖s - w‖ ^ 2 + ((L : ℝ) / 2) * ‖w - z‖ ^ 2 := by
    calc (L : ℝ) * (‖s - w‖ * ‖w - z‖)
        ≤ (L : ℝ) * ((1 / 2 : ℝ) * ‖s - w‖ ^ 2 + (1 / 2 : ℝ) * ‖w - z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (L.2 : 0 ≤ (L : ℝ))
      _ = ((L : ℝ) / 2) * ‖s - w‖ ^ 2 + ((L : ℝ) / 2) * ‖w - z‖ ^ 2 := by ring
  exact hid ▸ hinner.trans ham

end VIBridges

section Witnesses

/-- On `[0, 1] ⊆ ℝ`, `(x, y) ↦ (2 - x) * (y - x)` is pseudomonotone, not monotone, and admits
`0` as its unique equilibrium solution. -/
theorem isPseudomonotoneBifunctionOn_Icc_two_sub :
    let C : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ → ℝ := fun x y ↦ (2 - x) * (y - x)
    IsPseudomonotoneBifunctionOn C f ∧ ¬ IsMonotoneBifunctionOn C f ∧
      ∀ x : ℝ, x ∈ equilibriumSet C f ↔ x = 0 := by
  intro C f
  have hvi : f = fun x y : ℝ ↦ inner ℝ (2 - x) (y - x) := by
    ext x y
    simp only [f, RCLike.inner_apply, conj_trivial]
    ring
  have hpseudo : IsPseudomonotoneBifunctionOn C f := by
    rw [hvi, isPseudomonotoneBifunctionOn_viBifunction_iff]
    exact GameTheory.isPseudoMonotoneOperatorOn_Icc_two_sub
  have hnot_mono : ¬ IsMonotoneBifunctionOn C f := by
    rw [hvi, isMonotoneBifunctionOn_viBifunction_iff]
    exact GameTheory.not_isMonotoneOperatorOn_Icc_two_sub
  refine ⟨hpseudo, hnot_mono, fun x ↦ ⟨fun ⟨⟨hx0, hx1⟩, hsol⟩ ↦ ?_, ?_⟩⟩
  · have h0 := hsol 0 (by norm_num [C])
    have hpos : 0 < 2 - x := by linarith
    have hle : x ≤ 0 := by nlinarith [h0, hpos]
    linarith
  · rintro rfl
    refine ⟨by norm_num [C], fun y ⟨hy0, _⟩ ↦ ?_⟩
    dsimp only [f]
    nlinarith

/-- On any nontrivial normed additive group `E`, the zero bifunction is monotone and
pseudomonotone on `Set.univ`, yet fails `β`-strong pseudomonotonicity for every `0 < β`. -/
theorem isMonotoneBifunctionOn_zero_not_stronglyPseudomonotone {E : Type*} [NormedAddCommGroup E]
    [Nontrivial E] {β : ℝ} (hβ : 0 < β) :
    IsMonotoneBifunctionOn (Set.univ : Set E) (fun _ _ : E ↦ (0 : ℝ)) ∧
      IsPseudomonotoneBifunctionOn (Set.univ : Set E) (fun _ _ : E ↦ (0 : ℝ)) ∧
      ¬ IsStronglyPseudomonotoneBifunctionOn (Set.univ : Set E) β (fun _ _ : E ↦ (0 : ℝ)) := by
  have hmono : IsMonotoneBifunctionOn (Set.univ : Set E) (fun _ _ : E ↦ (0 : ℝ)) :=
    fun _ _ _ _ ↦ by norm_num
  refine ⟨hmono, hmono.isPseudomonotoneBifunctionOn, fun hstr ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hle := hstr x (Set.mem_univ x) 0 (Set.mem_univ 0) le_rfl
  have hpos : 0 < β * ‖x - 0‖ ^ 2 :=
    mul_pos hβ (sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hx)))
  linarith

/-- On `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`, the planar-rotation gap bifunction
`(x, y) ↦ ⟪GameTheory.planarSkew x, y - x⟫` is monotone and `(1 / 2, 1 / 2)`-Lipschitz-type, has
`0` as its unique equilibrium solution, yet is not `β`-strongly pseudomonotone for any `0 < β`. -/
theorem isMonotoneBifunctionOn_planarSkew_viBifunction :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ inner ℝ (GameTheory.planarSkew x) (y - x)
    IsMonotoneBifunctionOn C f ∧ IsLipschitzBifunctionOn C (1 / 2) (1 / 2) f ∧
      (∀ x, x ∈ equilibriumSet C f ↔ x = 0) ∧
      ∀ β : ℝ, 0 < β → ¬ IsStronglyPseudomonotoneBifunctionOn C β f := by
  intro C f
  have hmono : IsMonotoneBifunctionOn C f :=
    isMonotoneBifunctionOn_viBifunction_iff.mpr (GameTheory.isMonotoneOperatorOn_planarSkew C)
  have hlip : IsLipschitzBifunctionOn C (1 / 2) (1 / 2) f := by
    simpa using isLipschitzBifunctionOn_viBifunction_of_lipschitzOnWith
      (GameTheory.lipschitzOnWith_one_planarSkew C)
  have huniq : ∀ x, x ∈ equilibriumSet C f ↔ x = 0 := fun x ↦ by
    rw [mem_equilibriumSet_viBifunction_inner_iff]
    exact GameTheory.isVariationalInequalitySol_closedBall_planarSkew_iff x
  refine ⟨hmono, hlip, huniq, fun β hβ hstr ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ C := by simp [C, e₀, Metric.mem_closedBall, dist_zero_right]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := Metric.mem_closedBall_self zero_le_one
  have he₀_inner : inner ℝ (GameTheory.planarSkew e₀) (0 - e₀) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e₀]
  have h0_inner : inner ℝ (GameTheory.planarSkew 0) (e₀ - 0) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  have hle := hstr e₀ he₀_mem 0 h0_mem he₀_inner.ge
  have hnorm : ‖e₀ - 0‖ = 1 := by simp [e₀]
  dsimp only [f] at hle
  rw [h0_inner, hnorm] at hle
  linarith

/-- On `Set.univ : Set ℝ`, the constant-drift bifunction `(x, y) ↦ -(y - x)` is monotone and
`(0, 0)`-Lipschitz-type yet admits no equilibrium solution. -/
theorem not_exists_mem_equilibriumSet_real_univ_const_neg_one :
    let f : ℝ → ℝ → ℝ := fun x y ↦ -(y - x)
    IsMonotoneBifunctionOn (Set.univ : Set ℝ) f ∧
      IsLipschitzBifunctionOn (Set.univ : Set ℝ) 0 0 f ∧
      ¬ ∃ x : ℝ, x ∈ equilibriumSet Set.univ f := by
  intro f
  have hvi : f = fun x y : ℝ ↦ inner ℝ (-1 : ℝ) (y - x) := by
    ext x y
    simp only [f, RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨fun s _ w _ ↦ by dsimp only [f]; linarith,
    fun s _ w _ z _ ↦ by dsimp only [f]; linarith, ?_⟩
  rw [hvi]
  simp_rw [mem_equilibriumSet_viBifunction_inner_iff]
  exact GameTheory.not_exists_isVariationalInequalitySol_real_univ_const_neg_one

end Witnesses

end PaperLib.Optimization
