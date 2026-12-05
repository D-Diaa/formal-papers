module

public import PaperLib.Analysis.Distribution.TorusDistribution.Sobolev
public import PaperLib.Analysis.Distribution.TorusDistribution.SobolevDuality
public import PaperLib.Dynamics.AubryMather.Torus
public import PaperLib.Probability.SingularSPDE.TorusWhiteNoise
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Parabolic Diffusion and Discrete Approximation on the Torus

Paper-independent periodic analysis on $\mathbb{T}^d = \mathrm{UnitAddTorus}(\mathrm{Fin}\ d)$
under standard Lean axioms: periodic lifts, $C^k(\mathbb{T}^d)$ and $C^{j,k}$ norms, spatial and
parabolic Hölder spaces via `TauCeti.CkHolderSpace` and `TauCeti.ParabolicC2HolderSpace`,
classical quasilinear parabolic diffusion solutions, the linearized elliptic operator and backward
evolution semigroups, the discrete Laplacian $\Delta_j^n$ with summation by parts and $O(n^{-2})$
fourth-order Taylor approximation, negative-order Sobolev spaces $\mathcal{H}_{-r}(\mathbb{T}^d)$
with Dirac membership and fluctuation fields, and zero-axiom positive and negative witnesses.
-/

public section

namespace UnitAddTorus

open MeasureTheory Set Filter Topology PaperLib.UnitAddTorus
open scoped NNReal ContDiff

/-! ## Section 1: Periodic Lifts, Coordinate Partials, Norms, and Hölder Spaces -/
/-- Periodic lift of a real-valued function on $\mathbb{T}^d$ to `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def torusLiftReal (d : ℕ) (F : UnitAddTorus (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ F (Dynamics.toUnitAddTorus x)

/-- Evaluation of `torusLiftReal` at a point. -/
@[simp] theorem torusLiftReal_apply (d : ℕ) (F : UnitAddTorus (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : torusLiftReal d F x = F (Dynamics.toUnitAddTorus x) := rfl

/-- Every periodic lift `torusLiftReal d F` is $\mathbb{Z}^d$-lattice periodic. -/
theorem isLatticePeriodic_torusLiftReal (d : ℕ) (F : UnitAddTorus (Fin d) → ℝ) :
    Dynamics.IsLatticePeriodic (torusLiftReal d F) := by
  rw [Dynamics.isLatticePeriodic_iff]
  intro x k; simp [torusLiftReal_apply, Dynamics.toUnitAddTorus_intShift]

/-- Coordinate partial derivative $\partial_{x_j} F$ on $\mathbb{T}^d$, recalling
`ProbabilityTheory.torusPartialDeriv`. -/
noncomputable abbrev torusPartial {d : ℕ} (j : Fin d) (F : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ProbabilityTheory.torusPartialDeriv j F x

/-- Evaluation of `torusPartial` at a point. -/
theorem torusPartial_apply {d : ℕ} (j : Fin d) (F : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : torusPartial j F x =
      deriv (fun s : ℝ ↦ F (Function.update x j (x j + (s : AddCircle (1 : ℝ))))) 0 := rfl

/-- Coordinate partial derivative of a constant function vanishes. -/
theorem torusPartial_const {d : ℕ} (j : Fin d) (c : ℝ) (x : UnitAddTorus (Fin d)) :
    torusPartial j (fun _ ↦ c) x = 0 :=
  ProbabilityTheory.torusPartialDeriv_const j c x

/-- Iterated coordinate partial derivative $\partial_{x_j}^m F$ on $\mathbb{T}^d$. -/
@[expose] noncomputable def torusIterPartial {d : ℕ} (j : Fin d) :
    ℕ → (UnitAddTorus (Fin d) → ℝ) → UnitAddTorus (Fin d) → ℝ
  | 0, F => F
  | m + 1, F => torusPartial j (torusIterPartial j m F)

/-- Zeroth iterated coordinate partial derivative is the identity. -/
@[simp] theorem torusIterPartial_zero {d : ℕ} (j : Fin d) (F : UnitAddTorus (Fin d) → ℝ) :
    torusIterPartial j 0 F = F := rfl

/-- Successor step of `torusIterPartial`. -/
@[simp] theorem torusIterPartial_succ {d : ℕ} (j : Fin d) (m : ℕ) (F : UnitAddTorus (Fin d) → ℝ) :
    torusIterPartial j (m + 1) F = torusPartial j (torusIterPartial j m F) := rfl

/-- First iterated coordinate partial derivative agrees with `torusPartial`. -/
@[simp] theorem torusIterPartial_one {d : ℕ} (j : Fin d) (F : UnitAddTorus (Fin d) → ℝ) :
    torusIterPartial j 1 F = torusPartial j F := rfl

/-- Positive-order iterated partial derivative of a constant function vanishes. -/
@[simp] theorem torusIterPartial_const_succ {d : ℕ} (j : Fin d) (m : ℕ) (c : ℝ)
    (x : UnitAddTorus (Fin d)) : torusIterPartial j (m + 1) (fun _ ↦ c) x = 0 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [torusIterPartial_succ, funext ih, torusPartial_const]

/-- Multi-index partial derivative $\partial_{x_1}^{\alpha_1}\cdots\partial_{x_d}^{\alpha_d} F$. -/
@[expose] noncomputable def torusMultiPartial {d : ℕ} (α : Fin d → ℕ)
    (F : UnitAddTorus (Fin d) → ℝ) : UnitAddTorus (Fin d) → ℝ :=
  (List.finRange d).foldr (fun j G ↦ torusIterPartial j (α j) G) F

/-- Unfolding formula for `torusMultiPartial`. -/
theorem torusMultiPartial_def {d : ℕ} (α : Fin d → ℕ) (F : UnitAddTorus (Fin d) → ℝ) :
    torusMultiPartial α F = (List.finRange d).foldr (fun j G ↦ torusIterPartial j (α j) G) F :=
  rfl

/-- Multi-index partial derivative of order zero is the identity. -/
@[simp] theorem torusMultiPartial_zero {d : ℕ} (F : UnitAddTorus (Fin d) → ℝ) :
    torusMultiPartial (0 : Fin d → ℕ) F = F := by
  have h : ∀ l : List (Fin d), l.foldr (fun j G ↦ torusIterPartial j 0 G) F = F := fun l ↦ by
    induction l with | nil => rfl | cons _ _ _ => simp [List.foldr]
  exact h (List.finRange d)

/-- Membership in $C^k(\mathbb{T}^d)$ via $C^k$ regularity of the periodic lift. -/
@[expose] def IsTorusCk {d : ℕ} (k : ℕ) (F : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ContDiff ℝ k (torusLiftReal d F)

/-- Characterization of `IsTorusCk`. -/
@[simp] theorem isTorusCk_iff {d : ℕ} {k : ℕ} {F : UnitAddTorus (Fin d) → ℝ} :
    IsTorusCk k F ↔ ContDiff ℝ k (torusLiftReal d F) := Iff.rfl

/-- Constant functions on $\mathbb{T}^d$ are $C^k$ for every $k \in \mathbb{N}$. -/
theorem isTorusCk_const {d : ℕ} (k : ℕ) (c : ℝ) :
    IsTorusCk k (fun _ : UnitAddTorus (Fin d) ↦ c) := contDiff_const

/-- The $C^k(\mathbb{T}^d)$ norm: sum of supremum norms of multi-index partials up to order $k$. -/
@[expose] noncomputable def torusCkNorm {d : ℕ} (k : ℕ) (F : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∑ α ∈ (Finset.univ : Finset (Fin d → Fin (k + 1))).filter (fun α ↦ ∑ i, (α i).val ≤ k),
    ⨆ x : UnitAddTorus (Fin d), |torusMultiPartial (fun i ↦ (α i).val) F x|

/-- Unfolding formula for `torusCkNorm`. -/
theorem torusCkNorm_def {d : ℕ} (k : ℕ) (F : UnitAddTorus (Fin d) → ℝ) :
    torusCkNorm k F =
      ∑ α ∈ (Finset.univ : Finset (Fin d → Fin (k + 1))).filter (fun α ↦ ∑ i, (α i).val ≤ k),
        ⨆ x : UnitAddTorus (Fin d), |torusMultiPartial (fun i ↦ (α i).val) F x| := rfl

/-- The $C^k(\mathbb{T}^d)$ norm is nonnegative. -/
theorem torusCkNorm_nonneg {d : ℕ} (k : ℕ) (F : UnitAddTorus (Fin d) → ℝ) :
    0 ≤ torusCkNorm k F := Finset.sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Space-time norm $\|F\|_{T,p} = \sup_{0 \le t \le T} \|F(t, \cdot)\|_{C^p(\mathbb{T}^d)}$. -/
@[expose] noncomputable def torusTimeSpaceNorm {d : ℕ} (T : ℝ) (p : ℕ)
    (F : ℝ → UnitAddTorus (Fin d) → ℝ) : ℝ := ⨆ t : Set.Icc (0 : ℝ) T, torusCkNorm p (F t.1)

/-- Unfolding formula for `torusTimeSpaceNorm`. -/
theorem torusTimeSpaceNorm_def {d : ℕ} (T : ℝ) (p : ℕ) (F : ℝ → UnitAddTorus (Fin d) → ℝ) :
    torusTimeSpaceNorm T p F = ⨆ t : Set.Icc (0 : ℝ) T, torusCkNorm p (F t.1) := rfl

/-- The space-time norm $\|F\|_{T,p}$ is nonnegative. -/
theorem torusTimeSpaceNorm_nonneg {d : ℕ} (T : ℝ) (p : ℕ) (F : ℝ → UnitAddTorus (Fin d) → ℝ) :
    0 ≤ torusTimeSpaceNorm T p F := Real.iSup_nonneg fun t ↦ torusCkNorm_nonneg p (F t.1)

/-- Membership in $C^{j,k}([0,T] \times \mathbb{T}^d)$: time derivatives up to order $j$ and
spatial derivatives up to order $k$ exist and are jointly continuous on $[0,T]\times\mathbb{T}^d$.
-/
@[expose] def IsTorusCjk {d : ℕ} (j k : ℕ) (T : ℝ) (F : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∀ x, ContDiffOn ℝ j (fun t ↦ F t x) (Set.Icc 0 T)) ∧
  (∀ m ≤ j, ∀ t ∈ Set.Icc (0 : ℝ) T,
    IsTorusCk k (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Set.Icc 0 T) t)) ∧
  (∀ m ≤ j, ∀ α : Fin d → ℕ, (∑ i, α i) ≤ k →
    Continuous (fun p : Set.Icc (0 : ℝ) T × UnitAddTorus (Fin d) ↦
      torusMultiPartial α
        (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Set.Icc 0 T) p.1.1) p.2))

/-- Characterization of `IsTorusCjk`. -/
theorem isTorusCjk_iff {d : ℕ} {j k : ℕ} {T : ℝ} {F : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsTorusCjk j k T F ↔
      (∀ x, ContDiffOn ℝ j (fun t ↦ F t x) (Set.Icc 0 T)) ∧
      (∀ m ≤ j, ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsTorusCk k (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Set.Icc 0 T) t)) ∧
      (∀ m ≤ j, ∀ α : Fin d → ℕ, (∑ i, α i) ≤ k →
        Continuous (fun p : Set.Icc (0 : ℝ) T × UnitAddTorus (Fin d) ↦
          torusMultiPartial α
            (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Set.Icc 0 T) p.1.1) p.2)) :=
  Iff.rfl

/-- Periodic spatial Hölder space $H^{p+\beta}(\mathbb{T}^d)$ compatible with
`TauCeti.CkHolderSpace.ofContDiff`. -/
@[expose] def MemTorusHolder {d : ℕ} (p : ℕ) (β : ℝ≥0) (u₀ : UnitAddTorus (Fin d) → ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ ContDiff ℝ p (torusLiftReal d u₀) ∧
  (∀ i ≤ p, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i (torusLiftReal d u₀) x‖ ≤ C) ∧
  MemHolder β (iteratedFDeriv ℝ p (torusLiftReal d u₀))

/-- Characterization of `MemTorusHolder`. -/
theorem memTorusHolder_iff {d p : ℕ} {β : ℝ≥0} {u₀ : UnitAddTorus (Fin d) → ℝ} :
    MemTorusHolder p β u₀ ↔
      0 < β ∧ β < 1 ∧ ContDiff ℝ p (torusLiftReal d u₀) ∧
      (∀ i ≤ p, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i (torusLiftReal d u₀) x‖ ≤ C) ∧
      MemHolder β (iteratedFDeriv ℝ p (torusLiftReal d u₀)) :=
  Iff.rfl

/-- Realize a function in `MemTorusHolder p β u₀` as an element of `TauCeti.CkHolderSpace`. -/
noncomputable def MemTorusHolder.toCkHolderSpace {d p : ℕ} {β : ℝ≥0}
    {u₀ : UnitAddTorus (Fin d) → ℝ} (hu : MemTorusHolder p β u₀) :
    TauCeti.CkHolderSpace p β (EuclideanSpace ℝ (Fin d)) ℝ :=
  TauCeti.CkHolderSpace.ofContDiff (torusLiftReal d u₀) hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2

/-- Evaluation of `MemTorusHolder.toCkHolderSpace`. -/
@[simp] theorem MemTorusHolder.toCkHolderSpace_apply {d p : ℕ} {β : ℝ≥0}
    {u₀ : UnitAddTorus (Fin d) → ℝ} (hu : MemTorusHolder p β u₀)
    (x : EuclideanSpace ℝ (Fin d)) : hu.toCkHolderSpace x = torusLiftReal d u₀ x :=
  congrFun (TauCeti.CkHolderSpace.coe_ofContDiff _ hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2) x

/-- Periodic parabolic Hölder space $H^{1+\beta/2, 2+\beta}([0,T] \times \mathbb{T}^d)$ realized
via `TauCeti.ParabolicC2HolderSpace`. -/
@[expose] def MemTorusParabolicHolder {d : ℕ} (β : ℝ≥0) {T : ℝ} (hT : 0 < T)
    (u : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  0 < β ∧ β < 1 ∧
  ∃ U : TauCeti.ParabolicC2HolderSpace β (EuclideanSpace ℝ (Fin d)) ℝ hT,
    ∀ (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) T),
      U (TauCeti.ParabolicSpaceTime.slabMk x t) = torusLiftReal d (u t.1) x

/-- Characterization of `MemTorusParabolicHolder`. -/
theorem memTorusParabolicHolder_iff {d : ℕ} {β : ℝ≥0} {T : ℝ} {hT : 0 < T}
    {u : ℝ → UnitAddTorus (Fin d) → ℝ} :
    MemTorusParabolicHolder β hT u ↔
      0 < β ∧ β < 1 ∧
      ∃ U : TauCeti.ParabolicC2HolderSpace β (EuclideanSpace ℝ (Fin d)) ℝ hT,
        ∀ (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) T),
          U (TauCeti.ParabolicSpaceTime.slabMk x t) = torusLiftReal d (u t.1) x :=
  Iff.rfl

/-! ## Section 2: Hydrodynamic Diffusion PDE and Linearized Elliptic Operator -/
private lemma toUnitAddTorus_add_smul_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (s : ℝ) :
    Dynamics.toUnitAddTorus (x + s • EuclideanSpace.single j (1 : ℝ)) =
      Function.update (Dynamics.toUnitAddTorus x) j
        (Dynamics.toUnitAddTorus x j + (s : AddCircle (1 : ℝ))) := by
  ext i; by_cases hij : i = j
  · subst hij; simp [Dynamics.toUnitAddTorus_apply, EuclideanSpace.single]
  · simp [Dynamics.toUnitAddTorus_apply, EuclideanSpace.single, hij]

private lemma contDiff_coordSlice {d k : ℕ} {F : UnitAddTorus (Fin d) → ℝ}
    (hF : IsTorusCk k F) (j : Fin d) (x : UnitAddTorus (Fin d)) :
    ContDiff ℝ k (fun s : ℝ ↦ F (Function.update x j (x j + (s : AddCircle (1 : ℝ))))) := by
  rw [show (fun s : ℝ ↦ F (Function.update x j (x j + (s : AddCircle (1 : ℝ))))) =
      fun s : ℝ ↦ torusLiftReal d F
        (Dynamics.torusToFundamental x + s • EuclideanSpace.single j (1 : ℝ)) from funext fun s ↦ by
    rw [torusLiftReal_apply, toUnitAddTorus_add_smul_single,
      Dynamics.toUnitAddTorus_torusToFundamental]]
  exact hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private lemma iteratedDeriv_coordSlice {d : ℕ} (j : Fin d) (m : ℕ)
    (F : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) (s : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ F (Function.update x j (x j + (t : AddCircle (1 : ℝ))))) s =
      torusIterPartial j m F (Function.update x j (x j + (s : AddCircle (1 : ℝ)))) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih,
      show deriv (fun t : ℝ ↦
        torusIterPartial j m F (Function.update x j (x j + (t : AddCircle (1 : ℝ))))) s =
      deriv (fun h : ℝ ↦ torusIterPartial j m F
        (Function.update x j (x j + ((s + h : ℝ) : AddCircle (1 : ℝ))))) 0 by
        simpa using (deriv_comp_const_add (fun t : ℝ ↦
          torusIterPartial j m F (Function.update x j (x j + (t : AddCircle (1 : ℝ))))) s 0).symm,
      torusIterPartial_succ, torusPartial_apply]
    congr 1; ext h; simp [Function.update_idem, add_assoc]

/-- Classical periodic solution of $\partial_t u = \sum_{j=1}^d \partial_{x_j}^2 \Phi_j(u)$
with $u(0, \cdot) = u_0$ and $\Phi_j' = D_j$. -/
@[expose] def IsHydrodynamicDiffusionSol {d : ℕ} (T : ℝ) (Φ D : Fin d → ℝ → ℝ)
    (u₀ : UnitAddTorus (Fin d) → ℝ) (u : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, IsTorusCk 2 (u t)) ∧ (∀ x, u 0 x = u₀ x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, HasDerivWithinAt (fun s ↦ u s x)
    (∑ j : Fin d, torusIterPartial j 2 (fun y ↦ Φ j (u t y)) x) (Set.Icc (0 : ℝ) T) t) ∧
  (∀ j α, HasDerivAt (Φ j) (D j α) α)

/-- Characterization of `IsHydrodynamicDiffusionSol`. -/
theorem isHydrodynamicDiffusionSol_iff {d : ℕ} {T : ℝ} {Φ D : Fin d → ℝ → ℝ}
    {u₀ : UnitAddTorus (Fin d) → ℝ} {u : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsHydrodynamicDiffusionSol T Φ D u₀ u ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T, IsTorusCk 2 (u t)) ∧ (∀ x, u 0 x = u₀ x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, HasDerivWithinAt (fun s ↦ u s x)
        (∑ j : Fin d, torusIterPartial j 2 (fun y ↦ Φ j (u t y)) x) (Set.Icc (0 : ℝ) T) t) ∧
      (∀ j α, HasDerivAt (Φ j) (D j α) α) :=
  Iff.rfl

/-- First-order chain rule on the torus: $\partial_{x_j}(\Phi \circ v) = D(v) \partial_{x_j} v$. -/
theorem torusPartial_comp_eq {d : ℕ} (j : Fin d) {Φ D : ℝ → ℝ}
    (hΦ : ∀ α, HasDerivAt Φ (D α) α) {v : UnitAddTorus (Fin d) → ℝ}
    (hv : IsTorusCk 1 v) (x : UnitAddTorus (Fin d)) :
    torusPartial j (fun y ↦ Φ (v y)) x = D (v x) * torusPartial j v x := by
  let g : ℝ → ℝ := fun s ↦ v (Function.update x j (x j + (s : AddCircle (1 : ℝ))))
  have hhas : HasDerivAt g (torusPartial j v x) 0 :=
    ((contDiff_coordSlice hv j x).differentiable (by decide) 0).hasDerivAt
  exact (by simpa [g, Function.comp_def] using (hΦ (g 0)).comp (0 : ℝ) hhas :
    HasDerivAt (fun s ↦ Φ (g s)) (D (v x) * torusPartial j v x) (0 : ℝ)).deriv

/-- Divergence-form chain-rule equivalence on the torus:
$\partial_{x_j}^2 \Phi(v) = \partial_{x_j}(D(v) \partial_{x_j} v)$ for $v \in C^2(\mathbb{T}^d)$
and $\Phi' = D$. -/
theorem torusIterPartial_two_comp_eq {d : ℕ} (j : Fin d) {Φ D : ℝ → ℝ}
    (hΦ : ∀ α, HasDerivAt Φ (D α) α) {v : UnitAddTorus (Fin d) → ℝ}
    (hv : IsTorusCk 2 v) (x : UnitAddTorus (Fin d)) :
    torusIterPartial j 2 (fun y ↦ Φ (v y)) x =
      torusPartial j (fun y ↦ D (v y) * torusPartial j v y) x := by
  simp [torusIterPartial_succ,
    funext fun y ↦ torusPartial_comp_eq j hΦ (hv.of_le (by decide)) y]

/-- Linearized elliptic operator
$(\mathcal{A}_t F)(x) = \sum_{j=1}^d D_j(u(x)) \partial_{x_j}^2 F(x)$. -/
@[expose] noncomputable def linearEllipticOp {d : ℕ} (D : Fin d → ℝ → ℝ)
    (u F : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ j : Fin d, D j (u x) * torusIterPartial j 2 F x

/-- Evaluation of `linearEllipticOp` at a point. -/
@[simp] theorem linearEllipticOp_apply {d : ℕ} (D : Fin d → ℝ → ℝ)
    (u F : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    linearEllipticOp D u F x = ∑ j : Fin d, D j (u x) * torusIterPartial j 2 F x := rfl

/-- Backward evolution semigroup $(P_{s,t})_{0 \le s \le t \le T}$ solving
$\partial_s P_{s,t} F = -\mathcal{A}_s P_{s,t} F$ with $P_{t,t} F = F$. -/
@[expose] def IsBackwardEvolutionSemigroup {d : ℕ} (T : ℝ) (D : Fin d → ℝ → ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → ℝ)
    (P : ℝ → ℝ → (UnitAddTorus (Fin d) → ℝ) → (UnitAddTorus (Fin d) → ℝ)) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ F, P t t F = F) ∧
  (∀ s r t, 0 ≤ s → s ≤ r → r ≤ t → t ≤ T → ∀ F, P s r (P r t F) = P s t F) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ F, IsTorusCk 2 F →
    (∀ s ∈ Set.Icc (0 : ℝ) t, IsTorusCk 2 (P s t F)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x,
      HasDerivWithinAt (fun τ ↦ P τ t F x)
        (-linearEllipticOp D (u s) (P s t F) x) (Set.Icc (0 : ℝ) t) s))

/-- Characterization of `IsBackwardEvolutionSemigroup`. -/
theorem isBackwardEvolutionSemigroup_iff {d : ℕ} {T : ℝ} {D : Fin d → ℝ → ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    {P : ℝ → ℝ → (UnitAddTorus (Fin d) → ℝ) → (UnitAddTorus (Fin d) → ℝ)} :
    IsBackwardEvolutionSemigroup T D u P ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ F, P t t F = F) ∧
      (∀ s r t, 0 ≤ s → s ≤ r → r ≤ t → t ≤ T → ∀ F, P s r (P r t F) = P s t F) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ F, IsTorusCk 2 F →
        (∀ s ∈ Set.Icc (0 : ℝ) t, IsTorusCk 2 (P s t F)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x,
          HasDerivWithinAt (fun τ ↦ P τ t F x)
            (-linearEllipticOp D (u s) (P s t F) x) (Set.Icc (0 : ℝ) t) s)) :=
  Iff.rfl

/-! ## Section 3: Discrete Laplacian, Summation by Parts, and Fourth-Order Taylor Error -/
/-- Canonical embedding of $\mathbb{T}_n^d = (\mathbb{Z}/n\mathbb{Z})^d$ into $\mathbb{T}^d$. -/
@[expose] noncomputable def discreteTorusPoint (d n : ℕ) (x : Fin d → ZMod n) :
    UnitAddTorus (Fin d) := fun i ↦ (((x i).val : ℝ) / (n : ℝ) : AddCircle (1 : ℝ))

/-- Coordinate evaluation of `discreteTorusPoint`. -/
@[simp] theorem discreteTorusPoint_apply (d n : ℕ) (x : Fin d → ZMod n) (i : Fin d) :
    discreteTorusPoint d n x i = (((x i).val : ℝ) / (n : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- Discrete second-order difference operator along coordinate $j$:
$(\Delta_j^n F)(x) = n^2 [F(x + e_j/n) + F(x - e_j/n) - 2 F(x)]$. -/
@[expose] noncomputable def discreteLaplacian {d : ℕ} (n : ℕ) (j : Fin d)
    (F : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  (n : ℝ) ^ 2 *
    (F (Function.update x j (x j + ((1 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)))) +
     F (Function.update x j (x j - ((1 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)))) - 2 * F x)

/-- Evaluation of `discreteLaplacian` at a point. -/
@[simp] theorem discreteLaplacian_apply {d : ℕ} (n : ℕ) (j : Fin d) (F : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : discreteLaplacian n j F x = (n : ℝ) ^ 2 *
      (F (Function.update x j (x j + ((1 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)))) +
       F (Function.update x j (x j - ((1 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)))) - 2 * F x) := rfl

private lemma zmod_add_one_div_coe {n : ℕ} [NeZero n] (a : ZMod n) :
    ((((a + 1 : ZMod n).val : ℝ) / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      (((a.val : ℝ) / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) +
        ((1 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hval : (a + 1 : ZMod n).val = (a.val + 1) % n := by
    rw [ZMod.val_add]; by_cases h1 : n = 1
    · subst h1; simp [Nat.mod_one]
    · have : Fact (1 < n) :=
        ⟨lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))) (Ne.symm h1)⟩
      rw [ZMod.val_one]
  have hdiv : (a.val : ℝ) + 1 =
      (((a.val + 1) % n : ℕ) : ℝ) + (n : ℝ) * (((a.val + 1) / n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (a.val + 1) n).symm
  rw [← QuotientAddGroup.mk_add]; symm
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  refine ⟨(((a.val + 1) / n : ℕ) : ℤ), ?_⟩
  rw [hval, zsmul_eq_mul, mul_one, Int.cast_natCast]; field_simp; linarith

private lemma discreteTorusPoint_add_single {d n : ℕ} [NeZero n] (j : Fin d)
    (x : Fin d → ZMod n) : discreteTorusPoint d n (x + Pi.single j (1 : ZMod n)) =
      Function.update (discreteTorusPoint d n x) j
        (discreteTorusPoint d n x j + ((1 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
  ext i; by_cases hij : i = j
  · subst hij; simpa [discreteTorusPoint_apply] using zmod_add_one_div_coe (x i)
  · simp [discreteTorusPoint_apply, Function.update_of_ne hij, Pi.single_eq_of_ne hij]

private lemma discreteTorusPoint_sub_single {d n : ℕ} [NeZero n] (j : Fin d)
    (x : Fin d → ZMod n) : discreteTorusPoint d n (x - Pi.single j (1 : ZMod n)) =
      Function.update (discreteTorusPoint d n x) j
        (discreteTorusPoint d n x j - ((1 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
  have h := discreteTorusPoint_add_single j (x - Pi.single j (1 : ZMod n))
  rw [sub_add_cancel] at h
  ext i; by_cases hij : i = j
  · subst hij; have hi := congrFun h i
    simp only [Function.update_self] at hi ⊢; exact eq_sub_of_add_eq hi.symm
  · simp [discreteTorusPoint_apply, Function.update_of_ne hij, Pi.single_eq_of_ne hij]

/-- Discrete summation by parts on $\mathbb{T}_n^d$: $\Delta_j^n$ is symmetric on the grid. -/
theorem sum_mul_discreteLaplacian_eq {d n : ℕ} [NeZero n] (j : Fin d)
    (F G : UnitAddTorus (Fin d) → ℝ) :
    ∑ x : Fin d → ZMod n,
        F (discreteTorusPoint d n x) * discreteLaplacian n j G (discreteTorusPoint d n x) =
      ∑ x : Fin d → ZMod n,
        discreteLaplacian n j F (discreteTorusPoint d n x) * G (discreteTorusPoint d n x) := by
  let e : Fin d → ZMod n := Pi.single j (1 : ZMod n)
  let f : (Fin d → ZMod n) → ℝ := fun x ↦ F (discreteTorusPoint d n x)
  let g : (Fin d → ZMod n) → ℝ := fun x ↦ G (discreteTorusPoint d n x)
  have hs1 : ∑ x, f x * g (x + e) = ∑ x, f (x - e) * g x :=
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun x ↦ by simp
  have hs2 : ∑ x, f x * g (x - e) = ∑ x, f (x + e) * g x :=
    Fintype.sum_equiv (Equiv.subRight e) _ _ fun x ↦ by simp
  have hcomb (u v w : (Fin d → ZMod n) → ℝ) :
      (n : ℝ) ^ 2 * ((∑ x, u x) + (∑ x, v x) - 2 * ∑ x, w x) =
        ∑ x, (n : ℝ) ^ 2 * (u x + v x - 2 * w x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    ∑ x, F (discreteTorusPoint d n x) * discreteLaplacian n j G (discreteTorusPoint d n x)
        = ∑ x, (n : ℝ) ^ 2 * (f x * g (x + e) + f x * g (x - e) - 2 * (f x * g x)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            simp only [discreteLaplacian_apply, ← discreteTorusPoint_add_single,
              ← discreteTorusPoint_sub_single, f, g, e]; ring
    _ = (n : ℝ) ^ 2 * ((∑ x, f x * g (x + e)) + (∑ x, f x * g (x - e)) - 2 * ∑ x, f x * g x) :=
          (hcomb _ _ _).symm
    _ = (n : ℝ) ^ 2 * ((∑ x, f (x - e) * g x) + (∑ x, f (x + e) * g x) - 2 * ∑ x, f x * g x) := by
          rw [hs1, hs2]
    _ = ∑ x, discreteLaplacian n j F (discreteTorusPoint d n x) * G (discreteTorusPoint d n x) := by
          rw [hcomb]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [discreteLaplacian_apply, ← discreteTorusPoint_add_single,
            ← discreteTorusPoint_sub_single, f, g, e]; ring

/-- Sharp fourth-order Taylor approximation bound for $\Delta_j^n$ on $C^4(\mathbb{T}^d)$:
$|\Delta_j^n F(x) - \partial_{x_j}^2 F(x)| \le M / (12 n^2)$ whenever
$\|\partial_{x_j}^4 F\|_\infty \le M$. -/
theorem abs_discreteLaplacian_sub_secondPartial_le {d n : ℕ} (hn : 1 ≤ n) (j : Fin d)
    {F : UnitAddTorus (Fin d) → ℝ} (hF : IsTorusCk 4 F) {M : ℝ}
    (hM : ∀ y, |torusIterPartial j 4 F y| ≤ M) (x : UnitAddTorus (Fin d)) :
    |discreteLaplacian n j F x - torusIterPartial j 2 F x| ≤ M / (12 * (n : ℝ) ^ 2) := by
  let g : ℝ → ℝ := fun s ↦ F (Function.update x j (x j + (s : AddCircle (1 : ℝ))))
  have hg : ContDiff ℝ 4 g := contDiff_coordSlice hF j x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let h : ℝ := 1 / (n : ℝ)
  have hh_pos : 0 < h := by positivity
  obtain ⟨ξ₁, _, hrem₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := h)
    (x₀ := 0) (n := 3) hh_pos.ne hg.contDiffOn
  obtain ⟨ξ₂, _, hrem₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := -h)
    (x₀ := 0) (n := 3) (neg_ne_zero.mpr hh_pos.ne').symm hg.contDiffOn
  have htaylor (t : ℝ) (ht : t ≠ 0) : taylorWithinEval g 3 (Set.uIcc 0 t) 0 t = g 0 +
      iteratedDeriv 1 g 0 * t + iteratedDeriv 2 g 0 * t ^ 2 / 2 +
        iteratedDeriv 3 g 0 * t ^ 3 / 6 := by
    have huniq : UniqueDiffOn ℝ (Set.uIcc 0 t) := uniqueDiffOn_Icc (by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · simp [min_eq_right hlt.le, max_eq_left hlt.le, hlt]
      · simp [min_eq_left hgt.le, max_eq_right hgt.le, hgt])
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval,
      iteratedDerivWithin_eq_iteratedDeriv huniq (hg.contDiffAt.of_le (by decide)) left_mem_uIcc,
      iteratedDerivWithin_eq_iteratedDeriv huniq (hg.contDiffAt.of_le (by decide)) left_mem_uIcc,
      iteratedDerivWithin_eq_iteratedDeriv huniq (hg.contDiffAt.of_le (by decide)) left_mem_uIcc]
    simp only [Nat.factorial, smul_eq_mul, sub_zero, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [htaylor h hh_pos.ne'] at hrem₁
  rw [htaylor (-h) (neg_ne_zero.mpr hh_pos.ne')] at hrem₂
  have hsum : g h + g (-h) - 2 * g 0 - iteratedDeriv 2 g 0 * h ^ 2 =
      (iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂) * h ^ 4 / 24 := by
    have hadd := congrArg₂ (· + ·) hrem₁ hrem₂
    have hfac : (Nat.factorial (3 + 1) : ℝ) = 24 := by norm_num
    rw [hfac] at hadd; linarith [hadd]
  have hnh : (n : ℝ) ^ 2 * h ^ 2 = 1 := by dsimp [h]; field_simp
  have hnh4 : (n : ℝ) ^ 2 * h ^ 4 = 1 / (n : ℝ) ^ 2 := by dsimp [h]; field_simp
  have hdiff : discreteLaplacian n j F x - torusIterPartial j 2 F x =
      (iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂) / (24 * (n : ℝ) ^ 2) := by
    rw [discreteLaplacian_apply, ← show iteratedDeriv 2 g 0 = torusIterPartial j 2 F x by
        simpa using iteratedDeriv_coordSlice j 2 F x 0,
      show F (Function.update x j (x j + ((1 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)))) = g h from rfl,
      show F (Function.update x j (x j - ((1 / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)))) = g (-h) by
        simp [g, h, sub_eq_add_neg], show F x = g 0 by simp [g]]
    linear_combination (n : ℝ) ^ 2 * hsum + iteratedDeriv 2 g 0 * hnh +
      ((iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂) / 24) * hnh4
  rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < 24 * (n : ℝ) ^ 2)]
  have hb1 : |iteratedDeriv 4 g ξ₁| ≤ M := by rw [iteratedDeriv_coordSlice]; exact hM _
  have hb2 : |iteratedDeriv 4 g ξ₂| ≤ M := by rw [iteratedDeriv_coordSlice]; exact hM _
  have hnum : |iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith)
  calc
    |iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂| / (24 * (n : ℝ) ^ 2)
        ≤ (2 * M) / (24 * (n : ℝ) ^ 2) := by gcongr
    _ = M / (12 * (n : ℝ) ^ 2) := by ring

/-! ## Section 4: Negative Sobolev Spaces, Fluctuation Fields, and Weak Evolution -/
/-- Real-order periodic Sobolev space $\mathcal{H}_r(\mathbb{T}^d)$ on `UnitAddTorus (Fin d)`. -/
abbrev TorusSobolevSpace (d : ℕ) (r : ℝ) : Type := TorusRealSobolev (Fin d) r

/-- Bochner space $L^1(0, T; \mathcal{H}_{-r}(\mathbb{T}^d))$ for fluctuation trajectories. -/
abbrev TorusFluctuationL1 (d : ℕ) (T r : ℝ) : Type :=
  MeasureTheory.Lp (TorusRealSobolev (Fin d) (-r)) 1
    (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T))

/-- Discrete fluctuation field evaluation functional $X^n(F)$. -/
@[expose] noncomputable def fluctuationFieldEval {d n : ℕ} [NeZero n]
    (η : (Fin d → ZMod n) → Bool) (ρ : UnitAddTorus (Fin d) → ℝ)
    (F : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ * ∑ x : Fin d → ZMod n,
    F (discreteTorusPoint d n x) * ((if η x then (1 : ℝ) else 0) - ρ (discreteTorusPoint d n x))

/-- Unfolding formula for `fluctuationFieldEval`. -/
theorem fluctuationFieldEval_def {d n : ℕ} [NeZero n]
    (η : (Fin d → ZMod n) → Bool) (ρ : UnitAddTorus (Fin d) → ℝ)
    (F : UnitAddTorus (Fin d) → ℝ) :
    fluctuationFieldEval η ρ F = ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ * ∑ x : Fin d → ZMod n,
      F (discreteTorusPoint d n x) *
        ((if η x then (1 : ℝ) else 0) - ρ (discreteTorusPoint d n x)) := rfl

/-- Periodic distribution induced by the discrete fluctuation field on $\mathbb{T}_n^d$. -/
@[expose] noncomputable def fluctuationFieldDist {d n : ℕ} [NeZero n]
    (η : (Fin d → ZMod n) → Bool) (ρ : UnitAddTorus (Fin d) → ℝ) : TorusDistribution (Fin d) :=
  ((((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ : ℝ) : ℂ) • ∑ x : Fin d → ZMod n,
    (((if η x then (1 : ℝ) else 0) - ρ (discreteTorusPoint d n x) : ℝ) : ℂ) •
      TorusDistribution.dirac (discreteTorusPoint d n x)

/-- Evaluation of `fluctuationFieldDist` on a smooth test function. -/
@[simp] theorem fluctuationFieldDist_apply {d n : ℕ} [NeZero n] (η : (Fin d → ZMod n) → Bool)
    (ρ : UnitAddTorus (Fin d) → ℝ) (φ : TauCeti.UnitAddTorus.smoothFunctions (Fin d)) :
    fluctuationFieldDist η ρ φ = ((((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
      ∑ x : Fin d → ZMod n,
        (((if η x then (1 : ℝ) else 0) - ρ (discreteTorusPoint d n x) : ℝ) : ℂ) *
          (φ : UnitAddTorus (Fin d) → ℂ) (discreteTorusPoint d n x) := by
  simp [fluctuationFieldDist, TorusDistribution.smul_apply, TorusDistribution.sum_apply,
    TorusDistribution.dirac_apply]

/-- Every Dirac delta distribution on $\mathbb{T}^d$ lies in $\mathcal{H}_{-r}(\mathbb{T}^d)$
whenever $r > d/2$. -/
theorem memTorusRealSobolev_dirac {d : Type*} [Fintype d] {r : ℝ}
    (hr : (Fintype.card d : ℝ) / 2 < r) (x₀ : UnitAddTorus d) :
    MemTorusRealSobolev (-r) (TorusDistribution.dirac x₀) := by
  rw [memTorusRealSobolev_iff]
  simp_rw [TorusDistribution.fourierCoeff_dirac, UnitAddTorus.norm_mFourier_apply, one_pow, mul_one]
  exact summable_torusJapaneseBracket_rpow_of_lt (by linarith)

/-- The discrete fluctuation distribution lies in $\mathcal{H}_{-r}(\mathbb{T}^d)$ for $r > d/2$. -/
theorem memTorusRealSobolev_fluctuationFieldDist {d n : ℕ} [NeZero n] {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (η : (Fin d → ZMod n) → Bool) (ρ : UnitAddTorus (Fin d) → ℝ) :
    MemTorusRealSobolev (-r) (fluctuationFieldDist η ρ) := by
  apply MemTorusRealSobolev.smul
  have hsum (s : Finset (Fin d → ZMod n)) : MemTorusRealSobolev (-r)
      (∑ x ∈ s, (((if η x then (1 : ℝ) else 0) - ρ (discreteTorusPoint d n x) : ℝ) : ℂ) •
        TorusDistribution.dirac (discreteTorusPoint d n x)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((memTorusRealSobolev_dirac (by simpa using hr) _).smul _).add ih
  exact hsum Finset.univ

/-- Discrete fluctuation field as an element of $\mathcal{H}_{-r}(\mathbb{T}^d)$ for $r > d/2$. -/
@[expose] noncomputable def fluctuationFieldSobolev {d n : ℕ} [NeZero n] {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (η : (Fin d → ZMod n) → Bool) (ρ : UnitAddTorus (Fin d) → ℝ) :
    TorusRealSobolev (Fin d) (-r) :=
  ⟨fluctuationFieldDist η ρ, memTorusRealSobolev_fluctuationFieldDist hr η ρ⟩

/-- Underlying distribution of `fluctuationFieldSobolev`. -/
@[simp] theorem fluctuationFieldSobolev_val {d n : ℕ} [NeZero n] {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (η : (Fin d → ZMod n) → Bool) (ρ : UnitAddTorus (Fin d) → ℝ) :
    (fluctuationFieldSobolev hr η ρ).val = fluctuationFieldDist η ρ := rfl

/-- Pairing `fluctuationFieldSobolev` with a real-valued smooth test function agrees with
`fluctuationFieldEval`. -/
theorem fluctuationFieldSobolev_dualPairing_ofSmooth {d n : ℕ} [NeZero n] {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (η : (Fin d → ZMod n) → Bool) (ρ : UnitAddTorus (Fin d) → ℝ)
    (φ : TauCeti.UnitAddTorus.smoothFunctions (Fin d)) (F : UnitAddTorus (Fin d) → ℝ)
    (hφ : ∀ x, (φ : UnitAddTorus (Fin d) → ℂ) x = (F x : ℂ)) :
    TorusRealSobolev.dualPairing (fluctuationFieldSobolev hr η ρ)
      (TorusRealSobolev.ofSmooth r φ) = (fluctuationFieldEval η ρ F : ℂ) := by
  rw [TorusRealSobolev.dualPairing_ofSmooth, fluctuationFieldSobolev_val,
    fluctuationFieldDist_apply, fluctuationFieldEval]
  push_cast; congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [hφ]; ring

/-- Regularity threshold $\mathtt{r}^\star = \max(6 + (3d + 1)/2, r_0 + d + 4)$. -/
@[expose] noncomputable def fluctuationRegularityThreshold (d : ℕ) (r₀ : ℝ) : ℝ :=
  max (6 + (3 * (d : ℝ) + 1) / 2) (r₀ + (d : ℝ) + 4)

/-- Unfolding formula for `fluctuationRegularityThreshold`. -/
theorem fluctuationRegularityThreshold_def (d : ℕ) (r₀ : ℝ) :
    fluctuationRegularityThreshold d r₀ =
      max (6 + (3 * (d : ℝ) + 1) / 2) (r₀ + (d : ℝ) + 4) := rfl

/-- The regularity threshold strictly exceeds $d/2$. -/
theorem half_dim_lt_fluctuationRegularityThreshold (d : ℕ) (r₀ : ℝ) :
    (d : ℝ) / 2 < fluctuationRegularityThreshold d r₀ :=
  lt_of_lt_of_le (by have := Nat.cast_nonneg (α := ℝ) d; linarith) (le_max_left _ _)

/-- Weak linear evolution predicate on $\mathcal{H}_{-r}(\mathbb{T}^d)$ driven by $\mathcal{A}_s$
and increment $M_t(\varphi)$: for every $t \in [0, T]$ and real-valued smooth $\varphi$,
there exists a representation $A(s) \in \mathcal{H}_r(\mathbb{T}^d)$ of $\mathcal{A}_s F$
on $[0, t]$ with $s \mapsto \langle X_s, A(s) \rangle$ integrable on $[0, t]$ such that
$X_t(\varphi) - X_0(\varphi) - \int_0^t \langle X_s, A(s)\rangle\,ds = M_t(\varphi)$. -/
@[expose] def IsWeakLinearTorusEvolution {d : ℕ} (T r : ℝ) (D : Fin d → ℝ → ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → ℝ) (X : ℝ → TorusRealSobolev (Fin d) (-r))
    (M : ℝ → TauCeti.UnitAddTorus.smoothFunctions (Fin d) → ℂ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (φ : TauCeti.UnitAddTorus.smoothFunctions (Fin d))
    (F : UnitAddTorus (Fin d) → ℝ), (∀ x, (φ : UnitAddTorus (Fin d) → ℂ) x = (F x : ℂ)) →
    ∃ (A : ℝ → TorusRealSobolev (Fin d) r),
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∃ hA : MeasureTheory.Integrable
          (fun x : UnitAddTorus (Fin d) ↦ (linearEllipticOp D (u s) F x : ℂ)),
        (A s).val = TorusDistribution.ofIntegrable _ hA) ∧
      MeasureTheory.IntegrableOn
        (fun s ↦ TorusRealSobolev.dualPairing (X s) (A s)) (Set.Icc (0 : ℝ) t) ∧
      TorusRealSobolev.dualPairing (X t) (TorusRealSobolev.ofSmooth r φ) -
        TorusRealSobolev.dualPairing (X 0) (TorusRealSobolev.ofSmooth r φ) -
        ∫ s in Set.Icc (0 : ℝ) t, TorusRealSobolev.dualPairing (X s) (A s) = M t φ

/-- Characterization of `IsWeakLinearTorusEvolution`. -/
theorem isWeakLinearTorusEvolution_iff {d : ℕ} {T r : ℝ} {D : Fin d → ℝ → ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → ℝ} {X : ℝ → TorusRealSobolev (Fin d) (-r)}
    {M : ℝ → TauCeti.UnitAddTorus.smoothFunctions (Fin d) → ℂ} :
    IsWeakLinearTorusEvolution T r D u X M ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (φ : TauCeti.UnitAddTorus.smoothFunctions (Fin d))
        (F : UnitAddTorus (Fin d) → ℝ), (∀ x, (φ : UnitAddTorus (Fin d) → ℂ) x = (F x : ℂ)) →
        ∃ (A : ℝ → TorusRealSobolev (Fin d) r),
          (∀ s ∈ Set.Icc (0 : ℝ) t, ∃ hA : MeasureTheory.Integrable
              (fun x : UnitAddTorus (Fin d) ↦ (linearEllipticOp D (u s) F x : ℂ)),
            (A s).val = TorusDistribution.ofIntegrable _ hA) ∧
          MeasureTheory.IntegrableOn
            (fun s ↦ TorusRealSobolev.dualPairing (X s) (A s)) (Set.Icc (0 : ℝ) t) ∧
          TorusRealSobolev.dualPairing (X t) (TorusRealSobolev.ofSmooth r φ) -
            TorusRealSobolev.dualPairing (X 0) (TorusRealSobolev.ofSmooth r φ) -
            ∫ s in Set.Icc (0 : ℝ) t, TorusRealSobolev.dualPairing (X s) (A s) = M t φ :=
  Iff.rfl

/-- Mild evolution predicate $Y_t = P^*_{0,t} X_0 + M_t$ on $\mathcal{H}_{-r}(\mathbb{T}^d)$
with initial datum $X_0 \in \mathcal{H}_{-r_0}(\mathbb{T}^d)$ and backward evolution semigroup
$(P_{s,t})_{0 \le s \le t \le T}$:
$\langle Y_t, \varphi \rangle = \langle X_0, P_{0,t} F \rangle + M_t(\varphi)$
where $P_{0,t} F$ is represented in $\mathcal{H}_{r_0}(\mathbb{T}^d)$. -/
@[expose] def IsMildLinearTorusEvolution {d : ℕ} (T r₀ r : ℝ)
    (P : ℝ → ℝ → (UnitAddTorus (Fin d) → ℝ) → (UnitAddTorus (Fin d) → ℝ))
    (X₀ : TorusRealSobolev (Fin d) (-r₀))
    (Y : ℝ → TorusRealSobolev (Fin d) (-r))
    (M : ℝ → TauCeti.UnitAddTorus.smoothFunctions (Fin d) → ℂ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (φ : TauCeti.UnitAddTorus.smoothFunctions (Fin d))
    (F : UnitAddTorus (Fin d) → ℝ), (∀ x, (φ : UnitAddTorus (Fin d) → ℂ) x = (F x : ℂ)) →
    ∃ (P₀F : TorusRealSobolev (Fin d) r₀),
      (∃ hP : MeasureTheory.Integrable
          (fun x : UnitAddTorus (Fin d) ↦ (P 0 t F x : ℂ)),
        P₀F.val = TorusDistribution.ofIntegrable _ hP) ∧
      TorusRealSobolev.dualPairing (Y t) (TorusRealSobolev.ofSmooth r φ) =
        TorusRealSobolev.dualPairing X₀ P₀F + M t φ

/-- Characterization of `IsMildLinearTorusEvolution`. -/
theorem isMildLinearTorusEvolution_iff {d : ℕ} {T r₀ r : ℝ}
    {P : ℝ → ℝ → (UnitAddTorus (Fin d) → ℝ) → (UnitAddTorus (Fin d) → ℝ)}
    {X₀ : TorusRealSobolev (Fin d) (-r₀)}
    {Y : ℝ → TorusRealSobolev (Fin d) (-r)}
    {M : ℝ → TauCeti.UnitAddTorus.smoothFunctions (Fin d) → ℂ} :
    IsMildLinearTorusEvolution T r₀ r P X₀ Y M ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (φ : TauCeti.UnitAddTorus.smoothFunctions (Fin d))
        (F : UnitAddTorus (Fin d) → ℝ), (∀ x, (φ : UnitAddTorus (Fin d) → ℂ) x = (F x : ℂ)) →
        ∃ (P₀F : TorusRealSobolev (Fin d) r₀),
          (∃ hP : MeasureTheory.Integrable
              (fun x : UnitAddTorus (Fin d) ↦ (P 0 t F x : ℂ)),
            P₀F.val = TorusDistribution.ofIntegrable _ hP) ∧
          TorusRealSobolev.dualPairing (Y t) (TorusRealSobolev.ofSmooth r φ) =
            TorusRealSobolev.dualPairing X₀ P₀F + M t φ :=
  Iff.rfl

/-! ## Section 5: Positive and Negative Witnesses -/
/-- Constant profiles are classical solutions of the hydrodynamic diffusion PDE. -/
theorem isHydrodynamicDiffusionSol_const {d : ℕ} (T : ℝ) (Φ D : Fin d → ℝ → ℝ)
    (hΦ : ∀ j β, HasDerivAt (Φ j) (D j β) β) (α : ℝ) :
    IsHydrodynamicDiffusionSol T Φ D (fun _ ↦ α) (fun _ _ ↦ α) :=
  ⟨fun _ _ ↦ isTorusCk_const 2 α, fun _ ↦ rfl,
    fun t _ _ ↦ by simpa using hasDerivWithinAt_const t (Set.Icc (0 : ℝ) T) α, hΦ⟩

private lemma torusMultiPartial_const_eq {d : ℕ} (β : Fin d → ℕ) (c : ℝ)
    (x : UnitAddTorus (Fin d)) :
    torusMultiPartial β (fun _ ↦ c) x =
      (List.finRange d).foldr (fun j r ↦ if β j = 0 then r else 0) c := by
  have h : ∀ l : List (Fin d), ∀ y : UnitAddTorus (Fin d),
      l.foldr (fun j G ↦ torusIterPartial j (β j) G) (fun _ ↦ c) y =
        l.foldr (fun j r ↦ if β j = 0 then r else 0) c := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j l ih =>
      intro y
      simp only [List.foldr_cons]
      have hfun : l.foldr (fun j G ↦ torusIterPartial j (β j) G) (fun _ ↦ c) =
          fun _ ↦ l.foldr (fun j r ↦ if β j = 0 then r else 0) c := funext ih
      rw [hfun]
      cases hβj : β j
      · rfl
      · exact torusIterPartial_const_succ j _ _ y
  exact h (List.finRange d) x

/-- Constant space-time functions belong to $C^{j,k}([0,T] \times \mathbb{T}^d)$. -/
theorem isTorusCjk_const {d : ℕ} (j k : ℕ) (T : ℝ) (α : ℝ) :
    IsTorusCjk j k T (fun _ (_ : UnitAddTorus (Fin d)) ↦ α) := by
  refine ⟨fun _ ↦ contDiffOn_const, fun m _ t _ ↦ ?_, fun m _ β _ ↦ ?_⟩
  · cases m with
    | zero => simpa using isTorusCk_const k α
    | succ m =>
      simp only [iteratedDerivWithin_const, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact isTorusCk_const k 0
  · cases m with
    | zero =>
      simp only [iteratedDerivWithin_zero, torusMultiPartial_const_eq]
      exact continuous_const
    | succ m =>
      simp only [iteratedDerivWithin_const, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        torusMultiPartial_const_eq]
      exact continuous_const

/-- For zero diffusion coefficients $D_j \equiv 0$, the identity family $P_{s,t} F = F$ is a
backward evolution semigroup on $\mathbb{T}^d$. -/
theorem isBackwardEvolutionSemigroup_id_zero {d : ℕ} (T : ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → ℝ) :
    IsBackwardEvolutionSemigroup T (fun _ _ ↦ 0) u (fun _ _ F ↦ F) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl, fun t _ _ hF ↦
    ⟨fun _ _ ↦ hF,
      fun s _ x ↦ by simpa [linearEllipticOp_apply] using hasDerivWithinAt_const s (Set.Icc 0 t) _⟩⟩

/-- Constant functions belong to the periodic spatial Hölder space $H^{p+\beta}(\mathbb{T}^d)$. -/
theorem memTorusHolder_const {d p : ℕ} {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) (α : ℝ) :
    MemTorusHolder p β (fun _ : UnitAddTorus (Fin d) ↦ α) := by
  have hconst : torusLiftReal d (fun _ ↦ α) = fun _ : EuclideanSpace ℝ (Fin d) ↦ α := rfl
  refine ⟨hβ0, hβ1, contDiff_const, fun i _ ↦ ?_, ?_⟩
  · rw [hconst]; cases i with
    | zero => exact ⟨|α|, fun _ ↦ by simp⟩
    | succ i => exact ⟨0, fun _ ↦ by simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]⟩
  · rw [hconst]; cases p with
    | zero => exact ⟨0, fun _ _ ↦ by simp [iteratedFDeriv_zero_eq_comp]⟩
    | succ p => exact ⟨0, fun _ _ ↦ by simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero p)]⟩

/-- Constant profiles belong to $H^{1+\beta/2, 2+\beta}([0,T] \times \mathbb{T}^d)$. -/
theorem memTorusParabolicHolder_const {d : ℕ} {β : ℝ≥0} {T : ℝ} (hT : 0 < T)
    (hβ0 : 0 < β) (hβ1 : β < 1) (α : ℝ) :
    MemTorusParabolicHolder β hT (fun _ (_ : UnitAddTorus (Fin d)) ↦ α) :=
  ⟨hβ0, hβ1, TauCeti.ParabolicC2HolderSpace.const α, fun _ _ ↦ by simp [torusLiftReal_apply]⟩

/-- Non-constant smooth test function $\cos(2\pi x_0)$ on $\mathbb{T}^1$. -/
@[expose] noncomputable def cosTorusTest (x : UnitAddTorus (Fin 1)) : ℝ :=
  (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) x).re

/-- Evaluation of `cosTorusTest` at a point. -/
@[simp] theorem cosTorusTest_apply (x : UnitAddTorus (Fin 1)) :
    cosTorusTest x = (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) x).re := rfl

private lemma mFourier_oneDim_coe (k : ℤ) (θ : ℝ) :
    mFourier (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ (θ : UnitAddCircle)) =
      Complex.exp (↑(2 * Real.pi * (k : ℝ) * θ) * Complex.I) := by
  have hm := TauCeti.UnitAddTorus.mFourier_coe_add_mul (n := fun _ : Fin 1 ↦ k)
    (θ := fun _ ↦ θ) (ν := 0) (t := 0)
  rw [show (fun i : Fin 1 ↦ ((θ + (0 : Fin 1 → ℝ) i * (0 : ℝ) : ℝ) : UnitAddCircle)) =
    fun _ : Fin 1 ↦ (θ : UnitAddCircle) by ext i; simp] at hm
  rw [hm]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Pi.zero_apply, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  congr 1; push_cast; ring

private lemma torusLiftReal_cosTorusTest (x : EuclideanSpace ℝ (Fin 1)) :
    torusLiftReal 1 cosTorusTest x = Real.cos (2 * Real.pi * x 0) := by
  rw [torusLiftReal_apply, cosTorusTest_apply,
    show Dynamics.toUnitAddTorus x = fun _ : Fin 1 ↦ (x 0 : UnitAddCircle) by
      ext i; fin_cases i; simp [Dynamics.toUnitAddTorus_apply], mFourier_oneDim_coe]
  simpa using Complex.exp_ofReal_mul_I_re (2 * Real.pi * x 0)

/-- The test function $\cos(2\pi x_0)$ is in $C^4(\mathbb{T}^1)$. -/
theorem isTorusCk_four_cosTorusTest : IsTorusCk 4 cosTorusTest := by
  rw [isTorusCk_iff, show torusLiftReal 1 cosTorusTest = fun x : EuclideanSpace ℝ (Fin 1) ↦
    Real.cos (2 * Real.pi * x 0) from funext torusLiftReal_cosTorusTest]
  exact Real.contDiff_cos.comp (contDiff_const.mul
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff)

/-- Explicit second derivative $\partial_{x_0}^2 \cos(2\pi x_0) = -(2\pi)^2 \cos(2\pi x_0)$. -/
theorem torusIterPartial_two_cosTorusTest (x : UnitAddTorus (Fin 1)) :
    torusIterPartial 0 2 cosTorusTest x = -(2 * Real.pi) ^ 2 * cosTorusTest x := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := Dynamics.torusToFundamental x
  have hx : Dynamics.toUnitAddTorus x₀ = x := Dynamics.toUnitAddTorus_torusToFundamental x
  have hslice : (fun t : ℝ ↦ cosTorusTest (Function.update x 0 (x 0 + (t : AddCircle (1 : ℝ))))) =
      fun t : ℝ ↦ Real.cos (2 * Real.pi * (x₀ 0 + t)) := funext fun t ↦ by
    have h1 := torusLiftReal_cosTorusTest (x₀ + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    rw [torusLiftReal_apply, toUnitAddTorus_add_smul_single, hx] at h1
    simpa [EuclideanSpace.single] using h1
  have h1d : deriv (fun t : ℝ ↦ Real.cos (2 * Real.pi * (x₀ 0 + t))) =
      fun t : ℝ ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * (x₀ 0 + t)) := funext fun t ↦ by
    rw [((((hasDerivAt_id' t).const_add (x₀ 0)).const_mul (2 * Real.pi)).cos).deriv]; ring
  have h2d : deriv (fun t : ℝ ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * (x₀ 0 + t))) =
      fun t : ℝ ↦ -(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * (x₀ 0 + t)) := funext fun t ↦ by
    rw [(((((hasDerivAt_id' t).const_add (x₀ 0)).const_mul (2 * Real.pi)).sin).const_mul
      (-(2 * Real.pi))).deriv]; ring
  have hid := iteratedDeriv_coordSlice (0 : Fin 1) 2 cosTorusTest x 0
  simp only [QuotientAddGroup.mk_zero, add_zero, Function.update_eq_self] at hid
  rw [← hid, hslice, iteratedDeriv_succ, iteratedDeriv_one, h1d, h2d]
  have hval := torusLiftReal_cosTorusTest x₀
  rw [torusLiftReal_apply, hx] at hval; dsimp only; rw [add_zero, ← hval]

/-- Explicit fourth-order Taylor approximation bound for $\cos(2\pi x_0)$. -/
theorem abs_discreteLaplacian_cosTorusTest_le {n : ℕ} (hn : 1 ≤ n) (x : UnitAddTorus (Fin 1)) :
    |discreteLaplacian n 0 cosTorusTest x - torusIterPartial 0 2 cosTorusTest x| ≤
      (2 * Real.pi) ^ 4 / (12 * (n : ℝ) ^ 2) := by
  refine abs_discreteLaplacian_sub_secondPartial_le hn 0 isTorusCk_four_cosTorusTest ?_ x
  intro y
  have h3fun : torusIterPartial 0 3 cosTorusTest =
      fun z ↦ -(2 * Real.pi) ^ 2 * torusPartial 0 cosTorusTest z := funext fun z ↦ by
    rw [torusIterPartial_succ, funext torusIterPartial_two_cosTorusTest, torusPartial_apply,
      torusPartial_apply, deriv_const_mul_field]
  have h4 : torusIterPartial 0 4 cosTorusTest y = (2 * Real.pi) ^ 4 * cosTorusTest y := by
    have h4eq : torusIterPartial 0 4 cosTorusTest y =
        -(2 * Real.pi) ^ 2 * torusIterPartial 0 2 cosTorusTest y := by
      rw [torusIterPartial_succ, h3fun, torusPartial_apply, deriv_const_mul_field]; rfl
    rw [h4eq, torusIterPartial_two_cosTorusTest]; ring
  rw [h4, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 4)]
  have hcos : |cosTorusTest y| ≤ 1 := by
    have h1 := torusLiftReal_cosTorusTest (Dynamics.torusToFundamental y)
    rw [torusLiftReal_apply, Dynamics.toUnitAddTorus_torusToFundamental] at h1
    rw [h1]; exact Real.abs_cos_le_one _
  nlinarith [show (0 : ℝ) ≤ (2 * Real.pi) ^ 4 by positivity]

/-- Positive witness: non-zero `fluctuationFieldSobolev` for $d = 1$, $n = 2$, $r = 1$,
$\eta(0) = \mathrm{true}$, $\eta(1) = \mathrm{false}$, and $\rho \equiv 1/2$. -/
theorem fluctuationFieldSobolev_witness_ne_zero :
    fluctuationFieldSobolev (d := 1) (n := 2) (r := 1) (by norm_num)
      (fun x : Fin 1 → ZMod 2 ↦ decide (x 0 = 0)) (fun _ ↦ (1 / 2 : ℝ)) ≠ 0 := by
  intro h0
  have hval : (fluctuationFieldSobolev (d := 1) (n := 2) (r := 1) (by norm_num)
      (fun x : Fin 1 → ZMod 2 ↦ decide (x 0 = 0)) (fun _ ↦ (1 / 2 : ℝ))).val.fourierCoeff
      (fun _ : Fin 1 ↦ (1 : ℤ)) = 0 := by
    rw [h0, TorusRealSobolev.val_zero, TorusDistribution.fourierCoeff_zero]
  rw [fluctuationFieldSobolev_val, fluctuationFieldDist, TorusDistribution.fourierCoeff_smul,
    TorusDistribution.fourierCoeff_sum] at hval
  simp_rw [TorusDistribution.fourierCoeff_smul, TorusDistribution.fourierCoeff_dirac] at hval
  have hscale : (((((2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (by positivity : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)).ne'
  have hfin2 : ∑ a : Fin 2,
      (((if decide ((a : ZMod 2) = 0) then (1 : ℝ) else 0) - (1 / 2 : ℝ) : ℝ) : ℂ) *
        mFourier (-(fun _ : Fin 1 ↦ (1 : ℤ)))
          (discreteTorusPoint 1 2 (fun _ ↦ (a : ZMod 2))) = 0 := by
    rw [← (mul_eq_zero.mp hval).resolve_left hscale]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _ _ fun x ↦ ?_).symm
    conv_lhs => rw [show x = fun _ : Fin 1 ↦ x 0 from funext fun i ↦ by fin_cases i; rfl]
    rfl
  rw [Fin.sum_univ_two] at hfin2
  have hm0 : mFourier (-(fun _ : Fin 1 ↦ (1 : ℤ)))
      (discreteTorusPoint 1 2 (fun _ ↦ (0 : ZMod 2))) = 1 := by
    change mFourier (fun _ : Fin 1 ↦ (-1 : ℤ)) _ = 1
    rw [show discreteTorusPoint 1 2 (fun _ ↦ (0 : ZMod 2)) =
      fun _ : Fin 1 ↦ ((0 : ℝ) : UnitAddCircle) by ext i; simp [discreteTorusPoint_apply],
      mFourier_oneDim_coe]; simp
  have hm1 : mFourier (-(fun _ : Fin 1 ↦ (1 : ℤ)))
      (discreteTorusPoint 1 2 (fun _ ↦ (1 : ZMod 2))) = -1 := by
    have hm := mFourier_oneDim_coe (-1) (1 / 2)
    rw [show (fun _ : Fin 1 ↦ ((1 / 2 : ℝ) : UnitAddCircle)) =
      discreteTorusPoint 1 2 (fun _ ↦ (1 : ZMod 2)) by
        ext i; simp [discreteTorusPoint_apply, ZMod.val_one]] at hm
    change mFourier (fun _ : Fin 1 ↦ (-1 : ℤ)) _ = -1
    rw [hm, show ↑(2 * Real.pi * ((-1 : ℤ) : ℝ) * (1 / 2)) * Complex.I = -(↑Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  change (((if decide ((0 : ZMod 2) = 0) then (1 : ℝ) else 0) - (1 / 2 : ℝ) : ℝ) : ℂ) *
      mFourier (-(fun _ : Fin 1 ↦ (1 : ℤ))) (discreteTorusPoint 1 2 (fun _ ↦ (0 : ZMod 2))) +
    (((if decide ((1 : ZMod 2) = 0) then (1 : ℝ) else 0) - (1 / 2 : ℝ) : ℝ) : ℂ) *
      mFourier (-(fun _ : Fin 1 ↦ (1 : ℤ))) (discreteTorusPoint 1 2 (fun _ ↦ (1 : ZMod 2))) = 0
    at hfin2
  rw [hm0, hm1] at hfin2; norm_num at hfin2

/-- Negative witness: the spatially constant linear-in-time profile $u(t, x) = t$ is not a
solution of `IsHydrodynamicDiffusionSol` when $T > 0$. -/
theorem not_isHydrodynamicDiffusionSol_time_linear {d : ℕ} {T : ℝ} (hT : 0 < T)
    (Φ D : Fin d → ℝ → ℝ) : ¬ IsHydrodynamicDiffusionSol T Φ D (fun _ ↦ 0) (fun t _ ↦ t) := by
  intro hsol
  have hderiv := hsol.2.2.1 0 ⟨le_rfl, hT.le⟩ 0
  rw [show (∑ j : Fin d, torusIterPartial j 2 (fun _ ↦ Φ j 0) (0 : UnitAddTorus (Fin d))) = 0
    by simp] at hderiv
  have huniq := uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩
  change HasDerivWithinAt id 0 (Set.Icc (0 : ℝ) T) 0 at hderiv
  have heq : (1 : ℝ) = 0 := by
    rw [← (hasDerivWithinAt_id (0 : ℝ) (Set.Icc (0 : ℝ) T)).derivWithin huniq,
      hderiv.derivWithin huniq]
  norm_num at heq

private lemma dualPairing_zero_left {d : Type*} [Fintype d] {s : ℝ}
    (v : TorusRealSobolev d s) : TorusRealSobolev.dualPairing 0 v = 0 := by
  have hs := TorusRealSobolev.hasSum_dualPairing (0 : TorusRealSobolev d (-s)) v
  simp only [TorusRealSobolev.val_zero, TorusDistribution.fourierCoeff_zero, zero_mul] at hs
  exact hs.unique hasSum_zero

private lemma mem_smoothFunctions_const_one (d : ℕ) :
    (fun _ : UnitAddTorus (Fin d) ↦ (1 : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
  have h1 : (fun _ : UnitAddTorus (Fin d) ↦ (1 : ℂ)) =
      (TauCeti.UnitAddTorus.mFourierSmooth (0 : Fin d → ℤ) : UnitAddTorus (Fin d) → ℂ) := by
    ext x
    simp [TauCeti.UnitAddTorus.coe_mFourierSmooth, UnitAddTorus.mFourier_zero]
  rw [h1]
  exact (TauCeti.UnitAddTorus.mFourierSmooth (0 : Fin d → ℤ)).2

/-- Positive witness: the zero path with zero diffusion and zero increment satisfies
`IsWeakLinearTorusEvolution`. -/
theorem isWeakLinearTorusEvolution_zero_const (d : ℕ) (T r : ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → ℝ) :
    IsWeakLinearTorusEvolution T r (fun _ _ ↦ 0) u (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  intro t _ φ F _
  refine ⟨fun _ ↦ 0, fun s _ ↦
    ⟨(integrable_zero _ _ _).congr (.of_forall fun _ ↦ by simp [linearEllipticOp_apply]), ?_⟩,
    ?_, ?_⟩
  · simp only [linearEllipticOp_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
      TorusRealSobolev.val_zero]
    exact TorusDistribution.ofIntegrable_zero.symm
  · simp [dualPairing_zero_left]
  · simp [dualPairing_zero_left]

/-- Negative witness: the zero path fails `IsWeakLinearTorusEvolution` when the increment
`M t φ = t` is nonzero at `t = 1`. -/
theorem not_isWeakLinearTorusEvolution_nonzero_drift (d : ℕ) (r : ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → ℝ) :
    ¬ IsWeakLinearTorusEvolution (d := d) 1 r (fun _ _ ↦ 0) u (fun _ ↦ 0)
      (fun t _ ↦ (t : ℂ)) := by
  intro hw
  let φ : TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    ⟨fun _ ↦ (1 : ℂ), mem_smoothFunctions_const_one d⟩
  obtain ⟨A, _, _, heq⟩ :=
    hw 1 ⟨zero_le_one, le_rfl⟩ φ (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
  simp [dualPairing_zero_left] at heq

/-- Positive witness: the zero trajectory with `P = id`, `X₀ = 0`, and `M = 0` satisfies
`IsMildLinearTorusEvolution` across distinct Sobolev orders `r₀` and `r`. -/
theorem isMildLinearTorusEvolution_zero_const (d : ℕ) (T r₀ r : ℝ) :
    IsMildLinearTorusEvolution (d := d) T r₀ r (fun _ _ F ↦ F) 0 (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  intro t _ φ F hφ
  refine ⟨TorusRealSobolev.ofSmooth r₀ φ,
    ⟨(TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions φ.2).congr
      (.of_forall fun x ↦ hφ x), ?_⟩, ?_⟩
  · rw [TorusRealSobolev.val_ofSmooth, TorusDistribution.ofSmooth_def]
    exact TorusDistribution.ofIntegrable_congr_ae (.of_forall fun x ↦ hφ x)
  · simp

/-- Negative witness: the zero trajectory fails `IsMildLinearTorusEvolution` when `M t φ = t`
is nonzero at `t = 1`. -/
theorem not_isMildLinearTorusEvolution_nonzero_noise (d : ℕ) (r₀ r : ℝ) :
    ¬ IsMildLinearTorusEvolution (d := d) 1 r₀ r (fun _ _ F ↦ F) 0 (fun _ ↦ 0)
      (fun t _ ↦ (t : ℂ)) := by
  intro hm
  let φ : TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    ⟨fun _ ↦ (1 : ℂ), mem_smoothFunctions_const_one d⟩
  obtain ⟨P₀F, _, heq⟩ := hm 1 ⟨zero_le_one, le_rfl⟩ φ (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
  simp [dualPairing_zero_left] at heq

end UnitAddTorus
