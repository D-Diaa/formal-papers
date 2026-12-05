module

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gradient Speed-Change Symmetric Exclusion Processes

Theory of gradient speed-change symmetric exclusion processes on the $d$-dimensional discrete
torus $\mathbb{T}_n^d = (\mathbb{Z}/n\mathbb{Z})^d$ and infinite lattice $\mathbb{Z}^d$:
configuration spaces, shifts, Kawasaki site swaps, cylinder functions, Bernoulli product
expectation polynomials, the gradient-diffusion identity, finite-state Markov generators, and
detailed balance.

All results are proved under standard Lean axioms.
-/

open scoped ContDiff Matrix Topology
open Filter

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Discrete torus, lattice configurations, shifts, and site swaps -/

/-- The $d$-dimensional discrete torus $(\mathbb{Z}/n\mathbb{Z})^d$. -/
public abbrev DiscreteTorus (d n : ℕ) : Type := Fin d → ZMod n

/-- Sites of the $d$-dimensional integer lattice $\mathbb{Z}^d$. -/
public abbrev LatticeSite (d : ℕ) : Type := Fin d → ℤ

/-- Exclusion configurations on the discrete torus $\mathbb{T}_n^d$. -/
public abbrev TorusConfig (d n : ℕ) : Type := DiscreteTorus d n → Bool

/-- Exclusion configurations on the infinite lattice $\mathbb{Z}^d$. -/
public abbrev LatticeConfig (d : ℕ) : Type := LatticeSite d → Bool

/-- Real-valued occupation indicator (`true ↦ 1`, `false ↦ 0`). -/
def occ (b : Bool) : ℝ := if b then 1 else 0

theorem occ_def : occ = fun b ↦ if b then (1 : ℝ) else 0 := rfl

@[simp] theorem occ_true : occ true = 1 := rfl

@[simp] theorem occ_false : occ false = 0 := rfl

theorem occ_nonneg (b : Bool) : 0 ≤ occ b := by cases b <;> norm_num [occ]

theorem occ_le_one (b : Bool) : occ b ≤ 1 := by cases b <;> norm_num [occ]

@[simp] theorem occ_sq (b : Bool) : occ b * occ b = occ b := by cases b <;> norm_num [occ]

@[simp] theorem occ_mul_one_sub (b : Bool) : occ b * (1 - occ b) = 0 := by
  cases b <;> norm_num [occ]

/-- Canonical $j$-th unit vector $e_j \in \mathbb{Z}^d$. -/
def latticeUnit (d : ℕ) (j : Fin d) : LatticeSite d := Pi.single j (1 : ℤ)

theorem latticeUnit_def (d : ℕ) (j : Fin d) : latticeUnit d j = Pi.single j (1 : ℤ) := rfl

@[simp] theorem latticeUnit_apply (d : ℕ) (j i : Fin d) :
    latticeUnit d j i = if i = j then 1 else 0 := by simp [latticeUnit, Pi.single_apply]

/-- Canonical $j$-th unit vector $e_j \in \mathbb{T}_n^d$. -/
def torusUnit (d n : ℕ) (j : Fin d) : DiscreteTorus d n := Pi.single j (1 : ZMod n)

theorem torusUnit_def (d n : ℕ) (j : Fin d) : torusUnit d n j = Pi.single j (1 : ZMod n) := rfl

@[simp] theorem torusUnit_apply (d n : ℕ) (j i : Fin d) :
    torusUnit d n j i = if i = j then 1 else 0 := by simp [torusUnit, Pi.single_apply]

/-- Spatial translation $\tau_x \eta(z) = \eta(x + z)$ on $\mathbb{Z}^d$. -/
def latticeConfigShift {d : ℕ} (x : LatticeSite d) (η : LatticeConfig d) : LatticeConfig d :=
  fun z ↦ η (x + z)

theorem latticeConfigShift_def {d : ℕ} (x : LatticeSite d) (η : LatticeConfig d) :
    latticeConfigShift x η = fun z ↦ η (x + z) := rfl

@[simp] theorem latticeConfigShift_apply {d : ℕ} (x : LatticeSite d) (η : LatticeConfig d)
    (z : LatticeSite d) : latticeConfigShift x η z = η (x + z) := rfl

@[simp] theorem latticeConfigShift_zero {d : ℕ} (η : LatticeConfig d) :
    latticeConfigShift (0 : LatticeSite d) η = η := by funext z; simp [latticeConfigShift]

theorem latticeConfigShift_add {d : ℕ} (x y : LatticeSite d) (η : LatticeConfig d) :
    latticeConfigShift x (latticeConfigShift y η) = latticeConfigShift (y + x) η := by
  funext z; simp [latticeConfigShift, add_assoc]

/-- Spatial translation $\tau_x \eta(z) = \eta(x + z)$ on $\mathbb{T}_n^d$. -/
def torusShift {d n : ℕ} (x : DiscreteTorus d n) (η : TorusConfig d n) : TorusConfig d n :=
  fun z ↦ η (x + z)

theorem torusShift_def {d n : ℕ} (x : DiscreteTorus d n) (η : TorusConfig d n) :
    torusShift x η = fun z ↦ η (x + z) := rfl

@[simp] theorem torusShift_apply {d n : ℕ} (x : DiscreteTorus d n) (η : TorusConfig d n)
    (z : DiscreteTorus d n) : torusShift x η z = η (x + z) := rfl

@[simp] theorem torusShift_zero {d n : ℕ} (η : TorusConfig d n) :
    torusShift (0 : DiscreteTorus d n) η = η := by funext z; simp [torusShift]

theorem torusShift_add {d n : ℕ} (x y : DiscreteTorus d n) (η : TorusConfig d n) :
    torusShift x (torusShift y η) = torusShift (y + x) η := by
  funext z; simp [torusShift, add_assoc]

theorem torusShift_bijective {d n : ℕ} (x : DiscreteTorus d n) :
    Function.Bijective (torusShift (d := d) (n := n) x) :=
  Function.bijective_iff_has_inverse.mpr ⟨torusShift (-x),
    fun η ↦ by simp [torusShift_add], fun η ↦ by simp [torusShift_add]⟩

/-- Kawasaki exchange swapping the occupation states at sites `x` and `y`. -/
def siteSwap {α : Type*} [DecidableEq α] (x y : α) (η : α → Bool) : α → Bool :=
  fun z ↦ if z = x then η y else if z = y then η x else η z

theorem siteSwap_def {α : Type*} [DecidableEq α] (x y : α) (η : α → Bool) :
    siteSwap x y η = fun z ↦ if z = x then η y else if z = y then η x else η z := rfl

theorem siteSwap_apply {α : Type*} [DecidableEq α] (x y z : α) (η : α → Bool) :
    siteSwap x y η z = if z = x then η y else if z = y then η x else η z := rfl

@[simp] theorem siteSwap_apply_left {α : Type*} [DecidableEq α] (x y : α) (η : α → Bool) :
    siteSwap x y η x = η y := by simp [siteSwap]

@[simp] theorem siteSwap_apply_right {α : Type*} [DecidableEq α] (x y : α) (η : α → Bool) :
    siteSwap x y η y = η x := by by_cases h : y = x <;> simp [siteSwap, h]

theorem siteSwap_apply_of_ne {α : Type*} [DecidableEq α] {x y z : α} (hzx : z ≠ x)
    (hzy : z ≠ y) (η : α → Bool) : siteSwap x y η z = η z := by simp [siteSwap, hzx, hzy]

@[simp] theorem siteSwap_self {α : Type*} [DecidableEq α] (x : α) (η : α → Bool) :
    siteSwap x x η = η := by funext z; by_cases h : z = x <;> simp [siteSwap, h]

theorem siteSwap_comm {α : Type*} [DecidableEq α] (x y : α) (η : α → Bool) :
    siteSwap x y η = siteSwap y x η := by
  funext z; by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all [siteSwap]

@[simp] theorem siteSwap_involutive {α : Type*} [DecidableEq α] (x y : α) (η : α → Bool) :
    siteSwap x y (siteSwap x y η) = η := by
  funext z; by_cases hzx : z = x
  · subst hzx; simp
  · by_cases hzy : z = y
    · subst hzy; simp
    · simp [siteSwap, hzx, hzy]

theorem siteSwap_bijective {α : Type*} [DecidableEq α] (x y : α) :
    Function.Bijective (siteSwap x y) :=
  (Function.involutive_iff_iter_2_eq_id.mpr (funext (siteSwap_involutive x y))).bijective

private theorem siteSwap_eq_comp_swap {α : Type*} [DecidableEq α] (x y : α) (η : α → Bool) :
    siteSwap x y η = fun z ↦ η (Equiv.swap x y z) := by
  funext z; by_cases hzx : z = x
  · subst hzx; simp
  · by_cases hzy : z = y
    · subst hzy; simp
    · simp [siteSwap, hzx, hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]

theorem siteSwap_preserves_mass {α : Type*} [DecidableEq α] [Fintype α] (x y : α)
    (η : α → Bool) : ∑ z : α, occ (siteSwap x y η z) = ∑ z : α, occ (η z) := by
  rw [siteSwap_eq_comp_swap]; exact Fintype.sum_equiv (Equiv.swap x y) _ _ (fun _ ↦ rfl)

/-- Periodic projection $\mathbb{Z}^d \to \mathbb{T}_n^d$ reducing each coordinate modulo $n$. -/
def wrapTorusSite {d n : ℕ} (z : LatticeSite d) : DiscreteTorus d n := fun i ↦ (z i : ZMod n)

theorem wrapTorusSite_def {d n : ℕ} (z : LatticeSite d) :
    wrapTorusSite (n := n) z = fun i ↦ (z i : ZMod n) := rfl

@[simp] theorem wrapTorusSite_apply {d n : ℕ} (z : LatticeSite d) (i : Fin d) :
    wrapTorusSite (n := n) z i = (z i : ZMod n) := rfl

@[simp] theorem wrapTorusSite_zero {d n : ℕ} : wrapTorusSite (d := d) (n := n) 0 = 0 := by
  funext i; simp [wrapTorusSite]

theorem wrapTorusSite_add {d n : ℕ} (x y : LatticeSite d) :
    wrapTorusSite (n := n) (x + y) = wrapTorusSite x + wrapTorusSite y := by
  funext i; simp [wrapTorusSite]

@[simp] theorem wrapTorusSite_latticeUnit {d n : ℕ} (j : Fin d) :
    wrapTorusSite (n := n) (latticeUnit d j) = torusUnit d n j := by
  funext i; by_cases h : i = j <;> simp [wrapTorusSite, h]

/-- Periodic lift of a torus configuration $\eta \in \{0,1\}^{\mathbb{T}_n^d}$ to $\mathbb{Z}^d$. -/
def liftTorusConfig {d n : ℕ} (η : TorusConfig d n) : LatticeConfig d :=
  fun z ↦ η (wrapTorusSite z)

theorem liftTorusConfig_def {d n : ℕ} (η : TorusConfig d n) :
    liftTorusConfig η = fun z ↦ η (wrapTorusSite z) := rfl

@[simp] theorem liftTorusConfig_apply {d n : ℕ} (η : TorusConfig d n) (z : LatticeSite d) :
    liftTorusConfig η z = η (wrapTorusSite z) := rfl

theorem liftTorusConfig_torusShift {d n : ℕ} (x : LatticeSite d) (η : TorusConfig d n) :
    liftTorusConfig (torusShift (wrapTorusSite x) η) =
      latticeConfigShift x (liftTorusConfig η) := by
  funext z; simp [wrapTorusSite_add]

/-! ### 2. Cylinder functions and Bernoulli product expectation polynomial -/

/-- A local (cylinder) function on `{0, 1}^{ℤ^d}` depending only on a finite set of sites.

Note that `@[ext]` compares both `toFun` and the bundled `support` field, so algebraic
identities such as `f - f = 0` hold pointwise rather than as equalities in `CylinderFun d`. -/
@[ext]
structure CylinderFun (d : ℕ) where
  /-- Underlying real-valued function on lattice configurations. -/
  toFun : LatticeConfig d → ℝ
  /-- Finite set of sites on which the function depends. -/
  support : Finset (LatticeSite d)
  /-- Dependence only on sites inside `support`. -/
  depends_only : ∀ η ξ : LatticeConfig d, (∀ z ∈ support, η z = ξ z) → toFun η = toFun ξ

namespace CylinderFun

instance instCoeFun {d : ℕ} : CoeFun (CylinderFun d) (fun _ ↦ LatticeConfig d → ℝ) :=
  ⟨CylinderFun.toFun⟩

@[simp] theorem coe_mk {d : ℕ} (f : LatticeConfig d → ℝ) (S : Finset (LatticeSite d))
    (hS : ∀ η ξ, (∀ z ∈ S, η z = ξ z) → f η = f ξ) (η : LatticeConfig d) :
    (⟨f, S, hS⟩ : CylinderFun d) η = f η := rfl

theorem eval_eq_of_eq_on_support {d : ℕ} (h : CylinderFun d) {η ξ : LatticeConfig d}
    (heq : ∀ z ∈ h.support, η z = ξ z) : h η = h ξ := h.depends_only η ξ heq

/-- Constant cylinder function with empty support. -/
def const {d : ℕ} (c : ℝ) : CylinderFun d := ⟨fun _ ↦ c, ∅, fun _ _ _ ↦ rfl⟩

@[simp] theorem const_apply {d : ℕ} (c : ℝ) (η : LatticeConfig d) : const c η = c := rfl

@[simp] theorem const_support {d : ℕ} (c : ℝ) : (const (d := d) c).support = ∅ := rfl

/-- Single-site occupation cylinder function `η ↦ occ (η z)`. -/
def occAt {d : ℕ} (z : LatticeSite d) : CylinderFun d :=
  ⟨fun η ↦ occ (η z), {z}, fun _ _ h ↦ by simp [h z (Finset.mem_singleton_self z)]⟩

@[simp] theorem occAt_apply {d : ℕ} (z : LatticeSite d) (η : LatticeConfig d) :
    occAt z η = occ (η z) := rfl

@[simp] theorem occAt_support {d : ℕ} (z : LatticeSite d) : (occAt z).support = {z} := rfl

instance instZero {d : ℕ} : Zero (CylinderFun d) := ⟨const 0⟩

@[simp] theorem zero_apply {d : ℕ} (η : LatticeConfig d) : (0 : CylinderFun d) η = 0 := rfl

@[simp] theorem zero_support {d : ℕ} : (0 : CylinderFun d).support = ∅ := rfl

instance instOne {d : ℕ} : One (CylinderFun d) := ⟨const 1⟩

@[simp] theorem one_apply {d : ℕ} (η : LatticeConfig d) : (1 : CylinderFun d) η = 1 := rfl

@[simp] theorem one_support {d : ℕ} : (1 : CylinderFun d).support = ∅ := rfl

instance instAdd {d : ℕ} : Add (CylinderFun d) :=
  ⟨fun f g ↦ ⟨fun η ↦ f η + g η, f.support ∪ g.support, fun η ξ h ↦ by
    rw [f.depends_only η ξ (fun z hz ↦ h z (Finset.mem_union_left _ hz)),
      g.depends_only η ξ (fun z hz ↦ h z (Finset.mem_union_right _ hz))]⟩⟩

@[simp] theorem add_apply {d : ℕ} (f g : CylinderFun d) (η : LatticeConfig d) :
    (f + g) η = f η + g η := rfl

@[simp] theorem add_support {d : ℕ} (f g : CylinderFun d) :
    (f + g).support = f.support ∪ g.support := rfl

instance instNeg {d : ℕ} : Neg (CylinderFun d) :=
  ⟨fun f ↦ ⟨fun η ↦ -f η, f.support, fun η ξ h ↦ by rw [f.depends_only η ξ h]⟩⟩

@[simp] theorem neg_apply {d : ℕ} (f : CylinderFun d) (η : LatticeConfig d) : (-f) η = -f η := rfl

@[simp] theorem neg_support {d : ℕ} (f : CylinderFun d) : (-f).support = f.support := rfl

instance instSub {d : ℕ} : Sub (CylinderFun d) :=
  ⟨fun f g ↦ ⟨fun η ↦ f η - g η, f.support ∪ g.support, fun η ξ h ↦ by
    rw [f.depends_only η ξ (fun z hz ↦ h z (Finset.mem_union_left _ hz)),
      g.depends_only η ξ (fun z hz ↦ h z (Finset.mem_union_right _ hz))]⟩⟩

@[simp] theorem sub_apply {d : ℕ} (f g : CylinderFun d) (η : LatticeConfig d) :
    (f - g) η = f η - g η := rfl

@[simp] theorem sub_support {d : ℕ} (f g : CylinderFun d) :
    (f - g).support = f.support ∪ g.support := rfl

instance instSMul {d : ℕ} : SMul ℝ (CylinderFun d) :=
  ⟨fun c f ↦ ⟨fun η ↦ c * f η, f.support, fun η ξ h ↦ by rw [f.depends_only η ξ h]⟩⟩

@[simp] theorem smul_apply {d : ℕ} (c : ℝ) (f : CylinderFun d) (η : LatticeConfig d) :
    (c • f) η = c * f η := rfl

@[simp] theorem smul_support {d : ℕ} (c : ℝ) (f : CylinderFun d) :
    (c • f).support = f.support := rfl

instance instMul {d : ℕ} : Mul (CylinderFun d) :=
  ⟨fun f g ↦ ⟨fun η ↦ f η * g η, f.support ∪ g.support, fun η ξ h ↦ by
    rw [f.depends_only η ξ (fun z hz ↦ h z (Finset.mem_union_left _ hz)),
      g.depends_only η ξ (fun z hz ↦ h z (Finset.mem_union_right _ hz))]⟩⟩

@[simp] theorem mul_apply {d : ℕ} (f g : CylinderFun d) (η : LatticeConfig d) :
    (f * g) η = f η * g η := rfl

@[simp] theorem mul_support {d : ℕ} (f g : CylinderFun d) :
    (f * g).support = f.support ∪ g.support := rfl

/-- Spatial translate $(\tau_x h)(\eta) = h(\tau_x \eta)$ of a cylinder function. -/
def shift {d : ℕ} (x : LatticeSite d) (h : CylinderFun d) : CylinderFun d :=
  ⟨fun η ↦ h (latticeConfigShift x η), h.support.image (fun z ↦ x + z), fun η ξ heq ↦
    h.depends_only (latticeConfigShift x η) (latticeConfigShift x ξ) fun z hz ↦
      heq (x + z) (Finset.mem_image_of_mem _ hz)⟩

@[simp] theorem shift_apply {d : ℕ} (x : LatticeSite d) (h : CylinderFun d)
    (η : LatticeConfig d) : h.shift x η = h (latticeConfigShift x η) := rfl

@[simp] theorem shift_support {d : ℕ} (x : LatticeSite d) (h : CylinderFun d) :
    (h.shift x).support = h.support.image (fun z ↦ x + z) := rfl

/-- Evaluation of a cylinder function on a torus configuration via periodic lift. -/
def evalTorus {d n : ℕ} (h : CylinderFun d) (η : TorusConfig d n) : ℝ := h (liftTorusConfig η)

theorem evalTorus_def {d n : ℕ} (h : CylinderFun d) (η : TorusConfig d n) :
    h.evalTorus η = h (liftTorusConfig η) := rfl

/-- Every cylinder function is uniformly bounded. -/
theorem bounded {d : ℕ} (h : CylinderFun d) : ∃ M ≥ 0, ∀ η : LatticeConfig d, |h η| ≤ M := by
  let ext : (h.support → Bool) → LatticeConfig d := fun σ z ↦
    if hz : z ∈ h.support then σ ⟨z, hz⟩ else false
  refine ⟨∑ σ : h.support → Bool, |h (ext σ)|,
    Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), fun η ↦ ?_⟩
  let σ₀ : h.support → Bool := fun z ↦ η z.1
  rw [h.depends_only η (ext σ₀) (fun z hz ↦ by simp [ext, σ₀, hz])]
  exact Finset.single_le_sum (fun σ _ ↦ abs_nonneg (h (ext σ))) (Finset.mem_univ σ₀)

end CylinderFun

/-- Single-site Bernoulli weight $\alpha$ (occupied) or $1 - \alpha$ (empty). -/
def boolSiteBernoulliWeight (α : ℝ) (b : Bool) : ℝ := if b then α else 1 - α

theorem boolSiteBernoulliWeight_def (α : ℝ) (b : Bool) :
    boolSiteBernoulliWeight α b = if b then α else 1 - α := rfl

@[simp] theorem boolSiteBernoulliWeight_true (α : ℝ) : boolSiteBernoulliWeight α true = α := rfl

@[simp] theorem boolSiteBernoulliWeight_false (α : ℝ) :
    boolSiteBernoulliWeight α false = 1 - α := rfl

theorem boolSiteBernoulliWeight_nonneg {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ boolSiteBernoulliWeight α b := by
  cases b <;> simp [boolSiteBernoulliWeight] <;> linarith [hα.1, hα.2]

/-- Product Bernoulli weight over a finite subset `S ⊆ ℤ^d`. -/
def bernoulliBoxWeight {d : ℕ} (S : Finset (LatticeSite d)) (α : ℝ) (σ : S → Bool) : ℝ :=
  ∏ z : S, boolSiteBernoulliWeight α (σ z)

theorem bernoulliBoxWeight_def {d : ℕ} (S : Finset (LatticeSite d)) (α : ℝ) (σ : S → Bool) :
    bernoulliBoxWeight S α σ = ∏ z : S, boolSiteBernoulliWeight α (σ z) := rfl

theorem bernoulliBoxWeight_nonneg {d : ℕ} (S : Finset (LatticeSite d)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (σ : S → Bool) : 0 ≤ bernoulliBoxWeight S α σ :=
  Finset.prod_nonneg (fun z _ ↦ boolSiteBernoulliWeight_nonneg hα (σ z))

theorem sum_bernoulliBoxWeight {d : ℕ} (S : Finset (LatticeSite d)) (α : ℝ) :
    ∑ σ : S → Bool, bernoulliBoxWeight S α σ = 1 := by
  simp only [bernoulliBoxWeight_def]; rw [← Fintype.prod_sum]; simp [boolSiteBernoulliWeight]

/-- Extend a finite-box configuration `σ : S → Bool` by `false` outside `S`. -/
def extendBoxConfig {d : ℕ} (S : Finset (LatticeSite d)) (σ : S → Bool) : LatticeConfig d :=
  fun z ↦ if hz : z ∈ S then σ ⟨z, hz⟩ else false

theorem extendBoxConfig_def {d : ℕ} (S : Finset (LatticeSite d)) (σ : S → Bool) :
    extendBoxConfig S σ = fun z ↦ if hz : z ∈ S then σ ⟨z, hz⟩ else false := rfl

@[simp] theorem extendBoxConfig_of_mem {d : ℕ} {S : Finset (LatticeSite d)} (σ : S → Bool)
    {z : LatticeSite d} (hz : z ∈ S) : extendBoxConfig S σ z = σ ⟨z, hz⟩ := by
  simp [extendBoxConfig, hz]

/-- Bernoulli product expectation $\mathbb{E}_{\nu_\alpha}[h]$ of a cylinder function. -/
def bernoulliExpectation {d : ℕ} (h : CylinderFun d) (α : ℝ) : ℝ :=
  ∑ σ : h.support → Bool, bernoulliBoxWeight h.support α σ * h (extendBoxConfig h.support σ)

theorem bernoulliExpectation_def {d : ℕ} (h : CylinderFun d) (α : ℝ) :
    bernoulliExpectation h α =
      ∑ σ : h.support → Bool,
        bernoulliBoxWeight h.support α σ * h (extendBoxConfig h.support σ) := rfl

private def splitBoxEquiv {d : ℕ} {A B S : Finset (LatticeSite d)}
    (hdisj : Disjoint A B) (hU : A ∪ B = S) : (S → Bool) ≃ (A → Bool) × (B → Bool) where
  toFun σ := (fun z ↦ σ ⟨z.1, hU ▸ Finset.mem_union_left B z.2⟩,
    fun z ↦ σ ⟨z.1, hU ▸ Finset.mem_union_right A z.2⟩)
  invFun p z := if hz : z.1 ∈ A then p.1 ⟨z.1, hz⟩
    else p.2 ⟨z.1, (Finset.mem_union.mp (hU.symm ▸ z.2)).resolve_left hz⟩
  left_inv σ := by funext ⟨z, hz⟩; by_cases hzA : z ∈ A <;> simp [hzA]
  right_inv p := by
    ext ⟨z, hz⟩
    · simp [hz]
    · simp [Finset.disjoint_right.mp hdisj hz]

private theorem bernoulliBoxWeight_split {d : ℕ} {A B S : Finset (LatticeSite d)}
    (hdisj : Disjoint A B) (hU : A ∪ B = S) (α : ℝ) (p : (A → Bool) × (B → Bool)) :
    bernoulliBoxWeight S α ((splitBoxEquiv hdisj hU).symm p) =
      bernoulliBoxWeight A α p.1 * bernoulliBoxWeight B α p.2 := by
  let f : LatticeSite d → ℝ := fun z ↦
    if hz : z ∈ S then boolSiteBernoulliWeight α ((splitBoxEquiv hdisj hU).symm p ⟨z, hz⟩) else 1
  have hS : bernoulliBoxWeight S α ((splitBoxEquiv hdisj hU).symm p) = ∏ z ∈ S, f z := by
    rw [bernoulliBoxWeight_def, ← Finset.prod_coe_sort S f]
    exact Finset.prod_congr rfl fun z _ ↦ by simp [f]
  have hA : bernoulliBoxWeight A α p.1 = ∏ z ∈ A, f z := by
    rw [bernoulliBoxWeight_def, ← Finset.prod_coe_sort A f]
    exact Finset.prod_congr rfl fun z _ ↦ by
      simp [f, hU ▸ Finset.mem_union_left B z.2, splitBoxEquiv]
  have hB : bernoulliBoxWeight B α p.2 = ∏ z ∈ B, f z := by
    rw [bernoulliBoxWeight_def, ← Finset.prod_coe_sort B f]
    exact Finset.prod_congr rfl fun z _ ↦ by
      simp [f, hU ▸ Finset.mem_union_right A z.2, Finset.disjoint_right.mp hdisj z.2, splitBoxEquiv]
  rw [hS, hA, hB, ← hU, Finset.prod_union hdisj]

/-- Support-invariance: `bernoulliExpectation h α` can be summed over any finite superset `S`. -/
theorem bernoulliExpectation_eq_sum_of_subset {d : ℕ} (h : CylinderFun d)
    {S : Finset (LatticeSite d)} (hS : h.support ⊆ S) (α : ℝ) :
    bernoulliExpectation h α =
      ∑ σ : S → Bool, bernoulliBoxWeight S α σ * h (extendBoxConfig S σ) := by
  have hU : h.support ∪ (S \ h.support) = S := Finset.union_sdiff_of_subset hS
  have hdisj : Disjoint h.support (S \ h.support) := Finset.disjoint_sdiff
  rw [← (splitBoxEquiv hdisj hU).symm.sum_comp]
  have hstep : ∀ p : (h.support → Bool) × ((S \ h.support : Finset (LatticeSite d)) → Bool),
      bernoulliBoxWeight S α ((splitBoxEquiv hdisj hU).symm p) *
          h (extendBoxConfig S ((splitBoxEquiv hdisj hU).symm p)) =
        (bernoulliBoxWeight h.support α p.1 * h (extendBoxConfig h.support p.1)) *
          bernoulliBoxWeight (S \ h.support) α p.2 := fun p ↦ by
    have hh : h (extendBoxConfig S ((splitBoxEquiv hdisj hU).symm p)) =
        h (extendBoxConfig h.support p.1) :=
      h.depends_only _ _ fun z hz ↦ by simp [extendBoxConfig, hz, hS hz, splitBoxEquiv]
    rw [bernoulliBoxWeight_split hdisj hU, hh]; ring
  simp_rw [hstep, Fintype.sum_prod_type, ← Finset.mul_sum, sum_bernoulliBoxWeight, mul_one]; rfl

/-- Two cylinder functions with the same underlying function have equal Bernoulli expectations. -/
theorem bernoulliExpectation_congr {d : ℕ} {h₁ h₂ : CylinderFun d}
    (heq : ∀ η, h₁ η = h₂ η) (α : ℝ) : bernoulliExpectation h₁ α = bernoulliExpectation h₂ α := by
  rw [bernoulliExpectation_eq_sum_of_subset h₁ Finset.subset_union_left,
    bernoulliExpectation_eq_sum_of_subset h₂ Finset.subset_union_right]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [heq]

/-- `bernoulliExpectation h` is given by a real polynomial in `α`. -/
theorem bernoulliExpectation_isPolynomial {d : ℕ} (h : CylinderFun d) :
    ∃ P : Polynomial ℝ, ∀ α : ℝ, P.eval α = bernoulliExpectation h α := by
  refine ⟨∑ σ : h.support → Bool,
    (∏ z : h.support, if σ z then Polynomial.X else (1 - Polynomial.X)) *
      Polynomial.C (h (extendBoxConfig h.support σ)), fun α ↦ ?_⟩
  change (Polynomial.evalRingHom α) _ = _
  rw [map_sum, bernoulliExpectation_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_prod, bernoulliBoxWeight_def]
  congr 1
  · refine Finset.prod_congr rfl fun z _ ↦ ?_
    cases σ z <;> simp [boolSiteBernoulliWeight]
  · simp

/-- `bernoulliExpectation h` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_bernoulliExpectation {d : ℕ} (h : CylinderFun d) :
    ContDiff ℝ ∞ (bernoulliExpectation h) := by
  rcases bernoulliExpectation_isPolynomial h with ⟨P, hP⟩
  have hfun : bernoulliExpectation h = fun α ↦ P.aeval α :=
    funext fun α ↦ by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using (hP α).symm
  rw [hfun]; exact P.contDiff_aeval (n := ∞)

/-- `bernoulliExpectation h` is differentiable on `ℝ`. -/
theorem differentiable_bernoulliExpectation {d : ℕ} (h : CylinderFun d) :
    Differentiable ℝ (bernoulliExpectation h) :=
  (contDiff_bernoulliExpectation h).differentiable (by simp)

/-- Translation invariance of the Bernoulli product expectation. -/
theorem bernoulliExpectation_shift {d : ℕ} (x : LatticeSite d) (h : CylinderFun d) (α : ℝ) :
    bernoulliExpectation (h.shift x) α = bernoulliExpectation h α := by
  let eSite : h.support ≃ (h.shift x).support :=
    { toFun := fun z ↦ ⟨x + z.1, Finset.mem_image_of_mem _ z.2⟩
      invFun := fun w ↦ ⟨w.1 - x, by
        rcases Finset.mem_image.mp w.2 with ⟨z, hz, hzw⟩; simpa [← hzw] using hz⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_left x z)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (add_sub_cancel x w) }
  let eCfg : ((h.shift x).support → Bool) ≃ (h.support → Bool) :=
    { toFun := fun σ z ↦ σ (eSite z)
      invFun := fun τ w ↦ τ (eSite.symm w)
      left_inv := fun σ ↦ funext fun w ↦ congrArg σ (eSite.apply_symm_apply w)
      right_inv := fun τ ↦ funext fun z ↦ congrArg τ (eSite.symm_apply_apply z) }
  simp only [bernoulliExpectation_def]
  refine Fintype.sum_equiv eCfg _ _ fun σ ↦ ?_
  have hw : bernoulliBoxWeight (h.shift x).support α σ =
      bernoulliBoxWeight h.support α (eCfg σ) :=
    (Fintype.prod_equiv eSite _ _ (fun _ ↦ rfl)).symm
  have hh : h.shift x (extendBoxConfig (h.shift x).support σ) =
      h (extendBoxConfig h.support (eCfg σ)) :=
    h.depends_only _ _ fun z hz ↦ by
      have hxz : x + z ∈ (h.shift x).support := Finset.mem_image_of_mem _ hz
      simp only [latticeConfigShift_apply, extendBoxConfig_of_mem _ hxz,
        extendBoxConfig_of_mem _ hz]
      rfl
  rw [hw, hh]

@[simp] theorem bernoulliExpectation_const {d : ℕ} (c α : ℝ) :
    bernoulliExpectation (CylinderFun.const (d := d) c) α = c := by
  rw [bernoulliExpectation_def]
  have h1 : ∀ σ : (CylinderFun.const (d := d) c).support → Bool,
      bernoulliBoxWeight _ α σ * CylinderFun.const c (extendBoxConfig _ σ) =
      bernoulliBoxWeight _ α σ * c := fun _ ↦ rfl
  simp_rw [h1, ← Finset.sum_mul, sum_bernoulliBoxWeight, one_mul]

theorem bernoulliExpectation_add {d : ℕ} (h₁ h₂ : CylinderFun d) (α : ℝ) :
    bernoulliExpectation (h₁ + h₂) α = bernoulliExpectation h₁ α + bernoulliExpectation h₂ α := by
  rw [bernoulliExpectation_def,
    bernoulliExpectation_eq_sum_of_subset h₁ (Finset.subset_union_left (s₂ := h₂.support)),
    bernoulliExpectation_eq_sum_of_subset h₂ (Finset.subset_union_right (s₁ := h₁.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [mul_add]

theorem bernoulliExpectation_smul {d : ℕ} (c : ℝ) (h : CylinderFun d) (α : ℝ) :
    bernoulliExpectation (c • h) α = c * bernoulliExpectation h α := by
  simp only [bernoulliExpectation_def, CylinderFun.smul_support, CylinderFun.smul_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

theorem bernoulliExpectation_sub {d : ℕ} (h₁ h₂ : CylinderFun d) (α : ℝ) :
    bernoulliExpectation (h₁ - h₂) α = bernoulliExpectation h₁ α - bernoulliExpectation h₂ α := by
  rw [bernoulliExpectation_congr (h₂ := h₁ + (-1 : ℝ) • h₂) (fun η ↦ by simp; ring),
    bernoulliExpectation_add, bernoulliExpectation_smul]; ring

@[simp] theorem bernoulliExpectation_occAt {d : ℕ} (z : LatticeSite d) (α : ℝ) :
    bernoulliExpectation (CylinderFun.occAt z) α = α := by
  let e : (({z} : Finset (LatticeSite d)) → Bool) ≃ Bool :=
    { toFun := fun σ ↦ σ ⟨z, Finset.mem_singleton_self z⟩
      invFun := fun b _ ↦ b
      left_inv := fun σ ↦ by funext ⟨w, hw⟩; cases Finset.mem_singleton.mp hw; rfl
      right_inv := fun _ ↦ rfl }
  rw [bernoulliExpectation_def]
  change ∑ σ : ({z} : Finset (LatticeSite d)) → Bool,
      bernoulliBoxWeight {z} α σ * CylinderFun.occAt z (extendBoxConfig {z} σ) = α
  rw [← e.symm.sum_comp]
  have hterm : ∀ b : Bool, bernoulliBoxWeight {z} α (e.symm b) *
      CylinderFun.occAt z (extendBoxConfig {z} (e.symm b)) =
      boolSiteBernoulliWeight α b * occ b :=
    fun b ↦ by simp [bernoulliBoxWeight_def, extendBoxConfig_of_mem, e]
  simp_rw [hterm]; simp [boolSiteBernoulliWeight, occ]

/-- Factorization of `bernoulliExpectation` for cylinder functions with disjoint supports. -/
theorem bernoulliExpectation_prod_disjoint {d : ℕ} {h₁ h₂ : CylinderFun d}
    (hdisj : Disjoint h₁.support h₂.support) (α : ℝ) :
    bernoulliExpectation (h₁ * h₂) α = bernoulliExpectation h₁ α * bernoulliExpectation h₂ α := by
  rw [bernoulliExpectation_def]
  change ∑ σ : (h₁.support ∪ h₂.support : Finset (LatticeSite d)) → Bool,
      bernoulliBoxWeight (h₁.support ∪ h₂.support) α σ *
        (h₁ * h₂) (extendBoxConfig (h₁.support ∪ h₂.support) σ) = _
  rw [← (splitBoxEquiv hdisj rfl).symm.sum_comp]
  have hstep : ∀ p : (h₁.support → Bool) × (h₂.support → Bool),
      bernoulliBoxWeight (h₁.support ∪ h₂.support) α ((splitBoxEquiv hdisj rfl).symm p) *
          (h₁ * h₂) (extendBoxConfig (h₁.support ∪ h₂.support) ((splitBoxEquiv hdisj rfl).symm p)) =
        (bernoulliBoxWeight h₁.support α p.1 * h₁ (extendBoxConfig h₁.support p.1)) *
          (bernoulliBoxWeight h₂.support α p.2 * h₂ (extendBoxConfig h₂.support p.2)) := fun p ↦ by
    have hh₁ : h₁ (extendBoxConfig (h₁.support ∪ h₂.support) ((splitBoxEquiv hdisj rfl).symm p)) =
        h₁ (extendBoxConfig h₁.support p.1) :=
      h₁.depends_only _ _ fun z hz ↦ by simp [extendBoxConfig, hz, splitBoxEquiv]
    have hh₂ : h₂ (extendBoxConfig (h₁.support ∪ h₂.support) ((splitBoxEquiv hdisj rfl).symm p)) =
        h₂ (extendBoxConfig h₂.support p.2) :=
      h₂.depends_only _ _ fun z hz ↦ by
        simp [extendBoxConfig, hz, Finset.disjoint_right.mp hdisj hz, splitBoxEquiv]
    rw [bernoulliBoxWeight_split hdisj rfl, CylinderFun.mul_apply, hh₁, hh₂]; ring
  simp_rw [hstep, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]; rfl

/-! ### 3. Gradient speed-change exclusion models, diffusion identity, and generator -/

/-- A gradient speed-change symmetric exclusion process on $\mathbb{Z}^d$ and $\mathbb{T}_n^d$. -/
@[ext]
structure GradientExclusionProcess (d : ℕ) where
  /-- Nearest-neighbor bond jump rate $c_{0, e_j}(\eta)$ in coordinate direction $j$. -/
  rate : Fin d → CylinderFun d
  /-- Uniform strictly positive ellipticity lower bound $\mathfrak{c}_0 > 0$. -/
  rateLower : ℝ
  /-- Positivity of the ellipticity lower bound. -/
  rateLower_pos : 0 < rateLower
  /-- Uniform lower bound on every jump rate. -/
  rate_ge : ∀ j η, rateLower ≤ rate j η
  /-- Independence of the bond rate $c_{0, e_j}$ from $\eta_0$ and $\eta_{e_j}$. -/
  rate_indep_origin : ∀ j η ξ,
    (∀ z, z ≠ 0 → z ≠ latticeUnit d j → η z = ξ z) → rate j η = rate j ξ
  /-- Gradient potential cylinder function $h_j$ in direction $j$. -/
  gradPotential : Fin d → CylinderFun d
  /-- Gradient condition $c_{0, e_j}(\eta)(\eta_{e_j} - \eta_0) =
  \tau_{e_j} h_j(\eta) - h_j(\eta)$. -/
  gradient_cond : ∀ j η,
    rate j η * (occ (η (latticeUnit d j)) - occ (η 0)) =
      gradPotential j (latticeConfigShift (latticeUnit d j) η) - gradPotential j η

/-- General multi-direction gradient condition
$c_{0,e_j}(\eta)(\eta_{e_j} - \eta_0) = \sum_{k=1}^d (\tau_{e_k} h_{j,k}(\eta) - h_{j,k}(\eta))$. -/
def IsGeneralGradientCond {d : ℕ} (rate : Fin d → CylinderFun d)
    (h : Fin d → Fin d → CylinderFun d) : Prop :=
  ∀ j η, rate j η * (occ (η (latticeUnit d j)) - occ (η 0)) =
    ∑ k : Fin d, (h j k (latticeConfigShift (latticeUnit d k) η) - h j k η)

theorem isGeneralGradientCond_def {d : ℕ} (rate : Fin d → CylinderFun d)
    (h : Fin d → Fin d → CylinderFun d) :
    IsGeneralGradientCond rate h =
      (∀ j η, rate j η * (occ (η (latticeUnit d j)) - occ (η 0)) =
        ∑ k : Fin d, (h j k (latticeConfigShift (latticeUnit d k) η) - h j k η)) := rfl

theorem GradientExclusionProcess.isGeneralGradientCond {d : ℕ}
    (M : GradientExclusionProcess d) :
    IsGeneralGradientCond M.rate (fun j k ↦ if k = j then M.gradPotential j else 0) := by
  intro j η; rw [M.gradient_cond j η, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Static compressibility $\chi(\alpha) = \alpha(1 - \alpha)$ of Bernoulli exclusion measures. -/
def staticCompressibility (α : ℝ) : ℝ := α * (1 - α)

theorem staticCompressibility_def (α : ℝ) : staticCompressibility α = α * (1 - α) := rfl

theorem staticCompressibility_pos_of_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < staticCompressibility α := mul_pos hα.1 (sub_pos.mpr hα.2)

theorem staticCompressibility_le_quarter (α : ℝ) : staticCompressibility α ≤ 1 / 4 := by
  simp only [staticCompressibility_def]; nlinarith [sq_nonneg (α - 1 / 2)]

namespace GradientExclusionProcess

/-- Bulk diffusion coefficient $D_j(\alpha) = \mathbb{E}_{\nu_\alpha}[c_{0, e_j}]$. -/
def diffusionCoeff {d : ℕ} (M : GradientExclusionProcess d) (j : Fin d) (α : ℝ) : ℝ :=
  bernoulliExpectation (M.rate j) α

theorem diffusionCoeff_def {d : ℕ} (M : GradientExclusionProcess d) (j : Fin d) (α : ℝ) :
    M.diffusionCoeff j α = bernoulliExpectation (M.rate j) α := rfl

theorem diffusionCoeff_ge_rateLower {d : ℕ} (M : GradientExclusionProcess d) (j : Fin d)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : M.rateLower ≤ M.diffusionCoeff j α := by
  rw [diffusionCoeff_def, bernoulliExpectation_def]
  calc M.rateLower = ∑ σ : (M.rate j).support → Bool,
        bernoulliBoxWeight (M.rate j).support α σ * M.rateLower := by
        rw [← Finset.sum_mul, sum_bernoulliBoxWeight, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun σ _ ↦
        mul_le_mul_of_nonneg_left (M.rate_ge j _) (bernoulliBoxWeight_nonneg _ hα σ)

theorem contDiff_diffusionCoeff {d : ℕ} (M : GradientExclusionProcess d) (j : Fin d) :
    ContDiff ℝ ∞ (M.diffusionCoeff j) := contDiff_bernoulliExpectation (M.rate j)

private theorem hasDerivAt_boolSiteBernoulliWeight (b : Bool) (α : ℝ) :
    HasDerivAt (fun t ↦ boolSiteBernoulliWeight t b) (if b then 1 else -1) α := by
  cases b
  · simpa [boolSiteBernoulliWeight] using
      (hasDerivAt_const α (1 : ℝ)).fun_sub (hasDerivAt_id' α)
  · simpa [boolSiteBernoulliWeight] using hasDerivAt_id' α

private theorem hasDerivAt_finset_prod_weight {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b : ι → Bool) (α : ℝ) :
    HasDerivAt (fun t ↦ ∏ z ∈ s, boolSiteBernoulliWeight t (b z))
      (∑ z ∈ s, (if b z then (1 : ℝ) else -1) *
        ∏ w ∈ s.erase z, boolSiteBernoulliWeight α (b w)) α := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const α (1 : ℝ)
  | @insert a s ha ih =>
    have hprod := (hasDerivAt_boolSiteBernoulliWeight (b a) α).fun_mul ih
    have hfun : (fun t ↦ ∏ z ∈ insert a s, boolSiteBernoulliWeight t (b z)) =
        fun t ↦ boolSiteBernoulliWeight t (b a) * ∏ z ∈ s, boolSiteBernoulliWeight t (b z) :=
      funext fun t ↦ Finset.prod_insert ha
    rw [hfun]; convert hprod using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hza : z ≠ a := fun h ↦ ha (h ▸ hz)
    have ha' : a ∉ s.erase z := fun hm ↦ ha (Finset.mem_of_mem_erase hm)
    rw [Finset.erase_insert_of_ne hza.symm, Finset.prod_insert ha']; ring

private theorem staticCompressibility_mul_deriv_bernoulliExpectation {d : ℕ}
    (h : CylinderFun d) (α : ℝ) :
    staticCompressibility α * deriv (bernoulliExpectation h) α =
      ∑ z ∈ h.support,
        bernoulliExpectation (h * (CylinderFun.occAt z - CylinderFun.const α)) α := by
  have hderiv : HasDerivAt (bernoulliExpectation h)
      (∑ σ : h.support → Bool,
        (∑ z : h.support, (if σ z then (1 : ℝ) else -1) *
          ∏ w ∈ Finset.univ.erase z, boolSiteBernoulliWeight α (σ w)) *
        h (extendBoxConfig h.support σ)) α :=
    HasDerivAt.fun_sum fun σ _ ↦ (hasDerivAt_finset_prod_weight Finset.univ σ α).mul_const _
  rw [hderiv.deriv, Finset.mul_sum]
  have hterm : ∀ σ : h.support → Bool,
      staticCompressibility α * ((∑ z : h.support, (if σ z then (1 : ℝ) else -1) *
          ∏ w ∈ Finset.univ.erase z, boolSiteBernoulliWeight α (σ w)) *
        h (extendBoxConfig h.support σ)) =
      ∑ z : h.support, bernoulliBoxWeight h.support α σ *
        (h (extendBoxConfig h.support σ) * (occ (σ z) - α)) := fun σ ↦ by
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hsite : staticCompressibility α * (if σ z then (1 : ℝ) else -1) =
        boolSiteBernoulliWeight α (σ z) * (occ (σ z) - α) := by
      cases σ z
      · simp [staticCompressibility_def, boolSiteBernoulliWeight, occ]; ring
      · simp [staticCompressibility_def, boolSiteBernoulliWeight, occ]
    have hprod : boolSiteBernoulliWeight α (σ z) *
        ∏ w ∈ Finset.univ.erase z, boolSiteBernoulliWeight α (σ w) =
        bernoulliBoxWeight h.support α σ := by
      simpa [bernoulliBoxWeight_def] using
        Finset.mul_prod_erase (s := (Finset.univ : Finset h.support))
          (f := fun w ↦ boolSiteBernoulliWeight α (σ w)) (Finset.mem_univ z)
    calc staticCompressibility α * ((if σ z then (1 : ℝ) else -1) *
            ∏ w ∈ Finset.univ.erase z, boolSiteBernoulliWeight α (σ w)) *
            h (extendBoxConfig h.support σ)
        = (boolSiteBernoulliWeight α (σ z) *
            ∏ w ∈ Finset.univ.erase z, boolSiteBernoulliWeight α (σ w)) *
            (h (extendBoxConfig h.support σ) * (occ (σ z) - α)) := by
          rw [← mul_assoc, hsite]; ring
      _ = _ := by rw [hprod]
  simp_rw [hterm]
  rw [Finset.sum_comm, ← Finset.sum_coe_sort h.support]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hsub : (h * (CylinderFun.occAt z.1 - CylinderFun.const α)).support ⊆ h.support := by
    intro w hw; simp only [CylinderFun.mul_support, CylinderFun.sub_support,
      CylinderFun.occAt_support, CylinderFun.const_support, Finset.union_empty, Finset.mem_union,
      Finset.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hw
    · exact z.2
  rw [bernoulliExpectation_eq_sum_of_subset _ hsub]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp

private theorem bernoulliExpectation_cov_eq_zero_of_not_mem {d : ℕ} (h : CylinderFun d)
    {z : LatticeSite d} (hz : z ∉ h.support) (α : ℝ) :
    bernoulliExpectation (h * (CylinderFun.occAt z - CylinderFun.const α)) α = 0 := by
  have hdisj : Disjoint h.support (CylinderFun.occAt z - CylinderFun.const α).support := by
    simp [Finset.disjoint_singleton_right, hz]
  rw [bernoulliExpectation_prod_disjoint hdisj, bernoulliExpectation_sub,
    bernoulliExpectation_occAt, bernoulliExpectation_const, sub_self, mul_zero]

private theorem mul_deriv_bernoulliExpectation_gradPotential {d : ℕ}
    (M : GradientExclusionProcess d) (j : Fin d) (α : ℝ) :
    staticCompressibility α * deriv (bernoulliExpectation (M.gradPotential j)) α =
      staticCompressibility α * M.diffusionCoeff j α := by
  set ej : LatticeSite d := latticeUnit d j
  set h : CylinderFun d := M.gradPotential j
  set S : Finset (LatticeSite d) := {0, ej} ∪ h.support ∪ (h.shift ej).support
  have hS_h : h.support ⊆ S :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hS_hs : (h.shift ej).support ⊆ S := Finset.subset_union_right
  have hej_ne : ej ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : LatticeSite d ↦ f j) h0; simp [ej] at this
  have hsum_rhs : ∑ z ∈ S, (z j : ℝ) *
      bernoulliExpectation ((h.shift ej - h) * (CylinderFun.occAt z - CylinderFun.const α)) α =
      staticCompressibility α * deriv (bernoulliExpectation h) α := by
    have hsplit : ∀ z ∈ S, (z j : ℝ) *
        bernoulliExpectation ((h.shift ej - h) * (CylinderFun.occAt z - CylinderFun.const α)) α =
        (z j : ℝ) * bernoulliExpectation (h.shift ej * (CylinderFun.occAt z -
          CylinderFun.const α)) α
        - (z j : ℝ) * bernoulliExpectation (h * (CylinderFun.occAt z - CylinderFun.const α)) α :=
      fun z _ ↦ by
        have heq : ∀ η : LatticeConfig d,
            (((h.shift ej - h) * (CylinderFun.occAt z - CylinderFun.const α) : CylinderFun d)) η =
            ((h.shift ej * (CylinderFun.occAt z - CylinderFun.const α) -
              h * (CylinderFun.occAt z - CylinderFun.const α) : CylinderFun d)) η :=
          fun η ↦ by simp; ring
        rw [bernoulliExpectation_congr heq, bernoulliExpectation_sub]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ z ∈ S, (z j : ℝ) *
        bernoulliExpectation (h.shift ej * (CylinderFun.occAt z - CylinderFun.const α)) α =
        ∑ z ∈ (h.shift ej).support, (z j : ℝ) *
          bernoulliExpectation (h.shift ej * (CylinderFun.occAt z - CylinderFun.const α)) α :=
      (Finset.sum_subset hS_hs fun z _ hz ↦ by
        rw [bernoulliExpectation_cov_eq_zero_of_not_mem (h.shift ej) hz α, mul_zero]).symm
    have h2 : ∑ z ∈ S, (z j : ℝ) *
        bernoulliExpectation (h * (CylinderFun.occAt z - CylinderFun.const α)) α =
        ∑ z ∈ h.support, (z j : ℝ) *
          bernoulliExpectation (h * (CylinderFun.occAt z - CylinderFun.const α)) α :=
      (Finset.sum_subset hS_h fun z _ hz ↦ by
        rw [bernoulliExpectation_cov_eq_zero_of_not_mem h hz α, mul_zero]).symm
    rw [h1, h2, CylinderFun.shift_support, Finset.sum_image (fun a _ b _ hab ↦ add_left_cancel hab)]
    have hshift_cov : ∀ w ∈ h.support, ((ej + w) j : ℝ) *
          bernoulliExpectation (h.shift ej * (CylinderFun.occAt (ej + w) - CylinderFun.const α)) α =
        ((w j : ℝ) + 1) *
          bernoulliExpectation (h * (CylinderFun.occAt w - CylinderFun.const α)) α := fun w _ ↦ by
      have hcoord : ((ej + w) j : ℝ) = (w j : ℝ) + 1 := by simp [ej]; ring
      have heq : ∀ η : LatticeConfig d,
          ((h.shift ej * (CylinderFun.occAt (ej + w) - CylinderFun.const α) : CylinderFun d)) η =
          (((h * (CylinderFun.occAt w - CylinderFun.const α)).shift ej : CylinderFun d)) η :=
        fun η ↦ by simp
      rw [hcoord, bernoulliExpectation_congr heq, bernoulliExpectation_shift]
    rw [Finset.sum_congr rfl hshift_cov, ← Finset.sum_sub_distrib,
      staticCompressibility_mul_deriv_bernoulliExpectation]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  let r' : CylinderFun d :=
    ⟨M.rate j, ((M.rate j).support.erase 0).erase ej, fun η ξ heq ↦ by
      let ξ' : LatticeConfig d := fun z ↦ if z = 0 ∨ z = ej then η z else ξ z
      have h1 : M.rate j η = M.rate j ξ' := (M.rate j).depends_only _ _ fun z hz ↦ by
        by_cases h0 : z = 0
        · simp [ξ', h0]
        · by_cases h1 : z = ej
          · simp [ξ', h1]
          · simp [ξ', h0, h1, heq z (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hz⟩⟩)]
      exact h1.trans (M.rate_indep_origin j ξ' ξ fun z hz0 hzej ↦ by simp [ξ', hz0, ej, hzej])⟩
  have hr'_zero : (0 : LatticeSite d) ∉ r'.support := fun hm ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl
  have hr'_ej : ej ∉ r'.support := fun hm ↦ (Finset.mem_erase.mp hm).1 rfl
  have hsum_lhs : ∑ z ∈ S, (z j : ℝ) *
      bernoulliExpectation ((h.shift ej - h) * (CylinderFun.occAt z - CylinderFun.const α)) α =
      staticCompressibility α * M.diffusionCoeff j α := by
    have hgrad : ∀ z ∈ S,
        bernoulliExpectation ((h.shift ej - h) * (CylinderFun.occAt z - CylinderFun.const α)) α =
        bernoulliExpectation (r' * (CylinderFun.occAt ej - CylinderFun.occAt 0) *
          (CylinderFun.occAt z - CylinderFun.const α)) α := fun z _ ↦
      bernoulliExpectation_congr (fun η ↦ by simp [h, r', ← M.gradient_cond j η, ej]) α
    rw [Finset.sum_congr rfl fun z hz ↦ by rw [hgrad z hz], Finset.sum_eq_single ej]
    · have hcoord : (ej j : ℝ) = 1 := by simp [ej]
      rw [hcoord, one_mul]
      have hassoc : ∀ η : LatticeConfig d,
          ((r' * (CylinderFun.occAt ej - CylinderFun.occAt 0) *
            (CylinderFun.occAt ej - CylinderFun.const α) : CylinderFun d)) η =
          ((r' * ((CylinderFun.occAt ej - CylinderFun.occAt 0) *
            (CylinderFun.occAt ej - CylinderFun.const α)) : CylinderFun d)) η :=
        fun η ↦ by simp; ring
      have hdisj : Disjoint r'.support ((CylinderFun.occAt ej - CylinderFun.occAt 0) *
            (CylinderFun.occAt ej - CylinderFun.const α)).support := by
        rw [Finset.disjoint_left]; intro z hz hm
        simp only [CylinderFun.mul_support, CylinderFun.sub_support, CylinderFun.occAt_support,
          CylinderFun.const_support, Finset.union_empty, Finset.mem_union,
          Finset.mem_singleton] at hm
        rcases hm with (rfl | rfl) | rfl
        · exact hr'_ej hz
        · exact hr'_zero hz
        · exact hr'_ej hz
      rw [bernoulliExpectation_congr hassoc, bernoulliExpectation_prod_disjoint hdisj]
      have hpart : bernoulliExpectation ((CylinderFun.occAt ej - CylinderFun.occAt 0) *
            (CylinderFun.occAt ej - CylinderFun.const α)) α = staticCompressibility α := by
        have hexp : ∀ η : LatticeConfig d,
            (((CylinderFun.occAt ej - CylinderFun.occAt 0) *
              (CylinderFun.occAt ej - CylinderFun.const α) : CylinderFun d)) η =
            (((1 - α) • CylinderFun.occAt ej -
              CylinderFun.occAt 0 * (CylinderFun.occAt ej - CylinderFun.const α) :
                CylinderFun d)) η := fun η ↦ by
          simp only [CylinderFun.mul_apply, CylinderFun.sub_apply, CylinderFun.occAt_apply,
            CylinderFun.const_apply, CylinderFun.smul_apply]; nlinarith [occ_sq (η ej)]
        have hdisj0 : Disjoint (CylinderFun.occAt (d := d) 0).support
            (CylinderFun.occAt ej - CylinderFun.const α).support := by
          simp [Finset.disjoint_singleton_left, hej_ne.symm]
        rw [bernoulliExpectation_congr hexp, bernoulliExpectation_sub, bernoulliExpectation_smul,
          bernoulliExpectation_occAt, bernoulliExpectation_prod_disjoint hdisj0,
          bernoulliExpectation_sub, bernoulliExpectation_occAt, bernoulliExpectation_const]
        simp [staticCompressibility_def]; ring
      have hr'eq : bernoulliExpectation r' α = bernoulliExpectation (M.rate j) α :=
        bernoulliExpectation_congr (h₁ := r') (h₂ := M.rate j) (fun _ ↦ rfl) α
      rw [hpart, hr'eq, mul_comm, diffusionCoeff_def]
    · intro z _ hzej
      by_cases hz0 : z = 0
      · subst hz0; simp
      · have hcomm : ∀ η : LatticeConfig d,
            ((r' * (CylinderFun.occAt ej - CylinderFun.occAt 0) *
              (CylinderFun.occAt z - CylinderFun.const α) : CylinderFun d)) η =
            (((r' * (CylinderFun.occAt z - CylinderFun.const α)) *
              (CylinderFun.occAt ej - CylinderFun.occAt 0) : CylinderFun d)) η :=
          fun η ↦ by simp; ring
        have hdisj : Disjoint (r' * (CylinderFun.occAt z - CylinderFun.const α)).support
            (CylinderFun.occAt ej - CylinderFun.occAt 0).support := by
          rw [Finset.disjoint_right]; intro w hw hm
          simp only [CylinderFun.sub_support, CylinderFun.occAt_support,
            Finset.mem_union, Finset.mem_singleton] at hw
          simp only [CylinderFun.mul_support, CylinderFun.sub_support, CylinderFun.occAt_support,
            CylinderFun.const_support, Finset.union_empty, Finset.mem_union,
            Finset.mem_singleton] at hm
          rcases hw with rfl | rfl
          · rcases hm with hm | hm
            · exact hr'_ej hm
            · exact hzej hm.symm
          · rcases hm with hm | hm
            · exact hr'_zero hm
            · exact hz0 hm.symm
        rw [bernoulliExpectation_congr hcomm, bernoulliExpectation_prod_disjoint hdisj,
          bernoulliExpectation_sub, bernoulliExpectation_occAt, bernoulliExpectation_occAt,
          sub_self, mul_zero, mul_zero]
    · exact fun hne ↦ absurd (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self ej)))) hne
  exact hsum_rhs.symm.trans hsum_lhs

/-- **Gradient-diffusion identity**: for every gradient speed-change exclusion model,
$\frac{d}{d\alpha} \mathbb{E}_{\nu_\alpha}[h_j] = D_j(\alpha)$ for all $\alpha \in \mathbb{R}$. -/
theorem deriv_bernoulliExpectation_gradPotential {d : ℕ}
    (M : GradientExclusionProcess d) (j : Fin d) (α : ℝ) :
    deriv (bernoulliExpectation (M.gradPotential j)) α = M.diffusionCoeff j α := by
  have hne : ∀ t : ℝ, t ≠ 0 → t ≠ 1 →
      deriv (bernoulliExpectation (M.gradPotential j)) t = M.diffusionCoeff j t := fun t h0 h1 ↦
    mul_left_cancel₀ (by simp [staticCompressibility_def, h0, sub_ne_zero.mpr (Ne.symm h1)])
      (M.mul_deriv_bernoulliExpectation_gradPotential j t)
  rcases bernoulliExpectation_isPolynomial (M.gradPotential j) with ⟨P, hP⟩
  have hderivP : deriv (bernoulliExpectation (M.gradPotential j)) =
      fun t ↦ P.derivative.aeval t := funext fun t ↦ by
    have hfun : bernoulliExpectation (M.gradPotential j) = fun u ↦ P.eval u :=
      funext fun u ↦ (hP u).symm
    rw [hfun, (P.hasDerivAt t).deriv]; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hcontL : Continuous (deriv (bernoulliExpectation (M.gradPotential j))) := by
    rw [hderivP]; exact (P.derivative.contDiff_aeval (n := ∞)).continuous
  have hcontR : Continuous (M.diffusionCoeff j) := (M.contDiff_diffusionCoeff j).continuous
  let seq : ℕ → ℝ := fun k ↦ α + 1 / ((k : ℝ) + 2)
  have hseq : Tendsto seq atTop (𝓝 α) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [seq] using tendsto_const_nhds.add h0
  have hev : ∀ᶠ k : ℕ in atTop,
      deriv (bernoulliExpectation (M.gradPotential j)) (seq k) = M.diffusionCoeff j (seq k) := by
    have hpos : ∀ k : ℕ, 0 < (1 : ℝ) / ((k : ℝ) + 2) := fun k ↦ by positivity
    have hne0 : ∀ᶠ k : ℕ in atTop, seq k ≠ 0 := by
      by_cases hα0 : α = 0
      · exact Filter.Eventually.of_forall fun k ↦ by
          have hk := hpos k; simp only [seq, hα0]; linarith
      · exact hseq.eventually (isOpen_ne.mem_nhds hα0)
    have hne1 : ∀ᶠ k : ℕ in atTop, seq k ≠ 1 := by
      by_cases hα1 : α = 1
      · exact Filter.Eventually.of_forall fun k ↦ by
          have hk := hpos k; simp only [seq, hα1]; linarith
      · exact hseq.eventually (isOpen_ne.mem_nhds hα1)
    filter_upwards [hne0, hne1] with k hk0 hk1; exact hne (seq k) hk0 hk1
  exact tendsto_nhds_unique ((hcontL.tendsto α).comp hseq)
    (((hcontR.tendsto α).comp hseq).congr' (hev.mono fun _ h ↦ h.symm))

/-- Bond jump rate $c_{x, x + e_j}(\eta)$ on the discrete torus $\mathbb{T}_n^d$. -/
def bondRate {d n : ℕ} (M : GradientExclusionProcess d) (j : Fin d)
    (x : DiscreteTorus d n) (η : TorusConfig d n) : ℝ :=
  M.rate j (liftTorusConfig (torusShift x η))

theorem bondRate_def {d n : ℕ} (M : GradientExclusionProcess d) (j : Fin d)
    (x : DiscreteTorus d n) (η : TorusConfig d n) :
    M.bondRate j x η = M.rate j (liftTorusConfig (torusShift x η)) := rfl

theorem bondRate_ge_rateLower {d n : ℕ} (M : GradientExclusionProcess d) (j : Fin d)
    (x : DiscreteTorus d n) (η : TorusConfig d n) : M.rateLower ≤ M.bondRate j x η :=
  M.rate_ge j _

/-- Diffusively scaled Markov generator $L_n$ on $\mathbb{T}_n^d$. -/
def exclusionGenerator {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) [NeZero n]
    (f : TorusConfig d n → ℝ) (η : TorusConfig d n) : ℝ :=
  (n : ℝ) ^ 2 * ∑ x : DiscreteTorus d n, ∑ j : Fin d,
    M.bondRate j x η * (f (siteSwap x (x + torusUnit d n j) η) - f η)

theorem exclusionGenerator_def {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) [NeZero n]
    (f : TorusConfig d n → ℝ) (η : TorusConfig d n) :
    M.exclusionGenerator n f η = (n : ℝ) ^ 2 * ∑ x : DiscreteTorus d n, ∑ j : Fin d,
      M.bondRate j x η * (f (siteSwap x (x + torusUnit d n j) η) - f η) := rfl

@[simp] theorem exclusionGenerator_const_zero {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ)
    [NeZero n] (c : ℝ) : M.exclusionGenerator n (fun _ ↦ c) = 0 := by
  funext η; simp [exclusionGenerator_def]

theorem exclusionGenerator_add {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) [NeZero n]
    (f g : TorusConfig d n → ℝ) :
    M.exclusionGenerator n (f + g) = M.exclusionGenerator n f + M.exclusionGenerator n g := by
  funext η; simp only [exclusionGenerator_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem exclusionGenerator_smul {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) [NeZero n]
    (c : ℝ) (f : TorusConfig d n → ℝ) :
    M.exclusionGenerator n (c • f) = c • M.exclusionGenerator n f := by
  funext η; simp only [exclusionGenerator_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Transition jump rate kernel $q_n(\eta, \xi)$ of the exclusion process on $\mathbb{T}_n^d$. -/
def exclusionJumpRate {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) [NeZero n]
    (η ξ : TorusConfig d n) : ℝ :=
  (n : ℝ) ^ 2 * ∑ x : DiscreteTorus d n, ∑ j : Fin d,
    if siteSwap x (x + torusUnit d n j) η = ξ then M.bondRate j x η else 0

theorem exclusionJumpRate_def {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) [NeZero n]
    (η ξ : TorusConfig d n) :
    M.exclusionJumpRate n η ξ = (n : ℝ) ^ 2 * ∑ x : DiscreteTorus d n, ∑ j : Fin d,
      if siteSwap x (x + torusUnit d n j) η = ξ then M.bondRate j x η else 0 := rfl

theorem hasNonnegOffDiag_exclusionJumpRate {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ)
    [NeZero n] : HasNonnegOffDiag (M.exclusionJumpRate n) := by
  rw [hasNonnegOffDiag_iff]; intro η ξ _; rw [exclusionJumpRate_def]
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs
  · exact le_trans M.rateLower_pos.le (M.bondRate_ge_rateLower j x η)
  · exact le_rfl

theorem jumpGenerator_exclusionJumpRate {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ)
    [NeZero n] (f : TorusConfig d n → ℝ) :
    jumpGenerator (M.exclusionJumpRate n) f = M.exclusionGenerator n f := by
  funext η; rw [jumpGenerator_apply, exclusionGenerator_def]
  simp only [exclusionJumpRate_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Finite-state Markov rate matrix $Q_n$ on `TorusConfig d n`. -/
noncomputable def exclusionRateMatrix {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) [NeZero n] :
    Matrix (TorusConfig d n) (TorusConfig d n) ℝ := jumpRateMatrix (M.exclusionJumpRate n)

theorem exclusionRateMatrix_def {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) [NeZero n] :
    M.exclusionRateMatrix n = jumpRateMatrix (M.exclusionJumpRate n) := rfl

theorem exclusionRateMatrix_mulVec {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) [NeZero n]
    (f : TorusConfig d n → ℝ) : (M.exclusionRateMatrix n) *ᵥ f = M.exclusionGenerator n f := by
  rw [exclusionRateMatrix_def, jumpRateMatrix_mulVec, jumpGenerator_exclusionJumpRate]

theorem isMarkovGenerator_exclusionRateMatrix {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ)
    [NeZero n] : (M.exclusionRateMatrix n).IsMarkovGenerator := by
  rw [exclusionRateMatrix_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  exact M.hasNonnegOffDiag_exclusionJumpRate n

end GradientExclusionProcess

/-- Homogeneous Bernoulli product weight $\nu_\alpha(\eta)$ on $\mathbb{T}_n^d$. -/
def torusBernoulliWeight {d n : ℕ} [NeZero n] (α : ℝ) (η : TorusConfig d n) : ℝ :=
  ∏ x : DiscreteTorus d n, boolSiteBernoulliWeight α (η x)

theorem torusBernoulliWeight_def {d n : ℕ} [NeZero n] (α : ℝ) (η : TorusConfig d n) :
    torusBernoulliWeight α η = ∏ x : DiscreteTorus d n, boolSiteBernoulliWeight α (η x) := rfl

theorem torusBernoulliWeight_siteSwap {d n : ℕ} [NeZero n] (α : ℝ)
    (x y : DiscreteTorus d n) (η : TorusConfig d n) :
    torusBernoulliWeight α (siteSwap x y η) = torusBernoulliWeight α η := by
  rw [torusBernoulliWeight_def, torusBernoulliWeight_def, siteSwap_eq_comp_swap]
  exact Fintype.prod_equiv (Equiv.swap x y) _ _ (fun _ ↦ rfl)

namespace GradientExclusionProcess

/-- A torus side length `n` is valid for `M` if `0 < n` and no support site of `M.rate j`
outside `{0, e_j}` aliases onto `0` or `e_j` modulo `n`. -/
def ValidTorusSize {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) : Prop :=
  0 < n ∧ ∀ (j : Fin d), ∀ z ∈ (M.rate j).support,
    z ≠ 0 → z ≠ latticeUnit d j →
      wrapTorusSite (n := n) z ≠ 0 ∧ wrapTorusSite (n := n) z ≠ torusUnit d n j

theorem validTorusSize_def {d : ℕ} (M : GradientExclusionProcess d) (n : ℕ) :
    M.ValidTorusSize n = (0 < n ∧ ∀ (j : Fin d), ∀ z ∈ (M.rate j).support,
      z ≠ 0 → z ≠ latticeUnit d j →
        wrapTorusSite (n := n) z ≠ 0 ∧ wrapTorusSite (n := n) z ≠ torusUnit d n j) := rfl

theorem bondRate_siteSwap {d n : ℕ} {M : GradientExclusionProcess d} (hn : M.ValidTorusSize n)
    (j : Fin d) (x : DiscreteTorus d n) (η : TorusConfig d n) :
    M.bondRate j x (siteSwap x (x + torusUnit d n j) η) = M.bondRate j x η := by
  rw [bondRate_def, bondRate_def]
  let η₁ : LatticeConfig d := liftTorusConfig (torusShift x (siteSwap x (x + torusUnit d n j) η))
  let η₂ : LatticeConfig d := liftTorusConfig (torusShift x η)
  let η₁' : LatticeConfig d := fun z ↦ if z = 0 ∨ z = latticeUnit d j then η₂ z else η₁ z
  have h1 : M.rate j η₁ = M.rate j η₁' :=
    M.rate_indep_origin j η₁ η₁' fun z hz0 hzej ↦ by simp [η₁', hz0, hzej]
  have h2 : M.rate j η₁' = M.rate j η₂ := (M.rate j).depends_only _ _ fun z hz ↦ by
    by_cases h0 : z = 0
    · simp [η₁', h0]
    · by_cases hej : z = latticeUnit d j
      · simp [η₁', hej]
      · rcases hn.2 j z hz h0 hej with ⟨hw0, hwej⟩
        have hx0 : x + wrapTorusSite (n := n) z ≠ x := fun heq ↦ hw0 (add_eq_left.mp heq)
        have hxej : x + wrapTorusSite (n := n) z ≠ x + torusUnit d n j := fun heq ↦
          hwej (add_left_cancel heq)
        simp [η₁', η₁, η₂, h0, hej, siteSwap_apply_of_ne hx0 hxej]
  exact h1.trans h2

/-- Detailed balance of `M.exclusionJumpRate n` with respect to `torusBernoulliWeight α`. -/
theorem exclusionJumpRate_detailedBalance {d n : ℕ} [NeZero n] {M : GradientExclusionProcess d}
    (hn : M.ValidTorusSize n) (α : ℝ) (η ξ : TorusConfig d n) :
    torusBernoulliWeight α η * M.exclusionJumpRate n η ξ =
      torusBernoulliWeight α ξ * M.exclusionJumpRate n ξ η := by
  simp only [exclusionJumpRate_def]
  have hL : torusBernoulliWeight α η * ((n : ℝ) ^ 2 * ∑ x : DiscreteTorus d n, ∑ j : Fin d,
      if siteSwap x (x + torusUnit d n j) η = ξ then M.bondRate j x η else 0) =
      (n : ℝ) ^ 2 * ∑ x : DiscreteTorus d n, ∑ j : Fin d,
        if siteSwap x (x + torusUnit d n j) η = ξ then
          torusBernoulliWeight α η * M.bondRate j x η else 0 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hR : torusBernoulliWeight α ξ * ((n : ℝ) ^ 2 * ∑ x : DiscreteTorus d n, ∑ j : Fin d,
      if siteSwap x (x + torusUnit d n j) ξ = η then M.bondRate j x ξ else 0) =
      (n : ℝ) ^ 2 * ∑ x : DiscreteTorus d n, ∑ j : Fin d,
        if siteSwap x (x + torusUnit d n j) ξ = η then
          torusBernoulliWeight α ξ * M.bondRate j x ξ else 0 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hL, hR]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hswap : siteSwap x (x + torusUnit d n j) η = ξ
  · have hswap' : siteSwap x (x + torusUnit d n j) ξ = η := by rw [← hswap, siteSwap_involutive]
    simp only [hswap, hswap', ↓reduceIte]
    rw [← hswap, torusBernoulliWeight_siteSwap, M.bondRate_siteSwap hn j x η]
  · have hswap' : siteSwap x (x + torusUnit d n j) ξ ≠ η := fun h ↦
      hswap (by rw [← h, siteSwap_involutive])
    simp [hswap, hswap']

/-- Dirichlet form identity for `M.exclusionGenerator n` under Bernoulli product weights. -/
theorem exclusionGenerator_dirichletForm {d n : ℕ} [NeZero n] {M : GradientExclusionProcess d}
    (hn : M.ValidTorusSize n) (α : ℝ) (f g : TorusConfig d n → ℝ) :
    ∑ η : TorusConfig d n, torusBernoulliWeight α η * f η * M.exclusionGenerator n g η =
      -((n : ℝ) ^ 2 / 2) * ∑ η : TorusConfig d n, ∑ x : DiscreteTorus d n, ∑ j : Fin d,
        torusBernoulliWeight α η * M.bondRate j x η *
          (f (siteSwap x (x + torusUnit d n j) η) - f η) *
          (g (siteSwap x (x + torusUnit d n j) η) - g η) := by
  let S : DiscreteTorus d n → Fin d → TorusConfig d n → TorusConfig d n :=
    fun x j η ↦ siteSwap x (x + torusUnit d n j) η
  have hterm : ∀ (x : DiscreteTorus d n) (j : Fin d),
      ∑ η, torusBernoulliWeight α η * M.bondRate j x η * f η * (g (S x j η) - g η) =
      -(1 / 2 : ℝ) * ∑ η, torusBernoulliWeight α η * M.bondRate j x η *
        (f (S x j η) - f η) * (g (S x j η) - g η) := fun x j ↦ by
    let sw : TorusConfig d n ≃ TorusConfig d n :=
      Equiv.ofBijective (S x j) (siteSwap_bijective _ _)
    have hre : ∑ η, torusBernoulliWeight α η * M.bondRate j x η * f η * (g (S x j η) - g η) =
        ∑ η, torusBernoulliWeight α η * M.bondRate j x η * f (S x j η) * (g η - g (S x j η)) := by
      refine (Fintype.sum_equiv sw _ _ fun η ↦ ?_).symm
      have hsw : sw η = S x j η := rfl
      rw [hsw]; simp only [S, torusBernoulliWeight_siteSwap, M.bondRate_siteSwap hn,
        siteSwap_involutive]
    have hsum : (∑ η, torusBernoulliWeight α η * M.bondRate j x η * f η * (g (S x j η) - g η)) +
        (∑ η, torusBernoulliWeight α η * M.bondRate j x η * f (S x j η) * (g η - g (S x j η))) =
        -(∑ η, torusBernoulliWeight α η * M.bondRate j x η *
          (f (S x j η) - f η) * (g (S x j η) - g η)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun η _ ↦ by ring
    linarith
  have hL : ∑ η, torusBernoulliWeight α η * f η * M.exclusionGenerator n g η =
      (n : ℝ) ^ 2 * ∑ x, ∑ j, ∑ η,
        torusBernoulliWeight α η * M.bondRate j x η * f η * (g (S x j η) - g η) := by
    simp only [exclusionGenerator_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun η _ ↦ by simp only [S]; ring
  have hR : ∑ η, ∑ x, ∑ j, torusBernoulliWeight α η * M.bondRate j x η *
        (f (S x j η) - f η) * (g (S x j η) - g η) =
      ∑ x, ∑ j, ∑ η, torusBernoulliWeight α η * M.bondRate j x η *
        (f (S x j η) - f η) * (g (S x j η) - g η) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  change _ = -((n : ℝ) ^ 2 / 2) * ∑ η, ∑ x, ∑ j, torusBernoulliWeight α η * M.bondRate j x η *
      (f (S x j η) - f η) * (g (S x j η) - g η)
  rw [hL, hR]; simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Symmetry (reversibility) of `M.exclusionGenerator n` under Bernoulli product weights. -/
theorem exclusionGenerator_symmetric_bernoulli {d n : ℕ} [NeZero n]
    {M : GradientExclusionProcess d} (hn : M.ValidTorusSize n) (α : ℝ)
    (f g : TorusConfig d n → ℝ) :
    ∑ η : TorusConfig d n, torusBernoulliWeight α η * f η * M.exclusionGenerator n g η =
      ∑ η : TorusConfig d n, torusBernoulliWeight α η * M.exclusionGenerator n f η * g η := by
  have hsym : ∑ η, torusBernoulliWeight α η * M.exclusionGenerator n f η * g η =
      ∑ η, torusBernoulliWeight α η * g η * M.exclusionGenerator n f η :=
    Finset.sum_congr rfl fun η _ ↦ by ring
  rw [hsym, M.exclusionGenerator_dirichletForm hn α f g,
    M.exclusionGenerator_dirichletForm hn α g f]
  congr 1; exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

end GradientExclusionProcess

/-! ### 4. Compiled 0-axiom positive and negative witnesses -/

/-- The symmetric simple exclusion process (SSEP) with unit jump rates $c_{0,e_j} \equiv 1$
and gradient potentials $h_j(\eta) = \eta_0$. -/
def ssepProcess (d : ℕ) : GradientExclusionProcess d where
  rate := fun _ ↦ 1
  rateLower := 1
  rateLower_pos := zero_lt_one
  rate_ge := fun _ _ ↦ le_rfl
  rate_indep_origin := fun _ _ _ _ ↦ rfl
  gradPotential := fun _ ↦ CylinderFun.occAt 0
  gradient_cond := fun j η ↦ by simp

theorem ssepProcess_def (d : ℕ) :
    ssepProcess d =
      { rate := fun _ ↦ 1
        rateLower := 1
        rateLower_pos := zero_lt_one
        rate_ge := fun _ _ ↦ le_rfl
        rate_indep_origin := fun _ _ _ _ ↦ rfl
        gradPotential := fun _ ↦ CylinderFun.occAt 0
        gradient_cond := fun j η ↦ by simp } := rfl

@[simp] theorem ssepProcess_rate (d : ℕ) (j : Fin d) : (ssepProcess d).rate j = 1 := rfl

@[simp] theorem ssepProcess_rateLower (d : ℕ) : (ssepProcess d).rateLower = 1 := rfl

@[simp] theorem ssepProcess_gradPotential (d : ℕ) (j : Fin d) :
    (ssepProcess d).gradPotential j = CylinderFun.occAt 0 := rfl

theorem ssepProcess_validTorusSize (d n : ℕ) (hn : 0 < n) : (ssepProcess d).ValidTorusSize n :=
  ⟨hn, fun _ _ hz ↦ absurd hz (Finset.notMem_empty _)⟩

@[simp] theorem ssepProcess_diffusionCoeff (d : ℕ) (j : Fin d) (α : ℝ) :
    (ssepProcess d).diffusionCoeff j α = 1 := bernoulliExpectation_const (d := d) 1 α

private theorem neg_unit_ne_zero {d : ℕ} (hd : 0 < d) : -(latticeUnit d ⟨0, hd⟩) ≠ 0 :=
  fun h ↦ by have := congrArg (fun f : LatticeSite d ↦ f ⟨0, hd⟩) h; simp at this

private theorem neg_unit_ne_unit {d : ℕ} (hd : 0 < d) :
    -(latticeUnit d ⟨0, hd⟩) ≠ latticeUnit d ⟨0, hd⟩ :=
  fun h ↦ by have := congrArg (fun f : LatticeSite d ↦ f ⟨0, hd⟩) h; simp at this

private theorem two_unit_ne_zero {d : ℕ} (hd : 0 < d) :
    latticeUnit d ⟨0, hd⟩ + latticeUnit d ⟨0, hd⟩ ≠ 0 :=
  fun h ↦ by have := congrArg (fun f : LatticeSite d ↦ f ⟨0, hd⟩) h; simp at this

private theorem two_unit_ne_unit {d : ℕ} (hd : 0 < d) :
    latticeUnit d ⟨0, hd⟩ + latticeUnit d ⟨0, hd⟩ ≠ latticeUnit d ⟨0, hd⟩ :=
  fun h ↦ by have := congrArg (fun f : LatticeSite d ↦ f ⟨0, hd⟩) h; simp at this

/-- Nonlinear speed-change gradient exclusion process with
$c_{0, e_1}(\eta) = a + \eta_{-e_1} + \eta_{2e_1}$ ($a > 0$),
$h_1(\eta) = a\eta_0 - \eta_{-e_1}\eta_{e_1} + \eta_{-e_1}\eta_0 + \eta_0\eta_{e_1}$,
and unit rates $c_{0,e_j} \equiv 1$ for $j \ne 1$. -/
def speedChange1DProcess (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a) :
    GradientExclusionProcess d where
  rate j := if j = ⟨0, hd⟩ then
      CylinderFun.const a + CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) +
        CylinderFun.occAt (latticeUnit d ⟨0, hd⟩ + latticeUnit d ⟨0, hd⟩)
    else 1
  rateLower := min a 1
  rateLower_pos := lt_min ha zero_lt_one
  rate_ge j η := by
    by_cases hj : j = ⟨0, hd⟩
    · simp only [hj, ↓reduceIte, CylinderFun.add_apply, CylinderFun.const_apply,
        CylinderFun.occAt_apply]
      linarith [min_le_left a 1, occ_nonneg (η (-(latticeUnit d ⟨0, hd⟩))),
        occ_nonneg (η (latticeUnit d ⟨0, hd⟩ + latticeUnit d ⟨0, hd⟩))]
    · simp only [hj, ↓reduceIte, CylinderFun.one_apply]; exact min_le_right a 1
  rate_indep_origin j η ξ heq := by
    by_cases hj : j = ⟨0, hd⟩
    · subst hj
      simp only [↓reduceIte, CylinderFun.add_apply, CylinderFun.const_apply,
        CylinderFun.occAt_apply]
      rw [heq _ (neg_unit_ne_zero hd) (neg_unit_ne_unit hd),
        heq _ (two_unit_ne_zero hd) (two_unit_ne_unit hd)]
    · simp [hj]
  gradPotential j := if j = ⟨0, hd⟩ then
      a • CylinderFun.occAt 0 -
        CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) * CylinderFun.occAt (latticeUnit d ⟨0, hd⟩) +
        CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) * CylinderFun.occAt 0 +
        CylinderFun.occAt 0 * CylinderFun.occAt (latticeUnit d ⟨0, hd⟩)
    else CylinderFun.occAt 0
  gradient_cond j η := by
    by_cases hj : j = ⟨0, hd⟩
    · subst hj
      simp only [↓reduceIte, CylinderFun.add_apply, CylinderFun.sub_apply, CylinderFun.mul_apply,
        CylinderFun.smul_apply, CylinderFun.const_apply, CylinderFun.occAt_apply,
        latticeConfigShift_apply, add_zero, add_neg_cancel]
      ring
    · simp [hj]

theorem speedChange1DProcess_def (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a) :
    speedChange1DProcess d hd a ha =
      { rate := fun j ↦ if j = ⟨0, hd⟩ then
          CylinderFun.const a + CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) +
            CylinderFun.occAt (latticeUnit d ⟨0, hd⟩ + latticeUnit d ⟨0, hd⟩)
        else 1
        rateLower := min a 1
        rateLower_pos := lt_min ha zero_lt_one
        rate_ge := fun j η ↦ by
          by_cases hj : j = ⟨0, hd⟩
          · simp only [hj, ↓reduceIte, CylinderFun.add_apply, CylinderFun.const_apply,
              CylinderFun.occAt_apply]
            linarith [min_le_left a 1, occ_nonneg (η (-(latticeUnit d ⟨0, hd⟩))),
              occ_nonneg (η (latticeUnit d ⟨0, hd⟩ + latticeUnit d ⟨0, hd⟩))]
          · simp only [hj, ↓reduceIte, CylinderFun.one_apply]; exact min_le_right a 1
        rate_indep_origin := fun j η ξ heq ↦ by
          by_cases hj : j = ⟨0, hd⟩
          · subst hj
            simp only [↓reduceIte, CylinderFun.add_apply, CylinderFun.const_apply,
              CylinderFun.occAt_apply]
            rw [heq _ (neg_unit_ne_zero hd) (neg_unit_ne_unit hd),
              heq _ (two_unit_ne_zero hd) (two_unit_ne_unit hd)]
          · simp [hj]
        gradPotential := fun j ↦ if j = ⟨0, hd⟩ then
          a • CylinderFun.occAt 0 -
            CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) *
              CylinderFun.occAt (latticeUnit d ⟨0, hd⟩) +
            CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) * CylinderFun.occAt 0 +
            CylinderFun.occAt 0 * CylinderFun.occAt (latticeUnit d ⟨0, hd⟩)
        else CylinderFun.occAt 0
        gradient_cond := fun j η ↦ by
          by_cases hj : j = ⟨0, hd⟩
          · subst hj
            simp only [↓reduceIte, CylinderFun.add_apply, CylinderFun.sub_apply,
              CylinderFun.mul_apply, CylinderFun.smul_apply, CylinderFun.const_apply,
              CylinderFun.occAt_apply, latticeConfigShift_apply, add_zero, add_neg_cancel]
            ring
          · simp [hj] } := rfl

theorem speedChange1DProcess_rate (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a) (j : Fin d) :
    (speedChange1DProcess d hd a ha).rate j = if j = ⟨0, hd⟩ then
      CylinderFun.const a + CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) +
        CylinderFun.occAt (latticeUnit d ⟨0, hd⟩ + latticeUnit d ⟨0, hd⟩)
    else 1 := rfl

@[simp] theorem speedChange1DProcess_rateLower (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a) :
    (speedChange1DProcess d hd a ha).rateLower = min a 1 := rfl

theorem speedChange1DProcess_gradPotential (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a)
    (j : Fin d) :
    (speedChange1DProcess d hd a ha).gradPotential j = if j = ⟨0, hd⟩ then
      a • CylinderFun.occAt 0 -
        CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) * CylinderFun.occAt (latticeUnit d ⟨0, hd⟩) +
        CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) * CylinderFun.occAt 0 +
        CylinderFun.occAt 0 * CylinderFun.occAt (latticeUnit d ⟨0, hd⟩)
    else CylinderFun.occAt 0 := rfl

theorem speedChange1DProcess_diffusionCoeff_zero (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a)
    (α : ℝ) : (speedChange1DProcess d hd a ha).diffusionCoeff ⟨0, hd⟩ α = a + 2 * α := by
  rw [GradientExclusionProcess.diffusionCoeff_def]
  change bernoulliExpectation
    (CylinderFun.const a + CylinderFun.occAt (-(latticeUnit d ⟨0, hd⟩)) +
      CylinderFun.occAt (latticeUnit d ⟨0, hd⟩ + latticeUnit d ⟨0, hd⟩)) α = a + 2 * α
  rw [bernoulliExpectation_add, bernoulliExpectation_add, bernoulliExpectation_const,
    bernoulliExpectation_occAt, bernoulliExpectation_occAt]; ring

/-- Every torus size $n \ge 3$ is valid for `speedChange1DProcess` (no aliasing of $-e_1$ or
$2e_1$ onto $\{0, e_1\}$ modulo $n$). -/
theorem speedChange1DProcess_validTorusSize {d n : ℕ} (hd : 0 < d) (a : ℝ) (ha : 0 < a)
    (hn : 3 ≤ n) : (speedChange1DProcess d hd a ha).ValidTorusSize n := by
  refine ⟨by omega, fun j z hz _ _ ↦ ?_⟩
  by_cases hj : j = ⟨0, hd⟩
  · subst hj
    have hz' : z = -(latticeUnit d ⟨0, hd⟩) ∨
        z = latticeUnit d ⟨0, hd⟩ + latticeUnit d ⟨0, hd⟩ := by
      simpa [speedChange1DProcess] using hz
    have h1 : (1 : ZMod n) ≠ 0 := by
      intro h
      have hdv : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
      exact absurd (Nat.le_of_dvd Nat.one_pos hdv) (by omega)
    have h2 : (2 : ZMod n) ≠ 0 := by
      intro h
      have hdv : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h)
      exact absurd (Nat.le_of_dvd (by decide) hdv) (by omega)
    rcases hz' with rfl | rfl
    · constructor
      · intro h
        have h0 := congrArg (fun f : DiscreteTorus d n ↦ f ⟨0, hd⟩) h
        simp only [wrapTorusSite_apply, Pi.neg_apply, latticeUnit_apply, ↓reduceIte,
          Int.cast_neg, Int.cast_one, Pi.zero_apply, neg_eq_zero] at h0
        exact h1 h0
      · intro h
        have h0 := congrArg (fun f : DiscreteTorus d n ↦ f ⟨0, hd⟩) h
        simp only [wrapTorusSite_apply, Pi.neg_apply, latticeUnit_apply, ↓reduceIte,
          Int.cast_neg, Int.cast_one, torusUnit_apply] at h0
        exact h2 (by linear_combination -h0)
    · constructor
      · intro h
        have h0 := congrArg (fun f : DiscreteTorus d n ↦ f ⟨0, hd⟩) h
        simp only [wrapTorusSite_apply, Pi.add_apply, latticeUnit_apply, ↓reduceIte,
          Int.cast_add, Int.cast_one, Pi.zero_apply] at h0
        exact h2 (by simpa [one_add_one_eq_two] using h0)
      · intro h
        have h0 := congrArg (fun f : DiscreteTorus d n ↦ f ⟨0, hd⟩) h
        simp only [wrapTorusSite_apply, Pi.add_apply, latticeUnit_apply, ↓reduceIte,
          Int.cast_add, Int.cast_one, torusUnit_apply] at h0
        exact h1 (by linear_combination h0)
  · simp [speedChange1DProcess, hj] at hz

/-- Negative witness: no `GradientExclusionProcess` can have identically zero jump rate. -/
theorem not_exists_gradientExclusionProcess_rate_zero {d : ℕ} (hd : 0 < d) :
    ¬ ∃ M : GradientExclusionProcess d, ∀ η, M.rate ⟨0, hd⟩ η = 0 := by
  rintro ⟨M, hzero⟩
  have h1 := M.rate_ge ⟨0, hd⟩ (fun _ ↦ false); rw [hzero] at h1; linarith [M.rateLower_pos]

/-- Negative witness: in positive dimension $d \ge 1$, the indicator of the all-occupied
configuration on $\mathbb{Z}^d$ is not a cylinder function. -/
theorem not_exists_cylinderFun_allOnes {d : ℕ} (hd : 0 < d) :
    ¬ ∃ h : CylinderFun d, (∀ η : LatticeConfig d, (∀ z, η z = true) → h η = 1) ∧
      (∀ η : LatticeConfig d, (∃ z, η z = false) → h η = 0) := by
  rintro ⟨h, h1, h0⟩
  have hinf : Infinite (LatticeSite d) :=
    Infinite.of_injective (fun k : ℤ ↦ k • latticeUnit d ⟨0, hd⟩) fun k₁ k₂ hk ↦ by
      have := congrArg (fun f : LatticeSite d ↦ f ⟨0, hd⟩) hk; simpa using this
  obtain ⟨z₀, hz₀⟩ := Infinite.exists_notMem_finset h.support
  let η₁ : LatticeConfig d := fun _ ↦ true
  let η₂ : LatticeConfig d := fun z ↦ decide (z ≠ z₀)
  have heq : h η₁ = h η₂ := h.depends_only η₁ η₂ fun z hz ↦ by
    have hne : z ≠ z₀ := fun hzz ↦ hz₀ (hzz ▸ hz); simp [η₁, η₂, hne]
  linarith [h1 η₁ (fun _ ↦ rfl), h0 η₂ ⟨z₀, by simp [η₂]⟩]

end ProbabilityTheory
