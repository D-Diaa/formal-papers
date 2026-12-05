module

public import PaperLib.Probability.Control.MarkovExpectation
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.Topology.Compactness.Compact

/-!
# Feller Markov Operators and Discounted Bellman Contractions on `C_b(X, ℝ)`

This module develops Feller Markov operators between Banach spaces of bounded continuous functions
`X →ᵇ ℝ` and `Y →ᵇ ℝ`, controlled discounted Bellman optimality operators over compact nonempty
topological action spaces `A`, Banach fixed-point existence and value-iteration convergence,
Howard policy improvement, the three-way `List.TFAE` binary-action (`Bool`) marginal optimality
characterization, propagation of spatial Lipschitz moduli on pseudometric state spaces, and
infimum-normalized and reference-state relative discounted value functions.

## Main declarations

* `ProbabilityTheory.IsFellerMarkovOp`: pointwise monotone, constant-shift additive, zero-preserving
  operator `(X →ᵇ ℝ) → (Y →ᵇ ℝ)`.
* `ProbabilityTheory.deterministicFellerOp`, `ProbabilityTheory.kernelFellerOp`: canonical Feller
  Markov operators induced by continuous maps `C(Y, X)` and weakly Feller Markov kernels
  `Kernel Y X`.
* `ProbabilityTheory.supActionBCF`, `ProbabilityTheory.discountedNetRewardBCF`,
  `ProbabilityTheory.discountedQOpBCF`, `ProbabilityTheory.discountedBellmanOpBCF`: action-supremum
  functional on `X × A →ᵇ ℝ`, net reward, discounted `Q`-operator, and discounted Bellman operator
  for compact nonempty `A`.
* `ProbabilityTheory.optimalDiscountedValueBCF`, `ProbabilityTheory.optimalDiscountedQBCF`,
  `ProbabilityTheory.optimalMarginalDiscountedQ`: unique Banach fixed point `V*_{γ, μ}`, optimal
  discounted `Q`-function `Q*_{γ, μ}`, and binary (`Bool`) optimal marginal `Q`-value `v*_{γ, μ}`.
* `ProbabilityTheory.policyValue_le_optimalDiscountedValueBCF`,
  `ProbabilityTheory.policyValue_eq_optimalDiscountedValueBCF_tfae`: Howard policy improvement and
  binary marginal optimality `List.TFAE` equivalence.
* `ProbabilityTheory.lipschitzWith_discountedBellmanOpBCF_of_forall_action`,
  `ProbabilityTheory.lipschitzWith_optimalDiscountedValueBCF`: spatial Lipschitz propagation to
  `V*_{γ, μ}`.
* `ProbabilityTheory.relativeDiscountedValueInf`, `ProbabilityTheory.relativeDiscountedValueRef`:
  infimum-normalized and reference-state relative discounted value functions in `X →ᵇ ℝ`.
-/

@[expose] public section

section FellerMarkovOp

open scoped BoundedContinuousFunction NNReal

namespace ProbabilityTheory

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map $T : (X \to_b \mathbb{R}) \to (Y \to_b \mathbb{R})$ between spaces of bounded continuous
functions is a Feller Markov operator if it is pointwise monotone ($u \le v \implies T u \le T v$),
commutes with additive constants ($T(u + c \mathbf{1}_X) = T u + c \mathbf{1}_Y$), and maps $0$ to
$0$. -/
def IsFellerMarkovOp (T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)) : Prop :=
  (∀ u v : X →ᵇ ℝ, u ≤ v → T u ≤ T v) ∧
    (∀ (u : X →ᵇ ℝ) (c : ℝ),
      T (u + BoundedContinuousFunction.const X c) =
        T u + BoundedContinuousFunction.const Y c) ∧
    T 0 = 0

/-- Characterization of `IsFellerMarkovOp` by monotonicity, constant-shift additivity, and
preservation of zero. -/
@[simp, grind =]
lemma isFellerMarkovOp_iff {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} :
    IsFellerMarkovOp T ↔
      (∀ u v : X →ᵇ ℝ, u ≤ v → T u ≤ T v) ∧
        (∀ (u : X →ᵇ ℝ) (c : ℝ),
          T (u + BoundedContinuousFunction.const X c) =
            T u + BoundedContinuousFunction.const Y c) ∧
        T 0 = 0 := Iff.rfl

/-- Pointwise monotonicity of a Feller Markov operator. -/
lemma IsFellerMarkovOp.mono {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : IsFellerMarkovOp T) {u v : X →ᵇ ℝ}
    (huv : u ≤ v) : T u ≤ T v := hT.1 u v huv

/-- Additive-constant equivariance $T(u + c \mathbf{1}_X) = T u + c \mathbf{1}_Y$ of a Feller
Markov operator. -/
lemma IsFellerMarkovOp.map_add_const {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : IsFellerMarkovOp T)
    (u : X →ᵇ ℝ) (c : ℝ) :
    T (u + BoundedContinuousFunction.const X c) = T u + BoundedContinuousFunction.const Y c :=
  hT.2.1 u c

/-- Zero preservation $T 0 = 0$ of a Feller Markov operator. -/
lemma IsFellerMarkovOp.map_zero {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : IsFellerMarkovOp T) : T 0 = 0 :=
  hT.2.2

/-- Every Feller Markov operator preserves constant bounded continuous functions. -/
theorem IsFellerMarkovOp.map_const {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : IsFellerMarkovOp T) (c : ℝ) :
    T (BoundedContinuousFunction.const X c) = BoundedContinuousFunction.const Y c := by
  simpa only [zero_add, hT.map_zero] using hT.map_add_const 0 c

/-- Every Feller Markov operator commutes with subtracting a constant bounded continuous function.
-/
theorem IsFellerMarkovOp.map_sub_const {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : IsFellerMarkovOp T)
    (u : X →ᵇ ℝ) (c : ℝ) :
    T (u - BoundedContinuousFunction.const X c) = T u - BoundedContinuousFunction.const Y c := by
  have hnegX : BoundedContinuousFunction.const X (-c) = -BoundedContinuousFunction.const X c := by
    ext; rfl
  have hnegY : BoundedContinuousFunction.const Y (-c) = -BoundedContinuousFunction.const Y c := by
    ext; rfl
  rw [sub_eq_add_neg, ← hnegX, hT.map_add_const, hnegY, ← sub_eq_add_neg]

/-- Every Feller Markov operator preserves pointwise nonnegativity. -/
lemma IsFellerMarkovOp.nonneg {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : IsFellerMarkovOp T) {u : X →ᵇ ℝ}
    (hu : 0 ≤ u) : 0 ≤ T u :=
  hT.map_zero ▸ hT.mono hu

/-- Every Feller Markov operator is nonexpansive in the supremum metric:
$\mathrm{dist}(T u, T v) \le \mathrm{dist}(u, v)$. -/
theorem IsFellerMarkovOp.dist_le {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : IsFellerMarkovOp T)
    (u v : X →ᵇ ℝ) : dist (T u) (T v) ≤ dist u v := by
  rw [BoundedContinuousFunction.dist_le dist_nonneg]
  intro y
  rw [Real.dist_eq, abs_sub_le_iff]
  have huv : u ≤ v + BoundedContinuousFunction.const X (dist u v) := fun _ ↦
    BoundedContinuousFunction.coe_le_coe_add_dist
  have hvu : v ≤ u + BoundedContinuousFunction.const X (dist u v) := fun _ ↦ by
    rw [dist_comm]
    exact BoundedContinuousFunction.coe_le_coe_add_dist
  have h1 : T u y ≤ (T v + BoundedContinuousFunction.const Y (dist u v)) y := by
    rw [← hT.map_add_const]; exact hT.mono huv y
  have h2 : T v y ≤ (T u + BoundedContinuousFunction.const Y (dist u v)) y := by
    rw [← hT.map_add_const]; exact hT.mono hvu y
  rw [add_apply, BoundedContinuousFunction.const_apply] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Every Feller Markov operator is $1$-Lipschitz in the supremum metric. -/
theorem IsFellerMarkovOp.lipschitzWith_one {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : IsFellerMarkovOp T) :
    LipschitzWith 1 T :=
  LipschitzWith.mk_one hT.dist_le

/-- Every Feller Markov operator is norm-contractive ($\|T u\| \le \|u\|$). -/
theorem IsFellerMarkovOp.norm_le {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : IsFellerMarkovOp T)
    (u : X →ᵇ ℝ) : ‖T u‖ ≤ ‖u‖ := by
  simpa only [BoundedContinuousFunction.norm_def, hT.map_zero] using hT.dist_le u 0

/-- The identity map on $X \to_b \mathbb{R}$ is a Feller Markov operator. -/
theorem IsFellerMarkovOp.id : IsFellerMarkovOp (id : (X →ᵇ ℝ) → (X →ᵇ ℝ)) :=
  ⟨fun _ _ huv ↦ huv, fun _ _ ↦ rfl, rfl⟩

/-- Feller Markov operators are closed under composition. -/
theorem IsFellerMarkovOp.comp {T₁ : (Y →ᵇ ℝ) → (Z →ᵇ ℝ)} {T₂ : (X →ᵇ ℝ) → (Y →ᵇ ℝ)}
    (hT₁ : IsFellerMarkovOp T₁) (hT₂ : IsFellerMarkovOp T₂) :
    IsFellerMarkovOp (T₁ ∘ T₂) :=
  ⟨fun _ _ huv ↦ hT₁.mono (hT₂.mono huv),
    fun u c ↦ by simp only [Function.comp_apply, hT₂.map_add_const, hT₁.map_add_const],
    by simp only [Function.comp_apply, hT₂.map_zero, hT₁.map_zero]⟩

/-- Deterministic Feller Markov operator $(T_\varphi u)(y) = u(\varphi(y))$ induced by a continuous
map $\varphi \in C(Y, X)$. -/
def deterministicFellerOp (φ : C(Y, X)) (u : X →ᵇ ℝ) : Y →ᵇ ℝ :=
  u.compContinuous φ

/-- Definitional formula for `deterministicFellerOp φ u`. -/
lemma deterministicFellerOp_def (φ : C(Y, X)) (u : X →ᵇ ℝ) :
    deterministicFellerOp φ u = u.compContinuous φ := rfl

/-- Pointwise evaluation of `deterministicFellerOp φ u` at `y`. -/
@[simp, grind =]
lemma deterministicFellerOp_apply (φ : C(Y, X)) (u : X →ᵇ ℝ) (y : Y) :
    deterministicFellerOp φ u y = u (φ y) := rfl

/-- Every continuous map $\varphi \in C(Y, X)$ induces a Feller Markov operator. -/
theorem isFellerMarkovOp_deterministicFellerOp (φ : C(Y, X)) :
    IsFellerMarkovOp (deterministicFellerOp φ) :=
  ⟨fun _ _ huv y ↦ huv (φ y), fun _ _ ↦ by ext; rfl, by ext; rfl⟩

end ProbabilityTheory

end FellerMarkovOp

section KernelFellerBridge

open MeasureTheory
open scoped BoundedContinuousFunction

namespace ProbabilityTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace Y]

/-- Pointwise norm bound $\left\|\int_X u(x')\,\kappa(y, \mathrm{d}x')\right\| \le \|u\|$ for any
bounded continuous function $u \in C_b(X, \mathbb{R})$ integrated against a Markov kernel
$\kappa$ from $Y$ to $X$. -/
theorem norm_integral_bcf_le_norm (κ : Kernel Y X) [IsMarkovKernel κ] (u : X →ᵇ ℝ) (y : Y) :
    ‖∫ x', u x' ∂(κ y)‖ ≤ ‖u‖ :=
  calc
    ‖∫ x', u x' ∂(κ y)‖ ≤ ∫ x', ‖u x'‖ ∂(κ y) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖u‖ ∂(κ y) :=
      integral_mono (u.integrable (κ y)).norm (integrable_const ‖u‖) fun x' ↦
        u.norm_coe_le_norm x'
    _ = ‖u‖ := by simp

variable [TopologicalSpace Y]

/-- Feller Markov operator $(T_\kappa u)(y) = \int_X u(x')\,\kappa(y, \mathrm{d}x')$ from
$X \to_b \mathbb{R}$ to $Y \to_b \mathbb{R}$ induced by a Markov transition kernel $\kappa$ whose
bounded-continuous expectations are continuous on $Y$. -/
noncomputable def kernelFellerOp (κ : Kernel Y X) [IsMarkovKernel κ]
    (hκ : ∀ u : X →ᵇ ℝ, Continuous (fun y ↦ ∫ x', u x' ∂(κ y))) (u : X →ᵇ ℝ) : Y →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ ∫ x', u x' ∂(κ y))
    (hκ u) ‖u‖ (norm_integral_bcf_le_norm κ u)

/-- Definitional formula for `kernelFellerOp κ hκ u`. -/
lemma kernelFellerOp_def (κ : Kernel Y X) [IsMarkovKernel κ]
    (hκ : ∀ u : X →ᵇ ℝ, Continuous (fun y ↦ ∫ x', u x' ∂(κ y))) (u : X →ᵇ ℝ) :
    kernelFellerOp κ hκ u =
      BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ ∫ x', u x' ∂(κ y))
        (hκ u) ‖u‖ (norm_integral_bcf_le_norm κ u) := rfl

/-- Pointwise evaluation of `kernelFellerOp κ hκ u` at `y`. -/
@[simp, grind =]
lemma kernelFellerOp_apply (κ : Kernel Y X) [IsMarkovKernel κ]
    (hκ : ∀ u : X →ᵇ ℝ, Continuous (fun y ↦ ∫ x', u x' ∂(κ y))) (u : X →ᵇ ℝ) (y : Y) :
    kernelFellerOp κ hκ u y = ∫ x', u x' ∂(κ y) := rfl

/-- Every Markov transition kernel $\kappa$ from $Y$ to $X$ whose bounded-continuous expectations
are continuous on $Y$ induces a Feller Markov operator. -/
theorem isFellerMarkovOp_kernelFellerOp (κ : Kernel Y X) [IsMarkovKernel κ]
    (hκ : ∀ u : X →ᵇ ℝ, Continuous (fun y ↦ ∫ x', u x' ∂(κ y))) :
    IsFellerMarkovOp (kernelFellerOp κ hκ) := by
  refine ⟨fun u v huv y ↦ ?_, fun u c ↦ ?_, ?_⟩
  · exact integral_mono (u.integrable (κ y)) (v.integrable (κ y)) huv
  · ext y
    simp only [kernelFellerOp_apply, add_apply,
      BoundedContinuousFunction.const_apply]
    rw [integral_add (u.integrable (κ y)) (integrable_const c)]
    simp
  · ext y
    simp

end ProbabilityTheory

end KernelFellerBridge

section FellerWitnesses

open scoped BoundedContinuousFunction

namespace ProbabilityTheory

/-- Non-vacuity witness for `ProbabilityTheory.IsFellerMarkovOp`: there exists a nontrivial
topological space $X$ carrying a non-identity Feller Markov operator on $X \to_b \mathbb{R}$. -/
theorem exists_nontrivial_isFellerMarkovOp :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (T : (X →ᵇ ℝ) → (X →ᵇ ℝ)),
      IsFellerMarkovOp T ∧ T ≠ id := by
  refine ⟨Bool, inferInstance, inferInstance,
    deterministicFellerOp ⟨fun b : Bool ↦ !b, continuous_of_discreteTopology⟩,
    isFellerMarkovOp_deterministicFellerOp _, fun hEq ↦ ?_⟩
  let u : Bool →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun b : Bool ↦ if b then 1 else 0)
      continuous_of_discreteTopology 1 (fun b ↦ by cases b <;> norm_num)
  have hval := congr_arg (fun f : Bool →ᵇ ℝ ↦ f false) (congr_fun hEq u)
  change (if (!false) = true then (1 : ℝ) else 0) = (if false = true then 1 else 0) at hval
  norm_num at hval

/-- Non-tautology witness: the constant map $u \mapsto \mathbf{1}_{\mathbb{R}}$ on
$\mathbb{R} \to_b \mathbb{R}$ fails $T 0 = 0$ and is not a Feller Markov operator. -/
theorem exists_not_isFellerMarkovOp :
    ∃ T : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ), ¬ IsFellerMarkovOp T := by
  refine ⟨fun _ ↦ BoundedContinuousFunction.const ℝ 1, fun h ↦ ?_⟩
  have h0 := congr_arg (fun f : ℝ →ᵇ ℝ ↦ f 0) h.map_zero
  simp at h0

end ProbabilityTheory

end FellerWitnesses

section CompactActionBellmanContraction

open Filter Topology
open scoped BoundedContinuousFunction NNReal

namespace ProbabilityTheory

section CompactSupremum

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A]

/-- For any bounded continuous $Q \in C_b(X \times A, \mathbb{R})$ on a compact action space $A$,
the action slice $a \mapsto Q(x, a)$ is bounded above at every state $x \in X$. -/
lemma bddAbove_action_range (Q : X × A →ᵇ ℝ) (x : X) :
    BddAbove (Set.range fun a : A ↦ Q (x, a)) :=
  (isCompact_range (by fun_prop : Continuous fun a : A ↦ Q (x, a))).bddAbove

variable [Nonempty A]

/-- On a compact nonempty action space $A$, every $Q \in C_b(X \times A, \mathbb{R})$ attains its
action supremum at each state $x \in X$. -/
lemma exists_action_eq_sSup (Q : X × A →ᵇ ℝ) (x : X) :
    ∃ a : A, Q (x, a) = sSup (Set.range fun b : A ↦ Q (x, b)) := by
  have hc : Continuous (fun a : A ↦ Q (x, a)) := by fun_prop
  obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨a₀, le_antisymm (le_csSup (bddAbove_action_range Q x) (Set.mem_range_self a₀)) ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨b, rfl⟩
  exact ha₀ (Set.mem_univ b)

/-- Continuity of the action-supremum map $x \mapsto \sup_{a \in A} Q(x, a)$ for a compact
nonempty action space $A$. -/
lemma continuous_action_sSup (Q : X × A →ᵇ ℝ) :
    Continuous (fun x : X ↦ sSup (Set.range fun a : A ↦ Q (x, a))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨a₀, rfl⟩, ha₀⟩ :=
      (lt_csSup_iff (bddAbove_action_range Q x₀) (Set.range_nonempty _)).mp hb
    have hopen : IsOpen {x : X | b < Q (x, a₀)} :=
      isOpen_lt continuous_const (by fun_prop : Continuous fun x : X ↦ Q (x, a₀))
    filter_upwards [hopen.mem_nhds ha₀] with x hx
    exact hx.trans_le (le_csSup (bddAbove_action_range Q x) (Set.mem_range_self a₀))
  · let c := (sSup (Set.range fun a : A ↦ Q (x₀, a)) + b) / 2
    have hc_gt : sSup (Set.range fun a : A ↦ Q (x₀, a)) < c := by dsimp [c]; linarith
    have hc_lt : c < b := by dsimp [c]; linarith
    have hopen : IsOpen {x : X | ∀ a : A, Q (x, a) < c} :=
      TauCeti.isOpen_forall_prodMk_mem continuous_id (isOpen_lt Q.continuous continuous_const)
    have hx₀ : x₀ ∈ {x : X | ∀ a : A, Q (x, a) < c} := fun a ↦
      (le_csSup (bddAbove_action_range Q x₀) (Set.mem_range_self a)).trans_lt hc_gt
    filter_upwards [hopen.mem_nhds hx₀] with x hx
    refine (csSup_le (Set.range_nonempty _) ?_).trans_lt hc_lt
    rintro _ ⟨a, rfl⟩
    exact (hx a).le

/-- Pointwise norm bound $\left\|\sup_{a \in A} Q(x, a)\right\| \le \|Q\|$ on a compact nonempty
action space $A$. -/
lemma norm_action_sSup_le (Q : X × A →ᵇ ℝ) (x : X) :
    ‖sSup (Set.range fun a : A ↦ Q (x, a))‖ ≤ ‖Q‖ := by
  obtain ⟨a₀, ha₀⟩ := exists_action_eq_sSup Q x
  rw [← ha₀]
  exact Q.norm_coe_le_norm (x, a₀)

/-- Action-supremum functional $(\sup_{a \in A} Q(\cdot, a)) \in C_b(X, \mathbb{R})$ of a bounded
continuous state-action function $Q \in C_b(X \times A, \mathbb{R})$ on a compact nonempty action
space $A$. -/
noncomputable def supActionBCF (Q : X × A →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ sSup (Set.range fun a : A ↦ Q (x, a)))
    (continuous_action_sSup Q) ‖Q‖ (norm_action_sSup_le Q)

/-- Definitional formula for `supActionBCF Q`. -/
lemma supActionBCF_def (Q : X × A →ᵇ ℝ) :
    supActionBCF Q = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ sSup (Set.range fun a : A ↦ Q (x, a)))
      (continuous_action_sSup Q) ‖Q‖ (norm_action_sSup_le Q) := rfl

/-- Pointwise evaluation of `supActionBCF Q` at state `x`. -/
@[simp, grind =]
lemma supActionBCF_apply (Q : X × A →ᵇ ℝ) (x : X) :
    supActionBCF Q x = sSup (Set.range fun a : A ↦ Q (x, a)) := rfl

/-- Pointwise upper-bound property $Q(x, a) \le (\mathrm{supActionBCF}\,Q)(x)$. -/
lemma le_supActionBCF (Q : X × A →ᵇ ℝ) (x : X) (a : A) :
    Q (x, a) ≤ supActionBCF Q x :=
  le_csSup (bddAbove_action_range Q x) (Set.mem_range_self a)

/-- Existence of a maximizing action attaining `supActionBCF Q x`. -/
lemma exists_eq_supActionBCF (Q : X × A →ᵇ ℝ) (x : X) :
    ∃ a : A, Q (x, a) = supActionBCF Q x :=
  exists_action_eq_sSup Q x

/-- Supremum over a compact nonempty action space $A$ is nonexpansive in the sup-norm metric. -/
theorem dist_supActionBCF_le (Q₁ Q₂ : X × A →ᵇ ℝ) :
    dist (supActionBCF Q₁) (supActionBCF Q₂) ≤ dist Q₁ Q₂ := by
  rw [BoundedContinuousFunction.dist_le dist_nonneg]
  intro x
  rw [Real.dist_eq, abs_sub_le_iff]
  have hsub : ∀ F G : X × A →ᵇ ℝ, supActionBCF F x - supActionBCF G x ≤ dist F G := fun F G ↦ by
    obtain ⟨a, ha⟩ := exists_eq_supActionBCF F x
    calc
      supActionBCF F x - supActionBCF G x = F (x, a) - supActionBCF G x := by rw [ha]
      _ ≤ F (x, a) - G (x, a) := sub_le_sub_left (le_supActionBCF G x a) _
      _ ≤ |F (x, a) - G (x, a)| := le_abs_self _
      _ = dist (F (x, a)) (G (x, a)) := (Real.dist_eq _ _).symm
      _ ≤ dist F G := BoundedContinuousFunction.dist_coe_le_dist (x, a)
  exact ⟨hsub Q₁ Q₂, dist_comm Q₁ Q₂ ▸ hsub Q₂ Q₁⟩

/-- `supActionBCF` is $1$-Lipschitz from $C_b(X \times A, \mathbb{R})$ to $C_b(X, \mathbb{R})$. -/
theorem lipschitzWith_one_supActionBCF : LipschitzWith 1 (supActionBCF (X := X) (A := A)) :=
  LipschitzWith.mk_one dist_supActionBCF_le

end CompactSupremum

section BellmanContraction

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

/-- One-step net reward $r_\mu = r - \mu c \in C_b(X \times A, \mathbb{R})$ at shadow price
$\mu \in \mathbb{R}$. -/
def discountedNetRewardBCF (r c : X × A →ᵇ ℝ) (μ : ℝ) : X × A →ᵇ ℝ :=
  r - μ • c

/-- Definitional formula for `discountedNetRewardBCF r c μ`. -/
lemma discountedNetRewardBCF_def (r c : X × A →ᵇ ℝ) (μ : ℝ) :
    discountedNetRewardBCF r c μ = r - μ • c := rfl

/-- Pointwise evaluation of `discountedNetRewardBCF r c μ` at state-action pair `p`. -/
@[simp, grind =]
lemma discountedNetRewardBCF_apply (r c : X × A →ᵇ ℝ) (μ : ℝ) (p : X × A) :
    discountedNetRewardBCF r c μ p = r p - μ * c p := rfl

/-- Triangle-inequality bound $\|r_\mu\| \le \|r\| + |\mu|\,\|c\|$. -/
theorem norm_discountedNetRewardBCF_le (r c : X × A →ᵇ ℝ) (μ : ℝ) :
    ‖discountedNetRewardBCF r c μ‖ ≤ ‖r‖ + |μ| * ‖c‖ := by
  calc
    ‖r - μ • c‖ ≤ ‖r‖ + ‖μ • c‖ := norm_sub_le r (μ • c)
    _ = ‖r‖ + |μ| * ‖c‖ := by rw [norm_smul, Real.norm_eq_abs]

/-- Discounted state-action $Q$-operator $Q_{\gamma, \mu}(v) = r_\mu + \gamma\,T v$ in
$C_b(X \times A, \mathbb{R})$. -/
def discountedQOpBCF (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ) (v : X →ᵇ ℝ) :
    X × A →ᵇ ℝ :=
  discountedNetRewardBCF r c μ + γ • T v

/-- Definitional formula for `discountedQOpBCF r c T γ μ v`. -/
lemma discountedQOpBCF_def (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ)
    (v : X →ᵇ ℝ) :
    discountedQOpBCF r c T γ μ v = discountedNetRewardBCF r c μ + γ • T v := rfl

/-- Pointwise evaluation of `discountedQOpBCF r c T γ μ v` at state-action pair `p`. -/
@[simp, grind =]
lemma discountedQOpBCF_apply (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ)
    (v : X →ᵇ ℝ) (p : X × A) :
    discountedQOpBCF r c T γ μ v p = r p - μ * c p + γ * T v p := rfl

/-- Metric bound $\mathrm{dist}(Q_{\gamma, \mu}(u), Q_{\gamma, \mu}(v)) \le
\gamma\,\mathrm{dist}(u, v)$ when $0 \le \gamma$ and $T$ is $1$-Lipschitz. -/
theorem dist_discountedQOpBCF_le (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hT : LipschitzWith 1 T) (μ : ℝ) (u v : X →ᵇ ℝ) :
    dist (discountedQOpBCF r c T γ μ u) (discountedQOpBCF r c T γ μ v) ≤ γ * dist u v := by
  rw [discountedQOpBCF_def, discountedQOpBCF_def, dist_add_left, dist_eq_norm, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ₀, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul u v)
    hγ₀

variable [CompactSpace A] [Nonempty A]

/-- Discounted Bellman optimality operator
$(\mathcal{T}_{\gamma, \mu} v)(x) = \sup_{a \in A} Q_{\gamma, \mu}(v)(x, a)$ on
$C_b(X, \mathbb{R})$ for a compact nonempty action space $A$. -/
noncomputable def discountedBellmanOpBCF (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) (v : X →ᵇ ℝ) : X →ᵇ ℝ :=
  supActionBCF (discountedQOpBCF r c T γ μ v)

/-- Definitional formula for `discountedBellmanOpBCF r c T γ μ v`. -/
lemma discountedBellmanOpBCF_def (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ)
    (v : X →ᵇ ℝ) :
    discountedBellmanOpBCF r c T γ μ v = supActionBCF (discountedQOpBCF r c T γ μ v) := rfl

/-- Pointwise evaluation of `discountedBellmanOpBCF r c T γ μ v` at state `x`. -/
@[simp, grind =]
lemma discountedBellmanOpBCF_apply (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ)
    (v : X →ᵇ ℝ) (x : X) :
    discountedBellmanOpBCF r c T γ μ v x =
      sSup (Set.range fun a : A ↦ discountedQOpBCF r c T γ μ v (x, a)) := rfl

/-- Pointwise dominance $Q_{\gamma, \mu}(v)(x, a) \le (\mathcal{T}_{\gamma, \mu} v)(x)$. -/
theorem discountedQOpBCF_le_discountedBellmanOpBCF (r c : X × A →ᵇ ℝ)
    (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ) (v : X →ᵇ ℝ) (x : X) (a : A) :
    discountedQOpBCF r c T γ μ v (x, a) ≤ discountedBellmanOpBCF r c T γ μ v x :=
  le_supActionBCF (discountedQOpBCF r c T γ μ v) x a

/-- Maximum attainment over $A$: for every $v \in C_b(X, \mathbb{R})$ and $x \in X$, there exists
$a \in A$ attaining $(\mathcal{T}_{\gamma, \mu} v)(x) = Q_{\gamma, \mu}(v)(x, a)$. -/
theorem exists_action_discountedQOpBCF_eq (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) (v : X →ᵇ ℝ) (x : X) :
    ∃ a : A, discountedQOpBCF r c T γ μ v (x, a) = discountedBellmanOpBCF r c T γ μ v x :=
  exists_eq_supActionBCF (discountedQOpBCF r c T γ μ v) x

/-- Metric bound $\mathrm{dist}(\mathcal{T}_{\gamma, \mu} u, \mathcal{T}_{\gamma, \mu} v) \le
\gamma\,\mathrm{dist}(u, v)$ when $0 \le \gamma$ and $T$ is $1$-Lipschitz. -/
theorem dist_discountedBellmanOpBCF_le (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hT : LipschitzWith 1 T) (μ : ℝ) (u v : X →ᵇ ℝ) :
    dist (discountedBellmanOpBCF r c T γ μ u) (discountedBellmanOpBCF r c T γ μ v) ≤
      γ * dist u v :=
  (dist_supActionBCF_le _ _).trans (dist_discountedQOpBCF_le r c hγ₀ hT μ u v)

/-- The discounted Bellman operator $\mathcal{T}_{\gamma, \mu}$ is $\gamma$-Lipschitz on
$C_b(X, \mathbb{R})$ when $0 \le \gamma$ and $T$ is $1$-Lipschitz. -/
theorem lipschitzWith_discountedBellmanOpBCF (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hT : LipschitzWith 1 T) (μ : ℝ) :
    LipschitzWith ⟨γ, hγ₀⟩ (discountedBellmanOpBCF r c T γ μ) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ dist_discountedBellmanOpBCF_le r c hγ₀ hT μ u v

/-- Banach contraction property of $\mathcal{T}_{\gamma, \mu}$ on $C_b(X, \mathbb{R})$ when
$0 \le \gamma < 1$ and $T$ is $1$-Lipschitz. -/
theorem contractingWith_discountedBellmanOpBCF (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T) (μ : ℝ) :
    ContractingWith ⟨γ, hγ₀⟩ (discountedBellmanOpBCF r c T γ μ) :=
  ⟨hγ₁, lipschitzWith_discountedBellmanOpBCF r c hγ₀ hT μ⟩

/-- Optimal discounted value function $V_{\gamma, \mu}^* \in C_b(X, \mathbb{R})$, defined as the
unique Banach fixed point of $\mathcal{T}_{\gamma, \mu}$ when $0 \le \gamma < 1$ and $T$ is
$1$-Lipschitz (and $0$ outside that parameter regime). -/
noncomputable def optimalDiscountedValueBCF (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) : X →ᵇ ℝ := by
  classical
  exact if h : 0 ≤ γ ∧ γ < 1 ∧ LipschitzWith 1 T then
    (contractingWith_discountedBellmanOpBCF r c h.1 h.2.1 h.2.2 μ).fixedPoint
      (discountedBellmanOpBCF r c T γ μ)
  else 0

/-- Within the contractive regime $0 \le \gamma < 1$ with $1$-Lipschitz $T$,
`optimalDiscountedValueBCF` equals the Banach fixed point of `discountedBellmanOpBCF`. -/
lemma optimalDiscountedValueBCF_eq_fixedPoint (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T) (μ : ℝ) :
    optimalDiscountedValueBCF r c T γ μ =
      (contractingWith_discountedBellmanOpBCF r c hγ₀ hγ₁ hT μ).fixedPoint
        (discountedBellmanOpBCF r c T γ μ) :=
  dite_eq_left ⟨hγ₀, hγ₁, hT⟩

/-- Outside the contractive regime $0 \le \gamma < 1$ with $1$-Lipschitz $T$,
`optimalDiscountedValueBCF` takes the default value `0`. -/
lemma optimalDiscountedValueBCF_of_not (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) (h : ¬ (0 ≤ γ ∧ γ < 1 ∧ LipschitzWith 1 T)) :
    optimalDiscountedValueBCF r c T γ μ = 0 :=
  dite_eq_right h

/-- Bellman optimality fixed-point equation
$\mathcal{T}_{\gamma, \mu} V_{\gamma, \mu}^* = V_{\gamma, \mu}^*$. -/
theorem discountedBellmanOpBCF_optimalDiscountedValueBCF (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) :
    discountedBellmanOpBCF r c T γ μ (optimalDiscountedValueBCF r c T γ μ) =
      optimalDiscountedValueBCF r c T γ μ := by
  rw [optimalDiscountedValueBCF_eq_fixedPoint r c hγ₀ hγ₁ hT μ]
  exact (contractingWith_discountedBellmanOpBCF r c hγ₀ hγ₁ hT μ).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point of $\mathcal{T}_{\gamma, \mu}$ in $C_b(X, \mathbb{R})$. -/
theorem eq_optimalDiscountedValueBCF_of_fixedPt (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) {v : X →ᵇ ℝ} (hv : discountedBellmanOpBCF r c T γ μ v = v) :
    v = optimalDiscountedValueBCF r c T γ μ := by
  rw [optimalDiscountedValueBCF_eq_fixedPoint r c hγ₀ hγ₁ hT μ]
  exact (contractingWith_discountedBellmanOpBCF r c hγ₀ hγ₁ hT μ).fixedPoint_unique hv

/-- Uniform convergence of Bellman iterates $(\mathcal{T}_{\gamma, \mu})^{[n]} v_0 \to
V_{\gamma, \mu}^*$ in $C_b(X, \mathbb{R})$. -/
theorem tendsto_iterate_discountedBellmanOpBCF (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) (v₀ : X →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ (discountedBellmanOpBCF r c T γ μ)^[n] v₀) atTop
      (𝓝 (optimalDiscountedValueBCF r c T γ μ)) := by
  rw [optimalDiscountedValueBCF_eq_fixedPoint r c hγ₀ hγ₁ hT μ]
  exact (contractingWith_discountedBellmanOpBCF r c hγ₀ hγ₁ hT μ).tendsto_iterate_fixedPoint v₀

/-- Sharp net-reward sup-norm bound $\|V_{\gamma, \mu}^*\| \le \|r_\mu\| / (1 - \gamma)$ when
$0 \le \gamma < 1$, $T$ is $1$-Lipschitz, and $T 0 = 0$. -/
theorem norm_optimalDiscountedValueBCF_le_netReward (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (hT0 : T 0 = 0) (μ : ℝ) :
    ‖optimalDiscountedValueBCF r c T γ μ‖ ≤ ‖discountedNetRewardBCF r c μ‖ / (1 - γ) := by
  let V := optimalDiscountedValueBCF r c T γ μ
  have hfp := discountedBellmanOpBCF_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT μ
  have hTV : ‖T V‖ ≤ ‖V‖ := by
    calc
      ‖T V‖ = dist (T V) (T 0) := by rw [hT0, dist_zero_right]
      _ ≤ 1 * dist V 0 := hT.dist_le_mul V 0
      _ = ‖V‖ := by rw [one_mul, dist_zero_right]
  have hstep : ‖V‖ ≤ ‖discountedNetRewardBCF r c μ‖ + γ * ‖V‖ := by
    calc
      ‖V‖ = ‖discountedBellmanOpBCF r c T γ μ V‖ := by rw [hfp]
      _ ≤ ‖discountedQOpBCF r c T γ μ V‖ :=
        BoundedContinuousFunction.norm_le (norm_nonneg _) |>.mpr fun x ↦
          norm_action_sSup_le _ x
      _ ≤ ‖discountedNetRewardBCF r c μ‖ + ‖γ • T V‖ := norm_add_le _ _
      _ = ‖discountedNetRewardBCF r c μ‖ + γ * ‖T V‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ₀]
      _ ≤ ‖discountedNetRewardBCF r c μ‖ + γ * ‖V‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hTV hγ₀) _
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [le_div_iff₀ h1γ]
  linarith

/-- Decomposed sup-norm bound $\|V_{\gamma, \mu}^*\| \le (\|r\| + |\mu|\,\|c\|) / (1 - \gamma)$
when $T 0 = 0$. -/
theorem norm_optimalDiscountedValueBCF_le (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T) (hT0 : T 0 = 0) (μ : ℝ) :
    ‖optimalDiscountedValueBCF r c T γ μ‖ ≤ (‖r‖ + |μ| * ‖c‖) / (1 - γ) :=
  (norm_optimalDiscountedValueBCF_le_netReward r c hγ₀ hγ₁ hT hT0 μ).trans
    (div_le_div_of_nonneg_right (norm_discountedNetRewardBCF_le r c μ) (sub_pos.mpr hγ₁).le)

/-- Unit shadow-price sup-norm bound $\|V_{\gamma, 1}^*\| \le (\|r\| + \|c\|) / (1 - \gamma)$ when
$T 0 = 0$. -/
theorem norm_optimalDiscountedValueBCF_one_le (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T) (hT0 : T 0 = 0) :
    ‖optimalDiscountedValueBCF r c T γ 1‖ ≤ (‖r‖ + ‖c‖) / (1 - γ) := by
  simpa only [abs_one, one_mul] using norm_optimalDiscountedValueBCF_le r c hγ₀ hγ₁ hT hT0 1

/-- Optimal discounted state-action $Q$-value function
$Q_{\gamma, \mu}^* = Q_{\gamma, \mu}(V_{\gamma, \mu}^*) \in C_b(X \times A, \mathbb{R})$. -/
noncomputable def optimalDiscountedQBCF (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) : X × A →ᵇ ℝ :=
  discountedQOpBCF r c T γ μ (optimalDiscountedValueBCF r c T γ μ)

/-- Definitional formula for `optimalDiscountedQBCF r c T γ μ`. -/
lemma optimalDiscountedQBCF_def (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ) :
    optimalDiscountedQBCF r c T γ μ =
      discountedQOpBCF r c T γ μ (optimalDiscountedValueBCF r c T γ μ) := rfl

/-- Pointwise evaluation of `optimalDiscountedQBCF r c T γ μ` at state-action pair `p`. -/
@[simp, grind =]
lemma optimalDiscountedQBCF_apply (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ)
    (p : X × A) :
    optimalDiscountedQBCF r c T γ μ p =
      r p - μ * c p + γ * T (optimalDiscountedValueBCF r c T γ μ) p := rfl

end BellmanContraction

section HowardAndBinaryOptimality

variable {X : Type*} [TopologicalSpace X]

/-- Binary-action optimal marginal discounted $Q$-value
$v_{\gamma, \mu}^*(x) = Q_{\gamma, \mu}^*(x, \mathrm{true}) -
Q_{\gamma, \mu}^*(x, \mathrm{false})$ on discrete binary action space `Bool`. -/
noncomputable def optimalMarginalDiscountedQ (r c : X × Bool →ᵇ ℝ)
    (T : (X →ᵇ ℝ) → (X × Bool →ᵇ ℝ)) (γ μ : ℝ) (x : X) : ℝ :=
  optimalDiscountedQBCF r c T γ μ (x, true) - optimalDiscountedQBCF r c T γ μ (x, false)

/-- Definitional formula for `optimalMarginalDiscountedQ r c T γ μ`. -/
lemma optimalMarginalDiscountedQ_def (r c : X × Bool →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × Bool →ᵇ ℝ))
    (γ μ : ℝ) :
    optimalMarginalDiscountedQ r c T γ μ = fun x ↦
      optimalDiscountedQBCF r c T γ μ (x, true) - optimalDiscountedQBCF r c T γ μ (x, false) := rfl

/-- Pointwise evaluation of `optimalMarginalDiscountedQ r c T γ μ` at state `x`. -/
@[simp, grind =]
lemma optimalMarginalDiscountedQ_apply (r c : X × Bool →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × Bool →ᵇ ℝ))
    (γ μ : ℝ) (x : X) :
    optimalMarginalDiscountedQ r c T γ μ x =
      optimalDiscountedQBCF r c T γ μ (x, true) - optimalDiscountedQBCF r c T γ μ (x, false) := rfl

/-- Binary-action evaluation formula
$(\mathcal{T}_{\gamma, \mu} v)(x) = \max(Q_{\gamma, \mu}(v)(x, \mathrm{false}),
Q_{\gamma, \mu}(v)(x, \mathrm{true}))$. -/
theorem discountedBellmanOpBCF_bool_apply (r c : X × Bool →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × Bool →ᵇ ℝ))
    (γ μ : ℝ) (v : X →ᵇ ℝ) (x : X) :
    discountedBellmanOpBCF r c T γ μ v x =
      max (discountedQOpBCF r c T γ μ v (x, false)) (discountedQOpBCF r c T γ μ v (x, true)) := by
  refine le_antisymm ?_ (max_le
    (discountedQOpBCF_le_discountedBellmanOpBCF r c T γ μ v x false)
    (discountedQOpBCF_le_discountedBellmanOpBCF r c T γ μ v x true))
  obtain ⟨a, ha⟩ := exists_action_discountedQOpBCF_eq r c T γ μ v x
  rw [← ha]
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Action `true` attains $V_{\gamma, \mu}^*(x)$ iff $v_{\gamma, \mu}^*(x) \ge 0$. -/
theorem optimalDiscountedQBCF_true_eq_iff_marginal_nonneg (r c : X × Bool →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × Bool →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) (x : X) :
    optimalDiscountedQBCF r c T γ μ (x, true) = optimalDiscountedValueBCF r c T γ μ x ↔
      0 ≤ optimalMarginalDiscountedQ r c T γ μ x := by
  have hfp := congr_arg (fun f : X →ᵇ ℝ ↦ f x)
    (discountedBellmanOpBCF_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT μ)
  rw [discountedBellmanOpBCF_bool_apply, ← optimalDiscountedQBCF_def] at hfp
  rw [← hfp, optimalMarginalDiscountedQ_apply, sub_nonneg, eq_comm, max_eq_right_iff]

/-- Action `false` attains $V_{\gamma, \mu}^*(x)$ iff $v_{\gamma, \mu}^*(x) \le 0$. -/
theorem optimalDiscountedQBCF_false_eq_iff_marginal_nonpos (r c : X × Bool →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × Bool →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) (x : X) :
    optimalDiscountedQBCF r c T γ μ (x, false) = optimalDiscountedValueBCF r c T γ μ x ↔
      optimalMarginalDiscountedQ r c T γ μ x ≤ 0 := by
  have hfp := congr_arg (fun f : X →ᵇ ℝ ↦ f x)
    (discountedBellmanOpBCF_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT μ)
  rw [discountedBellmanOpBCF_bool_apply, ← optimalDiscountedQBCF_def] at hfp
  rw [← hfp, optimalMarginalDiscountedQ_apply, sub_nonpos, eq_comm, max_eq_left_iff]

/-- Howard policy improvement: for any compact nonempty action space $A$, any stationary policy
$\pi : X \to A$, and any bounded solution $V : X \to \mathbb{R}$ of
$\mathcal{T}_{\gamma, r_\mu}^\pi V = V$, one has $V(x) \le V_{\gamma, \mu}^*(x)$ for all $x \in X$.
-/
theorem policyValue_le_optimalDiscountedValueBCF {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] (r c : X × A →ᵇ ℝ) {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)}
    (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hK : ∀ a, IsMarkovExpectationOp (K a))
    (hKT : ∀ (v : X →ᵇ ℝ) (x : X) (a : A), K a v x = T v (x, a)) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hT : LipschitzWith 1 T) (μ : ℝ) {π : X → A} {V : X → ℝ}
    (hV : policyEvalOp K (netReward (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) μ) γ π V = V)
    {M : ℝ} (hM : ∀ x, |V x| ≤ M) (x : X) :
    V x ≤ optimalDiscountedValueBCF r c T γ μ x := by
  let Vstar := optimalDiscountedValueBCF r c T γ μ
  have hfp := discountedBellmanOpBCF_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT μ
  refine le_of_sub_le_mul_markovExpectationOp (IsMarkovExpectationOp.policyTransitionOp hK π) hγ₀
    hγ₁ (fun y ↦ ?_) (M := max M 0 + ‖Vstar‖) (fun y ↦ ?_) x
  · have hVy := congr_fun hV y
    have hVstary := congr_arg (fun f : X →ᵇ ℝ ↦ f y) hfp
    have hle := discountedQOpBCF_le_discountedBellmanOpBCF r c T γ μ Vstar y (π y)
    rw [hVstary, discountedQOpBCF_apply, ← hKT Vstar y (π y)] at hle
    simp only [policyEvalOp_apply, netReward_apply, policyTransitionOp_apply, map_sub,
      Pi.sub_apply] at hVy ⊢
    linarith [mul_sub γ (K (π y) V y) (K (π y) Vstar y)]
  · exact ((le_abs_self _).trans (abs_sub _ _)).trans
      (add_le_add ((hM y).trans (le_max_left M 0)) (Vstar.norm_coe_le_norm y))

/-- Binary-action optimality equivalence between $V = V_{\gamma, \mu}^*$ and sign alignment with
the optimal marginal $Q$-value $v_{\gamma, \mu}^*$. -/
theorem policyValue_eq_optimalDiscountedValueBCF_iff_optimalMarginal (r c : X × Bool →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × Bool →ᵇ ℝ)} (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hK : ∀ a, IsMarkovExpectationOp (K a))
    (hKT : ∀ (v : X →ᵇ ℝ) (x : X) (a : Bool), K a v x = T v (x, a)) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hT : LipschitzWith 1 T) (μ : ℝ) {π : X → Bool} {V : X → ℝ}
    (hV : policyEvalOp K (netReward (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) μ) γ π V = V)
    {M : ℝ} (hM : ∀ x, |V x| ≤ M) :
    V = ⇑(optimalDiscountedValueBCF r c T γ μ) ↔
      ∀ x : X, (π x = true → 0 ≤ optimalMarginalDiscountedQ r c T γ μ x) ∧
        (π x = false → optimalMarginalDiscountedQ r c T γ μ x ≤ 0) := by
  let Vstar := optimalDiscountedValueBCF r c T γ μ
  constructor
  · intro hEq x
    refine ⟨fun hπ1 ↦ ?_, fun hπ0 ↦ ?_⟩
    · rw [← optimalDiscountedQBCF_true_eq_iff_marginal_nonneg r c hγ₀ hγ₁ hT μ x]
      have hVx := congr_fun hV x
      rw [hEq, policyEvalOp_apply, netReward_apply, hπ1, hKT Vstar x true] at hVx
      exact hVx
    · rw [← optimalDiscountedQBCF_false_eq_iff_marginal_nonpos r c hγ₀ hγ₁ hT μ x]
      have hVx := congr_fun hV x
      rw [hEq, policyEvalOp_apply, netReward_apply, hπ0, hKT Vstar x false] at hVx
      exact hVx
  · intro hCond
    have hVstar_eval :
        policyEvalOp K (netReward (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) μ) γ π Vstar =
          Vstar := by
      ext x
      have hx := hCond x
      cases hpi : π x
      · simp only [policyEvalOp_apply, netReward_apply, hpi, hKT Vstar x false]
        exact (optimalDiscountedQBCF_false_eq_iff_marginal_nonpos r c hγ₀ hγ₁ hT μ x).mpr
          (hx.2 hpi)
      · simp only [policyEvalOp_apply, netReward_apply, hpi, hKT Vstar x true]
        exact (optimalDiscountedQBCF_true_eq_iff_marginal_nonneg r c hγ₀ hγ₁ hT μ x).mpr
          (hx.1 hpi)
    exact eq_of_policyEvalOp_fixedPt hK hγ₀ hγ₁ hV hVstar_eval (M := max M 0 + ‖Vstar‖) fun x ↦
      (abs_sub _ _).trans (add_le_add ((hM x).trans (le_max_left M 0)) (Vstar.norm_coe_le_norm x))

/-- Binary-action optimality equivalence between $V = V_{\gamma, \mu}^*$ and sign alignment with
the policy marginal action value $v_{\gamma, r_\mu}(\cdot; V)$. -/
theorem policyValue_eq_optimalDiscountedValueBCF_iff_policyMarginal (r c : X × Bool →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × Bool →ᵇ ℝ)} (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hK : ∀ a, IsMarkovExpectationOp (K a))
    (hKT : ∀ (v : X →ᵇ ℝ) (x : X) (a : Bool), K a v x = T v (x, a)) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hT : LipschitzWith 1 T) (μ : ℝ) {π : X → Bool} {V : X → ℝ}
    (hV : policyEvalOp K (netReward (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) μ) γ π V = V)
    {M : ℝ} (hM : ∀ x, |V x| ≤ M) :
    V = ⇑(optimalDiscountedValueBCF r c T γ μ) ↔
      ∀ x : X,
        (π x = true →
          0 ≤ marginalPolicyQValue K (netReward (fun y a ↦ r (y, a)) (fun y a ↦ c (y, a)) μ)
            γ V x) ∧
        (π x = false →
          marginalPolicyQValue K (netReward (fun y a ↦ r (y, a)) (fun y a ↦ c (y, a)) μ)
            γ V x ≤ 0) := by
  let Vstar := optimalDiscountedValueBCF r c T γ μ
  constructor
  · intro hEq x
    have hopt := (policyValue_eq_optimalDiscountedValueBCF_iff_optimalMarginal r c K hK hKT hγ₀
      hγ₁ hT μ hV hM).mp hEq x
    have hm_eq :
        marginalPolicyQValue K (netReward (fun y a ↦ r (y, a)) (fun y a ↦ c (y, a)) μ) γ V x =
          optimalMarginalDiscountedQ r c T γ μ x := by
      rw [hEq]
      simp only [marginalPolicyQValue_apply, policyQValue_apply, netReward_apply,
        optimalMarginalDiscountedQ_apply, optimalDiscountedQBCF_apply]
      rw [hKT Vstar x true, hKT Vstar x false]
    rwa [hm_eq]
  · intro hCond
    ext x
    refine le_antisymm
      (policyValue_le_optimalDiscountedValueBCF r c K hK hKT hγ₀ hγ₁ hT μ hV hM x) ?_
    have hfp := discountedBellmanOpBCF_optimalDiscountedValueBCF r c hγ₀ hγ₁ hT μ
    choose πstar hπstar using fun y : X ↦ exists_action_discountedQOpBCF_eq r c T γ μ Vstar y
    refine le_of_sub_le_mul_markovExpectationOp (IsMarkovExpectationOp.policyTransitionOp hK πstar)
      hγ₀ hγ₁ (fun y ↦ ?_) (M := ‖Vstar‖ + max M 0) (fun y ↦ ?_) x
    · have hVy := congr_fun hV y
      have hVstary := (hπstar y).trans (congr_arg (fun f : X →ᵇ ℝ ↦ f y) hfp)
      have hV_ge :
          policyQValue K (netReward (fun z a ↦ r (z, a)) (fun z a ↦ c (z, a)) μ) γ V y
            (πstar y) ≤ V y := by
        have hy := hCond y
        cases hpi : π y <;> cases hps : πstar y
        · rw [← hVy, policyEvalOp_apply, hpi, policyQValue_apply]
        · have hm0 := (marginalPolicyQValue_apply _ _ _ _ _).symm.trans_le (hy.2 hpi)
          rw [← hVy, policyEvalOp_apply, hpi, ← policyQValue_apply]
          linarith
        · have hm1 := (hy.1 hpi).trans_eq (marginalPolicyQValue_apply _ _ _ _ _)
          rw [← hVy, policyEvalOp_apply, hpi, ← policyQValue_apply]
          linarith
        · rw [← hVy, policyEvalOp_apply, hpi, policyQValue_apply]
      rw [discountedQOpBCF_apply, ← hKT Vstar y (πstar y)] at hVstary
      simp only [policyQValue_apply, netReward_apply, policyTransitionOp_apply, map_sub,
        Pi.sub_apply] at hV_ge ⊢
      linarith [mul_sub γ (K (πstar y) Vstar y) (K (πstar y) V y)]
    · exact ((le_abs_self _).trans (abs_sub _ _)).trans
        (add_le_add (Vstar.norm_coe_le_norm y) ((hM y).trans (le_max_left M 0)))

/-- Three-way `List.TFAE` equivalence for binary-action (`Bool`) discounted policy optimality among
pointwise value equality $V = V_{\gamma, \mu}^*$, sign alignment with the optimal marginal
$Q$-value $v_{\gamma, \mu}^*$, and sign alignment with the policy marginal action value
$v_{\gamma, r_\mu}(\cdot; V)$. -/
theorem policyValue_eq_optimalDiscountedValueBCF_tfae (r c : X × Bool →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × Bool →ᵇ ℝ)} (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hK : ∀ a, IsMarkovExpectationOp (K a))
    (hKT : ∀ (v : X →ᵇ ℝ) (x : X) (a : Bool), K a v x = T v (x, a)) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hT : LipschitzWith 1 T) (μ : ℝ) {π : X → Bool} {V : X → ℝ}
    (hV : policyEvalOp K (netReward (fun x a ↦ r (x, a)) (fun x a ↦ c (x, a)) μ) γ π V = V)
    {M : ℝ} (hM : ∀ x, |V x| ≤ M) :
    List.TFAE [
      V = ⇑(optimalDiscountedValueBCF r c T γ μ),
      ∀ x : X, (π x = true → 0 ≤ optimalMarginalDiscountedQ r c T γ μ x) ∧
        (π x = false → optimalMarginalDiscountedQ r c T γ μ x ≤ 0),
      ∀ x : X,
        (π x = true →
          0 ≤ marginalPolicyQValue K (netReward (fun y a ↦ r (y, a)) (fun y a ↦ c (y, a)) μ)
            γ V x) ∧
        (π x = false →
          marginalPolicyQValue K (netReward (fun y a ↦ r (y, a)) (fun y a ↦ c (y, a)) μ)
            γ V x ≤ 0)] := by
  tfae_have 1 ↔ 2 :=
    policyValue_eq_optimalDiscountedValueBCF_iff_optimalMarginal r c K hK hKT hγ₀ hγ₁ hT μ hV hM
  tfae_have 1 ↔ 3 :=
    policyValue_eq_optimalDiscountedValueBCF_iff_policyMarginal r c K hK hKT hγ₀ hγ₁ hT μ hV hM
  tfae_finish

end HowardAndBinaryOptimality

section LipschitzPropagation

variable {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- If $x \mapsto Q_{\gamma, \mu}(v)(x, a)$ is $L$-Lipschitz on $X$ for every $a \in A$, then
$\mathcal{T}_{\gamma, \mu} v$ is $L$-Lipschitz on $X$. -/
theorem lipschitzWith_discountedBellmanOpBCF_of_forall_action (r c : X × A →ᵇ ℝ)
    (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ) {v : X →ᵇ ℝ} {L : ℝ≥0}
    (hq : ∀ a : A, LipschitzWith L (fun x : X ↦ discountedQOpBCF r c T γ μ v (x, a))) :
    LipschitzWith L (discountedBellmanOpBCF r c T γ μ v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  have hbound : ∀ x₁ x₂ : X,
      discountedBellmanOpBCF r c T γ μ v x₁ - discountedBellmanOpBCF r c T γ μ v x₂ ≤
        (L : ℝ) * dist x₁ x₂ := fun x₁ x₂ ↦ by
    obtain ⟨a, ha⟩ := exists_action_discountedQOpBCF_eq r c T γ μ v x₁
    calc
      discountedBellmanOpBCF r c T γ μ v x₁ - discountedBellmanOpBCF r c T γ μ v x₂ =
          discountedQOpBCF r c T γ μ v (x₁, a) - discountedBellmanOpBCF r c T γ μ v x₂ := by
        rw [ha]
      _ ≤ discountedQOpBCF r c T γ μ v (x₁, a) - discountedQOpBCF r c T γ μ v (x₂, a) :=
        sub_le_sub_left (discountedQOpBCF_le_discountedBellmanOpBCF r c T γ μ v x₂ a) _
      _ ≤ |discountedQOpBCF r c T γ μ v (x₁, a) - discountedQOpBCF r c T γ μ v (x₂, a)| :=
        le_abs_self _
      _ = dist (discountedQOpBCF r c T γ μ v (x₁, a)) (discountedQOpBCF r c T γ μ v (x₂, a)) :=
        (Real.dist_eq _ _).symm
      _ ≤ (L : ℝ) * dist x₁ x₂ := (hq a).dist_le_mul x₁ x₂
  exact ⟨hbound x y, dist_comm x y ▸ hbound y x⟩

/-- Under $L$-Lipschitz invariance of $\mathcal{T}_{\gamma, \mu}$, every iterate
$(\mathcal{T}_{\gamma, \mu})^{[n]} 0$ is $L$-Lipschitz on $X$. -/
lemma lipschitzWith_iterate_discountedBellmanOpBCF_zero (r c : X × A →ᵇ ℝ)
    (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ) {L : ℝ≥0}
    (hInv : ∀ v : X →ᵇ ℝ, LipschitzWith L v → LipschitzWith L (discountedBellmanOpBCF r c T γ μ v))
    (n : ℕ) : LipschitzWith L ((discountedBellmanOpBCF r c T γ μ)^[n] 0) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    change LipschitzWith L (fun _ : X ↦ (0 : ℝ))
    exact (LipschitzWith.const (0 : ℝ)).weaken zero_le
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hInv _ ih

/-- Spatial Lipschitz propagation: if $0 \le \gamma < 1$, $T$ is $1$-Lipschitz, and
$\mathcal{T}_{\gamma, \mu}$ preserves $L$-Lipschitz functions in $C_b(X, \mathbb{R})$, then the
optimal value function $V_{\gamma, \mu}^*$ is $L$-Lipschitz on $X$. -/
theorem lipschitzWith_optimalDiscountedValueBCF (r c : X × A →ᵇ ℝ)
    {T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : LipschitzWith 1 T)
    (μ : ℝ) {L : ℝ≥0}
    (hInv : ∀ v : X →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (discountedBellmanOpBCF r c T γ μ v)) :
    LipschitzWith L (optimalDiscountedValueBCF r c T γ μ) := by
  have hpt : ∀ x : X, Tendsto (fun n : ℕ ↦ ((discountedBellmanOpBCF r c T γ μ)^[n] 0) x) atTop
      (𝓝 (optimalDiscountedValueBCF r c T γ μ x)) := fun x ↦
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp
      (tendsto_iterate_discountedBellmanOpBCF r c hγ₀ hγ₁ hT μ 0)
  exact LipschitzWith.of_dist_le_mul fun x y ↦
    le_of_tendsto ((hpt x).dist (hpt y)) (Eventually.of_forall fun n ↦
      (lipschitzWith_iterate_discountedBellmanOpBCF_zero r c T γ μ hInv n).dist_le_mul x y)

end LipschitzPropagation

section RelativeDiscountedValues

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Infimum-normalized relative discounted value function
$h_{\gamma, \mu}(x) = V_{\gamma, \mu}^*(x) - \inf_{y \in X} V_{\gamma, \mu}^*(y)$ in
$C_b(X, \mathbb{R})$. -/
noncomputable def relativeDiscountedValueInf (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) : X →ᵇ ℝ :=
  optimalDiscountedValueBCF r c T γ μ -
    BoundedContinuousFunction.const X (sInf (Set.range (optimalDiscountedValueBCF r c T γ μ)))

/-- Definitional formula for `relativeDiscountedValueInf r c T γ μ`. -/
lemma relativeDiscountedValueInf_def (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ) :
    relativeDiscountedValueInf r c T γ μ =
      optimalDiscountedValueBCF r c T γ μ -
        BoundedContinuousFunction.const X
          (sInf (Set.range (optimalDiscountedValueBCF r c T γ μ))) := rfl

/-- Pointwise evaluation of `relativeDiscountedValueInf r c T γ μ` at state `x`. -/
@[simp, grind =]
lemma relativeDiscountedValueInf_apply (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) (x : X) :
    relativeDiscountedValueInf r c T γ μ x =
      optimalDiscountedValueBCF r c T γ μ x -
        sInf (Set.range (optimalDiscountedValueBCF r c T γ μ)) := rfl

/-- Reference-state relative discounted value function
$h_{\gamma, \mu}^{\mathrm{ref}}(x) = V_{\gamma, \mu}^*(x) - V_{\gamma, \mu}^*(x_0)$ in
$C_b(X, \mathbb{R})$. -/
noncomputable def relativeDiscountedValueRef (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) (x₀ : X) : X →ᵇ ℝ :=
  optimalDiscountedValueBCF r c T γ μ -
    BoundedContinuousFunction.const X (optimalDiscountedValueBCF r c T γ μ x₀)

/-- Definitional formula for `relativeDiscountedValueRef r c T γ μ x₀`. -/
lemma relativeDiscountedValueRef_def (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ)) (γ μ : ℝ)
    (x₀ : X) :
    relativeDiscountedValueRef r c T γ μ x₀ =
      optimalDiscountedValueBCF r c T γ μ -
        BoundedContinuousFunction.const X (optimalDiscountedValueBCF r c T γ μ x₀) := rfl

/-- Pointwise evaluation of `relativeDiscountedValueRef r c T γ μ x₀` at state `x`. -/
@[simp, grind =]
lemma relativeDiscountedValueRef_apply (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) (x₀ x : X) :
    relativeDiscountedValueRef r c T γ μ x₀ x =
      optimalDiscountedValueBCF r c T γ μ x - optimalDiscountedValueBCF r c T γ μ x₀ := rfl

/-- Normalization of the reference-state relative discounted value at the reference state $x_0$:
$h_{\gamma, \mu}^{\mathrm{ref}}(x_0) = 0$. -/
@[grind =]
lemma relativeDiscountedValueRef_self (r c : X × A →ᵇ ℝ) (T : (X →ᵇ ℝ) → (X × A →ᵇ ℝ))
    (γ μ : ℝ) (x₀ : X) :
    relativeDiscountedValueRef r c T γ μ x₀ x₀ = 0 :=
  sub_self _

end RelativeDiscountedValues

end ProbabilityTheory

end CompactActionBellmanContraction
