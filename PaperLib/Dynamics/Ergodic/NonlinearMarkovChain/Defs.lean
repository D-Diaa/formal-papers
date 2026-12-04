module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.ClusterPt

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Discrete-Time Nonlinear Markov Chains: Domains, Operators, and Structural Bridges

This module establishes the foundational definitions and basic structural properties of
discrete-time nonlinear Markov chains $P : \Omega \to \Omega$ acting on real-valued functions
$f : X \to \mathbb{R}$, both on general closed constant-shift-invariant domains
$\Omega \subseteq \mathbb{R}^X$ and globally on $\mathbb{R}^X$.

We formalize the domain conditions (closedness and invariance under adding constants), the
operator conditions (monotonicity, coordinatewise strict monotonicity, uniform strict
monotonicity, constant additivity, $\ell^\infty$ non-expansion, connectedness, and uniform
connectedness), the centered orbit $f_n = P^n f - P^n f(x_0) \cdot \mathbf{1}$, metric
characterizations of accumulation points, all structural bridges between linear and nonlinear
operators (laziness of stochastic matrices, positivity preservation, non-expansion from
monotonicity and constant additivity, irreducibility/primitivity of nonnegative matrices,
centered cluster points from finite cluster points, and the log-exp Perron conjugation), and
nontrivial positive and negative witnesses on $\mathbb{R}^{\mathrm{Fin}\,2}$.

## Main declarations

- `PaperLib.Dynamics.IsShiftInvariantSet`, `PaperLib.Dynamics.IsNLMCDomain`: constant-shift
  invariance and closed shift-invariant domains in $X \to \mathbb{R}$.
- `PaperLib.Dynamics.IsCoordStrictMonoOn`, `PaperLib.Dynamics.IsCoordStrictMono`,
  `PaperLib.Dynamics.IsUniformStrictMonoWithOn`, `PaperLib.Dynamics.IsUniformStrictMonoWith`,
  `PaperLib.Dynamics.IsUniformStrictMonoOn`, `PaperLib.Dynamics.IsUniformStrictMono`:
  coordinatewise and uniform strict monotonicity predicates.
- `PaperLib.Dynamics.IsConstAdditiveOn`, `PaperLib.Dynamics.IsConstAdditive`,
  `PaperLib.Dynamics.IsSupNonexpansiveOn`, `PaperLib.Dynamics.IsSupNonexpansive`,
  `PaperLib.Dynamics.IsNonlinearMarkovChainOn`, `PaperLib.Dynamics.IsNonlinearMarkovChain`:
  constant additivity, $\ell^\infty$ non-expansion, and discrete-time nonlinear Markov chains.
- `PaperLib.Dynamics.IsNLMCConnectedOn`, `PaperLib.Dynamics.IsNLMCConnected`,
  `PaperLib.Dynamics.IsNLMCUniformConnectedWithOn`,
  `PaperLib.Dynamics.IsNLMCUniformConnectedWith`,
  `PaperLib.Dynamics.IsNLMCUniformConnectedOn`, `PaperLib.Dynamics.IsNLMCUniformConnected`:
  nonlinear connectedness and uniform connectedness predicates.
- `PaperLib.Dynamics.nlmcCenteredOrbit`, `PaperLib.Dynamics.mapClusterPt_nlmcCenteredOrbit_mem`,
  `PaperLib.Dynamics.mapClusterPt_iterate_mem`,
  `PaperLib.Dynamics.mapClusterPt_nlmcCenteredOrbit_iff`,
  `PaperLib.Dynamics.mapClusterPt_iterate_iff`: centered orbits, closed-domain invariance under
  cluster points, and metric characterizations of accumulation points.
- `PaperLib.Dynamics.isCoordStrictMono_mulVec_iff`,
  `PaperLib.Dynamics.isSupNonexpansiveOn_of_monotoneOn_isConstAdditiveOn`,
  `PaperLib.Dynamics.isNLMCConnected_mulVec_iff`,
  `PaperLib.Dynamics.mapClusterPt_nlmcCenteredOrbit_of_mapClusterPt_iterate`,
  `PaperLib.Dynamics.logExpConjugate_log_eigenvector`: structural bridges between linear and
  nonlinear Markov operators.

## Source correspondence

- Section `\label{sec:nlmc-foundations}`: `PaperLib.Dynamics.IsShiftInvariantSet`,
  `PaperLib.Dynamics.IsNLMCDomain`, `PaperLib.Dynamics.IsCoordStrictMonoOn`,
  `PaperLib.Dynamics.IsUniformStrictMonoWithOn`, `PaperLib.Dynamics.IsConstAdditiveOn`,
  `PaperLib.Dynamics.IsSupNonexpansiveOn`, `PaperLib.Dynamics.IsNonlinearMarkovChainOn`,
  `PaperLib.Dynamics.IsNLMCConnectedOn`, `PaperLib.Dynamics.IsNLMCUniformConnectedWithOn`,
  `PaperLib.Dynamics.nlmcCenteredOrbit`
- Definition `\label{def:nlmc-domain-operator}`: `PaperLib.Dynamics.IsShiftInvariantSet`,
  `PaperLib.Dynamics.IsNLMCDomain`, `PaperLib.Dynamics.IsCoordStrictMonoOn`,
  `PaperLib.Dynamics.IsCoordStrictMono`, `PaperLib.Dynamics.IsUniformStrictMonoWithOn`,
  `PaperLib.Dynamics.IsUniformStrictMonoWith`, `PaperLib.Dynamics.IsUniformStrictMonoOn`,
  `PaperLib.Dynamics.IsUniformStrictMono`, `PaperLib.Dynamics.IsConstAdditiveOn`,
  `PaperLib.Dynamics.IsConstAdditive`, `PaperLib.Dynamics.IsSupNonexpansiveOn`,
  `PaperLib.Dynamics.IsSupNonexpansive`, `PaperLib.Dynamics.IsNonlinearMarkovChainOn`,
  `PaperLib.Dynamics.IsNonlinearMarkovChain`, `PaperLib.Dynamics.IsNLMCConnectedOn`,
  `PaperLib.Dynamics.IsNLMCConnected`, `PaperLib.Dynamics.IsNLMCUniformConnectedWithOn`,
  `PaperLib.Dynamics.IsNLMCUniformConnectedWith`, `PaperLib.Dynamics.IsNLMCUniformConnectedOn`,
  `PaperLib.Dynamics.IsNLMCUniformConnected`, `PaperLib.Dynamics.nlmcCenteredOrbit`
- Proposition `\label{prop:nlmc-structural-bridges}`:
  `PaperLib.Dynamics.isCoordStrictMono_mulVec_iff`,
  `PaperLib.Dynamics.IsUniformStrictMonoWithOn.monotoneOn`,
  `PaperLib.Dynamics.IsUniformStrictMonoWithOn.isCoordStrictMonoOn`,
  `PaperLib.Dynamics.IsConstAdditiveOn.nonneg_of_monotoneOn`,
  `PaperLib.Dynamics.isSupNonexpansiveOn_of_monotoneOn_isConstAdditiveOn`,
  `PaperLib.Dynamics.IsNLMCConnectedOn.isCoordStrictMonoOn_iterate`,
  `PaperLib.Dynamics.isNLMCConnected_mulVec_iff`,
  `PaperLib.Dynamics.mapClusterPt_nlmcCenteredOrbit_of_mapClusterPt_iterate`,
  `PaperLib.Dynamics.logExpConjugate_log_eigenvector`
- Example `\label{ex:nlmc-witnesses}`:
  `PaperLib.Dynamics.isNonlinearMarkovChain_finTwoAvg`,
  `PaperLib.Dynamics.isNLMCUniformConnected_finTwoAvg`,
  `PaperLib.Dynamics.not_isShiftInvariantSet_Ici_zero`,
  `PaperLib.Dynamics.not_isNonlinearMarkovChain_neg`,
  `PaperLib.Dynamics.not_isSupNonexpansive_two_mul`,
  `PaperLib.Dynamics.not_isConstAdditive_two_mul`,
  `PaperLib.Dynamics.not_isCoordStrictMono_finTwoSwap`,
  `PaperLib.Dynamics.not_isNLMCConnected_id`
-/

public section

namespace PaperLib.Dynamics

open Filter Set

/-! ### Domain Conditions -/

section Domain

variable {X : Type*}

/-- A subset `Ω ⊆ (X → ℝ)` is constant-shift invariant if adding any real constant function
maps `Ω` into itself. -/
@[expose]
def IsShiftInvariantSet (Ω : Set (X → ℝ)) : Prop :=
  ∀ f ∈ Ω, ∀ r : ℝ, (fun x ↦ f x + r) ∈ Ω

theorem isShiftInvariantSet_def (Ω : Set (X → ℝ)) :
    IsShiftInvariantSet Ω = ∀ f ∈ Ω, ∀ r : ℝ, (fun x ↦ f x + r) ∈ Ω := rfl

@[grind =]
theorem isShiftInvariantSet_iff (Ω : Set (X → ℝ)) :
    IsShiftInvariantSet Ω ↔ ∀ f ∈ Ω, ∀ r : ℝ, (fun x ↦ f x + r) ∈ Ω := Iff.rfl

theorem isShiftInvariantSet_univ : IsShiftInvariantSet (Set.univ : Set (X → ℝ)) :=
  fun _ _ _ ↦ trivial

theorem isShiftInvariantSet_empty : IsShiftInvariantSet (∅ : Set (X → ℝ)) :=
  fun _ hf _ ↦ hf.elim

theorem IsShiftInvariantSet.add_const {Ω : Set (X → ℝ)} (hΩ : IsShiftInvariantSet Ω)
    {f : X → ℝ} (hf : f ∈ Ω) (r : ℝ) : (fun x ↦ f x + r) ∈ Ω := hΩ f hf r

theorem IsShiftInvariantSet.sub_const {Ω : Set (X → ℝ)} (hΩ : IsShiftInvariantSet Ω)
    {f : X → ℝ} (hf : f ∈ Ω) (r : ℝ) : (fun x ↦ f x - r) ∈ Ω := by
  simpa [sub_eq_add_neg] using hΩ f hf (-r)

theorem IsShiftInvariantSet.neg_image {Ω : Set (X → ℝ)} (hΩ : IsShiftInvariantSet Ω) :
    IsShiftInvariantSet (Neg.neg '' Ω) := by
  rintro _ ⟨f, hf, rfl⟩ r
  exact ⟨fun x ↦ f x - r, hΩ.sub_const hf r, by ext x; simp [sub_eq_add_neg, add_comm]⟩

/-- An admissible nonlinear Markov chain domain is a closed, constant-shift-invariant subset
of `X → ℝ`. -/
@[expose]
def IsNLMCDomain (Ω : Set (X → ℝ)) : Prop := IsClosed Ω ∧ IsShiftInvariantSet Ω

theorem isNLMCDomain_def (Ω : Set (X → ℝ)) :
    IsNLMCDomain Ω = (IsClosed Ω ∧ IsShiftInvariantSet Ω) := rfl

@[simp, grind =]
theorem isNLMCDomain_iff (Ω : Set (X → ℝ)) :
    IsNLMCDomain Ω ↔ IsClosed Ω ∧ IsShiftInvariantSet Ω := Iff.rfl

theorem isNLMCDomain_univ : IsNLMCDomain (Set.univ : Set (X → ℝ)) :=
  ⟨isClosed_univ, isShiftInvariantSet_univ⟩

theorem isNLMCDomain_empty : IsNLMCDomain (∅ : Set (X → ℝ)) :=
  ⟨isClosed_empty, isShiftInvariantSet_empty⟩

theorem IsNLMCDomain.isClosed {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) : IsClosed Ω := hΩ.1

theorem IsNLMCDomain.isShiftInvariantSet {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) :
    IsShiftInvariantSet Ω := hΩ.2

theorem IsNLMCDomain.neg_image {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) :
    IsNLMCDomain (Neg.neg '' Ω) :=
  ⟨(Homeomorph.neg (X → ℝ)).isClosedMap _ hΩ.isClosed, hΩ.isShiftInvariantSet.neg_image⟩

end Domain

/-! ### Operator Conditions -/

section OperatorPredicates

variable {X : Type*}

/-- An operator `P` on `X → ℝ` is strictly monotone in corresponding components on `Ω` if
`g ≤ f` and `g x < f x` imply `P g x < P f x` for all `f, g ∈ Ω` and `x : X`. -/
@[expose]
def IsCoordStrictMonoOn (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) : Prop :=
  ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → g ≤ f → ∀ x : X, g x < f x → P g x < P f x

theorem isCoordStrictMonoOn_def (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsCoordStrictMonoOn P Ω =
      ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → g ≤ f → ∀ x : X, g x < f x → P g x < P f x := rfl

@[grind =]
theorem isCoordStrictMonoOn_iff (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsCoordStrictMonoOn P Ω ↔
      ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → g ≤ f → ∀ x : X, g x < f x → P g x < P f x := Iff.rfl

/-- An operator `P` on `X → ℝ` is globally strictly monotone in corresponding components if
`g ≤ f` and `g x < f x` imply `P g x < P f x` for all `f, g` and `x : X`. -/
@[expose]
def IsCoordStrictMono (P : (X → ℝ) → (X → ℝ)) : Prop :=
  ∀ ⦃f g : X → ℝ⦄, g ≤ f → ∀ x : X, g x < f x → P g x < P f x

theorem isCoordStrictMono_def (P : (X → ℝ) → (X → ℝ)) :
    IsCoordStrictMono P = ∀ ⦃f g : X → ℝ⦄, g ≤ f → ∀ x : X, g x < f x → P g x < P f x := rfl

@[grind =]
theorem isCoordStrictMono_iff (P : (X → ℝ) → (X → ℝ)) :
    IsCoordStrictMono P ↔ ∀ ⦃f g : X → ℝ⦄, g ≤ f → ∀ x : X, g x < f x → P g x < P f x := Iff.rfl

theorem isCoordStrictMono_iff_on_univ (P : (X → ℝ) → (X → ℝ)) :
    IsCoordStrictMono P ↔ IsCoordStrictMonoOn P Set.univ :=
  ⟨fun h _ _ _ _ hgf x hx ↦ h hgf x hx, fun h _ _ hgf x hx ↦ h trivial trivial hgf x hx⟩

/-- Uniform strict monotonicity of `P` on `Ω` with explicit constant `ε₀ > 0`:
for all `f, g ∈ Ω` with `g ≤ f` and every `x`, `P g x + ε₀ * (f x - g x) ≤ P f x`. -/
@[expose]
def IsUniformStrictMonoWithOn (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) : Prop :=
  0 < ε₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → g ≤ f → ∀ x : X, P g x + ε₀ * (f x - g x) ≤ P f x

theorem isUniformStrictMonoWithOn_def (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsUniformStrictMonoWithOn ε₀ P Ω =
      (0 < ε₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → g ≤ f →
        ∀ x : X, P g x + ε₀ * (f x - g x) ≤ P f x) := rfl

@[grind =]
theorem isUniformStrictMonoWithOn_iff (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsUniformStrictMonoWithOn ε₀ P Ω ↔
      0 < ε₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → g ≤ f →
        ∀ x : X, P g x + ε₀ * (f x - g x) ≤ P f x := Iff.rfl

/-- Global uniform strict monotonicity of `P` on `X → ℝ` with explicit constant `ε₀ > 0`. -/
@[expose]
def IsUniformStrictMonoWith (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) : Prop :=
  0 < ε₀ ∧ ∀ ⦃f g : X → ℝ⦄, g ≤ f → ∀ x : X, P g x + ε₀ * (f x - g x) ≤ P f x

theorem isUniformStrictMonoWith_def (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) :
    IsUniformStrictMonoWith ε₀ P =
      (0 < ε₀ ∧ ∀ ⦃f g : X → ℝ⦄, g ≤ f → ∀ x : X, P g x + ε₀ * (f x - g x) ≤ P f x) := rfl

@[grind =]
theorem isUniformStrictMonoWith_iff (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) :
    IsUniformStrictMonoWith ε₀ P ↔
      0 < ε₀ ∧ ∀ ⦃f g : X → ℝ⦄, g ≤ f → ∀ x : X, P g x + ε₀ * (f x - g x) ≤ P f x := Iff.rfl

theorem isUniformStrictMonoWith_iff_on_univ (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) :
    IsUniformStrictMonoWith ε₀ P ↔ IsUniformStrictMonoWithOn ε₀ P Set.univ :=
  ⟨fun ⟨hε, h⟩ ↦ ⟨hε, fun _ _ _ _ hgf x ↦ h hgf x⟩,
    fun ⟨hε, h⟩ ↦ ⟨hε, fun _ _ hgf x ↦ h trivial trivial hgf x⟩⟩

/-- Existential uniform strict monotonicity of `P` on `Ω`. -/
@[expose]
def IsUniformStrictMonoOn (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) : Prop :=
  ∃ ε₀ : ℝ, IsUniformStrictMonoWithOn ε₀ P Ω

theorem isUniformStrictMonoOn_def (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsUniformStrictMonoOn P Ω = ∃ ε₀ : ℝ, IsUniformStrictMonoWithOn ε₀ P Ω := rfl

@[grind =]
theorem isUniformStrictMonoOn_iff (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsUniformStrictMonoOn P Ω ↔ ∃ ε₀ : ℝ, IsUniformStrictMonoWithOn ε₀ P Ω := Iff.rfl

/-- Existential global uniform strict monotonicity of `P` on `X → ℝ`. -/
@[expose]
def IsUniformStrictMono (P : (X → ℝ) → (X → ℝ)) : Prop :=
  ∃ ε₀ : ℝ, IsUniformStrictMonoWith ε₀ P

theorem isUniformStrictMono_def (P : (X → ℝ) → (X → ℝ)) :
    IsUniformStrictMono P = ∃ ε₀ : ℝ, IsUniformStrictMonoWith ε₀ P := rfl

@[grind =]
theorem isUniformStrictMono_iff (P : (X → ℝ) → (X → ℝ)) :
    IsUniformStrictMono P ↔ ∃ ε₀ : ℝ, IsUniformStrictMonoWith ε₀ P := Iff.rfl

theorem isUniformStrictMono_iff_on_univ (P : (X → ℝ) → (X → ℝ)) :
    IsUniformStrictMono P ↔ IsUniformStrictMonoOn P Set.univ :=
  exists_congr fun ε₀ ↦ isUniformStrictMonoWith_iff_on_univ ε₀ P

/-- Constant additivity of `P` on `Ω`: `P (f + c · 1) = P f + c · 1` for all `f ∈ Ω` and
`c : ℝ`. -/
@[expose]
def IsConstAdditiveOn (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) : Prop :=
  ∀ f ∈ Ω, ∀ c : ℝ, P (fun x ↦ f x + c) = fun x ↦ P f x + c

theorem isConstAdditiveOn_def (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsConstAdditiveOn P Ω = ∀ f ∈ Ω, ∀ c : ℝ, P (fun x ↦ f x + c) = fun x ↦ P f x + c := rfl

@[grind =]
theorem isConstAdditiveOn_iff (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsConstAdditiveOn P Ω ↔ ∀ f ∈ Ω, ∀ c : ℝ, P (fun x ↦ f x + c) = fun x ↦ P f x + c := Iff.rfl

/-- Global constant additivity of `P` on `X → ℝ`. -/
@[expose]
def IsConstAdditive (P : (X → ℝ) → (X → ℝ)) : Prop :=
  ∀ f : X → ℝ, ∀ c : ℝ, P (fun x ↦ f x + c) = fun x ↦ P f x + c

theorem isConstAdditive_def (P : (X → ℝ) → (X → ℝ)) :
    IsConstAdditive P = ∀ f : X → ℝ, ∀ c : ℝ, P (fun x ↦ f x + c) = fun x ↦ P f x + c := rfl

@[grind =]
theorem isConstAdditive_iff (P : (X → ℝ) → (X → ℝ)) :
    IsConstAdditive P ↔ ∀ f : X → ℝ, ∀ c : ℝ, P (fun x ↦ f x + c) = fun x ↦ P f x + c := Iff.rfl

theorem isConstAdditive_iff_on_univ (P : (X → ℝ) → (X → ℝ)) :
    IsConstAdditive P ↔ IsConstAdditiveOn P Set.univ :=
  ⟨fun h f _ c ↦ h f c, fun h f c ↦ h f trivial c⟩

theorem IsConstAdditiveOn.sub_const {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hadd : IsConstAdditiveOn P Ω) {f : X → ℝ} (hf : f ∈ Ω) (c : ℝ) :
    P (fun x ↦ f x - c) = fun x ↦ P f x - c := by
  simpa [sub_eq_add_neg] using hadd f hf (-c)

theorem IsConstAdditiveOn.iterate {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hmaps : MapsTo P Ω Ω) (hadd : IsConstAdditiveOn P Ω) :
    ∀ n : ℕ, IsConstAdditiveOn P^[n] Ω
  | 0 => fun _ _ _ ↦ rfl
  | n + 1 => fun f hf c ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hadd.iterate hmaps n f hf c, hadd _ (hmaps.iterate n hf) c]

theorem IsConstAdditive.iterate {P : (X → ℝ) → (X → ℝ)} (hadd : IsConstAdditive P) (n : ℕ) :
    IsConstAdditive P^[n] := by
  rw [isConstAdditive_iff_on_univ] at hadd ⊢
  exact hadd.iterate (mapsTo_univ P Set.univ) n

/-- Connectedness of `P` on `Ω`: there exists `n₀ > 0` such that any coordinatewise strict
increase `g ≤ f` with `g x < f x` becomes strictly positive at every coordinate after `n₀`
iterations of `P`. -/
@[expose]
def IsNLMCConnectedOn (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → g ≤ f →
    ∀ x : X, g x < f x → ∀ y : X, (P^[n₀] g) y < (P^[n₀] f) y

theorem isNLMCConnectedOn_def (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsNLMCConnectedOn P Ω =
      (∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → g ≤ f →
        ∀ x : X, g x < f x → ∀ y : X, (P^[n₀] g) y < (P^[n₀] f) y) := rfl

@[grind =]
theorem isNLMCConnectedOn_iff (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsNLMCConnectedOn P Ω ↔
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → g ≤ f →
        ∀ x : X, g x < f x → ∀ y : X, (P^[n₀] g) y < (P^[n₀] f) y := Iff.rfl

/-- Global connectedness of `P` on `X → ℝ`. -/
@[expose]
def IsNLMCConnected (P : (X → ℝ) → (X → ℝ)) : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ⦃f g : X → ℝ⦄, g ≤ f →
    ∀ x : X, g x < f x → ∀ y : X, (P^[n₀] g) y < (P^[n₀] f) y

theorem isNLMCConnected_def (P : (X → ℝ) → (X → ℝ)) :
    IsNLMCConnected P =
      (∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ⦃f g : X → ℝ⦄, g ≤ f →
        ∀ x : X, g x < f x → ∀ y : X, (P^[n₀] g) y < (P^[n₀] f) y) := rfl

@[grind =]
theorem isNLMCConnected_iff (P : (X → ℝ) → (X → ℝ)) :
    IsNLMCConnected P ↔
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ⦃f g : X → ℝ⦄, g ≤ f →
        ∀ x : X, g x < f x → ∀ y : X, (P^[n₀] g) y < (P^[n₀] f) y := Iff.rfl

theorem isNLMCConnected_iff_on_univ (P : (X → ℝ) → (X → ℝ)) :
    IsNLMCConnected P ↔ IsNLMCConnectedOn P Set.univ :=
  ⟨fun ⟨n₀, hn₀, h⟩ ↦ ⟨n₀, hn₀, fun _ _ _ _ hgf x hx y ↦ h hgf x hx y⟩,
    fun ⟨n₀, hn₀, h⟩ ↦ ⟨n₀, hn₀, fun _ _ hgf x hx y ↦ h trivial trivial hgf x hx y⟩⟩

/-- Uniform connectedness of `P` on `Ω` with explicit step `n₀ > 0` and rate `ε₀ > 0`:
if `f, g ∈ Ω`, `g ≤ f`, and `g x + δ ≤ f x` for `δ > 0`, then
`(P^[n₀] g) y + ε₀ * δ ≤ (P^[n₀] f) y` for every coordinate `y`. -/
@[expose]
def IsNLMCUniformConnectedWithOn (n₀ : ℕ) (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ))
    (Ω : Set (X → ℝ)) : Prop :=
  0 < n₀ ∧ 0 < ε₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω →
    ∀ x : X, ∀ δ : ℝ, 0 < δ → g ≤ f → g x + δ ≤ f x →
      ∀ y : X, (P^[n₀] g) y + ε₀ * δ ≤ (P^[n₀] f) y

theorem isNLMCUniformConnectedWithOn_def (n₀ : ℕ) (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ))
    (Ω : Set (X → ℝ)) :
    IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω =
      (0 < n₀ ∧ 0 < ε₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω →
        ∀ x : X, ∀ δ : ℝ, 0 < δ → g ≤ f → g x + δ ≤ f x →
          ∀ y : X, (P^[n₀] g) y + ε₀ * δ ≤ (P^[n₀] f) y) := rfl

@[grind =]
theorem isNLMCUniformConnectedWithOn_iff (n₀ : ℕ) (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ))
    (Ω : Set (X → ℝ)) :
    IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω ↔
      0 < n₀ ∧ 0 < ε₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω →
        ∀ x : X, ∀ δ : ℝ, 0 < δ → g ≤ f → g x + δ ≤ f x →
          ∀ y : X, (P^[n₀] g) y + ε₀ * δ ≤ (P^[n₀] f) y := Iff.rfl

/-- Global uniform connectedness of `P` on `X → ℝ` with explicit step `n₀ > 0` and rate `ε₀ > 0`. -/
@[expose]
def IsNLMCUniformConnectedWith (n₀ : ℕ) (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) : Prop :=
  0 < n₀ ∧ 0 < ε₀ ∧ ∀ ⦃f g : X → ℝ⦄,
    ∀ x : X, ∀ δ : ℝ, 0 < δ → g ≤ f → g x + δ ≤ f x →
      ∀ y : X, (P^[n₀] g) y + ε₀ * δ ≤ (P^[n₀] f) y

theorem isNLMCUniformConnectedWith_def (n₀ : ℕ) (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) :
    IsNLMCUniformConnectedWith n₀ ε₀ P =
      (0 < n₀ ∧ 0 < ε₀ ∧ ∀ ⦃f g : X → ℝ⦄,
        ∀ x : X, ∀ δ : ℝ, 0 < δ → g ≤ f → g x + δ ≤ f x →
          ∀ y : X, (P^[n₀] g) y + ε₀ * δ ≤ (P^[n₀] f) y) := rfl

@[grind =]
theorem isNLMCUniformConnectedWith_iff (n₀ : ℕ) (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) :
    IsNLMCUniformConnectedWith n₀ ε₀ P ↔
      0 < n₀ ∧ 0 < ε₀ ∧ ∀ ⦃f g : X → ℝ⦄,
        ∀ x : X, ∀ δ : ℝ, 0 < δ → g ≤ f → g x + δ ≤ f x →
          ∀ y : X, (P^[n₀] g) y + ε₀ * δ ≤ (P^[n₀] f) y := Iff.rfl

theorem isNLMCUniformConnectedWith_iff_on_univ (n₀ : ℕ) (ε₀ : ℝ) (P : (X → ℝ) → (X → ℝ)) :
    IsNLMCUniformConnectedWith n₀ ε₀ P ↔ IsNLMCUniformConnectedWithOn n₀ ε₀ P Set.univ :=
  ⟨fun ⟨hn₀, hε, h⟩ ↦ ⟨hn₀, hε, fun _ _ _ _ x δ hδ hgf hgx y ↦ h x δ hδ hgf hgx y⟩,
    fun ⟨hn₀, hε, h⟩ ↦ ⟨hn₀, hε, fun _ _ x δ hδ hgf hgx y ↦ h trivial trivial x δ hδ hgf hgx y⟩⟩

private lemma add_pi_single_le_iff [DecidableEq X] {f g : X → ℝ} {x : X} {δ : ℝ} (hδ : 0 < δ) :
    (∀ y : X, g y + Pi.single (M := fun _ ↦ ℝ) x δ y ≤ f y) ↔ g ≤ f ∧ g x + δ ≤ f x := by
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, by simpa using h x⟩, fun ⟨hgf, hgx⟩ y ↦ ?_⟩
  · by_cases hy : y = x
    · subst hy; linarith [show g y + δ ≤ f y by simpa using h y]
    · simpa [Pi.single_eq_of_ne hy] using h y
  · by_cases hy : y = x
    · subst hy; simpa using hgx
    · simpa [Pi.single_eq_of_ne hy] using hgf y

/-- Equivalence between `IsNLMCUniformConnectedWithOn` and the `Pi.single` formulation. -/
theorem isNLMCUniformConnectedWithOn_iff_pi_single [DecidableEq X] (n₀ : ℕ) (ε₀ : ℝ)
    (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω ↔
      0 < n₀ ∧ 0 < ε₀ ∧ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω →
        ∀ x : X, ∀ δ : ℝ, 0 < δ → (∀ y : X, g y + Pi.single (M := fun _ ↦ ℝ) x δ y ≤ f y) →
          ∀ y : X, (P^[n₀] g) y + ε₀ * δ ≤ (P^[n₀] f) y := by
  simp only [isNLMCUniformConnectedWithOn_iff]
  exact ⟨fun ⟨hn₀, hε, h⟩ ↦ ⟨hn₀, hε, fun f hf g hg x δ hδ hd y ↦
      h hf hg x δ hδ ((add_pi_single_le_iff hδ).1 hd).1 ((add_pi_single_le_iff hδ).1 hd).2 y⟩,
    fun ⟨hn₀, hε, h⟩ ↦ ⟨hn₀, hε, fun f hf g hg x δ hδ hgf hgx y ↦
      h hf hg x δ hδ ((add_pi_single_le_iff hδ).2 ⟨hgf, hgx⟩) y⟩⟩

/-- Existential uniform connectedness of `P` on `Ω`. -/
@[expose]
def IsNLMCUniformConnectedOn (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) : Prop :=
  ∃ n₀ : ℕ, ∃ ε₀ : ℝ, IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω

theorem isNLMCUniformConnectedOn_def (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsNLMCUniformConnectedOn P Ω = ∃ n₀ : ℕ, ∃ ε₀ : ℝ, IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω :=
  rfl

@[grind =]
theorem isNLMCUniformConnectedOn_iff (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsNLMCUniformConnectedOn P Ω ↔ ∃ n₀ : ℕ, ∃ ε₀ : ℝ, IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω :=
  Iff.rfl

/-- Existential global uniform connectedness of `P` on `X → ℝ`. -/
@[expose]
def IsNLMCUniformConnected (P : (X → ℝ) → (X → ℝ)) : Prop :=
  ∃ n₀ : ℕ, ∃ ε₀ : ℝ, IsNLMCUniformConnectedWith n₀ ε₀ P

theorem isNLMCUniformConnected_def (P : (X → ℝ) → (X → ℝ)) :
    IsNLMCUniformConnected P = ∃ n₀ : ℕ, ∃ ε₀ : ℝ, IsNLMCUniformConnectedWith n₀ ε₀ P := rfl

@[grind =]
theorem isNLMCUniformConnected_iff (P : (X → ℝ) → (X → ℝ)) :
    IsNLMCUniformConnected P ↔ ∃ n₀ : ℕ, ∃ ε₀ : ℝ, IsNLMCUniformConnectedWith n₀ ε₀ P := Iff.rfl

theorem isNLMCUniformConnected_iff_on_univ (P : (X → ℝ) → (X → ℝ)) :
    IsNLMCUniformConnected P ↔ IsNLMCUniformConnectedOn P Set.univ :=
  exists_congr fun n₀ ↦ exists_congr fun ε₀ ↦ isNLMCUniformConnectedWith_iff_on_univ n₀ ε₀ P

theorem IsNLMCUniformConnectedWithOn.isNLMCConnectedOn {n₀ : ℕ} {ε₀ : ℝ}
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (h : IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω) :
    IsNLMCConnectedOn P Ω := by
  rcases h with ⟨hn₀, hε, h⟩
  refine ⟨n₀, hn₀, fun f hf g hg hgf x hx y ↦ ?_⟩
  have hstep := h hf hg x (f x - g x) (sub_pos.2 hx) hgf (by linarith) y
  linarith [mul_pos hε (sub_pos.2 hx)]

theorem IsNLMCUniformConnectedWithOn.iterate_one {n₀ : ℕ} {ε₀ : ℝ}
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (h : IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω) :
    IsNLMCUniformConnectedWithOn 1 ε₀ P^[n₀] Ω :=
  ⟨Nat.one_pos, h.2.1, fun f hf g hg x δ hδ hgf hgx y ↦ by simpa using h.2.2 hf hg x δ hδ hgf hgx y⟩

theorem IsNLMCUniformConnectedWithOn.isCoordStrictMonoOn_iterate {n₀ : ℕ} {ε₀ : ℝ}
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (h : IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω) :
    IsCoordStrictMonoOn P^[n₀] Ω := by
  rcases h with ⟨_, hε, h⟩
  intro f hf g hg hgf x hx
  have hstep := h hf hg x (f x - g x) (sub_pos.2 hx) hgf (by linarith) x
  linarith [mul_pos hε (sub_pos.2 hx)]

theorem IsNLMCConnectedOn.isCoordStrictMonoOn_iterate {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (h : IsNLMCConnectedOn P Ω) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ IsCoordStrictMonoOn P^[n₀] Ω :=
  let ⟨n₀, hn₀, h⟩ := h
  ⟨n₀, hn₀, fun _ hf _ hg hgf x hx ↦ h hf hg hgf x hx x⟩

end OperatorPredicates

/-! ### Non-Expansion and Discrete-Time Nonlinear Markov Chains -/

section NonExpansion

variable {X : Type*} [Fintype X]

/-- $\ell^\infty$ non-expansion of `P` on `Ω ⊆ (X → ℝ)`. -/
@[expose]
def IsSupNonexpansiveOn (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) : Prop :=
  ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → ‖P f - P g‖ ≤ ‖f - g‖

theorem isSupNonexpansiveOn_def (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsSupNonexpansiveOn P Ω = ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → ‖P f - P g‖ ≤ ‖f - g‖ := rfl

@[grind =]
theorem isSupNonexpansiveOn_iff (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsSupNonexpansiveOn P Ω ↔ ∀ ⦃f⦄, f ∈ Ω → ∀ ⦃g⦄, g ∈ Ω → ‖P f - P g‖ ≤ ‖f - g‖ := Iff.rfl

/-- Global $\ell^\infty$ non-expansion of `P` on `X → ℝ`. -/
@[expose]
def IsSupNonexpansive (P : (X → ℝ) → (X → ℝ)) : Prop :=
  ∀ f g : X → ℝ, ‖P f - P g‖ ≤ ‖f - g‖

theorem isSupNonexpansive_def (P : (X → ℝ) → (X → ℝ)) :
    IsSupNonexpansive P = ∀ f g : X → ℝ, ‖P f - P g‖ ≤ ‖f - g‖ := rfl

@[grind =]
theorem isSupNonexpansive_iff (P : (X → ℝ) → (X → ℝ)) :
    IsSupNonexpansive P ↔ ∀ f g : X → ℝ, ‖P f - P g‖ ≤ ‖f - g‖ := Iff.rfl

theorem isSupNonexpansive_iff_on_univ (P : (X → ℝ) → (X → ℝ)) :
    IsSupNonexpansive P ↔ IsSupNonexpansiveOn P Set.univ :=
  ⟨fun h _ _ _ _ ↦ h _ _, fun h _ _ ↦ h trivial trivial⟩

theorem IsSupNonexpansiveOn.lipschitzOnWith {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (h : IsSupNonexpansiveOn P Ω) : LipschitzOnWith 1 P Ω :=
  lipschitzOnWith_iff_dist_le_mul.2 fun _ hf _ hg ↦ by simpa [dist_eq_norm] using h hf hg

theorem IsSupNonexpansiveOn.continuousOn {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (h : IsSupNonexpansiveOn P Ω) : ContinuousOn P Ω :=
  h.lipschitzOnWith.continuousOn

theorem IsSupNonexpansive.lipschitzWith {P : (X → ℝ) → (X → ℝ)} (h : IsSupNonexpansive P) :
    LipschitzWith 1 P :=
  lipschitzWith_iff_dist_le_mul.2 fun f g ↦ by simpa [dist_eq_norm] using h f g

theorem IsSupNonexpansive.continuous {P : (X → ℝ) → (X → ℝ)} (h : IsSupNonexpansive P) :
    Continuous P :=
  h.lipschitzWith.continuous

theorem IsSupNonexpansiveOn.iterate {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hmaps : MapsTo P Ω Ω) (h : IsSupNonexpansiveOn P Ω) :
    ∀ n : ℕ, IsSupNonexpansiveOn P^[n] Ω
  | 0 => fun _ _ _ _ ↦ le_rfl
  | n + 1 => fun _ hf _ hg ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (h (hmaps.iterate n hf) (hmaps.iterate n hg)).trans (h.iterate hmaps n hf hg)

theorem IsSupNonexpansive.iterate {P : (X → ℝ) → (X → ℝ)} (h : IsSupNonexpansive P) (n : ℕ) :
    IsSupNonexpansive P^[n] := by
  rw [isSupNonexpansive_iff_on_univ] at h ⊢
  exact h.iterate (mapsTo_univ P Set.univ) n

/-- Coordinatewise bound for a non-expansive operator on `Ω`. -/
theorem IsSupNonexpansiveOn.abs_sub_le {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (h : IsSupNonexpansiveOn P Ω) {f g : X → ℝ} (hf : f ∈ Ω) (hg : g ∈ Ω) (x : X) :
    |P f x - P g x| ≤ ‖f - g‖ := by
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm (P f - P g) x).trans (h hf hg)

/-- Under $\ell^\infty$ non-expansion on a constant-shift-invariant set `Ω`, the shifted
difference `r ↦ P (f + r · 1) x - r` is antitone on `ℝ`. -/
theorem IsSupNonexpansiveOn.antitone_shift_sub {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsShiftInvariantSet Ω) (h : IsSupNonexpansiveOn P Ω) {f : X → ℝ} (hf : f ∈ Ω) (x : X) :
    Antitone (fun r : ℝ ↦ P (fun y ↦ f y + r) x - r) := by
  intro r₁ r₂ hr
  have hnorm : ‖(fun y ↦ f y + r₂) - (fun y ↦ f y + r₁)‖ ≤ r₂ - r₁ := by
    rw [pi_norm_le_iff_of_nonneg (sub_nonneg.2 hr)]
    intro y
    simp only [Pi.sub_apply, Real.norm_eq_abs, show f y + r₂ - (f y + r₁) = r₂ - r₁ by ring,
      abs_of_nonneg (sub_nonneg.2 hr), le_rfl]
  have habs := (h.abs_sub_le (hΩ.add_const hf r₂) (hΩ.add_const hf r₁) x).trans hnorm
  linarith [(le_abs_self _).trans habs]

/-- Under $\ell^\infty$ non-expansion on a shift-invariant set `Ω`, adding a nonnegative constant
`r ≥ 0` increases `P f` by at most `r` in every coordinate. -/
theorem IsSupNonexpansiveOn.add_const_le {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsShiftInvariantSet Ω) (h : IsSupNonexpansiveOn P Ω) {f : X → ℝ} (hf : f ∈ Ω)
    {r : ℝ} (hr : 0 ≤ r) (x : X) :
    P (fun y ↦ f y + r) x ≤ P f x + r := by
  have hanti := h.antitone_shift_sub hΩ hf x hr
  have h0 : P (fun y ↦ f y + 0) x - 0 = P f x := by simp
  linarith

/-- Under $\ell^\infty$ non-expansion on a shift-invariant set `Ω`, subtracting a nonnegative
constant `r ≥ 0` decreases `P f` by at most `r` in every coordinate. -/
theorem IsSupNonexpansiveOn.sub_const_ge {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsShiftInvariantSet Ω) (h : IsSupNonexpansiveOn P Ω) {f : X → ℝ} (hf : f ∈ Ω)
    {r : ℝ} (hr : 0 ≤ r) (x : X) :
    P f x - r ≤ P (fun y ↦ f y - r) x := by
  have hanti := h.antitone_shift_sub hΩ hf x (neg_nonpos.2 hr)
  have h0 : P (fun y ↦ f y + 0) x - 0 = P f x := by simp
  have hneg : P (fun y ↦ f y + (-r)) x = P (fun y ↦ f y - r) x := by simp [sub_eq_add_neg]
  linarith

/-- A discrete-time nonlinear Markov chain on a subset `Ω ⊆ (X → ℝ)` is a monotone,
$\ell^\infty$-non-expansive self-map of a closed constant-shift-invariant domain `Ω`. -/
@[expose]
def IsNonlinearMarkovChainOn (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) : Prop :=
  IsNLMCDomain Ω ∧ MapsTo P Ω Ω ∧ MonotoneOn P Ω ∧ IsSupNonexpansiveOn P Ω

theorem isNonlinearMarkovChainOn_def (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsNonlinearMarkovChainOn P Ω =
      (IsNLMCDomain Ω ∧ MapsTo P Ω Ω ∧ MonotoneOn P Ω ∧ IsSupNonexpansiveOn P Ω) := rfl

@[grind =]
theorem isNonlinearMarkovChainOn_iff (P : (X → ℝ) → (X → ℝ)) (Ω : Set (X → ℝ)) :
    IsNonlinearMarkovChainOn P Ω ↔
      IsNLMCDomain Ω ∧ MapsTo P Ω Ω ∧ MonotoneOn P Ω ∧ IsSupNonexpansiveOn P Ω := Iff.rfl

/-- A global discrete-time nonlinear Markov chain on `X → ℝ` is a monotone,
$\ell^\infty$-non-expansive self-map of `X → ℝ`. -/
@[expose]
def IsNonlinearMarkovChain (P : (X → ℝ) → (X → ℝ)) : Prop :=
  Monotone P ∧ IsSupNonexpansive P

theorem isNonlinearMarkovChain_def (P : (X → ℝ) → (X → ℝ)) :
    IsNonlinearMarkovChain P = (Monotone P ∧ IsSupNonexpansive P) := rfl

@[simp, grind =]
theorem isNonlinearMarkovChain_iff (P : (X → ℝ) → (X → ℝ)) :
    IsNonlinearMarkovChain P ↔ Monotone P ∧ IsSupNonexpansive P := Iff.rfl

theorem isNonlinearMarkovChain_iff_on_univ (P : (X → ℝ) → (X → ℝ)) :
    IsNonlinearMarkovChain P ↔ IsNonlinearMarkovChainOn P Set.univ := by
  simp [isNonlinearMarkovChain_iff, isNonlinearMarkovChainOn_iff, isShiftInvariantSet_univ,
    monotoneOn_univ, isSupNonexpansive_iff, isSupNonexpansiveOn_iff]

end NonExpansion

/-! ### Centered Orbits and Accumulation Points -/

section CenteredOrbit

variable {X : Type*}

/-- The centered orbit `f_n(y) = (P^[n] f) y - (P^[n] f) x₀` anchored at state `x₀ : X`. -/
@[expose]
def nlmcCenteredOrbit (P : (X → ℝ) → (X → ℝ)) (f : X → ℝ) (x₀ : X) (n : ℕ) : X → ℝ :=
  fun y ↦ (P^[n] f) y - (P^[n] f) x₀

theorem nlmcCenteredOrbit_def (P : (X → ℝ) → (X → ℝ)) (f : X → ℝ) (x₀ : X) (n : ℕ) :
    nlmcCenteredOrbit P f x₀ n = fun y ↦ (P^[n] f) y - (P^[n] f) x₀ := rfl

@[simp, grind =]
theorem nlmcCenteredOrbit_apply (P : (X → ℝ) → (X → ℝ)) (f : X → ℝ) (x₀ : X) (n : ℕ) (y : X) :
    nlmcCenteredOrbit P f x₀ n y = (P^[n] f) y - (P^[n] f) x₀ := rfl

theorem nlmcCenteredOrbit_self (P : (X → ℝ) → (X → ℝ)) (f : X → ℝ) (x₀ : X) (n : ℕ) :
    nlmcCenteredOrbit P f x₀ n x₀ = 0 := sub_self _

theorem nlmcCenteredOrbit_mem {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsShiftInvariantSet Ω) (hmaps : MapsTo P Ω Ω) {f : X → ℝ} (hf : f ∈ Ω)
    (x₀ : X) (n : ℕ) : nlmcCenteredOrbit P f x₀ n ∈ Ω :=
  hΩ.sub_const (hmaps.iterate n hf) _

theorem mapClusterPt_nlmcCenteredOrbit_self {P : (X → ℝ) → (X → ℝ)} {f g : X → ℝ} {x₀ : X}
    (h : MapClusterPt g atTop (nlmcCenteredOrbit P f x₀)) : g x₀ = 0 := by
  have h0 : MapClusterPt (g x₀) atTop (fun n ↦ nlmcCenteredOrbit P f x₀ n x₀) :=
    h.continuousAt_comp (continuous_apply x₀).continuousAt
  simp only [nlmcCenteredOrbit_self] at h0
  by_contra hne
  rcases ((mapClusterPt_iff_frequently.1 h0) _ (isOpen_ne.mem_nhds hne)).exists with ⟨_, hne'⟩
  exact hne' rfl

theorem mapClusterPt_nlmcCenteredOrbit_mem {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω) {f g : X → ℝ} (hf : f ∈ Ω) {x₀ : X}
    (h : MapClusterPt g atTop (nlmcCenteredOrbit P f x₀)) : g ∈ Ω :=
  hΩ.isClosed.mem_of_mapClusterPt h
    (Eventually.of_forall (nlmcCenteredOrbit_mem hΩ.isShiftInvariantSet hmaps hf x₀))

/-- Every finite accumulation point of the uncentered orbit `P^[n] f` (`f ∈ Ω`) lies in the
admissible domain `Ω`. -/
theorem mapClusterPt_iterate_mem {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω) {f g : X → ℝ} (hf : f ∈ Ω)
    (h : MapClusterPt g atTop (fun n ↦ P^[n] f)) : g ∈ Ω :=
  hΩ.isClosed.mem_of_mapClusterPt h (Eventually.of_forall fun n ↦ hmaps.iterate n hf)

/-- Metric characterization of accumulation points at infinity for the centered orbit on a
finite state space. -/
theorem mapClusterPt_nlmcCenteredOrbit_iff [Fintype X] (P : (X → ℝ) → (X → ℝ))
    (f g : X → ℝ) (x₀ : X) :
    MapClusterPt g atTop (nlmcCenteredOrbit P f x₀) ↔
      ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n > N, ‖nlmcCenteredOrbit P f x₀ n - g‖ < ε := by
  rw [mapClusterPt_iff_frequently]
  refine ⟨fun h N ε hε ↦ ?_, fun h s hs ↦ ?_⟩
  · rcases (Filter.frequently_atTop.1 (h (Metric.ball g ε) (Metric.ball_mem_nhds g hε))) (N + 1)
      with ⟨n, hn, hball⟩
    exact ⟨n, Nat.lt_of_succ_le hn, by simpa [Metric.mem_ball, dist_eq_norm] using hball⟩
  · rcases Metric.mem_nhds_iff.1 hs with ⟨ε, hε, hball⟩
    rw [Filter.frequently_atTop]
    intro N
    rcases h N ε hε with ⟨n, hn, hnorm⟩
    exact ⟨n, le_of_lt hn, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)⟩

/-- Metric characterization of finite accumulation points for the uncentered orbit `P^[n] f`
on a finite state space. -/
theorem mapClusterPt_iterate_iff [Fintype X] (P : (X → ℝ) → (X → ℝ)) (f g : X → ℝ) :
    MapClusterPt g atTop (fun n ↦ P^[n] f) ↔
      ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n > N, ‖P^[n] f - g‖ < ε := by
  rw [mapClusterPt_iff_frequently]
  refine ⟨fun h N ε hε ↦ ?_, fun h s hs ↦ ?_⟩
  · rcases (Filter.frequently_atTop.1 (h (Metric.ball g ε) (Metric.ball_mem_nhds g hε))) (N + 1)
      with ⟨n, hn, hball⟩
    exact ⟨n, Nat.lt_of_succ_le hn, by simpa [Metric.mem_ball, dist_eq_norm] using hball⟩
  · rcases Metric.mem_nhds_iff.1 hs with ⟨ε, hε, hball⟩
    rw [Filter.frequently_atTop]
    intro N
    rcases h N ε hε with ⟨n, hn, hnorm⟩
    exact ⟨n, le_of_lt hn, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)⟩

end CenteredOrbit

/-! ### Structural Bridges Between Linear and Nonlinear Operators -/

section StructuralBridges

variable {X : Type*}

/-- A linear operator `K.mulVec` with nonnegative kernel `K : Matrix X X ℝ` is strictly monotone
in corresponding components if and only if its diagonal entries are strictly positive
(laziness). -/
theorem isCoordStrictMono_mulVec_iff [Fintype X] (K : Matrix X X ℝ)
    (hK : ∀ x y : X, 0 ≤ K x y) :
    IsCoordStrictMono K.mulVec ↔ ∀ x : X, 0 < K x x := by
  classical
  constructor
  · intro h x
    have hle : (0 : X → ℝ) ≤ Pi.single (M := fun _ ↦ ℝ) x (1 : ℝ) := fun y ↦ by
      by_cases hy : y = x
      · subst hy; simp
      · simp [Pi.single_eq_of_ne hy]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h hle x (by simp)
  · intro hdiag f g hgf x hx
    have hsub : K.mulVec f x - K.mulVec g x = ∑ y : X, K x y * (f y - g y) := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]
    have hterm : K x x * (f x - g x) ≤ ∑ y : X, K x y * (f y - g y) :=
      Finset.single_le_sum (fun y _ ↦ mul_nonneg (hK x y) (sub_nonneg.2 (hgf y)))
        (Finset.mem_univ x)
    linarith [mul_pos (hdiag x) (sub_pos.2 hx)]

/-- Uniform strict monotonicity implies monotonicity on the domain `Ω`. -/
theorem IsUniformStrictMonoWithOn.monotoneOn {ε₀ : ℝ} {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (h : IsUniformStrictMonoWithOn ε₀ P Ω) : MonotoneOn P Ω :=
  fun _ hg _ hf hgf x ↦
    by linarith [h.2 hf hg hgf x, mul_nonneg (le_of_lt h.1) (sub_nonneg.2 (hgf x))]

/-- Uniform strict monotonicity implies coordinatewise strict monotonicity on `Ω`. -/
theorem IsUniformStrictMonoWithOn.isCoordStrictMonoOn {ε₀ : ℝ} {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (h : IsUniformStrictMonoWithOn ε₀ P Ω) : IsCoordStrictMonoOn P Ω :=
  fun _ hf _ hg hgf x hx ↦ by linarith [h.2 hf hg hgf x, mul_pos h.1 (sub_pos.2 hx)]

theorem IsUniformStrictMonoWith.monotone {ε₀ : ℝ} {P : (X → ℝ) → (X → ℝ)}
    (h : IsUniformStrictMonoWith ε₀ P) : Monotone P := by
  rw [← monotoneOn_univ]
  exact ((isUniformStrictMonoWith_iff_on_univ ε₀ P).1 h).monotoneOn

theorem IsUniformStrictMonoWith.isCoordStrictMono {ε₀ : ℝ} {P : (X → ℝ) → (X → ℝ)}
    (h : IsUniformStrictMonoWith ε₀ P) : IsCoordStrictMono P :=
  (isCoordStrictMono_iff_on_univ P).2
    ((isUniformStrictMonoWith_iff_on_univ ε₀ P).1 h).isCoordStrictMonoOn

/-- Monotonicity and constant additivity preserve additive lower bounds
`g + c · 1 ≤ f ⟹ P g + c · 1 ≤ P f`. -/
theorem IsConstAdditiveOn.add_const_le_of_monotoneOn {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsShiftInvariantSet Ω) (hmono : MonotoneOn P Ω) (hadd : IsConstAdditiveOn P Ω)
    {f g : X → ℝ} (hf : f ∈ Ω) (hg : g ∈ Ω) {c : ℝ} (h : (fun x ↦ g x + c) ≤ f) :
    (fun x ↦ P g x + c) ≤ P f := by
  have hle := hmono (hΩ.add_const hg c) hf h
  rwa [hadd g hg c] at hle

/-- If `0 ∈ Ω`, `0 ≤ P 0`, and `P` is monotone on `Ω`, then `0 ≤ f` implies `0 ≤ P f` for
`f ∈ Ω`. -/
theorem IsConstAdditiveOn.nonneg_of_monotoneOn {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hmono : MonotoneOn P Ω) (h0 : (0 : X → ℝ) ∈ Ω) (hP0 : 0 ≤ P 0)
    {f : X → ℝ} (hf : f ∈ Ω) (hfn : 0 ≤ f) : 0 ≤ P f :=
  hP0.trans (hmono h0 hf hfn)

/-- On a finite state space, monotonicity and constant additivity on a constant-shift-invariant
set `Ω` imply $\ell^\infty$ non-expansion on `Ω`. -/
theorem isSupNonexpansiveOn_of_monotoneOn_isConstAdditiveOn [Fintype X]
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsShiftInvariantSet Ω) (hmono : MonotoneOn P Ω) (hadd : IsConstAdditiveOn P Ω) :
    IsSupNonexpansiveOn P Ω := by
  intro f hf g hg
  set r : ℝ := ‖f - g‖
  have hle₁ : f ≤ fun x ↦ g x + r := fun x ↦ by
    have hx : |f x - g x| ≤ r := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f - g) x
    linarith [(le_abs_self _).trans hx]
  have hle₂ : g ≤ fun x ↦ f x + r := fun x ↦ by
    have hx : |f x - g x| ≤ r := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f - g) x
    linarith [(neg_le_abs _).trans hx]
  have hP₁ : P f ≤ fun x ↦ P g x + r := by
    simpa [hadd g hg r] using hmono hf (hΩ.add_const hg r) hle₁
  have hP₂ : P g ≤ fun x ↦ P f x + r := by
    simpa [hadd f hf r] using hmono hg (hΩ.add_const hf r) hle₂
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (f - g))]
  intro x
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hP₂ x], by linarith [hP₁ x]⟩

/-- Globally on `X → ℝ` (`[Fintype X]`), monotonicity and constant additivity imply
$\ell^\infty$ non-expansion. -/
theorem isSupNonexpansive_of_monotone_isConstAdditive [Fintype X] {P : (X → ℝ) → (X → ℝ)}
    (hmono : Monotone P) (hadd : IsConstAdditive P) : IsSupNonexpansive P := by
  rw [isSupNonexpansive_iff_on_univ]
  exact isSupNonexpansiveOn_of_monotoneOn_isConstAdditiveOn isShiftInvariantSet_univ
    (hmono.monotoneOn Set.univ) ((isConstAdditive_iff_on_univ P).1 hadd)

private theorem iterate_mulVec [Fintype X] [DecidableEq X] (K : Matrix X X ℝ) :
    ∀ (n : ℕ) (f : X → ℝ), (K.mulVec)^[n] f = (K ^ n).mulVec f
  | 0, f => by simp
  | n + 1, f => by
      rw [Function.iterate_succ_apply', iterate_mulVec K n f, pow_succ', Matrix.mulVec_mulVec]

private theorem pow_nonneg_of_nonneg [Fintype X] [DecidableEq X] {K : Matrix X X ℝ}
    (hK : ∀ x y : X, 0 ≤ K x y) : ∀ (n : ℕ) (x y : X), 0 ≤ (K ^ n) x y
  | 0, x, y => by by_cases h : x = y <;> simp [h]
  | n + 1, x, y => by
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hK x z) (pow_nonneg_of_nonneg hK n z y)

/-- A linear operator `K.mulVec` with nonnegative kernel `K : Matrix X X ℝ` is connected
(in the sense of `IsNLMCConnected`) if and only if some positive power `K ^ n₀` has strictly
positive entries everywhere. -/
theorem isNLMCConnected_mulVec_iff [Fintype X] [DecidableEq X] (K : Matrix X X ℝ)
    (hK : ∀ x y : X, 0 ≤ K x y) :
    IsNLMCConnected K.mulVec ↔ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ x y : X, 0 < (K ^ n₀) x y := by
  constructor
  · rintro ⟨n₀, hn₀, h⟩
    refine ⟨n₀, hn₀, fun y x ↦ ?_⟩
    have hle : (0 : X → ℝ) ≤ Pi.single (M := fun _ ↦ ℝ) x (1 : ℝ) := fun z ↦ by
      by_cases hz : z = x <;> simp [hz]
    have hstep := h hle x (by simp) y
    rw [iterate_mulVec, iterate_mulVec] at hstep
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hstep
  · rintro ⟨n₀, hn₀, hpos⟩
    refine ⟨n₀, hn₀, fun f g hgf x hx y ↦ ?_⟩
    rw [iterate_mulVec, iterate_mulVec]
    have hsub : (K ^ n₀).mulVec f y - (K ^ n₀).mulVec g y =
        ∑ z : X, (K ^ n₀) y z * (f z - g z) := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]
    have hterm : (K ^ n₀) y x * (f x - g x) ≤ ∑ z : X, (K ^ n₀) y z * (f z - g z) :=
      Finset.single_le_sum
        (fun z _ ↦ mul_nonneg (pow_nonneg_of_nonneg hK n₀ y z) (sub_nonneg.2 (hgf z)))
        (Finset.mem_univ x)
    linarith [mul_pos (hpos y x) (sub_pos.2 hx)]

/-- A finite accumulation point `g` of the uncentered orbit `P^[n] f` induces the accumulation
point `y ↦ g y - g x₀` of the centered orbit `nlmcCenteredOrbit P f x₀`. -/
theorem mapClusterPt_nlmcCenteredOrbit_of_mapClusterPt_iterate {P : (X → ℝ) → (X → ℝ)}
    {f g : X → ℝ} (x₀ : X) (h : MapClusterPt g atTop (fun n ↦ P^[n] f)) :
    MapClusterPt (fun y ↦ g y - g x₀) atTop (nlmcCenteredOrbit P f x₀) :=
  h.continuousAt_comp
    (continuous_pi fun y ↦ (continuous_apply y).sub (continuous_apply x₀)).continuousAt

/-- Log-exp Perron conjugation of a linear kernel `K : Matrix X X ℝ`: if `u > 0` is an
eigenvector of `K.mulVec` with eigenvalue `lam > 0`, then `f ↦ log (K.mulVec (exp ∘ f))` shifts
`log ∘ u` by the constant `log lam`. -/
theorem logExpConjugate_log_eigenvector [Fintype X] (K : Matrix X X ℝ) {u : X → ℝ}
    (hu : ∀ x : X, 0 < u x) {lam : ℝ} (hlam : 0 < lam) (heig : K.mulVec u = lam • u) :
    (fun x ↦ Real.log (K.mulVec (fun y ↦ Real.exp (Real.log (u y))) x)) =
      fun x ↦ Real.log lam + Real.log (u x) := by
  ext x
  have hexp : (fun y ↦ Real.exp (Real.log (u y))) = u := by ext y; exact Real.exp_log (hu y)
  rw [hexp, heig, Pi.smul_apply, smul_eq_mul, Real.log_mul (ne_of_gt hlam) (ne_of_gt (hu x))]

end StructuralBridges

/-! ### Non-Vacuity and Non-Tautology Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- The uniform averaging operator on `Fin 2 → ℝ`, serving as a nontrivial witness satisfying
all nonlinear Markov chain, uniform monotonicity, constant additivity, and uniform connectedness
properties. -/
@[expose]
noncomputable def finTwoAvg (f : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun _ ↦ (f 0 + f 1) / 2

theorem finTwoAvg_def (f : Fin 2 → ℝ) : finTwoAvg f = fun _ ↦ (f 0 + f 1) / 2 := rfl

@[simp, grind =]
theorem finTwoAvg_apply (f : Fin 2 → ℝ) (i : Fin 2) : finTwoAvg f i = (f 0 + f 1) / 2 := rfl

theorem isUniformStrictMonoWith_finTwoAvg : IsUniformStrictMonoWith (1 / 2) finTwoAvg := by
  refine ⟨by norm_num, fun f g hgf i ↦ ?_⟩
  have h0 : g 0 ≤ f 0 := hgf 0
  have h1 : g 1 ≤ f 1 := hgf 1
  fin_cases i
  · change (g 0 + g 1) / 2 + 1 / 2 * (f 0 - g 0) ≤ (f 0 + f 1) / 2; linarith
  · change (g 0 + g 1) / 2 + 1 / 2 * (f 1 - g 1) ≤ (f 0 + f 1) / 2; linarith

theorem isConstAdditive_finTwoAvg : IsConstAdditive finTwoAvg := fun f c ↦ by
  ext i; simp only [finTwoAvg_apply]; ring

theorem isNonlinearMarkovChain_finTwoAvg : IsNonlinearMarkovChain finTwoAvg :=
  ⟨isUniformStrictMonoWith_finTwoAvg.monotone,
    isSupNonexpansive_of_monotone_isConstAdditive isUniformStrictMonoWith_finTwoAvg.monotone
      isConstAdditive_finTwoAvg⟩

theorem isNLMCUniformConnectedWith_finTwoAvg :
    IsNLMCUniformConnectedWith 1 (1 / 2) finTwoAvg := by
  refine ⟨Nat.one_pos, by norm_num, fun f g x δ _ hgf hgx y ↦ ?_⟩
  simp only [Function.iterate_one, finTwoAvg_apply]
  have h0 : g 0 ≤ f 0 := hgf 0
  have h1 : g 1 ≤ f 1 := hgf 1
  fin_cases x <;> dsimp at hgx <;> linarith

theorem isNLMCUniformConnected_finTwoAvg : IsNLMCUniformConnected finTwoAvg :=
  ⟨1, 1 / 2, isNLMCUniformConnectedWith_finTwoAvg⟩

theorem isNLMCConnected_finTwoAvg : IsNLMCConnected finTwoAvg :=
  (isNLMCConnected_iff_on_univ finTwoAvg).2
    ((isNLMCUniformConnectedWith_iff_on_univ 1 (1 / 2) finTwoAvg).1
      isNLMCUniformConnectedWith_finTwoAvg).isNLMCConnectedOn

/-- Negative witness: the nonnegative orthant in `Fin 2 → ℝ` is not shift-invariant. -/
theorem not_isShiftInvariantSet_Ici_zero :
    ¬ IsShiftInvariantSet (Set.Ici (0 : Fin 2 → ℝ)) := fun h ↦ by
  have h0 := h 0 (Set.mem_Ici.mpr le_rfl) (-1) 0
  norm_num at h0

/-- Negative witness: negation on `Fin 2 → ℝ` is not monotone and hence not a nonlinear
Markov chain. -/
theorem not_isNonlinearMarkovChain_neg :
    ¬ IsNonlinearMarkovChain (fun f : Fin 2 → ℝ ↦ -f) := fun h ↦ by
  have hstep := h.1 (fun _ ↦ by norm_num : (0 : Fin 2 → ℝ) ≤ fun _ ↦ (1 : ℝ)) 0
  norm_num at hstep

/-- Negative witness: multiplication by `2` on `Fin 2 → ℝ` is not $\ell^\infty$ non-expansive. -/
theorem not_isSupNonexpansive_two_mul :
    ¬ IsSupNonexpansive (fun f : Fin 2 → ℝ ↦ fun i ↦ 2 * f i) := fun h ↦ by
  have hstep := h (fun _ ↦ (1 : ℝ)) 0
  have hle : (2 : ℝ) ≤ ‖(fun _ : Fin 2 ↦ 2 * (1 : ℝ)) - (fun _ : Fin 2 ↦ 2 * (0 : ℝ))‖ := by
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm ((fun _ : Fin 2 ↦ 2 * (1 : ℝ)) - (fun _ : Fin 2 ↦ 2 * (0 : ℝ))) 0
  have h1 : ‖(fun _ : Fin 2 ↦ (1 : ℝ)) - 0‖ ≤ 1 := by
    rw [sub_zero, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro _; norm_num
  change ‖(fun _ : Fin 2 ↦ 2 * (1 : ℝ)) - (fun _ : Fin 2 ↦ 2 * (0 : ℝ))‖ ≤
    ‖(fun _ : Fin 2 ↦ (1 : ℝ)) - 0‖ at hstep
  linarith

/-- Negative witness: multiplication by `2` on `Fin 2 → ℝ` is not constant-additive. -/
theorem not_isConstAdditive_two_mul :
    ¬ IsConstAdditive (fun f : Fin 2 → ℝ ↦ fun i ↦ 2 * f i) := fun h ↦ by
  have hstep := congr_fun (h 0 1) 0
  norm_num at hstep

/-- Negative witness: swapping the two coordinates of `Fin 2 → ℝ` is not strictly monotone in
corresponding components. -/
theorem not_isCoordStrictMono_finTwoSwap :
    ¬ IsCoordStrictMono (fun f : Fin 2 → ℝ ↦ fun i ↦ f (1 - i)) := fun h ↦ by
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hle : (0 : Fin 2 → ℝ) ≤ f := fun i ↦ by fin_cases i <;> simp [f]
  have hstep := h hle 0 (by simp [f])
  simp [f] at hstep

/-- Negative witness: the identity on `Fin 2 → ℝ` is uniformly strictly monotone and constant
additive, yet not connected. -/
theorem not_isNLMCConnected_id :
    ¬ IsNLMCConnected (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) := by
  rintro ⟨n₀, _, h⟩
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hle : (0 : Fin 2 → ℝ) ≤ f := fun i ↦ by fin_cases i <;> simp [f]
  have hstep := h hle 0 (by simp [f]) 1
  simp [f] at hstep

end Witnesses

end PaperLib.Dynamics
