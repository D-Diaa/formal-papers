module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Locally Finite Infinite Conductance Networks, Energy, Flows, and Thomson's Principle

Extends finite electrical network theory (`PaperLib.Probability.RandomWalk.ElectricalNetwork`)
to locally finite conductance networks `c : V → V → ℝ≥0` on arbitrary and countable vertex types
`V`. Develops the discrete Laplacian, harmonic functions, the Liouville property, Dirichlet energy
of finitely supported potentials, effective conductance to infinity, unit flows to infinity and
Thomson's Cauchy–Schwarz lower bound, the summable-resistance ray criterion, and the locally
finite conductance Markov kernel.

## Main declarations

- `ProbabilityTheory.IsLocallyFiniteConductance`, `ProbabilityTheory.infVertexConductance`,
  `ProbabilityTheory.conductanceSupportGraph`, `ProbabilityTheory.discreteLaplacian`,
  `ProbabilityTheory.IsDiscreteHarmonic`, `ProbabilityTheory.HasLiouvilleProperty`: locally finite
  conductance networks, vertex conductances, support graphs, discrete Laplacian, harmonic
  functions, and the Liouville property.
- `ProbabilityTheory.infNetworkEnergy`, `ProbabilityTheory.effectiveConductanceInf`,
  `ProbabilityTheory.IsUnitFlowToInf`, `ProbabilityTheory.flowEnergy`,
  `ProbabilityTheory.inv_le_effectiveConductanceInf_of_isUnitFlowToInf`,
  `ProbabilityTheory.pos_effectiveConductanceInf_of_ray_summable`: Dirichlet energy, variational
  effective conductance to infinity, unit flows, Thomson's energy lower bound, and the ray-flow
  positivity criterion.
- `ProbabilityTheory.infConductanceKernel`, `ProbabilityTheory.infConductanceKernel_apply`,
  `ProbabilityTheory.instIsMarkovKernelInfConductanceKernel`,
  `ProbabilityTheory.infConductanceKernel_apply_singleton_of_pos`,
  `ProbabilityTheory.infConductanceKernel_real_singleton_of_pos`: locally finite conductance Markov
  kernel and its single-step transition probabilities.
- `ProbabilityTheory.isLocallyFiniteConductance_unitHalfLine_nat`,
  `ProbabilityTheory.not_isLocallyFiniteConductance_const_one_nat`,
  `ProbabilityTheory.not_isDiscreteHarmonic_unitHalfLine_indicator_nat`,
  `ProbabilityTheory.not_hasLiouvilleProperty_natPair`,
  `ProbabilityTheory.not_isUnitFlowToInf_zero_nat`: positive and negative `[Nontrivial]` witnesses
  on `ℕ`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Locally finite conductance networks, support graph, and discrete Laplacian -/

section LocallyFiniteDefs

/-- A **locally finite conductance network** on a vertex type `V` is a symmetric nonnegative
edge-weight kernel `c : V → V → ℝ≥0` whose outgoing support `Function.support (c x)` is finite at
every vertex `x : V`. -/
def IsLocallyFiniteConductance {V : Type*} (c : V → V → ℝ≥0) : Prop :=
  IsConductanceNetwork c ∧ ∀ x, (Function.support (c x)).Finite

/-- Definitional expansion of `IsLocallyFiniteConductance`. -/
theorem isLocallyFiniteConductance_def {V : Type*} (c : V → V → ℝ≥0) :
    IsLocallyFiniteConductance c ↔
      IsConductanceNetwork c ∧ ∀ x, (Function.support (c x)).Finite := by rfl

/-- Characterization of `IsLocallyFiniteConductance`. -/
@[simp, grind =]
theorem isLocallyFiniteConductance_iff {V : Type*} {c : V → V → ℝ≥0} :
    IsLocallyFiniteConductance c ↔
      IsConductanceNetwork c ∧ ∀ x, (Function.support (c x)).Finite := by rfl

/-- Symmetry of edge weights in a locally finite conductance network. -/
theorem IsLocallyFiniteConductance.symm {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (x y : V) : c x y = c y x :=
  hc.1.symm x y

/-- Finite outgoing support at every vertex of a locally finite conductance network. -/
theorem IsLocallyFiniteConductance.finite_support {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (x : V) : (Function.support (c x)).Finite :=
  hc.2 x

/-- The **vertex conductance** `π_c(x) = ∑ᶠ y, (c x y : ℝ)` of a conductance kernel
`c : V → V → ℝ≥0` at a vertex `x : V`. -/
noncomputable def infVertexConductance {V : Type*} (c : V → V → ℝ≥0) (x : V) : ℝ :=
  ∑ᶠ y : V, (c x y : ℝ)

/-- Definitional expansion of `infVertexConductance`. -/
theorem infVertexConductance_def {V : Type*} (c : V → V → ℝ≥0) (x : V) :
    infVertexConductance c x = ∑ᶠ y : V, (c x y : ℝ) := by rfl

/-- Vertex conductance is nonnegative. -/
theorem infVertexConductance_nonneg {V : Type*} (c : V → V → ℝ≥0) (x : V) :
    0 ≤ infVertexConductance c x :=
  finsum_nonneg fun _ ↦ NNReal.coe_nonneg _

/-- Evaluation of `infVertexConductance c x` as a finite sum over any finset containing
`Function.support (c x)`. -/
theorem infVertexConductance_eq_sum {V : Type*} (c : V → V → ℝ≥0) (x : V) {s : Finset V}
    (hs : Function.support (c x) ⊆ (s : Set V)) :
    infVertexConductance c x = ∑ y ∈ s, (c x y : ℝ) := by
  rw [infVertexConductance_def]
  exact finsum_eq_sum_of_support_subset _ fun y hy ↦
    hs (by simpa [Function.mem_support] using hy)

/-- When `Function.support (c x)` is finite, `infVertexConductance c x = 0` iff all incident edge
conductances from `x` vanish. -/
theorem infVertexConductance_eq_zero_iff {V : Type*} (c : V → V → ℝ≥0) (x : V)
    (hfin : (Function.support (c x)).Finite) :
    infVertexConductance c x = 0 ↔ ∀ y, c x y = 0 := by
  rw [infVertexConductance_eq_sum c x hfin.coe_toFinset.ge,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ NNReal.coe_nonneg _)]
  refine ⟨fun h y ↦ ?_, fun h y _ ↦ by simp [h y]⟩
  by_contra hne
  exact hne (NNReal.coe_eq_zero.mp (h y (hfin.mem_toFinset.mpr
    (by simpa [Function.mem_support] using hne))))

/-- Each incident conductance `(c x y : ℝ)` is bounded above by `infVertexConductance c x` when
`Function.support (c x)` is finite. -/
theorem le_infVertexConductance {V : Type*} (c : V → V → ℝ≥0) {x : V}
    (hfin : (Function.support (c x)).Finite) (y : V) :
    (c x y : ℝ) ≤ infVertexConductance c x := by
  classical
  have hsub : Function.support (c x) ⊆ (insert y hfin.toFinset : Finset V) := fun z hz ↦
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hz))
  rw [infVertexConductance_eq_sum c x hsub]
  exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_insert_self y _)

/-- The **conductance support graph** of `c : V → V → ℝ≥0`, joining distinct vertices `x ≠ y`
whenever `0 < c x y ∨ 0 < c y x`. -/
def conductanceSupportGraph {V : Type*} (c : V → V → ℝ≥0) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (0 < c x y ∨ 0 < c y x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `conductanceSupportGraph c`. -/
@[simp, grind =]
theorem conductanceSupportGraph_adj {V : Type*} (c : V → V → ℝ≥0) (x y : V) :
    (conductanceSupportGraph c).Adj x y ↔ x ≠ y ∧ (0 < c x y ∨ 0 < c y x) := by rfl

/-- The **discrete Laplacian** `(Δ_c f)(x) = ∑ᶠ y, c(x, y) * (f y - f x)`. -/
noncomputable def discreteLaplacian {V : Type*} (c : V → V → ℝ≥0) (f : V → ℝ) (x : V) : ℝ :=
  ∑ᶠ y : V, (c x y : ℝ) * (f y - f x)

/-- Definitional expansion of `discreteLaplacian`. -/
theorem discreteLaplacian_def {V : Type*} (c : V → V → ℝ≥0) (f : V → ℝ) (x : V) :
    discreteLaplacian c f x = ∑ᶠ y : V, (c x y : ℝ) * (f y - f x) := by rfl

private lemma hasFiniteSupport_mul_sub {V : Type*} {c : V → V → ℝ≥0} {x : V}
    (hfin : (Function.support (c x)).Finite) (f : V → ℝ) :
    (Function.support fun y ↦ (c x y : ℝ) * (f y - f x)).Finite :=
  hfin.subset fun y hy ↦ by
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, NNReal.coe_eq_zero] at hy ⊢
    exact hy.1

/-- The discrete Laplacian of a constant function vanishes everywhere. -/
@[simp]
theorem discreteLaplacian_const {V : Type*} (c : V → V → ℝ≥0) (r : ℝ) (x : V) :
    discreteLaplacian c (fun _ ↦ r) x = 0 := by simp [discreteLaplacian_def]

/-- Adding a constant leaves `discreteLaplacian c` unchanged. -/
theorem discreteLaplacian_add_const {V : Type*} (c : V → V → ℝ≥0) (f : V → ℝ) (r : ℝ) (x : V) :
    discreteLaplacian c (fun y ↦ f y + r) x = discreteLaplacian c f x := by
  simp [discreteLaplacian_def]

/-- Additivity of `discreteLaplacian c` at vertices with finite outgoing conductance support. -/
theorem discreteLaplacian_add {V : Type*} {c : V → V → ℝ≥0} {x : V}
    (hfin : (Function.support (c x)).Finite) (f g : V → ℝ) :
    discreteLaplacian c (f + g) x = discreteLaplacian c f x + discreteLaplacian c g x := by
  rw [discreteLaplacian_def, discreteLaplacian_def, discreteLaplacian_def,
    ← finsum_add_distrib (hasFiniteSupport_mul_sub hfin f) (hasFiniteSupport_mul_sub hfin g)]
  exact finsum_congr fun y ↦ by simp only [Pi.add_apply]; ring

/-- Scalar linearity of `discreteLaplacian c`. -/
theorem discreteLaplacian_smul {V : Type*} (c : V → V → ℝ≥0) (r : ℝ) (f : V → ℝ) (x : V) :
    discreteLaplacian c (r • f) x = r * discreteLaplacian c f x := by
  rw [discreteLaplacian_def, discreteLaplacian_def, ← smul_eq_mul, smul_finsum]
  exact finsum_congr fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Subtraction linearity of `discreteLaplacian c` at vertices with finite outgoing support. -/
theorem discreteLaplacian_sub {V : Type*} {c : V → V → ℝ≥0} {x : V}
    (hfin : (Function.support (c x)).Finite) (f g : V → ℝ) :
    discreteLaplacian c (f - g) x = discreteLaplacian c f x - discreteLaplacian c g x := by
  have heq : f - g = f + (-1 : ℝ) • g := funext fun y ↦ by simp [sub_eq_add_neg]
  rw [heq, discreteLaplacian_add hfin, discreteLaplacian_smul]; ring

/-- A function `f : V → ℝ` is **discrete harmonic** for `c` if `discreteLaplacian c f x = 0` at
every vertex `x : V`. -/
def IsDiscreteHarmonic {V : Type*} (c : V → V → ℝ≥0) (f : V → ℝ) : Prop :=
  ∀ x, discreteLaplacian c f x = 0

/-- Definitional expansion of `IsDiscreteHarmonic`. -/
theorem isDiscreteHarmonic_def {V : Type*} (c : V → V → ℝ≥0) (f : V → ℝ) :
    IsDiscreteHarmonic c f ↔ ∀ x, discreteLaplacian c f x = 0 := by rfl

/-- Characterization of `IsDiscreteHarmonic`. -/
@[simp, grind =]
theorem isDiscreteHarmonic_iff {V : Type*} {c : V → V → ℝ≥0} {f : V → ℝ} :
    IsDiscreteHarmonic c f ↔ ∀ x, discreteLaplacian c f x = 0 := by rfl

/-- Every constant function is discrete harmonic. -/
theorem isDiscreteHarmonic_const {V : Type*} (c : V → V → ℝ≥0) (r : ℝ) :
    IsDiscreteHarmonic c (fun _ ↦ r) := fun x ↦ discreteLaplacian_const c r x

/-- Adding a constant preserves discrete harmonicity. -/
theorem IsDiscreteHarmonic.add_const {V : Type*} {c : V → V → ℝ≥0} {f : V → ℝ}
    (hf : IsDiscreteHarmonic c f) (r : ℝ) :
    IsDiscreteHarmonic c (fun x ↦ f x + r) := fun x ↦ by
  rw [discreteLaplacian_add_const, hf x]

/-- Scalar multiples of discrete harmonic functions are discrete harmonic. -/
theorem IsDiscreteHarmonic.smul {V : Type*} {c : V → V → ℝ≥0} {f : V → ℝ}
    (hf : IsDiscreteHarmonic c f) (r : ℝ) :
    IsDiscreteHarmonic c (r • f) := fun x ↦ by rw [discreteLaplacian_smul, hf x, mul_zero]

/-- On a locally finite conductance network, sums of discrete harmonic functions are harmonic. -/
theorem IsDiscreteHarmonic.add {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {f g : V → ℝ}
    (hf : IsDiscreteHarmonic c f) (hg : IsDiscreteHarmonic c g) :
    IsDiscreteHarmonic c (f + g) := fun x ↦ by
  rw [discreteLaplacian_add (hc.finite_support x), hf x, hg x, add_zero]

/-- On a locally finite conductance network, differences of discrete harmonic functions are
harmonic. -/
theorem IsDiscreteHarmonic.sub {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {f g : V → ℝ}
    (hf : IsDiscreteHarmonic c f) (hg : IsDiscreteHarmonic c g) :
    IsDiscreteHarmonic c (f - g) := fun x ↦ by
  rw [discreteLaplacian_sub (hc.finite_support x), hf x, hg x, sub_zero]

/-- A conductance network `c : V → V → ℝ≥0` has the **Liouville property** if every bounded
discrete harmonic function is constant. -/
def HasLiouvilleProperty {V : Type*} (c : V → V → ℝ≥0) : Prop :=
  ∀ f : V → ℝ, IsDiscreteHarmonic c f → Bornology.IsBounded (Set.range f) → ∀ x y, f x = f y

/-- Definitional expansion of `HasLiouvilleProperty`. -/
theorem hasLiouvilleProperty_def {V : Type*} (c : V → V → ℝ≥0) :
    HasLiouvilleProperty c ↔
      ∀ f : V → ℝ, IsDiscreteHarmonic c f → Bornology.IsBounded (Set.range f) →
        ∀ x y, f x = f y := by rfl

/-- Characterization of `HasLiouvilleProperty`. -/
@[simp, grind =]
theorem hasLiouvilleProperty_iff {V : Type*} {c : V → V → ℝ≥0} :
    HasLiouvilleProperty c ↔
      ∀ f : V → ℝ, IsDiscreteHarmonic c f → Bornology.IsBounded (Set.range f) →
        ∀ x y, f x = f y := by rfl

end LocallyFiniteDefs

/-! ### Dirichlet energy, effective conductance to infinity, and Thomson's principle -/

section EnergyAndFlows

/-- The **Dirichlet energy** `(1 / 2) * ∑ᶠ x, ∑ᶠ y, c(x, y) * (f x - f y) ^ 2` of a potential
`f : V → ℝ` on a conductance network `c : V → V → ℝ≥0`. -/
noncomputable def infNetworkEnergy {V : Type*} (c : V → V → ℝ≥0) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ᶠ x : V, ∑ᶠ y : V, (c x y : ℝ) * (f x - f y) ^ 2

/-- Definitional expansion of `infNetworkEnergy`. -/
theorem infNetworkEnergy_def {V : Type*} (c : V → V → ℝ≥0) (f : V → ℝ) :
    infNetworkEnergy c f =
      (1 / 2 : ℝ) * ∑ᶠ x : V, ∑ᶠ y : V, (c x y : ℝ) * (f x - f y) ^ 2 := by rfl

/-- Dirichlet energy `infNetworkEnergy c f` is always nonnegative. -/
theorem infNetworkEnergy_nonneg {V : Type*} (c : V → V → ℝ≥0) (f : V → ℝ) :
    0 ≤ infNetworkEnergy c f :=
  mul_nonneg (by positivity)
    (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))

/-- On a locally finite conductance network, if `S` is a finset containing `Function.support f`
and every `c`-neighbor of every point of `Function.support f`, then `infNetworkEnergy c f` equals
the finite double sum `(1 / 2) * ∑ x ∈ S, ∑ y ∈ S, c(x, y) * (f x - f y) ^ 2`. -/
theorem infNetworkEnergy_eq_half_sum_of_support_subset {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {f : V → ℝ} {S : Finset V}
    (hS : Function.support f ⊆ (S : Set V))
    (hnb : ∀ x ∈ Function.support f, Function.support (c x) ⊆ (S : Set V)) :
    infNetworkEnergy c f =
      (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2 := by
  classical
  rw [infNetworkEnergy_def]; congr 1
  have hzero : ∀ x y : V, x ∉ S ∨ y ∉ S → (c x y : ℝ) * (f x - f y) ^ 2 = 0 := by
    intro x y hxy
    by_cases hfx : f x = 0
    · by_cases hfy : f y = 0
      · simp [hfx, hfy]
      · have hyf : y ∈ Function.support f := by simpa [Function.mem_support] using hfy
        have hxS : x ∉ S := hxy.resolve_right (not_not.mpr (hS hyf))
        have hcyx : c y x = 0 := by
          by_contra hne; exact hxS (hnb y hyf (by simpa [Function.mem_support] using hne))
        rw [hc.symm x y, hcyx]; simp
    · have hxf : x ∈ Function.support f := by simpa [Function.mem_support] using hfx
      have hyS : y ∉ S := hxy.resolve_left (not_not.mpr (hS hxf))
      have hcxy : c x y = 0 := by
        by_contra hne; exact hyS (hnb x hxf (by simpa [Function.mem_support] using hne))
      rw [hcxy]; simp
  have hinner : ∀ x : V,
      (∑ᶠ y : V, (c x y : ℝ) * (f x - f y) ^ 2) =
        if x ∈ S then ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2 else 0 := fun x ↦ by
    by_cases hxS : x ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxS h]
      exact finsum_eq_sum_of_support_subset _ fun y hy ↦ by
        by_contra hyS; exact hy (hzero x y (Or.inr hyS))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxS]
      exact finsum_eq_zero_of_forall_eq_zero fun y ↦ hzero x y (Or.inl hxS)
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun x hx ↦ by
    by_contra hxS
    exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hxS (Finset.mem_coe.mpr h'))))]
  exact Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- The **effective conductance to infinity** from a vertex `a : V` is the infimum of Dirichlet
energies over finitely supported potentials `f : V → ℝ` normalized by `f a = 1`. -/
noncomputable def effectiveConductanceInf {V : Type*} (c : V → V → ℝ≥0) (a : V) : ℝ :=
  sInf {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧ e = infNetworkEnergy c f}

/-- Definitional expansion of `effectiveConductanceInf`. -/
theorem effectiveConductanceInf_def {V : Type*} (c : V → V → ℝ≥0) (a : V) :
    effectiveConductanceInf c a =
      sInf {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧
        e = infNetworkEnergy c f} := by rfl

private lemma effectiveConductanceInf_set_nonempty {V : Type*} (c : V → V → ℝ≥0) (a : V) :
    {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧
      e = infNetworkEnergy c f}.Nonempty := by
  classical
  refine ⟨_, fun x ↦ if x = a then 1 else 0, by simp, (Set.finite_singleton a).subset fun x hx ↦ ?_,
    rfl⟩
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx
  exact Set.mem_singleton_iff.mpr hx

private lemma effectiveConductanceInf_set_bddBelow {V : Type*} (c : V → V → ℝ≥0) (a : V) :
    BddBelow {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧
      e = infNetworkEnergy c f} :=
  ⟨0, by rintro _ ⟨f, -, -, rfl⟩; exact infNetworkEnergy_nonneg c f⟩

/-- Effective conductance to infinity is nonnegative. -/
theorem effectiveConductanceInf_nonneg {V : Type*} (c : V → V → ℝ≥0) (a : V) :
    0 ≤ effectiveConductanceInf c a :=
  le_csInf (effectiveConductanceInf_set_nonempty c a)
    (by rintro _ ⟨f, -, -, rfl⟩; exact infNetworkEnergy_nonneg c f)

/-- Every finitely supported potential `f` with `f a = 1` bounds `effectiveConductanceInf c a`
above by its Dirichlet energy `infNetworkEnergy c f`. -/
theorem effectiveConductanceInf_le_infNetworkEnergy {V : Type*} (c : V → V → ℝ≥0) {a : V}
    {f : V → ℝ} (hfa : f a = 1) (hfin : (Function.support f).Finite) :
    effectiveConductanceInf c a ≤ infNetworkEnergy c f :=
  csInf_le (effectiveConductanceInf_set_bddBelow c a) ⟨f, hfa, hfin, rfl⟩

/-- If there is a sequence of finitely supported potentials `f n` with `f n a = 1` whose Dirichlet
energies converge to `0`, then `effectiveConductanceInf c a = 0`. -/
theorem effectiveConductanceInf_eq_zero_of_tendsto {V : Type*} (c : V → V → ℝ≥0) {a : V}
    {f : ℕ → V → ℝ} (hfa : ∀ n, f n a = 1) (hfin : ∀ n, (Function.support (f n)).Finite)
    (htend : Filter.Tendsto (fun n ↦ infNetworkEnergy c (f n)) Filter.atTop (nhds 0)) :
    effectiveConductanceInf c a = 0 :=
  le_antisymm
    (ge_of_tendsto' htend fun n ↦ effectiveConductanceInf_le_infNetworkEnergy c (hfa n) (hfin n))
    (effectiveConductanceInf_nonneg c a)

/-- A **unit flow from `a` to infinity** on `c : V → V → ℝ≥0` is an antisymmetric edge function
supported on positive-conductance edges with net divergence `1` at `a` and `0` everywhere else. -/
def IsUnitFlowToInf {V : Type*} (c : V → V → ℝ≥0) (a : V) (flow : V → V → ℝ) : Prop :=
  (∀ x y, flow x y = -flow y x) ∧ (∀ x y, c x y = 0 → flow x y = 0) ∧
  (∑ᶠ y, flow a y = 1) ∧ (∀ x, x ≠ a → ∑ᶠ y, flow x y = 0)

/-- Definitional expansion of `IsUnitFlowToInf`. -/
theorem isUnitFlowToInf_def {V : Type*} (c : V → V → ℝ≥0) (a : V) (flow : V → V → ℝ) :
    IsUnitFlowToInf c a flow ↔
      (∀ x y, flow x y = -flow y x) ∧ (∀ x y, c x y = 0 → flow x y = 0) ∧
      (∑ᶠ y, flow a y = 1) ∧ (∀ x, x ≠ a → ∑ᶠ y, flow x y = 0) := by rfl

/-- Characterization of `IsUnitFlowToInf`. -/
@[simp, grind =]
theorem isUnitFlowToInf_iff {V : Type*} {c : V → V → ℝ≥0} {a : V} {flow : V → V → ℝ} :
    IsUnitFlowToInf c a flow ↔
      (∀ x y, flow x y = -flow y x) ∧ (∀ x y, c x y = 0 → flow x y = 0) ∧
      (∑ᶠ y, flow a y = 1) ∧ (∀ x, x ≠ a → ∑ᶠ y, flow x y = 0) := by rfl

/-- The **extended energy** `(1 / 2) * ∑' (x, y), flow(x, y)^2 / c(x, y)` of a flow
`flow : V → V → ℝ` on a conductance network `c : V → V → ℝ≥0`. -/
noncomputable def flowEnergy {V : Type*} (c : V → V → ℝ≥0) (flow : V → V → ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∑' p : V × V,
    if (c p.1 p.2 : ℝ) = 0 then 0 else ENNReal.ofReal ((flow p.1 p.2) ^ 2 / (c p.1 p.2 : ℝ))

/-- Definitional expansion of `flowEnergy`. -/
theorem flowEnergy_def {V : Type*} (c : V → V → ℝ≥0) (flow : V → V → ℝ) :
    flowEnergy c flow = (1 / 2 : ℝ≥0∞) * ∑' p : V × V,
      if (c p.1 p.2 : ℝ) = 0 then 0 else ENNReal.ofReal ((flow p.1 p.2) ^ 2 / (c p.1 p.2 : ℝ)) := by
  rfl

/-- **Thomson's principle (Cauchy–Schwarz energy lower bound).** On a locally finite conductance
network `c`, if `flow` is a unit flow from `a` to infinity of finite energy at most `E > 0`, then
`E⁻¹ ≤ effectiveConductanceInf c a`. -/
theorem inv_le_effectiveConductanceInf_of_isUnitFlowToInf {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {a : V} {flow : V → V → ℝ}
    (hflow : IsUnitFlowToInf c a flow) {E : ℝ} (hEpos : 0 < E)
    (hE : flowEnergy c flow ≤ ENNReal.ofReal E) :
    E⁻¹ ≤ effectiveConductanceInf c a := by
  classical
  refine le_csInf (effectiveConductanceInf_set_nonempty c a) ?_
  rintro _ ⟨f, hfa, hf_fin, rfl⟩
  let A : Finset V := insert a hf_fin.toFinset
  let S : Finset V := A ∪ A.biUnion fun x ↦ (hc.finite_support x).toFinset
  have haS : a ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self a _)
  have hS_supp : Function.support f ⊆ (S : Set V) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (hf_fin.mem_toFinset.mpr hx)))
  have hS_nb : ∀ x ∈ Function.support f, Function.support (c x) ⊆ (S : Set V) := fun x hx y hy ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, Finset.mem_insert_of_mem (hf_fin.mem_toFinset.mpr hx),
        (hc.finite_support x).mem_toFinset.mpr hy⟩))
  have hflow_div : ∀ x ∈ Function.support f, ∑ y ∈ S, flow x y = if x = a then 1 else 0 := by
    intro x hx
    have hsupp_fl : Function.support (flow x) ⊆ (S : Set V) := fun y hy ↦ hS_nb x hx (by
      by_contra h0; exact hy (hflow.2.1 x y (by simpa [Function.mem_support] using h0)))
    rw [← finsum_eq_sum_of_support_subset (flow x) hsupp_fl]
    by_cases hxa : x = a <;> simp [hxa, hflow.2.2.1, hflow.2.2.2]
  have hsum_id : ∑ p ∈ S ×ˢ S, flow p.1 p.2 * (f p.1 - f p.2) = 2 := by
    rw [Finset.sum_product]
    have hsplit : ∑ x ∈ S, ∑ y ∈ S, flow x y * (f x - f y) =
        (∑ x ∈ S, f x * ∑ y ∈ S, flow x y) - ∑ x ∈ S, ∑ y ∈ S, flow x y * f y := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg (· - ∑ x ∈ S, ∑ y ∈ S, flow x y * f y)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hsecond : ∑ x ∈ S, ∑ y ∈ S, flow x y * f y = -(∑ x ∈ S, f x * ∑ y ∈ S, flow x y) := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        rw [hflow.1 x y]; ring
    have hsingle : ∑ x ∈ S, f x * ∑ y ∈ S, flow x y = 1 := by
      have hterm : ∀ x ∈ S, f x * ∑ y ∈ S, flow x y = if x = a then 1 else 0 := fun x _ ↦ by
        by_cases hfx : f x = 0
        · by_cases hxa : x = a
          · exfalso; subst hxa; linarith
          · simp [hfx, hxa]
        · rw [hflow_div x (by simpa [Function.mem_support] using hfx)]
          by_cases hxa : x = a
          · subst hxa; simp [hfa]
          · simp [hxa]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S a (fun _ ↦ (1 : ℝ)),
        ite_eq_left_iff.mpr fun h ↦ absurd haS h]
    rw [hsplit, hsecond, hsingle]; ring
  let g : V × V → ℝ := fun p ↦
    if (c p.1 p.2 : ℝ) = 0 then 0 else flow p.1 p.2 / Real.sqrt (c p.1 p.2 : ℝ)
  let h : V × V → ℝ := fun p ↦ Real.sqrt (c p.1 p.2 : ℝ) * (f p.1 - f p.2)
  have hgh : ∑ p ∈ S ×ˢ S, g p * h p = 2 := by
    rw [← hsum_id]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [g, h]
    by_cases hc0 : (c p.1 p.2 : ℝ) = 0
    · simp [hc0, hflow.2.1 p.1 p.2 (NNReal.coe_eq_zero.mp hc0)]
    · have hpos : 0 < Real.sqrt (c p.1 p.2 : ℝ) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hc0))
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc0]; field_simp [hpos.ne']
  have hcs : (2 : ℝ) ^ 2 ≤ (∑ p ∈ S ×ˢ S, g p ^ 2) * (∑ p ∈ S ×ˢ S, h p ^ 2) :=
    hgh ▸ Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S) g h
  have hsum_h : ∑ p ∈ S ×ˢ S, h p ^ 2 = 2 * infNetworkEnergy c f := by
    rw [infNetworkEnergy_eq_half_sum_of_support_subset hc hS_supp hS_nb, Finset.sum_product]
    simp_rw [show ∀ x y : V, h (x, y) ^ 2 = (c x y : ℝ) * (f x - f y) ^ 2 from fun x y ↦ by
      dsimp only [h]; rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]]
    ring
  have hsum_g : ∑ p ∈ S ×ˢ S, g p ^ 2 ≤ 2 * E := by
    have hterm_eq : ∀ p : V × V, ENNReal.ofReal (g p ^ 2) =
        if (c p.1 p.2 : ℝ) = 0 then 0
        else ENNReal.ofReal ((flow p.1 p.2) ^ 2 / (c p.1 p.2 : ℝ)) := fun p ↦ by
      dsimp only [g]
      by_cases hc0 : (c p.1 p.2 : ℝ) = 0
      · simp [hc0]
      · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc0,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc0, div_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
    have hle_enn : ENNReal.ofReal (∑ p ∈ S ×ˢ S, g p ^ 2) ≤ ENNReal.ofReal (2 * E) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ sq_nonneg _)]
      simp_rw [hterm_eq]
      refine (sum_le_tsum (S ×ˢ S) (f := fun p : V × V ↦ if (c p.1 p.2 : ℝ) = 0 then 0
        else ENNReal.ofReal ((flow p.1 p.2) ^ 2 / (c p.1 p.2 : ℝ)))).trans ?_
      have hmul := mul_le_mul_right hE (2 : ℝ≥0∞)
      rw [flowEnergy_def] at hmul
      have h2half : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
        rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      rw [← mul_assoc, h2half, one_mul] at hmul
      rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  rw [hsum_h] at hcs
  have h1 : 1 ≤ infNetworkEnergy c f * E := by
    have hprod : (∑ p ∈ S ×ˢ S, g p ^ 2) * (2 * infNetworkEnergy c f) ≤
        (2 * E) * (2 * infNetworkEnergy c f) :=
      mul_le_mul_of_nonneg_right hsum_g (mul_nonneg (by positivity) (infNetworkEnergy_nonneg c f))
    nlinarith
  exact (inv_le_iff_one_le_mul₀ hEpos).mpr h1

/-- **Ray flow transience criterion (Thomson corollary).** On a locally finite conductance network
`c`, if there is an injective ray `v : ℕ → V` starting at `v 0 = a` with positive conductances
`c (v n) (v (n + 1)) > 0` and summable resistances `∑' n, (c (v n) (v (n + 1)))⁻¹ < ∞`, then
`0 < effectiveConductanceInf c a`. -/
theorem pos_effectiveConductanceInf_of_ray_summable {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {a : V} {v : ℕ → V} (hv_inj : Function.Injective v)
    (hv0 : v 0 = a) (hcpos : ∀ n, 0 < c (v n) (v (n + 1)))
    (hsumm : Summable fun n ↦ ((c (v n) (v (n + 1)) : ℝ))⁻¹) :
    0 < effectiveConductanceInf c a := by
  classical
  let flow : V → V → ℝ := fun x y ↦
    if ∃ n : ℕ, x = v n ∧ y = v (n + 1) then 1
    else if ∃ n : ℕ, x = v (n + 1) ∧ y = v n then -1 else 0
  have hflow_anti : ∀ x y, flow x y = -flow y x := fun x y ↦ by
    dsimp only [flow]
    by_cases h1 : ∃ n : ℕ, x = v n ∧ y = v (n + 1)
    · rcases h1 with ⟨n, rfl, rfl⟩
      have h2 : ¬ ∃ m : ℕ, v (n + 1) = v m ∧ v n = v (m + 1) := by
        rintro ⟨m, hm1, hm2⟩; have := hv_inj hm1; have := hv_inj hm2; omega
      simp [show ∃ m, v n = v m ∧ v (n + 1) = v (m + 1) from ⟨n, rfl, rfl⟩,
        h2, show ∃ m, v (n + 1) = v (m + 1) ∧ v n = v m from ⟨n, rfl, rfl⟩]
    · by_cases h2 : ∃ n : ℕ, x = v (n + 1) ∧ y = v n
      · rcases h2 with ⟨n, rfl, rfl⟩
        simp [h1, show ∃ m, v n = v m ∧ v (n + 1) = v (m + 1) from ⟨n, rfl, rfl⟩,
          show ∃ m, v (n + 1) = v (m + 1) ∧ v n = v m from ⟨n, rfl, rfl⟩]
      · have h1r : ¬ ∃ n : ℕ, y = v n ∧ x = v (n + 1) := fun ⟨n, h⟩ ↦ h2 ⟨n, h.2, h.1⟩
        have h2r : ¬ ∃ n : ℕ, y = v (n + 1) ∧ x = v n := fun ⟨n, h⟩ ↦ h1 ⟨n, h.2, h.1⟩
        simp [h1, h2, h1r, h2r]
  have hflow_supp : ∀ x y, c x y = 0 → flow x y = 0 := fun x y hc0 ↦ by
    dsimp only [flow]
    split_ifs with h1 h2
    · rcases h1 with ⟨n, rfl, rfl⟩; exact absurd hc0 (hcpos n).ne'
    · rcases h2 with ⟨n, rfl, rfl⟩; rw [hc.symm] at hc0; exact absurd hc0 (hcpos n).ne'
    · rfl
  have hflow_v0 : ∑ᶠ y, flow (v 0) y = 1 := by
    rw [finsum_eq_single _ (v 1) fun y hy ↦ by
      dsimp only [flow]
      have h1 : ¬ ∃ n : ℕ, v 0 = v n ∧ y = v (n + 1) := by
        rintro ⟨n, hn, rfl⟩; have : 0 = n := hv_inj hn; subst this; exact hy rfl
      have h2 : ¬ ∃ n : ℕ, v 0 = v (n + 1) ∧ y = v n := by
        rintro ⟨n, hn, -⟩; have := hv_inj hn; omega
      simp [h1, h2]]
    dsimp only [flow]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, rfl, rfl⟩ h]
  have hflow_vsucc : ∀ k : ℕ, ∑ᶠ y, flow (v (k + 1)) y = 0 := fun k ↦ by
    have hsub : Function.support (flow (v (k + 1))) ⊆ ({v k, v (k + 2)} : Finset V) := fun y hy ↦ by
      dsimp only [flow] at hy
      by_contra hnot
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hnot
      have h1 : ¬ ∃ n : ℕ, v (k + 1) = v n ∧ y = v (n + 1) := by
        rintro ⟨n, hn, rfl⟩; have : k + 1 = n := hv_inj hn; subst this; exact hnot.2 rfl
      have h2 : ¬ ∃ n : ℕ, v (k + 1) = v (n + 1) ∧ y = v n := by
        rintro ⟨n, hn, rfl⟩
        have hkn : k = n := by have := hv_inj hn; omega
        exact hnot.1 (congrArg v hkn.symm)
      simp [Function.mem_support, h1, h2] at hy
    rw [finsum_eq_sum_of_support_subset _ hsub,
      Finset.sum_pair (fun h ↦ by have := hv_inj h; omega)]
    have hback : flow (v (k + 1)) (v k) = -1 := by
      dsimp only [flow]
      have h1 : ¬ ∃ n : ℕ, v (k + 1) = v n ∧ v k = v (n + 1) := by
        rintro ⟨n, hn1, hn2⟩; have := hv_inj hn1; have := hv_inj hn2; omega
      simp [h1, show ∃ n, v (k + 1) = v (n + 1) ∧ v k = v n from ⟨k, rfl, rfl⟩]
    have hfwd : flow (v (k + 1)) (v (k + 2)) = 1 := by
      dsimp only [flow]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k + 1, rfl, rfl⟩ h]
    rw [hback, hfwd]; ring
  have hflow_unit : IsUnitFlowToInf c a flow := by
    refine ⟨hflow_anti, hflow_supp, hv0 ▸ hflow_v0, fun x hxa ↦ ?_⟩
    by_cases hx : ∃ n : ℕ, x = v n
    · rcases hx with ⟨n, rfl⟩
      cases n with
      | zero => exact absurd hv0 hxa
      | succ k => exact hflow_vsucc k
    · exact finsum_eq_zero_of_forall_eq_zero fun y ↦ by
        dsimp only [flow]
        simp [show ¬ ∃ n, x = v n ∧ y = v (n + 1) from fun ⟨n, h⟩ ↦ hx ⟨n, h.1⟩,
          show ¬ ∃ n, x = v (n + 1) ∧ y = v n from fun ⟨n, h⟩ ↦ hx ⟨n + 1, h.1⟩]
  let E : ℝ := (∑' n : ℕ, ((c (v n) (v (n + 1)) : ℝ))⁻¹) + 1
  have hEpos : 0 < E := by
    have hnn : 0 ≤ ∑' n : ℕ, ((c (v n) (v (n + 1)) : ℝ))⁻¹ :=
      tsum_nonneg fun n ↦ inv_nonneg.mpr (NNReal.coe_nonneg _)
    linarith
  have hE : flowEnergy c flow ≤ ENNReal.ofReal E := by
    rw [flowEnergy_def]
    let g : V × V → ℝ≥0∞ := fun p ↦
      if (c p.1 p.2 : ℝ) = 0 then 0 else ENNReal.ofReal ((flow p.1 p.2) ^ 2 / (c p.1 p.2 : ℝ))
    let fwd : ℕ → V × V := fun n ↦ (v n, v (n + 1))
    let bwd : ℕ → V × V := fun n ↦ (v (n + 1), v n)
    let e : ℕ ⊕ ℕ → V × V := Sum.elim fwd bwd
    have he_inj : Function.Injective e := by
      rintro (n | n) (m | m) h
      · simp only [e, Sum.elim_inl, fwd, Prod.mk.injEq] at h; exact congrArg Sum.inl (hv_inj h.1)
      · simp only [e, Sum.elim_inl, Sum.elim_inr, fwd, bwd, Prod.mk.injEq] at h
        have := hv_inj h.1; have := hv_inj h.2; omega
      · simp only [e, Sum.elim_inl, Sum.elim_inr, fwd, bwd, Prod.mk.injEq] at h
        have := hv_inj h.1; have := hv_inj h.2; omega
      · simp only [e, Sum.elim_inr, bwd, Prod.mk.injEq] at h; exact congrArg Sum.inr (hv_inj h.2)
    have hg_out : ∀ p : V × V, p ∉ Set.range e → g p = 0 := fun p hp ↦ by
      dsimp only [g]
      split_ifs with hc0
      · rfl
      · have hfl0 : flow p.1 p.2 = 0 := by
          dsimp only [flow]
          simp [show ¬ ∃ n, p.1 = v n ∧ p.2 = v (n + 1) from fun ⟨n, h1, h2⟩ ↦
              hp ⟨Sum.inl n, Prod.ext h1.symm h2.symm⟩,
            show ¬ ∃ n, p.1 = v (n + 1) ∧ p.2 = v n from fun ⟨n, h1, h2⟩ ↦
              hp ⟨Sum.inr n, Prod.ext h1.symm h2.symm⟩]
        simp [hfl0]
    have htsum_eq : ∑' p : V × V, g p = ∑' s : ℕ ⊕ ℕ, g (e s) :=
      (he_inj.tsum_eq fun p hp ↦ by by_contra hnot; exact hp (hg_out p hnot)).symm
    have hfwd_val : ∀ n : ℕ, g (fwd n) = ENNReal.ofReal ((c (v n) (v (n + 1)) : ℝ))⁻¹ := fun n ↦ by
      dsimp only [g, fwd]
      have hpos : (c (v n) (v (n + 1)) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hcpos n)).ne'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
      have hfl1 : flow (v n) (v (n + 1)) = 1 := by
        dsimp only [flow]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨n, rfl, rfl⟩ h]
      rw [hfl1, one_pow, one_div]
    have hbwd_val : ∀ n : ℕ, g (bwd n) = ENNReal.ofReal ((c (v n) (v (n + 1)) : ℝ))⁻¹ := fun n ↦ by
      dsimp only [g, bwd]
      rw [hc.symm (v (n + 1)) (v n)]
      have hpos : (c (v n) (v (n + 1)) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hcpos n)).ne'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos, hflow_anti]
      have hfl1 : flow (v n) (v (n + 1)) = 1 := by
        dsimp only [flow]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨n, rfl, rfl⟩ h]
      rw [hfl1, neg_one_sq, one_div]
    have hsum_sum : ∑' s : ℕ ⊕ ℕ, g (e s) = (∑' n : ℕ, g (fwd n)) + ∑' n : ℕ, g (bwd n) :=
      CompleteLattice.summable.tsum_sum CompleteLattice.summable
    have htsum_real : ∑' n : ℕ, ENNReal.ofReal ((c (v n) (v (n + 1)) : ℝ))⁻¹ =
        ENNReal.ofReal (∑' n : ℕ, ((c (v n) (v (n + 1)) : ℝ))⁻¹) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ inv_nonneg.mpr (NNReal.coe_nonneg _)) hsumm).symm
    change (1 / 2 : ℝ≥0∞) * ∑' p : V × V, g p ≤ ENNReal.ofReal E
    rw [htsum_eq, hsum_sum]
    simp_rw [hfwd_val, hbwd_val, htsum_real, ← two_mul, ← mul_assoc]
    have hhalf2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
      rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    rw [hhalf2, one_mul]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [E]; linarith)
  exact lt_of_lt_of_le (inv_pos.mpr hEpos)
    (inv_le_effectiveConductanceInf_of_isUnitFlowToInf hc hflow_unit hEpos hE)

end EnergyAndFlows

/-! ### Locally finite conductance Markov kernel -/

section InfiniteMarkovKernel

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The **locally finite conductance Markov kernel** on a countable measurable state space `V`:
at any vertex `x` with finite outgoing support and positive vertex conductance
`infVertexConductance c x > 0`, it transitions to `y` with probability
`(c x y : ℝ) / infVertexConductance c x`; otherwise it stays at `x` via `Measure.dirac x`. -/
noncomputable def infConductanceKernel (c : V → V → ℝ≥0) : Kernel V V := by
  classical
  exact Kernel.ofFunOfCountable fun x ↦
    if (Function.support (c x)).Finite ∧ 0 < infVertexConductance c x then
      Measure.sum fun y : V ↦
        ENNReal.ofReal ((c x y : ℝ) / infVertexConductance c x) • Measure.dirac y
    else Measure.dirac x

/-- Definitional evaluation of `infConductanceKernel c` at a vertex `x : V`. -/
theorem infConductanceKernel_apply (c : V → V → ℝ≥0) (x : V) :
    infConductanceKernel c x =
      @ite (Measure V) ((Function.support (c x)).Finite ∧ 0 < infVertexConductance c x)
        (Classical.propDecidable _)
        (Measure.sum fun y : V ↦
          ENNReal.ofReal ((c x y : ℝ) / infVertexConductance c x) • Measure.dirac y)
        (Measure.dirac x) := by
  classical
  change (if (Function.support (c x)).Finite ∧ 0 < infVertexConductance c x then
      Measure.sum fun y : V ↦
        ENNReal.ofReal ((c x y : ℝ) / infVertexConductance c x) • Measure.dirac y
    else Measure.dirac x) = _
  congr 1

/-- `infConductanceKernel c` is unconditionally a Markov kernel on `V`. -/
instance instIsMarkovKernelInfConductanceKernel (c : V → V → ℝ≥0) :
    IsMarkovKernel (infConductanceKernel c) := by
  classical
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [infConductanceKernel_apply]
  split_ifs with h
  · obtain ⟨hfin, hpos⟩ := h
    rw [Measure.sum_apply_of_countable]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    have hsupp : Function.support
        (fun y : V ↦ ENNReal.ofReal ((c x y : ℝ) / infVertexConductance c x)) ⊆
        (hfin.toFinset : Set V) := fun y hy ↦ by
      rw [hfin.coe_toFinset]
      by_contra hc0
      have hc0' : c x y = 0 := by simpa [Function.mem_support] using hc0
      simp [Function.mem_support, hc0'] at hy
    rw [tsum_eq_sum (s := hfin.toFinset) fun y hy ↦ by
      by_contra hne
      exact hy (Finset.mem_coe.mp (hsupp (by simpa [Function.mem_support] using hne)))]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ div_nonneg (NNReal.coe_nonneg _) hpos.le)]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← infVertexConductance_eq_sum c x hfin.coe_toFinset.ge, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one]
  · simp

/-- At a vertex `x` with finite outgoing support and positive vertex conductance, the `ℝ≥0∞`-valued
transition probability from `x` to `y` under `infConductanceKernel c` is
`ENNReal.ofReal ((c x y : ℝ) / infVertexConductance c x)`. -/
@[simp, grind =]
theorem infConductanceKernel_apply_singleton_of_pos {c : V → V → ℝ≥0} {x : V}
    (hfin : (Function.support (c x)).Finite) (hpos : 0 < infVertexConductance c x) (y : V) :
    infConductanceKernel c x {y} = ENNReal.ofReal ((c x y : ℝ) / infVertexConductance c x) := by
  rw [infConductanceKernel_apply]
  split_ifs with h
  · rw [Measure.sum_smul_dirac_singleton]
  · exact absurd ⟨hfin, hpos⟩ h

/-- At a vertex `x` with finite outgoing support and positive vertex conductance, the real-valued
transition probability from `x` to `y` under `infConductanceKernel c` is
`(c x y : ℝ) / infVertexConductance c x`. -/
@[simp, grind =]
theorem infConductanceKernel_real_singleton_of_pos {c : V → V → ℝ≥0} {x : V}
    (hfin : (Function.support (c x)).Finite) (hpos : 0 < infVertexConductance c x) (y : V) :
    (infConductanceKernel c x).real {y} = (c x y : ℝ) / infVertexConductance c x := by
  rw [Measure.real, infConductanceKernel_apply_singleton_of_pos hfin hpos,
    ENNReal.toReal_ofReal (div_nonneg (NNReal.coe_nonneg _) hpos.le)]

end InfiniteMarkovKernel

/-! ### `[Nontrivial]` witnesses on `ℕ` -/

section LocallyFiniteWitnesses

/-- **Positive witness on `ℕ`.** The unit-conductance half-line on `ℕ` satisfies
`IsLocallyFiniteConductance`. -/
theorem isLocallyFiniteConductance_unitHalfLine_nat :
    IsLocallyFiniteConductance
      (fun x y : ℕ ↦ if y = x + 1 then (1 : ℝ≥0) else if x = y + 1 then 1 else 0) := by
  rw [isLocallyFiniteConductance_iff, isConductanceNetwork_iff]
  refine ⟨fun x y ↦ by split_ifs <;> rfl, fun x ↦ ?_⟩
  refine (({x + 1, x - 1} : Finset ℕ).finite_toSet).subset fun y hy ↦ ?_
  simp only [Function.mem_support, ne_eq] at hy
  by_cases h1 : y = x + 1
  · simp [h1]
  · by_cases h2 : x = y + 1
    · simp [show y = x - 1 by omega]
    · simp [h1, h2] at hy

/-- **Negative witness on `ℕ`.** The constant conductance `fun _ _ ↦ 1` on `ℕ` is symmetric but
fails `IsLocallyFiniteConductance`. -/
theorem not_isLocallyFiniteConductance_const_one_nat :
    ¬ IsLocallyFiniteConductance (fun _ _ : ℕ ↦ (1 : ℝ≥0)) := fun hc ↦ by
  have hinf : (Function.support (fun _ : ℕ ↦ (1 : ℝ≥0))).Infinite := by
    rw [show Function.support (fun _ : ℕ ↦ (1 : ℝ≥0)) = Set.univ from by
      ext n; simp [Function.mem_support]]
    exact Set.infinite_univ
  exact hinf (hc.finite_support 0)

/-- **Negative witness for `IsDiscreteHarmonic` on `ℕ`.** The indicator of `{0}` is not discrete
harmonic on the unit-conductance half-line on `ℕ`. -/
theorem not_isDiscreteHarmonic_unitHalfLine_indicator_nat :
    ¬ IsDiscreteHarmonic
      (fun x y : ℕ ↦ if y = x + 1 then (1 : ℝ≥0) else if x = y + 1 then 1 else 0)
      (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) := by
  intro hharm
  have h0 := (isDiscreteHarmonic_iff.mp hharm) 0
  rw [discreteLaplacian_def] at h0
  have hsupp : Function.support
      (fun y : ℕ ↦
        ((if y = 0 + 1 then (1 : ℝ≥0) else if 0 = y + 1 then 1 else 0 : ℝ≥0) : ℝ) *
          ((if y = 0 then (1 : ℝ) else 0) - (if 0 = 0 then (1 : ℝ) else 0))) ⊆
      ({1} : Finset ℕ) := by
    intro y hy
    simp only [Function.mem_support, ne_eq] at hy
    by_cases hy1 : y = 1
    · simp [hy1]
    · simp [hy1] at hy
  rw [finsum_eq_sum_of_support_subset _ hsupp] at h0
  norm_num at h0

/-- **Negative witness for `HasLiouvilleProperty` on `ℕ`.** The locally finite conductance network
on `ℕ` consisting of disjoint unit edges `{2k, 2k + 1}` fails the Liouville property. -/
theorem not_hasLiouvilleProperty_natPair :
    ¬ HasLiouvilleProperty
      (fun x y : ℕ ↦
        if (x % 2 = 0 ∧ y = x + 1) ∨ (y % 2 = 0 ∧ x = y + 1) then (1 : ℝ≥0) else 0) := by
  let c : ℕ → ℕ → ℝ≥0 := fun x y ↦
    if (x % 2 = 0 ∧ y = x + 1) ∨ (y % 2 = 0 ∧ x = y + 1) then 1 else 0
  let f : ℕ → ℝ := fun n ↦ if n < 2 then 1 else 0
  intro hL
  have hharm : IsDiscreteHarmonic c f := by
    rw [isDiscreteHarmonic_iff]
    intro x
    rw [discreteLaplacian_def]
    refine finsum_eq_zero_of_forall_eq_zero fun y ↦ ?_
    by_cases h : (x % 2 = 0 ∧ y = x + 1) ∨ (y % 2 = 0 ∧ x = y + 1)
    · have hfy : f y = f x := by
        dsimp only [f]
        rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩ <;> split_ifs <;> first | rfl | omega
      simp [hfy]
    · simp [c, h]
  have hbdd : Bornology.IsBounded (Set.range f) := by
    refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨n, rfl⟩
    dsimp only [f]
    split_ifs <;> norm_num
  have h02 : f 0 = f 2 := (hasLiouvilleProperty_iff.mp hL) f hharm hbdd 0 2
  norm_num [f] at h02

/-- **Negative witness for `IsUnitFlowToInf` on `ℕ`.** The zero flow is not a unit flow to infinity
from `0` on the unit-conductance half-line on `ℕ`. -/
theorem not_isUnitFlowToInf_zero_nat :
    ¬ IsUnitFlowToInf
      (fun x y : ℕ ↦ if y = x + 1 then (1 : ℝ≥0) else if x = y + 1 then 1 else 0)
      0 (fun _ _ ↦ 0) := by
  intro hflow
  have hdiv := hflow.2.2.1
  simp at hdiv

end LocallyFiniteWitnesses

end ProbabilityTheory

end
