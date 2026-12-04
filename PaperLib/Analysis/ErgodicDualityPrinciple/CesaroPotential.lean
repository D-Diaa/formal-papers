module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Tactic.Abel

/-!
# Cesàro Coboundary Potentials for Birkhoff Sums and Averages

Given a self-map $f : \alpha \to \alpha$ and an observable $g : \alpha \to M$, the accumulated
Birkhoff sum
$\mathrm{cesaroBirkhoffSum}(f, g, n, x) = \sum_{m=0}^{n-1} \sum_{k=0}^{m-1} g(f^{[k]}(x))$
and its normalized Cesàro potential
$\mathrm{cesaroPotential}(R, f, g, n, x)
  = n^{-1} \cdot \mathrm{cesaroBirkhoffSum}(f, g, n, x)$
provide canonical explicit coboundary potentials relating point evaluations $g(x)$ to finite-horizon
Birkhoff sums and Birkhoff averages along the orbit of $f$.

In an additive commutative group $M$, the division-free identity
$n \cdot g(x) + \mathrm{cesaroBirkhoffSum}(f, g, n, f(x))
  - \mathrm{cesaroBirkhoffSum}(f, g, n, x) = \mathrm{birkhoffSum}(f, g, n, x)$
holds for every $n \in \mathbb{N}$, and when $(n : R) \neq 0$ in a division semiring $R$ acting on
$M$, dividing by $n$ yields the exact finite-horizon coboundary decomposition
$g(x) + \mathrm{cesaroPotential}(R, f, g, n, f(x))
  - \mathrm{cesaroPotential}(R, f, g, n, x) = \mathrm{birkhoffAverage}(R, f, g, n, x).$

## Main declarations

- `cesaroBirkhoffSum`: accumulated sum $\sum_{m < n} \mathrm{birkhoffSum}(f, g, m, x)$ of the first
  $n$ Birkhoff sums of $g$ along $f$.
- `nsmul_add_cesaroBirkhoffSum_apply_sub`: division-free coboundary identity expressing
  $\mathrm{birkhoffSum}(f, g, n, x)$ as $n \cdot g(x)$ plus the coboundary increment of
  `cesaroBirkhoffSum`.
- `birkhoffSum_add_comp_sub_apply`: telescoping Birkhoff sum identity for a perturbed observable
  $y \mapsto g(y) + u(f(y)) - u(y)$.
- `cesaroPotential`: normalized Cesàro coboundary potential
  $(n : R)^{-1} \bullet \mathrm{cesaroBirkhoffSum}(f, g, n, x)$.
- `add_cesaroPotential_apply_sub_eq_birkhoffAverage`: normalized Cesàro coboundary identity
  equating $g(x) + u_n(f(x)) - u_n(x)$ with $\mathrm{birkhoffAverage}(R, f, g, n, x)$ whenever
  $(n : R) \neq 0$.
- `birkhoffAverage_add_comp_sub_apply`: telescoping Birkhoff average identity for a coboundary
  perturbation.
- `Continuous.cesaroBirkhoffSum`, `Continuous.cesaroPotential`: continuity preservation for
  accumulated Birkhoff sums and Cesàro potentials.
- `LinearMap.map_cesaroBirkhoffSum_id`, `LinearMap.map_cesaroPotential_id`,
  `LinearMap.add_map_cesaroPotential_sub_eq_birkhoffAverage`,
  `LinearMap.sub_cesaroPotential_sub_map_eq_birkhoffAverage`: operator-orbit specializations for a
  linear endomorphism $T : E \to_R E$ with identity observable.
- `ContinuousMap.cesaroPotential`, `ContinuousMap.add_comp_cesaroPotential_sub_eq_birkhoffAverage`:
  bundled continuous-map Cesàro potential in $C(X, M)$ and its coboundary identity.
- `exists_cesaroBirkhoffSum_ne_zero`, `exists_cesaroPotential_ne_zero`: non-vacuity witnesses on
  nontrivial carriers.
-/

public section

open Finset

section CesaroBirkhoffSumMonoid

variable {α M : Type*} [AddCommMonoid M]

/-- The accumulated sum $\sum_{m=0}^{n-1} \mathrm{birkhoffSum}(f, g, m, x)$ of the first $n$
Birkhoff sums of an observable $g : \alpha \to M$ along a self-map $f : \alpha \to \alpha$. -/
def cesaroBirkhoffSum (f : α → α) (g : α → M) (n : ℕ) (x : α) : M :=
  ∑ m ∈ Finset.range n, birkhoffSum f g m x

/-- Definitional expansion of `cesaroBirkhoffSum` as a finite sum over `Finset.range n`. -/
lemma cesaroBirkhoffSum_def (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    cesaroBirkhoffSum f g n x = ∑ m ∈ Finset.range n, birkhoffSum f g m x := by
  rfl

/-- At horizon `0`, the accumulated Birkhoff sum vanishes at every point `x`. -/
@[simp, grind =]
lemma cesaroBirkhoffSum_zero_apply (f : α → α) (g : α → M) (x : α) :
    cesaroBirkhoffSum f g 0 x = 0 :=
  sum_range_zero _

/-- At horizon $n = 0$, the accumulated Birkhoff sum is the zero function. -/
lemma cesaroBirkhoffSum_zero (f : α → α) (g : α → M) :
    cesaroBirkhoffSum f g 0 = 0 :=
  funext <| cesaroBirkhoffSum_zero_apply f g

/-- At horizon `1`, the accumulated Birkhoff sum vanishes at every point `x`. -/
@[simp, grind =]
lemma cesaroBirkhoffSum_one_apply (f : α → α) (g : α → M) (x : α) :
    cesaroBirkhoffSum f g 1 x = 0 := by
  rw [cesaroBirkhoffSum_def, sum_range_one, birkhoffSum_zero_apply]

/-- Step recurrence for `cesaroBirkhoffSum` when advancing the horizon from $n$ to $n + 1$. -/
lemma cesaroBirkhoffSum_succ_apply (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    cesaroBirkhoffSum f g (n + 1) x = cesaroBirkhoffSum f g n x + birkhoffSum f g n x :=
  sum_range_succ _ n

/-- The accumulated Birkhoff sum of the zero observable vanishes identically. -/
@[simp]
lemma cesaroBirkhoffSum_zero_fun (f : α → α) (n : ℕ) (x : α) :
    cesaroBirkhoffSum f (0 : α → M) n x = 0 := by
  simp [cesaroBirkhoffSum_def, birkhoffSum_apply_of_comp_eq (f := f) (φ := (0 : α → M)) rfl]

/-- Additivity of `cesaroBirkhoffSum` in the observable $g$. -/
lemma cesaroBirkhoffSum_add_apply (f : α → α) (g g' : α → M) (n : ℕ) (x : α) :
    cesaroBirkhoffSum f (g + g') n x =
      cesaroBirkhoffSum f g n x + cesaroBirkhoffSum f g' n x := by
  simp_rw [cesaroBirkhoffSum_def, birkhoffSum_add_apply, sum_add_distrib]

/-- Additive monoid homomorphisms commute with `cesaroBirkhoffSum`. -/
lemma map_cesaroBirkhoffSum {F N : Type*} [AddCommMonoid N] [FunLike F M N]
    [AddMonoidHomClass F M N] (φ : F) (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    φ (cesaroBirkhoffSum f g n x) = cesaroBirkhoffSum f (φ ∘ g) n x := by
  simp_rw [cesaroBirkhoffSum_def, map_sum, map_birkhoffSum]

/-- Precomposing the observable $g$ with $f$ shifts `cesaroBirkhoffSum` along $f$. -/
lemma cesaroBirkhoffSum_comp_apply (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    cesaroBirkhoffSum f (g ∘ f) n x = cesaroBirkhoffSum f g n (f x) := by
  simp_rw [cesaroBirkhoffSum_def, birkhoffSum_comp_apply]

end CesaroBirkhoffSumMonoid

section CesaroBirkhoffSumGroup

variable {α M : Type*} [AddCommGroup M]

/-- Negation of the observable negates `cesaroBirkhoffSum`. -/
lemma cesaroBirkhoffSum_neg_apply (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    cesaroBirkhoffSum f (-g) n x = -cesaroBirkhoffSum f g n x := by
  simp_rw [cesaroBirkhoffSum_def, birkhoffSum_neg_apply, sum_neg_distrib]

/-- Subtraction of observables distributes through `cesaroBirkhoffSum`. -/
lemma cesaroBirkhoffSum_sub_apply (f : α → α) (g g' : α → M) (n : ℕ) (x : α) :
    cesaroBirkhoffSum f (g - g') n x =
      cesaroBirkhoffSum f g n x - cesaroBirkhoffSum f g' n x := by
  simp_rw [cesaroBirkhoffSum_def, birkhoffSum_sub_apply, sum_sub_distrib]

/-- Division-free coboundary identity: for any $f : \alpha \to \alpha$, $g : \alpha \to M$,
$n \in \mathbb{N}$, and $x \in \alpha$,
$n \cdot g(x) + \mathrm{cesaroBirkhoffSum}(f, g, n, f(x))
  - \mathrm{cesaroBirkhoffSum}(f, g, n, x) = \mathrm{birkhoffSum}(f, g, n, x).$ -/
theorem nsmul_add_cesaroBirkhoffSum_apply_sub (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    n • g x + cesaroBirkhoffSum f g n (f x) - cesaroBirkhoffSum f g n x =
      birkhoffSum f g n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ← ih, succ_nsmul, cesaroBirkhoffSum_succ_apply,
      cesaroBirkhoffSum_succ_apply,
      sub_eq_iff_eq_add.mp (birkhoffSum_apply_sub_birkhoffSum f g n x)]
    abel

/-- Telescoping Birkhoff sum identity for an observable perturbed by a coboundary
$y \mapsto u(f(y)) - u(y)$. -/
theorem birkhoffSum_add_comp_sub_apply (f : α → α) (g u : α → M) (n : ℕ) (x : α) :
    birkhoffSum f (fun y ↦ g y + u (f y) - u y) n x =
      birkhoffSum f g n x + u (f^[n] x) - u x := by
  have hfun : (fun y ↦ g y + u (f y) - u y) = g + (u ∘ f - u) := by
    ext y
    simp [add_sub_assoc]
  rw [hfun, birkhoffSum_add_apply, birkhoffSum_sub_apply, birkhoffSum_comp_apply,
    birkhoffSum_apply_sub_birkhoffSum, add_sub_assoc]

end CesaroBirkhoffSumGroup

section CesaroPotentialMonoid

variable (R : Type*) {α M : Type*} [DivisionSemiring R] [AddCommMonoid M] [Module R M]

/-- The normalized Cesàro potential
$(n : R)^{-1} \bullet \sum_{m=0}^{n-1} \mathrm{birkhoffSum}(f, g, m, x)$ associated to a self-map
$f : \alpha \to \alpha$ and an observable $g : \alpha \to M$ over a division semiring $R$. -/
def cesaroPotential (f : α → α) (g : α → M) (n : ℕ) (x : α) : M :=
  (n : R)⁻¹ • cesaroBirkhoffSum f g n x

/-- Definitional expansion of `cesaroPotential` in terms of `cesaroBirkhoffSum`. -/
lemma cesaroPotential_def (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    cesaroPotential R f g n x = (n : R)⁻¹ • cesaroBirkhoffSum f g n x := by
  rfl

/-- At horizon `0`, the normalized Cesàro potential vanishes at every point `x`. -/
@[simp, grind =]
lemma cesaroPotential_zero_apply (f : α → α) (g : α → M) (x : α) :
    cesaroPotential R f g 0 x = 0 := by
  simp [cesaroPotential_def]

/-- At horizon `1`, the normalized Cesàro potential vanishes at every point `x`. -/
@[simp, grind =]
lemma cesaroPotential_one_apply (f : α → α) (g : α → M) (x : α) :
    cesaroPotential R f g 1 x = 0 := by
  simp [cesaroPotential_def]

/-- The normalized Cesàro potential of the zero observable vanishes identically. -/
@[simp]
lemma cesaroPotential_zero_fun (f : α → α) (n : ℕ) (x : α) :
    cesaroPotential R f (0 : α → M) n x = 0 := by
  simp [cesaroPotential_def]

/-- Additive monoid homomorphisms intertwine `cesaroPotential` across any two division semirings
$R$ and $S$. -/
lemma map_cesaroPotential (S : Type*) {F N : Type*}
    [DivisionSemiring S] [AddCommMonoid N] [Module S N] [FunLike F M N]
    [AddMonoidHomClass F M N] (φ : F) (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    φ (cesaroPotential R f g n x) = cesaroPotential S f (φ ∘ g) n x := by
  simp only [cesaroPotential_def, map_inv_natCast_smul φ R S, map_cesaroBirkhoffSum]

/-- Independence of `cesaroPotential` from the auxiliary division semiring $R$. -/
lemma cesaroPotential_apply_congr_ring (S : Type*) [DivisionSemiring S] [Module S M]
    (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    cesaroPotential R f g n x = cesaroPotential S f g n x :=
  map_cesaroPotential R S (AddMonoidHom.id M) f g n x

/-- Precomposing the observable $g$ with $f$ shifts `cesaroPotential` along $f$. -/
lemma cesaroPotential_comp_apply (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    cesaroPotential R f (g ∘ f) n x = cesaroPotential R f g n (f x) := by
  simp only [cesaroPotential_def, cesaroBirkhoffSum_comp_apply]

/-- Additivity of `cesaroPotential` in the observable $g$. -/
lemma cesaroPotential_add_apply (f : α → α) (g g' : α → M) (n : ℕ) (x : α) :
    cesaroPotential R f (g + g') n x =
      cesaroPotential R f g n x + cesaroPotential R f g' n x := by
  simp only [cesaroPotential_def, cesaroBirkhoffSum_add_apply, smul_add]

end CesaroPotentialMonoid

section CesaroPotentialGroup

variable (R : Type*) {α M : Type*} [DivisionSemiring R] [AddCommGroup M] [Module R M]

/-- Negation of the observable negates `cesaroPotential`. -/
lemma cesaroPotential_neg_apply (f : α → α) (g : α → M) (n : ℕ) (x : α) :
    cesaroPotential R f (-g) n x = -cesaroPotential R f g n x := by
  simp only [cesaroPotential_def, cesaroBirkhoffSum_neg_apply, smul_neg]

/-- Subtraction of observables distributes through `cesaroPotential`. -/
lemma cesaroPotential_sub_apply (f : α → α) (g g' : α → M) (n : ℕ) (x : α) :
    cesaroPotential R f (g - g') n x =
      cesaroPotential R f g n x - cesaroPotential R f g' n x := by
  simp only [cesaroPotential_def, cesaroBirkhoffSum_sub_apply, smul_sub]

/-- Normalized Cesàro coboundary identity: whenever $(n : R) \neq 0$,
$g(x) + \mathrm{cesaroPotential}(R, f, g, n, f(x)) - \mathrm{cesaroPotential}(R, f, g, n, x)
  = \mathrm{birkhoffAverage}(R, f, g, n, x).$ -/
theorem add_cesaroPotential_apply_sub_eq_birkhoffAverage (f : α → α) (g : α → M) {n : ℕ}
    (hn : (n : R) ≠ 0) (x : α) :
    g x + cesaroPotential R f g n (f x) - cesaroPotential R f g n x =
      birkhoffAverage R f g n x := by
  have h := congrArg ((n : R)⁻¹ • ·) (nsmul_add_cesaroBirkhoffSum_apply_sub f g n x)
  rw [smul_sub, smul_add, ← Nat.cast_smul_eq_nsmul R, inv_smul_smul₀ hn] at h
  exact h

/-- Telescoping Birkhoff average identity for an observable perturbed by a coboundary
$y \mapsto u(f(y)) - u(y)$. -/
theorem birkhoffAverage_add_comp_sub_apply (f : α → α) (g u : α → M) (n : ℕ) (x : α) :
    birkhoffAverage R f (fun y ↦ g y + u (f y) - u y) n x =
      birkhoffAverage R f g n x + (n : R)⁻¹ • (u (f^[n] x) - u x) := by
  rw [birkhoffAverage, birkhoffAverage, birkhoffSum_add_comp_sub_apply, add_sub_assoc, smul_add]

end CesaroPotentialGroup

section Continuity

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [AddCommMonoid M]
  [ContinuousAdd M]

/-- If $f : X \to X$ and $g : X \to M$ are continuous into a topological additive commutative
monoid $M$, then `cesaroBirkhoffSum f g n` is continuous for every $n \in \mathbb{N}$. -/
theorem Continuous.cesaroBirkhoffSum {f : X → X} {g : X → M} (hf : Continuous f)
    (hg : Continuous g) (n : ℕ) :
    Continuous (cesaroBirkhoffSum f g n) := by
  have hsum (m : ℕ) : Continuous (birkhoffSum f g m) := by
    induction m with
    | zero =>
      rw [birkhoffSum_zero]
      exact continuous_const
    | succ m ihm =>
      rw [birkhoffSum_succ]
      exact ihm.add (hg.comp (hf.iterate m))
  induction n with
  | zero =>
    rw [cesaroBirkhoffSum_zero]
    exact continuous_const
  | succ n ihn =>
    rw [funext (cesaroBirkhoffSum_succ_apply f g n)]
    exact ihn.add (hsum n)

/-- If $f : X \to X$ and $g : X \to M$ are continuous and scalar multiplication by constants from a
division semiring $R$ is continuous on $M$, then `cesaroPotential R f g n` is continuous for every
$n \in \mathbb{N}$. -/
theorem Continuous.cesaroPotential (R : Type*) [DivisionSemiring R] [Module R M]
    [ContinuousConstSMul R M] {f : X → X} {g : X → M} (hf : Continuous f) (hg : Continuous g)
    (n : ℕ) :
    Continuous (cesaroPotential R f g n) :=
  (hf.cesaroBirkhoffSum hg n).const_smul (n : R)⁻¹

end Continuity

namespace LinearMap

section AddCommMonoid

/-- A linear endomorphism $T : E \to_R E$ commutes with `cesaroBirkhoffSum T _root_.id n`. -/
theorem map_cesaroBirkhoffSum_id {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (T : E →ₗ[R] E) (n : ℕ) (x : E) :
    T (cesaroBirkhoffSum T _root_.id n x) = cesaroBirkhoffSum T _root_.id n (T x) := by
  rw [map_cesaroBirkhoffSum, Function.comp_id, ← cesaroBirkhoffSum_comp_apply, Function.id_comp]

/-- An $R$-linear endomorphism $T : E \to_R E$ over a division semiring $R$ commutes with
`cesaroPotential R T _root_.id n`. -/
theorem map_cesaroPotential_id {R E : Type*} [DivisionSemiring R] [AddCommMonoid E] [Module R E]
    (T : E →ₗ[R] E) (n : ℕ) (x : E) :
    T (cesaroPotential R T _root_.id n x) = cesaroPotential R T _root_.id n (T x) := by
  rw [cesaroPotential_def, T.map_smul, map_cesaroBirkhoffSum_id, cesaroPotential_def]

end AddCommMonoid

section AddCommGroup

variable {R E : Type*} [DivisionSemiring R] [AddCommGroup E] [Module R E]

/-- Operator-orbit Cesàro coboundary identity for a linear endomorphism $T : E \to_R E$ when
$(n : R) \neq 0$:
$x + T(u_n(x)) - u_n(x) = \mathrm{birkhoffAverage}(R, T, \mathrm{id}, n, x)$
where $u_n = \mathrm{cesaroPotential}(R, T, \mathrm{id}, n)$. -/
theorem add_map_cesaroPotential_sub_eq_birkhoffAverage (T : E →ₗ[R] E) {n : ℕ}
    (hn : (n : R) ≠ 0) (x : E) :
    x + T (cesaroPotential R T _root_.id n x) - cesaroPotential R T _root_.id n x =
      birkhoffAverage R T _root_.id n x := by
  rw [map_cesaroPotential_id T n x]
  exact add_cesaroPotential_apply_sub_eq_birkhoffAverage R T _root_.id hn x

/-- Rearranged `(I - T)` coboundary form for a linear endomorphism $T : E \to_R E$ when
$(n : R) \neq 0$:
$x - (u_n(x) - T(u_n(x))) = \mathrm{birkhoffAverage}(R, T, \mathrm{id}, n, x).$ -/
theorem sub_cesaroPotential_sub_map_eq_birkhoffAverage (T : E →ₗ[R] E) {n : ℕ}
    (hn : (n : R) ≠ 0) (x : E) :
    x - (cesaroPotential R T _root_.id n x - T (cesaroPotential R T _root_.id n x)) =
      birkhoffAverage R T _root_.id n x := by
  rw [sub_sub_eq_add_sub]
  exact add_map_cesaroPotential_sub_eq_birkhoffAverage T hn x

end AddCommGroup

end LinearMap

namespace ContinuousMap

section AddCommMonoid

variable (R : Type*) {X M : Type*} [TopologicalSpace X] [DivisionSemiring R] [AddCommMonoid M]
  [TopologicalSpace M] [ContinuousAdd M] [Module R M] [ContinuousConstSMul R M]

/-- The normalized Cesàro potential bundled as a continuous map $C(X, M)$ for a continuous
self-map $\tau \in C(X, X)$ and a continuous observable $g \in C(X, M)$. -/
def cesaroPotential (τ : C(X, X)) (g : C(X, M)) (n : ℕ) : C(X, M) where
  toFun := _root_.cesaroPotential R τ g n
  continuous_toFun := τ.continuous.cesaroPotential R g.continuous n

/-- Definitional characterization of `ContinuousMap.cesaroPotential`. -/
lemma cesaroPotential_def (τ : C(X, X)) (g : C(X, M)) (n : ℕ) :
    ContinuousMap.cesaroPotential R τ g n =
      ⟨_root_.cesaroPotential R τ g n, τ.continuous.cesaroPotential R g.continuous n⟩ := by
  rfl

/-- Pointwise evaluation of `ContinuousMap.cesaroPotential R τ g n`. -/
@[simp, grind =]
lemma cesaroPotential_apply (τ : C(X, X)) (g : C(X, M)) (n : ℕ) (x : X) :
    ContinuousMap.cesaroPotential R τ g n x = _root_.cesaroPotential R τ g n x := by
  rfl

end AddCommMonoid

section AddCommGroup

variable (R : Type*) {X M : Type*} [TopologicalSpace X] [DivisionSemiring R] [AddCommGroup M]
  [TopologicalSpace M] [ContinuousAdd M] [Module R M] [ContinuousConstSMul R M]

/-- Bundled continuous-map Cesàro coboundary identity: whenever $(n : R) \neq 0$,
$g(x) + (u_n \circ \tau)(x) - u_n(x) = \mathrm{birkhoffAverage}(R, \tau, g, n, x)$
for $u_n = \mathrm{ContinuousMap.cesaroPotential}(R, \tau, g, n)$. -/
theorem add_comp_cesaroPotential_sub_eq_birkhoffAverage (τ : C(X, X)) (g : C(X, M)) {n : ℕ}
    (hn : (n : R) ≠ 0) (x : X) :
    g x + (ContinuousMap.cesaroPotential R τ g n).comp τ x -
        ContinuousMap.cesaroPotential R τ g n x =
      birkhoffAverage R τ g n x := by
  simp only [ContinuousMap.comp_apply, ContinuousMap.cesaroPotential_apply]
  exact add_cesaroPotential_apply_sub_eq_birkhoffAverage R τ g hn x

end AddCommGroup

end ContinuousMap

section Witnesses

/-- Non-vacuity witness on any nontrivial additive commutative monoid $M$: there exists an
observable $g : \alpha \to M$ whose accumulated Birkhoff sum at horizon $n = 2$ under $\mathrm{id}$
is nonzero (whereas every accumulated Birkhoff sum vanishes at horizons $0$ and $1$). -/
theorem exists_cesaroBirkhoffSum_ne_zero {α M : Type*} [AddCommMonoid M] [Nontrivial M]
    (x : α) :
    ∃ g : α → M, cesaroBirkhoffSum id g 2 x ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  refine ⟨fun _ ↦ m, ?_⟩
  rw [cesaroBirkhoffSum_succ_apply, cesaroBirkhoffSum_one_apply, zero_add, birkhoffSum_one_apply]
  exact hm

/-- Concrete real-valued non-vacuity witness on a nontrivial domain (`Bool`): for the constant
observable $g \equiv 2$ under $\mathrm{id}$, `cesaroPotential ℝ id g 1 true = 0` whereas
`cesaroPotential ℝ id g 2 true = 1 ≠ 0`. -/
theorem exists_cesaroPotential_ne_zero :
    ∃ g : Bool → ℝ,
      cesaroPotential ℝ id g 1 true = 0 ∧
        cesaroPotential ℝ id g 2 true = 1 ∧
        cesaroPotential ℝ id g 2 true ≠ 0 := by
  have h2 : cesaroPotential ℝ id (fun _ : Bool ↦ (2 : ℝ)) 2 true = 1 := by
    rw [cesaroPotential_def, cesaroBirkhoffSum_succ_apply, cesaroBirkhoffSum_one_apply,
      zero_add, birkhoffSum_one_apply]
    norm_num
  exact ⟨fun _ ↦ (2 : ℝ), cesaroPotential_one_apply ℝ id _ true, h2, by norm_num [h2]⟩

end Witnesses
