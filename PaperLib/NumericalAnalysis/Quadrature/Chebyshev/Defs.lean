module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Chebyshev Systems, Node Configurations, and Exact Quadrature

Foundational definitions and structural theory for weighted exact quadrature rules, open and closed
ordered node sets, weighted node-index counting, collocation matrices, and $C^0$ / $C^1$ Chebyshev
systems on compact real intervals $[a, b]$.

## Main declarations

* `Quadrature.IsWeightedExactOn`, `Quadrature.isWeightedExactOn_span_iff`: exactness of an
  $n$-point quadrature rule $(x, w)$ on a function subspace $G \subseteq \mathbb{R}^\mathbb{R}$
  with weight $\omega$, together with its spanning-set characterization.
* `Quadrature.IsClosedNodes`, `Quadrature.IsOpenNodes`: strictly increasing closed ($n \ge 2$ with
  $x_0 = a$, $x_{n-1} = b$) and open ($x_k \in (a, b)$) node configurations on $[a, b]$.
* `Quadrature.collocationMatrix`, `Quadrature.IsChebyshevSystemOn`,
  `Quadrature.IsC1ChebyshevSystemOn`: square collocation matrices $(g_j(x_i))_{i,j}$, continuous
  Chebyshev systems on $[a, b]$, and $C^1$ Chebyshev systems on $[a, b]$.
* `Quadrature.nodeIndex`: weighted node count assigning multiplicity $2$ to interior points of
  $(a, b)$ and $1$ to endpoints $\{a, b\}$, with monotonicity, parity, and closed-rule formulas.
* `Quadrature.IsChebyshevSystemOn.linearIndependentOn`,
  `Quadrature.IsChebyshevSystemOn.linearIndependent`,
  `Quadrature.IsChebyshevSystemOn.card_zeros_lt`,
  `Quadrature.IsChebyshevSystemOn.det_pos_or_neg`,
  `Quadrature.IsChebyshevSystemOn.zero_notMem_convexHull_even`,
  `Quadrature.IsChebyshevSystemOn.exists_pos_linearComb_even`: linear independence, strict zero
  bound, constant determinant sign, convex-hull exclusion of the origin, and strictly positive
  linear combinations for even-dimensional Chebyshev systems.
* `Quadrature.isC1ChebyshevSystemOn_monomial`, `Quadrature.not_isChebyshevSystemOn_const_cos`:
  monomial $C^1$ Chebyshev system witness and trigonometric non-Chebyshev counterexample on
  $[0, 2]$.
-/

@[expose] public section

namespace Quadrature

open scoped Matrix

/-! ### Weighted Quadrature Exactness -/

section WeightedExact

/-- A quadrature rule with nodes `x : Fin n → ℝ` and weights `w : Fin n → ℝ` is *weighted exact*
on a subspace `G : Submodule ℝ (ℝ → ℝ)` over `[a, b]` with weight function `ω : ℝ → ℝ` if
`∑ k, w k * g (x k) = ∫ t in a..b, g t * ω t` for every `g ∈ G`. -/
def IsWeightedExactOn (a b : ℝ) (ω : ℝ → ℝ) (G : Submodule ℝ (ℝ → ℝ)) {n : ℕ}
    (x w : Fin n → ℝ) : Prop :=
  ∀ g ∈ G, ∑ k : Fin n, w k * g (x k) = ∫ t in a..b, g t * ω t

/-- Definitional equality unfolding `IsWeightedExactOn`. -/
theorem isWeightedExactOn_def (a b : ℝ) (ω : ℝ → ℝ) (G : Submodule ℝ (ℝ → ℝ)) {n : ℕ}
    (x w : Fin n → ℝ) :
    IsWeightedExactOn a b ω G x w =
      (∀ g ∈ G, ∑ k : Fin n, w k * g (x k) = ∫ t in a..b, g t * ω t) := rfl

/-- Characterization of `IsWeightedExactOn` by pointwise equality on `G`. -/
@[simp, grind =]
theorem isWeightedExactOn_iff {a b : ℝ} {ω : ℝ → ℝ} {G : Submodule ℝ (ℝ → ℝ)} {n : ℕ}
    {x w : Fin n → ℝ} :
    IsWeightedExactOn a b ω G x w ↔
      ∀ g ∈ G, ∑ k : Fin n, w k * g (x k) = ∫ t in a..b, g t * ω t := Iff.rfl

/-- Evaluate a weighted-exact quadrature rule on any function `g ∈ G`. -/
theorem IsWeightedExactOn.apply {a b : ℝ} {ω : ℝ → ℝ} {G : Submodule ℝ (ℝ → ℝ)} {n : ℕ}
    {x w : Fin n → ℝ} (h : IsWeightedExactOn a b ω G x w) {g : ℝ → ℝ} (hg : g ∈ G) :
    ∑ k : Fin n, w k * g (x k) = ∫ t in a..b, g t * ω t := h g hg

/-- Antitonicity of `IsWeightedExactOn` in the function subspace `G`. -/
theorem IsWeightedExactOn.mono {a b : ℝ} {ω : ℝ → ℝ} {G H : Submodule ℝ (ℝ → ℝ)} {n : ℕ}
    {x w : Fin n → ℝ} (h : IsWeightedExactOn a b ω H x w) (hGH : G ≤ H) :
    IsWeightedExactOn a b ω G x w := fun g hg ↦ h g (hGH hg)

/-- Exactness of `(x, w)` on `Submodule.span ℝ S` reduces to exactness on the generators `S`,
provided `t ↦ g t * ω t` is interval-integrable on `[a, b]` for every `g ∈ S`. -/
theorem isWeightedExactOn_span_iff {a b : ℝ} {ω : ℝ → ℝ} {S : Set (ℝ → ℝ)}
    (hInt : ∀ g ∈ S, IntervalIntegrable (fun t ↦ g t * ω t) MeasureTheory.volume a b)
    {n : ℕ} {x w : Fin n → ℝ} :
    IsWeightedExactOn a b ω (Submodule.span ℝ S) x w ↔
      ∀ g ∈ S, ∑ k : Fin n, w k * g (x k) = ∫ t in a..b, g t * ω t := by
  refine ⟨fun h g hg ↦ h g (Submodule.subset_span hg), fun hS g hg ↦ ?_⟩
  suffices H :
      (∑ k : Fin n, w k * g (x k) = ∫ t in a..b, g t * ω t) ∧
        IntervalIntegrable (fun t ↦ g t * ω t) MeasureTheory.volume a b from
    H.1
  induction hg using Submodule.span_induction with
  | mem g hgS => exact ⟨hS g hgS, hInt g hgS⟩
  | zero =>
    refine ⟨?_, by simp⟩
    simp
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have hadd : (fun t ↦ (g₁ + g₂) t * ω t) = fun t ↦ g₁ t * ω t + g₂ t * ω t := by
      ext t; simp [add_mul]
    refine ⟨?_, by rw [hadd]; exact ih₁.2.add ih₂.2⟩
    rw [hadd, intervalIntegral.integral_add ih₁.2 ih₂.2, ← ih₁.1, ← ih₂.1,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_add]
  | smul c g _ ih =>
    have hsmul : (fun t ↦ (c • g) t * ω t) = fun t ↦ c • (g t * ω t) := by
      ext t; simp [smul_eq_mul, mul_assoc]
    refine ⟨?_, by rw [hsmul]; exact ih.2.smul c⟩
    rw [hsmul, intervalIntegral.integral_smul, ← ih.1, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]; ring

end WeightedExact

/-! ### Closed and Open Node Configurations -/

section Nodes

/-- A family `x : Fin n → ℝ` is a *closed node configuration* on `[a, b]` if `2 ≤ n`, `x` is
strictly increasing, `x 0 = a`, and `x (n - 1) = b`. -/
def IsClosedNodes (a b : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ hn : 2 ≤ n, StrictMono x ∧ x ⟨0, by omega⟩ = a ∧ x ⟨n - 1, by omega⟩ = b

/-- Definitional equality unfolding `IsClosedNodes`. -/
theorem isClosedNodes_def (a b : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    IsClosedNodes a b x =
      (∃ hn : 2 ≤ n, StrictMono x ∧ x ⟨0, by omega⟩ = a ∧ x ⟨n - 1, by omega⟩ = b) := rfl

/-- Characterization of `IsClosedNodes`. -/
@[simp, grind =]
theorem isClosedNodes_iff {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} :
    IsClosedNodes a b x ↔
      ∃ hn : 2 ≤ n, StrictMono x ∧ x ⟨0, by omega⟩ = a ∧ x ⟨n - 1, by omega⟩ = b := Iff.rfl

/-- Any closed node configuration has at least two nodes. -/
theorem IsClosedNodes.two_le {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsClosedNodes a b x) :
    2 ≤ n := hx.1

/-- Any closed node configuration has a positive number of nodes. -/
theorem IsClosedNodes.pos {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsClosedNodes a b x) :
    0 < n := by have := hx.two_le; omega

/-- A closed node configuration is strictly monotone. -/
theorem IsClosedNodes.strictMono {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsClosedNodes a b x) :
    StrictMono x := hx.2.1

/-- A closed node configuration is injective. -/
theorem IsClosedNodes.injective {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsClosedNodes a b x) :
    Function.Injective x := hx.strictMono.injective

/-- The first node of a closed configuration equals the left endpoint `a`. -/
theorem IsClosedNodes.left_eq {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsClosedNodes a b x) :
    x ⟨0, hx.pos⟩ = a := hx.2.2.1

/-- The last node of a closed configuration equals the right endpoint `b`. -/
theorem IsClosedNodes.right_eq {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsClosedNodes a b x) :
    x ⟨n - 1, Nat.sub_lt hx.pos Nat.zero_lt_one⟩ = b := hx.2.2.2

/-- A closed node configuration forces `a < b`. -/
theorem IsClosedNodes.lt_endpoints {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsClosedNodes a b x) :
    a < b := by
  have h2 := hx.two_le
  have hlt : (⟨0, hx.pos⟩ : Fin n) < ⟨n - 1, Nat.sub_lt hx.pos Nat.zero_lt_one⟩ := by
    simp [Fin.lt_def]; omega
  simpa [hx.left_eq, hx.right_eq] using hx.strictMono hlt

/-- Every node in a closed node configuration on `[a, b]` belongs to `Set.Icc a b`. -/
theorem IsClosedNodes.mem_Icc {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsClosedNodes a b x)
    (k : Fin n) : x k ∈ Set.Icc a b := by
  have hk0 : (⟨0, hx.pos⟩ : Fin n) ≤ k := Nat.zero_le k.1
  have hk1 : k ≤ ⟨n - 1, Nat.sub_lt hx.pos Nat.zero_lt_one⟩ := by change k.1 ≤ n - 1; omega
  exact ⟨hx.left_eq ▸ hx.strictMono.monotone hk0, hx.right_eq ▸ hx.strictMono.monotone hk1⟩

/-- A family `x : Fin n → ℝ` is an *open node configuration* on `(a, b)` if `x` is strictly
increasing and every node lies in `Set.Ioo a b`. -/
def IsOpenNodes (a b : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ k, x k ∈ Set.Ioo a b

/-- Definitional equality unfolding `IsOpenNodes`. -/
theorem isOpenNodes_def (a b : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    IsOpenNodes a b x = (StrictMono x ∧ ∀ k, x k ∈ Set.Ioo a b) := rfl

/-- Characterization of `IsOpenNodes`. -/
@[simp, grind =]
theorem isOpenNodes_iff {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} :
    IsOpenNodes a b x ↔ StrictMono x ∧ ∀ k, x k ∈ Set.Ioo a b := Iff.rfl

/-- An open node configuration is strictly monotone. -/
theorem IsOpenNodes.strictMono {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsOpenNodes a b x) :
    StrictMono x := hx.1

/-- An open node configuration is injective. -/
theorem IsOpenNodes.injective {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsOpenNodes a b x) :
    Function.Injective x := hx.strictMono.injective

/-- Every node in an open node configuration on `(a, b)` belongs to `Set.Ioo a b`. -/
theorem IsOpenNodes.mem_Ioo {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsOpenNodes a b x)
    (k : Fin n) : x k ∈ Set.Ioo a b := hx.2 k

/-- Every node in an open node configuration on `(a, b)` belongs to `Set.Icc a b`. -/
theorem IsOpenNodes.mem_Icc {a b : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsOpenNodes a b x)
    (k : Fin n) : x k ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (hx.mem_Ioo k)

end Nodes

/-! ### Collocation Matrices and Chebyshev Systems -/

section ChebyshevSystem

/-- The `m × m` collocation matrix `(g j (x i))_{i,j}` for functions `g : Fin m → ℝ → ℝ` at
nodes `x : Fin m → ℝ`. -/
def collocationMatrix {m : ℕ} (g : Fin m → ℝ → ℝ) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ g j (x i)

/-- Definitional equality unfolding `collocationMatrix`. -/
theorem collocationMatrix_def {m : ℕ} (g : Fin m → ℝ → ℝ) (x : Fin m → ℝ) :
    collocationMatrix g x = Matrix.of fun i j ↦ g j (x i) := rfl

/-- Entrywise evaluation of `collocationMatrix`. -/
@[simp, grind =]
theorem collocationMatrix_apply {m : ℕ} (g : Fin m → ℝ → ℝ) (x : Fin m → ℝ) (i j : Fin m) :
    collocationMatrix g x i j = g j (x i) := rfl

/-- A family `g : Fin m → ℝ → ℝ` is a *Chebyshev system* on `[a, b]` if every `g j` is
continuous on `Set.Icc a b` and `(collocationMatrix g x).det ≠ 0` for every strictly increasing
node tuple `x : Fin m → ℝ` in `Set.Icc a b`. -/
def IsChebyshevSystemOn (a b : ℝ) {m : ℕ} (g : Fin m → ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (g j) (Set.Icc a b)) ∧
    ∀ x : Fin m → ℝ, StrictMono x → (∀ i, x i ∈ Set.Icc a b) → (collocationMatrix g x).det ≠ 0

/-- Definitional equality unfolding `IsChebyshevSystemOn`. -/
theorem isChebyshevSystemOn_def (a b : ℝ) {m : ℕ} (g : Fin m → ℝ → ℝ) :
    IsChebyshevSystemOn a b g =
      ((∀ j, ContinuousOn (g j) (Set.Icc a b)) ∧
        ∀ x : Fin m → ℝ, StrictMono x → (∀ i, x i ∈ Set.Icc a b) →
          (collocationMatrix g x).det ≠ 0) := rfl

/-- Characterization of `IsChebyshevSystemOn`. -/
@[simp, grind =]
theorem isChebyshevSystemOn_iff {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ} :
    IsChebyshevSystemOn a b g ↔
      (∀ j, ContinuousOn (g j) (Set.Icc a b)) ∧
        ∀ x : Fin m → ℝ, StrictMono x → (∀ i, x i ∈ Set.Icc a b) →
          (collocationMatrix g x).det ≠ 0 := Iff.rfl

/-- Each basis function of a Chebyshev system on `[a, b]` is continuous on `Set.Icc a b`. -/
theorem IsChebyshevSystemOn.continuousOn {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsChebyshevSystemOn a b g) (j : Fin m) : ContinuousOn (g j) (Set.Icc a b) := hg.1 j

/-- Nonvanishing of the collocation determinant on strictly increasing nodes in `[a, b]`. -/
theorem IsChebyshevSystemOn.det_ne_zero {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsChebyshevSystemOn a b g) {x : Fin m → ℝ} (hx : StrictMono x)
    (hxIcc : ∀ i, x i ∈ Set.Icc a b) : (collocationMatrix g x).det ≠ 0 := hg.2 x hx hxIcc

private lemma mem_range_of_range_eq {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hr : Set.range f = Set.range g) (a : α) : ∃ b : β, g b = f a := by
  rw [← Set.mem_range, ← hr]
  exact Set.mem_range_self a

private noncomputable def equivOfRangeEq {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = Set.range g) : α ≃ β where
  toFun a := Classical.choose (mem_range_of_range_eq hr a)
  invFun b := Classical.choose (mem_range_of_range_eq hr.symm b)
  left_inv a := hf <| by
    have h1 := Classical.choose_spec (mem_range_of_range_eq hr a)
    have h2 := Classical.choose_spec
      (mem_range_of_range_eq hr.symm (Classical.choose (mem_range_of_range_eq hr a)))
    exact h2.trans h1
  right_inv b := hg <| by
    have h1 := Classical.choose_spec (mem_range_of_range_eq hr.symm b)
    have h2 := Classical.choose_spec
      (mem_range_of_range_eq hr (Classical.choose (mem_range_of_range_eq hr.symm b)))
    exact h2.trans h1

private lemma equivOfRangeEq_apply {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = Set.range g) (a : α) :
    g (equivOfRangeEq hf hg hr a) = f a :=
  Classical.choose_spec (mem_range_of_range_eq hr a)

/-- Nonvanishing of the collocation determinant on any injective node tuple in `[a, b]`. -/
theorem IsChebyshevSystemOn.det_ne_zero_of_injective {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsChebyshevSystemOn a b g) {x : Fin m → ℝ} (hx : Function.Injective x)
    (hxIcc : ∀ i, x i ∈ Set.Icc a b) : (collocationMatrix g x).det ≠ 0 := by
  classical
  let S : Finset ℝ := Finset.univ.image x
  have hS : S.card = m := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  let y : Fin m ↪o ℝ := S.orderEmbOfFin hS
  have hyIcc : ∀ i, y i ∈ Set.Icc a b := fun i ↦ by
    have hmem : y i ∈ S := Finset.orderEmbOfFin_mem S hS i
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact hk ▸ hxIcc k
  have hrange : Set.range x = Set.range y := by
    have hrS : (S : Set ℝ) = Set.range x := by
      ext r; simp [S]
    rw [← hrS, Finset.range_orderEmbOfFin]
  let σ : Equiv.Perm (Fin m) := equivOfRangeEq hx y.injective hrange
  have hxy : ∀ i, y (σ i) = x i := equivOfRangeEq_apply hx y.injective hrange
  have hmat : collocationMatrix g x = (collocationMatrix g y).submatrix σ id := by
    ext i j
    simp [hxy i]
  rw [hmat, Matrix.det_permute, mul_ne_zero_iff]
  exact ⟨Int.cast_ne_zero.mpr (Units.ne_zero _), hg.det_ne_zero y.strictMono hyIcc⟩

/-- Restriction of a Chebyshev system on `[a, b]` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsChebyshevSystemOn.mono {a b c d : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsChebyshevSystemOn a b g) (hsub : Set.Icc c d ⊆ Set.Icc a b) :
    IsChebyshevSystemOn c d g :=
  ⟨fun j ↦ (hg.continuousOn j).mono hsub, fun _ hx hxIcc ↦ hg.det_ne_zero hx fun i ↦ hsub (hxIcc i)⟩

/-- A family `g : Fin m → ℝ → ℝ` is a *$C^1$ Chebyshev system* on `[a, b]` if every `g j` is
differentiable at each point of `Set.Icc a b`, `deriv (g j)` is continuous on `Set.Icc a b`, and
`g` is a Chebyshev system on `[a, b]`. -/
def IsC1ChebyshevSystemOn (a b : ℝ) {m : ℕ} (g : Fin m → ℝ → ℝ) : Prop :=
  (∀ j, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (g j) t) ∧
    (∀ j, ContinuousOn (deriv (g j)) (Set.Icc a b)) ∧
    IsChebyshevSystemOn a b g

/-- Definitional equality unfolding `IsC1ChebyshevSystemOn`. -/
theorem isC1ChebyshevSystemOn_def (a b : ℝ) {m : ℕ} (g : Fin m → ℝ → ℝ) :
    IsC1ChebyshevSystemOn a b g =
      ((∀ j, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (g j) t) ∧
        (∀ j, ContinuousOn (deriv (g j)) (Set.Icc a b)) ∧
        IsChebyshevSystemOn a b g) := rfl

/-- Characterization of `IsC1ChebyshevSystemOn`. -/
@[simp, grind =]
theorem isC1ChebyshevSystemOn_iff {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ} :
    IsC1ChebyshevSystemOn a b g ↔
      (∀ j, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (g j) t) ∧
        (∀ j, ContinuousOn (deriv (g j)) (Set.Icc a b)) ∧
        IsChebyshevSystemOn a b g := Iff.rfl

/-- Forget the $C^1$ regularity of a $C^1$ Chebyshev system. -/
theorem IsC1ChebyshevSystemOn.toIsChebyshevSystemOn {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsC1ChebyshevSystemOn a b g) : IsChebyshevSystemOn a b g := hg.2.2

/-- Pointwise differentiability of each basis function on `Set.Icc a b`. -/
theorem IsC1ChebyshevSystemOn.differentiableAt {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsC1ChebyshevSystemOn a b g) (j : Fin m) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    DifferentiableAt ℝ (g j) t := hg.1 j t ht

/-- Continuity of the derivative of each basis function on `Set.Icc a b`. -/
theorem IsC1ChebyshevSystemOn.continuousOn_deriv {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsC1ChebyshevSystemOn a b g) (j : Fin m) :
    ContinuousOn (deriv (g j)) (Set.Icc a b) := hg.2.1 j

/-- Restriction of a $C^1$ Chebyshev system on `[a, b]` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsC1ChebyshevSystemOn.mono {a b c d : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsC1ChebyshevSystemOn a b g) (hsub : Set.Icc c d ⊆ Set.Icc a b) :
    IsC1ChebyshevSystemOn c d g :=
  ⟨fun j _ ht ↦ hg.differentiableAt j (hsub ht),
    fun j ↦ (hg.continuousOn_deriv j).mono hsub,
    hg.toIsChebyshevSystemOn.mono hsub⟩

end ChebyshevSystem

/-! ### Weighted Node Index -/

section NodeIndex

/-- Weighted node index of a finite point set `S : Finset ℝ` with respect to `[a, b]`: each
interior node `x ∈ (a, b)` contributes `2`, each endpoint `x ∈ {a, b}` (not in `(a, b)`)
contributes `1`, and points outside `[a, b]` contribute `0`. -/
noncomputable def nodeIndex (a b : ℝ) (S : Finset ℝ) : ℕ :=
  ∑ x ∈ S, if x ∈ Set.Ioo a b then 2 else if x = a ∨ x = b then 1 else 0

/-- Definitional equality unfolding `nodeIndex`. -/
theorem nodeIndex_def (a b : ℝ) (S : Finset ℝ) :
    nodeIndex a b S =
      ∑ x ∈ S, if x ∈ Set.Ioo a b then 2 else if x = a ∨ x = b then 1 else 0 := rfl

/-- The node index of the empty set is `0`. -/
@[simp, grind =]
theorem nodeIndex_empty (a b : ℝ) : nodeIndex a b ∅ = 0 := by simp [nodeIndex_def]

/-- Insertion formula for `nodeIndex` when `x ∉ S`. -/
theorem nodeIndex_insert_notMem {a b x : ℝ} {S : Finset ℝ} (hx : x ∉ S) :
    nodeIndex a b (insert x S) =
      (if x ∈ Set.Ioo a b then 2 else if x = a ∨ x = b then 1 else 0) + nodeIndex a b S := by
  simp [nodeIndex_def, Finset.sum_insert hx]

/-- Monotonicity of `nodeIndex` with respect to finset inclusion. -/
theorem nodeIndex_mono (a b : ℝ) {S T : Finset ℝ} (hST : S ⊆ T) :
    nodeIndex a b S ≤ nodeIndex a b T := Finset.sum_le_sum_of_subset hST

/-- Upper bound `nodeIndex a b S ≤ 2 * S.card`. -/
theorem nodeIndex_le_two_mul_card (a b : ℝ) (S : Finset ℝ) :
    nodeIndex a b S ≤ 2 * S.card := by
  calc nodeIndex a b S
      ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum fun x _ ↦ by split_ifs <;> omega
    _ = 2 * S.card := by simp [mul_comm]

/-- Interval monotonicity of `nodeIndex`: if `c ≤ d` and `Set.Icc c d ⊆ Set.Icc a b`, then
`nodeIndex c d S ≤ nodeIndex a b S`. -/
theorem nodeIndex_le_of_subset_Icc {a b c d : ℝ} (hcd : c ≤ d)
    (hsub : Set.Icc c d ⊆ Set.Icc a b) (S : Finset ℝ) :
    nodeIndex c d S ≤ nodeIndex a b S := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hac : a ≤ c := (hsub ⟨le_rfl, hcd⟩).1
  have hdb : d ≤ b := (hsub ⟨hcd, le_rfl⟩).2
  by_cases hIoo : x ∈ Set.Ioo c d
  · simp [hIoo, (⟨hac.trans_lt hIoo.1, hIoo.2.trans_le hdb⟩ : x ∈ Set.Ioo a b)]
  · by_cases hEnd : x = c ∨ x = d
    · have hxIcc : x ∈ Set.Icc a b :=
        hEnd.elim (fun h ↦ h ▸ hsub ⟨le_rfl, hcd⟩) (fun h ↦ h ▸ hsub ⟨hcd, le_rfl⟩)
      by_cases hxIoo : x ∈ Set.Ioo a b
      · simp [hIoo, hEnd, hxIoo]
      · have hxEnd : x = a ∨ x = b := by
          rcases eq_or_lt_of_le hxIcc.1 with rfl | hax <;>
            [exact Or.inl rfl; rcases eq_or_lt_of_le hxIcc.2 with rfl | hxb <;>
              [exact Or.inr rfl; exact (hxIoo ⟨hax, hxb⟩).elim]]
        simp [hIoo, hEnd, hxIoo, hxEnd]
    · simp [hIoo, hEnd]

/-- Lower bound `S.card ≤ nodeIndex a b S` whenever `↑S ⊆ Set.Icc a b`. -/
theorem card_le_nodeIndex_of_subset_Icc {a b : ℝ} {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc a b) : S.card ≤ nodeIndex a b S := by
  calc S.card = ∑ _x ∈ S, 1 := by simp
    _ ≤ nodeIndex a b S := Finset.sum_le_sum fun x hx ↦ by
      have hxIcc := hS hx
      by_cases hxIoo : x ∈ Set.Ioo a b
      · simp [hxIoo]
      · rcases eq_or_lt_of_le hxIcc.1 with rfl | hax <;>
          [simp [hxIoo]; rcases eq_or_lt_of_le hxIcc.2 with rfl | hxb <;>
            [simp [hxIoo]; exact (hxIoo ⟨hax, hxb⟩).elim]]

private lemma nodeIndex_add_endpoints_eq {a b : ℝ} (hab : a < b) {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc a b) :
    nodeIndex a b S + (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) = 2 * S.card := by
  classical
  have h1 : ∀ x ∈ S,
      (if x ∈ Set.Ioo a b then 2 else if x = a ∨ x = b then 1 else 0) +
        (if x = a then 1 else 0) + (if x = b then 1 else 0) = 2 := fun x hx ↦ by
    have hxIcc := hS hx
    by_cases hxIoo : x ∈ Set.Ioo a b
    · simp [hxIoo, hxIoo.1.ne', hxIoo.2.ne]
    · rcases eq_or_lt_of_le hxIcc.1 with rfl | hax
      · simp [hab.ne]
      · rcases eq_or_lt_of_le hxIcc.2 with rfl | hxb
        · simp [hab.ne']
        · exact (hxIoo ⟨hax, hxb⟩).elim
  have hsum := Finset.sum_congr rfl h1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, smul_eq_mul] at hsum
  rw [mul_comm] at hsum
  simpa [nodeIndex_def, add_assoc] using hsum

/-- Parity characterization of `nodeIndex`: for `a < b` and `↑S ⊆ Set.Icc a b`, `nodeIndex a b S`
is odd if and only if exactly one endpoint `a` or `b` belongs to `S`. -/
theorem nodeIndex_odd_iff {a b : ℝ} (hab : a < b) {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc a b) :
    Odd (nodeIndex a b S) ↔ (a ∈ S ↔ b ∉ S) := by
  have h := nodeIndex_add_endpoints_eq hab hS
  rw [Nat.odd_iff]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb] at h ⊢ <;> omega

/-- Exact value of `nodeIndex` for a closed node set containing both endpoints `a` and `b`. -/
theorem nodeIndex_closed_eq {a b : ℝ} (hab : a < b) {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc a b) (ha : a ∈ S) (hb : b ∈ S) :
    nodeIndex a b S = 2 * S.card - 2 := by
  have h := nodeIndex_add_endpoints_eq hab hS
  simp [ha, hb] at h
  omega

end NodeIndex

/-! ### Fundamental Theorems for Chebyshev Systems -/

section ChebyshevTheorems

private lemma uniformNodes_strictMono {a b : ℝ} (hab : a < b) (m : ℕ) :
    StrictMono (fun i : Fin m ↦ a + ((i : ℝ) / ((m : ℝ) + 1)) * (b - a)) := fun i j hij ↦ by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdiv : (i : ℝ) / ((m : ℝ) + 1) < (j : ℝ) / ((m : ℝ) + 1) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hm
  linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hab)]

private lemma uniformNodes_mem_Icc {a b : ℝ} (hab : a < b) (m : ℕ) (i : Fin m) :
    a + ((i : ℝ) / ((m : ℝ) + 1)) * (b - a) ∈ Set.Icc a b := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / ((m : ℝ) + 1) := div_nonneg (Nat.cast_nonneg _) hm.le
  have hi1 : (i : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
    (div_le_one hm).mpr (by exact_mod_cast (Nat.lt_succ_of_lt i.isLt).le)
  exact ⟨by nlinarith, by nlinarith⟩

/-- On a nondegenerate interval `[a, b]` (`a < b`), the restrictions of a Chebyshev system
`g : Fin m → ℝ → ℝ` to `Set.Icc a b` are linearly independent over `ℝ`. -/
theorem IsChebyshevSystemOn.linearIndependentOn {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hab : a < b) (hg : IsChebyshevSystemOn a b g) :
    LinearIndependent ℝ (fun j (t : Set.Icc a b) ↦ g j t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let x : Fin m → ℝ := fun i ↦ a + ((i : ℝ) / ((m : ℝ) + 1)) * (b - a)
  have hx := uniformNodes_strictMono hab m
  have hxIcc := uniformNodes_mem_Icc hab m
  have hmul : (collocationMatrix g x).mulVec c = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, collocationMatrix_apply, mul_comm] using
      congrFun hc ⟨x i, hxIcc i⟩
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (hg.det_ne_zero hx hxIcc) hmul)

/-- On a nondegenerate interval `[a, b]` (`a < b`), the functions of a Chebyshev system
`g : Fin m → ℝ → ℝ` are linearly independent in `ℝ → ℝ`. -/
theorem IsChebyshevSystemOn.linearIndependent {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hab : a < b) (hg : IsChebyshevSystemOn a b g) : LinearIndependent ℝ g := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact (Fintype.linearIndependent_iff.mp (hg.linearIndependentOn hab)) c
    (by ext t; simpa using congrFun hc t.1)

/-- A nontrivial linear combination `∑ j, c j * g j` of an `m`-element Chebyshev system on
`[a, b]` has strictly fewer than `m` zeros in `Set.Icc a b`. -/
theorem IsChebyshevSystemOn.card_zeros_lt {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsChebyshevSystemOn a b g) {c : Fin m → ℝ} (hc : c ≠ 0) {Z : Finset ℝ}
    (hZ : (Z : Set ℝ) ⊆ Set.Icc a b) (hzero : ∀ z ∈ Z, (∑ j, c j * g j z) = 0) :
    Z.card < m := by
  by_contra hle; push Not at hle
  let emb : Fin m ↪o ℝ := (Fin.castLEOrderEmb hle).trans (Z.orderEmbOfFin rfl)
  have hmem : ∀ i, emb i ∈ Z := fun i ↦ Finset.orderEmbOfFin_mem Z rfl (Fin.castLE hle i)
  have hmul : (collocationMatrix g emb).mulVec c = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using hzero (emb i) (hmem i)
  exact hc (Matrix.eq_zero_of_mulVec_eq_zero
    (hg.det_ne_zero emb.strictMono fun i ↦ hZ (hmem i)) hmul)

private lemma det_collocation_same_sign_of_lt {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsChebyshevSystemOn a b g) {x y : Fin m → ℝ}
    (hx : StrictMono x) (hxIcc : ∀ i, x i ∈ Set.Icc a b)
    (hy : StrictMono y) (hyIcc : ∀ i, y i ∈ Set.Icc a b) :
    0 < (collocationMatrix g x).det ↔ 0 < (collocationMatrix g y).det := by
  let γ : ℝ → Fin m → ℝ := fun t i ↦ (1 - t) * x i + t * y i
  have hγIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, γ t i ∈ Set.Icc a b := fun t ht i ↦ by
    have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    exact ⟨by nlinarith [(hxIcc i).1, (hyIcc i).1], by nlinarith [(hxIcc i).2, (hyIcc i).2]⟩
  have hγMono : ∀ t ∈ Set.Icc (0 : ℝ) 1, StrictMono (γ t) := fun t ht i j hij ↦ by
    have hlt_x : 0 < x j - x i := sub_pos.mpr (hx hij)
    have hlt_y : 0 < y j - y i := sub_pos.mpr (hy hij)
    have hdiff : γ t j - γ t i = (1 - t) * (x j - x i) + t * (y j - y i) := by dsimp [γ]; ring
    rw [← sub_pos, hdiff]
    rcases le_or_gt t (1 / 2) with ht_half | ht_half
    · have h1 : 0 < (1 - t) * (x j - x i) := mul_pos (by linarith) hlt_x
      have h2 : 0 ≤ t * (y j - y i) := mul_nonneg ht.1 hlt_y.le; linarith
    · have h1 : 0 ≤ (1 - t) * (x j - x i) := mul_nonneg (sub_nonneg.mpr ht.2) hlt_x.le
      have h2 : 0 < t * (y j - y i) := mul_pos (by linarith) hlt_y; linarith
  let φ : ℝ → ℝ := fun t ↦ (collocationMatrix g (γ t)).det
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    have hent : ∀ i j : Fin m, ContinuousOn (fun t ↦ collocationMatrix g (γ t) i j) (Set.Icc 0 1) :=
      fun i j ↦ (hg.continuousOn j).comp (by fun_prop) fun t ht ↦ hγIcc t ht i
    simp only [φ, Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ ↦
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ ↦ hent (σ i) i)
  have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 :=
    fun t ht ↦ hg.det_ne_zero (hγMono t ht) (hγIcc t ht)
  have hφ0 : φ 0 = (collocationMatrix g x).det := by simp [φ, γ]
  have hφ1 : φ 1 = (collocationMatrix g y).det := by simp [φ, γ]
  rw [← hφ0, ← hφ1]
  constructor <;> intro hpos
  · by_contra hle
    have hneg : φ 1 < 0 := lt_of_le_of_ne (not_lt.mp hle) (hφ_ne 1 ⟨zero_le_one, le_rfl⟩)
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hφ_cont ⟨hneg.le, hpos.le⟩
    exact hφ_ne t ht hft
  · by_contra hle
    have hneg : φ 0 < 0 := lt_of_le_of_ne (not_lt.mp hle) (hφ_ne 0 ⟨le_rfl, zero_le_one⟩)
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hφ_cont ⟨hneg.le, hpos.le⟩
    exact hφ_ne t ht hft

/-- **Constant sign of collocation determinants**: on `[a, b]` (`a ≤ b`), all strictly increasing
collocation determinants `(collocationMatrix g x).det` of a Chebyshev system have the same strict
sign (all positive or all negative). -/
theorem IsChebyshevSystemOn.det_pos_or_neg {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hab : a ≤ b) (hg : IsChebyshevSystemOn a b g) :
    (∀ x : Fin m → ℝ, StrictMono x → (∀ i, x i ∈ Set.Icc a b) →
      0 < (collocationMatrix g x).det) ∨
    (∀ x : Fin m → ℝ, StrictMono x → (∀ i, x i ∈ Set.Icc a b) →
      (collocationMatrix g x).det < 0) := by
  rcases lt_or_eq_of_le hab with hab_lt | rfl
  · let x₀ : Fin m → ℝ := fun i ↦ a + ((i : ℝ) / ((m : ℝ) + 1)) * (b - a)
    have hx₀ := uniformNodes_strictMono hab_lt m
    have hx₀Icc := uniformNodes_mem_Icc hab_lt m
    rcases lt_or_gt_of_ne (hg.det_ne_zero hx₀ hx₀Icc) with hneg | hpos
    · refine Or.inr fun x hx hxIcc ↦ ?_
      have hiff := det_collocation_same_sign_of_lt hg hx₀ hx₀Icc hx hxIcc
      exact lt_of_le_of_ne (not_lt.mp fun hp ↦ hneg.not_ge (hiff.mpr hp).le)
        (hg.det_ne_zero hx hxIcc)
    · exact Or.inl fun x hx hxIcc ↦ (det_collocation_same_sign_of_lt hg hx₀ hx₀Icc hx hxIcc).mp hpos
  · match m with
    | 0 => exact Or.inl fun x _ _ ↦ by simp
    | 1 =>
      let x₀ : Fin 1 → ℝ := fun _ ↦ a
      have hx₀ : StrictMono x₀ := fun i j hij ↦ by omega
      have hxeq : ∀ x : Fin 1 → ℝ, (∀ i, x i ∈ Set.Icc a a) → x = x₀ := fun x hxIcc ↦ by
        ext i; exact le_antisymm (hxIcc i).2 (hxIcc i).1
      rcases lt_or_gt_of_ne (hg.det_ne_zero hx₀ fun _ ↦ ⟨le_rfl, le_rfl⟩) with hneg | hpos
      · exact Or.inr fun x _ hxIcc ↦ by rwa [hxeq x hxIcc]
      · exact Or.inl fun x _ hxIcc ↦ by rwa [hxeq x hxIcc]
    | m + 2 =>
      refine Or.inl fun x hx hxIcc ↦ ?_
      have h01 : x 0 < x 1 := hx (by simp)
      have hx0 : x 0 = a := le_antisymm (hxIcc 0).2 (hxIcc 0).1
      have hx1 : x 1 = a := le_antisymm (hxIcc 1).2 (hxIcc 1).1
      exact False.elim (by linarith)

private lemma exists_superset_card_eq_of_subset_Icc {a b : ℝ} (m : ℕ) (hab : a < b) :
    ∀ k : ℕ, ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Set.Icc a b → S.card ≤ m → k = m - S.card →
      ∃ T : Finset ℝ, S ⊆ T ∧ (T : Set ℝ) ⊆ Set.Icc a b ∧ T.card = m
  | 0, S, hS, hle, hk => ⟨S, Finset.Subset.rfl, hS, by omega⟩
  | k + 1, S, hS, hle, hk => by
    obtain ⟨z, hzIcc, hzS⟩ := (Set.Icc_infinite hab).exists_notMem_finset S
    have hS' : ((insert z S : Finset ℝ) : Set ℝ) ⊆ Set.Icc a b := by
      intro y hy; rw [Finset.coe_insert, Set.mem_insert_iff] at hy
      exact hy.elim (fun h ↦ h ▸ hzIcc) fun h ↦ hS h
    have hcard' : (insert z S).card = S.card + 1 := Finset.card_insert_of_notMem hzS
    obtain ⟨T, hST, hTIcc, hTcard⟩ :=
      exists_superset_card_eq_of_subset_Icc m hab k (insert z S) hS' (by omega) (by omega)
    exact ⟨T, (Finset.subset_insert z S).trans hST, hTIcc, hTcard⟩

private def shiftSwap {m : ℕ} : ∀ (k d : ℕ), k + d < m → Equiv.Perm (Fin m)
  | _, 0, _ => 1
  | k, d + 1, hkd =>
    Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ * shiftSwap (k + 1) d (by omega)

private lemma shiftSwap_sign {m : ℕ} :
    ∀ (k d : ℕ) (hkd : k + d < m),
      Equiv.Perm.sign (shiftSwap k d hkd) = (-1 : ℤˣ) ^ d
  | _, 0, _ => by simp [shiftSwap]
  | k, d + 1, hkd => by
    have hk0 : k < m := by omega
    have hk1 : k + 1 < m := by omega
    have hne : (⟨k, hk0⟩ : Fin m) ≠ ⟨k + 1, hk1⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [shiftSwap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne,
      shiftSwap_sign (k + 1) d (by omega), pow_succ, mul_comm]

private lemma shiftSwap_apply_lt {m : ℕ} :
    ∀ (k d : ℕ) (hkd : k + d < m) (i : Fin m), i.1 < k → shiftSwap k d hkd i = i
  | _, 0, _, i, _ => rfl
  | k, d + 1, hkd, i, hi => by
    have hik : i.1 < k + 1 := by omega
    have h1 : shiftSwap (k + 1) d (by omega) i = i := shiftSwap_apply_lt (k + 1) d _ i hik
    have hk0 : k < m := by omega
    have hk1 : k + 1 < m := by omega
    have hne0 : i ≠ ⟨k, hk0⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    have hne1 : i ≠ ⟨k + 1, hk1⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [shiftSwap, Equiv.Perm.mul_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne hne0 hne1

private lemma shiftSwap_apply_last {m : ℕ} :
    ∀ (k d : ℕ) (hkd : k + d < m),
      shiftSwap k d hkd ⟨k + d, hkd⟩ = ⟨k, by omega⟩
  | k, 0, hkd => by simp [shiftSwap]
  | k, d + 1, hkd => by
    have hkd1 : (k + 1) + d < m := by omega
    have hidx : (⟨k + (d + 1), hkd⟩ : Fin m) = ⟨(k + 1) + d, hkd1⟩ := by
      ext; dsimp; omega
    rw [shiftSwap, Equiv.Perm.mul_apply, hidx, shiftSwap_apply_last (k + 1) d hkd1,
      Equiv.swap_apply_right]

private lemma shiftSwap_apply_mem {m : ℕ} :
    ∀ (k d : ℕ) (hkd : k + d < m) (i : Fin m), k ≤ i.1 → ∀ (_h2 : i.1 < k + d),
      shiftSwap k d hkd i = ⟨i.1 + 1, by omega⟩
  | _, 0, _, i, _, h2 => by omega
  | k, d + 1, hkd, i, h1, h2 => by
    rw [shiftSwap, Equiv.Perm.mul_apply]
    have hk0 : k < m := by omega
    have hk1 : k + 1 < m := by omega
    rcases eq_or_lt_of_le h1 with hik | hik
    · have hi : i = ⟨k, hk0⟩ := Fin.ext hik.symm
      have hlt : i.1 < k + 1 := by omega
      rw [shiftSwap_apply_lt (k + 1) d (by omega) i hlt]
      have hsw : Equiv.swap (⟨k, hk0⟩ : Fin m) ⟨k + 1, hk1⟩ i = ⟨k + 1, hk1⟩ := by
        rw [hi, Equiv.swap_apply_left]
      rw [hsw]
      ext; dsimp; omega
    · have hi1 : k + 1 ≤ i.1 := hik
      have hi2 : i.1 < (k + 1) + d := by omega
      rw [shiftSwap_apply_mem (k + 1) d (by omega) i hi1 hi2]
      have hi_lt : i.1 + 1 < m := by omega
      have hne0 : (⟨i.1 + 1, hi_lt⟩ : Fin m) ≠ ⟨k, hk0⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hne1 : (⟨i.1 + 1, hi_lt⟩ : Fin m) ≠ ⟨k + 1, hk1⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      exact Equiv.swap_apply_of_ne_of_ne hne0 hne1

private lemma not_zero_mem_posSpan_le {a b : ℝ} {m r : ℕ} {g : Fin m → ℝ → ℝ}
    (hab : a < b) (hg : IsChebyshevSystemOn a b g) (hr_pos : 1 ≤ r) (hrm : r ≤ m)
    {S : Finset ℝ} (hS_card : S.card = r) (hS_Icc : (S : Set ℝ) ⊆ Set.Icc a b)
    {w' : Fin r → ℝ} (hw'0 : ∀ k, 0 < w' k)
    (hsum' : ∑ k : Fin r, w' k • (fun j ↦ g j (S.orderEmbOfFin hS_card k)) = 0) : False := by
  classical
  let t : Fin r ↪o ℝ := S.orderEmbOfFin hS_card
  obtain ⟨T, hST, hTIcc, hTcard⟩ :=
    exists_superset_card_eq_of_subset_Icc m hab (m - S.card) S hS_Icc (by omega) rfl
  let y : Fin m ↪o ℝ := T.orderEmbOfFin hTcard
  have hy_Icc : ∀ i, y i ∈ Set.Icc a b := fun i ↦ hTIcc (Finset.orderEmbOfFin_mem T hTcard i)
  have ht_in_range : ∀ k : Fin r, t k ∈ Set.range y := fun k ↦ by
    have hkT : t k ∈ T := hST (Finset.orderEmbOfFin_mem S hS_card k)
    rwa [← Finset.mem_coe, ← Finset.range_orderEmbOfFin T hTcard] at hkT
  let φ : Fin r → Fin m := fun k ↦ Classical.choose (ht_in_range k)
  have hφ_eq : ∀ k, y (φ k) = t k := fun k ↦ Classical.choose_spec (ht_in_range k)
  have hφ_inj : Function.Injective φ := fun k₁ k₂ hk ↦ t.injective <| by
    rw [← hφ_eq k₁, ← hφ_eq k₂, hk]
  let v : Fin m → ℝ := Function.extend φ w' 0
  have hv_mul : ((collocationMatrix g y)ᵀ).mulVec v = 0 := by
    ext j
    have hcomp := congrFun hsum' j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hcomp
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, collocationMatrix_apply,
      Pi.zero_apply]
    rw [← hcomp]
    exact (Fintype.sum_of_injective φ hφ_inj (fun k ↦ w' k * g j (t k))
      (fun i ↦ g j (y i) * v i)
      (fun i hi ↦ by simp [v, Function.extend_apply' _ _ _ hi])
      (fun k ↦ by simp [v, hφ_eq k, hφ_inj.extend_apply w' 0 k, mul_comm])).symm
  have hdetT : ((collocationMatrix g y)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact hg.det_ne_zero y.strictMono hy_Icc
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hv_mul
  have h0pos : 0 < w' ⟨0, hr_pos⟩ := hw'0 ⟨0, hr_pos⟩
  have hv_val : v (φ ⟨0, hr_pos⟩) = w' ⟨0, hr_pos⟩ := hφ_inj.extend_apply w' 0 ⟨0, hr_pos⟩
  have hv_zero : v (φ ⟨0, hr_pos⟩) = 0 := congrFun hv0 _
  linarith

private lemma not_zero_mem_posSpan_even_succ {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hg : IsChebyshevSystemOn a b g) {t' : Fin (2 * n + 1) → ℝ}
    (ht'_mono : StrictMono t') (ht'_Icc : ∀ k, t' k ∈ Set.Icc a b)
    {w'' : Fin (2 * n + 1) → ℝ} (hw''0 : ∀ k, 0 < w'' k)
    (hsum'' : ∑ k : Fin (2 * n + 1), w'' k • (fun j ↦ g j (t' k)) = 0) : False := by
  let u : ℝ → Fin (2 * n) → ℝ := fun t j ↦ g j t
  let x : Fin (2 * n) → ℝ := fun i ↦ t' i.castSucc
  let y : Fin (2 * n) → ℝ := fun i ↦ if i.1 = 0 then t' 0 else t' i.succ
  have hx_mono : StrictMono x := fun i j hij ↦ ht'_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have hy_mono : StrictMono y := by
    intro i j hij
    change i.1 < j.1 at hij
    by_cases hi0 : i.1 = 0
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [y, hi0, ↓reduceIte, hj0]
      exact ht'_mono (by simp [Fin.lt_def])
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [y, hi0, ↓reduceIte, hj0]
      exact ht'_mono (Fin.succ_lt_succ_iff.mpr hij)
  have hx_Icc : ∀ i, x i ∈ Set.Icc a b := fun i ↦ ht'_Icc i.castSucc
  have hy_Icc : ∀ i, y i ∈ Set.Icc a b := fun i ↦ by
    by_cases hi0 : i.1 = 0 <;> simp [y, hi0, ht'_Icc]
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let i1_big : Fin (2 * n + 1) := i1.castSucc
  have hw1_pos : 0 < w'' i1_big := hw''0 i1_big
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := collocationMatrix g x
  let c_last : ℝ := -(w'' (Fin.last (2 * n)) / w'' i1_big)
  let α' : Fin (2 * n) → ℝ := fun k ↦ if k = i1 then 0 else -(w'' k.castSucc / w'' i1_big)
  have hA_row : A i1 = c_last • u (t' (Fin.last (2 * n))) + ∑ k : Fin (2 * n), α' k • A k := by
    have hA_row_eq : ∀ k : Fin (2 * n), A k = u (t' k.castSucc) := fun k ↦ by ext j; simp [A, x, u]
    have hcast_sum : (∑ k : Fin (2 * n), w'' k.castSucc • A k) +
        w'' (Fin.last (2 * n)) • u (t' (Fin.last (2 * n))) = 0 := by
      simpa only [hA_row_eq, ← Fin.sum_univ_castSucc (fun k ↦ w'' k • u (t' k))] using hsum''
    have hsplit : w'' i1_big • A i1 + (∑ k ∈ Finset.univ.erase i1, w'' k.castSucc • A k) +
        w'' (Fin.last (2 * n)) • u (t' (Fin.last (2 * n))) = 0 := by
      simpa [i1_big, Finset.add_sum_erase _ _ (Finset.mem_univ i1)] using hcast_sum
    have hsolve := eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left hsplit)
    have hmul : A i1 = (w'' i1_big)⁻¹ • (-(w'' (Fin.last (2 * n)) • u (t' (Fin.last (2 * n)))) -
        ∑ k ∈ Finset.univ.erase i1, w'' k.castSucc • A k) := by
      rw [← hsolve, smul_smul, inv_mul_cancel₀ hw1_pos.ne', one_smul]
    rw [hmul, smul_sub, smul_neg, smul_smul, Finset.smul_sum,
      ← Finset.add_sum_erase _ (fun k ↦ α' k • A k) (Finset.mem_univ i1)]
    simp only [α', ↓reduceIte, zero_smul, zero_add]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [← neg_smul]; congr 1; simp only [c_last]; ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ i1 := (Finset.mem_erase.mp hk).1
      simp only [hne, ↓reduceIte, smul_smul, ← neg_smul]; congr 1; ring
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := A.updateRow i1 (u (t' (Fin.last (2 * n))))
  have hdetA_last : A.det = c_last * M.det := by
    have h1 : A = A.updateRow i1 (c_last • u (t' (Fin.last (2 * n))) +
        ∑ k : Fin (2 * n), α' k • A k) := by rw [← hA_row, Matrix.updateRow_eq_self]
    conv_lhs => rw [h1]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_sum]
    simp [α', M]
  let τ : Equiv.Perm (Fin (2 * n)) := shiftSwap 1 (2 * n - 2) (by omega)
  have hB_eq : collocationMatrix g y = M.submatrix τ id := by
    ext i j; simp only [collocationMatrix_apply, Matrix.submatrix_apply, id_eq]
    by_cases hi0 : i.1 = 0
    · have hτ0 : τ i = i := shiftSwap_apply_lt 1 (2 * n - 2) (by omega) i (by omega)
      have hτ_ne : τ i ≠ i1 := by
        rw [hτ0]; intro h; have hv := congrArg Fin.val h; dsimp [i1] at hv; omega
      have hcast0 : (τ i).castSucc = 0 := by rw [hτ0]; ext; simp [hi0]
      simp [y, hi0, M, Matrix.updateRow_ne hτ_ne, A, x, hcast0]
    · by_cases hi_last : i.1 = 2 * n - 1
      · have hi_eq : i = ⟨1 + (2 * n - 2), by omega⟩ := Fin.ext (by dsimp; omega)
        have hτ_last : τ i = i1 := by
          rw [hi_eq]; exact shiftSwap_apply_last 1 (2 * n - 2) (by omega)
        have hisucc : i.succ = Fin.last (2 * n) := by ext; simp [hi_last]; omega
        simp [y, hi0, M, hτ_last, u, hisucc]
      · have hτi : τ i = ⟨i.1 + 1, by omega⟩ :=
          shiftSwap_apply_mem 1 (2 * n - 2) (by omega) i (by omega) (by omega)
        have hτ_ne : τ i ≠ i1 := by
          rw [hτi]; intro h; have hv := congrArg Fin.val h; dsimp [i1] at hv; omega
        have hcast : (τ i).castSucc = i.succ := by rw [hτi]; ext; simp
        simp [y, hi0, M, Matrix.updateRow_ne hτ_ne, A, x, hcast]
  have hsign_τ : Equiv.Perm.sign τ = 1 := by
    rw [shiftSwap_sign]; exact Even.neg_one_pow ⟨n - 1, by omega⟩
  have hdet_B : (collocationMatrix g y).det = M.det := by
    rw [hB_eq, Matrix.det_permute, hsign_τ]; simp
  have hc_neg : c_last < 0 := by linarith [div_pos (hw''0 (Fin.last (2 * n))) hw1_pos]
  have hdet_rel : A.det = c_last * (collocationMatrix g y).det := by rw [hdetA_last, hdet_B]
  have hsame : 0 < A.det ↔ 0 < (collocationMatrix g y).det :=
    det_collocation_same_sign_of_lt hg hx_mono hx_Icc hy_mono hy_Icc
  rcases lt_or_gt_of_ne (hg.det_ne_zero hy_mono hy_Icc) with hB_neg | hB_pos
  · have hA_neg : A.det < 0 := lt_of_le_of_ne (not_lt.mp fun h ↦ hB_neg.not_ge (hsame.mp h).le)
      (hg.det_ne_zero hx_mono hx_Icc)
    linarith [mul_pos_of_neg_of_neg hc_neg hB_neg]
  · have hA_pos : 0 < A.det := hsame.mpr hB_pos
    linarith [mul_neg_of_neg_of_pos hc_neg hB_pos]

/-- **Convex-hull separation (origin exclusion)**: for `n ≥ 1`, `a < b`, and an even-dimensional
Chebyshev system `g : Fin (2 * n) → ℝ → ℝ` on `[a, b]`, the origin `0 : Fin (2 * n) → ℝ` does
not lie in the convex hull of the moment curve `{t ↦ (g j t) | t ∈ [a, b]}`. -/
theorem IsChebyshevSystemOn.zero_notMem_convexHull_even {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g) :
    (0 : Fin (2 * n) → ℝ) ∉ convexHull ℝ ((fun t j ↦ g j t) '' Set.Icc a b) := by
  classical
  intro h0
  let u : ℝ → Fin (2 * n) → ℝ := fun t j ↦ g j t
  obtain ⟨ι, _, z, w, hzs, hz, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hne : Nonempty ι := by
    by_contra hemp; simp [not_nonempty_iff.1 hemp] at hw1
  have hr_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hr_le : Fintype.card ι ≤ 2 * n + 1 := by
    have h := hz.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [Module.finrank_fin_fun] using h
  have hz_mem : ∀ i : ι, ∃ t ∈ Set.Icc a b, u t = z i := fun i ↦ hzs (Set.mem_range_self i)
  let t_raw : ι → ℝ := fun i ↦ Classical.choose (hz_mem i)
  have ht_Icc : ∀ i, t_raw i ∈ Set.Icc a b := fun i ↦ (Classical.choose_spec (hz_mem i)).1
  have hu_eq : ∀ i, u (t_raw i) = z i := fun i ↦ (Classical.choose_spec (hz_mem i)).2
  have ht_inj : Function.Injective t_raw := fun i₁ i₂ h ↦ hz.injective <| by
    rw [← hu_eq i₁, ← hu_eq i₂, h]
  let r := Fintype.card ι
  let S : Finset ℝ := Finset.univ.image t_raw
  have hS_card : S.card = r := by rw [Finset.card_image_of_injective _ ht_inj, Finset.card_univ]
  have hS_Icc : (S : Set ℝ) ⊆ Set.Icc a b := fun r' hr' ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr'); exact hi ▸ ht_Icc i
  let t : Fin r ↪o ℝ := S.orderEmbOfFin hS_card
  have ht_mem_Icc : ∀ k, t k ∈ Set.Icc a b := fun k ↦ hS_Icc (Finset.orderEmbOfFin_mem S hS_card k)
  have hrange : Set.range t_raw = Set.range t := by
    have hrS : (S : Set ℝ) = Set.range t_raw := by ext x; simp [S]
    rw [← hrS, Finset.range_orderEmbOfFin]
  let e : Fin r ≃ ι := equivOfRangeEq t.injective ht_inj hrange.symm
  have hte : ∀ k, t_raw (e k) = t k := equivOfRangeEq_apply t.injective ht_inj hrange.symm
  let w' : Fin r → ℝ := fun k ↦ w (e k)
  have hw'0 : ∀ k, 0 < w' k := fun k ↦ hw0 (e k)
  have hsum' : ∑ k : Fin r, w' k • u (t k) = 0 := by
    calc ∑ k : Fin r, w' k • u (t k)
        = ∑ k : Fin r, w (e k) • z (e k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← hte k, hu_eq (e k)]
      _ = ∑ i : ι, w i • z i := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = 0 := hsum
  rcases Nat.lt_or_ge r (2 * n + 1) with hr_lt | hr_eq
  · exact not_zero_mem_posSpan_le hab hg hr_pos (Nat.lt_succ_iff.mp hr_lt) hS_card hS_Icc
      hw'0 hsum'
  · have hreq : r = 2 * n + 1 := le_antisymm hr_le hr_eq
    exact not_zero_mem_posSpan_even_succ hn hg
      (fun i j hij ↦ t.strictMono (Fin.lt_def.mpr hij))
      (fun k ↦ ht_mem_Icc (finCongr hreq.symm k))
      (fun k ↦ hw'0 (finCongr hreq.symm k))
      (by rw [← hsum']; exact Fintype.sum_equiv (finCongr hreq.symm) _ _ (fun _ ↦ rfl))

/-- **Existence of a strictly positive linear combination**: for `n ≥ 1`, `a < b`, and an
even-dimensional Chebyshev system `g : Fin (2 * n) → ℝ → ℝ` on `[a, b]`, there exists
`c : Fin (2 * n) → ℝ` such that `0 < ∑ j, c j * g j t` for all `t ∈ Set.Icc a b`. -/
theorem IsChebyshevSystemOn.exists_pos_linearComb_even {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g) :
    ∃ c : Fin (2 * n) → ℝ, ∀ t ∈ Set.Icc a b, 0 < ∑ j, c j * g j t := by
  let u : ℝ → Fin (2 * n) → ℝ := fun t j ↦ g j t
  let Q : Set (Fin (2 * n) → ℝ) := u '' Set.Icc a b
  have hQ_comp : IsCompact Q :=
    isCompact_Icc.image_of_continuousOn (continuousOn_pi.mpr fun j ↦ hg.continuousOn j)
  obtain ⟨L, μ, hL0, hLQ⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ Q) hQ_comp.convexHull.isClosed (hg.zero_notMem_convexHull_even hn hab)
  rw [map_zero] at hL0
  let c : Fin (2 * n) → ℝ := fun j ↦ L (Pi.single j 1)
  have hL_eq : ∀ z : Fin (2 * n) → ℝ, L z = ∑ j : Fin (2 * n), c j * z j := fun z ↦ by
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsingle : Pi.single j (z j) = z j • Pi.single j (1 : ℝ) := by
      ext k; by_cases hk : k = j <;> simp [hk]
    rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  refine ⟨c, fun t ht ↦ ?_⟩
  have hLt := hLQ (u t) (subset_convexHull ℝ Q ⟨t, ht, rfl⟩)
  rw [hL_eq (u t)] at hLt
  exact hL0.trans hLt

end ChebyshevTheorems

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The monomial basis `fun (j : Fin m) x ↦ x ^ (j : ℕ)` forms a $C^1$ Chebyshev system on
every interval `[a, b]`. -/
theorem isC1ChebyshevSystemOn_monomial (a b : ℝ) (m : ℕ) :
    IsC1ChebyshevSystemOn a b (fun (j : Fin m) x ↦ x ^ (j : ℕ)) := by
  refine ⟨fun j t _ ↦ differentiableAt_id.pow (j : ℕ), fun j ↦ ?_,
    fun j ↦ (continuous_pow (j : ℕ)).continuousOn, fun x hx _ ↦ ?_⟩
  · have hderiv : deriv (fun t : ℝ ↦ t ^ (j : ℕ)) = fun t ↦ (j : ℝ) * t ^ ((j : ℕ) - 1) := by
      ext t; simp
    rw [hderiv]; exact (continuous_const.mul (continuous_pow _)).continuousOn
  · change (Matrix.vandermonde x).det ≠ 0
    rw [Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hx (Finset.mem_Ioi.mp hj)).ne'

/-- The pair `(1, cos (π x))` fails to be a Chebyshev system on `[0, 2]` because the collocation
matrix at `(0, 2)` is singular. -/
theorem not_isChebyshevSystemOn_const_cos :
    ¬ IsChebyshevSystemOn 0 2 ![fun _ ↦ 1, fun x ↦ Real.cos (Real.pi * x)] := by
  intro h
  let x : Fin 2 → ℝ := ![0, 2]
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [x]
  have hxIcc : ∀ i, x i ∈ Set.Icc (0 : ℝ) 2 := fun i ↦ by fin_cases i <;> norm_num [x]
  apply h.det_ne_zero hx hxIcc
  rw [Matrix.det_fin_two]
  simp [x, mul_comm Real.pi 2, Real.cos_two_pi]

end Witnesses

end Quadrature
