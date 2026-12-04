/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Self-Similar Systems, Scaling Zeta Functions, Complex Dimensions, and Lower Similarity Dimension

This module develops foundational definitions and analytic properties for self-similar iterated
function systems, lattice and nonlattice contraction ratio families, linear scaling operators,
scaling Dirichlet polynomials and zeta functions, complex dimensions, and the lower similarity
dimension:

1. **Self-similar systems and self-similar sets**: `Dynamics.IsSelfSimilarSystem` for finite
   families of contracting similarities on a metric space, its embedding into hyperbolic IFSs
   (`Dynamics.IsSelfSimilarSystem.toIsHyperbolicIFS`), and `Dynamics.IsSelfSimilarSet` for compact
   attractors of finite nonempty self-similar systems in Euclidean space
   `EuclideanSpace ℝ (Fin N)`.
2. **Lattice and nonlattice contraction ratios**: `Dynamics.IsLatticeRatios` and
   `Dynamics.IsNonlatticeRatios`, closure of constant ratio families
   (`Dynamics.isLatticeRatios_const`), and the rational-power relation
   `Dynamics.IsLatticeRatios.exists_pow_eq_pow`.
3. **Dilation and scaling operators**: `Dynamics.dilationOp`, `Dynamics.scalingOp`, and
   `Dynamics.systemScalingOp`, with composition and linearity identities.
4. **Scaling Dirichlet polynomials, scaling zeta functions, and complex dimensions**:
   `Dynamics.scalingDirichletPoly`, `Dynamics.scalingZeta`, `Dynamics.systemScalingZeta`,
   `Dynamics.scalingComplexDims`, and `Dynamics.systemComplexDims`, together with the upper
   abscissa bound `Dynamics.re_le_similarityDim_of_mem_systemComplexDims`.
5. **Lower similarity pressure and lower similarity dimension**:
   `Dynamics.lowerSimilarityPressure` and `Dynamics.lowerSimilarityDim`, with strict monotonicity,
   continuity, asymptotic limits, unique root existence, homogeneity identity
   `Dynamics.lowerSimilarityDim_const`, ordering `Dynamics.lowerSimilarityDim_le_similarityDim`,
   and the lower abscissa bound `Dynamics.lowerSimilarityDim_le_re_of_mem_systemComplexDims`.
6. **Concrete non-vacuity witnesses**: middle-thirds Cantor ratios and Euclidean attractor,
   dyadic two-ratio lattice `![1 / 2, 1 / 4]`, and nonlattice two-ratio family `![1 / 2, 1 / 3]`.

All theorems in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Dynamics.IsSelfSimilarSystem`, `Dynamics.IsSelfSimilarSet`: self-similar iterated function
  systems on a metric space and their Euclidean compact attractors.
- `Dynamics.IsLatticeRatios`, `Dynamics.IsNonlatticeRatios`: lattice and nonlattice contraction
  ratio families.
- `Dynamics.dilationOp`, `Dynamics.scalingOp`, `Dynamics.systemScalingOp`: dilation and weighted or
  system scaling operators on functions `ℝ → E`.
- `Dynamics.scalingDirichletPoly`, `Dynamics.scalingZeta`, `Dynamics.systemScalingZeta`,
  `Dynamics.scalingComplexDims`, `Dynamics.systemComplexDims`: scaling Dirichlet polynomials,
  scaling zeta functions, and complex dimensions.
- `Dynamics.lowerSimilarityPressure`, `Dynamics.lowerSimilarityDim`: lower similarity pressure and
  lower similarity dimension.

## Main results

- `Dynamics.IsSelfSimilarSystem.toIsHyperbolicIFS`, `Dynamics.IsSelfSimilarSet.isCompact`,
  `Dynamics.IsSelfSimilarSet.nonempty`: hyperbolicity and attractor compactness/nonemptiness.
- `Dynamics.isLatticeRatios_const`, `Dynamics.IsLatticeRatios.exists_pow_eq_pow`: constant
  lattice families and rational-power commensurability.
- `Dynamics.dilationOp_one`, `Dynamics.dilationOp_comp`, `Dynamics.scalingOp_add`,
  `Dynamics.scalingOp_smul`, `Dynamics.systemScalingOp_eq_scalingOp`: algebraic scaling laws.
- `Dynamics.norm_sum_cpow_lt_one_of_similarityDim_lt_re`,
  `Dynamics.similarityDim_mem_systemComplexDims`,
  `Dynamics.re_le_similarityDim_of_mem_systemComplexDims`: Dirichlet norm contraction above the
  similarity dimension and upper abscissa bound for complex dimensions.
- `Dynamics.strictMono_lowerSimilarityPressure`, `Dynamics.continuous_lowerSimilarityPressure`,
  `Dynamics.tendsto_lowerSimilarityPressure_atBot`,
  `Dynamics.tendsto_lowerSimilarityPressure_atTop`,
  `Dynamics.existsUnique_lowerSimilarityPressure_eq_one`,
  `Dynamics.lowerSimilarityPressure_lowerSimilarityDim_eq_one`,
  `Dynamics.eq_lowerSimilarityDim_of_lowerSimilarityPressure_eq_one`,
  `Dynamics.lowerSimilarityDim_const`, `Dynamics.lowerSimilarityDim_le_similarityDim`,
  `Dynamics.lowerSimilarityDim_le_re_of_mem_systemComplexDims`: analytic properties of lower
  similarity pressure, coincidence on constant ratios, ordering, and lower abscissa bound.
- `Dynamics.isLatticeRatios_cantorRatios`, `Dynamics.lowerSimilarityDim_cantorRatios`,
  `Dynamics.isLatticeRatios_half_quarter`, `Dynamics.isNonlatticeRatios_half_third`,
  `Dynamics.exists_isSelfSimilarSet`: concrete lattice, nonlattice, and Euclidean witnesses.

## References

- P. A. P. Moran, *Additive functions of intervals and Hausdorff measure*,
  Math. Proc. Cambridge Philos. Soc. **42** (1946), 15–23, `doi:10.1017/s0305004100022684`.
- J. E. Hutchinson, *Fractals and self similarity*,
  Indiana Univ. Math. J. **30** (1981), no. 5, 713–747, `doi:10.1512/iumj.1981.30.30055`.
- G. A. Edgar, *Measure, Topology, and Fractal Geometry*,
  Undergraduate Texts in Mathematics, Springer, 1990, `doi:10.1007/978-1-4757-4134-6`.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*,
  2nd ed., John Wiley & Sons, 2003, `doi:10.1002/0470013850`.
- M. L. Lapidus and M. van Frankenhuijsen,
  *Fractal Geometry, Complex Dimensions and Zeta Functions*,
  Springer Monographs in Mathematics, Springer, 2006, `doi:10.1007/978-0-387-35208-4`.

## Tags

iterated function system, self-similar set, scaling zeta function, complex dimensions,
lower similarity dimension
-/

public section

open Filter Set
open scoped Topology

namespace Dynamics

/-! ### Section 1: Self-Similar Systems and Self-Similar Sets -/

section SelfSimilarSystems

variable {ι X : Type*}

/-- A family of maps $w : \iota \to X \to X$ on a metric space $X$ is a self-similar system with
contraction ratios $r : \iota \to \mathbb{R}$ if every branch $w_i$ is a contracting similarity
with ratio $r_i \in (0, 1)$. -/
def IsSelfSimilarSystem [MetricSpace X] (r : ι → ℝ) (w : ι → X → X) : Prop :=
  ∀ i : ι, IsContractingSimilarity (r i) (w i)

/-- Definitional equality for `Dynamics.IsSelfSimilarSystem`. -/
lemma isSelfSimilarSystem_def [MetricSpace X] (r : ι → ℝ) (w : ι → X → X) :
    IsSelfSimilarSystem r w = ∀ i : ι, IsContractingSimilarity (r i) (w i) := by
  rfl

/-- Characterization of `Dynamics.IsSelfSimilarSystem`. -/
@[simp, grind =]
lemma isSelfSimilarSystem_iff [MetricSpace X] {r : ι → ℝ} {w : ι → X → X} :
    IsSelfSimilarSystem r w ↔ ∀ i : ι, IsContractingSimilarity (r i) (w i) :=
  Iff.rfl

/-- Every contraction ratio of a self-similar system is strictly positive. -/
lemma IsSelfSimilarSystem.ratio_pos [MetricSpace X] {r : ι → ℝ} {w : ι → X → X}
    (h : IsSelfSimilarSystem r w) (i : ι) : 0 < r i :=
  (h i).pos

/-- Every contraction ratio of a self-similar system is strictly less than $1$. -/
lemma IsSelfSimilarSystem.ratio_lt_one [MetricSpace X] {r : ι → ℝ} {w : ι → X → X}
    (h : IsSelfSimilarSystem r w) (i : ι) : r i < 1 :=
  (h i).lt_one

/-- Every finite self-similar system on a metric space is a hyperbolic iterated function system. -/
theorem IsSelfSimilarSystem.toIsHyperbolicIFS [Finite ι] [MetricSpace X]
    {r : ι → ℝ} {w : ι → X → X} (h : IsSelfSimilarSystem r w) :
    IsHyperbolicIFS w :=
  isHyperbolicIFS_of_isContractingSimilarity h

/-- A subset $A \subseteq \mathbb{R}^N$ is a self-similar set if it is the compact attractor of
some finite nonempty self-similar system on `EuclideanSpace ℝ (Fin N)`. -/
def IsSelfSimilarSet {N : ℕ} (A : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∃ (m : ℕ) (hm : 0 < m) (r : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (h : IsSelfSimilarSystem r w),
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    A = ((h.toIsHyperbolicIFS).attractor : Set (EuclideanSpace ℝ (Fin N)))

/-- Definitional equality for `Dynamics.IsSelfSimilarSet`. -/
lemma isSelfSimilarSet_def {N : ℕ} (A : Set (EuclideanSpace ℝ (Fin N))) :
    IsSelfSimilarSet A =
      ∃ (m : ℕ) (hm : 0 < m) (r : Fin m → ℝ)
        (w : Fin m → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (h : IsSelfSimilarSystem r w),
        have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
        A = ((h.toIsHyperbolicIFS).attractor : Set (EuclideanSpace ℝ (Fin N))) := by
  rfl

/-- Characterization of `Dynamics.IsSelfSimilarSet`. -/
lemma isSelfSimilarSet_iff {N : ℕ} {A : Set (EuclideanSpace ℝ (Fin N))} :
    IsSelfSimilarSet A ↔
      ∃ (m : ℕ) (hm : 0 < m) (r : Fin m → ℝ)
        (w : Fin m → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (h : IsSelfSimilarSystem r w),
        have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
        A = ((h.toIsHyperbolicIFS).attractor : Set (EuclideanSpace ℝ (Fin N))) :=
  Iff.rfl

/-- Every self-similar set in $\mathbb{R}^N$ is compact. -/
theorem IsSelfSimilarSet.isCompact {N : ℕ} {A : Set (EuclideanSpace ℝ (Fin N))}
    (hA : IsSelfSimilarSet A) : IsCompact A := by
  rcases hA with ⟨m, hm, r, w, h, rfl⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact (h.toIsHyperbolicIFS).attractor.isCompact

/-- Every self-similar set in $\mathbb{R}^N$ is nonempty. -/
theorem IsSelfSimilarSet.nonempty {N : ℕ} {A : Set (EuclideanSpace ℝ (Fin N))}
    (hA : IsSelfSimilarSet A) : A.Nonempty := by
  rcases hA with ⟨m, hm, r, w, h, rfl⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact (h.toIsHyperbolicIFS).attractor.nonempty

end SelfSimilarSystems

/-! ### Section 2: Lattice and Nonlattice Contraction Ratios -/

section LatticeRatios

variable {ι : Type*}

/-- A family of contraction ratios $r : \iota \to \mathbb{R}$ is lattice if $0 < r_i < 1$ for all
$i$ and there exists a multiplicative generator $r_0 \in (0, 1)$ such that each $r_i$ is a positive
integer power of $r_0$. -/
def IsLatticeRatios (r : ι → ℝ) : Prop :=
  (∀ i, 0 < r i ∧ r i < 1) ∧
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ i, ∃ m : ℕ, 0 < m ∧ r i = r₀ ^ m

/-- Definitional equality for `Dynamics.IsLatticeRatios`. -/
lemma isLatticeRatios_def (r : ι → ℝ) :
    IsLatticeRatios r =
      ((∀ i, 0 < r i ∧ r i < 1) ∧
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ i, ∃ m : ℕ, 0 < m ∧ r i = r₀ ^ m) := by
  rfl

/-- Characterization of `Dynamics.IsLatticeRatios`. -/
@[simp, grind =]
lemma isLatticeRatios_iff {r : ι → ℝ} :
    IsLatticeRatios r ↔
      (∀ i, 0 < r i ∧ r i < 1) ∧
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ i, ∃ m : ℕ, 0 < m ∧ r i = r₀ ^ m :=
  Iff.rfl

/-- Every ratio in a lattice family is strictly positive. -/
lemma IsLatticeRatios.pos {r : ι → ℝ} (hr : IsLatticeRatios r) (i : ι) : 0 < r i :=
  (hr.1 i).1

/-- Every ratio in a lattice family is strictly less than $1$. -/
lemma IsLatticeRatios.lt_one {r : ι → ℝ} (hr : IsLatticeRatios r) (i : ι) : r i < 1 :=
  (hr.1 i).2

/-- A family of contraction ratios $r : \iota \to \mathbb{R}$ is nonlattice if $0 < r_i < 1$ for
all $i$ and $r$ is not lattice. -/
def IsNonlatticeRatios (r : ι → ℝ) : Prop :=
  (∀ i, 0 < r i ∧ r i < 1) ∧ ¬ IsLatticeRatios r

/-- Definitional equality for `Dynamics.IsNonlatticeRatios`. -/
lemma isNonlatticeRatios_def (r : ι → ℝ) :
    IsNonlatticeRatios r = ((∀ i, 0 < r i ∧ r i < 1) ∧ ¬ IsLatticeRatios r) := by
  rfl

/-- Characterization of `Dynamics.IsNonlatticeRatios`. -/
lemma isNonlatticeRatios_iff {r : ι → ℝ} :
    IsNonlatticeRatios r ↔ (∀ i, 0 < r i ∧ r i < 1) ∧ ¬ IsLatticeRatios r :=
  Iff.rfl

/-- Every ratio in a nonlattice family is strictly positive. -/
lemma IsNonlatticeRatios.pos {r : ι → ℝ} (hr : IsNonlatticeRatios r) (i : ι) : 0 < r i :=
  (hr.1 i).1

/-- Every ratio in a nonlattice family is strictly less than $1$. -/
lemma IsNonlatticeRatios.lt_one {r : ι → ℝ} (hr : IsNonlatticeRatios r) (i : ι) : r i < 1 :=
  (hr.1 i).2

/-- A nonlattice ratio family is not lattice. -/
lemma IsNonlatticeRatios.not_isLatticeRatios {r : ι → ℝ} (hr : IsNonlatticeRatios r) :
    ¬ IsLatticeRatios r :=
  hr.2

/-- Every constant family of contraction ratios $\rho \in (0, 1)$ is lattice. -/
theorem isLatticeRatios_const {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsLatticeRatios (fun _ : ι ↦ ρ) :=
  ⟨fun _ ↦ ⟨hρ0, hρ1⟩, ρ, hρ0, hρ1, fun _ ↦ ⟨1, Nat.one_pos, (pow_one ρ).symm⟩⟩

/-- Any two ratios in a lattice family are commensurable in positive integer powers: there exist
$a, b \in \mathbb{N}_{> 0}$ with $r_i^a = r_j^b$. -/
theorem IsLatticeRatios.exists_pow_eq_pow {r : ι → ℝ} (hr : IsLatticeRatios r) (i j : ι) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ r i ^ a = r j ^ b := by
  rcases hr.2 with ⟨r₀, _, _, hpow⟩
  rcases hpow i with ⟨mi, hmi, hri⟩
  rcases hpow j with ⟨mj, hmj, hrj⟩
  refine ⟨mj, mi, hmj, hmi, ?_⟩
  rw [hri, hrj, ← pow_mul, ← pow_mul, mul_comm]

end LatticeRatios

/-! ### Section 3: Dilation and Scaling Operators -/

section ScalingOperators

variable {ι E : Type*}

/-- The dilation operator $(D_\lambda f)(x) = f(x / \lambda)$ on functions $\mathbb{R} \to E$. -/
noncomputable def dilationOp (lam : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  f (x / lam)

/-- Definitional equality for `Dynamics.dilationOp`. -/
lemma dilationOp_def (lam : ℝ) (f : ℝ → E) :
    dilationOp lam f = fun x ↦ f (x / lam) := by
  rfl

/-- Pointwise evaluation of `Dynamics.dilationOp`. -/
@[simp, grind =]
lemma dilationOp_apply (lam : ℝ) (f : ℝ → E) (x : ℝ) :
    dilationOp lam f x = f (x / lam) := by
  rfl

/-- Dilation by $1$ is the identity operator. -/
@[simp]
lemma dilationOp_one (f : ℝ → E) : dilationOp 1 f = f := by
  ext x
  simp

/-- Composition of dilations multiplies scale parameters:
$D_{\lambda_1} (D_{\lambda_2} f) = D_{\lambda_1 \lambda_2} f$. -/
lemma dilationOp_comp (lam₁ lam₂ : ℝ) (f : ℝ → E) :
    dilationOp lam₁ (dilationOp lam₂ f) = dilationOp (lam₁ * lam₂) f := by
  ext x
  simp [div_div]

/-- The weighted scaling operator
$(L_{a, \lambda} f)(x) = \sum_{i \in \iota} a_i \, f(x / \lambda_i)$. -/
noncomputable def scalingOp [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (a lam : ι → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∑ i : ι, a i • dilationOp (lam i) f x

/-- Definitional equality for `Dynamics.scalingOp`. -/
lemma scalingOp_def [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (a lam : ι → ℝ) (f : ℝ → E) :
    scalingOp a lam f = fun x ↦ ∑ i : ι, a i • dilationOp (lam i) f x := by
  rfl

/-- Pointwise evaluation of `Dynamics.scalingOp`. -/
lemma scalingOp_apply [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (a lam : ι → ℝ) (f : ℝ → E) (x : ℝ) :
    scalingOp a lam f x = ∑ i : ι, a i • dilationOp (lam i) f x := by
  rfl

/-- Additivity of `Dynamics.scalingOp` in the function argument. -/
lemma scalingOp_add [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (a lam : ι → ℝ) (f g : ℝ → E) :
    scalingOp a lam (f + g) = scalingOp a lam f + scalingOp a lam g := by
  ext x
  simp only [scalingOp_apply, dilationOp_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Homogeneity of `Dynamics.scalingOp` in the function argument. -/
lemma scalingOp_smul [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (a lam : ι → ℝ) (c : ℝ) (f : ℝ → E) :
    scalingOp a lam (c • f) = c • scalingOp a lam f := by
  ext x
  simp only [scalingOp_apply, dilationOp_apply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm (a i) c (f (x / lam i))

/-- The unweighted system scaling operator at exponent $\alpha \in \mathbb{R}$,
$(L_{r, \alpha} f)(x) = \sum_{i \in \iota} f(x / r_i^\alpha)$. -/
noncomputable def systemScalingOp [Fintype ι] [AddCommMonoid E]
    (r : ι → ℝ) (α : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∑ i : ι, dilationOp (r i ^ α) f x

/-- Definitional equality for `Dynamics.systemScalingOp`. -/
lemma systemScalingOp_def [Fintype ι] [AddCommMonoid E]
    (r : ι → ℝ) (α : ℝ) (f : ℝ → E) :
    systemScalingOp r α f = fun x ↦ ∑ i : ι, dilationOp (r i ^ α) f x := by
  rfl

/-- Pointwise evaluation of `Dynamics.systemScalingOp`. -/
lemma systemScalingOp_apply [Fintype ι] [AddCommMonoid E]
    (r : ι → ℝ) (α : ℝ) (f : ℝ → E) (x : ℝ) :
    systemScalingOp r α f x = ∑ i : ι, dilationOp (r i ^ α) f x := by
  rfl

/-- `Dynamics.systemScalingOp` is the unit-weight specialization of `Dynamics.scalingOp` with
scale ratios $i \mapsto r_i^\alpha$. -/
lemma systemScalingOp_eq_scalingOp [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (r : ι → ℝ) (α : ℝ) (f : ℝ → E) :
    systemScalingOp r α f = scalingOp (fun _ ↦ 1) (fun i ↦ r i ^ α) f := by
  ext x
  simp [systemScalingOp_apply, scalingOp_apply]

end ScalingOperators

/-! ### Section 4: Scaling Dirichlet Polynomials, Scaling Zeta Functions, and Complex Dimensions -/

section ScalingZeta

variable {ι : Type*}

/-- The weighted scaling Dirichlet polynomial
$P_{a, \lambda}(s) = \sum_{i \in \iota} a_i \lambda_i^s$ on $\mathbb{C}$. -/
noncomputable def scalingDirichletPoly [Fintype ι] (a lam : ι → ℝ) (s : ℂ) : ℂ :=
  ∑ i : ι, (a i : ℂ) * (lam i : ℂ) ^ s

/-- Definitional equality for `Dynamics.scalingDirichletPoly`. -/
lemma scalingDirichletPoly_def [Fintype ι] (a lam : ι → ℝ) :
    scalingDirichletPoly a lam = fun s ↦ ∑ i : ι, (a i : ℂ) * (lam i : ℂ) ^ s := by
  rfl

/-- Pointwise evaluation of `Dynamics.scalingDirichletPoly`. -/
@[simp, grind =]
lemma scalingDirichletPoly_apply [Fintype ι] (a lam : ι → ℝ) (s : ℂ) :
    scalingDirichletPoly a lam s = ∑ i : ι, (a i : ℂ) * (lam i : ℂ) ^ s := by
  rfl

/-- Evaluation of `Dynamics.scalingDirichletPoly` at a real argument for nonnegative ratios. -/
lemma scalingDirichletPoly_ofReal [Fintype ι] {a lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (s : ℝ) :
    scalingDirichletPoly a lam (s : ℂ) = ((∑ i : ι, a i * lam i ^ s : ℝ) : ℂ) := by
  simp only [scalingDirichletPoly_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_cpow (hlam i)]

/-- The weighted scaling zeta function
$\zeta_{a, \lambda}(s) = (1 - \sum_{i \in \iota} a_i \lambda_i^s)^{-1}$ on $\mathbb{C}$. -/
noncomputable def scalingZeta [Fintype ι] (a lam : ι → ℝ) (s : ℂ) : ℂ :=
  (1 - scalingDirichletPoly a lam s)⁻¹

/-- Definitional equality for `Dynamics.scalingZeta`. -/
lemma scalingZeta_def [Fintype ι] (a lam : ι → ℝ) :
    scalingZeta a lam = fun s ↦ (1 - scalingDirichletPoly a lam s)⁻¹ := by
  rfl

/-- Pointwise evaluation of `Dynamics.scalingZeta`. -/
lemma scalingZeta_apply [Fintype ι] (a lam : ι → ℝ) (s : ℂ) :
    scalingZeta a lam s = (1 - scalingDirichletPoly a lam s)⁻¹ := by
  rfl

/-- The scaling zeta function $\zeta_r(s) = (1 - \sum_{i \in \iota} r_i^s)^{-1}$ of a ratio
family $r : \iota \to \mathbb{R}$. -/
noncomputable def systemScalingZeta [Fintype ι] (r : ι → ℝ) (s : ℂ) : ℂ :=
  (1 - ∑ i : ι, (r i : ℂ) ^ s)⁻¹

/-- Definitional equality for `Dynamics.systemScalingZeta`. -/
lemma systemScalingZeta_def [Fintype ι] (r : ι → ℝ) :
    systemScalingZeta r = fun s ↦ (1 - ∑ i : ι, (r i : ℂ) ^ s)⁻¹ := by
  rfl

/-- Pointwise evaluation of `Dynamics.systemScalingZeta`. -/
@[simp, grind =]
lemma systemScalingZeta_apply [Fintype ι] (r : ι → ℝ) (s : ℂ) :
    systemScalingZeta r s = (1 - ∑ i : ι, (r i : ℂ) ^ s)⁻¹ := by
  rfl

/-- `Dynamics.systemScalingZeta` coincides with `Dynamics.scalingZeta` for unit weights. -/
lemma systemScalingZeta_eq_scalingZeta [Fintype ι] (r : ι → ℝ) (s : ℂ) :
    systemScalingZeta r s = scalingZeta (fun _ ↦ 1) r s := by
  simp [systemScalingZeta_apply, scalingZeta_apply, scalingDirichletPoly_apply]

/-- The set of complex dimensions of $(a, \lambda)$ in a window $W \subseteq \mathbb{C}$,
defined as $\{\omega \in W \mid P_{a, \lambda}(\omega) = 1\}$. -/
def scalingComplexDims [Fintype ι] (a lam : ι → ℝ) (W : Set ℂ) : Set ℂ :=
  {ω ∈ W | scalingDirichletPoly a lam ω = 1}

/-- Definitional equality for `Dynamics.scalingComplexDims`. -/
lemma scalingComplexDims_def [Fintype ι] (a lam : ι → ℝ) (W : Set ℂ) :
    scalingComplexDims a lam W = {ω ∈ W | scalingDirichletPoly a lam ω = 1} := by
  rfl

/-- Membership characterization for `Dynamics.scalingComplexDims`. -/
lemma mem_scalingComplexDims_iff [Fintype ι] {a lam : ι → ℝ} {W : Set ℂ} {ω : ℂ} :
    ω ∈ scalingComplexDims a lam W ↔ ω ∈ W ∧ scalingDirichletPoly a lam ω = 1 :=
  Iff.rfl

/-- The set of complex dimensions of a ratio family $r$ in a window $W \subseteq \mathbb{C}$,
defined as $\{\omega \in W \mid \sum_{i \in \iota} r_i^\omega = 1\}$. -/
def systemComplexDims [Fintype ι] (r : ι → ℝ) (W : Set ℂ) : Set ℂ :=
  {ω ∈ W | ∑ i : ι, (r i : ℂ) ^ ω = 1}

/-- Definitional equality for `Dynamics.systemComplexDims`. -/
lemma systemComplexDims_def [Fintype ι] (r : ι → ℝ) (W : Set ℂ) :
    systemComplexDims r W = {ω ∈ W | ∑ i : ι, (r i : ℂ) ^ ω = 1} := by
  rfl

/-- Membership characterization for `Dynamics.systemComplexDims`. -/
@[simp, grind =]
lemma mem_systemComplexDims_iff [Fintype ι] {r : ι → ℝ} {W : Set ℂ} {ω : ℂ} :
    ω ∈ systemComplexDims r W ↔ ω ∈ W ∧ ∑ i : ι, (r i : ℂ) ^ ω = 1 :=
  Iff.rfl

/-- `Dynamics.systemComplexDims` coincides with `Dynamics.scalingComplexDims` for unit weights. -/
lemma systemComplexDims_eq_scalingComplexDims [Fintype ι] (r : ι → ℝ) (W : Set ℂ) :
    systemComplexDims r W = scalingComplexDims (fun _ ↦ 1) r W := by
  ext ω
  simp [mem_systemComplexDims_iff, mem_scalingComplexDims_iff, scalingDirichletPoly_apply]

/-- For $\mathrm{Re}(s) > \mathrm{similarityDim}(r)$, the Dirichlet sum satisfies
$\|\sum_{i \in \iota} r_i^s\| < 1$. -/
theorem norm_sum_cpow_lt_one_of_similarityDim_lt_re [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℂ} (hs : similarityDim r < s.re) :
    ‖∑ i : ι, (r i : ℂ) ^ s‖ < 1 := by
  calc ‖∑ i : ι, (r i : ℂ) ^ s‖
      ≤ ∑ i : ι, ‖(r i : ℂ) ^ s‖ := norm_sum_le _ _
    _ = ∑ i : ι, r i ^ s.re :=
        Finset.sum_congr rfl fun i _ ↦ Complex.norm_cpow_eq_rpow_re_of_pos (hr0 i) s
    _ < ∑ i : ι, r i ^ similarityDim r :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          Real.rpow_lt_rpow_of_exponent_gt (hr0 i) (hr1 i) hs
    _ = 1 := sum_rpow_similarityDim_eq_one hr0 hr1

/-- The similarity dimension lies in `Dynamics.systemComplexDims r W` whenever it belongs to the
window $W$. -/
theorem similarityDim_mem_systemComplexDims [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {W : Set ℂ} (hW : (similarityDim r : ℂ) ∈ W) :
    (similarityDim r : ℂ) ∈ systemComplexDims r W := by
  refine ⟨hW, ?_⟩
  have hcast : ∑ i : ι, (r i : ℂ) ^ (similarityDim r : ℂ) =
      ((∑ i : ι, r i ^ similarityDim r : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Complex.ofReal_cpow (hr0 i).le _).symm
  rw [hcast, sum_rpow_similarityDim_eq_one hr0 hr1, Complex.ofReal_one]

/-- Upper abscissa bound: every complex dimension $\omega$ of a contracting ratio family $r$
satisfies $\mathrm{Re}(\omega) \le \mathrm{similarityDim}(r)$. -/
theorem re_le_similarityDim_of_mem_systemComplexDims [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {W : Set ℂ} {ω : ℂ}
    (hω : ω ∈ systemComplexDims r W) :
    ω.re ≤ similarityDim r := by
  by_contra hlt
  have hnorm := norm_sum_cpow_lt_one_of_similarityDim_lt_re hr0 hr1 (not_le.mp hlt)
  rw [hω.2, norm_one] at hnorm
  exact lt_irrefl _ hnorm

end ScalingZeta

/-! ### Section 5: Lower Similarity Pressure and Lower Similarity Dimension -/

section LowerSimilarityDim

variable {ι : Type*}

/-- The lower similarity pressure
$P_l(r, s) = m_{\min}^{-1} \bigl(r_{\min}^{-s} + \sum_{r_i > r_{\min}} (r_i / r_{\min})^s\bigr)$,
where $r_{\min} = \min_{i \in \iota} r_i$ and $m_{\min} = \#\{i \in \iota \mid r_i = r_{\min}\}$. -/
noncomputable def lowerSimilarityPressure [Fintype ι] [Nonempty ι] (r : ι → ℝ) (s : ℝ) : ℝ := by
  classical
  let rMin := Finset.univ.inf' Finset.univ_nonempty r
  let mMin := (Finset.univ.filter fun i ↦ r i = rMin).card
  exact (mMin : ℝ)⁻¹ * (rMin ^ (-s) +
    ∑ i ∈ Finset.univ.filter fun i ↦ rMin < r i, (r i / rMin) ^ s)

/-- Definitional equality for `Dynamics.lowerSimilarityPressure`. -/
lemma lowerSimilarityPressure_def [Fintype ι] [Nonempty ι] (r : ι → ℝ) :
    lowerSimilarityPressure r = fun s ↦ by
      classical
      let rMin := Finset.univ.inf' Finset.univ_nonempty r
      let mMin := (Finset.univ.filter fun i ↦ r i = rMin).card
      exact (mMin : ℝ)⁻¹ * (rMin ^ (-s) +
        ∑ i ∈ Finset.univ.filter fun i ↦ rMin < r i, (r i / rMin) ^ s) := by
  rfl

/-- Pointwise evaluation of `Dynamics.lowerSimilarityPressure`. -/
lemma lowerSimilarityPressure_apply [Fintype ι] [Nonempty ι] (r : ι → ℝ) (s : ℝ) :
    lowerSimilarityPressure r s = by
      classical
      let rMin := Finset.univ.inf' Finset.univ_nonempty r
      let mMin := (Finset.univ.filter fun i ↦ r i = rMin).card
      exact (mMin : ℝ)⁻¹ * (rMin ^ (-s) +
        ∑ i ∈ Finset.univ.filter fun i ↦ rMin < r i, (r i / rMin) ^ s) := by
  rfl

private lemma rMin_pos [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) :
    0 < Finset.univ.inf' Finset.univ_nonempty r := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
  exact hi ▸ hr0 i

private lemma rMin_lt_one [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr1 : ∀ i, r i < 1) :
    Finset.univ.inf' Finset.univ_nonempty r < 1 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
  exact hi ▸ hr1 i

private lemma mMin_pos [Fintype ι] [Nonempty ι] (r : ι → ℝ)
    [DecidablePred fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r] :
    0 < (Finset.univ.filter fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r).card := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩

private lemma univ_eq_filter_eq_union_gt [Fintype ι] [Nonempty ι] (r : ι → ℝ)
    [DecidableEq ι]
    [DecidablePred fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r]
    [DecidablePred fun i ↦ Finset.univ.inf' Finset.univ_nonempty r < r i] :
    (Finset.univ : Finset ι) =
      (Finset.univ.filter fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r) ∪
        (Finset.univ.filter fun i ↦ Finset.univ.inf' Finset.univ_nonempty r < r i) := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
  rcases eq_or_lt_of_le (Finset.inf'_le r (Finset.mem_univ i)) with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

private lemma disjoint_filter_eq_gt [Fintype ι] [Nonempty ι] (r : ι → ℝ)
    [DecidablePred fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r]
    [DecidablePred fun i ↦ Finset.univ.inf' Finset.univ_nonempty r < r i] :
    Disjoint (Finset.univ.filter fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r)
      (Finset.univ.filter fun i ↦ Finset.univ.inf' Finset.univ_nonempty r < r i) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [Finset.mem_filter] at hi1 hi2
  exact lt_irrefl _ (hi1.2 ▸ hi2.2)

/-- Strict monotonicity of `Dynamics.lowerSimilarityPressure` in $s \in \mathbb{R}$. -/
theorem strictMono_lowerSimilarityPressure [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    StrictMono (lowerSimilarityPressure r) := by
  classical
  intro s₁ s₂ hs
  simp only [lowerSimilarityPressure_apply]
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set mMin := (Finset.univ.filter fun i ↦ r i = rMin).card
  have hrMin0 : 0 < rMin := rMin_pos hr0
  have hrMin1 : rMin < 1 := rMin_lt_one hr1
  have hmPos : (0 : ℝ) < (mMin : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (mMin_pos r))
  refine mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le ?_ ?_) hmPos
  · exact Real.rpow_lt_rpow_of_exponent_gt hrMin0 hrMin1 (neg_lt_neg hs)
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    have hgt : rMin < r i := (Finset.mem_filter.mp hi).2
    exact (Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div hrMin0).mpr hgt) hs).le

/-- Continuity of `Dynamics.lowerSimilarityPressure` in $s \in \mathbb{R}$. -/
theorem continuous_lowerSimilarityPressure [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) :
    Continuous (lowerSimilarityPressure r) := by
  classical
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  have hrMin0 : 0 < rMin := rMin_pos hr0
  rw [lowerSimilarityPressure_def]
  refine continuous_const.mul ((continuous_const.rpow continuous_neg fun _ ↦ Or.inl hrMin0.ne').add
    (continuous_finsetSum _ fun i hi ↦ ?_))
  have hgt : rMin < r i := (Finset.mem_filter.mp hi).2
  exact continuous_const.rpow continuous_id fun _ ↦ Or.inl (div_pos (hrMin0.trans hgt) hrMin0).ne'

/-- As $s \to -\infty$, `Dynamics.lowerSimilarityPressure r s` tends to $0$. -/
theorem tendsto_lowerSimilarityPressure_atBot [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Tendsto (lowerSimilarityPressure r) atBot (𝓝 0) := by
  classical
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set mMin := (Finset.univ.filter fun i ↦ r i = rMin).card
  have hrMin0 : 0 < rMin := rMin_pos hr0
  have hrMin1 : rMin < 1 := rMin_lt_one hr1
  have h1 : Tendsto (fun s : ℝ ↦ rMin ^ (-s)) atBot (𝓝 0) := by
    have heq : (fun s : ℝ ↦ rMin ^ (-s)) = fun s : ℝ ↦ rMin⁻¹ ^ s := by
      ext s
      rw [Real.rpow_neg hrMin0.le, Real.inv_rpow hrMin0.le]
    rw [heq]
    exact tendsto_rpow_atBot_of_base_gt_one rMin⁻¹ (one_lt_inv_iff₀.mpr ⟨hrMin0, hrMin1⟩)
  have h2 : Tendsto
      (fun s : ℝ ↦ ∑ i ∈ Finset.univ.filter fun i ↦ rMin < r i, (r i / rMin) ^ s)
      atBot (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.univ.filter fun i ↦ rMin < r i)]
    exact tendsto_finsetSum _ fun i hi ↦ tendsto_rpow_atBot_of_base_gt_one (r i / rMin)
      ((one_lt_div hrMin0).mpr (Finset.mem_filter.mp hi).2)
  have hmul : Tendsto (lowerSimilarityPressure r) atBot (𝓝 ((mMin : ℝ)⁻¹ * (0 + 0))) := by
    rw [lowerSimilarityPressure_def]
    exact (h1.add h2).const_mul (mMin : ℝ)⁻¹
  simpa using hmul

/-- As $s \to +\infty$, `Dynamics.lowerSimilarityPressure r s` tends to $+\infty$. -/
theorem tendsto_lowerSimilarityPressure_atTop [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Tendsto (lowerSimilarityPressure r) atTop atTop := by
  classical
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set mMin := (Finset.univ.filter fun i ↦ r i = rMin).card
  have hrMin0 : 0 < rMin := rMin_pos hr0
  have hrMin1 : rMin < 1 := rMin_lt_one hr1
  have hmPos : (0 : ℝ) < (mMin : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (mMin_pos r))
  have h1 : Tendsto (fun s : ℝ ↦ (mMin : ℝ)⁻¹ * rMin ^ (-s)) atTop atTop := by
    have hbase : Tendsto (fun s : ℝ ↦ rMin ^ (-s)) atTop atTop := by
      have heq : (fun s : ℝ ↦ rMin ^ (-s)) = fun s : ℝ ↦ rMin⁻¹ ^ s := by
        ext s
        rw [Real.rpow_neg hrMin0.le, Real.inv_rpow hrMin0.le]
      rw [heq]
      exact tendsto_rpow_atTop_of_base_gt_one rMin⁻¹ (one_lt_inv_iff₀.mpr ⟨hrMin0, hrMin1⟩)
    exact Tendsto.const_mul_atTop hmPos hbase
  refine tendsto_atTop_mono (fun s ↦ ?_) h1
  rw [lowerSimilarityPressure_apply]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.filter fun i ↦ rMin < r i, (r i / rMin) ^ s :=
    Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (div_nonneg (hr0 i).le hrMin0.le) s
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsum_nn) hmPos.le

/-- Existence and uniqueness of the real root of `Dynamics.lowerSimilarityPressure r s = 1`
for a finite nonempty family of contraction ratios $r_i \in (0, 1)$. -/
theorem existsUnique_lowerSimilarityPressure_eq_one [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    ∃! s : ℝ, lowerSimilarityPressure r s = 1 := by
  have hbot : ∀ᶠ s in atBot, lowerSimilarityPressure r s < 1 :=
    (tendsto_lowerSimilarityPressure_atBot hr0 hr1).eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨a, ha⟩ := hbot.exists
  have htop : ∀ᶠ s in atTop, 1 < lowerSimilarityPressure r s :=
    (tendsto_lowerSimilarityPressure_atTop hr0 hr1).eventually (eventually_gt_atTop (1 : ℝ))
  obtain ⟨b₀, hb₀⟩ := (htop.and (eventually_ge_atTop a)).exists
  have hmem : (1 : ℝ) ∈ Set.Icc (lowerSimilarityPressure r a) (lowerSimilarityPressure r b₀) :=
    ⟨ha.le, hb₀.1.le⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc hb₀.2
    (continuous_lowerSimilarityPressure hr0).continuousOn hmem
  exact ⟨s, hs, fun t ht ↦
    (strictMono_lowerSimilarityPressure hr0 hr1).injective (ht.trans hs.symm)⟩

/-- The lower similarity dimension $D_l(r) \in \mathbb{R}$, defined as the unique real solution of
`Dynamics.lowerSimilarityPressure r s = 1` when $\iota$ is nonempty and $0 < r_i < 1$ for all $i$,
and defaulting to $0$ otherwise. -/
noncomputable def lowerSimilarityDim [Fintype ι] (r : ι → ℝ) : ℝ := by
  classical
  exact if h : Nonempty ι ∧ (∀ i, 0 < r i) ∧ (∀ i, r i < 1) then
    have : Nonempty ι := h.1
    (existsUnique_lowerSimilarityPressure_eq_one h.2.1 h.2.2).choose
  else 0

/-- Definitional equality for `Dynamics.lowerSimilarityDim`. -/
lemma lowerSimilarityDim_def [Fintype ι] (r : ι → ℝ) :
    lowerSimilarityDim r = by
      classical
      exact if h : Nonempty ι ∧ (∀ i, 0 < r i) ∧ (∀ i, r i < 1) then
        have : Nonempty ι := h.1
        (existsUnique_lowerSimilarityPressure_eq_one h.2.1 h.2.2).choose
      else 0 := by
  rfl

/-- Defining identity: `Dynamics.lowerSimilarityPressure r (lowerSimilarityDim r) = 1`. -/
theorem lowerSimilarityPressure_lowerSimilarityDim_eq_one [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    lowerSimilarityPressure r (lowerSimilarityDim r) = 1 := by
  classical
  rw [lowerSimilarityDim_def]
  split_ifs with h
  · exact (existsUnique_lowerSimilarityPressure_eq_one hr0 hr1).choose_spec.1
  · exact absurd ⟨inferInstance, hr0, hr1⟩ h

/-- Uniqueness of `Dynamics.lowerSimilarityDim`: any $s \in \mathbb{R}$ solving
`Dynamics.lowerSimilarityPressure r s = 1` equals `Dynamics.lowerSimilarityDim r`. -/
theorem eq_lowerSimilarityDim_of_lowerSimilarityPressure_eq_one [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ}
    (hs : lowerSimilarityPressure r s = 1) :
    s = lowerSimilarityDim r := by
  classical
  rw [lowerSimilarityDim_def]
  split_ifs with h
  · exact (existsUnique_lowerSimilarityPressure_eq_one hr0 hr1).choose_spec.2 s hs
  · exact absurd ⟨inferInstance, hr0, hr1⟩ h

/-- For a constant contraction ratio family $r_i \equiv \rho \in (0, 1)$, the lower similarity
dimension coincides with Moran's similarity dimension. -/
theorem lowerSimilarityDim_const [Fintype ι] [Nonempty ι] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    lowerSimilarityDim (fun _ : ι ↦ ρ) = similarityDim (fun _ : ι ↦ ρ) := by
  classical
  symm
  refine eq_lowerSimilarityDim_of_lowerSimilarityPressure_eq_one (fun _ ↦ hρ0) (fun _ ↦ hρ1) ?_
  rw [lowerSimilarityPressure_apply]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun _ : ι ↦ ρ) = ρ :=
    Finset.inf'_const Finset.univ_nonempty ρ
  simp only [hinf, lt_self_iff_false, Finset.filter_false, Finset.sum_empty, add_zero,
    Finset.filter_true, Finset.card_univ]
  have hsum : ∑ _i : ι, ρ ^ similarityDim (fun _ : ι ↦ ρ) = 1 :=
    sum_rpow_similarityDim_eq_one (fun _ ↦ hρ0) (fun _ ↦ hρ1)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [Real.rpow_neg hρ0.le, ← mul_inv, hsum, inv_one]

private lemma sum_split_minRatio {A : Type*} [AddCommMonoid A] [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (f : ℝ → A)
    [d1 : DecidablePred fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r]
    [d2 : DecidablePred fun i ↦ Finset.univ.inf' Finset.univ_nonempty r < r i] :
    ∑ i : ι, f (r i) =
      (Finset.univ.filter fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r).card •
          f (Finset.univ.inf' Finset.univ_nonempty r) +
        ∑ i ∈ Finset.univ.filter fun i ↦ Finset.univ.inf' Finset.univ_nonempty r < r i,
          f (r i) := by
  classical
  have hd1 : d1 = Classical.decPred _ := Subsingleton.elim _ _
  have hd2 : d2 = Classical.decPred _ := Subsingleton.elim _ _
  subst hd1 hd2
  let rMin := Finset.univ.inf' Finset.univ_nonempty r
  conv_lhs => rw [univ_eq_filter_eq_union_gt r]
  rw [Finset.sum_union (disjoint_filter_eq_gt r)]
  congr 1
  calc ∑ i ∈ Finset.univ.filter fun i ↦ r i = rMin, f (r i)
      = ∑ _i ∈ Finset.univ.filter fun i ↦ r i = rMin, f rMin :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = (Finset.univ.filter fun i ↦ r i = rMin).card • f rMin := Finset.sum_const _

private lemma lowerSimilarityDim_le_of_card_mul_rpow_le [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ}
    [d1 : DecidablePred fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r]
    [d2 : DecidablePred fun i ↦ Finset.univ.inf' Finset.univ_nonempty r < r i]
    (hbound :
      ((Finset.univ.filter fun i ↦ r i = Finset.univ.inf' Finset.univ_nonempty r).card : ℝ) *
          (Finset.univ.inf' Finset.univ_nonempty r) ^ s ≤
        1 + ∑ i ∈ Finset.univ.filter fun i ↦ Finset.univ.inf' Finset.univ_nonempty r < r i,
          r i ^ s) :
    lowerSimilarityDim r ≤ s := by
  classical
  have hd1 : d1 = Classical.decPred _ := Subsingleton.elim _ _
  have hd2 : d2 = Classical.decPred _ := Subsingleton.elim _ _
  subst hd1 hd2
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set S_eq := Finset.univ.filter fun i ↦ r i = rMin
  set S_gt := Finset.univ.filter fun i ↦ rMin < r i
  have hrMin0 : 0 < rMin := rMin_pos hr0
  have hmPos : (0 : ℝ) < (S_eq.card : ℝ) := Nat.cast_pos.mpr (mMin_pos r)
  have hfac_pos : 0 < (S_eq.card : ℝ)⁻¹ * rMin ^ (-s) :=
    mul_pos (inv_pos.mpr hmPos) (Real.rpow_pos_of_pos hrMin0 _)
  have hmul := mul_le_mul_of_nonneg_left hbound hfac_pos.le
  have hL : (S_eq.card : ℝ)⁻¹ * rMin ^ (-s) * ((S_eq.card : ℝ) * rMin ^ s) = 1 := by
    calc (S_eq.card : ℝ)⁻¹ * rMin ^ (-s) * ((S_eq.card : ℝ) * rMin ^ s)
        = ((S_eq.card : ℝ)⁻¹ * (S_eq.card : ℝ)) * (rMin ^ (-s) * rMin ^ s) := by ring
      _ = 1 * 1 := by
          rw [inv_mul_cancel₀ hmPos.ne', ← Real.rpow_add hrMin0, neg_add_cancel, Real.rpow_zero]
      _ = 1 := mul_one 1
  have hR : (S_eq.card : ℝ)⁻¹ * rMin ^ (-s) * (1 + ∑ i ∈ S_gt, r i ^ s) =
      lowerSimilarityPressure r s := by
    rw [lowerSimilarityPressure_apply]
    dsimp only
    rw [mul_assoc]
    congr 1
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.div_rpow (hr0 i).le hrMin0.le, div_eq_mul_inv, Real.rpow_neg hrMin0.le, mul_comm]
  have hge : 1 ≤ lowerSimilarityPressure r s := by
    calc (1 : ℝ) = (S_eq.card : ℝ)⁻¹ * rMin ^ (-s) * ((S_eq.card : ℝ) * rMin ^ s) := hL.symm
      _ ≤ (S_eq.card : ℝ)⁻¹ * rMin ^ (-s) * (1 + ∑ i ∈ S_gt, r i ^ s) := hmul
      _ = lowerSimilarityPressure r s := hR
  rw [← lowerSimilarityPressure_lowerSimilarityDim_eq_one hr0 hr1] at hge
  exact (strictMono_lowerSimilarityPressure hr0 hr1).le_iff_le.mp hge

/-- Ordering between the lower similarity dimension and Moran's similarity dimension:
$D_l(r) \le D(r)$. -/
theorem lowerSimilarityDim_le_similarityDim [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    lowerSimilarityDim r ≤ similarityDim r := by
  classical
  set D := similarityDim r
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set S_eq := Finset.univ.filter fun i ↦ r i = rMin
  set S_gt := Finset.univ.filter fun i ↦ rMin < r i
  have hsplit := sum_split_minRatio r (fun x ↦ x ^ D)
  rw [sum_rpow_similarityDim_eq_one hr0 hr1, nsmul_eq_mul] at hsplit
  have hsum_nn : 0 ≤ ∑ i ∈ S_gt, r i ^ D :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hr0 i).le D
  refine lowerSimilarityDim_le_of_card_mul_rpow_le hr0 hr1 ?_
  linarith

/-- Lower abscissa bound: every complex dimension $\omega$ of a contracting ratio family $r$
satisfies $D_l(r) \le \mathrm{Re}(\omega)$. -/
theorem lowerSimilarityDim_le_re_of_mem_systemComplexDims [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {W : Set ℂ} {ω : ℂ}
    (hω : ω ∈ systemComplexDims r W) :
    lowerSimilarityDim r ≤ ω.re := by
  classical
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set S_eq := Finset.univ.filter fun i ↦ r i = rMin
  set S_gt := Finset.univ.filter fun i ↦ rMin < r i
  have hrMin0 : 0 < rMin := rMin_pos hr0
  have hsplit : (S_eq.card : ℂ) * (rMin : ℂ) ^ ω = 1 - ∑ i ∈ S_gt, (r i : ℂ) ^ ω := by
    have hsum := sum_split_minRatio r (fun x : ℝ ↦ (x : ℂ) ^ ω)
    rw [hω.2, nsmul_eq_mul] at hsum
    exact eq_sub_of_add_eq hsum.symm
  refine lowerSimilarityDim_le_of_card_mul_rpow_le hr0 hr1 ?_
  have hlhs : ‖(S_eq.card : ℂ) * (rMin : ℂ) ^ ω‖ = (S_eq.card : ℝ) * rMin ^ ω.re := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hrMin0 ω]
  rw [← hlhs, hsplit]
  calc ‖1 - ∑ i ∈ S_gt, (r i : ℂ) ^ ω‖
      ≤ ‖(1 : ℂ)‖ + ‖∑ i ∈ S_gt, (r i : ℂ) ^ ω‖ := norm_sub_le _ _
    _ ≤ 1 + ∑ i ∈ S_gt, ‖(r i : ℂ) ^ ω‖ := by rw [norm_one]; gcongr; exact norm_sum_le _ _
    _ = 1 + ∑ i ∈ S_gt, r i ^ ω.re := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Complex.norm_cpow_eq_rpow_re_of_pos (hr0 i) ω

end LowerSimilarityDim

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/

section Examples

/-- The middle-thirds Cantor ratio family $r_0 = r_1 = 1/3$ is lattice. -/
theorem isLatticeRatios_cantorRatios :
    IsLatticeRatios (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) :=
  isLatticeRatios_const (by norm_num) (by norm_num)

/-- Both the similarity dimension and the lower similarity dimension of the middle-thirds Cantor
ratios equal $\log 2 / \log 3$. -/
theorem lowerSimilarityDim_cantorRatios :
    lowerSimilarityDim (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) = Real.log 2 / Real.log 3 ∧
      similarityDim (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) = Real.log 2 / Real.log 3 := by
  have hsim : similarityDim (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) = Real.log 2 / Real.log 3 := by
    rw [similarityDim_const (by norm_num) (by norm_num)]
    simp only [Fintype.card_fin, Nat.cast_ofNat, one_div, Real.log_inv, neg_neg]
  exact ⟨(lowerSimilarityDim_const (by norm_num) (by norm_num)).trans hsim, hsim⟩

/-- The dyadic two-ratio family $(1/2, 1/4)$ is lattice with generator $r_0 = 1/2$. -/
theorem isLatticeRatios_half_quarter :
    IsLatticeRatios (![1 / 2, 1 / 4] : Fin 2 → ℝ) := by
  refine ⟨fun i ↦ ?_, 1 / 2, by norm_num, by norm_num, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩

/-- The two-ratio family $(1/2, 1/3)$ is nonlattice, since no positive integer powers satisfy
$2^a = 3^b$. -/
theorem isNonlatticeRatios_half_third :
    IsNonlatticeRatios (![1 / 2, 1 / 3] : Fin 2 → ℝ) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun hlat ↦ ?_⟩
  obtain ⟨a, b, ha, -, heq⟩ := hlat.exists_pow_eq_pow 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div, inv_pow] at heq
  have hreal : ((2 ^ a : ℕ) : ℝ) = ((3 ^ b : ℕ) : ℝ) := by
    have hinv := inv_injective heq
    push_cast
    exact hinv
  have hnat : 2 ^ a = 3 ^ b := Nat.cast_injective hreal
  have hdvd : 2 ∣ 3 ^ b := hnat ▸ dvd_pow_self 2 ha.ne'
  have hdvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  norm_num at hdvd3

/-- Concrete non-vacuity witness: there exists a self-similar set in $\mathbb{R}^1$, given by the
attractor of a two-branch ratio-$1/3$ contracting similarity system on `EuclideanSpace ℝ (Fin 1)`.
-/
theorem exists_isSelfSimilarSet :
    ∃ A : Set (EuclideanSpace ℝ (Fin 1)), IsSelfSimilarSet A := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let w : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i x ↦ (1 / 3 : ℝ) • x + (if i = 0 then (0 : EuclideanSpace ℝ (Fin 1)) else (2 / 3 : ℝ) • e₀)
  have hsys : IsSelfSimilarSystem (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) w := by
    intro i
    refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
    simp only [w, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)]
  exact ⟨((hsys.toIsHyperbolicIFS).attractor : Set (EuclideanSpace ℝ (Fin 1))),
    2, Nat.two_pos, fun _ ↦ 1 / 3, w, hsys, rfl⟩

end Examples

end Dynamics
