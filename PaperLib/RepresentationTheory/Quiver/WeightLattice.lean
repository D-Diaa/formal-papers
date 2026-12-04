module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Linarith

/-!
# Torus Weight Lattices, Weyl Groups, and Canonical Quiver Weights

Let $I$ be a finite vertex set and let $d : I \to \mathbb{N}$ be a dimension vector with total
dimension $\underline{d} = \sum_{a \in I} d^a$. This module provides the foundational torus weight
and cocharacter lattice theory, Weyl group action, and canonical weights underlying quiver moduli
and window categories:

1. **Weight and cocharacter lattices**:
   - Coordinate index space `Quiver.WeightCoord d := (a : I) × Fin (d a)` with `Quiver.totalDim d`,
     weight/cocharacter pairings (`Quiver.weightPairing`, `Quiver.realWeightPairing`,
     `Quiver.cocharPairing`, `Quiver.cocharFunctional`), standard basis weights
     (`Quiver.stdBasisWeight`, `Quiver.stdBasisRealWeight`), the zero-sum hyperplane
     (`Quiver.zeroSumWeights d`, `Quiver.zeroSumRealWeights d`), and the diagonal cocharacter
     `Quiver.diagCochar d`.
2. **Weyl groups, dominance, and canonical weights**:
   - The Weyl group `Quiver.WeylGroup d := ∀ a : I, Equiv.Perm (Fin (d a))` acting on integer and
     real weights (`Quiver.weylPerm`, `Quiver.weylAct`), the Weyl-invariance characterization
     `Quiver.isWeylInvariant_iff_forall_eq`, `Quiver.vertexWeightLift`, and dominant/antidominant
     weight and cocharacter predicates (`Quiver.IsDominantWeight`, `Quiver.IsAntidominantWeight`,
     `Quiver.IsDominantCochar`, `Quiver.IsAntidominantCochar`).
   - Canonical Weyl-invariant weights `Quiver.sigmaWeight d`, `Quiver.tauWeight d` (with
     totalized-value guard `Quiver.sum_tauWeight_eq_one` for `0 < totalDim d`), and half the sum of
     positive roots `Quiver.rhoHalfPosRoots d` (with explicit coordinate formula, dominance, and
     zero total sum).

## Main declarations

* `Quiver.WeightCoord`, `Quiver.coeWeight`, `Quiver.diagCochar`, `Quiver.stdBasisWeight`,
  `Quiver.stdBasisRealWeight`, `Quiver.totalDim`, `Quiver.weightPairing`,
  `Quiver.realWeightPairing`, `Quiver.cocharPairing`, `Quiver.cocharFunctional`,
  `Quiver.zeroSumWeights`, `Quiver.zeroSumRealWeights`.
* `Quiver.WeylGroup`, `Quiver.weylPerm`, `Quiver.weylAct`, `Quiver.IsWeylInvariant`,
  `Quiver.isWeylInvariant_iff_forall_eq`, `Quiver.vertexWeightLift`, `Quiver.IsDominantWeight`,
  `Quiver.IsAntidominantWeight`, `Quiver.IsDominantCochar`, `Quiver.IsAntidominantCochar`,
  `Quiver.sigmaWeight`, `Quiver.tauWeight`, `Quiver.sum_tauWeight_eq_one`,
  `Quiver.rhoHalfPosRoots`, `Quiver.rhoHalfPosRoots_mem_zeroSumRealWeights`,
  `Quiver.rhoHalfPosRoots_eq_half_sum_posRoots`.
-/

@[expose] public section

namespace Quiver

open scoped BigOperators

section CoordinateLattice

variable {I : Type*}

/-- Coordinate index set `Σ a : I, Fin (d a)` parametrizing the standard basis weights
$\beta^a_i$ ($a \in I$, $1 \le i \le d^a$) of a maximal torus $T(d) \subset \mathrm{GL}(d)$. -/
abbrev WeightCoord (d : I → ℕ) : Type _ := Σ a : I, Fin (d a)

/-- Canonical embedding `WeightCoord d → ℤ` into `WeightCoord d → ℝ`. -/
def coeWeight (d : I → ℕ) : (WeightCoord d → ℤ) →+ (WeightCoord d → ℝ) where
  toFun chi p := (chi p : ℝ)
  map_zero' := by ext p; simp
  map_add' chi₁ chi₂ := by ext p; simp

/-- Evaluation of `Quiver.coeWeight`. -/
@[simp, grind =]
theorem coeWeight_apply (d : I → ℕ) (chi : WeightCoord d → ℤ) (p : WeightCoord d) :
    coeWeight d chi p = (chi p : ℝ) := rfl

/-- The diagonal cocharacter $1_d \in N(d)$ taking value `1` on every standard coordinate. -/
def diagCochar (d : I → ℕ) : WeightCoord d → ℤ :=
  fun _ ↦ 1

/-- Evaluation of `Quiver.diagCochar`. -/
@[simp, grind =]
theorem diagCochar_apply (d : I → ℕ) (p : WeightCoord d) : diagCochar d p = 1 := rfl

section StdBasis

variable [DecidableEq I] (d : I → ℕ)

/-- Standard basis integer weight $\beta^a_i \in M(d)$ associated to `p = ⟨a, i⟩`. -/
def stdBasisWeight (p : WeightCoord d) : WeightCoord d → ℤ :=
  Pi.single p 1

/-- Evaluation of `Quiver.stdBasisWeight`. -/
@[simp, grind =]
theorem stdBasisWeight_apply (p q : WeightCoord d) :
    stdBasisWeight d p q = if q = p then 1 else 0 := by
  simp [stdBasisWeight, Pi.single_apply]

/-- Standard basis real weight $\beta^a_i \in M(d)_{\mathbb{R}}$ associated to `p = ⟨a, i⟩`. -/
def stdBasisRealWeight (p : WeightCoord d) : WeightCoord d → ℝ :=
  Pi.single p 1

/-- Evaluation of `Quiver.stdBasisRealWeight`. -/
@[simp, grind =]
theorem stdBasisRealWeight_apply (p q : WeightCoord d) :
    stdBasisRealWeight d p q = if q = p then 1 else 0 := by
  simp [stdBasisRealWeight, Pi.single_apply]

/-- `coeWeight` sends `stdBasisWeight` to `stdBasisRealWeight`. -/
@[simp, grind =]
theorem coeWeight_stdBasisWeight (p : WeightCoord d) :
    coeWeight d (stdBasisWeight d p) = stdBasisRealWeight d p := by
  ext q; simp

end StdBasis

variable [Fintype I]

/-- Total dimension $\underline{d} = \sum_{a \in I} d^a$ of a dimension vector `d : I → ℕ`. -/
def totalDim (d : I → ℕ) : ℕ :=
  ∑ a : I, d a

/-- Definitional unfolding of `Quiver.totalDim`. -/
theorem totalDim_def (d : I → ℕ) : totalDim d = ∑ a : I, d a := rfl

/-- Evaluation of `Quiver.totalDim`. -/
@[grind =]
theorem totalDim_apply (d : I → ℕ) : totalDim d = ∑ a : I, d a := rfl

/-- Additivity of `Quiver.totalDim` under dimension-vector addition. -/
@[simp, grind =]
theorem totalDim_add (d₁ d₂ : I → ℕ) :
    totalDim (d₁ + d₂) = totalDim d₁ + totalDim d₂ := by
  simp [totalDim_def, Pi.add_apply, Finset.sum_add_distrib]

/-- Scalar-multiple homogeneity of `Quiver.totalDim`. -/
@[grind =]
theorem totalDim_smul (c : ℕ) (d : I → ℕ) :
    totalDim (c • d) = c * totalDim d := by
  simp [totalDim_def, Finset.mul_sum]

/-- The cardinality of `WeightCoord d` equals `totalDim d`. -/
theorem card_weightCoord (d : I → ℕ) : Fintype.card (WeightCoord d) = totalDim d := by
  simp [WeightCoord, totalDim_def]

/-- `0 < totalDim d` if and only if some vertex dimension `d a` is nonzero. -/
theorem totalDim_pos_iff {d : I → ℕ} : 0 < totalDim d ↔ ∃ a : I, 0 < d a := by
  rw [totalDim_def]
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨a, Nat.pos_of_ne_zero ha⟩
  · rintro ⟨a, ha⟩
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨a, Finset.mem_univ a, ha⟩

/-- `0 < totalDim d` if and only if `WeightCoord d` is nonempty. -/
theorem totalDim_pos_iff_nonempty {d : I → ℕ} :
    0 < totalDim d ↔ Nonempty (WeightCoord d) := by
  rw [totalDim_pos_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a, ⟨0, ha⟩⟩⟩, fun ⟨⟨a, i⟩⟩ ↦ ⟨a, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩⟩

variable (d : I → ℕ)

/-- Integer pairing $\langle \lambda, \chi \rangle = \sum_{p} \lambda_p \chi_p$ between
cocharacters `WeightCoord d → ℤ` and integral weights `WeightCoord d → ℤ`. -/
def weightPairing (lam chi : WeightCoord d → ℤ) : ℤ :=
  ∑ p : WeightCoord d, lam p * chi p

/-- Definitional unfolding of `Quiver.weightPairing`. -/
theorem weightPairing_def (lam chi : WeightCoord d → ℤ) :
    weightPairing d lam chi = ∑ p : WeightCoord d, lam p * chi p := rfl

/-- Evaluation of `Quiver.weightPairing`. -/
@[grind =]
theorem weightPairing_apply (lam chi : WeightCoord d → ℤ) :
    weightPairing d lam chi = ∑ p : WeightCoord d, lam p * chi p := rfl

/-- Real pairing $\langle x, y \rangle = \sum_{p} x_p y_p$ on `WeightCoord d → ℝ`. -/
def realWeightPairing (x y : WeightCoord d → ℝ) : ℝ :=
  ∑ p : WeightCoord d, x p * y p

/-- Definitional unfolding of `Quiver.realWeightPairing`. -/
theorem realWeightPairing_def (x y : WeightCoord d → ℝ) :
    realWeightPairing d x y = ∑ p : WeightCoord d, x p * y p := rfl

/-- Evaluation of `Quiver.realWeightPairing`. -/
@[grind =]
theorem realWeightPairing_apply (x y : WeightCoord d → ℝ) :
    realWeightPairing d x y = ∑ p : WeightCoord d, x p * y p := rfl

/-- Mixed pairing $\langle \lambda, x \rangle = \sum_p (\lambda_p : \mathbb{R}) x_p$ between an
integer cocharacter `lam : WeightCoord d → ℤ` and a real weight `x : WeightCoord d → ℝ`. -/
def cocharPairing (lam : WeightCoord d → ℤ) (x : WeightCoord d → ℝ) : ℝ :=
  ∑ p : WeightCoord d, (lam p : ℝ) * x p

/-- Definitional unfolding of `Quiver.cocharPairing`. -/
theorem cocharPairing_def (lam : WeightCoord d → ℤ) (x : WeightCoord d → ℝ) :
    cocharPairing d lam x = ∑ p : WeightCoord d, (lam p : ℝ) * x p := rfl

/-- Evaluation of `Quiver.cocharPairing`. -/
@[grind =]
theorem cocharPairing_apply (lam : WeightCoord d → ℤ) (x : WeightCoord d → ℝ) :
    cocharPairing d lam x = ∑ p : WeightCoord d, (lam p : ℝ) * x p := rfl

/-- `cocharPairing d` as an `ℝ`-linear functional on `WeightCoord d → ℝ`. -/
def cocharFunctional (lam : WeightCoord d → ℤ) : Module.Dual ℝ (WeightCoord d → ℝ) where
  toFun := cocharPairing d lam
  map_add' x y := by simp [cocharPairing_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [cocharPairing_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Evaluation of `Quiver.cocharFunctional`. -/
@[simp, grind =]
theorem cocharFunctional_apply (lam : WeightCoord d → ℤ) (x : WeightCoord d → ℝ) :
    cocharFunctional d lam x = cocharPairing d lam x := rfl

/-- Compatibility between `cocharPairing` and `weightPairing` via `coeWeight`. -/
@[simp, grind =]
theorem cocharPairing_coeWeight (lam chi : WeightCoord d → ℤ) :
    cocharPairing d lam (coeWeight d chi) = (weightPairing d lam chi : ℝ) := by
  simp [cocharPairing_apply, weightPairing_apply]

/-- Compatibility between `realWeightPairing` and `cocharPairing` via `coeWeight`. -/
@[simp, grind =]
theorem realWeightPairing_coeWeight_left (lam : WeightCoord d → ℤ) (x : WeightCoord d → ℝ) :
    realWeightPairing d (coeWeight d lam) x = cocharPairing d lam x := rfl

/-- Pairing a cocharacter with `stdBasisWeight d p` extracts `lam p`. -/
@[simp, grind =]
theorem weightPairing_stdBasisWeight [DecidableEq I] (lam : WeightCoord d → ℤ) (p : WeightCoord d) :
    weightPairing d lam (stdBasisWeight d p) = lam p := by
  simp [weightPairing_apply, stdBasisWeight_apply]

/-- Pairing a cocharacter with `stdBasisRealWeight d p` extracts `(lam p : ℝ)`. -/
@[simp, grind =]
theorem cocharPairing_stdBasisRealWeight [DecidableEq I] (lam : WeightCoord d → ℤ)
    (p : WeightCoord d) :
    cocharPairing d lam (stdBasisRealWeight d p) = (lam p : ℝ) := by
  simp [cocharPairing_apply, stdBasisRealWeight_apply]

/-- Zero-sum hyperplane $M(d)_0 = \{\chi \in M(d) \mid \sum_p \chi_p = 0\}$. -/
def zeroSumWeights : AddSubgroup (WeightCoord d → ℤ) where
  carrier := {chi | ∑ p : WeightCoord d, chi p = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ p : WeightCoord d, (x + y) p = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    change ∑ p : WeightCoord d, x p = 0 at hx
    change ∑ p : WeightCoord d, y p = 0 at hy
    linarith
  neg_mem' {x} hx := by
    change ∑ p : WeightCoord d, (-x) p = 0
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    change ∑ p : WeightCoord d, x p = 0 at hx
    linarith

/-- Membership criterion for `Quiver.zeroSumWeights`. -/
@[simp, grind =]
theorem mem_zeroSumWeights_iff {chi : WeightCoord d → ℤ} :
    chi ∈ zeroSumWeights d ↔ ∑ p : WeightCoord d, chi p = 0 := Iff.rfl

/-- Real zero-sum hyperplane $M(d)_{0,\mathbb{R}} = \{x \mid \sum_p x_p = 0\}$. -/
def zeroSumRealWeights : Submodule ℝ (WeightCoord d → ℝ) where
  carrier := {x | ∑ p : WeightCoord d, x p = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ p : WeightCoord d, (x + y) p = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    change ∑ p : WeightCoord d, x p = 0 at hx
    change ∑ p : WeightCoord d, y p = 0 at hy
    linarith
  smul_mem' c x hx := by
    change ∑ p : WeightCoord d, (c • x) p = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    change ∑ p : WeightCoord d, x p = 0 at hx
    rw [hx, mul_zero]

/-- Membership criterion for `Quiver.zeroSumRealWeights`. -/
@[simp, grind =]
theorem mem_zeroSumRealWeights_iff {x : WeightCoord d → ℝ} :
    x ∈ zeroSumRealWeights d ↔ ∑ p : WeightCoord d, x p = 0 := Iff.rfl

/-- Differences of standard basis weights lie in `zeroSumRealWeights d`. -/
theorem stdBasisRealWeight_sub_mem_zeroSumRealWeights [DecidableEq I] (p q : WeightCoord d) :
    stdBasisRealWeight d p - stdBasisRealWeight d q ∈ zeroSumRealWeights d := by
  rw [mem_zeroSumRealWeights_iff]
  simp [Pi.sub_apply, Finset.sum_sub_distrib, stdBasisRealWeight_apply]

/-- Pairing with `diagCochar` computes the total coordinate sum $\sum_p \chi_p$. -/
@[simp, grind =]
theorem weightPairing_diagCochar (chi : WeightCoord d → ℤ) :
    weightPairing d (diagCochar d) chi = ∑ p : WeightCoord d, chi p := by
  simp [weightPairing_apply]

/-- Pairing with `diagCochar` computes the real total coordinate sum $\sum_p x_p$. -/
@[simp, grind =]
theorem cocharPairing_diagCochar (x : WeightCoord d → ℝ) :
    cocharPairing d (diagCochar d) x = ∑ p : WeightCoord d, x p := by
  simp [cocharPairing_apply]

/-- Membership in `zeroSumRealWeights d` is orthogonality to `diagCochar d`. -/
theorem mem_zeroSumRealWeights_iff_cocharPairing_diagCochar {x : WeightCoord d → ℝ} :
    x ∈ zeroSumRealWeights d ↔ cocharPairing d (diagCochar d) x = 0 := by
  simp

end CoordinateLattice

section WeylAndCanonicalWeights

variable {I : Type*} (d : I → ℕ)

/-- The Weyl group $W_d = \prod_{a \in I} S_{d^a}$ of $G(d) = \prod_{a \in I} \mathrm{GL}_{d^a}$. -/
abbrev WeylGroup (d : I → ℕ) : Type _ :=
  ∀ a : I, Equiv.Perm (Fin (d a))

/-- Coordinate permutation action of `WeylGroup d` on `WeightCoord d`. -/
def weylPerm (g : WeylGroup d) (p : WeightCoord d) : WeightCoord d :=
  ⟨p.1, g p.1 p.2⟩

/-- Evaluation of `Quiver.weylPerm`. -/
@[simp, grind =]
theorem weylPerm_apply (g : WeylGroup d) (a : I) (i : Fin (d a)) :
    weylPerm d g ⟨a, i⟩ = ⟨a, g a i⟩ := rfl

/-- Identity Weyl element fixes every coordinate. -/
@[simp, grind =]
theorem weylPerm_one (p : WeightCoord d) : weylPerm d 1 p = p := by
  rcases p with ⟨a, i⟩; rfl

/-- Multiplicativity of `Quiver.weylPerm`. -/
@[simp, grind =]
theorem weylPerm_mul (g h : WeylGroup d) (p : WeightCoord d) :
    weylPerm d (g * h) p = weylPerm d g (weylPerm d h p) := by
  rcases p with ⟨a, i⟩; rfl

/-- `Quiver.weylPerm` yields a bijection of `WeightCoord d`. -/
def weylPermEquiv (g : WeylGroup d) : WeightCoord d ≃ WeightCoord d where
  toFun := weylPerm d g
  invFun := weylPerm d g⁻¹
  left_inv p := by
    rcases p with ⟨a, i⟩
    change (⟨a, (g a)⁻¹ (g a i)⟩ : WeightCoord d) = ⟨a, i⟩; simp
  right_inv p := by
    rcases p with ⟨a, i⟩
    change (⟨a, g a ((g a)⁻¹ i)⟩ : WeightCoord d) = ⟨a, i⟩; simp

/-- Weyl action `(g • x) p = x (weylPerm d g⁻¹ p)` on real weight vectors. -/
def weylAct (g : WeylGroup d) (x : WeightCoord d → ℝ) : WeightCoord d → ℝ :=
  fun p ↦ x (weylPerm d g⁻¹ p)

/-- Evaluation of `Quiver.weylAct`. -/
@[simp, grind =]
theorem weylAct_apply (g : WeylGroup d) (x : WeightCoord d → ℝ) (a : I) (i : Fin (d a)) :
    weylAct d g x ⟨a, i⟩ = x ⟨a, (g a)⁻¹ i⟩ := rfl

/-- `weylAct` preserves `0`, `+`, `•`, and coordinate sums. -/
theorem weylAct_sum [Fintype I] (g : WeylGroup d) (x : WeightCoord d → ℝ) :
    ∑ p : WeightCoord d, weylAct d g x p = ∑ p : WeightCoord d, x p := by
  simpa [weylAct] using Fintype.sum_equiv (weylPermEquiv d g⁻¹)
    (fun p ↦ x (weylPerm d g⁻¹ p)) x (fun _ ↦ rfl)

/-- `IsWeylInvariant x` holds when `x` is fixed by every element of `WeylGroup d`. -/
def IsWeylInvariant (x : WeightCoord d → ℝ) : Prop :=
  ∀ g : WeylGroup d, weylAct d g x = x

/-- Definitional unfolding of `Quiver.IsWeylInvariant`. -/
theorem isWeylInvariant_def (x : WeightCoord d → ℝ) :
    IsWeylInvariant d x = ∀ g : WeylGroup d, weylAct d g x = x := rfl

/-- Membership criterion for `Quiver.IsWeylInvariant`. -/
@[simp, grind =]
theorem isWeylInvariant_iff {x : WeightCoord d → ℝ} :
    IsWeylInvariant d x ↔ ∀ g : WeylGroup d, weylAct d g x = x := Iff.rfl

/-- Characterization of Weyl invariance: `x` is `W_d`-invariant iff it is constant along every
vertex fiber `Fin (d a)`. -/
theorem isWeylInvariant_iff_forall_eq {x : WeightCoord d → ℝ} :
    IsWeylInvariant d x ↔ ∀ (a : I) (i j : Fin (d a)), x ⟨a, i⟩ = x ⟨a, j⟩ := by
  classical
  constructor
  · intro hx a i j
    have hg := congrFun (hx (fun b ↦ if hb : b = a then hb ▸ Equiv.swap i j else 1)) ⟨a, i⟩
    simpa [weylAct_apply, Equiv.swap_inv, Equiv.swap_apply_left] using hg.symm
  · intro hconst g
    ext ⟨a, i⟩
    exact hconst a ((g a)⁻¹ i) i

/-- Canonical lift of a vertex weight vector `c : I → ℝ` to a Weyl-invariant weight
`fun ⟨a, _⟩ ↦ c a` in `WeightCoord d → ℝ`. -/
def vertexWeightLift : (I → ℝ) →ₗ[ℝ] (WeightCoord d → ℝ) where
  toFun c p := c p.1
  map_add' c₁ c₂ := by ext ⟨a, i⟩; rfl
  map_smul' r c := by ext ⟨a, i⟩; rfl

/-- Evaluation of `Quiver.vertexWeightLift`. -/
@[simp, grind =]
theorem vertexWeightLift_apply (c : I → ℝ) (p : WeightCoord d) :
    vertexWeightLift d c p = c p.1 := rfl

/-- Every lifted vertex weight is Weyl-invariant. -/
theorem isWeylInvariant_vertexWeightLift (c : I → ℝ) :
    IsWeylInvariant d (vertexWeightLift d c) :=
  (isWeylInvariant_iff_forall_eq d).mpr fun _ _ _ ↦ rfl

/-- Pairing `diagCochar d` with `vertexWeightLift d c` gives `∑ a, d a * c a`. -/
@[grind =]
theorem cocharPairing_diagCochar_vertexWeightLift [Fintype I] (c : I → ℝ) :
    cocharPairing d (diagCochar d) (vertexWeightLift d c) = ∑ a : I, (d a : ℝ) * c a := by
  rw [cocharPairing_diagCochar]
  simp [Fintype.sum_sigma]

/-- Dominant real weight condition ($x^a_i \le x^a_j$ for $i \le j$). -/
def IsDominantWeight (x : WeightCoord d → ℝ) : Prop :=
  ∀ (a : I) {i j : Fin (d a)}, i ≤ j → x ⟨a, i⟩ ≤ x ⟨a, j⟩

/-- Antidominant real weight condition ($x^a_j \le x^a_i$ for $i \le j$). -/
def IsAntidominantWeight (x : WeightCoord d → ℝ) : Prop :=
  ∀ (a : I) {i j : Fin (d a)}, i ≤ j → x ⟨a, j⟩ ≤ x ⟨a, i⟩

/-- Dominant integer cocharacter condition ($\lambda^a_i \le \lambda^a_j$ for $i \le j$). -/
def IsDominantCochar (lam : WeightCoord d → ℤ) : Prop :=
  ∀ (a : I) {i j : Fin (d a)}, i ≤ j → lam ⟨a, i⟩ ≤ lam ⟨a, j⟩

/-- Antidominant integer cocharacter condition ($\lambda^a_j \le \lambda^a_i$ for $i \le j$). -/
def IsAntidominantCochar (lam : WeightCoord d → ℤ) : Prop :=
  ∀ (a : I) {i j : Fin (d a)}, i ≤ j → lam ⟨a, j⟩ ≤ lam ⟨a, i⟩

/-- Every Weyl-invariant real weight is dominant. -/
theorem IsWeylInvariant.isDominantWeight {x : WeightCoord d → ℝ} (hx : IsWeylInvariant d x) :
    IsDominantWeight d x := fun a i j _ ↦
  le_of_eq ((isWeylInvariant_iff_forall_eq d).mp hx a i j)

/-- Every Weyl-invariant real weight is antidominant. -/
theorem IsWeylInvariant.isAntidominantWeight {x : WeightCoord d → ℝ} (hx : IsWeylInvariant d x) :
    IsAntidominantWeight d x := fun a i j _ ↦
  le_of_eq ((isWeylInvariant_iff_forall_eq d).mp hx a j i)

/-- The canonical Weyl-invariant weight $\sigma_d = \sum_{a \in I} \sum_{i} \beta^a_i$. -/
def sigmaWeight : WeightCoord d → ℝ :=
  fun _ ↦ 1

/-- Evaluation of `Quiver.sigmaWeight`. -/
@[simp, grind =]
theorem sigmaWeight_apply (p : WeightCoord d) : sigmaWeight d p = 1 := rfl

/-- `sigmaWeight d` is Weyl-invariant. -/
theorem isWeylInvariant_sigmaWeight : IsWeylInvariant d (sigmaWeight d) :=
  (isWeylInvariant_iff_forall_eq d).mpr fun _ _ _ ↦ rfl

/-- Pairing any cocharacter with `sigmaWeight d` sums the cocharacter entries. -/
@[simp, grind =]
theorem cocharPairing_sigmaWeight [Fintype I] (lam : WeightCoord d → ℤ) :
    cocharPairing d lam (sigmaWeight d) = ∑ p : WeightCoord d, (lam p : ℝ) := by
  simp [cocharPairing_apply]

/-- Pairing `diagCochar d` with `sigmaWeight d` equals `totalDim d`. -/
@[grind =]
theorem cocharPairing_diagCochar_sigmaWeight [Fintype I] :
    cocharPairing d (diagCochar d) (sigmaWeight d) = (totalDim d : ℝ) := by
  simp [totalDim_def]

/-- The normalized Weyl-invariant weight $\tau_d = \sigma_d / \underline{d}$ (taking value `0` when
$\underline{d} = 0$ via Mathlib division by zero). -/
noncomputable def tauWeight [Fintype I] : WeightCoord d → ℝ :=
  ((totalDim d : ℝ)⁻¹) • sigmaWeight d

/-- Definitional unfolding of `Quiver.tauWeight`. -/
theorem tauWeight_def [Fintype I] : tauWeight d = ((totalDim d : ℝ)⁻¹) • sigmaWeight d := rfl

/-- Evaluation of `Quiver.tauWeight`. -/
@[simp, grind =]
theorem tauWeight_apply [Fintype I] (p : WeightCoord d) : tauWeight d p = (totalDim d : ℝ)⁻¹ := by
  simp [tauWeight, smul_eq_mul]

/-- `tauWeight d` is Weyl-invariant. -/
theorem isWeylInvariant_tauWeight [Fintype I] : IsWeylInvariant d (tauWeight d) :=
  (isWeylInvariant_iff_forall_eq d).mpr fun _ _ _ ↦ rfl

/-- Totalized-value guard: when `0 < totalDim d`, the coordinate sum of `tauWeight d` is `1`. -/
theorem sum_tauWeight_eq_one [Fintype I] (hd : 0 < totalDim d) :
    ∑ p : WeightCoord d, tauWeight d p = 1 := by
  have hne : (totalDim d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Finset.sum_congr rfl fun p _ ↦ tauWeight_apply d p, Finset.sum_const, Finset.card_univ,
    card_weightCoord, nsmul_eq_mul, mul_inv_cancel₀ hne]

/-- Totalized-value guard: `cocharPairing (diagCochar d) (tauWeight d) = 1` for `0 < totalDim d`. -/
theorem cocharPairing_diagCochar_tauWeight [Fintype I] (hd : 0 < totalDim d) :
    cocharPairing d (diagCochar d) (tauWeight d) = 1 := by
  simpa [cocharPairing_diagCochar] using sum_tauWeight_eq_one d hd

/-- Half the sum of positive roots $\rho = \frac{1}{2}\sum_{a, i<j} (\beta^a_j - \beta^a_i)$,
with coordinate value $j - (d^a - 1)/2$ at `⟨a, j⟩`. -/
noncomputable def rhoHalfPosRoots : WeightCoord d → ℝ :=
  fun p ↦ (p.2 : ℝ) - ((d p.1 : ℝ) - 1) / 2

/-- Definitional unfolding of `Quiver.rhoHalfPosRoots`. -/
theorem rhoHalfPosRoots_def :
    rhoHalfPosRoots d = fun p : WeightCoord d ↦ (p.2 : ℝ) - ((d p.1 : ℝ) - 1) / 2 := rfl

/-- Evaluation of `Quiver.rhoHalfPosRoots`. -/
@[simp, grind =]
theorem rhoHalfPosRoots_apply (a : I) (j : Fin (d a)) :
    rhoHalfPosRoots d ⟨a, j⟩ = (j : ℝ) - ((d a : ℝ) - 1) / 2 := rfl

/-- `rhoHalfPosRoots d` is dominant ($j_1 \le j_2 \implies \rho_{a,j_1} \le \rho_{a,j_2}$). -/
theorem isDominantWeight_rhoHalfPosRoots : IsDominantWeight d (rhoHalfPosRoots d) := by
  intro a i j hij
  simp only [rhoHalfPosRoots_apply, sub_le_sub_iff_right, Nat.cast_le]
  exact Fin.le_def.mp hij

private theorem sum_fin_cast_real (n : ℕ) :
    ∑ j : Fin n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : 2 * ∑ j : Fin n, (j : ℕ) = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rcases k with _ | m
      · simp
      · rw [mul_add, ih]
        have : (m + 1) * (m + 1 - 1) + 2 * (m + 1) = (m + 1 + 1) * (m + 1 + 1 - 1) := by
          simp only [Nat.add_sub_cancel]; ring
        exact this
  cases n with
  | zero => simp
  | succ k =>
    have hR : (2 : ℝ) * ∑ j : Fin (k + 1), (j : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this ⊢
      linarith
    linarith

/-- `rhoHalfPosRoots d` lies in the zero-sum hyperplane `zeroSumRealWeights d`. -/
theorem rhoHalfPosRoots_mem_zeroSumRealWeights [Fintype I] :
    rhoHalfPosRoots d ∈ zeroSumRealWeights d := by
  rw [mem_zeroSumRealWeights_iff, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  simp only [rhoHalfPosRoots_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_fin_cast_real]
  ring

/-- `rhoHalfPosRoots d` equals $\frac{1}{2}\sum_{a}\sum_{i < j}(\beta^a_j - \beta^a_i)$. -/
theorem rhoHalfPosRoots_eq_half_sum_posRoots [Fintype I] [DecidableEq I] :
    rhoHalfPosRoots d =
      (1 / 2 : ℝ) • ∑ a : I, ∑ p : Fin (d a) × Fin (d a),
        if p.1 < p.2 then stdBasisRealWeight d ⟨a, p.2⟩ - stdBasisRealWeight d ⟨a, p.1⟩ else 0 := by
  ext ⟨a₀, j₀⟩
  simp only [rhoHalfPosRoots_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have ha : (∑ a : I, ∑ p : Fin (d a) × Fin (d a),
      (if p.1 < p.2 then stdBasisRealWeight d ⟨a, p.2⟩ - stdBasisRealWeight d ⟨a, p.1⟩ else 0)
        ⟨a₀, j₀⟩) =
      ∑ p : Fin (d a₀) × Fin (d a₀),
        if p.1 < p.2 then
          (if j₀ = p.2 then (1 : ℝ) else 0) - (if j₀ = p.1 then (1 : ℝ) else 0)
        else 0 := by
    rw [Finset.sum_eq_single a₀]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 < p.2
      · simp [hp, Pi.sub_apply, stdBasisRealWeight_apply]
      · simp [hp]
    · intro a _ ha
      exact Finset.sum_eq_zero fun p _ ↦ by
        split_ifs <;> simp [stdBasisRealWeight_apply, Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  rw [ha, Fintype.sum_prod_type]
  have hlt : (∑ i : Fin (d a₀), ∑ k : Fin (d a₀),
      if i < k then (if j₀ = k then (1 : ℝ) else 0) - (if j₀ = i then (1 : ℝ) else 0) else 0) =
      (j₀ : ℝ) - ((d a₀ : ℕ) - 1 - (j₀ : ℝ)) := by
    have hpos1 : (∑ i : Fin (d a₀), ∑ k : Fin (d a₀),
        if i < k then (if j₀ = k then (1 : ℝ) else 0) else 0) = (j₀ : ℝ) := by
      have hswap : (∑ i : Fin (d a₀), ∑ k : Fin (d a₀),
          if i < k then (if j₀ = k then (1 : ℝ) else 0) else 0) =
          ∑ k : Fin (d a₀), ∑ i : Fin (d a₀),
            if i < k then (if j₀ = k then (1 : ℝ) else 0) else 0 := Finset.sum_comm
      rw [hswap, Finset.sum_eq_single j₀]
      · simp only [↓reduceIte]
        have hcnt : (∑ i : Fin (d a₀), if i < j₀ then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun i : Fin (d a₀) ↦ i < j₀).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
        rw [hcnt]
        have hcard : (Finset.univ.filter fun i : Fin (d a₀) ↦ i < j₀).card = j₀ := by
          have : Finset.univ.filter (fun i : Fin (d a₀) ↦ i < j₀) = Finset.Iio j₀ := by
            ext i; simp
          rw [this, Fin.card_Iio]
        rw [hcard]
      · intro k _ hk
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hpos2 : (∑ i : Fin (d a₀), ∑ k : Fin (d a₀),
        if i < k then (if j₀ = i then (1 : ℝ) else 0) else 0) =
        ((d a₀ : ℕ) : ℝ) - 1 - (j₀ : ℝ) := by
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte]
        have hcnt : (∑ k : Fin (d a₀), if j₀ < k then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun k : Fin (d a₀) ↦ j₀ < k).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
        rw [hcnt]
        have hcard : (Finset.univ.filter fun k : Fin (d a₀) ↦ j₀ < k).card =
            d a₀ - 1 - j₀ := by
          have hIoi : Finset.univ.filter (fun k : Fin (d a₀) ↦ j₀ < k) = Finset.Ioi j₀ := by
            ext k; simp
          rw [hIoi, Fin.card_Ioi]
        rw [hcard]
        have hle : (j₀ : ℕ) + 1 ≤ d a₀ := j₀.isLt
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      · intro i _ hi
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hsplit : (∑ i : Fin (d a₀), ∑ k : Fin (d a₀),
        if i < k then (if j₀ = k then (1 : ℝ) else 0) - (if j₀ = i then (1 : ℝ) else 0) else 0) =
        (∑ i : Fin (d a₀), ∑ k : Fin (d a₀),
          if i < k then (if j₀ = k then (1 : ℝ) else 0) else 0) -
        (∑ i : Fin (d a₀), ∑ k : Fin (d a₀),
          if i < k then (if j₀ = i then (1 : ℝ) else 0) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hsplit, hpos1, hpos2]
  rw [hlt]; ring

end WeylAndCanonicalWeights

end Quiver
