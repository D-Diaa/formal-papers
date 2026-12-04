module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import PaperLib.FieldTheory.RealClosure.SemialgebraicProjection
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.ModelTheory.Algebra.OrderedRing.SignCondition
import TauCeti.Topology.Algebra.MvPolynomial.Aeval

/-!
# Rational Semialgebraic Sets, Parameter-Free Projection, and Generic Jacobian Dimension Bounds

This module develops $\mathbb{Q}$-definable (parameter-free) semialgebraic subsets of
$\mathbb{R}^\sigma$ (`σ → ℝ`), parameter-free Tarski–Seidenberg quantifier elimination, polynomial
identity propagation from segments and convex sets to affine spans, and generic Jacobian rank
lower bounds on semialgebraic dimension, proved strictly under standard Lean axioms.

## Main declarations

- `RealAlgebraic.IsRatSemialgebraic`, `RealAlgebraic.isRatSemialgebraic_def`,
  `RealAlgebraic.isRatSemialgebraic_iff`, `RealAlgebraic.isRatSemialgebraic_iff_int`,
  `RealAlgebraic.IsRatSemialgebraic.isSemialgebraic`, `RealAlgebraic.IsRatSemialgebraic.compl`,
  `RealAlgebraic.IsRatSemialgebraic.union`, `RealAlgebraic.IsRatSemialgebraic.inter`,
  `RealAlgebraic.IsRatSemialgebraic.sdiff`, `RealAlgebraic.IsRatSemialgebraic.iUnion`,
  `RealAlgebraic.IsRatSemialgebraic.iInter`, `RealAlgebraic.IsRatSemialgebraic.preimage_aeval`,
  `RealAlgebraic.IsRatSemialgebraic.preimage_comp`.
- `RealAlgebraic.IsRatSemialgebraic.setOf_exists_fin_one`,
  `RealAlgebraic.IsRatSemialgebraic.setOf_exists_option`,
  `RealAlgebraic.IsRatSemialgebraic.setOf_exists_sumElim`,
  `RealAlgebraic.IsRatSemialgebraic.setOf_forall_sumElim`,
  `RealAlgebraic.IsRatSemialgebraic.image_aeval`, `RealAlgebraic.IsRatSemialgebraic.add`,
  `RealAlgebraic.IsRatSemialgebraic.closure`, `RealAlgebraic.IsRatSemialgebraic.interior`,
  `RealAlgebraic.IsRatSemialgebraic.frontier`.
- `RealAlgebraic.aeval_line_eq_zero_of_segment`,
  `RealAlgebraic.aeval_affineSpan_eq_zero_of_convex`,
  `RealAlgebraic.exists_algebraicIndependent_rat`,
  `RealAlgebraic.IsRatSemialgebraic.eventually_mem_of_algebraicIndependent`,
  `RealAlgebraic.IsRatSemialgebraic.le_semialgebraicDim_of_jacobian_linearIndependent`,
  `RealAlgebraic.semialgebraicDim_diagonalRay_fin_two`,
  `RealAlgebraic.semialgebraicDim_sumSqSub_fin_two`.
-/

public section

open FirstOrder Function MvPolynomial Set Topology

namespace RealAlgebraic

/-! ### 1. Rational Semialgebraic Sets and Boolean Closure -/

section Basic

/-- A subset `s` of `σ → ℝ` is *rational semialgebraic* if it is cut out by a sign condition on
finitely many multivariate polynomials over $\mathbb{Q}$. -/
def IsRatSemialgebraic {σ : Type*} (s : Set (σ → ℝ)) : Prop :=
  ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℚ) (Φ : (Fin m → SignType) → Prop),
    s = {x : σ → ℝ | Φ (fun i ↦ SignType.sign (MvPolynomial.aeval x (p i)))}

/-- Definitional equality for `RealAlgebraic.IsRatSemialgebraic`. -/
theorem isRatSemialgebraic_def {σ : Type*} (s : Set (σ → ℝ)) :
    IsRatSemialgebraic s = ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℚ) (Φ : (Fin m → SignType) → Prop),
      s = {x : σ → ℝ | Φ (fun i ↦ SignType.sign (MvPolynomial.aeval x (p i)))} := by rfl

/-- Unfolding characterization of `RealAlgebraic.IsRatSemialgebraic`. -/
@[simp, grind =] theorem isRatSemialgebraic_iff {σ : Type*} {s : Set (σ → ℝ)} :
    IsRatSemialgebraic s ↔ ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℚ) (Φ : (Fin m → SignType) → Prop),
      s = {x : σ → ℝ | Φ (fun i ↦ SignType.sign (MvPolynomial.aeval x (p i)))} := by
  rw [isRatSemialgebraic_def]

private lemma exists_int_mvPolynomial_sign_aeval_eq {σ : Type*} (q : MvPolynomial σ ℚ) :
    ∃ p : MvPolynomial σ ℤ, ∀ x : σ → ℝ,
      SignType.sign (MvPolynomial.aeval x p) = SignType.sign (MvPolynomial.aeval x q) := by
  classical
  let N : ℕ := ∏ d ∈ q.support, (q.coeff d).den
  have hN_pos : 0 < N := Finset.prod_pos fun d _ ↦ Rat.den_pos _
  let c : (σ →₀ ℕ) → ℤ := fun d ↦ ((N / (q.coeff d).den : ℕ) : ℤ) * (q.coeff d).num
  have hcd : ∀ d ∈ q.support, (c d : ℚ) = (N : ℚ) * q.coeff d := fun d hd ↦ by
    have hmul : ((N / (q.coeff d).den : ℕ) : ℚ) * ((q.coeff d).den : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hd)
    calc (c d : ℚ)
      _ = ((N / (q.coeff d).den : ℕ) : ℚ) * ((q.coeff d).num : ℚ) := by
        simp only [c, Int.cast_mul, Int.cast_natCast]
      _ = ((N / (q.coeff d).den : ℕ) : ℚ) * (q.coeff d * ((q.coeff d).den : ℚ)) := by
        rw [Rat.mul_den_eq_num]
      _ = (((N / (q.coeff d).den : ℕ) : ℚ) * ((q.coeff d).den : ℚ)) * q.coeff d := by ring
      _ = (N : ℚ) * q.coeff d := by rw [hmul]
  refine ⟨∑ d ∈ q.support, MvPolynomial.monomial d (c d), fun x ↦ ?_⟩
  have haeval : MvPolynomial.aeval x (∑ d ∈ q.support, MvPolynomial.monomial d (c d)) =
      (N : ℝ) * MvPolynomial.aeval x q := by
    conv_rhs => rw [q.as_sum]
    simp only [map_sum, MvPolynomial.aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hcd_real : ((c d : ℤ) : ℝ) = (N : ℝ) * (q.coeff d : ℝ) := by exact_mod_cast hcd d hd
    simp only [Algebra.algebraMap_eq_smul_one, Int.smul_one_eq_cast, Rat.smul_one_eq_cast]
    rw [hcd_real, mul_assoc]
  rw [haeval, sign_mul, sign_pos (Nat.cast_pos.mpr hN_pos), one_mul]

/-- Clearing denominators: `s ⊆ σ → ℝ` is rational semialgebraic iff cut out by a sign condition
on finitely many integer polynomials. -/
theorem isRatSemialgebraic_iff_int {σ : Type*} {s : Set (σ → ℝ)} :
    IsRatSemialgebraic s ↔ ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℤ) (Φ : (Fin m → SignType) → Prop),
      s = {x : σ → ℝ | Φ (fun i ↦ SignType.sign (MvPolynomial.aeval x (p i)))} := by
  rw [isRatSemialgebraic_iff]
  refine ⟨fun ⟨m, q, Φ, h⟩ ↦ ?_, fun ⟨m, p, Φ, h⟩ ↦ ?_⟩
  · choose p hp using fun i ↦ exists_int_mvPolynomial_sign_aeval_eq (q i)
    exact ⟨m, p, Φ, by subst h; ext x; simp only [mem_ofPred_eq, hp]⟩
  · exact ⟨m, fun i ↦ MvPolynomial.map (algebraMap ℤ ℚ) (p i), Φ,
      by subst h; ext x; simp only [mem_ofPred_eq, MvPolynomial.aeval_map_algebraMap]⟩

/-- Every rational semialgebraic set in `σ → ℝ` is semialgebraic over `ℝ`. -/
theorem IsRatSemialgebraic.isSemialgebraic {σ : Type*} {s : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) : TauCeti.IsSemialgebraic s := by
  obtain ⟨m, p, Φ, rfl⟩ := isRatSemialgebraic_iff.mp hs
  have hmap : ∀ (x : σ → ℝ) (i : Fin m),
      MvPolynomial.aeval x (p i) = MvPolynomial.eval x (MvPolynomial.map (algebraMap ℚ ℝ) (p i)) :=
    fun x i ↦ by rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  simpa only [hmap] using
    TauCeti.isSemialgebraic_setOf_sign_eval (fun i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (p i)) Φ

/-- Sign-condition locus of a finite family of rational polynomials is rational semialgebraic. -/
theorem isRatSemialgebraic_setOf_sign_aeval {σ ι : Type*} [Finite ι]
    (p : ι → MvPolynomial σ ℚ) (Φ : (ι → SignType) → Prop) :
    IsRatSemialgebraic {x : σ → ℝ | Φ (fun i ↦ SignType.sign (MvPolynomial.aeval x (p i)))} := by
  cases nonempty_fintype ι; let e := Fintype.equivFin ι
  refine isRatSemialgebraic_iff.mpr ⟨Fintype.card ι, p ∘ e.symm, fun s ↦ Φ (s ∘ e), ?_⟩
  ext x; simp only [mem_ofPred_eq, Function.comp_def, Equiv.symm_apply_apply]

/-- The empty subset of `σ → ℝ` is rational semialgebraic. -/
theorem isRatSemialgebraic_empty {σ : Type*} : IsRatSemialgebraic (∅ : Set (σ → ℝ)) :=
  isRatSemialgebraic_iff.mpr ⟨0, finZeroElim, fun _ ↦ False, by ext; simp⟩

/-- The ambient space `Set.univ : Set (σ → ℝ)` is rational semialgebraic. -/
theorem isRatSemialgebraic_univ {σ : Type*} : IsRatSemialgebraic (Set.univ : Set (σ → ℝ)) :=
  isRatSemialgebraic_iff.mpr ⟨0, finZeroElim, fun _ ↦ True, by ext; simp⟩

/-- Rational semialgebraic sets are closed under complementation. -/
theorem IsRatSemialgebraic.compl {σ : Type*} {s : Set (σ → ℝ)} (hs : IsRatSemialgebraic s) :
    IsRatSemialgebraic sᶜ := by
  obtain ⟨m, p, Φ, rfl⟩ := isRatSemialgebraic_iff.mp hs
  exact isRatSemialgebraic_iff.mpr ⟨m, p, fun v ↦ ¬ Φ v, rfl⟩

/-- The zero locus `{x | aeval x p = 0}` of a rational polynomial is rational semialgebraic. -/
theorem isRatSemialgebraic_aeval_eq_zero {σ : Type*} (p : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | MvPolynomial.aeval x p = 0} :=
  isRatSemialgebraic_iff.mpr ⟨1, ![p], fun s ↦ s 0 = 0, by ext x; simp [sign_eq_zero_iff]⟩

/-- The strict positivity locus `{x | 0 < aeval x p}` is rational semialgebraic. -/
theorem isRatSemialgebraic_aeval_pos {σ : Type*} (p : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | 0 < MvPolynomial.aeval x p} :=
  isRatSemialgebraic_iff.mpr ⟨1, ![p], fun s ↦ s 0 = 1, by ext x; simp [sign_eq_one_iff]⟩

/-- The nonnegativity locus `{x | 0 ≤ aeval x p}` is rational semialgebraic. -/
theorem isRatSemialgebraic_aeval_nonneg {σ : Type*} (p : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | 0 ≤ MvPolynomial.aeval x p} := by
  convert (isRatSemialgebraic_aeval_pos (-p)).compl using 1; ext x; simp

/-- The equality locus `{x | aeval x p = aeval x q}` is rational semialgebraic. -/
theorem isRatSemialgebraic_aeval_eq {σ : Type*} (p q : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | MvPolynomial.aeval x p = MvPolynomial.aeval x q} := by
  convert isRatSemialgebraic_aeval_eq_zero (p - q) using 1; ext x; simp [sub_eq_zero]

/-- The inequality locus `{x | aeval x p ≤ aeval x q}` is rational semialgebraic. -/
theorem isRatSemialgebraic_aeval_le {σ : Type*} (p q : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | MvPolynomial.aeval x p ≤ MvPolynomial.aeval x q} := by
  convert isRatSemialgebraic_aeval_nonneg (q - p) using 1; ext x; simp [sub_nonneg]

/-- The strict inequality locus `{x | aeval x p < aeval x q}` is rational semialgebraic. -/
theorem isRatSemialgebraic_aeval_lt {σ : Type*} (p q : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | MvPolynomial.aeval x p < MvPolynomial.aeval x q} := by
  convert isRatSemialgebraic_aeval_pos (q - p) using 1; ext x; simp [sub_pos]

/-- Rational semialgebraic sets are closed under binary union. -/
theorem IsRatSemialgebraic.union {σ : Type*} {s t : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) (ht : IsRatSemialgebraic t) : IsRatSemialgebraic (s ∪ t) := by
  obtain ⟨m₁, p₁, Φ₁, rfl⟩ := isRatSemialgebraic_iff.mp hs
  obtain ⟨m₂, p₂, Φ₂, rfl⟩ := isRatSemialgebraic_iff.mp ht
  refine isRatSemialgebraic_iff.mpr ⟨m₁ + m₂, Fin.append p₁ p₂,
    fun v ↦ Φ₁ (fun i ↦ v (Fin.castAdd m₂ i)) ∨ Φ₂ (fun j ↦ v (Fin.natAdd m₁ j)), ?_⟩
  ext x; simp [Fin.append_left, Fin.append_right]

/-- Rational semialgebraic sets are closed under binary intersection. -/
theorem IsRatSemialgebraic.inter {σ : Type*} {s t : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) (ht : IsRatSemialgebraic t) : IsRatSemialgebraic (s ∩ t) := by
  obtain ⟨m₁, p₁, Φ₁, rfl⟩ := isRatSemialgebraic_iff.mp hs
  obtain ⟨m₂, p₂, Φ₂, rfl⟩ := isRatSemialgebraic_iff.mp ht
  refine isRatSemialgebraic_iff.mpr ⟨m₁ + m₂, Fin.append p₁ p₂,
    fun v ↦ Φ₁ (fun i ↦ v (Fin.castAdd m₂ i)) ∧ Φ₂ (fun j ↦ v (Fin.natAdd m₁ j)), ?_⟩
  ext x; simp [Fin.append_left, Fin.append_right]

/-- Rational semialgebraic sets are closed under set difference. -/
theorem IsRatSemialgebraic.sdiff {σ : Type*} {s t : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) (ht : IsRatSemialgebraic t) : IsRatSemialgebraic (s \ t) :=
  hs.inter ht.compl

/-- Rational semialgebraic sets are closed under finite indexed unions. -/
theorem IsRatSemialgebraic.iUnion {σ ι : Type*} [Finite ι] {s : ι → Set (σ → ℝ)}
    (hs : ∀ i, IsRatSemialgebraic (s i)) : IsRatSemialgebraic (⋃ i, s i) := by
  choose m p Φ heq using fun i ↦ isRatSemialgebraic_iff.mp (hs i)
  convert isRatSemialgebraic_setOf_sign_aeval (ι := Σ i : ι, Fin (m i))
    (fun k ↦ p k.1 k.2) (fun v ↦ ∃ i : ι, Φ i (fun j ↦ v ⟨i, j⟩)) using 1
  ext x; simp [heq]

/-- Rational semialgebraic sets are closed under finite indexed intersections. -/
theorem IsRatSemialgebraic.iInter {σ ι : Type*} [Finite ι] {s : ι → Set (σ → ℝ)}
    (hs : ∀ i, IsRatSemialgebraic (s i)) : IsRatSemialgebraic (⋂ i, s i) := by
  rw [← compl_compl (⋂ i, s i), compl_iInter]
  exact (IsRatSemialgebraic.iUnion fun i ↦ (hs i).compl).compl

/-- Preimage of a rational semialgebraic set under a $\mathbb{Q}$-polynomial map. -/
theorem IsRatSemialgebraic.preimage_aeval {σ τ : Type*} {s : Set (τ → ℝ)}
    (hs : IsRatSemialgebraic s) (F : τ → MvPolynomial σ ℚ) :
    IsRatSemialgebraic ((fun x j ↦ MvPolynomial.aeval x (F j)) ⁻¹' s) := by
  obtain ⟨m, p, Φ, rfl⟩ := isRatSemialgebraic_iff.mp hs
  refine isRatSemialgebraic_iff.mpr ⟨m, fun i ↦ MvPolynomial.bind₁ F (p i), Φ, ?_⟩
  ext x; simp [MvPolynomial.aeval_bind₁]

/-- Preimage of a rational semialgebraic set under coordinate reindexing `(· ∘ f)`. -/
theorem IsRatSemialgebraic.preimage_comp {σ τ : Type*} {s : Set (τ → ℝ)}
    (hs : IsRatSemialgebraic s) (f : τ → σ) :
    IsRatSemialgebraic ((fun x : σ → ℝ ↦ x ∘ f) ⁻¹' s) := by
  simpa [Function.comp_def] using hs.preimage_aeval (fun j ↦ MvPolynomial.X (f j))

end Basic

/-! ### 2. Parameter-Free Tarski–Seidenberg Quantifier Elimination & Topological Closure -/

section TarskiSeidenberg

/-- **Parameter-free Tarski–Seidenberg projection (one variable)**: eliminating `Fin 1 → ℝ` from a
rational semialgebraic subset of `(σ ⊕ Fin 1) → ℝ` yields a rational semialgebraic set. -/
theorem IsRatSemialgebraic.setOf_exists_fin_one {σ : Type*} {s : Set (σ ⊕ Fin 1 → ℝ)}
    (hs : IsRatSemialgebraic s) :
    IsRatSemialgebraic {x : σ → ℝ | ∃ y : Fin 1 → ℝ, Sum.elim x y ∈ s} := by
  obtain ⟨m, p, Φ, rfl⟩ := isRatSemialgebraic_iff_int.mp hs
  let _ := Ring.compatibleRingOfRing ℝ; let _ := Language.orderStructure ℝ
  obtain ⟨φ, _, hφ_real⟩ := Language.BoundedFormula.exists_isQF_realize_iff_sign.{0} p Φ
  obtain ⟨ψ, hψ_qf, hψ_iff⟩ := IsRealClosed.exists_isQF_boundedFormula_realize_iff_canonical ℝ φ.ex
  obtain ⟨m', p', Φ', hψ_sign⟩ := hψ_qf.exists_realize_iff_sign.{0}
  refine isRatSemialgebraic_iff_int.mpr
    ⟨m', fun i ↦ MvPolynomial.rename (Sum.elim id finZeroElim) (p' i), Φ', ?_⟩
  ext x
  have hcomp : x ∘ Sum.elim id finZeroElim = Sum.elim x finZeroElim :=
    funext fun | Sum.inl _ => rfl | Sum.inr z => Fin.elim0 z
  have haeval : ∀ i, MvPolynomial.aeval x (MvPolynomial.rename (Sum.elim id finZeroElim) (p' i)) =
      MvPolynomial.aeval (Sum.elim x finZeroElim) (p' i) :=
    fun i ↦ by rw [MvPolynomial.aeval_rename, hcomp]
  simp only [mem_ofPred_eq, haeval]
  rw [← hψ_sign ℝ x finZeroElim, ← hψ_iff x finZeroElim, Language.BoundedFormula.realize_ex]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y 0, (hφ_real ℝ x (Fin.snoc finZeroElim (y 0))).mpr ?_⟩,
    fun ⟨a, ha⟩ ↦ ⟨Fin.snoc finZeroElim a, (hφ_real ℝ x (Fin.snoc finZeroElim a)).mp ha⟩⟩
  have hy_eq : Fin.snoc finZeroElim (y 0) = y := funext fun i ↦ by fin_cases i; rfl
  rwa [hy_eq]

/-- Eliminating an `Option`-indexed real coordinate preserves rational semialgebraicity. -/
theorem IsRatSemialgebraic.setOf_exists_option {σ : Type*} {s : Set (Option σ → ℝ)}
    (hs : IsRatSemialgebraic s) :
    IsRatSemialgebraic {x : σ → ℝ | ∃ t : ℝ, Option.elim' t x ∈ s} := by
  let e : Option σ ≃ σ ⊕ Fin 1 :=
    { toFun := fun o ↦ Option.casesOn o (Sum.inr 0) Sum.inl
      invFun := Sum.elim some (fun _ ↦ none)
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr i => by fin_cases i; rfl }
  convert (hs.preimage_comp e).setOf_exists_fin_one using 1
  ext x; simp only [mem_ofPred_eq, mem_preimage]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨fun _ ↦ t, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y 0, ?_⟩⟩
  · convert ht using 1; ext o; cases o <;> rfl
  · convert hy using 1; ext o; cases o <;> rfl

private lemma setOf_exists_fin : ∀ (n : ℕ) {σ : Type*} {s : Set (σ ⊕ Fin n → ℝ)},
    IsRatSemialgebraic s → IsRatSemialgebraic {x : σ → ℝ | ∃ y : Fin n → ℝ, Sum.elim x y ∈ s}
  | 0, σ, s, hs => by
    convert hs.preimage_comp (Sum.elim id finZeroElim : σ ⊕ Fin 0 → σ) using 1
    ext x; simp only [mem_ofPred_eq, mem_preimage]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨finZeroElim, ?_⟩⟩
    · convert hy using 1; exact funext fun | Sum.inl _ => rfl | Sum.inr z => Fin.elim0 z
    · convert hx using 1; exact funext fun | Sum.inl _ => rfl | Sum.inr z => Fin.elim0 z
  | n + 1, σ, s, hs => by
    let e : σ ⊕ Fin (n + 1) ≃ (σ ⊕ Fin n) ⊕ Fin 1 :=
      (Equiv.sumCongr (Equiv.refl σ) finSumFinEquiv.symm).trans
        (Equiv.sumAssoc σ (Fin n) (Fin 1)).symm
    convert setOf_exists_fin n (hs.preimage_comp e).setOf_exists_fin_one using 1
    ext x; simp only [mem_ofPred_eq, mem_preimage]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨fun i ↦ y (finSumFinEquiv (Sum.inl i)),
      fun j ↦ y (finSumFinEquiv (Sum.inr j)), ?_⟩,
      fun ⟨y₁, y₂, hy⟩ ↦ ⟨Sum.elim y₁ y₂ ∘ finSumFinEquiv.symm, ?_⟩⟩
    · convert hy using 1; ext z; rcases z with z | i; · rfl
      simp only [e, Function.comp_apply, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
      rcases h : finSumFinEquiv.symm i with u | u <;>
        · have hi := congrArg finSumFinEquiv h; simp at hi; simp [hi]
    · convert hy using 1; ext z; rcases z with z | i; · rfl
      simp only [e, Function.comp_apply, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
      rcases h : finSumFinEquiv.symm i with u | u <;> simp [h]

/-- **Parameter-free Tarski–Seidenberg existential projection** over finite index types `τ`. -/
theorem IsRatSemialgebraic.setOf_exists_sumElim {σ τ : Type*} [Finite τ]
    {s : Set (σ ⊕ τ → ℝ)} (hs : IsRatSemialgebraic s) :
    IsRatSemialgebraic {x : σ → ℝ | ∃ y : τ → ℝ, Sum.elim x y ∈ s} := by
  cases nonempty_fintype τ
  let e : σ ⊕ τ ≃ σ ⊕ Fin (Fintype.card τ) := Equiv.sumCongr (Equiv.refl σ) (Fintype.equivFin τ)
  convert setOf_exists_fin (Fintype.card τ) (hs.preimage_comp e) using 1
  ext x; simp only [mem_ofPred_eq, mem_preimage]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y ∘ (Fintype.equivFin τ).symm, ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨y ∘ Fintype.equivFin τ, ?_⟩⟩ <;>
    · convert hy using 1; ext z; rcases z with z | t <;> simp [e]

/-- **Parameter-free Tarski–Seidenberg universal projection** over finite index types `τ`. -/
theorem IsRatSemialgebraic.setOf_forall_sumElim {σ τ : Type*} [Finite τ]
    {s : Set (σ ⊕ τ → ℝ)} (hs : IsRatSemialgebraic s) :
    IsRatSemialgebraic {x : σ → ℝ | ∀ y : τ → ℝ, Sum.elim x y ∈ s} := by
  convert hs.compl.setOf_exists_sumElim.compl using 1; ext x; simp

/-- Image of a rational semialgebraic set under a $\mathbb{Q}$-polynomial map (`[Finite σ]`). -/
theorem IsRatSemialgebraic.image_aeval {σ τ : Type*} [Finite σ] [Finite τ]
    {s : Set (σ → ℝ)} (hs : IsRatSemialgebraic s) (F : τ → MvPolynomial σ ℚ) :
    IsRatSemialgebraic ((fun x j ↦ MvPolynomial.aeval x (F j)) '' s) := by
  have hG := (hs.preimage_comp (Sum.inr : σ → τ ⊕ σ)).inter (IsRatSemialgebraic.iInter fun j ↦
    isRatSemialgebraic_aeval_eq (MvPolynomial.X (Sum.inl j)) (MvPolynomial.rename Sum.inr (F j)))
  convert hG.setOf_exists_sumElim using 1; ext y
  simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter,
    MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, fun j ↦ (congr_fun heq j).symm⟩,
    fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, funext fun j ↦ (heq j).symm⟩⟩

open scoped Pointwise in
/-- The Minkowski sum `s + t` of two rational semialgebraic subsets of `σ → ℝ` (`[Finite σ]`). -/
theorem IsRatSemialgebraic.add {σ : Type*} [Finite σ] {s t : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) (ht : IsRatSemialgebraic t) : IsRatSemialgebraic (s + t) := by
  let xL : σ → MvPolynomial (σ ⊕ (σ ⊕ σ)) ℚ := fun i ↦ MvPolynomial.X (Sum.inl i)
  let yL : σ → MvPolynomial (σ ⊕ (σ ⊕ σ)) ℚ :=
    fun i ↦ MvPolynomial.X (Sum.inr (Sum.inl i)) + MvPolynomial.X (Sum.inr (Sum.inr i))
  have hG := (hs.preimage_comp (Sum.inr ∘ Sum.inl : σ → σ ⊕ (σ ⊕ σ))).inter
    ((ht.preimage_comp (Sum.inr ∘ Sum.inr : σ → σ ⊕ (σ ⊕ σ))).inter
      (IsRatSemialgebraic.iInter fun i ↦ isRatSemialgebraic_aeval_eq (xL i) (yL i)))
  convert hG.setOf_exists_sumElim using 1; ext z
  simp only [xL, yL, Set.mem_add, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter,
    map_add, MvPolynomial.aeval_X]
  exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨Sum.elim x y, hx, hy, fun i ↦ (congr_fun hxy i).symm⟩,
    fun ⟨w, hw₁, hw₂, hw₃⟩ ↦ ⟨w ∘ Sum.inl, hw₁, w ∘ Sum.inr, hw₂, funext fun i ↦ (hw₃ i).symm⟩⟩

/-- Topological closure of a rational semialgebraic subset of `σ → ℝ` (`[Finite σ]`). -/
theorem IsRatSemialgebraic.closure {σ : Type*} [Finite σ] {s : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) : IsRatSemialgebraic (_root_.closure s) := by
  cases nonempty_fintype σ
  let pX : σ → MvPolynomial ((σ ⊕ Fin 1) ⊕ σ) ℚ := fun i ↦ MvPolynomial.X (Sum.inl (Sum.inl i))
  let pY : σ → MvPolynomial ((σ ⊕ Fin 1) ⊕ σ) ℚ := fun i ↦ MvPolynomial.X (Sum.inr i)
  let pE : MvPolynomial ((σ ⊕ Fin 1) ⊕ σ) ℚ := MvPolynomial.X (Sum.inl (Sum.inr 0))
  have hB := (hs.preimage_comp (Sum.inr : σ → (σ ⊕ Fin 1) ⊕ σ)).inter
    (IsRatSemialgebraic.iInter fun i ↦ (isRatSemialgebraic_aeval_lt (pX i - pY i) pE).inter
      (isRatSemialgebraic_aeval_lt (pY i - pX i) pE))
  have hE := (isRatSemialgebraic_aeval_pos
    (MvPolynomial.X (Sum.inr 0) : MvPolynomial (σ ⊕ Fin 1) ℚ)).compl.union hB.setOf_exists_sumElim
  convert hE.setOf_forall_sumElim using 1; ext x; rw [Metric.mem_closure_iff]
  simp only [pX, pY, pE, mem_ofPred_eq, mem_union, mem_compl_iff, not_lt, mem_inter_iff,
    mem_preimage, mem_iInter, map_sub, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun hcl ε ↦ ?_, fun hall ε hε ↦ ?_⟩
  · rcases le_or_gt (ε 0) 0 with hle | hgt
    · exact Or.inl hle
    · obtain ⟨y, hys, hdist⟩ := hcl (ε 0) hgt
      refine Or.inr ⟨y, hys, fun i ↦ ?_⟩
      have hi := Real.dist_eq (x i) (y i) ▸ (dist_pi_lt_iff hgt).mp hdist i
      exact ⟨(abs_lt.mp hi).2, by linarith [(abs_lt.mp hi).1]⟩
  · rcases hall (fun _ ↦ ε) with hle | ⟨y, hys, hbounds⟩
    · linarith
    · refine ⟨y, hys, (dist_pi_lt_iff hε).mpr fun i ↦ ?_⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hbounds i).2], (hbounds i).1⟩

/-- Topological interior of a rational semialgebraic subset of `σ → ℝ` (`[Finite σ]`). -/
theorem IsRatSemialgebraic.interior {σ : Type*} [Finite σ] {s : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) : IsRatSemialgebraic (_root_.interior s) := by
  rw [interior_eq_compl_closure_compl]; exact hs.compl.closure.compl

/-- Topological frontier of a rational semialgebraic subset of `σ → ℝ` (`[Finite σ]`). -/
theorem IsRatSemialgebraic.frontier {σ : Type*} [Finite σ] {s : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) : IsRatSemialgebraic (_root_.frontier s) :=
  hs.closure.sdiff hs.interior

end TarskiSeidenberg

/-! ### 3. Polynomial Vanishing on Affine Spans and Generic Jacobian Dimension Bounds -/

section GenericDimension

/-- **Segment-to-line polynomial vanishing**: a polynomial over an `ℝ`-algebra vanishing on the
segment `{t • x + (1 - t) • y | t ∈ [0, 1]}` vanishes on the whole line `{t • x + (1 - t) • y}`. -/
theorem aeval_line_eq_zero_of_segment {σ R : Type*} [CommRing R] [Algebra R ℝ]
    (f : MvPolynomial σ R) {x y : σ → ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.aeval (t • x + (1 - t) • y) f = 0) :
    ∀ t : ℝ, MvPolynomial.aeval (t • x + (1 - t) • y) f = 0 := by
  let g : Polynomial ℝ := MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap R ℝ))
    (fun i : σ ↦ Polynomial.C (y i) + Polynomial.X * Polynomial.C (x i - y i)) f
  have hg_eval : ∀ t : ℝ, g.eval t = MvPolynomial.aeval (t • x + (1 - t) • y) f := fun t ↦ by
    change (Polynomial.evalRingHom t) g = _
    rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]; congr 1; · ext r; simp
    · ext i; simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hg0 : g = 0 := Polynomial.eq_zero_of_infinite_isRoot g
    ((Set.Icc_infinite zero_lt_one).mono fun t ht ↦ by
      rw [mem_ofPred_eq, Polynomial.IsRoot.def, hg_eval]; exact hseg t ht)
  intro t; rw [← hg_eval, hg0, Polynomial.eval_zero]

private lemma mvPolynomial_eq_zero_of_eval_eq_zero_on_infinite :
    ∀ {k : ℕ} (Q : MvPolynomial (Fin k) ℝ) {S : Fin k → Set ℝ},
      (∀ j, (S j).Infinite) → (∀ s : Fin k → ℝ, (∀ j, s j ∈ S j) → MvPolynomial.eval s Q = 0) →
      Q = 0
  | 0, Q, _, _, hzero => by
    have h0 : MvPolynomial.eval finZeroElim Q = 0 := hzero finZeroElim fun j ↦ Fin.elim0 j
    have hQ : ∀ R : MvPolynomial (Fin 0) ℝ, R = MvPolynomial.C (MvPolynomial.eval finZeroElim R) :=
      fun R ↦ by
        induction R using MvPolynomial.induction_on with
        | C a => simp
        | add P₁ P₂ h₁ h₂ => rw [map_add, map_add, ← h₁, ← h₂]
        | mul_X _ j _ => exact Fin.elim0 j
    rw [hQ Q, h0, map_zero]
  | k + 1, Q, S, hinf, hzero => by
    let P : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k Q
    suffices hP : P = 0 by exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [P] using hP)
    ext d
    have hcoeff : P.coeff d = 0 := mvPolynomial_eq_zero_of_eval_eq_zero_on_infinite (P.coeff d)
      (fun j ↦ hinf j.succ) fun s' hs' ↦ by
        let p : Polynomial ℝ := Polynomial.map (MvPolynomial.eval s') P
        have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
          ((hinf 0).mono fun t ht ↦ by
            rw [mem_ofPred_eq, Polynomial.IsRoot.def]
            have heval := MvPolynomial.eval_eq_eval_mv_eval' s' t Q
            dsimp only [p, P]; rw [← heval]; exact hzero (Fin.cons t s') (Fin.cases ht hs'))
        simpa [p] using congrArg (fun r : Polynomial ℝ ↦ r.coeff d) hp0
    simp [hcoeff]

/-- **Convex-to-affine-span polynomial vanishing**: a polynomial over an `ℝ`-algebra vanishing on a
convex subset `C` of `σ → ℝ` vanishes on the entire `affineSpan ℝ C`. -/
theorem aeval_affineSpan_eq_zero_of_convex {σ R : Type*} [CommRing R] [Algebra R ℝ]
    (f : MvPolynomial σ R) {C : Set (σ → ℝ)} (hC : Convex ℝ C)
    (hf : ∀ z ∈ C, MvPolynomial.aeval z f = 0) :
    ∀ z ∈ affineSpan ℝ C, MvPolynomial.aeval z f = 0 := by
  classical
  intro z hz; obtain ⟨c₀, hc₀, v, hv, rfl⟩ := (mem_affineSpan_iff_exists ℝ).mp hz
  rw [vectorSpan_def, Submodule.mem_span_iff_exists_finset_subset] at hv
  obtain ⟨w_fn, T, hT_sub, _, rfl⟩ := hv
  let m := Fintype.card T; let eT : Fin m ≃ T := (Fintype.equivFin T).symm
  choose a ha b hb hab using fun i : Fin m ↦ Set.mem_vsub.mp (hT_sub (eT i).2)
  let k := m + m; let c : Fin k → (σ → ℝ) := Fin.append a b
  have hc_mem : ∀ j : Fin k, c j ∈ C := Fin.addCases (m := m) (n := m) (motive := fun j ↦ c j ∈ C)
    (fun i ↦ by rw [show c (Fin.castAdd m i) = a i from Fin.append_left a b i]; exact ha i)
    (fun i ↦ by rw [show c (Fin.natAdd m i) = b i from Fin.append_right a b i]; exact hb i)
  let Q : MvPolynomial (Fin k) ℝ := MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap R ℝ))
    (fun i : σ ↦ MvPolynomial.C (c₀ i) +
      ∑ j : Fin k, MvPolynomial.C (c j i - c₀ i) * MvPolynomial.X j) f
  have hQ_eval : ∀ s : Fin k → ℝ,
      MvPolynomial.eval s Q = MvPolynomial.aeval (c₀ + ∑ j : Fin k, s j • (c j - c₀)) f := by
    intro s; rw [show MvPolynomial.eval s Q = (MvPolynomial.eval s) Q from rfl,
      MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
    congr 1; · ext r; simp
    · ext i; simp [Finset.sum_apply, mul_comm]
  have hpos_den : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hQ0 : Q = 0 := mvPolynomial_eq_zero_of_eval_eq_zero_on_infinite Q
    (S := fun _ ↦ Set.Ioo 0 δ) (fun _ ↦ Set.Ioo_infinite (div_pos one_pos hpos_den)) fun s hs ↦ by
      rw [hQ_eval]; refine hf _ ?_
      let w : Option (Fin k) → ℝ := fun o ↦ Option.casesOn o (1 - ∑ j : Fin k, s j) s
      let pts : Option (Fin k) → (σ → ℝ) := fun o ↦ Option.casesOn o c₀ c
      have hsum_le : ∑ j : Fin k, s j ≤ (k : ℝ) * δ :=
        (Finset.sum_le_sum fun j _ ↦ (hs j).2.le).trans_eq (by simp)
      have h1_nonneg : 0 ≤ 1 - ∑ j : Fin k, s j := by
        have hkδ : (k : ℝ) * δ < 1 := by dsimp [δ]; rw [mul_one_div, div_lt_one hpos_den]; linarith
        linarith
      have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin k))), 0 ≤ w o :=
        fun o _ ↦ by cases o with | none => exact h1_nonneg | some j => exact (hs j).1.le
      have hw_sum : ∑ o : Option (Fin k), w o = 1 := by rw [Fintype.sum_option]; dsimp [w]; ring
      have hpts_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin k))), pts o ∈ C :=
        fun o _ ↦ by cases o with | none => exact hc₀ | some j => exact hc_mem j
      convert hC.sum_mem hw_nonneg hw_sum hpts_mem using 1; rw [Fintype.sum_option]; ext i
      simp only [w, pts, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul,
        sub_mul, one_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]; ring
  let s₀ : Fin k → ℝ := Fin.append (fun i ↦ w_fn (eT i)) (fun i ↦ -w_fn (eT i))
  have hv_eq : (∑ x ∈ T, w_fn x • x) +ᵥ c₀ = c₀ + ∑ j : Fin k, s₀ j • (c j - c₀) := by
    rw [vadd_eq_add, add_comm]; congr 1
    rw [← Finset.sum_coe_sort T, ← Equiv.sum_comp eT, Fin.sum_univ_add]
    simp only [c, s₀, Fin.append_left, Fin.append_right, neg_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ funext fun l ↦ ?_
    have hab_i := congr_fun (hab i) l
    simp only [vsub_eq_sub, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
      smul_eq_mul] at hab_i ⊢
    rw [← hab_i]; ring
  rw [hv_eq, ← hQ_eval s₀, hQ0, map_zero]

/-- Every countable index type `τ` admits a $\mathbb{Q}$-algebraically independent `p : τ → ℝ`. -/
theorem exists_algebraicIndependent_rat (τ : Type*) [Countable τ] :
    ∃ p : τ → ℝ, AlgebraicIndependent ℚ p := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (A := ℝ)
  have hs_uncount : ¬ Countable s := fun _ ↦ by
    let K := Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))
    have hK_le : Cardinal.mk K ≤ Cardinal.aleph0 := by
      rw [Cardinal.mk_congr hs.1.aevalEquiv.toEquiv.symm]
      exact MvPolynomial.cardinalMk_le_max.trans
        (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
    have _ : Algebra.IsAlgebraic K ℝ := hs.isAlgebraic
    have hR_le := (Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans (max_le hK_le le_rfl)
    rw [Cardinal.mk_real] at hR_le; exact not_le_of_gt Cardinal.aleph0_lt_continuum hR_le
  have hinf : Infinite s :=
    not_finite_iff_infinite.mp fun hfin ↦ hs_uncount (@Finite.to_countable s hfin)
  obtain ⟨f, hf⟩ := exists_injective_nat τ
  exact ⟨fun j ↦ (Infinite.natEmbedding s (f j) : ℝ),
    hs.1.comp _ ((Infinite.natEmbedding s).injective.comp hf)⟩

/-- **Generic point neighborhood persistence**: if `s ⊆ σ → ℝ` is rational semialgebraic and `F`
maps a $\mathbb{Q}$-generic point `p : τ → ℝ` into `s`, then `F` maps a neighborhood of `p` into
`s`. -/
theorem IsRatSemialgebraic.eventually_mem_of_algebraicIndependent {σ τ : Type*}
    {s : Set (σ → ℝ)} (hs : IsRatSemialgebraic s) (F : σ → MvPolynomial τ ℚ)
    {p : τ → ℝ} (hp : AlgebraicIndependent ℚ p)
    (hmem : (fun i ↦ MvPolynomial.aeval p (F i)) ∈ s) :
    ∀ᶠ q in 𝓝 p, (fun i ↦ MvPolynomial.aeval q (F i)) ∈ s := by
  obtain ⟨m, P, Φ, rfl⟩ := isRatSemialgebraic_iff.mp hs; simp only [mem_ofPred_eq] at hmem ⊢
  have hsign : ∀ k : Fin m, ∀ᶠ q in 𝓝 p,
      SignType.sign (MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval q (F i)) (P k)) =
        SignType.sign (MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval p (F i)) (P k)) := fun k ↦ by
    let Q : MvPolynomial τ ℚ := MvPolynomial.bind₁ F (P k)
    have hbind : ∀ q : τ → ℝ,
        MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval q (F i)) (P k) = MvPolynomial.aeval q Q :=
      fun q ↦ (MvPolynomial.aeval_bind₁ q F (P k)).symm
    simp only [hbind]
    have hcont := MvPolynomial.continuous_aeval (R := ℝ) Q
    rcases lt_trichotomy (MvPolynomial.aeval p Q) 0 with hlt | heq | hgt
    · filter_upwards [hcont.tendsto p (Iio_mem_nhds hlt)] with q hq; rw [sign_neg hq, sign_neg hlt]
    · have hQ0 : Q = 0 := algebraicIndependent_iff.mp hp Q heq
      exact Filter.Eventually.of_forall fun q ↦ by simp [hQ0]
    · filter_upwards [hcont.tendsto p (Ioi_mem_nhds hgt)] with q hq; rw [sign_pos hq, sign_pos hgt]
  filter_upwards [Filter.eventually_all.mpr hsign] with q hq; rwa [funext hq]

private lemma hasStrictFDerivAt_aeval_rat {τ : Type*} [Fintype τ]
    (P : MvPolynomial τ ℚ) (x : τ → ℝ) :
    HasStrictFDerivAt (fun q : τ → ℝ ↦ MvPolynomial.aeval q P)
      (∑ j : τ, MvPolynomial.aeval x (MvPolynomial.pderiv j P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ℝ) j) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have heq : (fun q : τ → ℝ ↦ MvPolynomial.aeval q (MvPolynomial.C a)) =
        fun _ ↦ algebraMap ℚ ℝ a := funext fun _ ↦ MvPolynomial.aeval_C _ _
    rw [heq]; simpa [MvPolynomial.pderiv_C] using hasStrictFDerivAt_const (algebraMap ℚ ℝ a) x
  | add P₁ P₂ h₁ h₂ =>
    have heq : (fun q : τ → ℝ ↦ MvPolynomial.aeval q (P₁ + P₂)) =
        (fun q ↦ MvPolynomial.aeval q P₁) + (fun q ↦ MvPolynomial.aeval q P₂) :=
      funext fun _ ↦ map_add _ _ _
    rw [heq]; simpa only [map_add, add_smul, Finset.sum_add_distrib] using h₁.add h₂
  | mul_X P j₀ hP =>
    have heq : (fun q : τ → ℝ ↦ MvPolynomial.aeval q (P * MvPolynomial.X j₀)) =
        (fun q ↦ MvPolynomial.aeval q P) *
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ℝ) j₀) := funext fun _ ↦ by simp
    rw [heq]
    convert hP.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ℝ) j₀).hasStrictFDerivAt (x := x))
      using 1
    ext v
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.aeval_X,
      sum_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
    have hsingle : ∑ j : τ, MvPolynomial.aeval x P *
        MvPolynomial.aeval x (Pi.single (M := fun _ : τ ↦ MvPolynomial τ ℚ) j 1 j₀) * v j =
        MvPolynomial.aeval x P * v j₀ := by
      rw [Finset.sum_eq_single j₀]; · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · intro hj; exact (hj (Finset.mem_univ j₀)).elim
    rw [hsingle]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Generic Jacobian semialgebraic dimension lower bound**: if `s ⊆ Fin n → ℝ` is rational
semialgebraic, `F : Fin n → MvPolynomial τ ℚ` (`[Finite τ]`) maps a $\mathbb{Q}$-generic point
`p : τ → ℝ` into `s`, and `r` Jacobian rows indexed by `ι : Fin r ↪ Fin n` are `ℝ`-linearly
independent at `p`, then `r ≤ TauCeti.semialgebraicDim s`. -/
theorem IsRatSemialgebraic.le_semialgebraicDim_of_jacobian_linearIndependent
    {n : ℕ} {τ : Type*} [Finite τ] {s : Set (Fin n → ℝ)} (hs : IsRatSemialgebraic s)
    (F : Fin n → MvPolynomial τ ℚ) {p : τ → ℝ} (hp : AlgebraicIndependent ℚ p)
    (hmem : (fun i ↦ MvPolynomial.aeval p (F i)) ∈ s) {r : ℕ} (ι : Fin r ↪ Fin n)
    (hJ : LinearIndependent ℝ
      (fun (k : Fin r) (j : τ) ↦ MvPolynomial.aeval p (MvPolynomial.pderiv j (F (ι k))))) :
    (r : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim s := by
  classical
  cases nonempty_fintype τ
  let row : Fin r → τ → ℝ := fun k j ↦ MvPolynomial.aeval p (MvPolynomial.pderiv j (F (ι k)))
  let M : (τ → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun v k ↦ ∑ j : τ, row k j * v j
      map_add' := fun u v ↦ funext fun k ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ funext fun k ↦ by simp [mul_left_comm, Finset.mul_sum] }
  let R_mat : (Fin r → ℝ) →ₗ[ℝ] (τ → ℝ) :=
    { toFun := fun w j ↦ ∑ k : Fin r, w k * row k j
      map_add' := fun u v ↦ funext fun j ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ funext fun j ↦ by simp [mul_assoc, Finset.mul_sum] }
  have hMR_inj : Function.Injective (M.comp R_mat) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw; rw [LinearMap.mem_ker, LinearMap.comp_apply] at hw
    have hsq : ∑ j : τ, (R_mat w j) ^ 2 = 0 := by
      calc ∑ j : τ, (R_mat w j) ^ 2
        _ = ∑ j : τ, (∑ k : Fin r, w k * row k j) * R_mat w j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [sq]; rfl
        _ = ∑ k : Fin r, w k * M (R_mat w) k := by
          simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by simp [hw]
    have hR0 : ∀ j : τ, R_mat w j = 0 := fun j ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq j (Finset.mem_univ j))
    have hcomb : ∑ k : Fin r, w k • row k = 0 :=
      funext fun j ↦ by simpa [R_mat, Finset.sum_apply, smul_eq_mul] using hR0 j
    exact funext fun k ↦ linearIndependent_iff'.mp hJ Finset.univ w hcomb k (Finset.mem_univ k)
  let E_equiv : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
    LinearEquiv.ofBijective (M.comp R_mat) ⟨hMR_inj, LinearMap.injective_iff_surjective.mp hMR_inj⟩
  let L_clm : (Fin r → ℝ) →L[ℝ] (τ → ℝ) :=
    (R_mat.comp E_equiv.symm.toLinearMap).toContinuousLinearMap
  have hML : ∀ u : Fin r → ℝ, M (L_clm u) = u := fun u ↦ E_equiv.apply_symm_apply u
  let g : (Fin r → ℝ) → (Fin n → ℝ) := fun u i ↦ MvPolynomial.aeval (p + L_clm u) (F i)
  let π : (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.pi fun k : Fin r ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (ι k)
  have haff : HasStrictFDerivAt (fun u : Fin r → ℝ ↦ p + L_clm u) L_clm 0 := by
    simpa using (hasStrictFDerivAt_const p (0 : Fin r → ℝ)).add L_clm.hasStrictFDerivAt
  have hp0 : p + L_clm 0 = p := by simp
  let φ_loc : (Fin r → ℝ) → (Fin r → ℝ) := fun u k ↦ MvPolynomial.aeval (p + L_clm u) (F (ι k))
  have hπg_fderiv : HasStrictFDerivAt φ_loc
      (ContinuousLinearEquiv.refl ℝ (Fin r → ℝ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) 0 := by
    have hpi : HasStrictFDerivAt φ_loc (ContinuousLinearMap.pi fun k : Fin r ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) k) 0 := by
      rw [hasStrictFDerivAt_pi]; intro k
      convert (hasStrictFDerivAt_aeval_rat (F (ι k)) (p + L_clm 0)).comp (0 : Fin r → ℝ) haff
        using 1
      ext u; simp only [hp0, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
        sum_apply, smul_apply, smul_eq_mul]
      exact (congr_fun (hML u) k).symm
    convert hpi using 1; ext u k; rfl
  let e := hπg_fderiv.toOpenPartialHomeomorph φ_loc
  obtain ⟨V, hV_sub, hV_open, hpV⟩ :=
    mem_nhds_iff.mp (hs.eventually_mem_of_algebraicIndependent F hp hmem)
  let U : Set (Fin r → ℝ) := e.source ∩ (fun u : Fin r → ℝ ↦ p + L_clm u) ⁻¹' V
  have hU_open : IsOpen U :=
    e.open_source.inter (hV_open.preimage (continuous_const.add L_clm.continuous))
  have _ : Nonempty U :=
    ⟨⟨0, hπg_fderiv.mem_toOpenPartialHomeomorph_source, by simpa [hp0] using hpV⟩⟩
  have hg_cont : Continuous g := continuous_pi fun i ↦
    (MvPolynomial.continuous_aeval (F i)).comp (continuous_const.add L_clm.continuous)
  let g_U : U → (Fin n → ℝ) := fun x ↦ g x.1
  let f_U : U → (Fin r → ℝ) := fun x ↦ φ_loc x.1
  have hf_openEmb : IsOpenEmbedding f_U := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (π.continuous.comp (hg_cont.comp continuous_subtype_val))
      (fun x y hxy ↦ Subtype.ext (e.injOn x.2.1 y.2.1 hxy)) fun W hW ↦ ?_
    have hcoe : (e : (Fin r → ℝ) → (Fin r → ℝ)) = φ_loc := hπg_fderiv.toOpenPartialHomeomorph_coe
    have himg : f_U '' W = e '' (Subtype.val '' W) := by
      ext z; simp only [f_U, hcoe, mem_image, exists_exists_and_eq_and]
    rw [himg]
    exact e.isOpen_image_of_subset_source (hU_open.isOpenMap_subtype_val W hW)
      (by rintro _ ⟨x, _, rfl⟩; exact x.2.1)
  have hg_emb : IsEmbedding g_U :=
    IsEmbedding.of_comp (hg_cont.comp continuous_subtype_val) π.continuous hf_openEmb.isEmbedding
  exact TauCeti.le_semialgebraicDim hg_emb (by rintro _ ⟨x, rfl⟩; exact hV_sub x.2.2) hf_openEmb

/-- Concrete planar witness (`r = 1`): the image of `(x, y) ↦ (x^2 + y^2, x^2 + y^2)` on `ℝ²` is
rational semialgebraic and has semialgebraic dimension `1`. -/
theorem semialgebraicDim_diagonalRay_fin_two :
    let S : Set (Fin 2 → ℝ) :=
      (fun q : Fin 2 → ℝ ↦ ![q 0 ^ 2 + q 1 ^ 2, q 0 ^ 2 + q 1 ^ 2]) '' Set.univ
    IsRatSemialgebraic S ∧ TauCeti.semialgebraicDim S = 1 := by
  let F : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2]
  let S : Set (Fin 2 → ℝ) :=
    (fun q : Fin 2 → ℝ ↦ ![q 0 ^ 2 + q 1 ^ 2, q 0 ^ 2 + q 1 ^ 2]) '' Set.univ
  have hSF : S = (fun q i ↦ MvPolynomial.aeval q (F i)) '' Set.univ := by
    ext y; refine ⟨fun ⟨q, hq, hy⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hy⟩ ↦ ⟨q, hq, ?_⟩⟩ <;>
      · subst hy; ext i; fin_cases i <;> simp [F]
  have hrat : IsRatSemialgebraic S := hSF ▸ isRatSemialgebraic_univ.image_aeval F
  refine ⟨hrat, le_antisymm ?_ ?_⟩
  · let diag : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun t ↦ ![t 0, t 0]
    have hdiag_emb : IsEmbedding diag := by
      have hleft : Function.LeftInverse (fun y : Fin 2 → ℝ ↦ ![y 0]) diag :=
        fun t ↦ funext fun i ↦ by fin_cases i; rfl
      exact hleft.isEmbedding (continuous_pi fun i ↦ by fin_cases i; exact continuous_apply 0)
        (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply 0)
    have hsub : S ⊆ diag '' Set.univ := fun _ ⟨q, _, hq⟩ ↦
      hq ▸ ⟨![q 0 ^ 2 + q 1 ^ 2], mem_univ _, funext fun i ↦ by fin_cases i <;> rfl⟩
    calc TauCeti.semialgebraicDim S
      _ ≤ TauCeti.semialgebraicDim (diag '' Set.univ) := TauCeti.semialgebraicDim_mono hsub
      _ = TauCeti.semialgebraicDim (Set.univ : Set (Fin 1 → ℝ)) :=
        TauCeti.semialgebraicDim_image_of_isEmbedding hdiag_emb Set.univ
      _ = 1 := by simp [TauCeti.semialgebraicDim_univ]
  · obtain ⟨p, hp⟩ := exists_algebraicIndependent_rat (Fin 2)
    have hp0_ne : p 0 ≠ 0 := fun h0 ↦
      MvPolynomial.X_ne_zero 0 (algebraicIndependent_iff.mp hp (MvPolynomial.X 0) (by simpa))
    have hmem : (fun i ↦ MvPolynomial.aeval p (F i)) ∈ S := hSF ▸ ⟨p, mem_univ p, rfl⟩
    let ι : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
    have hJ : LinearIndependent ℝ
        (fun (k : Fin 1) (j : Fin 2) ↦ MvPolynomial.aeval p (MvPolynomial.pderiv j (F (ι k)))) := by
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have hc0 : c 0 * MvPolynomial.aeval p (MvPolynomial.pderiv 0 (F 0)) = 0 := by
        simpa [Fin.sum_univ_one, show ι 0 = 0 from rfl] using congr_fun hc 0
      have h0 : c 0 * (2 * p 0) = 0 := by
        simpa [F, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hc0
      have hc0_zero : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right (mul_ne_zero two_ne_zero hp0_ne)
      fin_cases k; exact hc0_zero
    exact hrat.le_semialgebraicDim_of_jacobian_linearIndependent F hp hmem ι hJ

/-- Concrete planar witness (`r = 2`): the image of `(x, y) ↦ (x^2 + y^2, x - y)` on `ℝ²` is
rational semialgebraic and has full semialgebraic dimension `2`. -/
theorem semialgebraicDim_sumSqSub_fin_two :
    let S : Set (Fin 2 → ℝ) :=
      (fun q : Fin 2 → ℝ ↦ ![q 0 ^ 2 + q 1 ^ 2, q 0 - q 1]) '' Set.univ
    IsRatSemialgebraic S ∧ TauCeti.semialgebraicDim S = 2 := by
  let F : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 - MvPolynomial.X 1]
  let S : Set (Fin 2 → ℝ) := (fun q : Fin 2 → ℝ ↦ ![q 0 ^ 2 + q 1 ^ 2, q 0 - q 1]) '' Set.univ
  have hSF : S = (fun q i ↦ MvPolynomial.aeval q (F i)) '' Set.univ := by
    ext y; refine ⟨fun ⟨q, hq, hy⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hy⟩ ↦ ⟨q, hq, ?_⟩⟩ <;>
      · subst hy; ext i; fin_cases i <;> simp [F]
  have hrat : IsRatSemialgebraic S := hSF ▸ isRatSemialgebraic_univ.image_aeval F
  refine ⟨hrat, le_antisymm (TauCeti.semialgebraicDim_le S) ?_⟩
  obtain ⟨p, hp⟩ := exists_algebraicIndependent_rat (Fin 2)
  have hsum_ne : p 0 + p 1 ≠ 0 := fun h0 ↦ by
    have hX : MvPolynomial.aeval p
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by simpa using h0
    have hne : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun heq ↦ by
      have hc := congrArg (fun P : MvPolynomial (Fin 2) ℚ ↦ P.coeff (Finsupp.single 0 1)) heq
      simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at hc
    exact hne (algebraicIndependent_iff.mp hp _ hX)
  have hmem : (fun i ↦ MvPolynomial.aeval p (F i)) ∈ S := hSF ▸ ⟨p, mem_univ p, rfl⟩
  have hJ : LinearIndependent ℝ
      (fun (k : Fin 2) (j : Fin 2) ↦
        MvPolynomial.aeval p (MvPolynomial.pderiv j (F (Function.Embedding.refl (Fin 2) k)))) := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 : c 0 * (2 * p 0) + c 1 = 0 := by
      simpa [Fin.sum_univ_two, F, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] using congr_fun hc 0
    have h1 : c 0 * (2 * p 1) + c 1 * (-1) = 0 := by
      simpa [Fin.sum_univ_two, F, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)] using congr_fun hc 1
    have hc0 : c 0 * (2 * (p 0 + p 1)) = 0 := by linarith
    have hc0_zero : c 0 = 0 :=
      (mul_eq_zero.mp hc0).resolve_right (mul_ne_zero two_ne_zero hsum_ne)
    rw [hc0_zero, zero_mul, zero_add] at h0; fin_cases k <;> [exact hc0_zero; exact h0]
  exact hrat.le_semialgebraicDim_of_jacobian_linearIndependent F hp hmem
    (Function.Embedding.refl (Fin 2)) hJ

end GenericDimension

end RealAlgebraic
