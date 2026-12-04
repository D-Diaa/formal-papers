module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.StringGroup.NormalForm
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.RingTheory.GradedAlgebra.Quotient

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.GradedAlgebra.Coarsen
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Geigle–Lenzing Coordinate Algebras: Quotient Presentation and Gradings

Given a commutative base ring `k`, an integer `n : ℕ` (`n + 2 ≥ 2`), a weight sequence
`p : Fin (n + 2) → ℕ`, and parameters `lam : Fin n → k`, this module establishes the quotient
presentation and graded structure of the Geigle–Lenzing homogeneous coordinate algebra
`WeightedCoordAlg p lam` ($S(\mathbf{p}, \boldsymbol{\lambda})$):

1. **Decidable equality on `StringGroup`**: divisibility characterization
   `mem_stringRelSubgroup_iff_dvd` and computable `DecidableEq (StringGroup p)` instance
   `instDecidableEqStringGroup`.
2. **Weighted polynomial grading and canonical relations**: the `StringGroup p`-grading
   `polyPiece` / `polyGradedAlgebra` on `MvPolynomial (Fin t) k`, canonical trinomials
   `coordRelPoly` ($X_{j+2}^{p_{j+2}} - X_1^{p_1} + \lambda_j X_0^{p_0}$), and homogeneous ideal
   `coordRelIdeal`.
3. **Quotient coordinate algebra and internal gradings**: `WeightedCoordAlg p lam` with quotient
   projection `mk`, generators `gen`, universal `lift`, internal `StringGroup p`-grading `piece`
   and linear isomorphism `pieceQuotientLinearEquiv`, and coarsened `ℤ`-grading `intPiece`
   vanishing in negative degrees.

## Main declarations

* `AlgebraicGeometry.mem_stringRelSubgroup_iff_dvd`,
  `AlgebraicGeometry.instDecidableEqStringGroup`
* `AlgebraicGeometry.polyPiece`, `AlgebraicGeometry.polyGradedAlgebra`,
  `AlgebraicGeometry.coordRelPoly`, `AlgebraicGeometry.coordRelIdeal`,
  `AlgebraicGeometry.isHomogeneous_coordRelIdeal`, `AlgebraicGeometry.WeightedCoordAlg`
* `AlgebraicGeometry.WeightedCoordAlg.mk`, `AlgebraicGeometry.WeightedCoordAlg.gen`,
  `AlgebraicGeometry.WeightedCoordAlg.lift`, `AlgebraicGeometry.WeightedCoordAlg.piece`,
  `AlgebraicGeometry.WeightedCoordAlg.instGradedAlgebraPiece`,
  `AlgebraicGeometry.WeightedCoordAlg.pieceQuotientLinearEquiv`
* `AlgebraicGeometry.WeightedCoordAlg.intPiece`,
  `AlgebraicGeometry.WeightedCoordAlg.instGradedAlgebraIntPiece`,
  `AlgebraicGeometry.WeightedCoordAlg.intPiece_eq_bot_of_neg`
-/

public section

namespace AlgebraicGeometry

universe u

section StringGroupDecidable

/-- Divisibility criterion for membership in `stringRelSubgroup p` for arbitrary weights. -/
theorem mem_stringRelSubgroup_iff_dvd {t : ℕ} {p : Fin t → ℕ} {x : (Fin t → ℤ) × ℤ} :
    x ∈ stringRelSubgroup p ↔
      (∀ i : Fin t, (p i : ℤ) ∣ x.1 i) ∧
        ((∃ i : Fin t, p i = 0) ∨ x.2 = -∑ i : Fin t, x.1 i / (p i : ℤ)) := by
  rw [mem_stringRelSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨fun i ↦ ⟨k i, by rw [hk1 i, mul_comm]⟩, ?_⟩
    by_cases h0 : ∃ i : Fin t, p i = 0
    · exact Or.inl h0
    · push Not at h0
      refine Or.inr (hk2.trans (congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)))
      rw [hk1 i, Int.mul_ediv_cancel _ (Nat.cast_ne_zero.mpr (h0 i))]
  · rintro ⟨hdvd, h2⟩
    let k₀ : Fin t → ℤ := fun i ↦ x.1 i / (p i : ℤ)
    have hk₀ : ∀ i : Fin t, x.1 i = k₀ i * (p i : ℤ) := fun i ↦
      (Int.ediv_mul_cancel (hdvd i)).symm
    rcases h2 with ⟨i₀, hi₀⟩ | hx2
    · refine ⟨Function.update k₀ i₀ (k₀ i₀ - (x.2 + ∑ j : Fin t, k₀ j)), fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i₀
        · subst hji
          have hx0 : x.1 j = 0 := zero_dvd_iff.mp (by simpa [hi₀] using hdvd j)
          simp [hx0, hi₀]
        · rw [Function.update_of_ne hji]; exact hk₀ j
      · rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
        have hsum := Finset.add_sum_erase Finset.univ k₀ (Finset.mem_univ i₀)
        linarith
    · exact ⟨k₀, hk₀, hx2⟩

/-- Computable decidable equality on `StringGroup p` for any weight sequence `p : Fin t → ℕ`. -/
instance instDecidableEqStringGroup {t : ℕ} (p : Fin t → ℕ) : DecidableEq (StringGroup p) :=
  fun a b ↦ Quotient.recOnSubsingleton₂ a b fun x y ↦
    decidable_of_iff
      ((∀ i : Fin t, (p i : ℤ) ∣ (-x + y).1 i) ∧
        ((∃ i : Fin t, p i = 0) ∨ (-x + y).2 = -∑ i : Fin t, (-x + y).1 i / (p i : ℤ)))
      (by exact (QuotientAddGroup.eq.trans mem_stringRelSubgroup_iff_dvd).symm)

end StringGroupDecidable

section PolyAndRelations

variable (k : Type u) [CommRing k]

/-- The homogeneous $k$-submodule $P_{\vec{y}}$ of `MvPolynomial (Fin t) k` of
`StringGroup p`-degree `y`, assigning weight `StringGroup.gen p i` to `X i`. -/
noncomputable def polyPiece {t : ℕ} (p : Fin t → ℕ) :
    StringGroup p → Submodule k (MvPolynomial (Fin t) k) :=
  MvPolynomial.weightedHomogeneousSubmodule k (StringGroup.gen p)

/-- Definitional unfolding of `polyPiece`. -/
theorem polyPiece_def {t : ℕ} (p : Fin t → ℕ) :
    polyPiece k p = MvPolynomial.weightedHomogeneousSubmodule k (StringGroup.gen p) := by rfl

variable {k}

/-- Membership characterization for `polyPiece k p y`. -/
@[simp, grind =] theorem mem_polyPiece_iff {t : ℕ} {p : Fin t → ℕ} {y : StringGroup p}
    {f : MvPolynomial (Fin t) k} :
    f ∈ polyPiece k p y ↔ f.IsWeightedHomogeneous (StringGroup.gen p) y := by rfl

variable (k) in
/-- Internal `StringGroup p`-graded $k$-algebra structure on `MvPolynomial (Fin t) k`. -/
@[instance_reducible]
noncomputable def polyGradedAlgebra {t : ℕ} (p : Fin t → ℕ) :
    GradedAlgebra (polyPiece k p) :=
  MvPolynomial.weightedGradedAlgebra k (StringGroup.gen p)

/-- Each indeterminate `X i` has `StringGroup p`-degree `StringGroup.gen p i`. -/
theorem X_mem_polyPiece {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    (MvPolynomial.X i : MvPolynomial (Fin t) k) ∈ polyPiece k p (StringGroup.gen p i) :=
  MvPolynomial.isWeightedHomogeneous_X k (StringGroup.gen p) i

/-- Every pure power `X i ^ p i` has canonical degree `StringGroup.canonical p`. -/
theorem X_pow_weight_mem_polyPiece_canonical {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    (MvPolynomial.X i ^ p i : MvPolynomial (Fin t) k) ∈
      polyPiece k p (StringGroup.canonical p) := by
  rw [mem_polyPiece_iff, ← StringGroup.nsmul_gen p i]
  exact (MvPolynomial.isWeightedHomogeneous_X k (StringGroup.gen p) i).pow (p i)

/-- Every monomial exponent weight lies in the effective cone `0 ≤ weight (gen p) d`. -/
theorem zero_le_weight_gen {t : ℕ} (p : Fin t → ℕ) (d : Fin t →₀ ℕ) :
    (0 : StringGroup p) ≤ Finsupp.weight (StringGroup.gen p) d := by
  rw [StringGroup.zero_le_iff_mem_effectiveSubmonoid]
  change (d.sum fun i c ↦ c • StringGroup.gen p i) ∈ StringGroup.effectiveSubmonoid p
  exact sum_mem fun i _ ↦ nsmul_mem (StringGroup.gen_mem_effectiveSubmonoid p i) (d i)

/-- The polynomial piece $P_{\vec{y}}$ vanishes when $\vec{y} \notin \mathbb{L}_+(p)$. -/
theorem polyPiece_eq_bot_of_not_zero_le {t : ℕ} (p : Fin t → ℕ) {y : StringGroup p}
    (hy : ¬ (0 : StringGroup p) ≤ y) : polyPiece k p y = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf; rw [mem_polyPiece_iff] at hf
  exact MvPolynomial.IsWeightedHomogeneous.eq_zero_of_no_monomials hf fun d hd ↦
    hy (hd ▸ zero_le_weight_gen p d)

/-- The $j$-th canonical Geigle–Lenzing trinomial relation
$f_j = X_{j+2}^{p_{j+2}} - X_1^{p_1} + \lambda_j X_0^{p_0}$ in `MvPolynomial (Fin (n + 2)) k`. -/
noncomputable def coordRelPoly {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (j : Fin n) :
    MvPolynomial (Fin (n + 2)) k :=
  MvPolynomial.X j.succ.succ ^ p j.succ.succ - MvPolynomial.X 1 ^ p 1 +
    MvPolynomial.C (lam j) * MvPolynomial.X 0 ^ p 0

/-- Definitional unfolding of `coordRelPoly`. -/
theorem coordRelPoly_def {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (j : Fin n) :
    coordRelPoly p lam j =
      MvPolynomial.X j.succ.succ ^ p j.succ.succ - MvPolynomial.X 1 ^ p 1 +
        MvPolynomial.C (lam j) * MvPolynomial.X 0 ^ p 0 := by rfl

/-- Every canonical trinomial `coordRelPoly p lam j` is weighted homogeneous of canonical degree
`StringGroup.canonical p`. -/
theorem isWeightedHomogeneous_coordRelPoly {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (j : Fin n) :
    (coordRelPoly p lam j).IsWeightedHomogeneous (StringGroup.gen p)
      (StringGroup.canonical p) := by
  rw [coordRelPoly_def]
  have h0 := (mem_polyPiece_iff (k := k)).mp (X_pow_weight_mem_polyPiece_canonical p 0)
  have h1 := (mem_polyPiece_iff (k := k)).mp (X_pow_weight_mem_polyPiece_canonical p 1)
  have hj := (mem_polyPiece_iff (k := k)).mp (X_pow_weight_mem_polyPiece_canonical p j.succ.succ)
  exact (hj.sub h1).add (h0.C_mul (lam j))

/-- Every canonical trinomial `coordRelPoly p lam j` belongs to `polyPiece k p (canonical p)`. -/
theorem coordRelPoly_mem_polyPiece_canonical {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (j : Fin n) : coordRelPoly p lam j ∈ polyPiece k p (StringGroup.canonical p) :=
  (mem_polyPiece_iff (k := k)).mpr (isWeightedHomogeneous_coordRelPoly p lam j)

/-- The homogeneous Geigle–Lenzing relation ideal $I(\mathbf{p}, \boldsymbol{\lambda})$. -/
noncomputable def coordRelIdeal {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    Ideal (MvPolynomial (Fin (n + 2)) k) :=
  Ideal.span (Set.range (coordRelPoly p lam))

/-- Definitional unfolding of `coordRelIdeal`. -/
theorem coordRelIdeal_def {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    coordRelIdeal p lam = Ideal.span (Set.range (coordRelPoly p lam)) := by rfl

/-- Each canonical trinomial `coordRelPoly p lam j` belongs to `coordRelIdeal p lam`. -/
theorem coordRelPoly_mem_coordRelIdeal {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (j : Fin n) : coordRelPoly p lam j ∈ coordRelIdeal p lam := by
  rw [coordRelIdeal_def]; exact Ideal.subset_span ⟨j, rfl⟩

/-- When `n = 0` (`t = 2`), the relation ideal $I(\mathbf{p}, \boldsymbol{\lambda})$ is zero. -/
@[simp, grind =] theorem coordRelIdeal_zero (p : Fin 2 → ℕ) (lam : Fin 0 → k) :
    coordRelIdeal p lam = ⊥ := by
  rw [coordRelIdeal_def, Set.range_eq_empty, Ideal.span_empty]

/-- `coordRelIdeal p lam` is homogeneous with respect to `polyPiece k p`. -/
theorem isHomogeneous_coordRelIdeal {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    let _ := polyGradedAlgebra k p
    (coordRelIdeal p lam).IsHomogeneous (polyPiece k p) := by
  let _ := polyGradedAlgebra k p
  rw [coordRelIdeal_def]
  refine Ideal.homogeneous_span (polyPiece k p) _ ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨StringGroup.canonical p, coordRelPoly_mem_polyPiece_canonical p lam j⟩

/-- The Geigle–Lenzing homogeneous coordinate $k$-algebra
$S(\mathbf{p}, \boldsymbol{\lambda}) = P / I(\mathbf{p}, \boldsymbol{\lambda})$. -/
abbrev WeightedCoordAlg {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k) : Type u :=
  MvPolynomial (Fin (n + 2)) k ⧸ coordRelIdeal p lam

/-- Definitional unfolding of `WeightedCoordAlg`. -/
theorem weightedCoordAlg_def {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    WeightedCoordAlg p lam = (MvPolynomial (Fin (n + 2)) k ⧸ coordRelIdeal p lam) := by rfl

end PolyAndRelations

namespace WeightedCoordAlg

section QuotientAndGrading

variable {k : Type u} [CommRing k] {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k)

/-- The quotient $k$-algebra projection
$\pi : k[X_0, \dots, X_{n+1}] \to S(\mathbf{p}, \boldsymbol{\lambda})$. -/
noncomputable def mk : MvPolynomial (Fin (n + 2)) k →ₐ[k] WeightedCoordAlg p lam :=
  Ideal.Quotient.mkₐ k (coordRelIdeal p lam)

/-- Definitional unfolding of `WeightedCoordAlg.mk`. -/
theorem mk_def : mk p lam = Ideal.Quotient.mkₐ k (coordRelIdeal p lam) := by rfl

/-- The quotient projection `WeightedCoordAlg.mk p lam` is surjective. -/
theorem mk_surjective : Function.Surjective (mk p lam) := by
  rw [mk_def]; exact Ideal.Quotient.mkₐ_surjective k (coordRelIdeal p lam)

/-- A polynomial maps to `0` under `WeightedCoordAlg.mk p lam` iff it lies in `coordRelIdeal`. -/
@[simp, grind =] theorem mk_eq_zero_iff {f : MvPolynomial (Fin (n + 2)) k} :
    mk p lam f = 0 ↔ f ∈ coordRelIdeal p lam := by
  rw [mk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- Every canonical trinomial relation vanishes in `WeightedCoordAlg p lam`. -/
@[simp, grind =] theorem mk_coordRelPoly (j : Fin n) : mk p lam (coordRelPoly p lam j) = 0 :=
  (mk_eq_zero_iff p lam).mpr (coordRelPoly_mem_coordRelIdeal p lam j)

/-- The $i$-th homogeneous coordinate generator $x_i = \pi(X_i)$. -/
noncomputable def gen (i : Fin (n + 2)) : WeightedCoordAlg p lam := mk p lam (MvPolynomial.X i)

/-- Definitional unfolding of `WeightedCoordAlg.gen`. -/
theorem gen_def (i : Fin (n + 2)) : gen p lam i = mk p lam (MvPolynomial.X i) := by rfl

/-- The quotient projection maps indeterminate `X i` to `gen p lam i`. -/
@[simp, grind =] theorem mk_X (i : Fin (n + 2)) :
    mk p lam (MvPolynomial.X i) = gen p lam i := by rfl

/-- The quotient projection maps constant polynomial `C c` to `algebraMap k _ c`. -/
@[grind =] theorem mk_C (c : k) :
    mk p lam (MvPolynomial.C c) = algebraMap k (WeightedCoordAlg p lam) c := by
  rw [mk_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

/-- Canonical trinomial relation $x_{j+2}^{p_{j+2}} - x_1^{p_1} + \lambda_j x_0^{p_0} = 0$. -/
theorem gen_rel_eq_zero (j : Fin n) :
    gen p lam j.succ.succ ^ p j.succ.succ - gen p lam 1 ^ p 1 +
      algebraMap k (WeightedCoordAlg p lam) (lam j) * gen p lam 0 ^ p 0 = 0 := by
  have h := mk_coordRelPoly p lam j
  rwa [coordRelPoly_def, map_add, map_sub, map_mul, map_pow, map_pow, map_pow, mk_X, mk_X, mk_X,
    mk_C] at h

/-- Fundamental power identity $x_{j+2}^{p_{j+2}} = x_1^{p_1} - \lambda_j x_0^{p_0}$. -/
theorem gen_pow_succ_succ (j : Fin n) :
    gen p lam j.succ.succ ^ p j.succ.succ =
      gen p lam 1 ^ p 1 - algebraMap k (WeightedCoordAlg p lam) (lam j) * gen p lam 0 ^ p 0 := by
  linear_combination gen_rel_eq_zero p lam j

/-- Extensionality of $k$-algebra homomorphisms out of `WeightedCoordAlg p lam`. -/
@[ext] theorem algHom_ext {p : Fin (n + 2) → ℕ} {lam : Fin n → k} {A : Type*} [Semiring A]
    [Algebra k A] {f g : WeightedCoordAlg p lam →ₐ[k] A}
    (h : ∀ i : Fin (n + 2), f (gen p lam i) = g (gen p lam i)) : f = g :=
  (AlgHom.cancel_right (mk_surjective p lam)).mp <|
    MvPolynomial.algHom_ext fun i ↦ by simpa using h i

/-- Universal $k$-algebra lift out of `WeightedCoordAlg p lam`. -/
noncomputable def lift {p : Fin (n + 2) → ℕ} {lam : Fin n → k} {A : Type*} [CommRing A]
    [Algebra k A] (x : Fin (n + 2) → A)
    (hx : ∀ j : Fin n,
      x j.succ.succ ^ p j.succ.succ = x 1 ^ p 1 - algebraMap k A (lam j) * x 0 ^ p 0) :
    WeightedCoordAlg p lam →ₐ[k] A :=
  Ideal.Quotient.liftₐ (coordRelIdeal p lam) (MvPolynomial.aeval x) fun f hf ↦ by
    rw [coordRelIdeal_def] at hf
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun r u _ hu ↦ by simp [hu]) hf
    rcases hg with ⟨j, rfl⟩; rw [coordRelPoly_def]
    simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rw [hx j]; ring

/-- Evaluation of `WeightedCoordAlg.lift` on a quotient image `mk p lam f`. -/
@[simp, grind =] theorem lift_mk {p : Fin (n + 2) → ℕ} {lam : Fin n → k} {A : Type*} [CommRing A]
    [Algebra k A] (x : Fin (n + 2) → A)
    (hx : ∀ j : Fin n,
      x j.succ.succ ^ p j.succ.succ = x 1 ^ p 1 - algebraMap k A (lam j) * x 0 ^ p 0)
    (f : MvPolynomial (Fin (n + 2)) k) :
    lift x hx (mk p lam f) = MvPolynomial.aeval x f := by rfl

/-- Evaluation of `WeightedCoordAlg.lift` on a generator `gen p lam i`. -/
@[simp, grind =] theorem lift_gen {p : Fin (n + 2) → ℕ} {lam : Fin n → k} {A : Type*} [CommRing A]
    [Algebra k A] (x : Fin (n + 2) → A)
    (hx : ∀ j : Fin n,
      x j.succ.succ ^ p j.succ.succ = x 1 ^ p 1 - algebraMap k A (lam j) * x 0 ^ p 0)
    (i : Fin (n + 2)) : lift x hx (gen p lam i) = x i := by
  rw [gen_def, lift_mk, MvPolynomial.aeval_X]

/-- Homogeneous $k$-submodule $S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{y}}$ of degree `y`. -/
noncomputable def piece : StringGroup p → Submodule k (WeightedCoordAlg p lam) :=
  TauCeti.GradedAlgebra.quotientPiece (polyPiece k p) (coordRelIdeal p lam)

/-- Definitional unfolding of `WeightedCoordAlg.piece`. -/
theorem piece_def :
    piece p lam =
      TauCeti.GradedAlgebra.quotientPiece (polyPiece k p) (coordRelIdeal p lam) := by rfl

/-- Membership characterization for `piece p lam y` via homogeneous lifts in `polyPiece k p y`. -/
@[grind =] theorem mem_piece_iff {y : StringGroup p} {s : WeightedCoordAlg p lam} :
    s ∈ piece p lam y ↔ ∃ f ∈ polyPiece k p y, mk p lam f = s := by
  rw [piece_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff, mk_def, Ideal.Quotient.mkₐ_eq_mk]

/-- The quotient image of a degree-`y` homogeneous polynomial lies in `piece p lam y`. -/
theorem mk_mem_piece {y : StringGroup p} {f : MvPolynomial (Fin (n + 2)) k}
    (hf : f ∈ polyPiece k p y) : mk p lam f ∈ piece p lam y :=
  (mem_piece_iff p lam).mpr ⟨f, hf, rfl⟩

/-- Multiplicative `SetLike.GradedMonoid` instance on `piece p lam`. -/
instance instGradedMonoidPiece : SetLike.GradedMonoid (piece p lam) := by
  let _ := polyGradedAlgebra k p; rw [piece_def]; infer_instance

/-- The homogeneous components `piece p lam` form an internal direct sum decomposition. -/
theorem isInternal_piece : DirectSum.IsInternal (piece p lam) := by
  let _ := polyGradedAlgebra k p; rw [piece_def]
  exact TauCeti.GradedAlgebra.isInternal_quotientPiece (polyPiece k p) (coordRelIdeal p lam)
    (isHomogeneous_coordRelIdeal p lam)

/-- Internal `StringGroup p`-graded $k$-algebra structure on `WeightedCoordAlg p lam`. -/
noncomputable instance instGradedAlgebraPiece : GradedAlgebra (piece p lam) :=
  (isInternal_piece p lam).gradedAlgebra

/-- Canonical $k$-linear isomorphism
$P_{\vec{y}} / (I \cap P_{\vec{y}}) \simeq_k S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{y}}$. -/
noncomputable def pieceQuotientLinearEquiv (y : StringGroup p) :
    (polyPiece k p y ⧸
        ((coordRelIdeal p lam).restrictScalars k).comap (polyPiece k p y).subtype) ≃ₗ[k]
      piece p lam y :=
  (Submodule.quotEquivOfEq _ _ (by
    ext f; simp [mk_eq_zero_iff] :
      LinearMap.ker ((mk p lam).toLinearMap.comp (polyPiece k p y).subtype) =
        ((coordRelIdeal p lam).restrictScalars k).comap (polyPiece k p y).subtype).symm).trans
    (((mk p lam).toLinearMap.comp (polyPiece k p y).subtype).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (by ext s; simp [mem_piece_iff])))

/-- Evaluation of `pieceQuotientLinearEquiv p lam y` on a quotient class. -/
@[simp, grind =] theorem coe_pieceQuotientLinearEquiv_mk (y : StringGroup p)
    (f : polyPiece k p y) :
    (pieceQuotientLinearEquiv p lam y (Submodule.Quotient.mk f) : WeightedCoordAlg p lam) =
      mk p lam f.1 := by rfl

/-- The multiplicative identity `1` has degree `0` in `WeightedCoordAlg p lam`. -/
theorem one_mem_piece_zero : (1 : WeightedCoordAlg p lam) ∈ piece p lam 0 :=
  SetLike.GradedOne.one_mem

/-- Every base scalar `algebraMap k _ c` has degree `0` in `WeightedCoordAlg p lam`. -/
theorem algebraMap_mem_piece_zero (c : k) :
    algebraMap k (WeightedCoordAlg p lam) c ∈ piece p lam 0 :=
  SetLike.algebraMap_mem_graded (piece p lam) c

/-- Product of homogeneous elements of degrees `y` and `z` has degree `y + z`. -/
theorem mul_mem_piece {y z : StringGroup p} {a b : WeightedCoordAlg p lam}
    (ha : a ∈ piece p lam y) (hb : b ∈ piece p lam z) : a * b ∈ piece p lam (y + z) :=
  SetLike.GradedMul.mul_mem ha hb

/-- The `m`-th power of a degree-`y` homogeneous element has degree `m • y`. -/
theorem pow_mem_piece {y : StringGroup p} {a : WeightedCoordAlg p lam}
    (ha : a ∈ piece p lam y) (m : ℕ) : a ^ m ∈ piece p lam (m • y) :=
  SetLike.pow_mem_graded m ha

/-- Each generator `gen p lam i` has degree `StringGroup.gen p i`. -/
theorem gen_mem_piece (i : Fin (n + 2)) : gen p lam i ∈ piece p lam (StringGroup.gen p i) :=
  mk_mem_piece p lam (X_mem_polyPiece p i)

/-- Every power `gen p lam i ^ s` has degree `s • StringGroup.gen p i`. -/
theorem gen_pow_mem_piece (i : Fin (n + 2)) (s : ℕ) :
    gen p lam i ^ s ∈ piece p lam (s • StringGroup.gen p i) :=
  pow_mem_piece p lam (gen_mem_piece p lam i) s

/-- Every weight power `gen p lam i ^ p i` has canonical degree `StringGroup.canonical p`. -/
theorem gen_pow_weight_mem_piece_canonical (i : Fin (n + 2)) :
    gen p lam i ^ p i ∈ piece p lam (StringGroup.canonical p) := by
  rw [← StringGroup.nsmul_gen p i]; exact gen_pow_mem_piece p lam i (p i)

/-- When `¬ 0 ≤ y`, the homogeneous piece `piece p lam y` vanishes. -/
theorem piece_eq_bot_of_not_zero_le {y : StringGroup p} (hy : ¬ (0 : StringGroup p) ≤ y) :
    piece p lam y = ⊥ := by
  rw [piece_def, TauCeti.GradedAlgebra.quotientPiece_def,
    polyPiece_eq_bot_of_not_zero_le p hy, Submodule.map_bot]

/-- Coarsened $\mathbb{Z}$-grading $S_{\mathbb{Z}}(\mathbf{p}, \boldsymbol{\lambda})$ pushed
forward along `StringGroup.degree p`. -/
noncomputable def intPiece : ℤ → Submodule k (WeightedCoordAlg p lam) :=
  TauCeti.coarsenGrading (piece p lam) (StringGroup.degree p)

/-- Definitional unfolding of `WeightedCoordAlg.intPiece`. -/
theorem intPiece_def :
    intPiece p lam = TauCeti.coarsenGrading (piece p lam) (StringGroup.degree p) := by rfl

/-- Supremum expansion of `intPiece p lam d` over all `y` of integer degree `d`. -/
theorem intPiece_apply (d : ℤ) :
    intPiece p lam d =
      ⨆ (y : StringGroup p) (_ : StringGroup.degree p y = d), piece p lam y := by
  rw [intPiece_def, TauCeti.coarsenGrading_apply]

/-- Inclusion `piece p lam y ≤ intPiece p lam (StringGroup.degree p y)`. -/
theorem le_intPiece_degree (y : StringGroup p) :
    piece p lam y ≤ intPiece p lam (StringGroup.degree p y) := by
  rw [intPiece_def]; exact TauCeti.le_coarsenGrading (piece p lam) (StringGroup.degree p) y

/-- Every element of `piece p lam y` lies in `intPiece p lam (StringGroup.degree p y)`. -/
theorem mem_intPiece_of_mem_piece {y : StringGroup p} {s : WeightedCoordAlg p lam}
    (hs : s ∈ piece p lam y) : s ∈ intPiece p lam (StringGroup.degree p y) :=
  le_intPiece_degree p lam y hs

/-- Universal property of `intPiece p lam d` as a supremum of `StringGroup p`-graded pieces. -/
theorem intPiece_le_iff {d : ℤ} {N : Submodule k (WeightedCoordAlg p lam)} :
    intPiece p lam d ≤ N ↔
      ∀ y : StringGroup p, StringGroup.degree p y = d → piece p lam y ≤ N := by
  rw [intPiece_def, TauCeti.coarsenGrading_le_iff]

/-- Multiplicative `SetLike.GradedMonoid` instance on `intPiece p lam`. -/
instance instGradedMonoidIntPiece : SetLike.GradedMonoid (intPiece p lam) := by
  rw [intPiece_def]; infer_instance

/-- The coarsened `ℤ`-grading `intPiece p lam` is internal. -/
theorem isInternal_intPiece : DirectSum.IsInternal (intPiece p lam) := by
  rw [intPiece_def]
  exact DirectSum.Decomposition.isInternal
    (TauCeti.coarsenGrading (piece p lam) (StringGroup.degree p))

/-- Internal `ℤ`-graded $k$-algebra structure on `WeightedCoordAlg p lam` for `intPiece p lam`. -/
noncomputable instance instGradedAlgebraIntPiece : GradedAlgebra (intPiece p lam) :=
  (isInternal_intPiece p lam).gradedAlgebra

/-- For positive weights `0 < p i`, `intPiece p lam` vanishes in negative degrees. -/
theorem intPiece_eq_bot_of_neg {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    {d : ℤ} (hd : d < 0) : intPiece p lam d = ⊥ := by
  rw [← le_bot_iff, intPiece_le_iff]; intro y hy
  by_cases hy0 : (0 : StringGroup p) ≤ y
  · have hnn : 0 ≤ StringGroup.degree p y := by
      simpa using StringGroup.degree_nonneg_of_le hp hy0
    omega
  · rw [piece_eq_bot_of_not_zero_le p lam hy0]

/-- For positive weights `0 < p i`, `intPiece p lam 0 = piece p lam 0`. -/
@[simp, grind =] theorem intPiece_zero_eq_piece_zero {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) : intPiece p lam 0 = piece p lam 0 := by
  refine le_antisymm ((intPiece_le_iff p lam).mpr fun y hy ↦ ?_)
    (by simpa using le_intPiece_degree p lam 0)
  by_cases hy0 : (0 : StringGroup p) ≤ y
  · rw [StringGroup.eq_zero_of_mem_effectiveSubmonoid_of_degree_eq_zero hp
      (StringGroup.zero_le_iff_mem_effectiveSubmonoid.mp hy0) hy]
  · rw [piece_eq_bot_of_not_zero_le p lam hy0]; exact bot_le

end QuotientAndGrading

end WeightedCoordAlg

end AlgebraicGeometry
