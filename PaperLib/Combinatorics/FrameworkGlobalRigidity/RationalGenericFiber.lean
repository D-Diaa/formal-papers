module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarConnelly
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Connelly's Rational Generic Fiber Local Diffeomorphism Theorem

This module develops (under standard Lean axioms) algebraic and differential infrastructure for
coordinate rational maps
$f = (P_i / Q_i)_{i \in \tau} \colon \mathbb{R}^\sigma \dashrightarrow \mathbb{R}^\tau$ defined
over $\mathbb{Q}$ (and over $\mathbb{Z}$ via `Int.castRingHom ℚ`) at $\mathbb{Q}$-generic points:

1. **Rational coordinate maps and quotient-rule Jacobian** (`rationalMap`, `rationalJacobian`,
   `intRationalMap`), together with their strict Fréchet derivatives and $C^\infty$ smoothness on
   the nonvanishing locus of the denominators (`hasStrictFDerivAt_rationalMap`,
   `contDiffAt_rationalMap`, `contDiffOn_rationalMap`).
2. **Rational Jacobian rank transfer at generic fibers**: linear independence of the rows of
   `rationalJacobian num den p` at a $\mathbb{Q}$-generic point `p` implies algebraic independence
   of `rationalMap num den p` over $\mathbb{Q}$
   (`algebraicIndependent_rationalMap_of_jacobian_linearIndependent`) and transfers to every point
   `q` in the same fiber where denominators do not vanish
   (`generic_rationalJacobian_linearIndependent_rows`).
3. **Connelly's Rational Generic Fiber Local Diffeomorphism Theorem**
   (`exists_localDiffeomorph_rationalMap_eq` and `exists_localDiffeomorph_intRationalMap_eq`):
   if `p` is $\mathbb{Q}$-generic, all denominators are nonzero at `p` and `q`, and
   `rationalMap num den p = rationalMap num den q`, then there is a $C^\infty$ local diffeomorphism
   `g : OpenPartialHomeomorph (σ → ℝ) (σ → ℝ)` sending `q` to `p` such that
   `rationalMap num den (g x) = rationalMap num den x` on an open neighborhood of `q`.
4. **Jacobian factorization and cokernel invariance** (`exists_isUnit_mul_rationalJacobian_eq`,
   `ker_transpose_rationalJacobian_eq`): `rationalJacobian num den q =
   rationalJacobian num den p * L` for an invertible matrix `L`, so the left kernels of the
   Jacobians at `p` and `q` coincide.

## Main declarations

* `EuclideanGeometry.rationalMap`, `EuclideanGeometry.rationalJacobian`,
  `EuclideanGeometry.intRationalMap`: rational coordinate maps and quotient-rule Jacobian.
* `EuclideanGeometry.hasStrictFDerivAt_rationalMap`, `EuclideanGeometry.contDiffAt_rationalMap`,
  `EuclideanGeometry.contDiffOn_rationalMap`: smoothness and strict Fréchet derivative of
  `rationalMap`.
* `EuclideanGeometry.algebraicIndependent_rationalMap_of_jacobian_linearIndependent`: rational
  Jacobian criterion for algebraic independence over $\mathbb{Q}$.
* `EuclideanGeometry.generic_rationalJacobian_linearIndependent_rows`: Jacobian row-rank transfer
  across generic fibers of rational maps.
* `EuclideanGeometry.exists_localDiffeomorph_rationalMap_eq`: Connelly's rational generic fiber
  local diffeomorphism theorem over $\mathbb{Q}$.
* `EuclideanGeometry.exists_localDiffeomorph_intRationalMap_eq`: integer-coefficient specialization.
* `EuclideanGeometry.exists_isUnit_mul_rationalJacobian_eq` and
  `EuclideanGeometry.ker_transpose_rationalJacobian_eq`: invertible right-factorization and
  transpose-kernel invariance of the rational Jacobian along generic fibers.
-/

@[expose] public section

open scoped Matrix Topology

namespace EuclideanGeometry

section RationalMapDefs

/-- Evaluate a family of rational functions `i ↦ num i / den i` over $\mathbb{Q}$ at a real point
`x : σ → ℝ`. -/
noncomputable def rationalMap {σ τ : Type*} (num den : τ → MvPolynomial σ ℚ)
    (x : σ → ℝ) (i : τ) : ℝ :=
  MvPolynomial.aeval x (num i) / MvPolynomial.aeval x (den i)

theorem rationalMap_def {σ τ : Type*} (num den : τ → MvPolynomial σ ℚ) (x : σ → ℝ) :
    rationalMap num den x =
      fun i ↦ MvPolynomial.aeval x (num i) / MvPolynomial.aeval x (den i) :=
  rfl

@[simp, grind =]
theorem rationalMap_apply {σ τ : Type*} (num den : τ → MvPolynomial σ ℚ) (x : σ → ℝ) (i : τ) :
    rationalMap num den x i = MvPolynomial.aeval x (num i) / MvPolynomial.aeval x (den i) :=
  rfl

/-- Formal quotient-rule Jacobian matrix of the rational map `i ↦ num i / den i` at `x : σ → ℝ`,
with `(i, j)` entry `(den_i(x) ∂_j num_i(x) - num_i(x) ∂_j den_i(x)) / den_i(x)^2`. -/
noncomputable def rationalJacobian {σ τ : Type*} (num den : τ → MvPolynomial σ ℚ)
    (x : σ → ℝ) : Matrix τ σ ℝ :=
  Matrix.of fun i j ↦
    (MvPolynomial.aeval x (den i) * MvPolynomial.aeval x (MvPolynomial.pderiv j (num i)) -
      MvPolynomial.aeval x (num i) * MvPolynomial.aeval x (MvPolynomial.pderiv j (den i))) /
      (MvPolynomial.aeval x (den i)) ^ 2

theorem rationalJacobian_def {σ τ : Type*} (num den : τ → MvPolynomial σ ℚ) (x : σ → ℝ) :
    rationalJacobian num den x = Matrix.of fun i j ↦
      (MvPolynomial.aeval x (den i) * MvPolynomial.aeval x (MvPolynomial.pderiv j (num i)) -
        MvPolynomial.aeval x (num i) * MvPolynomial.aeval x (MvPolynomial.pderiv j (den i))) /
        (MvPolynomial.aeval x (den i)) ^ 2 :=
  rfl

@[simp, grind =]
theorem rationalJacobian_apply {σ τ : Type*} (num den : τ → MvPolynomial σ ℚ)
    (x : σ → ℝ) (i : τ) (j : σ) :
    rationalJacobian num den x i j =
      (MvPolynomial.aeval x (den i) * MvPolynomial.aeval x (MvPolynomial.pderiv j (num i)) -
        MvPolynomial.aeval x (num i) * MvPolynomial.aeval x (MvPolynomial.pderiv j (den i))) /
        (MvPolynomial.aeval x (den i)) ^ 2 :=
  rfl

/-- Evaluate a family of integer-coefficient rational functions `i ↦ num i / den i` at `x : σ → ℝ`,
obtained by casting coefficients via `Int.castRingHom ℚ`. -/
noncomputable def intRationalMap {σ τ : Type*} (num den : τ → MvPolynomial σ ℤ)
    (x : σ → ℝ) (i : τ) : ℝ :=
  rationalMap (fun k ↦ MvPolynomial.map (Int.castRingHom ℚ) (num k))
    (fun k ↦ MvPolynomial.map (Int.castRingHom ℚ) (den k)) x i

theorem intRationalMap_def {σ τ : Type*} (num den : τ → MvPolynomial σ ℤ) (x : σ → ℝ) :
    intRationalMap num den x =
      rationalMap (fun k ↦ MvPolynomial.map (Int.castRingHom ℚ) (num k))
        (fun k ↦ MvPolynomial.map (Int.castRingHom ℚ) (den k)) x :=
  rfl

private lemma aeval_map_intCast_rat {σ : Type*} (x : σ → ℝ) (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval x (MvPolynomial.map (Int.castRingHom ℚ) P) = MvPolynomial.aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P j hP => simp [hP]

@[simp, grind =]
theorem intRationalMap_apply {σ τ : Type*} (num den : τ → MvPolynomial σ ℤ)
    (x : σ → ℝ) (i : τ) :
    intRationalMap num den x i =
      MvPolynomial.aeval x (num i) / MvPolynomial.aeval x (den i) := by
  simp only [intRationalMap, rationalMap_apply, aeval_map_intCast_rat]

end RationalMapDefs

section RationalMapCalculus

private lemma contDiff_aeval_mvPolynomial {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : σ → ℝ ↦ MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C q => simpa using (contDiff_const (c := (algebraMap ℚ ℝ) q) (n := (⊤ : ℕ∞)))
  | add P₁ P₂ h₁ h₂ =>
    have heq : (fun x : σ → ℝ ↦ MvPolynomial.aeval x (P₁ + P₂)) =
        fun x ↦ MvPolynomial.aeval x P₁ + MvPolynomial.aeval x P₂ := funext fun x ↦ by simp
    rw [heq]; exact h₁.add h₂
  | mul_X P k hP =>
    have heq : (fun x : σ → ℝ ↦ MvPolynomial.aeval x (P * MvPolynomial.X k)) =
        fun x ↦ MvPolynomial.aeval x P * x k := funext fun x ↦ by simp
    rw [heq]
    exact hP.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) k).contDiff

private lemma hasStrictFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasStrictFDerivAt (fun z ↦ f z / g z)
      (((g x) ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv : HasStrictFDerivAt (fun z ↦ (g z)⁻¹) ((-(g x ^ 2)⁻¹) • g') x := by
    have h := (hasStrictDerivAt_inv hgx).hasStrictFDerivAt.comp x hg
    convert h using 1
    ext v; simp [mul_comm]
  have hmul := hf.mul hinv
  have hfn : (f * fun z ↦ (g z)⁻¹) = fun z ↦ f z / g z := funext fun z ↦ (div_eq_mul_inv _ _).symm
  rw [hfn] at hmul
  convert hmul using 1
  ext v
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  field_simp [hgx]
  ring

/-- The rational map `rationalMap num den` has strict Fréchet derivative given by
`(rationalJacobian num den x).mulVecLin.toContinuousLinearMap` at every point `x` where all
denominators are nonzero. -/
theorem hasStrictFDerivAt_rationalMap {σ τ : Type*} [Fintype σ] [Finite τ]
    (num den : τ → MvPolynomial σ ℚ) {x : σ → ℝ}
    (hden : ∀ i : τ, MvPolynomial.aeval x (den i) ≠ 0) :
    HasStrictFDerivAt (rationalMap num den)
      (rationalJacobian num den x).mulVecLin.toContinuousLinearMap x := by
  cases nonempty_fintype τ
  have hpi : HasStrictFDerivAt (rationalMap num den)
      (ContinuousLinearMap.pi fun i : τ ↦
        ((MvPolynomial.aeval x (den i)) ^ 2)⁻¹ •
          ((MvPolynomial.aeval x (den i)) •
              (∑ j : σ, (MvPolynomial.aeval x (MvPolynomial.pderiv j (num i)) : ℝ) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) -
            (MvPolynomial.aeval x (num i)) •
              (∑ j : σ, (MvPolynomial.aeval x (MvPolynomial.pderiv j (den i)) : ℝ) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j))) x :=
    hasStrictFDerivAt_pi.mpr fun i : τ ↦
      hasStrictFDerivAt_div_real (hasStrictFDerivAt_aeval_mvPolynomial (num i) x)
        (hasStrictFDerivAt_aeval_mvPolynomial (den i) x) (hden i)
  convert hpi using 1
  ext v i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, rationalJacobian_apply, ContinuousLinearMap.pi_apply, smul_apply, sub_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, div_eq_inv_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The rational map `rationalMap num den` is $C^\infty$ at every point `x` where all denominators
are nonzero. -/
theorem contDiffAt_rationalMap {σ τ : Type*} [Fintype σ] [Fintype τ]
    (num den : τ → MvPolynomial σ ℚ) {x : σ → ℝ}
    (hden : ∀ i : τ, MvPolynomial.aeval x (den i) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rationalMap num den) x :=
  contDiffAt_pi.mpr fun i ↦
    (contDiff_aeval_mvPolynomial (num i)).contDiffAt.div
      (contDiff_aeval_mvPolynomial (den i)).contDiffAt (hden i)

/-- The rational map `rationalMap num den` is $C^\infty$ on the open nonvanishing locus of its
denominators. -/
theorem contDiffOn_rationalMap {σ τ : Type*} [Fintype σ] [Fintype τ]
    (num den : τ → MvPolynomial σ ℚ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (rationalMap num den)
      {x : σ → ℝ | ∀ i : τ, MvPolynomial.aeval x (den i) ≠ 0} :=
  fun _ hx ↦ (contDiffAt_rationalMap num den hx).contDiffWithinAt

private lemma isOpen_forall_aeval_ne_zero {σ α : Type*} [Finite σ] [Finite α]
    (den : α → MvPolynomial σ ℚ) :
    IsOpen {x : σ → ℝ | ∀ a : α, MvPolynomial.aeval x (den a) ≠ 0} := by
  cases nonempty_fintype σ
  have heq : {x : σ → ℝ | ∀ a : α, MvPolynomial.aeval x (den a) ≠ 0} =
      ⋂ a : α, {x : σ → ℝ | MvPolynomial.aeval x (den a) ≠ 0} := by ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun a ↦
    isOpen_ne.preimage (contDiff_aeval_mvPolynomial (den a)).continuous

end RationalMapCalculus

section RationalGenericRank

private lemma exists_algebraicIndependent_sum_elim {α β : Type*} [Finite α] [Finite β]
    {f : α → ℝ} (hf : AlgebraicIndependent ℚ f) :
    ∃ c : β → ℝ, AlgebraicIndependent ℚ (Sum.elim f c) := by
  let s : Set ℝ := Set.range f
  have hs_indep : AlgebraicIndepOn ℚ id s := by
    have heq : (id ∘ ((↑) : s → ℝ)) = f ∘ (Equiv.ofInjective f hf.injective).symm := funext fun y ↦
      congrArg Subtype.val ((Equiv.ofInjective f hf.injective).apply_symm_apply y).symm
    change AlgebraicIndependent ℚ (id ∘ ((↑) : s → ℝ))
    rw [heq]
    exact hf.comp _ (Equiv.ofInjective f hf.injective).symm.injective
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs_indep
  have ht_inf : Infinite t := by
    by_contra hfin
    have _ : Countable t := @Finite.to_countable t (not_infinite_iff_finite.mp hfin)
    let K := Algebra.adjoin ℚ (Set.range ((↑) : t → ℝ))
    have hK_le : Cardinal.mk K ≤ Cardinal.aleph0 := by
      rw [Cardinal.mk_congr ht.1.aevalEquiv.toEquiv.symm]
      exact MvPolynomial.cardinalMk_le_max.trans
        (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
    have _ : Algebra.IsAlgebraic K ℝ := ht.isAlgebraic
    have hR_le : Cardinal.mk ℝ ≤ Cardinal.aleph0 :=
      (Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans (max_le hK_le le_rfl)
    rw [Cardinal.mk_real] at hR_le
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hR_le
  have hts_inf : Infinite (t \ s : Set ℝ) := by
    by_contra hfin
    have hfin_diff : (t \ s).Finite := not_infinite_iff_finite.mp hfin
    have hfin_t : t.Finite := (hfin_diff.union (Set.finite_range f)).subset fun x hx ↦ by
      by_cases hxs : x ∈ s <;> [exact Or.inr hxs; exact Or.inl ⟨hx, hxs⟩]
    exact ht_inf.not_finite hfin_t.to_subtype
  obtain ⟨n, ⟨eβ⟩⟩ := Finite.exists_equiv_fin β
  let g : β ↪ (t \ s : Set ℝ) :=
    eβ.toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding (t \ s : Set ℝ)))
  let emb : α ⊕ β → t :=
    Sum.elim (fun a ↦ ⟨f a, hst ⟨a, rfl⟩⟩) (fun b ↦ ⟨(g b : ℝ), (g b).2.1⟩)
  have hemb_inj : Function.Injective emb := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (hf.injective (congrArg Subtype.val h))
    · exact ((g b₂).2.2 ((congrArg (Subtype.val : t → ℝ) h) ▸ ⟨a₁, rfl⟩)).elim
    · exact ((g b₁).2.2 ((congrArg (Subtype.val : t → ℝ) h).symm ▸ ⟨a₂, rfl⟩)).elim
    · exact congrArg Sum.inr (g.injective (Subtype.ext (congrArg (Subtype.val : t → ℝ) h)))
  refine ⟨fun b ↦ (g b : ℝ), ?_⟩
  have hcomp : Sum.elim f (fun b ↦ (g b : ℝ)) = ((↑) : t → ℝ) ∘ emb := funext fun x ↦ by
    cases x <;> rfl
  rw [hcomp]
  exact ht.1.comp emb hemb_inj

private lemma algebraicIndependent_ne_zero {α : Type*} {f : α → ℝ}
    (hf : AlgebraicIndependent ℚ f) (a : α) : f a ≠ 0 := fun h0 ↦
  MvPolynomial.X_ne_zero a (algebraicIndependent_iff.mp hf (MvPolynomial.X a) (by simp [h0]))

private noncomputable def homogenizedRatPoly {σ τ : Type*}
    (num den : τ → MvPolynomial σ ℚ) : τ ⊕ τ → MvPolynomial (σ ⊕ τ) ℚ :=
  Sum.elim
    (fun i ↦ MvPolynomial.X (Sum.inr i) * MvPolynomial.rename Sum.inl (num i))
    (fun i ↦ MvPolynomial.X (Sum.inr i) * MvPolynomial.rename Sum.inl (den i))

private lemma pderiv_rename_inl {σ τ : Type*} (P : MvPolynomial σ ℚ) (j : σ) :
    MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ) P) =
      MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P k hP =>
    simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      hP, map_add]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]

private lemma pderiv_rename_inr {σ τ : Type*} (P : MvPolynomial σ ℚ) (k : τ) :
    MvPolynomial.pderiv (Sum.inr k) (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ) P) = 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P j hP => simp [MvPolynomial.pderiv_X, hP]

private lemma linearIndependent_homogenizedRatPoly_iff {σ τ : Type*} [Finite σ] [Finite τ]
    (num den : τ → MvPolynomial σ ℚ) (x : σ → ℝ) (s : τ → ℝ)
    (hs : ∀ i : τ, s i ≠ 0) (hden : ∀ i : τ, MvPolynomial.aeval x (den i) ≠ 0) :
    LinearIndependent ℝ
        (Matrix.of fun (r : τ ⊕ τ) (c : σ ⊕ τ) ↦
          MvPolynomial.aeval (Sum.elim x s)
            (MvPolynomial.pderiv c (homogenizedRatPoly num den r))).row ↔
      LinearIndependent ℝ (rationalJacobian num den x).row := by
  classical
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  let M : Matrix (τ ⊕ τ) (σ ⊕ τ) ℝ := Matrix.of fun r c ↦
    MvPolynomial.aeval (Sum.elim x s) (MvPolynomial.pderiv c (homogenizedRatPoly num den r))
  change LinearIndependent ℝ M.row ↔ _
  have hcomp_inl : Sum.elim x s ∘ Sum.inl = x := rfl
  have hM_l : ∀ (P : MvPolynomial σ ℚ) (i : τ) (j : σ),
      MvPolynomial.aeval (Sum.elim x s) (MvPolynomial.pderiv (Sum.inl j)
        (MvPolynomial.X (Sum.inr i) * MvPolynomial.rename Sum.inl P)) =
      s i * MvPolynomial.aeval x (MvPolynomial.pderiv j P) := fun P i j ↦ by
    simp [MvPolynomial.pderiv_X, pderiv_rename_inl, MvPolynomial.aeval_rename, hcomp_inl]
  have hM_r : ∀ (P : MvPolynomial σ ℚ) (i k : τ),
      MvPolynomial.aeval (Sum.elim x s) (MvPolynomial.pderiv (Sum.inr k)
        (MvPolynomial.X (Sum.inr i) * MvPolynomial.rename Sum.inl P)) =
      if k = i then MvPolynomial.aeval x P else 0 := fun P i k ↦ by
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, pderiv_rename_inr, mul_zero]
    by_cases hki : k = i
    · subst hki; simp [MvPolynomial.aeval_rename, hcomp_inl]
    · simp [hki]
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hM c hc i₀
    let d : τ ⊕ τ → ℝ := Sum.elim
      (fun i ↦ c i / (s i * MvPolynomial.aeval x (den i)))
      (fun i ↦ -(c i * MvPolynomial.aeval x (num i) / (s i * (MvPolynomial.aeval x (den i)) ^ 2)))
    have hd : ∑ r : τ ⊕ τ, d r • M.row r = 0 := by
      ext col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
        Fintype.sum_sum_type, M, Matrix.of_apply, homogenizedRatPoly, Sum.elim_inl, Sum.elim_inr]
      rcases col with j | k
      · have hcj := congr_fun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
          rationalJacobian_apply] at hcj
        rw [← hcj, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hM_l (num i) i j, hM_l (den i) i j]; dsimp only [d, Sum.elim_inl, Sum.elim_inr]
        have hsi := hs i; have hdi := hden i; field_simp [hsi, hdi]; ring
      · simp_rw [hM_r (num _) _ k, hM_r (den _) _ k, mul_ite, mul_zero]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, d, Sum.elim_inl, Sum.elim_inr]
        have hsk := hs k; have hdk := hden k; field_simp [hsk, hdk]; ring
    exact (div_eq_zero_iff.mp (hM d hd (Sum.inl i₀))).resolve_right
      (mul_ne_zero (hs i₀) (hden i₀))
  · intro hJ d hd r₀
    have hrel : ∀ k : τ, d (Sum.inr k) =
        -(d (Sum.inl k) * MvPolynomial.aeval x (num k) / MvPolynomial.aeval x (den k)) := fun k ↦ by
      have hk := congr_fun hd (Sum.inr k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
        Fintype.sum_sum_type, M, Matrix.of_apply, homogenizedRatPoly, Sum.elim_inl, Sum.elim_inr,
        hM_r _ _ k, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
      have hdk := hden k; field_simp [hdk]; linarith
    let c : τ → ℝ := fun i ↦ d (Sum.inl i) * s i * MvPolynomial.aeval x (den i)
    have hc : ∑ i : τ, c i • (rationalJacobian num den x).row i = 0 := by
      ext j
      have hj := congr_fun hd (Sum.inl j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
        Fintype.sum_sum_type, M, Matrix.of_apply, homogenizedRatPoly, Sum.elim_inl, Sum.elim_inr,
        hM_l _ _ j] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
        rationalJacobian_apply]
      rw [← hj, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrel i]; dsimp only [c]; have hdi := hden i; field_simp [hdi]; ring
    have hdl : ∀ i : τ, d (Sum.inl i) = 0 := fun i ↦
      (mul_eq_zero.mp ((mul_eq_zero.mp (hJ c hc i)).resolve_right (hden i))).resolve_right (hs i)
    rcases r₀ with i | i
    · exact hdl i
    · rw [hrel i, hdl i]; simp

private lemma le_totalDegree_apply {α : Type*} {Q : MvPolynomial α ℚ} {m : α →₀ ℕ}
    (hm : m ∈ Q.support) (i : α) : m i ≤ Q.totalDegree := by
  classical
  calc m i ≤ m.sum (fun _ e ↦ e) := by
        by_cases hmi : i ∈ m.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmi
        · rw [Finsupp.notMem_support_iff.mp hmi]; exact Nat.zero_le _
    _ ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm

private noncomputable def clearDenom {σ τ : Type*} [Fintype τ]
    (num den : τ → MvPolynomial σ ℚ) (Q : MvPolynomial τ ℚ) : MvPolynomial σ ℚ :=
  ∑ m ∈ Q.support,
    MvPolynomial.C (Q.coeff m) * ∏ i : τ, num i ^ m i * den i ^ (Q.totalDegree - m i)

private lemma aeval_clearDenom {σ τ : Type*} [Fintype τ]
    (num den : τ → MvPolynomial σ ℚ) (Q : MvPolynomial τ ℚ) {x : σ → ℝ}
    (hden : ∀ i : τ, MvPolynomial.aeval x (den i) ≠ 0) :
    MvPolynomial.aeval x (clearDenom num den Q) =
      (∏ i : τ, MvPolynomial.aeval x (den i) ^ Q.totalDegree) *
        MvPolynomial.aeval (rationalMap num den x) Q := by
  classical
  dsimp only [clearDenom]
  rw [map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, map_prod, ← mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_pow, rationalMap_apply, div_pow,
    show MvPolynomial.aeval x (den i) ^ Q.totalDegree =
      MvPolynomial.aeval x (den i) ^ m i * MvPolynomial.aeval x (den i) ^ (Q.totalDegree - m i) by
        rw [← pow_add, Nat.add_sub_of_le (le_totalDegree_apply hm i)]]
  field_simp [pow_ne_zero (m i) (hden i)]

private lemma aeval_rationalMap_eq_zero_of_generic {σ τ : Type*} [Finite τ]
    (num den : τ → MvPolynomial σ ℚ) {p : σ → ℝ} (hp : AlgebraicIndependent ℚ p)
    (hden_p : ∀ i : τ, MvPolynomial.aeval p (den i) ≠ 0)
    {Q : MvPolynomial τ ℚ} (hQp : MvPolynomial.aeval (rationalMap num den p) Q = 0)
    {x : σ → ℝ} (hden_x : ∀ i : τ, MvPolynomial.aeval x (den i) ≠ 0) :
    MvPolynomial.aeval (rationalMap num den x) Q = 0 := by
  cases nonempty_fintype τ
  have hcd_zero : clearDenom num den Q = 0 :=
    algebraicIndependent_iff.mp hp _ (by rw [aeval_clearDenom num den Q hden_p, hQp, mul_zero])
  have hcd_x : MvPolynomial.aeval x (clearDenom num den Q) = 0 := by rw [hcd_zero, map_zero]
  rw [aeval_clearDenom num den Q hden_x] at hcd_x
  exact (mul_eq_zero.mp hcd_x).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hden_x i))

/-- Rational Jacobian criterion for algebraic independence over $\mathbb{Q}$: if $p$ is
$\mathbb{Q}$-generic, all denominators are nonzero at $p$, and `rationalJacobian num den p` has
linearly independent rows over $\mathbb{R}$, then the values `rationalMap num den p` are
algebraically independent over $\mathbb{Q}$. -/
theorem algebraicIndependent_rationalMap_of_jacobian_linearIndependent
    {σ τ : Type*} [Finite σ] [Finite τ]
    (num den : τ → MvPolynomial σ ℚ) {p : σ → ℝ}
    (hp : AlgebraicIndependent ℚ p)
    (hden : ∀ i : τ, MvPolynomial.aeval p (den i) ≠ 0)
    (hJ : LinearIndependent ℝ (rationalJacobian num den p).row) :
    AlgebraicIndependent ℚ (rationalMap num den p) := by
  classical
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  obtain ⟨t, hpt⟩ := exists_algebraicIndependent_sum_elim (β := τ) hp
  have ht_ne : ∀ i : τ, t i ≠ 0 := fun i ↦ algebraicIndependent_ne_zero hpt (Sum.inr i)
  have hJ_hom := (linearIndependent_homogenizedRatPoly_iff num den p t ht_ne hden).mpr hJ
  have hind_hom := algebraicIndependent_aeval_of_jacobian_linearIndependent
    (homogenizedRatPoly num den) hpt hJ_hom
  rw [algebraicIndependent_iff]
  intro Q hQ
  let D : ℕ := Q.totalDegree
  let homExp : (τ →₀ ℕ) → (τ ⊕ τ →₀ ℕ) := fun m ↦
    m.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm fun i ↦ D - m i).mapDomain Sum.inr
  have hhom_inl : ∀ (m : τ →₀ ℕ) (i : τ), homExp m (Sum.inl i) = m i := fun m i ↦ by
    simp only [homExp, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    have h0 : (Finsupp.equivFunOnFinite.symm fun k ↦ D - m k).mapDomain Sum.inr
        (Sum.inl i) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨k, hk⟩; cases hk
    rw [h0, add_zero]
  have hhom_inr : ∀ (m : τ →₀ ℕ) (i : τ), homExp m (Sum.inr i) = D - m i := fun m i ↦ by
    simp only [homExp, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
    have h0 : m.mapDomain Sum.inl (Sum.inr i) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨k, hk⟩; cases hk
    rw [h0, zero_add]; rfl
  have hhom_inj : Function.Injective homExp := fun m₁ m₂ h ↦ by
    ext i; rw [← hhom_inl m₁ i, ← hhom_inl m₂ i, h]
  let Qhom : MvPolynomial (τ ⊕ τ) ℚ :=
    ∑ m ∈ Q.support, MvPolynomial.monomial (homExp m) (Q.coeff m)
  let y : τ ⊕ τ → ℝ := fun r ↦ MvPolynomial.aeval (Sum.elim p t) (homogenizedRatPoly num den r)
  have hQhom_eval : MvPolynomial.aeval y Qhom = 0 := by
    have hcomp_inl : Sum.elim p t ∘ Sum.inl = p := rfl
    have hy_inl : ∀ i : τ, y (Sum.inl i) = t i * MvPolynomial.aeval p (num i) := fun i ↦ by
      simp [y, homogenizedRatPoly, MvPolynomial.aeval_rename, hcomp_inl]
    have hy_inr : ∀ i : τ, y (Sum.inr i) = t i * MvPolynomial.aeval p (den i) := fun i ↦ by
      simp [y, homogenizedRatPoly, MvPolynomial.aeval_rename, hcomp_inl]
    have hprod_eq : MvPolynomial.aeval y Qhom =
        (∏ i : τ, y (Sum.inr i) ^ D) * MvPolynomial.aeval (rationalMap num den p) Q := by
      dsimp only [Qhom]
      rw [map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [MvPolynomial.aeval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← mul_left_comm,
        ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hhom_inl, hhom_inr, hy_inl i, hy_inr i, rationalMap_apply, div_pow,
        show (t i * MvPolynomial.aeval p (den i)) ^ D =
          (t i * MvPolynomial.aeval p (den i)) ^ m i *
            (t i * MvPolynomial.aeval p (den i)) ^ (D - m i) by
              rw [← pow_add, Nat.add_sub_of_le (le_totalDegree_apply hm i)]]
      field_simp [pow_ne_zero (m i) (hden i)]
      simp only [mul_pow]; ring
    rw [hprod_eq, hQ, mul_zero]
  have hQhom0 : Qhom = 0 := algebraicIndependent_iff.mp hind_hom Qhom hQhom_eval
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hm : m ∈ Q.support
  · have hc := congrArg (fun R : MvPolynomial (τ ⊕ τ) ℚ ↦ R.coeff (homExp m)) hQhom0
    simp only [Qhom, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [Finset.sum_eq_single m] at hc
    · simpa using hc
    · intro m' _ hne; simp [show homExp m' ≠ homExp m from fun h ↦ hne (hhom_inj h)]
    · intro hnot; exact (hnot hm).elim
  · exact MvPolynomial.notMem_support_iff.mp hm

/-- **Rational Generic Regular Value Theorem**: if $p$ is $\mathbb{Q}$-generic, all denominators
are nonzero at $p$ and $q$, `rationalJacobian num den p` has linearly independent rows over
$\mathbb{R}$, and `rationalMap num den q = rationalMap num den p`, then `rationalJacobian num den q`
also has linearly independent rows over $\mathbb{R}$. -/
theorem generic_rationalJacobian_linearIndependent_rows
    {σ τ : Type*} [Finite σ] [Finite τ]
    (num den : τ → MvPolynomial σ ℚ) {p q : σ → ℝ}
    (hp : AlgebraicIndependent ℚ p)
    (hden_p : ∀ i : τ, MvPolynomial.aeval p (den i) ≠ 0)
    (hden_q : ∀ i : τ, MvPolynomial.aeval q (den i) ≠ 0)
    (hJ : LinearIndependent ℝ (rationalJacobian num den p).row)
    (hEq : rationalMap num den q = rationalMap num den p) :
    LinearIndependent ℝ (rationalJacobian num den q).row := by
  classical
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  obtain ⟨t, hpt⟩ := exists_algebraicIndependent_sum_elim (β := τ) hp
  have ht_ne : ∀ i : τ, t i ≠ 0 := fun i ↦ algebraicIndependent_ne_zero hpt (Sum.inr i)
  let s : τ → ℝ := fun i ↦ t i * (MvPolynomial.aeval p (den i) / MvPolynomial.aeval q (den i))
  have hs_ne : ∀ i : τ, s i ≠ 0 := fun i ↦
    mul_ne_zero (ht_ne i) (div_ne_zero (hden_p i) (hden_q i))
  have hJ_p := (linearIndependent_homogenizedRatPoly_iff num den p t ht_ne hden_p).mpr hJ
  have hF_eq : ∀ r : τ ⊕ τ,
      MvPolynomial.aeval (Sum.elim q s) (homogenizedRatPoly num den r) =
        MvPolynomial.aeval (Sum.elim p t) (homogenizedRatPoly num den r) := by
    have hq_inl : Sum.elim q s ∘ Sum.inl = q := rfl
    have hp_inl : Sum.elim p t ∘ Sum.inl = p := rfl
    rintro (i | i)
    · simp only [homogenizedRatPoly, Sum.elim_inl, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_rename, hq_inl, hp_inl, Sum.elim_inr]
      have hqi := congr_fun hEq i
      simp only [rationalMap_apply] at hqi
      have hcross : MvPolynomial.aeval q (num i) * MvPolynomial.aeval p (den i) =
          MvPolynomial.aeval p (num i) * MvPolynomial.aeval q (den i) := by
        rwa [div_eq_div_iff (hden_q i) (hden_p i)] at hqi
      dsimp only [s]; field_simp [hden_q i]; linarith [congrArg (t i * ·) hcross]
    · simp only [homogenizedRatPoly, Sum.elim_inr, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_rename, hq_inl, hp_inl]
      dsimp only [s]; rw [mul_assoc, div_mul_cancel₀ _ (hden_q i)]
  have hJ_q := generic_jacobian_linearIndependent_rows (homogenizedRatPoly num den) hpt hJ_p hF_eq
  exact (linearIndependent_homogenizedRatPoly_iff num den q s hs_ne hden_q).mp hJ_q

end RationalGenericRank

section LocalDiffeomorphismHelpers

private lemma aeval_coe_intermediateField {α : Type*} {K : IntermediateField ℚ ℝ}
    (f : α → K) (R : MvPolynomial α ℚ) :
    ((MvPolynomial.aeval f R : K) : ℝ) = MvPolynomial.aeval (fun a ↦ (f a : ℝ)) R := by
  induction R using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.aeval_C]; rfl
  | add P₁ P₂ h₁ h₂ => simp only [map_add, IntermediateField.coe_add, h₁, h₂]
  | mul_X P j hP => simp only [map_mul, MvPolynomial.aeval_X, IntermediateField.coe_mul, hP]

private lemma exists_poly_relation_of_card_eq {σ α : Type*} [Fintype σ] [Fintype α]
    (hcard : Fintype.card σ = Fintype.card α)
    (numH denH : α → MvPolynomial σ ℚ) (numk denk : MvPolynomial σ ℚ) {p : σ → ℝ}
    (hp : AlgebraicIndependent ℚ p)
    (hH_indep : AlgebraicIndependent ℚ (rationalMap numH denH p)) :
    ∃ P : Polynomial (MvPolynomial α ℚ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval (rationalMap numH denH p)).toRingHom
        (MvPolynomial.aeval p numk / MvPolynomial.aeval p denk) = 0 := by
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range p)
  have hmem_poly : ∀ R : MvPolynomial σ ℚ, MvPolynomial.aeval p R ∈ K := fun R ↦
    IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range p)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨R, rfl⟩)
  let yK : α → K := fun a ↦
    ⟨rationalMap numH denH p a, K.div_mem (hmem_poly (numH a)) (hmem_poly (denH a))⟩
  let zK : K := ⟨MvPolynomial.aeval p numk / MvPolynomial.aeval p denk,
    K.div_mem (hmem_poly numk) (hmem_poly denk)⟩
  let pK : σ → K := fun j ↦ ⟨p j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hpK_indep : AlgebraicIndependent ℚ pK := algebraicIndependent_iff.mpr fun R hR ↦
    algebraicIndependent_iff.mp hp R (by rw [← aeval_coe_intermediateField pK R, hR]; rfl)
  have hyK_indep : AlgebraicIndependent ℚ yK := algebraicIndependent_iff.mpr fun R hR ↦
    algebraicIndependent_iff.mp hH_indep R (by rw [← aeval_coe_intermediateField yK R, hR]; rfl)
  have hK_alg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range pK)) K := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨q, hq⟩ := hp.aevalEquivField.surjective x
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℚ) q
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    let aK : Algebra.adjoin ℚ (Set.range pK) :=
      ⟨MvPolynomial.aeval pK a, by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩⟩
    let bK : Algebra.adjoin ℚ (Set.range pK) :=
      ⟨MvPolynomial.aeval pK b, by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨b, rfl⟩⟩
    have hbK_ne : bK ≠ 0 := fun h0 ↦ hb_ne (algebraicIndependent_iff.mp hp b (by
      rw [← aeval_coe_intermediateField pK b]
      exact congrArg (fun u : Algebra.adjoin ℚ (Set.range pK) ↦ (u.1 : ℝ)) h0))
    refine ⟨Polynomial.C bK * Polynomial.X - Polynomial.C aK, fun h0 ↦ hbK_ne (by
      simpa using congrArg (fun f : Polynomial (Algebra.adjoin ℚ (Set.range pK)) ↦ f.coeff 1) h0),
      Subtype.ext ?_⟩
    have hx_eq : (x : ℝ) = MvPolynomial.aeval p a / MvPolynomial.aeval p b := by
      rw [← hq, ← hab, map_div₀, IntermediateField.coe_div,
        hp.aevalEquivField_algebraMap_apply_coe, hp.aevalEquivField_algebraMap_apply_coe]
    have hbp : MvPolynomial.aeval p b ≠ 0 := fun h0 ↦ hb_ne (algebraicIndependent_iff.mp hp b h0)
    have hbx : (bK.1 : ℝ) * (x : ℝ) = (aK.1 : ℝ) := by
      change ((MvPolynomial.aeval pK b : K) : ℝ) * (x : ℝ) = ((MvPolynomial.aeval pK a : K) : ℝ)
      rw [aeval_coe_intermediateField, aeval_coe_intermediateField, hx_eq, mul_div_cancel₀ _ hbp]
    simp [Polynomial.aeval_def, hbx]
  have hpK_tb : IsTranscendenceBasis ℚ pK :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hpK_indep, hK_alg⟩
  have htrdeg_eq : Algebra.trdeg ℚ K = (Fintype.card σ : Cardinal) := by
    have h1 := hpK_tb.lift_cardinalMk_eq_trdeg.symm
    rw [Cardinal.mk_fintype, Cardinal.lift_natCast] at h1
    exact Cardinal.lift_inj.mp (h1.trans (Cardinal.lift_natCast (Fintype.card σ)).symm)
  have htrdeg : Cardinal.lift (Algebra.trdeg ℚ K) ≤ Cardinal.lift (Cardinal.mk α) := by
    rw [htrdeg_eq, hcard, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast]
  have hyK_tb : IsTranscendenceBasis ℚ yK :=
    hyK_indep.isTranscendenceBasis_of_lift_trdeg_le_of_finite htrdeg
  have _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range yK)) K := hyK_tb.isAlgebraic
  obtain ⟨P₁, hP₁_ne, hP₁_eval⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin ℚ (Set.range yK)) zK
  let e := hyK_indep.aevalEquiv
  let P : Polynomial (MvPolynomial α ℚ) := P₁.map e.symm.toRingHom
  refine ⟨P, fun h0 ↦ hP₁_ne ?_, ?_⟩
  · have hmap : P.map e.toRingHom = P₁ := by
      dsimp only [P]
      rw [Polynomial.map_map,
        show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from RingHom.ext e.apply_symm_apply,
        Polynomial.map_id]
    rw [← hmap, h0, Polynomial.map_zero]
  · have hval : ((Polynomial.aeval zK P₁ : K) : ℝ) = 0 := by rw [hP₁_eval]; rfl
    rw [← hval, Polynomial.eval₂_map]
    have hhom : (MvPolynomial.aeval (rationalMap numH denH p)).toRingHom.comp e.symm.toRingHom =
        K.val.toRingHom.comp (Algebra.adjoin ℚ (Set.range yK)).val.toRingHom := by
      apply RingHom.ext
      intro u
      change MvPolynomial.aeval (fun a ↦ (yK a : ℝ)) (e.symm u) = (u.1 : ℝ)
      rw [← aeval_coe_intermediateField yK (e.symm u)]
      exact congrArg (fun v : Algebra.adjoin ℚ (Set.range yK) ↦ (v.1 : ℝ)) (e.apply_symm_apply u)
    rw [hhom]
    exact (Polynomial.hom_eval₂ P₁ (Algebra.adjoin ℚ (Set.range yK)).val.toRingHom
      K.val.toRingHom zK).symm

private noncomputable def combinedMinorEquiv {σ I S : Type*} [Fintype σ] [Fintype I] [Fintype S]
    [DecidableEq σ] [DecidableEq I] (A : Matrix I σ ℝ) (c : I ↪ σ)
    (hc : (A.submatrix id c).det ≠ 0) (e : S ≃ {j : σ // j ∉ Finset.univ.image c}) :
    (σ → ℝ) ≃L[ℝ] (I ⊕ S → ℝ) := by
  classical
  let L : (σ → ℝ) →ₗ[ℝ] (I ⊕ S → ℝ) :=
    { toFun := fun v ↦ Sum.elim (fun i ↦ (A *ᵥ v) i) (fun s ↦ v (e s).1)
      map_add' := fun v₁ v₂ ↦ by ext (i | s) <;> simp [Matrix.mulVec_add]
      map_smul' := fun r v ↦ by ext (i | s) <;> simp [Matrix.mulVec_smul] }
  have hcard_img : (Finset.univ.image c).card = Fintype.card I := by
    rw [Finset.card_image_of_injective _ c.injective, Finset.card_univ]
  have hcard_le : Fintype.card I ≤ Fintype.card σ := Fintype.card_le_of_injective c c.injective
  have hcard_eq : Fintype.card σ = Fintype.card (I ⊕ S) := by
    rw [Fintype.card_sum, Fintype.card_congr e, Fintype.card_subtype_compl,
      Fintype.card_coe, hcard_img]
    omega
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hout : ∀ j : σ, j ∉ Finset.univ.image c → v j = 0 := fun j hj ↦ by
      simpa [L] using congr_fun hv (Sum.inr (e.symm ⟨j, hj⟩))
    have hsub : (A.submatrix id c) *ᵥ (v ∘ c) = 0 := by
      ext i
      have h := congr_fun hv (Sum.inl i)
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.zero_apply, Matrix.mulVec,
        dotProduct] at h ⊢
      rw [← h, ← Finset.sum_subset (f := fun j ↦ A i j * v j)
        (Finset.subset_univ (Finset.univ.image c)) (fun j _ hj ↦ by rw [hout j hj, mul_zero]),
        Finset.sum_image (fun _ _ _ _ h' ↦ c.injective h')]
      rfl
    have hvc : v ∘ c = 0 := by
      have h1 := congrArg ((A.submatrix id c)⁻¹ *ᵥ ·) hsub
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    ext j
    by_cases hj : j ∈ Finset.univ.image c
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj; exact congr_fun hvc i
    · exact hout j hj
  have hfin : Module.finrank ℝ (σ → ℝ) = Module.finrank ℝ (I ⊕ S → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcard_eq]
  let leq : (σ → ℝ) ≃ₗ[ℝ] (I ⊕ S → ℝ) :=
    LinearEquiv.ofBijective L
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  exact leq.toContinuousLinearEquivOfContinuous leq.toLinearMap.continuous_of_finiteDimensional

private lemma eval₂_optionEquivLeft {α : Type*} (y : α → ℝ) (z : ℝ)
    (Q : MvPolynomial (Option α) ℚ) :
    (MvPolynomial.optionEquivLeft ℚ α Q).eval₂ (MvPolynomial.aeval y).toRingHom z =
      MvPolynomial.aeval (Option.rec z y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C, Polynomial.eval₂_C]
  | add P₁ P₂ h₁ h₂ => rw [map_add, Polynomial.eval₂_add, h₁, h₂, map_add]
  | mul_X P x hP =>
    cases x with
    | none =>
      rw [map_mul, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        hP, map_mul, MvPolynomial.aeval_X]
    | some i =>
      rw [map_mul, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        hP, map_mul, MvPolynomial.aeval_X]
      simp

private lemma coeff_optionEquivLeft_pderiv_some {α : Type*} (a : α)
    (Q : MvPolynomial (Option α) ℚ) (m : ℕ) :
    ((MvPolynomial.optionEquivLeft ℚ α) (MvPolynomial.pderiv (some a) Q)).coeff m =
      MvPolynomial.pderiv a (((MvPolynomial.optionEquivLeft ℚ α) Q).coeff m) := by
  classical
  induction Q using MvPolynomial.induction_on generalizing m with
  | C r =>
    simp only [MvPolynomial.pderiv_C, map_zero, Polynomial.coeff_zero,
      MvPolynomial.optionEquivLeft_C, Polynomial.coeff_C]
    split_ifs <;> simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P x hP =>
    cases x with
    | none =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        reduceCtorEq, ↓reduceIte, mul_zero, add_zero, map_mul,
        MvPolynomial.optionEquivLeft_X_none]
      cases m with
      | zero => simp
      | succ m => simpa [Polynomial.coeff_mul_X] using hP m
    | some b =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        Option.some.injEq, map_add, map_mul, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.coeff_add, Polynomial.coeff_mul_C]
      by_cases hab : a = b
      · subst hab; simp [hP m, mul_comm]
      · have hba : b ≠ a := Ne.symm hab
        simp [hba, hP m]

private noncomputable def polyCoeffPDeriv {α : Type*} (a : α)
    (P : Polynomial (MvPolynomial α ℚ)) : Polynomial (MvPolynomial α ℚ) :=
  ∑ m ∈ P.support, Polynomial.monomial m (MvPolynomial.pderiv a (P.coeff m))

private lemma coeff_polyCoeffPDeriv {α : Type*} (a : α)
    (P : Polynomial (MvPolynomial α ℚ)) (m : ℕ) :
    (polyCoeffPDeriv a P).coeff m = MvPolynomial.pderiv a (P.coeff m) := by
  classical
  change (Polynomial.lcoeff (MvPolynomial α ℚ) m) (polyCoeffPDeriv a P) = _
  rw [polyCoeffPDeriv, map_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [Polynomial.coeff_monomial, hk]
    · intro h; exact (h hm).elim
  · rw [Polynomial.notMem_support_iff.mp hm, map_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
      simp [Polynomial.coeff_monomial, hkm]

private lemma optionEquivLeft_pderiv_some_eq {α : Type*} (a : α)
    (Q : MvPolynomial (Option α) ℚ) :
    MvPolynomial.optionEquivLeft ℚ α (MvPolynomial.pderiv (some a) Q) =
      polyCoeffPDeriv a (MvPolynomial.optionEquivLeft ℚ α Q) := by
  ext m; rw [coeff_polyCoeffPDeriv, coeff_optionEquivLeft_pderiv_some]

private lemma eliminate_extra_vars_of_proportional_pderiv {I Sp : Type*} [Finite I] [Finite Sp]
    (P : Polynomial (MvPolynomial (I ⊕ Sp) ℚ)) (yI : I → ℝ) (wp : Sp → ℝ) (z : ℝ)
    (hP_eval : P.eval₂ (MvPolynomial.aeval (Sum.elim yI wp)).toRingHom z = 0)
    (had_ne : MvPolynomial.aeval (Sum.elim yI wp) P.leadingCoeff ≠ 0)
    (hrel : ∀ (j : Sp) (m : ℕ),
      P.leadingCoeff * MvPolynomial.pderiv (Sum.inr j) (P.coeff m) =
        MvPolynomial.pderiv (Sum.inr j) P.leadingCoeff * P.coeff m) :
    ∃ Pred : Polynomial (MvPolynomial I ℚ), Pred ≠ 0 ∧
      Pred.eval₂ (MvPolynomial.aeval yI).toRingHom z = 0 := by
  cases nonempty_fintype I
  cases nonempty_fintype Sp
  let ad : MvPolynomial (I ⊕ Sp) ℚ := P.leadingCoeff
  have hopen_ad : IsOpen {w : Sp → ℝ | MvPolynomial.aeval (Sum.elim yI w) ad ≠ 0} :=
    isOpen_ne.preimage ((contDiff_aeval_mvPolynomial ad).continuous.comp
      (continuous_pi fun | Sum.inl _ => continuous_const | Sum.inr j => continuous_apply j))
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hopen_ad wp had_ne
  have hrat_pt : ∀ j : Sp, ∃ q : ℚ, |((q : ℚ) : ℝ) - wp j| < ε := fun j ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show wp j - ε < wp j + ε by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose w₀ hw₀ using hrat_pt
  let w₀R : Sp → ℝ := fun j ↦ (w₀ j : ℝ)
  have hw₀_ball : w₀R ∈ Metric.ball wp ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    exact fun j ↦ by simpa [Real.dist_eq, w₀R] using hw₀ j
  have had_w₀_ne : MvPolynomial.aeval (Sum.elim yI w₀R) ad ≠ 0 := hball_sub hw₀_ball
  have hratio_eq : ∀ m : ℕ,
      MvPolynomial.aeval (Sum.elim yI w₀R) (P.coeff m) / MvPolynomial.aeval (Sum.elim yI w₀R) ad =
        MvPolynomial.aeval (Sum.elim yI wp) (P.coeff m) /
          MvPolynomial.aeval (Sum.elim yI wp) ad := fun m ↦ by
    let ψ : (Sp → ℝ) → ℝ := fun w ↦
      MvPolynomial.aeval (Sum.elim yI w) (P.coeff m) / MvPolynomial.aeval (Sum.elim yI w) ad
    let inj : (Sp → ℝ) → (I ⊕ Sp → ℝ) := fun w ↦ Sum.elim yI w
    let injLin : (Sp → ℝ) →L[ℝ] (I ⊕ Sp → ℝ) := ContinuousLinearMap.pi fun a ↦ match a with
      | Sum.inl _ => 0
      | Sum.inr j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sp ↦ ℝ) j
    have hinj : ∀ w : Sp → ℝ, HasStrictFDerivAt inj injLin w := fun w ↦
      hasStrictFDerivAt_pi.mpr fun a ↦ by
        rcases a with i | j
        · exact hasStrictFDerivAt_const (yI i) w
        · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sp ↦ ℝ) j).hasStrictFDerivAt
    have hψ_fderiv : ∀ w ∈ Metric.ball wp ε, HasFDerivAt ψ 0 w := fun w hw ↦ by
      have h1 := (hasStrictFDerivAt_aeval_mvPolynomial (P.coeff m) (inj w)).comp w (hinj w)
      have h2 := (hasStrictFDerivAt_aeval_mvPolynomial ad (inj w)).comp w (hinj w)
      have hdiv := (hasStrictFDerivAt_div_real h1 h2 (hball_sub hw)).hasFDerivAt
      convert hdiv using 1
      ext u
      have hsum_eval : ∀ (R : MvPolynomial (I ⊕ Sp) ℚ),
          (∑ a : I ⊕ Sp, (MvPolynomial.aeval (inj w) (MvPolynomial.pderiv a R) : ℝ) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ⊕ Sp ↦ ℝ) a) (injLin u) =
            ∑ j : Sp, MvPolynomial.aeval (Sum.elim yI w) (MvPolynomial.pderiv (Sum.inr j) R) *
              u j := fun R ↦ by
        rw [FunLike.coe_sum, Finset.sum_apply, Fintype.sum_sum_type]
        simp [injLin, inj]
      simp only [zero_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, hsum_eval, inj]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, eq_comm, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hrel_eval := congrArg (MvPolynomial.aeval (Sum.elim yI w)) (hrel j m)
      simp only [map_mul] at hrel_eval
      linear_combination u j * hrel_eval
    exact (convex_ball wp ε).is_const_of_fderivWithin_eq_zero
      (fun w hw ↦ (hψ_fderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hψ_fderiv w hw).fderiv])
      hw₀_ball (Metric.mem_ball_self hε_pos)
  let evalW₀ : MvPolynomial (I ⊕ Sp) ℚ →ₐ[ℚ] MvPolynomial I ℚ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j : Sp ↦ MvPolynomial.C (w₀ j)))
  have hhom : (MvPolynomial.aeval yI).toRingHom.comp evalW₀.toRingHom =
      (MvPolynomial.aeval (Sum.elim yI w₀R)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalW₀]
    · rintro (i | j) <;> simp [evalW₀, w₀R]
  let Pred : Polynomial (MvPolynomial I ℚ) := P.map evalW₀.toRingHom
  refine ⟨Pred, fun h0 ↦ had_w₀_ne ?_, ?_⟩
  · have hc_d := congrArg (fun F : Polynomial (MvPolynomial I ℚ) ↦ F.coeff P.natDegree) h0
    simp only [Pred, Polynomial.coeff_map, Polynomial.coeff_zero] at hc_d
    have hcomp : ((MvPolynomial.aeval yI).toRingHom.comp evalW₀.toRingHom) ad = 0 := by
      rw [RingHom.comp_apply]
      change MvPolynomial.aeval yI (evalW₀.toRingHom (P.coeff P.natDegree)) = 0
      rw [hc_d, map_zero]
    rwa [hhom] at hcomp
  · rw [Polynomial.eval₂_map, hhom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have hP_sum : ∑ m ∈ P.support,
        MvPolynomial.aeval (Sum.elim yI wp) (P.coeff m) * z ^ m = 0 := by
      simpa [Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hP_eval
    have hscale : ∑ m ∈ P.support,
        MvPolynomial.aeval (Sum.elim yI w₀R) (P.coeff m) * z ^ m =
        (MvPolynomial.aeval (Sum.elim yI w₀R) ad / MvPolynomial.aeval (Sum.elim yI wp) ad) *
          ∑ m ∈ P.support, MvPolynomial.aeval (Sum.elim yI wp) (P.coeff m) * z ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h2 := congrArg (MvPolynomial.aeval (Sum.elim yI w₀R) ad * ·) (hratio_eq m)
      rw [mul_div_cancel₀ _ had_w₀_ne] at h2
      rw [h2]; ring
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
      hscale.trans (by rw [hP_sum, mul_zero])

private lemma exists_poly_relation_of_row_mem_span {σ τ : Type*} [Finite σ]
    [DecidableEq τ] (num den : τ → MvPolynomial σ ℚ) {p : σ → ℝ} (hp : AlgebraicIndependent ℚ p)
    (hden : ∀ i : τ, MvPolynomial.aeval p (den i) ≠ 0)
    (I : Finset τ) (c : I ↪ σ)
    (hc : ((rationalJacobian (fun i : I ↦ num i.1) (fun i : I ↦ den i.1) p).submatrix id c).det ≠ 0)
    (k : τ)
    (hspan : (rationalJacobian num den p).row k ∈
      Submodule.span ℝ (Set.range fun i : I ↦ (rationalJacobian num den p).row i.1)) :
    ∃ P : Polynomial (MvPolynomial I ℚ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval (fun i : I ↦ rationalMap num den p i.1)).toRingHom
        (rationalMap num den p k) = 0 := by
  classical
  cases nonempty_fintype σ
  let Sp := {j : σ // j ∉ Finset.univ.image c}
  let numH : I ⊕ Sp → MvPolynomial σ ℚ :=
    Sum.elim (fun i : I ↦ num i.1) (fun j : Sp ↦ MvPolynomial.X j.1)
  let denH : I ⊕ Sp → MvPolynomial σ ℚ := Sum.elim (fun i : I ↦ den i.1) (fun _ : Sp ↦ 1)
  have hdenH : ∀ a : I ⊕ Sp, MvPolynomial.aeval p (denH a) ≠ 0 := fun
    | Sum.inl i => hden i.1
    | Sum.inr _ => by simp [denH]
  let Jp_I : Matrix I σ ℝ := rationalJacobian (fun i : I ↦ num i.1) (fun i : I ↦ den i.1) p
  let Lp : (σ → ℝ) ≃L[ℝ] (I ⊕ Sp → ℝ) := combinedMinorEquiv Jp_I c hc (Equiv.refl Sp)
  have hJH_apply : ∀ v : σ → ℝ, (rationalJacobian numH denH p) *ᵥ v = Lp v := fun v ↦ by
    ext (i | j)
    · rfl
    · simp only [Matrix.mulVec, dotProduct, rationalJacobian_apply, numH, denH, Sum.elim_inr,
        map_one, one_pow, div_one, one_mul, MvPolynomial.pderiv_X, Derivation.map_one_eq_zero,
        map_zero, mul_zero, sub_zero]
      change ∑ x : σ, MvPolynomial.aeval p
          (Pi.single (M := fun _ : σ ↦ MvPolynomial σ ℚ) x 1 j.1) * v x = v j.1
      rw [Finset.sum_eq_single j.1]
      · simp
      · intro x _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ j.1)).elim
  have hJH_li : LinearIndependent ℝ (rationalJacobian numH denH p).row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha x₀
    let v : σ → ℝ := Lp.symm (Pi.single x₀ 1)
    have hdot : a ⬝ᵥ (rationalJacobian numH denH p *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec]
      have h0 : a ᵥ* rationalJacobian numH denH p = 0 := funext fun j ↦ by
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.row_apply] using congr_fun ha j
      rw [h0, zero_dotProduct]
    rw [hJH_apply v] at hdot
    simpa [v, dotProduct, Pi.single_apply] using hdot
  have hH_indep : AlgebraicIndependent ℚ (rationalMap numH denH p) :=
    algebraicIndependent_rationalMap_of_jacobian_linearIndependent numH denH hp hdenH hJH_li
  have hcard_eq : Fintype.card σ = Fintype.card (I ⊕ Sp) := by
    have hcard_img : (Finset.univ.image c).card = I.card := by
      rw [Finset.card_image_of_injective _ c.injective, Finset.card_univ, Fintype.card_coe]
    have hcard_le : I.card ≤ Fintype.card σ := by
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective c c.injective
    simp only [Fintype.card_sum, Sp, Fintype.card_subtype_compl, Fintype.card_coe, hcard_img]
    omega
  obtain ⟨P₀, hP₀_ne, hP₀_eval⟩ :=
    exists_poly_relation_of_card_eq hcard_eq numH denH (num k) (den k) hp hH_indep
  let S : ℕ → Prop := fun d ↦
    ∃ P : Polynomial (MvPolynomial (I ⊕ Sp) ℚ),
      P ≠ 0 ∧ P.natDegree = d ∧
      P.eval₂ (MvPolynomial.aeval (rationalMap numH denH p)).toRingHom
        (rationalMap num den p k) = 0
  have hS : ∃ d, S d := ⟨P₀.natDegree, P₀, hP₀_ne, rfl, hP₀_eval⟩
  let dmin := Nat.find hS
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hS
  let num' : Option (I ⊕ Sp) → MvPolynomial σ ℚ := Option.rec (num k) numH
  let den' : Option (I ⊕ Sp) → MvPolynomial σ ℚ := Option.rec (den k) denH
  have hden' : ∀ a : Option (I ⊕ Sp), MvPolynomial.aeval p (den' a) ≠ 0 := fun
    | none => hden k
    | some a => hdenH a
  have hrat_rec : rationalMap num' den' p =
      Option.rec (rationalMap num den p k) (rationalMap numH denH p) := by ext (_ | a) <;> rfl
  let Q : MvPolynomial (Option (I ⊕ Sp)) ℚ := (MvPolynomial.optionEquivLeft ℚ (I ⊕ Sp)).symm P
  have hQ_eval : MvPolynomial.aeval (rationalMap num' den' p) Q = 0 := by
    rw [hrat_rec, ← eval₂_optionEquivLeft]; simpa [Q] using hP_eval
  have hpd_eval : ∀ j : Sp,
      (polyCoeffPDeriv (Sum.inr j) P).eval₂
        (MvPolynomial.aeval (rationalMap numH denH p)).toRingHom
        (rationalMap num den p k) = 0 := fun j ↦ by
    have hev_zero : (fun x ↦ MvPolynomial.aeval (rationalMap num' den' x) Q) =ᶠ[𝓝 p]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_forall_aeval_ne_zero den').mem_nhds hden') fun x hx ↦
        aeval_rationalMap_eq_zero_of_generic num' den' hp hden' hQ_eval hx
    have hcomp := (hasStrictFDerivAt_aeval_mvPolynomial Q (rationalMap num' den' p)).comp p
      (hasStrictFDerivAt_rationalMap num' den' hden')
    have hderiv_eq := hcomp.hasFDerivAt.unique
      ((hasStrictFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev_zero.symm).hasFDerivAt
    let v : σ → ℝ := Lp.symm (Pi.single (Sum.inr j) 1)
    have hval := congrArg (fun f : (σ → ℝ) →L[ℝ] ℝ ↦ f v) hderiv_eq
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply] at hval
    have hv_H : rationalJacobian numH denH p *ᵥ v = Pi.single (Sum.inr j) 1 := by
      rw [hJH_apply v]; simp [v]
    have hv_k : (rationalJacobian num den p).row k ⬝ᵥ v = 0 := by
      rw [Submodule.mem_span_range_iff_exists_fun] at hspan
      obtain ⟨lam, hlam⟩ := hspan
      rw [← hlam]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congr_fun hv_H (Sum.inl i)
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, reduceCtorEq, ↓reduceIte] at hi
      have hterm : ∑ x : σ, lam i * (rationalJacobian num den p).row i.1 x * v x =
          lam i * ∑ x : σ, rationalJacobian numH denH p (Sum.inl i) x * v x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        change lam i * rationalJacobian numH denH p (Sum.inl i) x * v x = _
        ring
      rw [hterm, hi, mul_zero]
    have hv_entry : ∀ a : Option (I ⊕ Sp),
        (rationalJacobian num' den' p *ᵥ v) a = if a = some (Sum.inr j) then 1 else 0 := by
      rintro (_ | a)
      · exact hv_k
      · change (rationalJacobian numH denH p *ᵥ v) a = _
        rw [hv_H]
        by_cases hja : a = Sum.inr j
        · subst hja; simp
        · simp [hja]
    simp_rw [hv_entry, mul_ite, mul_one, mul_zero] at hval
    rw [Finset.sum_ite_eq'] at hval
    simp only [Finset.mem_univ, ↓reduceIte] at hval
    have hP_eq : MvPolynomial.optionEquivLeft ℚ (I ⊕ Sp) Q = P :=
      (MvPolynomial.optionEquivLeft ℚ (I ⊕ Sp)).apply_symm_apply P
    rw [← hP_eq, ← optionEquivLeft_pderiv_some_eq, eval₂_optionEquivLeft, ← hrat_rec]
    exact hval
  have hrel : ∀ (j : Sp) (m : ℕ),
      P.leadingCoeff * MvPolynomial.pderiv (Sum.inr j) (P.coeff m) =
        MvPolynomial.pderiv (Sum.inr j) P.leadingCoeff * P.coeff m := fun j m ↦ by
    let R : Polynomial (MvPolynomial (I ⊕ Sp) ℚ) :=
      Polynomial.C P.leadingCoeff * polyCoeffPDeriv (Sum.inr j) P -
        Polynomial.C (MvPolynomial.pderiv (Sum.inr j) P.leadingCoeff) * P
    have hR_eval : R.eval₂ (MvPolynomial.aeval (rationalMap numH denH p)).toRingHom
        (rationalMap num den p k) = 0 := by
      dsimp only [R]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hpd_eval j, hP_eval,
        mul_zero, mul_zero, sub_self]
    have hR_zero : R = 0 := by
      by_contra hR_ne
      have hR_lt : R.natDegree < dmin := by
        dsimp only [dmin]; rw [← hP_deg]
        by_contra hnot
        have hle : P.natDegree ≤ R.natDegree := by omega
        have hlead0 : R.coeff R.natDegree = 0 := by
          simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_polyCoeffPDeriv]
          rcases eq_or_lt_of_le hle with h | hgt
          · rw [← h]; dsimp only [Polynomial.leadingCoeff]; ring
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, mul_zero, mul_zero,
              sub_self]
        exact Polynomial.leadingCoeff_ne_zero.mpr hR_ne hlead0
      exact Nat.find_min hS hR_lt ⟨R, hR_ne, rfl, hR_eval⟩
    have hRm := congrArg (fun F : Polynomial (MvPolynomial (I ⊕ Sp) ℚ) ↦ F.coeff m) hR_zero
    simpa only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_polyCoeffPDeriv,
      Polynomial.coeff_zero, sub_eq_zero] using hRm
  have hH_split : rationalMap numH denH p =
      Sum.elim (fun i : I ↦ rationalMap num den p i.1) (fun j : Sp ↦ p j.1) := by
    ext (i | j) <;> simp [numH, denH]
  have had_ne : MvPolynomial.aeval
      (Sum.elim (fun i : I ↦ rationalMap num den p i.1) (fun j : Sp ↦ p j.1))
      P.leadingCoeff ≠ 0 := by
    rw [← hH_split]
    exact fun h0 ↦
      Polynomial.leadingCoeff_ne_zero.mpr hP_ne (algebraicIndependent_iff.mp hH_indep _ h0)
  rw [hH_split] at hP_eval
  exact eliminate_extra_vars_of_proportional_pderiv P _ _ _ hP_eval had_ne hrel

private lemma eventually_rationalMap_eq_of_poly_relation {σ τ : Type*} [Finite σ]
    (num den : τ → MvPolynomial σ ℚ) {p q : σ → ℝ} (hp : AlgebraicIndependent ℚ p)
    (hden_p : ∀ i : τ, MvPolynomial.aeval p (den i) ≠ 0)
    (hden_q : ∀ i : τ, MvPolynomial.aeval q (den i) ≠ 0)
    (I : Finset τ)
    (hI_indep : AlgebraicIndependent ℚ (fun i : I ↦ rationalMap num den p i.1))
    (k : τ)
    (hP₀_ex : ∃ P : Polynomial (MvPolynomial I ℚ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval (fun i : I ↦ rationalMap num den p i.1)).toRingHom
        (rationalMap num den p k) = 0)
    {g : (σ → ℝ) → (σ → ℝ)} (hg_cont : ContinuousAt g q) (hgq : g q = p)
    (hEq_k : rationalMap num den p k = rationalMap num den q k)
    (hEq_I : ∀ᶠ x in 𝓝 q, ∀ i : I, rationalMap num den (g x) i.1 = rationalMap num den x i.1) :
    ∀ᶠ x in 𝓝 q, rationalMap num den (g x) k = rationalMap num den x k := by
  classical
  cases nonempty_fintype σ
  let fI : (σ → ℝ) → (I → ℝ) := fun x i ↦ rationalMap num den x i.1
  let fk : (σ → ℝ) → ℝ := fun x ↦ rationalMap num den x k
  let S : ℕ → Prop := fun d ↦
    ∃ P : Polynomial (MvPolynomial I ℚ),
      P ≠ 0 ∧ P.natDegree = d ∧ P.eval₂ (MvPolynomial.aeval (fI p)).toRingHom (fk p) = 0
  obtain ⟨P₀, hP₀_ne, hP₀_eval⟩ := hP₀_ex
  have hS : ∃ d, S d := ⟨P₀.natDegree, P₀, hP₀_ne, rfl, hP₀_eval⟩
  let dmin := Nat.find hS
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hS
  have hdmin_pos : 0 < dmin := by
    by_contra hd0
    have hdeg0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hP_ne hP_eval
    rw [Polynomial.eval₂_C] at hP_eval
    exact hP_ne (by rw [algebraicIndependent_iff.mp hI_indep (P.coeff 0) hP_eval, map_zero])
  have hPderiv_ne : P.derivative ≠ 0 := fun h0 ↦ by
    have hdeg := Polynomial.derivative_eq_zero.mp h0
    omega
  have hPderiv_eval_ne : P.derivative.eval₂ (MvPolynomial.aeval (fI p)).toRingHom (fk p) ≠ 0 :=
    fun h0 ↦ Nat.find_min hS
      (by rw [← hP_deg]; exact Polynomial.natDegree_derivative_lt (by omega))
      ⟨P.derivative, hPderiv_ne, rfl, h0⟩
  let num' : Option I → MvPolynomial σ ℚ := Option.rec (num k) (fun i : I ↦ num i.1)
  let den' : Option I → MvPolynomial σ ℚ := Option.rec (den k) (fun i : I ↦ den i.1)
  let Q : MvPolynomial (Option I) ℚ := (MvPolynomial.optionEquivLeft ℚ I).symm P
  have hden'_p : ∀ a : Option I, MvPolynomial.aeval p (den' a) ≠ 0 := fun
    | none => hden_p k
    | some i => hden_p i.1
  have hden'_q : ∀ a : Option I, MvPolynomial.aeval q (den' a) ≠ 0 := fun
    | none => hden_q k
    | some i => hden_q i.1
  have hrec : ∀ x : σ → ℝ, rationalMap num' den' x = Option.rec (fk x) (fI x) := fun _ ↦ by
    ext (_ | i) <;> rfl
  have hQ_p : MvPolynomial.aeval (rationalMap num' den' p) Q = 0 := by
    rw [hrec p, ← eval₂_optionEquivLeft]; simpa [Q] using hP_eval
  let φ : (σ → ℝ) → Polynomial ℝ := fun x ↦ P.map (MvPolynomial.aeval (fI x)).toRingHom
  have hφ_eval : ∀ x : σ → ℝ, (∀ a : Option I, MvPolynomial.aeval x (den' a) ≠ 0) →
      (φ x).eval (fk x) = 0 := fun x hx ↦ by
    dsimp only [φ]; rw [Polynomial.eval_map]
    have hQx := aeval_rationalMap_eq_zero_of_generic num' den' hp hden'_p hQ_p hx
    rw [hrec x, ← eval₂_optionEquivLeft] at hQx; simpa [Q] using hQx
  have hφ_deriv : ∀ (x : σ → ℝ) (t : ℝ), (φ x).derivative.eval t =
      ∑ m ∈ P.derivative.support, MvPolynomial.aeval (fI x) (P.derivative.coeff m) * t ^ m :=
    fun x t ↦ by
      dsimp only [φ]
      rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum,
        Polynomial.sum_def]
      rfl
  have hfI_eq_pq : fI q = fI p := by
    ext i; change rationalMap num den q i.1 = rationalMap num den p i.1
    rw [← hEq_I.self_of_nhds i, hgq]
  have hderiv_at_q : (φ q).derivative.eval (fk q) ≠ 0 := by
    rw [hφ_deriv, hfI_eq_pq, show fk q = fk p from hEq_k.symm]
    simpa [Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hPderiv_eval_ne
  have hfI_cont : ContinuousAt fI q :=
    (contDiffAt_rationalMap (fun i : I ↦ num i.1) (fun i : I ↦ den i.1)
      (fun i ↦ hden_q i.1)).continuousAt
  have hfk_cont : ∀ {x : σ → ℝ}, MvPolynomial.aeval x (den k) ≠ 0 → ContinuousAt fk x :=
    fun hx ↦ (contDiff_aeval_mvPolynomial (num k)).continuous.continuousAt.div
      (contDiff_aeval_mvPolynomial (den k)).continuous.continuousAt hx
  have hDmap_cont : ContinuousAt (fun xt : (σ → ℝ) × ℝ ↦ (φ xt.1).derivative.eval xt.2)
      (q, fk q) := by
    let Dpoly : (I → ℝ) × ℝ → ℝ := fun yt ↦
      ∑ m ∈ P.derivative.support, MvPolynomial.aeval yt.1 (P.derivative.coeff m) * yt.2 ^ m
    have hDpoly_cont : Continuous Dpoly := by
      have hsum : ∀ s : Finset ℕ, Continuous (fun yt : (I → ℝ) × ℝ ↦
          ∑ m ∈ s, MvPolynomial.aeval yt.1 (P.derivative.coeff m) * yt.2 ^ m) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous fun _ : (I → ℝ) × ℝ ↦ (0 : ℝ))
        | insert m s hms ih =>
          have hterm : Continuous (fun yt : (I → ℝ) × ℝ ↦
              MvPolynomial.aeval yt.1 (P.derivative.coeff m) * yt.2 ^ m) :=
            ((contDiff_aeval_mvPolynomial (P.derivative.coeff m)).continuous.comp
              continuous_fst).mul (continuous_snd.pow m)
          exact (hterm.add ih).congr fun yt ↦ by simp [Finset.sum_insert hms]
      exact hsum P.derivative.support
    have heq : (fun xt : (σ → ℝ) × ℝ ↦ (φ xt.1).derivative.eval xt.2) =
        Dpoly ∘ Prod.map fI id := funext fun xt ↦ hφ_deriv xt.1 xt.2
    rw [heq]
    exact ContinuousAt.comp hDpoly_cont.continuousAt (hfI_cont.prodMap continuousAt_id)
  have hDmap_mem : (fun xt : (σ → ℝ) × ℝ ↦ (φ xt.1).derivative.eval xt.2) ⁻¹' {r : ℝ | r ≠ 0} ∈
      𝓝 q ×ˢ 𝓝 (fk q) := by
    rw [← nhds_prod_eq]
    exact hDmap_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hderiv_at_q)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hDmap_mem
  obtain ⟨δ, hδ_pos, hball_V⟩ := Metric.mem_nhds_iff.mp hV
  have hopen_den := isOpen_forall_aeval_ne_zero den'
  have hfk_g_ball : ∀ᶠ x in 𝓝 q, fk (g x) ∈ Metric.ball (fk q) δ := by
    have hcomp : ContinuousAt (fun x ↦ fk (g x)) q := (hgq ▸ hfk_cont (hden_p k)).comp hg_cont
    rw [← show fk (g q) = fk q by rw [hgq]; exact hEq_k]
    exact hcomp.eventually (Metric.ball_mem_nhds _ hδ_pos)
  filter_upwards [hU, hEq_I, hopen_den.mem_nhds hden'_q,
    hg_cont.eventually (hgq ▸ hopen_den.mem_nhds hden'_p),
    (hfk_cont (hden_q k)).eventually (Metric.ball_mem_nhds _ hδ_pos), hfk_g_ball] with
    x hxU hxI hdx hdgx hbx hbgx
  have hφ_eq : φ (g x) = φ x := by dsimp only [φ]; rw [show fI (g x) = fI x from funext hxI]
  have hr1 : (φ x).eval (fk x) = 0 := hφ_eval x hdx
  have hr2 : (φ x).eval (fk (g x)) = 0 := by rw [← hφ_eq]; exact hφ_eval (g x) hdgx
  by_contra hne
  have hrolle : ∀ a b : ℝ, a < b → a ∈ Metric.ball (fk q) δ → b ∈ Metric.ball (fk q) δ →
      (φ x).eval a = (φ x).eval b → False := fun a b hab ha hb hfab ↦ by
    obtain ⟨c, hc, hderiv0⟩ := exists_hasDerivAt_eq_zero hab
      (fun t _ ↦ ((φ x).hasDerivAt t).continuousAt.continuousWithinAt) hfab
      (fun t _ ↦ (φ x).hasDerivAt t)
    have hc_ball : c ∈ Metric.ball (fk q) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
      constructor <;> linarith [hc.1, hc.2]
    exact hUV (Set.mk_mem_prod hxU (hball_V hc_ball)) hderiv0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hrolle _ _ hlt hbgx hbx (hr2.trans hr1.symm)
  · exact hrolle _ _ hgt hbx hbgx (hr1.trans hr2.symm)

private noncomputable def chartMap {σ I S : Type*} [Fintype I] [DecidableEq σ]
    (numI denI : I → MvPolynomial σ ℚ) (x₀ : σ → ℝ) (c : I ↪ σ)
    (e : S ≃ {j : σ // j ∉ Finset.univ.image c}) (x : σ → ℝ) : I ⊕ S → ℝ :=
  Sum.elim (rationalMap numI denI x) (fun s : S ↦ x (e s).1 - x₀ (e s).1)

private lemma chartMap_smooth_and_fderiv {σ I S : Type*} [Fintype σ] [Fintype I] [Fintype S]
    [DecidableEq σ] [DecidableEq I] (numI denI : I → MvPolynomial σ ℚ) (x₀ : σ → ℝ)
    (c : I ↪ σ) (hc : ((rationalJacobian numI denI x₀).submatrix id c).det ≠ 0)
    (e : S ≃ {j : σ // j ∉ Finset.univ.image c})
    (W : Set (σ → ℝ)) (hW : ∀ x ∈ W, ∀ i : I, MvPolynomial.aeval x (denI i) ≠ 0)
    (hx₀ : x₀ ∈ W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartMap numI denI x₀ c e) W ∧
      HasFDerivAt (chartMap numI denI x₀ c e)
        (combinedMinorEquiv (rationalJacobian numI denI x₀) c hc e :
          (σ → ℝ) →L[ℝ] (I ⊕ S → ℝ)) x₀ := by
  refine ⟨contDiffOn_pi.mpr fun
    | Sum.inl i => (contDiff_aeval_mvPolynomial (numI i)).contDiffOn.div
        (contDiff_aeval_mvPolynomial (denI i)).contDiffOn (fun _ hx ↦ hW _ hx i)
    | Sum.inr s => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) (e s).1).contDiff.sub
        contDiff_const).contDiffOn, ?_⟩
  have hpi : HasFDerivAt (chartMap numI denI x₀ c e)
      (ContinuousLinearMap.pi fun
        | Sum.inl i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).comp
            (rationalJacobian numI denI x₀).mulVecLin.toContinuousLinearMap
        | Sum.inr s => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) (e s).1) x₀ :=
    hasFDerivAt_pi.mpr fun
      | Sum.inl i => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).hasFDerivAt).comp
          x₀ (hasStrictFDerivAt_rationalMap numI denI (hW x₀ hx₀)).hasFDerivAt
      | Sum.inr s =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) (e s).1).hasFDerivAt.sub_const _
  convert hpi using 1
  ext v (i | s)
  · change (rationalJacobian numI denI x₀ *ᵥ v) i = _; simp
  · change v (e s).1 = _; simp

end LocalDiffeomorphismHelpers

section MainTheorem

/-- **Connelly's Rational Generic Fiber Local Diffeomorphism Theorem**: let
`num den : τ → MvPolynomial σ ℚ` define a rational map $f = (P_i / Q_i)_{i \in \tau}$, and let
$p, q \in \mathbb{R}^\sigma$ satisfy that $p$ is $\mathbb{Q}$-generic, all denominators are nonzero
at $p$ and $q$, and $f(p) = f(q)$. Then there exist open neighborhoods $N_p$ of $p$ and $N_q$ of
$q$ and a $C^\infty$ local diffeomorphism `g : OpenPartialHomeomorph (σ → ℝ) (σ → ℝ)` with
`g.source = Nq`, `g.target = Np`, and `g q = p` such that all denominators remain nonzero on $N_q$
and $N_p$ and $f(g(x)) = f(x)$ for every $x \in N_q$. -/
theorem exists_localDiffeomorph_rationalMap_eq {σ τ : Type*} [Fintype σ] [Finite τ]
    (num den : τ → MvPolynomial σ ℚ) {p q : σ → ℝ}
    (hp : AlgebraicIndependent ℚ p)
    (hden_p : ∀ i : τ, MvPolynomial.aeval p (den i) ≠ 0)
    (hden_q : ∀ i : τ, MvPolynomial.aeval q (den i) ≠ 0)
    (hEq : rationalMap num den p = rationalMap num den q) :
    ∃ (Np Nq : Set (σ → ℝ)) (g : OpenPartialHomeomorph (σ → ℝ) (σ → ℝ)),
      IsOpen Np ∧ IsOpen Nq ∧ g.source = Nq ∧ g.target = Np ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g Nq ∧ ContDiffOn ℝ (⊤ : ℕ∞) g.symm Np ∧
      q ∈ Nq ∧ p ∈ Np ∧ g q = p ∧
      (∀ x ∈ Nq, ∀ i : τ,
        MvPolynomial.aeval (g x) (den i) ≠ 0 ∧ MvPolynomial.aeval x (den i) ≠ 0) ∧
      ∀ x ∈ Nq, rationalMap num den (g x) = rationalMap num den x := by
  classical
  cases nonempty_fintype τ
  let Jp : Matrix τ σ ℝ := rationalJacobian num den p
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ Jp.row
  have _ : Finite κ := Finite.of_injective a ha_inj
  have _ : Fintype κ := Fintype.ofFinite κ
  let I : Finset τ := Finset.univ.image a
  let invA : I → κ := fun i ↦ Classical.choose (Finset.mem_image.mp i.2)
  have ha_invA : ∀ i : I, a (invA i) = i.1 := fun i ↦
    (Classical.choose_spec (Finset.mem_image.mp i.2)).2
  let numI : I → MvPolynomial σ ℚ := fun i ↦ num i.1
  let denI : I → MvPolynomial σ ℚ := fun i ↦ den i.1
  have hI_li_p : LinearIndependent ℝ (rationalJacobian numI denI p).row := by
    have hrow : (rationalJacobian numI denI p).row = (Jp.row ∘ a) ∘ invA := by
      ext i j; simp [Jp, numI, denI, ha_invA i]
    rw [hrow]
    exact hli_a.comp invA fun i₁ i₂ h ↦ Subtype.ext (by rw [← ha_invA i₁, ← ha_invA i₂, h])
  have hI_span : ∀ k : τ, Jp.row k ∈ Submodule.span ℝ (Set.range fun i : I ↦ Jp.row i.1) := by
    have hsub : Set.range (Jp.row ∘ a) ⊆ Set.range fun i : I ↦ Jp.row i.1 :=
      Set.range_subset_iff.mpr fun r ↦
        ⟨⟨a r, Finset.mem_image_of_mem a (Finset.mem_univ r)⟩, rfl⟩
    exact fun k ↦ Submodule.span_mono hsub (by rw [hspan_a]; exact Submodule.subset_span ⟨k, rfl⟩)
  have hI_li_q : LinearIndependent ℝ (rationalJacobian numI denI q).row :=
    generic_rationalJacobian_linearIndependent_rows numI denI hp (fun i ↦ hden_p i.1)
      (fun i ↦ hden_q i.1) hI_li_p (funext fun i ↦ (congr_fun hEq i.1).symm)
  have hI_algIndep : AlgebraicIndependent ℚ (fun i : I ↦ rationalMap num den p i.1) :=
    algebraicIndependent_rationalMap_of_jacobian_linearIndependent numI denI hp
      (fun i ↦ hden_p i.1) hI_li_p
  obtain ⟨cp, hcp⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hI_li_p
  obtain ⟨cq, hcq⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hI_li_q
  let Sp := {j : σ // j ∉ Finset.univ.image cp}
  let Sq := {j : σ // j ∉ Finset.univ.image cq}
  have hcard_S : Fintype.card Sp = Fintype.card Sq := by
    simp only [Sp, Sq, Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_image_of_injective _ cp.injective,
      Finset.card_image_of_injective _ cq.injective, Finset.card_univ]
  let e : Sp ≃ Sq := Fintype.equivOfCardEq hcard_S
  let W : Set (σ → ℝ) := {x : σ → ℝ | ∀ i : τ, MvPolynomial.aeval x (den i) ≠ 0}
  have hW_open : IsOpen W := isOpen_forall_aeval_ne_zero den
  let Φp := chartMap numI denI p cp (Equiv.refl Sp)
  let Φq := chartMap numI denI q cq e
  have hΦ_eq : Φp p = Φq q := by
    ext (i | j)
    · exact congr_fun hEq i.1
    · simp [Φp, Φq, chartMap]
  obtain ⟨hΦp_smooth, hΦp_deriv⟩ := chartMap_smooth_and_fderiv numI denI p cp hcp (Equiv.refl Sp)
    W (fun _ hx i ↦ hx i.1) hden_p
  obtain ⟨hΦq_smooth, hΦq_deriv⟩ := chartMap_smooth_and_fderiv numI denI q cq hcq e
    W (fun _ hx i ↦ hx i.1) hden_q
  obtain ⟨Θp, hΘp_coe, hp_Θp, hΘp_sub, hΘp_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦp_smooth hW_open hden_p (by simp)
      hΦp_deriv.fderiv.symm
  obtain ⟨Θq, hΘq_coe, hq_Θq, hΘq_sub, hΘq_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦq_smooth hW_open hden_q (by simp)
      hΦq_deriv.fderiv.symm
  let g₀ : OpenPartialHomeomorph (σ → ℝ) (σ → ℝ) := Θq.trans Θp.symm
  have hq_g₀ : q ∈ g₀.source := ⟨hq_Θq, by
    change Θq q ∈ Θp.target
    rw [show (Θq : (σ → ℝ) → I ⊕ Sp → ℝ) = Φq from hΘq_coe, ← hΦ_eq,
      ← show (Θp : (σ → ℝ) → I ⊕ Sp → ℝ) = Φp from hΘp_coe]
    exact Θp.map_source hp_Θp⟩
  have hg₀_q : g₀ q = p := by
    change Θp.symm (Θq q) = p
    rw [show (Θq : (σ → ℝ) → I ⊕ Sp → ℝ) = Φq from hΘq_coe, ← hΦ_eq,
      ← show (Θp : (σ → ℝ) → I ⊕ Sp → ℝ) = Φp from hΘp_coe]
    exact Θp.left_inv hp_Θp
  have hg₀_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g₀ g₀.source := by
    have hcomp : (g₀ : (σ → ℝ) → (σ → ℝ)) = Θp.symm ∘ Θq := rfl
    rw [hcomp]
    exact hΘp_symm.comp (by rw [hΘq_coe]; exact hΦq_smooth.mono fun x hx ↦ hΘq_sub hx.1)
      (fun _ hx ↦ hx.2)
  have hg₀_symm_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g₀.symm g₀.target := by
    have hcomp : (g₀.symm : (σ → ℝ) → (σ → ℝ)) = Θq.symm ∘ Θp := rfl
    rw [hcomp]
    exact hΘq_symm.comp (by rw [hΘp_coe]; exact hΦp_smooth.mono fun y hy ↦ hΘp_sub hy.1)
      (fun _ hy ↦ hy.2)
  have hg₀_I : ∀ x ∈ g₀.source, ∀ i : I,
      rationalMap num den (g₀ x) i.1 = rationalMap num den x i.1 := fun x hx i ↦ by
    have hmem : Θq x ∈ Θp.target := hx.2
    have hΦ : Φp (g₀ x) = Φq x := by
      change Φp (Θp.symm (Θq x)) = Φq x
      rw [← show (Θp : (σ → ℝ) → I ⊕ Sp → ℝ) = Φp from hΘp_coe, Θp.right_inv hmem, hΘq_coe]
    exact congr_fun hΦ (Sum.inl i)
  have hEv_all : ∀ᶠ x in 𝓝 q, ∀ k : τ,
      rationalMap num den (g₀ x) k = rationalMap num den x k := by
    rw [Filter.eventually_all]
    intro k
    exact eventually_rationalMap_eq_of_poly_relation num den hp hden_p hden_q I hI_algIndep k
      (exists_poly_relation_of_row_mem_span num den hp hden_p I cp hcp k (hI_span k))
      (g₀.continuousAt hq_g₀) hg₀_q (congr_fun hEq k)
      (Filter.eventually_of_mem (g₀.open_source.mem_nhds hq_g₀) hg₀_I)
  obtain ⟨U, hU_sub, hU_open, hq_U⟩ := mem_nhds_iff.mp hEv_all
  let Nq : Set (σ → ℝ) := g₀.source ∩ U
  have hNq_open : IsOpen Nq := g₀.open_source.inter hU_open
  let g : OpenPartialHomeomorph (σ → ℝ) (σ → ℝ) := g₀.restrOpen Nq hNq_open
  have hg_src : g.source = Nq := Set.inter_eq_right.mpr Set.inter_subset_left
  have hq_Nq : q ∈ Nq := ⟨hq_g₀, hq_U⟩
  have hp_tgt : p ∈ g.target := by rw [← hg₀_q]; exact g.map_source (hg_src ▸ hq_Nq)
  refine ⟨g.target, Nq, g, g.open_target, hNq_open, hg_src, rfl,
    hg₀_smooth.mono Set.inter_subset_left, hg₀_symm_smooth.mono Set.inter_subset_left,
    hq_Nq, hp_tgt, hg₀_q, ?_, fun x hx ↦ funext (hU_sub hx.2)⟩
  intro x hx i
  exact ⟨hΘp_sub (Θp.map_target hx.1.2) i, hΘq_sub hx.1.1 i⟩

/-- Integer-coefficient specialization of Connelly's Rational Generic Fiber Local Diffeomorphism
Theorem (`exists_localDiffeomorph_rationalMap_eq`). -/
theorem exists_localDiffeomorph_intRationalMap_eq {σ τ : Type*} [Fintype σ] [Finite τ]
    (num den : τ → MvPolynomial σ ℤ) {p q : σ → ℝ}
    (hp : AlgebraicIndependent ℚ p)
    (hden_p : ∀ i : τ, MvPolynomial.aeval p (den i) ≠ 0)
    (hden_q : ∀ i : τ, MvPolynomial.aeval q (den i) ≠ 0)
    (hEq : intRationalMap num den p = intRationalMap num den q) :
    ∃ (Np Nq : Set (σ → ℝ)) (g : OpenPartialHomeomorph (σ → ℝ) (σ → ℝ)),
      IsOpen Np ∧ IsOpen Nq ∧ g.source = Nq ∧ g.target = Np ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g Nq ∧ ContDiffOn ℝ (⊤ : ℕ∞) g.symm Np ∧
      q ∈ Nq ∧ p ∈ Np ∧ g q = p ∧
      (∀ x ∈ Nq, ∀ i : τ,
        MvPolynomial.aeval (g x) (den i) ≠ 0 ∧ MvPolynomial.aeval x (den i) ≠ 0) ∧
      ∀ x ∈ Nq, intRationalMap num den (g x) = intRationalMap num den x := by
  let numℚ : τ → MvPolynomial σ ℚ := fun i ↦ MvPolynomial.map (Int.castRingHom ℚ) (num i)
  let denℚ : τ → MvPolynomial σ ℚ := fun i ↦ MvPolynomial.map (Int.castRingHom ℚ) (den i)
  obtain ⟨Np, Nq, g, hNp, hNq, hsrc, htgt, hsm, hsm_s, hqN, hpN, hgq, hden_all, hrat⟩ :=
    exists_localDiffeomorph_rationalMap_eq numℚ denℚ hp
      (fun i ↦ by simpa [denℚ, aeval_map_intCast_rat] using hden_p i)
      (fun i ↦ by simpa [denℚ, aeval_map_intCast_rat] using hden_q i) hEq
  exact ⟨Np, Nq, g, hNp, hNq, hsrc, htgt, hsm, hsm_s, hqN, hpN, hgq,
    fun x hx i ↦ by simpa [denℚ, aeval_map_intCast_rat] using hden_all x hx i, hrat⟩

/-- Invertible right-factorization of the rational Jacobian across a generic fiber: under the
hypotheses of `exists_localDiffeomorph_rationalMap_eq`, there exists an invertible matrix
`L : Matrix σ σ ℝ` (`IsUnit L.det`) with
`rationalJacobian num den q = rationalJacobian num den p * L`. -/
theorem exists_isUnit_mul_rationalJacobian_eq {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Finite τ]
    (num den : τ → MvPolynomial σ ℚ) {p q : σ → ℝ}
    (hp : AlgebraicIndependent ℚ p)
    (hden_p : ∀ i : τ, MvPolynomial.aeval p (den i) ≠ 0)
    (hden_q : ∀ i : τ, MvPolynomial.aeval q (den i) ≠ 0)
    (hEq : rationalMap num den p = rationalMap num den q) :
    ∃ L : Matrix σ σ ℝ, IsUnit L.det ∧
      rationalJacobian num den q = rationalJacobian num den p * L := by
  cases nonempty_fintype τ
  obtain ⟨Np, Nq, g, hNp, hNq, hsrc, _, hsm, hsm_s, hqN, hpN, hgq, _, hrat⟩ :=
    exists_localDiffeomorph_rationalMap_eq num den hp hden_p hden_q hEq
  have hg_diff : HasFDerivAt g (fderiv ℝ g q) q :=
    ((hsm.differentiableOn (by simp)).differentiableAt (hNq.mem_nhds hqN)).hasFDerivAt
  have hgs_diff : HasFDerivAt g.symm (fderiv ℝ g.symm p) (g q) := by
    rw [hgq]
    exact ((hsm_s.differentiableOn (by simp)).differentiableAt (hNp.mem_nhds hpN)).hasFDerivAt
  have hcomp_left : (fderiv ℝ g.symm p).comp (fderiv ℝ g q) = ContinuousLinearMap.id ℝ (σ → ℝ) :=
    (hgs_diff.comp q hg_diff).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hNq.mem_nhds hqN) fun x hx ↦ g.left_inv (hsrc.symm ▸ hx)))
  let L : Matrix σ σ ℝ := LinearMap.toMatrix' (fderiv ℝ g q).toLinearMap
  let L' : Matrix σ σ ℝ := LinearMap.toMatrix' (fderiv ℝ g.symm p).toLinearMap
  have hL'_mul_L : L' * L = 1 := by
    dsimp only [L, L']
    rw [← LinearMap.toMatrix'_comp]
    have hlin : (fderiv ℝ g.symm p).toLinearMap.comp (fderiv ℝ g q).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ congrArg (fun f : (σ → ℝ) →L[ℝ] (σ → ℝ) ↦ f v) hcomp_left
    rw [hlin, LinearMap.toMatrix'_id]
  have hunit : IsUnit L.det := isUnit_iff_ne_zero.mpr <|
    right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hL'_mul_L, Matrix.det_one])
  have hrat_p : HasFDerivAt (rationalMap num den)
      (rationalJacobian num den p).mulVecLin.toContinuousLinearMap (g q) := by
    rw [hgq]; exact (hasStrictFDerivAt_rationalMap num den hden_p).hasFDerivAt
  have hchain_eq : (rationalJacobian num den p).mulVecLin.toContinuousLinearMap.comp
      (fderiv ℝ g q) = (rationalJacobian num den q).mulVecLin.toContinuousLinearMap :=
    (hrat_p.comp q hg_diff).unique
      ((hasStrictFDerivAt_rationalMap num den hden_q).hasFDerivAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hNq.mem_nhds hqN) hrat))
  refine ⟨L, hunit, ?_⟩
  ext i j
  have h := congr_fun
    (congrArg (fun f : (σ → ℝ) →L[ℝ] (τ → ℝ) ↦ f (Pi.single j 1)) hchain_eq.symm) i
  have hL_col : (fderiv ℝ g q) (Pi.single j 1) = L *ᵥ Pi.single j 1 := by
    change (fderiv ℝ g q).toLinearMap (Pi.single j 1) = (Matrix.toLin' L) (Pi.single j 1)
    rw [Matrix.toLin'_toMatrix']
  simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
    Matrix.mulVecLin_apply, hL_col, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, Matrix.col_apply] at h
  exact h

/-- Transpose-kernel (left-kernel) invariance of the rational Jacobian across a generic fiber:
under the hypotheses of `exists_localDiffeomorph_rationalMap_eq`, the left kernels of
`rationalJacobian num den p` and `rationalJacobian num den q` coincide. -/
theorem ker_transpose_rationalJacobian_eq {σ τ : Type*} [Finite σ] [Fintype τ]
    (num den : τ → MvPolynomial σ ℚ) {p q : σ → ℝ}
    (hp : AlgebraicIndependent ℚ p)
    (hden_p : ∀ i : τ, MvPolynomial.aeval p (den i) ≠ 0)
    (hden_q : ∀ i : τ, MvPolynomial.aeval q (den i) ≠ 0)
    (hEq : rationalMap num den p = rationalMap num den q) :
    LinearMap.ker (rationalJacobian num den p)ᵀ.mulVecLin =
      LinearMap.ker (rationalJacobian num den q)ᵀ.mulVecLin := by
  classical
  cases nonempty_fintype σ
  obtain ⟨L, hunit, hJL⟩ := exists_isUnit_mul_rationalJacobian_eq num den hp hden_p hden_q hEq
  have hunitT : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
  ext w
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hJL, Matrix.transpose_mul,
    ← Matrix.mulVec_mulVec]
  refine ⟨fun hw ↦ by rw [hw, Matrix.mulVec_zero], fun hw ↦ ?_⟩
  have h1 := congrArg (Lᵀ⁻¹ *ᵥ ·) hw
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitT, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1

end MainTheorem

section NontrivialWitness

/-- Non-vacuity witness on the nontrivial domain `Fin 2 → ℝ` for the rational map
`f (x, y) = (x^2, y / x)`: there exist distinct points `p ≠ q` with `p` $\mathbb{Q}$-generic,
nonzero denominators at `p` and `q`, `f p = f q`, and a $C^\infty$ local diffeomorphism `g`
sending `q` to `p` with `f ∘ g = f` on an open neighborhood of `q`. -/
theorem exists_nontrivial_rationalGenericFiber_witness :
    let num : Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun i ↦ if i = 0 then MvPolynomial.X 0 ^ 2 else MvPolynomial.X 1
    let den : Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun i ↦ if i = 0 then 1 else MvPolynomial.X 0
    ∃ (p q : Fin 2 → ℝ) (Np Nq : Set (Fin 2 → ℝ))
      (g : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)),
      p ≠ q ∧ AlgebraicIndependent ℚ p ∧
      g.source = Nq ∧ g.target = Np ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g Nq ∧ ContDiffOn ℝ (⊤ : ℕ∞) g.symm Np ∧
      q ∈ Nq ∧ p ∈ Np ∧ g q = p ∧
      ∀ x ∈ Nq, rationalMap num den (g x) = rationalMap num den x := by
  intro num den
  have hempty : AlgebraicIndependent ℚ (Empty.elim : Empty → ℝ) := by
    rw [algebraicIndependent_iff]
    intro P hP
    have hC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
      ext m
      rw [show m = 0 from Finsupp.ext fun e ↦ Empty.elim e]
      simp [MvPolynomial.constantCoeff_eq]
    rw [hC, MvPolynomial.aeval_C] at hP
    rw [hC, (map_eq_zero (algebraMap ℚ ℝ)).mp hP, map_zero]
  obtain ⟨p, hp'⟩ := exists_algebraicIndependent_sum_elim (β := Fin 2) hempty
  have hp : AlgebraicIndependent ℚ p := hp'.comp Sum.inr Sum.inr_injective
  let q : Fin 2 → ℝ := fun i ↦ -p i
  have hp0 : p 0 ≠ 0 := algebraicIndependent_ne_zero hp 0
  have hpq : p ≠ q := fun h ↦ by
    have h0 := congr_fun h 0; dsimp only [q] at h0; exact hp0 (by linarith)
  have hden_p : ∀ i : Fin 2, MvPolynomial.aeval p (den i) ≠ 0 := fun i ↦ by
    fin_cases i
    · simp [den]
    · change MvPolynomial.aeval p (den 1) ≠ 0; simpa [den] using hp0
  have hden_q : ∀ i : Fin 2, MvPolynomial.aeval q (den i) ≠ 0 := fun i ↦ by
    fin_cases i
    · simp [den]
    · change MvPolynomial.aeval q (den 1) ≠ 0; simpa [den, q] using neg_ne_zero.mpr hp0
  have hEq : rationalMap num den p = rationalMap num den q := by
    ext i; fin_cases i <;> simp [num, den, q, neg_div_neg_eq]
  obtain ⟨Np, Nq, g, _, _, hsrc, htgt, hsm, hsm_s, hqN, hpN, hgq, _, hrat⟩ :=
    exists_localDiffeomorph_rationalMap_eq num den hp hden_p hden_q hEq
  exact ⟨p, q, Np, Nq, g, hpq, hp, hsrc, htgt, hsm, hsm_s, hqN, hpN, hgq, hrat⟩

end NontrivialWitness

end EuclideanGeometry
