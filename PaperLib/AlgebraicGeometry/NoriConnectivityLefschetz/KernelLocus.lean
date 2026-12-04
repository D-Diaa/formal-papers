/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.AlgebraicCover
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Real and Complex Polynomial Kernel Locus Dimension Bounds

Provides a unified Cramer-rule and adjugate parameterization showing that any locus cut out by a
surjective polynomial family of real or complex linear equations together with a rational auxiliary
map has closure covered by countably many differentiable images of the expected real dimension.

## Main declarations

* `AlgebraicGeometry.CPoly`, `AlgebraicGeometry.cpolyEval`, `AlgebraicGeometry.cpolyZero`,
  `AlgebraicGeometry.cpolyOne`, `AlgebraicGeometry.cpolyMul`, `AlgebraicGeometry.cpolyConj`,
  `AlgebraicGeometry.cpolyNatMul`, `AlgebraicGeometry.cpolyPow`, `AlgebraicGeometry.cpolyProd`,
  `AlgebraicGeometry.cpolyMonom`, `AlgebraicGeometry.cpolyPderivMonom`: complex-valued polynomials
  over real parameters stored as `(Re, Im)` pairs together with their evaluation `@[simp]` API.
* `AlgebraicGeometry.cpolyOne_ne_cpolyZero`, `AlgebraicGeometry.nontrivial_cpoly`: non-vacuity
  and nontriviality witnesses for `CPoly σ`.
* `AlgebraicGeometry.coveredByDiff_closure_kernel_rational_locus`,
  `AlgebraicGeometry.coveredByDiff_closure_complex_kernel_rational_locus`: unified real and complex
  Cramer-rule `CoveredByDiff (closure _)` dimension bounds for kernel-rational loci.
-/

public section

noncomputable section

open scoped Matrix

namespace AlgebraicGeometry

/-! ### Unified Cramer-Rule and Complex-Polynomial Kernel Locus Bounds -/

section KernelRationalLocus

/-- Complex-valued polynomial over real variables `σ`, stored as `(Re, Im)`. -/
abbrev CPoly (σ : Type) : Type := MvPolynomial σ ℝ × MvPolynomial σ ℝ

/-- Evaluates a complex polynomial `p : CPoly σ` at a real parameter vector `u : σ → ℝ`. -/
def cpolyEval {σ : Type} (u : σ → ℝ) (p : CPoly σ) : ℂ :=
  ⟨MvPolynomial.aeval u p.1, MvPolynomial.aeval u p.2⟩

/-- The real part of `cpolyEval u p` is the evaluation of the real component `p.1` at `u`. -/
@[simp]
lemma cpolyEval_re {σ : Type} (u : σ → ℝ) (p : CPoly σ) :
    (cpolyEval u p).re = MvPolynomial.aeval u p.1 := by rfl

/-- The imaginary part of `cpolyEval u p` is the evaluation of the imaginary component `p.2` at
`u`. -/
@[simp]
lemma cpolyEval_im {σ : Type} (u : σ → ℝ) (p : CPoly σ) :
    (cpolyEval u p).im = MvPolynomial.aeval u p.2 := by rfl

/-- Zero complex polynomial `(0, 0)`. -/
def cpolyZero {σ : Type} : CPoly σ := (0, 0)

/-- Unit complex polynomial `(1, 0)`. -/
def cpolyOne {σ : Type} : CPoly σ := (1, 0)

/-- Multiplication of complex polynomials stored as `(Re, Im)`. -/
def cpolyMul {σ : Type} (a b : CPoly σ) : CPoly σ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Complex conjugation `(Re, -Im)` of a complex polynomial. -/
def cpolyConj {σ : Type} (a : CPoly σ) : CPoly σ := (a.1, -a.2)

/-- Natural-number scalar multiple of a complex polynomial. -/
def cpolyNatMul {σ : Type} (n : ℕ) (a : CPoly σ) : CPoly σ :=
  (MvPolynomial.C (n : ℝ) * a.1, MvPolynomial.C (n : ℝ) * a.2)

/-- Natural-number power of a complex polynomial. -/
def cpolyPow {σ : Type} (a : CPoly σ) : ℕ → CPoly σ
  | 0 => cpolyOne
  | n + 1 => cpolyMul (cpolyPow a n) a

/-- Finite product of complex polynomials over a `Finset`. -/
def cpolyProd {σ ι : Type} (s : Finset ι) (f : ι → CPoly σ) : CPoly σ :=
  s.toList.foldr (fun i acc ↦ cpolyMul (f i) acc) cpolyOne

/-- Evaluating `cpolyZero` at any parameter vector `u : σ → ℝ` gives `0 : ℂ`. -/
@[simp]
lemma cpolyEval_zero {σ : Type} (u : σ → ℝ) : cpolyEval u cpolyZero = 0 := by
  apply Complex.ext <;> simp [cpolyEval, cpolyZero]

/-- Evaluating `cpolyOne` at any parameter vector `u : σ → ℝ` gives `1 : ℂ`. -/
@[simp]
lemma cpolyEval_one {σ : Type} (u : σ → ℝ) : cpolyEval u cpolyOne = 1 := by
  apply Complex.ext <;> simp [cpolyEval, cpolyOne]

/-- Non-vacuity witness: `cpolyOne` and `cpolyZero` are distinct in `CPoly σ`, detected by
evaluation at the zero parameter vector. -/
theorem cpolyOne_ne_cpolyZero {σ : Type} : (cpolyOne : CPoly σ) ≠ cpolyZero := by
  intro h
  have hval := congrArg (cpolyEval (fun _ : σ ↦ (0 : ℝ))) h
  simp only [cpolyEval_one, cpolyEval_zero] at hval
  exact one_ne_zero hval

/-- The complex-polynomial carrier `CPoly σ` is nontrivial for every index type `σ`. -/
theorem nontrivial_cpoly (σ : Type) : Nontrivial (CPoly σ) :=
  ⟨⟨cpolyOne, cpolyZero, cpolyOne_ne_cpolyZero⟩⟩

/-- Evaluating `cpolyMul a b` at `u` equals the product `cpolyEval u a * cpolyEval u b`. -/
@[simp]
lemma cpolyEval_mul {σ : Type} (u : σ → ℝ) (a b : CPoly σ) :
    cpolyEval u (cpolyMul a b) = cpolyEval u a * cpolyEval u b := by
  apply Complex.ext <;> simp [cpolyEval, cpolyMul]

/-- Evaluating `cpolyConj a` at `u` equals the complex conjugate `starRingEnd ℂ (cpolyEval u a)`. -/
@[simp]
lemma cpolyEval_conj {σ : Type} (u : σ → ℝ) (a : CPoly σ) :
    cpolyEval u (cpolyConj a) = starRingEnd ℂ (cpolyEval u a) := by
  apply Complex.ext <;> simp [cpolyEval, cpolyConj]

/-- Evaluating `cpolyNatMul n a` at `u` equals `(n : ℂ) * cpolyEval u a`. -/
@[simp]
lemma cpolyEval_natMul {σ : Type} (u : σ → ℝ) (n : ℕ) (a : CPoly σ) :
    cpolyEval u (cpolyNatMul n a) = (n : ℂ) * cpolyEval u a := by
  apply Complex.ext <;> simp [cpolyEval, cpolyNatMul]

/-- Evaluating `cpolyPow a n` at `u` equals `cpolyEval u a ^ n`. -/
@[simp]
lemma cpolyEval_pow {σ : Type} (u : σ → ℝ) (a : CPoly σ) (n : ℕ) :
    cpolyEval u (cpolyPow a n) = cpolyEval u a ^ n := by
  induction n with
  | zero => exact cpolyEval_one u
  | succ n ih => rw [cpolyPow, cpolyEval_mul, ih, pow_succ]

/-- Evaluating `cpolyProd s f` at `u` equals the finite product `∏ i ∈ s, cpolyEval u (f i)`. -/
@[simp]
lemma cpolyEval_prod {σ ι : Type} (u : σ → ℝ) (s : Finset ι)
    (f : ι → CPoly σ) :
    cpolyEval u (cpolyProd s f) = ∏ i ∈ s, cpolyEval u (f i) := by
  unfold cpolyProd
  have hfold : ∀ l : List ι,
      cpolyEval u (l.foldr (fun i acc ↦ cpolyMul (f i) acc) cpolyOne) =
        (l.map fun i ↦ cpolyEval u (f i)).prod := by
    intro l
    induction l with
    | nil => simp [cpolyEval_one]
    | cons a t ih => simp [cpolyEval_mul, ih]
  rw [hfold, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Monomial `∏ i, z i ^ s i` represented as a complex polynomial. -/
def cpolyMonom {σ : Type} {N : ℕ} (z : Fin (N + 1) → CPoly σ)
    (s : Fin (N + 1) →₀ ℕ) : CPoly σ :=
  cpolyProd Finset.univ fun i ↦ cpolyPow (z i) (s i)

/-- Evaluating `cpolyMonom z s` at `u` agrees with evaluating `MvPolynomial.monomial s (1 : ℂ)` at
the complex point `fun i ↦ cpolyEval u (z i)`. -/
@[simp]
lemma cpolyEval_cpolyMonom {σ : Type} {N : ℕ} (u : σ → ℝ)
    (z : Fin (N + 1) → CPoly σ) (s : Fin (N + 1) →₀ ℕ) :
    cpolyEval u (cpolyMonom z s) =
      MvPolynomial.aeval (fun i ↦ cpolyEval u (z i)) (MvPolynomial.monomial s (1 : ℂ)) := by
  rw [cpolyMonom, cpolyEval_prod, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp)]
  refine Finset.prod_congr rfl fun i _ ↦ cpolyEval_pow u (z i) (s i)

/-- Partial derivative `∂/∂X_i` of the monomial `∏ k, z k ^ s k` as a complex polynomial. -/
def cpolyPderivMonom {σ : Type} {N : ℕ} (z : Fin (N + 1) → CPoly σ)
    (i : Fin (N + 1)) (s : Fin (N + 1) →₀ ℕ) : CPoly σ :=
  cpolyNatMul (s i) (cpolyMonom z (s - Finsupp.single i 1))

/-- Evaluating `cpolyPderivMonom z i s` at `u` agrees with evaluating
`MvPolynomial.pderiv i (MvPolynomial.monomial s (1 : ℂ))` at `fun k ↦ cpolyEval u (z k)`. -/
@[simp]
lemma cpolyEval_cpolyPderivMonom {σ : Type} {N : ℕ} (u : σ → ℝ)
    (z : Fin (N + 1) → CPoly σ) (i : Fin (N + 1)) (s : Fin (N + 1) →₀ ℕ) :
    cpolyEval u (cpolyPderivMonom z i s) =
      MvPolynomial.aeval (fun k ↦ cpolyEval u (z k))
        (MvPolynomial.pderiv i (MvPolynomial.monomial s (1 : ℂ))) := by
  rw [cpolyPderivMonom, cpolyEval_natMul, cpolyEval_cpolyMonom, MvPolynomial.pderiv_monomial,
    one_mul, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- A surjective real `R × D` matrix has an invertible `R × R` column-pivot submatrix. -/
private lemma exists_pivot_submatrix_det_ne_zero {R D : ℕ} (M : Matrix (Fin R) (Fin D) ℝ)
    (hsurj : Function.Surjective M.mulVec) :
    ∃ σ : Fin R ↪ Fin D, (Matrix.of fun r r' : Fin R ↦ M r (σ r')).det ≠ 0 := by
  classical
  have hspan : Submodule.span ℝ (Set.range M.col) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨v, rfl⟩ := hsurj w
    have hmul : M *ᵥ v = ∑ c : Fin D, v c • M.col c := by
      ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  obtain ⟨s, hs_sub, hs_basis⟩ := exists_linearIndependent ℝ (Set.range M.col)
  have htop : Submodule.span ℝ s = ⊤ := by rw [hs_basis.1, hspan]
  let b : Module.Basis s ℝ (Fin R → ℝ) :=
    Module.Basis.mk hs_basis.2 (by rw [Subtype.range_coe, htop])
  have hfin : Finite s := Module.Finite.finite_basis b
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = R := by
    have := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin R ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose (r : Fin R) : ∃ c : Fin D, M.col c = (e r).1 := hs_sub (e r).2
  choose σfun hσ_eq using hchoose
  have hσ_inj : Function.Injective σfun := fun r₁ r₂ h ↦ by
    apply e.injective; apply Subtype.ext; rw [← hσ_eq r₁, ← hσ_eq r₂, h]
  refine ⟨⟨σfun, hσ_inj⟩, ?_⟩
  let B : Matrix (Fin R) (Fin R) ℝ := Matrix.of fun r r' ↦ M r (σfun r')
  have hcol : LinearIndependent ℝ B.col := by
    have hfun : B.col = fun r' ↦ (e r').1 := funext fun r' ↦ funext fun r ↦ by
      change M r (σfun r') = (e r').1 r; rw [← hσ_eq r']; rfl
    rw [hfun]
    exact hs_basis.2.comp e e.injective
  have hrow : LinearIndependent ℝ Bᵀ.row := hcol
  have hunit : IsUnit Bᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det Bᵀ).1 (Matrix.linearIndependent_row_iff_isUnit.1 hrow)
  have hdetT : Bᵀ.det ≠ 0 := hunit.ne_zero
  rwa [Matrix.det_transpose] at hdetT

/-- **Unified real Cramer-rule locus bound**: if `S ⊆ (Fin D → ℝ) × (Fin L → ℝ)` is cut out by a
surjective polynomial system `A(u) *ᵥ v = 0` together with a rational auxiliary map
`y = yNum(u) / yDen(u)`, then `CoveredByDiff (closure S) (P + (D - R))`. -/
lemma coveredByDiff_closure_kernel_rational_locus {P R D L : ℕ}
    (A : Matrix (Fin R) (Fin D) (MvPolynomial (Fin P) ℝ))
    (yNum : Fin L → MvPolynomial (Fin P) ℝ) (yDen : MvPolynomial (Fin P) ℝ)
    (S : Set ((Fin D → ℝ) × (Fin L → ℝ)))
    (hS : ∀ p ∈ S, ∃ u : Fin P → ℝ,
      MvPolynomial.aeval u yDen ≠ 0 ∧
      Function.Surjective (A.map (MvPolynomial.aeval u)).mulVec ∧
      (A.map (MvPolynomial.aeval u)) *ᵥ p.1 = 0 ∧
      ∀ l : Fin L, p.2 l = MvPolynomial.aeval u (yNum l) / MvPolynomial.aeval u yDen) :
    CoveredByDiff (closure S) (P + (D - R)) := by
  classical
  by_cases hEmpty : S = ∅
  · rw [hEmpty, closure_empty]; exact coveredByDiff_empty _ _
  · obtain ⟨p₀, hp₀⟩ := Set.nonempty_iff_ne_empty.2 hEmpty
    obtain ⟨u₀, _, hsurj₀, _, _⟩ := hS p₀ hp₀
    have hRD : R ≤ D := by
      have hle := LinearMap.finrank_le_finrank_of_surjective
        (f := (A.map (MvPolynomial.aeval u₀)).mulVecLin) hsurj₀
      simpa [Module.finrank_fin_fun] using hle
    let eDL : (Fin (D + L) → ℝ) ≃L[ℝ] ((Fin D → ℝ) × (Fin L → ℝ)) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun z ↦ (fun c ↦ z (Fin.castAdd L c), fun l ↦ z (Fin.natAdd D l))
          invFun := fun p ↦ Fin.append p.1 p.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun z ↦ funext fun k ↦ by
            refine Fin.addCases (fun c ↦ ?_) (fun l ↦ ?_) k
            · simp [Fin.append_left]
            · simp [Fin.append_right]
          right_inv := fun ⟨v, y⟩ ↦ Prod.ext
            (funext fun c ↦ by simp [Fin.append_left])
            (funext fun l ↦ by simp [Fin.append_right]) }
    let liftU : MvPolynomial (Fin P) ℝ →ₐ[ℝ] MvPolynomial (Fin (P + (D - R))) ℝ :=
      MvPolynomial.rename (Fin.castAdd (D - R))
    have hpiece : ∀ σ : Fin R ↪ Fin D, ∃ T : Set ((Fin D → ℝ) × (Fin L → ℝ)),
        CoveredByDiff (closure T) (P + (D - R)) ∧
        ∀ p ∈ S, (∃ u : Fin P → ℝ,
          MvPolynomial.aeval u yDen ≠ 0 ∧
          (Matrix.of fun r r' : Fin R ↦ MvPolynomial.aeval u (A r (σ r'))).det ≠ 0 ∧
          (A.map (MvPolynomial.aeval u)) *ᵥ p.1 = 0 ∧
          ∀ l : Fin L, p.2 l = MvPolynomial.aeval u (yNum l) / MvPolynomial.aeval u yDen) →
        p ∈ T := by
      intro σ
      let Iσ : Finset (Fin D) := Finset.univ.image σ
      have hcardI : Iσ.card = R := by
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]
      let Jσ : Finset (Fin D) := Finset.univ \ Iσ
      have hcardJ : Jσ.card = D - R := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Iσ), Finset.card_univ,
          Fintype.card_fin, hcardI]
      let τ : Fin (D - R) ≃ ↥Jσ :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardJ])).symm
      let Bσ : Matrix (Fin R) (Fin R) (MvPolynomial (Fin P) ℝ) :=
        Matrix.of fun r r' ↦ A r (σ r')
      let Δσ : MvPolynomial (Fin P) ℝ := Bσ.det
      let Qσ : MvPolynomial (Fin (P + (D - R))) ℝ := liftU (Δσ * yDen)
      let Pv : Fin D → MvPolynomial (Fin (P + (D - R))) ℝ := fun c ↦
        if hc : c ∈ Iσ then
          (let r := Classical.choose (Finset.mem_image.1 hc);
           -(∑ r' : Fin R, ∑ s : Fin (D - R),
             liftU (Bσ.adjugate r r' * A r' (τ s).1 * yDen) *
               MvPolynomial.X (Fin.natAdd P s)))
        else
          (let s := τ.symm ⟨c, Finset.mem_sdiff.2 ⟨Finset.mem_univ c, hc⟩⟩;
           Qσ * MvPolynomial.X (Fin.natAdd P s))
      let Py : Fin L → MvPolynomial (Fin (P + (D - R))) ℝ := fun l ↦ liftU (Δσ * yNum l)
      let Ptot : Fin (D + L) → MvPolynomial (Fin (P + (D - R))) ℝ := Fin.append Pv Py
      let T : Set ((Fin D → ℝ) × (Fin L → ℝ)) :=
        (fun z : Fin (P + (D - R)) → ℝ ↦
          eDL (fun k : Fin (D + L) ↦ MvPolynomial.aeval z (Ptot k) / MvPolynomial.aeval z Qσ)) ''
          { z | MvPolynomial.aeval z Qσ ≠ 0 }
      refine ⟨T, coveredByDiff_closure_real_rational_image_equiv eDL Ptot Qσ, ?_⟩
      rintro ⟨v, y⟩ _ ⟨u, hyDen, hdet, hker, hy⟩
      let w : Fin (D - R) → ℝ := fun s ↦ v (τ s).1
      let z : Fin (P + (D - R)) → ℝ := Fin.append u w
      have hlU : ∀ f : MvPolynomial (Fin P) ℝ, MvPolynomial.aeval z (liftU f) =
          MvPolynomial.aeval u f := fun f ↦ by
        rw [MvPolynomial.aeval_rename]
        have hcomp : z ∘ Fin.castAdd (D - R) = u := funext fun i ↦ Fin.append_left u w i
        rw [hcomp]
      let Bu : Matrix (Fin R) (Fin R) ℝ := Bσ.map (MvPolynomial.aeval u)
      have hBu_eq : Bu = Matrix.of fun r r' : Fin R ↦ MvPolynomial.aeval u (A r (σ r')) := rfl
      have hdet_eq : MvPolynomial.aeval u Δσ = Bu.det := by
        simpa [Δσ, Bu] using (RingHom.map_det (MvPolynomial.aeval u).toRingHom Bσ)
      have hdet0 : MvPolynomial.aeval u Δσ ≠ 0 := by rwa [hdet_eq, hBu_eq]
      have hQ_val :
          MvPolynomial.aeval z Qσ = MvPolynomial.aeval u Δσ * MvPolynomial.aeval u yDen := by
        rw [hlU, map_mul]
      have hQ_ne : MvPolynomial.aeval z Qσ ≠ 0 := by rw [hQ_val]; exact mul_ne_zero hdet0 hyDen
      refine ⟨z, hQ_ne, ?_⟩
      apply Prod.ext
      · ext c
        change MvPolynomial.aeval z (Ptot (Fin.castAdd L c)) / MvPolynomial.aeval z Qσ = v c
        rw [show Ptot (Fin.castAdd L c) = Pv c from Fin.append_left Pv Py c]
        by_cases hc : c ∈ Iσ
        · let r := Classical.choose (Finset.mem_image.1 hc)
          have hr_eq : σ r = c := (Classical.choose_spec (Finset.mem_image.1 hc)).2
          have hPv : Pv c = -(∑ r' : Fin R, ∑ s : Fin (D - R),
              liftU (Bσ.adjugate r r' * A r' (τ s).1 * yDen) *
                MvPolynomial.X (Fin.natAdd P s)) := dite_eq_left hc
          rw [hPv, map_neg, map_sum]
          have hker_split : ∀ r' : Fin R,
              (Bu *ᵥ (v ∘ σ)) r' =
                -(∑ s : Fin (D - R), MvPolynomial.aeval u (A r' (τ s).1) * w s) := by
            intro r'
            have hrow : ∑ d : Fin D, MvPolynomial.aeval u (A r' d) * v d = 0 := by
              simpa [Matrix.mulVec, dotProduct] using congrFun hker r'
            have hdisj : Disjoint Iσ Jσ := Finset.disjoint_sdiff
            have hunion : Iσ ∪ Jσ = Finset.univ :=
              Finset.union_sdiff_of_subset (Finset.subset_univ Iσ)
            rw [← hunion, Finset.sum_union hdisj] at hrow
            have hsumI : ∑ d ∈ Iσ, MvPolynomial.aeval u (A r' d) * v d = (Bu *ᵥ (v ∘ σ)) r' := by
              rw [Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
              rfl
            have hsumJ : ∑ d ∈ Jσ, MvPolynomial.aeval u (A r' d) * v d =
                ∑ s : Fin (D - R), MvPolynomial.aeval u (A r' (τ s).1) * w s := by
              rw [Equiv.sum_comp τ (fun x : ↥Jσ ↦ MvPolynomial.aeval u (A r' x.1) * v x.1),
                Finset.univ_eq_attach]
              exact (Finset.sum_attach Jσ (fun d ↦ MvPolynomial.aeval u (A r' d) * v d)).symm
            rw [hsumI, hsumJ] at hrow
            linarith
          have hadj_mul : Bu.det * v (σ r) =
              -(∑ r' : Fin R, Bu.adjugate r r' *
                ∑ s : Fin (D - R), MvPolynomial.aeval u (A r' (τ s).1) * w s) := by
            have h1 := congrFun (congrArg (fun M : Matrix (Fin R) (Fin R) ℝ ↦ M *ᵥ (v ∘ σ))
              (Matrix.adjugate_mul Bu)) r
            rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
              ← Matrix.mulVec_mulVec] at h1
            change Bu.det * (v ∘ σ) r = _
            rw [← h1]
            change ∑ r' : Fin R, Bu.adjugate r r' * (Bu *ᵥ (v ∘ σ)) r' = _
            simp only [hker_split, mul_neg, Finset.sum_neg_distrib]
          have hnum : -(∑ r' : Fin R, MvPolynomial.aeval z (∑ s : Fin (D - R),
              liftU (Bσ.adjugate r r' * A r' (τ s).1 * yDen) *
                MvPolynomial.X (Fin.natAdd P s))) =
              (Bu.det * MvPolynomial.aeval u yDen) * v (σ r) := by
            have hadj_map : ∀ r' : Fin R,
                MvPolynomial.aeval u (Bσ.adjugate r r') = Bu.adjugate r r' := fun r' ↦ by
              have hm := RingHom.map_adjugate (MvPolynomial.aeval u).toRingHom Bσ
              exact congrFun (congrFun hm r) r'
            have hterm : ∀ r' : Fin R, MvPolynomial.aeval z (∑ s : Fin (D - R),
                liftU (Bσ.adjugate r r' * A r' (τ s).1 * yDen) *
                  MvPolynomial.X (Fin.natAdd P s)) =
                (Bu.adjugate r r' * ∑ s : Fin (D - R), MvPolynomial.aeval u (A r' (τ s).1) * w s) *
                  MvPolynomial.aeval u yDen := fun r' ↦ by
              rw [map_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [map_mul, hlU, map_mul, map_mul, hadj_map r', MvPolynomial.aeval_X,
                show z (Fin.natAdd P s) = w s from Fin.append_right u w s]
              ring
            simp_rw [hterm, ← Finset.sum_mul, ← neg_mul, ← hadj_mul]
            ring
          rw [hnum, hQ_val, hdet_eq, hr_eq]
          have hnz : Bu.det * MvPolynomial.aeval u yDen ≠ 0 := by
            rw [← hdet_eq]; exact mul_ne_zero hdet0 hyDen
          exact mul_div_cancel_left₀ (v c) hnz
        · let s := τ.symm ⟨c, Finset.mem_sdiff.2 ⟨Finset.mem_univ c, hc⟩⟩
          have hPv : Pv c = Qσ * MvPolynomial.X (Fin.natAdd P s) := dite_eq_right hc
          rw [hPv, map_mul, MvPolynomial.aeval_X,
            show z (Fin.natAdd P s) = w s from Fin.append_right u w s]
          have hτs : (τ s).1 = c := congrArg Subtype.val (τ.apply_symm_apply _)
          rw [mul_div_cancel_left₀ _ hQ_ne]
          change v (τ s).1 = v c
          rw [hτs]
      · ext l
        change MvPolynomial.aeval z (Ptot (Fin.natAdd D l)) / MvPolynomial.aeval z Qσ = y l
        rw [show Ptot (Fin.natAdd D l) = Py l from Fin.append_right Pv Py l,
          hlU, map_mul, hQ_val, mul_div_mul_left _ _ hdet0]
        exact (hy l).symm
    choose T hTcov hTmem using hpiece
    have hSsub : S ⊆ ⋃ σ : Fin R ↪ Fin D, T σ := by
      intro p hp
      obtain ⟨u, hyDen, hsurj, hker, hy⟩ := hS p hp
      obtain ⟨σ, hdet⟩ := exists_pivot_submatrix_det_ne_zero _ hsurj
      exact Set.mem_iUnion.2 ⟨σ, hTmem σ p hp ⟨u, hyDen, hdet, hker, hy⟩⟩
    have hcl_sub : closure S ⊆ ⋃ σ : Fin R ↪ Fin D, closure (T σ) :=
      closure_minimal (hSsub.trans (Set.iUnion_mono fun _ ↦ subset_closure))
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    exact (CoveredByDiff.iUnion hTcov).mono hcl_sub

/-- Real coordinate equivalence `(Fin (Fintype.card ι * 2) → ℝ) ≃L[ℝ] (ι → ℂ)`. -/
private def complexFunRealEquiv (ι : Type 0) [Fintype ι] :
    (Fin (Fintype.card ι * 2) → ℝ) ≃L[ℝ] (ι → ℂ) :=
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e2 : Fin (Fintype.card ι) × Fin 2 ≃ Fin (Fintype.card ι * 2) := finProdFinEquiv
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i ↦ ⟨x (e2 (eι i, 0)), x (e2 (eι i, 1))⟩
      invFun := fun v k ↦
        let p := e2.symm k
        if p.2 = 0 then (v (eι.symm p.1)).re else (v (eι.symm p.1)).im
      map_add' := fun x y ↦ funext fun i ↦ Complex.ext rfl rfl
      map_smul' := fun r x ↦ funext fun i ↦ Complex.ext (by simp) (by simp)
      left_inv := fun x ↦ funext fun k ↦ by
        rcases hs : e2.symm k with ⟨a, b⟩
        have hk : e2 (a, b) = k := by rw [← hs, e2.apply_symm_apply]
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · simp [hs, hk]
        · have hb' : b' = 0 := Subsingleton.elim b' 0
          subst hb'
          have hk1 : e2 (a, 1) = k := hk
          simp [hs, hk1]
      right_inv := fun v ↦ funext fun i ↦ by
        apply Complex.ext <;> simp [e2.symm_apply_apply] }

private lemma complexFunRealEquiv_symm_apply (ι : Type 0) [Fintype ι] (v : ι → ℂ)
    (k : Fin (Fintype.card ι * 2)) :
    (complexFunRealEquiv ι).symm v k =
      let p := finProdFinEquiv.symm k
      if p.2 = 0 then (v ((Fintype.equivFin ι).symm p.1)).re
      else (v ((Fintype.equivFin ι).symm p.1)).im := rfl

/-- **Complex-polynomial kernel locus bound** over arbitrary finite index types: if
`S ⊆ (ι → ℂ) × (LIdx → ℝ)` is cut out by surjective complex linear equations `C(u) * c = 0` and
rational `y = yNum(u) / yDen(u)`, then
`CoveredByDiff (closure S) (Fintype.card PIdx + (2 * Fintype.card ι - 2 * Fintype.card RIdx))`. -/
lemma coveredByDiff_closure_complex_kernel_rational_locus
    {ι PIdx RIdx LIdx : Type 0} [Fintype ι] [Fintype PIdx] [Fintype RIdx] [Fintype LIdx]
    (C : RIdx → ι → CPoly PIdx)
    (yNum : LIdx → MvPolynomial PIdx ℝ) (yDen : MvPolynomial PIdx ℝ)
    (S : Set ((ι → ℂ) × (LIdx → ℝ)))
    (hS : ∀ p ∈ S, ∃ u : PIdx → ℝ,
      MvPolynomial.aeval u yDen ≠ 0 ∧
      Function.Surjective (fun c : ι → ℂ ↦ fun r : RIdx ↦ ∑ i : ι, cpolyEval u (C r i) * c i) ∧
      (∀ r : RIdx, ∑ i : ι, cpolyEval u (C r i) * p.1 i = 0) ∧
      (∀ l : LIdx, p.2 l = MvPolynomial.aeval u (yNum l) / MvPolynomial.aeval u yDen)) :
    CoveredByDiff (closure S)
      (Fintype.card PIdx + (2 * Fintype.card ι - 2 * Fintype.card RIdx)) := by
  classical
  let eP : PIdx ≃ Fin (Fintype.card PIdx) := Fintype.equivFin PIdx
  let eR : RIdx ≃ Fin (Fintype.card RIdx) := Fintype.equivFin RIdx
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eL : LIdx ≃ Fin (Fintype.card LIdx) := Fintype.equivFin LIdx
  let eR2 : Fin (Fintype.card RIdx) × Fin 2 ≃ Fin (Fintype.card RIdx * 2) := finProdFinEquiv
  let eι2 : Fin (Fintype.card ι) × Fin 2 ≃ Fin (Fintype.card ι * 2) := finProdFinEquiv
  let renP : MvPolynomial PIdx ℝ →ₐ[ℝ] MvPolynomial (Fin (Fintype.card PIdx)) ℝ :=
    MvPolynomial.rename eP
  let A : Matrix (Fin (Fintype.card RIdx * 2)) (Fin (Fintype.card ι * 2))
      (MvPolynomial (Fin (Fintype.card PIdx)) ℝ) :=
    Matrix.of fun r₂ c₂ ↦
      let rp := eR2.symm r₂; let cp := eι2.symm c₂
      let ent := C (eR.symm rp.1) (eι.symm cp.1)
      if rp.2 = 0 then
        if cp.2 = 0 then renP ent.1 else -(renP ent.2)
      else
        if cp.2 = 0 then renP ent.2 else renP ent.1
  let yNum' : Fin (Fintype.card LIdx) → MvPolynomial (Fin (Fintype.card PIdx)) ℝ :=
    fun l ↦ renP (yNum (eL.symm l))
  let yDen' : MvPolynomial (Fin (Fintype.card PIdx)) ℝ := renP yDen
  let eLlin : (Fin (Fintype.card LIdx) → ℝ) ≃L[ℝ] (LIdx → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.funCongrLeft ℝ ℝ eL)
  let eProd : ((Fin (Fintype.card ι * 2) → ℝ) × (Fin (Fintype.card LIdx) → ℝ)) ≃L[ℝ]
      ((ι → ℂ) × (LIdx → ℝ)) :=
    (complexFunRealEquiv ι).prodCongr eLlin
  let S' : Set ((Fin (Fintype.card ι * 2) → ℝ) × (Fin (Fintype.card LIdx) → ℝ)) :=
    eProd.symm '' S
  have hmul_eq : ∀ (u : PIdx → ℝ) (c : ι → ℂ),
      (A.map (MvPolynomial.aeval (u ∘ eP.symm))) *ᵥ ((complexFunRealEquiv ι).symm c) =
        (complexFunRealEquiv RIdx).symm (fun r : RIdx ↦ ∑ i : ι, cpolyEval u (C r i) * c i) := by
    intro u c
    have hren : ∀ f : MvPolynomial PIdx ℝ,
        MvPolynomial.aeval (u ∘ eP.symm) (renP f) = MvPolynomial.aeval u f := fun f ↦ by
      rw [MvPolynomial.aeval_rename]
      have hcomp : (u ∘ eP.symm) ∘ eP = u := funext fun x ↦ congrArg u (eP.symm_apply_apply x)
      rw [hcomp]
    ext r₂
    rcases hrs : eR2.symm r₂ with ⟨ra, rb⟩
    change ∑ c₂ : Fin (Fintype.card ι * 2),
        MvPolynomial.aeval (u ∘ eP.symm) (A r₂ c₂) * ((complexFunRealEquiv ι).symm c c₂) = _
    rw [← Equiv.sum_comp eι2, Fintype.sum_prod_type]
    have hsum_i : ∀ a : Fin (Fintype.card ι),
        ∑ b : Fin 2, MvPolynomial.aeval (u ∘ eP.symm) (A r₂ (eι2 (a, b))) *
          ((complexFunRealEquiv ι).symm c (eι2 (a, b))) =
        if rb = 0 then (cpolyEval u (C (eR.symm ra) (eι.symm a)) * c (eι.symm a)).re
        else (cpolyEval u (C (eR.symm ra) (eι.symm a)) * c (eι.symm a)).im := fun a ↦ by
      rw [Fin.sum_univ_two]
      have h0 : finProdFinEquiv.symm (eι2 (a, 0)) = (a, 0) := eι2.symm_apply_apply (a, 0)
      have h1 : finProdFinEquiv.symm (eι2 (a, 1)) = (a, 1) := eι2.symm_apply_apply (a, 1)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rcases Fin.eq_zero_or_eq_succ rb with rfl | ⟨rb', rfl⟩
      · simp only [A, Matrix.of_apply, hrs, complexFunRealEquiv_symm_apply, eι2.symm_apply_apply,
          h0, h1, ↓reduceIte, h10, map_neg, hren, cpolyEval, Complex.mul_re, eι]
        ring
      · have hrb' : rb' = 0 := Subsingleton.elim rb' 0
        subst hrb'
        simp only [A, Matrix.of_apply, hrs, complexFunRealEquiv_symm_apply, eι2.symm_apply_apply,
          h0, h1, ↓reduceIte, h10, Fin.succ_ne_zero, hren, cpolyEval, Complex.mul_im, eι]
        ring
    simp_rw [hsum_i]
    rw [Equiv.sum_comp eι.symm (fun i ↦
      if rb = 0 then (cpolyEval u (C (eR.symm ra) i) * c i).re
      else (cpolyEval u (C (eR.symm ra) i) * c i).im)]
    rcases Fin.eq_zero_or_eq_succ rb with rfl | ⟨rb', rfl⟩
    · simp [complexFunRealEquiv_symm_apply, eR2, eR, hrs, Complex.re_sum]
    · have hrb' : rb' = 0 := Subsingleton.elim rb' 0
      subst hrb'
      simp [complexFunRealEquiv_symm_apply, eR2, eR, hrs, Complex.im_sum]
  have hS' : ∀ q ∈ S', ∃ u' : Fin (Fintype.card PIdx) → ℝ,
      MvPolynomial.aeval u' yDen' ≠ 0 ∧
      Function.Surjective (A.map (MvPolynomial.aeval u')).mulVec ∧
      (A.map (MvPolynomial.aeval u')) *ᵥ q.1 = 0 ∧
      ∀ l : Fin (Fintype.card LIdx),
        q.2 l = MvPolynomial.aeval u' (yNum' l) / MvPolynomial.aeval u' yDen' := by
    rintro _ ⟨p, hpS, rfl⟩
    obtain ⟨u, hyDen, hsurj, hker, hy⟩ := hS p hpS
    have hren : ∀ f : MvPolynomial PIdx ℝ,
        MvPolynomial.aeval (u ∘ eP.symm) (renP f) = MvPolynomial.aeval u f := fun f ↦ by
      rw [MvPolynomial.aeval_rename]
      have hcomp : (u ∘ eP.symm) ∘ eP = u := funext fun x ↦ congrArg u (eP.symm_apply_apply x)
      rw [hcomp]
    refine ⟨u ∘ eP.symm, by rwa [hren], ?_, ?_, ?_⟩
    · intro w
      obtain ⟨c, hc⟩ := hsurj (complexFunRealEquiv RIdx w)
      refine ⟨(complexFunRealEquiv ι).symm c, ?_⟩
      dsimp only at hc
      rw [hmul_eq u c, hc, (complexFunRealEquiv RIdx).symm_apply_apply]
    · change (A.map (MvPolynomial.aeval (u ∘ eP.symm))) *ᵥ ((complexFunRealEquiv ι).symm p.1) = 0
      rw [hmul_eq u p.1]
      have h0 : (fun r : RIdx ↦ ∑ i : ι, cpolyEval u (C r i) * p.1 i) = 0 := funext hker
      rw [h0, map_zero]
    · intro l
      change p.2 (eL.symm l) = _
      rw [hren, hren, hy (eL.symm l)]
  have hcov' := coveredByDiff_closure_kernel_rational_locus A yNum' yDen' S' hS'
  have hdim : Fintype.card PIdx + (Fintype.card ι * 2 - Fintype.card RIdx * 2) =
      Fintype.card PIdx + (2 * Fintype.card ι - 2 * Fintype.card RIdx) := by
    rw [mul_comm (Fintype.card ι) 2, mul_comm (Fintype.card RIdx) 2]
  rw [hdim] at hcov'
  have himg : S = eProd.toHomeomorph '' S' := by
    ext p; simp [S']
  rw [himg, ← eProd.toHomeomorph.image_closure S']
  exact hcov'.image_continuousLinearMap eProd.toContinuousLinearMap

end KernelRationalLocus

end AlgebraicGeometry
