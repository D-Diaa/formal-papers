module

public import PaperLib.Geometry.Toric.FultonSubdivision
public import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.ZetaValues

/-!
# Brion–Vergne Lattice-Cone Todd Series and Primitive Localization

This module develops the algebraic and complex-analytic theory of Brion–Vergne Todd series and
normalized Todd functions on ordered simplicial lattice cones `C : LatticeCone n n`, their
analytic Taylor expansion, the $\mathfrak{S}_q$-primitive polynomial submonoid and Gauss
integrality lemma, and shared-facet pole cancellation.

## Main declarations

- `TauCeti.Toric.toddFactorComplex`, `TauCeti.Toric.coneToddComplex`,
  `TauCeti.Toric.normalizedToddComplex`, `TauCeti.Toric.normalizedToddComplex_eq_inv_det_mul_sum`:
  univariate complex Todd factor $z / (1 - u e^{-z})$, cone Todd series $\mathrm{Todd}_C$, and
  normalized meromorphic Todd function $S(C)(y)$.
- `TauCeti.Toric.IsDualLatticeInt`, `TauCeti.Toric.coneToddCoeff`, `TauCeti.Toric.coneToddPoly`,
  `TauCeti.Toric.nonsingularToddPoly`, `TauCeti.Toric.dualLinearFormRat`,
  `TauCeti.Toric.toddPolyFunctionT`, `TauCeti.Toric.toddRatFunctionS`: exact rational Todd
  coefficients, homogeneous $N$-th Todd polynomials $\mathrm{Todd}_C^N$ and $\mathrm{Todd}^N$,
  coordinate-free polynomial $T^N(C)$ and rational function $S^N(C)$, `GL_n(ℤ)`-invariance,
  nonsingular evaluation, alternating ray-permutation law, universal denominator clearing, and
  coordinate-change compatibility.
- `TauCeti.Toric.hasSum_coneToddPoly_eq_coneToddComplex`,
  `TauCeti.Toric.hasSum_toddPolyFunctionT_eq_coneToddComplex`: analytic Taylor expansion of
  `coneToddComplex` and `toddPolyFunctionT` along dual-basis coordinates.
- `MvPolynomial.isCoprimeContent`, `MvPolynomial.primitiveModSubmonoid`,
  `MvPolynomial.int_of_mem_primitiveModSubmonoid_and_pow_dvd`,
  `TauCeti.Toric.toddRatFunctionS_add_sharedFacet_no_pole`: $\mathfrak{S}_q$-primitive polynomial
  submonoid, Gauss integrality lemma, and shared-facet pole cancellation.
-/

@[expose] public section

namespace TauCeti.Toric

open Finset MvPolynomial

/-! ### 1. Complex Todd generating functions -/

section ComplexTodd

/-- Univariate complex Todd factor `z / (1 - u * exp (-z))`, extended continuously at `z = 0` by
`1` when `u = 1` and `0` when `u ≠ 1`. -/
noncomputable def toddFactorComplex (u z : ℂ) : ℂ :=
  if z = 0 then (if u = 1 then 1 else 0) else z / (1 - u * Complex.exp (-z))

theorem toddFactorComplex_def (u z : ℂ) :
    toddFactorComplex u z =
      if z = 0 then (if u = 1 then 1 else 0) else z / (1 - u * Complex.exp (-z)) := rfl

@[simp, grind =]
theorem toddFactorComplex_zero_one : toddFactorComplex 1 0 = 1 := by simp [toddFactorComplex]

@[simp, grind =]
theorem toddFactorComplex_zero_of_ne_one {u : ℂ} (hu : u ≠ 1) : toddFactorComplex u 0 = 0 := by
  simp [toddFactorComplex, hu]

theorem toddFactorComplex_of_ne_zero (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    toddFactorComplex u z = z / (1 - u * Complex.exp (-z)) := by simp [toddFactorComplex, hz]

/-- Complex Todd series `Todd_C(x₁, …, x_n) = ∑_{γ ∈ Γ_C} ∏_i toddFactorComplex (χ_i(γ)) (x_i)`
of an ordered `n`-simplicial lattice cone `C` (and `0` when `C` is degenerate). -/
noncomputable def coneToddComplex {n : ℕ} (C : LatticeCone n n) (x : Fin n → ℂ) : ℂ :=
  @dite _ C.IsNondegenerate (Classical.propDecidable _)
    (fun hC ↦
      have : Finite C.QuotientGroup := C.finite_quotientGroup hC
      @Finset.sum C.QuotientGroup ℂ _ (@Fintype.ofFinite C.QuotientGroup this).elems
        fun γ ↦ ∏ i : Fin n, toddFactorComplex (C.coneCharQuot hC γ i) (x i))
    (fun _ ↦ 0)

theorem coneToddComplex_of_not_isNondegenerate {n : ℕ} {C : LatticeCone n n}
    (hC : ¬ C.IsNondegenerate) (x : Fin n → ℂ) : coneToddComplex C x = 0 := by
  unfold coneToddComplex; rw [dite_eq_right hC]

theorem coneToddComplex_eq_sum {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    [Fintype C.QuotientGroup] (x : Fin n → ℂ) :
    coneToddComplex C x =
      ∑ γ : C.QuotientGroup, ∏ i : Fin n, toddFactorComplex (C.coneCharQuot hC γ i) (x i) := by
  unfold coneToddComplex; rw [dite_eq_left hC]
  exact Finset.sum_congr (by ext γ; simp [Fintype.complete]) fun _ _ ↦ rfl

/-- Complex normalized Todd function `S(C)(y)` on `ℂ^n`: for nondegenerate `C`,
`S(C)(y) = Todd_C(⟨v_1^*, y⟩, …, ⟨v_n^*, y⟩) / (det M_C · ∏_i ⟨v_i^*, y⟩)`, and `0` when `C` is
degenerate. -/
noncomputable def normalizedToddComplex {n : ℕ} (C : LatticeCone n n) (y : Fin n → ℂ) : ℂ :=
  @ite _ C.IsNondegenerate (Classical.propDecidable _)
    (coneToddComplex C (fun i ↦ ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r) /
      ((C.det : ℂ) * ∏ i : Fin n, ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r))
    0

theorem normalizedToddComplex_of_not_isNondegenerate {n : ℕ} {C : LatticeCone n n}
    (hC : ¬ C.IsNondegenerate) (y : Fin n → ℂ) : normalizedToddComplex C y = 0 := by
  unfold normalizedToddComplex; rw [ite_eq_right hC]

/-- Away from the facet hyperplanes `⟨v_i^*, y⟩ = 0`, `normalizedToddComplex C y` simplifies to
`(det M_C)⁻¹ * ∑_{γ ∈ Γ_C} ∏_i (1 - χ_i(γ) exp(-⟨v_i^*, y⟩))⁻¹`. -/
theorem normalizedToddComplex_eq_inv_det_mul_sum {n : ℕ} {C : LatticeCone n n}
    (hC : C.IsNondegenerate) [Fintype C.QuotientGroup] {y : Fin n → ℂ}
    (hy : ∀ i : Fin n, ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r ≠ 0) :
    normalizedToddComplex C y =
      (C.det : ℂ)⁻¹ * ∑ γ : C.QuotientGroup,
        ∏ i : Fin n,
          (1 - C.coneCharQuot hC γ i *
            Complex.exp (-(∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r)))⁻¹ := by
  set x : Fin n → ℂ := fun i ↦ ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r
  have hprod_ne : (∏ i : Fin n, x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hy i
  unfold normalizedToddComplex; rw [ite_eq_left hC, coneToddComplex_eq_sum hC]
  have hnum : (∑ γ : C.QuotientGroup,
        ∏ i : Fin n, toddFactorComplex (C.coneCharQuot hC γ i) (x i)) =
      (∏ i : Fin n, x i) * ∑ γ : C.QuotientGroup,
        ∏ i : Fin n, (1 - C.coneCharQuot hC γ i * Complex.exp (-x i))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [toddFactorComplex_of_ne_zero _ (hy i), div_eq_mul_inv]
  change (∑ γ : C.QuotientGroup, ∏ i : Fin n, toddFactorComplex (C.coneCharQuot hC γ i) (x i)) /
      ((C.det : ℂ) * ∏ i : Fin n, x i) =
    (C.det : ℂ)⁻¹ * ∑ γ : C.QuotientGroup, ∏ i : Fin n,
      (1 - C.coneCharQuot hC γ i * Complex.exp (-x i))⁻¹
  rw [hnum, div_eq_mul_inv, mul_inv, mul_left_comm, mul_assoc (∏ i, x i),
    mul_comm (∑ γ, _) (∏ i, x i)⁻¹, ← mul_assoc (∏ i, x i), mul_inv_cancel₀ hprod_ne, one_mul]

end ComplexTodd

/-! ### 2. Rational Todd coefficients, homogeneous Todd polynomials, and `S^N(C)` -/

section AlgebraicTodd

/-- Dual-lattice integrality condition for an exponent tuple `a : Fin n → Fin q`:
`∑_i a_i v_i^* ∈ ℤ^n`. -/
def IsDualLatticeInt {n q : ℕ} (C : LatticeCone n n) (a : Fin n → Fin q) : Prop :=
  ∀ r : Fin n, ∃ z : ℤ, (∑ i : Fin n, ((a i : ℕ) : ℚ) * C.dualBasisRat i r) = (z : ℚ)

@[simp, grind =]
theorem isDualLatticeInt_iff {n q : ℕ} (C : LatticeCone n n) (a : Fin n → Fin q) :
    IsDualLatticeInt C a ↔
      ∀ r : Fin n, ∃ z : ℤ, (∑ i : Fin n, ((a i : ℕ) : ℚ) * C.dualBasisRat i r) = (z : ℚ) :=
  Iff.rfl

/-- Non-vacuity and non-tautology witness for `IsDualLatticeInt` on `dedekindCone 2 ![1]`. -/
theorem exists_isDualLatticeInt_and_not :
    let C := dedekindCone 2 ![1] (by omega)
      (fun i ↦ by fin_cases i; exact isCoprime_one_left) (by omega)
    (∃ a : Fin 2 → Fin 2, IsDualLatticeInt C a) ∧
      (∃ a : Fin 2 → Fin 2, ¬ IsDualLatticeInt C a) := by
  intro C
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ ⟨0, by simp⟩⟩, ⟨![0, 1], fun h ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ := h 1; rw [Fin.sum_univ_two] at hz
  change ((0 : Fin 2) : ℚ) * C.dualBasisRat 0 1 +
    ((1 : Fin 2) : ℚ) * C.dualBasisRat 1 1 = (z : ℚ) at hz
  have hd : C.dualBasisRat 1 1 = 1 / 2 := by
    change (dedekindCone 2 ![1] _ _ _).dualBasisRat (Fin.last 1) (Fin.last 1) = 1 / 2
    rw [dualBasisRat_dedekindCone, dedekindDualRay_last, Pi.single_eq_same]; norm_num
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add,
    hd] at hz
  have hZ : (1 : ℤ) = 2 * z := Int.cast_injective (α := ℚ) (by push_cast; linarith)
  omega

/-- Exact rational Todd Taylor coefficient `S_r(C) ∈ ℚ` of an `n`-simplicial lattice cone `C`
for a multi-index `r : Fin n → ℕ`, defined purely over `ℚ` by
`(-1)^|r| * q^(|r| - n + 1) * ∑_{a ∈ (Fin q)^n, ∑ a_i v_i^* ∈ ℤ^n} ∏_i B_{r_i}(a_i / q)`
with `q = |det M_C|` (and `0` when `C` is degenerate). -/
noncomputable def coneToddCoeff {n : ℕ} (C : LatticeCone n n) (r : Fin n → ℕ) : ℚ :=
  @ite _ C.IsNondegenerate (Classical.propDecidable _)
    ((-1 : ℚ) ^ (∑ i : Fin n, r i) *
      (C.det.natAbs : ℚ) ^ (((∑ i : Fin n, r i : ℕ) : ℤ) - (n : ℤ) + 1) *
      ∑ a ∈ @Finset.filter (Fin n → Fin C.det.natAbs) (IsDualLatticeInt C)
          (Classical.decPred _) Finset.univ,
        ∏ i : Fin n, (Polynomial.bernoulli (r i)).eval (((a i : ℕ) : ℚ) / (C.det.natAbs : ℚ)))
    0

theorem coneToddCoeff_of_not_isNondegenerate {n : ℕ} {C : LatticeCone n n}
    (hC : ¬ C.IsNondegenerate) (r : Fin n → ℕ) : coneToddCoeff C r = 0 := by
  unfold coneToddCoeff; rw [ite_eq_right hC]

theorem coneToddCoeff_eq_of_isNondegenerate {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (r : Fin n → ℕ) [DecidablePred (IsDualLatticeInt C (q := C.det.natAbs))] :
    coneToddCoeff C r =
      (-1 : ℚ) ^ (∑ i : Fin n, r i) *
        (C.det.natAbs : ℚ) ^ (((∑ i : Fin n, r i : ℕ) : ℤ) - (n : ℤ) + 1) *
        ∑ a ∈ (Finset.univ : Finset (Fin n → Fin C.det.natAbs)).filter (IsDualLatticeInt C),
          ∏ i : Fin n,
            (Polynomial.bernoulli (r i)).eval (((a i : ℕ) : ℚ) / (C.det.natAbs : ℚ)) := by
  unfold coneToddCoeff; rw [ite_eq_left hC]
  exact congrArg _ (Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl)

private theorem dualBasisRat_smulGL {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    {C : LatticeCone n n} (hC : C.IsNondegenerate) (i r : Fin n) :
    (C.smulGL g).dualBasisRat i r = ∑ k : Fin n, C.dualBasisRat i k * ((g⁻¹).1 k r : ℚ) := by
  have hdetC : IsUnit C.ratMatrix.det := by
    rw [LatticeCone.det_ratMatrix, isUnit_iff_ne_zero]; exact Int.cast_ne_zero.2 hC
  let gQ : Matrix (Fin n) (Fin n) ℚ := g.1.map (Int.castRingHom ℚ)
  let gQinv : Matrix (Fin n) (Fin n) ℚ := (g⁻¹).1.map (Int.castRingHom ℚ)
  have hmul_g : gQinv * gQ = 1 := by
    have h1 : (g⁻¹).1 * g.1 = 1 := by exact_mod_cast Units.inv_mul g
    ext a b; simpa [gQ, gQinv, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun h1 a) b)
  have hmat : (C.smulGL g).ratMatrix = gQ * C.ratMatrix := by
    ext a b; simp [gQ, LatticeCone.ratMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hinv : (C.ratMatrix⁻¹ * gQinv) * (C.smulGL g).ratMatrix = 1 := by
    rw [hmat, ← Matrix.mul_assoc, Matrix.mul_assoc C.ratMatrix⁻¹, hmul_g, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hdetC]
  simpa [LatticeCone.dualBasisRat_apply, Matrix.mul_apply, gQinv] using
    congrFun (congrFun (Matrix.inv_eq_left_inv hinv) i) r

/-- `GL_n(ℤ)`-invariance of the rational Todd coefficients `coneToddCoeff`. -/
theorem coneToddCoeff_smulGL {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (C : LatticeCone n n) (r : Fin n → ℕ) :
    coneToddCoeff (C.smulGL g) r = coneToddCoeff C r := by
  classical
  by_cases hC : C.IsNondegenerate
  · have hCg : (C.smulGL g).IsNondegenerate := (C.isNondegenerate_smulGL g).2 hC
    have hq : (C.smulGL g).det.natAbs = C.det.natAbs := by
      rw [LatticeCone.det_smulGL, Int.natAbs_mul]
      rcases Int.isUnit_iff.1 g.det.isUnit with h | h <;> simp [h]
    rw [coneToddCoeff_eq_of_isNondegenerate hCg, coneToddCoeff_eq_of_isNondegenerate hC]
    have hpred {q : ℕ} (a : Fin n → Fin q) :
        IsDualLatticeInt (C.smulGL g) a ↔ IsDualLatticeInt C a := by
      refine ⟨fun h s ↦ ?_, fun h s ↦ ?_⟩
      · choose z hz using h; refine ⟨∑ u : Fin n, z u * g.1 u s, ?_⟩
        have hgmul : (g⁻¹).1 * g.1 = 1 := by exact_mod_cast Units.inv_mul g
        have hks (k : Fin n) : ∑ u : Fin n, ((g⁻¹).1 k u : ℚ) * (g.1 u s : ℚ) =
            if k = s then 1 else 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply] using
            congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hgmul k) s)
        have hsum : ∑ u : Fin n, (∑ i : Fin n, ((a i : ℕ) : ℚ) * (C.smulGL g).dualBasisRat i u) *
            (g.1 u s : ℚ) = ∑ i : Fin n, ((a i : ℕ) : ℚ) * C.dualBasisRat i s := by
          simp_rw [dualBasisRat_smulGL g hC, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
          have hinner (k : Fin n) : ∑ u : Fin n,
              ((a i : ℕ) : ℚ) * (C.dualBasisRat i k * ((g⁻¹).1 k u : ℚ)) * (g.1 u s : ℚ) =
              ((a i : ℕ) : ℚ) * C.dualBasisRat i k * (if k = s then 1 else 0) := by
            rw [← hks k, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
          simp_rw [hinner]; simp
        rw [← hsum]; push_cast; exact Finset.sum_congr rfl fun u _ ↦ by rw [hz u]
      · choose z hz using h; refine ⟨∑ k : Fin n, z k * (g⁻¹).1 k s, ?_⟩
        simp_rw [dualBasisRat_smulGL g hC, Finset.mul_sum]; rw [Finset.sum_comm]; push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hz k, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    let e : (Fin n → Fin (C.smulGL g).det.natAbs) ≃ (Fin n → Fin C.det.natAbs) :=
      Equiv.piCongrRight fun _ ↦ finCongr hq
    refine congrArg₂ (· * ·) (by rw [hq]) (Finset.sum_bij (fun a _ ↦ e a) (fun a ha ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h) (fun b hb ↦ ?_) fun a _ ↦ Finset.prod_congr rfl fun i _ ↦
        congrArg (Polynomial.bernoulli (r i)).eval
          (congrArg₂ (· / ·) (by simp [e]) (by exact_mod_cast hq)))
    · rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, (hpred _).1 fun s ↦ ?_⟩
      obtain ⟨z, hz⟩ := ha.2 s; exact ⟨z, by simpa [e] using hz⟩
    · rw [Finset.mem_filter] at hb
      refine ⟨e.symm b, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpred _).2 fun s ↦ ?_⟩,
        e.apply_symm_apply b⟩
      obtain ⟨z, hz⟩ := hb.2 s; exact ⟨z, by simpa [e] using hz⟩
  · have hCg : ¬ (C.smulGL g).IsNondegenerate := by rwa [C.isNondegenerate_smulGL g]
    rw [coneToddCoeff_of_not_isNondegenerate hCg, coneToddCoeff_of_not_isNondegenerate hC]

/-- For a nonsingular cone `C` (`|det M_C| = 1`), `coneToddCoeff C r = (-1)^|r| * B_r`. -/
theorem coneToddCoeff_of_isNonsingular {n : ℕ} {C : LatticeCone n n} (hC : C.IsNonsingular)
    (r : Fin n → ℕ) :
    coneToddCoeff C r = (-1 : ℚ) ^ (∑ i : Fin n, r i) * Bernoulli.multiIndexBernoulli r := by
  classical
  have hq : C.det.natAbs = 1 := by
    rw [LatticeCone.isNonsingular_iff] at hC
    exact Int.ofNat.inj (by simpa [Int.natCast_natAbs] using hC)
  rw [coneToddCoeff_eq_of_isNondegenerate hC.isNondegenerate, hq]
  have hfilt : (Finset.univ : Finset (Fin n → Fin 1)).filter (IsDualLatticeInt C) =
      {fun _ ↦ 0} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun i ↦ Subsingleton.elim _ _, fun ha s ↦ by subst ha; exact ⟨0, by simp⟩⟩
  rw [hfilt, Finset.sum_singleton]; simp [Bernoulli.multiIndexBernoulli_def]

private lemma coeff_sum_antidiagonalTuple_monomial {n N : ℕ} (f : (Fin n → ℕ) → ℚ)
    (d : Fin n →₀ ℕ) :
    (∑ r ∈ Finset.Nat.antidiagonalTuple n N,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r) (f r)).coeff d =
      if ∑ i : Fin n, d i = N then f d else 0 := by
  rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
  by_cases hd : ∑ i : Fin n, d i = N
  · rw [Finset.sum_eq_single (d : Fin n → ℕ) (fun r _ hne ↦ by
      have : Finsupp.equivFunOnFinite.symm r ≠ d := fun h ↦
        hne (funext fun i ↦ by simpa using congrArg (fun g : Fin n →₀ ℕ ↦ g i) h)
      simp [this]) fun hnot ↦ absurd (Finset.Nat.mem_antidiagonalTuple.2 hd) hnot]
    simp [hd]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have : Finsupp.equivFunOnFinite.symm r ≠ d := fun h ↦
        hd (by rw [← h]; exact Finset.Nat.mem_antidiagonalTuple.1 hr)
      simp [this]

/-- The homogeneous $N$-th Todd polynomial `Todd_C^N ∈ ℚ[x₁, …, x_n]` of an `n`-simplicial cone
`C`, defined by `∑_{|r| = N} (coneToddCoeff C r / r!) * x^r`. -/
noncomputable def coneToddPoly {n : ℕ} (C : LatticeCone n n) (N : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∑ r ∈ Finset.Nat.antidiagonalTuple n N,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r)
      (coneToddCoeff C r / (Bernoulli.multiIndexFactorial r : ℚ))

theorem coneToddPoly_def {n : ℕ} (C : LatticeCone n n) (N : ℕ) :
    coneToddPoly C N =
      ∑ r ∈ Finset.Nat.antidiagonalTuple n N,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r)
          (coneToddCoeff C r / (Bernoulli.multiIndexFactorial r : ℚ)) := rfl

theorem coeff_coneToddPoly {n : ℕ} (C : LatticeCone n n) (N : ℕ) (d : Fin n →₀ ℕ) :
    (coneToddPoly C N).coeff d =
      if ∑ i : Fin n, d i = N then
        coneToddCoeff C d / (Bernoulli.multiIndexFactorial d : ℚ)
      else 0 :=
  coeff_sum_antidiagonalTuple_monomial _ d

theorem isHomogeneous_coneToddPoly {n : ℕ} (C : LatticeCone n n) (N : ℕ) :
    MvPolynomial.IsHomogeneous (coneToddPoly C N) N := by
  rw [coneToddPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r hr ↦
    MvPolynomial.isHomogeneous_monomial (d := Finsupp.equivFunOnFinite.symm r) _ ?_
  rw [Finsupp.degree_eq_sum]
  simpa [Finsupp.sum_fintype] using Finset.Nat.mem_antidiagonalTuple.1 hr

theorem coneToddPoly_of_not_isNondegenerate {n : ℕ} {C : LatticeCone n n}
    (hC : ¬ C.IsNondegenerate) (N : ℕ) : coneToddPoly C N = 0 := by
  ext d; rw [coeff_coneToddPoly]; simp [coneToddCoeff_of_not_isNondegenerate hC]

/-- `GL_n(ℤ)`-invariance of the $N$-th Todd polynomial `coneToddPoly`. -/
theorem coneToddPoly_smulGL {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (C : LatticeCone n n) (N : ℕ) : coneToddPoly (C.smulGL g) N = coneToddPoly C N := by
  ext d; simp only [coeff_coneToddPoly, coneToddCoeff_smulGL]

/-- The nonsingular $N$-th Todd polynomial in $n$ variables
`Todd^N(x₁, …, x_n) = (-1)^N ∑_{|r| = N} (B_r / r!) x^r ∈ ℚ[x₁, …, x_n]`. -/
noncomputable def nonsingularToddPoly (n N : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∑ r ∈ Finset.Nat.antidiagonalTuple n N,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r)
      ((-1 : ℚ) ^ N * Bernoulli.multiIndexToddCoeff r)

theorem nonsingularToddPoly_def (n N : ℕ) :
    nonsingularToddPoly n N =
      ∑ r ∈ Finset.Nat.antidiagonalTuple n N,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r)
          ((-1 : ℚ) ^ N * Bernoulli.multiIndexToddCoeff r) := rfl

theorem coeff_nonsingularToddPoly (n N : ℕ) (d : Fin n →₀ ℕ) :
    (nonsingularToddPoly n N).coeff d =
      if ∑ i : Fin n, d i = N then (-1 : ℚ) ^ N * Bernoulli.multiIndexToddCoeff d else 0 :=
  coeff_sum_antidiagonalTuple_monomial _ d

/-- For every nonsingular cone `C`, `coneToddPoly C N = nonsingularToddPoly n N`. -/
theorem coneToddPoly_of_isNonsingular {n : ℕ} {C : LatticeCone n n} (hC : C.IsNonsingular)
    (N : ℕ) : coneToddPoly C N = nonsingularToddPoly n N := by
  ext d; rw [coeff_coneToddPoly, coeff_nonsingularToddPoly]
  split_ifs with hd
  · rw [coneToddCoeff_of_isNonsingular hC, hd, Bernoulli.multiIndexToddCoeff_eq_div, mul_div_assoc]
  · rfl

/-- Clearing denominators by `d_{N, n}` makes `nonsingularToddPoly n N` an integral polynomial. -/
theorem d_mul_nonsingularToddPoly_mem_int (n N : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℤ,
      MvPolynomial.C (Bernoulli.multiIndexToddDenom N n : ℚ) * nonsingularToddPoly n N =
        P.map (Int.castRingHom ℚ) := by
  have hcoeff (r : Fin n → ℕ) (hr : ∑ i : Fin n, r i = N) :
      ∃ z : ℤ, (z : ℚ) = (Bernoulli.multiIndexToddDenom N n : ℚ) *
        ((-1 : ℚ) ^ N * Bernoulli.multiIndexToddCoeff r) := by
    obtain ⟨z, hz⟩ := Bernoulli.exists_intCast_eq_multiIndexToddDenom_mul_multiIndexToddCoeff hr
    exact ⟨(-1 : ℤ) ^ N * z, by push_cast; rw [hz]; ring⟩
  choose z hz using hcoeff
  refine ⟨∑ r ∈ Finset.Nat.antidiagonalTuple n N,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r)
        (if hr : ∑ i : Fin n, r i = N then z r hr else 0), ?_⟩
  rw [nonsingularToddPoly_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrN : ∑ i : Fin n, r i = N := Finset.Nat.mem_antidiagonalTuple.1 hr
  rw [MvPolynomial.C_mul_monomial, MvPolynomial.map_monomial, dite_eq_left hrN]
  exact congrArg (MvPolynomial.monomial _) (hz r hrN).symm

/-- The `i`-th rational dual linear form `v_i^*(X) = ∑_r v_{i,r}^* X_r ∈ ℚ[X₁, …, X_n]`. -/
noncomputable def dualLinearFormRat {n : ℕ} (C : LatticeCone n n) (i : Fin n) :
    MvPolynomial (Fin n) ℚ :=
  ∑ r : Fin n, MvPolynomial.C (C.dualBasisRat i r) * MvPolynomial.X r

theorem dualLinearFormRat_def {n : ℕ} (C : LatticeCone n n) (i : Fin n) :
    dualLinearFormRat C i = ∑ r : Fin n, MvPolynomial.C (C.dualBasisRat i r) * MvPolynomial.X r :=
  rfl

theorem dualLinearFormRat_ne_zero {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (i : Fin n) : dualLinearFormRat C i ≠ 0 := by
  intro h0
  have h1 := LatticeCone.sum_dualBasisRat_mul_vec hC i i
  rw [ite_eq_left rfl] at h1
  have hcoeff (r : Fin n) : C.dualBasisRat i r = 0 := by
    have hc := congrArg (fun p : MvPolynomial (Fin n) ℚ ↦ p.coeff (Finsupp.single r 1)) h0
    rw [dualLinearFormRat_def, MvPolynomial.coeff_sum] at hc
    simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
    rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [Finsupp.single_eq_single_iff, hkr])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)] at hc
    simpa using hc
  simp [LatticeCone.dualBasisRat_apply] at hcoeff; simp [hcoeff] at h1

/-- The homogeneous degree-`N` polynomial `T^N(C) = Todd_C^N(v_1^*, …, v_n^*) ∈ ℚ[X₁, …, X_n]`. -/
noncomputable def toddPolyFunctionT {n : ℕ} (C : LatticeCone n n) (N : ℕ) :
    MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval (dualLinearFormRat C) (coneToddPoly C N)

theorem toddPolyFunctionT_def {n : ℕ} (C : LatticeCone n n) (N : ℕ) :
    toddPolyFunctionT C N = MvPolynomial.aeval (dualLinearFormRat C) (coneToddPoly C N) := rfl

/-- The normalized rational Todd function
`S^N(C) = T^N(C) / (det M_C · ∏_i v_i^*) ∈ FractionRing (MvPolynomial (Fin n) ℚ)`
(and `0` when `C` is degenerate). -/
noncomputable def toddRatFunctionS {n : ℕ} (C : LatticeCone n n) (N : ℕ) :
    FractionRing (MvPolynomial (Fin n) ℚ) :=
  @ite _ C.IsNondegenerate (Classical.propDecidable _)
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
        (toddPolyFunctionT C N) /
      algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
        (MvPolynomial.C (C.det : ℚ) * ∏ i : Fin n, dualLinearFormRat C i))
    0

theorem toddRatFunctionS_of_not_isNondegenerate {n : ℕ} {C : LatticeCone n n}
    (hC : ¬ C.IsNondegenerate) (N : ℕ) : toddRatFunctionS C N = 0 := by
  unfold toddRatFunctionS; rw [ite_eq_right hC]

theorem toddRatFunctionS_of_isNondegenerate {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (N : ℕ) :
    toddRatFunctionS C N =
      algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
          (toddPolyFunctionT C N) /
        algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
          (MvPolynomial.C (C.det : ℚ) * ∏ i : Fin n, dualLinearFormRat C i) := by
  unfold toddRatFunctionS; rw [ite_eq_left hC]

private theorem dualBasisRat_permuteRays {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (σ : Equiv.Perm (Fin n)) (i r : Fin n) :
    (C.permuteRays σ).dualBasisRat i r = C.dualBasisRat (σ i) r := by
  refine congrFun (LatticeCone.eq_of_sum_mul_vec_eq hC fun j ↦ ?_) r
  have h1 := LatticeCone.sum_dualBasisRat_mul_vec ((C.isNondegenerate_permuteRays_iff σ).2 hC) i
    (σ.symm j)
  have h2 := LatticeCone.sum_dualBasisRat_mul_vec hC (σ i) j
  simp only [LatticeCone.permuteRays_vec, Equiv.apply_symm_apply] at h1
  rw [h1, h2]
  by_cases h : σ i = j
  · subst h; simp
  · simp [h, show i ≠ σ.symm j from fun heq ↦ h (by rw [heq, Equiv.apply_symm_apply])]

/-- Permuting the rays of `C` permutes the arguments of `coneToddCoeff`. -/
theorem coneToddCoeff_permuteRays {n : ℕ} (C : LatticeCone n n) (σ : Equiv.Perm (Fin n))
    (r : Fin n → ℕ) :
    coneToddCoeff (C.permuteRays σ) r = coneToddCoeff C (r ∘ σ.symm) := by
  classical
  by_cases hC : C.IsNondegenerate
  · have hCσ : (C.permuteRays σ).IsNondegenerate := (C.isNondegenerate_permuteRays_iff σ).2 hC
    have hq : (C.permuteRays σ).det.natAbs = C.det.natAbs := by
      rw [LatticeCone.det_permuteRays, Int.natAbs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [coneToddCoeff_eq_of_isNondegenerate hCσ, coneToddCoeff_eq_of_isNondegenerate hC]
    let e : (Fin n → Fin (C.permuteRays σ).det.natAbs) ≃ (Fin n → Fin C.det.natAbs) :=
      { toFun := fun a i ↦ finCongr hq (a (σ.symm i))
        invFun := fun b i ↦ (finCongr hq).symm (b (σ i))
        left_inv := fun a ↦ funext fun i ↦ by simp
        right_inv := fun b ↦ funext fun i ↦ by simp }
    refine congrArg₂ (· * ·) (by rw [hq, ← Equiv.sum_comp σ.symm r]; rfl)
      (Finset.sum_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun b hb ↦ ?_) fun a _ ↦ (Equiv.prod_comp σ.symm fun i ↦ (Polynomial.bernoulli (r i)).eval
          (((a i : ℕ) : ℚ) / ((C.permuteRays σ).det.natAbs : ℚ))).symm.trans
          (Finset.prod_congr rfl fun i _ ↦ congrArg (Polynomial.bernoulli (r (σ.symm i))).eval
            (congrArg₂ (· / ·) (by simp [e]) (by exact_mod_cast hq))))
    · rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, fun s ↦ ?_⟩
      obtain ⟨z, hz⟩ := ha.2 s; refine ⟨z, ?_⟩; rw [← hz]
      have hcomp : ∑ i : Fin n, ((e a i : ℕ) : ℚ) * C.dualBasisRat i s =
          ∑ i : Fin n, ((a (σ.symm i) : ℕ) : ℚ) * C.dualBasisRat (σ (σ.symm i)) s :=
        Finset.sum_congr rfl fun i _ ↦ by simp [e]
      rw [hcomp, Equiv.sum_comp σ.symm (fun i ↦ ((a i : ℕ) : ℚ) * C.dualBasisRat (σ i) s)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dualBasisRat_permuteRays hC]
    · rw [Finset.mem_filter] at hb
      refine ⟨e.symm b, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun s ↦ ?_⟩, e.apply_symm_apply b⟩
      obtain ⟨z, hz⟩ := hb.2 s; refine ⟨z, ?_⟩; rw [← hz]
      have hcomp : ∑ i : Fin n, ((e.symm b i : ℕ) : ℚ) * (C.permuteRays σ).dualBasisRat i s =
          ∑ i : Fin n, ((b (σ i) : ℕ) : ℚ) * C.dualBasisRat (σ i) s :=
        Finset.sum_congr rfl fun i _ ↦ by rw [dualBasisRat_permuteRays hC]; simp [e]
      rw [hcomp, Equiv.sum_comp σ (fun i ↦ ((b i : ℕ) : ℚ) * C.dualBasisRat i s)]
  · have hCσ : ¬ (C.permuteRays σ).IsNondegenerate := by rwa [C.isNondegenerate_permuteRays_iff σ]
    rw [coneToddCoeff_of_not_isNondegenerate hCσ, coneToddCoeff_of_not_isNondegenerate hC]

/-- The polynomial `T^N(C)` is invariant under ray permutations `C.permuteRays σ`. -/
theorem toddPolyFunctionT_permuteRays {n : ℕ} (C : LatticeCone n n) (σ : Equiv.Perm (Fin n))
    (N : ℕ) : toddPolyFunctionT (C.permuteRays σ) N = toddPolyFunctionT C N := by
  by_cases hC : C.IsNondegenerate
  · have hdual (i : Fin n) : dualLinearFormRat (C.permuteRays σ) i = dualLinearFormRat C (σ i) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [dualBasisRat_permuteRays hC σ i r]
    simp only [toddPolyFunctionT_def, coneToddPoly_def, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_bij (fun r _ ↦ r ∘ σ.symm)
      (fun r hr ↦ Finset.Nat.mem_antidiagonalTuple.2 <|
        (Equiv.sum_comp σ.symm r).trans (Finset.Nat.mem_antidiagonalTuple.1 hr))
      (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h (σ i))
      (fun r hr ↦ ⟨r ∘ σ, Finset.Nat.mem_antidiagonalTuple.2 <|
        (Equiv.sum_comp σ r).trans (Finset.Nat.mem_antidiagonalTuple.1 hr), by ext i; simp⟩)
      fun r _ ↦ ?_
    rw [coneToddCoeff_permuteRays, show Bernoulli.multiIndexFactorial r =
      Bernoulli.multiIndexFactorial (r ∘ σ.symm) from by
      simpa [Bernoulli.multiIndexFactorial_def] using
        (Equiv.prod_comp σ.symm fun i ↦ (r i).factorial).symm]
    congr 1
    simp only [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.equivFunOnFinite_symm_apply_apply, hdual]
    exact (Equiv.prod_comp σ.symm fun i ↦ dualLinearFormRat C (σ i) ^ r i).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ by simp)
  · have hCσ : ¬ (C.permuteRays σ).IsNondegenerate := by rwa [C.isNondegenerate_permuteRays_iff σ]
    simp [toddPolyFunctionT_def, coneToddPoly_of_not_isNondegenerate hC,
      coneToddPoly_of_not_isNondegenerate hCσ]

/-- Alternating ray-permutation law for `toddRatFunctionS`:
`S^N(σ · C) = sign(σ) • S^N(C)`. -/
theorem toddRatFunctionS_permuteRays {n : ℕ} (C : LatticeCone n n) (σ : Equiv.Perm (Fin n))
    (N : ℕ) :
    toddRatFunctionS (C.permuteRays σ) N = (Equiv.Perm.sign σ : ℤ) • toddRatFunctionS C N := by
  by_cases hC : C.IsNondegenerate
  · have hCσ : (C.permuteRays σ).IsNondegenerate := (C.isNondegenerate_permuteRays_iff σ).2 hC
    rw [toddRatFunctionS_of_isNondegenerate hCσ, toddRatFunctionS_of_isNondegenerate hC,
      toddPolyFunctionT_permuteRays, LatticeCone.det_permuteRays]
    have hdual (i : Fin n) : dualLinearFormRat (C.permuteRays σ) i = dualLinearFormRat C (σ i) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [dualBasisRat_permuteRays hC σ i r]
    simp_rw [hdual]; rw [Equiv.prod_comp σ (dualLinearFormRat C)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, div_neg]
  · have hCσ : ¬ (C.permuteRays σ).IsNondegenerate := by rwa [C.isNondegenerate_permuteRays_iff σ]
    simp [toddRatFunctionS_of_not_isNondegenerate hCσ, toddRatFunctionS_of_not_isNondegenerate hC]

/-- Coordinate-change formula relating `S^N(C)` in standard coordinates `E` to its expression in
the ray coordinates `B` of a nondegenerate basis cone `B`: substituting `X_r ↦ ∑_l B_{r, l} X_l`
transforms `T^N(C)` and `v_i^*` by `B.generatorMatrix` (`x_i = ⟨v_i^*, y⟩`). -/
theorem toddRatFunctionS_eq_toddRatFunctionS_eval {n : ℕ} (C B : LatticeCone n n)
    (hC : C.IsNondegenerate) (hB : B.IsNondegenerate) (N : ℕ) :
    let φ : MvPolynomial (Fin n) ℚ →+* MvPolynomial (Fin n) ℚ :=
      (MvPolynomial.aeval (fun r : Fin n ↦
        ∑ l : Fin n, MvPolynomial.C (B.vec l r : ℚ) * MvPolynomial.X l)).toRingHom
    have hφ_inj : Function.Injective φ := by
      let ψ : MvPolynomial (Fin n) ℚ →+* MvPolynomial (Fin n) ℚ :=
        (MvPolynomial.aeval (dualLinearFormRat B)).toRingHom
      refine Function.LeftInverse.injective (g := ψ) fun p ↦ ?_
      induction p using MvPolynomial.induction_on with
      | C a => simp [φ, ψ]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]; congr 1
        simp only [φ, ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, map_sum,
          map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, dualLinearFormRat_def]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have hinner (k : Fin n) :
            ∑ l : Fin n, MvPolynomial.C (B.vec l i : ℚ) *
                (MvPolynomial.C (B.dualBasisRat l k) * MvPolynomial.X k) =
              MvPolynomial.C (if i = k then (1 : ℚ) else 0) * MvPolynomial.X k := by
          have hdet : IsUnit B.ratMatrix.det := by
            rw [LatticeCone.det_ratMatrix, isUnit_iff_ne_zero]; exact Int.cast_ne_zero.2 hB
          have hsum : ∑ l : Fin n, (B.vec l i : ℚ) * B.dualBasisRat l k =
              if i = k then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply, LatticeCone.dualBasisRat_apply] using
              congrFun (congrFun (Matrix.mul_nonsing_inv B.ratMatrix hdet) i) k
          rw [← hsum, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, mul_assoc]
        simp_rw [hinner]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp
    IsFractionRing.lift
        (g := (algebraMap (MvPolynomial (Fin n) ℚ)
            (FractionRing (MvPolynomial (Fin n) ℚ))).comp φ)
        ((IsFractionRing.injective _ _).comp hφ_inj) (toddRatFunctionS C N) =
      algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
          (MvPolynomial.aeval
            (fun i ↦ ∑ l : Fin n, MvPolynomial.C (C.dualCoordRat (B.vec l) i) * MvPolynomial.X l)
            (coneToddPoly C N)) /
        algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
          (MvPolynomial.C (C.det : ℚ) *
            ∏ i : Fin n, ∑ l : Fin n,
              MvPolynomial.C (C.dualCoordRat (B.vec l) i) * MvPolynomial.X l) := by
  intro φ hφ_inj
  have hmap_dual (i : Fin n) :
      φ (dualLinearFormRat C i) =
        ∑ l : Fin n, MvPolynomial.C (C.dualCoordRat (B.vec l) i) * MvPolynomial.X l := by
    simp only [φ, dualLinearFormRat_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum,
      map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [LatticeCone.dualCoordRat_def, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, mul_assoc]
  have hmap_T :
      φ (toddPolyFunctionT C N) =
        MvPolynomial.aeval
          (fun i ↦ ∑ l : Fin n, MvPolynomial.C (C.dualCoordRat (B.vec l) i) * MvPolynomial.X l)
          (coneToddPoly C N) := by
    rw [toddPolyFunctionT_def]
    change (MvPolynomial.aeval (fun r : Fin n ↦
        ∑ l : Fin n, MvPolynomial.C (B.vec l r : ℚ) * MvPolynomial.X l))
      (MvPolynomial.aeval (dualLinearFormRat C) (coneToddPoly C N)) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun f ↦ MvPolynomial.aeval f (coneToddPoly C N)) (funext hmap_dual)
  have hmap_den : φ (MvPolynomial.C (C.det : ℚ) * ∏ i : Fin n, dualLinearFormRat C i) =
      MvPolynomial.C (C.det : ℚ) *
        ∏ i : Fin n, ∑ l : Fin n,
          MvPolynomial.C (C.dualCoordRat (B.vec l) i) * MvPolynomial.X l := by
    rw [map_mul, map_prod]
    exact congrArg₂ (· * ·) (by simp [φ]) (Finset.prod_congr rfl fun i _ ↦ hmap_dual i)
  rw [toddRatFunctionS_of_isNondegenerate hC, map_div₀, IsFractionRing.lift_algebraMap,
    IsFractionRing.lift_algebraMap, RingHom.comp_apply, RingHom.comp_apply, hmap_T, hmap_den]

end AlgebraicTodd

/-! ### 3. Analytic Taylor expansion of `coneToddComplex` -/

section AnalyticTaylor

private lemma bernoulliFun_abs_le (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |bernoulliFun k t| ≤ (k.factorial : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  rcases eq_or_ne k 1 with rfl | hk1
  · rw [bernoulliFun_one, Nat.factorial_one, Nat.cast_one, abs_le]; constructor <;> linarith
  have hk2 : 2 ≤ k := by omega
  have hfourier := hasSum_one_div_nat_pow_mul_fourier hk2 ⟨ht0, ht1⟩
  let g : ℕ → ℂ := fun n ↦ (1 : ℂ) / (n : ℂ) ^ k *
    (fourier n (t : AddCircle (1 : ℝ)) + (-1 : ℂ) ^ k * fourier (-n) (t : AddCircle (1 : ℝ)))
  have hbd (n : ℕ) : ‖g n‖ ≤ 2 * ((1 : ℝ) / (n : ℝ) ^ 2) := by
    rcases eq_or_ne n 0 with rfl | hn0; · simp [g, hk0]
    have htri : ‖(fourier (n : ℤ) (t : AddCircle (1 : ℝ)) : ℂ) +
        (-1 : ℂ) ^ k * (fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ)) : ℂ)‖ ≤ 2 :=
      (norm_add_le _ _).trans_eq (by simp [fourier_apply]; norm_num)
    simpa [g, mul_comm] using mul_le_mul (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn0)) hk2)) htri
      (norm_nonneg _) (by positivity)
  have hrhs := hasSum_zeta_two.mul_left 2
  have hnorm_sum : Summable (fun n ↦ ‖g n‖) :=
    hrhs.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have hle : (2 * Real.pi) ^ k / (k.factorial : ℝ) * |bernoulliFun k t| ≤ Real.pi ^ 2 / 3 := by
    have hnorm_lhs : ‖-(2 * (Real.pi : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
        (bernoulliFun k t : ℂ)‖ = (2 * Real.pi) ^ k / (k.factorial : ℝ) * |bernoulliFun k t| := by
      simp [abs_of_pos Real.pi_pos]
    rw [← hnorm_lhs, ← hfourier.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum hbd hrhs.summable).trans_eq (by rw [hrhs.tsum_eq]; ring))
  have hpi := Real.two_le_pi
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hmul : (2 * Real.pi) ^ k * |bernoulliFun k t| ≤ (Real.pi ^ 2 / 3) * (k.factorial : ℝ) := by
    have := mul_le_mul_of_nonneg_right hle hfac_pos.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hfac_pos.ne'] at this
  exact le_of_mul_le_mul_left (hmul.trans (mul_le_mul_of_nonneg_right
    ((by nlinarith : Real.pi ^ 2 / 3 ≤ (2 * Real.pi) ^ 2).trans
      (pow_le_pow_right₀ (by linarith) hk2)) hfac_pos.le)) (pow_pos (by linarith) k)

private lemma summable_norm_bernoulli_series {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {w : ℂ}
    (hw : ‖w‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(((Polynomial.bernoulli k).eval t : ℚ) : ℂ) / (k.factorial : ℂ) * w ^ k‖ := by
  refine (summable_geometric_of_lt_one (norm_nonneg w) hw).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
  have hB : ‖(((Polynomial.bernoulli k).eval t : ℚ) : ℂ)‖ ≤ (k.factorial : ℝ) := by
    rw [show (((Polynomial.bernoulli k).eval t : ℚ) : ℂ) =
        ((((Polynomial.bernoulli k).eval t : ℚ) : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, ← TauCeti.bernoulliFun_ratCast]
    exact bernoulliFun_abs_le k (by exact_mod_cast ht0) (by exact_mod_cast ht1)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hB hfac.le) (by positivity)).trans_eq
    (by rw [div_self hfac.ne', one_mul])

private lemma exp_sub_one_ne_zero_of_norm_lt_one {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    Complex.exp w - 1 ≠ 0 := by
  intro h0; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h0)
  by_cases hk0 : k = 0
  · subst hk0; simp only [Int.cast_zero, zero_mul] at hk; exact hw0 hk
  · have hnorm_w : ‖w‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      simpa [Int.cast_abs] using (Nat.one_le_cast (α := ℝ)).2 (Int.natAbs_pos.2 hk0)
    have hpi := Real.two_le_pi; nlinarith

private lemma bernoulli_generating_hasSum {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {w : ℂ}
    (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ (((Polynomial.bernoulli k).eval t : ℚ) : ℂ) / (k.factorial : ℂ) * w ^ k)
      (if w = 0 then 1 else w * Complex.exp ((t : ℂ) * w) / (Complex.exp w - 1)) := by
  have hnormB := summable_norm_bernoulli_series ht0 ht1 hw
  by_cases hw0 : w = 0
  · subst hw0; rw [ite_eq_left rfl]
    simpa using hasSum_single 0 (f := fun k : ℕ ↦
      (((Polynomial.bernoulli k).eval t : ℚ) : ℂ) / (k.factorial : ℂ) * (0 : ℂ) ^ k)
      fun k hk ↦ by simp [zero_pow hk]
  · rw [ite_eq_right hw0]
    have hexp_norm : Summable fun k : ℕ ↦ ‖w ^ k / (k.factorial : ℂ)‖ := by
      simpa [NormedSpace.expSeries_apply_eq, norm_smul, div_eq_inv_mul] using
        (NormedSpace.expSeries_summable' (𝕂 := ℝ) (𝔸 := ℂ) w).norm
    have hnormE : Summable fun k : ℕ ↦ ‖if k = 0 then (0 : ℂ) else w ^ k / (k.factorial : ℂ)‖ :=
      hexp_norm.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
    have hE_sum : (∑' k : ℕ, if k = 0 then (0 : ℂ) else w ^ k / (k.factorial : ℂ)) =
        Complex.exp w - 1 := by
      have hexp : HasSum (fun k : ℕ ↦ w ^ k / (k.factorial : ℂ)) (Complex.exp w) := by
        simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) w
      exact ((hexp.sub (hasSum_ite_eq 0 (1 : ℂ))).congr_fun fun k ↦ by
        by_cases hk : k = 0 <;> simp [hk]).tsum_eq
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnormB hnormE
    rw [hE_sum] at hcauchy
    have hcoeff_eq (n : ℕ) :
        (∑ kl ∈ Finset.antidiagonal n,
          ((((Polynomial.bernoulli kl.1).eval t : ℚ) : ℂ) / (kl.1.factorial : ℂ) * w ^ kl.1) *
            (if kl.2 = 0 then (0 : ℂ) else w ^ kl.2 / (kl.2.factorial : ℂ))) =
        if n = 0 then 0 else w * (((t : ℂ) * w) ^ (n - 1) / ((n - 1).factorial : ℂ)) := by
      have hps := congrArg (PowerSeries.coeff n)
        (Polynomial.bernoulli_generating_function (A := ℂ) (t : ℂ))
      rw [PowerSeries.coeff_mul] at hps
      cases n with
      | zero => simp
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at hps
        have hcast (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal (m + 1)) :
            ((((Polynomial.bernoulli p.1).eval t : ℚ) : ℂ) / (p.1.factorial : ℂ) * w ^ p.1) *
              (if p.2 = 0 then (0 : ℂ) else w ^ p.2 / (p.2.factorial : ℂ)) =
            (PowerSeries.coeff p.1 (PowerSeries.mk fun k ↦
                Polynomial.aeval (t : ℂ) ((1 / (k.factorial : ℚ)) • Polynomial.bernoulli k)) *
              PowerSeries.coeff p.2 (PowerSeries.exp ℂ - 1)) * w ^ (m + 1) := by
          have hsum : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.1 hp
          rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
            map_smul, Algebra.smul_def, Polynomial.aeval_def]
          have halg (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := rfl
          have hhom : (((Polynomial.bernoulli p.1).eval t : ℚ) : ℂ) =
              Polynomial.eval₂ (algebraMap ℚ ℂ) (t : ℂ) (Polynomial.bernoulli p.1) := by
            simpa [halg] using
              Polynomial.hom_eval₂ (Polynomial.bernoulli p.1) (RingHom.id ℚ) (algebraMap ℚ ℂ) t
          rw [← hhom]
          simp only [halg, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
          by_cases hp2 : p.2 = 0
          · simp [hp2]
          · simp only [hp2, ↓reduceIte, sub_zero, ← hsum, pow_add]; ring
        rw [Finset.sum_congr rfl hcast, ← Finset.sum_mul, hps]
        have halg : algebraMap ℚ ℂ (1 / (m.factorial : ℚ)) = 1 / (m.factorial : ℂ) := by
          change (((1 / (m.factorial : ℚ)) : ℚ) : ℂ) = _; push_cast; rfl
        rw [halg]; simp only [mul_pow, pow_succ]; ring
    have hRHS_sum : HasSum (fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else w * (((t : ℂ) * w) ^ (n - 1) / ((n - 1).factorial : ℂ)))
        (w * Complex.exp ((t : ℂ) * w)) := by
      have hexp : HasSum (fun m : ℕ ↦ ((t : ℂ) * w) ^ m / (m.factorial : ℂ))
          (Complex.exp ((t : ℂ) * w)) := by
        simpa [Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((t : ℂ) * w)
      exact (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else w * (((t : ℂ) * w) ^ (n - 1) / ((n - 1).factorial : ℂ)))).1
        (by simpa using hexp.mul_left w)
    simp_rw [hcoeff_eq] at hcauchy; rw [hRHS_sum.tsum_eq] at hcauchy
    exact (eq_div_of_mul_eq (exp_sub_one_ne_zero_of_norm_lt_one hw0 hw) hcauchy) ▸
      hnormB.of_norm.hasSum

private lemma coneCharQuot_pow_det_natAbs {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (γ : C.QuotientGroup) (i : Fin n) :
    (C.coneCharQuot hC γ i) ^ C.det.natAbs = 1 := by
  induction γ using QuotientAddGroup.induction_on with
  | H m =>
    rw [LatticeCone.coneCharQuot_mk, LatticeCone.coneCharVec_def, ← Complex.exp_nat_mul]
    have hmul : (C.det : ℚ) * C.dualCoordRat m i =
        ((∑ r : Fin n, C.generatorMatrix.adjugate i r * m r : ℤ) : ℚ) := by
      rw [LatticeCone.dualCoordRat_def, Finset.mul_sum]; push_cast
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, LatticeCone.det_mul_dualBasisRat hC]
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (C.det.natAbs : ℚ) * C.dualCoordRat m i = (z : ℚ) := by
      rcases Int.natAbs_eq C.det with hd | hd
      · exact ⟨∑ r : Fin n, C.generatorMatrix.adjugate i r * m r, by
          rw [show (C.det.natAbs : ℚ) = (C.det : ℚ) from by rw [← Int.cast_natCast, ← hd], hmul]⟩
      · refine ⟨-(∑ r : Fin n, C.generatorMatrix.adjugate i r * m r), ?_⟩
        rw [show (C.det : ℚ) = -(C.det.natAbs : ℚ) from by
          simpa using congrArg (Int.cast : ℤ → ℚ) hd, neg_mul] at hmul
        rw [Int.cast_neg, ← hmul, neg_neg]
    have hC' : (C.det.natAbs : ℂ) * (2 * Real.pi * Complex.I * (C.dualCoordRat m i : ℂ)) =
        (z : ℂ) * (2 * Real.pi * Complex.I) := by
      have := congrArg (Rat.cast : ℚ → ℂ) hz
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
      linear_combination (2 * Real.pi * Complex.I) * this
    rw [hC', Complex.exp_int_mul_two_pi_mul_I]

private lemma toddFactorComplex_eq_sum_bernoulliFactor {χ z : ℂ} {q : ℕ} (hq : 0 < q)
    (hχ : χ ^ q = 1) (hz : ‖(q : ℂ) * z‖ < 1) :
    toddFactorComplex χ z =
      (q : ℂ)⁻¹ * ∑ a : Fin q,
        χ ^ (a : ℕ) *
          (if -(q : ℂ) * z = 0 then 1
           else (-(q : ℂ) * z) *
              Complex.exp (((((a : ℕ) : ℚ) / (q : ℚ) : ℚ) : ℂ) * (-(q : ℂ) * z)) /
             (Complex.exp (-(q : ℂ) * z) - 1)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  by_cases hz0 : z = 0
  · subst hz0; simp only [mul_zero, ↓reduceIte, mul_one]
    have hgeom : ∑ a : Fin q, χ ^ (a : ℕ) = if χ = 1 then (q : ℂ) else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun a ↦ χ ^ a)]
      by_cases h1 : χ = 1
      · subst h1; simp
      · rw [ite_eq_right h1]
        have hm := geom_sum_mul χ q; rw [hχ, sub_self] at hm
        exact (mul_eq_zero.1 hm).resolve_right (sub_ne_zero.2 h1)
    rw [hgeom]; by_cases h1 : χ = 1 <;> simp [h1, hqC]
  · have hw0 : -(q : ℂ) * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 hqC) hz0
    rw [toddFactorComplex_of_ne_zero _ hz0]; simp only [hw0, ↓reduceIte]
    have hden_q : 1 - Complex.exp (-(q : ℂ) * z) ≠ 0 := fun h0 ↦
      exp_sub_one_ne_zero_of_norm_lt_one hw0 (by simpa [neg_mul] using hz)
        (by linear_combination -h0)
    have hgeom : (∑ a : Fin q, (χ * Complex.exp (-z)) ^ (a : ℕ)) * (1 - χ * Complex.exp (-z)) =
        1 - Complex.exp (-(q : ℂ) * z) := by
      rw [Fin.sum_univ_eq_sum_range (fun a ↦ (χ * Complex.exp (-z)) ^ a)]
      have hpow : (χ * Complex.exp (-z)) ^ q = Complex.exp (-(q : ℂ) * z) := by
        rw [mul_pow, hχ, one_mul, ← Complex.exp_nat_mul]; congr 1; ring
      simpa [hpow, sub_eq_neg_add] using geom_sum_mul_neg (χ * Complex.exp (-z)) q
    have hden_c : 1 - χ * Complex.exp (-z) ≠ 0 := fun h0 ↦ hden_q (by rw [← hgeom, h0, mul_zero])
    have hterm (a : Fin q) :
        χ ^ (a : ℕ) *
            ((-(q : ℂ) * z) *
              Complex.exp (((((a : ℕ) : ℚ) / (q : ℚ) : ℚ) : ℂ) * (-(q : ℂ) * z)) /
              (Complex.exp (-(q : ℂ) * z) - 1)) =
          ((q : ℂ) * z / (1 - Complex.exp (-(q : ℂ) * z))) *
            (χ * Complex.exp (-z)) ^ (a : ℕ) := by
      have hexp_arg :
          (((((a : ℕ) : ℚ) / (q : ℚ) : ℚ) : ℂ) * (-(q : ℂ) * z)) = (a : ℕ) * (-z) := by
        push_cast; field_simp
      rw [hexp_arg, Complex.exp_nat_mul, mul_pow,
        show Complex.exp (-(q : ℂ) * z) - 1 = -(1 - Complex.exp (-(q : ℂ) * z)) by ring]
      field_simp [hden_q]
    simp_rw [hterm, ← Finset.mul_sum, eq_div_of_mul_eq hden_c hgeom]
    field_simp [hqC, hden_q, hden_c]
    rw [div_self (by simpa [mul_comm] using hden_q)]

private lemma hasSum_antidiagonalTuple_prod (n : ℕ) (f : Fin n → ℕ → ℂ)
    (hf : ∀ i : Fin n, Summable fun k : ℕ ↦ ‖f i k‖) :
    (Summable fun N : ℕ ↦ ‖∑ r ∈ Finset.Nat.antidiagonalTuple n N, ∏ i : Fin n, f i (r i)‖) ∧
      HasSum (fun N : ℕ ↦ ∑ r ∈ Finset.Nat.antidiagonalTuple n N, ∏ i : Fin n, f i (r i))
        (∏ i : Fin n, ∑' k : ℕ, f i k) := by
  induction n with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun N hN ↦ by
      cases N with | zero => exact absurd (Finset.mem_singleton.2 rfl) hN | succ m => simp, ?_⟩
    simpa using hasSum_single 0 (f := fun N : ℕ ↦
      ∑ r ∈ Finset.Nat.antidiagonalTuple 0 N, ∏ i : Fin 0, f i (r i)) fun N hN ↦ by
        cases N with | zero => exact absurd rfl hN | succ m => simp
  | succ m ih =>
    obtain ⟨hnorm_m, hsum_m⟩ := ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    have hsplit (N : ℕ) :
        (∑ r ∈ Finset.Nat.antidiagonalTuple (m + 1) N, ∏ i : Fin (m + 1), f i (r i)) =
          ∑ kl ∈ Finset.antidiagonal N,
            (∑ r' ∈ Finset.Nat.antidiagonalTuple m kl.1, ∏ i : Fin m, f i.castSucc (r' i)) *
              f (Fin.last m) kl.2 := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun r _ ↦ ⟨(∑ i : Fin m, r i.castSucc, r (Fin.last m)),
          fun i ↦ r i.castSucc⟩) (fun r hr ↦ ?_) (fun r₁ _ r₂ _ hEq ↦ ?_)
          (fun ⟨⟨a, b⟩, r'⟩ hmem ↦ ?_) (fun r _ ↦ Fin.prod_univ_castSucc _)
      · rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
        exact ⟨by simpa [Fin.sum_univ_castSucc] using Finset.Nat.mem_antidiagonalTuple.1 hr, rfl⟩
      · exact funext fun i ↦ Fin.lastCases (congrArg (Prod.snd ∘ Sigma.fst) hEq)
          (fun j ↦ congrFun (eq_of_heq (Sigma.ext_iff.1 hEq).2) j) i
      · rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hmem
        exact ⟨Fin.snoc r' b, Finset.Nat.mem_antidiagonalTuple.2
          (by rw [Fin.sum_univ_castSucc]; simp [hmem.1, hmem.2]),
          Sigma.ext (by ext <;> simp [hmem.2]) (heq_of_eq (by funext i; simp))⟩
    simp_rw [hsplit]
    have hnorm_succ :=
      summable_norm_sum_mul_antidiagonal_of_summable_norm hnorm_m (hf (Fin.last m))
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_m (hf (Fin.last m))
    rw [hsum_m.tsum_eq] at hprod
    rw [← Fin.prod_univ_castSucc (fun i ↦ ∑' k : ℕ, f i k)] at hprod
    exact ⟨hnorm_succ, hprod ▸ hnorm_succ.of_norm.hasSum⟩

/-- Analytic Taylor expansion of `coneToddComplex`: for every nondegenerate cone `C` and every
`z : Fin n → ℂ` with `‖|det M_C| * z i‖ < 1` for all `i`, the homogeneous degree-`N` Todd
polynomials sum to `coneToddComplex C z`:
`HasSum (fun N ↦ aeval z (coneToddPoly C N)) (coneToddComplex C z)`. -/
theorem hasSum_coneToddPoly_eq_coneToddComplex {n : ℕ} {C : LatticeCone n n}
    (hC : C.IsNondegenerate) {z : Fin n → ℂ} (hz : ∀ i : Fin n, ‖(C.det.natAbs : ℂ) * z i‖ < 1) :
    HasSum (fun N : ℕ ↦ MvPolynomial.aeval z (coneToddPoly C N)) (coneToddComplex C z) := by
  classical
  have hfin : Finite C.QuotientGroup := C.finite_quotientGroup hC
  let _ : Fintype C.QuotientGroup := Fintype.ofFinite C.QuotientGroup
  set q : ℕ := C.det.natAbs
  have hq : 0 < q := Int.natAbs_pos.2 hC
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  let bf : Fin q → Fin n → ℂ := fun a i ↦
    if -(q : ℂ) * z i = 0 then 1
    else (-(q : ℂ) * z i) *
        Complex.exp (((((a : ℕ) : ℚ) / (q : ℚ) : ℚ) : ℂ) * (-(q : ℂ) * z i)) /
      (Complex.exp (-(q : ℂ) * z i) - 1)
  have hbf_sum (a : Fin q) (i : Fin n) :
      HasSum (fun k : ℕ ↦
        (((Polynomial.bernoulli k).eval (((a : ℕ) : ℚ) / (q : ℚ)) : ℚ) : ℂ) / (k.factorial : ℂ) *
          (-(q : ℂ) * z i) ^ k) (bf a i) :=
    bernoulli_generating_hasSum (by positivity)
      ((div_le_one (Nat.cast_pos.2 hq)).2 (by exact_mod_cast a.isLt.le))
      (by simpa [neg_mul] using hz i)
  have hbf_norm (a : Fin q) (i : Fin n) :
      Summable fun k : ℕ ↦
        ‖(((Polynomial.bernoulli k).eval (((a : ℕ) : ℚ) / (q : ℚ)) : ℚ) : ℂ) / (k.factorial : ℂ) *
          (-(q : ℂ) * z i) ^ k‖ :=
    summable_norm_bernoulli_series (by positivity)
      ((div_le_one (Nat.cast_pos.2 hq)).2 (by exact_mod_cast a.isLt.le))
      (by simpa [neg_mul] using hz i)
  have hcone_eq : coneToddComplex C z =
      (q : ℂ) ^ (1 - (n : ℤ)) *
        ∑ a ∈ (Finset.univ : Finset (Fin n → Fin q)).filter (IsDualLatticeInt C),
          ∏ i : Fin n, bf (a i) i := by
    rw [coneToddComplex_eq_sum hC]
    have hfac (γ : C.QuotientGroup) :
        (∏ i : Fin n, toddFactorComplex (C.coneCharQuot hC γ i) (z i)) =
          (q : ℂ)⁻¹ ^ n * ∑ a : Fin n → Fin q,
            (∏ i : Fin n, (C.coneCharQuot hC γ i) ^ (a i : ℕ)) * ∏ i : Fin n, bf (a i) i := by
      simp_rw [fun i ↦ toddFactorComplex_eq_sum_bernoulliFactor hq
        (coneCharQuot_pow_det_natAbs hC γ i) (hz i)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Fintype.prod_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib)
    simp_rw [hfac, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have horth (a : Fin n → Fin q) :
        (∑ γ : C.QuotientGroup,
          (∏ i : Fin n, (C.coneCharQuot hC γ i) ^ (a i : ℕ)) * ∏ i : Fin n, bf (a i) i) =
        if IsDualLatticeInt C a then (q : ℂ) * ∏ i : Fin n, bf (a i) i else 0 := by
      rw [← Finset.sum_mul]
      have hchar := C.sum_prod_coneCharQuot_pow hC (fun i ↦ ((a i : ℕ) : ℤ))
      have hcard : (Fintype.card C.QuotientGroup : ℂ) = (q : ℂ) := by
        rw [← Nat.card_eq_fintype_card, C.card_quotientGroup hC]
      have hcond : (∀ r : Fin n, ∃ z : ℤ,
          (∑ j : Fin n, (((a j : ℕ) : ℤ) : ℚ) * C.dualBasisRat j r) = (z : ℚ)) ↔
            IsDualLatticeInt C a := by simp [IsDualLatticeInt]
      have hpow_cast (γ : C.QuotientGroup) :
          (∏ i : Fin n, (C.coneCharQuot hC γ i) ^ (a i : ℕ)) =
            ∏ i : Fin n, (C.coneCharQuot hC γ i) ^ ((a i : ℕ) : ℤ) :=
        Finset.prod_congr rfl fun i _ ↦ (zpow_natCast _ _).symm
      simp_rw [hpow_cast, hchar, hcard, hcond]; split_ifs <;> simp
    simp_rw [horth, ← Finset.sum_filter, ← Finset.mul_sum, ← mul_assoc]
    congr 1; rw [zpow_sub₀ hqC, zpow_one, zpow_natCast, inv_pow]; field_simp [hqC]
  have hprod_hasSum (a : Fin n → Fin q) :
      HasSum (fun N : ℕ ↦ ∑ r ∈ Finset.Nat.antidiagonalTuple n N,
        ∏ i : Fin n,
          (((Polynomial.bernoulli (r i)).eval (((a i : ℕ) : ℚ) / (q : ℚ)) : ℚ) : ℂ) /
            ((r i).factorial : ℂ) * (-(q : ℂ) * z i) ^ (r i))
        (∏ i : Fin n, bf (a i) i) := by
    have hprod := (hasSum_antidiagonalTuple_prod n
      (fun i k ↦ (((Polynomial.bernoulli k).eval (((a i : ℕ) : ℚ) / (q : ℚ)) : ℚ) : ℂ) /
        (k.factorial : ℂ) * (-(q : ℂ) * z i) ^ k) (fun i ↦ hbf_norm (a i) i)).2
    exact (Finset.prod_congr rfl fun i _ ↦ (hbf_sum (a i) i).tsum_eq) ▸ hprod
  have hsum_all :=
    (hasSum_sum (s := (Finset.univ : Finset (Fin n → Fin q)).filter (IsDualLatticeInt C))
      fun a _ ↦ hprod_hasSum a).mul_left ((q : ℂ) ^ (1 - (n : ℤ)))
  rw [← hcone_eq] at hsum_all
  refine hsum_all.congr_fun fun N ↦ ?_
  rw [coneToddPoly_def, map_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrN : ∑ i : Fin n, r i = N := Finset.Nat.mem_antidiagonalTuple.1 hr
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast,
    coneToddCoeff_eq_of_isNondegenerate hC]
  simp only [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.equivFunOnFinite_symm_apply_apply, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_zpow, Rat.cast_natCast, Rat.cast_sum, Rat.cast_prod,
    hrN, Bernoulli.multiIndexFactorial_def, Nat.cast_prod]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hstep (i : Fin n) :
      (((Polynomial.bernoulli (r i)).eval (((a i : ℕ) : ℚ) / (q : ℚ)) : ℚ) : ℂ) /
          ((r i).factorial : ℂ) * (-(q : ℂ) * z i) ^ (r i) =
        (((-1 : ℂ) ^ r i * (q : ℂ) ^ r i) *
          ((((Polynomial.bernoulli (r i)).eval (((a i : ℕ) : ℚ) / (q : ℚ)) : ℚ) : ℂ) /
            ((r i).factorial : ℂ))) * z i ^ r i := by
    rw [neg_eq_neg_one_mul (q : ℂ), mul_pow, mul_pow]; ring
  simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib, hrN]
  have hpow_q : (q : ℂ) ^ (1 - (n : ℤ)) * (q : ℂ) ^ N = (q : ℂ) ^ ((N : ℤ) - (n : ℤ) + 1) := by
    rw [← zpow_natCast (q : ℂ) N, ← zpow_add₀ hqC]; congr 1; omega
  rw [← hpow_q]; ring

/-- Analytic Taylor expansion of `coneToddComplex` along dual-basis coordinates `y ↦ ⟨v_i^*, y⟩`,
linking `toddPolyFunctionT` directly to `normalizedToddComplex`. -/
theorem hasSum_toddPolyFunctionT_eq_coneToddComplex {n : ℕ} {C : LatticeCone n n}
    (hC : C.IsNondegenerate) {y : Fin n → ℂ}
    (hy : ∀ i : Fin n, ‖(C.det.natAbs : ℂ) * ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r‖ < 1) :
    HasSum (fun N : ℕ ↦ MvPolynomial.aeval y (toddPolyFunctionT C N))
      (coneToddComplex C (fun i ↦ ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r)) := by
  refine (hasSum_coneToddPoly_eq_coneToddComplex hC hy).congr_fun fun N ↦ ?_
  rw [toddPolyFunctionT_def, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  exact congrArg (fun f ↦ MvPolynomial.aeval f (coneToddPoly C N))
    (funext fun i ↦ by simp [dualLinearFormRat_def])

end AnalyticTaylor

end TauCeti.Toric

/-! ### 4. `S_q`-primitive polynomial localization and Gauss integrality lemma -/

namespace MvPolynomial

/-- An integral polynomial `f ∈ ℤ[X₁, …, X_n]` has content coprime to `q` (lies in `S_q`) when
for every prime `p ∣ q`, its reduction modulo `p` in `(ZMod p)[X₁, …, X_n]` is nonzero. -/
def isCoprimeContent {n : ℕ} (q : ℕ) (f : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → f.map (Int.castRingHom (ZMod p)) ≠ 0

@[simp, grind =]
theorem isCoprimeContent_iff {n : ℕ} (q : ℕ) (f : MvPolynomial (Fin n) ℤ) :
    isCoprimeContent q f ↔
      ∀ p : ℕ, p.Prime → p ∣ q → f.map (Int.castRingHom (ZMod p)) ≠ 0 := Iff.rfl

theorem isCoprimeContent_iff_exists_not_dvd_coeff {n : ℕ} (q : ℕ) (f : MvPolynomial (Fin n) ℤ) :
    isCoprimeContent q f ↔
      ∀ p : ℕ, p.Prime → p ∣ q → ∃ d : Fin n →₀ ℕ, ¬ (p : ℤ) ∣ f.coeff d := by
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ forall_congr' fun _ ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  rw [ne_eq, MvPolynomial.ext_iff]; push Not
  exact exists_congr fun d ↦ by simp [MvPolynomial.coeff_map, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The multiplicative submonoid `S_q ⊆ ℤ[X₁, …, X_n]` of polynomials whose coefficient content is
coprime to `q` (closed under multiplication by Gauss's lemma over the domain `ZMod p`). -/
def primitiveModSubmonoid (n q : ℕ) : Submonoid (MvPolynomial (Fin n) ℤ) where
  carrier := {f | isCoprimeContent q f}
  one_mem' p hp _ h0 := by have : Fact p.Prime := ⟨hp⟩; rw [map_one] at h0; exact one_ne_zero h0
  mul_mem' {f g} hf hg p hp hpq h0 := by
    have : Fact p.Prime := ⟨hp⟩; rw [map_mul] at h0
    exact (mul_eq_zero.1 h0).elim (hf p hp hpq) (hg p hp hpq)

@[simp, grind =]
theorem mem_primitiveModSubmonoid_iff {n q : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    f ∈ primitiveModSubmonoid n q ↔ isCoprimeContent q f := Iff.rfl

/-- Non-vacuity and non-tautology witness for `isCoprimeContent` on `ℤ[X₀]`: `1 + X₀` is
`2`-primitive whereas `2 * X₀` is not. -/
theorem exists_isCoprimeContent_and_not :
    (∃ f : MvPolynomial (Fin 1) ℤ, isCoprimeContent 2 f) ∧
      (∃ f : MvPolynomial (Fin 1) ℤ, ¬ isCoprimeContent 2 f) := by
  refine ⟨⟨1 + MvPolynomial.X 0, ?_⟩, ⟨MvPolynomial.C 2 * MvPolynomial.X 0, fun h ↦ ?_⟩⟩
  · rw [isCoprimeContent_iff_exists_not_dvd_coeff]; intro p hp hp2
    have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hp2
    subst hp_eq; exact ⟨0, by simp [MvPolynomial.coeff_X]⟩
  · obtain ⟨d, hd⟩ := (isCoprimeContent_iff_exists_not_dvd_coeff 2 _).1 h 2 Nat.prime_two dvd_rfl
    rw [MvPolynomial.coeff_C_mul] at hd; exact hd (dvd_mul_right 2 _)

private lemma prime_dvd_coeffs_of_mul_primitive {n q p : ℕ} (hp : p.Prime) (hpq : p ∣ q)
    {s h : MvPolynomial (Fin n) ℤ} (hs : s ∈ primitiveModSubmonoid n q)
    (hdvd : ∀ d : Fin n →₀ ℕ, (p : ℤ) ∣ (s * h).coeff d) :
    ∀ d : Fin n →₀ ℕ, (p : ℤ) ∣ h.coeff d := by
  have : Fact p.Prime := ⟨hp⟩
  have hsh0 : (s * h).map (Int.castRingHom (ZMod p)) = 0 := by
    ext d; change (((s * h).coeff d : ℤ) : ZMod p) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hdvd d)
  rw [map_mul] at hsh0
  have hh0 := (mul_eq_zero.1 hsh0).resolve_left (hs p hp hpq)
  intro d
  simpa [MvPolynomial.coeff_map, ZMod.intCast_zmod_eq_zero_iff_dvd] using
    congrArg (fun f : MvPolynomial (Fin n) (ZMod p) ↦ f.coeff d) hh0

/-- Gauss localization integrality lemma (`S_q⁻¹ ℤ[x] ∩ q⁻ᵏ ℤ[x] = ℤ[x]`):
if `P ∈ ℚ[X₁, …, X_n]` satisfies both `s * P ∈ ℤ[X₁, …, X_n]` for some `s ∈ S_q` and
`q^k • P ∈ ℤ[X₁, …, X_n]` for some `k : ℕ` (with `0 < q`), then `P ∈ ℤ[X₁, …, X_n]`. -/
theorem int_of_mem_primitiveModSubmonoid_and_pow_dvd {n q : ℕ} (hq : 0 < q)
    {P : MvPolynomial (Fin n) ℚ}
    (hS : ∃ s ∈ primitiveModSubmonoid n q, ∃ g : MvPolynomial (Fin n) ℤ,
      s.map (Int.castRingHom ℚ) * P = g.map (Int.castRingHom ℚ))
    (hQ : ∃ k : ℕ, ∃ h : MvPolynomial (Fin n) ℤ,
      ((q : ℚ) ^ k) • P = h.map (Int.castRingHom ℚ)) :
    ∃ f : MvPolynomial (Fin n) ℤ, P = f.map (Int.castRingHom ℚ) := by
  obtain ⟨s, hs, g, hg⟩ := hS; obtain ⟨k, h, hh⟩ := hQ
  have hstep : ∀ (m : ℕ), 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ∣ q) →
      ∀ h' : MvPolynomial (Fin n) ℤ, (m : ℚ) • P = h'.map (Int.castRingHom ℚ) →
        ∃ f : MvPolynomial (Fin n) ℤ, P = f.map (Int.castRingHom ℚ) := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hmpos hprimes h' hh'
      by_cases hm1 : m = 1
      · subst hm1; exact ⟨h', by simpa using hh'⟩
      · obtain ⟨p, hp, ⟨m', rfl⟩⟩ := Nat.exists_prime_and_dvd hm1
        have hm'pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmpos
        have hrel : s * h' = MvPolynomial.C ((p * m' : ℕ) : ℤ) * g := by
          apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
          rw [map_mul, map_mul, MvPolynomial.map_C, ← hh', Algebra.mul_smul_comm, hg,
            MvPolynomial.C_mul']
          simp
        choose c hc using prime_dvd_coeffs_of_mul_primitive hp (hprimes p hp (dvd_mul_right p m'))
          hs fun d ↦ by
            rw [hrel, MvPolynomial.coeff_C_mul]
            exact dvd_mul_of_dvd_left ⟨(m' : ℤ), by push_cast; ring⟩ _
        let h'' : MvPolynomial (Fin n) ℤ := ∑ d ∈ h'.support, MvPolynomial.monomial d (c d)
        have hh'_eq : h' = MvPolynomial.C (p : ℤ) * h'' := by
          ext d; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          by_cases hd : d ∈ h'.support
          · rw [Finset.sum_eq_single d (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hd h)]
            simpa using hc d
          · rw [Finset.sum_eq_zero fun b hb ↦ by
              have hne : b ≠ d := fun h ↦ hd (h ▸ hb); simp [hne], mul_zero]
            exact MvPolynomial.notMem_support_iff.1 hd
        have hh'' : (m' : ℚ) • P = h''.map (Int.castRingHom ℚ) := by
          refine smul_right_injective (MvPolynomial (Fin n) ℚ)
            (show (p : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hp.ne_zero) ?_
          change (p : ℚ) • ((m' : ℚ) • P) = (p : ℚ) • h''.map (Int.castRingHom ℚ)
          rw [smul_smul, ← Nat.cast_mul, hh', hh'_eq, map_mul, MvPolynomial.map_C,
            MvPolynomial.C_mul']
          simp
        exact ih m' (lt_mul_of_one_lt_left hm'pos hp.one_lt) hm'pos
          (fun r hr hrm' ↦ hprimes r hr (dvd_mul_of_dvd_right hrm' p)) h'' hh''
  exact hstep (q ^ k) (pow_pos hq k) (fun p hp hpk ↦ hp.dvd_of_dvd_pow hpk) h (by simpa using hh)

end MvPolynomial

/-! ### 5. Shared-facet pole cancellation -/

namespace TauCeti.Toric

open Finset MvPolynomial

/-- Shared-facet pole cancellation: if two nonsingular cones `C` and `D` share the `n - 1`
rays `v_i` (`i ≠ j`) and satisfy `det C * v_j^* = -det D * u_j^*`, then the pole along the
shared facet hyperplane cancels in `S^N(C) + S^N(D)`: multiplying by
`(∏_{i ≠ j} u_i^*) * (∏_{i ≠ j} v_i^*)` yields a polynomial in `ℚ[X₁, …, X_n]`. -/
theorem toddRatFunctionS_add_sharedFacet_no_pole {n : ℕ} {C D : LatticeCone n n}
    (hC : C.IsNonsingular) (hD : D.IsNonsingular) {j : Fin n}
    (hdel : ∀ i : Fin n, i ≠ j → D.vec i = C.vec i)
    (hsign : (C.det : ℚ) • D.dualBasisRat j = -((D.det : ℚ) • C.dualBasisRat j)) (N : ℕ) :
    ∃ Q : MvPolynomial (Fin n) ℚ,
      toddRatFunctionS C N + toddRatFunctionS D N =
        algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) Q /
          algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
            ((∏ i ∈ Finset.univ.erase j, dualLinearFormRat C i) *
              (∏ i ∈ Finset.univ.erase j, dualLinearFormRat D i)) := by
  have hCnd := hC.isNondegenerate; have hDnd := hD.isNondegenerate
  have hCdet : C.det = 1 ∨ C.det = -1 := by
    rw [LatticeCone.isNonsingular_iff, abs_eq (by positivity : (0 : ℤ) ≤ 1)] at hC; exact hC
  have hDdet : D.det = 1 ∨ D.det = -1 := by
    rw [LatticeCone.isNonsingular_iff, abs_eq (by positivity : (0 : ℤ) ≤ 1)] at hD; exact hD
  let P := nonsingularToddPoly n N
  let u := dualLinearFormRat C; let v := dualLinearFormRat D
  let Pu := ∏ i ∈ Finset.univ.erase j, u i; let Pv := ∏ i ∈ Finset.univ.erase j, v i
  have hvj_sign : MvPolynomial.C (D.det : ℚ) * v j = -(MvPolynomial.C (C.det : ℚ) * u j) := by
    have hvec : (D.det : ℚ) • D.dualBasisRat j = -((C.det : ℚ) • C.dualBasisRat j) := by
      rcases hCdet with hC1 | hC1 <;> rcases hDdet with hD1 | hD1 <;>
        simp [hC1, hD1] at hsign ⊢ <;> simpa [neg_eq_iff_eq_neg] using hsign
    ext d
    simp only [u, v, dualLinearFormRat_def, MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_X]
    have := congrFun hvec; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at this
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, this r]; ring
  have hdvd_ne (i : Fin n) (hij : i ≠ j) : u j ∣ v i - u i := by
    have hbasis : D.dualBasisRat i =
        C.dualBasisRat i + D.dualCoordRat (C.vec j) i • C.dualBasisRat j := by
      refine LatticeCone.eq_of_sum_mul_vec_eq hCnd fun l ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, LatticeCone.sum_dualBasisRat_mul_vec hCnd]
      by_cases hlj : l = j
      · subst hlj; simp [hij, LatticeCone.dualCoordRat_def]
      · rw [← hdel l hlj, LatticeCone.sum_dualBasisRat_mul_vec hDnd, ite_eq_right (Ne.symm hlj)]
        simp
    refine ⟨MvPolynomial.C (D.dualCoordRat (C.vec j) i), ?_⟩
    simp only [u, v, dualLinearFormRat_def, hbasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, add_mul, Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_mul, map_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  obtain ⟨Q₀, hQ₀⟩ : u j ∣ MvPolynomial.aeval u P * Pv - MvPolynomial.aeval v P * Pu := by
    let I : Ideal (MvPolynomial (Fin n) ℚ) := Ideal.span {u j}
    let π : MvPolynomial (Fin n) ℚ →+* MvPolynomial (Fin n) ℚ ⧸ I := Ideal.Quotient.mk I
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; change π _ = 0
    have hpi_uj : π (u j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
    have hpi_eq (i : Fin n) : π (v i) = π (u i) := by
      by_cases hij : i = j
      · have hvj_mem : v j ∈ I := by
          rw [Ideal.mem_span_singleton]; refine ⟨-MvPolynomial.C ((C.det * D.det : ℤ) : ℚ), ?_⟩
          have hDsq : MvPolynomial.C (D.det : ℚ) * MvPolynomial.C (D.det : ℚ) =
              (1 : MvPolynomial (Fin n) ℚ) := by
            rw [← map_mul]; rcases hDdet with h | h <;> simp [h]
          have h1 := congrArg (MvPolynomial.C (D.det : ℚ) * ·) hvj_sign
          rw [← mul_assoc, hDsq, one_mul] at h1; rw [h1, Int.cast_mul, map_mul]; ring
        rw [hij, Ideal.Quotient.eq_zero_iff_mem.2 hvj_mem, hpi_uj]
      · exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hdvd_ne i hij))
    have hpi_aeval : π (MvPolynomial.aeval v P) = π (MvPolynomial.aeval u P) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          hp, hpi_eq i]
    have hpi_prod : π Pv = π Pu := by
      simp only [Pu, Pv, map_prod]; exact Finset.prod_congr rfl fun i _ ↦ hpi_eq i
    rw [map_sub, map_mul, map_mul, hpi_aeval, hpi_prod, sub_self]
  let ι := algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
  have hι_ne (p : MvPolynomial (Fin n) ℚ) (hp : p ≠ 0) : ι p ≠ 0 := fun h0 ↦
    hp (IsFractionRing.injective (MvPolynomial (Fin n) ℚ)
      (FractionRing (MvPolynomial (Fin n) ℚ)) (by simpa [ι] using h0))
  have hCdet_ne : ι (MvPolynomial.C (C.det : ℚ)) ≠ 0 :=
    hι_ne _ (by simpa using (Int.cast_ne_zero (α := ℚ)).2 hCnd)
  have huj_ne : ι (u j) ≠ 0 := hι_ne _ (dualLinearFormRat_ne_zero hCnd j)
  have hPu_ne : ι Pu ≠ 0 :=
    hι_ne _ (Finset.prod_ne_zero_iff.2 fun i _ ↦ dualLinearFormRat_ne_zero hCnd i)
  have hPv_ne : ι Pv ≠ 0 :=
    hι_ne _ (Finset.prod_ne_zero_iff.2 fun i _ ↦ dualLinearFormRat_ne_zero hDnd i)
  have hCsq : ι (MvPolynomial.C (C.det : ℚ)) * ι (MvPolynomial.C (C.det : ℚ)) = 1 := by
    rw [← map_mul, ← map_mul]; rcases hCdet with h | h <;> simp [h]
  refine ⟨MvPolynomial.C (C.det : ℚ) * Q₀, ?_⟩
  rw [toddRatFunctionS_of_isNondegenerate hCnd, toddRatFunctionS_of_isNondegenerate hDnd,
    toddPolyFunctionT_def, coneToddPoly_of_isNonsingular hC,
    toddPolyFunctionT_def, coneToddPoly_of_isNonsingular hD]
  change ι (MvPolynomial.aeval u P) / ι (MvPolynomial.C (C.det : ℚ) * ∏ i, u i) +
      ι (MvPolynomial.aeval v P) / ι (MvPolynomial.C (D.det : ℚ) * ∏ i, v i) =
    ι (MvPolynomial.C (C.det : ℚ) * Q₀) / ι (Pu * Pv)
  rw [(Finset.mul_prod_erase Finset.univ u (Finset.mem_univ j)).symm,
    (Finset.mul_prod_erase Finset.univ v (Finset.mem_univ j)).symm,
    ← mul_assoc, ← mul_assoc, hvj_sign]
  change ι (MvPolynomial.aeval u P) / ι (MvPolynomial.C (C.det : ℚ) * u j * Pu) +
      ι (MvPolynomial.aeval v P) / ι (-(MvPolynomial.C (C.det : ℚ) * u j) * Pv) =
    ι (MvPolynomial.C (C.det : ℚ) * Q₀) / ι (Pu * Pv)
  simp only [map_mul, map_neg, neg_mul, div_neg, ← sub_eq_add_neg]
  have hQ₀' : ι (MvPolynomial.aeval u P) * ι Pv - ι (MvPolynomial.aeval v P) * ι Pu =
      ι (u j) * ι Q₀ := by simpa [map_sub, map_mul] using congrArg ι hQ₀
  field_simp [hCdet_ne, huj_ne, hPu_ne, hPv_ne]
  linear_combination hQ₀' - ι (u j) * ι Q₀ * hCsq

end TauCeti.Toric
