module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Series
public import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Volume
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ValuationExtension.Basic
public import Mathlib.FieldTheory.Minpoly.Basic

import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Valuation.Integral

/-!
# Minimal-Polynomial Degree and Newton-Polygon Coordinate Bounds

Establishes minimal-polynomial scaling, degree, integrality, and Newton-polygon coordinate bounds
for elements of a finite field extension `K / FractionRing (MvPolynomial (Fin d) k)` that are
integral over both `MvPolynomial (Fin d) k` and (after scaling by `X_0^{-M}`) the infinity
valuation subring `degInfSubring k d`.

## Main declarations

- `AlgebraicGeometry.CutkoskyProof.minpoly_mul_scalar_coeff`: coefficient scaling formula for
  `minpoly F (algebraMap F K α * f)`.
- `AlgebraicGeometry.CutkoskyProof.minpoly_natDegree_le_finrank`: degree bound
  `(minpoly F f).natDegree ≤ Module.finrank F K`.
- `AlgebraicGeometry.CutkoskyProof.minpoly_coeff_mem_valuationSubring`: integrality of minimal
  polynomial coefficients over a valuation subring.
- `AlgebraicGeometry.CutkoskyProof.minpoly_coeffs_mvPolynomial_bound`: polynomial integrality and
  total-degree bound `[K : F] * M` on minimal polynomial coefficients.
- `AlgebraicGeometry.CutkoskyProof.minpoly_psi_coord_bound`: Newton-polygon coordinate bound for
  the ramified value-group embedding `ψ : ValGroup V →ₗ[ℤ] (Fin d → ℤ)`.
-/

public section

universe u

namespace AlgebraicGeometry.CutkoskyProof

section MinpolyBounds

/-- Scaling the minimal polynomial of an integral element `f : K` by a nonzero scalar `α : F`:
`minpoly F (algebraMap F K α * f)` has the same `natDegree` as `minpoly F f`, and for
`j ≤ (minpoly F f).natDegree` its `j`-th coefficient is
`α ^ ((minpoly F f).natDegree - j) * (minpoly F f).coeff j`. -/
theorem minpoly_mul_scalar_coeff {F K : Type u} [Field F] [Field K] [Algebra F K]
    {f : K} (hf : _root_.IsIntegral F f) {α : F} (hα : α ≠ 0) :
    (minpoly F (algebraMap F K α * f)).natDegree = (minpoly F f).natDegree ∧
    ∀ j ≤ (minpoly F f).natDegree,
      (minpoly F (algebraMap F K α * f)).coeff j =
        α ^ ((minpoly F f).natDegree - j) * (minpoly F f).coeff j := by
  let P := minpoly F f
  let n := P.natDegree
  have hPn : P.coeff n = 1 := (minpoly.monic hf).coeff_natDegree
  let Q : Polynomial F :=
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (α ^ (n - j) * P.coeff j) * Polynomial.X ^ j
  have hQ_coeff : ∀ j, Q.coeff j = if j ≤ n then α ^ (n - j) * P.coeff j else 0 := by
    intro j
    have hsum : Q.coeff j = ∑ b ∈ Finset.range (n + 1),
        (Polynomial.C (α ^ (n - b) * P.coeff b) * Polynomial.X ^ b).coeff j :=
      map_sum (Polynomial.lcoeff F j) _ _
    rw [hsum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j ≤ n
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hjb : j ≠ b := fun h ↦ hj (h ▸ hbn)
      simp [hjb]
  have hQ_deg : Q.natDegree = n := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [hQ_coeff]; simp [not_le_of_gt hm]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hQ_coeff]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, hPn]
      exact one_ne_zero
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_coeff]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, hPn]
  have hQ_aeval : Polynomial.aeval (algebraMap F K α * f) Q = 0 := by
    have hsum : Polynomial.aeval (algebraMap F K α * f) Q =
        algebraMap F K (α ^ n) * Polynomial.aeval f P := by
      rw [Polynomial.aeval_eq_sum_range, hQ_deg, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hQ_coeff]
      simp only [hjn, ↓reduceIte, Algebra.smul_def, map_mul, map_pow, mul_pow]
      calc (algebraMap F K α ^ (n - j) * algebraMap F K (P.coeff j)) *
            (algebraMap F K α ^ j * f ^ j)
          = (algebraMap F K α ^ (n - j) * algebraMap F K α ^ j) *
            (algebraMap F K (P.coeff j) * f ^ j) := by ring
        _ = algebraMap F K α ^ n * (algebraMap F K (P.coeff j) * f ^ j) := by
            rw [← pow_add, Nat.sub_add_cancel hjn]
    rw [hsum, minpoly.aeval, mul_zero]
  have hdiv : minpoly F (algebraMap F K α * f) ∣ Q := minpoly.dvd F _ hQ_aeval
  have hle₁ : (minpoly F (algebraMap F K α * f)).natDegree ≤ n :=
    (Polynomial.natDegree_le_of_dvd hdiv hQ_monic.ne_zero).trans_eq hQ_deg
  have hf_int' : _root_.IsIntegral F (algebraMap F K α * f) :=
    (isIntegral_algebraMap (x := α)).mul hf
  have hle₂ : n ≤ (minpoly F (algebraMap F K α * f)).natDegree := by
    let P' := minpoly F (algebraMap F K α * f)
    let m := P'.natDegree
    have hP'm : P'.coeff m = 1 := (minpoly.monic hf_int').coeff_natDegree
    let Q' : Polynomial F :=
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((α⁻¹) ^ (m - j) * P'.coeff j) * Polynomial.X ^ j
    have hQ'_coeff : ∀ j, Q'.coeff j = if j ≤ m then (α⁻¹) ^ (m - j) * P'.coeff j else 0 := by
      intro j
      have hsum : Q'.coeff j = ∑ b ∈ Finset.range (m + 1),
          (Polynomial.C ((α⁻¹) ^ (m - b) * P'.coeff b) * Polynomial.X ^ b).coeff j :=
        map_sum (Polynomial.lcoeff F j) _ _
      rw [hsum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j ≤ m
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Ne.symm hbj]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hjb : j ≠ b := fun h ↦ hj (h ▸ hbm)
        simp [hjb]
    have hQ'_deg : Q'.natDegree = m := by
      refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hQ'_coeff]; simp [not_le_of_gt hk]) (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hQ'_coeff]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, hP'm]
      exact one_ne_zero
    have hQ'_ne : Q' ≠ 0 := fun h0 ↦ by
      have := hQ'_coeff m
      rw [h0, Polynomial.coeff_zero] at this
      simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, hP'm] at this
      exact one_ne_zero this.symm
    have hQ'_aeval : Polynomial.aeval f Q' = 0 := by
      have hf_eq : f = algebraMap F K α⁻¹ * (algebraMap F K α * f) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul]
      have hsum : Polynomial.aeval f Q' =
          algebraMap F K ((α⁻¹) ^ m) * Polynomial.aeval (algebraMap F K α * f) P' := by
        rw [Polynomial.aeval_eq_sum_range, hQ'_deg, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hQ'_coeff]
        simp only [hjm, ↓reduceIte, Algebra.smul_def, map_mul, map_pow]
        have hfpow : f ^ j = (algebraMap F K α⁻¹) ^ j * (algebraMap F K α * f) ^ j := by
          rw [← mul_pow, ← hf_eq]
        rw [hfpow]
        calc (algebraMap F K α⁻¹ ^ (m - j) * algebraMap F K (P'.coeff j)) *
              (algebraMap F K α⁻¹ ^ j * (algebraMap F K α * f) ^ j)
            = (algebraMap F K α⁻¹ ^ (m - j) * algebraMap F K α⁻¹ ^ j) *
              (algebraMap F K (P'.coeff j) * (algebraMap F K α * f) ^ j) := by ring
          _ = algebraMap F K α⁻¹ ^ m *
              (algebraMap F K (P'.coeff j) * (algebraMap F K α * f) ^ j) := by
              rw [← pow_add, Nat.sub_add_cancel hjm]
      rw [hsum, minpoly.aeval, mul_zero]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd F f hQ'_aeval) hQ'_ne).trans_eq hQ'_deg
  have hdeg_eq : (minpoly F (algebraMap F K α * f)).natDegree = n := le_antisymm hle₁ hle₂
  have hPQ : minpoly F (algebraMap F K α * f) = Q := by
    obtain ⟨c, hc⟩ := hdiv
    have hc_ne : c ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hc, h0, mul_zero])
    have hc_deg : c.natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hc
      rw [Polynomial.natDegree_mul (minpoly.ne_zero hf_int') hc_ne, hQ_deg, hdeg_eq] at h
      omega
    have hlc := congrArg Polynomial.leadingCoeff hc
    rw [Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, (minpoly.monic hf_int').leadingCoeff,
      one_mul] at hlc
    have hc1 : c = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
      have : c.coeff 0 = 1 := by
        rw [← hc_deg]; exact hlc.symm
      rw [this, map_one]
    rw [hc, hc1, mul_one]
  refine ⟨hdeg_eq, fun j hj ↦ ?_⟩
  have hjn : j ≤ n := hj
  rw [hPQ, hQ_coeff]
  simp only [hjn, ↓reduceIte]
  rfl

/-- For a finite extension `K / F`, the degree `(minpoly F f).natDegree` is at most
`Module.finrank F K`. -/
theorem minpoly_natDegree_le_finrank {F K : Type u} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (f : K) :
    (minpoly F f).natDegree ≤ Module.finrank F K := by
  have hf : _root_.IsIntegral F f := Algebra.IsIntegral.isIntegral f
  let n := (minpoly F f).natDegree
  have hli : LinearIndependent F (fun j : Fin n ↦ f ^ (j : ℕ)) := by
    refine linearIndependent_iff'.mpr fun t c hsum i hit ↦ by_contradiction fun hci ↦ ?_
    let Q : Polynomial F := ∑ j ∈ t, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
    have hQ_coeff : ∀ m : ℕ, Q.coeff m =
        if hm : ∃ j ∈ t, (j : ℕ) = m then c hm.choose else 0 := by
      intro m
      have h1 : Q.coeff m = ∑ j ∈ t, (Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).coeff m :=
        map_sum (Polynomial.lcoeff F m) _ _
      rw [h1]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hm : ∃ j ∈ t, (j : ℕ) = m
      · simp only [hm, ↓reduceDIte]
        obtain ⟨hj_mem, hj_eq⟩ := hm.choose_spec
        rw [Finset.sum_eq_single hm.choose]
        · simp [hj_eq]
        · intro b _ hbne
          have hne : m ≠ (b : ℕ) := fun heq ↦ hbne (Fin.ext (heq.symm.trans hj_eq.symm))
          simp [hne]
        · intro hnot; exact absurd hj_mem hnot
      · simp only [hm, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hne : m ≠ (b : ℕ) := fun heq ↦ hm ⟨b, hb, heq.symm⟩
        simp [hne]
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hci <| by
      have h1 := hQ_coeff (i : ℕ)
      rw [h0, Polynomial.coeff_zero] at h1
      have hex : ∃ j ∈ t, (j : ℕ) = (i : ℕ) := ⟨i, hit, rfl⟩
      simp only [hex, ↓reduceDIte] at h1
      have hchoose : hex.choose = i := Fin.ext hex.choose_spec.2
      rw [hchoose] at h1
      exact h1.symm
    have hQ_deg : Q.natDegree < n := by
      by_cases hQ0 : Q.natDegree = 0
      · rw [hQ0]; exact Fin.pos i
      · have hne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
        rw [hQ_coeff] at hne
        by_cases hm : ∃ j ∈ t, (j : ℕ) = Q.natDegree
        · rw [← hm.choose_spec.2]; exact hm.choose.2
        · simp [hm] at hne
    have hQ_aeval : Polynomial.aeval f Q = 0 := by
      simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        ← Algebra.smul_def]
      exact hsum
    have hdvd := minpoly.dvd F f hQ_aeval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQ_ne
    omega
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

/-- Every coefficient of `minpoly F x` for an element `x : K` integral over a valuation subring
`W : ValuationSubring F` lies in `W`. -/
theorem minpoly_coeff_mem_valuationSubring {F K : Type u} [Field F] [Field K] [Algebra F K]
    (W : ValuationSubring F) {x : K} (hx : _root_.IsIntegral W x) (j : ℕ) :
    (minpoly F x).coeff j ∈ W := by
  have hW_int : W.valuation.Integers W :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun y ↦ (W.valuation_le_one_iff y.1).mpr y.2
      exists_of_le_one := fun {y} hy ↦ ⟨⟨y, (W.valuation_le_one_iff y).mp hy⟩, rfl⟩ }
  let _ : IsIntegrallyClosed W := hW_int.isIntegrallyClosed
  let _ : IsFractionRing W F := hW_int.isFractionRing
  have heq := minpoly.isIntegrallyClosed_eq_field_fractions' (R := W) F hx
  rw [heq, Polynomial.coeff_map]
  exact ((minpoly W x).coeff j).2

/-- If `f : K` is integral over `MvPolynomial (Fin d) k` and `(X 0)⁻¹ ^ M * f` is integral over
`degInfSubring k d`, then every coefficient of `minpoly (FractionRing (MvPolynomial (Fin d) k)) f`
comes from a polynomial `cR j : MvPolynomial (Fin d) k`, with
`(cR j).totalDegree ≤ Module.finrank (FractionRing (MvPolynomial (Fin d) k)) K * M` for all
`j ≤ (minpoly (FractionRing (MvPolynomial (Fin d) k)) f).natDegree`. -/
theorem minpoly_coeffs_mvPolynomial_bound (k : Type u) [Field k] (d : ℕ) (hd : 0 < d)
    (K : Type u) [Field K]
    [Algebra (MvPolynomial (Fin d) k) K]
    [Algebra (FractionRing (MvPolynomial (Fin d) k)) K]
    [IsScalarTower (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) K]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin d) k)) K]
    (M : ℕ) {f : K}
    (hfR : f ∈ integralClosure (MvPolynomial (Fin d) k) K)
    (hfInf : (algebraMap (FractionRing (MvPolynomial (Fin d) k)) K
      ((algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
        (MvPolynomial.X ⟨0, hd⟩))⁻¹)) ^ M * f ∈ integralClosure (degInfSubring k d) K) :
    ∃ cR : ℕ → MvPolynomial (Fin d) k,
      (∀ j : ℕ,
        algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (cR j) =
          (minpoly (FractionRing (MvPolynomial (Fin d) k)) f).coeff j) ∧
      (∀ j ≤ (minpoly (FractionRing (MvPolynomial (Fin d) k)) f).natDegree,
        (cR j).totalDegree ≤
          Module.finrank (FractionRing (MvPolynomial (Fin d) k)) K * M) := by
  let R := MvPolynomial (Fin d) k
  let F := FractionRing R
  let n_ext := Module.finrank F K
  have hfF : _root_.IsIntegral F f := Algebra.IsIntegral.isIntegral f
  let P := minpoly F f
  let degP := P.natDegree
  have hdegP_le : degP ≤ n_ext := minpoly_natDegree_le_finrank f
  have hP_in_R : ∀ j : ℕ, ∃ c : R, algebraMap R F c = P.coeff j := by
    intro j
    have heq := minpoly.isIntegrallyClosed_eq_field_fractions' (R := R) F hfR
    refine ⟨(minpoly R f).coeff j, ?_⟩
    change algebraMap R F ((minpoly R f).coeff j) = (minpoly F f).coeff j
    rw [heq, Polynomial.coeff_map]
  choose cR hcR using hP_in_R
  refine ⟨cR, hcR, fun j hj ↦ ?_⟩
  let t : F := (algebraMap R F (MvPolynomial.X ⟨0, hd⟩))⁻¹
  have hX0 : algebraMap R F (MvPolynomial.X ⟨0, hd⟩) ≠ 0 := by
    intro h0
    have hX : (MvPolynomial.X ⟨0, hd⟩ : R) = 0 :=
      IsFractionRing.injective R F (h0.trans (map_zero (algebraMap R F)).symm)
    have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : k))) hX
    simp at h1
  have htM0 : t ^ M ≠ 0 := pow_ne_zero M (inv_ne_zero hX0)
  have hcoeff_scaled := (minpoly_mul_scalar_coeff hfF htM0).2 j hj
  have hcoeff_inf : (minpoly F (algebraMap F K (t ^ M) * f)).coeff j ∈ degInfSubring k d := by
    have hfInf' : _root_.IsIntegral (degInfSubring k d) (algebraMap F K (t ^ M) * f) := by
      rw [map_pow]
      exact hfInf
    exact minpoly_coeff_mem_valuationSubring (degInfSubring k d) hfInf' j
  rw [hcoeff_scaled, ← pow_mul] at hcoeff_inf
  have hcrj : (minpoly F f).coeff j = algebraMap R F (cR j) := (hcR j).symm
  rw [hcrj] at hcoeff_inf
  have hle := totalDegree_le_of_inv_X_pow_mul_mem k d (M := M * (degP - j)) (p := cR j)
    (by simpa only [t, degP, P] using hcoeff_inf)
  exact hle.trans (by
    rw [Nat.mul_comm M (degP - j)]
    exact Nat.mul_le_mul_right M ((Nat.sub_le degP j).trans hdegP_le))

/-- Newton-polygon coordinate bound on a value-group homomorphism `ψ : ValGroup V →ₗ[ℤ] (Fin d → ℤ)`
satisfying `ψ (ι₀ α) = e_ram • lexFinsuppToPiIntAddEquiv d α`: if `f ≠ 0` is integral over
`MvPolynomial (Fin d) k` and `(X 0)⁻¹ ^ M * f` is integral over `degInfSubring k d`, then its
valuation `γ` satisfies
`|((ψ γ l : ℤ) : ℝ)| ≤ e_ram * Module.finrank (FractionRing (MvPolynomial (Fin d) k)) K * M` for
every `l : Fin d`. -/
theorem minpoly_psi_coord_bound (k : Type u) [Field k] (d : ℕ) (hd : 0 < d)
    (K : Type u) [Field K] [Algebra k K]
    [Algebra (MvPolynomial (Fin d) k) K]
    [Algebra (FractionRing (MvPolynomial (Fin d) k)) K]
    [IsScalarTower (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) K]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin d) k)) K]
    (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V)
    (ι₀ : Lex (Fin d →₀ ℤ) →+ ValGroup V)
    (hι₀_spec : ∀ (x : FractionRing (MvPolynomial (Fin d) k)) (γ : Lex (Fin d →₀ ℤ)),
      lexFlagValFrac k d x = (γ : WithTop _) →
        algebraValuationOfValuationSubring V hk (algebraMap _ K x) = (ι₀ γ : WithTop _))
    (e_ram : ℕ) (ψ : ValGroup V →ₗ[ℤ] (Fin d → ℤ))
    (hψ_ι₀ : ∀ α : Lex (Fin d →₀ ℤ),
      ψ (ι₀ α) = (e_ram : ℤ) • lexFinsuppToPiIntAddEquiv d α)
    (M : ℕ) {f : K} (hf0 : f ≠ 0)
    (hfR : f ∈ integralClosure (MvPolynomial (Fin d) k) K)
    (hfInf : (algebraMap (FractionRing (MvPolynomial (Fin d) k)) K
      ((algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
        (MvPolynomial.X ⟨0, hd⟩))⁻¹)) ^ M * f ∈ integralClosure (degInfSubring k d) K)
    {γ : ValGroup V} (hvf : algebraValuationOfValuationSubring V hk f = (γ : WithTop _))
    (l : Fin d) :
    |((ψ γ l : ℤ) : ℝ)| ≤
      (e_ram : ℝ) * (Module.finrank (FractionRing (MvPolynomial (Fin d) k)) K : ℝ) * (M : ℝ) := by
  classical
  let R := MvPolynomial (Fin d) k
  let F := FractionRing R
  let v₀ := lexFlagValFrac k d
  let v := algebraValuationOfValuationSubring V hk
  let eqFinsupp := lexFinsuppToPiIntAddEquiv d
  let n_ext := Module.finrank F K
  have hfF : _root_.IsIntegral F f := Algebra.IsIntegral.isIntegral f
  let P := minpoly F f
  let degP := P.natDegree
  obtain ⟨cR, hcR, hdeg_cR⟩ := minpoly_coeffs_mvPolynomial_bound k d hd K M hfR hfInf
  have hsum0 : ∑ j ∈ Finset.range (degP + 1), algebraMap F K (P.coeff j) * f ^ j = 0 := by
    have h := minpoly.aeval F f
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa only [Algebra.smul_def] using h
  have hdegP_mem : degP ∈ Finset.range (degP + 1) := Finset.mem_range.mpr (Nat.lt_succ_self degP)
  have hterm_top_ne : algebraMap F K (P.coeff degP) * f ^ degP ≠ 0 := by
    have hPmon : P.coeff degP = 1 := (minpoly.monic hfF).coeff_natDegree
    rw [hPmon, map_one, one_mul]
    exact pow_ne_zero degP hf0
  let terms : ℕ → K := fun j ↦ algebraMap F K (P.coeff j) * f ^ j
  obtain ⟨j₀, hj₀, hmin⟩ :=
    (Finset.range (degP + 1)).exists_min_image (fun j ↦ v (terms j)) ⟨degP, hdegP_mem⟩
  have hterm_j₀_ne : terms j₀ ≠ 0 := fun h0 ↦ by
    have hle := hmin degP hdegP_mem
    rw [h0, v.map_zero, top_le_iff, v.map_eq_top_iff] at hle
    exact hterm_top_ne hle
  have hex_j₁ : ∃ j₁ ∈ Finset.range (degP + 1), j₁ ≠ j₀ ∧ v (terms j₁) = v (terms j₀) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ j ∈ Finset.range (degP + 1), j ≠ j₀ → v (terms j₀) < v (terms j) :=
      fun j hj hne ↦ lt_of_le_of_ne (hmin j hj) (Ne.symm (hno j hj hne))
    have hval := v.toLinearValuation.map_sum_eq_of_lt hj₀ hterm_j₀_ne hlt
    rw [hsum0, v.toLinearValuation_apply, v.map_zero, eq_comm, v.toLinearValuation_apply,
      v.map_eq_top_iff] at hval
    exact hterm_j₀_ne hval
  obtain ⟨j₁, hj₁, hj₁_ne, hveq⟩ := hex_j₁
  have hterm_j₁_ne : terms j₁ ≠ 0 := fun h0 ↦ by
    rw [h0, v.map_zero, eq_comm, v.map_eq_top_iff] at hveq
    exact hterm_j₀_ne hveq
  have hc₀_ne : cR j₀ ≠ 0 := fun h0 ↦ hterm_j₀_ne <| by
    dsimp only [terms, P]
    rw [← hcR j₀, h0, map_zero, map_zero, zero_mul]
  have hc₁_ne : cR j₁ ≠ 0 := fun h0 ↦ hterm_j₁_ne <| by
    dsimp only [terms, P]
    rw [← hcR j₁, h0, map_zero, map_zero, zero_mul]
  have hc₀F_ne : algebraMap R F (cR j₀) ≠ 0 := fun h0 ↦
    hc₀_ne (IsFractionRing.injective R F (h0.trans (map_zero (algebraMap R F)).symm))
  have hc₁F_ne : algebraMap R F (cR j₁) ≠ 0 := fun h0 ↦
    hc₁_ne (IsFractionRing.injective R F (h0.trans (map_zero (algebraMap R F)).symm))
  obtain ⟨α₀, hα₀⟩ := v₀.toLinearValuation.exists_coe_eq_of_ne_zero hc₀F_ne
  obtain ⟨α₁, hα₁⟩ := v₀.toLinearValuation.exists_coe_eq_of_ne_zero hc₁F_ne
  rw [v₀.toLinearValuation_apply] at hα₀ hα₁
  have hveq' : ι₀ α₁ + j₁ • γ = ι₀ α₀ + j₀ • γ := by
    have h1 : v (algebraMap F K (P.coeff j₁) * f ^ j₁) =
        v (algebraMap F K (P.coeff j₀) * f ^ j₀) := hveq
    have hvf' : v f = (γ : WithTop _) := hvf
    have hP1 : P.coeff j₁ = algebraMap R F (cR j₁) := (hcR j₁).symm
    have hP0 : P.coeff j₀ = algebraMap R F (cR j₀) := (hcR j₀).symm
    have hv1 : v (algebraMap F K (algebraMap R F (cR j₁))) = (ι₀ α₁ : WithTop _) :=
      hι₀_spec (algebraMap R F (cR j₁)) α₁ hα₁
    have hv0 : v (algebraMap F K (algebraMap R F (cR j₀))) = (ι₀ α₀ : WithTop _) :=
      hι₀_spec (algebraMap R F (cR j₀)) α₀ hα₀
    rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow, hvf', hP1, hP0, hv1, hv0,
      ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_eq_coe] at h1
    exact h1
  have hdiff_z : ((j₁ : ℤ) - (j₀ : ℤ)) • γ = ι₀ (α₀ - α₁) := by
    rw [map_sub, sub_smul, natCast_zsmul, natCast_zsmul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hveq')
  have hψ_diff := congrArg (fun g ↦ ψ g l) hdiff_z
  rw [map_zsmul, hψ_ι₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    map_sub, Pi.sub_apply] at hψ_diff
  have hj_ne_z : ((j₁ : ℤ) - (j₀ : ℤ)) ≠ 0 := by
    intro h0
    exact hj₁_ne (Nat.cast_inj.mp (sub_eq_zero.mp h0))
  have hj_abs_ge : (1 : ℝ) ≤ |(((j₁ : ℤ) - (j₀ : ℤ) : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |(j₁ : ℤ) - (j₀ : ℤ)| := Int.one_le_abs hj_ne_z
    exact_mod_cast this
  have hb₀ := lexFlagValFrac_coord_bound k d hc₀_ne hα₀ l
  have hb₁ := lexFlagValFrac_coord_bound k d hc₁_ne hα₁ l
  have hd₀ := hdeg_cR j₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀))
  have hd₁ := hdeg_cR j₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁))
  have habs_α : |((eqFinsupp α₀ l - eqFinsupp α₁ l : ℤ) : ℝ)| ≤ (n_ext : ℝ) * (M : ℝ) := by
    have h0l : (0 : ℤ) ≤ eqFinsupp α₀ l ∧ eqFinsupp α₀ l ≤ ((n_ext * M : ℕ) : ℤ) :=
      ⟨hb₀.1, hb₀.2.trans (Nat.cast_le.mpr hd₀)⟩
    have h1l : (0 : ℤ) ≤ eqFinsupp α₁ l ∧ eqFinsupp α₁ l ≤ ((n_ext * M : ℕ) : ℤ) :=
      ⟨hb₁.1, hb₁.2.trans (Nat.cast_le.mpr hd₁)⟩
    have habs_int : |eqFinsupp α₀ l - eqFinsupp α₁ l| ≤ ((n_ext * M : ℕ) : ℤ) :=
      abs_le.mpr ⟨by omega, by omega⟩
    have habs_r : |((eqFinsupp α₀ l - eqFinsupp α₁ l : ℤ) : ℝ)| ≤ ((n_ext * M : ℕ) : ℝ) := by
      exact_mod_cast habs_int
    simpa only [Nat.cast_mul] using habs_r
  have hmul_r : |(((j₁ : ℤ) - (j₀ : ℤ) : ℤ) : ℝ)| * |((ψ γ l : ℤ) : ℝ)| =
      (e_ram : ℝ) * |((eqFinsupp α₀ l - eqFinsupp α₁ l : ℤ) : ℝ)| := by
    have hcast := congrArg (fun z : ℤ ↦ |(z : ℝ)|) hψ_diff
    simp only [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast] at hcast
    exact hcast
  calc |((ψ γ l : ℤ) : ℝ)|
      = 1 * |((ψ γ l : ℤ) : ℝ)| := (one_mul _).symm
    _ ≤ |(((j₁ : ℤ) - (j₀ : ℤ) : ℤ) : ℝ)| * |((ψ γ l : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right hj_abs_ge (abs_nonneg _)
    _ = (e_ram : ℝ) * |((eqFinsupp α₀ l - eqFinsupp α₁ l : ℤ) : ℝ)| := hmul_r
    _ ≤ (e_ram : ℝ) * ((n_ext : ℝ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left habs_α (Nat.cast_nonneg _)
    _ = (e_ram : ℝ) * (n_ext : ℝ) * (M : ℝ) := by ring

end MinpolyBounds

end AlgebraicGeometry.CutkoskyProof
