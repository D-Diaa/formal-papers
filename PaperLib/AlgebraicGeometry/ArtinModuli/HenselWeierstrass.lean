module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import TauCeti.RingTheory.Henselian.Section
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import Mathlib.RingTheory.MvPowerSeries.Ideal
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Tougeron's Multivariate Hensel–Newton Lemma, Nagata Automorphisms, and Weierstrass Division

This module supplies three commutative-algebra engines used in Artin's approximation theorem:

1. **Tougeron's Multivariate Hensel–Newton Lemma** (`tougeron_hensel_newton`): over any Henselian
   local integral domain `A`, a system `g : Fin h → MvPolynomial (Fin N) A` with an `h × h`
   Jacobian minor `d = det(∂g_i / ∂W_{σ j})(w₀) ≠ 0` and `g_i(w₀) ∈ d² · J` (for an open ideal
   `J ≤ 𝔪_A` containing a power of `𝔪_A`) admits a true zero `w : Fin N → A` with
   `w ν - w₀ ν ∈ (d) · J`. The proof constructs the rescaled étale algebra
   `A[Z₁,…,Z_h]/(G₁,…,G_h)[1/det(J_G)]` and invokes `TauCeti.HenselianRing.comp_bijective`.
2. **Nagata Change of Variables** (`nagataPolyEquiv`, `nagataPowerSeriesEquiv`,
   `exists_nagata_weierstrass_regular`): for any nonzero `f ∈ MvPowerSeries (Fin (n + 1)) k`,
   there exist positive exponents `m : Fin n → ℕ` such that the polynomial/power-series
   automorphism `X 0 ↦ X 0`, `X (succ i) ↦ X (succ i) + (X 0) ^ (m i)` makes `f` regular in `X 0`
   modulo `(X 1, …, X n)`.
3. **Multivariate Power Series Completeness & Polynomial Weierstrass Division**
   (`isAdicComplete_mvPowerSeries_fin`, `dvd_of_coe_dvd_of_isDistinguishedAt`): proves that
   `MvPowerSeries (Fin n) R` is `𝔪`-adically complete over any `𝔪`-adically complete local ring
   `R`, and that divisibility by a distinguished polynomial in `R⟦X⟧` descends to divisibility in
   `R[X]`.

## Main declarations

- Taylor expansion, étale Jacobian criterion, and Tougeron's Hensel–Newton lemma:
  `mvPoly_taylor_mod_sq`, `etale_quotient_away_jacobian`, `mvPoly_scaled_taylor`,
  `tougeron_hensel_newton`.
- Nagata polynomial and power-series automorphisms and Weierstrass regularity:
  `nagataPolySubst`, `nagataPolySubstInv`, `nagataPolyEquiv`, `nagataSeriesSubst`,
  `nagataSeriesSubstInv`, `hasSubst_nagataSeriesSubst`, `hasSubst_nagataSeriesSubstInv`,
  `nagataPowerSeriesEquiv`, `nagataPowerSeriesEquiv_coe`, `map_nagataPowerSeriesEquiv`,
  `exists_nagata_weierstrass_regular`.
- Power-series `𝔪`-adic completeness and polynomial Weierstrass division descent:
  `isAdicComplete_of_ringEquiv`, `coeff_mem_pow_maximalIdeal_of_mem_pow`,
  `mem_pow_maximalIdeal_of_coeff_mem`, `isAdicComplete_powerSeries`,
  `isAdicComplete_mvPowerSeries_fin`, `dvd_of_coe_dvd_of_isDistinguishedAt`.
-/

@[expose] public section

open IsLocalRing MvPolynomial

universe u v

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Polynomial Taylor Expansion and Étale Jacobian Criterion -/

section TaylorAndEtale

variable {A : Type u} [CommRing A]

/-- First-order Taylor expansion of a multivariate polynomial over a square-zero ideal `I`:
if `I ^ 2 = ⊥` and `ε s ∈ I` for all `s`, then
`aeval (x + ε) P = aeval x P + ∑ s, aeval x (pderiv s P) * ε s`. -/
theorem mvPoly_taylor_mod_sq {σ : Type*} [Fintype σ]
    {B : Type*} [CommRing B] [Algebra A B] {I : Ideal B} (hI : I ^ 2 = ⊥)
    (x ε : σ → B) (hε : ∀ s, ε s ∈ I) (P : MvPolynomial σ A) :
    MvPolynomial.aeval (x + ε) P =
      MvPolynomial.aeval x P + ∑ s : σ, MvPolynomial.aeval x (MvPolynomial.pderiv s P) * ε s := by
  classical
  have hmul_zero : ∀ u v : B, u ∈ I → v ∈ I → u * v = 0 := fun u v hu hv ↦ by
    have hmem : u * v ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hu hv
    rwa [hI, Ideal.mem_bot] at hmem
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p s hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Pi.add_apply, Derivation.leibniz,
      map_add, MvPolynomial.pderiv_X, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [hp]
    have hcross : (∑ t : σ, MvPolynomial.aeval x (MvPolynomial.pderiv t p) * ε t) * ε s = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun t _ ↦ by
        rw [mul_assoc, hmul_zero (ε t) (ε s) (hε t) (hε s), mul_zero]
    have hterm' : ∑ t : σ,
        x s * MvPolynomial.aeval x (MvPolynomial.pderiv t p) * ε t =
        (∑ t : σ, MvPolynomial.aeval x (MvPolynomial.pderiv t p) * ε t) * x s := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hdelta' : ∑ t : σ,
        MvPolynomial.aeval x p * (if t = s then (1 : B) else 0) * ε t =
        MvPolynomial.aeval x p * ε s := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [hts]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hpi : ∀ t : σ,
        MvPolynomial.aeval x (Pi.single (M := fun _ ↦ MvPolynomial σ A) t 1 s) =
        if t = s then (1 : B) else 0 := fun t ↦ by
      by_cases hts : t = s
      · subst hts; simp
      · simp [Ne.symm hts, hts]
    simp_rw [hpi]
    rw [hdelta', hterm']
    calc (MvPolynomial.aeval x p +
            ∑ t : σ, MvPolynomial.aeval x (MvPolynomial.pderiv t p) * ε t) * (x s + ε s)
        = MvPolynomial.aeval x p * x s + MvPolynomial.aeval x p * ε s +
          (∑ t : σ, MvPolynomial.aeval x (MvPolynomial.pderiv t p) * ε t) * x s +
          (∑ t : σ, MvPolynomial.aeval x (MvPolynomial.pderiv t p) * ε t) * ε s := by ring
      _ = MvPolynomial.aeval x p * x s +
          (MvPolynomial.aeval x p * ε s +
           (∑ t : σ, MvPolynomial.aeval x (MvPolynomial.pderiv t p) * ε t) * x s) := by
            rw [hcross, add_zero]; ring

/-- **Étale Jacobian Criterion**: for `h` polynomials `G : Fin h → MvPolynomial (Fin h) A` in `h`
variables, the localization of `A[Z₁,…,Z_h] ⧸ (G₁,…,G_h)` at the Jacobian determinant
`det(∂G_i/∂Z_j)` is an étale `A`-algebra. -/
theorem etale_quotient_away_jacobian (h : ℕ) (G : Fin h → MvPolynomial (Fin h) A) :
    let I_G : Ideal (MvPolynomial (Fin h) A) := Ideal.span (Set.range G)
    let Q := MvPolynomial (Fin h) A ⧸ I_G
    let detJ : Q := Ideal.Quotient.mk I_G
      (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv j (G i)))
    Algebra.Etale A (Localization.Away detJ) := by
  intro I_G Q detJ
  have hfpQ : Algebra.FinitePresentation A Q :=
    Algebra.FinitePresentation.quotient (R := A) (I := I_G) (Submodule.fg_span (Set.finite_range G))
  have hfp : Algebra.FinitePresentation A (Localization.Away detJ) :=
    Algebra.FinitePresentation.trans A Q (Localization.Away detJ)
  have hfe : Algebra.FormallyEtale A (Localization.Away detJ) := by
    rw [Algebra.FormallyEtale.iff_comp_bijective]
    intro B _ _ I hI
    let mkI : B →ₐ[A] B ⧸ I := Ideal.Quotient.mkₐ A I
    have hmk_surj : Function.Surjective mkI := Ideal.Quotient.mk_surjective
    have hloc_ext : ∀ (f₁ f₂ : Localization.Away detJ →ₐ[A] B),
        (∀ j : Fin h, f₁ (algebraMap Q _ (Ideal.Quotient.mk I_G (MvPolynomial.X j))) =
          f₂ (algebraMap Q _ (Ideal.Quotient.mk I_G (MvPolynomial.X j)))) → f₁ = f₂ := by
      intro f₁ f₂ hX
      apply IsLocalization.algHom_ext (Submonoid.powers detJ)
      apply AlgHom.ext; intro q
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
      change (f₁.comp (IsScalarTower.toAlgHom A Q _)).comp (Ideal.Quotient.mkₐ A I_G) P =
        (f₂.comp (IsScalarTower.toAlgHom A Q _)).comp (Ideal.Quotient.mkₐ A I_G) P
      congr 1
      exact MvPolynomial.algHom_ext fun j ↦ hX j
    constructor
    · -- Injectivity of reduction mod `I`
      intro f₁ f₂ hcomp
      let zOf (f : Localization.Away detJ →ₐ[A] B) : Fin h → B :=
        fun j ↦ f (algebraMap Q _ (Ideal.Quotient.mk I_G (MvPolynomial.X j)))
      let z₁ : Fin h → B := zOf f₁
      let z₂ : Fin h → B := zOf f₂
      have heval : ∀ (f : Localization.Away detJ →ₐ[A] B) (P : MvPolynomial (Fin h) A),
          MvPolynomial.aeval (zOf f) P = f (algebraMap Q _ (Ideal.Quotient.mk I_G P)) := by
        intro f P
        have : MvPolynomial.aeval (zOf f) =
            (f.comp (IsScalarTower.toAlgHom A Q _)).comp (Ideal.Quotient.mkₐ A I_G) :=
          MvPolynomial.algHom_ext fun j ↦ by simp [zOf]; rfl
        exact congrFun (congrArg DFunLike.coe this) P
      let ε : Fin h → B := z₂ - z₁
      have hε : ∀ j, ε j ∈ I := fun j ↦ by
        have hq : mkI (z₁ j) = mkI (z₂ j) := AlgHom.congr_fun hcomp _
        exact (Ideal.Quotient.eq (I := I)).mp hq.symm
      have hz₂_eq : z₂ = z₁ + ε := by ext j; simp [ε]
      let Jmat : Matrix (Fin h) (Fin h) B :=
        Matrix.of fun i j ↦ MvPolynomial.aeval z₁ (MvPolynomial.pderiv j (G i))
      have hJdet : IsUnit Jmat.det := by
        have hdet_eq : Jmat.det =
            MvPolynomial.aeval z₁
              (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv j (G i))) := by
          change Jmat.det = (MvPolynomial.aeval z₁).toRingHom (Matrix.det _)
          rw [RingHom.map_det]
          congr 1
        rw [hdet_eq, heval f₁]
        exact (IsLocalization.Away.algebraMap_isUnit detJ).map f₁
      have hG : ∀ (f : Localization.Away detJ →ₐ[A] B) (i : Fin h),
          MvPolynomial.aeval (zOf f) (G i) = 0 := fun f i ↦ by
        rw [heval f]
        have : Ideal.Quotient.mk I_G (G i) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i, rfl⟩)
        rw [this, map_zero, map_zero]
      have hlin : Jmat.mulVec ε = 0 := by
        ext i
        have htay := mvPoly_taylor_mod_sq hI z₁ ε hε (G i)
        rw [← hz₂_eq, hG f₂ i, hG f₁ i, zero_add] at htay
        simpa [Matrix.mulVec, dotProduct, Jmat] using htay.symm
      have hε0 : ε = 0 := by
        have hmul := congrArg (Jmat⁻¹.mulVec) hlin
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hmul
        exact hmul
      exact hloc_ext f₁ f₂ fun j ↦ by
        have := congrFun hε0 j
        exact (sub_eq_zero.mp this).symm
    · -- Surjectivity of reduction mod `I`
      intro φ
      let zbar : Fin h → B ⧸ I := fun j ↦
        φ (algebraMap Q _ (Ideal.Quotient.mk I_G (MvPolynomial.X j)))
      choose z₀ hz₀ using fun j ↦ hmk_surj (zbar j)
      have heval_bar : ∀ P : MvPolynomial (Fin h) A,
          mkI (MvPolynomial.aeval z₀ P) = φ (algebraMap Q _ (Ideal.Quotient.mk I_G P)) := fun P ↦ by
        have : mkI.comp (MvPolynomial.aeval z₀) =
            (φ.comp (IsScalarTower.toAlgHom A Q _)).comp (Ideal.Quotient.mkₐ A I_G) :=
          MvPolynomial.algHom_ext fun j ↦ by simp [hz₀, zbar]; rfl
        exact congrFun (congrArg DFunLike.coe this) P
      let Jmat : Matrix (Fin h) (Fin h) B :=
        Matrix.of fun i j ↦ MvPolynomial.aeval z₀ (MvPolynomial.pderiv j (G i))
      have hJdet_bar : IsUnit (mkI Jmat.det) := by
        have hdet_eq : Jmat.det =
            MvPolynomial.aeval z₀
              (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv j (G i))) := by
          change Jmat.det = (MvPolynomial.aeval z₀).toRingHom (Matrix.det _)
          rw [RingHom.map_det]
          congr 1
        rw [hdet_eq, heval_bar]
        exact (IsLocalization.Away.algebraMap_isUnit detJ).map φ
      have hJdet : IsUnit Jmat.det :=
        (IsNilpotent.isUnit_quotient_mk_iff (⟨2, hI⟩ : IsNilpotent I)).mp hJdet_bar
      let gval : Fin h → B := fun i ↦ MvPolynomial.aeval z₀ (G i)
      have hgval_mem : ∀ i, gval i ∈ I := fun i ↦ by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change mkI (MvPolynomial.aeval z₀ (G i)) = 0
        rw [heval_bar]
        have : Ideal.Quotient.mk I_G (G i) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i, rfl⟩)
        rw [this, map_zero, map_zero]
      let ε : Fin h → B := -(Jmat⁻¹.mulVec gval)
      have hε : ∀ j, ε j ∈ I := fun j ↦ by
        simp only [ε, Pi.neg_apply, Matrix.mulVec, dotProduct]
        exact I.neg_mem (I.sum_mem fun i _ ↦ I.mul_mem_left _ (hgval_mem i))
      let z : Fin h → B := z₀ + ε
      have hGz : ∀ i, MvPolynomial.aeval z (G i) = 0 := fun i ↦ by
        rw [mvPoly_taylor_mod_sq hI z₀ ε hε (G i)]
        have hmul : Jmat.mulVec ε = -gval := by
          simp only [ε, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ hJdet, Matrix.one_mulVec]
        have hi := congrFun hmul i
        simp only [Matrix.mulVec, dotProduct, Jmat, Pi.neg_apply] at hi
        change gval i + ∑ j : Fin h, Jmat i j * ε j = 0
        rw [show ∑ j : Fin h, Jmat i j * ε j = -gval i from hi, add_neg_cancel]
      have hmk_z : ∀ j, mkI (z j) = zbar j := fun j ↦ by
        simp only [z, Pi.add_apply, map_add, hz₀ j]
        have : mkI (ε j) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hε j)
        rw [this, add_zero]
      let liftQ : Q →ₐ[A] B := Ideal.Quotient.liftₐ I_G (MvPolynomial.aeval z) fun P hP ↦ by
        have hle : I_G ≤ RingHom.ker (MvPolynomial.aeval (R := A) z).toRingHom := by
          rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hGz i
        exact hle hP
      have hdet_z_unit : IsUnit (liftQ detJ) := by
        apply (IsNilpotent.isUnit_quotient_mk_iff (⟨2, hI⟩ : IsNilpotent I)).mp
        change IsUnit (mkI (MvPolynomial.aeval z
          (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv j (G i)))))
        have hmk_eq : mkI.comp (MvPolynomial.aeval z) =
            (φ.comp (IsScalarTower.toAlgHom A Q _)).comp (Ideal.Quotient.mkₐ A I_G) :=
          MvPolynomial.algHom_ext fun j ↦ by simp [hmk_z, zbar]; rfl
        have := congrFun (congrArg DFunLike.coe hmk_eq)
          (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv j (G i)))
        change mkI (MvPolynomial.aeval z _) = φ (algebraMap Q _ detJ) at this
        rw [this]
        exact (IsLocalization.Away.algebraMap_isUnit detJ).map φ
      let liftLoc : Localization.Away detJ →ₐ[A] B :=
        IsLocalization.liftAlgHom (M := Submonoid.powers detJ) (f := liftQ) fun ⟨y, n, hn⟩ ↦ by
          change IsUnit (liftQ y); rw [← hn, map_pow]; exact hdet_z_unit.pow n
      refine ⟨liftLoc, ?_⟩
      apply IsLocalization.algHom_ext (Submonoid.powers detJ)
      apply AlgHom.ext; intro q
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
      change ((mkI.comp liftLoc).comp (IsScalarTower.toAlgHom A Q _)).comp
          (Ideal.Quotient.mkₐ A I_G) P =
        (φ.comp (IsScalarTower.toAlgHom A Q _)).comp (Ideal.Quotient.mkₐ A I_G) P
      congr 1
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      change mkI (liftLoc (algebraMap Q _ (Ideal.Quotient.mk I_G (MvPolynomial.X j)))) = zbar j
      rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      change mkI (MvPolynomial.aeval z (MvPolynomial.X j)) = zbar j
      rw [MvPolynomial.aeval_X]; exact hmk_z j
  exact ⟨hfe, hfp⟩

/-- Extract the higher-order part (total degree `≥ 2`) of a multivariate polynomial scaled by
`d ^ (deg - 2)`, giving an exact Taylor identity without division over any commutative ring `A`. -/
theorem mvPoly_scaled_taylor {h N : ℕ} (σ : Fin h ↪ Fin N) (w₀ : Fin N → A) (d : A)
    (P : MvPolynomial (Fin N) A) :
    ∃ Q : MvPolynomial (Fin h) A,
      (∀ β : Fin h →₀ ℕ, Q.coeff β ≠ 0 → 2 ≤ β.sum (fun _ k ↦ k)) ∧
      MvPolynomial.aeval
          (fun ν : Fin N ↦
            MvPolynomial.C (w₀ ν) +
              ∑ j : Fin h, if σ j = ν then MvPolynomial.C d * MvPolynomial.X j else 0) P =
        MvPolynomial.C (MvPolynomial.eval w₀ P) +
          MvPolynomial.C d *
            ∑ j : Fin h, MvPolynomial.C (MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) P)) *
              MvPolynomial.X j +
          MvPolynomial.C (d ^ 2) * Q := by
  classical
  -- First shift `P` by `w₀ + ι_σ(Z)` (unscaled), obtaining `P_shift ∈ MvPolynomial (Fin h) A`.
  let ι : Fin N → MvPolynomial (Fin h) A := fun ν ↦
    MvPolynomial.C (w₀ ν) + ∑ j : Fin h, if σ j = ν then MvPolynomial.X j else 0
  let ι_d : Fin N → MvPolynomial (Fin h) A := fun ν ↦
    MvPolynomial.C (w₀ ν) + ∑ j : Fin h, if σ j = ν then MvPolynomial.C d * MvPolynomial.X j else 0
  let scale : MvPolynomial (Fin h) A →ₐ[A] MvPolynomial (Fin h) A :=
    MvPolynomial.aeval (fun j ↦ MvPolynomial.C d * MvPolynomial.X j)
  let P_shift : MvPolynomial (Fin h) A := MvPolynomial.aeval ι P
  have hcomp : MvPolynomial.aeval ι_d P = scale P_shift := by
    have : MvPolynomial.aeval ι_d = scale.comp (MvPolynomial.aeval ι) := by
      refine MvPolynomial.algHom_ext fun ν ↦ ?_
      dsimp only [scale]
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ι, ι_d, map_add, map_sum,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    exact congrFun (congrArg DFunLike.coe this) P
  -- Compute constant term and linear coefficients of `P_shift`.
  have hι0 : ∀ Q : MvPolynomial (Fin N) A,
      MvPolynomial.eval 0 (MvPolynomial.aeval ι Q) = MvPolynomial.eval w₀ Q := fun Q ↦ by
    have h0 : (MvPolynomial.aeval (0 : Fin h → A)).comp (MvPolynomial.aeval ι) =
        MvPolynomial.aeval w₀ := by
      refine MvPolynomial.algHom_ext fun ν ↦ ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ι, map_add, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, map_sum]
      have hsum : (∑ k : Fin h, MvPolynomial.aeval (0 : Fin h → A)
          (if σ k = ν then (MvPolynomial.X k : MvPolynomial (Fin h) A) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp
      rw [hsum, add_zero]
    simpa [MvPolynomial.aeval_def] using congrFun (congrArg DFunLike.coe h0) Q
  have hconst : P_shift.coeff 0 = MvPolynomial.eval w₀ P := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    exact hι0 P
  have hlin : ∀ j : Fin h,
      P_shift.coeff (Finsupp.single j 1) = MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) P) := by
    intro j
    have hc : P_shift.coeff (Finsupp.single j 1) =
        MvPolynomial.eval 0 (MvPolynomial.pderiv j P_shift) := by
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
      simp
    rw [hc]
    have hchain : ∀ R : MvPolynomial (Fin N) A,
        MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.aeval ι R)) =
          MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) R) := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p ν hp =>
        simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, MvPolynomial.aeval_X,
          MvPolynomial.pderiv_X]
        have hι_deriv : MvPolynomial.eval 0 (MvPolynomial.pderiv j (ι ν)) =
            if σ j = ν then (1 : A) else 0 := by
          simp only [ι, map_add, map_sum, MvPolynomial.pderiv_C, zero_add]
          rw [Finset.sum_eq_single j]
          · split_ifs <;> simp
          · intro k _ hkj
            split_ifs
            · simp [MvPolynomial.pderiv_X, hkj]
            · simp
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hpi : MvPolynomial.eval w₀
            (Pi.single (M := fun _ ↦ MvPolynomial (Fin N) A) (σ j) 1 ν) =
            if σ j = ν then (1 : A) else 0 := by
          by_cases h : ν = σ j
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hp, hι0 p, MvPolynomial.eval_X, hι_deriv, hpi]
        simp only [ι, MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_sum]
        have hsum0 : (∑ k : Fin h, MvPolynomial.eval 0
            (if σ k = ν then (MvPolynomial.X k : MvPolynomial _ A) else 0)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp
        rw [hsum0, add_zero]
    exact hchain P
  -- Define `Q` by collecting all monomials of `P_shift` of total degree `≥ 2`.
  let deg (β : Fin h →₀ ℕ) : ℕ := β.sum (fun _ k ↦ k)
  let Q : MvPolynomial (Fin h) A :=
    ∑ β ∈ P_shift.support.filter (fun β ↦ 2 ≤ deg β),
      MvPolynomial.monomial β (P_shift.coeff β * d ^ (deg β - 2))
  refine ⟨Q, fun β hβ ↦ ?_, ?_⟩
  · rw [MvPolynomial.coeff_sum] at hβ
    obtain ⟨γ, hγ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hγβ
    · subst hγβ; exact (Finset.mem_filter.mp hγ).2
    · exact absurd rfl hne
  · rw [hcomp]
    have hscale_mon : ∀ (β : Fin h →₀ ℕ) (c : A),
        scale (MvPolynomial.monomial β c) = MvPolynomial.monomial β (c * d ^ deg β) := by
      intro β c
      rw [MvPolynomial.aeval_monomial]
      have hprod : (β.prod fun j k ↦ (MvPolynomial.C d * MvPolynomial.X j) ^ k) =
          MvPolynomial.C (d ^ deg β) * MvPolynomial.monomial β (1 : A) := by
        simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
        congr 1
        · congr 1
          change (∏ j ∈ β.support, d ^ β j) = d ^ (∑ j ∈ β.support, β j)
          rw [Finset.prod_pow_eq_pow_sum]
        · rw [MvPolynomial.monomial_eq, map_one, one_mul]
      rw [hprod, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
        MvPolynomial.C_mul_monomial, mul_one]
    have hscale_eq : scale P_shift =
        ∑ β ∈ P_shift.support, MvPolynomial.monomial β (P_shift.coeff β * d ^ deg β) := by
      conv_lhs => rw [P_shift.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ hscale_mon β (P_shift.coeff β)
    rw [hscale_eq]
    apply MvPolynomial.ext; intro β
    rw [MvPolynomial.coeff_sum]
    have hLHS : (∑ γ ∈ P_shift.support,
        (MvPolynomial.monomial γ (P_shift.coeff γ * d ^ deg γ)).coeff β) =
        P_shift.coeff β * d ^ deg β := by
      by_cases hβs : β ∈ P_shift.support
      · rw [Finset.sum_eq_single β]
        · simp
        · intro γ _ hγβ; simp [MvPolynomial.coeff_monomial, hγβ]
        · intro h; exact absurd hβs h
      · rw [MvPolynomial.notMem_support_iff.mp hβs, zero_mul]
        exact Finset.sum_eq_zero fun γ hγ ↦ by
          rw [MvPolynomial.coeff_monomial]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hγ) hβs
    rw [hLHS]
    have hcoeff_add : ∀ p q : MvPolynomial (Fin h) A, (p + q).coeff β = p.coeff β + q.coeff β :=
      fun p q ↦ by rw [← MvPolynomial.lcoeff_apply (R := A), map_add, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply]
    simp only [hcoeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
    have hQcoeff : Q.coeff β = if 2 ≤ deg β then P_shift.coeff β * d ^ (deg β - 2) else 0 := by
      rw [MvPolynomial.coeff_sum]
      split_ifs with h2
      · by_cases hβs : β ∈ P_shift.support
        · rw [Finset.sum_eq_single β]
          · simp
          · intro γ _ hγβ; simp [MvPolynomial.coeff_monomial, hγβ]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨hβs, h2⟩) h
        · rw [MvPolynomial.notMem_support_iff.mp hβs, zero_mul]
          exact Finset.sum_eq_zero fun γ hγ ↦ by
            rw [MvPolynomial.coeff_monomial]
            exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (Finset.mem_filter.mp hγ).1) hβs
      · exact Finset.sum_eq_zero fun γ hγ ↦ by
          rw [MvPolynomial.coeff_monomial]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (Finset.mem_filter.mp hγ).2) h2
    rw [hQcoeff]
    by_cases h0 : β = 0
    · subst h0
      have hd0 : deg (0 : Fin h →₀ ℕ) = 0 := by simp [deg]
      have hX0 : ∀ j : Fin h, (MvPolynomial.X j : MvPolynomial (Fin h) A).coeff 0 = 0 := fun j ↦ by
        rw [MvPolynomial.coeff_X]; simp
      simp [hd0, hconst, hX0]
    · have hpos : 1 ≤ deg β := by
        obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
          by_contra! hall; exact h0 (Finsupp.ext hall)
        have hle : β j ≤ deg β :=
          Finset.single_le_sum (f := fun k ↦ β k) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hj)
        omega
      by_cases h1 : deg β = 1
      · have hβ_single : ∃ j : Fin h, β = Finsupp.single j 1 := by
          obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
            by_contra! hall; exact h0 (Finsupp.ext hall)
          have hmem : j ∈ β.support := Finsupp.mem_support_iff.mpr hj
          have hle : β j ≤ deg β :=
            Finset.single_le_sum (f := fun k ↦ β k) (fun _ _ ↦ Nat.zero_le _) hmem
          have hbj1 : β j = 1 := by omega
          refine ⟨j, Finsupp.ext fun k ↦ ?_⟩
          by_cases hkj : k = j
          · subst hkj; simp [hbj1]
          · rw [Finsupp.single_eq_of_ne hkj]
            by_contra hkne
            have hkmem : k ∈ β.support := Finsupp.mem_support_iff.mpr hkne
            have h2le : β j + β k ≤ deg β := by
              have hsub : ({j, k} : Finset (Fin h)) ⊆ β.support := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              calc β j + β k = ∑ x ∈ ({j, k} : Finset (Fin h)), β x := by
                      rw [Finset.sum_pair (Ne.symm hkj)]
                _ ≤ deg β := Finset.sum_le_sum_of_subset hsub
            omega
        obtain ⟨j, rfl⟩ := hβ_single
        have hnot2 : ¬ (2 ≤ deg (Finsupp.single j 1)) := by rw [h1]; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), zero_add, mul_zero, add_zero,
          h1, pow_one, hlin j]
        rw [Finset.sum_eq_single j]
        · simp [MvPolynomial.coeff_X, mul_comm]
        · intro k _ hkj
          rw [MvPolynomial.coeff_X, ite_eq_right_iff.mpr]
          · simp
          · intro heq
            have := congrFun (congrArg DFunLike.coe heq) k
            simp [Finsupp.single_eq_of_ne hkj] at this
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · have h2 : 2 ≤ deg β := by omega
        have hX0 : ∀ j : Fin h,
            (MvPolynomial.X j : MvPolynomial (Fin h) A).coeff β = 0 := fun j ↦ by
          rw [MvPolynomial.coeff_X]
          exact ite_eq_right_iff.mpr fun heq ↦ absurd (by subst heq; simp [deg]) h1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h0),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        simp only [hX0, mul_zero, Finset.sum_const_zero, zero_add]
        calc P_shift.coeff β * d ^ deg β
            = P_shift.coeff β * (d ^ 2 * d ^ (deg β - 2)) := by
              rw [← pow_add, Nat.add_sub_cancel' h2]
          _ = d ^ 2 * (P_shift.coeff β * d ^ (deg β - 2)) := by ring

/-- **Tougeron's Multivariate Hensel–Newton Lemma**: over any Henselian local integral domain `A`,
given `g : Fin h → MvPolynomial (Fin N) A`, an injection `σ : Fin h ↪ Fin N`, `w₀ : Fin N → A`,
and an ideal `J ≤ maximalIdeal A` containing a power of `maximalIdeal A`, let
`d := det(∂g_i / ∂W_{σ j})(w₀)`. If `d ≠ 0` and every `g_i(w₀)` lies in `d² · J`
(i.e. `∃ a ∈ J, eval w₀ (g i) = d ^ 2 * a`), then there exists `w : Fin N → A` such that
`eval w (g i) = 0` for all `i` and `w ν - w₀ ν ∈ Ideal.span {d} * J` for all `ν`. -/
theorem tougeron_hensel_newton [IsDomain A] [HenselianLocalRing A]
    {h N : ℕ} (g : Fin h → MvPolynomial (Fin N) A) (σ : Fin h ↪ Fin N)
    (w₀ : Fin N → A) {J : Ideal A} (hJ : J ≤ IsLocalRing.maximalIdeal A)
    (hJpow : ∃ m : ℕ, IsLocalRing.maximalIdeal A ^ m ≤ J)
    (hd : Matrix.det (Matrix.of fun i j : Fin h ↦
      MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) (g i))) ≠ 0)
    (hg₀ : ∀ i : Fin h, ∃ a ∈ J,
      MvPolynomial.eval w₀ (g i) =
        (Matrix.det (Matrix.of fun i j : Fin h ↦
          MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) (g i)))) ^ 2 * a) :
    ∃ w : Fin N → A,
      (∀ i : Fin h, MvPolynomial.eval w (g i) = 0) ∧
      ∀ ν : Fin N, w ν - w₀ ν ∈
        Ideal.span {Matrix.det (Matrix.of fun i j : Fin h ↦
          MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) (g i)))} * J := by
  classical
  let M : Matrix (Fin h) (Fin h) A :=
    Matrix.of fun i j ↦ MvPolynomial.eval w₀ (MvPolynomial.pderiv (σ j) (g i))
  let d : A := M.det
  let Madj : Matrix (Fin h) (Fin h) A := M.adjugate
  choose a haJ hga using hg₀
  choose Q hQdeg hQtay using fun i : Fin h ↦ mvPoly_scaled_taylor σ w₀ d (g i)
  -- Define the rescaled étale system `G_k(Z) = ∑_i Madj k i * a_i + Z_k + ∑_i Madj k i * Q_i(Z)`.
  let G : Fin h → MvPolynomial (Fin h) A := fun k ↦
    MvPolynomial.C (∑ i : Fin h, Madj k i * a i) + MvPolynomial.X k +
      ∑ i : Fin h, MvPolynomial.C (Madj k i) * Q i
  have hG_id : ∀ k : Fin h,
      MvPolynomial.C (d ^ 2) * G k =
        ∑ i : Fin h, MvPolynomial.C (Madj k i) *
          MvPolynomial.aeval
            (fun ν : Fin N ↦
              MvPolynomial.C (w₀ ν) +
                ∑ j : Fin h, if σ j = ν then MvPolynomial.C d * MvPolynomial.X j else 0) (g i) := by
    intro k
    have hlin : ∑ i : Fin h, MvPolynomial.C (Madj k i) *
        (MvPolynomial.C d *
          ∑ j : Fin h, MvPolynomial.C (M i j) * MvPolynomial.X j) =
        MvPolynomial.C (d ^ 2) * MvPolynomial.X k := by
      have hswap : ∀ i : Fin h,
          MvPolynomial.C (Madj k i) *
            (MvPolynomial.C d * ∑ j : Fin h, MvPolynomial.C (M i j) * MvPolynomial.X j) =
          ∑ j, MvPolynomial.C d * (MvPolynomial.C (Madj k i * M i j) * MvPolynomial.X j) := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
      simp_rw [hswap]
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin h,
          (∑ i : Fin h, MvPolynomial.C d * (MvPolynomial.C (Madj k i * M i j) * MvPolynomial.X j)) =
          MvPolynomial.C d * (MvPolynomial.C ((Madj * M) k j) * MvPolynomial.X j) := by
        intro j
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
        rfl
      simp_rw [hcol]
      rw [Matrix.adjugate_mul]
      rw [Finset.sum_eq_single k]
      · simp [d, sq, map_mul, mul_assoc]
      · intro j _ hjk
        simp [Matrix.one_apply_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    calc MvPolynomial.C (d ^ 2) * G k
        = MvPolynomial.C (d ^ 2) * MvPolynomial.C (∑ i, Madj k i * a i) +
            MvPolynomial.C (d ^ 2) * MvPolynomial.X k +
            MvPolynomial.C (d ^ 2) * ∑ i, MvPolynomial.C (Madj k i) * Q i := by
              simp only [G]; ring
      _ = (∑ i, MvPolynomial.C (Madj k i) * MvPolynomial.C (d ^ 2 * a i)) +
            (∑ i, MvPolynomial.C (Madj k i) *
              (MvPolynomial.C d * ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j)) +
            (∑ i, MvPolynomial.C (Madj k i) * (MvPolynomial.C (d ^ 2) * Q i)) := by
              rw [hlin, ← map_mul, Finset.mul_sum, map_sum, Finset.mul_sum]
              congr 1
              · congr 1; refine Finset.sum_congr rfl fun i _ ↦ by
                  rw [← map_mul]; congr 1; ring
              · refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, MvPolynomial.C (Madj k i) *
            (MvPolynomial.C (d ^ 2 * a i) +
              MvPolynomial.C d * ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j +
              MvPolynomial.C (d ^ 2) * Q i) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hQtay i, hga i]
              rfl
  have hQ_eval_mem : ∀ (i : Fin h) (K : Ideal A) (z : Fin h → A),
      (∀ j, z j ∈ K) → MvPolynomial.eval z (Q i) ∈ K ^ 2 := by
    intro i K z hz
    rw [(Q i).as_sum, map_sum]
    refine (K ^ 2).sum_mem fun β hβ ↦ ?_
    have h2 : 2 ≤ β.sum (fun _ k ↦ k) := hQdeg i β (MvPolynomial.mem_support_iff.mp hβ)
    rw [MvPolynomial.eval_monomial]
    refine Ideal.mul_mem_left _ _ ?_
    have hprod_mem : ∀ (s : Finset (Fin h)),
        (∏ j ∈ s, z j ^ β j) ∈ K ^ (∑ j ∈ s, β j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hjs ih =>
        rw [Finset.prod_insert hjs, Finset.sum_insert hjs, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hz j) (β j)) ih
    have hmem_deg : (β.prod fun j k ↦ z j ^ k) ∈ K ^ (β.sum fun _ k ↦ k) :=
      hprod_mem β.support
    exact Ideal.pow_le_pow_right h2 hmem_deg
  have hQ0 : ∀ i : Fin h, MvPolynomial.eval 0 (Q i) = 0 := fun i ↦ by
    have hmem := hQ_eval_mem i ⊥ 0 (fun _ ↦ Ideal.zero_mem ⊥)
    simpa using hmem
  have hpderiv_Q0 : ∀ i j : Fin h, MvPolynomial.eval 0 (MvPolynomial.pderiv j (Q i)) = 0 := by
    intro i j
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
    have h0 : (Q i).coeff (Finsupp.single j 1) = 0 := by
      by_contra hne
      have h2 := hQdeg i (Finsupp.single j 1) hne
      simp at h2
    simp [h0]
  have hG0_mem : ∀ k : Fin h, MvPolynomial.eval 0 (G k) ∈ J := fun k ↦ by
    simp only [G, map_add, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply,
      add_zero, map_mul, hQ0, mul_zero, Finset.sum_const_zero]
    exact J.sum_mem fun i _ ↦ J.mul_mem_left _ (haJ i)
  have hJG0 : Matrix.of (fun k j ↦ MvPolynomial.eval 0 (MvPolynomial.pderiv j (G k))) = 1 := by
    ext k j
    simp only [Matrix.of_apply, G, map_add, map_sum, MvPolynomial.pderiv_C, zero_add,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      hpderiv_Q0, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  let I_G : Ideal (MvPolynomial (Fin h) A) := Ideal.span (Set.range G)
  let Qring := MvPolynomial (Fin h) A ⧸ I_G
  let detJ : Qring := Ideal.Quotient.mk I_G
    (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv j (G i)))
  have _ : Algebra.Etale A (Localization.Away detJ) := etale_quotient_away_jacobian h G
  let res : A →ₐ[A] A ⧸ IsLocalRing.maximalIdeal A :=
    Ideal.Quotient.mkₐ A (IsLocalRing.maximalIdeal A)
  let ev0_res : MvPolynomial (Fin h) A →ₐ[A] A ⧸ IsLocalRing.maximalIdeal A :=
    res.comp (MvPolynomial.aeval (0 : Fin h → A))
  let ψQ : Qring →ₐ[A] A ⧸ IsLocalRing.maximalIdeal A :=
    Ideal.Quotient.liftₐ I_G ev0_res fun P hP ↦ by
      have hle : I_G ≤ RingHom.ker ev0_res.toRingHom := by
        rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩
        change Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (MvPolynomial.eval 0 (G k)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (hG0_mem k))
      exact hle hP
  have hdet_res_unit : IsUnit (ψQ detJ) := by
    have hdet1 : MvPolynomial.eval 0
        (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv j (G i))) = 1 := by
      have hmap : MvPolynomial.eval 0
          (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv j (G i))) =
          Matrix.det (Matrix.of fun i j : Fin h ↦
            MvPolynomial.eval 0 (MvPolynomial.pderiv j (G i))) := by
        rw [RingHom.map_det]; congr 1
      rw [hmap, hJG0, Matrix.det_one]
    have hval : ψQ detJ = 1 := by
      change res (MvPolynomial.eval 0 _) = 1
      rw [hdet1, map_one]
    rw [hval]; exact isUnit_one
  let ψ : Localization.Away detJ →ₐ[A] A ⧸ IsLocalRing.maximalIdeal A :=
    IsLocalization.liftAlgHom (M := Submonoid.powers detJ) (f := ψQ) fun ⟨y, n, hn⟩ ↦ by
      change IsUnit (ψQ y); rw [← hn, map_pow]; exact hdet_res_unit.pow n
  obtain ⟨φ, hφ⟩ := (TauCeti.HenselianRing.comp_bijective (S := A)
    (J := IsLocalRing.maximalIdeal A) (A := Localization.Away detJ)).2 ψ
  let z : Fin h → A := fun j ↦ φ (algebraMap Qring _ (Ideal.Quotient.mk I_G (MvPolynomial.X j)))
  have hz_eval : ∀ P : MvPolynomial (Fin h) A,
      MvPolynomial.eval z P = φ (algebraMap Qring _ (Ideal.Quotient.mk I_G P)) := fun P ↦ by
    have : MvPolynomial.aeval z =
        (φ.comp (IsScalarTower.toAlgHom A Qring _)).comp (Ideal.Quotient.mkₐ A I_G) :=
      MvPolynomial.algHom_ext fun j ↦ by simp [z]; rfl
    exact congrFun (congrArg DFunLike.coe this) P
  have hGz : ∀ k : Fin h, MvPolynomial.eval z (G k) = 0 := fun k ↦ by
    rw [hz_eval]
    have : Ideal.Quotient.mk I_G (G k) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨k, rfl⟩)
    rw [this, map_zero, map_zero]
  have hz_max : ∀ k : Fin h, z k ∈ IsLocalRing.maximalIdeal A := fun k ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h0 := AlgHom.congr_fun hφ (algebraMap Qring _ (Ideal.Quotient.mk I_G (MvPolynomial.X k)))
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (z k) =
      ψ (algebraMap Qring _ (Ideal.Quotient.mk I_G (MvPolynomial.X k))) at h0
    rw [h0, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    change res (MvPolynomial.eval 0 (MvPolynomial.X k)) = 0
    simp
  -- Bootstrap `z_k ∈ J` by induction on `r : ℕ`: `z_k ∈ J ⊔ 𝔪_A ^ (r + 1)`.
  have hz_boot : ∀ r : ℕ, ∀ k : Fin h, z k ∈ J ⊔ IsLocalRing.maximalIdeal A ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      intro k; rw [pow_one]; exact Ideal.mem_sup_right (hz_max k)
    | succ r ih =>
      intro k
      have hzk : z k = -(∑ i : Fin h, Madj k i * a i) -
          ∑ i : Fin h, Madj k i * MvPolynomial.eval z (Q i) := by
        have h0 := hGz k
        simp only [G, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h0
        linear_combination h0
      rw [hzk]
      have h1 : -(∑ i : Fin h, Madj k i * a i) ∈ J ⊔ IsLocalRing.maximalIdeal A ^ (r + 2) :=
        Ideal.mem_sup_left (J.neg_mem (J.sum_mem fun i _ ↦ J.mul_mem_left _ (haJ i)))
      have h2 : ∑ i : Fin h, Madj k i * MvPolynomial.eval z (Q i) ∈
          J ⊔ IsLocalRing.maximalIdeal A ^ (r + 2) := by
        refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ ?_
        have hsq : MvPolynomial.eval z (Q i) ∈ (J ⊔ IsLocalRing.maximalIdeal A ^ (r + 1)) ^ 2 :=
          hQ_eval_mem i _ z ih
        have hle : (J ⊔ IsLocalRing.maximalIdeal A ^ (r + 1)) ^ 2 ≤
            J ⊔ IsLocalRing.maximalIdeal A ^ (r + 2) := by
          rw [pow_two, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
          refine sup_le (sup_le (le_sup_of_le_left Ideal.mul_le_left)
              (le_sup_of_le_left Ideal.mul_le_right))
            (sup_le (le_sup_of_le_left Ideal.mul_le_left) ?_)
          rw [← pow_add]
          exact le_sup_of_le_right (Ideal.pow_le_pow_right (by omega))
        exact hle hsq
      exact Ideal.sub_mem _ h1 h2
  obtain ⟨m, hm⟩ := hJpow
  have hzJ : ∀ k : Fin h, z k ∈ J := fun k ↦ by
    have hmem := hz_boot m k
    have hle : J ⊔ IsLocalRing.maximalIdeal A ^ (m + 1) ≤ J :=
      sup_le le_rfl ((Ideal.pow_le_pow_right (Nat.le_succ m)).trans hm)
    exact hle hmem
  let w : Fin N → A := fun ν ↦ w₀ ν + ∑ j : Fin h, if σ j = ν then d * z j else 0
  refine ⟨w, fun i ↦ ?_, fun ν ↦ ?_⟩
  · let v : Fin h → A := fun i ↦ MvPolynomial.eval w (g i)
    have hMadjv : Madj.mulVec v = 0 := by
      ext k
      have hk := congrArg (MvPolynomial.eval z) (hG_id k)
      simp only [map_mul, MvPolynomial.eval_C, hGz k, mul_zero, map_sum] at hk
      have hev : ∀ i : Fin h,
          MvPolynomial.eval z
            (MvPolynomial.aeval
              (fun ν : Fin N ↦
                MvPolynomial.C (w₀ ν) +
                  ∑ j : Fin h, if σ j = ν then MvPolynomial.C d * MvPolynomial.X j else 0) (g i)) =
          v i := fun i ↦ by
        have hcomp : (MvPolynomial.aeval z).comp
            (MvPolynomial.aeval
              (fun ν : Fin N ↦
                MvPolynomial.C (w₀ ν) +
                  ∑ j : Fin h, if σ j = ν then MvPolynomial.C d * MvPolynomial.X j else 0)) =
            MvPolynomial.aeval w := by
          refine MvPolynomial.algHom_ext fun ν ↦ ?_
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_sum,
            MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, w]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        simpa [v, MvPolynomial.aeval_def] using congrFun (congrArg DFunLike.coe hcomp) (g i)
      simp_rw [hev] at hk
      exact hk.symm
    have hdv : d • v = 0 := by
      have hmul := congrArg M.mulVec hMadjv
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact hmul
    have hi := congrFun hdv i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hd
  · -- Show `w ν - w₀ ν ∈ Ideal.span {d} * J`.
    simp only [w, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    split_ifs
    · exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self d) (hzJ j)
    · exact Ideal.zero_mem _

end TaylorAndEtale

/-! ### 2. Nagata Change of Variables -/

section NagataAutomorphism

variable (R : Type u) [CommRing R]

/-- Forward substitution map `X 0 ↦ X 0`, `X (succ i) ↦ X (succ i) + (X 0) ^ (m i)` on
`MvPolynomial (Fin (n + 1)) R`. -/
noncomputable def nagataPolySubst {n : ℕ} (m : Fin n → ℕ) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) R :=
  Fin.cases (MvPolynomial.X 0) fun i ↦ MvPolynomial.X i.succ + MvPolynomial.X 0 ^ m i

/-- Inverse substitution map `X 0 ↦ X 0`, `X (succ i) ↦ X (succ i) - (X 0) ^ (m i)` on
`MvPolynomial (Fin (n + 1)) R`. -/
noncomputable def nagataPolySubstInv {n : ℕ} (m : Fin n → ℕ) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) R :=
  Fin.cases (MvPolynomial.X 0) fun i ↦ MvPolynomial.X i.succ - MvPolynomial.X 0 ^ m i

/-- Nagata `R`-algebra automorphism of `MvPolynomial (Fin (n + 1)) R` fixing `X 0` and mapping
`X (succ i) ↦ X (succ i) + (X 0) ^ (m i)`. -/
noncomputable def nagataPolyEquiv {n : ℕ} (m : Fin n → ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (nagataPolySubst R m))
    (MvPolynomial.aeval (nagataPolySubstInv R m))
    (MvPolynomial.algHom_ext fun k ↦ Fin.cases (by simp [nagataPolySubst, nagataPolySubstInv])
      (fun _ ↦ by simp [nagataPolySubst, nagataPolySubstInv]) k)
    (MvPolynomial.algHom_ext fun k ↦ Fin.cases (by simp [nagataPolySubst, nagataPolySubstInv])
      (fun _ ↦ by simp [nagataPolySubst, nagataPolySubstInv]) k)

/-- The Nagata polynomial automorphism fixes the leading variable `X 0`. -/
@[simp] theorem nagataPolyEquiv_X_zero {n : ℕ} (m : Fin n → ℕ) :
    nagataPolyEquiv R m (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [nagataPolyEquiv, nagataPolySubst]

/-- The Nagata polynomial automorphism sends `X i.succ` to `X i.succ + X 0 ^ m i`. -/
@[simp] theorem nagataPolyEquiv_X_succ {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    nagataPolyEquiv R m (MvPolynomial.X i.succ) =
      MvPolynomial.X i.succ + MvPolynomial.X 0 ^ m i := by
  simp [nagataPolyEquiv, nagataPolySubst]

/-- The inverse Nagata polynomial automorphism fixes the leading variable `X 0`. -/
@[simp] theorem nagataPolyEquiv_symm_X_zero {n : ℕ} (m : Fin n → ℕ) :
    (nagataPolyEquiv R m).symm (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [nagataPolyEquiv, nagataPolySubstInv]

/-- The inverse Nagata polynomial automorphism sends `X i.succ` to `X i.succ - X 0 ^ m i`. -/
@[simp] theorem nagataPolyEquiv_symm_X_succ {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    (nagataPolyEquiv R m).symm (MvPolynomial.X i.succ) =
      MvPolynomial.X i.succ - MvPolynomial.X 0 ^ m i := by
  simp [nagataPolyEquiv, nagataPolySubstInv]

/-- Forward substitution tuple `X 0 ↦ X 0`, `X (succ i) ↦ X (succ i) + (X 0) ^ (m i)` on
`MvPowerSeries (Fin (n + 1)) R`. -/
noncomputable def nagataSeriesSubst {n : ℕ} (m : Fin n → ℕ) :
    Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R :=
  Fin.cases (MvPowerSeries.X 0) fun i ↦ MvPowerSeries.X i.succ + MvPowerSeries.X 0 ^ m i

/-- Inverse substitution tuple `X 0 ↦ X 0`, `X (succ i) ↦ X (succ i) - (X 0) ^ (m i)` on
`MvPowerSeries (Fin (n + 1)) R`. -/
noncomputable def nagataSeriesSubstInv {n : ℕ} (m : Fin n → ℕ) :
    Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R :=
  Fin.cases (MvPowerSeries.X 0) fun i ↦ MvPowerSeries.X i.succ - MvPowerSeries.X 0 ^ m i

/-- For positive exponents `m i ≥ 1`, the forward Nagata tuple satisfies
`MvPowerSeries.HasSubst`. -/
theorem hasSubst_nagataSeriesSubst {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    MvPowerSeries.HasSubst (nagataSeriesSubst R m) where
  const_coeff k := Fin.cases (by simp [nagataSeriesSubst])
    (fun i ↦ by simp [nagataSeriesSubst, zero_pow (Nat.one_le_iff_ne_zero.mp (hm i))]) k
  coeff_zero _ := Set.toFinite _

/-- For positive exponents `m i ≥ 1`, the inverse Nagata tuple satisfies
`MvPowerSeries.HasSubst`. -/
theorem hasSubst_nagataSeriesSubstInv {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    MvPowerSeries.HasSubst (nagataSeriesSubstInv R m) where
  const_coeff k := Fin.cases (by simp [nagataSeriesSubstInv])
    (fun i ↦ by simp [nagataSeriesSubstInv, zero_pow (Nat.one_le_iff_ne_zero.mp (hm i))]) k
  coeff_zero _ := Set.toFinite _

/-- Nagata `R`-algebra automorphism of `MvPowerSeries (Fin (n + 1)) R` fixing `X 0` and mapping
`X (succ i) ↦ X (succ i) + (X 0) ^ (m i)` (for positive exponents `m i ≥ 1`). -/
noncomputable def nagataPowerSeriesEquiv {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    MvPowerSeries (Fin (n + 1)) R ≃ₐ[R] MvPowerSeries (Fin (n + 1)) R :=
  AlgEquiv.ofAlgHom
    (MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubst R m hm))
    (MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubstInv R m hm))
    (by
      apply AlgHom.ext; intro f
      change MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubst R m hm)
          (MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubstInv R m hm) f) = f
      rw [MvPowerSeries.substAlgHom_comp_substAlgHom_apply]
      have harg : (fun s ↦ MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubst R m hm)
          (nagataSeriesSubstInv R m s)) = MvPowerSeries.X := by
        funext k
        refine Fin.cases ?_ (fun i ↦ ?_) k
        · change MvPowerSeries.substAlgHom (R := R) _ (MvPowerSeries.X 0) = _
          rw [MvPowerSeries.substAlgHom_X]; rfl
        · change MvPowerSeries.substAlgHom (R := R) _
              (MvPowerSeries.X i.succ - MvPowerSeries.X 0 ^ m i) = _
          rw [map_sub, map_pow, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X]
          simp [nagataSeriesSubst]
      rw [MvPowerSeries.coe_substAlgHom,
        show (fun s ↦ MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubst R m hm)
          (nagataSeriesSubstInv R m s)) = MvPowerSeries.X from harg,
        ← MvPowerSeries.map_algebraMap_eq_subst_X (R := R) (S := R) f]
      simp [Algebra.algebraMap_self])
    (by
      apply AlgHom.ext; intro f
      change MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubstInv R m hm)
          (MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubst R m hm) f) = f
      rw [MvPowerSeries.substAlgHom_comp_substAlgHom_apply]
      have harg : (fun s ↦ MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubstInv R m hm)
          (nagataSeriesSubst R m s)) = MvPowerSeries.X := by
        funext k
        refine Fin.cases ?_ (fun i ↦ ?_) k
        · change MvPowerSeries.substAlgHom (R := R) _ (MvPowerSeries.X 0) = _
          rw [MvPowerSeries.substAlgHom_X]; rfl
        · change MvPowerSeries.substAlgHom (R := R) _
              (MvPowerSeries.X i.succ + MvPowerSeries.X 0 ^ m i) = _
          rw [map_add, map_pow, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X]
          simp [nagataSeriesSubstInv]
      rw [MvPowerSeries.coe_substAlgHom,
        show (fun s ↦ MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubstInv R m hm)
          (nagataSeriesSubst R m s)) = MvPowerSeries.X from harg,
        ← MvPowerSeries.map_algebraMap_eq_subst_X (R := R) (S := R) f]
      simp [Algebra.algebraMap_self])

/-- The Nagata power-series automorphism fixes the leading variable `X 0`. -/
@[simp] theorem nagataPowerSeriesEquiv_X_zero {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    nagataPowerSeriesEquiv R m hm (MvPowerSeries.X 0) = MvPowerSeries.X 0 := by
  change MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubst R m hm)
    (MvPowerSeries.X 0) = _
  rw [MvPowerSeries.substAlgHom_X]; rfl

/-- The Nagata power-series automorphism sends `X i.succ` to `X i.succ + X 0 ^ m i`. -/
@[simp] theorem nagataPowerSeriesEquiv_X_succ {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (i : Fin n) :
    nagataPowerSeriesEquiv R m hm (MvPowerSeries.X i.succ) =
      MvPowerSeries.X i.succ + MvPowerSeries.X 0 ^ m i := by
  change MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubst R m hm)
    (MvPowerSeries.X i.succ) = _
  rw [MvPowerSeries.substAlgHom_X]; rfl

/-- The inverse Nagata power-series automorphism fixes the leading variable `X 0`. -/
@[simp] theorem nagataPowerSeriesEquiv_symm_X_zero {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    (nagataPowerSeriesEquiv R m hm).symm (MvPowerSeries.X 0) = MvPowerSeries.X 0 := by
  change MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubstInv R m hm)
    (MvPowerSeries.X 0) = _
  rw [MvPowerSeries.substAlgHom_X]; rfl

/-- The inverse Nagata power-series automorphism sends `X i.succ` to `X i.succ - X 0 ^ m i`. -/
@[simp] theorem nagataPowerSeriesEquiv_symm_X_succ {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (i : Fin n) :
    (nagataPowerSeriesEquiv R m hm).symm (MvPowerSeries.X i.succ) =
      MvPowerSeries.X i.succ - MvPowerSeries.X 0 ^ m i := by
  change MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubstInv R m hm)
    (MvPowerSeries.X i.succ) = _
  rw [MvPowerSeries.substAlgHom_X]; rfl

/-- `nagataPowerSeriesEquiv` agrees with `nagataPolyEquiv` on multivariate polynomials. -/
theorem nagataPowerSeriesEquiv_coe {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (p : MvPolynomial (Fin (n + 1)) R) :
    nagataPowerSeriesEquiv R m hm (p : MvPowerSeries (Fin (n + 1)) R) =
      ((nagataPolyEquiv R m p : MvPolynomial (Fin (n + 1)) R) : MvPowerSeries (Fin (n + 1)) R) := by
  change MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubst R m hm) p =
    MvPolynomial.coeToMvPowerSeries.algHom R (MvPolynomial.aeval (nagataPolySubst R m) p)
  rw [MvPowerSeries.substAlgHom_coe]
  have : MvPolynomial.aeval (nagataSeriesSubst R m) =
      (MvPolynomial.coeToMvPowerSeries.algHom R).comp
        (MvPolynomial.aeval (nagataPolySubst R m)) :=
    MvPolynomial.algHom_ext fun k ↦ Fin.cases (by simp [nagataSeriesSubst, nagataPolySubst])
      (fun _ ↦ by simp [nagataSeriesSubst, nagataPolySubst]) k
  exact congrFun (congrArg DFunLike.coe this) p

/-- `nagataPowerSeriesEquiv` commutes with coefficient-ring homomorphisms `MvPowerSeries.map`. -/
theorem map_nagataPowerSeriesEquiv {S : Type v} [CommRing S] (φ : R →+* S) {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (f : MvPowerSeries (Fin (n + 1)) R) :
    MvPowerSeries.map φ (nagataPowerSeriesEquiv R m hm f) =
      nagataPowerSeriesEquiv S m hm (MvPowerSeries.map φ f) := by
  change (MvPowerSeries.substAlgHom (R := R) (hasSubst_nagataSeriesSubst R m hm) f).map φ =
    MvPowerSeries.substAlgHom (R := S) (hasSubst_nagataSeriesSubst S m hm) (f.map φ)
  rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.map_subst (hasSubst_nagataSeriesSubst R m hm)]
  congr 1; funext k
  refine Fin.cases (by simp [nagataSeriesSubst]) (fun _ ↦ by simp [nagataSeriesSubst]) k

/-- Reverse-lexicographic strict order on `Fin (n + 1) →₀ ℕ`, comparing the highest coordinate
`Fin.last n` first down to coordinate `0`. It is well-founded because `ℕ` is well-founded. -/
private def revLexLt {n : ℕ} (a b : Fin (n + 1) →₀ ℕ) : Prop :=
  ∃ k : Fin (n + 1), a k < b k ∧ ∀ j : Fin (n + 1), k < j → a j = b j

private theorem revLexLt_wf (n : ℕ) : WellFounded (@revLexLt n) := by
  have hwf_fun : ∀ m : ℕ, WellFounded (fun a b : Fin m → ℕ ↦
      ∃ k : Fin m, a k < b k ∧ ∀ j : Fin m, k < j → a j = b j) := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun a ↦ Acc.intro a fun b ⟨k, _⟩ ↦ Fin.elim0 k⟩
    | succ m ih =>
      let split : (Fin (m + 1) → ℕ) → ℕ × (Fin m → ℕ) :=
        fun a ↦ (a (Fin.last m), fun i ↦ a i.castSucc)
      refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·)
          (fun x y : Fin m → ℕ ↦ ∃ k : Fin m, x k < y k ∧ ∀ j : Fin m, k < j → x j = y j)) split)
        ?_ (InvImage.wf split (WellFounded.prod_lex wellFounded_lt ih))
      rintro a b ⟨k, hklt, hkeq⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) k hklt hkeq
      · intro hlt _; exact Prod.Lex.left _ _ hlt
      · intro hlt heq
        have hlast : a (Fin.last m) = b (Fin.last m) := heq (Fin.last m) (Fin.castSucc_lt_last i)
        change Prod.Lex _ _ (a (Fin.last m), _) (b (Fin.last m), _)
        rw [hlast]
        exact Prod.Lex.right _ ⟨i, hlt, fun j h ↦ heq _ (Fin.castSucc_lt_castSucc_iff.mpr h)⟩
  exact InvImage.wf (fun a : Fin (n + 1) →₀ ℕ ↦ (a : Fin (n + 1) → ℕ)) (hwf_fun (n + 1))

/-- Recursive Nagata exponent sequence for a minimal support vector `b : Fin (n + 1) →₀ ℕ`:
`m 0 = b 0 + 1`, `m (k + 1) = b 0 + (∑_{j ≤ k} b (succ j) * m j) + 1`. -/
private def nagataExponents {n : ℕ} (b : Fin (n + 1) →₀ ℕ) : Fin n → ℕ := fun i ↦
  let rec go : ℕ → ℕ
    | 0 => b 0 + 1
    | k + 1 =>
      b 0 + (∑ j : Fin (k + 1),
        (if h : j.1 < n then b (Fin.succ ⟨j.1, h⟩) else 0) * go j.1) + 1
  go i.1

private lemma nagataExponents_pos {n : ℕ} (b : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    1 ≤ nagataExponents b i := by
  dsimp only [nagataExponents]
  cases i.1 <;> simp [nagataExponents.go]

private lemma nagataExponents_gt_prev {n : ℕ} (b : Fin (n + 1) →₀ ℕ) (k : Fin n) :
    b 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), b j.succ * nagataExponents b j <
      nagataExponents b k := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    have hempty : Finset.univ.filter (fun j : Fin n ↦ j < ⟨0, hk⟩) = ∅ := by
      ext j; simp [Fin.lt_def]
    rw [hempty, Finset.sum_empty, add_zero]
    simp [nagataExponents, nagataExponents.go]
  | succ k =>
    dsimp only [nagataExponents]
    rw [nagataExponents.go]
    suffices hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < ⟨k + 1, hk⟩),
        b j.succ * nagataExponents.go b j.1 =
      ∑ j : Fin (k + 1),
        (if h : j.1 < n then b (Fin.succ ⟨j.1, h⟩) else 0) * nagataExponents.go b j.1 by
      rw [hsum]; omega
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, lt_trans j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun j _ ↦ by simp [j.2])

/-- **Nagata Regularity Theorem**: for every nonzero multivariate power series
`f : MvPowerSeries (Fin (n + 1)) k`, there exists a tuple of positive exponents `m : Fin n → ℕ`
such that `nagataPowerSeriesEquiv k m hm f` is Weierstrass-regular in `X 0`, i.e., its image
under `X 1, …, X n ↦ 0` (`(finSuccEquiv k n _).map constantCoeff`) is nonzero. -/
theorem exists_nagata_weierstrass_regular {k : Type u} [CommRing k] {n : ℕ}
    {f : MvPowerSeries (Fin (n + 1)) k} (hf : f ≠ 0) :
    ∃ (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i),
      (MvPowerSeries.finSuccEquiv k n (nagataPowerSeriesEquiv k m hm f)).map
          MvPowerSeries.constantCoeff ≠ 0 := by
  classical
  have hne : {α : Fin (n + 1) →₀ ℕ | MvPowerSeries.coeff α f ≠ 0}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hf; ext α
    by_contra hα
    exact Set.eq_empty_iff_forall_notMem.mp h α hα
  let b : Fin (n + 1) →₀ ℕ := (revLexLt_wf n).min _ hne
  have hb_mem : MvPowerSeries.coeff b f ≠ 0 := (revLexLt_wf n).min_mem _ hne
  have hb_min : ∀ α, MvPowerSeries.coeff α f ≠ 0 → ¬ revLexLt α b :=
    fun α hα ↦ (revLexLt_wf n).not_lt_min _ hα
  let m : Fin n → ℕ := nagataExponents b
  have hm : ∀ i, 1 ≤ m i := nagataExponents_pos b
  refine ⟨m, hm, ?_⟩
  let wt : (Fin (n + 1) →₀ ℕ) → ℕ := fun α ↦ α 0 + ∑ i : Fin n, α i.succ * m i
  have hwt_lt : ∀ α : Fin (n + 1) →₀ ℕ, MvPowerSeries.coeff α f ≠ 0 → α ≠ b → wt b < wt α := by
    intro α hα hne_ab
    have hex : (Finset.univ.filter (fun k : Fin (n + 1) ↦ α k ≠ b k)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne_ab; ext k
      by_contra hneq
      have := Finset.eq_empty_iff_forall_notMem.mp hempty k
      exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
    let Sdiff := Finset.univ.filter (fun k : Fin (n + 1) ↦ α k ≠ b k)
    let k := Sdiff.max' hex
    have hk_ne : α k ≠ b k := (Finset.mem_filter.mp (Finset.max'_mem Sdiff hex)).2
    have hk_above : ∀ j : Fin (n + 1), k < j → α j = b j := fun j hkj ↦ by
      by_contra hne_j
      have hle := Finset.le_max' Sdiff j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩)
      exact not_lt_of_ge hle hkj
    have hbk_lt : b k < α k := by
      rcases lt_trichotomy (α k) (b k) with hlt | heq | hgt
      · exact absurd ⟨k, hlt, hk_above⟩ (hb_min α hα)
      · exact absurd heq hk_ne
      · exact hgt
    refine Fin.cases ?_ (fun i ↦ ?_) k hbk_lt hk_above
    · intro h0 habove
      have hsucc : ∀ i : Fin n, α i.succ = b i.succ := fun i ↦ habove i.succ (Fin.succ_pos i)
      dsimp only [wt]
      simp_rw [hsucc]; omega
    · intro hi habove
      have hgt : ∀ j : Fin n, i < j → α j.succ = b j.succ := fun j hij ↦
        habove j.succ (Fin.succ_lt_succ_iff.mpr hij)
      have hmk := nagataExponents_gt_prev b i
      change b 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), b j.succ * m j < m i at hmk
      have hsplit : ∀ g : Fin n → ℕ, ∑ j : Fin n, g j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), g j) + g i +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), g j) := fun g ↦ by
        have hpart : (Finset.univ : Finset (Fin n)) =
            (Finset.univ.filter (fun j : Fin n ↦ j < i)) ∪ {i} ∪
            (Finset.univ.filter (fun j : Fin n ↦ i < j)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_singleton, true_and, true_iff]
          rcases lt_trichotomy j i with h | rfl | h
          · left; left; exact h
          · left; right; rfl
          · right; exact h
        have hd1 : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j < i)) {i} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp
        have hd2 : Disjoint ((Finset.univ.filter (fun j : Fin n ↦ j < i)) ∪ {i})
            (Finset.univ.filter (fun j : Fin n ↦ i < j)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hj1 hj2
          rcases hj1 with ⟨_, hlt⟩ | rfl
          · exact lt_asymm hlt hj2.2
          · exact lt_irrefl _ hj2.2
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have htop_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), α j.succ * m j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), b j.succ * m j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hgt j (Finset.mem_filter.mp hj).2]
      have hmul_step : (b i.succ + 1) * m i ≤ α i.succ * m i :=
        Nat.mul_le_mul_right (m i) hi
      dsimp only [wt]
      rw [hsplit (fun j ↦ b j.succ * m j), hsplit (fun j ↦ α j.succ * m j), htop_eq]
      have h1 : b i.succ * m i + m i ≤ α i.succ * m i := by simpa [add_mul] using hmul_step
      omega
  -- Now show the `(wt b)`-th coefficient of `(finSuccEquiv k n (nagata f)).map constantCoeff` is
  -- literally `coeff b f ≠ 0`!
  intro hzero
  have hcoeff := congrArg (PowerSeries.coeff (wt b)) hzero
  rw [map_zero, PowerSeries.coeff_map, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_coeff_finSuccEquiv] at hcoeff
  -- Compare with monomial substitution `X 0 ↦ X 0, X (succ i) ↦ X 0 ^ m i`.
  let zeroSucc : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k :=
    Fin.cases (MvPowerSeries.X 0) fun _ ↦ 0
  have hzeroSucc : MvPowerSeries.HasSubst zeroSucc :=
    { const_coeff := fun j ↦ Fin.cases (by simp [zeroSucc]) (fun _ ↦ by simp [zeroSucc]) j
      coeff_zero := fun _ ↦ Set.toFinite _ }
  have hcoeff_zeroSucc : ∀ g : MvPowerSeries (Fin (n + 1)) k,
      MvPowerSeries.coeff (Finsupp.cons (wt b) (0 : Fin n →₀ ℕ)) (MvPowerSeries.subst zeroSucc g) =
        MvPowerSeries.coeff (Finsupp.cons (wt b) (0 : Fin n →₀ ℕ)) g := by
    intro g
    rw [MvPowerSeries.coeff_subst hzeroSucc]
    rw [finsum_eq_single _ (Finsupp.cons (wt b) (0 : Fin n →₀ ℕ))]
    · have hprod : ((Finsupp.cons (wt b) (0 : Fin n →₀ ℕ)).prod fun s e ↦ zeroSucc s ^ e) =
          MvPowerSeries.monomial (Finsupp.cons (wt b) (0 : Fin n →₀ ℕ)) (1 : k) := by
        have hsingle : Finsupp.cons (wt b) (0 : Fin n →₀ ℕ) = Finsupp.single 0 (wt b) := by
          ext j; refine Fin.cases (by simp) (fun i ↦ by simp) j
        rw [hsingle, Finsupp.prod_single_index (h := fun s e ↦ zeroSucc s ^ e) (pow_zero _)]
        simp [zeroSucc, MvPowerSeries.X_pow_eq]
      rw [hprod, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
    · intro d hd
      have h0 : MvPowerSeries.coeff (Finsupp.cons (wt b) (0 : Fin n →₀ ℕ))
          (d.prod fun s e ↦ zeroSucc s ^ e) = 0 := by
        by_cases hsucc0 : ∀ i : Fin n, d i.succ = 0
        · have hd_single : d = Finsupp.single 0 (d 0) := by
            ext j; refine Fin.cases (by simp) (fun i ↦ by simp [hsucc0 i]) j
          have hd_ne : d 0 ≠ wt b := fun heq ↦ hd <| by
            ext j; refine Fin.cases (by simpa using heq) (fun i ↦ by simp [hsucc0 i]) j
          rw [hd_single, Finsupp.prod_single_index (h := fun s e ↦ zeroSucc s ^ e) (pow_zero _)]
          simp only [zeroSucc, Fin.cases_zero, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
          rw [ite_eq_right_iff.mpr]
          intro hEq
          exact absurd (by simpa using (congrFun (congrArg DFunLike.coe hEq) 0).symm) hd_ne
        · push Not at hsucc0
          obtain ⟨i, hi⟩ := hsucc0
          have hprod0 : (d.prod fun s e ↦ zeroSucc s ^ e) = 0 :=
            Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
              (by simp [zeroSucc, zero_pow hi])
          rw [hprod0, map_zero]
      rw [h0, smul_zero]
  have hcomp_subst : MvPowerSeries.subst zeroSucc (nagataPowerSeriesEquiv k m hm f) =
      MvPowerSeries.subst (Fin.cases (MvPowerSeries.X 0) fun i ↦ MvPowerSeries.X 0 ^ m i) f := by
    change MvPowerSeries.subst zeroSucc
      (MvPowerSeries.substAlgHom (R := k) (hasSubst_nagataSeriesSubst k m hm) f) = _
    rw [MvPowerSeries.coe_substAlgHom,
      MvPowerSeries.subst_comp_subst_apply (hasSubst_nagataSeriesSubst k m hm) hzeroSucc]
    congr 1; funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [nagataSeriesSubst, MvPowerSeries.subst_X hzeroSucc, zeroSucc]
    · simp [nagataSeriesSubst, MvPowerSeries.subst_add hzeroSucc,
        MvPowerSeries.subst_pow hzeroSucc, MvPowerSeries.subst_X hzeroSucc, zeroSucc]
  let monSubst : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k :=
    Fin.cases (MvPowerSeries.X 0) fun i ↦ MvPowerSeries.X 0 ^ m i
  have hmonSubst : MvPowerSeries.HasSubst monSubst :=
    { const_coeff := fun j ↦ Fin.cases (by simp [monSubst]) (fun i ↦ by
        have hi : m i ≠ 0 := by have := hm i; omega
        simp [monSubst, zero_pow hi]) j
      coeff_zero := fun _ ↦ Set.toFinite _ }
  have hprod_mon : ∀ α : Fin (n + 1) →₀ ℕ,
      (α.prod fun s e ↦ monSubst s ^ e) = MvPowerSeries.X 0 ^ wt α := by
    intro α
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
    simp only [monSubst, Fin.cases_zero, Fin.cases_succ, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      ← pow_add, wt]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have heval_b : MvPowerSeries.coeff (Finsupp.cons (wt b) (0 : Fin n →₀ ℕ))
      (MvPowerSeries.subst monSubst f) = MvPowerSeries.coeff b f := by
    rw [MvPowerSeries.coeff_subst hmonSubst]
    rw [finsum_eq_single _ b]
    · rw [hprod_mon b, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
      have hsingle : Finsupp.cons (wt b) (0 : Fin n →₀ ℕ) =
          Finsupp.single (0 : Fin (n + 1)) (wt b) := by
        ext j; refine Fin.cases (by simp) (fun i ↦ by simp) j
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsingle h), smul_eq_mul, mul_one]
    · intro α hαb
      by_cases hαf : MvPowerSeries.coeff α f = 0
      · simp [hαf]
      · have hlt := hwt_lt α hαf hαb
        rw [hprod_mon α, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
          ite_eq_right_iff.mpr, smul_zero]
        intro hEq
        have h0 := congrFun (congrArg DFunLike.coe hEq) 0
        simp only [Finsupp.single_eq_same, Finsupp.cons_zero] at h0
        omega
  have h0 : MvPowerSeries.coeff b f = 0 := by
    rw [← heval_b, ← hcomp_subst, hcoeff_zeroSucc, hcoeff]
  exact hb_mem h0

end NagataAutomorphism

/-! ### 3. Completeness of `MvPowerSeries (Fin n) R` and Polynomial Weierstrass Division -/

section PowerSeriesCompletenessAndDivision

/-- Transport `IsAdicComplete` along a ring isomorphism. -/
theorem isAdicComplete_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} [IsAdicComplete I R] :
    IsAdicComplete (I.map e.toRingHom) S := by
  have hpow : ∀ n : ℕ, (I.map e.toRingHom) ^ n = (I ^ n).map e.toRingHom := fun n ↦ by
    rw [Ideal.map_pow]
  have hmem : ∀ (n : ℕ) (x : S), x ∈ (I.map e.toRingHom) ^ n ↔ e.symm x ∈ I ^ n := fun n x ↦ by
    rw [hpow n]
    constructor
    · intro hx
      have h1 := Ideal.mem_map_of_mem e.symm.toRingHom hx
      rw [Ideal.map_map] at h1
      have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext r; simp
      rwa [hid, Ideal.map_id] at h1
    · intro hx
      simpa using Ideal.mem_map_of_mem e.toRingHom hx
  have hhaus : IsHausdorff (I.map e.toRingHom) S := ⟨fun x hx ↦ by
    apply e.symm.injective
    rw [map_zero]
    apply IsHausdorff.haus (inferInstance : IsHausdorff I R)
    intro n
    have hxn := hx n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] at hxn ⊢
    exact (hmem n x).mp hxn⟩
  have hprec : IsPrecomplete (I.map e.toRingHom) S := ⟨fun f hf ↦ by
    have hf' : ∀ {m n : ℕ}, m ≤ n →
        e.symm (f m) ≡ e.symm (f n) [SMOD (I ^ m • ⊤ : Submodule R R)] := by
      intro m n hmn
      have h := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h ⊢
      rw [← map_sub]
      exact (hmem m _).mp h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I R) hf'
    refine ⟨e L, fun n ↦ ?_⟩
    have hn := hL n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn ⊢
    exact (hmem n _).mpr (by simpa [map_sub] using hn)⟩
  exact ⟨⟩

/-- Over a local ring `R`, if `f ∈ (maximalIdeal R⟦X⟧) ^ n` then
`coeff j f ∈ (maximalIdeal R) ^ (n - j)` for all `j ≤ n`. -/
theorem coeff_mem_pow_maximalIdeal_of_mem_pow {R : Type u} [CommRing R] [IsLocalRing R] :
    ∀ (n : ℕ) (f : PowerSeries R), f ∈ IsLocalRing.maximalIdeal (PowerSeries R) ^ n →
      ∀ j : ℕ, j ≤ n → PowerSeries.coeff j f ∈ IsLocalRing.maximalIdeal R ^ (n - j) := by
  let 𝔪R : Ideal R := IsLocalRing.maximalIdeal R
  let 𝔪 : Ideal (PowerSeries R) := IsLocalRing.maximalIdeal (PowerSeries R)
  have h𝔪 : 𝔪 = Ideal.map PowerSeries.C 𝔪R ⊔ Ideal.span {PowerSeries.X} := by
    have := TauCeti.PowerSeries.maximalIdeal_eq_span_insert_X (R := R) (S := (𝔪R : Set R))
      (Ideal.span_eq 𝔪R)
    rw [Ideal.span_insert, ← Ideal.map_span, Ideal.span_eq, sup_comm] at this
    exact this
  have hC_coeff : ∀ g : PowerSeries R, g ∈ Ideal.map PowerSeries.C 𝔪R →
      ∀ k : ℕ, PowerSeries.coeff k g ∈ 𝔪R := fun g hg k ↦
    MvPowerSeries.coeff_mem_of_mem_map_C hg (Finsupp.single () k)
  intro n
  induction n with
  | zero =>
    intro f _ j hj
    rw [Nat.le_zero.mp hj]; simp
  | succ n ih =>
    intro f hf
    change f ∈ 𝔪 ^ (n + 1) at hf
    rw [pow_succ, h𝔪, Ideal.mul_sup] at hf
    rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
    intro j hj
    rw [map_add]
    refine Ideal.add_mem _ ?_ ?_
    · refine Submodule.mul_induction_on hu (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [← h𝔪] at ha
        rw [PowerSeries.coeff_mul]
        refine Ideal.sum_mem _ fun pq hpq ↦ ?_
        have hpq_eq : pq.1 + pq.2 = j := Finset.mem_antidiagonal.mp hpq
        by_cases hpn : pq.1 ≤ n
        · have ha_mem := ih a ha pq.1 hpn
          have hb_mem := hC_coeff b hb pq.2
          have hmul : PowerSeries.coeff pq.1 a * PowerSeries.coeff pq.2 b ∈
              𝔪R ^ (n - pq.1 + 1) := by
            rw [pow_succ]; exact Ideal.mul_mem_mul ha_mem hb_mem
          exact Ideal.pow_le_pow_right (by omega) hmul
        · have hj_eq : n + 1 - j = 0 := by omega
          rw [hj_eq, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      · rw [map_add]; exact Ideal.add_mem _ hx hy
    · refine Submodule.mul_induction_on hv (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [← h𝔪] at ha
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
        cases j with
        | zero =>
          have h0 : PowerSeries.coeff 0 (a * (PowerSeries.X * c)) = 0 := by
            rw [mul_left_comm, PowerSeries.coeff_zero_X_mul]
          rw [h0]; exact Ideal.zero_mem _
        | succ k =>
          have hshift : PowerSeries.coeff (k + 1) (a * (PowerSeries.X * c)) =
              PowerSeries.coeff k (a * c) := by
            rw [mul_left_comm, PowerSeries.coeff_succ_X_mul]
          rw [hshift, PowerSeries.coeff_mul]
          refine Ideal.sum_mem _ fun pq hpq ↦ ?_
          have hpq_eq : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
          have ha_mem := ih a ha pq.1 (by omega)
          have hle : n + 1 - (k + 1) ≤ n - pq.1 := by omega
          exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hle ha_mem)
      · rw [map_add]; exact Ideal.add_mem _ hx hy

/-- Conversely, if `coeff j f ∈ (maximalIdeal R) ^ (n - j)` for all `j < n`, then
`f ∈ (maximalIdeal R⟦X⟧) ^ n`. -/
theorem mem_pow_maximalIdeal_of_coeff_mem {R : Type u} [CommRing R] [IsLocalRing R]
    (n : ℕ) (f : PowerSeries R)
    (hf : ∀ j : ℕ, j < n → PowerSeries.coeff j f ∈ IsLocalRing.maximalIdeal R ^ (n - j)) :
    f ∈ IsLocalRing.maximalIdeal (PowerSeries R) ^ n := by
  let 𝔪R : Ideal R := IsLocalRing.maximalIdeal R
  let 𝔪 : Ideal (PowerSeries R) := IsLocalRing.maximalIdeal (PowerSeries R)
  have hC_le : Ideal.map PowerSeries.C 𝔪R ≤ 𝔪 := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change PowerSeries.C r ∈ IsLocalRing.maximalIdeal (PowerSeries R)
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff]
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using
      (IsLocalRing.mem_maximalIdeal _).mp hr
  have hX_mem : (PowerSeries.X : PowerSeries R) ∈ 𝔪 := TauCeti.PowerSeries.X_mem_maximalIdeal
  let tail : PowerSeries R := PowerSeries.mk fun k ↦ PowerSeries.coeff (n + k) f
  have hdecomp : f = (∑ j ∈ Finset.range n, PowerSeries.C (PowerSeries.coeff j f) *
      PowerSeries.X ^ j) + PowerSeries.X ^ n * tail := by
    ext k
    rw [map_add, map_sum]
    by_cases hkn : k < n
    · have htail0 : PowerSeries.coeff k (PowerSeries.X ^ n * tail) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp [not_le.mpr hkn]
      rw [htail0, add_zero, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk]
      · intro hk; exact absurd (Finset.mem_range.mpr hkn) hk
    · have hnk : n ≤ k := not_lt.mp hkn
      have hsum0 : ∑ j ∈ Finset.range n,
          PowerSeries.coeff k (PowerSeries.C (PowerSeries.coeff j f) * PowerSeries.X ^ j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjn : j < n := Finset.mem_range.mp hj
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega]
      rw [hsum0, zero_add, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hnk h]
      simp only [tail, PowerSeries.coeff_mk, Nat.add_sub_cancel' hnk]
  rw [hdecomp]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun j hj ↦ ?_) ?_
  · have hjn : j < n := Finset.mem_range.mp hj
    have h1 : PowerSeries.C (PowerSeries.coeff j f) ∈ 𝔪 ^ (n - j) := by
      have hmem := Ideal.mem_map_of_mem PowerSeries.C (hf j hjn)
      rw [Ideal.map_pow] at hmem
      exact Ideal.pow_right_mono hC_le (n - j) hmem
    have h2 : (PowerSeries.X : PowerSeries R) ^ j ∈ 𝔪 ^ j := Ideal.pow_mem_pow hX_mem j
    have hmul := Ideal.mul_mem_mul h1 h2
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjn)] at hmul
    exact hmul
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX_mem n)

/-- Over any local ring `R` that is `(maximalIdeal R)`-adically complete, `PowerSeries R` is
`(maximalIdeal (PowerSeries R))`-adically complete. -/
theorem isAdicComplete_powerSeries {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R) := by
  let 𝔪R : Ideal R := IsLocalRing.maximalIdeal R
  let 𝔪 : Ideal (PowerSeries R) := IsLocalRing.maximalIdeal (PowerSeries R)
  have hhaus : IsHausdorff 𝔪 (PowerSeries R) := ⟨fun f hf ↦ by
    ext j
    rw [map_zero]
    apply IsHausdorff.haus (inferInstance : IsHausdorff 𝔪R R)
    intro k
    have hjk := hf (j + k)
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] at hjk ⊢
    have hc := coeff_mem_pow_maximalIdeal_of_mem_pow (j + k) f hjk j (Nat.le_add_right j k)
    simpa [Nat.add_sub_cancel_left] using hc⟩
  have hprec : IsPrecomplete 𝔪 (PowerSeries R) := ⟨fun f hf ↦ by
    have hcoeff_cauchy : ∀ j : ℕ, ∀ {k l : ℕ}, k ≤ l →
        PowerSeries.coeff j (f (j + k)) ≡ PowerSeries.coeff j (f (j + l))
          [SMOD (𝔪R ^ k • ⊤ : Submodule R R)] := by
      intro j k l hkl
      have hfl := hf (Nat.add_le_add_left hkl j)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hfl ⊢
      rw [← map_sub]
      have hc := coeff_mem_pow_maximalIdeal_of_mem_pow (j + k) (f (j + k) - f (j + l)) hfl j
        (Nat.le_add_right j k)
      simpa [Nat.add_sub_cancel_left] using hc
    choose c hc using fun j : ℕ ↦
      IsPrecomplete.prec (inferInstance : IsPrecomplete 𝔪R R) (hcoeff_cauchy j)
    let L : PowerSeries R := PowerSeries.mk c
    refine ⟨L, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine mem_pow_maximalIdeal_of_coeff_mem n (f n - L) fun j hjn ↦ ?_
    rw [map_sub, show PowerSeries.coeff j L = c j from PowerSeries.coeff_mk j c]
    have hcn := hc j (n - j)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel' (le_of_lt hjn)] at hcn
    exact hcn⟩
  exact ⟨⟩

private lemma map_maximalIdeal_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    (IsLocalRing.maximalIdeal R).map e.toRingHom = IsLocalRing.maximalIdeal S := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hx
    have h1 : e.symm x ∈ IsLocalRing.maximalIdeal R := by
      have := Ideal.mem_map_of_mem e.symm.toRingHom hx
      rw [Ideal.map_map] at this
      have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext r; simp
      rwa [hid, Ideal.map_id] at this
    intro hu; exact (IsLocalRing.mem_maximalIdeal _).mp h1 (hu.map e.symm.toRingHom)
  · intro hnu
    have h1 : e.symm x ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu; exact hnu (by simpa using hu.map e.toRingHom)
    simpa using Ideal.mem_map_of_mem e.toRingHom h1

/-- Over any local ring `R` that is `(maximalIdeal R)`-adically complete, `MvPowerSeries (Fin n) R`
is `(maximalIdeal (MvPowerSeries (Fin n) R))`-adically complete. -/
theorem isAdicComplete_mvPowerSeries_fin {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (n : ℕ) :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) R))
      (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv.symm
    rw [← map_maximalIdeal_of_ringEquiv e]
    exact isAdicComplete_of_ringEquiv e
  | succ n ih =>
    have _ : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) R))
        (MvPowerSeries (Fin n) R) := ih
    have _ : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries (MvPowerSeries (Fin n) R)))
        (PowerSeries (MvPowerSeries (Fin n) R)) := isAdicComplete_powerSeries
    let e := (MvPowerSeries.finSuccEquiv R n).toRingEquiv.symm
    rw [← map_maximalIdeal_of_ringEquiv e]
    exact isAdicComplete_of_ringEquiv e

/-- **Polynomial Weierstrass Division Descent**: over a complete local ring `R`, if `w : R[X]` is a
distinguished polynomial and `p : R[X]` is divisible by `(w : R⟦X⟧)` in `R⟦X⟧`, then `w ∣ p` in
`R[X]`. -/
theorem dvd_of_coe_dvd_of_isDistinguishedAt {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {w p : Polynomial R} (hw : w.IsDistinguishedAt (IsLocalRing.maximalIdeal R))
    (hdvd : (w : PowerSeries R) ∣ (p : PowerSeries R)) : w ∣ p := by
  obtain ⟨q_ser, hq_ser⟩ := hdvd
  let q_poly : Polynomial R := p /ₘ w
  let r_poly : Polynomial R := p %ₘ w
  have hdiv_poly : p = w * q_poly + r_poly := (Polynomial.modByMonic_add_div p w).symm.trans
    (add_comm _ _)
  have hdeg_r : r_poly.degree < w.degree := Polynomial.degree_modByMonic_lt p hw.monic
  have hI_ne : IsLocalRing.maximalIdeal R ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  have hdeg_eq : w.degree =
      ((w : PowerSeries R).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))).order.toNat := by
    have h1 := hw.degree_eq_coe_lift_order_map (w : PowerSeries R) 1
      (by rwa [PowerSeries.constantCoeff_one, ← Ideal.ne_top_iff_one]) (by simp)
    exact h1.trans (by rw [ENat.lift_eq_toNat_of_lt_top])
  have hlt1 : r_poly.degree <
      ((w : PowerSeries R).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))).order.toNat := by
    rwa [← hdeg_eq]
  have hlt0 : (0 : Polynomial R).degree <
      ((w : PowerSeries R).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))).order.toNat := by
    rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  have heq : (w : PowerSeries R) * (q_poly : PowerSeries R) + (r_poly : PowerSeries R) =
      (w : PowerSeries R) * q_ser + ((0 : Polynomial R) : PowerSeries R) := by
    rw [← Polynomial.coe_mul, ← Polynomial.coe_add, ← hdiv_poly, Polynomial.coe_zero, add_zero,
      hq_ser]
  have huniq := (hw.isWeierstrassDivisorAt hI_ne).eq_of_mul_add_eq_mul_add hlt1 hlt0 heq
  have hr0 : r_poly = 0 := huniq.2
  refine ⟨q_poly, ?_⟩
  rw [hdiv_poly, hr0, add_zero]

end PowerSeriesCompletenessAndDivision

end TauCeti.AlgebraicGeometry
