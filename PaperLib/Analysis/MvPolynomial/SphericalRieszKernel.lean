module

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.Basic
public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.SphericalBasis
public import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum

import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Branson–Fontana–Morpurgo Spherical Riesz Kernel Eigenvalue Theorem

Spectral diagonalization of the complex spherical Riesz kernel
`K_γ(ζ, ζ') = ‖1 - ⟪ζ, ζ'⟫‖ ^ (γ - (n + 1))` on `S^{2n+1} ⊂ ℂ^{n+1}` (`n : ℕ`, `0 < γ < n + 1`)
across `biharmonicSubmodule (n + 1) j k` and `realFoldedBiharmonicSubmodule (n + 1) p`.

## Main declarations

* `MvPolynomial.integral_sphere_monomial_toSphere`, `MvPolynomial.biharmonicDiagSum_eq`,
  `MvPolynomial.integral_star_last_pow_mul_complexSphereEval_toSphere`: spherical monomial integral,
  harmonic diagonal recurrence closed form, and north-pole monomial pairing.
* `MvPolynomial.sphericalRieszConst`, `MvPolynomial.sphericalRieszKernel`,
  `MvPolynomial.integral_regularizedSphericalRiesz_biharmonic`,
  `MvPolynomial.integrable_sphericalRieszKernel`: Riesz kernel, regularized integral, integrability.
* `MvPolynomial.integral_sphericalRieszKernel_biharmonic`,
  `MvPolynomial.integral_sphericalRieszKernel_realFolded`,
  `MvPolynomial.integral_integral_sphericalRieszKernel_mul_realFolded`: Branson–Fontana–Morpurgo
  eigenvalue theorem on complex bigraded and folded real spherical harmonics.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Nat Pointwise Topology

namespace MvPolynomial

local notation "CSp " m:max => sphere (0 : EuclideanSpace ℂ (Fin m)) 1
local notation "CVol " m:max => Measure.toSphere (volume : Measure (EuclideanSpace ℂ (Fin m)))

/-! ### Section 1: Gaussian integrals and complex spherical monomial integration -/

section MonomialIntegral

private lemma integral_Ioi_pow_mul_exp_neg_sq (N : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ N * Real.exp (-r ^ 2) = Real.Gamma (((N : ℝ) + 1) / 2) / 2 := by
  have hs : 0 < ((N : ℝ) + 1) / 2 := by positivity
  rw [Real.Gamma_eq_integral hs, ← integral_comp_rpow_Ioi_of_pos
    (g := fun y ↦ Real.exp (-y) * y ^ (((N : ℝ) + 1) / 2 - 1)) zero_lt_two, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr; simp only [smul_eq_mul]; rw [← Real.rpow_mul hr0.le,
    show (2 : ℝ) * (((N : ℝ) + 1) / 2 - 1) = (N : ℝ) - 1 by ring,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    show (2 : ℝ) * r * (Real.exp (-r ^ 2) * r ^ ((N : ℝ) - 1)) / 2 =
      (r ^ ((N : ℝ) - 1) * r) * Real.exp (-r ^ 2) by ring,
    ← Real.rpow_add_one hr0.ne', sub_add_cancel, Real.rpow_natCast]

private lemma integral_Ioi_pow_odd_mul_exp_neg_sq (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * k + 1) * Real.exp (-r ^ 2) = (k ! : ℝ) / 2 := by
  rw [integral_Ioi_pow_mul_exp_neg_sq, show (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 by
    push_cast; ring, Real.Gamma_nat_eq_factorial]

private lemma polar_gaussian_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (Φ : E → ℂ) {d : ℕ} (hΦ : ∀ (c : ℝ) (z : E), 0 < c → Φ (c • z) = (c : ℂ) ^ d * Φ z) :
    ∫ z : E, Real.exp (-‖z‖ ^ 2) • Φ z =
      (∫ ζ : sphere (0 : E) 1, Φ ζ.1 ∂(volume : Measure E).toSphere) *
        ((∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1 + d) * Real.exp (-r ^ 2) : ℝ) : ℂ) := by
  let f : E → ℂ := fun z ↦ Real.exp (-‖z‖ ^ 2) • Φ z
  have h1 : ∫ z : E, f z =
      ∫ z : ({(0 : E)}ᶜ : Set E), f z.1 ∂((volume : Measure E).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
  have hpt : ∀ z : ({(0 : E)}ᶜ : Set E), f z.1 = Φ (homeomorphUnitSphereProd E z).1.1 *
      (((homeomorphUnitSphereProd E z).2.1 ^ d *
        Real.exp (-(homeomorphUnitSphereProd E z).2.1 ^ 2) : ℝ) : ℂ) := by
    rintro ⟨z, hz⟩; have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe, f]
    rw [hΦ ‖z‖⁻¹ z (inv_pos.mpr hpos), Complex.real_smul, Complex.ofReal_inv, inv_pow]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
  rw [h1, integral_congr_ae (Eventually.of_forall hpt),
    (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
      (Homeomorph.measurableEmbedding _) (fun x : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
        Φ x.1.1 * ((x.2.1 ^ d * Real.exp (-x.2.1 ^ 2) : ℝ) : ℂ)),
    MeasureTheory.integral_prod_mul (f := fun ζ : sphere (0 : E) 1 ↦ Φ ζ.1)
      (g := fun r : Ioi (0 : ℝ) ↦ ((r.1 ^ d * Real.exp (-r.1 ^ 2) : ℝ) : ℂ))]
  congr 1; simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi (fun a : ℝ ↦
      Real.toNNReal (a ^ (Module.finrank ℝ E - 1)) • ((a ^ d * Real.exp (-a ^ 2) : ℝ) : ℂ)),
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), Complex.real_smul]
  push_cast; rw [pow_add]; ring

private lemma integral_complex_gaussian_monomial (p q : ℕ) :
    ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) • (w ^ p * star w ^ q) =
      if p = q then ((Real.pi * (p ! : ℝ) : ℝ) : ℂ) else 0 := by
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun _ ↦ w), invFun := fun z ↦ z 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i; rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; rfl
      left_inv := fun _ ↦ rfl, right_inv := fun z ↦ by ext i; fin_cases i; rfl
      norm_map' := fun w ↦ by simp [PiLp.norm_eq_of_L2] }
  rw [← e.symm.measurePreserving.integral_comp e.symm.toHomeomorph.measurableEmbedding
    (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2) • (w ^ p * star w ^ q)),
    show (fun z : EuclideanSpace ℂ (Fin 1) ↦ Real.exp (-‖e.symm z‖ ^ 2) •
        ((e.symm z) ^ p * star (e.symm z) ^ q)) =
      fun z ↦ Real.exp (-‖z‖ ^ 2) • ((z 0) ^ p * star (z 0) ^ q) by
      ext z; rw [e.symm.norm_map]; rfl]
  have hpolar := polar_gaussian_integral (E := EuclideanSpace ℂ (Fin 1))
    (fun z ↦ (z 0) ^ p * star (z 0) ^ q) (d := p + q) fun c z _ ↦ by
      change (c • z 0) ^ p * star (c • z 0) ^ q = _
      rw [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, mul_pow, mul_pow,
        pow_add]; ring
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin 1)) = 2 := by
    rw [← e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  rw [hdim] at hpolar; rw [hpolar]; split_ifs with hpq
  · subst hpq
    have h1 (u : CSp 1) : (u.1 0) ^ p * star (u.1 0) ^ p = 1 := by
      have hn : ‖u.1 0‖ = 1 := (e.symm.norm_map u.1).trans (norm_eq_of_mem_sphere u)
      rw [← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
    simp_rw [h1]; rw [integral_const, Complex.real_smul, mul_one, Measure.toSphere_real_apply_univ,
      hdim, measureReal_def, ← e.measurePreserving.measure_preimage
        (measurableSet_ball (x := (0 : EuclideanSpace ℂ (Fin 1))) (ε := 1)).nullMeasurableSet,
      show e ⁻¹' ball 0 1 = ball (0 : ℂ) 1 by ext w; simp, Complex.volume_ball,
      show 2 - 1 + (p + p) = 2 * p + 1 by omega, integral_Ioi_pow_odd_mul_exp_neg_sq]; simp; ring
  · set d : ℤ := (p : ℤ) - (q : ℤ); set θ : ℝ := Real.pi / (d : ℝ)
    have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
    set I := ∫ u : CSp 1, (u.1 0) ^ p * star (u.1 0) ^ q ∂CVol 1
    have hI : I = Complex.exp ((d : ℂ) * ((θ : ℂ) * Complex.I)) * I := by
      have hcomp := (measurePreserving_circlePhaseSphereHomeomorph 1 θ).integral_comp
        (circlePhaseSphereHomeomorph 1 θ).toMeasurableEquiv.measurableEmbedding
        (fun u : CSp 1 ↦ (u.1 0) ^ p * star (u.1 0) ^ q)
      conv_lhs => rw [show I = _ from hcomp.symm]
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hexp : Complex.exp ((p : ℂ) * ((θ : ℂ) * Complex.I)) *
          Complex.exp ((q : ℂ) * -((θ : ℂ) * Complex.I)) =
          Complex.exp ((d : ℂ) * ((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; simp only [d]; push_cast; ring
      dsimp only; rw [coe_circlePhaseSphereHomeomorph_apply, circlePhaseEquiv_apply,
        PiLp.smul_apply, smul_eq_mul, mul_pow, star_mul', mul_pow, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← hexp]; ring
    have hdθ : (d : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_intCast]
      field_simp [Int.cast_ne_zero.mpr hd]
    rw [hdθ, Complex.exp_pi_mul_I, neg_one_mul] at hI
    rw [(mul_eq_zero.mp (show (2 : ℂ) * I = 0 by linear_combination hI)).resolve_left
      (by norm_num), zero_mul]

private lemma measurePreserving_toLp_complex (m : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℂ)) volume volume := by
  have h1 : MeasurePreserving (fun (z : Fin m → ℂ) r ↦ Complex.measurableEquivRealProd (z r))
      volume volume := volume_preserving_pi fun _ ↦ Complex.volume_preserving_equiv_real_prod
  have h2 := (complexToRealEuclidean m).symm.measurePreserving.comp
    ((PiLp.volume_preserving_toLp (Fin m ⊕ Fin m)).comp
      ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin m ↦ ℝ)).comp
        ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)).comp h1)))
  have hfn : ((complexToRealEuclidean m).symm ∘ WithLp.toLp 2 ∘
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin m ⊕ Fin m ↦ ℝ).symm ∘
      MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m) ∘
      fun (z : Fin m → ℂ) r ↦ Complex.measurableEquivRealProd (z r)) =
      MeasurableEquiv.toLp 2 (Fin m → ℂ) := by
    funext z; refine (complexToRealEuclidean m).injective ?_
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
    ext s; rcases s with i | i <;>
      simp [MeasurableEquiv.coe_sumPiEquivProdPi_symm, Complex.measurableEquivRealProd,
        MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rwa [hfn] at h2

/-- **Complex spherical monomial integral** on `S^{2m-1} ⊂ ℂᵐ` (`m ≥ 1`):
`∫ ζ, ∏ r, (ζ_r)^{p_r} * (conj ζ_r)^{q_r} ∂volume.toSphere =
  if p = q then 2 * π^m * (∏ r, p_r!) / (m - 1 + ∑ r, p_r)! else 0`. -/
theorem integral_sphere_monomial_toSphere {m : ℕ} [NeZero m] (p q : Fin m → ℕ) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1, (∏ r : Fin m, (ζ.1 r) ^ p r * star (ζ.1 r) ^ q r)
      ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere =
      if p = q then ((2 * Real.pi ^ m * (∏ r : Fin m, ((p r)! : ℝ)) /
        ((m - 1 + ∑ r : Fin m, p r)! : ℝ) : ℝ) : ℂ) else 0 := by
  have hm : 0 < m := NeZero.pos m
  have : Nontrivial (EuclideanSpace ℂ (Fin m)) := ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin m) ↦ z ⟨0, hm⟩) h; simp at h0⟩⟩
  let Φ : EuclideanSpace ℂ (Fin m) → ℂ := fun z ↦ ∏ r : Fin m, (z r) ^ p r * star (z r) ^ q r
  have hgauss : ∫ z : EuclideanSpace ℂ (Fin m), Real.exp (-‖z‖ ^ 2) • Φ z =
      if p = q then ((Real.pi ^ m * ∏ r : Fin m, ((p r)! : ℝ) : ℝ) : ℂ) else 0 := by
    rw [← (measurePreserving_toLp_complex m).integral_comp
      (MeasurableEquiv.toLp 2 (Fin m → ℂ)).measurableEmbedding (fun z ↦ Real.exp (-‖z‖ ^ 2) • Φ z)]
    have hprod : (fun z : Fin m → ℂ ↦ Real.exp (-‖MeasurableEquiv.toLp 2 (Fin m → ℂ) z‖ ^ 2) •
          Φ (MeasurableEquiv.toLp 2 (Fin m → ℂ) z)) =
        fun z ↦ ∏ r : Fin m, (Real.exp (-‖z r‖ ^ 2) • ((z r) ^ p r * star (z r) ^ q r)) := by
      ext z; simp only [Φ, Complex.real_smul, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
        ← Real.exp_sum]
      congr 3; rw [Finset.sum_neg_distrib]; exact congrArg Neg.neg (EuclideanSpace.norm_sq_eq _)
    rw [hprod, integral_fintype_prod_volume_eq_prod
      (f := fun r (w : ℂ) ↦ Real.exp (-‖w‖ ^ 2) • (w ^ p r * star w ^ q r))]
    simp_rw [integral_complex_gaussian_monomial]; split_ifs with hpq
    · subst hpq; simp only [↓reduceIte, ← Complex.ofReal_prod, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · obtain ⟨r₀, hr₀⟩ : ∃ r : Fin m, p r ≠ q r := by
        by_contra h; push Not at h; exact hpq (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2 * m := by
    rw [(complexToRealEuclidean m).toLinearEquiv.finrank_eq, finrank_euclideanSpace,
      Fintype.card_sum, Fintype.card_fin, two_mul]
  have hpolar := polar_gaussian_integral Φ (d := ∑ i : Fin m, p i + ∑ i : Fin m, q i) fun c z _ ↦ by
    have hpt' (r : Fin m) : ((c • z) r) ^ p r * star ((c • z) r) ^ q r =
        (c : ℂ) ^ (p r + q r) * ((z r) ^ p r * star (z r) ^ q r) := by
      change (c • z r) ^ p r * star (c • z r) ^ q r = _
      rw [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, mul_pow, mul_pow,
        pow_add]; ring
    simp_rw [Φ, hpt', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  rw [hdim] at hpolar; rw [hpolar] at hgauss; split_ifs with hpq
  · subst hpq; simp only [↓reduceIte] at hgauss
    rw [show 2 * m - 1 + (∑ i : Fin m, p i + ∑ i : Fin m, p i) =
      2 * (m - 1 + ∑ i : Fin m, p i) + 1 by omega, integral_Ioi_pow_odd_mul_exp_neg_sq] at hgauss
    rw [eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (by positivity)) hgauss]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr
      (by positivity : (0 : ℝ) < ((m - 1 + ∑ i : Fin m, p i)! : ℝ)).ne']
  · simp only [hpq, ↓reduceIte] at hgauss; rw [integral_Ioi_pow_mul_exp_neg_sq] at hgauss
    exact (mul_eq_zero.mp hgauss).resolve_right (Complex.ofReal_ne_zero.mpr
      (div_pos (Real.Gamma_pos_of_pos (by positivity)) two_pos).ne')

end MonomialIntegral

/-! ### Section 2: North pole, harmonic diagonal recurrence, and spherical monomial pairing -/

section NorthPolePairing

/-- The north pole `e_n = (0, …, 0, 1) ∈ S^{2n+1} ⊂ ℂ^{n+1}`. -/
def northPole (n : ℕ) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

@[simp, grind =] theorem coe_northPole (n : ℕ) :
    (northPole n : EuclideanSpace ℂ (Fin (n + 1))) = EuclideanSpace.single (Fin.last n) 1 := rfl

/-- Inner product with the north pole extracts the last coordinate. -/
theorem inner_northPole_left (n : ℕ) (ζ : EuclideanSpace ℂ (Fin (n + 1))) :
    inner ℂ (northPole n : EuclideanSpace ℂ (Fin (n + 1))) ζ = ζ (Fin.last n) := by
  rw [coe_northPole, PiLp.inner_apply, Finset.sum_eq_single (Fin.last n)
    (fun r _ hne ↦ by simp [EuclideanSpace.single, hne]) (by simp)]; simp [EuclideanSpace.single]

/-- Diagonal exponent vector `(α, j - s; α, k - s)` on `Fin (n + 1) ⊕ Fin (n + 1)`. -/
def diagMonom (n j k s : ℕ) (α : Fin n →₀ ℕ) : (Fin (n + 1) ⊕ Fin (n + 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (Fin.snoc (fun i ↦ α i) (j - s))
    (Fin.snoc (fun i ↦ α i) (k - s)))

@[simp] theorem diagMonom_inl_castSucc (n j k s : ℕ) (α : Fin n →₀ ℕ) (i : Fin n) :
    diagMonom n j k s α (Sum.inl i.castSucc) = α i := by simp [diagMonom]

@[simp] theorem diagMonom_inl_last (n j k s : ℕ) (α : Fin n →₀ ℕ) :
    diagMonom n j k s α (Sum.inl (Fin.last n)) = j - s := by simp [diagMonom]

@[simp] theorem diagMonom_inr_castSucc (n j k s : ℕ) (α : Fin n →₀ ℕ) (i : Fin n) :
    diagMonom n j k s α (Sum.inr i.castSucc) = α i := by simp [diagMonom]

@[simp] theorem diagMonom_inr_last (n j k s : ℕ) (α : Fin n →₀ ℕ) :
    diagMonom n j k s α (Sum.inr (Fin.last n)) = k - s := by simp [diagMonom]

/-- The `s`-th factorial-weighted diagonal coefficient sum of a polynomial `P` of bidegree `(j, k)`
on `ℂ^{n+1}`: `S_s(P) = ∑_{|α| = s} (∏ i, α_i!) * P.coeff (α, j - s; α, k - s)`. -/
def biharmonicDiagSum (n j k s : ℕ) (P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) : ℂ :=
  ∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag s,
    ((∏ i : Fin n, ((α i)! : ℝ) : ℝ) : ℂ) * P.coeff (diagMonom n j k s α)

theorem biharmonicDiagSum_def (n j k s : ℕ) (P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) :
    biharmonicDiagSum n j k s P = ∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag s,
      ((∏ i : Fin n, ((α i)! : ℝ) : ℝ) : ℂ) * P.coeff (diagMonom n j k s α) := rfl

private lemma integrable_sphere_continuous {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : CSp m → E} (hf : Continuous f) : Integrable f (CVol m) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma norm_last_le_one {n : ℕ} (ζ' : CSp (n + 1)) : ‖ζ'.1 (Fin.last n)‖ ≤ 1 := by
  have h1 := PiLp.norm_apply_le ζ'.1 (Fin.last n); rwa [norm_eq_of_mem_sphere ζ'] at h1

private lemma evalComplexConj_monomial {m : ℕ} (z : EuclideanSpace ℂ (Fin m))
    (t : (Fin m ⊕ Fin m) →₀ ℕ) (c : ℂ) : evalComplexConj z (monomial t c) =
      c * ((∏ r : Fin m, (z r) ^ t (Sum.inl r)) * ∏ r : Fin m, star (z r) ^ t (Sum.inr r)) := by
  rw [monomial_eq, map_mul, algHom_C, Algebra.algebraMap_self, RingHom.id_apply,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type, map_mul, map_prod,
    map_prod]; simp only [map_pow, evalComplexConj_X_inl, evalComplexConj_X_inr]

/-- At `s = 0`, `biharmonicDiagSum n j k 0 P = complexSphereEval (n + 1) P (northPole n)`. -/
theorem biharmonicDiagSum_zero {n j k : ℕ} {P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hP : IsBihomogeneous j k P) :
    biharmonicDiagSum n j k 0 P = complexSphereEval (n + 1) P (northPole n) := by
  have hanti0 : (Finset.univ : Finset (Fin n)).finsuppAntidiag 0 = {0} := by
    ext α; simp only [Finset.mem_finsuppAntidiag, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ Finsupp.ext fun i ↦ Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i),
      by rintro rfl; simp⟩
  rw [biharmonicDiagSum_def, hanti0, Finset.sum_singleton]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one,
    Finset.prod_const_one, Complex.ofReal_one, one_mul, complexSphereEval_apply]
  conv_rhs => rw [P.as_sum, map_sum]
  symm; rw [Finset.sum_eq_single (diagMonom n j k 0 0)]
  · rw [evalComplexConj_monomial, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp [coe_northPole, EuclideanSpace.single, Fin.castSucc_ne_last]
  · intro t ht hteq; obtain ⟨hj, hk⟩ := hP t ht; rw [evalComplexConj_monomial, coe_northPole]
    have hex : (∃ i : Fin n, t (Sum.inl i.castSucc) ≠ 0) ∨
        (∃ i : Fin n, t (Sum.inr i.castSucc) ≠ 0) := by
      by_contra h; push Not at h; apply hteq; ext u; rcases u with r | r
      · refine Fin.lastCases ?_ (fun i ↦ by simp [h.1 i]) r
        rw [holoDeg_def, Fin.sum_univ_castSucc] at hj; simpa [h.1] using hj
      · refine Fin.lastCases ?_ (fun i ↦ by simp [h.2 i]) r
        rw [antiHoloDeg_def, Fin.sum_univ_castSucc] at hk; simpa [h.2] using hk
    have hze (i : Fin n) : (EuclideanSpace.single (Fin.last n) (1 : ℂ) :
        EuclideanSpace ℂ (Fin (n + 1))) i.castSucc = 0 := by
      simp [EuclideanSpace.single, Fin.castSucc_ne_last]
    rcases hex with ⟨i, hi⟩ | ⟨i, hi⟩
    · have h0 : ∏ r : Fin (n + 1), ((EuclideanSpace.single (Fin.last n) (1 : ℂ) :
          EuclideanSpace ℂ (Fin (n + 1))) r) ^ t (Sum.inl r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i.castSucc) (by rw [hze i, zero_pow hi])
      rw [h0, zero_mul, mul_zero]
    · have h0 : ∏ r : Fin (n + 1), star ((EuclideanSpace.single (Fin.last n) (1 : ℂ) :
          EuclideanSpace ℂ (Fin (n + 1))) r) ^ t (Sum.inr r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i.castSucc) (by rw [hze i, star_zero, zero_pow hi])
      rw [h0, mul_zero, mul_zero]
  · intro hnot; rw [notMem_support_iff.mp hnot]; simp

/-- **Harmonic diagonal recurrence**: for `P ∈ biharmonicSubmodule (n + 1) j k` and `s < min j k`,
`(s + 1) * S_{s+1}(P) + (j - s) * (k - s) * S_s(P) = 0`. -/
theorem biharmonicDiagSum_recurrence {n j k s : ℕ}
    {P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hP : P ∈ biharmonicSubmodule (n + 1) j k) (hs : s < min j k) :
    ((s + 1 : ℕ) : ℂ) * biharmonicDiagSum n j k (s + 1) P +
        ((j - s : ℕ) : ℂ) * ((k - s : ℕ) : ℂ) * biharmonicDiagSum n j k s P = 0 := by
  have hsj : s < j := lt_of_lt_of_le hs (Nat.min_le_left j k)
  have hsk : s < k := lt_of_lt_of_le hs (Nat.min_le_right j k)
  have hΔ : complexLaplacian (n + 1) P = 0 := (mem_biharmonicSubmodule_iff.mp hP).2
  let A (m : ℕ) := (Finset.univ : Finset (Fin n)).finsuppAntidiag m
  have hcoeff : ∀ β ∈ A s, (∑ i : Fin n, ((β i + 1 : ℕ) : ℂ) * ((β i + 1 : ℕ) : ℂ) *
        P.coeff (diagMonom n j k (s + 1) (β + Finsupp.single i 1))) +
      ((j - s : ℕ) : ℂ) * ((k - s : ℕ) : ℂ) * P.coeff (diagMonom n j k s β) = 0 := by
    intro β _; set t := diagMonom n (j - 1) (k - 1) s β
    have h0 : (complexLaplacian (n + 1) P).coeff t = 0 := by simp [hΔ]
    rw [complexLaplacian_apply, coeff_sum, Fin.sum_univ_castSucc] at h0
    have hstep (r : Fin (n + 1)) : (pderiv (Sum.inl r) (pderiv (Sum.inr r) P)).coeff t =
        ((t (Sum.inl r) + 1 : ℕ) : ℂ) * ((t (Sum.inr r) + 1 : ℕ) : ℂ) *
          P.coeff (t + Finsupp.single (Sum.inl r) 1 + Finsupp.single (Sum.inr r) 1) := by
      rw [coeff_pderiv, coeff_pderiv, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (by simp : (Sum.inr r : Fin (n + 1) ⊕ Fin (n + 1)) ≠ Sum.inl r),
        add_zero]; push_cast; ring
    have hcast (i : Fin n) :
        t + Finsupp.single (Sum.inl i.castSucc) 1 + Finsupp.single (Sum.inr i.castSucc) 1 =
          diagMonom n j k (s + 1) (β + Finsupp.single i 1) := by
      ext u; rcases u with r | r <;> refine Fin.lastCases ?_ (fun i' ↦ ?_) r <;>
        first | (simp [t, Fin.castSucc_ne_last]; omega) | simp [t, Finsupp.single_apply]
    have hlast : t + Finsupp.single (Sum.inl (Fin.last n)) 1 +
        Finsupp.single (Sum.inr (Fin.last n)) 1 = diagMonom n j k s β := by
      ext u; rcases u with r | r <;> refine Fin.lastCases ?_ (fun i' ↦ ?_) r <;>
        first | (simp [t]; omega) | simp [t, Fin.castSucc_ne_last]
    rw [hstep (Fin.last n), hlast, show t (Sum.inl (Fin.last n)) + 1 = j - s by simp [t]; omega,
      show t (Sum.inr (Fin.last n)) + 1 = k - s by simp [t]; omega] at h0
    rw [← h0]; exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by
      rw [hstep i.castSucc, hcast i, diagMonom_inl_castSucc, diagMonom_inr_castSucc])
  have hsum0 : ∑ β ∈ A s, ((∏ r : Fin n, ((β r)! : ℝ) : ℝ) : ℂ) *
      ((∑ i : Fin n, ((β i + 1 : ℕ) : ℂ) * ((β i + 1 : ℕ) : ℂ) *
          P.coeff (diagMonom n j k (s + 1) (β + Finsupp.single i 1))) +
        ((j - s : ℕ) : ℂ) * ((k - s : ℕ) : ℂ) * P.coeff (diagMonom n j k s β)) = 0 :=
    Finset.sum_eq_zero fun β hβ ↦ by rw [hcoeff β hβ, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib] at hsum0
  have hfirst : ∑ β ∈ A s, ((∏ r : Fin n, ((β r)! : ℝ) : ℝ) : ℂ) * ∑ i : Fin n,
      ((β i + 1 : ℕ) : ℂ) * ((β i + 1 : ℕ) : ℂ) *
        P.coeff (diagMonom n j k (s + 1) (β + Finsupp.single i 1)) =
      ((s + 1 : ℕ) : ℂ) * biharmonicDiagSum n j k (s + 1) P := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hcoord (i : Fin n) : ∑ β ∈ A s, ((∏ r : Fin n, ((β r)! : ℝ) : ℝ) : ℂ) *
        (((β i + 1 : ℕ) : ℂ) * ((β i + 1 : ℕ) : ℂ) *
          P.coeff (diagMonom n j k (s + 1) (β + Finsupp.single i 1))) =
        ∑ α ∈ A (s + 1), ((α i : ℕ) : ℂ) * ((∏ r : Fin n, ((α r)! : ℝ) : ℝ) : ℂ) *
          P.coeff (diagMonom n j k (s + 1) α) := by
      conv_rhs => rw [← Finset.sum_filter_of_ne (p := fun α : Fin n →₀ ℕ ↦ α i ≠ 0)
        (fun α _ hne h0 ↦ hne (by simp [h0]))]
      have hsub {α : Fin n →₀ ℕ} (hαi : α i ≠ 0) :
          α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
        ext r; by_cases hr : r = i
        · subst hr; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hr]
      refine Finset.sum_nbij' (· + Finsupp.single i 1) (· - Finsupp.single i 1) ?_ ?_
        (fun β _ ↦ by ext r; by_cases hr : r = i <;> simp [hr])
        (fun α hα ↦ hsub (Finset.mem_filter.mp hα).2) ?_
      · intro β hβ; rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
        exact ⟨⟨by simp [Finset.sum_add_distrib, (Finset.mem_finsuppAntidiag.mp hβ).1],
          Finset.subset_univ _⟩, by simp⟩
      · intro α hα; rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hα
        let β : Fin n →₀ ℕ := α - Finsupp.single i 1
        have hsum : (Finset.univ : Finset (Fin n)).sum β + 1 =
            (Finset.univ : Finset (Fin n)).sum α := by
          simpa [Finset.sum_add_distrib] using congrArg
            (fun f : Fin n →₀ ℕ ↦ (Finset.univ : Finset (Fin n)).sum f)
            (show β + Finsupp.single i 1 = α from hsub hα.2)
        exact Finset.mem_finsuppAntidiag.mpr ⟨Nat.succ_inj.mp (hsum.trans hα.1.1), subset_univ _⟩
      · intro β _
        have hreal : ∏ r : Fin n, (((β + Finsupp.single i 1 : Fin n →₀ ℕ) r)! : ℝ) =
            ((β i + 1 : ℕ) : ℝ) * ∏ r : Fin n, ((β r)! : ℝ) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun r ↦ ((β r)! : ℝ)) (Finset.mem_univ i), ← mul_assoc]
          exact congrArg₂ (· * ·) (by simp [Nat.factorial_succ]) (Finset.prod_congr rfl fun r hr ↦
            by simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hr)])
        rw [(by exact_mod_cast hreal :
          ((∏ r : Fin n, (((β + Finsupp.single i 1 : Fin n →₀ ℕ) r)! : ℝ) : ℝ) : ℂ) =
            ((β i + 1 : ℕ) : ℂ) * ((∏ r : Fin n, ((β r)! : ℝ) : ℝ) : ℂ)),
          Finsupp.add_apply, Finsupp.single_eq_same]; ring
    simp_rw [hcoord]; rw [Finset.sum_comm, biharmonicDiagSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαsum : ∑ i : Fin n, ((α i : ℕ) : ℂ) = ((s + 1 : ℕ) : ℂ) := by
      rw [← Nat.cast_sum]; exact_mod_cast (Finset.mem_finsuppAntidiag.mp hα).1
    rw [← Finset.sum_mul, ← Finset.sum_mul, hαsum, mul_assoc]
  rw [hfirst, show ∑ β ∈ A s, ((∏ r : Fin n, ((β r)! : ℝ) : ℝ) : ℂ) *
      (((j - s : ℕ) : ℂ) * ((k - s : ℕ) : ℂ) * P.coeff (diagMonom n j k s β)) =
      ((j - s : ℕ) : ℂ) * ((k - s : ℕ) : ℂ) * biharmonicDiagSum n j k s P by
    rw [biharmonicDiagSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum0
  exact hsum0

/-- **Closed form of the diagonal sum**: for `P ∈ biharmonicSubmodule (n + 1) j k` and
`s ≤ min j k`, `S_s(P) = (-1)^s * (j! * k! / (s! * (j - s)! * (k - s)!)) * P(e_last)`. -/
theorem biharmonicDiagSum_eq {n j k s : ℕ} {P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hP : P ∈ biharmonicSubmodule (n + 1) j k) (hs : s ≤ min j k) :
    biharmonicDiagSum n j k s P =
      (-1 : ℂ) ^ s * (((j ! : ℂ) * (k ! : ℂ)) / ((s ! : ℂ) * ((j - s)! : ℂ) * ((k - s)! : ℂ))) *
        complexSphereEval (n + 1) P (northPole n) := by
  induction s with
  | zero =>
    rw [biharmonicDiagSum_zero (mem_biharmonicSubmodule_iff.mp hP).1]; simp [Nat.factorial_zero]
    field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero, Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  | succ s ih =>
    have hs_lt : s < min j k := Nat.lt_of_succ_le hs
    have hsj : s < j := lt_of_lt_of_le hs_lt (Nat.min_le_left j k)
    have hsk : s < k := lt_of_lt_of_le hs_lt (Nat.min_le_right j k)
    have hs1_ne : ((s + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
    have hsolve : biharmonicDiagSum n j k (s + 1) P =
        -(((j - s : ℕ) : ℂ) * ((k - s : ℕ) : ℂ) / ((s + 1 : ℕ) : ℂ)) *
          biharmonicDiagSum n j k s P := by
      apply mul_left_cancel₀ hs1_ne
      rw [show ((s + 1 : ℕ) : ℂ) * (-(((j - s : ℕ) : ℂ) * ((k - s : ℕ) : ℂ) / ((s + 1 : ℕ) : ℂ)) *
          biharmonicDiagSum n j k s P) =
          -(((j - s : ℕ) : ℂ) * ((k - s : ℕ) : ℂ) * biharmonicDiagSum n j k s P) by
        field_simp [hs1_ne]]
      exact eq_neg_of_add_eq_zero_left (biharmonicDiagSum_recurrence hP hs_lt)
    rw [hsolve, ih hs_lt.le, pow_succ,
      show ((s + 1)! : ℂ) = ((s + 1 : ℕ) : ℂ) * (s ! : ℂ) by exact_mod_cast Nat.factorial_succ s,
      show ((j - s)! : ℂ) = ((j - s : ℕ) : ℂ) * ((j - (s + 1))! : ℂ) by
        rw [show j - s = (j - (s + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring,
      show ((k - s)! : ℂ) = ((k - s : ℕ) : ℂ) * ((k - (s + 1))! : ℂ) by
        rw [show k - s = (k - (s + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring]
    field_simp [hs1_ne, Nat.cast_ne_zero.mpr s.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (j - (s + 1)).factorial_ne_zero,
      Nat.cast_ne_zero.mpr (k - (s + 1)).factorial_ne_zero,
      (Nat.cast_ne_zero.mpr (by omega) : ((j - s : ℕ) : ℂ) ≠ 0),
      (Nat.cast_ne_zero.mpr (by omega) : ((k - s : ℕ) : ℂ) ≠ 0)]

private lemma isBihomogeneous_pow {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j k P) (e : ℕ) : IsBihomogeneous (e * j) (e * k) (P ^ e) := by
  induction e with
  | zero => simpa using isBihomogeneous_C m (1 : ℂ)
  | succ e ih => simpa [pow_succ, Nat.succ_mul] using ih.mul hP

private lemma isBihomogeneous_finsetProd {m a b : ℕ} {ι : Type*} (S : Finset ι) (e : ι → ℕ)
    (F : ι → MvPolynomial (Fin m ⊕ Fin m) ℂ) (hF : ∀ i ∈ S, IsBihomogeneous a b (F i)) :
    IsBihomogeneous (a * ∑ i ∈ S, e i) (b * ∑ i ∈ S, e i) (∏ i ∈ S, F i ^ e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isBihomogeneous_C m (1 : ℂ)
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, mul_add, mul_add]
    simpa [mul_comm] using (isBihomogeneous_pow (hF x (Finset.mem_insert_self x S)) (e x)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- **Spherical monomial pairing at the north pole**: for `P ∈ biharmonicSubmodule (n + 1) j k`
and `a, b : ℕ`, evaluates `∫ ζ', star (ζ'_last)^a * (ζ'_last)^b * P(ζ') ∂volume.toSphere`. -/
theorem integral_star_last_pow_mul_complexSphereEval_toSphere {n j k : ℕ}
    {P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hP : P ∈ biharmonicSubmodule (n + 1) j k) (a b : ℕ) :
    ∫ ζ' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      star (ζ'.1 (Fin.last n)) ^ a * (ζ'.1 (Fin.last n)) ^ b * complexSphereEval (n + 1) P ζ'
      ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      if j ≤ a ∧ k ≤ b ∧ a - j = b - k then
        ((2 * Real.pi ^ (n + 1) * ((a ! : ℝ) * (b ! : ℝ)) /
          (((a - j)! : ℝ) * ((n + j + k + (a - j))! : ℝ)) : ℝ) : ℂ) *
          complexSphereEval (n + 1) P (northPole n) else 0 := by
  split_ifs with hcond
  · rcases hcond with ⟨hja, hkb, hdiff⟩; set d : ℕ := a - j
    have ha : a = j + d := by omega
    have hb : b = k + d := by omega
    have hPbi : IsBihomogeneous j k P := (mem_biharmonicSubmodule_iff.mp hP).1
    have hpt (ζ' : CSp (n + 1)) :
        star (ζ'.1 (Fin.last n)) ^ a * (ζ'.1 (Fin.last n)) ^ b * complexSphereEval (n + 1) P ζ' =
        ∑ t ∈ P.support, P.coeff t * ∏ r : Fin (n + 1),
          (ζ'.1 r) ^ (t (Sum.inl r) + if r = Fin.last n then b else 0) *
            star (ζ'.1 r) ^ (t (Sum.inr r) + if r = Fin.last n then a else 0) := by
      rw [complexSphereEval_apply]; conv_lhs => rw [P.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [evalComplexConj_monomial]; simp only [pow_add, Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single (Fin.last n)
          (f := fun r ↦ (ζ'.1 r) ^ if r = Fin.last n then b else 0)
          (fun r _ hne ↦ by simp [hne]) (by simp),
        Finset.prod_eq_single (Fin.last n)
          (f := fun r ↦ star (ζ'.1 r) ^ if r = Fin.last n then a else 0)
          (fun r _ hne ↦ by simp [hne]) (by simp)]; simp; ring
    simp_rw [hpt]; rw [integral_finsetSum P.support fun _ _ ↦ integrable_sphere_continuous
      (by fun_prop)]
    have hmonom : ∀ t ∈ P.support, ∫ ζ' : CSp (n + 1), P.coeff t * ∏ r : Fin (n + 1),
          (ζ'.1 r) ^ (t (Sum.inl r) + if r = Fin.last n then b else 0) *
            star (ζ'.1 r) ^ (t (Sum.inr r) + if r = Fin.last n then a else 0) ∂CVol (n + 1) =
        if ∀ i : Fin n, t (Sum.inl i.castSucc) = t (Sum.inr i.castSucc) then
          P.coeff t * ((2 * Real.pi ^ (n + 1) * ((∏ i : Fin n, ((t (Sum.inl i.castSucc))! : ℝ)) *
            ((t (Sum.inl (Fin.last n)) + b)! : ℝ)) / ((n + j + k + d)! : ℝ) : ℝ) : ℂ) else 0 := by
      intro t ht; obtain ⟨hj, hk⟩ := hPbi t ht
      rw [integral_const_mul, integral_sphere_monomial_toSphere]
      have hj' : ∑ i : Fin n, t (Sum.inl i.castSucc) + t (Sum.inl (Fin.last n)) = j := by
        simpa [holoDeg_def, Fin.sum_univ_castSucc] using hj
      have heq_iff : (fun r : Fin (n + 1) ↦ t (Sum.inl r) + if r = Fin.last n then b else 0) =
          (fun r : Fin (n + 1) ↦ t (Sum.inr r) + if r = Fin.last n then a else 0) ↔
          ∀ i : Fin n, t (Sum.inl i.castSucc) = t (Sum.inr i.castSucc) := by
        refine ⟨fun h i ↦ by simpa [Fin.castSucc_ne_last] using congrFun h i.castSucc, fun h ↦ ?_⟩
        funext r; refine Fin.lastCases ?_ (fun i ↦ by simp [Fin.castSucc_ne_last, h i]) r
        have hk' : ∑ i : Fin n, t (Sum.inl i.castSucc) + t (Sum.inr (Fin.last n)) = k := by
          rw [Finset.sum_congr rfl fun i _ ↦ h i]
          simpa [antiHoloDeg_def, Fin.sum_univ_castSucc] using hk
        simp only [↓reduceIte]; omega
      have hval : 2 * Real.pi ^ (n + 1) *
          (∏ r : Fin (n + 1), (((t (Sum.inl r) + if r = Fin.last n then b else 0)! : ℝ))) /
          ((n + 1 - 1 + ∑ r : Fin (n + 1),
            (t (Sum.inl r) + if r = Fin.last n then b else 0))! : ℝ) =
          2 * Real.pi ^ (n + 1) * ((∏ i : Fin n, ((t (Sum.inl i.castSucc))! : ℝ)) *
            ((t (Sum.inl (Fin.last n)) + b)! : ℝ)) / ((n + j + k + d)! : ℝ) := by
        rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]; simp only [Fin.castSucc_ne_last,
          ↓reduceIte, add_zero, show n + 1 - 1 + (∑ x : Fin n, t (Sum.inl x.castSucc) +
            (t (Sum.inl (Fin.last n)) + b)) = n + j + k + d by omega]
      rw [ite_congr (propext heq_iff) (fun _ ↦ congrArg Complex.ofReal hval) (fun _ ↦ rfl)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hmonom, ← Finset.sum_filter]
    let D := Finset.biUnion (Finset.range (min j k + 1)) fun s ↦
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag s).image (diagMonom n j k s)
    have hsub : (P.support.filter fun t ↦
        ∀ i : Fin n, t (Sum.inl i.castSucc) = t (Sum.inr i.castSucc)) ⊆ D := by
      intro t ht; obtain ⟨hsupp, hdiag⟩ := Finset.mem_filter.mp ht; obtain ⟨hj, hk⟩ := hPbi t hsupp
      let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ t (Sum.inl i.castSucc))
      let s : ℕ := ∑ i : Fin n, α i
      have hj' : s + t (Sum.inl (Fin.last n)) = j := by
        simpa [holoDeg_def, Fin.sum_univ_castSucc, s, α] using hj
      have hk' : s + t (Sum.inr (Fin.last n)) = k := by
        have hse : ∑ i : Fin n, t (Sum.inr i.castSucc) = s :=
          Finset.sum_congr rfl fun i _ ↦ by simp [α, hdiag i]
        simpa [antiHoloDeg_def, Fin.sum_univ_castSucc, hse] using hk
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨α, Finset.mem_finsuppAntidiag.mpr ⟨rfl, subset_univ _⟩, ?_⟩⟩
      ext u; rcases u with r | r
      · refine Fin.lastCases (by simp; omega) (fun i ↦ by simp [α]) r
      · refine Fin.lastCases (by simp; omega) (fun i ↦ by simp [α, hdiag i]) r
    rw [Finset.sum_subset hsub fun t htD htnot ↦ by
      rcases Finset.mem_biUnion.mp htD with ⟨s, _, htimg⟩
      rcases Finset.mem_image.mp htimg with ⟨α, _, rfl⟩
      rw [notMem_support_iff.mp fun hs ↦ htnot (Finset.mem_filter.mpr ⟨hs, fun _ ↦ by simp⟩),
        zero_mul],
      Finset.sum_biUnion fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
        rcases Finset.mem_image.mp ht₁ with ⟨α₁, hα₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨α₂, hα₂, heq⟩
        exact hne (by
          rw [← (Finset.mem_finsuppAntidiag.mp hα₁).1, ← (Finset.mem_finsuppAntidiag.mp hα₂).1]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simpa using (congrArg (· (Sum.inl i.castSucc)) heq).symm)]
    have hinner : ∀ s ∈ Finset.range (min j k + 1),
        ∑ t ∈ ((Finset.univ : Finset (Fin n)).finsuppAntidiag s).image (diagMonom n j k s),
          P.coeff t * ((2 * Real.pi ^ (n + 1) * ((∏ i : Fin n, ((t (Sum.inl i.castSucc))! : ℝ)) *
            ((t (Sum.inl (Fin.last n)) + b)! : ℝ)) / ((n + j + k + d)! : ℝ) : ℝ) : ℂ) =
        ((2 * Real.pi ^ (n + 1) / ((n + j + k + d)! : ℝ) : ℝ) : ℂ) *
          (Complex.ofReal ((j + k + d - s)! : ℝ) * biharmonicDiagSum n j k s P) := by
      intro s hs; have hsj : s ≤ j :=
        le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) (Nat.min_le_left _ _)
      rw [Finset.sum_image (fun α₁ _ α₂ _ h ↦ Finsupp.ext fun i ↦ by
          simpa using congrArg (· (Sum.inl i.castSucc)) h),
        biharmonicDiagSum_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [diagMonom_inl_castSucc, diagMonom_inl_last,
        show j - s + b = j + k + d - s by omega]; push_cast; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, show ∑ s ∈ Finset.range (min j k + 1),
        Complex.ofReal ((j + k + d - s)! : ℝ) * biharmonicDiagSum n j k s P =
      (∑ s ∈ Finset.range (min j k + 1), (-1 : ℂ) ^ s *
        (((j ! : ℂ) * (k ! : ℂ) * ((j + k + d - s)! : ℂ)) /
          ((s ! : ℂ) * ((j - s)! : ℂ) * ((k - s)! : ℂ)))) *
        complexSphereEval (n + 1) P (northPole n) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [biharmonicDiagSum_eq hP (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; push_cast; ring,
      Complex.sum_alternating_factorial_chuVandermonde j k d, ← ha, ← hb]; push_cast; ring
  · let Q : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ :=
      X (Sum.inl (Fin.last n)) ^ a * X (Sum.inr (Fin.last n)) ^ b
    have hQbi : Q ∈ bihomogeneousSubmodule (n + 1) a b := mem_bihomogeneousSubmodule_iff.mpr <| by
      simpa [Q] using (isBihomogeneous_pow (isBihomogeneous_X_inl (Fin.last n)) a).mul
        (isBihomogeneous_pow (isBihomogeneous_X_inr (Fin.last n)) b)
    let L : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun R ↦ ∫ ζ' : CSp (n + 1), complexSphereEval (n + 1) R ζ' *
          star (complexSphereEval (n + 1) P ζ') ∂CVol (n + 1)
        map_add' := fun R₁ R₂ ↦ by
          simp only [map_add, ContinuousMap.add_apply, add_mul]
          exact integral_add (integrable_sphere_continuous (by fun_prop))
            (integrable_sphere_continuous (by fun_prop))
        map_smul' := fun c R ↦ by simp [ContinuousMap.smul_apply, mul_assoc, integral_const_mul] }
    have hle : bihomogeneousSubmodule (n + 1) a b ≤ LinearMap.ker L := by
      rw [bihomogeneousSubmodule_eq_biSup_biharmonicSubmodule]
      refine iSup₂_le fun t ht ↦ Submodule.map_le_iff_le_comap.mpr fun H hH ↦ ?_
      rw [Submodule.mem_comap, LinearMap.mem_ker]
      have hne : (a - t, b - t) ≠ (j, k) := fun heq ↦ hcond ⟨by
        have := congrArg Prod.fst heq; have := le_trans ht (Nat.min_le_left a b); omega, by
        have := congrArg Prod.snd heq; have := le_trans ht (Nat.min_le_right a b); omega, by
        have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; omega⟩
      have hconj := congrArg (starRingEnd ℂ)
        (integral_star_complexSphereEval_mul_toSphere_eq_zero_of_ne hH hP hne)
      rw [← integral_conj, map_zero] at hconj
      exact (integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp [LinearMap.mulLeft_apply, mul_comm])).trans hconj
    have hconj := congrArg (starRingEnd ℂ) (LinearMap.mem_ker.mp (hle hQbi))
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hconj
    rw [← integral_conj, map_zero] at hconj
    exact (integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp [Q, complexSphereEval_apply, map_mul, map_pow])).trans hconj

end NorthPolePairing

/-! ### Section 3: Spherical Riesz kernel, regularized integral, and unitary invariance -/

section RegularizedAndUnitary

/-- Normalization constant `c_{n,γ} = 2 π^{n+1} Γ(γ) / Γ((n + 1 - γ) / 2)^2` on `S^{2n+1}`. -/
def sphericalRieszConst (n : ℕ) (γ : ℝ) : ℝ :=
  2 * Real.pi ^ (n + 1) * Real.Gamma γ / Real.Gamma (((n + 1 : ℝ) - γ) / 2) ^ 2

theorem sphericalRieszConst_def (n : ℕ) (γ : ℝ) :
    sphericalRieszConst n γ =
      2 * Real.pi ^ (n + 1) * Real.Gamma γ / Real.Gamma (((n + 1 : ℝ) - γ) / 2) ^ 2 := rfl

/-- Positivity of `sphericalRieszConst n γ` for `0 < γ < n + 1`. -/
theorem sphericalRieszConst_pos {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < (n + 1 : ℝ)) :
    0 < sphericalRieszConst n γ := by
  rw [sphericalRieszConst_def]; exact div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos hγ0))
    (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)))

/-- Nonvanishing of `sphericalRieszConst n γ` for `0 < γ < n + 1`. -/
theorem sphericalRieszConst_ne_zero {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < (n + 1 : ℝ)) :
    sphericalRieszConst n γ ≠ 0 := (sphericalRieszConst_pos hγ0 hγ1).ne'

/-- Complex spherical Riesz kernel `K_γ(ζ, ζ') = ‖1 - ⟪ζ, ζ'⟫‖ ^ (γ - (n + 1))` on `S^{2n+1}`. -/
def sphericalRieszKernel (n : ℕ) (γ : ℝ)
    (ζ ζ' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : ℝ :=
  ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖ ^ (γ - (n + 1 : ℝ))

theorem sphericalRieszKernel_def (n : ℕ) (γ : ℝ)
    (ζ ζ' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphericalRieszKernel n γ ζ ζ' = ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖ ^ (γ - (n + 1 : ℝ)) := rfl

/-- Nonnegativity of `sphericalRieszKernel`. -/
theorem sphericalRieszKernel_nonneg (n : ℕ) (γ : ℝ)
    (ζ ζ' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : 0 ≤ sphericalRieszKernel n γ ζ ζ' :=
  Real.rpow_nonneg (norm_nonneg _) _

/-- Symmetry `K_γ(ζ, ζ') = K_γ(ζ', ζ)` of the spherical Riesz kernel. -/
theorem sphericalRieszKernel_symm (n : ℕ) (γ : ℝ)
    (ζ ζ' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphericalRieszKernel n γ ζ ζ' = sphericalRieszKernel n γ ζ' ζ := by
  rw [sphericalRieszKernel_def, sphericalRieszKernel_def, ← inner_conj_symm ζ'.1 ζ.1,
    show (1 : ℂ) - (starRingEnd ℂ) (inner ℂ ζ.1 ζ'.1) =
      (starRingEnd ℂ) ((1 : ℂ) - inner ℂ ζ.1 ζ'.1) by simp, Complex.norm_conj]

private lemma bounded_complexSphereEval {m : ℕ} (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    ∃ M : ℝ, ∀ ζ' : CSp m, ‖complexSphereEval m P ζ'‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_iff_isClosed_bounded.mp
    (isCompact_univ.image (complexSphereEval m P).continuous) |>.2.subset_closedBall (0 : ℂ)
  exact ⟨M, fun ζ' ↦ by simpa [mem_closedBall_zero_iff] using hM (Set.mem_image_of_mem _ trivial)⟩

/-- **Regularized spherical Riesz kernel integral at the north pole** (`0 ≤ r < 1`). -/
theorem integral_regularizedSphericalRiesz_biharmonic {n j k : ℕ} {γ r : ℝ}
    (hγ1 : γ < (n + 1 : ℝ)) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ} (hP : P ∈ biharmonicSubmodule (n + 1) j k) :
    ∫ ζ' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      ((‖(1 : ℂ) - (r : ℂ) * inner ℂ (northPole n).1 ζ'.1‖ ^ (γ - (n + 1 : ℝ)) : ℝ) : ℂ) *
        complexSphereEval (n + 1) P ζ'
      ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      ((2 * Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℝ) - γ) / 2) ^ 2 *
        ∑' d : ℕ, (Real.Gamma (((n + 1 : ℝ) - γ) / 2 + j + d) *
          Real.Gamma (((n + 1 : ℝ) - γ) / 2 + k + d)) /
          ((d ! : ℝ) * Real.Gamma ((n + 1 : ℝ) + j + k + d)) * r ^ (j + k + 2 * d) : ℝ) : ℂ) *
        complexSphereEval (n + 1) P (northPole n) := by
  set α : ℝ := ((n + 1 : ℝ) - γ) / 2; have hα : 0 < α := by dsimp [α]; linarith
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let c : ℕ → ℝ := fun m ↦ Real.Gamma (α + m) / (Real.Gamma α * (m ! : ℝ))
  have hc_nn (m : ℕ) : 0 ≤ c m := div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
    (mul_nonneg hGα.le (Nat.cast_nonneg _))
  let F : ℕ × ℕ → CSp (n + 1) → ℂ := fun ab ζ' ↦ ((c ab.1 * c ab.2 * r ^ (ab.1 + ab.2) : ℝ) : ℂ) *
    (star (ζ'.1 (Fin.last n)) ^ ab.1 * (ζ'.1 (Fin.last n)) ^ ab.2 * complexSphereEval (n + 1) P ζ')
  have hsum_real : Summable (fun m : ℕ ↦ c m * r ^ m) := (Real.hasSum_negBinom hα hr0 hr1).summable
  have hsum_pt (ζ' : CSp (n + 1)) :
      ((‖(1 : ℂ) - (r : ℂ) * inner ℂ (northPole n).1 ζ'.1‖ ^ (γ - (n + 1 : ℝ)) : ℝ) : ℂ) *
        complexSphereEval (n + 1) P ζ' = ∑' ab : ℕ × ℕ, F ab ζ' := by
    set w : ℂ := ζ'.1 (Fin.last n)
    have hrw : ‖(r : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (norm_last_le_one ζ')).trans_lt hr1
    have hrsw : ‖(r : ℂ) * star w‖ < 1 := by simpa [norm_star] using hrw
    have hfac := Complex.norm_one_sub_rpow_neg_two_mul (a := α) hrw
    rw [show -2 * α = γ - (n + 1 : ℝ) by dsimp [α]; ring,
      star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at hfac
    have hbd_factor (z : ℂ) (hz : ‖z‖ ≤ 1) :
        Summable (fun m : ℕ ↦ ‖((c m : ℂ) * ((r : ℂ) * z) ^ m)‖) :=
      hsum_real.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn m),
          Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg hr0 m) (pow_le_one₀ (norm_nonneg _) hz)) (hc_nn m)
    have hprod := tsum_mul_tsum_of_summable_norm
      (hbd_factor (star w) (by simpa [norm_star] using norm_last_le_one ζ'))
      (hbd_factor w (norm_last_le_one ζ'))
    rw [(Complex.hasSum_negBinom hα hrsw).tsum_eq, (Complex.hasSum_negBinom hα hrw).tsum_eq,
      mul_comm] at hprod
    rw [inner_northPole_left, hfac, hprod, ← tsum_mul_right]; refine tsum_congr fun ⟨a, b⟩ ↦ ?_
    dsimp only [F]; push_cast; rw [mul_pow, mul_pow, pow_add]; ring
  simp_rw [hsum_pt]; obtain ⟨M, hM⟩ := bounded_complexSphereEval P; let μ := CVol (n + 1)
  have hF_int (ab : ℕ × ℕ) : Integrable (F ab) μ := integrable_sphere_continuous (by fun_prop)
  have hF_sum : Summable fun ab : ℕ × ℕ ↦ ∫ ζ', ‖F ab ζ'‖ ∂μ := by
    refine ((hsum_real.mul_of_nonneg hsum_real (fun m ↦ mul_nonneg (hc_nn m) (pow_nonneg hr0 m))
      (fun m ↦ mul_nonneg (hc_nn m) (pow_nonneg hr0 m))).mul_right
      (M * μ.real univ)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun ab ↦ ?_
    have hbd (ζ' : CSp (n + 1)) : ‖F ab ζ'‖ ≤ (c ab.1 * r ^ ab.1) * (c ab.2 * r ^ ab.2) * M := by
      dsimp only [F]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hc_nn _) (hc_nn _)) (pow_nonneg hr0 _)),
        norm_mul, norm_mul, norm_pow, norm_pow, norm_star, pow_add]
      have h1 : ‖ζ'.1 (Fin.last n)‖ ^ ab.1 * ‖ζ'.1 (Fin.last n)‖ ^ ab.2 ≤ 1 := by
        simpa using mul_le_mul (pow_le_one₀ (norm_nonneg _) (norm_last_le_one ζ'))
          (pow_le_one₀ (norm_nonneg _) (norm_last_le_one ζ')) (pow_nonneg (norm_nonneg _) _)
          zero_le_one
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul h1 (hM ζ') (norm_nonneg _) zero_le_one)
        (mul_nonneg (mul_nonneg (hc_nn ab.1) (hc_nn ab.2))
          (mul_nonneg (pow_nonneg hr0 ab.1) (pow_nonneg hr0 ab.2)))]
    exact (integral_mono (hF_int ab).norm (integrable_const _) hbd).trans_eq
      (by rw [integral_const, smul_eq_mul]; ring)
  rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq]
  let g : ℕ × ℕ → ℂ := fun ab ↦ if j ≤ ab.1 ∧ k ≤ ab.2 ∧ ab.1 - j = ab.2 - k then
    ((2 * Real.pi ^ (n + 1) / Real.Gamma α ^ 2 *
      ((Real.Gamma (α + j + ((ab.1 - j : ℕ) : ℝ)) * Real.Gamma (α + k + ((ab.1 - j : ℕ) : ℝ))) /
        (((ab.1 - j)! : ℝ) * Real.Gamma ((n + 1 : ℝ) + j + k + ((ab.1 - j : ℕ) : ℝ))) *
        r ^ (j + k + 2 * (ab.1 - j))) : ℝ) : ℂ) * complexSphereEval (n + 1) P (northPole n) else 0
  have heval (ab : ℕ × ℕ) : ∫ ζ', F ab ζ' ∂μ = g ab := by
    dsimp only [F, g]
    rw [integral_const_mul, integral_star_last_pow_mul_complexSphereEval_toSphere hP ab.1 ab.2]
    split_ifs with hcond
    · rcases hcond with ⟨hja, hkb, hdiff⟩; set d : ℕ := ab.1 - j
      rw [← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]; congr 1; dsimp only [c]
      rw [show ((n + j + k + d)! : ℝ) = Real.Gamma ((n + 1 : ℝ) + j + k + d) by
          rw [← Real.Gamma_nat_eq_factorial]; congr 1; push_cast; ring,
        show ab.1 = j + d by omega, show ab.2 = k + d by omega,
        show (j + d) + (k + d) = j + k + 2 * d by omega,
        show α + ((j + d : ℕ) : ℝ) = α + j + d by push_cast; ring,
        show α + ((k + d : ℕ) : ℝ) = α + k + d by push_cast; ring]
      field_simp [hGα.ne', Nat.cast_ne_zero.mpr (j + d).factorial_ne_zero,
        Nat.cast_ne_zero.mpr (k + d).factorial_ne_zero, Nat.cast_ne_zero.mpr d.factorial_ne_zero,
        (Real.Gamma_pos_of_pos (by positivity : 0 < (n + 1 : ℝ) + j + k + d)).ne']
    · simp
  simp_rw [heval]
  have hinj : Function.Injective (fun d : ℕ ↦ (j + d, k + d)) := fun _ _ h ↦
    Nat.add_left_cancel (congrArg Prod.fst h)
  have hsupp : Function.support g ⊆ Set.range (fun d : ℕ ↦ (j + d, k + d)) := by
    rintro ⟨a, b⟩ hab
    have hc : j ≤ a ∧ k ≤ b ∧ a - j = b - k := by by_contra hnot; exact hab (by simp [g, hnot])
    exact ⟨a - j, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  rw [← hinj.tsum_eq hsupp]
  simp_rw [show ∀ d : ℕ, g (j + d, k + d) = (((2 * Real.pi ^ (n + 1) / Real.Gamma α ^ 2 : ℝ) : ℂ) *
      complexSphereEval (n + 1) P (northPole n)) * (((Real.Gamma (α + j + d) *
        Real.Gamma (α + k + d)) / ((d ! : ℝ) * Real.Gamma ((n + 1 : ℝ) + j + k + d)) *
        r ^ (j + k + 2 * d) : ℝ) : ℂ) from fun d ↦ by
      simp only [g, Nat.le_add_right, Nat.add_sub_cancel_left, and_self, ↓reduceIte]
      push_cast; ring, tsum_mul_left, ← Complex.ofReal_tsum]; push_cast; ring

/-- Polynomial pullback `P ↦ P ∘ U` along a complex linear isometry equivalence `U` of `ℂᵐ`. -/
def unitaryCompPoly {m : ℕ} (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    MvPolynomial (Fin m ⊕ Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  aeval (Sum.elim (fun r ↦ ∑ s : Fin m, C ((U (EuclideanSpace.single s 1)) r) * X (Sum.inl s))
    (fun r ↦ ∑ s : Fin m, C (star ((U (EuclideanSpace.single s 1)) r)) * X (Sum.inr s)))

@[simp] theorem evalComplexConj_unitaryCompPoly {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    (z : EuclideanSpace ℂ (Fin m)) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    evalComplexConj z (unitaryCompPoly U P) = evalComplexConj (U z) P := by
  have hlin (r : Fin m) : ∑ s : Fin m, (U (EuclideanSpace.single s 1)) r * z s = (U z) r := by
    have hz : z = ∑ s : Fin m, z s • EuclideanSpace.single s 1 := by
      ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [EuclideanSpace.single]
    conv_rhs => rw [hz, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  induction P using MvPolynomial.induction_on with
  | C c => simp [unitaryCompPoly]
  | add A B hA hB => simp [hA, hB]
  | mul_X A u hA =>
    rw [map_mul, map_mul, hA, map_mul]; congr 1; rcases u with r | r
    · simp [unitaryCompPoly, hlin r]
    · simp only [unitaryCompPoly, aeval_X, Sum.elim_inr, map_sum, map_mul, algHom_C,
        Algebra.algebraMap_self, RingHom.id_apply, evalComplexConj_X_inr]
      rw [← hlin r, star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul']

/-- Unitary coordinate changes preserve `biharmonicSubmodule m j k`. -/
theorem unitaryCompPoly_mem_biharmonicSubmodule {m j k : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} (hP : P ∈ biharmonicSubmodule m j k) :
    unitaryCompPoly U P ∈ biharmonicSubmodule m j k := by
  let e (s : Fin m) : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single s 1
  rw [mem_biharmonicSubmodule_iff] at hP ⊢; refine ⟨?_, ?_⟩
  · rw [P.as_sum, map_sum, ← mem_bihomogeneousSubmodule_iff]
    refine Submodule.sum_mem _ fun t ht ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
    obtain ⟨hj, hk⟩ := hP.1 t ht
    rw [unitaryCompPoly, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fintype.prod_sum_type, algebraMap_eq]
    have hl := isBihomogeneous_finsetProd (a := 1) (b := 0) Finset.univ (fun r ↦ t (Sum.inl r))
      (fun r ↦ ∑ s : Fin m, C ((U (e s)) r) * X (Sum.inl s)) fun r _ ↦
      mem_bihomogeneousSubmodule_iff.mp <| Submodule.sum_mem _ fun s _ ↦
        mem_bihomogeneousSubmodule_iff.mpr <| by
          simpa using (isBihomogeneous_C m _).mul (isBihomogeneous_X_inl s)
    have hr := isBihomogeneous_finsetProd (a := 0) (b := 1) Finset.univ (fun r ↦ t (Sum.inr r))
      (fun r ↦ ∑ s : Fin m, C (star ((U (e s)) r)) * X (Sum.inr s)) fun r _ ↦
      mem_bihomogeneousSubmodule_iff.mp <| Submodule.sum_mem _ fun s _ ↦
        mem_bihomogeneousSubmodule_iff.mpr <| by
          simpa using (isBihomogeneous_C m _).mul (isBihomogeneous_X_inr s)
    rw [one_mul, zero_mul, show ∑ r : Fin m, t (Sum.inl r) = j from hj] at hl
    rw [zero_mul, one_mul, show ∑ r : Fin m, t (Sum.inr r) = k from hk] at hr
    simpa [Sum.elim_inl, Sum.elim_inr, e] using (isBihomogeneous_C m (P.coeff t)).mul (hl.mul hr)
  · have hchain (u : Fin m ⊕ Fin m) (Q : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
        pderiv u (unitaryCompPoly U Q) = ∑ v : Fin m ⊕ Fin m,
          pderiv u (unitaryCompPoly U (X v)) * unitaryCompPoly U (pderiv v Q) := by
      induction Q using MvPolynomial.induction_on with
      | C c => simp [unitaryCompPoly]
      | add A B hA hB => simp [hA, hB, mul_add, Finset.sum_add_distrib]
      | mul_X A v hA =>
        simp only [map_mul, pderiv_mul, hA, map_add, mul_add, Finset.sum_add_distrib,
          Finset.sum_mul]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) ?_
        rw [Finset.sum_eq_single v (fun w _ hne ↦ by
            rw [pderiv_X_of_ne (Ne.symm hne), map_zero, mul_zero, mul_zero]) (by simp),
          pderiv_X_self, map_one, mul_one, mul_comm]
    have hp_inl (s : Fin m) (Q : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
        pderiv (Sum.inl s) (unitaryCompPoly U Q) =
          ∑ r : Fin m, C ((U (e s)) r) * unitaryCompPoly U (pderiv (Sum.inl r) Q) := by
      rw [hchain, Fintype.sum_sum_type]
      simp [show ∀ r : Fin m, pderiv (Sum.inl s) (unitaryCompPoly U (X (Sum.inl r))) =
          C ((U (e s)) r) from fun r ↦ by
            simp only [unitaryCompPoly, aeval_X, Sum.elim_inl, map_sum, pderiv_C_mul, pderiv_X, e]
            rw [Finset.sum_eq_single s (fun s' _ hne ↦ by simp [hne]) (by simp)]; simp,
        show ∀ r : Fin m, pderiv (Sum.inl s) (unitaryCompPoly U (X (Sum.inr r))) = 0
          from fun _ ↦ by simp [unitaryCompPoly, pderiv_X]]
    have hp_inr (s : Fin m) (Q : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
        pderiv (Sum.inr s) (unitaryCompPoly U Q) =
          ∑ r : Fin m, C (star ((U (e s)) r)) * unitaryCompPoly U (pderiv (Sum.inr r) Q) := by
      rw [hchain, Fintype.sum_sum_type]
      simp [show ∀ r : Fin m, pderiv (Sum.inr s) (unitaryCompPoly U (X (Sum.inr r))) =
          C (star ((U (e s)) r)) from fun r ↦ by
            simp only [unitaryCompPoly, aeval_X, Sum.elim_inr, map_sum, pderiv_C_mul, pderiv_X, e]
            rw [Finset.sum_eq_single s (fun s' _ hne ↦ by simp [hne]) (by simp)]; simp,
        show ∀ r : Fin m, pderiv (Sum.inr s) (unitaryCompPoly U (X (Sum.inl r))) = 0
          from fun _ ↦ by simp [unitaryCompPoly, pderiv_X]]
    have horth (r r' : Fin m) :
        ∑ s : Fin m, (U (e s)) r * star ((U (e s)) r') = if r = r' then 1 else 0 := by
      have hin (a : Fin m) (x : EuclideanSpace ℂ (Fin m)) : inner ℂ (e a) x = x a := by
        rw [PiLp.inner_apply, Finset.sum_eq_single a
          (fun i _ hne ↦ by simp [e, EuclideanSpace.single, hne]) (by simp)]
        simp [e, EuclideanSpace.single]
      have hentry (a s : Fin m) : (U (e s)) a = star ((U.symm (e a)) s) := by
        have him := U.inner_map_map (U.symm (e a)) (e s)
        rw [U.apply_symm_apply, hin, ← inner_conj_symm, hin] at him; exact him
      simp_rw [hentry, star_star]
      rw [show ∑ s : Fin m, star ((U.symm (e r)) s) * (U.symm (e r')) s =
          inner ℂ (U.symm (e r)) (U.symm (e r')) by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm],
        U.symm.inner_map_map, hin]
      by_cases hrr' : r = r' <;> simp [e, EuclideanSpace.single, hrr']
    have hlap : complexLaplacian m (unitaryCompPoly U P) =
        unitaryCompPoly U (complexLaplacian m P) := by
      rw [complexLaplacian_apply]; simp_rw [hp_inr, map_sum, pderiv_C_mul, hp_inl, Finset.mul_sum]
      calc ∑ s : Fin m, ∑ r' : Fin m, ∑ r : Fin m, C (star ((U (e s)) r')) *
              (C ((U (e s)) r) * unitaryCompPoly U (pderiv (Sum.inl r) (pderiv (Sum.inr r') P)))
          = ∑ r' : Fin m, ∑ r : Fin m, (∑ s : Fin m, C ((U (e s)) r * star ((U (e s)) r'))) *
              unitaryCompPoly U (pderiv (Sum.inl r) (pderiv (Sum.inr r') P)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
        _ = ∑ r' : Fin m, unitaryCompPoly U (pderiv (Sum.inl r') (pderiv (Sum.inr r') P)) := by
            refine Finset.sum_congr rfl fun r' _ ↦ ?_; simp_rw [← map_sum, horth]
            rw [Finset.sum_eq_single r' (fun r _ hne ↦ by simp [hne]) (by simp)]; simp
        _ = unitaryCompPoly U (complexLaplacian m P) := by rw [complexLaplacian_apply, map_sum]
    rw [hlap, hP.2, map_zero]

private def unitaryToRealLie {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) :=
  { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }

private def unitarySphereHomeomorph {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) : CSp m ≃ₜ CSp m :=
  (unitaryToRealLie U).unitSphereIsometryEquiv.toHomeomorph

private lemma coe_unitarySphereHomeomorph {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) (ζ : CSp m) :
    (unitarySphereHomeomorph U ζ : EuclideanSpace ℂ (Fin m)) = U ζ.1 :=
  (unitaryToRealLie U).coe_unitSphereIsometryEquiv_apply ζ

private lemma measurePreserving_unitarySphereHomeomorph {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    MeasurePreserving (unitarySphereHomeomorph U) (CVol m) (CVol m) := by
  let UR := unitaryToRealLie U; refine ⟨(unitarySphereHomeomorph U).continuous.measurable, ?_⟩
  have hfn : ⇑(unitarySphereHomeomorph U) = Subtype.map UR (fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm] at hx ⊢; rw [UR.norm_map, hx]) := by
    ext ζ r; simp [unitarySphereHomeomorph, UR]
  rw [hfn, UR.map_toSphere, UR.measurePreserving.map_eq]

private lemma exists_unitary_northPole (n : ℕ) (ζ : CSp (n + 1)) :
    ∃ U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)),
      U (northPole n).1 = ζ.1 := by
  have horth : Orthonormal ℂ (({Fin.last n} : Set (Fin (n + 1))).domRestrict (fun _ ↦ ζ.1)) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [show (⟨i, hi⟩ : ({Fin.last n} : Set (Fin (n + 1)))) = ⟨j, hj⟩ from
      Subtype.ext ((Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm)]
    simp [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere ζ]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  refine ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).equiv b (Equiv.refl (Fin (n + 1))), ?_⟩
  rw [show (northPole n).1 = EuclideanSpace.basisFun (Fin (n + 1)) ℂ (Fin.last n) by
    ext r; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single],
    OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb (Fin.last n) rfl]

end RegularizedAndUnitary

/-! ### Section 4: Integrability, Branson–Fontana–Morpurgo eigenvalues, and witnesses -/

section MainTheorem

private def radialSeq (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 2)

private lemma radialSeq_nonneg (m : ℕ) : 0 ≤ radialSeq m := by
  dsimp [radialSeq]; rw [sub_nonneg, div_le_one (by positivity)]; linarith

private lemma radialSeq_lt_one (m : ℕ) : radialSeq m < 1 := by
  dsimp [radialSeq]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 2)]

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) :=
  show Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) from by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))

private lemma toSphere_singleton_eq_zero {n : ℕ} (x : CSp (n + 1)) : (CVol (n + 1)) {x} = 0 := by
  rw [Measure.toSphere_apply' _ (measurableSet_singleton x)]
  let S := Submodule.span ℝ ({x.1} : Set (EuclideanSpace ℂ (Fin (n + 1))))
  have hne_top : S ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg (fun M : Submodule ℝ (EuclideanSpace ℂ (Fin (n + 1))) ↦
      Module.finrank ℝ M) htop
    have hle : Module.finrank ℝ S ≤ 1 := finrank_span_le_card _ |>.trans (by simp)
    rw [finrank_top, (complexToRealEuclidean (n + 1)).toLinearEquiv.finrank_eq,
      finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at hfr; omega
  have hsub : Ioo (0 : ℝ) 1 • ((Subtype.val : CSp (n + 1) → _) '' {x}) ⊆ (S : Set _) := by
    rintro _ ⟨r, _, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hy]; exact Submodule.smul_mem S r (Submodule.subset_span rfl)
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume S hne_top), mul_zero]

private lemma inner_northPole_ne_one_of_ne {n : ℕ} {ζ' : CSp (n + 1)} (hne : ζ' ≠ northPole n) :
    inner ℂ (northPole n).1 ζ'.1 ≠ (1 : ℂ) := by
  intro heq; apply hne; ext r; rw [inner_northPole_left] at heq
  have hnorm_sq : ∑ i : Fin (n + 1), ‖ζ'.1 i‖ ^ 2 = 1 := by
    have h1 := norm_eq_of_mem_sphere ζ'
    rwa [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at h1
  rw [Fin.sum_univ_castSucc, heq, norm_one, one_pow] at hnorm_sq
  have hrest : ∑ i : Fin n, ‖ζ'.1 i.castSucc‖ ^ 2 = 0 := by linarith
  refine Fin.lastCases (by simpa [EuclideanSpace.single] using heq) (fun i ↦ ?_) r
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrest i (Finset.mem_univ i)
  simpa [EuclideanSpace.single, Fin.castSucc_ne_last] using norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

private lemma tendsto_regularizedKernel_of_ne {n : ℕ} {γ : ℝ} {ζ' : CSp (n + 1)}
    (hne : ζ' ≠ northPole n) :
    Tendsto (fun m ↦ ‖(1 : ℂ) - (radialSeq m : ℂ) * inner ℂ (northPole n).1 ζ'.1‖ ^
      (γ - (n + 1 : ℝ))) atTop (𝓝 (sphericalRieszKernel n γ (northPole n) ζ')) := by
  have hc : Tendsto (fun m ↦ (1 : ℂ) - (radialSeq m : ℂ) * inner ℂ (northPole n).1 ζ'.1)
      atTop (𝓝 ((1 : ℂ) - inner ℂ (northPole n).1 ζ'.1)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
      (((Complex.continuous_ofReal.tendsto 1).comp tendsto_radialSeq).mul_const _)
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (inner_northPole_ne_one_of_ne hne).symm)))).tendsto.comp hc.norm

private lemma one_mem_biharmonicSubmodule (m : ℕ) :
    (1 : MvPolynomial (Fin m ⊕ Fin m) ℂ) ∈ biharmonicSubmodule m 0 0 :=
  have hbi : IsBihomogeneous 0 0 (1 : MvPolynomial (Fin m ⊕ Fin m) ℂ) := by
    simpa using isBihomogeneous_C m (1 : ℂ)
  mem_biharmonicSubmodule_iff.mpr ⟨hbi, hbi.complexLaplacian_eq_zero_of_left_zero⟩

private lemma one_mem_realFoldedBiharmonicSubmodule (m : ℕ) :
    (1 : C(CSp m, ℝ)) ∈ realFoldedBiharmonicSubmodule m ⟨(0, 0), le_rfl⟩ :=
  ⟨1, one_mem_biharmonicSubmodule m, by ext u; simp⟩

private lemma gauss_sum_eq_const_div_eigenvalue {n j k : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < (n + 1 : ℝ)) :
    2 * Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℝ) - γ) / 2) ^ 2 *
        (∑' d : ℕ, (Real.Gamma (((n + 1 : ℝ) - γ) / 2 + j + d) *
          Real.Gamma (((n + 1 : ℝ) - γ) / 2 + k + d)) /
          ((d ! : ℝ) * Real.Gamma ((n + 1 : ℝ) + j + k + d))) =
      sphericalRieszConst n γ /
        Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) j k := by
  set α : ℝ := ((n + 1 : ℝ) - γ) / 2; set β : ℝ := ((n + 1 : ℝ) + γ) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hgauss := Real.tsum_gaussHypergeom_one (a := α + j) (b := α + k)
    (c := (n + 1 : ℝ) + j + k) (by positivity) (by positivity) (by dsimp [α]; linarith)
  rw [show (n + 1 : ℝ) + j + k - (α + j) - (α + k) = γ by dsimp [α]; ring,
    show (n + 1 : ℝ) + j + k - (α + j) = β + k by dsimp [α, β]; ring,
    show (n + 1 : ℝ) + j + k - (α + k) = β + j by dsimp [α, β]; ring] at hgauss
  rw [hgauss, sphericalRieszConst_def, Real.bigradedGammaEigenvalue_def,
    Real.shiftedGammaRatio_def, Real.shiftedGammaRatio_def]
  have hG {x : ℝ} (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  change 2 * Real.pi ^ (n + 1) / Real.Gamma α ^ 2 *
      (Real.Gamma (α + j) * Real.Gamma (α + k) * Real.Gamma γ /
        (Real.Gamma (β + k) * Real.Gamma (β + j))) =
    (2 * Real.pi ^ (n + 1) * Real.Gamma γ / Real.Gamma α ^ 2) /
      ((Real.Gamma (β + j) / Real.Gamma (α + j)) * (Real.Gamma (β + k) / Real.Gamma (α + k)))
  field_simp [hG hα, hG (by positivity : 0 < α + j), hG (by positivity : 0 < α + k),
    hG (by positivity : 0 < β + j), hG (by positivity : 0 < β + k)]

/-- **Integrability of the spherical Riesz kernel**: for `0 < γ < n + 1` and every `ζ ∈ S^{2n+1}`,
`ζ' ↦ sphericalRieszKernel n γ ζ ζ'` is integrable with respect to `volume.toSphere`. -/
theorem integrable_sphericalRieszKernel {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < (n + 1 : ℝ))
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    Integrable (fun ζ' ↦ sphericalRieszKernel n γ ζ ζ')
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := by
  let μ := CVol (n + 1)
  have hint_pole : Integrable (fun ζ' ↦ sphericalRieszKernel n γ (northPole n) ζ') μ := by
    set α : ℝ := ((n + 1 : ℝ) - γ) / 2; have hα : 0 < α := by dsimp [α]; linarith
    set C₀ : ℝ := sphericalRieszConst n γ /
      Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) α 0 0
    let g : ℕ → CSp (n + 1) → ℝ := fun m ζ' ↦
      ‖(1 : ℂ) - (radialSeq m : ℂ) * inner ℂ (northPole n).1 ζ'.1‖ ^ (γ - (n + 1 : ℝ))
    have hg_meas (m : ℕ) : Measurable (fun ζ' ↦ ENNReal.ofReal (g m ζ')) :=
      ENNReal.continuous_ofReal.measurable.comp ((by fun_prop : Continuous fun ζ' : CSp (n + 1) ↦
        ‖(1 : ℂ) - (radialSeq m : ℂ) * inner ℂ (northPole n).1 ζ'.1‖).measurable.pow_const _)
    have hg_le (m : ℕ) : ∫⁻ ζ', ENNReal.ofReal (g m ζ') ∂μ ≤ ENNReal.ofReal C₀ := by
      have hg_int : Integrable (g m) μ := by
        refine integrable_sphere_continuous (Continuous.rpow_const (by fun_prop) fun ζ' ↦ Or.inl ?_)
        have hlt : ‖(radialSeq m : ℂ) * inner ℂ (northPole n).1 ζ'.1‖ < 1 := by
          rw [inner_northPole_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (radialSeq_nonneg m)]
          exact (mul_le_of_le_one_right (radialSeq_nonneg m) (norm_last_le_one ζ')).trans_lt
            (radialSeq_lt_one m)
        have hrev := norm_sub_norm_le (1 : ℂ) ((radialSeq m : ℂ) * inner ℂ (northPole n).1 ζ'.1)
        rw [norm_one] at hrev; linarith
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hreg := integral_regularizedSphericalRiesz_biharmonic hγ1
        (radialSeq_nonneg m) (radialSeq_lt_one m) (one_mem_biharmonicSubmodule (n + 1))
      simp only [map_one, ContinuousMap.one_apply, mul_one, Nat.cast_zero, add_zero, zero_add]
        at hreg
      rw [integral_complex_ofReal] at hreg
      rw [Complex.ofReal_injective hreg, show C₀ = 2 * Real.pi ^ (n + 1) / Real.Gamma α ^ 2 *
          ∑' d : ℕ, (Real.Gamma (α + d) * Real.Gamma (α + d)) /
            ((d ! : ℝ) * Real.Gamma ((n + 1 : ℝ) + d)) by
        simpa using (gauss_sum_eq_const_div_eigenvalue (n := n) (j := 0) (k := 0) hγ0 hγ1).symm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hs1 := Real.summable_gaussHypergeom_one (a := α) (b := α) (c := (n + 1 : ℝ))
        hα hα (by dsimp [α]; linarith)
      have hnn (d : ℕ) : 0 ≤ (Real.Gamma (α + d) * Real.Gamma (α + d)) /
          ((d ! : ℝ) * Real.Gamma ((n + 1 : ℝ) + d)) :=
        div_nonneg (mul_self_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le)
      have hterm_le (d : ℕ) := mul_le_of_le_one_right (hnn d)
        (pow_le_one₀ (radialSeq_nonneg m) (radialSeq_lt_one m).le (n := 2 * d))
      exact (hs1.of_nonneg_of_le (fun d ↦ mul_nonneg (hnn d)
        (pow_nonneg (radialSeq_nonneg m) _)) hterm_le).tsum_le_tsum hterm_le hs1
    have hpt_le (ζ' : CSp (n + 1)) : ENNReal.ofReal (sphericalRieszKernel n γ (northPole n) ζ') ≤
        liminf (fun m ↦ ENNReal.ofReal (g m ζ')) atTop := by
      by_cases heq : ζ' = northPole n
      · subst heq; rw [sphericalRieszKernel_def, inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere]
        simp [Real.zero_rpow (by linarith : γ - (n + 1 : ℝ) ≠ 0)]
      · exact ((ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_regularizedKernel_of_ne heq)).liminf_eq.ge
    have hfatou : ∫⁻ ζ', ENNReal.ofReal (sphericalRieszKernel n γ (northPole n) ζ') ∂μ < ⊤ :=
      (lintegral_mono hpt_le).trans_lt <| (lintegral_liminf_le hg_meas).trans_lt <|
        (liminf_le_of_frequently_le' (Eventually.of_forall hg_le).frequently).trans_lt
          ENNReal.ofReal_lt_top
    have hmeas : Measurable (fun ζ' ↦ sphericalRieszKernel n γ (northPole n) ζ') :=
      ((by fun_prop : Continuous fun ζ' : CSp (n + 1) ↦
        ‖(1 : ℂ) - inner ℂ (northPole n).1 ζ'.1‖).measurable).pow_const _
    exact ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ζ' ↦ sphericalRieszKernel_nonneg n γ (northPole n) ζ')).mpr hfatou⟩
  obtain ⟨U, hU⟩ := exists_unitary_northPole n ζ
  have hcomp : (fun ζ' ↦ sphericalRieszKernel n γ ζ (unitarySphereHomeomorph U ζ')) =
      fun ζ' ↦ sphericalRieszKernel n γ (northPole n) ζ' := by
    ext ζ'; simp only [sphericalRieszKernel_def, coe_unitarySphereHomeomorph, ← hU, U.inner_map_map]
  exact ((measurePreserving_unitarySphereHomeomorph U).integrable_comp_emb
    (unitarySphereHomeomorph U).toMeasurableEquiv.measurableEmbedding).mp
    (by simpa only [Function.comp_def, hcomp] using hint_pole)

/-- **Branson–Fontana–Morpurgo Spherical Riesz Kernel Eigenvalue Theorem** (complex bigraded form):
for `0 < γ < n + 1`, `P ∈ biharmonicSubmodule (n + 1) j k`, and every `ζ ∈ S^{2n+1}`,
`∫ ζ', K_γ(ζ, ζ') * P(ζ') ∂volume.toSphere = (c_{n,γ} / λ_{j,k}) * P(ζ)`. -/
theorem integral_sphericalRieszKernel_biharmonic {n j k : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < (n + 1 : ℝ)) {P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hP : P ∈ biharmonicSubmodule (n + 1) j k) (ζ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∫ ζ' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      ((sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * complexSphereEval (n + 1) P ζ'
      ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      ((sphericalRieszConst n γ / Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2)
        (((n + 1 : ℝ) - γ) / 2) j k : ℝ) : ℂ) * complexSphereEval (n + 1) P ζ := by
  let μ := CVol (n + 1); obtain ⟨U, hU⟩ := exists_unitary_northPole n ζ
  let Q := unitaryCompPoly U P
  have hQ : Q ∈ biharmonicSubmodule (n + 1) j k := unitaryCompPoly_mem_biharmonicSubmodule U hP
  have hred : ∫ ζ', ((sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * complexSphereEval (n + 1) P ζ' ∂μ =
      ∫ ζ', ((sphericalRieszKernel n γ (northPole n) ζ' : ℝ) : ℂ) *
        complexSphereEval (n + 1) Q ζ' ∂μ := by
    rw [← (measurePreserving_unitarySphereHomeomorph U).integral_comp
      (unitarySphereHomeomorph U).toMeasurableEquiv.measurableEmbedding
      (fun ζ' ↦ ((sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) * complexSphereEval (n + 1) P ζ')]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp [sphericalRieszKernel_def, coe_unitarySphereHomeomorph, ← hU, U.inner_map_map, Q]
  rw [hred, ← show complexSphereEval (n + 1) Q (northPole n) = complexSphereEval (n + 1) P ζ by
    rw [complexSphereEval_apply, complexSphereEval_apply, evalComplexConj_unitaryCompPoly, hU]]
  obtain ⟨M, hM⟩ := bounded_complexSphereEval Q
  have hae_ne : ∀ᵐ ζ' ∂μ, ζ' ≠ northPole n := by
    rw [ae_iff]; simpa using toSphere_singleton_eq_zero (northPole n)
  let F : ℕ → CSp (n + 1) → ℂ := fun m ζ' ↦
    ((‖(1 : ℂ) - (radialSeq m : ℂ) * inner ℂ (northPole n).1 ζ'.1‖ ^ (γ - (n + 1 : ℝ)) : ℝ) : ℂ) *
      complexSphereEval (n + 1) Q ζ'
  have hLHS : Tendsto (fun m ↦ ∫ ζ', F m ζ' ∂μ) atTop (𝓝 (∫ ζ',
      ((sphericalRieszKernel n γ (northPole n) ζ' : ℝ) : ℂ) *
        complexSphereEval (n + 1) Q ζ' ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ζ' ↦ (2 ^ ((n + 1 : ℝ) - γ) * M) * sphericalRieszKernel n γ (northPole n) ζ')
      (fun m ↦ ((Complex.continuous_ofReal.measurable.comp
        ((by fun_prop : Continuous fun ζ' : CSp (n + 1) ↦
          ‖(1 : ℂ) - (radialSeq m : ℂ) * inner ℂ (northPole n).1 ζ'.1‖).measurable.pow_const _)).mul
        (complexSphereEval (n + 1) Q).continuous.measurable).aestronglyMeasurable)
      ((integrable_sphericalRieszKernel hγ0 hγ1 (northPole n)).const_mul _) ?_ ?_
    · intro m; filter_upwards [hae_ne] with ζ' hne
      have hw : ‖inner ℂ (northPole n).1 ζ'.1‖ ≤ 1 := by
        rw [inner_northPole_left]; exact norm_last_le_one ζ'
      have hpos : 0 < ‖(1 : ℂ) - inner ℂ (northPole n).1 ζ'.1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (inner_northPole_ne_one_of_ne hne).symm)
      have hdom := Complex.norm_one_sub_le_two_mul_norm_one_sub_mul
        (radialSeq_nonneg m) (radialSeq_lt_one m).le hw
      have hrpow :
          ‖(1 : ℂ) - (radialSeq m : ℂ) * inner ℂ (northPole n).1 ζ'.1‖ ^ (γ - (n + 1 : ℝ)) ≤
            2 ^ ((n + 1 : ℝ) - γ) * sphericalRieszKernel n γ (northPole n) ζ' :=
        (Real.rpow_le_rpow_of_nonpos (div_pos hpos two_pos) (by linarith) (by linarith)).trans_eq
          (by rw [Real.div_rpow hpos.le zero_le_two, sphericalRieszKernel_def, div_eq_mul_inv,
                ← Real.rpow_neg zero_le_two, show -(γ - (n + 1 : ℝ)) = (n + 1 : ℝ) - γ by ring,
                mul_comm])
      dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _)]
      have hbd_nn : 0 ≤ 2 ^ ((n + 1 : ℝ) - γ) * sphericalRieszKernel n γ (northPole n) ζ' :=
        mul_nonneg (Real.rpow_nonneg zero_le_two _) (sphericalRieszKernel_nonneg n γ _ _)
      exact (mul_le_mul hrpow (hM ζ') (norm_nonneg _) hbd_nn).trans_eq (by ring)
    · filter_upwards [hae_ne] with ζ' hne
      exact ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_regularizedKernel_of_ne hne)).mul_const _
  set α : ℝ := ((n + 1 : ℝ) - γ) / 2
  let a : ℕ → ℝ := fun d ↦ (Real.Gamma (α + j + d) * Real.Gamma (α + k + d)) /
    ((d ! : ℝ) * Real.Gamma ((n + 1 : ℝ) + j + k + d))
  have hsum_bd : Summable a := Real.summable_gaussHypergeom_one (a := α + j) (b := α + k)
    (c := (n + 1 : ℝ) + j + k) (by dsimp [α]; positivity) (by dsimp [α]; positivity)
    (by dsimp [α]; linarith)
  have htsum_tend : Tendsto (fun m : ℕ ↦ ∑' d : ℕ, a d * (radialSeq m) ^ (j + k + 2 * d))
      atTop (𝓝 (∑' d : ℕ, a d)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bd (fun d ↦ ?_)
      (Eventually.of_forall fun m d ↦ ?_)
    · simpa using (tendsto_radialSeq.pow (j + k + 2 * d)).const_mul (a d)
    · have hnn : 0 ≤ a d := div_nonneg (mul_nonneg
          (Real.Gamma_pos_of_pos (by dsimp [α]; positivity)).le
          (Real.Gamma_pos_of_pos (by dsimp [α]; positivity)).le)
        (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le)
      rw [Real.norm_of_nonneg (mul_nonneg hnn (pow_nonneg (radialSeq_nonneg m) _))]
      exact mul_le_of_le_one_right hnn (pow_le_one₀ (radialSeq_nonneg m) (radialSeq_lt_one m).le)
  have hRHS : Tendsto (fun m ↦ ∫ ζ', F m ζ' ∂μ) atTop (𝓝 (((sphericalRieszConst n γ /
      Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) α j k : ℝ) : ℂ) *
      complexSphereEval (n + 1) Q (northPole n))) := by
    simp_rw [F, μ, fun m ↦ integral_regularizedSphericalRiesz_biharmonic hγ1
      (radialSeq_nonneg m) (radialSeq_lt_one m) hQ]
    rw [← gauss_sum_eq_const_div_eigenvalue (n := n) (j := j) (k := k) hγ0 hγ1]
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (htsum_tend.const_mul (2 * Real.pi ^ (n + 1) / Real.Gamma α ^ 2))).mul_const _
  exact tendsto_nhds_unique hLHS hRHS

/-- **Branson–Fontana–Morpurgo Spherical Riesz Kernel Eigenvalue Theorem** (real folded form):
for `0 < γ < n + 1`, `f ∈ realFoldedBiharmonicSubmodule (n + 1) p`, and `ζ ∈ S^{2n+1}`,
`∫ ζ', K_γ(ζ, ζ') * f(ζ') ∂volume.toSphere = (c_{n,γ} / λ_p) * f(ζ)`. -/
theorem integral_sphericalRieszKernel_realFolded {n : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < (n + 1 : ℝ)) {p : {q : ℕ × ℕ // q.1 ≤ q.2}}
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, ℝ)}
    (hf : f ∈ realFoldedBiharmonicSubmodule (n + 1) p)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∫ ζ' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, sphericalRieszKernel n γ ζ ζ' * f ζ'
      ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      (sphericalRieszConst n γ / Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2)
        (((n + 1 : ℝ) - γ) / 2) p.1.1 p.1.2) * f ζ := by
  rcases hf with ⟨P, hP, rfl⟩
  have h := congrArg Complex.re (integral_sphericalRieszKernel_biharmonic hγ0 hγ1 hP ζ)
  obtain ⟨M, hM⟩ := bounded_complexSphereEval P
  have hint : Integrable (fun ζ' ↦ ((sphericalRieszKernel n γ ζ ζ' : ℝ) : ℂ) *
      complexSphereEval (n + 1) P ζ') (CVol (n + 1)) :=
    ((integrable_sphericalRieszKernel hγ0 hγ1 ζ).mul_const M).mono'
      (((Complex.continuous_ofReal.measurable.comp ((by fun_prop : Continuous fun ζ' : CSp (n + 1) ↦
        ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖).measurable.pow_const _)).mul
        (complexSphereEval (n + 1) P).continuous.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun ζ' ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sphericalRieszKernel_nonneg n γ ζ ζ')]
        exact mul_le_mul_of_nonneg_left (hM ζ') (sphericalRieszKernel_nonneg n γ ζ ζ'))
  have hre := integral_re hint; simp only [RCLike.re_eq_complex_re] at hre
  rw [← hre] at h; simpa [reComplexSphereEval_apply, Complex.mul_re] using h

/-- **Bilinear `L²` Riesz kernel identity on folded real spherical harmonics**: for `0 < γ < n + 1`,
`f : C(S^{2n+1}, ℝ)`, and `g ∈ realFoldedBiharmonicSubmodule (n + 1) p`,
`∫ ζ, ∫ ζ', K_γ(ζ, ζ') * f(ζ) * g(ζ') = (c_{n,γ} / λ_p) * ∫ ζ, f(ζ) * g(ζ)`. -/
theorem integral_integral_sphericalRieszKernel_mul_realFolded {n : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < (n + 1 : ℝ)) {p : {q : ℕ × ℕ // q.1 ≤ q.2}}
    (f : C(sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, ℝ))
    {g : C(sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, ℝ)}
    (hg : g ∈ realFoldedBiharmonicSubmodule (n + 1) p) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      (∫ ζ' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
        sphericalRieszKernel n γ ζ ζ' * f ζ * g ζ'
        ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere)
      ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      (sphericalRieszConst n γ / Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2)
        (((n + 1 : ℝ) - γ) / 2) p.1.1 p.1.2) *
        ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, f ζ * g ζ
          ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := by
  simp_rw [show ∀ ζ : CSp (n + 1), ∫ ζ' : CSp (n + 1), sphericalRieszKernel n γ ζ ζ' * f ζ * g ζ'
      ∂CVol (n + 1) = (sphericalRieszConst n γ / Real.bigradedGammaEigenvalue
        (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) p.1.1 p.1.2) * (f ζ * g ζ) from fun ζ ↦ by
      rw [show (fun ζ' ↦ sphericalRieszKernel n γ ζ ζ' * f ζ * g ζ') =
          fun ζ' ↦ f ζ * (sphericalRieszKernel n γ ζ ζ' * g ζ') by ext ζ'; ring,
        integral_const_mul, integral_sphericalRieszKernel_realFolded hγ0 hγ1 hg ζ]; ring,
    integral_const_mul]

/-! ### Concrete positive witnesses on `S¹ ⊂ ℂ` and `S³ ⊂ ℂ²` -/

/-- Concrete positive witness on `S¹ ⊂ ℂ` (`n = 0`, `γ = 1 / 2`, constant mode `P = 1`). -/
theorem integral_sphericalRieszKernel_one_zero_half (ζ : sphere (0 : EuclideanSpace ℂ (Fin 1)) 1) :
    ∫ ζ' : sphere (0 : EuclideanSpace ℂ (Fin 1)) 1, sphericalRieszKernel 0 (1 / 2) ζ ζ'
      ∂(volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere =
      2 * Real.pi * Real.Gamma (1 / 2) / Real.Gamma (3 / 4) ^ 2 ∧
      0 < 2 * Real.pi * Real.Gamma (1 / 2) / Real.Gamma (3 / 4) ^ 2 := by
  have hval := integral_sphericalRieszKernel_realFolded (n := 0) (γ := 1 / 2)
    (by norm_num) (by norm_num) (one_mem_realFoldedBiharmonicSubmodule 1) ζ
  simp only [ContinuousMap.one_apply, mul_one, Nat.cast_zero, zero_add] at hval
  refine ⟨hval.trans ?_, div_pos (mul_pos (mul_pos two_pos Real.pi_pos)
    (Real.Gamma_pos_of_pos (by norm_num))) (sq_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num)))⟩
  rw [sphericalRieszConst_def, Real.bigradedGammaEigenvalue_def, Real.shiftedGammaRatio_def]
  norm_num; field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne',
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne']

/-- Explicit closed-form witness on `S³ ⊂ ℂ²` (`n = 1`, `γ = 1`, constant mode `P = 1`):
`∫ ζ', ‖1 - ⟪ζ, ζ'⟫‖⁻¹ ∂volume.toSphere = 8 * π`. -/
theorem integral_sphericalRieszKernel_one_one_one (ζ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ∫ ζ' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphericalRieszKernel 1 1 ζ ζ'
      ∂(volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere = 8 * Real.pi := by
  have hval := integral_sphericalRieszKernel_realFolded (n := 1) (γ := 1)
    zero_lt_one (by norm_num) (one_mem_realFoldedBiharmonicSubmodule 2) ζ
  simp only [ContinuousMap.one_apply, mul_one] at hval
  rw [hval, sphericalRieszConst_def, Real.bigradedGammaEigenvalue_def, Real.shiftedGammaRatio_def]
  norm_num [Real.Gamma_one, Real.Gamma_one_half_eq, show Real.Gamma (3 / 2 : ℝ) =
    (1 / 2 : ℝ) * √Real.pi by rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring

end MainTheorem

end MvPolynomial
