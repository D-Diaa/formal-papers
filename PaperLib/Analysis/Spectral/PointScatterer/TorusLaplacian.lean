module

public import PaperLib.Analysis.TorusSobolev.FractionalEmbedding
public import PaperLib.Analysis.TorusSobolev.Operators
public import PaperLib.Analysis.UnboundedOperator.SelfAdjointExtension
public import PaperLib.NumberTheory.SumTwoSquares.RepresentationCount

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.Monomial

/-!
# Positive Torus Laplacian, Point Evaluation, and Punctured 2-Torus Laplacian

Reusable spectral and operator-theoretic infrastructure on `UnitAddTorus (Fin 2)` for the
positive Laplacian $-\Delta$ and its rank-one point restriction at a scatterer site
`x₀ : UnitAddTorus (Fin 2)`:

* The ambient complex Hilbert space `TorusL2 := Lp ℂ 2 volume` with Parseval/Plancherel Fourier
  identities, synthesis `torusL2OfCoeffs`, and Fourier monomials `mFourierMonomialL2`.
* The unperturbed positive torus Laplacian `posLaplacian` on $H^2(\mathbb{T}^2)$ with Fourier
  eigenvalues $|k|^2 = k_0^2 + k_1^2$, shown symmetric, nonnegative, self-adjoint, densely defined,
  closed, and matching `-laplacianL 2 (2 * Real.pi) 0` via `torusComplexL2ToVolCLE 2`.
* Continuous point evaluation `pointEvalCLM x₀ : FracSobolev (Fin 2) 2 →L[ℂ] ℂ` and the punctured
  torus Laplacian `puncturedLaplacian x₀` on $\{u \in H^2(\mathbb{T}^2) \mid u(x_0) = 0\}$,
  shown densely defined, symmetric, and closed.
* The resolvent `posResolvent` of `posLaplacian` and the $L^2$ resolvent kernel / Green's function
  $g_z(x; x_0)$ (`resolventKernel x₀ z hz`) for $z \in \mathbb{C} \setminus \mathcal{N}$,
  proving $g_z \notin H^2(\mathbb{T}^2)$, the adjoint eigenvalue equation
  $(T_{x_0})^\dagger g_z = z g_z$, and $\dim_{\mathbb{C}} \ker((T_{x_0})^\dagger - z I) = 1$,
  yielding deficiency indices `(1, 1)`.

## Main declarations

* `UnitAddTorus.TorusL2`, `UnitAddTorus.modeEnergy`, `UnitAddTorus.mFourierCoeff_zero_torusL2`,
  `UnitAddTorus.mFourierCoeff_add_torusL2`, `UnitAddTorus.mFourierCoeff_smul_torusL2`,
  `UnitAddTorus.mFourierCoeff_sub_torusL2`, `UnitAddTorus.hasSum_inner_torusL2`,
  `UnitAddTorus.hasSum_norm_sq_torusL2`, `UnitAddTorus.torusL2OfCoeffs`,
  `UnitAddTorus.mFourierCoeff_torusL2OfCoeffs`, `UnitAddTorus.mFourierMonomialL2`,
  `UnitAddTorus.mFourierCoeff_mFourierMonomialL2`, `UnitAddTorus.inner_mFourierMonomialL2_right`:
  $L^2(\mathbb{T}^2)$ Fourier calculus and monomial basis.
* `UnitAddTorus.posLaplacianDom`,
  `UnitAddTorus.mem_posLaplacianDom_iff_summable_modeEnergy_sq`,
  `UnitAddTorus.posLaplacian`, `UnitAddTorus.mFourierMonomialL2_mem_posLaplacian_domain`,
  `UnitAddTorus.posLaplacian_mFourierMonomialL2`, `UnitAddTorus.isFormalAdjoint_posLaplacian`,
  `UnitAddTorus.isNonnegative_posLaplacian`, `UnitAddTorus.surjective_posLaplacian_add_one`,
  `UnitAddTorus.isSelfAdjoint_posLaplacian`, `UnitAddTorus.dense_posLaplacian_domain`,
  `UnitAddTorus.isClosed_posLaplacian`,
  `UnitAddTorus.mem_posLaplacian_domain_iff_memTorusSobolev`,
  `UnitAddTorus.posLaplacian_eq_neg_laplacianL`: unperturbed positive torus Laplacian.
* `UnitAddTorus.pointEvalCLM`, `UnitAddTorus.pointEvalCLM_mFourierMonomialL2`,
  `UnitAddTorus.puncturedLaplacianDom`, `UnitAddTorus.puncturedLaplacian`,
  `UnitAddTorus.isFormalAdjoint_puncturedLaplacian`, `UnitAddTorus.isClosed_puncturedLaplacian`,
  `UnitAddTorus.dense_puncturedLaplacian_domain`: point evaluation and punctured Laplacian.
* `UnitAddTorus.resolventKernel`, `UnitAddTorus.mFourierCoeff_resolventKernel`,
  `UnitAddTorus.resolventKernel_ne_zero`,
  `UnitAddTorus.resolventKernel_not_mem_posLaplacian_domain`,
  `UnitAddTorus.posResolvent`, `UnitAddTorus.mFourierCoeff_posResolvent`,
  `UnitAddTorus.posLaplacian_posResolvent_sub`, `UnitAddTorus.conj_not_mem_sumTwoSq`,
  `UnitAddTorus.pointEvalCLM_posResolvent`, `UnitAddTorus.constModeOne`,
  `UnitAddTorus.constModeOne_coe`, `UnitAddTorus.mFourierCoeff_constModeOne`,
  `UnitAddTorus.posLaplacian_constModeOne`, `UnitAddTorus.pointEvalCLM_constModeOne`,
  `UnitAddTorus.sub_pointEval_constModeOne_mem_punctured`: resolvent calculus and rank-one
  boundary shift.
* `UnitAddTorus.resolventKernel_mem_adjoint_domain`,
  `UnitAddTorus.adjoint_puncturedLaplacian_resolventKernel`,
  `UnitAddTorus.eq_smul_resolventKernel_of_adjoint_apply_eq`,
  `UnitAddTorus.resolventKernel_mem_deficiencySubspace`,
  `UnitAddTorus.deficiencySubspace_puncturedLaplacian_eq_span`,
  `UnitAddTorus.finrank_deficiencySubspace_puncturedLaplacian`,
  `UnitAddTorus.I_not_mem_sumTwoSq`, `UnitAddTorus.neg_I_not_mem_sumTwoSq`,
  `UnitAddTorus.hasDeficiencyIndicesOneOne_puncturedLaplacian`: adjoint kernel characterization and
  deficiency indices `(1, 1)`.

## Formalization notes

None.

## References

* S. Albeverio, F. Gesztesy, R. Høegh-Krohn, and H. Holden, *Solvable Models in Quantum Mechanics*,
  2nd ed., AMS Chelsea Publishing (2005).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section X.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open Nat (IsSumTwoSq sumTwoSqSet r2 isSumTwoSq_zero isSumTwoSq_sumTwoSqEnum
  sumTwoSqEnum_surj r2_pos_iff r2_eq_zero_iff r2_zero)
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real

namespace UnitAddTorus

/-! ### 1. Unperturbed Positive Torus Laplacian on `UnitAddTorus (Fin 2)` -/

section PositiveLaplacian

/-- Ambient complex Hilbert space $L^2(\mathbb{T}^2)$ with normalized Haar measure `volume`. -/
abbrev TorusL2 : Type := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

/-- Squared Euclidean wavevector energy $|k|^2 = k_0^2 + k_1^2$ for $k \in \mathbb{Z}^2$. -/
def modeEnergy (k : Fin 2 → ℤ) : ℝ := (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2

/-- Definitional expansion of `modeEnergy`. -/
theorem modeEnergy_def :
    (modeEnergy : (Fin 2 → ℤ) → ℝ) = fun k ↦ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by rfl

/-- Pointwise evaluation formula for `modeEnergy`. -/
@[simp, grind =]
theorem modeEnergy_apply (k : Fin 2 → ℤ) :
    modeEnergy k = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by rfl

/-- At zero wavevector, `modeEnergy 0 = 0`. -/
theorem modeEnergy_zero : modeEnergy (0 : Fin 2 → ℤ) = 0 := by
  simp [modeEnergy_apply]

/-- `modeEnergy` is even in `k`. -/
theorem modeEnergy_neg (k : Fin 2 → ℤ) : modeEnergy (-k) = modeEnergy k := by
  simp [modeEnergy_apply]

/-- Nonnegativity of `modeEnergy`. -/
theorem modeEnergy_nonneg (k : Fin 2 → ℤ) : 0 ≤ modeEnergy k := by
  rw [modeEnergy_apply]; positivity

/-- Relation `1 + modeEnergy k = torusBracketSq k`. -/
theorem one_add_modeEnergy_eq_torusBracketSq (k : Fin 2 → ℤ) :
    1 + modeEnergy k = torusBracketSq k := by
  rw [modeEnergy_apply, torusBracketSq_apply, Fin.sum_univ_two]

/-- Agreement between `modeEnergy` and `periodicFreqSq (2 * Real.pi)`. -/
theorem modeEnergy_eq_periodicFreqSq_two_pi (k : Fin 2 → ℤ) :
    modeEnergy k = periodicFreqSq (2 * Real.pi) k := by
  rw [modeEnergy_apply, periodicFreqSq_def, Fin.sum_univ_two]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- Integer-cast formula for `modeEnergy k`. -/
theorem modeEnergy_eq_natCast (k : Fin 2 → ℤ) :
    modeEnergy k = (((k 0 ^ 2 + k 1 ^ 2).toNat : ℕ) : ℝ) := by
  rw [modeEnergy_apply]
  exact_mod_cast (Int.toNat_of_nonneg (by positivity : 0 ≤ k 0 ^ 2 + k 1 ^ 2)).symm

/-- Every `modeEnergy` integer value `(k 0 ^ 2 + k 1 ^ 2).toNat` is a sum of two squares. -/
theorem isSumTwoSq_modeEnergy_toNat (k : Fin 2 → ℤ) :
    IsSumTwoSq (k 0 ^ 2 + k 1 ^ 2).toNat := by
  refine ⟨(k 0).natAbs, (k 1).natAbs, ?_⟩
  zify
  rw [Int.toNat_of_nonneg (by positivity : 0 ≤ k 0 ^ 2 + k 1 ^ 2), sq_abs, sq_abs]

/-- All Fourier coefficients of `(0 : TorusL2)` vanish. -/
theorem mFourierCoeff_zero_torusL2 (k : Fin 2 → ℤ) :
    mFourierCoeff (0 : TorusL2) k = 0 := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_zero ℂ 2 volume) k,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [Pi.zero_apply, smul_zero, integral_zero]

/-- Additivity of Fourier coefficients on `TorusL2`. -/
theorem mFourierCoeff_add_torusL2 (f g : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_add f g) k]
  exact mFourierCoeff_add ((Lp.memLp f).integrable one_le_two)
    ((Lp.memLp g).integrable one_le_two) k

/-- Complex scalar homogeneity of Fourier coefficients on `TorusL2`. -/
theorem mFourierCoeff_smul_torusL2 (c : ℂ) (f : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (c • f) k = c * mFourierCoeff f k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_smul c f) k, mFourierCoeff_smul, smul_eq_mul]

/-- Subtracting elements of `TorusL2` subtracts their Fourier coefficients. -/
theorem mFourierCoeff_sub_torusL2 (f g : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (f - g) k = mFourierCoeff f k - mFourierCoeff g k := by
  have hneg : mFourierCoeff (-g) k = -mFourierCoeff g k := by
    simpa only [neg_one_smul, neg_one_mul] using mFourierCoeff_smul_torusL2 (-1 : ℂ) g k
  rw [sub_eq_add_neg, mFourierCoeff_add_torusL2, hneg, sub_eq_add_neg]

/-- Parseval's inner-product identity on `TorusL2`. -/
theorem hasSum_inner_torusL2 (f g : TorusL2) :
    HasSum (fun k : Fin 2 → ℤ ↦ starRingEnd ℂ (mFourierCoeff f k) * mFourierCoeff g k)
      ⟪f, g⟫_ℂ := by
  let e := torusComplexL2ToVolCLE 2 zero_lt_one
  have hin : ⟪e.symm f, e.symm g⟫_ℂ = ⟪f, g⟫_ℂ := by
    rw [inner_complex_periodicBoxMeasure_eq zero_lt_one, e.apply_symm_apply, e.apply_symm_apply]
    norm_num
  have h := hasSum_inner_complex_periodicBoxMeasure zero_lt_one (e.symm f) (e.symm g)
  rw [hin] at h
  refine h.congr_fun fun k ↦ ?_
  rw [mFourierCoeff_torusComplexL2ToVolCLE_symm, mFourierCoeff_torusComplexL2ToVolCLE_symm,
    RCLike.inner_apply]
  norm_num; ring

/-- Plancherel's squared-norm identity on `TorusL2`. -/
theorem hasSum_norm_sq_torusL2 (f : TorusL2) :
    HasSum (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  let e := torusComplexL2ToVolCLE 2 zero_lt_one
  have hnorm : ‖e.symm f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_complex_periodicBoxMeasure_eq zero_lt_one, e.apply_symm_apply]; norm_num
  have h := hasSum_norm_sq_complex_periodicBoxMeasure zero_lt_one (e.symm f)
  rw [hnorm] at h
  refine h.congr_fun fun k ↦ ?_
  rw [mFourierCoeff_torusComplexL2ToVolCLE_symm]; norm_num

/-- Synthesize an element of `TorusL2` from square-summable Fourier coefficients. -/
def torusL2OfCoeffs (c : (Fin 2 → ℤ) → ℂ)
    (hsum : Summable fun k : Fin 2 → ℤ ↦ ‖c k‖ ^ 2) : TorusL2 :=
  torusComplexL2ToVolCLE 2 zero_lt_one (ofFourierCoeffsL2 zero_lt_one c hsum)

/-- The `k`-th Fourier coefficient of `torusL2OfCoeffs c hsum` equals `c k`. -/
@[simp]
theorem mFourierCoeff_torusL2OfCoeffs (c : (Fin 2 → ℤ) → ℂ)
    (hsum : Summable fun k : Fin 2 → ℤ ↦ ‖c k‖ ^ 2) (k : Fin 2 → ℤ) :
    mFourierCoeff (torusL2OfCoeffs c hsum) k = c k := by
  dsimp only [torusL2OfCoeffs]
  rw [mFourierCoeff_torusComplexL2ToVolCLE, mFourierCoeff_ofFourierCoeffsL2]

/-- The `k`-th Fourier monomial $e_k(x) = e^{2\pi i k \cdot x}$ as an element of `TorusL2`. -/
def mFourierMonomialL2 (k : Fin 2 → ℤ) : TorusL2 :=
  torusL2OfCoeffs (fun j : Fin 2 → ℤ ↦ if j = k then 1 else 0)
    (summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by simp at hj; simp [hj])

/-- The `j`-th Fourier coefficient of `mFourierMonomialL2 k` is `1` if `j = k` and `0`
otherwise. -/
@[simp]
theorem mFourierCoeff_mFourierMonomialL2 (k j : Fin 2 → ℤ) :
    mFourierCoeff (mFourierMonomialL2 k) j = if j = k then 1 else 0 :=
  mFourierCoeff_torusL2OfCoeffs _ _ j

/-- Taking the inner product with `mFourierMonomialL2 k` on the right extracts the conjugate
Fourier coefficient `starRingEnd ℂ (mFourierCoeff u k)`. -/
theorem inner_mFourierMonomialL2_right (u : TorusL2) (k : Fin 2 → ℤ) :
    ⟪u, mFourierMonomialL2 k⟫_ℂ = starRingEnd ℂ (mFourierCoeff u k) := by
  have h : HasSum (fun j : Fin 2 → ℤ ↦
      starRingEnd ℂ (mFourierCoeff u j) * mFourierCoeff (mFourierMonomialL2 k) j)
      (starRingEnd ℂ (mFourierCoeff u k)) := by
    refine (hasSum_ite_eq k (starRingEnd ℂ (mFourierCoeff u k))).congr_fun fun j ↦ ?_
    rw [mFourierCoeff_mFourierMonomialL2]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  exact (hasSum_inner_torusL2 u (mFourierMonomialL2 k)).unique h

private theorem torusBracketSq_rpow_two (k : Fin 2 → ℤ) :
    torusBracketSq k ^ (2 : ℝ) = torusBracketSq k ^ 2 := by
  exact_mod_cast Real.rpow_natCast (torusBracketSq k) 2

/-- Domain $H^2(\mathbb{T}^2)$ of the unperturbed positive torus Laplacian. -/
@[expose] def posLaplacianDom : Submodule ℂ TorusL2 where
  carrier := {u : TorusL2 | MemFracSobolev 2 u}
  zero_mem' := memFracSobolev_zero 2
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

/-- Definitional carrier characterization of `posLaplacianDom`. -/
theorem posLaplacianDom_def :
    (posLaplacianDom : Set TorusL2) = {u : TorusL2 | MemFracSobolev 2 u} := by rfl

/-- Membership characterization of `posLaplacianDom` as `MemFracSobolev 2`. -/
@[simp, grind =]
theorem mem_posLaplacianDom_iff (u : TorusL2) :
    u ∈ posLaplacianDom ↔ MemFracSobolev 2 u := by rfl

/-- Spectral characterization of `posLaplacianDom` via square-summability of
`modeEnergy k * mFourierCoeff u k`. -/
theorem mem_posLaplacianDom_iff_summable_modeEnergy_sq (u : TorusL2) :
    u ∈ posLaplacianDom ↔
      Summable fun k : Fin 2 → ℤ ↦ ‖(modeEnergy k : ℂ) * mFourierCoeff u k‖ ^ 2 := by
  rw [mem_posLaplacianDom_iff, memFracSobolev_iff]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (modeEnergy_nonneg k), mul_pow,
      torusBracketSq_rpow_two k]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (modeEnergy_nonneg k) ?_ 2) (sq_nonneg _)
    rw [← one_add_modeEnergy_eq_torusBracketSq]; linarith
  · intro h
    have hL2 : Summable fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff u k‖ ^ 2 :=
      (hasSum_norm_sq_torusL2 u).summable
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg 2 k) (sq_nonneg _))
      (fun k ↦ ?_) ((hL2.add h).mul_left 2)
    rw [torusBracketSq_rpow_two k, ← one_add_modeEnergy_eq_torusBracketSq,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (modeEnergy_nonneg k), mul_pow]
    have hle : (1 + modeEnergy k) ^ 2 ≤ 2 * (1 + modeEnergy k ^ 2) := by
      nlinarith [sq_nonneg (1 - modeEnergy k)]
    nlinarith [sq_nonneg ‖mFourierCoeff u k‖]

/-- **Unperturbed positive torus Laplacian** $-\Delta$ on $L^2(\mathbb{T}^2)$ with domain
$H^2(\mathbb{T}^2)$, acting on wavevector $k \in \mathbb{Z}^2$ by $|k|^2 = k_0^2 + k_1^2$. -/
@[expose] def posLaplacian : TorusL2 →ₗ.[ℂ] TorusL2 where
  domain := posLaplacianDom
  toFun :=
    { toFun := fun u ↦ torusL2OfCoeffs (fun k ↦ (modeEnergy k : ℂ) * mFourierCoeff u.1 k)
        ((mem_posLaplacianDom_iff_summable_modeEnergy_sq u.1).mp u.2)
      map_add' := fun u v ↦ eq_of_mFourierCoeff_eq fun k ↦ by
        simp only [mFourierCoeff_torusL2OfCoeffs, Submodule.coe_add, mFourierCoeff_add_torusL2]
        ring
      map_smul' := fun c u ↦ eq_of_mFourierCoeff_eq fun k ↦ by
        simp only [RingHom.id_apply, mFourierCoeff_torusL2OfCoeffs, Submodule.coe_smul,
          mFourierCoeff_smul_torusL2]
        ring }

/-- The domain of `posLaplacian` is `posLaplacianDom`. -/
theorem posLaplacian_domain : posLaplacian.domain = posLaplacianDom := rfl

/-- Fourier coefficient action of `posLaplacian`. -/
@[simp]
theorem mFourierCoeff_posLaplacian (u : posLaplacian.domain) (k : Fin 2 → ℤ) :
    mFourierCoeff (posLaplacian u) k = (modeEnergy k : ℂ) * mFourierCoeff (u : TorusL2) k := by
  dsimp only [posLaplacian, LinearPMap.mk_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact mFourierCoeff_torusL2OfCoeffs _ _ k

/-- Every Fourier monomial `mFourierMonomialL2 k` belongs to `posLaplacian.domain`. -/
theorem mFourierMonomialL2_mem_posLaplacian_domain (k : Fin 2 → ℤ) :
    mFourierMonomialL2 k ∈ posLaplacian.domain := by
  rw [posLaplacian_domain, mem_posLaplacianDom_iff, memFracSobolev_iff]
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  simp at hj; simp [hj]

/-- `mFourierMonomialL2 k` is an eigenfunction of `posLaplacian` with eigenvalue
`modeEnergy k`. -/
theorem posLaplacian_mFourierMonomialL2 (k : Fin 2 → ℤ) :
    posLaplacian ⟨mFourierMonomialL2 k, mFourierMonomialL2_mem_posLaplacian_domain k⟩ =
      (modeEnergy k : ℂ) • mFourierMonomialL2 k := by
  refine eq_of_mFourierCoeff_eq fun j ↦ ?_
  rw [mFourierCoeff_posLaplacian, mFourierCoeff_smul_torusL2, mFourierCoeff_mFourierMonomialL2]
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

/-- `posLaplacian` is formally self-adjoint (symmetric). -/
theorem isFormalAdjoint_posLaplacian : posLaplacian.IsFormalAdjoint posLaplacian := fun u v ↦ by
  have h1 := hasSum_inner_torusL2 (posLaplacian u) (v : TorusL2)
  have h2 := hasSum_inner_torusL2 (u : TorusL2) (posLaplacian v)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [mFourierCoeff_posLaplacian, mFourierCoeff_posLaplacian, map_mul, Complex.conj_ofReal]
  ring

/-- `posLaplacian` is nonnegative: `0 ≤ RCLike.re ⟪u, posLaplacian u⟫_ℂ`. -/
theorem isNonnegative_posLaplacian : posLaplacian.IsNonnegative := fun u ↦ by
  have h := Complex.reCLM.hasSum (hasSum_inner_torusL2 (u : TorusL2) (posLaplacian u))
  have hre : Complex.reCLM ⟪(u : TorusL2), posLaplacian u⟫_ℂ =
      RCLike.re ⟪(u : TorusL2), posLaplacian u⟫_ℂ := rfl
  rw [hre] at h
  rw [zero_mul, ← h.tsum_eq]
  refine tsum_nonneg fun k ↦ ?_
  rw [Complex.reCLM_apply, mFourierCoeff_posLaplacian, mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (modeEnergy_nonneg k) (sq_nonneg _)

/-- `(posLaplacian + I)` is surjective onto `TorusL2`. -/
theorem surjective_posLaplacian_add_one :
    Function.Surjective (fun u : posLaplacian.domain ↦ posLaplacian u - (-1 : ℝ) • (u : TorusL2)) :=
  fun y ↦ by
    let c : (Fin 2 → ℤ) → ℂ := fun k ↦ ((1 + modeEnergy k : ℝ) : ℂ)⁻¹ * mFourierCoeff y k
    have h1_pos (k : Fin 2 → ℤ) : 0 < 1 + modeEnergy k := by linarith [modeEnergy_nonneg k]
    have hsum_L2 : Summable fun k : Fin 2 → ℤ ↦ ‖c k‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (hasSum_norm_sq_torusL2 y).summable
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (h1_pos k).le, mul_pow]
      have hinv : (1 + modeEnergy k)⁻¹ ^ 2 ≤ 1 := by
        rw [inv_pow]; exact inv_le_one_of_one_le₀ (by nlinarith [modeEnergy_nonneg k])
      exact mul_le_of_le_one_left (sq_nonneg _) hinv
    let u0 : TorusL2 := torusL2OfCoeffs c hsum_L2
    have hu0_dom : u0 ∈ posLaplacian.domain := by
      rw [posLaplacian_domain, mem_posLaplacianDom_iff, memFracSobolev_iff]
      refine (hasSum_norm_sq_torusL2 y).summable.congr fun k ↦ ?_
      rw [mFourierCoeff_torusL2OfCoeffs, torusBracketSq_rpow_two k,
        ← one_add_modeEnergy_eq_torusBracketSq, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (h1_pos k).le, mul_pow, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 (h1_pos k).ne'), one_mul]
    refine ⟨⟨u0, hu0_dom⟩, eq_of_mFourierCoeff_eq fun k ↦ ?_⟩
    dsimp only
    rw [neg_smul, one_smul, sub_neg_eq_add, mFourierCoeff_add_torusL2, mFourierCoeff_posLaplacian]
    change (modeEnergy k : ℂ) * mFourierCoeff u0 k + mFourierCoeff u0 k = mFourierCoeff y k
    rw [mFourierCoeff_torusL2OfCoeffs]
    have hne : ((1 + modeEnergy k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h1_pos k).ne'
    dsimp only [c]; push_cast at hne ⊢
    rw [show (modeEnergy k : ℂ) * (((1 + modeEnergy k : ℂ))⁻¹ * mFourierCoeff y k) +
        (((1 + modeEnergy k : ℂ))⁻¹ * mFourierCoeff y k) =
        ((1 + (modeEnergy k : ℂ)) * (1 + (modeEnergy k : ℂ))⁻¹) * mFourierCoeff y k by ring,
      mul_inv_cancel₀ hne, one_mul]

/-- **Self-adjointness of `posLaplacian`** on $L^2(\mathbb{T}^2)$ with domain
$H^2(\mathbb{T}^2)$. -/
theorem isSelfAdjoint_posLaplacian : IsSelfAdjoint posLaplacian :=
  LinearPMap.isSelfAdjoint_of_surjective_sub_smul isFormalAdjoint_posLaplacian
    surjective_posLaplacian_add_one

/-- `posLaplacian` is densely defined. -/
theorem dense_posLaplacian_domain : Dense (posLaplacian.domain : Set TorusL2) :=
  isSelfAdjoint_posLaplacian.dense_domain

/-- `posLaplacian` is closed. -/
theorem isClosed_posLaplacian : posLaplacian.IsClosed :=
  isSelfAdjoint_posLaplacian.isClosed

/-- Compatibility between `TorusSobolev 2 (2 * Real.pi) 2` and `posLaplacian.domain` via
`torusComplexL2ToVolCLE 2`. -/
theorem mem_posLaplacian_domain_iff_memTorusSobolev
    (u : Lp ℂ 2 (periodicBoxMeasure 2 (2 * Real.pi))) :
    torusComplexL2ToVolCLE 2 (by positivity : 0 < 2 * Real.pi) u ∈ posLaplacian.domain ↔
      MemTorusSobolev (2 * Real.pi) 2 u := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [posLaplacian_domain, mem_posLaplacianDom_iff, memFracSobolev_iff, memTorusSobolev_iff]
  refine summable_congr fun k ↦ ?_
  rw [mFourierCoeff_torusComplexL2ToVolCLE, ← modeEnergy_eq_periodicFreqSq_two_pi,
    one_add_modeEnergy_eq_torusBracketSq, torusBracketSq_rpow_two k]

/-- Exact operator bridge identifying `posLaplacian` with `-laplacianL 2 (2 * Real.pi) 0` via
`torusComplexL2ToVolCLE 2`. -/
theorem posLaplacian_eq_neg_laplacianL (u : TorusSobolev 2 (2 * Real.pi) 2) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    posLaplacian ⟨torusComplexL2ToVolCLE 2 (by positivity : 0 < 2 * Real.pi) u.val,
      (mem_posLaplacian_domain_iff_memTorusSobolev u.val).mpr u.mem⟩ =
      torusComplexL2ToVolCLE 2 (by positivity : 0 < 2 * Real.pi)
        (-laplacianL 2 (2 * Real.pi) 0 u).val := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_posLaplacian, mFourierCoeff_torusComplexL2ToVolCLE,
    mFourierCoeff_torusComplexL2ToVolCLE, TorusSobolev.val_neg,
    mFourierCoeff_neg_periodic hpi, mFourierCoeff_laplacianL, neg_mul, neg_neg,
    ← modeEnergy_eq_periodicFreqSq_two_pi]

end PositiveLaplacian

/-! ### 2. Point Evaluation, Punctured Torus Laplacian, and Deficiency Subspaces -/

section PuncturedLaplacian

/-- Continuous point evaluation functional $u \mapsto u_{\mathrm{rep}}(x_0)$ on
$H^2(\mathbb{T}^2) = \mathrm{FracSobolev}\, (\mathrm{Fin}\, 2)\, 2$. -/
def pointEvalCLM (x₀ : UnitAddTorus (Fin 2)) : FracSobolev (Fin 2) 2 →L[ℂ] ℂ :=
  let ev : C(UnitAddTorus (Fin 2), ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f x₀
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm f x₀
  ev.comp (FracSobolev.toContinuousMapCLM (by norm_num : (Fintype.card (Fin 2) : ℝ) / 2 < 2))

/-- Definitional formula identifying `pointEvalCLM x₀ u` with `sobolevRep u.val x₀`. -/
theorem pointEvalCLM_def (x₀ : UnitAddTorus (Fin 2)) (u : FracSobolev (Fin 2) 2) :
    pointEvalCLM x₀ u = sobolevRep u.val x₀ := by
  change (FracSobolev.toContinuousMapCLM _ u) x₀ = sobolevRep u.val x₀
  exact FracSobolev.toContinuousMapCLM_apply _ u x₀

/-- Fourier-series expansion of `pointEvalCLM x₀ u`. -/
@[simp, grind =]
theorem pointEvalCLM_apply (x₀ : UnitAddTorus (Fin 2)) (u : FracSobolev (Fin 2) 2) :
    pointEvalCLM x₀ u = ∑' k : Fin 2 → ℤ, mFourierCoeff u.val k * mFourier k x₀ := by
  rw [pointEvalCLM_def, sobolevRep_apply]

/-- Point evaluation of `mFourierMonomialL2 k` at `x₀` equals `mFourier k x₀`. -/
theorem pointEvalCLM_mFourierMonomialL2 (x₀ : UnitAddTorus (Fin 2)) (k : Fin 2 → ℤ) :
    pointEvalCLM x₀ ⟨mFourierMonomialL2 k, mFourierMonomialL2_mem_posLaplacian_domain k⟩ =
      mFourier k x₀ := by
  rw [pointEvalCLM_apply]
  have h : HasSum (fun j : Fin 2 → ℤ ↦
      mFourierCoeff (mFourierMonomialL2 k) j * mFourier j x₀) (mFourier k x₀) := by
    refine (hasSum_ite_eq k (mFourier k x₀)).congr_fun fun j ↦ ?_
    rw [mFourierCoeff_mFourierMonomialL2]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  exact h.tsum_eq

/-- Domain $\{u \in H^2(\mathbb{T}^2) \mid u(x_0) = 0\}$ of the punctured torus Laplacian. -/
def puncturedLaplacianDom (x₀ : UnitAddTorus (Fin 2)) : Submodule ℂ TorusL2 where
  carrier := {u : TorusL2 | ∃ hu : u ∈ posLaplacian.domain, pointEvalCLM x₀ ⟨u, hu⟩ = 0}
  zero_mem' := ⟨posLaplacian.domain.zero_mem, map_zero (pointEvalCLM x₀)⟩
  add_mem' := fun {u v} ⟨hu, hu0⟩ ⟨hv, hv0⟩ ↦ ⟨posLaplacian.domain.add_mem hu hv, by
    change pointEvalCLM x₀ (⟨u, hu⟩ + ⟨v, hv⟩) = 0
    rw [map_add, hu0, hv0, add_zero]⟩
  smul_mem' := fun c {u} ⟨hu, hu0⟩ ↦ ⟨posLaplacian.domain.smul_mem c hu, by
    change pointEvalCLM x₀ (c • ⟨u, hu⟩) = 0
    rw [map_smul, hu0, smul_zero]⟩

/-- Definitional carrier characterization of `puncturedLaplacianDom`. -/
theorem puncturedLaplacianDom_def (x₀ : UnitAddTorus (Fin 2)) :
    (puncturedLaplacianDom x₀ : Set TorusL2) =
      {u : TorusL2 | ∃ hu : u ∈ posLaplacian.domain, pointEvalCLM x₀ ⟨u, hu⟩ = 0} := by rfl

/-- Membership characterization of `puncturedLaplacianDom`. -/
@[simp, grind =]
theorem mem_puncturedLaplacianDom_iff (x₀ : UnitAddTorus (Fin 2)) (u : TorusL2) :
    u ∈ puncturedLaplacianDom x₀ ↔
      ∃ hu : u ∈ posLaplacian.domain, pointEvalCLM x₀ ⟨u, hu⟩ = 0 := by rfl

/-- **Punctured 2-torus Laplacian** $-\Delta|_{H^2(\mathbb{T}^2) \cap \{u(x_0) = 0\}}$. -/
def puncturedLaplacian (x₀ : UnitAddTorus (Fin 2)) : TorusL2 →ₗ.[ℂ] TorusL2 :=
  posLaplacian.domRestrict (puncturedLaplacianDom x₀)

/-- Definitional formula for `puncturedLaplacian`. -/
theorem puncturedLaplacian_def (x₀ : UnitAddTorus (Fin 2)) :
    puncturedLaplacian x₀ = posLaplacian.domRestrict (puncturedLaplacianDom x₀) := by rfl

/-- `puncturedLaplacian x₀` is a restriction of `posLaplacian`. -/
theorem puncturedLaplacian_le (x₀ : UnitAddTorus (Fin 2)) :
    puncturedLaplacian x₀ ≤ posLaplacian :=
  LinearPMap.domRestrict_le

/-- The domain of `puncturedLaplacian x₀` equals `puncturedLaplacianDom x₀`. -/
theorem puncturedLaplacian_domain (x₀ : UnitAddTorus (Fin 2)) :
    (puncturedLaplacian x₀).domain = puncturedLaplacianDom x₀ :=
  inf_eq_left.mpr fun _ h ↦ h.1

/-- Action of `puncturedLaplacian x₀` as the restriction of `posLaplacian`. -/
@[simp]
theorem puncturedLaplacian_apply (x₀ : UnitAddTorus (Fin 2))
    (u : (puncturedLaplacian x₀).domain) :
    puncturedLaplacian x₀ u =
      posLaplacian ⟨(u : TorusL2), (puncturedLaplacian_le x₀).1 u.2⟩ :=
  (puncturedLaplacian_le x₀).2 rfl

/-- `puncturedLaplacian x₀` is formally self-adjoint (symmetric). -/
theorem isFormalAdjoint_puncturedLaplacian (x₀ : UnitAddTorus (Fin 2)) :
    (puncturedLaplacian x₀).IsFormalAdjoint (puncturedLaplacian x₀) :=
  isFormalAdjoint_posLaplacian.mono (puncturedLaplacian_le x₀) (puncturedLaplacian_le x₀)

private def graphToFracSobolev : TorusL2 × TorusL2 →L[ℂ] FracSobolev (Fin 2) 2 :=
  have hsum (p : TorusL2 × TorusL2) : Summable fun k : Fin 2 → ℤ ↦
      torusBracketSq k ^ (2 : ℝ) *
        ‖(mFourierCoeff p.1 k + mFourierCoeff p.2 k) / (torusBracketSq k : ℂ)‖ ^ 2 := by
    have h12 : Summable fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff p.1 k‖ ^ 2 + ‖mFourierCoeff p.2 k‖ ^ 2 :=
      (hasSum_norm_sq_torusL2 p.1).summable.add (hasSum_norm_sq_torusL2 p.2).summable
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg 2 k) (sq_nonneg _))
      (fun k ↦ ?_) (h12.mul_left 2)
    have hpos : 0 < torusBracketSq k := torusBracketSq_pos k
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_pow,
      torusBracketSq_rpow_two k, mul_div_cancel₀ _ (pow_ne_zero 2 hpos.ne')]
    have hle := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (mFourierCoeff p.1 k) (mFourierCoeff p.2 k)) 2
    nlinarith [sq_nonneg (‖mFourierCoeff p.1 k‖ - ‖mFourierCoeff p.2 k‖)]
  let f : TorusL2 × TorusL2 → FracSobolev (Fin 2) 2 := fun p ↦
    FracSobolev.ofCoefficientsOfNonneg (by norm_num)
      (fun k ↦ (mFourierCoeff p.1 k + mFourierCoeff p.2 k) / (torusBracketSq k : ℂ)) (hsum p)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun p q ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
        simp only [f, FracSobolev.mFourierCoeff_ofCoefficientsOfNonneg, FracSobolev.val_add,
          mFourierCoeff_add_torusL2, Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun c p ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
        simp only [f, RingHom.id_apply, FracSobolev.mFourierCoeff_ofCoefficientsOfNonneg,
          FracSobolev.val_smul, mFourierCoeff_smul_torusL2, Prod.smul_fst, Prod.smul_snd]; ring }
    2 fun p ↦ by
      change ‖f p‖ ≤ 2 * ‖p‖
      have hsq : ‖f p‖ ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
        have hts1 := (FracSobolev.hasSum_norm_sq (f p)).tsum_eq
        have hsum_f := (FracSobolev.hasSum_norm_sq (f p)).summable
        have hsum_12 : Summable fun k : Fin 2 → ℤ ↦
            2 * (‖mFourierCoeff p.1 k‖ ^ 2 + ‖mFourierCoeff p.2 k‖ ^ 2) :=
          ((hasSum_norm_sq_torusL2 p.1).summable.add
            (hasSum_norm_sq_torusL2 p.2).summable).mul_left 2
        have hle_tsum : ‖f p‖ ^ 2 ≤
            2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
          rw [← hts1, ← (hasSum_norm_sq_torusL2 p.1).tsum_eq,
            ← (hasSum_norm_sq_torusL2 p.2).tsum_eq,
            ← (hasSum_norm_sq_torusL2 p.1).summable.tsum_add
              (hasSum_norm_sq_torusL2 p.2).summable,
            ← tsum_mul_left]
          refine hsum_f.tsum_le_tsum (fun k ↦ ?_) hsum_12
          have hpos : 0 < torusBracketSq k := torusBracketSq_pos k
          dsimp only [f]
          rw [FracSobolev.mFourierCoeff_ofCoefficientsOfNonneg, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hpos.le, div_pow, torusBracketSq_rpow_two k,
            mul_div_cancel₀ _ (pow_ne_zero 2 hpos.ne')]
          have htri := pow_le_pow_left₀ (norm_nonneg _)
            (norm_add_le (mFourierCoeff p.1 k) (mFourierCoeff p.2 k)) 2
          nlinarith [sq_nonneg (‖mFourierCoeff p.1 k‖ - ‖mFourierCoeff p.2 k‖)]
        have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
        have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
        nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]
      nlinarith [norm_nonneg (f p), norm_nonneg p]

private theorem graphToFracSobolev_apply_mem_graph {u v : TorusL2}
    (huv : (u, v) ∈ posLaplacian.graph) :
    ∃ hu : u ∈ posLaplacian.domain,
      graphToFracSobolev (u, v) = (⟨u, hu⟩ : FracSobolev (Fin 2) 2) := by
  rw [posLaplacian.mem_graph_iff] at huv
  obtain ⟨u', rfl, rfl⟩ := huv
  refine ⟨u'.2, FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_⟩
  dsimp only [graphToFracSobolev, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [FracSobolev.mFourierCoeff_ofCoefficientsOfNonneg, mFourierCoeff_posLaplacian]
  have hne : (torusBracketSq k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (torusBracketSq_pos k).ne'
  rw [← one_add_modeEnergy_eq_torusBracketSq] at hne ⊢
  push_cast at hne ⊢
  rw [show (mFourierCoeff (u' : TorusL2) k + (modeEnergy k : ℂ) * mFourierCoeff (u' : TorusL2) k) /
      (1 + (modeEnergy k : ℂ)) =
      ((1 + (modeEnergy k : ℂ)) / (1 +
        (modeEnergy k : ℂ))) * mFourierCoeff (u' : TorusL2) k by ring,
    div_self hne, one_mul]

/-- `puncturedLaplacian x₀` is a closed operator on `TorusL2`. -/
theorem isClosed_puncturedLaplacian (x₀ : UnitAddTorus (Fin 2)) :
    (puncturedLaplacian x₀).IsClosed := by
  let Φ : TorusL2 × TorusL2 →L[ℂ] ℂ := (pointEvalCLM x₀).comp graphToFracSobolev
  have hgraph : ((puncturedLaplacian x₀).graph : Set (TorusL2 × TorusL2)) =
      (posLaplacian.graph : Set (TorusL2 × TorusL2)) ∩
        (LinearMap.ker (Φ : TorusL2 × TorusL2 →ₗ[ℂ] ℂ) : Set (TorusL2 × TorusL2)) := by
    ext ⟨u, v⟩
    simp only [SetLike.mem_coe, Set.mem_inter_iff, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    constructor
    · intro huv
      have huv0 : (u, v) ∈ posLaplacian.graph :=
        LinearPMap.le_graph_of_le (puncturedLaplacian_le x₀) huv
      obtain ⟨hu0, hG⟩ := graphToFracSobolev_apply_mem_graph huv0
      rw [(puncturedLaplacian x₀).mem_graph_iff] at huv
      obtain ⟨w, rfl, rfl⟩ := huv
      have hw_dom : (w : TorusL2) ∈ puncturedLaplacianDom x₀ :=
        (puncturedLaplacian_domain x₀) ▸ w.2
      obtain ⟨hw0, hw_eval⟩ := (mem_puncturedLaplacianDom_iff x₀ (w : TorusL2)).mp hw_dom
      refine ⟨huv0, ?_⟩
      change pointEvalCLM x₀ (graphToFracSobolev ((w : TorusL2), puncturedLaplacian x₀ w)) = 0
      rw [hG]; exact hw_eval
    · rintro ⟨huv0, hker⟩
      obtain ⟨hu0, hG⟩ := graphToFracSobolev_apply_mem_graph huv0
      rw [posLaplacian.mem_graph_iff] at huv0
      obtain ⟨u', h1, h2⟩ := huv0
      dsimp only [Prod.mk.injEq] at h1 h2
      subst h1; subst h2
      have hker' : pointEvalCLM x₀ (graphToFracSobolev ((u' : TorusL2), posLaplacian u')) = 0 :=
        hker
      rw [hG] at hker'
      have hu_punc : (u' : TorusL2) ∈ (puncturedLaplacian x₀).domain := by
        rw [puncturedLaplacian_domain, mem_puncturedLaplacianDom_iff]
        exact ⟨hu0, hker'⟩
      rw [(puncturedLaplacian x₀).mem_graph_iff]
      exact ⟨⟨(u' : TorusL2), hu_punc⟩, rfl,
        (puncturedLaplacian_apply x₀ ⟨(u' : TorusL2), hu_punc⟩).symm⟩
  rw [LinearPMap.IsClosed, hgraph]
  exact isClosed_posLaplacian.inter Φ.isClosed_ker

private theorem resolvent_denom_tail_bound (R : ℝ) :
    ∃ B : Finset (Fin 2 → ℤ), ∀ k : Fin 2 → ℤ, k ∉ B →
      2 * R + 1 < modeEnergy k ∧ torusBracketSq k ≤ 2 * modeEnergy k := by
  let M : ℕ := ⌈2 * R + 1⌉₊ + 1
  let B : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  refine ⟨B, fun k hk ↦ ?_⟩
  simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and, not_le] at hk
  obtain ⟨i, hi⟩ := hk
  have habs : (M : ℝ) < |(k i : ℝ)| := by
    rcases le_or_gt (-(M : ℤ)) (k i) with hle | hlt
    · exact (by exact_mod_cast hi hle : (M : ℝ) < (k i : ℝ)).trans_le (le_abs_self _)
    · have : (M : ℤ) < -(k i) := by omega
      have h1 : (M : ℝ) < -(k i : ℝ) := by exact_mod_cast this
      exact h1.trans_le (neg_le_abs (k i : ℝ))
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hMR : 2 * R + 1 < (M : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈2 * R + 1⌉₊ < M))
  have hsq : (M : ℝ) ^ 2 ≤ (k i : ℝ) ^ 2 := by
    rw [← sq_abs (k i : ℝ)]
    exact pow_le_pow_left₀ (by positivity) habs.le 2
  have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hki_le : (k i : ℝ) ^ 2 ≤ modeEnergy k := by
    rw [modeEnergy_apply]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have henergy : 2 * R + 1 < modeEnergy k := by linarith
  have hbr : torusBracketSq k ≤ 2 * modeEnergy k := by
    rw [← one_add_modeEnergy_eq_torusBracketSq]; linarith
  exact ⟨henergy, hbr⟩

private theorem exists_torusBracketSq_le_mul_norm_sub (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Fin 2 → ℤ, torusBracketSq k ≤ C * ‖(modeEnergy k : ℂ) - z‖ := by
  obtain ⟨B, hB⟩ := resolvent_denom_tail_bound ‖z‖
  let C : ℝ := 4 + ∑ k ∈ B, torusBracketSq k / ‖(modeEnergy k : ℂ) - z‖
  have hsum_nonneg : 0 ≤ ∑ k ∈ B, torusBracketSq k / ‖(modeEnergy k : ℂ) - z‖ :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (torusBracketSq_pos k).le (norm_nonneg _)
  refine ⟨C, by linarith, fun k ↦ ?_⟩
  by_cases hk : k ∈ B
  · have hpos : 0 < ‖(modeEnergy k : ℂ) - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (by
        rw [modeEnergy_eq_natCast]; exact hz _ (isSumTwoSq_modeEnergy_toNat k)))
    have hle : torusBracketSq k / ‖(modeEnergy k : ℂ) - z‖ ≤ C := by
      have hmem := Finset.single_le_sum
        (f := fun j ↦ torusBracketSq j / ‖(modeEnergy j : ℂ) - z‖)
        (fun j _ ↦ div_nonneg (torusBracketSq_pos j).le (norm_nonneg _)) hk
      dsimp only [C]; linarith
    exact (div_le_iff₀ hpos).mp hle
  · obtain ⟨henergy, hbr⟩ := hB k hk
    have hden_ge : torusBracketSq k / 4 ≤ ‖(modeEnergy k : ℂ) - z‖ := by
      have htri := norm_sub_norm_le (modeEnergy k : ℂ) z
      rw [Complex.norm_real, Real.norm_of_nonneg (modeEnergy_nonneg k)] at htri
      linarith [norm_nonneg z]
    have h4 : torusBracketSq k ≤ 4 * ‖(modeEnergy k : ℂ) - z‖ := by linarith
    exact h4.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _))

private theorem summable_norm_sq_resolventKernel (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    Summable fun k : Fin 2 → ℤ ↦
      ‖star (mFourier k x₀) / ((modeEnergy k : ℂ) - z)‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_torusBracketSq_le_mul_norm_sub z hz
  have hmaj : Summable fun k : Fin 2 → ℤ ↦ C ^ 2 * torusBracketSq k ^ (-2 : ℝ) :=
    (summable_torusBracketSq_rpow_neg (d := Fin 2)
      (by norm_num : (Fintype.card (Fin 2) : ℝ) / 2 < 2)).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hmaj
  have hpos_br : 0 < torusBracketSq k := torusBracketSq_pos k
  have hden_ge : torusBracketSq k / C ≤ ‖(modeEnergy k : ℂ) - z‖ :=
    (div_le_iff₀ hC_pos).mpr (by rw [mul_comm]; exact hC k)
  rw [norm_div, norm_star, norm_mFourier_apply, one_div, inv_pow]
  refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hden_ge 2)).trans_eq ?_
  rw [div_pow, inv_div, Real.rpow_neg hpos_br.le, torusBracketSq_rpow_two k]
  ring

/-- **Resolvent kernel / Green's function** $g_z(x; x_0) = \sum_{k \in \mathbb{Z}^2}
\frac{\overline{e_k(x_0)}}{|k|^2 - z} e_k(x)$ in $L^2(\mathbb{T}^2)$ for
$z \in \mathbb{C} \setminus \mathcal{N}$. -/
def resolventKernel (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) : TorusL2 :=
  torusL2OfCoeffs (fun k ↦ star (mFourier k x₀) / ((modeEnergy k : ℂ) - z))
    (summable_norm_sq_resolventKernel x₀ z hz)

/-- The `k`-th Fourier coefficient of `resolventKernel x₀ z hz`. -/
@[simp]
theorem mFourierCoeff_resolventKernel (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) (k : Fin 2 → ℤ) :
    mFourierCoeff (resolventKernel x₀ z hz) k =
      star (mFourier k x₀) / ((modeEnergy k : ℂ) - z) :=
  mFourierCoeff_torusL2OfCoeffs _ _ k

/-- For every $z \notin \mathcal{N}$, `resolventKernel x₀ z hz` is nonzero in `TorusL2`. -/
theorem resolventKernel_ne_zero (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    resolventKernel x₀ z hz ≠ 0 := by
  intro h0
  have hc := congrArg (fun u : TorusL2 ↦ mFourierCoeff u 0) h0
  rw [mFourierCoeff_resolventKernel, mFourierCoeff_zero_torusL2, modeEnergy_zero,
    Complex.ofReal_zero, zero_sub, mFourier_zero, ContinuousMap.one_apply, star_one,
    div_neg_eq_neg_div, one_div, neg_eq_zero, inv_eq_zero] at hc
  exact hz 0 isSumTwoSq_zero (by simpa using hc.symm)

/-- The resolvent kernel `resolventKernel x₀ z hz` does not lie in $H^2(\mathbb{T}^2)$
(`posLaplacian.domain`). -/
theorem resolventKernel_not_mem_posLaplacian_domain (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    resolventKernel x₀ z hz ∉ posLaplacian.domain := by
  intro hmem
  rw [posLaplacian_domain, mem_posLaplacianDom_iff, memFracSobolev_iff] at hmem
  let seq : ℕ → Fin 2 → ℤ := fun m ↦ ![((m : ℕ) : ℤ), 0]
  have hinj : Function.Injective seq := fun a b hab ↦ by
    have h0 := congrFun hab 0
    simp only [seq, Matrix.cons_val_zero] at h0
    exact_mod_cast h0
  have hnat : Summable fun m : ℕ ↦
      torusBracketSq (seq m) ^ (2 : ℝ) * ‖mFourierCoeff (resolventKernel x₀ z hz) (seq m)‖ ^ 2 :=
    hmem.comp_injective hinj
  have htend : Tendsto (fun m : ℕ ↦ torusBracketSq (seq m) ^ (2 : ℝ) *
      ‖mFourierCoeff (resolventKernel x₀ z hz) (seq m)‖ ^ 2) atTop (𝓝 0) :=
    hnat.tendsto_atTop_zero
  obtain ⟨B, hB⟩ := resolvent_denom_tail_bound ‖z‖
  have hge : ∀ᶠ m : ℕ in atTop, (1 / 4 : ℝ) ≤ torusBracketSq (seq m) ^ (2 : ℝ) *
      ‖mFourierCoeff (resolventKernel x₀ z hz) (seq m)‖ ^ 2 := by
    obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range (B.image fun k : Fin 2 → ℤ ↦ (k 0).natAbs)
    refine eventually_ge_atTop (M + 1) |>.mono fun m hm ↦ ?_
    have hnot : seq m ∉ B := fun hmB ↦ by
      have him : ((seq m 0).natAbs) ∈ B.image (fun k : Fin 2 → ℤ ↦ (k 0).natAbs) :=
        Finset.mem_image.mpr ⟨seq m, hmB, rfl⟩
      have hr : m ∈ Finset.range M := by
        simpa [seq] using hM him
      rw [Finset.mem_range] at hr
      omega
    obtain ⟨_, _⟩ := hB (seq m) hnot
    have hden_pos : 0 < ‖(modeEnergy (seq m) : ℂ) - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (by
        rw [modeEnergy_eq_natCast]
        exact hz _ (isSumTwoSq_modeEnergy_toNat (seq m))))
    have hden_le : ‖(modeEnergy (seq m) : ℂ) - z‖ ≤ 2 * (1 + modeEnergy (seq m)) := by
      have htri := norm_sub_le (modeEnergy (seq m) : ℂ) z
      rw [Complex.norm_real, Real.norm_of_nonneg (modeEnergy_nonneg (seq m))] at htri
      linarith
    rw [mFourierCoeff_resolventKernel, norm_div, norm_star, norm_mFourier_apply, one_div_pow,
      mul_one_div, torusBracketSq_rpow_two (seq m), ← one_add_modeEnergy_eq_torusBracketSq,
      le_div_iff₀ (sq_pos_of_pos hden_pos)]
    have hsq : ‖(modeEnergy (seq m) : ℂ) - z‖ ^ 2 ≤ 4 * (1 + modeEnergy (seq m)) ^ 2 := by
      calc ‖(modeEnergy (seq m) : ℂ) - z‖ ^ 2
          ≤ (2 * (1 + modeEnergy (seq m))) ^ 2 := pow_le_pow_left₀ hden_pos.le hden_le 2
        _ = 4 * (1 + modeEnergy (seq m)) ^ 2 := by ring
    linarith
  linarith [ge_of_tendsto htend hge]

/-- Resolvent operator $(-\Delta - z)^{-1} : L^2(\mathbb{T}^2) \to H^2(\mathbb{T}^2)$ for
$z \in \mathbb{C} \setminus \mathcal{N}$. -/
def posResolvent (z : ℂ) (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z)
    (f : TorusL2) : posLaplacian.domain :=
  let c : (Fin 2 → ℤ) → ℂ := fun k ↦ mFourierCoeff f k / ((modeEnergy k : ℂ) - z)
  have hsum_L2 : Summable fun k : Fin 2 → ℤ ↦ ‖c k‖ ^ 2 := by
    obtain ⟨C, hC_pos, hC⟩ := exists_torusBracketSq_le_mul_norm_sub z hz
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hasSum_norm_sq_torusL2 f).summable.mul_left (C ^ 2))
    have hden_ge : 1 / C ≤ ‖(modeEnergy k : ℂ) - z‖ :=
      (div_le_iff₀ hC_pos).mpr (by rw [mul_comm]; exact (one_le_torusBracketSq k).trans (hC k))
    dsimp only [c]
    rw [norm_div, div_pow]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) hden_ge 2)).trans_eq ?_
    rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
  let u : TorusL2 := torusL2OfCoeffs c hsum_L2
  have hu_dom : u ∈ posLaplacian.domain := by
    obtain ⟨C, hC_pos, hC⟩ := exists_torusBracketSq_le_mul_norm_sub z hz
    rw [posLaplacian_domain, mem_posLaplacianDom_iff, memFracSobolev_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg 2 k) (sq_nonneg _))
      (fun k ↦ ?_) ((hasSum_norm_sq_torusL2 f).summable.mul_left (C ^ 2))
    have hpos_br : 0 < torusBracketSq k := torusBracketSq_pos k
    have hden_ge : torusBracketSq k / C ≤ ‖(modeEnergy k : ℂ) - z‖ :=
      (div_le_iff₀ hC_pos).mpr (by rw [mul_comm]; exact hC k)
    dsimp only [u]; rw [mFourierCoeff_torusL2OfCoeffs]
    dsimp only [c]
    rw [norm_div, div_pow, torusBracketSq_rpow_two k, mul_div_left_comm]
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) hden_ge 2)) (sq_nonneg _)).trans_eq ?_
    rw [div_pow, div_div_eq_mul_div, mul_comm (torusBracketSq k ^ 2),
      mul_div_assoc, div_self (pow_ne_zero 2 hpos_br.ne'), mul_one, mul_comm]
  ⟨u, hu_dom⟩

/-- The `k`-th Fourier coefficient of `posResolvent z hz f`. -/
@[simp]
theorem mFourierCoeff_posResolvent (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) (f : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (posResolvent z hz f : TorusL2) k =
      mFourierCoeff f k / ((modeEnergy k : ℂ) - z) := by
  dsimp only [posResolvent]
  exact mFourierCoeff_torusL2OfCoeffs _ _ k

/-- Right-inverse identity `(posLaplacian - z) (posResolvent z hz f) = f`. -/
theorem posLaplacian_posResolvent_sub (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) (f : TorusL2) :
    posLaplacian (posResolvent z hz f) - z • (posResolvent z hz f : TorusL2) = f := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_sub_torusL2, mFourierCoeff_posLaplacian, mFourierCoeff_smul_torusL2,
    mFourierCoeff_posResolvent]
  have hne : (modeEnergy k : ℂ) - z ≠ 0 := sub_ne_zero.mpr (by
    rw [modeEnergy_eq_natCast]; exact hz _ (isSumTwoSq_modeEnergy_toNat k))
  rw [show (modeEnergy k : ℂ) * (mFourierCoeff f k / ((modeEnergy k : ℂ) - z)) -
      z * (mFourierCoeff f k / ((modeEnergy k : ℂ) - z)) =
      (((modeEnergy k : ℂ) - z) / ((modeEnergy k : ℂ) - z)) * mFourierCoeff f k by ring,
    div_self hne, one_mul]

/-- Complex conjugation preserves avoidance of `sumTwoSqSet`. -/
theorem conj_not_mem_sumTwoSq {z : ℂ} (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ starRingEnd ℂ z := fun n hn heq ↦ by
  have h := congrArg (starRingEnd ℂ) heq
  rw [Complex.conj_natCast, Complex.conj_conj] at h
  exact hz n hn h

/-- Point evaluation of `posResolvent (starRingEnd ℂ z)` against `f` equals the $L^2$ inner
product with `resolventKernel x₀ z hz`. -/
theorem pointEvalCLM_posResolvent (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) (f : TorusL2) :
    pointEvalCLM x₀ ⟨(posResolvent (starRingEnd ℂ z) (conj_not_mem_sumTwoSq hz) f : TorusL2),
      (posResolvent (starRingEnd ℂ z) (conj_not_mem_sumTwoSq hz) f).2⟩ =
      ⟪resolventKernel x₀ z hz, f⟫_ℂ := by
  rw [pointEvalCLM_apply]
  have h := hasSum_inner_torusL2 (resolventKernel x₀ z hz) f
  rw [← h.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hval : mFourierCoeff
      (⟨(posResolvent (starRingEnd ℂ z) (conj_not_mem_sumTwoSq hz) f : TorusL2),
        (posResolvent (starRingEnd ℂ z) (conj_not_mem_sumTwoSq hz) f).2⟩ :
        FracSobolev (Fin 2) 2).val k =
      mFourierCoeff (posResolvent (starRingEnd ℂ z) (conj_not_mem_sumTwoSq hz) f : TorusL2) k :=
    rfl
  rw [hval, mFourierCoeff_posResolvent, mFourierCoeff_resolventKernel, map_div₀, Complex.star_def,
    Complex.conj_conj, map_sub, Complex.conj_ofReal]
  ring

/-- The constant mode `1` in `posLaplacian.domain`. -/
def constModeOne : posLaplacian.domain :=
  ⟨mFourierMonomialL2 0, mFourierMonomialL2_mem_posLaplacian_domain 0⟩

/-- Coercion of `constModeOne` to `TorusL2` equals `mFourierMonomialL2 0`. -/
theorem constModeOne_coe : (constModeOne : TorusL2) = mFourierMonomialL2 0 := by rfl

/-- The `k`-th Fourier coefficient of `constModeOne` is `1` at `k = 0` and `0` otherwise. -/
@[simp]
theorem mFourierCoeff_constModeOne (k : Fin 2 → ℤ) :
    mFourierCoeff (constModeOne : TorusL2) k = if k = 0 then 1 else 0 :=
  mFourierCoeff_mFourierMonomialL2 0 k

/-- `posLaplacian` annihilates the constant mode `constModeOne`. -/
theorem posLaplacian_constModeOne : posLaplacian constModeOne = 0 := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_posLaplacian, mFourierCoeff_constModeOne, mFourierCoeff_zero_torusL2]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- Point evaluation of `constModeOne` at any `x₀` equals `1`. -/
theorem pointEvalCLM_constModeOne (x₀ : UnitAddTorus (Fin 2)) :
    pointEvalCLM x₀ ⟨(constModeOne : TorusL2), constModeOne.2⟩ = 1 := by
  simpa only [constModeOne_coe, mFourier_zero, ContinuousMap.one_apply] using
    pointEvalCLM_mFourierMonomialL2 x₀ 0

/-- Subtracting `(pointEvalCLM x₀ u) • constModeOne` from any `u ∈ posLaplacian.domain` places the
result in `(puncturedLaplacian x₀).domain`. -/
theorem sub_pointEval_constModeOne_mem_punctured (x₀ : UnitAddTorus (Fin 2))
    (u : posLaplacian.domain) :
    (u : TorusL2) - (pointEvalCLM x₀ ⟨(u : TorusL2), u.2⟩) • (constModeOne : TorusL2) ∈
      (puncturedLaplacian x₀).domain := by
  rw [puncturedLaplacian_domain, mem_puncturedLaplacianDom_iff]
  have hdom : (u : TorusL2) - (pointEvalCLM x₀ ⟨(u : TorusL2), u.2⟩) • (constModeOne : TorusL2) ∈
      posLaplacian.domain :=
    posLaplacian.domain.sub_mem u.2
      (posLaplacian.domain.smul_mem (pointEvalCLM x₀ ⟨(u : TorusL2), u.2⟩) constModeOne.2)
  refine ⟨hdom, ?_⟩
  have hsub : (⟨(u : TorusL2) - (pointEvalCLM x₀ ⟨(u : TorusL2), u.2⟩) • (constModeOne : TorusL2),
      hdom⟩ : FracSobolev (Fin 2) 2) =
      ⟨(u : TorusL2), u.2⟩ - (pointEvalCLM x₀ ⟨(u : TorusL2), u.2⟩) •
        ⟨(constModeOne : TorusL2), constModeOne.2⟩ := rfl
  rw [hsub, map_sub, map_smul, pointEvalCLM_constModeOne, smul_eq_mul, mul_one, sub_self]

/-- **Density of the punctured Laplacian domain** $\{u \in H^2(\mathbb{T}^2) \mid u(x_0) = 0\}$
in $L^2(\mathbb{T}^2)$. -/
theorem dense_puncturedLaplacian_domain (x₀ : UnitAddTorus (Fin 2)) :
    Dense ((puncturedLaplacian x₀).domain : Set TorusL2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  have hcoeff : ∀ k : Fin 2 → ℤ,
      starRingEnd ℂ (mFourierCoeff v k) = mFourier k x₀ * ⟪v, (constModeOne : TorusL2)⟫_ℂ :=
    fun k ↦ by
      let xk : TorusL2 := mFourierMonomialL2 k - (mFourier k x₀) • (constModeOne : TorusL2)
      have hxk_dom : xk ∈ posLaplacian.domain :=
        posLaplacian.domain.sub_mem (mFourierMonomialL2_mem_posLaplacian_domain k)
          (posLaplacian.domain.smul_mem _ constModeOne.2)
      have hxk_eval : pointEvalCLM x₀ ⟨xk, hxk_dom⟩ = 0 := by
        have hsub : (⟨xk, hxk_dom⟩ : FracSobolev (Fin 2) 2) =
            ⟨mFourierMonomialL2 k, mFourierMonomialL2_mem_posLaplacian_domain k⟩ -
              (mFourier k x₀) • ⟨(constModeOne : TorusL2), constModeOne.2⟩ := rfl
        rw [hsub, map_sub, map_smul, pointEvalCLM_mFourierMonomialL2, pointEvalCLM_constModeOne,
          smul_eq_mul, mul_one, sub_self]
      have hxk_punc : xk ∈ (puncturedLaplacian x₀).domain := by
        rw [puncturedLaplacian_domain, mem_puncturedLaplacianDom_iff]
        exact ⟨hxk_dom, hxk_eval⟩
      have horth : ⟪v, xk⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ v).mp hv xk hxk_punc
      rw [show xk = mFourierMonomialL2 k - (mFourier k x₀) • (constModeOne : TorusL2) from rfl,
        inner_sub_right, inner_smul_right, inner_mFourierMonomialL2_right] at horth
      exact sub_eq_zero.mp horth
  have hnorm : ∀ k : Fin 2 → ℤ, ‖mFourierCoeff v k‖ ^ 2 = ‖⟪v, (constModeOne : TorusL2)⟫_ℂ‖ ^ 2 :=
    fun k ↦ by
      have h1 := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) (hcoeff k)
      rw [Complex.norm_conj, norm_mul, norm_mFourier_apply, one_mul] at h1
      exact h1
  let seq : ℕ → Fin 2 → ℤ := fun n ↦ ![(n : ℤ), 0]
  have hinj : Function.Injective seq := fun a b hab ↦ by
    have h0 := congrFun hab 0
    simp only [seq, Matrix.cons_val_zero] at h0
    exact_mod_cast h0
  have htend : Tendsto (fun n : ℕ ↦ ‖mFourierCoeff v (seq n)‖ ^ 2) atTop (𝓝 0) :=
    ((hasSum_norm_sq_torusL2 v).summable.comp_injective hinj).tendsto_atTop_zero
  have hconst_tend : Tendsto (fun _ : ℕ ↦ ‖⟪v, (constModeOne : TorusL2)⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    refine htend.congr fun n ↦ ?_
    exact hnorm (seq n)
  have hc0 : ⟪v, (constModeOne : TorusL2)⟫_ℂ = 0 := by
    have hsq0 : ‖⟪v, (constModeOne : TorusL2)⟫_ℂ‖ ^ 2 = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconst_tend
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  have hk0 : starRingEnd ℂ (mFourierCoeff v k) = 0 := by
    rw [hcoeff k, hc0, mul_zero]
  rw [mFourierCoeff_zero_torusL2]
  simpa only [Complex.conj_conj, map_zero] using congrArg (starRingEnd ℂ) hk0

private theorem inner_smul_resolventKernel_eq_inner_puncturedLaplacian
    (x₀ : UnitAddTorus (Fin 2)) (z : ℂ) (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z)
    (x : (puncturedLaplacian x₀).domain) :
    ⟪z • resolventKernel x₀ z hz, (x : TorusL2)⟫_ℂ =
      ⟪resolventKernel x₀ z hz, puncturedLaplacian x₀ x⟫_ℂ := by
  have hx_dom : (x : TorusL2) ∈ puncturedLaplacianDom x₀ :=
    (puncturedLaplacian_domain x₀) ▸ x.2
  obtain ⟨hx_pos, hx_eval⟩ := (mem_puncturedLaplacianDom_iff x₀ (x : TorusL2)).mp hx_dom
  have hx_sum : Summable fun k : Fin 2 → ℤ ↦ mFourierCoeff (x : TorusL2) k * mFourier k x₀ := by
    have h0 := summable_one_add_norm_pow_mul_norm_mFourierCoeff (d := Fin 2) (k := 0) (s := 2)
      (by norm_num) ((mem_posLaplacianDom_iff (x : TorusL2)).mp
        (posLaplacian_domain ▸ hx_pos))
    refine Summable.of_norm_bounded (g := fun k : Fin 2 → ℤ ↦
        (1 + ‖k‖) ^ 0 * ‖mFourierCoeff (x : TorusL2) k‖) h0 fun k ↦ ?_
    simp only [pow_zero, one_mul, norm_mul, norm_mFourier_apply, mul_one, le_rfl]
  have hs1 : HasSum (fun k : Fin 2 → ℤ ↦ mFourierCoeff (x : TorusL2) k * mFourier k x₀) 0 := by
    have hts : ∑' k : Fin 2 → ℤ, mFourierCoeff (x : TorusL2) k * mFourier k x₀ = 0 := by
      simpa only [pointEvalCLM_apply] using hx_eval
    exact hts ▸ hx_sum.hasSum
  have hs2 : HasSum (fun k : Fin 2 → ℤ ↦
      starRingEnd ℂ (mFourierCoeff (z • resolventKernel x₀ z hz) k) *
        mFourierCoeff (x : TorusL2) k)
      ⟪z • resolventKernel x₀ z hz, (x : TorusL2)⟫_ℂ :=
    hasSum_inner_torusL2 (z • resolventKernel x₀ z hz) (x : TorusL2)
  have hs3 : HasSum (fun k : Fin 2 → ℤ ↦
      starRingEnd ℂ (mFourierCoeff (resolventKernel x₀ z hz) k) *
        mFourierCoeff (puncturedLaplacian x₀ x) k)
      ⟪resolventKernel x₀ z hz, puncturedLaplacian x₀ x⟫_ℂ :=
    hasSum_inner_torusL2 (resolventKernel x₀ z hz) (puncturedLaplacian x₀ x)
  have h12 : HasSum (fun k : Fin 2 → ℤ ↦
      mFourierCoeff (x : TorusL2) k * mFourier k x₀ +
        starRingEnd ℂ (mFourierCoeff (z • resolventKernel x₀ z hz) k) *
          mFourierCoeff (x : TorusL2) k)
      ⟪z • resolventKernel x₀ z hz, (x : TorusL2)⟫_ℂ := by
    simpa only [zero_add] using hs1.add hs2
  refine h12.unique (hs3.congr_fun fun k ↦ ?_)
  have hne : (modeEnergy k : ℂ) - starRingEnd ℂ z ≠ 0 := sub_ne_zero.mpr (by
    rw [modeEnergy_eq_natCast]
    exact conj_not_mem_sumTwoSq hz _ (isSumTwoSq_modeEnergy_toNat k))
  rw [puncturedLaplacian_apply, mFourierCoeff_posLaplacian, mFourierCoeff_smul_torusL2,
    mFourierCoeff_resolventKernel, map_mul, map_div₀, Complex.star_def, Complex.conj_conj,
    map_sub, Complex.conj_ofReal]
  field_simp [hne]
  ring

/-- For every $z \notin \mathcal{N}$, `resolventKernel x₀ z hz` belongs to the adjoint domain
`(puncturedLaplacian x₀)†.domain`. -/
theorem resolventKernel_mem_adjoint_domain (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    resolventKernel x₀ z hz ∈ (puncturedLaplacian x₀)†.domain :=
  LinearPMap.mem_adjoint_domain_of_exists (resolventKernel x₀ z hz)
    ⟨z • resolventKernel x₀ z hz,
      inner_smul_resolventKernel_eq_inner_puncturedLaplacian x₀ z hz⟩

/-- **Adjoint eigenvalue equation**: $(T_{x_0})^\dagger g_z = z\, g_z$ for every
$z \in \mathbb{C} \setminus \mathcal{N}$. -/
theorem adjoint_puncturedLaplacian_resolventKernel (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    (puncturedLaplacian x₀)†
        ⟨resolventKernel x₀ z hz, resolventKernel_mem_adjoint_domain x₀ z hz⟩ =
      z • resolventKernel x₀ z hz :=
  LinearPMap.adjoint_apply_eq (dense_puncturedLaplacian_domain x₀)
    ⟨resolventKernel x₀ z hz, resolventKernel_mem_adjoint_domain x₀ z hz⟩
    (inner_smul_resolventKernel_eq_inner_puncturedLaplacian x₀ z hz)

/-- **Uniqueness of the adjoint eigenspace**: every solution of $(T_{x_0})^\dagger v = z\, v$ for
$z \in \mathbb{C} \setminus \mathcal{N}$ is a complex scalar multiple of
`resolventKernel x₀ z hz`. -/
theorem eq_smul_resolventKernel_of_adjoint_apply_eq (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) (v : (puncturedLaplacian x₀)†.domain)
    (hv : (puncturedLaplacian x₀)† v = z • (v : TorusL2)) :
    ∃ c : ℂ, (v : TorusL2) = c • resolventKernel x₀ z hz := by
  let w : TorusL2 := (v : TorusL2) +
    (z * starRingEnd ℂ ⟪(v : TorusL2), (constModeOne : TorusL2)⟫_ℂ) • resolventKernel x₀ z hz
  have hw_orth : ∀ f : TorusL2, ⟪w, f⟫_ℂ = 0 := fun f ↦ by
    let uf := posResolvent (starRingEnd ℂ z) (conj_not_mem_sumTwoSq hz) f
    let c := pointEvalCLM x₀ ⟨(uf : TorusL2), uf.2⟩
    have hc : c = ⟪resolventKernel x₀ z hz, f⟫_ℂ := pointEvalCLM_posResolvent x₀ z hz f
    let x : (puncturedLaplacian x₀).domain :=
      ⟨(uf : TorusL2) - c • (constModeOne : TorusL2),
        sub_pointEval_constModeOne_mem_punctured x₀ uf⟩
    have hx_pos : (x : TorusL2) ∈ posLaplacian.domain := (puncturedLaplacian_le x₀).1 x.2
    have hTx : puncturedLaplacian x₀ x - (starRingEnd ℂ z) • (x : TorusL2) =
        f + (c * starRingEnd ℂ z) • (constModeOne : TorusL2) := by
      have hsub : (⟨(x : TorusL2), hx_pos⟩ : posLaplacian.domain) = uf - c • constModeOne := rfl
      rw [puncturedLaplacian_apply, hsub, LinearPMap.map_sub, LinearPMap.map_smul,
        posLaplacian_constModeOne, smul_zero, sub_zero]
      have huf := posLaplacian_posResolvent_sub (starRingEnd ℂ z) (conj_not_mem_sumTwoSq hz) f
      have hx_coe : (x : TorusL2) = (uf : TorusL2) - c • (constModeOne : TorusL2) := rfl
      calc posLaplacian uf - starRingEnd ℂ z • (x : TorusL2)
          = (posLaplacian uf - starRingEnd ℂ z • (uf : TorusL2)) +
              (c * starRingEnd ℂ z) • (constModeOne : TorusL2) := by
            rw [hx_coe, smul_sub, smul_smul, mul_comm (starRingEnd ℂ z) c]; abel
        _ = f + (c * starRingEnd ℂ z) • (constModeOne : TorusL2) := by rw [huf]
    have hinner_lhs : ⟪(v : TorusL2),
        puncturedLaplacian x₀ x - (starRingEnd ℂ z) • (x : TorusL2)⟫_ℂ = 0 := by
      have hadj : ⟪(v : TorusL2), puncturedLaplacian x₀ x⟫_ℂ =
          ⟪(puncturedLaplacian x₀)† v, (x : TorusL2)⟫_ℂ :=
        (LinearPMap.adjoint_isFormalAdjoint (dense_puncturedLaplacian_domain x₀) v x).symm
      rw [inner_sub_right, hadj, hv, inner_smul_left, inner_smul_right, sub_self]
    rw [hTx, inner_add_right, inner_smul_right, hc] at hinner_lhs
    dsimp only [w]
    rw [inner_add_left, inner_smul_left, map_mul, Complex.conj_conj]
    linear_combination hinner_lhs
  have hw0 : w = 0 := inner_self_eq_zero.mp (hw_orth w)
  refine ⟨-(z * starRingEnd ℂ ⟪(v : TorusL2), (constModeOne : TorusL2)⟫_ℂ), ?_⟩
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hw0

/-- For every $z \notin \mathcal{N}$, `resolventKernel x₀ z hz` belongs to the deficiency subspace
`(puncturedLaplacian x₀).deficiencySubspace z`. -/
theorem resolventKernel_mem_deficiencySubspace (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    resolventKernel x₀ z hz ∈ (puncturedLaplacian x₀).deficiencySubspace z :=
  ⟨resolventKernel_mem_adjoint_domain x₀ z hz,
    adjoint_puncturedLaplacian_resolventKernel x₀ z hz⟩

/-- For every $z \notin \mathcal{N}$, the deficiency subspace
`(puncturedLaplacian x₀).deficiencySubspace z` is spanned by `resolventKernel x₀ z hz`. -/
theorem deficiencySubspace_puncturedLaplacian_eq_span (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    (puncturedLaplacian x₀).deficiencySubspace z =
      Submodule.span ℂ {resolventKernel x₀ z hz} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (resolventKernel_mem_deficiencySubspace x₀ z hz))
  rintro v hv
  rw [LinearPMap.mem_deficiencySubspace_iff] at hv
  obtain ⟨hv_dom, hv_eq⟩ := hv
  obtain ⟨c, hc⟩ := eq_smul_resolventKernel_of_adjoint_apply_eq x₀ z hz ⟨v, hv_dom⟩ hv_eq
  rw [Submodule.mem_span_singleton]
  exact ⟨c, hc.symm⟩

/-- For every $z \notin \mathcal{N}$, the deficiency subspace
`(puncturedLaplacian x₀).deficiencySubspace z` has complex dimension `1`. -/
theorem finrank_deficiencySubspace_puncturedLaplacian (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z) :
    Module.finrank ℂ ((puncturedLaplacian x₀).deficiencySubspace z) = 1 := by
  rw [deficiencySubspace_puncturedLaplacian_eq_span x₀ z hz]
  exact finrank_span_singleton (resolventKernel_ne_zero x₀ z hz)

/-- `Complex.I` does not belong to `sumTwoSqSet` inside `ℂ`. -/
theorem I_not_mem_sumTwoSq : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ Complex.I := fun n _ h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.natCast_im, Complex.I_im] at him
  exact zero_ne_one him

/-- `-Complex.I` does not belong to `sumTwoSqSet` inside `ℂ`. -/
theorem neg_I_not_mem_sumTwoSq : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ -Complex.I :=
  fun n _ h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.natCast_im, Complex.neg_im, Complex.I_im] at him
    norm_num at him

/-- The punctured 2-torus Laplacian `puncturedLaplacian x₀` has deficiency indices `(1, 1)`. -/
theorem hasDeficiencyIndicesOneOne_puncturedLaplacian (x₀ : UnitAddTorus (Fin 2)) :
    (puncturedLaplacian x₀).HasDeficiencyIndicesOneOne :=
  (LinearPMap.hasDeficiencyIndicesOneOne_iff_finrank _).mpr
    ⟨finrank_deficiencySubspace_puncturedLaplacian x₀ Complex.I I_not_mem_sumTwoSq,
      finrank_deficiencySubspace_puncturedLaplacian x₀ (-Complex.I) neg_I_not_mem_sumTwoSq⟩

end PuncturedLaplacian

end UnitAddTorus

end
