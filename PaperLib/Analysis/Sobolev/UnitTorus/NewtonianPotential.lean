module

public import PaperLib.Analysis.Sobolev.UnitTorus.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import TauCeti.MeasureTheory.Integral.RieszPotential
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodized Newtonian Divergence Potential on `𝕋ⁿ`

For spatial dimensions `n ≥ 3`, this module constructs the bounded real-linear periodized
Newtonian divergence-potential operator
`UnitAddTorus.divNewtonianPotential : (L^{n/(n-1)}(𝕋ⁿ))ⁿ →L[ℝ] L^{n/(n-2)}(𝕋ⁿ)`
solving the zero-mean periodic Poisson-divergence equation `Δp = div g` on the flat unit torus
`𝕋ⁿ = (ℝ / ℤ)^n` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Exponents and `Fact` instances: `UnitAddTorus.torusDualCritExp`,
  `UnitAddTorus.torusPressureExp`, `UnitAddTorus.one_lt_torusDualCritExp_real`,
  `UnitAddTorus.one_lt_torusPressureExp_real`, `UnitAddTorus.fact_one_le_torusDualCritExp`,
  `UnitAddTorus.fact_one_le_torusPressureExp`, `UnitAddTorus.instFactOneLeTorusDualCritExp`,
  `UnitAddTorus.instFactOneLeTorusPressureExp`, `UnitAddTorus.inv_toReal_torusPressureExp`.
* Periodized Newtonian divergence potential: `UnitAddTorus.divNewtonianSymbol`,
  `UnitAddTorus.divNewtonianPotentialCoord`, `UnitAddTorus.divNewtonianPotential`,
  `UnitAddTorus.mFourierCoeff_divNewtonianPotential_zero`,
  `UnitAddTorus.integral_divNewtonianPotential`,
  `UnitAddTorus.mFourierCoeff_divNewtonianPotential_of_ne_zero`,
  `UnitAddTorus.neg_four_pi_sq_mul_mFourierCoeff_divNewtonianPotential`,
  `UnitAddTorus.exists_norm_divNewtonianPotential_le`,
  `UnitAddTorus.divNewtonianPotential_ne_zero`.
-/

public section
noncomputable section

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped ComplexConjugate Convolution ENNReal Gradient InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Critical Dual and Pressure Lebesgue Exponents on `𝕋ⁿ` -/

section Exponents

/-- Critical dual Lebesgue exponent `n / (n - 1) ∈ ℝ≥0∞` on `𝕋ⁿ`. -/
def torusDualCritExp (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))

/-- Definition lemma for `torusDualCritExp`. -/
theorem torusDualCritExp_def (n : ℕ) :
    torusDualCritExp n = ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)) := by rfl

/-- Critical pressure Lebesgue exponent `n / (n - 2) ∈ ℝ≥0∞` on `𝕋ⁿ`. -/
def torusPressureExp (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 2))

/-- Definition lemma for `torusPressureExp`. -/
theorem torusPressureExp_def (n : ℕ) :
    torusPressureExp n = ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 2)) := by rfl

/-- For `2 ≤ n`, the real exponent `n / (n - 1)` strictly exceeds `1`. -/
theorem one_lt_torusDualCritExp_real {n : ℕ} (hn : 2 ≤ n) : 1 < (n : ℝ) / ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [one_lt_div (by linarith)]; linarith

/-- For `3 ≤ n`, the real exponent `n / (n - 2)` strictly exceeds `1`. -/
theorem one_lt_torusPressureExp_real {n : ℕ} (hn : 3 ≤ n) : 1 < (n : ℝ) / ((n : ℝ) - 2) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [one_lt_div (by linarith)]; linarith

/-- Finiteness of `torusDualCritExp n` in `ℝ≥0∞`. -/
@[simp] theorem torusDualCritExp_ne_top (n : ℕ) : torusDualCritExp n ≠ ∞ := ENNReal.ofReal_ne_top

/-- Finiteness of `torusPressureExp n` in `ℝ≥0∞`. -/
@[simp] theorem torusPressureExp_ne_top (n : ℕ) : torusPressureExp n ≠ ∞ := ENNReal.ofReal_ne_top

/-- For `2 ≤ n`, `1 < torusDualCritExp n`. -/
theorem one_lt_torusDualCritExp {n : ℕ} (hn : 2 ≤ n) : 1 < torusDualCritExp n := by
  rw [torusDualCritExp_def, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 (one_lt_torusDualCritExp_real hn)

/-- For `2 ≤ n`, `1 ≤ torusDualCritExp n`. -/
theorem one_le_torusDualCritExp {n : ℕ} (hn : 2 ≤ n) : 1 ≤ torusDualCritExp n :=
  (one_lt_torusDualCritExp hn).le

/-- Nonvanishing of `torusDualCritExp n` for `2 ≤ n`. -/
theorem torusDualCritExp_ne_zero {n : ℕ} (hn : 2 ≤ n) : torusDualCritExp n ≠ 0 :=
  (zero_lt_one.trans (one_lt_torusDualCritExp hn)).ne'

/-- Real value of `torusDualCritExp n` for `2 ≤ n`. -/
@[simp, grind =] theorem toReal_torusDualCritExp {n : ℕ} (hn : 2 ≤ n) :
    (torusDualCritExp n).toReal = (n : ℝ) / ((n : ℝ) - 1) :=
  ENNReal.toReal_ofReal (zero_le_one.trans (one_lt_torusDualCritExp_real hn).le)

/-- For `3 ≤ n`, `1 < torusPressureExp n`. -/
theorem one_lt_torusPressureExp {n : ℕ} (hn : 3 ≤ n) : 1 < torusPressureExp n := by
  rw [torusPressureExp_def, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 (one_lt_torusPressureExp_real hn)

/-- For `3 ≤ n`, `1 ≤ torusPressureExp n`. -/
theorem one_le_torusPressureExp {n : ℕ} (hn : 3 ≤ n) : 1 ≤ torusPressureExp n :=
  (one_lt_torusPressureExp hn).le

/-- Nonvanishing of `torusPressureExp n` for `3 ≤ n`. -/
theorem torusPressureExp_ne_zero {n : ℕ} (hn : 3 ≤ n) : torusPressureExp n ≠ 0 :=
  (zero_lt_one.trans (one_lt_torusPressureExp hn)).ne'

/-- Real value of `torusPressureExp n` for `3 ≤ n`. -/
@[simp, grind =] theorem toReal_torusPressureExp {n : ℕ} (hn : 3 ≤ n) :
    (torusPressureExp n).toReal = (n : ℝ) / ((n : ℝ) - 2) :=
  ENNReal.toReal_ofReal (zero_le_one.trans (one_lt_torusPressureExp_real hn).le)

/-- Explicit `Fact (1 ≤ torusDualCritExp n)` constructor for `3 ≤ n`. -/
theorem fact_one_le_torusDualCritExp {n : ℕ} (hn : 3 ≤ n) : Fact (1 ≤ torusDualCritExp n) :=
  ⟨one_le_torusDualCritExp (by omega)⟩

/-- Explicit `Fact (1 ≤ torusPressureExp n)` constructor for `3 ≤ n`. -/
theorem fact_one_le_torusPressureExp {n : ℕ} (hn : 3 ≤ n) : Fact (1 ≤ torusPressureExp n) :=
  ⟨one_le_torusPressureExp hn⟩

/-- Typeclass instance providing `Fact (1 ≤ torusDualCritExp n)` whenever `[Fact (3 ≤ n)]`. -/
instance instFactOneLeTorusDualCritExp {n : ℕ} [h : Fact (3 ≤ n)] :
    Fact (1 ≤ torusDualCritExp n) := fact_one_le_torusDualCritExp h.out

/-- Typeclass instance providing `Fact (1 ≤ torusPressureExp n)` whenever `[Fact (3 ≤ n)]`. -/
instance instFactOneLeTorusPressureExp {n : ℕ} [h : Fact (3 ≤ n)] :
    Fact (1 ≤ torusPressureExp n) := fact_one_le_torusPressureExp h.out

/-- Hardy–Littlewood–Sobolev scaling identity `q⁻¹ = p⁻¹ - 1 / n` for `3 ≤ n`. -/
theorem inv_toReal_torusPressureExp {n : ℕ} (hn : 3 ≤ n) :
    ((torusPressureExp n).toReal)⁻¹ = ((torusDualCritExp n).toReal)⁻¹ - 1 / (n : ℝ) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [toReal_torusPressureExp hn, toReal_torusDualCritExp (by omega), inv_div, inv_div]
  field_simp [show (n : ℝ) ≠ 0 by linarith]; ring

/-- Monotonicity `torusDualCritExp n ≤ torusPressureExp n` for `3 ≤ n`. -/
theorem torusDualCritExp_le_torusPressureExp {n : ℕ} (hn : 3 ≤ n) :
    torusDualCritExp n ≤ torusPressureExp n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [torusDualCritExp_def, torusPressureExp_def]
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))

/-- Concrete three-dimensional value `torusDualCritExp 3 = ENNReal.ofReal (3 / 2)`. -/
@[simp, grind =] theorem torusDualCritExp_three :
    torusDualCritExp 3 = ENNReal.ofReal (3 / 2) := by rw [torusDualCritExp_def]; norm_num

/-- Concrete three-dimensional value `torusPressureExp 3 = 3`. -/
@[simp, grind =] theorem torusPressureExp_three : torusPressureExp 3 = 3 := by
  rw [torusPressureExp_def]; norm_num

/-- Complex Fourier symbol `(2π i |ξ|²)⁻¹ ξ_j` (and `0` at `ξ = 0`) of the `j`-th coordinate
of the periodic Newtonian divergence potential on `𝕋ⁿ`. -/
def divNewtonianSymbol {n : ℕ} (j : Fin n) (ξ : Fin n → ℤ) : ℂ :=
  if ξ = 0 then 0 else (ξ j : ℂ) / (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ))

/-- Definition lemma for `divNewtonianSymbol`. -/
theorem divNewtonianSymbol_def {n : ℕ} (j : Fin n) (ξ : Fin n → ℤ) :
    divNewtonianSymbol j ξ =
      if ξ = 0 then 0 else (ξ j : ℂ) / (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ)) := by rfl

/-- Zero-frequency vanishing of `divNewtonianSymbol`. -/
@[simp, grind =] theorem divNewtonianSymbol_zero {n : ℕ} (j : Fin n) :
    divNewtonianSymbol j (0 : Fin n → ℤ) = 0 := by simp [divNewtonianSymbol]

/-- Evaluation of `divNewtonianSymbol` at a nonzero frequency `ξ ≠ 0`. -/
theorem divNewtonianSymbol_of_ne_zero {n : ℕ} (j : Fin n) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    divNewtonianSymbol j ξ = (ξ j : ℂ) / (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ)) := by
  simp [divNewtonianSymbol, hξ]

/-- Hermitian reflection symmetry of `divNewtonianSymbol`. -/
theorem divNewtonianSymbol_neg {n : ℕ} (j : Fin n) (ξ : Fin n → ℤ) :
    divNewtonianSymbol j (-ξ) = starRingEnd ℂ (divNewtonianSymbol j ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [divNewtonianSymbol_of_ne_zero j (neg_ne_zero.2 hξ), divNewtonianSymbol_of_ne_zero j hξ,
      waveNormSq_neg, Pi.neg_apply, Int.cast_neg, map_div₀, map_intCast, map_mul, map_mul,
      map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]; ring

end Exponents

/-! ### 2. Localized Newtonian Kernel, Periodization, and Remainder Analysis -/

local notation "eUnit" j => EuclideanSpace.single j 1
local notation "cOf" f => (fun z ↦ (f z : ℂ))

section KernelConstruction

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Torus (n : ℕ) := UnitAddTorus (Fin n)

private abbrev newtK (n : ℕ) := _root_.TauCeti.newtonianKernel n

private abbrev torusProj (n : ℕ) (y : Fin n → ℝ) : Torus n := fun i ↦ (y i : UnitAddCircle)

private def signedBase (n : ℕ) : Fin n → ℝ := fun _ ↦ (-1 / 2 : ℝ)

private def signedCube (n : ℕ) : Set (Euc n) :=
  {x | ∀ i : Fin n, x.ofLp i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}

private def doubleCube (n : ℕ) : Set (Euc n) := {x | ∀ i : Fin n, x.ofLp i ∈ Ioc (-1 : ℝ) 1}

private theorem measurable_ofLp_coord {n : ℕ} (i : Fin n) : Measurable fun x : Euc n ↦ x.ofLp i :=
  (measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable

private theorem measurableSet_signedCube (n : ℕ) : MeasurableSet (signedCube n) := by
  rw [show signedCube n = ⋂ i : Fin n,
    (fun x : Euc n ↦ x.ofLp i) ⁻¹' Ioc (-1 / 2) (-1 / 2 + 1) by ext x; simp [signedCube]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage (measurable_ofLp_coord i)

private theorem measurableSet_doubleCube (n : ℕ) : MeasurableSet (doubleCube n) := by
  rw [show doubleCube n = ⋂ i : Fin n,
    (fun x : Euc n ↦ x.ofLp i) ⁻¹' Ioc (-1 : ℝ) 1 by ext x; simp [doubleCube]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage (measurable_ofLp_coord i)

private def signedRep (n : ℕ) (z : Torus n) : Euc n :=
  WithLp.toLp 2 (measurableEquivPiIoc (signedBase n) z).1

private def perSupp {n : ℕ} (F : Euc n → ℝ) (z : Torus n) : ℝ := F (signedRep n z)

private theorem closedBall_quarter_subset_signedCube (n : ℕ) :
    closedBall (0 : Euc n) (1 / 4) ⊆ signedCube n := by
  intro x hx i; rw [mem_closedBall, dist_zero_right] at hx
  have hc : |x.ofLp i| ≤ 1 / 4 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
  rw [abs_le] at hc; exact ⟨by linarith, by linarith⟩

private theorem signedRep_proj_of_mem {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, y i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) :
    signedRep n (torusProj n y) = WithLp.toLp 2 y := by
  have hsymm : (measurableEquivPiIoc (signedBase n)).symm ⟨y, hy⟩ = torusProj n y := rfl
  rw [signedRep, ← hsymm, MeasurableEquiv.apply_symm_apply]

private theorem lintegral_preimage_euclid_shift {n : ℕ} (g : Torus n → ℝ≥0∞) (a : Fin n → ℝ) :
    ∫⁻ x in {x : Euc n | ∀ i : Fin n, x.ofLp i ∈ Ioc (a i) (a i + 1)},
      g (torusProj n x.ofLp) = ∫⁻ z : Torus n, g z := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  rw [_root_.TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun y ↦ g (torusProj n y))
    {y | ∀ i : Fin n, y i ∈ Ioc (a i) (a i + 1)}).trans (UnitAddTorus.lintegral_preimage g a).symm

private theorem integral_preimage_euclid_shift {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Torus n → E) (a : Fin n → ℝ) :
    ∫ x in {x : Euc n | ∀ i : Fin n, x.ofLp i ∈ Ioc (a i) (a i + 1)},
      g (torusProj n x.ofLp) = ∫ z : Torus n, g z := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  rw [_root_.TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (hmp.setIntegral_preimage_emb e.measurableEmbedding (fun y ↦ g (torusProj n y))
    {y | ∀ i : Fin n, y i ∈ Ioc (a i) (a i + 1)}).trans (UnitAddTorus.integral_preimage g a).symm

private theorem measurable_signedRep (n : ℕ) : Measurable (signedRep n) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
    (measurable_subtype_coe.comp (measurableEquivPiIoc (signedBase n)).measurable)

private theorem integrable_perSupp {n : ℕ} {F : Euc n → ℝ}
    (hFm : Measurable F) (hF : Integrable F) : Integrable (perSupp F) volume := by
  refine ⟨(hFm.comp (measurable_signedRep n)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, ← lintegral_preimage_euclid_shift _ (signedBase n),
    show {x : Euc n | ∀ i, x.ofLp i ∈ Ioc (signedBase n i) (signedBase n i + 1)} = signedCube n
      from rfl]
  refine (le_of_eq_of_le (setLIntegral_congr_fun (measurableSet_signedCube n) fun x hx ↦ ?_)
    (setLIntegral_le_lintegral (signedCube n) _)).trans_lt hF.2
  dsimp only [perSupp]; rw [signedRep_proj_of_mem hx, WithLp.toLp_ofLp]

private theorem mFourierCoeff_perSupp {n : ℕ} {F : Euc n → ℝ}
    (hsupp : Function.support F ⊆ closedBall (0 : Euc n) (1 / 4)) (ξ : Fin n → ℤ) :
    mFourierCoeff (cOf (perSupp F)) ξ =
      ∫ x : Euc n, mFourier (-ξ) (torusProj n x.ofLp) * (F x : ℂ) := by
  rw [_root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    ← integral_preimage_euclid_shift _ (signedBase n),
    show {x : Euc n | ∀ i, x.ofLp i ∈ Ioc (signedBase n i) (signedBase n i + 1)} = signedCube n
      from rfl]
  have hcongr : ∫ x in signedCube n,
      mFourier (-ξ) (torusProj n x.ofLp) • (perSupp F (torusProj n x.ofLp) : ℂ) =
      ∫ x in signedCube n, mFourier (-ξ) (torusProj n x.ofLp) * (F x : ℂ) :=
    setIntegral_congr_fun (measurableSet_signedCube n) fun x hx ↦ by
      dsimp only [perSupp]; rw [signedRep_proj_of_mem hx, WithLp.toLp_ofLp, smul_eq_mul]
  rw [hcongr]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have h0 : F x = 0 := by
    by_contra hne; exact hx (closedBall_quarter_subset_signedCube n (hsupp hne))
  simp [h0]

private theorem perSupp_mem_smoothFunctions {n : ℕ} {F : Euc n → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hsupp : Function.support F ⊆ closedBall (0 : Euc n) (1 / 4)) :
    (cOf (perSupp F)) ∈ _root_.TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
  rw [_root_.TauCeti.UnitAddTorus.mem_smoothFunctions, contDiff_iff_contDiffAt]; intro x₀
  let q₀ := measurableEquivPiIoc (signedBase n) (torusProj n x₀); let y₀ : Fin n → ℝ := q₀.1
  have hy₀ : ∀ i : Fin n, y₀ i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := q₀.2
  obtain ⟨m, hm⟩ := _root_.TauCeti.UnitAddTorus.coe_eq_coe_iff.1
    ((measurableEquivPiIoc (signedBase n)).symm_apply_apply (torusProj n x₀)).symm
  by_cases hsmall : ∀ i : Fin n, |y₀ i| < 3 / 8
  · have hlocal : (fun x : Fin n → ℝ ↦ (perSupp F (torusProj n x) : ℂ)) =ᶠ[𝓝 x₀]
        fun x : Fin n → ℝ ↦ (F (WithLp.toLp 2 (x + fun i ↦ (m i : ℝ))) : ℂ) := by
      refine eventually_of_mem (ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 8)) fun x hx ↦ ?_
      rw [mem_ball, dist_eq_norm] at hx
      have hmem : ∀ i : Fin n, (x + fun j ↦ (m j : ℝ)) i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
        intro i
        have hxi : |x i - x₀ i| < 1 / 8 := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x - x₀) i).trans_lt hx
        have hyi : y₀ i = x₀ i + (m i : ℝ) := congrFun hm i
        have htri : |x i + (m i : ℝ)| ≤ |x i - x₀ i| + |y₀ i| := by
          rw [show x i + (m i : ℝ) = (x i - x₀ i) + y₀ i by linarith]; exact abs_add_le _ _
        have hlt : |x i - x₀ i| + |y₀ i| < 1 / 2 := by linarith [hsmall i]
        have hsum := abs_lt.1 (htri.trans_lt hlt)
        simp only [Pi.add_apply, mem_Ioc]; exact ⟨by linarith, by linarith⟩
      have hpeq : torusProj n (x + fun j ↦ (m j : ℝ)) = torusProj n x :=
        (_root_.TauCeti.UnitAddTorus.coe_eq_coe_iff.2 ⟨m, rfl⟩).symm
      simp only [perSupp, ← hpeq, signedRep_proj_of_mem hmem]
    exact (Complex.ofRealCLM.contDiff.comp (hF.comp
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
        (contDiff_id.add contDiff_const)))).contDiffAt.congr_of_eventuallyEq hlocal
  · push Not at hsmall; obtain ⟨i₀, hi₀⟩ := hsmall
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq <|
      eventually_of_mem (ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 16)) fun x hx ↦ ?_
    rw [mem_ball, dist_eq_norm] at hx
    let qx := measurableEquivPiIoc (signedBase n) (torusProj n x); let y : Fin n → ℝ := qx.1
    obtain ⟨k, hk⟩ := _root_.TauCeti.UnitAddTorus.coe_eq_coe_iff.1
      ((measurableEquivPiIoc (signedBase n)).symm_apply_apply (torusProj n x)).symm
    have hxi : |x i₀ - x₀ i₀| < 1 / 16 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x - x₀) i₀).trans_lt hx
    have hy₀_b : |y₀ i₀| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(hy₀ i₀).1], by linarith [(hy₀ i₀).2]⟩
    have hy_eq : y i₀ - y₀ i₀ = (x i₀ - x₀ i₀) + ((k i₀ - m i₀ : ℤ) : ℝ) := by
      have h1 : y i₀ = x i₀ + (k i₀ : ℝ) := congrFun hk i₀
      have h2 : y₀ i₀ = x₀ i₀ + (m i₀ : ℝ) := congrFun hm i₀
      rw [Int.cast_sub]; linarith
    have hlarge : 1 / 4 < |y i₀| := by
      by_cases hd : k i₀ - m i₀ = 0
      · rw [hd, Int.cast_zero, add_zero] at hy_eq
        have htri : |y₀ i₀| ≤ |y i₀| + |x i₀ - x₀ i₀| := by
          rw [show y₀ i₀ = y i₀ - (x i₀ - x₀ i₀) by linarith]; exact abs_sub _ _
        linarith
      · have hd1 : (1 : ℝ) ≤ |((k i₀ - m i₀ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hd
        rw [show ((k i₀ - m i₀ : ℤ) : ℝ) = (y i₀ - y₀ i₀) - (x i₀ - x₀ i₀) by linarith] at hd1
        linarith [abs_sub (y i₀ - y₀ i₀) (x i₀ - x₀ i₀), abs_sub (y i₀) (y₀ i₀)]
    have hnotmem : signedRep n (torusProj n x) ∉ closedBall (0 : Euc n) (1 / 4) := by
      rw [mem_closedBall, dist_zero_right]
      have hle : |y i₀| ≤ ‖signedRep n (torusProj n x)‖ := by
        simpa [signedRep, qx, y, Real.norm_eq_abs] using
          PiLp.norm_apply_le (signedRep n (torusProj n x)) i₀
      linarith
    have hF0 : F (signedRep n (torusProj n x)) = 0 := by by_contra hne; exact hnotmem (hsupp hne)
    simp [perSupp, hF0]

private theorem contDiffAt_top_newtK {n : ℕ} {x : Euc n} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (newtK n) x := by
  have heq : newtK n = fun y : Euc n ↦
      (((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : Euc n) 1))⁻¹) *
        (‖y‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) := by
    ext y; dsimp only [newtK]
    rw [_root_.TauCeti.newtonianKernel_def, ← Real.rpow_ofNat ‖y‖ 2,
      ← Real.rpow_mul (norm_nonneg y)]; ring_nf
  rw [heq]
  exact contDiffAt_const.mul <| (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).contDiffAt.rpow_const_of_ne
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

private def bump (n : ℕ) : ContDiffBump (0 : Euc n) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private abbrev cutFun (n : ℕ) : Euc n → ℝ := bump n

private theorem tsupport_cutFun (n : ℕ) :
    tsupport (cutFun n) = closedBall (0 : Euc n) (1 / 4) := (bump n).tsupport_eq

private def cutNewt (n : ℕ) (x : Euc n) : ℝ := cutFun n x * newtK n x

private def lapRem (n : ℕ) (x : Euc n) : ℝ := laplacian (cutFun n) x * newtK n x

private def derivRem (n : ℕ) (m : Fin n) (x : Euc n) : ℝ :=
  fderiv ℝ (cutFun n) x (eUnit m) * newtK n x

private def gradCut (n : ℕ) (j : Fin n) (x : Euc n) : ℝ :=
  fderiv ℝ (cutFun n) x (eUnit j) * newtK n x + cutFun n x * fderiv ℝ (newtK n) x (eUnit j)

private theorem support_cutNewt_subset (n : ℕ) :
    Function.support (cutNewt n) ⊆ closedBall (0 : Euc n) (1 / 4) :=
  fun _ hx ↦ tsupport_cutFun n ▸ subset_tsupport _ fun h0 ↦ hx (by simp [cutNewt, h0])

private theorem support_lapRem_subset (n : ℕ) :
    Function.support (lapRem n) ⊆ closedBall (0 : Euc n) (1 / 4) :=
  fun _ hx ↦ tsupport_cutFun n ▸ _root_.TauCeti.tsupport_laplacian_subset (cutFun n)
    (subset_tsupport _ fun h0 ↦ hx (by simp [lapRem, h0]))

private theorem support_derivRem_subset (n : ℕ) (m : Fin n) :
    Function.support (derivRem n m) ⊆ closedBall (0 : Euc n) (1 / 4) :=
  fun _ hx ↦ tsupport_cutFun n ▸ tsupport_fderiv_subset ℝ
    (subset_tsupport _ fun h0 ↦ hx (by simp [derivRem, h0]))

private theorem support_gradCut_subset (n : ℕ) (j : Fin n) :
    Function.support (gradCut n j) ⊆ closedBall (0 : Euc n) (1 / 4) := by
  intro x hx; rw [← tsupport_cutFun n]
  by_cases h1 : cutFun n x ≠ 0
  · exact subset_tsupport _ h1
  · push Not at h1
    exact tsupport_fderiv_subset ℝ (subset_tsupport _ fun h0 ↦ hx (by simp [gradCut, h1, h0]))

private theorem contDiff_lapRem (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lapRem n) := by
  have hΔ : ContDiff ℝ (⊤ : ℕ∞) (laplacian (cutFun n)) :=
    ((bump n).contDiff (n := (⊤ : ℕ∞))).laplacian (by simp)
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <|
      (InnerProductSpace.laplacian_congr_nhds (bump n).eventuallyEq_one).mono fun _ hy ↦ by
        dsimp only [lapRem]
        rw [hy, show (1 : Euc n → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
          InnerProductSpace.laplacian_const, Pi.zero_apply, zero_mul]
  · exact hΔ.contDiffAt.mul (contDiffAt_top_newtK hx)

private theorem contDiff_derivRem (n : ℕ) (m : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (derivRem n m) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc n ↦ fderiv ℝ (cutFun n) x (eUnit m)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m (1 : ℝ))).contDiff.comp
      (((bump n).contDiff (n := (⊤ : ℕ∞))).fderiv_right (by simp))
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((bump n).eventuallyEq_one.fderiv.mono fun _ hy ↦ by
        dsimp only [derivRem]
        rw [hy, show (1 : Euc n → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
          fderiv_const_apply, zero_apply, zero_mul])
  · exact hd.contDiffAt.mul (contDiffAt_top_newtK hx)

private theorem integrable_lapRem (n : ℕ) : Integrable (lapRem n) :=
  (contDiff_lapRem n).continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4)) (support_lapRem_subset n))

private theorem integrable_derivRem (n : ℕ) (m : Fin n) : Integrable (derivRem n m) :=
  (contDiff_derivRem n m).continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4)) (support_derivRem_subset n m))

private theorem measurable_newtK (n : ℕ) : Measurable (newtK n) := by
  dsimp only [newtK]; rw [funext (_root_.TauCeti.newtonianKernel_def n)]
  exact measurable_const.mul (continuous_norm.measurable.pow_const _)

private theorem integrable_cutNewt (n : ℕ) : Integrable (cutNewt n) :=
  (_root_.TauCeti.locallyIntegrable_newtonianKernel n).integrable_smul_left_of_hasCompactSupport
    (bump n).continuous (bump n).hasCompactSupport

private theorem measurable_gradCut {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    Measurable (gradCut n j) := by
  have hdη : Continuous fun x : Euc n ↦ fderiv ℝ (cutFun n) x (eUnit j) :=
    (((bump n).contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdG : Measurable fun x : Euc n ↦ fderiv ℝ (newtK n) x (eUnit j) := by
    rw [show (fun x : Euc n ↦ fderiv ℝ (newtK n) x (eUnit j)) =
      fun x ↦ -(((n : ℝ) * volume.real (ball (0 : Euc n) 1))⁻¹ * ‖x‖ ^ (-(n : ℝ)) * ⟪x, eUnit j⟫_ℝ)
      from funext fun x ↦ _root_.TauCeti.fderiv_newtonianKernel_apply n (by omega) x _]
    exact ((measurable_const.mul (continuous_norm.measurable.pow_const _)).mul
      (continuous_id.inner continuous_const).measurable).neg
  exact (hdη.measurable.mul (measurable_newtK n)).add ((bump n).continuous.measurable.mul hdG)

private theorem integrable_gradCut (n : ℕ) (j : Fin n) : Integrable (gradCut n j) :=
  (integrable_derivRem n j).add <|
    ((_root_.TauCeti.locallyIntegrable_fderiv_newtonianKernel n
      ).integrable_smul_left_of_hasCompactSupport (bump n).continuous
      (bump n).hasCompactSupport).apply_continuousLinearMap (eUnit j)

private theorem exists_norm_gradCut_le {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc n, ‖gradCut n j x‖ ≤ C * ‖x‖ ^ (1 - (n : ℝ)) := by
  have hd_cont : Continuous fun x : Euc n ↦ fderiv ℝ (cutFun n) x (eUnit j) :=
    (((bump n).contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_cs : HasCompactSupport fun x : Euc n ↦ fderiv ℝ (cutFun n) x (eUnit j) :=
    .of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4)) fun x hx ↦
      tsupport_cutFun n ▸ tsupport_fderiv_subset ℝ (subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
  obtain ⟨M, hM⟩ := hd_cont.bounded_above_of_compact_support hd_cs
  set M₀ : ℝ := max M 0; set c₂ : ℝ := ((n : ℝ) * volume.real (ball (0 : Euc n) 1))⁻¹
  set c₁ : ℝ := ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : Euc n) 1))⁻¹
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hvol : 0 < volume.real (ball (0 : Euc n) 1) := _root_.TauCeti.volume_real_unitBall_pos n
  have hc₁ : 0 ≤ c₁ := inv_nonneg.2 (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hvol.le)
  have hc₂ : 0 ≤ c₂ := inv_nonneg.2 (mul_nonneg (by positivity) hvol.le)
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  refine ⟨M₀ * c₁ + c₂, by positivity, fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [gradCut, _root_.TauCeti.newtonianKernel_zero,
      Real.zero_rpow (show 1 - (n : ℝ) ≠ 0 by linarith)]
  · by_cases hsupp : x ∈ closedBall (0 : Euc n) (1 / 4)
    · rw [mem_closedBall, dist_zero_right] at hsupp
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx1 : ‖x‖ ≤ 1 := hsupp.trans (by norm_num)
      have hrpow : ‖x‖ ^ (2 - (n : ℝ)) = ‖x‖ * ‖x‖ ^ (1 - (n : ℝ)) := by
        rw [show (2 - (n : ℝ)) = 1 + (1 - (n : ℝ)) by ring, Real.rpow_add hxpos, Real.rpow_one]
      have hterm1 : ‖fderiv ℝ (cutFun n) x (eUnit j) * newtK n x‖ ≤
          M₀ * c₁ * ‖x‖ ^ (1 - (n : ℝ)) := by
        dsimp only [newtK]
        rw [norm_mul, _root_.TauCeti.newtonianKernel_def, norm_mul, Real.norm_of_nonneg hc₁,
          Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _), hrpow]
        have hM_le : ‖fderiv ℝ (cutFun n) x (eUnit j)‖ ≤ M₀ := (hM x).trans (le_max_left _ _)
        calc ‖fderiv ℝ (cutFun n) x (eUnit j)‖ * (c₁ * (‖x‖ * ‖x‖ ^ (1 - (n : ℝ))))
            ≤ M₀ * (c₁ * (1 * ‖x‖ ^ (1 - (n : ℝ)))) := by gcongr
          _ = M₀ * c₁ * ‖x‖ ^ (1 - (n : ℝ)) := by ring
      have hterm2 : ‖cutFun n x * fderiv ℝ (newtK n) x (eUnit j)‖ ≤
          c₂ * ‖x‖ ^ (1 - (n : ℝ)) := by
        have hη_le : ‖cutFun n x‖ ≤ 1 :=
          (Real.norm_of_nonneg (bump n).nonneg).trans_le (bump n).le_one
        have he_norm : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 :=
          ((EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 j).le
        have hfd_le : ‖fderiv ℝ (newtK n) x (eUnit j)‖ ≤ c₂ * ‖x‖ ^ (1 - (n : ℝ)) := by
          refine ((fderiv ℝ (newtK n) x).le_opNorm _).trans ?_
          rw [_root_.TauCeti.norm_fderiv_newtonianKernel n (by omega) hx0]
          exact (mul_le_mul_of_nonneg_left he_norm
            (mul_nonneg hc₂ (Real.rpow_nonneg hxpos.le _))).trans_eq (mul_one _)
        rw [norm_mul]
        exact (mul_le_mul hη_le hfd_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (norm_add_le _ _).trans (by linarith)
    · have h0 : gradCut n j x = 0 := by by_contra hne; exact hsupp (support_gradCut_subset n j hne)
      rw [h0, norm_zero]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg x) _)

private def freqVec {n : ℕ} (ξ : Fin n → ℤ) : Euc n :=
  WithLp.toLp 2 fun m : Fin n ↦ -2 * Real.pi * (ξ m : ℝ)

private def freqPhase {n : ℕ} (ξ : Fin n → ℤ) : Euc n →L[ℝ] ℝ := innerSL ℝ (freqVec ξ)

private theorem mFourier_neg_eq_exp_freqPhase {n : ℕ} (ξ : Fin n → ℤ) (x : Euc n) :
    mFourier (-ξ) (torusProj n x.ofLp) =
      (Real.cos (freqPhase ξ x) : ℂ) + (Real.sin (freqPhase ξ x) : ℂ) * Complex.I := by
  rw [_root_.TauCeti.UnitAddTorus.mFourier_coe_apply]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin n, ((-ξ i : ℤ) : ℂ) * (x.ofLp i : ℂ)) =
      (freqPhase ξ x : ℂ) * Complex.I := by
    simp only [freqPhase, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      freqVec, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  simp only [Pi.neg_apply]; rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem norm_sq_freqVec {n : ℕ} (ξ : Fin n → ℤ) :
    ‖freqVec ξ‖ ^ 2 = 4 * Real.pi ^ 2 * waveNormSq ξ := by
  rw [EuclideanSpace.norm_sq_eq, waveNormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [freqVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]; ring

private theorem freqVec_eq_sum_single {n : ℕ} (ξ : Fin n → ℤ) :
    freqVec ξ = ∑ m : Fin n, (-2 * Real.pi * (ξ m : ℝ)) • (eUnit m) := by
  apply WithLp.ofLp_injective 2; ext m; rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, smul_eq_mul]
  rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm.symm])
    (fun hm ↦ (hm (Finset.mem_univ m)).elim)]; simp [freqVec]

private theorem integrable_mul_cos_shift {n : ℕ} {F : Euc n → ℝ} (hF : Integrable F)
    (ξ : Fin n → ℤ) (c : ℝ) : Integrable (fun x ↦ F x * Real.cos (freqPhase ξ x + c)) := by
  have hc := Real.continuous_cos.comp ((freqPhase ξ).continuous.add (continuous_const (y := c)))
  simpa [mul_comm] using hF.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _)

private theorem integrable_mul_sin_shift {n : ℕ} {F : Euc n → ℝ} (hF : Integrable F)
    (ξ : Fin n → ℤ) (c : ℝ) : Integrable (fun x ↦ F x * Real.sin (freqPhase ξ x + c)) := by
  have hs := Real.continuous_sin.comp ((freqPhase ξ).continuous.add (continuous_const (y := c)))
  simpa [mul_comm] using hF.bdd_mul hs.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _)

private theorem mFourierCoeff_perSupp_eq_re_im {n : ℕ} {F : Euc n → ℝ}
    (hsupp : Function.support F ⊆ closedBall (0 : Euc n) (1 / 4)) (hF : Integrable F)
    (ξ : Fin n → ℤ) : mFourierCoeff (cOf (perSupp F)) ξ =
      ((∫ x, F x * Real.cos (freqPhase ξ x) : ℝ) : ℂ) +
        ((∫ x, F x * Real.sin (freqPhase ξ x) : ℝ) : ℂ) * Complex.I := by
  rw [mFourierCoeff_perSupp hsupp]
  have hhc : Integrable (fun x ↦ F x * Real.cos (freqPhase ξ x)) := by
    simpa using integrable_mul_cos_shift hF ξ 0
  have hhs : Integrable (fun x ↦ F x * Real.sin (freqPhase ξ x)) := by
    simpa using integrable_mul_sin_shift hF ξ 0
  have hfun : (fun x : Euc n ↦ mFourier (-ξ) (torusProj n x.ofLp) * (F x : ℂ)) =
      fun x ↦ Complex.ofRealCLM (F x * Real.cos (freqPhase ξ x)) +
        Complex.ofRealCLM (F x * Real.sin (freqPhase ξ x)) * Complex.I := by
    ext x; rw [mFourier_neg_eq_exp_freqPhase]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring
  rw [hfun, integral_add (Complex.ofRealCLM.integrable_comp hhc)
    ((Complex.ofRealCLM.integrable_comp hhs).mul_const Complex.I), integral_mul_const,
    Complex.ofRealCLM.integral_comp_comm hhc, Complex.ofRealCLM.integral_comp_comm hhs]; rfl

private theorem mFourierCoeff_gradCut {n : ℕ} (j : Fin n) (ξ : Fin n → ℤ) :
    mFourierCoeff (cOf (perSupp (gradCut n j))) ξ =
      2 * Real.pi * Complex.I * (ξ j : ℂ) * mFourierCoeff (cOf (perSupp (cutNewt n))) ξ := by
  let ej : Euc n := eUnit j
  have hibp_real : ∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ →
      ∫ x, gradCut n j x * φ x = -∫ x, cutNewt n x * fderiv ℝ φ x ej := by
    intro φ hφ
    have hibp := _root_.TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul
      (((bump n).contDiff (n := 1)).mul hφ) ((bump n).hasCompactSupport.mul_right) ej
    have hfderiv (x : Euc n) : fderiv ℝ (fun y ↦ cutFun n y * φ y) x ej =
        fderiv ℝ (cutFun n) x ej * φ x + cutFun n x * fderiv ℝ φ x ej := by
      have h1 := (((bump n).contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt
      have h3 := congrArg (· ej) (h1.mul ((hφ.differentiable one_ne_zero x).hasFDerivAt)).fderiv
      dsimp only [Pi.mul_def] at h3 ⊢
      simp only [add_apply, smul_apply, smul_eq_mul] at h3; linarith
    have hi1 : Integrable (fun x ↦ derivRem n j x * φ x) :=
      ((contDiff_derivRem n j).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4))
          (support_derivRem_subset n j)).mul_right)
    have hi2 : Integrable (fun x ↦ cutNewt n x * fderiv ℝ φ x ej) :=
      ((_root_.TauCeti.locallyIntegrable_newtonianKernel n
        ).integrable_smul_left_of_hasCompactSupport
        ((bump n).continuous.mul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        ((bump n).hasCompactSupport.mul_right)).congr (Eventually.of_forall fun _ ↦ by
          simp only [cutNewt, Pi.mul_apply, smul_eq_mul]; ring)
    have hi3 : Integrable (fun x ↦ (cutFun n x * fderiv ℝ (newtK n) x ej) * φ x) :=
      (((_root_.TauCeti.locallyIntegrable_fderiv_newtonianKernel n
        ).integrable_smul_left_of_hasCompactSupport ((bump n).continuous.mul hφ.continuous)
        ((bump n).hasCompactSupport.mul_right)).apply_continuousLinearMap ej).congr
        (Eventually.of_forall fun _ ↦ by
          simp only [Pi.mul_apply]; rw [smul_apply, smul_eq_mul]; ring)
    have hsplit : ∫ x, newtK n x * fderiv ℝ (fun y ↦ cutFun n y * φ y) x ej =
        (∫ x, derivRem n j x * φ x) + ∫ x, cutNewt n x * fderiv ℝ φ x ej := by
      rw [← integral_add hi1 hi2]
      exact congrArg (integral _) (funext fun x ↦ by
        rw [hfderiv x]; dsimp [derivRem, cutNewt, ej]; ring)
    have hlhs : ∫ x, gradCut n j x * φ x = (∫ x, derivRem n j x * φ x) +
        ∫ x, (cutFun n x * fderiv ℝ (newtK n) x ej) * φ x := by
      rw [← integral_add hi1 hi3]
      exact congrArg (integral _) (funext fun _ ↦ by dsimp [gradCut, derivRem, ej]; ring)
    have hrhs : ∫ x, fderiv ℝ (newtK n) x ej * (cutFun n x * φ x) =
        ∫ x, (cutFun n x * fderiv ℝ (newtK n) x ej) * φ x :=
      congrArg (integral _) (funext fun _ ↦ by ring)
    change ∫ x, newtK n x * fderiv ℝ (fun y ↦ cutFun n y * φ y) x ej =
      -∫ x, fderiv ℝ (newtK n) x ej * (cutFun n x * φ x) at hibp
    rw [hsplit, hrhs] at hibp; linarith
  let q := freqPhase ξ
  have hqe : q ej = -2 * Real.pi * (ξ j : ℝ) := by
    simp [q, freqPhase, ej, freqVec, EuclideanSpace.inner_single_right]
  have hcos_fd (x : Euc n) :
      fderiv ℝ (fun y ↦ Real.cos (q y)) x ej = 2 * Real.pi * (ξ j : ℝ) * Real.sin (q x) := by
    have happ :=
      congrArg (· ej) ((Real.hasDerivAt_cos (q x)).comp_hasFDerivAt x q.hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ Real.cos (q y)) x ej = ((-Real.sin (q x)) • q) ej at happ
    rw [smul_apply, smul_eq_mul, hqe] at happ; linarith
  have hsin_fd (x : Euc n) :
      fderiv ℝ (fun y ↦ Real.sin (q y)) x ej = -2 * Real.pi * (ξ j : ℝ) * Real.cos (q x) := by
    have happ :=
      congrArg (· ej) ((Real.hasDerivAt_sin (q x)).comp_hasFDerivAt x q.hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ Real.sin (q y)) x ej = (Real.cos (q x) • q) ej at happ
    rw [smul_apply, smul_eq_mul, hqe] at happ; linarith
  have hre' : (∫ x, gradCut n j x * Real.cos (q x)) =
      -(2 * Real.pi * (ξ j : ℝ)) * ∫ x, cutNewt n x * Real.sin (q x) := by
    rw [hibp_real (fun y ↦ Real.cos (q y)) (Real.contDiff_cos.comp q.contDiff)]
    simp_rw [hcos_fd]
    rw [show (fun x ↦ cutNewt n x * (2 * Real.pi * (ξ j : ℝ) * Real.sin (q x))) =
      fun x ↦ (2 * Real.pi * (ξ j : ℝ)) * (cutNewt n x * Real.sin (q x))
      from funext fun _ ↦ by ring, integral_const_mul]; ring
  have him' : (∫ x, gradCut n j x * Real.sin (q x)) =
      (2 * Real.pi * (ξ j : ℝ)) * ∫ x, cutNewt n x * Real.cos (q x) := by
    rw [hibp_real (fun y ↦ Real.sin (q y)) (Real.contDiff_sin.comp q.contDiff)]
    simp_rw [hsin_fd]
    rw [show (fun x ↦ cutNewt n x * (-2 * Real.pi * (ξ j : ℝ) * Real.cos (q x))) =
      fun x ↦ -(2 * Real.pi * (ξ j : ℝ)) * (cutNewt n x * Real.cos (q x))
      from funext fun _ ↦ by ring, integral_const_mul]; ring
  rw [mFourierCoeff_perSupp_eq_re_im (support_gradCut_subset n j) (integrable_gradCut n j) ξ,
    mFourierCoeff_perSupp_eq_re_im (support_cutNewt_subset n) (integrable_cutNewt n) ξ]
  change ((∫ x, gradCut n j x * Real.cos (q x) : ℝ) : ℂ) +
      ((∫ x, gradCut n j x * Real.sin (q x) : ℝ) : ℂ) * Complex.I =
    2 * Real.pi * Complex.I * (ξ j : ℂ) * (((∫ x, cutNewt n x * Real.cos (q x) : ℝ) : ℂ) +
      ((∫ x, cutNewt n x * Real.sin (q x) : ℝ) : ℂ) * Complex.I)
  rw [hre', him']; apply Complex.ext <;> simp

private theorem four_pi_sq_mul_mFourierCoeff_cutNewt {n : ℕ} (hn : 3 ≤ n) (ξ : Fin n → ℤ) :
    4 * (Real.pi : ℂ) ^ 2 * (waveNormSq ξ : ℂ) * mFourierCoeff (cOf (perSupp (cutNewt n))) ξ =
      1 + mFourierCoeff (cOf (perSupp (lapRem n))) ξ - 4 * Real.pi * Complex.I *
        ∑ m : Fin n, (ξ m : ℂ) * mFourierCoeff (cOf (perSupp (derivRem n m))) ξ := by
  let q := freqPhase ξ; let w := freqVec ξ
  have hη0 : cutFun n 0 = 1 :=
    (bump n).one_of_mem_closedBall (mem_closedBall_self (bump n).rIn_pos.le)
  have hintC := integrable_cutNewt n; have hintS0 := integrable_lapRem n
  have hintSm := integrable_derivRem n
  have hfd_w (x : Euc n) : fderiv ℝ (cutFun n) x w =
      -2 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) * fderiv ℝ (cutFun n) x (eUnit m) := by
    rw [show w = freqVec ξ from rfl, freqVec_eq_sum_single, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]; ring
  have hphase (c : ℝ) :
      -(4 * Real.pi ^ 2 * waveNormSq ξ) * (∫ x, cutNewt n x * Real.cos (q x + c)) +
        (∫ x, lapRem n x * Real.cos (q x + c)) + 4 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) *
          (∫ x, derivRem n m x * Real.sin (q x + c)) = -Real.cos c := by
    let qc : Euc n → ℝ := fun y ↦ q y + c
    have hqc_cd : ContDiff ℝ 2 qc := q.contDiff.add contDiff_const
    have hqc_fd (x : Euc n) : HasFDerivAt qc q x := q.hasFDerivAt.add_const c
    have hgrad_qc (x : Euc n) : ∇ qc x = w :=
      (hasGradientAt_iff_hasFDerivAt.mpr (hqc_fd x)).gradient
    have hlap_qc (x : Euc n) : laplacian qc x = 0 := by
      rw [_root_.TauCeti.laplacian_eq_traceL, show fderiv ℝ qc = fun _ ↦ q from
        funext fun y ↦ (hqc_fd y).fderiv]; simp
    have hlap_cos (x : Euc n) :
        laplacian (Real.cos ∘ qc) x = -(4 * Real.pi ^ 2 * waveNormSq ξ) * Real.cos (qc x) := by
      have hd1 : deriv Real.cos = fun y ↦ -Real.sin y :=
        funext fun y ↦ (Real.hasDerivAt_cos y).deriv
      have hd2 : deriv (deriv Real.cos) (qc x) = -Real.cos (qc x) := by
        rw [hd1]; exact ((Real.hasDerivAt_sin (qc x)).neg).deriv
      rw [Real.contDiff_cos.contDiffAt.laplacian_comp hqc_cd.contDiffAt, hgrad_qc, hlap_qc,
        norm_sq_freqVec, hd2]; ring
    have hgrad_cos (x : Euc n) : ∇ (Real.cos ∘ qc) x = (-Real.sin (qc x)) • w :=
      HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.mpr <|
        ((Real.hasDerivAt_cos (qc x)).comp_hasFDerivAt x (hqc_fd x)).congr_fderiv
          (by ext y; simp [q, freqPhase, w])
    have hlap_mul (x : Euc n) :
        laplacian (fun y ↦ cutFun n y * Real.cos (qc y)) x * newtK n x =
          -(4 * Real.pi ^ 2 * waveNormSq ξ) * (cutNewt n x * Real.cos (qc x)) +
            lapRem n x * Real.cos (qc x) +
            4 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) * (derivRem n m x * Real.sin (qc x)) := by
      have hmul := (((bump n).contDiff (n := 2)).contDiffAt).laplacian_fun_mul
        ((Real.contDiff_cos.comp hqc_cd).contDiffAt (x := x))
      have hmid : 2 * (-Real.sin (qc x) *
          (-2 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) * fderiv ℝ (cutFun n) x (eUnit m))) * newtK n x =
          4 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) * (derivRem n m x * Real.sin (qc x)) := by
        have h1 : 2 * (-Real.sin (qc x) *
            (-2 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) * fderiv ℝ (cutFun n) x (eUnit m))) * newtK n x =
            4 * Real.pi * ((∑ m : Fin n, (ξ m : ℝ) * fderiv ℝ (cutFun n) x (eUnit m)) *
              (newtK n x * Real.sin (qc x))) := by ring
        rw [h1, Finset.sum_mul]
        exact congrArg (4 * Real.pi * ·)
          (Finset.sum_congr rfl fun _ _ ↦ by dsimp only [derivRem]; ring)
      change laplacian (fun y ↦ cutFun n y * (Real.cos ∘ qc) y) x * newtK n x = _
      rw [hmul, hlap_cos, hgrad_cos, real_inner_smul_right, inner_gradient_left, hfd_w]
      dsimp only [cutNewt, lapRem, Function.comp_apply]; linear_combination hmid
    have hint_tot : ∫ x, laplacian (fun y ↦ cutFun n y * Real.cos (qc y)) x * newtK n x =
        -Real.cos c := by
      simpa [qc, hη0] using
        _root_.TauCeti.integral_laplacian_mul_newtonianKernel (by omega) (by omega)
          (f := fun y ↦ cutFun n y * Real.cos (qc y))
          (((bump n).contDiff (n := 2)).mul (Real.contDiff_cos.comp hqc_cd))
          ((bump n).hasCompactSupport.mul_right)
    have hiA := (integrable_mul_cos_shift hintC ξ c).const_mul (-(4 * Real.pi ^ 2 * waveNormSq ξ))
    have hiB := integrable_mul_cos_shift hintS0 ξ c
    have hiS : Integrable (fun x ↦ ∑ m : Fin n, (ξ m : ℝ) * (derivRem n m x * Real.sin (qc x))) :=
      integrable_finsetSum Finset.univ fun m _ ↦
        (integrable_mul_sin_shift (hintSm m) ξ c).const_mul _
    have hsplit1 := integral_add (hiA.add hiB) (hiS.const_mul (4 * Real.pi))
    have hsplit2 := integral_add hiA hiB; simp only [Pi.add_apply] at hsplit1 hsplit2
    rw [← hint_tot, funext hlap_mul, hsplit1, hsplit2, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun m _ ↦
        (integrable_mul_sin_shift (hintSm m) ξ c).const_mul _]
    simp_rw [integral_const_mul]; rfl
  have hre_split := hphase 0; simp only [add_zero, Real.cos_zero] at hre_split
  have him_raw := hphase (-(Real.pi / 2))
  have hcs (y : ℝ) : Real.cos (y + -(Real.pi / 2)) = Real.sin y ∧
      Real.sin (y + -(Real.pi / 2)) = -Real.cos y := by
    rw [← sub_eq_add_neg]; exact ⟨Real.cos_sub_pi_div_two y, Real.sin_sub_pi_div_two y⟩
  simp only [fun y ↦ (hcs y).1, fun y ↦ (hcs y).2, mul_neg, integral_neg, Real.cos_neg,
    Real.cos_pi_div_two, neg_zero, Finset.sum_neg_distrib] at him_raw
  rw [mFourierCoeff_perSupp_eq_re_im (support_cutNewt_subset n) hintC ξ,
    mFourierCoeff_perSupp_eq_re_im (support_lapRem_subset n) hintS0 ξ]
  have hsum_eq : (∑ m : Fin n, (ξ m : ℂ) * mFourierCoeff (cOf (perSupp (derivRem n m))) ξ) =
      ((∑ m : Fin n, (ξ m : ℝ) * ∫ x, derivRem n m x * Real.cos (q x) : ℝ) : ℂ) +
        ((∑ m : Fin n, (ξ m : ℝ) * ∫ x, derivRem n m x * Real.sin (q x) : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [mFourierCoeff_perSupp_eq_re_im (support_derivRem_subset n m) (hintSm m) ξ]; ring
  have hAc : (4 * Real.pi ^ 2 * waveNormSq ξ) * (∫ x, cutNewt n x * Real.cos (q x)) =
      1 + (∫ x, lapRem n x * Real.cos (q x)) +
        4 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) * ∫ x, derivRem n m x * Real.sin (q x) := by linarith
  have hAs : (4 * Real.pi ^ 2 * waveNormSq ξ) * (∫ x, cutNewt n x * Real.sin (q x)) =
      (∫ x, lapRem n x * Real.sin (q x)) -
        4 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) * ∫ x, derivRem n m x * Real.cos (q x) := by linarith
  rw [hsum_eq]
  have hAc' := congrArg (Complex.ofReal : ℝ → ℂ) hAc
  have hAs' := congrArg (Complex.ofReal : ℝ → ℂ) hAs
  push_cast at hAc' hAs' ⊢
  linear_combination hAc' + Complex.I * hAs' + 4 * (Real.pi : ℂ) *
    (∑ m : Fin n, (ξ m : ℂ) * ((∫ x, derivRem n m x * Real.sin (q x) : ℝ) : ℂ)) * Complex.I_mul_I

end KernelConstruction

/-! ### 3. Periodized Newtonian Divergence Potential and Boundedness -/

section PotentialConstruction

private abbrev TorusLp (n : ℕ) (p : ℝ≥0∞) := Lp ℝ p (volume : Measure (UnitAddTorus (Fin n)))

private theorem mFourierCoeff_ofReal_congr_ae {n : ℕ} {f₁ f₂ : Torus n → ℝ}
    (h : f₁ =ᵐ[volume] f₂) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (f₁ z : ℂ)) ξ = mFourierCoeff (fun z ↦ (f₂ z : ℂ)) ξ := by
  rw [_root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    _root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hz ↦ by dsimp only; rw [hz])

private theorem mFourierCoeff_lp_add {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f₁ f₂ : TorusLp n p) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (((f₁ + f₂ : TorusLp n p) z : ℝ) : ℂ)) ξ =
      mFourierCoeff (fun z ↦ (f₁ z : ℂ)) ξ + mFourierCoeff (fun z ↦ (f₂ z : ℂ)) ξ := by
  have hi₁ : Integrable (fun z ↦ (f₁ z : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp ((Lp.memLp f₁).integrable Fact.out)
  have hi₂ : Integrable (fun z ↦ (f₂ z : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp ((Lp.memLp f₂).integrable Fact.out)
  rw [mFourierCoeff_ofReal_congr_ae (Lp.coeFn_add f₁ f₂) ξ,
    show (fun z : Torus n ↦ (((⇑f₁ + ⇑f₂) z : ℝ) : ℂ)) =
      (fun z ↦ (f₁ z : ℂ)) + fun z ↦ (f₂ z : ℂ) from funext fun _ ↦ Complex.ofReal_add _ _,
    mFourierCoeff_add hi₁ hi₂]

private theorem mFourierCoeff_lp_smul {n : ℕ} {p : ℝ≥0∞} (r : ℝ)
    (f : TorusLp n p) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (((r • f : TorusLp n p) z : ℝ) : ℂ)) ξ =
      (r : ℂ) * mFourierCoeff (fun z ↦ (f z : ℂ)) ξ := by
  rw [mFourierCoeff_ofReal_congr_ae (Lp.coeFn_smul r f) ξ,
    show (fun z : Torus n ↦ (((r • ⇑f) z : ℝ) : ℂ)) =
      (r : ℂ) • fun z ↦ (f z : ℂ) from funext fun _ ↦ Complex.ofReal_mul _ _,
    mFourierCoeff_smul, smul_eq_mul]

private theorem mFourierCoeff_lp_finsetSum {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*}
    (s : Finset ι) (F : ι → TorusLp n p) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (((∑ i ∈ s, F i : TorusLp n p) z : ℝ) : ℂ)) ξ =
      ∑ i ∈ s, mFourierCoeff (fun z ↦ (F i z : ℂ)) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      mFourierCoeff_ofReal_congr_ae (Lp.coeFn_zero ℝ p volume) ξ]
    simp [_root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mFourierCoeff_lp_add, ih]

private def perGradK (n : ℕ) (j : Fin n) : Torus n → ℝ := perSupp (gradCut n j)

private theorem integrable_perGradK {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    Integrable (perGradK n j) volume :=
  integrable_perSupp (measurable_gradCut hn j) (integrable_gradCut n j)

private abbrev gradConv (n : ℕ) (j : Fin n) (h : Torus n → ℝ) : Torus n → ℝ :=
  perGradK n j ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h

private theorem mFourierCoeff_gradConv {n : ℕ} (hn : 3 ≤ n) (j : Fin n)
    {h : Torus n → ℝ} (hh : Integrable h volume) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (gradConv n j h z : ℂ)) ξ =
      mFourierCoeff (fun z ↦ (perGradK n j z : ℂ)) ξ * mFourierCoeff (fun z ↦ (h z : ℂ)) ξ := by
  let kξ : Torus n → ℂ := fun t ↦ mFourier (-ξ) t * (perGradK n j t : ℂ)
  let hξ : Torus n → ℂ := fun w ↦ mFourier (-ξ) w * (h w : ℂ)
  have hk_int := integrable_perGradK hn j
  have hkξ : Integrable kξ volume := (Complex.ofRealCLM.integrable_comp hk_int).bdd_mul
    (mFourier (-ξ)).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (norm_mFourier_apply _ z).le)
  have hhξ : Integrable hξ volume := (Complex.ofRealCLM.integrable_comp hh).bdd_mul
    (mFourier (-ξ)).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (norm_mFourier_apply _ z).le)
  have hae : (fun z : Torus n ↦ mFourier (-ξ) z • (gradConv n j h z : ℂ)) =ᵐ[volume]
      fun z ↦ (kξ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] hξ) z := by
    refine (hk_int.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hh).mono fun z hz ↦ ?_
    have hzi : Integrable (fun t ↦ perGradK n j t * h (z - t)) volume := hz.integrable
    dsimp only [gradConv]; rw [convolution_mul, convolution_mul, smul_eq_mul]
    change mFourier (-ξ) z * Complex.ofRealCLM (∫ t, perGradK n j t * h (z - t)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hzi, ← integral_const_mul]
    refine congrArg (integral volume) (funext fun t ↦ ?_)
    have hexp : mFourier (-ξ) z = mFourier (-ξ) t * mFourier (-ξ) (z - t) := by
      rw [← mFourier_apply_add (-ξ) t (z - t), add_sub_cancel]
    simp only [kξ, hξ, Complex.ofRealCLM_apply, Complex.ofReal_mul, hexp]; ring
  rw [_root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    _root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    _root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    integral_congr_ae hae, integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hkξ hhξ]
  simp [kξ, hξ, smul_eq_mul]

private theorem lintegral_doubleCube_le {n : ℕ} (g : Torus n → ℝ≥0∞) :
    ∫⁻ y in doubleCube n, g (torusProj n y.ofLp) ≤ (2 : ℝ≥0∞) ^ n * ∫⁻ z : Torus n, g z := by
  classical
  let I2 : Finset ℤ := {-1, 0}
  let T : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ I2
  let tile (m : Fin n → ℤ) : Set (Euc n) :=
    {y | ∀ i : Fin n, y.ofLp i ∈ Ioc (m i : ℝ) ((m i : ℝ) + 1)}
  have hsub : doubleCube n ⊆ ⋃ m ∈ T, tile m := by
    intro y hy
    have hcoord (i : Fin n) : ∃ k ∈ I2, y.ofLp i ∈ Ioc (k : ℝ) ((k : ℝ) + 1) := by
      have hi := hy i
      by_cases h0 : y.ofLp i ≤ 0
      · refine ⟨-1, by simp [I2], ?_⟩; push_cast; exact ⟨hi.1, by linarith⟩
      · refine ⟨0, by simp [I2], ?_⟩; push_cast; exact ⟨by linarith, by linarith [hi.2]⟩
    choose m hm_mem hm_in using hcoord
    exact mem_biUnion (Fintype.mem_piFinset.mpr hm_mem) hm_in
  have hcard : (T.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n := by
    have hc2 : I2.card ≤ 2 := by decide
    have hT : T.card ≤ 2 ^ n := by
      rw [Fintype.card_piFinset_const]; exact Nat.pow_le_pow_left hc2 n
    exact_mod_cast hT
  calc ∫⁻ y in doubleCube n, g (torusProj n y.ofLp)
      ≤ ∫⁻ y in ⋃ m ∈ T, tile m, g (torusProj n y.ofLp) := lintegral_mono_set hsub
    _ ≤ ∑ m ∈ T, ∫⁻ y in tile m, g (torusProj n y.ofLp) :=
        _root_.TauCeti.lintegral_biUnion_finset_le T tile _
    _ = ∑ _m ∈ T, ∫⁻ z : Torus n, g z :=
        Finset.sum_congr rfl fun m _ ↦ lintegral_preimage_euclid_shift g (fun i ↦ (m i : ℝ))
    _ = (T.card : ℝ≥0∞) * ∫⁻ z : Torus n, g z := by simp
    _ ≤ (2 : ℝ≥0∞) ^ n * ∫⁻ z : Torus n, g z := by gcongr

private theorem gradConv_proj_eq_euclid {n : ℕ} (j : Fin n) (h₀ : Torus n → ℝ)
    {x : Euc n} (hx : x ∈ signedCube n) :
    gradConv n j h₀ (torusProj n x.ofLp) =
      ∫ y : Euc n, gradCut n j (x - y) *
        (doubleCube n).indicator (fun w ↦ h₀ (torusProj n w.ofLp)) y := by
  dsimp only [gradConv]
  rw [convolution_mul, ← integral_preimage_euclid_shift _ (signedBase n),
    show {u : Euc n | ∀ i, u.ofLp i ∈ Ioc (signedBase n i) (signedBase n i + 1)} = signedCube n
      from rfl]
  have hcongr : ∫ u in signedCube n,
      perGradK n j (torusProj n u.ofLp) * h₀ (torusProj n x.ofLp - torusProj n u.ofLp) =
      ∫ u in signedCube n, gradCut n j u * h₀ (torusProj n (x - u).ofLp) :=
    setIntegral_congr_fun (measurableSet_signedCube n) fun u hu ↦ by
      have hsub : torusProj n x.ofLp - torusProj n u.ofLp = torusProj n (x - u).ofLp := by
        ext i; simp [torusProj]
      dsimp only [perGradK, perSupp]; rw [signedRep_proj_of_mem hu, WithLp.toLp_ofLp, hsub]
  rw [hcongr, setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
    have h0 : gradCut n j u = 0 := by
      by_contra hne
      exact hu (closedBall_quarter_subset_signedCube n (support_gradCut_subset n j hne))
    rw [h0, zero_mul],
    ← integral_sub_left_eq_self (fun u : Euc n ↦ gradCut n j u * h₀ (torusProj n (x - u).ofLp))
      (volume : Measure (Euc n)) x]
  refine congrArg (integral _) (funext fun y ↦ ?_)
  rw [sub_sub_cancel x y]
  by_cases hK : gradCut n j (x - y) = 0
  · simp [hK]
  · have hball := support_gradCut_subset n j hK
    rw [mem_closedBall, dist_zero_right] at hball
    have hy_mem : y ∈ doubleCube n := fun i ↦ by
      have hdiff : |(x - y).ofLp i| ≤ 1 / 4 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - y) i).trans hball
      rw [WithLp.ofLp_sub, Pi.sub_apply, abs_le] at hdiff
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    simp [Set.indicator_of_mem hy_mem]

private theorem exists_eLpNorm_gradConv_le {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : TorusLp n (torusDualCritExp n),
      MemLp (gradConv n j h) (torusPressureExp n) volume ∧
        eLpNorm (gradConv n j h) (torusPressureExp n) volume ≤ C * ‖h‖ₑ := by
  let μE : Measure (Euc n) := volume
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp_nn : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := div_nonneg (by positivity) (by linarith)
  have hq_nn : 0 ≤ (n : ℝ) / ((n : ℝ) - 2) := div_nonneg (by positivity) (by linarith)
  let pNN : ℝ≥0 := ⟨(n : ℝ) / ((n : ℝ) - 1), hp_nn⟩
  let qNN : ℝ≥0 := ⟨(n : ℝ) / ((n : ℝ) - 2), hq_nn⟩
  have hp_coe : (pNN : ℝ≥0∞) = torusDualCritExp n := (ENNReal.ofReal_eq_coe_nnreal hp_nn).symm
  have hq_coe : (qNN : ℝ≥0∞) = torusPressureExp n := (ENNReal.ofReal_eq_coe_nnreal hq_nn).symm
  have hp1 : 1 < pNN := NNReal.coe_lt_coe.1 (one_lt_torusDualCritExp_real (by omega))
  have hqp : (qNN : ℝ)⁻¹ = (pNN : ℝ)⁻¹ - 1 / (Module.finrank ℝ (Euc n) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    change ((n : ℝ) / ((n : ℝ) - 2))⁻¹ = ((n : ℝ) / ((n : ℝ) - 1))⁻¹ - 1 / (n : ℝ)
    rw [inv_div, inv_div]; field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
  obtain ⟨C_HLS, hHLS⟩ := _root_.TauCeti.exists_eLpNorm_rieszPotential_le
    (E := Euc n) (F := ℝ) μE zero_lt_one hp1 hqp
  obtain ⟨C_K, hCK0, hCK⟩ := exists_norm_gradCut_le hn j
  have hp0 := torusDualCritExp_ne_zero (by omega : 2 ≤ n)
  have hp_top := torusDualCritExp_ne_top n
  have hq0 := torusPressureExp_ne_zero hn
  have hq_top := torusPressureExp_ne_top n
  have hp_pos : 0 < (torusDualCritExp n).toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < (torusPressureExp n).toReal := ENNReal.toReal_pos hq0 hq_top
  let factor : ℝ≥0∞ := ‖C_K‖ₑ * (C_HLS : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n) ^ (torusDualCritExp n).toReal⁻¹
  refine ⟨factor, by finiteness, fun h ↦ ?_⟩
  have hconv_meas : AEStronglyMeasurable (gradConv n j h) volume :=
    (integrable_perGradK hn j).aestronglyMeasurable.convolution
      (ContinuousLinearMap.mul ℝ ℝ) (Lp.aestronglyMeasurable h)
  let h₀ : Torus n → ℝ := (Lp.aestronglyMeasurable h).mk h
  have hh₀_ae : (h : Torus n → ℝ) =ᵐ[volume] h₀ := (Lp.aestronglyMeasurable h).ae_eq_mk
  have hh₀_meas : Measurable h₀ := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  have hconv_eq : gradConv n j h = gradConv n j h₀ :=
    convolution_congr (ContinuousLinearMap.mul ℝ ℝ) ae_eq_rfl hh₀_ae
  have hproj_meas : Measurable (fun y : Euc n ↦ torusProj n y.ofLp) :=
    (continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i)).measurable.comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
  let H₀ : Euc n → ℝ := (doubleCube n).indicator (fun y ↦ h₀ (torusProj n y.ofLp))
  have hH₀_meas : AEStronglyMeasurable H₀ μE :=
    ((hh₀_meas.comp hproj_meas).indicator (measurableSet_doubleCube n)).aestronglyMeasurable
  have hH₀_bound : eLpNorm H₀ pNN μE ≤
      ((2 : ℝ≥0∞) ^ n) ^ (torusDualCritExp n).toReal⁻¹ * ‖h‖ₑ := by
    rw [hp_coe, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hH₀_meas, Lp.eNorm_def,
      eLpNorm_congr_ae hh₀_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hh₀_meas.aestronglyMeasurable, one_div,
      ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp_pos.le)]
    refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hp_pos.le)
    have hind : (fun y : Euc n ↦ ‖H₀ y‖ₑ ^ (torusDualCritExp n).toReal) =
        (doubleCube n).indicator
          (fun y ↦ ‖h₀ (torusProj n y.ofLp)‖ₑ ^ (torusDualCritExp n).toReal) := by
      ext y; by_cases hy : y ∈ doubleCube n <;> simp [H₀, hy, ENNReal.zero_rpow_of_pos hp_pos]
    rw [show μE = volume from rfl, hind, lintegral_indicator (measurableSet_doubleCube n)]
    exact lintegral_doubleCube_le (n := n) (fun z ↦ ‖h₀ z‖ₑ ^ (torusDualCritExp n).toReal)
  have hpoint (x : Euc n) (hx : x ∈ signedCube n) :
      ‖gradConv n j h₀ (torusProj n x.ofLp)‖ₑ ≤
        ‖C_K‖ₑ * _root_.TauCeti.rieszPotential μE 1 H₀ x := by
    have : Nontrivial (Euc n) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    rw [gradConv_proj_eq_euclid j h₀ hx, _root_.TauCeti.rieszPotential_def,
      ← lintegral_const_mul' _ _ (by finiteness)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    have hne_ae : ∀ᵐ y ∂μE, y ≠ x := by
      rw [ae_iff, show {y : Euc n | ¬y ≠ x} = {x} by ext y; simp]; exact measure_singleton x
    refine hne_ae.mono fun y hyx ↦ ?_
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
    rw [eNorm_mul, finrank_euclideanSpace_fin, ← mul_assoc]; gcongr
    have he : ‖gradCut n j (x - y)‖ₑ ≤ ENNReal.ofReal (C_K * ‖x - y‖ ^ (1 - (n : ℝ))) := by
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hCK _)
    exact he.trans_eq (by
      rw [ENNReal.ofReal_mul hCK0, Real.eNorm_of_nonneg hCK0, ← ENNReal.ofReal_rpow_of_pos hpos,
        ← Real.eNorm_of_nonneg hpos.le, eNorm_norm])
  have heLp : eLpNorm (gradConv n j h) (torusPressureExp n) volume ≤ factor * ‖h‖ₑ := by
    have hriesz_meas := _root_.TauCeti.aemeasurable_rieszPotential
      (α := 1) (μ := μE) hH₀_meas.eNorm
    have hconv₀_meas : AEStronglyMeasurable (gradConv n j h₀) volume := hconv_eq ▸ hconv_meas
    have h1 : eLpNorm (gradConv n j h₀) (torusPressureExp n) volume ≤
        ‖C_K‖ₑ * eLpNorm (_root_.TauCeti.rieszPotential μE 1 H₀) qNN μE := by
      rw [hq_coe, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hconv₀_meas,
        _root_.TauCeti.eLpNorm_eq_lintegral_rpow hq0 hq_top hriesz_meas, one_div]
      have hlin : ∫⁻ z : Torus n, ‖gradConv n j h₀ z‖ₑ ^ (torusPressureExp n).toReal ≤
          (‖C_K‖ₑ ^ (torusPressureExp n).toReal) * ∫⁻ x,
            (_root_.TauCeti.rieszPotential μE 1 H₀ x) ^ (torusPressureExp n).toReal ∂μE := by
        rw [← lintegral_preimage_euclid_shift _ (signedBase n),
          show {x : Euc n | ∀ i, x.ofLp i ∈ Ioc (signedBase n i) (signedBase n i + 1)} =
            signedCube n from rfl, ← lintegral_const_mul' _ _ (by finiteness)]
        refine (setLIntegral_mono' (measurableSet_signedCube n) fun x hx ↦ ?_).trans
          (setLIntegral_le_lintegral (signedCube n) _)
        exact (ENNReal.rpow_le_rpow (hpoint x hx) hq_pos.le).trans_eq
          (ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le)
      refine (ENNReal.rpow_le_rpow hlin (inv_nonneg.2 hq_pos.le)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq_pos.le),
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]
    rw [hconv_eq]
    calc eLpNorm (gradConv n j h₀) (torusPressureExp n) volume
        ≤ ‖C_K‖ₑ * eLpNorm (_root_.TauCeti.rieszPotential μE 1 H₀) qNN μE := h1
      _ ≤ ‖C_K‖ₑ * ((C_HLS : ℝ≥0∞) * eLpNorm H₀ pNN μE) := by gcongr; exact hHLS H₀
      _ ≤ ‖C_K‖ₑ * ((C_HLS : ℝ≥0∞) *
            (((2 : ℝ≥0∞) ^ n) ^ (torusDualCritExp n).toReal⁻¹ * ‖h‖ₑ)) := by gcongr
      _ = factor * ‖h‖ₑ := by simp [factor, mul_assoc]
  have htop : factor * ‖h‖ₑ < ∞ := by
    rw [Lp.eNorm_def]; exact ENNReal.mul_lt_top (by finiteness) (Lp.eLpNorm_lt_top h)
  exact ⟨memLp_iff.mpr (heLp.trans_lt htop), heLp⟩

private theorem memLp_gradConv {n : ℕ} (hn : 3 ≤ n) (j : Fin n)
    (h : TorusLp n (torusDualCritExp n)) :
    MemLp (gradConv n j h) (torusPressureExp n) volume :=
  ((exists_eLpNorm_gradConv_le hn j).choose_spec.2 h).1

private def singularConvCLM {n : ℕ} (hn : 3 ≤ n) [Fact (1 ≤ torusDualCritExp n)]
    [Fact (1 ≤ torusPressureExp n)] (j : Fin n) :
    TorusLp n (torusDualCritExp n) →L[ℝ] TorusLp n (torusPressureExp n) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_gradConv hn j h).toLp (gradConv n j h)
      map_add' := fun h₁ h₂ ↦ by
        rw [Lp.ext_iff]
        have hk := integrable_perGradK hn j
        have hi₁ := (Lp.memLp h₁).integrable Fact.out
        have hi₂ := (Lp.memLp h₂).integrable Fact.out
        have hadd_eq : gradConv n j (h₁ + h₂ : TorusLp n _) = gradConv n j (⇑h₁ + ⇑h₂) :=
          convolution_congr (ContinuousLinearMap.mul ℝ ℝ) ae_eq_rfl (Lp.coeFn_add h₁ h₂)
        have hae_add : (fun z ↦ gradConv n j (⇑h₁ + ⇑h₂) z) =ᵐ[volume]
            fun z ↦ gradConv n j h₁ z + gradConv n j h₂ z :=
          ((hk.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hi₁).and
            (hk.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hi₂)).mono
            fun _ ⟨hz₁, hz₂⟩ ↦ hz₁.distrib_add hz₂
        exact ((memLp_gradConv hn j (h₁ + h₂)).coeFn_toLp.trans (hadd_eq ▸ hae_add)).trans
          (((memLp_gradConv hn j h₁).coeFn_toLp.add
            (memLp_gradConv hn j h₂).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
      map_smul' := fun r h ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        have hsmul_eq : gradConv n j (r • h : TorusLp n _) = r • gradConv n j h :=
          (convolution_congr (ContinuousLinearMap.mul ℝ ℝ) ae_eq_rfl (Lp.coeFn_smul r h)).trans
            convolution_smul
        exact ((memLp_gradConv hn j (r • h)).coeFn_toLp.trans
          (EventuallyEq.of_eq hsmul_eq)).trans
          (((memLp_gradConv hn j h).coeFn_toLp.const_smul r).symm.trans
            (Lp.coeFn_smul r _).symm) }
    (exists_eLpNorm_gradConv_le hn j).choose.toReal fun h ↦ by
      change ‖(memLp_gradConv hn j h).toLp (gradConv n j h)‖ ≤ _
      rw [Lp.norm_toLp]
      have hspec := (exists_eLpNorm_gradConv_le hn j).choose_spec
      have hfin : (exists_eLpNorm_gradConv_le hn j).choose * ‖h‖ₑ ≠ ∞ := by
        rw [Lp.eNorm_def]; exact ENNReal.mul_ne_top hspec.1 (Lp.eLpNorm_ne_top h)
      refine (ENNReal.toReal_mono hfin (hspec.2 h).2).trans_eq ?_
      rw [ENNReal.toReal_mul, Lp.eNorm_def, ← Lp.norm_def]

private theorem mFourierCoeff_singularConvCLM {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)] (j : Fin n)
    (h : TorusLp n (torusDualCritExp n)) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (singularConvCLM hn j h z : ℂ)) ξ =
      mFourierCoeff (fun z ↦ (perGradK n j z : ℂ)) ξ * mFourierCoeff (fun z ↦ (h z : ℂ)) ξ := by
  change mFourierCoeff (fun z ↦ (((memLp_gradConv hn j h).toLp _ z : ℝ) : ℂ)) ξ = _
  rw [mFourierCoeff_ofReal_congr_ae (memLp_gradConv hn j h).coeFn_toLp ξ,
    mFourierCoeff_gradConv hn j ((Lp.memLp h).integrable Fact.out) ξ]

private theorem mFourierCoeff_real_neg {n : ℕ} {f : Torus n → ℝ} (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (f z : ℂ)) (-ξ) =
      starRingEnd ℂ (mFourierCoeff (fun z ↦ (f z : ℂ)) ξ) := by
  rw [_root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    _root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
  exact congrArg (integral volume) (funext fun _ ↦ by simp [smul_eq_mul, mFourier_neg])

private def remSym (n : ℕ) (j : Fin n) (ξ : Fin n → ℤ) : ℂ :=
  if ξ = 0 then 0 else (ξ j : ℂ) *
    (mFourierCoeff (fun z ↦ (perSupp (lapRem n) z : ℂ)) ξ -
      4 * Real.pi * Complex.I * ∑ m : Fin n, (ξ m : ℂ) *
        mFourierCoeff (fun z ↦ (perSupp (derivRem n m) z : ℂ)) ξ) /
    (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ))

private theorem remSym_zero (n : ℕ) (j : Fin n) : remSym n j 0 = 0 := by simp [remSym]

private theorem remSym_neg (n : ℕ) (j : Fin n) (ξ : Fin n → ℤ) :
    remSym n j (-ξ) = starRingEnd ℂ (remSym n j ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [remSym]
  · rw [remSym, remSym, ite_eq_right_iff.mpr fun h ↦ (neg_ne_zero.2 hξ h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hξ h).elim, map_div₀]
    have hnum : ((-ξ) j : ℂ) * (mFourierCoeff (fun z ↦ (perSupp (lapRem n) z : ℂ)) (-ξ) -
        4 * Real.pi * Complex.I * ∑ m : Fin n, ((-ξ) m : ℂ) *
          mFourierCoeff (fun z ↦ (perSupp (derivRem n m) z : ℂ)) (-ξ)) =
        -starRingEnd ℂ ((ξ j : ℂ) * (mFourierCoeff (fun z ↦ (perSupp (lapRem n) z : ℂ)) ξ -
          4 * Real.pi * Complex.I * ∑ m : Fin n, (ξ m : ℂ) *
            mFourierCoeff (fun z ↦ (perSupp (derivRem n m) z : ℂ)) ξ)) := by
      simp only [Pi.neg_apply, Int.cast_neg, mFourierCoeff_real_neg, neg_mul,
        Finset.sum_neg_distrib, map_mul, map_sub, map_sum, map_intCast, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]; ring
    have hden : (2 * (Real.pi : ℂ) * Complex.I * (waveNormSq (-ξ) : ℂ)) =
        -starRingEnd ℂ (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ)) := by
      simp only [waveNormSq_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hnum, hden, neg_div_neg_eq]

private theorem summable_norm_remSym (n : ℕ) (j : Fin n) :
    Summable fun ξ : Fin n → ℤ ↦ ‖remSym n j ξ‖ := by
  have hS0 := perSupp_mem_smoothFunctions (contDiff_lapRem n) (support_lapRem_subset n)
  have hSm (m : Fin n) :=
    perSupp_mem_smoothFunctions (contDiff_derivRem n m) (support_derivRem_subset n m)
  have hsum0 : Summable fun ξ : Fin n → ℤ ↦
      ‖mFourierCoeff (fun z ↦ (perSupp (lapRem n) z : ℂ)) ξ‖ := by
    simpa using _root_.TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hS0 zero_le_one 0
  have hsum_m (m : Fin n) :=
    _root_.TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow (hSm m) zero_le_one 1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_)
    (hsum0.add ((summable_sum (s := Finset.univ) fun m _ ↦ hsum_m m).mul_left (4 * Real.pi)))
  by_cases hξ : ξ = 0
  · subst hξ; rw [remSym_zero, norm_zero]; positivity
  · have hWpos : 0 < waveNormSq ξ := zero_lt_one.trans_le (waveNormSq_pos_of_ne_zero hξ)
    have hcoord_sq : (ξ j : ℝ) ^ 2 ≤ waveNormSq ξ := by
      rw [waveNormSq_def]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j)
    have hcoord_le : |(ξ j : ℝ)| ≤ 2 * Real.pi * waveNormSq ξ := by
      have h1 : |(ξ j : ℝ)| ≤ waveNormSq ξ := by
        by_cases h0 : ξ j = 0
        · simp [h0, hWpos.le]
        · have hge : (1 : ℝ) ≤ |(ξ j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
          nlinarith [sq_abs (ξ j : ℝ)]
      exact h1.trans (le_mul_of_one_le_left hWpos.le (by linarith [Real.two_le_pi]))
    have hfrac_le : ‖(ξ j : ℂ) / (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ))‖ ≤ 1 := by
      rw [norm_div, show (2 * (Real.pi : ℂ) * Complex.I * (waveNormSq ξ : ℂ)) =
          ((2 * Real.pi * waveNormSq ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_intCast, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hcoord_le (by positivity)
    have h2 : ‖4 * (Real.pi : ℂ) * Complex.I * ∑ m : Fin n, (ξ m : ℂ) *
        mFourierCoeff (fun z ↦ (perSupp (derivRem n m) z : ℂ)) ξ‖ ≤
        4 * Real.pi * ∑ m : Fin n,
          ‖mFourierCoeff (fun z ↦ (perSupp (derivRem n m) z : ℂ)) ξ‖ * (1 + 1 * ‖ξ‖) ^ 1 := by
      rw [mul_assoc (4 * (Real.pi : ℂ)) Complex.I, ← mul_assoc,
        show (4 : ℂ) * (Real.pi : ℂ) * Complex.I = ((4 * Real.pi : ℝ) : ℂ) * Complex.I
          by push_cast; rfl,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by positivity)]
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, mul_comm,
        pow_one, one_mul]
      have h1 : |(ξ m : ℝ)| ≤ ‖ξ‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm ξ m
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have hnum_le : ‖mFourierCoeff (fun z ↦ (perSupp (lapRem n) z : ℂ)) ξ -
        4 * Real.pi * Complex.I * ∑ m : Fin n, (ξ m : ℂ) *
          mFourierCoeff (fun z ↦ (perSupp (derivRem n m) z : ℂ)) ξ‖ ≤
        ‖mFourierCoeff (fun z ↦ (perSupp (lapRem n) z : ℂ)) ξ‖ +
          4 * Real.pi * ∑ m : Fin n,
            ‖mFourierCoeff (fun z ↦ (perSupp (derivRem n m) z : ℂ)) ξ‖ * (1 + 1 * ‖ξ‖) ^ 1 :=
      (norm_sub_le _ _).trans (by gcongr)
    rw [remSym, ite_eq_right_iff.mpr fun h ↦ (hξ h).elim, mul_div_right_comm, norm_mul]
    exact (mul_le_mul hfrac_le hnum_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem norm_mFourierCoeff_lp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : TorusLp n p) (ξ : Fin n → ℤ) : ‖mFourierCoeff (fun z ↦ (h z : ℂ)) ξ‖ ≤ ‖h‖ := by
  rw [_root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine ((norm_integral_le_integral_norm _).trans_eq (congrArg (integral volume)
    (funext fun z ↦ by rw [norm_smul, norm_mFourier_apply, one_mul, Complex.norm_real]))).trans ?_
  simpa [measure_univ] using Lp.integral_norm_le_mul_norm h

private def remFun {n : ℕ} (j : Fin n)
    (h : TorusLp n (torusDualCritExp n)) (z : Torus n) : ℝ :=
  (∑' ξ : Fin n → ℤ, (remSym n j ξ * mFourierCoeff (fun w ↦ (h w : ℂ)) ξ) • mFourier ξ z).re

private theorem summable_remCoeff {n : ℕ} [Fact (1 ≤ torusDualCritExp n)] (j : Fin n)
    (h : TorusLp n (torusDualCritExp n)) :
    Summable fun ξ : Fin n → ℤ ↦ ‖remSym n j ξ * mFourierCoeff (fun w ↦ (h w : ℂ)) ξ‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun ξ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_mFourierCoeff_lp_le h ξ) (norm_nonneg _))
    ((summable_norm_remSym n j).mul_right ‖h‖)

private theorem ofReal_remFun {n : ℕ} (j : Fin n)
    (h : TorusLp n (torusDualCritExp n)) (z : Torus n) :
    (remFun j h z : ℂ) = ∑' ξ : Fin n → ℤ,
      (remSym n j ξ * mFourierCoeff (fun w ↦ (h w : ℂ)) ξ) • mFourier ξ z := by
  let S : ℂ := ∑' ξ : Fin n → ℤ,
    (remSym n j ξ * mFourierCoeff (fun w ↦ (h w : ℂ)) ξ) • mFourier ξ z
  suffices hconj : starRingEnd ℂ S = S from Complex.ext rfl (Complex.conj_eq_iff_im.1 hconj).symm
  dsimp only [S]; rw [Complex.conj_tsum]; symm
  refine (Equiv.tsum_eq (Equiv.neg (Fin n → ℤ)) _).symm.trans (tsum_congr fun ξ ↦ ?_)
  simp [Equiv.neg_apply, smul_eq_mul, remSym_neg, mFourierCoeff_real_neg, mFourier_neg]

private theorem continuous_remFun {n : ℕ} [Fact (1 ≤ torusDualCritExp n)] (j : Fin n)
    (h : TorusLp n (torusDualCritExp n)) : Continuous (remFun j h) :=
  Complex.continuous_re.comp <| continuous_tsum
    (fun ξ ↦ (mFourier ξ).continuous.const_smul
      (remSym n j ξ * mFourierCoeff (fun w ↦ (h w : ℂ)) ξ))
    (summable_remCoeff j h) fun _ _ ↦ by rw [norm_smul, norm_mFourier_apply, mul_one]

private theorem norm_remFun_le {n : ℕ} [Fact (1 ≤ torusDualCritExp n)] (j : Fin n)
    (h : TorusLp n (torusDualCritExp n)) (z : Torus n) :
    ‖remFun j h z‖ ≤ (∑' ξ : Fin n → ℤ, ‖remSym n j ξ‖) * ‖h‖ := by
  have hsum_norm : Summable fun ξ : Fin n → ℤ ↦
      ‖(remSym n j ξ * mFourierCoeff (fun w ↦ (h w : ℂ)) ξ) • mFourier ξ z‖ :=
    (summable_remCoeff j h).congr fun _ ↦ by rw [norm_smul, norm_mFourier_apply, mul_one]
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hsum_norm).trans ?_)
  exact (hsum_norm.tsum_le_tsum (fun ξ ↦ by
    rw [norm_smul, norm_mFourier_apply, mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_mFourierCoeff_lp_le h ξ) (norm_nonneg _))
    ((summable_norm_remSym n j).mul_right ‖h‖)).trans_eq tsum_mul_right

private theorem memLp_remFun {n : ℕ} [Fact (1 ≤ torusDualCritExp n)] (j : Fin n)
    (h : TorusLp n (torusDualCritExp n)) (q : ℝ≥0∞) : MemLp (remFun j h) q volume :=
  MemLp.of_bound (continuous_remFun j h).aestronglyMeasurable
    ((∑' ξ : Fin n → ℤ, ‖remSym n j ξ‖) * ‖h‖) (Eventually.of_forall (norm_remFun_le j h))

private def smoothRemCoordCLM {n : ℕ} [Fact (1 ≤ torusDualCritExp n)]
    [Fact (1 ≤ torusPressureExp n)] (j : Fin n) :
    TorusLp n (torusDualCritExp n) →L[ℝ] TorusLp n (torusPressureExp n) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_remFun j h (torusPressureExp n)).toLp (remFun j h)
      map_add' := fun h₁ h₂ ↦ by
        rw [Lp.ext_iff]
        refine ((memLp_remFun j (h₁ + h₂) (torusPressureExp n)).coeFn_toLp.trans ?_).trans
          (((memLp_remFun j h₁ (torusPressureExp n)).coeFn_toLp.add
            (memLp_remFun j h₂ (torusPressureExp n)).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
        refine Eventually.of_forall fun z ↦ Complex.ofReal_injective ?_
        have hs₁ := Summable.of_norm_bounded (summable_remCoeff j h₁)
          (f := fun ξ ↦ (remSym n j ξ * mFourierCoeff (fun w ↦ (h₁ w : ℂ)) ξ) • mFourier ξ z)
          fun _ ↦ by rw [norm_smul, norm_mFourier_apply, mul_one]
        have hs₂ := Summable.of_norm_bounded (summable_remCoeff j h₂)
          (f := fun ξ ↦ (remSym n j ξ * mFourierCoeff (fun w ↦ (h₂ w : ℂ)) ξ) • mFourier ξ z)
          fun _ ↦ by rw [norm_smul, norm_mFourier_apply, mul_one]
        dsimp only [Pi.add_apply]
        rw [Complex.ofReal_add, ofReal_remFun, ofReal_remFun, ofReal_remFun, ← hs₁.tsum_add hs₂]
        exact tsum_congr fun ξ ↦ by rw [mFourierCoeff_lp_add, mul_add, add_smul]
      map_smul' := fun r h ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        refine ((memLp_remFun j (r • h) (torusPressureExp n)).coeFn_toLp.trans ?_).trans
          (((memLp_remFun j h (torusPressureExp n)).coeFn_toLp.const_smul r).symm.trans
            (Lp.coeFn_smul r _).symm)
        refine Eventually.of_forall fun z ↦ Complex.ofReal_injective ?_
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [Complex.ofReal_mul, ofReal_remFun, ofReal_remFun, ← tsum_mul_left]
        exact tsum_congr fun ξ ↦ by rw [mFourierCoeff_lp_smul]; simp only [smul_eq_mul]; ring }
    (∑' ξ : Fin n → ℤ, ‖remSym n j ξ‖) fun h ↦ by
      have hM : 0 ≤ ∑' ξ : Fin n → ℤ, ‖remSym n j ξ‖ := tsum_nonneg fun _ ↦ norm_nonneg _
      have hb := Lp.norm_le_of_ae_bound
        (f := (memLp_remFun j h (torusPressureExp n)).toLp (remFun j h))
        (mul_nonneg hM (norm_nonneg h))
        ((memLp_remFun j h (torusPressureExp n)).coeFn_toLp.mono fun z hz ↦
          hz ▸ norm_remFun_le j h z)
      have huniv : (measureUnivNNReal (volume : Measure (Torus n)) : ℝ) = 1 := by
        simp [measureUnivNNReal]
      simpa [huniv] using hb

private theorem mFourierCoeff_smoothRemCoordCLM {n : ℕ} [Fact (1 ≤ torusDualCritExp n)]
    [Fact (1 ≤ torusPressureExp n)] (j : Fin n) (h : TorusLp n (torusDualCritExp n))
    (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (smoothRemCoordCLM j h z : ℂ)) ξ =
      remSym n j ξ * mFourierCoeff (fun z ↦ (h z : ℂ)) ξ := by
  change mFourierCoeff (fun z ↦
    (((memLp_remFun j h (torusPressureExp n)).toLp _ z : ℝ) : ℂ)) ξ = _
  rw [mFourierCoeff_ofReal_congr_ae (memLp_remFun j h (torusPressureExp n)).coeFn_toLp ξ,
    funext (ofReal_remFun j h),
    _root_.TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier (summable_remCoeff j h) ξ]

private theorem neg_kernel_sub_remSym_eq {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (ξ : Fin n → ℤ) :
    -mFourierCoeff (fun z ↦ (perGradK n j z : ℂ)) ξ - remSym n j ξ = divNewtonianSymbol j ξ := by
  rw [perGradK, mFourierCoeff_gradCut j ξ]
  by_cases hξ : ξ = 0
  · subst hξ; simp [remSym_zero]
  · have hW0 : (waveNormSq ξ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (waveNormSq_pos_of_ne_zero hξ)).ne'
    have hden : 2 * (Real.pi : ℂ) * Complex.I * (waveNormSq ξ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) hW0
    have hpoiss := four_pi_sq_mul_mFourierCoeff_cutNewt hn ξ
    rw [remSym, ite_eq_right_iff.mpr fun h ↦ (hξ h).elim, divNewtonianSymbol_of_ne_zero j hξ]
    apply mul_right_cancel₀ hden
    rw [sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
    have h1 : -(2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
        mFourierCoeff (fun z ↦ (perSupp (cutNewt n) z : ℂ)) ξ) *
        (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ)) =
        (ξ j : ℂ) * (4 * (Real.pi : ℂ) ^ 2 * (waveNormSq ξ : ℂ) *
          mFourierCoeff (fun z ↦ (perSupp (cutNewt n) z : ℂ)) ξ) := by
      calc _ = -(Complex.I * Complex.I) * (ξ j : ℂ) *
          (4 * (Real.pi : ℂ) ^ 2 * (waveNormSq ξ : ℂ) *
            mFourierCoeff (fun z ↦ (perSupp (cutNewt n) z : ℂ)) ξ) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [h1, hpoiss]; ring

/-- Coordinatewise periodized Newtonian partial-derivative potential
`L^{n/(n-1)}(𝕋ⁿ) →L[ℝ] L^{n/(n-2)}(𝕋ⁿ)` (`3 ≤ n`), realizing the Fourier multiplier
`UnitAddTorus.divNewtonianSymbol j` with zero spatial mean. -/
def divNewtonianPotentialCoord {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)] (j : Fin n) :
    Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n))) →L[ℝ]
      Lp ℝ (torusPressureExp n) (volume : Measure (UnitAddTorus (Fin n))) :=
  -singularConvCLM hn j - smoothRemCoordCLM j

/-- Fourier-multiplier characterization of `divNewtonianPotentialCoord`. -/
theorem mFourierCoeff_divNewtonianPotentialCoord {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)] (j : Fin n)
    (h : Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n)))) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (divNewtonianPotentialCoord hn j h z : ℂ)) ξ =
      divNewtonianSymbol j ξ * mFourierCoeff (fun z ↦ (h z : ℂ)) ξ := by
  have hdef : divNewtonianPotentialCoord hn j h =
      (-1 : ℝ) • singularConvCLM hn j h + (-1 : ℝ) • smoothRemCoordCLM j h := by
    simp [divNewtonianPotentialCoord, sub_eq_add_neg]
  rw [hdef, mFourierCoeff_lp_add, mFourierCoeff_lp_smul, mFourierCoeff_lp_smul,
    mFourierCoeff_singularConvCLM hn j h ξ, mFourierCoeff_smoothRemCoordCLM j h ξ,
    ← neg_kernel_sub_remSym_eq hn j ξ]
  push_cast; ring

/-- Zero-mean property of `divNewtonianPotentialCoord`. -/
@[simp, grind =] theorem integral_divNewtonianPotentialCoord {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)] (j : Fin n)
    (h : Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n)))) :
    ∫ z : UnitAddTorus (Fin n), divNewtonianPotentialCoord hn j h z = 0 := by
  have h0 := mFourierCoeff_divNewtonianPotentialCoord hn j h 0
  rw [divNewtonianSymbol_zero, zero_mul,
    _root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at h0
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul] at h0
  have hc := Complex.ofRealCLM.integral_comp_comm
    ((Lp.memLp (divNewtonianPotentialCoord hn j h)).integrable Fact.out)
  dsimp only [Complex.ofRealCLM_apply] at hc
  rw [hc] at h0; exact Complex.ofReal_eq_zero.1 h0

/-- Periodized Newtonian divergence-potential operator
`(L^{n/(n-1)}(𝕋ⁿ))ⁿ →L[ℝ] L^{n/(n-2)}(𝕋ⁿ)` (`3 ≤ n`), mapping a periodic vector field `g`
to a zero-mean periodic function solving `Δp = div g` in Fourier modes. -/
def divNewtonianPotential {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)] :
    (Fin n → Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n)))) →L[ℝ]
      Lp ℝ (torusPressureExp n) (volume : Measure (UnitAddTorus (Fin n))) :=
  ∑ j : Fin n, (divNewtonianPotentialCoord hn j).comp (ContinuousLinearMap.proj j)

/-- Definition lemma for `divNewtonianPotential`. -/
theorem divNewtonianPotential_def {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)] :
    divNewtonianPotential hn =
      ∑ j : Fin n, (divNewtonianPotentialCoord hn j).comp (ContinuousLinearMap.proj j) := by rfl

/-- Evaluation of `divNewtonianPotential` as the coordinate sum of potential components. -/
@[simp, grind =] theorem divNewtonianPotential_apply {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)]
    (g : Fin n → Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n)))) :
    divNewtonianPotential hn g = ∑ j : Fin n, divNewtonianPotentialCoord hn j (g j) := by
  simp [divNewtonianPotential_def]

/-- Exact Fourier-coefficient formula for `divNewtonianPotential` at all frequencies `ξ`. -/
theorem mFourierCoeff_divNewtonianPotential {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)]
    (g : Fin n → Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n))))
    (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (divNewtonianPotential hn g z : ℂ)) ξ =
      ∑ j : Fin n, divNewtonianSymbol j ξ * mFourierCoeff (fun z ↦ (g j z : ℂ)) ξ := by
  rw [divNewtonianPotential_apply, mFourierCoeff_lp_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ mFourierCoeff_divNewtonianPotentialCoord hn j (g j) ξ

/-- Zero-mode Fourier coefficient of `divNewtonianPotential` vanishes identically. -/
theorem mFourierCoeff_divNewtonianPotential_zero {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)]
    (g : Fin n → Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n)))) :
    mFourierCoeff (fun z ↦ (divNewtonianPotential hn g z : ℂ)) 0 = 0 := by
  rw [mFourierCoeff_divNewtonianPotential hn g 0]; simp

/-- Zero spatial mean of `divNewtonianPotential` over `𝕋ⁿ`. -/
@[grind =] theorem integral_divNewtonianPotential {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)]
    (g : Fin n → Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n)))) :
    ∫ z : UnitAddTorus (Fin n), divNewtonianPotential hn g z = 0 := by
  have h0 := mFourierCoeff_divNewtonianPotential_zero hn g
  rw [_root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at h0
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul] at h0
  have hc := Complex.ofRealCLM.integral_comp_comm
    ((Lp.memLp (divNewtonianPotential hn g)).integrable Fact.out)
  dsimp only [Complex.ofRealCLM_apply] at hc
  rw [hc] at h0; exact Complex.ofReal_eq_zero.1 h0

/-- Nonzero-frequency Poisson-divergence Fourier multiplier of `divNewtonianPotential`:
`p̂(ξ) = (∑ j, ξ_j ĝ_j(ξ)) / (2π i |ξ|²)` for every `ξ ≠ 0`. -/
theorem mFourierCoeff_divNewtonianPotential_of_ne_zero {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)]
    (g : Fin n → Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n))))
    {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    mFourierCoeff (fun z ↦ (divNewtonianPotential hn g z : ℂ)) ξ =
      (∑ j : Fin n, (ξ j : ℂ) * mFourierCoeff (fun z ↦ (g j z : ℂ)) ξ) /
        (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ)) := by
  rw [mFourierCoeff_divNewtonianPotential hn g ξ, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [divNewtonianSymbol_of_ne_zero j hξ, div_mul_eq_mul_div]

/-- Spectral Poisson-divergence equation `-4π² |ξ|² p̂(ξ) = 2π i ∑ j, ξ_j ĝ_j(ξ)` for all `ξ`. -/
theorem neg_four_pi_sq_mul_mFourierCoeff_divNewtonianPotential {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)]
    (g : Fin n → Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n))))
    (ξ : Fin n → ℤ) :
    -4 * (Real.pi : ℂ) ^ 2 * (waveNormSq ξ : ℂ) *
        mFourierCoeff (fun z ↦ (divNewtonianPotential hn g z : ℂ)) ξ =
      2 * Real.pi * Complex.I *
        ∑ j : Fin n, (ξ j : ℂ) * mFourierCoeff (fun z ↦ (g j z : ℂ)) ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [waveNormSq_zero]
  · have hW0 : (waveNormSq ξ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (waveNormSq_pos_of_ne_zero hξ)).ne'
    have hden : 2 * (Real.pi : ℂ) * Complex.I * (waveNormSq ξ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) hW0
    have hfac : -4 * (Real.pi : ℂ) ^ 2 * (waveNormSq ξ : ℂ) =
        (2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ)) := by
      calc -4 * (Real.pi : ℂ) ^ 2 * (waveNormSq ξ : ℂ)
          = -(Complex.I * Complex.I) * (-4 * (Real.pi : ℂ) ^ 2 * (waveNormSq ξ : ℂ)) := by
              rw [Complex.I_mul_I]; ring
        _ = (2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I * (waveNormSq ξ : ℂ)) := by ring
    rw [mFourierCoeff_divNewtonianPotential_of_ne_zero hn g hξ, hfac, mul_assoc,
      mul_div_cancel₀ _ hden]

/-- Uniform `L^{n/(n-1)}(𝕋ⁿ) → L^{n/(n-2)}(𝕋ⁿ)` norm estimate for `divNewtonianPotential`. -/
theorem exists_norm_divNewtonianPotential_le {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)] :
    ∃ C > 0, ∀ g : Fin n → Lp ℝ (torusDualCritExp n) (volume : Measure (UnitAddTorus (Fin n))),
      ‖divNewtonianPotential hn g‖ ≤ C * ∑ j : Fin n, ‖g j‖ := by
  let C₀ : ℝ := 1 + ∑ j : Fin n, ‖divNewtonianPotentialCoord hn j‖
  refine ⟨C₀, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    fun g ↦ ?_⟩
  rw [divNewtonianPotential_apply, Finset.mul_sum]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine ((divNewtonianPotentialCoord hn j).le_opNorm (g j)).trans ?_
  gcongr
  have hsingle : ‖divNewtonianPotentialCoord hn j‖ ≤
      ∑ i : Fin n, ‖divNewtonianPotentialCoord hn i‖ :=
    Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_univ j)
  linarith

/-- Non-degeneracy of `divNewtonianPotential`: for every `n ≥ 3`, the operator is nonzero on
`(L^{n/(n-1)}(𝕋ⁿ))ⁿ` (witnessed explicitly on the first-coordinate cosine mode at `(1, 0, …)`). -/
theorem divNewtonianPotential_ne_zero {n : ℕ} (hn : 3 ≤ n)
    [Fact (1 ≤ torusDualCritExp n)] [Fact (1 ≤ torusPressureExp n)] :
    divNewtonianPotential hn ≠ 0 := by
  intro hzero
  let j₀ : Fin n := ⟨0, by omega⟩; let ξ₀ : Fin n → ℤ := Pi.single j₀ 1
  have hξ₀ : ξ₀ ≠ 0 := fun h ↦ by simpa [ξ₀] using congrFun h j₀
  let cFun : Torus n → ℝ := fun z ↦ (mFourier ξ₀ z).re
  have hc_mem : MemLp cFun (torusDualCritExp n) volume :=
    MemLp.of_bound (Complex.continuous_re.comp (mFourier ξ₀).continuous).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply _ z))
  let g : Fin n → TorusLp n (torusDualCritExp n) := Pi.single j₀ (hc_mem.toLp cFun)
  have hm0 : mFourierCoeff (fun z ↦ (divNewtonianPotential hn g z : ℂ)) ξ₀ = 0 := by
    have happ : divNewtonianPotential hn g = 0 := by rw [hzero]; rfl
    rw [happ, mFourierCoeff_ofReal_congr_ae (Lp.coeFn_zero ℝ (torusPressureExp n) volume) ξ₀]
    simp [_root_.TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  rw [mFourierCoeff_divNewtonianPotential_of_ne_zero hn g hξ₀] at hm0
  have hsum : (∑ j : Fin n, (ξ₀ j : ℂ) * mFourierCoeff (fun z ↦ (g j z : ℂ)) ξ₀) =
      mFourierCoeff (fun z ↦ (cFun z : ℂ)) ξ₀ := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [ξ₀, Pi.single_eq_of_ne hj])
      (fun hj ↦ (hj (Finset.mem_univ j₀)).elim)]
    simp only [ξ₀, g, Pi.single_eq_same, Int.cast_one, one_mul]
    exact mFourierCoeff_ofReal_congr_ae hc_mem.coeFn_toLp ξ₀
  have hc_coeff : mFourierCoeff (fun z ↦ (cFun z : ℂ)) ξ₀ = (1 / 2 : ℂ) := by
    have hsplit : (fun z : Torus n ↦ (cFun z : ℂ)) =
        ((1 / 2 : ℂ) • ⇑(mFourier ξ₀)) + ((1 / 2 : ℂ) • ⇑(mFourier (-ξ₀))) := by
      ext z; simp only [cFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mFourier_neg]
      apply Complex.ext <;> simp; ring
    have hi (ξ : Fin n → ℤ) : Integrable ((1 / 2 : ℂ) • (mFourier ξ : Torus n → ℂ)) volume :=
      (MemLp.of_bound (mFourier ξ).continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun z ↦ (norm_mFourier_apply ξ z).le)
        (p := 1)).integrable le_rfl |>.smul _
    have hne_neg : -ξ₀ ≠ ξ₀ := fun h ↦ by simpa [ξ₀] using congrFun h j₀
    rw [hsplit, mFourierCoeff_add (hi ξ₀) (hi (-ξ₀)), mFourierCoeff_smul, mFourierCoeff_smul,
      _root_.TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
      _root_.TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_same,
      Pi.single_eq_of_ne hne_neg.symm]; simp
  rw [hsum, hc_coeff] at hm0
  have hW0 : (waveNormSq ξ₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (waveNormSq_pos_of_ne_zero hξ₀)).ne'
  have hden : 2 * (Real.pi : ℂ) * Complex.I * (waveNormSq ξ₀ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) hW0
  exact (div_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0) hden) hm0

end PotentialConstruction
end UnitAddTorus
