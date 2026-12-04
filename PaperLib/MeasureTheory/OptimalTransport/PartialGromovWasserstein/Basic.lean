module

public import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Partial Gromov–Wasserstein Distance on Metric Measure Spaces

Develops the $(p, q)$-Gromov–Wasserstein and $\lambda$-penalized partial Gromov–Wasserstein
distances of Bai et al. on metric measure spaces, reusing `MeasureTheory.IsSubCoupling` from
`PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport`, `TauCeti.IsCoupling`, and
`TauCeti.gromovWassersteinEDist`:

1. **Kernel and objectives**: `partialGWKernel`, `partialGWObjective`, `partialGWPower`,
   `partialGWDist`, and the balanced counterparts `balancedGWObjective`, `balancedGWPower`,
   `balancedGWDist`, together with the subtracted-kernel equivalence, compact-support
   integrability, and the bridge to `TauCeti.gromovWassersteinEDist` when `q = 1`.
2. **Basic properties and strong isomorphism**: nonnegativity, universal infimum bounds, coordinate
   symmetry, and vanishing on `AreStronglyIsomorphic` metric measure spaces.
3. **Minimizer attainment and large-penalty coincidence**: direct-method existence of an optimal
   sub-coupling for compactly supported finite Borel measures, exact coincidence with balanced
   Gromov–Wasserstein above the support distortion bound, and convergence as $\lambda \to \infty$.

## Main declarations

- `MeasureTheory.partialGWKernel`, `MeasureTheory.partialGWObjective`,
  `MeasureTheory.partialGWPower`, `MeasureTheory.partialGWDist`,
  `MeasureTheory.integrable_partialGWKernel_of_isCompact_support`,
  `MeasureTheory.partialGWObjective_eq_integral_sub`.
- `MeasureTheory.balancedGWObjective`, `MeasureTheory.balancedGWPower`,
  `MeasureTheory.balancedGWDist`, `MeasureTheory.balancedGWObjective_one_eq_distortion_rpow`,
  `MeasureTheory.balancedGWDist_one_eq_toReal_gromovWassersteinEDist`.
- `MeasureTheory.AreStronglyIsomorphic`, `MeasureTheory.AreStronglyIsomorphic.refl`,
  `MeasureTheory.AreStronglyIsomorphic.symm`, `MeasureTheory.AreStronglyIsomorphic.trans`,
  `MeasureTheory.partialGWDist_eq_zero_of_areStronglyIsomorphic`,
  `MeasureTheory.partialGWDist_self`.
- `MeasureTheory.exists_isSubCoupling_partialGWObjective_eq`,
  `MeasureTheory.partialGWPower_eq_balancedGWPower_of_le_two_mul_lam`,
  `MeasureTheory.partialGWPower_eq_balancedGWPower_of_le_lam`,
  `MeasureTheory.partialGWDist_eq_balancedGWDist_of_le_two_mul_lam`,
  `MeasureTheory.partialGWDist_eq_balancedGWDist_of_le_lam`,
  `MeasureTheory.tendsto_partialGWDist_atTop`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Distortion kernel, partial and balanced Gromov–Wasserstein objectives -/

section Kernel

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The $(q, p)$-Gromov–Wasserstein distortion kernel
`|(dist x x') ^ q - (dist y y') ^ q| ^ p` comparing pairwise distances on `X` and `Y`. -/
def partialGWKernel (q p : ℝ) (x x' : X) (y y' : Y) : ℝ :=
  |(dist x x') ^ q - (dist y y') ^ q| ^ p

/-- Explicit formula for `MeasureTheory.partialGWKernel`. -/
theorem partialGWKernel_def (q p : ℝ) (x x' : X) (y y' : Y) :
    partialGWKernel q p x x' y y' = |(dist x x') ^ q - (dist y y') ^ q| ^ p := rfl

/-- `MeasureTheory.partialGWKernel` is nonnegative for all real exponents `q` and `p`. -/
theorem partialGWKernel_nonneg (q p : ℝ) (x x' : X) (y y' : Y) :
    0 ≤ partialGWKernel q p x x' y y' := Real.rpow_nonneg (abs_nonneg _) p

/-- `MeasureTheory.partialGWKernel` is symmetric in `(X, x, x')` and `(Y, y, y')`. -/
theorem partialGWKernel_comm (q p : ℝ) (x x' : X) (y y' : Y) :
    partialGWKernel q p x x' y y' = partialGWKernel q p y y' x x' := by
  rw [partialGWKernel_def, partialGWKernel_def, abs_sub_comm]

/-- On diagonal pairs of zero distance, `partialGWKernel` vanishes when `0 < p`. -/
@[simp, grind =]
theorem partialGWKernel_self_of_pos {p : ℝ} (hp : 0 < p) (q : ℝ) (x : X) (y : Y) :
    partialGWKernel q p x x y y = 0 := by
  rw [partialGWKernel_def, dist_self, dist_self, sub_self, abs_zero, Real.zero_rpow hp.ne']

/-- Joint continuity of `partialGWKernel q p` on `(X × Y) × (X × Y)` for `0 < q` and `0 < p`. -/
theorem partialGWKernel_continuous {q p : ℝ} (hq : 0 < q) (hp : 0 < p) :
    Continuous fun w : (X × Y) × (X × Y) ↦ partialGWKernel q p w.1.1 w.2.1 w.1.2 w.2.2 :=
  (((continuous_fst.fst.dist continuous_snd.fst).rpow_const fun _ ↦ Or.inr hq.le).sub
    ((continuous_fst.snd.dist continuous_snd.snd).rpow_const fun _ ↦ Or.inr hq.le)).abs.rpow_const
    fun _ ↦ Or.inr hp.le

end Kernel

section SubCouplingMass

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma isFiniteMeasure_of_isSubCoupling {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} {γ : Measure (X × Y)} (hγ : IsSubCoupling γ μ ν) : IsFiniteMeasure γ :=
  ⟨(Measure.fst_univ.symm.trans_le (hγ.fst_le univ)).trans_lt (measure_lt_top μ univ)⟩

private lemma measureReal_univ_le_left {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} {γ : Measure (X × Y)} (hγ : IsSubCoupling γ μ ν) :
    γ.real univ ≤ μ.real univ :=
  ENNReal.toReal_mono (measure_ne_top μ univ) (Measure.fst_univ.symm.trans_le (hγ.fst_le univ))

private lemma measureReal_univ_le_right {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν]
    {γ : Measure (X × Y)} (hγ : IsSubCoupling γ μ ν) : γ.real univ ≤ ν.real univ :=
  ENNReal.toReal_mono (measure_ne_top ν univ) (Measure.snd_univ.symm.trans_le (hγ.snd_le univ))

private lemma measureReal_prod_univ (μ : Measure X) (ν : Measure Y) [SFinite ν] :
    (μ.prod ν).real univ = μ.real univ * ν.real univ := by
  rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def,
    measureReal_def]

end SubCouplingMass

section Objectives

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- The partial Gromov–Wasserstein objective of a plan `γ : Measure (X × Y)` with exponents `p, q`
and quadratic mass-deficit penalty `lam`. -/
def partialGWObjective (p q lam : ℝ) (μ : Measure X) (ν : Measure Y) (γ : Measure (X × Y)) : ℝ :=
  (∫ w : (X × Y) × (X × Y), |(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p ∂(γ.prod γ))
    + lam * (((μ.real univ) ^ 2 - (γ.real univ) ^ 2) + ((ν.real univ) ^ 2 - (γ.real univ) ^ 2))

/-- Explicit formula for `MeasureTheory.partialGWObjective`. -/
theorem partialGWObjective_def (p q lam : ℝ) (μ : Measure X) (ν : Measure Y)
    (γ : Measure (X × Y)) :
    partialGWObjective p q lam μ ν γ =
      (∫ w : (X × Y) × (X × Y),
        |(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p ∂(γ.prod γ)) +
      lam * (((μ.real univ) ^ 2 - (γ.real univ) ^ 2) + ((ν.real univ) ^ 2 - (γ.real univ) ^ 2)) :=
  rfl

/-- The balanced $(p, q)$-Gromov–Wasserstein distortion integral of a plan `γ : Measure (X × Y)`. -/
def balancedGWObjective (p q : ℝ) (γ : Measure (X × Y)) : ℝ :=
  ∫ w : (X × Y) × (X × Y), |(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p ∂(γ.prod γ)

/-- Explicit formula for `MeasureTheory.balancedGWObjective`. -/
theorem balancedGWObjective_def (p q : ℝ) (γ : Measure (X × Y)) :
    balancedGWObjective p q γ =
      ∫ w : (X × Y) × (X × Y),
        |(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p ∂(γ.prod γ) := rfl

/-- Decomposition of `partialGWObjective` into `balancedGWObjective` plus the mass-deficit term. -/
theorem partialGWObjective_eq_balancedGWObjective_add (p q lam : ℝ) (μ : Measure X) (ν : Measure Y)
    (γ : Measure (X × Y)) :
    partialGWObjective p q lam μ ν γ = balancedGWObjective p q γ +
      lam * (((μ.real univ) ^ 2 - (γ.real univ) ^ 2) + ((ν.real univ) ^ 2 - (γ.real univ) ^ 2)) :=
  rfl

/-- On any full coupling `γ` of `μ` and `ν`, `partialGWObjective` equals `balancedGWObjective`. -/
theorem partialGWObjective_of_isCoupling {p q lam : ℝ} {μ : Measure X} {ν : Measure Y}
    {γ : Measure (X × Y)} (hγ : TauCeti.IsCoupling γ μ ν) :
    partialGWObjective p q lam μ ν γ = balancedGWObjective p q γ := by
  have h1 : γ.real univ = μ.real univ := by simp [Measure.real, hγ.measure_univ_left]
  have h2 : γ.real univ = ν.real univ := by simp [Measure.real, hγ.measure_univ_right]
  rw [partialGWObjective_eq_balancedGWObjective_add, h1, sub_self, zero_add, ← h1, h2, sub_self,
    mul_zero, add_zero]

/-- At the zero sub-coupling, `partialGWObjective` equals
`lam * ((μ.real univ) ^ 2 + (ν.real univ) ^ 2)`. -/
@[simp, grind =]
theorem partialGWObjective_zero (p q lam : ℝ) (μ : Measure X) (ν : Measure Y) :
    partialGWObjective p q lam μ ν 0 = lam * ((μ.real univ) ^ 2 + (ν.real univ) ^ 2) := by
  simp [partialGWObjective_def]

/-- **Subtracted-kernel form of the partial Gromov–Wasserstein objective**: whenever the distortion
integrand is integrable against `γ.prod γ` for a finite measure `γ`, `partialGWObjective` equals
`∫∫ (|(dist x x') ^ q - (dist y y') ^ q| ^ p - 2 * lam) d(γ ⊗ γ)`
`+ lam * ((μ.real univ) ^ 2 + (ν.real univ) ^ 2)`. -/
theorem partialGWObjective_eq_integral_sub {p q lam : ℝ} (μ : Measure X) (ν : Measure Y)
    (γ : Measure (X × Y)) [IsFiniteMeasure γ]
    (hint : Integrable
      (fun w : (X × Y) × (X × Y) ↦ |(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p)
      (γ.prod γ)) :
    partialGWObjective p q lam μ ν γ =
      (∫ w : (X × Y) × (X × Y),
        (|(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p - 2 * lam) ∂(γ.prod γ)) +
      lam * ((μ.real univ) ^ 2 + (ν.real univ) ^ 2) := by
  rw [partialGWObjective_def, integral_sub hint (integrable_const (2 * lam)), integral_const,
    smul_eq_mul, measureReal_prod_univ]
  ring

/-- The $p$-th power of the partial Gromov–Wasserstein distance. -/
def partialGWPower (p q lam : ℝ) (μ : Measure X) (ν : Measure Y) : ℝ :=
  sInf (partialGWObjective p q lam μ ν '' {γ | IsSubCoupling γ μ ν})

/-- Explicit formula for `MeasureTheory.partialGWPower`. -/
theorem partialGWPower_def (p q lam : ℝ) (μ : Measure X) (ν : Measure Y) :
    partialGWPower p q lam μ ν =
      sInf (partialGWObjective p q lam μ ν '' {γ | IsSubCoupling γ μ ν}) := rfl

/-- The **partial Gromov–Wasserstein distance** `(partialGWPower p q lam μ ν) ^ (p⁻¹)`. -/
def partialGWDist (p q lam : ℝ) (μ : Measure X) (ν : Measure Y) : ℝ :=
  (partialGWPower p q lam μ ν) ^ (p⁻¹)

/-- Explicit formula for `MeasureTheory.partialGWDist`. -/
theorem partialGWDist_def (p q lam : ℝ) (μ : Measure X) (ν : Measure Y) :
    partialGWDist p q lam μ ν = (partialGWPower p q lam μ ν) ^ (p⁻¹) := rfl

/-- The $p$-th power of the balanced $(p, q)$-Gromov–Wasserstein distance. -/
def balancedGWPower (p q : ℝ) (μ : Measure X) (ν : Measure Y) : ℝ :=
  sInf (balancedGWObjective p q '' {γ | TauCeti.IsCoupling γ μ ν})

/-- Explicit formula for `MeasureTheory.balancedGWPower`. -/
theorem balancedGWPower_def (p q : ℝ) (μ : Measure X) (ν : Measure Y) :
    balancedGWPower p q μ ν = sInf (balancedGWObjective p q '' {γ | TauCeti.IsCoupling γ μ ν}) :=
  rfl

/-- The **balanced $(p, q)$-Gromov–Wasserstein distance** `(balancedGWPower p q μ ν) ^ (p⁻¹)`. -/
def balancedGWDist (p q : ℝ) (μ : Measure X) (ν : Measure Y) : ℝ :=
  (balancedGWPower p q μ ν) ^ (p⁻¹)

/-- Explicit formula for `MeasureTheory.balancedGWDist`. -/
theorem balancedGWDist_def (p q : ℝ) (μ : Measure X) (ν : Measure Y) :
    balancedGWDist p q μ ν = (balancedGWPower p q μ ν) ^ (p⁻¹) := rfl

/-- `balancedGWObjective` is nonnegative for every plan `γ`. -/
theorem balancedGWObjective_nonneg (p q : ℝ) (γ : Measure (X × Y)) :
    0 ≤ balancedGWObjective p q γ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- `balancedGWPower` is nonnegative for arbitrary measures `μ` and `ν`. -/
theorem balancedGWPower_nonneg (p q : ℝ) (μ : Measure X) (ν : Measure Y) :
    0 ≤ balancedGWPower p q μ ν :=
  Real.sInf_nonneg (by rintro _ ⟨γ, -, rfl⟩; exact balancedGWObjective_nonneg p q γ)

/-- `balancedGWDist` is nonnegative for arbitrary measures `μ` and `ν`. -/
theorem balancedGWDist_nonneg (p q : ℝ) (μ : Measure X) (ν : Measure Y) :
    0 ≤ balancedGWDist p q μ ν := Real.rpow_nonneg (balancedGWPower_nonneg p q μ ν) p⁻¹

/-- For `0 ≤ lam` and a sub-coupling `γ` of finite measures `μ` and `ν`,
`partialGWObjective p q lam μ ν γ` is nonnegative. -/
theorem partialGWObjective_nonneg {p q lam : ℝ} (hlam : 0 ≤ lam) {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} [IsFiniteMeasure ν] {γ : Measure (X × Y)} (hγ : IsSubCoupling γ μ ν) :
    0 ≤ partialGWObjective p q lam μ ν γ :=
  add_nonneg (balancedGWObjective_nonneg p q γ) (mul_nonneg hlam (add_nonneg
    (sub_nonneg.2 (pow_le_pow_left₀ measureReal_nonneg (measureReal_univ_le_left hγ) 2))
    (sub_nonneg.2 (pow_le_pow_left₀ measureReal_nonneg (measureReal_univ_le_right hγ) 2))))

/-- For `0 ≤ lam` and finite measures `μ` and `ν`, `partialGWPower p q lam μ ν` is nonnegative. -/
theorem partialGWPower_nonneg {p q lam : ℝ} (hlam : 0 ≤ lam) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] : 0 ≤ partialGWPower p q lam μ ν :=
  Real.sInf_nonneg (by rintro _ ⟨_, hγ, rfl⟩; exact partialGWObjective_nonneg hlam hγ)

/-- For `0 ≤ lam` and finite measures `μ` and `ν`, `partialGWDist p q lam μ ν` is nonnegative. -/
theorem partialGWDist_nonneg {p q lam : ℝ} (hlam : 0 ≤ lam) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] : 0 ≤ partialGWDist p q lam μ ν :=
  Real.rpow_nonneg (partialGWPower_nonneg hlam μ ν) p⁻¹

/-- Every sub-coupling bounds `partialGWPower` from above when `0 ≤ lam` and `μ, ν` are finite. -/
theorem partialGWPower_le {p q lam : ℝ} (hlam : 0 ≤ lam) {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} [IsFiniteMeasure ν] {γ : Measure (X × Y)} (hγ : IsSubCoupling γ μ ν) :
    partialGWPower p q lam μ ν ≤ partialGWObjective p q lam μ ν γ :=
  csInf_le ⟨0, by rintro _ ⟨_, hσ, rfl⟩; exact partialGWObjective_nonneg hlam hσ⟩ ⟨γ, hγ, rfl⟩

/-- A lower bound valid for all sub-couplings bounds `partialGWPower` from below. -/
theorem le_partialGWPower {p q lam a : ℝ} {μ : Measure X} {ν : Measure Y}
    (h : ∀ γ, IsSubCoupling γ μ ν → a ≤ partialGWObjective p q lam μ ν γ) :
    a ≤ partialGWPower p q lam μ ν :=
  le_csInf ⟨_, ⟨0, isSubCoupling_zero μ ν, rfl⟩⟩ (by rintro _ ⟨γ, hγ, rfl⟩; exact h γ hγ)

/-- For `0 < p`, `0 ≤ lam`, and finite measures `μ, ν`, raising `partialGWDist` to the $p$-th power
recovers `partialGWPower`. -/
@[simp, grind =]
theorem partialGWDist_rpow_eq_partialGWPower {p q lam : ℝ} (hp : 0 < p) (hlam : 0 ≤ lam)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν] :
    (partialGWDist p q lam μ ν) ^ p = partialGWPower p q lam μ ν := by
  rw [partialGWDist_def, ← Real.rpow_mul (partialGWPower_nonneg hlam μ ν), inv_mul_cancel₀ hp.ne',
    Real.rpow_one]

/-- Every full coupling bounds `balancedGWPower` from above. -/
theorem balancedGWPower_le {p q : ℝ} {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)}
    (hγ : TauCeti.IsCoupling γ μ ν) : balancedGWPower p q μ ν ≤ balancedGWObjective p q γ :=
  csInf_le ⟨0, by rintro _ ⟨σ, -, rfl⟩; exact balancedGWObjective_nonneg p q σ⟩ ⟨γ, hγ, rfl⟩

/-- A lower bound valid for all full couplings bounds `balancedGWPower` from below when `μ` and `ν`
are equal-mass finite measures. -/
theorem le_balancedGWPower {p q a : ℝ} {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y}
    (hmass : μ univ = ν univ) (h : ∀ γ, TauCeti.IsCoupling γ μ ν → a ≤ balancedGWObjective p q γ) :
    a ≤ balancedGWPower p q μ ν := by
  obtain ⟨γ₀, hγ₀⟩ := TauCeti.exists_isCoupling_iff.2 hmass
  exact le_csInf ⟨_, ⟨γ₀, hγ₀, rfl⟩⟩ (by rintro _ ⟨γ, hγ, rfl⟩; exact h γ hγ)

/-- For `0 < p`, raising `balancedGWDist` to the $p$-th power recovers `balancedGWPower`. -/
@[simp, grind =]
theorem balancedGWDist_rpow_eq_balancedGWPower {p q : ℝ} (hp : 0 < p) (μ : Measure X)
    (ν : Measure Y) : (balancedGWDist p q μ ν) ^ p = balancedGWPower p q μ ν := by
  rw [balancedGWDist_def, ← Real.rpow_mul (balancedGWPower_nonneg p q μ ν), inv_mul_cancel₀ hp.ne',
    Real.rpow_one]

/-- For equal-mass finite measures and `0 ≤ lam`, `partialGWPower` is at most `balancedGWPower`. -/
theorem partialGWPower_le_balancedGWPower {p q lam : ℝ} (hlam : 0 ≤ lam) {μ : Measure X}
    [IsFiniteMeasure μ] {ν : Measure Y} (hmass : μ univ = ν univ) :
    partialGWPower p q lam μ ν ≤ balancedGWPower p q μ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  exact le_balancedGWPower hmass fun _ hγ ↦
    (partialGWPower_le hlam hγ.isSubCoupling).trans_eq (partialGWObjective_of_isCoupling hγ)

/-- `partialGWObjective` is monotone in `lam` on every sub-coupling of finite measures. -/
theorem partialGWObjective_mono_lam {p q lam₁ lam₂ : ℝ} (h12 : lam₁ ≤ lam₂)
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {γ : Measure (X × Y)} (hγ : IsSubCoupling γ μ ν) :
    partialGWObjective p q lam₁ μ ν γ ≤ partialGWObjective p q lam₂ μ ν γ :=
  add_le_add_right (mul_le_mul_of_nonneg_right h12 (add_nonneg
    (sub_nonneg.2 (pow_le_pow_left₀ measureReal_nonneg (measureReal_univ_le_left hγ) 2))
    (sub_nonneg.2 (pow_le_pow_left₀ measureReal_nonneg (measureReal_univ_le_right hγ) 2)))) _

/-- `partialGWPower` is monotone in `lam` on `[0, ∞)` for finite measures `μ` and `ν`. -/
theorem partialGWPower_mono_lam {p q lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν] :
    partialGWPower p q lam₁ μ ν ≤ partialGWPower p q lam₂ μ ν :=
  le_partialGWPower fun _ hγ ↦
    (partialGWPower_le hlam₁ hγ).trans (partialGWObjective_mono_lam h12 hγ)

/-- Exchanging coordinates via `Prod.swap` preserves `balancedGWObjective` for `SFinite` plans. -/
theorem balancedGWObjective_swap (p q : ℝ) (γ : Measure (X × Y)) [SFinite γ] :
    balancedGWObjective p q (γ.map Prod.swap) = balancedGWObjective p q γ := by
  have he : MeasurableEmbedding (Prod.map (Prod.swap : X × Y → Y × X) Prod.swap) :=
    (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X).measurableEmbedding.prodMap
      (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X).measurableEmbedding
  rw [balancedGWObjective_def, balancedGWObjective_def,
    Measure.map_prod_map γ γ measurable_swap measurable_swap, he.integral_map]
  refine integral_congr_ae (ae_of_all _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ?_)
  dsimp only [Prod.map_apply, Prod.swap_prod_mk]
  rw [abs_sub_comm]

/-- Exchanging coordinates via `Prod.swap` swaps `μ` and `ν` in `partialGWObjective`. -/
theorem partialGWObjective_swap (p q lam : ℝ) (μ : Measure X) (ν : Measure Y)
    (γ : Measure (X × Y)) [SFinite γ] :
    partialGWObjective p q lam ν μ (γ.map Prod.swap) = partialGWObjective p q lam μ ν γ := by
  have hu : (γ.map Prod.swap).real univ = γ.real univ := by
    simp [Measure.real, Measure.map_apply measurable_swap MeasurableSet.univ]
  rw [partialGWObjective_eq_balancedGWObjective_add, partialGWObjective_eq_balancedGWObjective_add,
    balancedGWObjective_swap, hu, add_comm ((ν.real univ) ^ 2 - (γ.real univ) ^ 2)]

/-- `partialGWPower` is symmetric in `(X, μ)` and `(Y, ν)` for `0 ≤ lam` and finite measures. -/
theorem partialGWPower_comm {p q lam : ℝ} (hlam : 0 ≤ lam) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] :
    partialGWPower p q lam μ ν = partialGWPower p q lam ν μ := by
  refine le_antisymm (le_partialGWPower fun σ hσ ↦ ?_) (le_partialGWPower fun γ hγ ↦ ?_)
  · have : IsFiniteMeasure σ := isFiniteMeasure_of_isSubCoupling hσ
    exact (partialGWPower_le hlam hσ.swap).trans_eq (partialGWObjective_swap p q lam ν μ σ)
  · have : IsFiniteMeasure γ := isFiniteMeasure_of_isSubCoupling hγ
    exact (partialGWPower_le hlam hγ.swap).trans_eq (partialGWObjective_swap p q lam μ ν γ)

/-- `partialGWDist` is symmetric in `(X, μ)` and `(Y, ν)` for `0 ≤ lam` and finite measures. -/
theorem partialGWDist_comm {p q lam : ℝ} (hlam : 0 ≤ lam) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] :
    partialGWDist p q lam μ ν = partialGWDist p q lam ν μ := by
  rw [partialGWDist_def, partialGWDist_def, partialGWPower_comm hlam μ ν]

end Objectives

/-! ### 2. Strong isomorphism of metric measure spaces -/

section StrongIsomorphism

/-- Two metric measure spaces `(X, μ)` and `(Y, ν)` are **strongly isomorphic** if there exists a
bijective isometry `φ : μ.support ≃ᵢ ν.support` transporting the pullback measure
`μ.comap Subtype.val` to `ν.comap Subtype.val`. -/
def AreStronglyIsomorphic {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ φ : μ.support ≃ᵢ ν.support,
    (μ.comap (Subtype.val : μ.support → X)).map φ = ν.comap (Subtype.val : ν.support → Y)

/-- Explicit existential characterization of `MeasureTheory.AreStronglyIsomorphic`. -/
theorem areStronglyIsomorphic_def {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) :
    AreStronglyIsomorphic μ ν ↔
      ∃ φ : μ.support ≃ᵢ ν.support,
        (μ.comap (Subtype.val : μ.support → X)).map φ = ν.comap (Subtype.val : ν.support → Y) :=
  Iff.rfl

/-- Every metric measure space is strongly isomorphic to itself. -/
@[refl]
theorem AreStronglyIsomorphic.refl {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : AreStronglyIsomorphic μ μ :=
  ⟨IsometryEquiv.refl μ.support, Measure.map_id⟩

/-- Strong isomorphism of metric measure spaces is symmetric on Borel spaces. -/
@[symm]
theorem AreStronglyIsomorphic.symm {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} (h : AreStronglyIsomorphic μ ν) :
    AreStronglyIsomorphic ν μ := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, ?_⟩
  rw [← hφ, Measure.map_map φ.symm.continuous.measurable φ.continuous.measurable,
    show ((φ.symm : ν.support → μ.support) ∘ φ) = id from funext φ.symm_apply_apply, Measure.map_id]

/-- Strong isomorphism of metric measure spaces is transitive on Borel spaces. -/
@[trans]
theorem AreStronglyIsomorphic.trans {X Y Z : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    (h₁ : AreStronglyIsomorphic μ ν) (h₂ : AreStronglyIsomorphic ν ρ) :
    AreStronglyIsomorphic μ ρ := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  refine ⟨φ.trans ψ, ?_⟩
  rw [show (φ.trans ψ : μ.support → ρ.support) = ψ ∘ φ from rfl,
    ← Measure.map_map ψ.continuous.measurable φ.continuous.measurable, hφ, hψ]

private lemma comap_support_univ {Z : Type*} [PseudoMetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] (ρ : Measure Z) :
    (ρ.comap (Subtype.val : ρ.support → Z)) univ = ρ univ := by
  rw [comap_subtype_coe_apply Measure.isClosed_support.measurableSet, image_univ, Subtype.range_coe,
    ← measure_add_measure_compl Measure.isClosed_support.measurableSet,
    Measure.measure_compl_support, add_zero]

/-- If `(X, μ)` and `(Y, ν)` are strongly isomorphic finite Borel measures on second-countable
metric spaces, then `balancedGWPower p q μ ν = 0` for `0 < p`. -/
theorem balancedGWPower_eq_zero_of_areStronglyIsomorphic
    {X Y : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {p q : ℝ} (hp : 0 < p) {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} (hiso : AreStronglyIsomorphic μ ν) :
    balancedGWPower p q μ ν = 0 := by
  obtain ⟨φ, hφ⟩ := hiso
  have hφm : Measurable (φ : μ.support → ν.support) := φ.continuous.measurable
  set μ₀ : Measure μ.support := μ.comap Subtype.val
  have hμ_map : μ₀.map (Subtype.val : μ.support → X) = μ := by
    rw [map_comap_subtype_coe Measure.isClosed_support.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae
  have hν_map : (ν.comap (Subtype.val : ν.support → Y)).map Subtype.val = ν := by
    rw [map_comap_subtype_coe Measure.isClosed_support.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae
  have : IsFiniteMeasure μ₀ := ⟨comap_support_univ μ ▸ measure_lt_top μ univ⟩
  set f : μ.support → X × Y := fun u ↦ ((u : X), (φ u : Y))
  have hf_meas : Measurable f := measurable_subtype_coe.prodMk (measurable_subtype_coe.comp hφm)
  have hcoup : TauCeti.IsCoupling (μ₀.map f) μ ν := by
    refine TauCeti.isCoupling_map_prodMk_of_aemeasurable measurable_subtype_coe.aemeasurable
      (measurable_subtype_coe.comp hφm).aemeasurable hμ_map ?_
    change μ₀.map (Subtype.val ∘ φ) = ν
    rw [← Measure.map_map measurable_subtype_coe hφm, hφ, hν_map]
  refine le_antisymm ((balancedGWPower_le hcoup).trans_eq ?_) (balancedGWPower_nonneg p q μ ν)
  have hker_meas : Measurable (fun w : (X × Y) × (X × Y) ↦
      |(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p) :=
    (continuous_abs.measurable.comp
      ((((continuous_fst.fst.dist continuous_snd.fst).measurable).pow_const q).sub
        (((continuous_fst.snd.dist continuous_snd.snd).measurable).pow_const q))).pow_const p
  rw [balancedGWObjective_def, Measure.map_prod_map μ₀ μ₀ hf_meas hf_meas,
    integral_map (hf_meas.prodMap hf_meas).aemeasurable hker_meas.aestronglyMeasurable]
  refine (integral_congr_ae (ae_of_all _ fun ⟨u₁, u₂⟩ ↦ ?_)).trans (integral_zero _ ℝ)
  have hdist : dist (u₁ : X) (u₂ : X) = dist (φ u₁ : Y) (φ u₂ : Y) := (φ.dist_eq u₁ u₂).symm
  change |dist (u₁ : X) (u₂ : X) ^ q - dist (φ u₁ : Y) (φ u₂ : Y) ^ q| ^ p = 0
  rw [hdist, sub_self, abs_zero, Real.zero_rpow hp.ne']

/-- If `(X, μ)` and `(Y, ν)` are strongly isomorphic finite Borel measures on second-countable
metric spaces, then `partialGWPower p q lam μ ν = 0` for `0 < p` and `0 ≤ lam`. -/
theorem partialGWPower_eq_zero_of_areStronglyIsomorphic
    {X Y : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {p q lam : ℝ} (hp : 0 < p) (hlam : 0 ≤ lam) {μ : Measure X}
    [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν] (hiso : AreStronglyIsomorphic μ ν) :
    partialGWPower p q lam μ ν = 0 := by
  have hmass : μ univ = ν univ := by
    obtain ⟨φ, hφ⟩ := hiso
    rw [← comap_support_univ μ, ← comap_support_univ ν, ← hφ,
      Measure.map_apply φ.continuous.measurable MeasurableSet.univ, preimage_univ]
  exact le_antisymm
    ((partialGWPower_le_balancedGWPower hlam hmass).trans_eq
      (balancedGWPower_eq_zero_of_areStronglyIsomorphic hp hiso))
    (partialGWPower_nonneg hlam μ ν)

/-- If `(X, μ)` and `(Y, ν)` are strongly isomorphic finite Borel measures on second-countable
metric spaces, then `partialGWDist p q lam μ ν = 0` for `0 < p` and `0 ≤ lam`. -/
theorem partialGWDist_eq_zero_of_areStronglyIsomorphic
    {X Y : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {p q lam : ℝ} (hp : 0 < p) (hlam : 0 ≤ lam) {μ : Measure X}
    [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν] (hiso : AreStronglyIsomorphic μ ν) :
    partialGWDist p q lam μ ν = 0 := by
  rw [partialGWDist_def, partialGWPower_eq_zero_of_areStronglyIsomorphic hp hlam hiso,
    Real.zero_rpow (inv_pos.2 hp).ne']

/-- On any second-countable Borel metric measure space `(X, μ)` with finite measure,
`partialGWDist p q lam μ μ = 0` for `0 < p` and `0 ≤ lam`. -/
@[simp, grind =]
theorem partialGWDist_self {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {p q lam : ℝ} (hp : 0 < p) (hlam : 0 ≤ lam)
    (μ : Measure X) [IsFiniteMeasure μ] : partialGWDist p q lam μ μ = 0 :=
  partialGWDist_eq_zero_of_areStronglyIsomorphic hp hlam (AreStronglyIsomorphic.refl μ)

/-- On any second-countable Borel metric measure space `(X, μ)` with finite measure,
`balancedGWDist p q μ μ = 0` for `0 < p`. -/
@[simp, grind =]
theorem balancedGWDist_self {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {p q : ℝ} (hp : 0 < p) (μ : Measure X)
    [IsFiniteMeasure μ] : balancedGWDist p q μ μ = 0 := by
  rw [balancedGWDist_def, balancedGWPower_eq_zero_of_areStronglyIsomorphic hp
    (AreStronglyIsomorphic.refl μ), Real.zero_rpow (inv_pos.2 hp).ne']

end StrongIsomorphism

/-! ### 3. Compact support integrability, minimizer attainment, and large-penalty coincidence -/

section CompactHelpers

private lemma subCoupling_compl_support_prod_eq_zero {X Y : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)} (hγ : IsSubCoupling γ μ ν) :
    γ (μ.support ×ˢ ν.support)ᶜ = 0 := by
  refine measure_mono_null (fun ⟨_, _⟩ hxy ↦ (not_and_or.1 hxy).imp id id :
      (μ.support ×ˢ ν.support)ᶜ ⊆ Prod.fst ⁻¹' μ.supportᶜ ∪ Prod.snd ⁻¹' ν.supportᶜ)
    (measure_union_null ?_ ?_)
  · exact le_bot_iff.1 ((Measure.fst_apply Measure.isOpen_compl_support.measurableSet).symm.trans_le
      ((hγ.fst_le _).trans_eq Measure.measure_compl_support))
  · exact le_bot_iff.1 ((Measure.snd_apply Measure.isOpen_compl_support.measurableSet).symm.trans_le
      ((hγ.snd_le _).trans_eq Measure.measure_compl_support))

private lemma ae_prod_mem_of_compl_eq_zero {α : Type*} [MeasurableSpace α] {γ : Measure α}
    [IsFiniteMeasure γ] {S : Set α} (h0 : γ Sᶜ = 0) : ∀ᵐ w ∂(γ.prod γ), w ∈ S ×ˢ S := by
  change (γ.prod γ) (S ×ˢ S)ᶜ = 0
  refine measure_mono_null (fun ⟨_, _⟩ hab ↦
      (not_and_or.1 hab).imp (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ⟨trivial, hb⟩) :
      (S ×ˢ S)ᶜ ⊆ Sᶜ ×ˢ univ ∪ univ ×ˢ Sᶜ) (measure_union_null ?_ ?_) <;>
    simp [Measure.prod_prod, h0]

private lemma isClosed_setOf_map_le {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [PseudoMetricSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → β} (hf : Continuous f) (μ : Measure β) [IsFiniteMeasure μ] :
    IsClosed {π : FiniteMeasure α | (π : Measure α).map f ≤ μ} := by
  have hset : {π : FiniteMeasure α | (π : Measure α).map f ≤ μ} =
      ⋂ g : β →ᵇ ℝ≥0, {π : FiniteMeasure α | ∫⁻ z, g (f z) ∂(π : Measure α) ≤ ∫⁻ y, g y ∂μ} := by
    ext π
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hle g ↦ ?_, fun hle ↦ Measure.le_iff.2 fun s hs ↦ ?_⟩
    · exact (lintegral_map (ENNReal.continuous_coe.measurable.comp g.continuous.measurable)
        hf.measurable).symm.trans_le (lintegral_mono' hle le_rfl)
    · have : IsFiniteMeasure ((π : Measure α).map f) := Measure.isFiniteMeasure_map _ f
      have hclosed_le : ∀ F : Set β, IsClosed F → ((π : Measure α).map f) F ≤ μ F := fun F hF ↦ by
        refine le_of_tendsto_of_tendsto
          (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ((π : Measure α).map f))
          (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ) (Eventually.of_forall fun n ↦
            (lintegral_map (ENNReal.continuous_coe.measurable.comp
              (hF.apprSeq n).continuous.measurable) hf.measurable).trans_le (hle (hF.apprSeq n)))
      rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
      exact iSup₂_le fun F hFs ↦ iSup_le fun hFc ↦ (hclosed_le F hFc).trans (measure_mono hFs)
  rw [hset]
  exact isClosed_iInter fun g ↦ isClosed_le
    (FiniteMeasure.continuous_lintegral_boundedContinuousFunction (g.compContinuous ⟨f, hf⟩))
    continuous_const

private lemma continuous_finiteMeasure_prod_self {Ω : Type*} [PseudoMetricSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] :
    Continuous fun γ : FiniteMeasure Ω ↦ γ.prod γ := by
  refine continuous_iff_continuousAt.2 fun γ₀ ↦ ?_
  rw [ContinuousAt]
  by_cases h0 : γ₀ = 0
  · subst h0
    have hmass0 : Tendsto (fun γ : FiniteMeasure Ω ↦ (γ.prod γ).mass) (𝓝 0) (𝓝 0) := by
      simpa [FiniteMeasure.mass_prod] using
        (FiniteMeasure.continuous_mass.tendsto (0 : FiniteMeasure Ω)).mul
          (FiniteMeasure.continuous_mass.tendsto (0 : FiniteMeasure Ω))
    rw [FiniteMeasure.zero_prod]
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass0
  · have : Nonempty Ω := by
      by_contra hempty
      have : IsEmpty Ω := not_nonempty_iff.1 hempty
      exact h0 (Subtype.ext (Measure.eq_zero_of_isEmpty (γ₀ : Measure Ω)))
    have hnorm₀ := FiniteMeasure.tendsto_normalize_of_tendsto tendsto_id h0
    have hprod_prob := (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (hnorm₀.prodMk_nhds hnorm₀)
    have hmass_ne : ∀ᶠ γ in 𝓝 γ₀, γ ≠ 0 := by
      have hm : ∀ᶠ γ in 𝓝 γ₀, γ.mass ∈ ({(0 : ℝ≥0)}ᶜ : Set ℝ≥0) :=
        (FiniteMeasure.continuous_mass.tendsto γ₀)
          (isOpen_compl_singleton.mem_nhds ((FiniteMeasure.mass_ne_zero_iff γ₀).2 h0))
      exact hm.mono fun _ h ↦ (FiniteMeasure.mass_ne_zero_iff _).1 h
    have hnorm_eq : ∀ {γ : FiniteMeasure Ω}, γ ≠ 0 →
        (γ.prod γ).normalize = γ.normalize.prod γ.normalize := fun {γ} hγ ↦ by
      have hprod_ne : γ.prod γ ≠ 0 := by
        rw [← FiniteMeasure.mass_ne_zero_iff, FiniteMeasure.mass_prod]
        exact mul_ne_zero ((FiniteMeasure.mass_ne_zero_iff γ).2 hγ)
          ((FiniteMeasure.mass_ne_zero_iff γ).2 hγ)
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_prod,
        (γ.prod γ).toMeasure_normalize_eq_of_ne_zero hprod_ne,
        γ.toMeasure_normalize_eq_of_ne_zero hγ, FiniteMeasure.toMeasure_prod,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, FiniteMeasure.mass_prod,
        mul_inv]
    refine FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass ?_ ?_
    · rw [hnorm_eq h0]
      exact hprod_prob.congr' (hmass_ne.mono fun _ hγ ↦ (hnorm_eq hγ).symm)
    · simpa [FiniteMeasure.mass_prod] using
        (FiniteMeasure.continuous_mass.tendsto γ₀).mul (FiniteMeasure.continuous_mass.tendsto γ₀)

end CompactHelpers

section Attainment

/-- **Existence of a partial Gromov–Wasserstein minimizer**: for compactly supported finite Borel
measures `μ` and `ν` on second-countable metric spaces, with `0 < p`, `0 < q`, and `0 ≤ lam`, there
exists a sub-coupling `γ` of `μ` and `ν` attaining `partialGWPower p q lam μ ν`. -/
theorem exists_isSubCoupling_partialGWObjective_eq
    {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {p q lam : ℝ} (hp : 0 < p) (hq : 0 < q) (hlam : 0 ≤ lam)
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support) :
    ∃ γ : Measure (X × Y), IsSubCoupling γ μ ν ∧
      partialGWObjective p q lam μ ν γ = partialGWPower p q lam μ ν := by
  set K : Set (X × Y) := μ.support ×ˢ ν.support
  have hK : IsCompact K := hμK.prod hνK
  set S : Set (FiniteMeasure (X × Y)) :=
    {γ : FiniteMeasure (X × Y) | IsSubCoupling (γ : Measure (X × Y)) μ ν}
  have hS_closed : IsClosed S := by
    have hS_eq : S = {γ : FiniteMeasure (X × Y) | (γ : Measure (X × Y)).map Prod.fst ≤ μ} ∩
        {γ : FiniteMeasure (X × Y) | (γ : Measure (X × Y)).map Prod.snd ≤ ν} := by
      ext γ; simp [S, isSubCoupling_iff, Measure.fst, Measure.snd]
    exact hS_eq ▸ (isClosed_setOf_map_le continuous_fst μ).inter
      (isClosed_setOf_map_le continuous_snd ν)
  have hS_compact : IsCompact S :=
    (isCompact_setOfPred_finiteMeasure_le_of_isCompact (μ univ).toNNReal hK).of_isClosed_subset
      hS_closed fun γ hγ ↦ ⟨by
        rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass,
          ENNReal.coe_toNNReal (measure_ne_top _ _)]
        exact Measure.fst_univ.symm.trans_le (hγ.fst_le univ),
        (FiniteMeasure.null_iff_toMeasure_null _ _).2 (subCoupling_compl_support_prod_eq_zero hγ)⟩
  have hker_cont := partialGWKernel_continuous (X := X) (Y := Y) hq hp
  obtain ⟨B, hB⟩ := (hK.prod hK).exists_bound_of_continuousOn hker_cont.continuousOn
  set B' : ℝ := max B 0
  let F : ((X × Y) × (X × Y)) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun w ↦ min (partialGWKernel q p w.1.1 w.2.1 w.1.2 w.2.2) B', hker_cont.min continuous_const⟩
    (2 * B') fun w₁ w₂ ↦ by
      have hw10 :=
        le_min (partialGWKernel_nonneg q p w₁.1.1 w₁.2.1 w₁.1.2 w₁.2.2) (le_max_right B 0)
      have hw20 :=
        le_min (partialGWKernel_nonneg q p w₂.1.1 w₂.2.1 w₂.1.2 w₂.2.2) (le_max_right B 0)
      have hw1B : min (partialGWKernel q p w₁.1.1 w₁.2.1 w₁.1.2 w₁.2.2) B' ≤ B' := min_le_right _ _
      have hw2B : min (partialGWKernel q p w₂.1.1 w₂.2.1 w₂.1.2 w₂.2.2) B' ≤ B' := min_le_right _ _
      rw [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
  let Φ : FiniteMeasure (X × Y) → ℝ := fun γ ↦
    (∫ w, F w ∂((γ.prod γ) : Measure ((X × Y) × (X × Y)))) +
      lam * (((μ.real univ) ^ 2 - ((γ.mass : ℝ)) ^ 2) + ((ν.real univ) ^ 2 - ((γ.mass : ℝ)) ^ 2))
  have hΦ_cont : Continuous Φ :=
    ((FiniteMeasure.continuous_integral_boundedContinuousFunction F).comp
      continuous_finiteMeasure_prod_self).add (continuous_const.mul
        ((continuous_const.sub
            ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).pow 2)).add
          (continuous_const.sub
            ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).pow 2))))
  have hΦ_eq : ∀ γ ∈ S, Φ γ = partialGWObjective p q lam μ ν (γ : Measure (X × Y)) := fun γ hγ ↦ by
    have hae := ae_prod_mem_of_compl_eq_zero (subCoupling_compl_support_prod_eq_zero hγ)
    have hint_eq : (∫ w, F w ∂((γ.prod γ) : Measure ((X × Y) × (X × Y)))) =
        ∫ w : (X × Y) × (X × Y), |(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p
          ∂((γ : Measure (X × Y)).prod (γ : Measure (X × Y))) := by
      rw [FiniteMeasure.toMeasure_prod]
      refine integral_congr_ae (hae.mono fun w hw ↦ min_eq_left ?_)
      have hnorm := hB w hw
      rw [Real.norm_of_nonneg (partialGWKernel_nonneg _ _ _ _ _ _)] at hnorm
      exact hnorm.trans (le_max_left B 0)
    dsimp only [Φ]
    rw [hint_eq, FiniteMeasure.mass, ← FiniteMeasure.measureReal_eq_coe_coeFn,
      partialGWObjective_def]
  obtain ⟨γ₀, hγ₀S, hmin⟩ := hS_compact.exists_isMinOn ⟨0, isSubCoupling_zero μ ν⟩
    hΦ_cont.continuousOn
  refine ⟨(γ₀ : Measure (X × Y)), hγ₀S, le_antisymm (le_partialGWPower fun σ hσ ↦ ?_)
    (partialGWPower_le hlam hγ₀S)⟩
  let σf : FiniteMeasure (X × Y) := ⟨σ, isFiniteMeasure_of_isSubCoupling hσ⟩
  have hle := isMinOn_iff.1 hmin σf hσ
  rwa [hΦ_eq γ₀ hγ₀S, hΦ_eq σf hσ] at hle

end Attainment

section CoincidenceAndBridge

variable {X Y : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- When `μ` and `ν` are finite Borel measures with compact supports and `0 < p`, `0 < q`, the
$(q, p)$-distortion kernel is integrable against `γ.prod γ` for every sub-coupling `γ` of `μ` and
`ν`. -/
theorem integrable_partialGWKernel_of_isCompact_support {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y}
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support)
    {γ : Measure (X × Y)} (hγ : IsSubCoupling γ μ ν) :
    Integrable
      (fun w : (X × Y) × (X × Y) ↦ |(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p)
      (γ.prod γ) := by
  have : IsFiniteMeasure γ := isFiniteMeasure_of_isSubCoupling hγ
  have hK : IsCompact ((μ.support ×ˢ ν.support) ×ˢ (μ.support ×ˢ ν.support)) :=
    (hμK.prod hνK).prod (hμK.prod hνK)
  have hcont := partialGWKernel_continuous (X := X) (Y := Y) hq hp
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  exact Integrable.of_bound hcont.aestronglyMeasurable M
    ((ae_prod_mem_of_compl_eq_zero (subCoupling_compl_support_prod_eq_zero hγ)).mono
      fun w hw ↦ hM w hw)

/-- At inner exponent `q = 1`, `balancedGWDist p 1 μ ν` for compactly supported equal-mass finite
Borel measures coincides with
`(TauCeti.gromovWassersteinEDist (ENNReal.ofReal p) μ dist ν dist).toReal` when `0 < p`. -/
theorem balancedGWDist_one_eq_toReal_gromovWassersteinEDist {p : ℝ} (hp : 0 < p)
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} (hmass : μ univ = ν univ)
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support) :
    balancedGWDist p 1 μ ν =
      (TauCeti.gromovWassersteinEDist (ENNReal.ofReal p) μ (fun z : X × X ↦ dist z.1 z.2)
        ν (fun z : Y × Y ↦ dist z.1 z.2)).toReal := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hωX : AEStronglyMeasurable (fun z : X × X ↦ dist z.1 z.2) (μ.prod μ) :=
    (continuous_fst.dist continuous_snd).aestronglyMeasurable
  have hωY : AEStronglyMeasurable (fun z : Y × Y ↦ dist z.1 z.2) (ν.prod ν) :=
    (continuous_fst.dist continuous_snd).aestronglyMeasurable
  have hdist_rpow : ∀ γ : Measure (X × Y), TauCeti.IsCoupling γ μ ν →
      TauCeti.gromovWassersteinDistortion (ENNReal.ofReal p)
        (fun z : X × X ↦ dist z.1 z.2) (fun z : Y × Y ↦ dist z.1 z.2) γ ^ p =
      ENNReal.ofReal (balancedGWObjective p 1 γ) := fun γ hγ ↦ by
    have : IsFiniteMeasure γ := hγ.isFiniteMeasure
    have hint := integrable_partialGWKernel_of_isCompact_support hp zero_lt_one hμK hνK
      hγ.isSubCoupling
    have h := TauCeti.eLpNorm_rpow_eq_lintegral hp0 ENNReal.ofReal_ne_top
      (hγ.aestronglyMeasurable_edist hωX hωY).aemeasurable
    rw [ENNReal.toReal_ofReal hp.le] at h
    rw [TauCeti.gromovWassersteinDistortion_def, h, balancedGWObjective_def,
      ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun _ ↦ ?_
    rw [Real.rpow_one, Real.rpow_one, edist_dist, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  obtain ⟨γ₀, hγ₀⟩ := TauCeti.exists_isCoupling_iff.2 hmass
  have hed_ne_top : TauCeti.gromovWassersteinEDist (ENNReal.ofReal p) μ
      (fun z : X × X ↦ dist z.1 z.2) ν (fun z : Y × Y ↦ dist z.1 z.2) ^ p ≠ ∞ :=
    ((ENNReal.rpow_le_rpow (TauCeti.gromovWassersteinEDist_le hγ₀ _ _ _) hp.le).trans_lt
      (hdist_rpow γ₀ hγ₀ ▸ ENNReal.ofReal_lt_top)).ne
  have hpow : balancedGWPower p 1 μ ν =
      (TauCeti.gromovWassersteinEDist (ENNReal.ofReal p) μ
        (fun z : X × X ↦ dist z.1 z.2) ν (fun z : Y × Y ↦ dist z.1 z.2) ^ p).toReal := by
    refine le_antisymm ?_ (le_balancedGWPower hmass fun γ hγ ↦ ?_)
    · have hrpow := TauCeti.gromovWassersteinEDist_rpow (μ := μ) (ν := ν) hp0 ENNReal.ofReal_ne_top
        hωX hωY
      rw [ENNReal.toReal_ofReal hp.le] at hrpow
      rw [← ENNReal.ofReal_le_iff_le_toReal hed_ne_top, hrpow]
      refine le_iInf₂ fun γ hγ ↦ ?_
      have : IsFiniteMeasure γ := hγ.isFiniteMeasure
      have h := TauCeti.eLpNorm_rpow_eq_lintegral hp0 ENNReal.ofReal_ne_top
        (hγ.aestronglyMeasurable_edist hωX hωY).aemeasurable
      rw [ENNReal.toReal_ofReal hp.le] at h
      have h' := hdist_rpow γ hγ
      rw [TauCeti.gromovWassersteinDistortion_def, h] at h'
      exact (ENNReal.ofReal_le_ofReal (balancedGWPower_le (p := p) (q := 1) hγ)).trans_eq h'.symm
    · rw [← ENNReal.toReal_ofReal (balancedGWObjective_nonneg p 1 γ), ← hdist_rpow γ hγ]
      exact ENNReal.toReal_mono (hdist_rpow γ hγ ▸ ENNReal.ofReal_ne_top)
        (ENNReal.rpow_le_rpow (TauCeti.gromovWassersteinEDist_le hγ _ _ _) hp.le)
  rw [balancedGWDist_def, hpow, ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

/-- **Large-penalty coincidence for `partialGWPower` (`≤ 2 * lam` threshold)**: for compactly
supported Borel probability measures `μ` and `ν` on second-countable pseudometric spaces, with
`0 < p`, `0 < q`, and `0 ≤ lam`, if `|(dist x x') ^ q - (dist y y') ^ q| ^ p ≤ 2 * lam` on
`μ.support` and `ν.support`, then `partialGWPower p q lam μ ν = balancedGWPower p q μ ν`. -/
theorem partialGWPower_eq_balancedGWPower_of_le_two_mul_lam
    {p q lam : ℝ} (hp : 0 < p) (hq : 0 < q) (hlam : 0 ≤ lam)
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support)
    (hbound : ∀ x ∈ μ.support, ∀ x' ∈ μ.support, ∀ y ∈ ν.support, ∀ y' ∈ ν.support,
      |(dist x x') ^ q - (dist y y') ^ q| ^ p ≤ 2 * lam) :
    partialGWPower p q lam μ ν = balancedGWPower p q μ ν := by
  have hmass : μ univ = ν univ := by simp
  refine le_antisymm (partialGWPower_le_balancedGWPower hlam hmass)
    (le_partialGWPower fun γ hγ ↦ ?_)
  have : IsFiniteMeasure γ := isFiniteMeasure_of_isSubCoupling hγ
  obtain ⟨ρ, hρ_sub, hγρ_coup, hρ_univ⟩ :=
    TauCeti.exists_isCoupling_add_of_le_marginals hmass hγ.fst_le hγ.snd_le
  have hρ_isSub : IsSubCoupling ρ μ ν :=
    ⟨hρ_sub.fst_eq.trans_le Measure.sub_le, hρ_sub.snd_eq.trans_le Measure.sub_le⟩
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_isSubCoupling hρ_isSub
  set c : (X × Y) × (X × Y) → ℝ :=
    fun w ↦ |(dist w.1.1 w.2.1) ^ q - (dist w.1.2 w.2.2) ^ q| ^ p
  set K : Set (X × Y) := μ.support ×ˢ ν.support
  have hprod_decomp : (γ + ρ).prod (γ + ρ) =
      γ.prod γ + (γ.prod ρ + ρ.prod γ + ρ.prod ρ) := by
    rw [Measure.add_prod, Measure.prod_add, Measure.prod_add]; abel
  have hint_full : Integrable c ((γ + ρ).prod (γ + ρ)) :=
    integrable_partialGWKernel_of_isCompact_support hp hq hμK hνK hγρ_coup.isSubCoupling
  rw [hprod_decomp] at hint_full
  have hint_rem : Integrable c (γ.prod ρ + ρ.prod γ + ρ.prod ρ) := hint_full.right_of_add_measure
  have hrem_ae : ∀ᵐ w ∂(γ.prod ρ + ρ.prod γ + ρ.prod ρ), c w ≤ 2 * lam := by
    have hcompl : (γ.prod ρ + ρ.prod γ + ρ.prod ρ) (K ×ˢ K)ᶜ = 0 := by
      have hγ0 : γ Kᶜ = 0 := subCoupling_compl_support_prod_eq_zero hγ
      have hρ0 : ρ Kᶜ = 0 := subCoupling_compl_support_prod_eq_zero hρ_isSub
      refine measure_mono_null (fun ⟨_, _⟩ hab ↦
          (not_and_or.1 hab).imp (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ⟨trivial, hb⟩) :
          (K ×ˢ K)ᶜ ⊆ Kᶜ ×ˢ univ ∪ univ ×ˢ Kᶜ) (measure_union_null ?_ ?_) <;>
        simp [Measure.prod_prod, hγ0, hρ0]
    exact (show ∀ᵐ w ∂(γ.prod ρ + ρ.prod γ + ρ.prod ρ), w ∈ K ×ˢ K from hcompl).mono
      fun ⟨⟨x, y⟩, ⟨x', y'⟩⟩ ⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩ ↦ hbound x hx x' hx' y hy y' hy'
  have hrem_bound : ∫ w, c w ∂(γ.prod ρ + ρ.prod γ + ρ.prod ρ) ≤
      (2 * lam) * (γ.prod ρ + ρ.prod γ + ρ.prod ρ).real univ :=
    (integral_mono_ae hint_rem (integrable_const (2 * lam)) hrem_ae).trans_eq
      (by rw [integral_const, smul_eq_mul, mul_comm])
  have hρ_real : ρ.real univ = 1 - γ.real univ := by
    have hγu : γ univ ≤ 1 := by simpa using Measure.fst_univ.symm.trans_le (hγ.fst_le univ)
    rw [measureReal_def, hρ_univ, measure_univ, ENNReal.toReal_sub_of_le hγu ENNReal.one_ne_top,
      ENNReal.toReal_one, measureReal_def]
  have hrem_mass : (γ.prod ρ + ρ.prod γ + ρ.prod ρ).real univ = 1 - (γ.real univ) ^ 2 := by
    rw [measureReal_add_apply, measureReal_add_apply, measureReal_prod_univ,
      measureReal_prod_univ, measureReal_prod_univ, hρ_real]
    ring
  calc balancedGWPower p q μ ν
      ≤ balancedGWObjective p q (γ + ρ) := balancedGWPower_le hγρ_coup
    _ = (∫ w, c w ∂(γ.prod γ)) + ∫ w, c w ∂(γ.prod ρ + ρ.prod γ + ρ.prod ρ) := by
        rw [balancedGWObjective_def, hprod_decomp,
          integral_add_measure hint_full.left_of_add_measure hint_rem]
    _ ≤ (∫ w, c w ∂(γ.prod γ)) + (2 * lam) * (1 - (γ.real univ) ^ 2) :=
        hrem_mass ▸ add_le_add_right hrem_bound _
    _ = partialGWObjective p q lam μ ν γ := by
        rw [partialGWObjective_def, show μ.real univ = 1 by simp, show ν.real univ = 1 by simp]
        ring

/-- **Large-penalty coincidence for `partialGWPower` (`≤ lam` threshold)**: if
`|(dist x x') ^ q - (dist y y') ^ q| ^ p ≤ lam` on compact supports `μ.support` and `ν.support`
of probability measures `μ` and `ν`, then `partialGWPower p q lam μ ν = balancedGWPower p q μ ν`. -/
theorem partialGWPower_eq_balancedGWPower_of_le_lam
    {p q lam : ℝ} (hp : 0 < p) (hq : 0 < q)
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support)
    (hbound : ∀ x ∈ μ.support, ∀ x' ∈ μ.support, ∀ y ∈ ν.support, ∀ y' ∈ ν.support,
      |(dist x x') ^ q - (dist y y') ^ q| ^ p ≤ lam) :
    partialGWPower p q lam μ ν = balancedGWPower p q μ ν := by
  obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨y₀, hy₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hlam := (Real.rpow_nonneg (abs_nonneg _) p).trans (hbound x₀ hx₀ x₀ hx₀ y₀ hy₀ y₀ hy₀)
  exact partialGWPower_eq_balancedGWPower_of_le_two_mul_lam hp hq hlam hμK hνK
    fun x hx x' hx' y hy y' hy' ↦ by linarith [hbound x hx x' hx' y hy y' hy']

/-- **Large-penalty coincidence for `partialGWDist` (`≤ 2 * lam` threshold)**: under the hypotheses
of `partialGWPower_eq_balancedGWPower_of_le_two_mul_lam`,
`partialGWDist p q lam μ ν = balancedGWDist p q μ ν`. -/
theorem partialGWDist_eq_balancedGWDist_of_le_two_mul_lam
    {p q lam : ℝ} (hp : 0 < p) (hq : 0 < q) (hlam : 0 ≤ lam)
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support)
    (hbound : ∀ x ∈ μ.support, ∀ x' ∈ μ.support, ∀ y ∈ ν.support, ∀ y' ∈ ν.support,
      |(dist x x') ^ q - (dist y y') ^ q| ^ p ≤ 2 * lam) :
    partialGWDist p q lam μ ν = balancedGWDist p q μ ν := by
  rw [partialGWDist_def, balancedGWDist_def,
    partialGWPower_eq_balancedGWPower_of_le_two_mul_lam hp hq hlam hμK hνK hbound]

/-- **Large-penalty coincidence for `partialGWDist` (`≤ lam` threshold)**: if
`|(dist x x') ^ q - (dist y y') ^ q| ^ p ≤ lam` on compact supports `μ.support` and `ν.support`
of probability measures `μ` and `ν`, then `partialGWDist p q lam μ ν = balancedGWDist p q μ ν`. -/
theorem partialGWDist_eq_balancedGWDist_of_le_lam
    {p q lam : ℝ} (hp : 0 < p) (hq : 0 < q)
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support)
    (hbound : ∀ x ∈ μ.support, ∀ x' ∈ μ.support, ∀ y ∈ ν.support, ∀ y' ∈ ν.support,
      |(dist x x') ^ q - (dist y y') ^ q| ^ p ≤ lam) :
    partialGWDist p q lam μ ν = balancedGWDist p q μ ν := by
  rw [partialGWDist_def, balancedGWDist_def,
    partialGWPower_eq_balancedGWPower_of_le_lam hp hq hμK hνK hbound]

/-- **Large-penalty convergence (`lam → ∞`)**: for compactly supported Borel probability measures
`μ` and `ν` on second-countable pseudometric spaces, with `0 < p` and `0 < q`,
`partialGWDist p q lam μ ν` is eventually constant and converges to `balancedGWDist p q μ ν` as
`lam → ∞`. -/
theorem tendsto_partialGWDist_atTop {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support) :
    Tendsto (fun lam ↦ partialGWDist p q lam μ ν) atTop (𝓝 (balancedGWDist p q μ ν)) := by
  set K : Set ((X × Y) × (X × Y)) := (μ.support ×ˢ ν.support) ×ˢ (μ.support ×ˢ ν.support)
  have hcont := partialGWKernel_continuous (X := X) (Y := Y) hq hp
  obtain ⟨M, hM⟩ := ((hμK.prod hνK).prod (hμK.prod hνK)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max M 0)] with lam hlam
  refine (partialGWDist_eq_balancedGWDist_of_le_lam hp hq hμK hνK fun x hx x' hx' y hy y' hy' ↦
    ?_).symm
  have hnorm := hM _ (⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩ : ((x, y), (x', y')) ∈ K)
  rw [Real.norm_of_nonneg (partialGWKernel_nonneg _ _ _ _ _ _), partialGWKernel_def] at hnorm
  exact hnorm.trans ((le_max_left M 0).trans hlam)

end CoincidenceAndBridge

end MeasureTheory
