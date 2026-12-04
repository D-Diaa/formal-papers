module

public import TauCeti.Probability.Distributions.Gaussian.Pi

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Zero-Symmetric Bodies, Standard Gaussian Product Measures, and Coordinate Slabs

This module develops the geometric, topological, and probabilistic theory of $0$-symmetric sets,
finite-dimensional standard Gaussian product measures, coordinate slabs, and symmetric hypercubes
underlying combinatorial discrepancy and vector balancing.

1. **Zero-symmetric sets** (`Discrepancy.IsZeroSymmetric`): subsets $K \subseteq E$ closed under
   negation ($x \in K \implies -x \in K$), their involutive-negation characterization $-K = K$,
   closure under intersections, odd preimages and images, scalar multiplication, and symmetric
   order intervals $[-R, R]$, together with nontrivial positive and negative witnesses.
2. **Standard Gaussian product measure** (`Discrepancy.gaussianPi`, `Discrepancy.gaussianPiFin`):
   the product probability measure $\gamma_\iota = \bigotimes_{i \in \iota} \mathcal{N}(0, 1)$ on
   $\iota \to \mathbb{R}$, its joint Lebesgue density bridge via
   `TauCeti.Probability.pi_gaussianReal_eq_withDensity`, coordinate reindexing and evaluation
   measure preservation, single-coordinate Gaussian tail bounds, and the explicit numerical bound
   $\mathcal{N}(0, 1)([-3/4, 3/4]) > 1/2$.
3. **Coordinate slabs, hypercubes, Šidák factorization, and the Banaszczyk threshold radius**
   (`Discrepancy.gaussianCoordSlab`, `Discrepancy.gaussianHypercube`,
   `Discrepancy.banaszczykHypercubeRadius`): coordinate slabs $S_i(R) = \{x \mid |x_i| \le R\}$
   and symmetric hypercubes $Q_\iota(R) = \{x \mid \forall i,\, |x_i| \le R\}$ at arbitrary index
   generality, closedness, convexity, compactness, Borel measurability, sup-norm closed-ball
   identification, exact product-measure factorization across coordinate slabs, multiplicative
   Šidák and additive union lower bounds, and Gaussian hypercube concentration at
   $R_{m,n} = \sqrt{2 \log(2nm)}$.

## Main declarations

* `Discrepancy.IsZeroSymmetric`, `Discrepancy.isZeroSymmetric_iff_neg_eq`,
  `Discrepancy.IsZeroSymmetric.inter`, `Discrepancy.isZeroSymmetric_iInter`,
  `Discrepancy.IsZeroSymmetric.preimage`, `Discrepancy.IsZeroSymmetric.image`,
  `Discrepancy.IsZeroSymmetric.smul`, `Discrepancy.isZeroSymmetric_Icc_neg`: $0$-symmetric sets and
  their algebraic and order-theoretic closure properties.
* `Discrepancy.gaussianPi`, `Discrepancy.gaussianPiFin`,
  `Discrepancy.instIsProbabilityMeasureGaussianPi`, `Discrepancy.gaussianPi_eq_withDensity`,
  `Discrepancy.measurePreserving_gaussianPi_piCongrLeft`,
  `Discrepancy.measurePreserving_eval_gaussianPi`: standard Gaussian product measure on
  $\iota \to \mathbb{R}$, joint Lebesgue density representation, and coordinate invariance.
* `Discrepancy.gaussianReal_real_Ioi_le`, `Discrepancy.gaussianReal_real_Iio_neg_le`,
  `Discrepancy.gaussianReal_real_abs_gt_le`, `Discrepancy.gaussianPi_real_abs_eval_gt_le`,
  `Discrepancy.setIntegral_exp_neg_sq_div_two_Icc_three_quarters_ge`,
  `Discrepancy.gaussianReal_real_Icc_three_quarters_gt_half`: one-dimensional and single-coordinate
  Gaussian tail bounds and explicit numerical interval lower bound on $[-3/4, 3/4]$.
* `Discrepancy.gaussianCoordSlab`, `Discrepancy.gaussianHypercube`,
  `Discrepancy.gaussianPi_real_coordSlab_eq`, `Discrepancy.gaussianReal_real_Icc_ge`,
  `Discrepancy.gaussianPi_real_coordSlab_ge`, `Discrepancy.gaussianHypercube_eq_closedBall`,
  `Discrepancy.gaussianPi_real_iInter_coordSlab_eq`,
  `Discrepancy.gaussianPi_real_iInter_coordSlab_eq_prod_coordSlab`,
  `Discrepancy.gaussianPi_real_gaussianHypercube_eq`: coordinate slabs, symmetric hypercubes, and
  exact Gaussian product-measure factorization.
* `Discrepancy.one_sub_exp_pow_le_gaussianPi_real_gaussianHypercube`,
  `Discrepancy.gaussianPi_real_gaussianHypercube_ge`, `Discrepancy.banaszczykHypercubeRadius`,
  `Discrepancy.gaussianPi_real_hypercube_banaszczykHypercubeRadius_ge`,
  `Discrepancy.one_half_le_gaussianPi_real_hypercube_banaszczykHypercubeRadius`,
  `Discrepancy.gaussianPiFin_real_hypercube_banaszczykHypercubeRadius_ge`,
  `Discrepancy.one_half_le_gaussianPiFin_real_hypercube_banaszczykHypercubeRadius`: multiplicative
  Šidák bound, additive union bound, and Gaussian concentration at the Banaszczyk threshold radius.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Pointwise ENNReal

namespace Discrepancy

/-! ### Section 1: Zero-Symmetric Sets and Standard Gaussian Product Measure -/

section ZeroSymmetric

/-- A subset $K$ of a type equipped with unary negation is $0$-symmetric if $-x \in K$ whenever
$x \in K$. -/
def IsZeroSymmetric {E : Type*} [Neg E] (K : Set E) : Prop :=
  ∀ x ∈ K, -x ∈ K

/-- Explicit definitional formula for `IsZeroSymmetric`. -/
theorem isZeroSymmetric_def {E : Type*} [Neg E] (K : Set E) :
    IsZeroSymmetric K = ∀ x ∈ K, -x ∈ K :=
  rfl

/-- Membership characterization of `IsZeroSymmetric`. -/
@[simp, grind =]
theorem isZeroSymmetric_iff {E : Type*} [Neg E] {K : Set E} :
    IsZeroSymmetric K ↔ ∀ x ∈ K, -x ∈ K :=
  Iff.rfl

/-- If $K$ is $0$-symmetric and $x \in K$, then $-x \in K$. -/
theorem IsZeroSymmetric.neg_mem {E : Type*} [Neg E] {K : Set E}
    (hK : IsZeroSymmetric K) {x : E} (hx : x ∈ K) : -x ∈ K :=
  hK x hx

/-- When negation is involutive, a set $K$ is $0$-symmetric if and only if $-K = K$. -/
theorem isZeroSymmetric_iff_neg_eq {E : Type*} [InvolutiveNeg E] {K : Set E} :
    IsZeroSymmetric K ↔ -K = K := by
  constructor
  · intro hK
    ext x
    simp only [mem_neg]
    exact ⟨fun hx ↦ by simpa using hK (-x) hx, fun hx ↦ by simpa using hK x hx⟩
  · intro h x hx
    have hx' : x ∈ -K := h.symm ▸ hx
    rwa [mem_neg] at hx'

/-- The empty set is $0$-symmetric. -/
theorem isZeroSymmetric_empty {E : Type*} [Neg E] : IsZeroSymmetric (∅ : Set E) :=
  fun _ hx ↦ False.elim hx

/-- The universal set is $0$-symmetric. -/
theorem isZeroSymmetric_univ {E : Type*} [Neg E] : IsZeroSymmetric (univ : Set E) :=
  fun _ _ ↦ mem_univ _

/-- The intersection of two $0$-symmetric sets is $0$-symmetric. -/
theorem IsZeroSymmetric.inter {E : Type*} [Neg E] {K L : Set E}
    (hK : IsZeroSymmetric K) (hL : IsZeroSymmetric L) : IsZeroSymmetric (K ∩ L) :=
  fun _ hx ↦ ⟨hK _ hx.1, hL _ hx.2⟩

/-- An arbitrary indexed intersection of $0$-symmetric sets is $0$-symmetric. -/
theorem isZeroSymmetric_iInter {ι : Sort*} {E : Type*} [Neg E] {K : ι → Set E}
    (hK : ∀ i, IsZeroSymmetric (K i)) : IsZeroSymmetric (⋂ i, K i) :=
  fun _ hx ↦ mem_iInter.2 fun i ↦ hK i _ (mem_iInter.1 hx i)

/-- The preimage of a $0$-symmetric set under an odd map is $0$-symmetric. -/
theorem IsZeroSymmetric.preimage {E F : Type*} [Neg E] [Neg F] {K : Set F}
    (hK : IsZeroSymmetric K) {f : E → F} (hf : ∀ x, f (-x) = -f x) :
    IsZeroSymmetric (f ⁻¹' K) := fun x hx ↦ by
  simp only [mem_preimage, hf]
  exact hK (f x) hx

/-- The image of a $0$-symmetric set under an odd map is $0$-symmetric. -/
theorem IsZeroSymmetric.image {E F : Type*} [Neg E] [Neg F] {K : Set E}
    (hK : IsZeroSymmetric K) {f : E → F} (hf : ∀ x, f (-x) = -f x) :
    IsZeroSymmetric (f '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨-x, hK x hx, hf x⟩

/-- Scaling a $0$-symmetric subset of a real module by a real scalar preserves $0$-symmetry. -/
theorem IsZeroSymmetric.smul {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : IsZeroSymmetric K) (c : ℝ) : IsZeroSymmetric (c • K) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨-x, hK x hx, smul_neg c x⟩

/-- In any partially ordered additive commutative group with order-compatible addition, every
symmetric closed interval $[-R, R]$ is $0$-symmetric. -/
theorem isZeroSymmetric_Icc_neg {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] (R : E) : IsZeroSymmetric (Icc (-R) R) :=
  fun _ hx ↦ ⟨neg_le_neg hx.2, neg_le.1 hx.1⟩

/-- Non-vacuity witness: there exists a $0$-symmetric subset of $\mathbb{R}$. -/
theorem exists_isZeroSymmetric : ∃ K : Set ℝ, IsZeroSymmetric K :=
  ⟨Icc (-1) 1, isZeroSymmetric_Icc_neg 1⟩

/-- Non-tautology witness: there exists a subset of $\mathbb{R}$ that is not $0$-symmetric. -/
theorem exists_not_isZeroSymmetric : ∃ K : Set ℝ, ¬ IsZeroSymmetric K :=
  ⟨{1}, fun h ↦ by
    have h1 : (-1 : ℝ) ∈ ({1} : Set ℝ) := h 1 rfl
    norm_num at h1⟩

/-- In any nontrivial additive commutative group, there exist a $0$-symmetric subset $K$ and a
nonzero element belonging to $K$. -/
theorem exists_nonzero_mem_isZeroSymmetric (E : Type*) [AddCommGroup E]
    [Nontrivial E] : ∃ (K : Set E) (v : E), v ≠ 0 ∧ v ∈ K ∧ IsZeroSymmetric K := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨{v, -v}, v, hv, Or.inl rfl, ?_⟩
  rintro x (rfl | rfl)
  · exact Or.inr rfl
  · simp

/-- Any nontrivial real module admits a subset that is not $0$-symmetric. -/
theorem exists_not_isZeroSymmetric_of_nontrivial (E : Type*) [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] : ∃ K : Set E, ¬ IsZeroSymmetric K := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨{v}, fun h ↦ ?_⟩
  have hneg : -v = v := by simpa using h v rfl
  have htwo : (2 : ℝ) • v = 0 := by
    calc
      (2 : ℝ) • v = v + v := two_smul ℝ v
      _ = v + -v := by rw [hneg]
      _ = 0 := add_neg_cancel v
  exact hv ((smul_eq_zero.1 htwo).resolve_left two_ne_zero)

end ZeroSymmetric

section GaussianProduct

/-- The standard Gaussian product measure $\gamma_\iota = \bigotimes_{i \in \iota} \mathcal{N}(0,1)$
on $\iota \to \mathbb{R}$ for a finite index type $\iota$. -/
noncomputable def gaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ gaussianReal 0 1)

/-- Explicit definitional formula for `gaussianPi`. -/
theorem gaussianPi_def (ι : Type*) [Fintype ι] :
    gaussianPi ι = Measure.pi (fun _ : ι ↦ gaussianReal 0 1) :=
  rfl

/-- The standard $m$-dimensional Gaussian product measure $\gamma_m$ on
$\mathrm{Fin}\, m \to \mathbb{R}$. -/
noncomputable abbrev gaussianPiFin (m : ℕ) : Measure (Fin m → ℝ) :=
  gaussianPi (Fin m)

/-- The standard Gaussian product measure `gaussianPi` on a finite index type $\iota$ is a
probability measure. -/
instance instIsProbabilityMeasureGaussianPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussianPi ι) := by
  rw [gaussianPi_def]
  infer_instance

/-- With respect to Lebesgue product measure on $\iota \to \mathbb{R}$, `gaussianPi` is weighted by
the joint standard Gaussian density $x \mapsto \prod_i \phi(x_i)$. -/
theorem gaussianPi_eq_withDensity (ι : Type*) [Fintype ι] :
    gaussianPi ι =
      (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) :=
  TauCeti.Probability.pi_gaussianReal_eq_withDensity ι

/-- Reindexing coordinates along an equivalence $e : \iota \simeq \kappa$ preserves `gaussianPi`. -/
theorem measurePreserving_gaussianPi_piCongrLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e)
      (gaussianPi ι) (gaussianPi κ) :=
  measurePreserving_piCongrLeft (fun _ : κ ↦ gaussianReal 0 1) e

/-- Under `gaussianPi`, each coordinate evaluation map $x \mapsto x_i$ is measure-preserving onto
$\mathcal{N}(0, 1)$. -/
theorem measurePreserving_eval_gaussianPi {ι : Type*} [Fintype ι] (i : ι) :
    MeasurePreserving (Function.eval i) (gaussianPi ι) (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i

private lemma setIntegral_gaussianPDFReal_Ioi_zero :
    ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 1 x = 1 / 2 := by
  have h_eq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ (√(2 * π))⁻¹ * rexp (-(1 / 2) * x ^ 2) := by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2
    ring
  rw [h_eq, integral_const_mul, integral_gaussian_Ioi (1 / 2)]
  have hpi : π / (1 / 2 : ℝ) = 2 * π := by ring
  rw [hpi, inv_mul_eq_div, div_div_cancel_left₀ (by positivity)]
  norm_num

private lemma setIntegral_Ioi_eq_setIntegral_Ioi_zero_add (f : ℝ → ℝ) (R : ℝ) :
    ∫ x in Ioi R, f x = ∫ u in Ioi (0 : ℝ), f (u + R) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun x ↦ (Ioi R).indicator f x) R]
  congr 1 with u
  simp only [indicator_apply, mem_Ioi, lt_add_iff_pos_left]

private lemma gaussianPDFReal_add_le {u R : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R) :
    gaussianPDFReal 0 1 (u + R) ≤ rexp (-R ^ 2 / 2) * gaussianPDFReal 0 1 u := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_left_comm, ← Real.exp_add]
  gcongr
  linarith [mul_nonneg hu hR]

/-- Upper tail bound for the standard normal distribution: for $R \ge 0$,
$\mathcal{N}(0, 1)((R, \infty)) \le \frac{1}{2} e^{-R^2/2}$. -/
theorem gaussianReal_real_Ioi_le {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 1).real (Ioi R) ≤ rexp (-R ^ 2 / 2) / 2 := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Ioi R),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x),
    setIntegral_Ioi_eq_setIntegral_Ioi_zero_add]
  have hint1 : IntegrableOn (fun u ↦ gaussianPDFReal 0 1 (u + R)) (Ioi 0) :=
    ((integrable_gaussianPDFReal 0 1).comp_add_right R).integrableOn
  have hint2 : IntegrableOn (fun u ↦ rexp (-R ^ 2 / 2) * gaussianPDFReal 0 1 u) (Ioi 0) :=
    ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn
  calc
    ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + R)
      ≤ ∫ u in Ioi (0 : ℝ), rexp (-R ^ 2 / 2) * gaussianPDFReal 0 1 u :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun u hu ↦
          gaussianPDFReal_add_le (le_of_lt hu) hR
    _ = rexp (-R ^ 2 / 2) / 2 := by
        rw [integral_const_mul, setIntegral_gaussianPDFReal_Ioi_zero, mul_one_div]

/-- Lower tail bound for the standard normal distribution: for $R \ge 0$,
$\mathcal{N}(0, 1)((-\infty, -R)) \le \frac{1}{2} e^{-R^2/2}$. -/
theorem gaussianReal_real_Iio_neg_le {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 1).real (Iio (-R)) ≤ rexp (-R ^ 2 / 2) / 2 := by
  have hsymm : gaussianReal 0 1 (Iio (-R)) = gaussianReal 0 1 (Ioi R) := by
    have hmap := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at hmap
    conv_lhs => rw [← hmap, Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp only [mem_preimage, mem_Iio, mem_Ioi, neg_lt_neg_iff]
  rw [measureReal_def, hsymm, ← measureReal_def]
  exact gaussianReal_real_Ioi_le hR

/-- Two-sided tail bound for the standard normal distribution: for $R \ge 0$,
$\mathcal{N}(0, 1)(\{x \in \mathbb{R} \mid R < |x|\}) \le e^{-R^2/2}$. -/
theorem gaussianReal_real_abs_gt_le {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 1).real {x : ℝ | R < |x|} ≤ rexp (-R ^ 2 / 2) := by
  have hsub : {x : ℝ | R < |x|} ⊆ {x : ℝ | R ≤ |x|} := fun x (hx : R < |x|) ↦ hx.le
  have hupper : {x : ℝ | R ≤ (id : ℝ → ℝ) x} = Ici R := rfl
  have hlower : {x : ℝ | R ≤ -(id : ℝ → ℝ) x} = Iic (-R) := by
    ext x
    simp only [mem_ofPred_eq, id_eq, mem_Iic, le_neg]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  calc
    (gaussianReal 0 1).real {x : ℝ | R < |x|}
      ≤ (gaussianReal 0 1).real {x : ℝ | R ≤ |x|} := measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {x : ℝ | R ≤ id x} +
          (gaussianReal 0 1).real {x : ℝ | R ≤ -id x} :=
        TauCeti.measureReal_le_abs_le_add (f := id)
    _ = (gaussianReal 0 1).real (Ioi R) + (gaussianReal 0 1).real (Iio (-R)) := by
        rw [hupper, hlower, measureReal_def, measureReal_def,
          ← Ioi_ae_eq_Ici.measure_eq, ← Iio_ae_eq_Iic.measure_eq,
          ← measureReal_def, ← measureReal_def]
    _ ≤ rexp (-R ^ 2 / 2) / 2 + rexp (-R ^ 2 / 2) / 2 :=
        add_le_add (gaussianReal_real_Ioi_le hR) (gaussianReal_real_Iio_neg_le hR)
    _ = rexp (-R ^ 2 / 2) := add_halves _

/-- Under `gaussianPi`, the single-coordinate tail $\{x : \iota \to \mathbb{R} \mid R < |x_i|\}$
has Gaussian measure at most $e^{-R^2/2}$ whenever $R \ge 0$. -/
theorem gaussianPi_real_abs_eval_gt_le {ι : Type*} [Fintype ι] (i : ι) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianPi ι).real {x : ι → ℝ | R < |x i|} ≤ rexp (-R ^ 2 / 2) := by
  have hm : MeasurableSet {y : ℝ | R < |y|} :=
    measurableSet_lt measurable_const measurable_norm
  have hpre : {x : ι → ℝ | R < |x i|} = Function.eval i ⁻¹' {y : ℝ | R < |y|} := rfl
  rw [hpre, measureReal_def,
    (measurePreserving_eval_gaussianPi i).measure_preimage hm.nullMeasurableSet,
    ← measureReal_def]
  exact gaussianReal_real_abs_gt_le hR

/-- Explicit lower bound $\int_{-3/4}^{3/4} e^{-x^2/2} \, dx \ge 87/64$. -/
theorem setIntegral_exp_neg_sq_div_two_Icc_three_quarters_ge :
    (87 / 64 : ℝ) ≤ ∫ x in Icc (-3 / 4 : ℝ) (3 / 4), rexp (-x ^ 2 / 2) := by
  have h_deriv : ∀ x ∈ uIcc (-3 / 4 : ℝ) (3 / 4),
      HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6) (1 - x ^ 2 / 2) x := by
    intro x _
    have hd := (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)
    convert hd using 1
    ring
  have hint_poly : IntervalIntegrable (fun x : ℝ ↦ 1 - x ^ 2 / 2) volume (-3 / 4) (3 / 4) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 - x ^ 2 / 2).intervalIntegrable _ _
  have hint_exp : IntervalIntegrable (fun x : ℝ ↦ rexp (-x ^ 2 / 2)) volume (-3 / 4) (3 / 4) :=
    (by fun_prop : Continuous fun x : ℝ ↦ rexp (-x ^ 2 / 2)).intervalIntegrable _ _
  have h_int_poly : ∫ x in (-3 / 4 : ℝ)..(3 / 4), (1 - x ^ 2 / 2) = 87 / 64 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hint_poly]
    norm_num
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-3 / 4 : ℝ) ≤ 3 / 4), ← h_int_poly]
  refine intervalIntegral.integral_mono_on (by norm_num) hint_poly hint_exp fun x _ ↦ ?_
  linarith [add_one_le_exp (-x ^ 2 / 2)]

/-- The one-dimensional standard Gaussian measure of $[-3/4, 3/4]$ exceeds $1/2$. -/
theorem gaussianReal_real_Icc_three_quarters_gt_half :
    (1 / 2 : ℝ) < (gaussianReal 0 1).real (Icc (-3 / 4) (3 / 4)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Icc (-3 / 4) (3 / 4)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  have h_eq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2
    ring
  rw [h_eq, integral_const_mul]
  have h_sqrt_lt : √(2 * π) < 87 / 32 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 87 / 32)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d2])
  have h_pos : 0 < √(2 * π) := by positivity
  calc
    (1 / 2 : ℝ) = (87 / 32 : ℝ)⁻¹ * (87 / 64) := by norm_num
    _ < (√(2 * π))⁻¹ * (87 / 64) := by gcongr
    _ ≤ (√(2 * π))⁻¹ * ∫ x in Icc (-3 / 4 : ℝ) (3 / 4), rexp (-x ^ 2 / 2) := by
        gcongr
        exact setIntegral_exp_neg_sq_div_two_Icc_three_quarters_ge

end GaussianProduct

/-! ### Section 2: Coordinate Slabs, Hypercubes, Šidák Factorization, and Banaszczyk Radius -/

section SlabsAndHypercubes

/-- The coordinate slab $S_i(R) = \{x : \iota \to \mathbb{R} \mid |x_i| \le R\}$ of half-width $R$
along coordinate $i \in \iota$. -/
def gaussianCoordSlab {ι : Type*} (i : ι) (R : ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | |x i| ≤ R}

/-- Explicit definitional formula for `gaussianCoordSlab`. -/
theorem gaussianCoordSlab_def {ι : Type*} (i : ι) (R : ℝ) :
    gaussianCoordSlab i R = {x : ι → ℝ | |x i| ≤ R} :=
  rfl

/-- Membership in `gaussianCoordSlab i R` is equivalent to $|x_i| \le R$. -/
@[simp, grind =]
theorem mem_gaussianCoordSlab_iff {ι : Type*} {i : ι} {R : ℝ} {x : ι → ℝ} :
    x ∈ gaussianCoordSlab i R ↔ |x i| ≤ R :=
  Iff.rfl

/-- The coordinate slab $S_i(R)$ is the preimage of $[-R, R]$ under coordinate evaluation at $i$. -/
theorem gaussianCoordSlab_eq_preimage_Icc {ι : Type*} (i : ι) (R : ℝ) :
    gaussianCoordSlab i R = (fun x : ι → ℝ ↦ x i) ⁻¹' Icc (-R) R := by
  ext x
  simp only [mem_gaussianCoordSlab_iff, mem_preimage, mem_Icc, abs_le]

/-- For $R \ge 0$, the zero vector belongs to `gaussianCoordSlab i R`. -/
theorem zero_mem_gaussianCoordSlab {ι : Type*} (i : ι) {R : ℝ} (hR : 0 ≤ R) :
    (0 : ι → ℝ) ∈ gaussianCoordSlab i R := by
  simpa using hR

/-- For $R \ge 0$, `gaussianCoordSlab i R` is nonempty. -/
theorem gaussianCoordSlab_nonempty {ι : Type*} (i : ι) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianCoordSlab i R).Nonempty :=
  ⟨0, zero_mem_gaussianCoordSlab i hR⟩

/-- For $R < 0$, `gaussianCoordSlab i R` is empty. -/
theorem gaussianCoordSlab_eq_empty_of_neg {ι : Type*} (i : ι) {R : ℝ} (hR : R < 0) :
    gaussianCoordSlab i R = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ not_le_of_gt (hR.trans_le (abs_nonneg (x i))) hx

/-- Monotonicity of `gaussianCoordSlab` in the half-width $R$. -/
theorem gaussianCoordSlab_mono {ι : Type*} (i : ι) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    gaussianCoordSlab i R₁ ⊆ gaussianCoordSlab i R₂ :=
  fun _ hx ↦ hx.trans hR

/-- Every coordinate slab `gaussianCoordSlab i R` is $0$-symmetric. -/
theorem isZeroSymmetric_gaussianCoordSlab {ι : Type*} (i : ι) (R : ℝ) :
    IsZeroSymmetric (gaussianCoordSlab i R) := fun x hx ↦ by
  simpa only [mem_gaussianCoordSlab_iff, Pi.neg_apply, abs_neg] using hx

/-- Every coordinate slab `gaussianCoordSlab i R` is invariant under point negation. -/
@[simp]
theorem gaussianCoordSlab_neg {ι : Type*} (i : ι) (R : ℝ) :
    -gaussianCoordSlab i R = gaussianCoordSlab i R :=
  isZeroSymmetric_iff_neg_eq.mp (isZeroSymmetric_gaussianCoordSlab i R)

/-- Every coordinate slab `gaussianCoordSlab i R` is convex. -/
theorem convex_gaussianCoordSlab {ι : Type*} (i : ι) (R : ℝ) :
    Convex ℝ (gaussianCoordSlab i R) := by
  have heq : gaussianCoordSlab i R = (LinearMap.proj (R := ℝ) i) ⁻¹' Icc (-R) R := by
    ext x
    simp only [mem_gaussianCoordSlab_iff, mem_preimage, LinearMap.proj_apply, mem_Icc, abs_le]
  rw [heq]
  exact (convex_Icc (-R) R).linear_preimage _

/-- Every coordinate slab `gaussianCoordSlab i R` is closed in the product topology. -/
theorem isClosed_gaussianCoordSlab {ι : Type*} (i : ι) (R : ℝ) :
    IsClosed (gaussianCoordSlab i R) :=
  isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const

/-- Every coordinate slab `gaussianCoordSlab i R` is measurable in the product $\sigma$-algebra on
$\iota \to \mathbb{R}$. -/
theorem measurableSet_gaussianCoordSlab {ι : Type*} (i : ι) (R : ℝ) :
    MeasurableSet (gaussianCoordSlab i R) := by
  rw [gaussianCoordSlab_eq_preimage_Icc]
  exact measurableSet_Icc.preimage (measurable_pi_apply i)

/-- Under `gaussianPi`, the Gaussian measure of `gaussianCoordSlab i R` equals the one-dimensional
standard Gaussian measure of $[-R, R]$. -/
theorem gaussianPi_real_coordSlab_eq {ι : Type*} [Fintype ι] (i : ι) (R : ℝ) :
    (gaussianPi ι).real (gaussianCoordSlab i R) = (gaussianReal 0 1).real (Icc (-R) R) := by
  rw [gaussianCoordSlab_eq_preimage_Icc, measureReal_def,
    (measurePreserving_eval_gaussianPi i).measure_preimage measurableSet_Icc.nullMeasurableSet,
    ← measureReal_def]

/-- Lower bound for the one-dimensional standard Gaussian measure of $[-R, R]$: for $R \ge 0$,
$\mathcal{N}(0, 1)([-R, R]) \ge 1 - e^{-R^2/2}$. -/
theorem gaussianReal_real_Icc_ge {R : ℝ} (hR : 0 ≤ R) :
    1 - rexp (-R ^ 2 / 2) ≤ (gaussianReal 0 1).real (Icc (-R) R) := by
  have hprob : (gaussianReal 0 1).real (Icc (-R) R) =
      1 - (gaussianReal 0 1).real (Icc (-R) R)ᶜ := by
    have hc := measureReal_compl (μ := gaussianReal 0 1) (s := Icc (-R) R) measurableSet_Icc
    rw [probReal_univ] at hc
    linarith
  have hcompl : (Icc (-R) R)ᶜ = {x : ℝ | R < |x|} := by
    ext x
    simp only [mem_compl_iff, mem_Icc, ← abs_le, mem_ofPred_eq, not_le]
  rw [hprob, sub_le_sub_iff_left, hcompl]
  exact gaussianReal_real_abs_gt_le hR

/-- Gaussian measure lower bound for a coordinate slab: for $R \ge 0$,
$\gamma_\iota(S_i(R)) \ge 1 - e^{-R^2/2}$. -/
theorem gaussianPi_real_coordSlab_ge {ι : Type*} [Fintype ι] (i : ι) {R : ℝ} (hR : 0 ≤ R) :
    1 - rexp (-R ^ 2 / 2) ≤ (gaussianPi ι).real (gaussianCoordSlab i R) := by
  rw [gaussianPi_real_coordSlab_eq]
  exact gaussianReal_real_Icc_ge hR

/-- The symmetric hypercube $Q_\iota(R) = [-R, R]^\iota = \{x : \iota \to \mathbb{R} \mid
\forall i,\, |x_i| \le R\}$ of half-width $R$ on an index type $\iota$. -/
def gaussianHypercube (ι : Type*) (R : ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ i, |x i| ≤ R}

/-- Explicit definitional formula for `gaussianHypercube`. -/
theorem gaussianHypercube_def (ι : Type*) (R : ℝ) :
    gaussianHypercube ι R = {x : ι → ℝ | ∀ i, |x i| ≤ R} :=
  rfl

/-- Membership in `gaussianHypercube ι R` is equivalent to $|x_i| \le R$ for all $i$. -/
@[simp, grind =]
theorem mem_gaussianHypercube_iff {ι : Type*} {R : ℝ} {x : ι → ℝ} :
    x ∈ gaussianHypercube ι R ↔ ∀ i, |x i| ≤ R :=
  Iff.rfl

/-- The symmetric hypercube `gaussianHypercube ι R` is the intersection of all coordinate slabs
`gaussianCoordSlab i R`. -/
theorem gaussianHypercube_eq_iInter_coordSlab (ι : Type*) (R : ℝ) :
    gaussianHypercube ι R = ⋂ i : ι, gaussianCoordSlab i R := by
  ext x
  simp only [mem_gaussianHypercube_iff, mem_iInter, mem_gaussianCoordSlab_iff]

/-- The symmetric hypercube `gaussianHypercube ι R` is the Cartesian product
$\prod_{i : \iota} [-R, R]$. -/
theorem gaussianHypercube_eq_pi_Icc (ι : Type*) (R : ℝ) :
    gaussianHypercube ι R = univ.pi (fun _ : ι ↦ Icc (-R) R) := by
  ext x
  simp only [mem_gaussianHypercube_iff, mem_univ_pi, mem_Icc, abs_le]

/-- The symmetric hypercube `gaussianHypercube ι R` coincides with the pointwise order interval
$[-R, R]$ in $\iota \to \mathbb{R}$. -/
theorem gaussianHypercube_eq_Icc (ι : Type*) (R : ℝ) :
    gaussianHypercube ι R = Icc (fun _ : ι ↦ -R) (fun _ : ι ↦ R) := by
  ext x
  simp only [mem_gaussianHypercube_iff, mem_Icc, Pi.le_def, abs_le, forall_and]

/-- On a finite index type $\iota$, for $R \ge 0$, membership in `gaussianHypercube ι R` is
equivalent to having supremum norm $\lVert x \rVert_\infty \le R$. -/
theorem mem_gaussianHypercube_iff_norm_le {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R)
    {x : ι → ℝ} : x ∈ gaussianHypercube ι R ↔ ‖x‖ ≤ R := by
  rw [mem_gaussianHypercube_iff, pi_norm_le_iff_of_nonneg hR]
  rfl

/-- On a finite index type $\iota$, for $R \ge 0$, `gaussianHypercube ι R` coincides with the closed
ball of radius $R$ centered at $0$ in the supremum norm on $\iota \to \mathbb{R}$. -/
theorem gaussianHypercube_eq_closedBall (ι : Type*) [Fintype ι] {R : ℝ} (hR : 0 ≤ R) :
    gaussianHypercube ι R = Metric.closedBall (0 : ι → ℝ) R := by
  ext x
  simp only [mem_gaussianHypercube_iff_norm_le hR, Metric.mem_closedBall, dist_zero_right]

/-- For $R \ge 0$, the zero vector belongs to `gaussianHypercube ι R`. -/
theorem zero_mem_gaussianHypercube {ι : Type*} {R : ℝ} (hR : 0 ≤ R) :
    (0 : ι → ℝ) ∈ gaussianHypercube ι R :=
  fun _ ↦ by simpa using hR

/-- For $R \ge 0$, `gaussianHypercube ι R` is nonempty. -/
theorem gaussianHypercube_nonempty {ι : Type*} {R : ℝ} (hR : 0 ≤ R) :
    (gaussianHypercube ι R).Nonempty :=
  ⟨0, zero_mem_gaussianHypercube hR⟩

/-- On a nonempty index type $\iota$, for $R < 0$, `gaussianHypercube ι R` is empty. -/
theorem gaussianHypercube_eq_empty_of_neg {ι : Type*} [Nonempty ι] {R : ℝ} (hR : R < 0) :
    gaussianHypercube ι R = ∅ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact eq_empty_of_forall_notMem fun x hx ↦
    not_le_of_gt (hR.trans_le (abs_nonneg (x i₀))) (hx i₀)

/-- Monotonicity of `gaussianHypercube` in the half-width $R$. -/
theorem gaussianHypercube_mono (ι : Type*) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    gaussianHypercube ι R₁ ⊆ gaussianHypercube ι R₂ :=
  fun _ hx i ↦ (hx i).trans hR

/-- Scaling `gaussianHypercube ι R` by a nonzero real scalar $c$ yields the hypercube of half-width
$|c| R$. -/
theorem smul_gaussianHypercube (ι : Type*) {c : ℝ} (hc : c ≠ 0) (R : ℝ) :
    c • gaussianHypercube ι R = gaussianHypercube ι (|c| * R) := by
  ext x
  simp only [mem_smul_set, mem_gaussianHypercube_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg c)
  · intro hx
    refine ⟨c⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hc x⟩
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
    exact (inv_mul_le_iff₀ hc_pos).mpr (hx i)

/-- The symmetric hypercube `gaussianHypercube ι R` is $0$-symmetric. -/
theorem isZeroSymmetric_gaussianHypercube (ι : Type*) (R : ℝ) :
    IsZeroSymmetric (gaussianHypercube ι R) := by
  rw [gaussianHypercube_eq_iInter_coordSlab]
  exact isZeroSymmetric_iInter fun i ↦ isZeroSymmetric_gaussianCoordSlab i R

/-- The symmetric hypercube `gaussianHypercube ι R` is invariant under point negation. -/
@[simp]
theorem gaussianHypercube_neg (ι : Type*) (R : ℝ) :
    -gaussianHypercube ι R = gaussianHypercube ι R :=
  isZeroSymmetric_iff_neg_eq.mp (isZeroSymmetric_gaussianHypercube ι R)

/-- The symmetric hypercube `gaussianHypercube ι R` is convex. -/
theorem convex_gaussianHypercube (ι : Type*) (R : ℝ) :
    Convex ℝ (gaussianHypercube ι R) := by
  rw [gaussianHypercube_eq_iInter_coordSlab]
  exact convex_iInter fun i ↦ convex_gaussianCoordSlab i R

/-- The symmetric hypercube `gaussianHypercube ι R` is closed in the product topology. -/
theorem isClosed_gaussianHypercube (ι : Type*) (R : ℝ) :
    IsClosed (gaussianHypercube ι R) := by
  rw [gaussianHypercube_eq_iInter_coordSlab]
  exact isClosed_iInter fun i ↦ isClosed_gaussianCoordSlab i R

/-- The symmetric hypercube `gaussianHypercube ι R` is compact in the product topology. -/
theorem isCompact_gaussianHypercube (ι : Type*) (R : ℝ) :
    IsCompact (gaussianHypercube ι R) := by
  rw [gaussianHypercube_eq_pi_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- On a countable index type $\iota$, `gaussianHypercube ι R` is measurable in the product
$\sigma$-algebra. -/
theorem measurableSet_gaussianHypercube (ι : Type*) [Countable ι] (R : ℝ) :
    MeasurableSet (gaussianHypercube ι R) := by
  rw [gaussianHypercube_eq_iInter_coordSlab]
  exact MeasurableSet.iInter fun i ↦ measurableSet_gaussianCoordSlab i R

/-- An indexed intersection of coordinate slabs with half-widths $R_i$ equals the Cartesian product
$\prod_{i : \iota} [-R_i, R_i]$. -/
theorem iInter_gaussianCoordSlab_eq_pi_Icc {ι : Type*} (R : ι → ℝ) :
    (⋂ i : ι, gaussianCoordSlab i (R i)) = univ.pi (fun i : ι ↦ Icc (-R i) (R i)) := by
  ext x
  simp only [mem_iInter, mem_gaussianCoordSlab_iff, mem_univ_pi, mem_Icc, abs_le]

/-- Under `gaussianPi`, the measure of a Cartesian product of sets equals the product of their
one-dimensional standard Gaussian measures. -/
@[simp]
theorem gaussianPi_real_pi {ι : Type*} [Fintype ι] (s : ∀ _ : ι, Set ℝ) :
    (gaussianPi ι).real (univ.pi s) = ∏ i : ι, (gaussianReal 0 1).real (s i) := by
  rw [measureReal_def, gaussianPi_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Exact Gaussian product-measure factorization across coordinate slabs:
$\gamma_\iota(\bigcap_{i \in \iota} S_i(R_i)) = \prod_{i \in \iota} \mathcal{N}(0,1)([-R_i, R_i])$.
-/
theorem gaussianPi_real_iInter_coordSlab_eq {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    (gaussianPi ι).real (⋂ i : ι, gaussianCoordSlab i (R i)) =
      ∏ i : ι, (gaussianReal 0 1).real (Icc (-R i) (R i)) := by
  rw [iInter_gaussianCoordSlab_eq_pi_Icc, gaussianPi_real_pi]

/-- Exact independence of coordinate slabs under `gaussianPi`:
$\gamma_\iota(\bigcap_{i \in \iota} S_i(R_i)) = \prod_{i \in \iota} \gamma_\iota(S_i(R_i))$. -/
theorem gaussianPi_real_iInter_coordSlab_eq_prod_coordSlab {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    (gaussianPi ι).real (⋂ i : ι, gaussianCoordSlab i (R i)) =
      ∏ i : ι, (gaussianPi ι).real (gaussianCoordSlab i (R i)) := by
  rw [gaussianPi_real_iInter_coordSlab_eq]
  exact Finset.prod_congr rfl fun i _ ↦ (gaussianPi_real_coordSlab_eq i (R i)).symm

/-- Exact Gaussian measure of the symmetric hypercube $Q_\iota(R)$:
$\gamma_\iota(Q_\iota(R)) = \mathcal{N}(0, 1)([-R, R])^{|\iota|}$. -/
theorem gaussianPi_real_gaussianHypercube_eq (ι : Type*) [Fintype ι] (R : ℝ) :
    (gaussianPi ι).real (gaussianHypercube ι R) =
      (gaussianReal 0 1).real (Icc (-R) R) ^ Fintype.card ι := by
  rw [gaussianHypercube_eq_iInter_coordSlab,
    gaussianPi_real_iInter_coordSlab_eq (fun _ : ι ↦ R),
    Finset.prod_const, Finset.card_univ]

/-- Multiplicative Šidák product lower bound for the Gaussian measure of `gaussianHypercube`: for
$R \ge 0$, $(1 - e^{-R^2/2})^{|\iota|} \le \gamma_\iota(Q_\iota(R))$. -/
theorem one_sub_exp_pow_le_gaussianPi_real_gaussianHypercube {ι : Type*} [Fintype ι] {R : ℝ}
    (hR : 0 ≤ R) :
    (1 - rexp (-R ^ 2 / 2)) ^ Fintype.card ι ≤
      (gaussianPi ι).real (gaussianHypercube ι R) := by
  rw [gaussianPi_real_gaussianHypercube_eq]
  have hexp_le : rexp (-R ^ 2 / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact pow_le_pow_left₀ (by linarith) (gaussianReal_real_Icc_ge hR) (Fintype.card ι)

/-- Additive union-bound lower bound for the Gaussian measure of `gaussianHypercube`: for $R \ge 0$,
$1 - |\iota| e^{-R^2/2} \le \gamma_\iota(Q_\iota(R))$. -/
theorem gaussianPi_real_gaussianHypercube_ge {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R) :
    1 - (Fintype.card ι : ℝ) * rexp (-R ^ 2 / 2) ≤
      (gaussianPi ι).real (gaussianHypercube ι R) := by
  have hprob : (gaussianPi ι).real (gaussianHypercube ι R) =
      1 - (gaussianPi ι).real (gaussianHypercube ι R)ᶜ := by
    have hc := measureReal_compl (μ := gaussianPi ι) (measurableSet_gaussianHypercube ι R)
    rw [probReal_univ] at hc
    linarith
  have hcompl : (gaussianHypercube ι R)ᶜ = ⋃ i : ι, {x : ι → ℝ | R < |x i|} := by
    ext x
    simp only [mem_compl_iff, mem_gaussianHypercube_iff, not_forall, not_le, mem_iUnion,
      mem_ofPred_eq]
  rw [hprob, sub_le_sub_iff_left, hcompl]
  calc
    (gaussianPi ι).real (⋃ i : ι, {x : ι → ℝ | R < |x i|})
      ≤ ∑ i : ι, (gaussianPi ι).real {x : ι → ℝ | R < |x i|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : ι, rexp (-R ^ 2 / 2) :=
        Finset.sum_le_sum fun i _ ↦ gaussianPi_real_abs_eval_gt_le i hR
    _ = (Fintype.card ι : ℝ) * rexp (-R ^ 2 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The Banaszczyk hypercube threshold half-width $R_{m, n}$, equal to $0$ when $m = 0$ or $n = 0$
and to $\sqrt{2 \log(2nm)}$ when $m, n \ge 1$, at which an $m$-dimensional symmetric hypercube has
Gaussian measure at least $1 - 1/(2n)$. -/
noncomputable def banaszczykHypercubeRadius (m n : ℕ) : ℝ :=
  if m = 0 ∨ n = 0 then 0 else √(2 * Real.log (2 * (n : ℝ) * (m : ℝ)))

/-- Explicit definitional formula for `banaszczykHypercubeRadius`. -/
theorem banaszczykHypercubeRadius_def (m n : ℕ) :
    banaszczykHypercubeRadius m n =
      if m = 0 ∨ n = 0 then 0 else √(2 * Real.log (2 * (n : ℝ) * (m : ℝ))) :=
  rfl

/-- For $m > 0$ and $n > 0$, `banaszczykHypercubeRadius m n` equals $\sqrt{2 \log(2nm)}$. -/
theorem banaszczykHypercubeRadius_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    banaszczykHypercubeRadius m n = √(2 * Real.log (2 * (n : ℝ) * (m : ℝ))) := by
  rw [banaszczykHypercubeRadius_def, ite_eq_right]
  push Not
  exact ⟨hm.ne', hn.ne'⟩

/-- At $m = 0$, the Banaszczyk hypercube radius vanishes. -/
@[simp]
theorem banaszczykHypercubeRadius_zero_left (n : ℕ) :
    banaszczykHypercubeRadius 0 n = 0 := by
  simp [banaszczykHypercubeRadius_def]

/-- At $n = 0$, the Banaszczyk hypercube radius vanishes. -/
@[simp]
theorem banaszczykHypercubeRadius_zero_right (m : ℕ) :
    banaszczykHypercubeRadius m 0 = 0 := by
  simp [banaszczykHypercubeRadius_def]

/-- The Banaszczyk hypercube radius is always nonnegative. -/
theorem banaszczykHypercubeRadius_nonneg (m n : ℕ) :
    0 ≤ banaszczykHypercubeRadius m n := by
  rw [banaszczykHypercubeRadius_def]
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

/-- For $m > 0$ and $n > 0$, the square of `banaszczykHypercubeRadius m n` equals $2 \log(2nm)$. -/
theorem sq_banaszczykHypercubeRadius {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    banaszczykHypercubeRadius m n ^ 2 = 2 * Real.log (2 * (n : ℝ) * (m : ℝ)) := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hlog : 0 ≤ Real.log (2 * (n : ℝ) * (m : ℝ)) := Real.log_nonneg (by nlinarith)
  rw [banaszczykHypercubeRadius_of_pos hm hn, Real.sq_sqrt (by positivity)]

/-- For $m > 0$ and $n > 0$, the Banaszczyk hypercube radius $\sqrt{2 \log(2nm)}$ is at least $1$.
-/
theorem one_le_banaszczykHypercubeRadius {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    1 ≤ banaszczykHypercubeRadius m n := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h2nm : (2 : ℝ) ≤ 2 * (n : ℝ) * (m : ℝ) := by nlinarith
  have hexp_half : rexp (1 / 2) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ rexp (-1 / 2) := by linarith [add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : rexp (-1 / 2) * rexp (1 / 2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have h3 : 0 ≤ rexp (1 / 2) := (Real.exp_pos _).le
    nlinarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ) * (m : ℝ)) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact hexp_half.trans h2nm
  rw [banaszczykHypercubeRadius_of_pos hm hn, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith)

/-- For $m > 0$ and $n > 0$, the Banaszczyk hypercube radius is strictly positive. -/
theorem banaszczykHypercubeRadius_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    0 < banaszczykHypercubeRadius m n :=
  zero_lt_one.trans_le (one_le_banaszczykHypercubeRadius hm hn)

/-- On any nonempty finite index type $\iota$, for $n > 0$, the Gaussian measure of the hypercube of
radius `banaszczykHypercubeRadius (Fintype.card ι) n` is at least $1 - 1 / (2n)$. -/
theorem gaussianPi_real_hypercube_banaszczykHypercubeRadius_ge {ι : Type*} [Fintype ι]
    [Nonempty ι] {n : ℕ} (hn : 0 < n) :
    1 - 1 / (2 * (n : ℝ)) ≤
      (gaussianPi ι).real
        (gaussianHypercube ι (banaszczykHypercubeRadius (Fintype.card ι) n)) := by
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  have hge := gaussianPi_real_gaussianHypercube_ge (ι := ι)
    (banaszczykHypercubeRadius_nonneg (Fintype.card ι) n)
  have hexp : -(banaszczykHypercubeRadius (Fintype.card ι) n) ^ 2 / 2 =
      -Real.log (2 * (n : ℝ) * (Fintype.card ι : ℝ)) := by
    rw [sq_banaszczykHypercubeRadius hm hn]
    ring
  have hm_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h_rhs :
      (Fintype.card ι : ℝ) * rexp (-(banaszczykHypercubeRadius (Fintype.card ι) n) ^ 2 / 2) =
        1 / (2 * (n : ℝ)) := by
    rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  linarith

/-- On any nonempty finite index type $\iota$, for $n > 0$, the Gaussian measure of the Banaszczyk
hypercube is at least $1 / 2$. -/
theorem one_half_le_gaussianPi_real_hypercube_banaszczykHypercubeRadius {ι : Type*} [Fintype ι]
    [Nonempty ι] {n : ℕ} (hn : 0 < n) :
    (1 / 2 : ℝ) ≤
      (gaussianPi ι).real
        (gaussianHypercube ι (banaszczykHypercubeRadius (Fintype.card ι) n)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h1 : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have hdiv : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  exact h1.trans (gaussianPi_real_hypercube_banaszczykHypercubeRadius_ge hn)

/-- Specialization to $\mathrm{Fin}\, m$: for $m > 0$ and $n > 0$, the $m$-dimensional Gaussian
measure of `gaussianHypercube (Fin m) (banaszczykHypercubeRadius m n)` is at least $1 - 1 / (2n)$.
-/
theorem gaussianPiFin_real_hypercube_banaszczykHypercubeRadius_ge {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    1 - 1 / (2 * (n : ℝ)) ≤
      (gaussianPiFin m).real (gaussianHypercube (Fin m) (banaszczykHypercubeRadius m n)) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa only [Fintype.card_fin] using
    gaussianPi_real_hypercube_banaszczykHypercubeRadius_ge (ι := Fin m) hn

/-- Specialization to $\mathrm{Fin}\, m$: for $m > 0$ and $n > 0$, the $m$-dimensional Gaussian
measure of `gaussianHypercube (Fin m) (banaszczykHypercubeRadius m n)` is at least $1 / 2$. -/
theorem one_half_le_gaussianPiFin_real_hypercube_banaszczykHypercubeRadius {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    (1 / 2 : ℝ) ≤
      (gaussianPiFin m).real (gaussianHypercube (Fin m) (banaszczykHypercubeRadius m n)) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa only [Fintype.card_fin] using
    one_half_le_gaussianPi_real_hypercube_banaszczykHypercubeRadius (ι := Fin m) hn

/-- Non-vacuity witness on $\mathrm{Fin}\, 2 \to \mathbb{R}$: there exists a nonzero vector
belonging to the unit hypercube `gaussianHypercube (Fin 2) 1`, which has Gaussian measure at least
$1/2$ at the Banaszczyk threshold radius $R_{2, 1}$. -/
theorem exists_mem_gaussianHypercube_fin2 :
    ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ x ∈ gaussianHypercube (Fin 2) 1 ∧
      (1 / 2 : ℝ) ≤
        (gaussianPiFin 2).real (gaussianHypercube (Fin 2) (banaszczykHypercubeRadius 2 1)) := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨x, ?_, ?_,
    one_half_le_gaussianPiFin_real_hypercube_banaszczykHypercubeRadius two_pos one_pos⟩
  · intro h
    have h0 : x 0 = 0 := congrFun h 0
    norm_num [x] at h0
  · intro i
    by_cases hi : i = 0 <;> simp [x, hi]

/-- Non-tautology witness on $\mathrm{Fin}\, 2 \to \mathbb{R}$: there exists a vector belonging to
`gaussianCoordSlab 0 1` that does not belong to `gaussianHypercube (Fin 2) 1`. -/
theorem exists_mem_gaussianCoordSlab_not_mem_gaussianHypercube_fin2 :
    ∃ x : Fin 2 → ℝ, x ∈ gaussianCoordSlab (0 : Fin 2) 1 ∧
      x ∉ gaussianHypercube (Fin 2) 1 := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  refine ⟨x, ?_, ?_⟩
  · simp [x]
  · simp only [mem_gaussianHypercube_iff, not_forall, not_le]
    exact ⟨1, by norm_num [x]⟩

end SlabsAndHypercubes

end Discrepancy
