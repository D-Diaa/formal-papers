module

public import PaperLib.Analysis.Fourier.AlgebraicDualRigidity.Basic

import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness

/-!
# Fourier–Stieltjes Haar Characterization and Sharpness Witnesses on the Algebraic Plane Dual

This module formalizes the Fourier–Stieltjes characterization of normalized Haar measure on the
algebraic plane dual `AlgPlaneDual`, together with a positive Haar witness and two sharpness
counterexamples under standard Lean axioms:

1. **Fourier–Stieltjes Haar characterization**:
   `eq_haarProb_iff_forall_ne_zero_integral_evalChar_eq_zero` (in
   `PaperLib.Analysis.Fourier.AlgebraicDualRigidity`) proves via
   `TauCeti.Analysis.Fourier.Pontryagin.Uniqueness` that a Borel probability measure `ν` on
   `AlgPlaneDual` coincides with `TauCeti.haarProb AlgPlaneDual` if and only if every nonzero
   evaluation character `AlgebraicPlane.evalChar z` integrates to `0` against `ν`.
2. **Base case & Dirac sharpness**: `haarProb_algUnitCircle_invariant_and_wild_fourier` records
   `AlgUnitCircle`-invariance, `AlgebraicPlane.contCharSubgroup`-nullity, and vanishing of nonzero
   evaluation-character integrals for `TauCeti.haarProb AlgPlaneDual`, while
   `dirac_one_algUnitCircle_invariant_sharpness` shows that `Measure.dirac (1 : AlgPlaneDual)` is
   `AlgUnitCircle`-invariant yet assigns mass `1` to `AlgebraicPlane.contCharSubgroup` and has
   `∫ evalChar 1 = 1 ≠ 0`.
3. **Sharpness over $\mathbb{Q}(i)$**: `GaussianRat`, `GaussianUnitCircle`, `GaussianDual`,
   `gaussianContCharSubgroup`, the `GaussianUnitCircle`-invariant $3$-local subring `z3Gaussian`,
   its closed annihilator `z3Annihilator ≤ GaussianDual` (meeting `gaussianContCharSubgroup` only
   at `1` and admitting `ZMod (3 ^ k)`-compatible characters of arbitrarily high order so
   `TauCeti.haarProb z3Annihilator {1} = 0`), and `gaussianRat_haarRigidity_counterexample`
   (`threeLocalMeasure` is `GaussianUnitCircle`-invariant and vanishes on
   `gaussianContCharSubgroup`, yet `∫ d (.ofAdd 1) ∂threeLocalMeasure = 1 ≠ 0`).

## Main declarations

All declarations live in `namespace PaperLib.Analysis.Fourier.AlgebraicDualRigidity`:

* `eq_haarProb_iff_forall_ne_zero_integral_evalChar_eq_zero`
* `haarProb_algUnitCircle_invariant_and_wild_fourier`
* `dirac_one_algUnitCircle_invariant_sharpness`
* `GaussianRat`, `GaussianUnitCircle`, `GaussianDual`, `gaussianContCharSubgroup`, `z3Gaussian`,
  `z3Annihilator`, `threeAdicChar`, `threeLocalMeasure`, `gaussianRat_haarRigidity_counterexample`

## References

* Walter Rudin, *Fourier Analysis on Groups*, Wiley, 1990, DOI: `10.1002/9781118165621`.
* Gerald B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2016,
  DOI: `10.1201/b19172`.
* Walter Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, ISBN: `0-07-054236-8`.
* Peter Walters, *An Introduction to Ergodic Theory*, Springer, 1982,
  DOI: `10.1007/978-1-4612-5775-2`.
-/

public section

noncomputable section

open Complex MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Analysis.Fourier.AlgebraicDualRigidity

/-! ### 1. Fourier–Stieltjes Characterization, Haar Base Case, and Dirac Sharpness -/

section HaarCharacterizationAndDirac

open _root_.AlgebraicPlane

/-- **Fourier-Stieltjes characterization of normalized Haar measure on `AlgPlaneDual`**: a Borel
probability measure `ν` on `AlgPlaneDual` coincides with `TauCeti.haarProb AlgPlaneDual` if and
only if every nonzero evaluation character `evalChar z` integrates to `0` against `ν`. -/
theorem eq_haarProb_iff_forall_ne_zero_integral_evalChar_eq_zero
    (ν : Measure AlgPlaneDual) [IsProbabilityMeasure ν] :
    ν = TauCeti.haarProb AlgPlaneDual ↔
      ∀ z : AlgebraicPlane, z ≠ 0 → ∫ d : AlgPlaneDual, (evalChar z d : ℂ) ∂ν = 0 := by
  constructor
  · rintro rfl z hz
    classical
    have h := integral_evalChar_haarProb z
    rwa [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hz] at h
  · intro hvanish
    classical
    let P : FiniteMeasure AlgPlaneDual := ⟨ν, inferInstance⟩
    let Q : FiniteMeasure AlgPlaneDual := ⟨TauCeti.haarProb AlgPlaneDual, inferInstance⟩
    have htrans : ∀ z : AlgebraicPlane,
        P.pontryaginMeasureTransform z = Q.pontryaginMeasureTransform z := by
      intro z
      rw [FiniteMeasure.pontryaginMeasureTransform_apply,
        FiniteMeasure.pontryaginMeasureTransform_apply]
      change ∫ d : AlgPlaneDual, (evalChar z d : ℂ) ∂ν =
        ∫ d : AlgPlaneDual, (evalChar z d : ℂ) ∂(TauCeti.haarProb AlgPlaneDual)
      by_cases hz : z = 0
      · subst hz; simp
      · rw [hvanish z hz, integral_evalChar_haarProb, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hz]
    exact congrArg FiniteMeasure.toMeasure
      (FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq htrans)

/-- **Positive base case**: the normalized Haar probability measure
`TauCeti.haarProb AlgPlaneDual` is `AlgUnitCircle`-invariant, assigns measure `0` to
`contCharSubgroup`, and has vanishing evaluation-character integrals for every `z ≠ 0`. -/
theorem haarProb_algUnitCircle_invariant_and_wild_fourier :
    (∀ u : AlgUnitCircle,
      Measure.map (AlgUnitCircle.dualAct u) (TauCeti.haarProb AlgPlaneDual) =
        TauCeti.haarProb AlgPlaneDual) ∧
    TauCeti.haarProb AlgPlaneDual (contCharSubgroup : Set AlgPlaneDual) = 0 ∧
    (∀ z : AlgebraicPlane, z ≠ 0 →
      ∫ d : AlgPlaneDual, (evalChar z d : ℂ) ∂(TauCeti.haarProb AlgPlaneDual) = 0) :=
  ⟨fun u ↦ (AlgUnitCircle.measurePreserving_dualAct u).map_eq, haarProb_contCharSubgroup_eq_zero,
    fun z hz ↦ by
      classical
      rw [integral_evalChar_haarProb, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hz]⟩

/-- **Sharpness counterexample (dropping continuous-subgroup nullity)**: the Dirac measure at the
identity character `Measure.dirac (1 : AlgPlaneDual)` is an `AlgUnitCircle`-invariant Borel
probability measure on `AlgPlaneDual`, yet assigns measure `1` to `contCharSubgroup`, gives
character integral `1 ≠ 0` at `1 : AlgebraicPlane`, and differs from
`TauCeti.haarProb AlgPlaneDual`. -/
theorem dirac_one_algUnitCircle_invariant_sharpness :
    IsProbabilityMeasure (Measure.dirac (1 : AlgPlaneDual)) ∧
    (∀ u : AlgUnitCircle,
      Measure.map (AlgUnitCircle.dualAct u) (Measure.dirac (1 : AlgPlaneDual)) =
        Measure.dirac (1 : AlgPlaneDual)) ∧
    Measure.dirac (1 : AlgPlaneDual) (contCharSubgroup : Set AlgPlaneDual) = 1 ∧
    (∫ d : AlgPlaneDual, (evalChar 1 d : ℂ) ∂(Measure.dirac (1 : AlgPlaneDual)) = 1 ∧
      ∫ d : AlgPlaneDual, (evalChar 1 d : ℂ) ∂(Measure.dirac (1 : AlgPlaneDual)) ≠ 0) ∧
    Measure.dirac (1 : AlgPlaneDual) ≠ TauCeti.haarProb AlgPlaneDual := by
  have hint : ∫ d : AlgPlaneDual, (evalChar 1 d : ℂ) ∂(Measure.dirac (1 : AlgPlaneDual)) = 1 := by
    rw [MeasureTheory.integral_dirac' _ _ (continuous_coe_evalChar 1).stronglyMeasurable]; simp
  refine ⟨inferInstance, fun u ↦ ?_, ?_, ⟨hint, hint ▸ one_ne_zero⟩, ?_⟩
  · rw [Measure.map_dirac' (AlgUnitCircle.measurable_dualAct u) 1, map_one]
  · rw [Measure.dirac_apply' _ measurableSet_contCharSubgroup,
      Set.indicator_of_mem (contCharSubgroup.one_mem), Pi.one_apply]
  · intro hEq
    have h1 := congrArg (fun μ : Measure AlgPlaneDual ↦ μ (contCharSubgroup : Set AlgPlaneDual)) hEq
    rw [Measure.dirac_apply' _ measurableSet_contCharSubgroup,
      Set.indicator_of_mem (contCharSubgroup.one_mem), Pi.one_apply,
      haarProb_contCharSubgroup_eq_zero] at h1
    exact one_ne_zero h1

end HaarCharacterizationAndDirac

/-! ### 2. Sharpness Counterexample Over $\mathbb{Q}(i)$ -/

section GaussianCounterexample

/-- The field $\mathbb{Q}(i)$ of Gaussian rationals `re + i * im`, equipped with the discrete
topology and discrete Borel $\sigma$-algebra. -/
@[ext]
structure GaussianRat where
  /-- Real rational coordinate. -/
  re : ℚ
  /-- Imaginary rational coordinate. -/
  im : ℚ

namespace GaussianRat

/-- Additive identity on `GaussianRat`. -/
instance instZero : Zero GaussianRat := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity on `GaussianRat`. -/
instance instOne : One GaussianRat := ⟨⟨1, 0⟩⟩

/-- Addition on `GaussianRat`. -/
instance instAdd : Add GaussianRat := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩

/-- Negation on `GaussianRat`. -/
instance instNeg : Neg GaussianRat := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩

/-- Subtraction on `GaussianRat`. -/
instance instSub : Sub GaussianRat := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩

/-- Multiplication on `GaussianRat`. -/
instance instMul : Mul GaussianRat :=
  ⟨fun z w ↦ ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

/-- Inversion on `GaussianRat`. -/
instance instInv : Inv GaussianRat :=
  ⟨fun z ↦ ⟨z.re / (z.re ^ 2 + z.im ^ 2), -z.im / (z.re ^ 2 + z.im ^ 2)⟩⟩

/-- Division on `GaussianRat`. -/
instance instDiv : Div GaussianRat := ⟨fun z w ↦ z * w⁻¹⟩

/-- Natural scalar multiplication on `GaussianRat`. -/
instance instSMulNat : SMul ℕ GaussianRat := ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩

/-- Integer scalar multiplication on `GaussianRat`. -/
instance instSMulInt : SMul ℤ GaussianRat := ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩

/-- Nonnegative rational scalar multiplication on `GaussianRat`. -/
instance instSMulNNRat : SMul ℚ≥0 GaussianRat := ⟨fun q z ↦ ⟨(q : ℚ) * z.re, (q : ℚ) * z.im⟩⟩

/-- Rational scalar multiplication on `GaussianRat`. -/
instance instSMulRat : SMul ℚ GaussianRat := ⟨fun q z ↦ ⟨q * z.re, q * z.im⟩⟩

/-- Canonical coercion `ℕ → GaussianRat`. -/
instance instNatCast : NatCast GaussianRat := ⟨fun n ↦ ⟨n, 0⟩⟩

/-- Canonical coercion `ℤ → GaussianRat`. -/
instance instIntCast : IntCast GaussianRat := ⟨fun n ↦ ⟨n, 0⟩⟩

/-- Canonical coercion `ℚ≥0 → GaussianRat`. -/
instance instNNRatCast : NNRatCast GaussianRat := ⟨fun q ↦ ⟨q, 0⟩⟩

/-- Canonical coercion `ℚ → GaussianRat`. -/
instance instRatCast : RatCast GaussianRat := ⟨fun q ↦ ⟨q, 0⟩⟩

/-- Natural power on `GaussianRat`. -/
instance instPowNat : Pow GaussianRat ℕ :=
  ⟨fun z n ↦ Nat.rec 1 (fun _ acc ↦ acc * z) n⟩

/-- Integer power on `GaussianRat`. -/
instance instPowInt : Pow GaussianRat ℤ :=
  ⟨fun z n ↦ match n with
    | Int.ofNat k => z ^ k
    | Int.negSucc k => (z ^ (k + 1))⁻¹⟩

@[simp] theorem zero_re : (0 : GaussianRat).re = 0 := rfl

@[simp] theorem zero_im : (0 : GaussianRat).im = 0 := rfl

@[simp] theorem one_re : (1 : GaussianRat).re = 1 := rfl

@[simp] theorem one_im : (1 : GaussianRat).im = 0 := rfl

@[simp] theorem add_re (z w : GaussianRat) : (z + w).re = z.re + w.re := rfl

@[simp] theorem add_im (z w : GaussianRat) : (z + w).im = z.im + w.im := rfl

@[simp] theorem neg_re (z : GaussianRat) : (-z).re = -z.re := rfl

@[simp] theorem neg_im (z : GaussianRat) : (-z).im = -z.im := rfl

@[simp] theorem sub_re (z w : GaussianRat) : (z - w).re = z.re - w.re := rfl

@[simp] theorem sub_im (z w : GaussianRat) : (z - w).im = z.im - w.im := rfl

@[simp] theorem mul_re (z w : GaussianRat) : (z * w).re = z.re * w.re - z.im * w.im := rfl

@[simp] theorem mul_im (z w : GaussianRat) : (z * w).im = z.re * w.im + z.im * w.re := rfl

@[simp] theorem ratCast_re (q : ℚ) : (q : GaussianRat).re = q := rfl

@[simp] theorem ratCast_im (q : ℚ) : (q : GaussianRat).im = 0 := rfl

/-- Field structure on `GaussianRat`, pulled back from `ℂ`. -/
instance instField : Field GaussianRat :=
  let toC : GaussianRat → ℂ := fun z ↦ ⟨z.re, z.im⟩
  have hInj : Function.Injective toC := fun _ _ h ↦
    GaussianRat.ext (Rat.cast_injective (congrArg Complex.re h))
      (Rat.cast_injective (congrArg Complex.im h))
  have hMul (a b : GaussianRat) : toC (a * b) = toC a * toC b := by
    apply Complex.ext <;> simp [toC]
  have hInv (a : GaussianRat) : toC a⁻¹ = (toC a)⁻¹ := by
    apply Complex.ext <;>
      simp [toC, Inv.inv, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, sq]
  have hPowNat (z : GaussianRat) (n : ℕ) : toC (z ^ n) = (toC z) ^ n := by
    induction n with
    | zero =>
      change toC (1 : GaussianRat) = (toC z) ^ 0
      rw [pow_zero]
      apply Complex.ext <;> simp [toC]
    | succ k ih =>
      change toC ((z ^ k) * z) = (toC z) ^ (k + 1)
      rw [pow_succ, ← ih]; exact hMul _ _
  hInj.field toC
    (by apply Complex.ext <;> simp [toC]) (by apply Complex.ext <;> simp [toC])
    (fun _ _ ↦ by apply Complex.ext <;> simp [toC]) hMul
    (fun _ ↦ by apply Complex.ext <;> simp [toC])
    (fun _ _ ↦ by apply Complex.ext <;> simp [toC]) hInv
    (fun z w ↦ by change toC (z * w⁻¹) = _; rw [div_eq_mul_inv, hMul, hInv])
    (fun n z ↦ by change toC ⟨n • z.re, n • z.im⟩ = _; apply Complex.ext <;> simp [toC])
    (fun n z ↦ by change toC ⟨n • z.re, n • z.im⟩ = _; apply Complex.ext <;> simp [toC])
    (fun q z ↦ by
      rw [NNRat.smul_def, (by simp only [NNRat.cast_def]; push_cast; rfl :
        ((q : ℚ≥0) : ℂ) = ((q : ℚ) : ℂ))]
      change toC ⟨(q : ℚ) * z.re, (q : ℚ) * z.im⟩ = _
      apply Complex.ext <;> simp [toC])
    (fun q z ↦ by
      rw [Rat.smul_def]; change toC ⟨q * z.re, q * z.im⟩ = _
      apply Complex.ext <;> simp [toC])
    hPowNat
    (fun z n ↦ by
      cases n with
      | ofNat k =>
        change toC (z ^ k) = _
        simp [hPowNat, Int.ofNat_eq_natCast, zpow_natCast]
      | negSucc k =>
        change toC ((z ^ (k + 1))⁻¹) = _
        rw [zpow_negSucc]; simp only [hInv, hPowNat])
    (fun (n : ℕ) ↦ Complex.ext (by change ((n : ℚ) : ℝ) = n; simp)
      (by change ((0 : ℚ) : ℝ) = 0; simp))
    (fun (n : ℤ) ↦ Complex.ext (by change ((n : ℚ) : ℝ) = n; simp)
      (by change ((0 : ℚ) : ℝ) = 0; simp))
    (fun q ↦ by
      change toC ⟨(q : ℚ), 0⟩ = ((q : ℚ≥0) : ℂ)
      rw [(by simp only [NNRat.cast_def]; push_cast; rfl : ((q : ℚ≥0) : ℂ) = ((q : ℚ) : ℂ))]
      apply Complex.ext <;> simp [toC])
    (fun _ ↦ by apply Complex.ext <;> simp [toC])

/-- `GaussianRat` is countable via injection into `ℚ × ℚ`. -/
instance instCountable : Countable GaussianRat :=
  Function.Injective.countable (f := fun z : GaussianRat ↦ (z.re, z.im))
    fun _ _ h ↦ GaussianRat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Discrete topology on `GaussianRat`. -/
instance instTopologicalSpace : TopologicalSpace GaussianRat := ⊥

/-- `GaussianRat` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology GaussianRat := ⟨rfl⟩

/-- `GaussianRat` is a discrete topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup GaussianRat where
  continuous_add := continuous_of_discreteTopology; continuous_neg := continuous_of_discreteTopology

/-- `GaussianRat` is a discrete topological ring. -/
instance instIsTopologicalRing : IsTopologicalRing GaussianRat where
  continuous_add := continuous_of_discreteTopology; continuous_mul := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- Discrete Borel measurable space on `GaussianRat`. -/
instance instMeasurableSpace : MeasurableSpace GaussianRat := ⊤

/-- `GaussianRat` is a Borel space for its discrete topology. -/
instance instBorelSpace : BorelSpace GaussianRat := ⟨borel_eq_top_of_discrete.symm⟩

/-- Canonical injective ring homomorphism `GaussianRat →+* ℂ`. -/
@[expose] def toComplex : GaussianRat →+* ℂ where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' a b := by apply Complex.ext <;> simp
  map_zero' := by apply Complex.ext <;> simp
  map_add' _ _ := by apply Complex.ext <;> simp

/-- Definitional unfolding of `GaussianRat.toComplex`. -/
theorem toComplex_def : (toComplex : GaussianRat → ℂ) = fun z ↦ ⟨z.re, z.im⟩ := rfl

@[simp, grind =] theorem toComplex_apply (z : GaussianRat) : toComplex z = ⟨z.re, z.im⟩ := rfl

/-- `GaussianRat.toComplex` is injective. -/
theorem toComplex_injective : Function.Injective toComplex := fun _ _ h ↦
  GaussianRat.ext (Rat.cast_injective (congrArg Complex.re h))
    (Rat.cast_injective (congrArg Complex.im h))

end GaussianRat

/-- The unit circle subgroup `{u : GaussianRat // u.re ^ 2 + u.im ^ 2 = 1}` in `ℚ(i)`. -/
abbrev GaussianUnitCircle : Type := { u : GaussianRat // u.re ^ 2 + u.im ^ 2 = 1 }

namespace GaussianUnitCircle

/-- Extensionality for `GaussianUnitCircle`. -/
@[ext]
theorem ext {u v : GaussianUnitCircle} (h : (u : GaussianRat) = (v : GaussianRat)) : u = v :=
  Subtype.ext h

/-- Multiplicative identity on `GaussianUnitCircle`. -/
instance instOne : One GaussianUnitCircle := ⟨⟨1, by simp⟩⟩

/-- Multiplication on `GaussianUnitCircle`. -/
instance instMul : Mul GaussianUnitCircle :=
  ⟨fun u v ↦ ⟨(u : GaussianRat) * (v : GaussianRat), by
    simp only [GaussianRat.mul_re, GaussianRat.mul_im]
    linear_combination (v.1.re ^ 2 + v.1.im ^ 2) * u.2 + v.2⟩⟩

/-- Inversion on `GaussianUnitCircle`. -/
instance instInv : Inv GaussianUnitCircle :=
  ⟨fun u ↦ ⟨⟨u.1.re, -u.1.im⟩, by simpa using u.2⟩⟩

/-- Division on `GaussianUnitCircle`. -/
instance instDiv : Div GaussianUnitCircle := ⟨fun u v ↦ u * v⁻¹⟩

/-- Commutative multiplicative group structure on `GaussianUnitCircle`. -/
instance instCommGroup : CommGroup GaussianUnitCircle where
  mul_assoc a b c := Subtype.ext (mul_assoc (a : GaussianRat) b c)
  one_mul a := Subtype.ext (one_mul (a : GaussianRat))
  mul_one a := Subtype.ext (mul_one (a : GaussianRat))
  mul_comm a b := Subtype.ext (mul_comm (a : GaussianRat) b)
  inv_mul_cancel a := Subtype.ext (GaussianRat.ext
    (by change a.1.re * a.1.re - (-a.1.im) * a.1.im = 1; linarith [a.2])
    (by change a.1.re * a.1.im + (-a.1.im) * a.1.re = 0; ring))
  div_eq_mul_inv _ _ := rfl

@[simp, norm_cast] theorem coe_one : ((1 : GaussianUnitCircle) : GaussianRat) = 1 := rfl

@[simp, norm_cast] theorem coe_mul (u v : GaussianUnitCircle) :
    ((u * v : GaussianUnitCircle) : GaussianRat) = u * v := rfl

@[simp] theorem coe_inv_re (u : GaussianUnitCircle) :
    ((u⁻¹ : GaussianUnitCircle) : GaussianRat).re = (u : GaussianRat).re := rfl

@[simp] theorem coe_inv_im (u : GaussianUnitCircle) :
    ((u⁻¹ : GaussianUnitCircle) : GaussianRat).im = -(u : GaussianRat).im := rfl

end GaussianUnitCircle

/-- `Multiplicative GaussianRat` is countable. -/
instance instCountableMultiplicativeGaussianRat : Countable (Multiplicative GaussianRat) :=
  Multiplicative.toAdd.injective.countable

/-- The compact metrizable Pontryagin dual of the discrete additive group `GaussianRat`. -/
abbrev GaussianDual : Type := PontryaginDual (Multiplicative GaussianRat)

/-- Borel measurable space on `GaussianDual`. -/
noncomputable instance instMeasurableSpaceGaussianDual : MeasurableSpace GaussianDual :=
  borel GaussianDual

/-- `GaussianDual` is a Borel space with respect to its compact-open topology. -/
instance instBorelSpaceGaussianDual : BorelSpace GaussianDual := ⟨rfl⟩

namespace GaussianUnitCircle

/-- Multiplicative rotation action of `u : GaussianUnitCircle` on `GaussianDual`. -/
@[expose] def dualAct (u : GaussianUnitCircle) : GaussianDual ≃ₜ* GaussianDual :=
  let m : GaussianUnitCircle →
      (Multiplicative GaussianRat →ₜ* Multiplicative GaussianRat) := fun v ↦
    { toFun z := Multiplicative.ofAdd ((v : GaussianRat) * z.toAdd)
      map_one' := by simp [toAdd_one]
      map_mul' a b := by simp [toAdd_mul, mul_add, ofAdd_add]
      continuous_toFun := continuous_of_discreteTopology }
  { toFun := PontryaginDual.map (m u)
    invFun := PontryaginDual.map (m u⁻¹)
    left_inv d := PontryaginDual.ext fun z ↦ by
      dsimp only [PontryaginDual.map_apply, m]
      change d (.ofAdd ((u : GaussianRat) * (((u⁻¹ : GaussianUnitCircle) : GaussianRat) *
        z.toAdd))) = d z
      rw [← mul_assoc, ← coe_mul, mul_inv_cancel, coe_one, one_mul, ofAdd_toAdd]
    right_inv d := PontryaginDual.ext fun z ↦ by
      dsimp only [PontryaginDual.map_apply, m]
      change d (.ofAdd (((u⁻¹ : GaussianUnitCircle) : GaussianRat) * ((u : GaussianRat) *
        z.toAdd))) = d z
      rw [← mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul, ofAdd_toAdd]
    map_mul' d₁ d₂ := (PontryaginDual.map (m u)).map_mul d₁ d₂
    continuous_toFun := (PontryaginDual.map (m u)).continuous
    continuous_invFun := (PontryaginDual.map (m u⁻¹)).continuous }

/-- Evaluative unfolding of `GaussianUnitCircle.dualAct`. -/
@[simp, grind =] theorem dualAct_apply_apply (u : GaussianUnitCircle) (d : GaussianDual)
    (z : GaussianRat) :
    dualAct u d (Multiplicative.ofAdd z) = d (Multiplicative.ofAdd ((u : GaussianRat) * z)) := rfl

/-- Inverse of `GaussianUnitCircle.dualAct u` is `dualAct u⁻¹`. -/
@[grind =] theorem dualAct_symm (u : GaussianUnitCircle) :
    (dualAct u).symm = dualAct u⁻¹ := by ext d z; rfl

/-- Continuity of `GaussianUnitCircle.dualAct u`. -/
@[continuity, fun_prop] theorem continuous_dualAct (u : GaussianUnitCircle) :
    Continuous (dualAct u) := (dualAct u).continuous

/-- Measurability of `GaussianUnitCircle.dualAct u`. -/
@[fun_prop] theorem measurable_dualAct (u : GaussianUnitCircle) :
    Measurable (dualAct u) := (continuous_dualAct u).measurable

end GaussianUnitCircle

/-- Euclidean-continuous character of `GaussianRat` associated to `ξ : ℂ`. -/
@[expose] def gaussianContChar (ξ : ℂ) : GaussianDual where
  toFun z := Circle.exp (inner ℝ ξ (GaussianRat.toComplex z.toAdd))
  map_one' := by simp [toAdd_one]
  map_mul' a b := by rw [toAdd_mul, map_add, inner_add_right, Circle.exp_add]
  continuous_toFun := continuous_of_discreteTopology

/-- Evaluative unfolding of `gaussianContChar`. -/
@[simp, grind =] theorem gaussianContChar_apply (ξ : ℂ) (z : GaussianRat) :
    gaussianContChar ξ (Multiplicative.ofAdd z) =
      Circle.exp (inner ℝ ξ (GaussianRat.toComplex z)) := rfl

/-- The Euclidean-continuous character at `0 : ℂ` is `1`. -/
@[grind =] theorem gaussianContChar_zero : gaussianContChar 0 = 1 :=
  PontryaginDual.ext fun z ↦ by
    rw [← ofAdd_toAdd z, gaussianContChar_apply, inner_zero_left, Circle.exp_zero,
      PontryaginDual.one_apply]

/-- Additivity of `gaussianContChar` in the frequency parameter. -/
@[grind =] theorem gaussianContChar_add (ξ η : ℂ) :
    gaussianContChar (ξ + η) = gaussianContChar ξ * gaussianContChar η :=
  PontryaginDual.ext fun z ↦ by
    rw [← ofAdd_toAdd z, gaussianContChar_apply, PontryaginDual.mul_apply, gaussianContChar_apply,
      gaussianContChar_apply, inner_add_left, Circle.exp_add]

/-- Bundled homomorphism `Multiplicative ℂ →* GaussianDual` of Euclidean-continuous characters. -/
@[expose] def gaussianContCharHom : Multiplicative ℂ →* GaussianDual where
  toFun ξ := gaussianContChar (Multiplicative.toAdd ξ)
  map_one' := gaussianContChar_zero
  map_mul' ξ η := gaussianContChar_add (Multiplicative.toAdd ξ) (Multiplicative.toAdd η)

/-- Evaluative unfolding of `gaussianContCharHom`. -/
@[simp, grind =] theorem gaussianContCharHom_apply (ξ : Multiplicative ℂ) :
    gaussianContCharHom ξ = gaussianContChar (Multiplicative.toAdd ξ) := rfl

/-- `gaussianContChar` is continuous from `ℂ` to `GaussianDual`. -/
@[continuity, fun_prop] theorem continuous_gaussianContChar : Continuous gaussianContChar := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
  refine continuous_prod_of_discrete_right.mpr fun z ↦ ?_
  change Continuous fun ξ : ℂ ↦ Circle.exp (inner ℝ ξ (GaussianRat.toComplex z.toAdd))
  exact Circle.exp.continuous.comp (continuous_id.inner continuous_const)

/-- The subgroup `gaussianContCharSubgroup ≤ GaussianDual` of Euclidean-continuous characters. -/
@[expose] def gaussianContCharSubgroup : Subgroup GaussianDual := gaussianContCharHom.range

/-- Definitional unfolding of `gaussianContCharSubgroup`. -/
theorem gaussianContCharSubgroup_def : gaussianContCharSubgroup = gaussianContCharHom.range := rfl

/-- Membership characterization for `gaussianContCharSubgroup`. -/
@[grind =] theorem mem_gaussianContCharSubgroup_iff {d : GaussianDual} :
    d ∈ gaussianContCharSubgroup ↔ ∃ ξ : ℂ, gaussianContChar ξ = d := by
  simp only [gaussianContCharSubgroup, MonoidHom.mem_range, gaussianContCharHom_apply]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨Multiplicative.toAdd ξ, hξ⟩,
    fun ⟨ξ, hξ⟩ ↦ ⟨Multiplicative.ofAdd ξ, hξ⟩⟩

/-- `gaussianContCharSubgroup` is Borel measurable in `GaussianDual`. -/
theorem measurableSet_gaussianContCharSubgroup :
    MeasurableSet (gaussianContCharSubgroup : Set GaussianDual) := by
  have heq : (gaussianContCharSubgroup : Set GaussianDual) =
      ⋃ m : ℕ, gaussianContChar '' Metric.closedBall (0 : ℂ) (m : ℝ) := by
    ext d; simp only [SetLike.mem_coe, mem_gaussianContCharSubgroup_iff, mem_iUnion, mem_image,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨ξ, hξ⟩ ↦ let ⟨m, hm⟩ := exists_nat_ge ‖ξ‖; ⟨m, ξ, hm, hξ⟩,
      fun ⟨_, ξ, _, hξ⟩ ↦ ⟨ξ, hξ⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ ((isCompact_closedBall (0 : ℂ) (m : ℝ)).image
    continuous_gaussianContChar).isClosed.measurableSet

private lemma three_dvd_int_of_sq_add_sq_mod_three {x y : ℤ} (h : (x ^ 2 + y ^ 2) % 3 = 0) :
    (3 : ℤ) ∣ x := by
  have hx0 := Int.emod_nonneg x (by omega : (3 : ℤ) ≠ 0)
  have hx3 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < 3)
  have hy0 := Int.emod_nonneg y (by omega : (3 : ℤ) ≠ 0)
  have hy3 := Int.emod_lt_of_pos y (by omega : (0 : ℤ) < 3)
  have hmod : ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 = 0 := by
    have : (x ^ 2 + y ^ 2) % 3 = ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 := by
      simp [sq, Int.add_emod, Int.mul_emod]
    omega
  have hxm : x % 3 = 0 := by
    interval_cases hxv : x % 3 <;> interval_cases hyv : y % 3 <;> omega
  exact Int.dvd_of_emod_eq_zero hxm

private lemma factor_three_pow_cancel {u v : ℤ} {a b m₁ m₂ : ℕ} (k : ℕ)
    (ha : a = 3 ^ k * m₁) (hb : b = 3 ^ k * m₂)
    (h : (u * b) ^ 2 + (v * a) ^ 2 = ((a : ℤ) * b) ^ 2) :
    (u * m₂) ^ 2 + (v * m₁) ^ 2 = ((3 : ℤ) ^ k * m₁ * m₂) ^ 2 := by
  let d : ℤ := (3 : ℤ) ^ k
  have ha_den : (a : ℤ) = d * (m₁ : ℤ) := by
    simpa [d] using (by exact_mod_cast ha : (a : ℤ) = ((3 ^ k : ℕ) : ℤ) * (m₁ : ℤ))
  have hb_den : (b : ℤ) = d * (m₂ : ℤ) := by
    simpa [d] using (by exact_mod_cast hb : (b : ℤ) = ((3 ^ k : ℕ) : ℤ) * (m₂ : ℤ))
  apply mul_left_cancel₀ (by positivity : d ^ 2 ≠ 0)
  calc d ^ 2 * ((u * (m₂ : ℤ)) ^ 2 + (v * (m₁ : ℤ)) ^ 2)
      = (u * (d * (m₂ : ℤ))) ^ 2 + (v * (d * (m₁ : ℤ))) ^ 2 := by ring
    _ = (u * (b : ℤ)) ^ 2 + (v * (a : ℤ)) ^ 2 := by rw [← hb_den, ← ha_den]
    _ = d ^ 2 * (d * (m₁ : ℤ) * (m₂ : ℤ)) ^ 2 := by rw [h, ha_den, hb_den]; ring

private lemma sq_add_sq_lt_factor_absurd {u v : ℤ} {a b : ℕ}
    (ha : a ≠ 0) (hcop_v : Nat.Coprime v.natAbs b)
    (h : (u * b) ^ 2 + (v * a) ^ 2 = ((a : ℤ) * b) ^ 2)
    (hlt : a.factorization 3 < b.factorization 3) : False := by
  set k₁ := a.factorization 3; set m₁ := ordCompl[3] a
  set k₂ := b.factorization 3; set m₂ := ordCompl[3] b
  have hm₁ : ¬ 3 ∣ m₁ := Nat.not_dvd_ordCompl Nat.prime_three ha
  have hpow₂ : 3 ^ k₂ = 3 ^ k₁ * 3 ^ (k₂ - k₁) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
  let m₂' : ℕ := 3 ^ (k₂ - k₁) * m₂
  have hb_eq : b = 3 ^ k₁ * m₂' := by
    calc b = 3 ^ k₂ * m₂ := (Nat.ordProj_mul_ordCompl_eq_self b 3).symm
      _ = 3 ^ k₁ * m₂' := by rw [hpow₂, mul_assoc]
  have hred := factor_three_pow_cancel k₁ (Nat.ordProj_mul_ordCompl_eq_self a 3).symm hb_eq h
  have h3_m2' : (3 : ℤ) ∣ (m₂' : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : k₂ - k₁ ≠ 0)) m₂)
  have h3_v : (3 : ℤ) ∣ (v * (m₁ : ℤ)) ^ 2 := by
    rw [show (v * (m₁ : ℤ)) ^ 2 =
        ((3 : ℤ) ^ k₁ * (m₁ : ℤ) * (m₂' : ℤ)) ^ 2 - (u * (m₂' : ℤ)) ^ 2 by linarith [hred]]
    exact dvd_sub (dvd_pow (dvd_mul_of_dvd_right h3_m2' _) (by norm_num))
      (dvd_pow (dvd_mul_of_dvd_right h3_m2' _) (by norm_num))
  have hnat : 3 ∣ (v * (m₁ : ℤ)).natAbs ^ 2 := by
    rw [sq, ← Int.natAbs_mul, ← sq]; exact Int.ofNat_dvd_left.mp h3_v
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
  have hv_nat := ((Nat.Prime.dvd_mul Nat.prime_three).mp
    (Nat.prime_three.dvd_of_dvd_pow hnat)).resolve_right hm₁
  have hb3 : 3 ∣ b :=
    (dvd_pow_self 3 (by omega : k₂ ≠ 0)).trans ⟨m₂, (Nat.ordProj_mul_ordCompl_eq_self b 3).symm⟩
  exact Nat.Prime.not_dvd_one Nat.prime_three (hcop_v ▸ Nat.dvd_gcd hv_nat hb3)

private lemma not_three_dvd_of_sq_add_sq_eq_one {a b : ℚ} (h : a ^ 2 + b ^ 2 = 1) :
    ¬ 3 ∣ a.den := by
  intro h3
  have hrat : ((a.num : ℚ) / a.den) ^ 2 + ((b.num : ℚ) / b.den) ^ 2 = 1 := by
    rwa [Rat.num_div_den, Rat.num_div_den]
  have hq : (a.num * (b.den : ℤ)) ^ 2 + (b.num * (a.den : ℤ)) ^ 2 =
      ((a.den : ℤ) * (b.den : ℤ)) ^ 2 := by
    exact_mod_cast (by
      field_simp [Nat.cast_ne_zero.mpr a.den_nz, Nat.cast_ne_zero.mpr b.den_nz] at hrat; linarith :
      ((a.num * (b.den : ℚ)) ^ 2 + (b.num * (a.den : ℚ)) ^ 2 : ℚ) =
        ((a.den : ℚ) * (b.den : ℚ)) ^ 2)
  rcases lt_trichotomy (a.den.factorization 3) (b.den.factorization 3) with hlt | heq | hgt
  · exact sq_add_sq_lt_factor_absurd a.den_nz b.reduced hq hlt
  · set k := a.den.factorization 3; set m₁ := ordCompl[3] a.den; set m₂ := ordCompl[3] b.den
    have hk : 1 ≤ k := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three a.den_nz).mp h3
    have hb_eq : b.den = 3 ^ k * m₂ := by
      rw [heq]; exact (Nat.ordProj_mul_ordCompl_eq_self b.den 3).symm
    have hred := factor_three_pow_cancel k (Nat.ordProj_mul_ordCompl_eq_self a.den 3).symm hb_eq hq
    have h3_rhs : (3 : ℤ) ∣ ((3 : ℤ) ^ k * (m₁ : ℤ) * (m₂ : ℤ)) ^ 2 :=
      dvd_pow (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow_self 3 (by omega : k ≠ 0)) _) _) (by norm_num)
    have hmod : ((a.num * (m₂ : ℤ)) ^ 2 + (b.num * (m₁ : ℤ)) ^ 2) % 3 = 0 := by
      rw [hred]; exact Int.emod_eq_zero_of_dvd h3_rhs
    have h1 : 3 ∣ (a.num * (m₂ : ℤ)).natAbs :=
      Int.ofNat_dvd_left.mp (by simpa using three_dvd_int_of_sq_add_sq_mod_three hmod)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact Nat.Prime.not_dvd_one Nat.prime_three (a.reduced ▸ Nat.dvd_gcd
      (((Nat.Prime.dvd_mul Nat.prime_three).mp h1).resolve_right
        (Nat.not_dvd_ordCompl Nat.prime_three b.den_nz)) h3)
  · exact sq_add_sq_lt_factor_absurd b.den_nz a.reduced (by linear_combination hq :
      (b.num * (a.den : ℤ)) ^ 2 + (a.num * (b.den : ℤ)) ^ 2 = ((b.den : ℤ) * (a.den : ℤ)) ^ 2) hgt

/-- The $3$-local subring of `GaussianRat` consisting of elements whose real and imaginary
denominators are not divisible by `3`. -/
@[expose] def z3Gaussian : Subring GaussianRat where
  carrier := { z : GaussianRat | ¬ 3 ∣ z.re.den ∧ ¬ 3 ∣ z.im.den }
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {z w} hz hw := ⟨fun h ↦ ((Nat.Prime.dvd_mul Nat.prime_three).mp
      (h.trans (Rat.add_den_dvd z.re w.re))).elim hz.1 hw.1,
    fun h ↦ ((Nat.Prime.dvd_mul Nat.prime_three).mp
      (h.trans (Rat.add_den_dvd z.im w.im))).elim hz.2 hw.2⟩
  neg_mem' {z} hz := by simpa using hz
  mul_mem' {z w} hz hw :=
    let mul {x y : ℚ} (hx : ¬ 3 ∣ x.den) (hy : ¬ 3 ∣ y.den) (h : 3 ∣ (x * y).den) :=
      ((Nat.Prime.dvd_mul Nat.prime_three).mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy
    ⟨fun h ↦ ((Nat.Prime.dvd_mul Nat.prime_three).mp
        (h.trans (Rat.sub_den_dvd _ _))).elim (mul hz.1 hw.1) (mul hz.2 hw.2),
      fun h ↦ ((Nat.Prime.dvd_mul Nat.prime_three).mp
        (h.trans (Rat.add_den_dvd _ _))).elim (mul hz.1 hw.2) (mul hz.2 hw.1)⟩

/-- Definitional unfolding of `z3Gaussian`. -/
theorem z3Gaussian_def :
    (z3Gaussian : Set GaussianRat) = { z : GaussianRat | ¬ 3 ∣ z.re.den ∧ ¬ 3 ∣ z.im.den } := rfl

@[simp, grind =] theorem mem_z3Gaussian_iff {z : GaussianRat} :
    z ∈ z3Gaussian ↔ ¬ 3 ∣ z.re.den ∧ ¬ 3 ∣ z.im.den := Iff.rfl

/-- Every element of `GaussianUnitCircle` belongs to `z3Gaussian`. -/
theorem unitCircle_mem_z3Gaussian (u : GaussianUnitCircle) : (u : GaussianRat) ∈ z3Gaussian :=
  ⟨not_three_dvd_of_sq_add_sq_eq_one u.2,
    not_three_dvd_of_sq_add_sq_eq_one (by rw [add_comm]; exact u.2)⟩

/-- `z3Gaussian` is invariant under multiplication by `GaussianUnitCircle`. -/
theorem unitCircle_mul_mem_z3Gaussian (u : GaussianUnitCircle) {z : GaussianRat}
    (hz : z ∈ z3Gaussian) : (u : GaussianRat) * z ∈ z3Gaussian :=
  z3Gaussian.mul_mem (unitCircle_mem_z3Gaussian u) hz

/-- Closed annihilator subgroup `z3Annihilator ≤ GaussianDual` of characters trivial on
`z3Gaussian`. -/
@[expose] def z3Annihilator : Subgroup GaussianDual where
  carrier := { d : GaussianDual | ∀ z ∈ z3Gaussian, d (Multiplicative.ofAdd z) = 1 }
  one_mem' _ _ := rfl
  mul_mem' ha hb z hz := by simp [ha z hz, hb z hz]
  inv_mem' ha z hz := by simp [ha z hz]

/-- Definitional unfolding of `z3Annihilator`. -/
theorem z3Annihilator_def :
    (z3Annihilator : Set GaussianDual) =
      { d : GaussianDual | ∀ z ∈ z3Gaussian, d (Multiplicative.ofAdd z) = 1 } := rfl

/-- Membership characterization for `z3Annihilator`. -/
@[grind =] theorem mem_z3Annihilator_iff {d : GaussianDual} :
    d ∈ z3Annihilator ↔ ∀ z ∈ z3Gaussian, d (Multiplicative.ofAdd z) = 1 := Iff.rfl

/-- `z3Annihilator` is a closed subgroup of `GaussianDual`. -/
theorem isClosed_z3Annihilator : IsClosed (z3Annihilator : Set GaussianDual) := by
  rw [show (z3Annihilator : Set GaussianDual) =
      ⋂ z : z3Gaussian, { d : GaussianDual | d (Multiplicative.ofAdd (z : GaussianRat)) = 1 } by
    ext d; simp [mem_z3Annihilator_iff]]
  exact isClosed_iInter fun z ↦ isClosed_singleton.preimage <|
    continuous_eval_const (F := Multiplicative GaussianRat →ₜ* Circle)
      (Multiplicative.ofAdd (z : GaussianRat))

/-- `z3Annihilator` is compact as a closed subgroup of the compact group `GaussianDual`. -/
instance instCompactSpaceZ3Annihilator : CompactSpace z3Annihilator :=
  isCompact_iff_compactSpace.mp isClosed_z3Annihilator.isCompact

/-- `z3Annihilator` is invariant under `GaussianUnitCircle.dualAct`. -/
theorem dualAct_mem_z3Annihilator_iff (u : GaussianUnitCircle) {d : GaussianDual} :
    GaussianUnitCircle.dualAct u d ∈ z3Annihilator ↔ d ∈ z3Annihilator := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hu := h _ (unitCircle_mul_mem_z3Gaussian u⁻¹ hz)
    rwa [GaussianUnitCircle.dualAct_apply_apply, ← mul_assoc, ← GaussianUnitCircle.coe_mul,
      mul_inv_cancel, GaussianUnitCircle.coe_one, one_mul] at hu
  · exact (GaussianUnitCircle.dualAct_apply_apply u d z) ▸ h _ (unitCircle_mul_mem_z3Gaussian u hz)

/-- Restriction of `GaussianUnitCircle.dualAct u` to a topological group automorphism of
`z3Annihilator`. -/
@[expose] def dualActZ3Annihilator (u : GaussianUnitCircle) : z3Annihilator ≃ₜ* z3Annihilator where
  toFun d := ⟨GaussianUnitCircle.dualAct u d.1, (dualAct_mem_z3Annihilator_iff u).mpr d.2⟩
  invFun d := ⟨(GaussianUnitCircle.dualAct u).symm d.1,
    GaussianUnitCircle.dualAct_symm u ▸ (dualAct_mem_z3Annihilator_iff u⁻¹).mpr d.2⟩
  left_inv d := Subtype.ext ((GaussianUnitCircle.dualAct u).left_inv d.1)
  right_inv d := Subtype.ext ((GaussianUnitCircle.dualAct u).right_inv d.1)
  map_mul' d₁ d₂ := Subtype.ext ((GaussianUnitCircle.dualAct u).map_mul d₁.1 d₂.1)
  continuous_toFun :=
    ((GaussianUnitCircle.continuous_dualAct u).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((GaussianUnitCircle.continuous_dualAct u⁻¹).comp continuous_subtype_val).subtype_mk _

/-- Coercion of `dualActZ3Annihilator u d` to `GaussianDual`. -/
@[simp, grind =] theorem coe_dualActZ3Annihilator (u : GaussianUnitCircle) (d : z3Annihilator) :
    (dualActZ3Annihilator u d : GaussianDual) = GaussianUnitCircle.dualAct u d := rfl

/-- Continuity of `dualActZ3Annihilator u` on `z3Annihilator`. -/
@[continuity, fun_prop] theorem continuous_dualActZ3Annihilator (u : GaussianUnitCircle) :
    Continuous (dualActZ3Annihilator u) := (dualActZ3Annihilator u).continuous

/-- Measurability of `dualActZ3Annihilator u` on `z3Annihilator`. -/
@[fun_prop] theorem measurable_dualActZ3Annihilator (u : GaussianUnitCircle) :
    Measurable (dualActZ3Annihilator u) := (continuous_dualActZ3Annihilator u).measurable

/-- `dualActZ3Annihilator u` preserves the normalized Haar probability measure on
`z3Annihilator`. -/
theorem measurePreserving_dualActZ3Annihilator (u : GaussianUnitCircle) :
    MeasurePreserving (dualActZ3Annihilator u)
      (TauCeti.haarProb z3Annihilator) (TauCeti.haarProb z3Annihilator) := by
  refine ⟨measurable_dualActZ3Annihilator u, ?_⟩
  let μ : Measure z3Annihilator := TauCeti.haarProb z3Annihilator
  have hleft : (μ.map (dualActZ3Annihilator u)).IsMulLeftInvariant := ⟨fun d₀ ↦ by
    rw [Measure.map_map (measurable_const_mul d₀) (measurable_dualActZ3Annihilator u),
      show (fun d : z3Annihilator ↦ d₀ * d) ∘ (dualActZ3Annihilator u) =
        (dualActZ3Annihilator u) ∘ fun d : z3Annihilator ↦
          (dualActZ3Annihilator u).symm d₀ * d from funext fun d ↦ by
            simp [(dualActZ3Annihilator u).apply_symm_apply d₀],
      ← Measure.map_map (measurable_dualActZ3Annihilator u) (measurable_const_mul _),
      MeasureTheory.map_mul_left_eq_self]⟩
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq (μ.map (dualActZ3Annihilator u)) μ <| by
    rw [Measure.map_apply (measurable_dualActZ3Annihilator u) MeasurableSet.univ, preimage_univ]

private lemma not_three_dvd_dyadic_den (a : ℤ) (n : ℕ) : ¬ 3 ∣ ((a : ℚ) / 2 ^ n).den := fun h3 ↦ by
  have hden : ((a : ℚ) / 2 ^ n).den ∣ 2 ^ n := by
    rw [show (a : ℚ) / 2 ^ n = Rat.divInt a ((2 ^ n : ℕ) : ℤ) by
      rw [Rat.divInt_eq_div]; push_cast; rfl]
    exact_mod_cast Rat.den_dvd a ((2 ^ n : ℕ) : ℤ)
  have h2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow (h3.trans hden); omega

/-- Dyadic rationals along the real axis belong to `z3Gaussian`. -/
theorem dyadic_re_mem_z3Gaussian (a : ℤ) (n : ℕ) :
    (⟨(a : ℚ) / 2 ^ n, 0⟩ : GaussianRat) ∈ z3Gaussian :=
  ⟨not_three_dvd_dyadic_den a n, by simp⟩

/-- Dyadic rationals along the imaginary axis belong to `z3Gaussian`. -/
theorem dyadic_im_mem_z3Gaussian (a : ℤ) (n : ℕ) :
    (⟨0, (a : ℚ) / 2 ^ n⟩ : GaussianRat) ∈ z3Gaussian :=
  ⟨by simp, not_three_dvd_dyadic_den a n⟩

private lemma denseRange_dyadic : DenseRange (fun p : ℤ × ℕ ↦ (p.1 : ℝ) / (2 : ℝ) ^ p.2) := by
  rw [Metric.denseRange_iff]; intro x ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(⌊x * (2 : ℝ) ^ n⌋, n), ?_⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith [(div_le_iff₀ hpow_pos).mpr (Int.floor_le (x * (2 : ℝ) ^ n)),
      neg_lt_zero.mpr (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)], ?_⟩
  have hdiv : x - (⌊x * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n < 1 / (2 : ℝ) ^ n := by
    rw [lt_div_iff₀ hpow_pos, sub_mul, div_mul_cancel₀ _ hpow_pos.ne']
    linarith [Int.lt_floor_add_one (x * (2 : ℝ) ^ n)]
  rw [one_div_pow] at hn; exact hdiv.trans hn

/-- `z3Annihilator` intersects `gaussianContCharSubgroup` trivially at `1`. -/
theorem z3Annihilator_inter_gaussianContCharSubgroup_eq_singleton :
    (z3Annihilator : Set GaussianDual) ∩ (gaussianContCharSubgroup : Set GaussianDual) = {1} := by
  ext d
  refine ⟨fun ⟨hdH, hdC⟩ ↦ ?_,
    fun h ↦ h ▸ ⟨z3Annihilator.one_mem, gaussianContCharSubgroup.one_mem⟩⟩
  obtain ⟨ξ, rfl⟩ := mem_gaussianContCharSubgroup_iff.mp hdC
  have hzero : ∀ {r : ℝ},
      (∀ p : ℤ × ℕ, Circle.exp (((p.1 : ℝ) / (2 : ℝ) ^ p.2) * r) = 1) → r = 0 := by
    intro r hr
    have hreal : ∀ t : ℝ, Circle.exp (t * r) = 1 := fun t ↦ congrFun (denseRange_dyadic.equalizer
      (Circle.exp.continuous.comp (continuous_id.mul continuous_const)) continuous_const
      (funext hr)) t
    by_contra hne
    have hpi := hreal (Real.pi / r); rw [div_mul_cancel₀ _ hne] at hpi
    have hc := congrArg Subtype.val hpi
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at hc; norm_num at hc
  have hξ : ξ = 0 := Complex.ext
    (hzero fun p ↦ by
      simpa [Complex.inner, mul_comm] using hdH _ (dyadic_re_mem_z3Gaussian p.1 p.2))
    (hzero fun p ↦ by
      simpa [Complex.inner, mul_comm] using hdH _ (dyadic_im_mem_z3Gaussian p.1 p.2))
  rw [hξ, gaussianContChar_zero, Set.mem_singleton_iff]

/-- The `3`-adic fractional part of a rational number `q : ℚ` modulo `ℤ_{(3)}`. -/
@[expose] def threeAdicFrac (q : ℚ) : ℚ :=
  let v := q.den.factorization 3; let m := ordCompl[3] q.den
  (((q.num : ZMod (3 ^ v)) * (m : ZMod (3 ^ v))⁻¹).val : ℚ) / (3 ^ v : ℚ)

/-- Definitional unfolding of `threeAdicFrac`. -/
theorem threeAdicFrac_def (q : ℚ) :
    threeAdicFrac q =
      (((q.num : ZMod (3 ^ q.den.factorization 3)) *
        ((ordCompl[3] q.den : ℕ) : ZMod (3 ^ q.den.factorization 3))⁻¹).val : ℚ) /
        (3 ^ q.den.factorization 3 : ℚ) :=
  rfl

private lemma threeAdicFrac_eq_zero_of_not_dvd {q : ℚ} (hq : ¬ 3 ∣ q.den) :
    threeAdicFrac q = 0 := by
  have hv : q.den.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hq
  have hval : ((q.num : ZMod (3 ^ (q.den.factorization 3))) *
      ((ordCompl[3] q.den : ℕ) : ZMod (3 ^ (q.den.factorization 3)))⁻¹).val = 0 := by
    rw [hv, pow_zero]; exact Nat.lt_one_iff.mp (ZMod.val_lt _)
  dsimp only [threeAdicFrac]; rw [hval, Nat.cast_zero, zero_div]

private lemma not_three_dvd_sub_threeAdicFrac (q : ℚ) : ¬ 3 ∣ (q - threeAdicFrac q).den := by
  set v := q.den.factorization 3; set m := ordCompl[3] q.den
  set c : ZMod (3 ^ v) := (q.num : ZMod (3 ^ v)) * (m : ZMod (3 ^ v))⁻¹
  have hcop := (Nat.coprime_ordCompl Nat.prime_three q.den_nz).symm.pow_right v
  have hz : (((q.num - (c.val : ℤ) * (m : ℤ)) : ℤ) : ZMod (3 ^ v)) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]
    have hmul : (m : ZMod (3 ^ v))⁻¹ * (m : ZMod (3 ^ v)) = 1 := by
      rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one m hcop
    dsimp [c]; rw [mul_assoc, hmul, mul_one, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ v)).mp hz
  have hq_eq : q = (q.num : ℚ) / ((3 ^ v : ℚ) * (m : ℚ)) := by
    conv_lhs => rw [← Rat.num_div_den q]
    congr 1; exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self q.den 3).symm
  have hfrac_eq : threeAdicFrac q = (c.val : ℚ) / (3 ^ v : ℚ) := rfl
  have hsub : q - threeAdicFrac q = (t : ℚ) / (m : ℚ) := by
    rw [congrArg₂ HSub.hSub hq_eq hfrac_eq]
    have htq : (q.num : ℚ) - (c.val : ℚ) * (m : ℚ) = (3 ^ v : ℚ) * (t : ℚ) := by exact_mod_cast ht
    have hpow_ne : (3 ^ v : ℚ) ≠ 0 := by positivity
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ordCompl_pos 3 q.den_nz).ne'
    field_simp [hpow_ne, hm_ne]; linarith [htq]
  have hden_dvd : (q - threeAdicFrac q).den ∣ m := by
    rw [show q - threeAdicFrac q = Rat.divInt t (m : ℤ) by
      rw [hsub, Rat.divInt_eq_div, Int.cast_natCast]]
    exact_mod_cast Rat.den_dvd t (m : ℤ)
  exact fun h3 ↦ Nat.not_dvd_ordCompl Nat.prime_three q.den_nz (h3.trans hden_dvd)

private lemma threeAdicFrac_den_dvd_pow (q : ℚ) :
    (threeAdicFrac q).den ∣ 3 ^ (q.den.factorization 3) := by
  set v := q.den.factorization 3; set m := ordCompl[3] q.den
  set c : ZMod (3 ^ v) := (q.num : ZMod (3 ^ v)) * (m : ZMod (3 ^ v))⁻¹
  rw [show threeAdicFrac q = Rat.divInt (c.val : ℤ) ((3 ^ v : ℕ) : ℤ) by
    change (c.val : ℚ) / (3 ^ v : ℚ) = _; rw [Rat.divInt_eq_div]; push_cast; rfl]
  exact_mod_cast Rat.den_dvd (c.val : ℤ) ((3 ^ v : ℕ) : ℤ)

private lemma exists_int_threeAdicFrac_add (p q : ℚ) :
    ∃ k : ℤ, threeAdicFrac (p + q) - (threeAdicFrac p + threeAdicFrac q) = k := by
  set Δ := threeAdicFrac (p + q) - (threeAdicFrac p + threeAdicFrac q)
  have hnot3 : ¬ 3 ∣ Δ.den := by
    rw [show Δ = (p - threeAdicFrac p) + (q - threeAdicFrac q) -
        ((p + q) - threeAdicFrac (p + q)) by ring]
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (h3.trans (Rat.sub_den_dvd _ _)) with hpq | hr
    · exact ((Nat.Prime.dvd_mul Nat.prime_three).mp (hpq.trans (Rat.add_den_dvd _ _))).elim
        (not_three_dvd_sub_threeAdicFrac p) (not_three_dvd_sub_threeAdicFrac q)
    · exact not_three_dvd_sub_threeAdicFrac (p + q) hr
  have hdvd : Δ.den ∣ 3 ^ ((p + q).den.factorization 3 +
      p.den.factorization 3 + q.den.factorization 3) := by
    have h1 := Rat.sub_den_dvd (threeAdicFrac (p + q)) (threeAdicFrac p + threeAdicFrac q)
    have h3 : (threeAdicFrac (p + q)).den * (threeAdicFrac p + threeAdicFrac q).den ∣
        3 ^ (p + q).den.factorization 3 *
          (3 ^ p.den.factorization 3 * 3 ^ q.den.factorization 3) :=
      Nat.mul_dvd_mul (threeAdicFrac_den_dvd_pow (p + q))
        ((Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul (threeAdicFrac_den_dvd_pow p)
          (threeAdicFrac_den_dvd_pow q)))
    simpa [pow_add, mul_assoc] using h1.trans h3
  have hcop := ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.pow_right
    ((p + q).den.factorization 3 + p.den.factorization 3 + q.den.factorization 3)
  exact ⟨Δ.num, ((Rat.den_eq_one_iff Δ).mp
    (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd))).symm⟩

private lemma threeAdicFrac_one_div_three_pow {k : ℕ} (hk : 1 ≤ k) :
    threeAdicFrac ((1 : ℚ) / 3 ^ k) = 1 / 3 ^ k := by
  let q : ℚ := ⟨1, 3 ^ k, pow_ne_zero k (by norm_num), by simp⟩
  have hq : q = (1 : ℚ) / 3 ^ k := by simpa [q] using q.num_div_den.symm
  have hv : q.den.factorization 3 = k := by
    rw [show q.den = 3 ^ k from rfl, Nat.Prime.factorization_pow Nat.prime_three]; simp
  have hm : ordCompl[3] q.den = 1 := by
    rw [show q.den = 3 ^ k from rfl, Nat.ordCompl_self_pow Nat.prime_three]
  rw [← hq]; dsimp only [threeAdicFrac]; rw [show q.num = 1 from rfl, hm, hv]
  have hc : ((1 : ℤ) : ZMod (3 ^ k)) * ((1 : ℕ) : ZMod (3 ^ k))⁻¹ = 1 := by simp
  rw [hc, ZMod.val_one'' (one_lt_pow₀ (by norm_num : 1 < 3) (by omega)).ne']; simp [hq]

/-- Explicit $3$-adic character on `GaussianRat` trivial on `z3Gaussian`. -/
@[expose] def threeAdicChar : GaussianDual where
  toFun z := Circle.exp (2 * Real.pi * (threeAdicFrac z.toAdd.re : ℝ))
  map_one' := by rw [toAdd_one, threeAdicFrac_eq_zero_of_not_dvd (by simp)]; simp
  map_mul' a b := by
    rw [toAdd_mul, GaussianRat.add_re]
    obtain ⟨k, hk⟩ := exists_int_threeAdicFrac_add a.toAdd.re b.toAdd.re
    have heq : (threeAdicFrac (a.toAdd.re + b.toAdd.re) : ℝ) =
        (threeAdicFrac a.toAdd.re : ℝ) + (threeAdicFrac b.toAdd.re : ℝ) + (k : ℝ) := by
      have hk' := congrArg (fun x : ℚ ↦ (x : ℝ)) hk; push_cast at hk'; linarith
    have hper : Circle.exp (2 * Real.pi * (k : ℝ)) = 1 := Circle.exp_eq_one.mpr ⟨k, by ring⟩
    rw [heq, mul_add, mul_add, Circle.exp_add, Circle.exp_add, hper, mul_one]
  continuous_toFun := continuous_of_discreteTopology

/-- Evaluative unfolding of `threeAdicChar`. -/
@[simp, grind =] theorem threeAdicChar_apply (z : GaussianRat) :
    threeAdicChar (Multiplicative.ofAdd z) =
      Circle.exp (2 * Real.pi * (threeAdicFrac z.re : ℝ)) := rfl

/-- `threeAdicChar` belongs to the closed annihilator subgroup `z3Annihilator`. -/
theorem threeAdicChar_mem_z3Annihilator : threeAdicChar ∈ z3Annihilator := fun z hz ↦ by
  rw [threeAdicChar_apply, threeAdicFrac_eq_zero_of_not_dvd (mem_z3Gaussian_iff.mp hz).1]; simp

private lemma gaussianDual_pow_apply (d : GaussianDual) (m : ℕ) (z : GaussianRat) :
    (d ^ m) (Multiplicative.ofAdd z) = (d (Multiplicative.ofAdd z)) ^ m := by
  induction m with | zero => simp | succ k ih => simp [pow_succ, PontryaginDual.mul_apply, ih]

/-- Evaluating `threeAdicChar ^ j.val` at `1 / 3^k` produces the `ZMod (3 ^ k)` character
`j ↦ exp (2πi j / 3^k)`. -/
theorem threeAdicChar_pow_eval_three_pow {k : ℕ} (hk : 1 ≤ k) (j : ZMod (3 ^ k)) :
    (threeAdicChar ^ j.val) (Multiplicative.ofAdd ⟨(1 : ℚ) / 3 ^ k, 0⟩) =
      Circle.exp (2 * Real.pi * (j.val : ℝ) / 3 ^ k) := by
  rw [gaussianDual_pow_apply, threeAdicChar_apply, threeAdicFrac_one_div_three_pow hk,
    Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, ← Circle.exp_nsmul]
  congr 1; ring

private lemma threeAdicChar_pow_ne_of_lt {m n : ℕ} (hlt : m < n) :
    (⟨threeAdicChar ^ m, z3Annihilator.pow_mem threeAdicChar_mem_z3Annihilator m⟩ :
        z3Annihilator) ≠
      ⟨threeAdicChar ^ n, z3Annihilator.pow_mem threeAdicChar_mem_z3Annihilator n⟩ := by
  intro hmn; let k : ℕ := n + 1
  have h3k : n < 3 ^ k :=
    (Nat.lt_pow_self (by norm_num : 1 < 3)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have heval := congrArg
    (fun d : z3Annihilator ↦ (d : GaussianDual) (Multiplicative.ofAdd ⟨(1 : ℚ) / 3 ^ k, 0⟩)) hmn
  have hm_eq := threeAdicChar_pow_eval_three_pow (by omega : 1 ≤ k) (m : ZMod (3 ^ k))
  have hn_eq := threeAdicChar_pow_eval_three_pow (by omega : 1 ≤ k) (n : ZMod (3 ^ k))
  rw [ZMod.val_natCast_of_lt (hlt.trans h3k)] at hm_eq
  rw [ZMod.val_natCast_of_lt h3k] at hn_eq
  dsimp only at heval; rw [hm_eq, hn_eq] at heval
  have hdiff : Circle.exp (2 * Real.pi * ((n - m : ℕ) : ℝ) / 3 ^ k) = 1 := by
    rw [show 2 * Real.pi * ((n - m : ℕ) : ℝ) / 3 ^ k =
        2 * Real.pi * (n : ℝ) / 3 ^ k - 2 * Real.pi * (m : ℝ) / 3 ^ k by
      rw [Nat.cast_sub hlt.le]; ring, Circle.exp_sub, ← heval, div_self']
  obtain ⟨t, ht⟩ := Circle.exp_eq_one.mp hdiff
  have hmul : ((n - m : ℕ) : ℝ) = (t : ℝ) * (3 : ℝ) ^ k := by
    have h1 : 2 * Real.pi * (((n - m : ℕ) : ℝ) / 3 ^ k) = 2 * Real.pi * (t : ℝ) := by
      linarith [ht, show 2 * Real.pi * (((n - m : ℕ) : ℝ) / 3 ^ k) =
        2 * Real.pi * ((n - m : ℕ) : ℝ) / 3 ^ k by ring]
    exact (div_eq_iff (by positivity : (0 : ℝ) < (3 : ℝ) ^ k).ne').mp
      (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h1)
  have hdiv_int : ((n - m : ℕ) : ℤ) = t * (3 ^ k : ℤ) := by exact_mod_cast hmul
  have ht_pos : 0 < t := by
    nlinarith [hdiv_int, show (0 : ℤ) < ((n - m : ℕ) : ℤ) by omega,
      pow_pos (by norm_num : (0 : ℤ) < 3) k]
  have h3k_le : (3 ^ k : ℤ) ≤ ((n - m : ℕ) : ℤ) := by
    rw [hdiv_int]; exact le_mul_of_one_le_left (by positivity) (by omega)
  have h3k_int : (n : ℤ) < (3 ^ k : ℤ) := by exact_mod_cast h3k
  omega

/-- `z3Annihilator` contains elements of arbitrarily large finite-quotient order `≥ 3^k` (indeed
`m ↦ threeAdicChar ^ m` is injective). -/
theorem threeAdicChar_pow_injective :
    Function.Injective
      (fun m : ℕ ↦
        (⟨threeAdicChar ^ m, z3Annihilator.pow_mem threeAdicChar_mem_z3Annihilator m⟩ :
          z3Annihilator)) := by
  intro m n hmn; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact threeAdicChar_pow_ne_of_lt hlt hmn
  · exact threeAdicChar_pow_ne_of_lt hgt hmn.symm

/-- Normalized Haar measure on `z3Annihilator` assigns measure `0` to `{1}`. -/
theorem haarProb_z3Annihilator_singleton_one :
    TauCeti.haarProb z3Annihilator {(1 : z3Annihilator)} = 0 := by
  let g : ℕ → z3Annihilator :=
    fun m ↦ ⟨threeAdicChar ^ m, z3Annihilator.pow_mem threeAdicChar_mem_z3Annihilator m⟩
  have hdisj :
      Pairwise (fun m n ↦ Disjoint ({g m} : Set z3Annihilator) ({g n} : Set z3Annihilator)) :=
    fun m n hmn ↦ Set.disjoint_singleton.mpr fun h ↦ hmn (threeAdicChar_pow_injective h)
  have hmeas_eq : ∀ m : ℕ,
      TauCeti.haarProb z3Annihilator ({g m} : Set z3Annihilator) =
        TauCeti.haarProb z3Annihilator {(1 : z3Annihilator)} := fun m ↦ by
    rw [show ({g m} : Set z3Annihilator) =
        (fun x : z3Annihilator ↦ (g m)⁻¹ * x) ⁻¹' {(1 : z3Annihilator)} by ext x; simp]
    exact MeasureTheory.measure_preimage_mul (TauCeti.haarProb z3Annihilator) (g m)⁻¹ _
  have hbound : ∀ N : ℕ,
      (N : ENNReal) * TauCeti.haarProb z3Annihilator {(1 : z3Annihilator)} ≤ 1 := fun N ↦ by
    calc (N : ENNReal) * TauCeti.haarProb z3Annihilator {(1 : z3Annihilator)}
        = ∑ m ∈ Finset.range N,
            TauCeti.haarProb z3Annihilator ({g m} : Set z3Annihilator) := by simp [hmeas_eq]
      _ = TauCeti.haarProb z3Annihilator (⋃ m ∈ Finset.range N, ({g m} : Set z3Annihilator)) :=
            (MeasureTheory.measure_biUnion_finset (fun m _ n _ hmn ↦ hdisj hmn)
              (fun _ _ ↦ measurableSet_singleton _)).symm
      _ ≤ TauCeti.haarProb z3Annihilator Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  by_contra hne
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (pos_iff_ne_zero.mpr hne).ne'
    (by norm_num : (1 : ENNReal) ≠ ⊤)
  exact (not_le_of_gt hN) (hbound N)

/-- Pushforward of the normalized Haar measure on `z3Annihilator` to `GaussianDual`. -/
@[expose] def threeLocalMeasure : Measure GaussianDual :=
  Measure.map ((↑) : z3Annihilator → GaussianDual) (TauCeti.haarProb z3Annihilator)

/-- Definitional unfolding of `threeLocalMeasure`. -/
theorem threeLocalMeasure_def :
    threeLocalMeasure =
      Measure.map ((↑) : z3Annihilator → GaussianDual) (TauCeti.haarProb z3Annihilator) := rfl

/-- **Sharpness counterexample over $\mathbb{Q}(i)$**: `threeLocalMeasure` is a
`GaussianUnitCircle`-invariant Borel probability measure on `GaussianDual` assigning measure `0`
to `gaussianContCharSubgroup`, yet `∫ d, (d (.ofAdd 1) : ℂ) ∂threeLocalMeasure = 1 ≠ 0` (and
hence `threeLocalMeasure ≠ TauCeti.haarProb GaussianDual`). Thus Haar rigidity genuinely requires
`AlgebraicPlane` ($\overline{\mathbb{Q}}$) rather than $\mathbb{Q}(i)$. -/
theorem gaussianRat_haarRigidity_counterexample :
    IsProbabilityMeasure threeLocalMeasure ∧
    (∀ u : GaussianUnitCircle,
      Measure.map (GaussianUnitCircle.dualAct u) threeLocalMeasure = threeLocalMeasure) ∧
    threeLocalMeasure (gaussianContCharSubgroup : Set GaussianDual) = 0 ∧
    (∫ d : GaussianDual, (d (Multiplicative.ofAdd (1 : GaussianRat)) : ℂ) ∂threeLocalMeasure = 1 ∧
      ∫ d : GaussianDual, (d (Multiplicative.ofAdd (1 : GaussianRat)) : ℂ)
        ∂threeLocalMeasure ≠ 0) ∧
    threeLocalMeasure ≠ TauCeti.haarProb GaussianDual := by
  have hprob : IsProbabilityMeasure threeLocalMeasure := by
    rw [threeLocalMeasure_def]; infer_instance
  have hinv : ∀ u : GaussianUnitCircle,
      Measure.map (GaussianUnitCircle.dualAct u) threeLocalMeasure = threeLocalMeasure := fun u ↦ by
    rw [threeLocalMeasure_def, Measure.map_map (GaussianUnitCircle.measurable_dualAct u)
        measurable_subtype_coe,
      show (GaussianUnitCircle.dualAct u) ∘ ((↑) : z3Annihilator → GaussianDual) =
        ((↑) : z3Annihilator → GaussianDual) ∘ (dualActZ3Annihilator u) from rfl,
      ← Measure.map_map measurable_subtype_coe (measurable_dualActZ3Annihilator u),
      (measurePreserving_dualActZ3Annihilator u).map_eq]
  have hnull : threeLocalMeasure (gaussianContCharSubgroup : Set GaussianDual) = 0 := by
    rw [threeLocalMeasure_def, Measure.map_apply measurable_subtype_coe
        measurableSet_gaussianContCharSubgroup,
      show ((↑) : z3Annihilator → GaussianDual) ⁻¹' (gaussianContCharSubgroup : Set GaussianDual) =
        {(1 : z3Annihilator)} by
        ext h; simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_singleton_iff]
        refine ⟨fun hc ↦ Subtype.ext ?_, fun h1 ↦ h1 ▸ gaussianContCharSubgroup.one_mem⟩
        have hmem : (h : GaussianDual) ∈ (z3Annihilator : Set GaussianDual) ∩
            (gaussianContCharSubgroup : Set GaussianDual) := ⟨h.2, hc⟩
        rwa [z3Annihilator_inter_gaussianContCharSubgroup_eq_singleton,
          Set.mem_singleton_iff] at hmem,
      haarProb_z3Annihilator_singleton_one]
  have hint : ∫ d : GaussianDual, (d (Multiplicative.ofAdd (1 : GaussianRat)) : ℂ)
      ∂threeLocalMeasure = 1 := by
    rw [threeLocalMeasure_def, integral_map measurable_subtype_coe.aemeasurable
        (TauCeti.PontryaginDual.continuous_coe_eval_const _).aestronglyMeasurable,
      show (fun h : z3Annihilator ↦
          ((h : GaussianDual) (Multiplicative.ofAdd (1 : GaussianRat)) : ℂ)) =
        fun _ ↦ (1 : ℂ) from funext fun h ↦ by rw [h.2 1 z3Gaussian.one_mem, Circle.coe_one],
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hne : threeLocalMeasure ≠ TauCeti.haarProb GaussianDual := fun hEq ↦ by
    have hhaar : ∫ d : GaussianDual, (d (Multiplicative.ofAdd (1 : GaussianRat)) : ℂ)
        ∂(TauCeti.haarProb GaussianDual) = 0 := by
      have hd₀ : gaussianContChar (Real.pi : ℂ) (Multiplicative.ofAdd (1 : GaussianRat)) = -1 := by
        rw [gaussianContChar_apply, GaussianRat.toComplex_apply]
        simp only [GaussianRat.one_re, GaussianRat.one_im, Rat.cast_one, Rat.cast_zero]
        rw [show inner ℝ (Real.pi : ℂ) (⟨(1 : ℝ), 0⟩ : ℂ) = Real.pi by simp [Complex.inner]]
        exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
      refine MeasureTheory.integral_eq_zero_of_mul_left_eq_neg
        (g := gaussianContChar (Real.pi : ℂ)) fun d ↦ ?_
      rw [PontryaginDual.mul_apply, Circle.coe_mul, hd₀, Circle.coe_neg, Circle.coe_one,
        neg_one_mul]
    rw [hEq, hhaar] at hint; exact one_ne_zero hint.symm
  exact ⟨hprob, hinv, hnull, ⟨hint, hint ▸ one_ne_zero⟩, hne⟩

end GaussianCounterexample

end PaperLib.Analysis.Fourier.AlgebraicDualRigidity
