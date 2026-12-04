module

public import PaperLib.Algebra.Tropical.Amoeba
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Amoeba Complements, Convexity of Connected Components, and Polycircle Laurent Integrals

This module formalizes the topological and complex-analytic theory of Laurent polynomial amoeba
complements following Gelfand, Kapranov, and Zelevinsky, *Discriminants, Resultants and
Multidimensional Determinants* (Birkhäuser, 1994/2008), Chapter 6, Section 1, Proposition 1.5,
under standard Lean axioms:

1. **Properness of the Logarithmic Map and Closedness of Amoebas**:
   `Complex.torusLogRestrict` is continuous, surjective, and proper when `ι` is finite
   (`Complex.isProperMap_torusLogRestrict`), hence closed (`Complex.isClosedMap_torusLogRestrict`),
   implying that `Complex.amoeba (AddMonoidAlgebra.torusZeroLocus S)` is closed and its complement
   is open.
2. **Ronkin Convexity and Formal Laurent Series Convergence Domains**:
   Convexity of `AddMonoidAlgebra.ronkinRegion`, logarithmic convergence sets
   `AddMonoidAlgebra.laurentLogConvSet`, open convergence domains
   `AddMonoidAlgebra.laurentLogConvDomain`, series evaluation `AddMonoidAlgebra.laurentSeriesEval`,
   and pointwise reciprocal multiplication from formal convolution identities.
3. **Polycircle Cauchy–Laurent Coefficients and Convexity of Amoeba Complement Components**:
   `AddMonoidAlgebra.amoebaComplCoeff` satisfies the polycircle Cauchy inequality, formal inverse
   identities, and local constancy on `(Complex.amoeba (torusZeroLocus {f}))ᶜ`, identifying every
   connected component of the amoeba complement with the logarithmic convergence domain of its
   polycircle Laurent expansion (`AddMonoidAlgebra.connectedComponentIn_eq_laurentLogConvDomain`)
   and proving convexity
   (`AddMonoidAlgebra.convex_connectedComponentIn_compl_amoeba_torusZeroLocus`).

## Main declarations

* `Complex.continuousOn_torusLog`, `Complex.torusLogRestrict`,
  `Complex.isProperMap_torusLogRestrict`, `Complex.isClosedMap_torusLogRestrict`,
  `Complex.isClosed_amoeba_of_isClosed`, `Complex.polyTorus`
* `AddMonoidAlgebra.continuousOn_laurentEval`, `AddMonoidAlgebra.isClosed_amoeba_torusZeroLocus`,
  `AddMonoidAlgebra.isOpen_compl_amoeba_torusZeroLocus`, `AddMonoidAlgebra.expPairing_sub`,
  `AddMonoidAlgebra.expPairing_add_right`, `AddMonoidAlgebra.convex_ronkinRegion`
* `AddMonoidAlgebra.laurentLogConvSet`, `AddMonoidAlgebra.laurentLogConvDomain`,
  `AddMonoidAlgebra.laurentSeriesEval`, `AddMonoidAlgebra.summable_laurentSeries_iff`,
  `AddMonoidAlgebra.convex_laurentLogConvSet`, `AddMonoidAlgebra.convex_laurentLogConvDomain`,
  `AddMonoidAlgebra.laurentEval_mul_laurentSeriesEval_of_formal_inv`
* `AddMonoidAlgebra.amoebaComplCoeff`, `AddMonoidAlgebra.norm_amoebaComplCoeff_mul_exp_le`,
  `AddMonoidAlgebra.sum_mul_amoebaComplCoeff`,
  `AddMonoidAlgebra.isLocallyConstant_amoebaComplCoeff`,
  `AddMonoidAlgebra.amoebaComplCoeff_eq_of_mem_connectedComponentIn`,
  `AddMonoidAlgebra.connectedComponentIn_eq_laurentLogConvDomain`,
  `AddMonoidAlgebra.connectedComponentIn_eq_laurentLogConvSet`,
  `AddMonoidAlgebra.convex_connectedComponentIn_compl_amoeba_torusZeroLocus`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Finset Real

/-! ### Continuity and properness of `Complex.torusLog`, and polycircle parameterization -/

namespace Complex

section ProperTorusLog

variable {ι : Type*}

/-- The coordinatewise logarithmic map `Complex.torusLog` is continuous on the complex algebraic
torus `Complex.algebraicTorus ι`. -/
theorem continuousOn_torusLog : ContinuousOn (torusLog (ι := ι)) (algebraicTorus ι) := by
  rw [continuousOn_pi]
  intro i z hz
  have hnorm : ‖z i‖ ≠ 0 := norm_ne_zero_iff.mpr (hz i)
  have hc : Continuous fun p : ι → ℂ ↦ ‖p i‖ := (continuous_apply i).norm
  exact ((Real.continuousAt_log hnorm).comp_of_eq hc.continuousAt rfl).continuousWithinAt

/-- Restriction of `Complex.torusLog` to the subtype `↥(Complex.algebraicTorus ι)`. -/
noncomputable def torusLogRestrict (ι : Type*) : ↥(algebraicTorus ι) → (ι → ℝ) :=
  fun z ↦ torusLog z.1

/-- Explicit defining formula for `Complex.torusLogRestrict`. -/
theorem torusLogRestrict_def (ι : Type*) :
    torusLogRestrict ι = fun z : ↥(algebraicTorus ι) ↦ torusLog z.1 := rfl

@[simp, grind =]
theorem torusLogRestrict_apply (z : ↥(algebraicTorus ι)) :
    torusLogRestrict ι z = torusLog z.1 := rfl

/-- `Complex.torusLogRestrict ι` is continuous on `↥(Complex.algebraicTorus ι)`. -/
theorem continuous_torusLogRestrict : Continuous (torusLogRestrict ι) :=
  continuousOn_iff_continuous_domRestrict.mp continuousOn_torusLog

/-- `Complex.torusLogRestrict ι` is surjective onto `ι → ℝ`. -/
theorem surjective_torusLogRestrict : Function.Surjective (torusLogRestrict ι) := by
  intro x
  obtain ⟨z, hz, hlog⟩ := exists_mem_algebraicTorus_torusLog_eq x
  exact ⟨⟨z, hz⟩, hlog⟩

/-- Expresses `Complex.amoeba V` as the image under `Complex.torusLogRestrict ι` of the subspace
preimage `Subtype.val ⁻¹' V`. -/
theorem amoeba_eq_image_preimage_torusLogRestrict (V : Set (ι → ℂ)) :
    amoeba V = torusLogRestrict ι '' ((Subtype.val : ↥(algebraicTorus ι) → (ι → ℂ)) ⁻¹' V) := by
  ext x
  simp only [mem_amoeba_iff, mem_image, mem_preimage, Subtype.exists, torusLogRestrict_apply]
  exact ⟨fun ⟨z, hzV, hzT, hlog⟩ ↦ ⟨z, hzT, hzV, hlog⟩,
    fun ⟨z, hzT, hzV, hlog⟩ ↦ ⟨z, hzV, hzT, hlog⟩⟩

/-- When `ι` is finite, `Complex.torusLogRestrict ι` is a proper map: compact subsets of `ι → ℝ`
pull back to closed subsets of compact products of closed annuli inside `(ℂˣ)^ι`. -/
theorem isProperMap_torusLogRestrict [Finite ι] : IsProperMap (torusLogRestrict ι) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_torusLogRestrict, fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp
  have hbound : ∀ i : ι, ∃ M : ℝ, ∀ x ∈ K, |x i| ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (hK.image (continuous_apply i)).isBounded.exists_norm_le
    exact ⟨M, fun x hx ↦ hM (x i) (mem_image_of_mem _ hx)⟩
  choose M hM using hbound
  let A : ι → Set ℂ := fun i ↦
    closedBall (0 : ℂ) (Real.exp (M i)) \ ball (0 : ℂ) (Real.exp (-M i))
  have hA_compact : ∀ i : ι, IsCompact (A i) := fun i ↦
    (isCompact_closedBall (0 : ℂ) (Real.exp (M i))).diff isOpen_ball
  have hP_compact : IsCompact (univ.pi A) := isCompact_univ_pi hA_compact
  have hP_torus : univ.pi A ⊆ algebraicTorus ι := by
    intro z hz i
    have hzi : z i ∈ A i := hz i (mem_univ i)
    have hle : Real.exp (-M i) ≤ ‖z i‖ := by
      simpa [A, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt] using hzi.2
    exact norm_ne_zero_iff.mp (ne_of_gt ((Real.exp_pos _).trans_le hle))
  let incl : ↥(univ.pi A) → ↥(algebraicTorus ι) := fun z ↦ ⟨z.1, hP_torus z.2⟩
  have hincl_cont : Continuous incl :=
    continuous_subtype_val.subtype_mk fun z ↦ hP_torus z.2
  have : CompactSpace ↥(univ.pi A) := isCompact_iff_compactSpace.mp hP_compact
  have hrange_compact : IsCompact (range incl) := isCompact_range hincl_cont
  have hpre_closed : IsClosed (torusLogRestrict ι ⁻¹' K) :=
    hK.isClosed.preimage continuous_torusLogRestrict
  refine hrange_compact.of_isClosed_subset hpre_closed ?_
  intro z hzK
  have hlog : torusLog z.1 ∈ K := hzK
  have hzA : z.1 ∈ univ.pi A := by
    intro i _
    have habs : |Real.log ‖z.1 i‖| ≤ M i := hM i (torusLog z.1) hlog
    rcases abs_le.mp habs with ⟨hlow, hhigh⟩
    have hpos : 0 < ‖z.1 i‖ := norm_pos_iff.mpr (z.2 i)
    have hexp_low : Real.exp (-M i) ≤ ‖z.1 i‖ := by
      simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr hlow
    have hexp_high : ‖z.1 i‖ ≤ Real.exp (M i) := by
      simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr hhigh
    simp only [A, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
    exact ⟨hexp_high, hexp_low⟩
  exact ⟨⟨z.1, hzA⟩, Subtype.ext rfl⟩

/-- When `ι` is finite, `Complex.torusLogRestrict ι` is a closed map. -/
theorem isClosedMap_torusLogRestrict [Finite ι] : IsClosedMap (torusLogRestrict ι) :=
  isProperMap_torusLogRestrict.isClosedMap

/-- If `V ∩ algebraicTorus ι` is closed in the subspace topology of `algebraicTorus ι` and `ι` is
finite, then `Complex.amoeba V` is closed in `ι → ℝ`. -/
theorem isClosed_amoeba_of_isClosed_preimage [Finite ι] {V : Set (ι → ℂ)}
    (hV : IsClosed ((Subtype.val : ↥(algebraicTorus ι) → (ι → ℂ)) ⁻¹' V)) :
    IsClosed (amoeba V) := by
  rw [amoeba_eq_image_preimage_torusLogRestrict]
  exact isClosedMap_torusLogRestrict _ hV

/-- If `V` is closed in `ι → ℂ` and `ι` is finite, then `Complex.amoeba V` is closed in `ι → ℝ`. -/
theorem isClosed_amoeba_of_isClosed [Finite ι] {V : Set (ι → ℂ)} (hV : IsClosed V) :
    IsClosed (amoeba V) :=
  isClosed_amoeba_of_isClosed_preimage (hV.preimage continuous_subtype_val)

/-- Polycircle parameterization `(x, θ) ↦ (exp (x_i + θ_i I))_{i ∈ ι}` of the fiber
`torusLog ⁻¹' {x}` inside `(ℂˣ)^ι`. -/
noncomputable def polyTorus (x θ : ι → ℝ) : ι → ℂ :=
  fun i ↦ exp ((x i : ℂ) + (θ i : ℂ) * I)

/-- Explicit defining formula for `Complex.polyTorus`. -/
theorem polyTorus_def (x θ : ι → ℝ) :
    polyTorus x θ = fun i ↦ exp ((x i : ℂ) + (θ i : ℂ) * I) := rfl

@[simp, grind =]
theorem polyTorus_apply (x θ : ι → ℝ) (i : ι) :
    polyTorus x θ i = exp ((x i : ℂ) + (θ i : ℂ) * I) := rfl

/-- Every polycircle point `Complex.polyTorus x θ` lies in `Complex.algebraicTorus ι`. -/
theorem polyTorus_mem_algebraicTorus (x θ : ι → ℝ) :
    polyTorus x θ ∈ algebraicTorus ι :=
  fun _ ↦ exp_ne_zero _

/-- Coordinatewise norm of `Complex.polyTorus x θ i` equals `Real.exp (x i)`. -/
theorem norm_polyTorus_apply (x θ : ι → ℝ) (i : ι) :
    ‖polyTorus x θ i‖ = Real.exp (x i) := by
  simp [polyTorus, norm_exp]

@[simp, grind =]
theorem torusLog_polyTorus (x θ : ι → ℝ) :
    torusLog (polyTorus x θ) = x := by
  ext i
  rw [torusLog_apply, norm_polyTorus_apply, Real.log_exp]

end ProperTorusLog

end Complex

/-! ### Closedness of torus zero-locus amoebas and formal Laurent series convergence domains -/

namespace AddMonoidAlgebra

section ClosedAmoebaAndLaurentSeries

variable {ι : Type*}

/-- Laurent polynomial evaluation `f.laurentEval` is continuous on `Complex.algebraicTorus ι`. -/
theorem continuousOn_laurentEval (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) :
    ContinuousOn f.laurentEval (Complex.algebraicTorus ι) := by
  have hprod : ∀ α : ι →₀ ℤ,
      Continuous (fun z : ↥(Complex.algebraicTorus ι) ↦ α.prod (fun i m ↦ (z.1 i) ^ m)) := by
    intro α
    change Continuous (fun z : ↥(Complex.algebraicTorus ι) ↦ ∏ i ∈ α.support, (z.1 i) ^ (α i))
    refine continuous_finsetProd _ fun i _ ↦ continuous_iff_continuousAt.mpr fun z ↦ ?_
    have hc : Continuous fun w : ↥(Complex.algebraicTorus ι) ↦ w.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact (continuousAt_zpow₀ (z.1 i) (α i) (Or.inl (z.2 i))).comp_of_eq hc.continuousAt rfl
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Complex.algebraicTorus ι).domRestrict f.laurentEval =
      fun z : ↥(Complex.algebraicTorus ι) ↦
        ∑ α ∈ f.coeff.support, f.coeff α * α.prod (fun i m ↦ (z.1 i) ^ m) := by
    ext z
    exact laurentEval_eq_sum_support f z.1
  rw [heq]
  fun_prop

/-- The subspace preimage of `AddMonoidAlgebra.torusZeroLocus S` in `↥(Complex.algebraicTorus ι)`
is closed. -/
theorem isClosed_preimage_torusZeroLocus (S : Set (AddMonoidAlgebra ℂ (ι →₀ ℤ))) :
    IsClosed ((Subtype.val : ↥(Complex.algebraicTorus ι) → (ι → ℂ)) ⁻¹' torusZeroLocus S) := by
  have heq : ((Subtype.val : ↥(Complex.algebraicTorus ι) → (ι → ℂ)) ⁻¹' torusZeroLocus S) =
      ⋂ f ∈ S, (fun z : ↥(Complex.algebraicTorus ι) ↦ f.laurentEval z.1) ⁻¹' {(0 : ℂ)} := by
    ext z
    simp [mem_torusZeroLocus_iff, z.2]
  rw [heq]
  exact isClosed_biInter fun f _ ↦ isClosed_singleton.preimage
    (continuousOn_iff_continuous_domRestrict.mp f.continuousOn_laurentEval)

/-- When `ι` is finite, the amoeba `Complex.amoeba (torusZeroLocus S)` of any family `S` of
Laurent polynomials is closed in `ι → ℝ`. -/
theorem isClosed_amoeba_torusZeroLocus [Finite ι] (S : Set (AddMonoidAlgebra ℂ (ι →₀ ℤ))) :
    IsClosed (Complex.amoeba (torusZeroLocus S)) :=
  Complex.isClosed_amoeba_of_isClosed_preimage (isClosed_preimage_torusZeroLocus S)

/-- When `ι` is finite, the amoeba complement `(Complex.amoeba (torusZeroLocus S))ᶜ` is open in
`ι → ℝ`. -/
theorem isOpen_compl_amoeba_torusZeroLocus [Finite ι] (S : Set (AddMonoidAlgebra ℂ (ι →₀ ℤ))) :
    IsOpen (Complex.amoeba (torusZeroLocus S))ᶜ :=
  (isClosed_amoeba_torusZeroLocus S).isOpen_compl

/-- Evaluation of `AddMonoidAlgebra.expPairing` at the zero exponent equals `0`. -/
theorem expPairing_zero (x : ι → ℝ) : expPairing (0 : ι →₀ ℤ) x = 0 := by
  rw [expPairing_def]
  simp

/-- Additivity of `AddMonoidAlgebra.expPairing` in the exponent argument. -/
theorem expPairing_add (α β : ι →₀ ℤ) (x : ι → ℝ) :
    expPairing (α + β) x = expPairing α x + expPairing β x := by
  simp only [expPairing_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Negation of `AddMonoidAlgebra.expPairing` in the exponent argument. -/
theorem expPairing_neg (α : ι →₀ ℤ) (x : ι → ℝ) :
    expPairing (-α) x = -expPairing α x := by
  have h := expPairing_add α (-α) x
  rw [add_neg_cancel, expPairing_zero] at h
  linarith

/-- Subtraction formula for `AddMonoidAlgebra.expPairing` in the exponent argument. -/
theorem expPairing_sub (α β : ι →₀ ℤ) (x : ι → ℝ) :
    expPairing (α - β) x = expPairing α x - expPairing β x := by
  rw [sub_eq_add_neg, expPairing_add, expPairing_neg, sub_eq_add_neg]

/-- Additivity of `AddMonoidAlgebra.expPairing` in the real vector argument. -/
theorem expPairing_add_right (α : ι →₀ ℤ) (x y : ι → ℝ) :
    expPairing α (x + y) = expPairing α x + expPairing α y := by
  simp only [expPairing_def, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `AddMonoidAlgebra.expPairing` in the second argument. -/
theorem expPairing_smul_right (α : ι →₀ ℤ) (r : ℝ) (x : ι → ℝ) :
    expPairing α (r • x) = r * expPairing α x := by
  simp only [expPairing_def, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Evaluation of `AddMonoidAlgebra.expPairing` on a single-coordinate exponent `Finsupp.single`. -/
theorem expPairing_single (i : ι) (m : ℤ) (x : ι → ℝ) :
    expPairing (Finsupp.single i m) x = (m : ℝ) * x i := by
  rw [expPairing_def]
  simp

/-- Every Ronkin dominance region `f.ronkinRegion ν` is convex in `ι → ℝ`. -/
theorem convex_ronkinRegion (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (ν : ι →₀ ℤ) :
    Convex ℝ (f.ronkinRegion ν) := by
  classical
  intro x hx y hy a b ha hb hab
  have hrewrite : ∀ w : ι → ℝ,
      w ∈ f.ronkinRegion ν ↔
        ∑ α ∈ f.coeff.support.erase ν, ‖f.coeff α‖ * Real.exp (expPairing (α - ν) w) <
          ‖f.coeff ν‖ := by
    intro w
    rw [mem_ronkinRegion_iff]
    have hpos : 0 < Real.exp (expPairing ν w) := Real.exp_pos _
    have hsum_eq :
        (∑ α ∈ f.coeff.support.erase ν, ‖f.coeff α‖ * Real.exp (expPairing (α - ν) w)) *
            Real.exp (expPairing ν w) =
          ∑ α ∈ f.coeff.support.erase ν,
            ‖f.coeff α‖ * Real.exp (α.sum (fun i m ↦ (m : ℝ) * w i)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mul_assoc, ← Real.exp_add, ← expPairing_add, sub_add_cancel, expPairing_def]
    constructor
    · intro hlt
      exact lt_of_mul_lt_mul_right (by rwa [hsum_eq]) hpos.le
    · intro hlt
      have hmul := mul_lt_mul_of_pos_right hlt hpos
      rwa [hsum_eq] at hmul
  rw [hrewrite] at hx hy ⊢
  have hterm : ∀ α ∈ f.coeff.support.erase ν,
      ‖f.coeff α‖ * Real.exp (expPairing (α - ν) (a • x + b • y)) ≤
        a * (‖f.coeff α‖ * Real.exp (expPairing (α - ν) x)) +
          b * (‖f.coeff α‖ * Real.exp (expPairing (α - ν) y)) := by
    intro α _
    rw [expPairing_add_right, expPairing_smul_right, expPairing_smul_right]
    have hconv := convexOn_exp.2 (mem_univ (expPairing (α - ν) x))
      (mem_univ (expPairing (α - ν) y)) ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hconv (norm_nonneg (f.coeff α))
    simp only [smul_eq_mul] at hmul
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have hax : a * ∑ α ∈ f.coeff.support.erase ν, ‖f.coeff α‖ * Real.exp (expPairing (α - ν) x) <
        a * ‖f.coeff ν‖ := mul_lt_mul_of_pos_left hx ha_pos
    have hby : b * ∑ α ∈ f.coeff.support.erase ν, ‖f.coeff α‖ * Real.exp (expPairing (α - ν) y) ≤
        b * ‖f.coeff ν‖ := mul_le_mul_of_nonneg_left hy.le hb
    calc
      ∑ α ∈ f.coeff.support.erase ν, ‖f.coeff α‖ * Real.exp (expPairing (α - ν) (a • x + b • y))
          ≤ a * ∑ α ∈ f.coeff.support.erase ν, ‖f.coeff α‖ * Real.exp (expPairing (α - ν) x) +
              b * ∑ α ∈ f.coeff.support.erase ν, ‖f.coeff α‖ * Real.exp (expPairing (α - ν) y) :=
            hsum
      _ < a * ‖f.coeff ν‖ + b * ‖f.coeff ν‖ := add_lt_add_of_lt_of_le hax hby
      _ = ‖f.coeff ν‖ := by rw [← add_mul, hab, one_mul]

/-- The *logarithmic convergence set* of a formal Laurent coefficient family `c : (ι →₀ ℤ) → ℂ`,
consisting of all `x : ι → ℝ` at which `α ↦ ‖c α‖ * exp ⟨α, x⟩` is summable. -/
def laurentLogConvSet (c : (ι →₀ ℤ) → ℂ) : Set (ι → ℝ) :=
  {x | Summable fun α ↦ ‖c α‖ * Real.exp (expPairing α x)}

/-- Explicit set-builder formula for `AddMonoidAlgebra.laurentLogConvSet`. -/
theorem laurentLogConvSet_def (c : (ι →₀ ℤ) → ℂ) :
    laurentLogConvSet c = {x | Summable fun α ↦ ‖c α‖ * Real.exp (expPairing α x)} := rfl

@[simp, grind =]
theorem mem_laurentLogConvSet_iff {c : (ι →₀ ℤ) → ℂ} {x : ι → ℝ} :
    x ∈ laurentLogConvSet c ↔ Summable fun α ↦ ‖c α‖ * Real.exp (expPairing α x) := Iff.rfl

/-- The *logarithmic domain of convergence* `interior (laurentLogConvSet c)` of a formal Laurent
series `c : (ι →₀ ℤ) → ℂ`. -/
def laurentLogConvDomain (c : (ι →₀ ℤ) → ℂ) : Set (ι → ℝ) :=
  interior (laurentLogConvSet c)

/-- Explicit defining formula for `AddMonoidAlgebra.laurentLogConvDomain`. -/
theorem laurentLogConvDomain_def (c : (ι →₀ ℤ) → ℂ) :
    laurentLogConvDomain c = interior (laurentLogConvSet c) := rfl

/-- `AddMonoidAlgebra.laurentLogConvDomain c` is open in `ι → ℝ`. -/
theorem isOpen_laurentLogConvDomain (c : (ι →₀ ℤ) → ℂ) :
    IsOpen (laurentLogConvDomain c) :=
  isOpen_interior

/-- Inclusion `laurentLogConvDomain c ⊆ laurentLogConvSet c`. -/
theorem laurentLogConvDomain_subset_laurentLogConvSet (c : (ι →₀ ℤ) → ℂ) :
    laurentLogConvDomain c ⊆ laurentLogConvSet c :=
  interior_subset

/-- Evaluates a formal Laurent series `c : (ι →₀ ℤ) → ℂ` at `z : ι → ℂ` via
`∑' α, c α * ∏ i ∈ α.support, (z i) ^ (α i)`. -/
noncomputable def laurentSeriesEval (c : (ι →₀ ℤ) → ℂ) (z : ι → ℂ) : ℂ :=
  ∑' α : ι →₀ ℤ, c α * α.prod (fun i m ↦ (z i) ^ m)

/-- Explicit defining formula for `AddMonoidAlgebra.laurentSeriesEval`. -/
theorem laurentSeriesEval_def (c : (ι →₀ ℤ) → ℂ) (z : ι → ℂ) :
    laurentSeriesEval c z = ∑' α : ι →₀ ℤ, c α * α.prod (fun i m ↦ (z i) ^ m) := rfl

/-- Evaluating a Laurent polynomial's coefficient family via `laurentSeriesEval` recovers
`laurentEval`. -/
@[simp]
theorem laurentSeriesEval_coeff (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (z : ι → ℂ) :
    laurentSeriesEval (fun α ↦ f.coeff α) z = f.laurentEval z := by
  rw [laurentSeriesEval, laurentEval_eq_sum_support]
  exact tsum_eq_sum fun α hα ↦ by simp [Finsupp.notMem_support_iff.mp hα]

private theorem norm_monomial_eq_exp_expPairing {z : ι → ℂ} (hz : z ∈ Complex.algebraicTorus ι)
    (α : ι →₀ ℤ) :
    ‖α.prod (fun i m ↦ (z i) ^ m)‖ = Real.exp (expPairing α (Complex.torusLog z)) := by
  change ‖∏ i ∈ α.support, (z i) ^ (α i)‖ =
    Real.exp (∑ i ∈ α.support, (α i : ℝ) * Complex.torusLog z i)
  rw [norm_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpos : 0 < ‖z i‖ := norm_pos_iff.mpr (hz i)
  rw [Complex.torusLog_apply, mul_comm, Real.exp_mul, Real.rpow_intCast, Real.exp_log hpos,
    norm_zpow]

/-- On `z ∈ Complex.algebraicTorus ι`, unconditional summability of the Laurent series `c` at `z`
is equivalent to `Complex.torusLog z ∈ laurentLogConvSet c`. -/
theorem summable_laurentSeries_iff {c : (ι →₀ ℤ) → ℂ} {z : ι → ℂ}
    (hz : z ∈ Complex.algebraicTorus ι) :
    Summable (fun α : ι →₀ ℤ ↦ c α * α.prod (fun i m ↦ (z i) ^ m)) ↔
      Complex.torusLog z ∈ laurentLogConvSet c := by
  rw [← summable_norm_iff, mem_laurentLogConvSet_iff]
  refine summable_congr fun α ↦ ?_
  rw [norm_mul, norm_monomial_eq_exp_expPairing hz]

/-- **Convexity of Logarithmic Convergence Sets**: for every formal Laurent coefficient family
`c : (ι →₀ ℤ) → ℂ`, `laurentLogConvSet c` is convex in `ι → ℝ`. -/
theorem convex_laurentLogConvSet (c : (ι →₀ ℤ) → ℂ) : Convex ℝ (laurentLogConvSet c) := by
  intro x hx y hy a b ha hb hab
  rw [mem_laurentLogConvSet_iff] at hx hy ⊢
  refine Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun α ↦ ?_) ((hx.mul_left a).add (hy.mul_left b))
  rw [expPairing_add_right, expPairing_smul_right, expPairing_smul_right]
  have hconv := convexOn_exp.2 (mem_univ (expPairing α x))
    (mem_univ (expPairing α y)) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hconv (norm_nonneg (c α))
  simp only [smul_eq_mul] at hmul
  linarith

/-- **Convexity of Logarithmic Convergence Domains**: for every formal Laurent coefficient family
`c : (ι →₀ ℤ) → ℂ`, `laurentLogConvDomain c` is convex in `ι → ℝ`. -/
theorem convex_laurentLogConvDomain (c : (ι →₀ ℤ) → ℂ) : Convex ℝ (laurentLogConvDomain c) :=
  (convex_laurentLogConvSet c).interior

private theorem monomial_mul_on_torus {z : ι → ℂ} (hz : z ∈ Complex.algebraicTorus ι)
    (α β : ι →₀ ℤ) :
    α.prod (fun i m ↦ (z i) ^ m) * β.prod (fun i m ↦ (z i) ^ m) =
      (α + β).prod (fun i m ↦ (z i) ^ m) :=
  (Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun i _ _ ↦ zpow_add₀ (hz i) _ _)).symm

/-- Multiplying a Laurent polynomial `f` by an absolutely convergent formal Laurent series `c`
satisfying the formal inverse convolution equations yields `1` on the convergence locus. -/
theorem laurentEval_mul_laurentSeriesEval_of_formal_inv {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {c : (ι →₀ ℤ) → ℂ}
    (hinv0 : ∑ β ∈ f.coeff.support, f.coeff β * c (-β) = 1)
    (hinv_ne : ∀ α : ι →₀ ℤ, α ≠ 0 → ∑ β ∈ f.coeff.support, f.coeff β * c (α - β) = 0)
    {z : ι → ℂ} (hz : z ∈ Complex.algebraicTorus ι)
    (hlog : Complex.torusLog z ∈ laurentLogConvSet c) :
    f.laurentEval z * laurentSeriesEval c z = 1 := by
  classical
  let m : (ι →₀ ℤ) → ℂ := fun γ ↦ γ.prod (fun i k ↦ (z i) ^ k)
  have hm0 : m 0 = 1 := by simp [m]
  have hsum_c : Summable (fun γ : ι →₀ ℤ ↦ c γ * m γ) :=
    (summable_laurentSeries_iff hz).mpr hlog
  have hshift_eq : ∀ (β α : ι →₀ ℤ),
      (f.coeff β * m β) * (c (α - β) * m (α - β)) = f.coeff β * c (α - β) * m α := by
    intro β α
    calc
      (f.coeff β * m β) * (c (α - β) * m (α - β))
          = f.coeff β * c (α - β) * (m β * m (α - β)) := by ring
      _ = f.coeff β * c (α - β) * m (β + (α - β)) := by
            rw [monomial_mul_on_torus hz β (α - β)]
      _ = f.coeff β * c (α - β) * m α := by rw [add_sub_cancel]
  let shiftEquiv : (ι →₀ ℤ) → ((ι →₀ ℤ) ≃ (ι →₀ ℤ)) := fun β ↦
    { toFun := fun α ↦ α - β
      invFun := fun γ ↦ γ + β
      left_inv := fun α ↦ sub_add_cancel α β
      right_inv := fun γ ↦ add_sub_cancel_right γ β }
  have hsum_β : ∀ β : ι →₀ ℤ, Summable (fun α : ι →₀ ℤ ↦ f.coeff β * c (α - β) * m α) := by
    intro β
    have hcomp : Summable (fun α : ι →₀ ℤ ↦ (f.coeff β * m β) * (c (α - β) * m (α - β))) :=
      ((shiftEquiv β).summable_iff).mpr (hsum_c.mul_left (f.coeff β * m β))
    exact hcomp.congr fun α ↦ hshift_eq β α
  rw [laurentEval_eq_sum_support, laurentSeriesEval, Finset.sum_mul]
  have hterm : ∀ β ∈ f.coeff.support,
      (f.coeff β * m β) * (∑' γ : ι →₀ ℤ, c γ * m γ) =
        ∑' α : ι →₀ ℤ, f.coeff β * c (α - β) * m α := by
    intro β _
    rw [← tsum_mul_left, ← (shiftEquiv β).tsum_eq]
    exact tsum_congr fun α ↦ hshift_eq β α
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum (fun β _ ↦ hsum_β β)]
  have hinner : (fun α : ι →₀ ℤ ↦ ∑ β ∈ f.coeff.support, f.coeff β * c (α - β) * m α) =
      fun α : ι →₀ ℤ ↦ if α = 0 then (1 : ℂ) else 0 := by
    ext α
    rw [← Finset.sum_mul]
    by_cases hα : α = 0
    · subst hα
      simpa [hm0] using congrArg (· * m 0) hinv0
    · simp [hα, hinv_ne α hα]
  rw [hinner]
  simp

end ClosedAmoebaAndLaurentSeries

/-! ### Polycircle Cauchy–Laurent coefficients and GKZ Chapter 6, Proposition 1.5 -/

section PolycircleGeneral

variable {ι : Type*}

/-- Whenever `x ∈ (Complex.amoeba (torusZeroLocus {f}))ᶜ`, `f.laurentEval` has no zeros on the
polycircle `θ ↦ Complex.polyTorus x θ`. -/
theorem laurentEval_polyTorus_ne_zero {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {x : ι → ℝ}
    (hx : x ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) (θ : ι → ℝ) :
    f.laurentEval (Complex.polyTorus x θ) ≠ 0 := by
  intro hzero
  apply hx
  rw [Complex.mem_amoeba_iff]
  exact ⟨Complex.polyTorus x θ,
    ⟨Complex.polyTorus_mem_algebraicTorus x θ, fun g hg ↦ by
      rcases mem_singleton_iff.mp hg with rfl
      exact hzero⟩,
    Complex.polyTorus_mem_algebraicTorus x θ,
    Complex.torusLog_polyTorus x θ⟩

private noncomputable def polyCube (ι : Type*) : Set (ι → ℝ) :=
  univ.pi fun _ : ι ↦ Icc (0 : ℝ) (2 * Real.pi)

private theorem isCompact_polyCube : IsCompact (polyCube ι) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem polyCube_eq_Icc :
    polyCube ι = Icc (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ 2 * Real.pi) := by
  ext θ
  simp [polyCube, Pi.le_def]

end PolycircleGeneral

section PolycircleAndGKZProp15

variable {ι : Type*} [Fintype ι]

/-- Polycircle Cauchy–Laurent coefficient `f.amoebaComplCoeff x α` of `(f.laurentEval z)⁻¹` over
the fiber `torusLog ⁻¹' {x}`, given by the normalized `[0, 2π]^ι` integral
`(2π)^(-|ι|) ∫_{θ ∈ [0, 2π]^ι} f(exp(x + i θ))⁻¹ exp(-∑_j α_j (x_j + i θ_j)) dθ`. -/
noncomputable def amoebaComplCoeff (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (x : ι → ℝ)
    (α : ι →₀ ℤ) : ℂ :=
  ((2 * Real.pi : ℝ) ^ Fintype.card ι)⁻¹ •
    ∫ θ in univ.pi (fun _ : ι ↦ Icc (0 : ℝ) (2 * Real.pi)),
      (f.laurentEval (Complex.polyTorus x θ))⁻¹ *
        Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))

/-- Explicit defining formula for `AddMonoidAlgebra.amoebaComplCoeff`. -/
theorem amoebaComplCoeff_def (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (x : ι → ℝ) (α : ι →₀ ℤ) :
    f.amoebaComplCoeff x α =
      ((2 * Real.pi : ℝ) ^ Fintype.card ι)⁻¹ •
        ∫ θ in univ.pi (fun _ : ι ↦ Icc (0 : ℝ) (2 * Real.pi)),
          (f.laurentEval (Complex.polyTorus x θ))⁻¹ *
            Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) := rfl

private theorem volume_polyCube_lt_top : volume (polyCube ι) < ∞ := by
  rw [polyCube_eq_Icc, Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private theorem volume_real_polyCube :
    volume.real (polyCube ι) = (2 * Real.pi) ^ Fintype.card ι := by
  rw [Measure.real, polyCube_eq_Icc,
    Real.volume_Icc_pi_toReal (fun _ ↦ (by positivity : (0 : ℝ) ≤ 2 * Real.pi))]
  simp

private theorem expPairing_eq_fintype_sum (α : ι →₀ ℤ) (x : ι → ℝ) :
    expPairing α x = ∑ i : ι, (α i : ℝ) * x i := by
  rw [expPairing_def, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]

private theorem polyTorus_monomial_eq_exp (α : ι →₀ ℤ) (x θ : ι → ℝ) :
    α.prod (fun i m ↦ (Complex.polyTorus x θ i) ^ m) =
      Complex.exp (∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.polyTorus_apply, ← Complex.exp_int_mul]

private theorem norm_exp_neg_polyTorus_sum (α : ι →₀ ℤ) (x θ : ι → ℝ) :
    ‖Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))‖ =
      Real.exp (-expPairing α x) := by
  rw [Complex.norm_exp, expPairing_eq_fintype_sum]
  congr 1
  simp [Complex.neg_re]

private theorem continuous_amoebaComplIntegrand {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {x : ι → ℝ}
    (hx : x ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) (α : ι →₀ ℤ) :
    Continuous (fun θ : ι → ℝ ↦
      (f.laurentEval (Complex.polyTorus x θ))⁻¹ *
        Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) := by
  have hcont_poly : Continuous (Complex.polyTorus x) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Complex.polyTorus_apply]
    fun_prop
  have hcont_eval : Continuous (fun θ : ι → ℝ ↦ f.laurentEval (Complex.polyTorus x θ)) :=
    f.continuousOn_laurentEval.comp_continuous hcont_poly (Complex.polyTorus_mem_algebraicTorus x)
  have hcont_exp : Continuous (fun θ : ι → ℝ ↦
      Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) := by
    fun_prop
  exact (hcont_eval.inv₀ (laurentEval_polyTorus_ne_zero hx)).mul hcont_exp

/-- **Polycircle Cauchy Inequality**: if `‖(f.laurentEval (polyTorus x θ))⁻¹‖ ≤ B` for all
`θ ∈ [0, 2π]^ι`, then `‖f.amoebaComplCoeff x α‖ * exp ⟨α, x⟩ ≤ B`. -/
theorem norm_amoebaComplCoeff_mul_exp_le {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {x : ι → ℝ}
    (α : ι →₀ ℤ) {B : ℝ}
    (hB : ∀ θ ∈ univ.pi (fun _ : ι ↦ Icc (0 : ℝ) (2 * Real.pi)),
      ‖(f.laurentEval (Complex.polyTorus x θ))⁻¹‖ ≤ B) :
    ‖f.amoebaComplCoeff x α‖ * Real.exp (expPairing α x) ≤ B := by
  have hbound : ∀ θ ∈ polyCube ι,
      ‖(f.laurentEval (Complex.polyTorus x θ))⁻¹ *
          Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))‖ ≤
        B * Real.exp (-expPairing α x) := by
    intro θ hθ
    rw [norm_mul, norm_exp_neg_polyTorus_sum]
    exact mul_le_mul_of_nonneg_right (hB θ hθ) (Real.exp_pos _).le
  have hint_le := norm_setIntegral_le_of_norm_le_const volume_polyCube_lt_top hbound
  rw [volume_real_polyCube] at hint_le
  have hvol_pos : (0 : ℝ) < (2 * Real.pi) ^ Fintype.card ι := by positivity
  have hcoeff_le : ‖f.amoebaComplCoeff x α‖ ≤ B * Real.exp (-expPairing α x) := by
    rw [amoebaComplCoeff_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
    calc
      ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ‖∫ θ in polyCube ι,
          (f.laurentEval (Complex.polyTorus x θ))⁻¹ *
            Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))‖
          ≤ ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
              (B * Real.exp (-expPairing α x) * (2 * Real.pi) ^ Fintype.card ι) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_pos.le)
      _ = B * Real.exp (-expPairing α x) := by
            field_simp [hvol_pos.ne']
  calc
    ‖f.amoebaComplCoeff x α‖ * Real.exp (expPairing α x)
        ≤ B * Real.exp (-expPairing α x) * Real.exp (expPairing α x) :=
          mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le
    _ = B := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem integral_Icc_exp_int_mul_I (m : ℤ) :
    (∫ t in Icc (0 : ℝ) (2 * Real.pi), Complex.exp (-(m : ℂ) * Complex.I * (t : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hm : m = 0
  · subst hm
    simp [Complex.real_smul]
  · simp only [hm, ↓reduceIte]
    have hc : -(m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hm)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hexp : Complex.exp (-(m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : -(m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    rw [hexp]
    simp

private theorem integral_polyCube_exp_zero (x : ι → ℝ) :
    ((2 * Real.pi : ℝ) ^ Fintype.card ι)⁻¹ •
      (∫ θ in polyCube ι,
        Complex.exp (-∑ i : ι, ((0 : ι →₀ ℤ) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) =
      1 := by
  have h1 : (∫ θ in polyCube ι,
      Complex.exp (-∑ i : ι, ((0 : ι →₀ ℤ) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) =
        ∫ _ in polyCube ι, (1 : ℂ) := by
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun θ _ ↦ ?_
    simp
  rw [h1, setIntegral_const, volume_real_polyCube, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

private theorem integral_polyCube_exp_eq_zero_of_ne {α : ι →₀ ℤ} (hα : α ≠ 0) (x : ι → ℝ) :
    (∫ θ in polyCube ι,
      Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) = 0 := by
  have hex : ∃ i₀ : ι, α i₀ ≠ 0 := by
    by_contra! hall
    exact hα (Finsupp.ext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hrew : (fun θ : ι → ℝ ↦
      Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) =
      fun θ : ι → ℝ ↦ ∏ i : ι,
        (Complex.exp (-(α i : ℂ) * (x i : ℂ)) *
          Complex.exp (-(α i : ℂ) * Complex.I * (θ i : ℂ))) := by
    ext θ
    rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    ring
  have hvol : (volume : Measure (ι → ℝ)).restrict (polyCube ι) =
      Measure.pi (fun _ : ι ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) (2 * Real.pi))) :=
    Measure.restrict_pi_pi (μ := fun _ : ι ↦ (volume : Measure ℝ)) _
  rw [hrew, hvol,
    integral_fintype_prod_eq_prod
      (f := fun i (t : ℝ) ↦ Complex.exp (-(α i : ℂ) * (x i : ℂ)) *
        Complex.exp (-(α i : ℂ) * Complex.I * (t : ℂ)))]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [integral_const_mul, integral_Icc_exp_int_mul_I (α i₀)]
  simp [hi₀]

private theorem sum_mul_amoebaComplCoeff_aux {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {x : ι → ℝ}
    (hx : x ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) (α : ι →₀ ℤ) :
    ∑ β ∈ f.coeff.support, f.coeff β * f.amoebaComplCoeff x (α - β) =
      ((2 * Real.pi : ℝ) ^ Fintype.card ι)⁻¹ •
        ∫ θ in polyCube ι,
          Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) := by
  let r : ℝ := ((2 * Real.pi : ℝ) ^ Fintype.card ι)⁻¹
  have hterm : ∀ β ∈ f.coeff.support,
      f.coeff β * f.amoebaComplCoeff x (α - β) =
        r • ∫ θ in polyCube ι,
          f.coeff β * ((f.laurentEval (Complex.polyTorus x θ))⁻¹ *
            Complex.exp (-∑ i : ι, ((α - β) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) := by
    intro β _
    rw [amoebaComplCoeff_def, ← polyCube]
    change f.coeff β * (r • _) = r • _
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm (f.coeff β), mul_assoc,
      ← integral_const_mul (f.coeff β)]
  have hint : ∀ β ∈ f.coeff.support,
      IntegrableOn (fun θ : ι → ℝ ↦ f.coeff β * ((f.laurentEval (Complex.polyTorus x θ))⁻¹ *
        Complex.exp (-∑ i : ι, ((α - β) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))))
        (polyCube ι) volume := fun β _ ↦
    ((continuous_amoebaComplIntegrand hx (α - β)).const_mul _).continuousOn.integrableOn_compact
      isCompact_polyCube
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← integral_finsetSum f.coeff.support hint]
  congr 1
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun θ _ ↦ ?_
  have hsum_eq : ∑ β ∈ f.coeff.support, f.coeff β * ((f.laurentEval (Complex.polyTorus x θ))⁻¹ *
      Complex.exp (-∑ i : ι, ((α - β) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) =
      f.laurentEval (Complex.polyTorus x θ) * (f.laurentEval (Complex.polyTorus x θ))⁻¹ *
        Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) := by
    rw [laurentEval_eq_sum_support, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [polyTorus_monomial_eq_exp]
    have hexp : Complex.exp (-∑ i : ι, ((α - β) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) =
        Complex.exp (∑ i : ι, (β i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) *
          Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [← Finset.sum_neg_distrib
          (f := fun i : ι ↦ ((α - β) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)),
        ← Finset.sum_neg_distrib
          (f := fun i : ι ↦ (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finsupp.coe_sub, Pi.sub_apply, Int.cast_sub]
      ring
    rw [hexp]
    ring
  rw [hsum_eq, mul_inv_cancel₀ (laurentEval_polyTorus_ne_zero hx θ), one_mul]

/-- **Formal Inverse Identity at `0`**: on `(Complex.amoeba (torusZeroLocus {f}))ᶜ`,
`∑ β ∈ f.coeff.support, f.coeff β * f.amoebaComplCoeff x (-β) = 1`. -/
theorem sum_mul_amoebaComplCoeff_zero {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {x : ι → ℝ}
    (hx : x ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) :
    ∑ β ∈ f.coeff.support, f.coeff β * f.amoebaComplCoeff x (-β) = 1 := by
  simpa using (sum_mul_amoebaComplCoeff_aux hx 0).trans (integral_polyCube_exp_zero x)

/-- **Formal Inverse Identity away from `0`**: for `α ≠ 0` and
`x ∈ (Complex.amoeba (torusZeroLocus {f}))ᶜ`,
`∑ β ∈ f.coeff.support, f.coeff β * f.amoebaComplCoeff x (α - β) = 0`. -/
theorem sum_mul_amoebaComplCoeff_of_ne_zero {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {x : ι → ℝ}
    (hx : x ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) {α : ι →₀ ℤ} (hα : α ≠ 0) :
    ∑ β ∈ f.coeff.support, f.coeff β * f.amoebaComplCoeff x (α - β) = 0 := by
  rw [sum_mul_amoebaComplCoeff_aux hx α, integral_polyCube_exp_eq_zero_of_ne hα, smul_zero]

/-- **Formal Inverse Identity**: on `(Complex.amoeba (torusZeroLocus {f}))ᶜ`,
`∑ β ∈ f.coeff.support, f.coeff β * f.amoebaComplCoeff x (α - β) = if α = 0 then 1 else 0`. -/
theorem sum_mul_amoebaComplCoeff [DecidableEq ι] {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {x : ι → ℝ}
    (hx : x ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) (α : ι →₀ ℤ) :
    ∑ β ∈ f.coeff.support, f.coeff β * f.amoebaComplCoeff x (α - β) =
      if α = 0 then 1 else 0 := by
  by_cases hα : α = 0
  · subst hα
    simpa using sum_mul_amoebaComplCoeff_zero hx
  · simp [hα, sum_mul_amoebaComplCoeff_of_ne_zero hx hα]

private theorem integral_Icc_holomorphic_periodic_const {P P' : ℂ → ℂ}
    (hP_cont : Continuous P) (hP'_cont : Continuous P')
    (hP_deriv : ∀ s : ℂ, HasDerivAt P (P' s) s)
    (hP_per : ∀ s : ℂ, P (s + (2 * Real.pi : ℂ) * Complex.I) = P s)
    (m : ℤ) {c r : ℝ} (hP_ne : ∀ s : ℂ, s.re ∈ ball c r → P s ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ ball c r) (ht₂ : t₂ ∈ ball c r) :
    (∫ u in Icc (0 : ℝ) (2 * Real.pi),
        (P ((t₁ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          Complex.exp (-(m : ℂ) * ((t₁ : ℂ) + (u : ℂ) * Complex.I))) =
      ∫ u in Icc (0 : ℝ) (2 * Real.pi),
        (P ((t₂ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          Complex.exp (-(m : ℂ) * ((t₂ : ℂ) + (u : ℂ) * Complex.I)) := by
  let H : ℂ → ℂ := fun s ↦ (P s)⁻¹ * Complex.exp (-(m : ℂ) * s)
  let H' : ℂ → ℂ := fun s ↦
    (-P' s / P s ^ 2) * Complex.exp (-(m : ℂ) * s) +
      (P s)⁻¹ * (Complex.exp (-(m : ℂ) * s) * (-(m : ℂ) * 1))
  have hH_deriv : ∀ {s : ℂ}, s.re ∈ ball c r → HasDerivAt H (H' s) s := by
    intro s hs
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(m : ℂ) * w))
        (Complex.exp (-(m : ℂ) * s) * (-(m : ℂ) * 1)) s :=
      ((hasDerivAt_id s).const_mul (-(m : ℂ))).cexp
    exact ((hP_deriv s).inv (hP_ne s hs)).mul hexp
  have hH_per : ∀ s : ℂ, H (s + (2 * Real.pi : ℂ) * Complex.I) = H s := by
    intro s
    have hexp : Complex.exp (-(m : ℂ) * (s + (2 * Real.pi : ℂ) * Complex.I)) =
        Complex.exp (-(m : ℂ) * s) := by
      have hsplit : -(m : ℂ) * (s + (2 * Real.pi : ℂ) * Complex.I) =
          -(m : ℂ) * s + ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-m), mul_one]
    simp only [H, hP_per, hexp]
  have hH'_contOn : ContinuousOn H' {s : ℂ | s.re ∈ ball c r} := by
    refine ContinuousOn.add ?_ ?_
    · refine (ContinuousOn.div hP'_cont.neg.continuousOn (hP_cont.pow 2).continuousOn fun s hs ↦
        pow_ne_zero 2 (hP_ne s hs)).mul (by fun_prop)
    · exact (hP_cont.continuousOn.inv₀ fun s hs ↦ hP_ne s hs).mul (by fun_prop)
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let Φ : ℝ → ℂ := fun t ↦ ∫ u, H ((t : ℂ) + (u : ℂ) * Complex.I) ∂μ
  have hΦ_deriv : ∀ t₀ ∈ ball c r, HasDerivAt Φ 0 t₀ := by
    intro t₀ ht₀
    have hdist : dist t₀ c < r := mem_ball.mp ht₀
    let ε : ℝ := (r - dist t₀ c) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hdist)
    have hsub : closedBall t₀ ε ⊆ ball c r := fun t ht ↦
      mem_ball.mpr (by linarith [dist_triangle t t₀ c, mem_closedBall.mp ht,
        show ε = (r - dist t₀ c) / 2 from rfl])
    have hmap_mem : ∀ p ∈ closedBall t₀ ε ×ˢ Icc (0 : ℝ) (2 * Real.pi),
        ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ {s : ℂ | s.re ∈ ball c r} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, mul_zero, sub_zero, Complex.I_im, mul_one, add_zero]
      exact hsub hp.1
    have hK : IsCompact (closedBall t₀ ε ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (isCompact_closedBall t₀ ε).prod isCompact_Icc
    have hcont_norm : ContinuousOn
        (fun p : ℝ × ℝ ↦ ‖H' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖)
        (closedBall t₀ ε ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have hemb : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
      exact (hH'_contOn.comp hemb.continuousOn hmap_mem).norm
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont_norm
    have hF_meas : ∀ᶠ (t : ℝ) in 𝓝 t₀,
        AEStronglyMeasurable (fun u : ℝ ↦ H ((t : ℂ) + (u : ℂ) * Complex.I)) μ := by
      refine Filter.Eventually.of_forall fun (t : ℝ) ↦ ?_
      have hP_u : Continuous (fun u : ℝ ↦ P ((t : ℂ) + (u : ℂ) * Complex.I)) :=
        hP_cont.comp (by fun_prop)
      exact ((hP_u.measurable.inv).mul (by fun_prop : Measurable _)).aestronglyMeasurable
    have hF_int : Integrable (fun u : ℝ ↦ H ((t₀ : ℂ) + (u : ℂ) * Complex.I)) μ := by
      have hcont_u : Continuous (fun u : ℝ ↦ H ((t₀ : ℂ) + (u : ℂ) * Complex.I)) := by
        have hP_u : Continuous (fun u : ℝ ↦ P ((t₀ : ℂ) + (u : ℂ) * Complex.I)) :=
          hP_cont.comp (by fun_prop)
        refine (hP_u.inv₀ fun u ↦ hP_ne _ ?_).mul (by fun_prop)
        simpa using ht₀
      exact hcont_u.continuousOn.integrableOn_compact isCompact_Icc
    have hF'_cont_t₀ : Continuous (fun u : ℝ ↦ H' ((t₀ : ℂ) + (u : ℂ) * Complex.I)) :=
      hH'_contOn.comp_continuous (by fun_prop) (fun u ↦ by simpa using ht₀)
    have hbound_ae : ∀ᵐ (u : ℝ) ∂μ, ∀ t : ℝ, t ∈ closedBall t₀ ε →
        ‖H' ((t : ℂ) + (u : ℂ) * Complex.I)‖ ≤ B := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun (u : ℝ) hu (t : ℝ) ht ↦ by
        simpa using hB (t, u) ⟨ht, hu⟩
    have hderiv_t : ∀ᵐ (u : ℝ) ∂μ, ∀ t : ℝ, t ∈ closedBall t₀ ε →
        HasDerivAt (fun x : ℝ ↦ H ((x : ℂ) + (u : ℂ) * Complex.I))
          (H' ((t : ℂ) + (u : ℂ) * Complex.I)) t := by
      refine Filter.Eventually.of_forall fun (u : ℝ) (t : ℝ) ht ↦ ?_
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (u : ℂ) * Complex.I) (1 : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((u : ℂ) * Complex.I)
      have hs_re : ((t : ℂ) + (u : ℂ) * Complex.I).re ∈ ball c r := by
        simpa using hsub ht
      have hcomp := (hH_deriv hs_re).comp t hlin
      simpa [Function.comp_def] using hcomp
    have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (closedBall_mem_nhds t₀ hε) hF_meas hF_int
      (hF'_cont_t₀.aestronglyMeasurable (μ := μ))
      hbound_ae (integrable_const B) hderiv_t).2
    have hint_zero : (∫ u, H' ((t₀ : ℂ) + (u : ℂ) * Complex.I) ∂μ) = 0 := by
      have hrew : (fun u : ℝ ↦ H' ((t₀ : ℂ) + (u : ℂ) * Complex.I)) =
          fun u : ℝ ↦ (-Complex.I) * (H' ((t₀ : ℂ) + (u : ℂ) * Complex.I) * Complex.I) := by
        ext u
        calc
          H' ((t₀ : ℂ) + (u : ℂ) * Complex.I)
              = (-Complex.I * Complex.I) * H' ((t₀ : ℂ) + (u : ℂ) * Complex.I) := by simp
          _ = (-Complex.I) * (H' ((t₀ : ℂ) + (u : ℂ) * Complex.I) * Complex.I) := by ring
      have hderiv_u : ∀ u ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun v : ℝ ↦ H ((t₀ : ℂ) + (v : ℂ) * Complex.I))
            (H' ((t₀ : ℂ) + (u : ℂ) * Complex.I) * Complex.I) u := by
        intro u _
        have hlin : HasDerivAt (fun v : ℝ ↦ (t₀ : ℂ) + (v : ℂ) * Complex.I) Complex.I u := by
          have hv : HasDerivAt (fun v : ℝ ↦ (v : ℂ) * Complex.I) (1 * Complex.I) u :=
            (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
          simpa using hv.const_add (t₀ : ℂ)
        have hs_re : ((t₀ : ℂ) + (u : ℂ) * Complex.I).re ∈ ball c r := by simpa using ht₀
        exact (hH_deriv hs_re).comp u hlin
      have hint_u : IntervalIntegrable
          (fun u : ℝ ↦ H' ((t₀ : ℂ) + (u : ℂ) * Complex.I) * Complex.I)
          volume (0 : ℝ) (2 * Real.pi) :=
        (hF'_cont_t₀.mul continuous_const).intervalIntegrable _ _
      change (∫ u in Icc (0 : ℝ) (2 * Real.pi), H' ((t₀ : ℂ) + (u : ℂ) * Complex.I)) = 0
      rw [hrew, integral_const_mul, ← restrict_Ioc_eq_restrict_Icc,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_u]
      have hper_t₀ : H ((t₀ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          H ((t₀ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
        simpa using hH_per (t₀ : ℂ)
      rw [hper_t₀, sub_self, mul_zero]
    rwa [hint_zero] at hleib
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (fun t ht ↦ (hΦ_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hΦ_deriv t ht).deriv) ht₁ ht₂

private theorem amoebaComplCoeff_update_eq_of_ball {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {x₀ : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ)
    {z : ι → ℝ} (hz : z ∈ ball x₀ r) (j : ι) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ ball (x₀ j) r) (ht₂ : t₂ ∈ ball (x₀ j) r) (α : ι →₀ ℤ) :
    f.amoebaComplCoeff (by classical exact Function.update z j t₁) α =
      f.amoebaComplCoeff (by classical exact Function.update z j t₂) α := by
  classical
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let ν : Measure ({i : ι // ¬ i = j} → ℝ) := Measure.pi fun _ ↦ μ₀
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· = j)
  let e₂ := (MeasurableEquiv.piUnique (fun _ : {i : ι // i = j} ↦ ℝ)).prodCongr
    (MeasurableEquiv.refl ({i : ι // ¬ i = j} → ℝ))
  let e : (ι → ℝ) ≃ᵐ (ℝ × ({i : ι // ¬ i = j} → ℝ)) := e₁.trans e₂
  have hp₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ₀) (· = j)
  have hp₂ := (measurePreserving_piUnique (fun _ : {i : ι // i = j} ↦ μ₀)).prod
    (MeasurePreserving.id ν)
  have hp_symm : MeasurePreserving e.symm (μ₀.prod ν)
      ((volume : Measure (ι → ℝ)).restrict (polyCube ι)) := by
    have hvol : (volume : Measure (ι → ℝ)).restrict (polyCube ι) = Measure.pi (fun _ : ι ↦ μ₀) :=
      Measure.restrict_pi_pi (μ := fun _ : ι ↦ (volume : Measure ℝ)) _
    rw [hvol]
    have hp₁' : MeasurePreserving e₁ (Measure.pi fun _ : ι ↦ μ₀)
        ((Measure.pi fun _ : {i : ι // i = j} ↦ μ₀).prod ν) := by
      convert hp₁ using 2
      congr 1
      exact Subsingleton.elim _ _
    exact (hp₂.comp hp₁').symm e
  have he_symm_apply : ∀ (u : ℝ) (θ' : {i : ι // ¬ i = j} → ℝ) (i : ι),
      e.symm (u, θ') i = if h : i = j then u else θ' ⟨i, h⟩ := by
    intro u θ' i
    by_cases hij : i = j
    · subst hij; rfl
    · simp [e, e₁, e₂, MeasurableEquiv.prodCongr, hij]
  have hz_coord : ∀ i : ι, z i ∈ ball (x₀ i) r := by
    have hmem := hz
    rw [ball_pi x₀ hr] at hmem
    exact fun i ↦ hmem i (mem_univ i)
  have hupd_mem : ∀ {t : ℝ}, t ∈ ball (x₀ j) r →
      Function.update z j t ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ := by
    intro t ht
    apply hball
    rw [ball_pi x₀ hr]
    intro i _
    by_cases hij : i = j
    · subst hij; simpa using ht
    · simpa [hij] using hz_coord i
  let G : ℝ → (ι → ℝ) → ℂ := fun t θ ↦
    (f.laurentEval (Complex.polyTorus (Function.update z j t) θ))⁻¹ *
      Complex.exp (-∑ i : ι,
        (α i : ℂ) * (((Function.update z j t i : ℝ) : ℂ) + (θ i : ℂ) * Complex.I))
  have hfub : ∀ {t : ℝ}, t ∈ ball (x₀ j) r →
      (∫ θ in polyCube ι, G t θ) = ∫ θ', (∫ u, G t (e.symm (u, θ')) ∂μ₀) ∂ν := by
    intro t ht
    rw [← hp_symm.integral_comp' (G t)]
    have hintG : Integrable (G t) ((volume : Measure (ι → ℝ)).restrict (polyCube ι)) :=
      (continuous_amoebaComplIntegrand (hupd_mem ht) α).continuousOn.integrableOn_compact
        isCompact_polyCube
    exact integral_prod_symm (fun p ↦ G t (e.symm p))
      (hp_symm.integrable_comp_of_integrable hintG)
  rw [amoebaComplCoeff_def, amoebaComplCoeff_def, ← polyCube]
  congr 1
  rw [hfub ht₁, hfub ht₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
  let ϑ₀ : ι → ℝ := e.symm (0, θ')
  have hϑ_upd : ∀ u : ℝ, e.symm (u, θ') = Function.update ϑ₀ j u := by
    intro u
    ext i
    by_cases hij : i = j
    · subst hij; simp [he_symm_apply]
    · simp [ϑ₀, he_symm_apply, hij]
  let d : (ι →₀ ℤ) → ℂ := fun β ↦
    f.coeff β * ∏ i ∈ β.support.erase j, (Complex.polyTorus z ϑ₀ i) ^ (β i)
  let P : ℂ → ℂ := fun s ↦ ∑ β ∈ f.coeff.support, d β * Complex.exp ((β j : ℂ) * s)
  let P' : ℂ → ℂ := fun s ↦
    ∑ β ∈ f.coeff.support, d β * (Complex.exp ((β j : ℂ) * s) * ((β j : ℂ) * 1))
  have hP_eval : ∀ s : ℂ,
      P s = f.laurentEval
        (Complex.polyTorus (Function.update z j s.re) (Function.update ϑ₀ j s.im)) := by
    intro s
    have hs_eq : (s.re : ℂ) + (s.im : ℂ) * Complex.I = s := Complex.re_add_im s
    rw [laurentEval_eq_sum_support]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change d β * Complex.exp ((β j : ℂ) * s) =
      f.coeff β * ∏ i ∈ β.support,
        (Complex.polyTorus (Function.update z j s.re) (Function.update ϑ₀ j s.im) i) ^ (β i)
    have hmon : ∏ i ∈ β.support,
        (Complex.polyTorus (Function.update z j s.re) (Function.update ϑ₀ j s.im) i) ^ (β i) =
        Complex.exp ((β j : ℂ) * s) *
          ∏ i ∈ β.support.erase j, (Complex.polyTorus z ϑ₀ i) ^ (β i) := by
      have herase_congr :
          ∏ i ∈ β.support.erase j,
            (Complex.polyTorus (Function.update z j s.re) (Function.update ϑ₀ j s.im) i) ^ (β i) =
            ∏ i ∈ β.support.erase j, (Complex.polyTorus z ϑ₀ i) ^ (β i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [Complex.polyTorus_apply, hij]
      by_cases hj_mem : j ∈ β.support
      · rw [← Finset.mul_prod_erase β.support _ hj_mem, herase_congr]
        congr 1
        simp only [Complex.polyTorus_apply, Function.update_self, hs_eq, ← Complex.exp_int_mul]
      · have hβj : β j = 0 := Finsupp.notMem_support_iff.mp hj_mem
        rw [← Finset.erase_eq_of_notMem hj_mem, herase_congr, hβj]
        simp
    dsimp only [d]
    rw [hmon]
    ring
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hP'_cont : Continuous P' := by dsimp [P']; fun_prop
  have hP_deriv : ∀ s : ℂ, HasDerivAt P (P' s) s := fun s ↦
    HasDerivAt.fun_sum fun β _ ↦ (((hasDerivAt_id s).const_mul (β j : ℂ)).cexp).const_mul (d β)
  have hP_per : ∀ s : ℂ, P (s + (2 * Real.pi : ℂ) * Complex.I) = P s := by
    intro s
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    have hsplit : (β j : ℂ) * (s + (2 * Real.pi : ℂ) * Complex.I) =
        (β j : ℂ) * s + (β j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (β j), mul_one]
  have hP_ne : ∀ s : ℂ, s.re ∈ ball (x₀ j) r → P s ≠ 0 := by
    intro s hs
    rw [hP_eval s]
    exact laurentEval_polyTorus_ne_zero (hupd_mem hs) (Function.update ϑ₀ j s.im)
  let E_other : ℂ :=
    Complex.exp (-∑ i ∈ Finset.univ.erase j, (α i : ℂ) * ((z i : ℂ) + (ϑ₀ i : ℂ) * Complex.I))
  have hG_eq : ∀ (t u : ℝ),
      G t (e.symm (u, θ')) =
        E_other * ((P ((t : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          Complex.exp (-(α j : ℂ) * ((t : ℂ) + (u : ℂ) * Complex.I))) := by
    intro t u
    have hP_tu : P ((t : ℂ) + (u : ℂ) * Complex.I) =
        f.laurentEval (Complex.polyTorus (Function.update z j t) (Function.update ϑ₀ j u)) := by
      rw [hP_eval]; simp
    have hexp_tu :
        Complex.exp (-∑ i : ι, (α i : ℂ) *
          (((Function.update z j t i : ℝ) : ℂ) + (Function.update ϑ₀ j u i : ℂ) * Complex.I)) =
          E_other * Complex.exp (-(α j : ℂ) * ((t : ℂ) + (u : ℂ) * Complex.I)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), neg_add, Complex.exp_add,
        mul_comm]
      congr 1
      · dsimp only [E_other]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [hij]
      · simp [neg_mul]
    simp only [G, hϑ_upd u, hP_tu, hexp_tu]
    ring
  simp_rw [hG_eq, integral_const_mul]
  congr 1
  exact integral_Icc_holomorphic_periodic_const hP_cont hP'_cont hP_deriv hP_per (α j) hP_ne
    ht₁ ht₂

private theorem amoebaComplCoeff_eq_on_ball {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {x₀ : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ)
    {x : ι → ℝ} (hx : x ∈ ball x₀ r) (α : ι →₀ ℤ) :
    f.amoebaComplCoeff x α = f.amoebaComplCoeff x₀ α := by
  classical
  have hx_coord : ∀ i : ι, x i ∈ ball (x₀ i) r := by
    rw [ball_pi x₀ hr] at hx
    exact fun i ↦ hx i (mem_univ i)
  have hx₀_coord : ∀ i : ι, x₀ i ∈ ball (x₀ i) r := fun i ↦ mem_ball_self hr
  suffices ∀ S : Finset ι,
      f.amoebaComplCoeff (fun i ↦ if i ∈ S then x i else x₀ i) α = f.amoebaComplCoeff x₀ α by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
      let zS : ι → ℝ := fun i ↦ if i ∈ S then x i else x₀ i
      have hzS_ball : zS ∈ ball x₀ r := by
        rw [ball_pi x₀ hr]
        intro i _
        dsimp only [zS]
        split_ifs
        · exact hx_coord i
        · exact hx₀_coord i
      have hupd_eq : (fun i ↦ if i ∈ insert j S then x i else x₀ i) =
          Function.update zS j (x j) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [zS]
        · simp [zS, hij]
      have hupd_self : Function.update zS j (x₀ j) = zS := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [zS, hj]
        · simp [zS, hij]
      rw [hupd_eq]
      calc
        f.amoebaComplCoeff (Function.update zS j (x j)) α
            = f.amoebaComplCoeff (Function.update zS j (x₀ j)) α :=
              amoebaComplCoeff_update_eq_of_ball hr hball hzS_ball j (hx_coord j) (hx₀_coord j) α
        _ = f.amoebaComplCoeff zS α := by rw [hupd_self]
        _ = f.amoebaComplCoeff x₀ α := ih

/-- **Local Constancy of Polycircle Coefficients**: `x ↦ f.amoebaComplCoeff x α` is locally
constant on `(Complex.amoeba (torusZeroLocus {f}))ᶜ`. -/
theorem isLocallyConstant_amoebaComplCoeff (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (α : ι →₀ ℤ) :
    IsLocallyConstant (fun x : ↥(Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ ↦
      f.amoebaComplCoeff x.1 α) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_compl_amoeba_torusZeroLocus ({f} : Set _)) x₀.1 x₀.2
  have hnhds : Subtype.val ⁻¹' ball x₀.1 r ∈ 𝓝 x₀ :=
    (isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self hr)
  exact Filter.mem_of_superset hnhds fun x hx ↦ amoebaComplCoeff_eq_on_ball hr hball hx α

/-- **Constancy on Amoeba Complement Components**: `f.amoebaComplCoeff · α` is constant on every
connected component of `(Complex.amoeba (torusZeroLocus {f}))ᶜ`. -/
theorem amoebaComplCoeff_eq_of_mem_connectedComponentIn {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {x₀ x : ι → ℝ}
    (hx : x ∈ connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀)
    (α : ι →₀ ℤ) :
    f.amoebaComplCoeff x α = f.amoebaComplCoeff x₀ α := by
  have hx₀ : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ := by
    by_contra hnot
    rw [connectedComponentIn_eq_empty hnot] at hx
    exact hx
  rw [connectedComponentIn_eq_image hx₀] at hx
  rcases hx with ⟨y, hy, rfl⟩
  let g : ↥(Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ → ℂ :=
    fun z ↦ f.amoebaComplCoeff z.1 α
  have hg : IsLocallyConstant g := isLocallyConstant_amoebaComplCoeff f α
  have hclopen : IsClopen (g ⁻¹' {g ⟨x₀, hx₀⟩}) :=
    ⟨isOpen_compl_iff.mp (hg {g ⟨x₀, hx₀⟩}ᶜ), hg {g ⟨x₀, hx₀⟩}⟩
  exact hclopen.connectedComponent_subset rfl hy

private theorem summable_exp_neg_l1 {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun α : ι →₀ ℤ ↦ Real.exp (-δ * ∑ i : ι, |(α i : ℝ)|)) := by
  have h1D : Summable (fun k : ℤ ↦ Real.exp (-δ * |(k : ℝ)|)) := by
    let enc : ℤ → ℕ := fun k ↦ if 0 ≤ k then 2 * k.natAbs else 2 * k.natAbs + 1
    have henc : Function.Injective enc := by
      intro a b hab
      dsimp only [enc] at hab
      split_ifs at hab <;> omega
    let q : ℝ := Real.exp (-δ / 2)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable (fun k : ℤ ↦ q⁻¹ * q ^ enc k) :=
      ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left q⁻¹).comp_injective henc
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hpow2 : Real.exp (-δ * |(k : ℝ)|) = q ^ (2 * k.natAbs) := by
      rw [habs, pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow2]
    dsimp only [enc]
    split_ifs with hk
    · have h1 : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq_pos).mpr hq_lt.le
      simpa using mul_le_mul_of_nonneg_right h1 (pow_nonneg hq_pos.le _)
    · have heq : q⁻¹ * q ^ (2 * k.natAbs + 1) = q ^ (2 * k.natAbs) := by
        rw [pow_succ]
        field_simp [hq_pos.ne']
      exact heq.ge
  have hfin : ∀ d : ℕ, Summable (fun m : Fin d → ℤ ↦ ∏ j : Fin d, Real.exp (-δ * |(m j : ℝ)|)) := by
    intro d
    induction d with
    | zero =>
        exact (hasSum_fintype _).summable
    | succ d ih =>
        let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
          { toFun := fun p ↦ Fin.cons p.1 p.2
            invFun := fun m ↦ (m 0, Fin.tail m)
            left_inv := fun p ↦ by ext <;> simp
            right_inv := fun m ↦ Fin.cons_self_tail m }
        rw [← e.summable_iff]
        have hprod : ((fun m : Fin (d + 1) → ℤ ↦
            ∏ j : Fin (d + 1), Real.exp (-δ * |(m j : ℝ)|)) ∘ e) =
            fun p : ℤ × (Fin d → ℤ) ↦
              Real.exp (-δ * |(p.1 : ℝ)|) * ∏ j : Fin d, Real.exp (-δ * |(p.2 j : ℝ)|) := by
          ext p
          simp [e, Fin.prod_univ_succ]
        rw [hprod]
        exact Summable.mul_of_nonneg h1D ih (fun _ ↦ (Real.exp_pos _).le)
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  let e_ι : (ι →₀ ℤ) ≃ (Fin (Fintype.card ι) → ℤ) :=
    Finsupp.equivFunOnFinite.trans (Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl ℤ))
  rw [← e_ι.symm.summable_iff]
  refine (hfin (Fintype.card ι)).congr fun m ↦ ?_
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  symm
  exact (Fintype.equivFin ι).sum_comp fun j ↦ -δ * |(m j : ℝ)|

/-- Every connected component `connectedComponentIn (Complex.amoeba (torusZeroLocus {f}))ᶜ x₀`
is contained in `laurentLogConvDomain (f.amoebaComplCoeff x₀)`. -/
theorem connectedComponentIn_subset_laurentLogConvDomain (f : AddMonoidAlgebra ℂ (ι →₀ ℤ))
    (x₀ : ι → ℝ) :
    connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀ ⊆
      laurentLogConvDomain (f.amoebaComplCoeff x₀) := by
  classical
  let Ω : Set (ι → ℝ) := (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ
  let U : Set (ι → ℝ) := connectedComponentIn Ω x₀
  have hU_open : IsOpen U := (isOpen_compl_amoeba_torusZeroLocus ({f} : Set _)).connectedComponentIn
  refine interior_maximal (fun x hx ↦ ?_) hU_open
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  let corner : (ι → Bool) → (ι → ℝ) := fun σ i ↦ x i + if σ i then δ else -δ
  have hcorner_mem : ∀ σ : ι → Bool, corner σ ∈ U := by
    intro σ
    apply hball
    rw [ball_pi x hr]
    intro i _
    rw [mem_ball, Real.dist_eq]
    dsimp only [corner]
    split_ifs
    · simp only [add_sub_cancel_left, abs_of_pos hδ]; exact half_lt_self hr
    · simp only [add_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact half_lt_self hr
  have hcorner_bound : ∀ σ : ι → Bool, ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ ∈ polyCube ι, ‖(f.laurentEval (Complex.polyTorus (corner σ) θ))⁻¹‖ ≤ M := by
    intro σ
    have hΩ : corner σ ∈ Ω := connectedComponentIn_subset Ω x₀ (hcorner_mem σ)
    have hcont :
        Continuous (fun θ : ι → ℝ ↦ (f.laurentEval (Complex.polyTorus (corner σ) θ))⁻¹) := by
      have hpoly : Continuous (Complex.polyTorus (corner σ)) := by
        refine continuous_pi fun i ↦ ?_
        simp only [Complex.polyTorus_apply]
        fun_prop
      exact (f.continuousOn_laurentEval.comp_continuous hpoly
        (Complex.polyTorus_mem_algebraicTorus (corner σ))).inv₀ (laurentEval_polyTorus_ne_zero hΩ)
    obtain ⟨M, hM⟩ := isCompact_polyCube.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun θ hθ ↦ (hM θ hθ).trans (le_max_left _ _)⟩
  choose M hM_nonneg hM using hcorner_bound
  let M_tot : ℝ := ∑ σ : ι → Bool, M σ
  rw [mem_laurentLogConvSet_iff]
  refine Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun α ↦ ?_) ((summable_exp_neg_l1 (ι := ι) hδ).mul_left M_tot)
  let σ_α : ι → Bool := fun i ↦ decide (0 ≤ α i)
  have hcoeff_eq : f.amoebaComplCoeff x₀ α = f.amoebaComplCoeff (corner σ_α) α :=
    (amoebaComplCoeff_eq_of_mem_connectedComponentIn (hcorner_mem σ_α) α).symm
  have hpair : expPairing α (corner σ_α) = expPairing α x + δ * ∑ i : ι, |(α i : ℝ)| := by
    rw [expPairing_eq_fintype_sum, expPairing_eq_fintype_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [corner, σ_α]
    by_cases hαi : 0 ≤ α i
    · have hcast : 0 ≤ (α i : ℝ) := by exact_mod_cast hαi
      simp only [decide_eq_true hαi, ↓reduceIte, abs_of_nonneg hcast]
      ring
    · have hlt : α i < 0 := not_le.mp hαi
      have hcast : (α i : ℝ) ≤ 0 := by exact_mod_cast hlt.le
      simp only [decide_eq_false hαi, Bool.false_eq_true, ↓reduceIte, abs_of_nonpos hcast]
      ring
  have hcauchy : ‖f.amoebaComplCoeff (corner σ_α) α‖ * Real.exp (expPairing α (corner σ_α)) ≤
      M σ_α :=
    norm_amoebaComplCoeff_mul_exp_le α (hM σ_α)
  have hle_tot : M σ_α ≤ M_tot :=
    Finset.single_le_sum (fun τ _ ↦ hM_nonneg τ) (Finset.mem_univ σ_α)
  rw [hcoeff_eq]
  rw [hpair, Real.exp_add, ← mul_assoc] at hcauchy
  have hmul := mul_le_mul_of_nonneg_right (hcauchy.trans hle_tot)
    (Real.exp_pos (-δ * ∑ i : ι, |(α i : ℝ)|)).le
  calc
    ‖f.amoebaComplCoeff (corner σ_α) α‖ * Real.exp (expPairing α x)
        = ‖f.amoebaComplCoeff (corner σ_α) α‖ * Real.exp (expPairing α x) *
            Real.exp (δ * ∑ i : ι, |(α i : ℝ)|) *
            Real.exp (-δ * ∑ i : ι, |(α i : ℝ)|) := by
          rw [mul_assoc (_ * _), ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ M_tot * Real.exp (-δ * ∑ i : ι, |(α i : ℝ)|) := hmul

/-- On `laurentLogConvSet (f.amoebaComplCoeff x₀)` (when
`x₀ ∈ (Complex.amoeba (torusZeroLocus {f}))ᶜ`), `f` and `f.amoebaComplCoeff x₀` multiply to `1`
everywhere on `Complex.algebraicTorus ι`. -/
theorem laurentEval_mul_laurentSeriesEval_amoebaComplCoeff {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ)
    {z : ι → ℂ} (hz : z ∈ Complex.algebraicTorus ι)
    (hlog : Complex.torusLog z ∈ laurentLogConvSet (f.amoebaComplCoeff x₀)) :
    f.laurentEval z * laurentSeriesEval (f.amoebaComplCoeff x₀) z = 1 :=
  laurentEval_mul_laurentSeriesEval_of_formal_inv
    (sum_mul_amoebaComplCoeff_zero hx₀)
    (fun _ hα ↦ sum_mul_amoebaComplCoeff_of_ne_zero hx₀ hα) hz hlog

/-- On `laurentLogConvSet (f.amoebaComplCoeff x₀)` (when
`x₀ ∈ (Complex.amoeba (torusZeroLocus {f}))ᶜ`), `laurentSeriesEval (f.amoebaComplCoeff x₀) z`
equals `(f.laurentEval z)⁻¹`. -/
theorem laurentSeriesEval_amoebaComplCoeff_eq_inv {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ)
    {z : ι → ℂ} (hz : z ∈ Complex.algebraicTorus ι)
    (hlog : Complex.torusLog z ∈ laurentLogConvSet (f.amoebaComplCoeff x₀)) :
    laurentSeriesEval (f.amoebaComplCoeff x₀) z = (f.laurentEval z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (laurentEval_mul_laurentSeriesEval_amoebaComplCoeff hx₀ hz hlog)

/-- Whenever `x₀ ∈ (Complex.amoeba (torusZeroLocus {f}))ᶜ`, the entire convergence set
`laurentLogConvSet (f.amoebaComplCoeff x₀)` is disjoint from the amoeba. -/
theorem laurentLogConvSet_amoebaComplCoeff_subset_compl {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) :
    laurentLogConvSet (f.amoebaComplCoeff x₀) ⊆
      (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ := by
  intro x hx hamoeba
  rcases Complex.mem_amoeba_iff.mp hamoeba with ⟨z, hz0, hzT, rfl⟩
  have hmul := laurentEval_mul_laurentSeriesEval_amoebaComplCoeff hx₀ hzT hx
  have hzero : f.laurentEval z = 0 := (mem_torusZeroLocus_iff.mp hz0).2 f (mem_singleton f)
  rw [hzero, zero_mul] at hmul
  exact zero_ne_one hmul

/-- **GKZ Chapter 6, Proposition 1.5 (Domain Identification)**: for every
`x₀ ∈ (Complex.amoeba (torusZeroLocus {f}))ᶜ`, the connected component of `x₀` in the amoeba
complement equals `laurentLogConvDomain (f.amoebaComplCoeff x₀)`. -/
theorem connectedComponentIn_eq_laurentLogConvDomain {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) :
    connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀ =
      laurentLogConvDomain (f.amoebaComplCoeff x₀) := by
  refine Subset.antisymm (connectedComponentIn_subset_laurentLogConvDomain f x₀) ?_
  have hx₀_dom : x₀ ∈ laurentLogConvDomain (f.amoebaComplCoeff x₀) :=
    connectedComponentIn_subset_laurentLogConvDomain f x₀ (mem_connectedComponentIn hx₀)
  exact
    (convex_laurentLogConvDomain (f.amoebaComplCoeff x₀)).isPreconnected.subset_connectedComponentIn
      hx₀_dom (interior_subset.trans (laurentLogConvSet_amoebaComplCoeff_subset_compl hx₀))

/-- For `x₀ ∈ (Complex.amoeba (torusZeroLocus {f}))ᶜ`, `laurentLogConvSet (f.amoebaComplCoeff x₀)`
is already open and coincides with the connected component of `x₀`. -/
theorem connectedComponentIn_eq_laurentLogConvSet {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) :
    connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀ =
      laurentLogConvSet (f.amoebaComplCoeff x₀) := by
  refine Subset.antisymm
    ((connectedComponentIn_subset_laurentLogConvDomain f x₀).trans interior_subset) ?_
  have hx₀_set : x₀ ∈ laurentLogConvSet (f.amoebaComplCoeff x₀) :=
    interior_subset (connectedComponentIn_subset_laurentLogConvDomain f x₀
      (mem_connectedComponentIn hx₀))
  exact
    (convex_laurentLogConvSet (f.amoebaComplCoeff x₀)).isPreconnected.subset_connectedComponentIn
      hx₀_set (laurentLogConvSet_amoebaComplCoeff_subset_compl hx₀)

end PolycircleAndGKZProp15

section ConvexConnectedComponent

/-- **GKZ Chapter 6, Proposition 1.5 (Convexity of Amoeba Complement Components)**: when `ι` is
finite, every connected component of `(Complex.amoeba (torusZeroLocus {f}))ᶜ` is convex in
`ι → ℝ`. -/
theorem convex_connectedComponentIn_compl_amoeba_torusZeroLocus {ι : Type*} [Finite ι]
    (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (x₀ : ι → ℝ) :
    Convex ℝ (connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀) := by
  cases nonempty_fintype ι
  by_cases hx₀ : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ
  · rw [connectedComponentIn_eq_laurentLogConvDomain hx₀]
    exact convex_laurentLogConvDomain (f.amoebaComplCoeff x₀)
  · rw [connectedComponentIn_eq_empty hx₀]
    exact convex_empty

end ConvexConnectedComponent

end AddMonoidAlgebra
