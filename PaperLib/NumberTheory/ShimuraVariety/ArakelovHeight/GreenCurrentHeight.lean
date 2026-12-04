/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible Arakelov Green Functions and Logarithmic-Singularity Green Currents

Textbook archimedean theory of admissible Arakelov Green functions, logarithmic-singularity Green
currents, Gillet–Soulé star-product height pairings, pullback functoriality under finite branched
covers, and compatibility with exponential-integral Kudla Green kernels, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Metricized divisors** (`divisorDegreeHom`, `DisjointSupport`) on `X →₀ ℤ`.
2. **Arakelov Green kernels** (`ArakelovGreenKernel X`): symmetric kernels
   `g_K(x, y) = -2 c log d(x, y) + r(x, y)` (`c > 0`, `r` symmetric and continuous), diagonal
   divergence `g_K(x, y) → +∞`, regularized diagonal/divisor asymptotics, and bilinear symmetric
   divisor pairing `divPairing`.
3. **Green currents and star-product pairing** (`GreenCurrent K μ`, `IsAdmissibleKernel`,
   `starPairing`): admissible expansion, commutativity, bilinearity, and harmonic-shift invariance
   up to `c · deg(D₂)` (exact when `deg(D₂) = 0`).
4. **Pullback functoriality** (`FiniteBranchedCover Y X`): pushforward `f_*`, pullback `f^*`,
   `deg(f^* D) = d · deg(D)`, `f_*(f^* D) = d · D`, Green-function pullback, projection formula,
   and degree-`d` scaling on divisor and canonical star-product pairings.
5. **Kudla exponential-integral kernels** (`kudlaExpIntegral`, `kudlaArakelovGreenKernel`):
   positivity, decay `≤ e^{-u}/u`, derivative `-e^{-u}/u`, strict antitonicity, exact logarithmic
   split `ξ(u) = -log u + C + R(u)` (`0 ≤ R(u) ≤ u`), and `ArakelovGreenKernel` realization.
6. **Closed `0`-binder realizations and counterexamples**: Hyperbolic `SL(2, ℝ)`-invariant kernel
   on `ℍ`, Kudla kernel on `ℝ`, admissible `4`-th roots of unity space, degree-`2` squaring cover
   on `Circle`; plus sharp counterexamples for diagonal divergence, non-admissible failure of
   commutativity, and non-degree-zero failure of harmonic-shift invariance.

## References

* S. Yu. Arakelov, *Intersection theory of divisors on an arithmetic surface*, Izv. Akad. Nauk SSSR
  Ser. Mat. **38** (1974), 1179–1192.
* G. Faltings, *Calculus on arithmetic surfaces*, Ann. of Math. **119** (1984), 387–424.
* H. Gillet and C. Soulé, *Arithmetic intersection theory*, Publ. Math. IHÉS **72** (1990), 93–174.
* S. Lang, *Introduction to Arakelov Theory*, Springer-Verlag, New York (1988).
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
-/

public noncomputable section

open Filter Finset MeasureTheory Metric Set Topology UpperHalfPlane
open scoped BigOperators MatrixGroups Real

namespace PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight

/-! ### 1. Metricized Divisors, Degree, and Disjoint Support -/

section Divisors

variable {X : Type*}

/-- The divisor degree homomorphism `D ↦ ∑_p D(p)` on formal integer divisors `X →₀ ℤ`. -/
@[expose] def divisorDegreeHom (X : Type*) : (X →₀ ℤ) →+ ℤ where
  toFun D := D.sum fun _ n => n
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- Total integer degree `∑_p D(p)` of a formal divisor `D : X →₀ ℤ`. -/
@[expose] def divisorDegree (D : X →₀ ℤ) : ℤ := divisorDegreeHom X D
@[simp] theorem divisorDegreeHom_apply (D : X →₀ ℤ) : divisorDegreeHom X D = divisorDegree D := rfl
@[simp] theorem divisorDegree_zero : divisorDegree (0 : X →₀ ℤ) = 0 := map_zero _
@[simp] theorem divisorDegree_single (p : X) (n : ℤ) : divisorDegree (Finsupp.single p n) = n := by
  simp [divisorDegree, divisorDegreeHom]
@[simp] theorem divisorDegree_add (D₁ D₂ : X →₀ ℤ) :
    divisorDegree (D₁ + D₂) = divisorDegree D₁ + divisorDegree D₂ := map_add _ D₁ D₂
@[simp] theorem divisorDegree_neg (D : X →₀ ℤ) : divisorDegree (-D) = -divisorDegree D :=
  map_neg (divisorDegreeHom X) D
@[simp] theorem divisorDegree_sub (D₁ D₂ : X →₀ ℤ) :
    divisorDegree (D₁ - D₂) = divisorDegree D₁ - divisorDegree D₂ := map_sub _ D₁ D₂
@[simp] theorem divisorDegree_zsmul (k : ℤ) (D : X →₀ ℤ) :
    divisorDegree (k • D) = k * divisorDegree D := by
  simpa [zsmul_eq_mul] using map_zsmul (divisorDegreeHom X) k D

/-- Two formal divisors have disjoint support when no point occurs in both supports. -/
@[expose] def DisjointSupport (D₁ D₂ : X →₀ ℤ) : Prop := Disjoint D₁.support D₂.support
theorem DisjointSupport.symm {D₁ D₂ : X →₀ ℤ} (h : DisjointSupport D₁ D₂) :
    DisjointSupport D₂ D₁ := Disjoint.symm h
theorem disjointSupport_single_single {p q : X} {m n : ℤ} (hpq : p ≠ q) :
    DisjointSupport (Finsupp.single p m) (Finsupp.single q n) := by
  rw [DisjointSupport, Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hpq ((Finset.mem_singleton.mp (Finsupp.support_single_subset hx₁)).symm.trans
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hx₂)))
theorem DisjointSupport.add_left {D₁ D₂ E : X →₀ ℤ}
    (h₁ : DisjointSupport D₁ E) (h₂ : DisjointSupport D₂ E) : DisjointSupport (D₁ + D₂) E := by
  rw [DisjointSupport, Finset.disjoint_left]
  intro x hx hE
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx
  have h1 : D₁ x = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp h₁ hE)
  have h2 : D₂ x = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp h₂ hE)
  exact hx (by simp [h1, h2])
theorem DisjointSupport.zsmul_left {D₁ D₂ : X →₀ ℤ} (k : ℤ) (h : DisjointSupport D₁ D₂) :
    DisjointSupport (k • D₁) D₂ := Disjoint.mono_left Finsupp.support_smul h

end Divisors

/-! ### 2. Arakelov Green Kernels and Logarithmic Diagonal Singularity -/

section GreenKernels

/-- A symmetric Arakelov Green kernel on `(X, d)` with logarithmic diagonal singularity
`g(x, y) = -2 c log d(x, y) + r(x, y)` (`c > 0`, `r` symmetric and continuous on `X × X`). -/
structure ArakelovGreenKernel (X : Type*) [MetricSpace X] where
  /-- Positive logarithmic singularity coefficient `c` (typically `c = 1`). -/
  singCoeff : ℝ
  /-- Strict positivity of `c`. -/
  singCoeff_pos : 0 < singCoeff
  /-- Continuous symmetric regular part `r(x, y)`. -/
  reg : X → X → ℝ
  /-- Symmetry `r(x, y) = r(y, x)`. -/
  reg_symm : ∀ x y, reg x y = reg y x
  /-- Joint continuity of `r` on `X × X`. -/
  reg_continuous : Continuous (Function.uncurry reg)

namespace ArakelovGreenKernel

variable {X : Type*} [MetricSpace X] (K : ArakelovGreenKernel X)

/-- Evaluation `g_K(x, y) = -2 c log d(x, y) + r(x, y)` for `x ≠ y` (`0` on the diagonal). -/
@[expose] def eval (x y : X) : ℝ := by
  classical
  exact if x = y then 0 else -2 * K.singCoeff * Real.log (dist x y) + K.reg x y
@[simp] theorem eval_self (x : X) : K.eval x x = 0 := by simp [eval]
theorem eval_of_ne {x y : X} (h : x ≠ y) :
    K.eval x y = -2 * K.singCoeff * Real.log (dist x y) + K.reg x y := by simp [eval, h]

/-- Symmetry of the Arakelov Green kernel: `g_K(x, y) = g_K(y, x)`. -/
theorem eval_symm (x y : X) : K.eval x y = K.eval y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [K.eval_of_ne h, K.eval_of_ne (Ne.symm h), dist_comm, K.reg_symm]

/-- Continuity of `y ↦ g_K(x, y)` away from the diagonal point `x`. -/
theorem continuousAt_eval_of_ne {x y : X} (h : x ≠ y) : ContinuousAt (K.eval x) y := by
  have hlog : ContinuousAt (fun z => Real.log (dist x z)) y :=
    (Real.continuousAt_log (dist_ne_zero.mpr h)).comp
      ((continuous_const.dist continuous_id : Continuous fun z => dist x z).continuousAt)
  have hmul : ContinuousAt (fun z => -2 * K.singCoeff * Real.log (dist x z)) y :=
    continuousAt_const.mul hlog
  have hreg : ContinuousAt (fun z => K.reg x z) y :=
    (K.reg_continuous.comp
      (continuous_const.prodMk continuous_id : Continuous fun z => (x, z))).continuousAt
  refine (hmul.add hreg).congr ?_
  filter_upwards [isOpen_ne.mem_nhds (Ne.symm h)] with z hz
  exact (K.eval_of_ne (Ne.symm hz)).symm

/-- Regularized diagonal limit: `g_K(x, y) + 2 c log d(x, y) → r(x, x)` as `y → x`, `y ≠ x`. -/
theorem tendsto_eval_add_two_mul_singCoeff_log_dist (x : X) :
    Tendsto (fun y => K.eval x y + 2 * K.singCoeff * Real.log (dist x y))
      (𝓝[≠] x) (𝓝 (K.reg x x)) := by
  have hreg : Tendsto (fun y => K.reg x y) (𝓝[≠] x) (𝓝 (K.reg x x)) :=
    ((K.reg_continuous.comp (continuous_const.prodMk continuous_id :
      Continuous fun y => (x, y))).tendsto x).mono_left nhdsWithin_le_nhds
  refine hreg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [K.eval_of_ne (Ne.symm hy)]; ring

/-- Logarithmic diagonal singularity divergence: `g_K(x, y) → +∞` as `y → x`, `y ≠ x`. -/
theorem tendsto_eval_atTop (x : X) : Tendsto (K.eval x) (𝓝[≠] x) atTop := by
  have hdist0 : Tendsto (fun y => dist x y) (𝓝[≠] x) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with y hy; exact dist_pos.mpr (Ne.symm hy)⟩
    have h0 : Tendsto (fun y => dist x y) (𝓝 x) (𝓝 (dist x x)) :=
      (continuous_const.dist continuous_id : Continuous fun y => dist x y).tendsto x
    rw [dist_self] at h0; exact h0.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun y => (-2 * K.singCoeff) * Real.log (dist x y)) (𝓝[≠] x) atTop :=
    Tendsto.const_mul_atBot_of_neg (by linarith [K.singCoeff_pos])
      (Real.tendsto_log_nhdsGT_zero.comp hdist0)
  have hreg : Tendsto (fun y => K.reg x y) (𝓝[≠] x) (𝓝 (K.reg x x)) :=
    ((K.reg_continuous.comp (continuous_const.prodMk continuous_id :
      Continuous fun y => (x, y))).tendsto x).mono_left nhdsWithin_le_nhds
  refine (hneg.atTop_add hreg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (K.eval_of_ne (Ne.symm hy)).symm

/-- Canonical Green function homomorphism `D ↦ g_K(D; x)` at a point `x`. -/
@[expose] def greenFunctionHom (x : X) : (X →₀ ℤ) →+ ℝ where
  toFun D := D.sum fun p n => (n : ℝ) * K.eval x p
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by push_cast; ring)

/-- Canonical Green function `g_K(D; x) = ∑_p D(p) g_K(x, p)`. -/
@[expose] def greenFunction (D : X →₀ ℤ) (x : X) : ℝ := K.greenFunctionHom x D
@[simp] theorem greenFunction_zero (x : X) : K.greenFunction 0 x = 0 := map_zero _
@[simp] theorem greenFunction_single (p : X) (n : ℤ) (x : X) :
    K.greenFunction (Finsupp.single p n) x = (n : ℝ) * K.eval x p := by
  simp [greenFunction, greenFunctionHom]
@[simp] theorem greenFunction_add (D₁ D₂ : X →₀ ℤ) (x : X) :
    K.greenFunction (D₁ + D₂) x = K.greenFunction D₁ x + K.greenFunction D₂ x := map_add _ D₁ D₂
@[simp] theorem greenFunction_neg (D : X →₀ ℤ) (x : X) :
    K.greenFunction (-D) x = -K.greenFunction D x := map_neg (K.greenFunctionHom x) D
@[simp] theorem greenFunction_sub (D₁ D₂ : X →₀ ℤ) (x : X) :
    K.greenFunction (D₁ - D₂) x = K.greenFunction D₁ x - K.greenFunction D₂ x := map_sub _ D₁ D₂
@[simp] theorem greenFunction_zsmul (k : ℤ) (D : X →₀ ℤ) (x : X) :
    K.greenFunction (k • D) x = (k : ℝ) * K.greenFunction D x := by
  have h := map_zsmul (K.greenFunctionHom x) k D
  change K.greenFunction (k • D) x = k • K.greenFunction D x at h
  rw [h, zsmul_eq_mul]

/-- Continuity of `g_K(D; ·)` away from `supp(D)`. -/
theorem continuousAt_greenFunction_of_notMem {D : X →₀ ℤ} {x : X} (hx : x ∉ D.support) :
    ContinuousAt (K.greenFunction D) x := by
  have hfn : K.greenFunction D = fun z => ∑ p ∈ D.support, (D p : ℝ) * K.eval p z := by
    funext z
    simp only [greenFunction, greenFunctionHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum]
    exact Finset.sum_congr rfl fun p _ => by rw [K.eval_symm z p]
  rw [hfn]
  have hsum : ∀ s : Finset X, (∀ p ∈ s, x ≠ p) →
      ContinuousAt (fun z => ∑ p ∈ s, (D p : ℝ) * K.eval p z) x := fun s hs => by
    induction s using Finset.cons_induction with
    | empty => simpa using continuousAt_const
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      exact (continuousAt_const.mul (K.continuousAt_eval_of_ne
        (Ne.symm (hs a (Finset.mem_cons_self a s))))).add
        (ih fun p hp => hs p (Finset.mem_cons_of_mem hp))
  exact hsum D.support fun p hp h => hx (h ▸ hp)

/-- Exact logarithmic singularity asymptotics of `g_K(D; x)` at any point `p`:
`g_K(D; x) + 2 c D(p) log d(x, p) → g_K(D.erase p; p) + D(p) r(p, p)` as `x → p`, `x ≠ p`. -/
theorem tendsto_greenFunction_add_log_dist (D : X →₀ ℤ) (p : X) :
    Tendsto (fun x => K.greenFunction D x + 2 * K.singCoeff * (D p : ℝ) * Real.log (dist x p))
      (𝓝[≠] p) (𝓝 (K.greenFunction (D.erase p) p + (D p : ℝ) * K.reg p p)) := by
  have hcont_er : Tendsto (K.greenFunction (D.erase p)) (𝓝[≠] p)
      (𝓝 (K.greenFunction (D.erase p) p)) :=
    (K.continuousAt_greenFunction_of_notMem (by simp)).tendsto.mono_left nhdsWithin_le_nhds
  refine (hcont_er.add ((K.tendsto_eval_add_two_mul_singCoeff_log_dist p).const_mul _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  have heq : K.greenFunction D x = K.greenFunction (D.erase p) x + (D p : ℝ) * K.eval p x := by
    conv_lhs => rw [← Finsupp.erase_add_single p D]
    rw [K.greenFunction_add, K.greenFunction_single, K.eval_symm x p]
  rw [heq, dist_comm x p]; ring

/-- Archimedean Green divisor pairing as a biadditive homomorphism `(X →₀ ℤ) →+ (X →₀ ℤ) →+ ℝ`. -/
@[expose] def divPairingBilin : (X →₀ ℤ) →+ (X →₀ ℤ) →+ ℝ where
  toFun D₁ :=
    { toFun := fun D₂ => D₂.sum fun q m => (m : ℝ) * K.greenFunction D₁ q
      map_zero' := by simp
      map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ a b => by push_cast; ring) }
  map_zero' := by ext D₂; simp
  map_add' D₁ D₂ := by
    ext E; simp only [greenFunction_add, mul_add, Finsupp.sum]; exact Finset.sum_add_distrib

/-- Archimedean Green divisor pairing `g_K(D₁, D₂) = ∑_q D₂(q) g_K(D₁; q)`. -/
@[expose] def divPairing (D₁ D₂ : X →₀ ℤ) : ℝ := K.divPairingBilin D₁ D₂
@[simp] theorem divPairing_zero_left (D : X →₀ ℤ) : K.divPairing 0 D = 0 := by simp [divPairing]
@[simp] theorem divPairing_zero_right (D : X →₀ ℤ) : K.divPairing D 0 = 0 := map_zero _
@[simp] theorem divPairing_single_single (p q : X) (m n : ℤ) :
    K.divPairing (Finsupp.single p m) (Finsupp.single q n) = (m : ℝ) * (n : ℝ) * K.eval p q := by
  simp only [divPairing, divPairingBilin, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Finsupp.sum_single_index, greenFunction_single, Int.cast_zero, zero_mul, K.eval_symm q p]
  ring
@[simp] theorem divPairing_add_left (D₁ D₂ E : X →₀ ℤ) :
    K.divPairing (D₁ + D₂) E = K.divPairing D₁ E + K.divPairing D₂ E := by simp [divPairing]
@[simp] theorem divPairing_add_right (D E₁ E₂ : X →₀ ℤ) :
    K.divPairing D (E₁ + E₂) = K.divPairing D E₁ + K.divPairing D E₂ := map_add _ E₁ E₂
@[simp] theorem divPairing_zsmul_left (k : ℤ) (D E : X →₀ ℤ) :
    K.divPairing (k • D) E = (k : ℝ) * K.divPairing D E := by simp [divPairing, zsmul_eq_mul]
@[simp] theorem divPairing_zsmul_right (k : ℤ) (D E : X →₀ ℤ) :
    K.divPairing D (k • E) = (k : ℝ) * K.divPairing D E := by simp [divPairing, zsmul_eq_mul]

/-- Commutativity of the archimedean Green divisor pairing: `g_K(D₁, D₂) = g_K(D₂, D₁)`. -/
theorem divPairing_comm (D₁ D₂ : X →₀ ℤ) : K.divPairing D₁ D₂ = K.divPairing D₂ D₁ := by
  simp only [divPairing, divPairingBilin, greenFunction, greenFunctionHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [K.eval_symm q p]; ring
private theorem greenFunction_eq_sum_symm (D : X →₀ ℤ) :
    K.greenFunction D = fun x => ∑ p ∈ D.support, (D p : ℝ) * K.eval p x := by
  funext x
  simp only [greenFunction, greenFunctionHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum]
  exact Finset.sum_congr rfl fun p _ => by rw [K.eval_symm x p]

end ArakelovGreenKernel

end GreenKernels

/-! ### 3. Green Currents, Admissible Measures, Star-Product Pairing, and Harmonic Invariance -/

section GreenCurrents

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Arakelov admissibility of `K` with respect to `μ`: `g_K(x, ·)` is `μ`-integrable with zero
`μ`-average for every `x ∈ X`. -/
@[expose] def IsAdmissibleKernel (K : ArakelovGreenKernel X) (μ : Measure X) : Prop :=
  (∀ x, Integrable (K.eval x) μ) ∧ (∀ x, ∫ y, K.eval x y ∂μ = 0)
theorem IsAdmissibleKernel.integrable_greenFunction {K : ArakelovGreenKernel X} {μ : Measure X}
    (hK : IsAdmissibleKernel K μ) (D : X →₀ ℤ) : Integrable (K.greenFunction D) μ := by
  rw [K.greenFunction_eq_sum_symm]
  exact integrable_finsetSum D.support fun p _ => (hK.1 p).const_mul (D p : ℝ)
theorem IsAdmissibleKernel.integral_greenFunction_eq_zero {K : ArakelovGreenKernel X}
    {μ : Measure X} (hK : IsAdmissibleKernel K μ) (D : X →₀ ℤ) :
    ∫ x, K.greenFunction D x ∂μ = 0 := by
  rw [K.greenFunction_eq_sum_symm, integral_finsetSum D.support fun p _ => (hK.1 p).const_mul _]
  exact Finset.sum_eq_zero fun p _ => by rw [integral_const_mul, hK.2 p, mul_zero]

/-- A logarithmic-singularity Green current `(D, g_D)` relative to `(K, μ)`, represented by a
divisor `D`, continuous integrable potential `u` (`g_D = g_K(D) + u`), and mean-zero curvature
density `ρ` satisfying Green's identity `∫ g_K(x, y) ρ(y) dμ(y) = ∫ u dμ - u(x)`. -/
@[ext]
structure GreenCurrent (K : ArakelovGreenKernel X) (μ : Measure X) where
  /-- Underlying formal divisor `D`. -/
  divisor : X →₀ ℤ
  /-- Continuous smooth potential `u = g_D - g_K(D)`. -/
  potential : X → ℝ
  /-- Mean-zero curvature density `ρ` (`dd^c u = ρ μ`). -/
  curvDensity : X → ℝ
  /-- Continuity of `u`. -/
  potential_continuous : Continuous potential
  /-- `μ`-integrability of `u`. -/
  potential_integrable : Integrable potential μ
  /-- `μ`-integrability of `ρ`. -/
  curvDensity_integrable : Integrable curvDensity μ
  /-- Vanishing total curvature integral `∫ ρ dμ = 0`. -/
  curvDensity_integral_zero : ∫ x, curvDensity x ∂μ = 0
  /-- Green's identity `∫ g_K(x, y) ρ(y) dμ(y) = ∫ u dμ - u(x)`. -/
  green_identity : ∀ x, ∫ y, K.eval x y * curvDensity y ∂μ = (∫ y, potential y ∂μ) - potential x
  /-- `μ`-integrability of `y ↦ g_K(x, y) ρ(y)` for every `x`. -/
  green_mul_curv_integrable : ∀ x, Integrable (fun y => K.eval x y * curvDensity y) μ

namespace GreenCurrent

variable {K : ArakelovGreenKernel X} {μ : Measure X}

/-- Pointwise evaluation `g_D(x) = g_K(D; x) + u(x)`. -/
@[expose] def eval (P : GreenCurrent K μ) (x : X) : ℝ := K.greenFunction P.divisor x + P.potential x

/-- Evaluation of a Green current against a divisor `E`: `g_D(E) = ∑_q E(q) g_D(q)`. -/
@[expose] def evalDiv (P : GreenCurrent K μ) (E : X →₀ ℤ) : ℝ := E.sum fun q m => (m : ℝ) * P.eval q
theorem evalDiv_eq_divPairing_add_potential (P : GreenCurrent K μ) (E : X →₀ ℤ) :
    P.evalDiv E = K.divPairing P.divisor E + E.sum fun q m => (m : ℝ) * P.potential q := by
  simp only [evalDiv, eval, ArakelovGreenKernel.divPairing, ArakelovGreenKernel.divPairingBilin,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_add, Finsupp.sum]
  exact Finset.sum_add_distrib

/-- Exact logarithmic singularity asymptotics of `g_D(x)` at `p`. -/
theorem tendsto_eval_add_log_dist (P : GreenCurrent K μ) (p : X) :
    Tendsto (fun x => P.eval x + 2 * K.singCoeff * (P.divisor p : ℝ) * Real.log (dist x p))
      (𝓝[≠] p) (𝓝 (K.greenFunction (P.divisor.erase p) p +
        (P.divisor p : ℝ) * K.reg p p + P.potential p)) := by
  have h2 : Tendsto P.potential (𝓝[≠] p) (𝓝 (P.potential p)) :=
    (P.potential_continuous.tendsto p).mono_left nhdsWithin_le_nhds
  refine ((K.tendsto_greenFunction_add_log_dist P.divisor p).add h2).congr fun x => by
    simp only [eval]; ring
instance : Zero (GreenCurrent K μ) :=
  ⟨{ divisor := 0, potential := 0, curvDensity := 0, potential_continuous := continuous_const,
     potential_integrable := integrable_zero _ _ _, curvDensity_integrable := integrable_zero _ _ _,
     curvDensity_integral_zero := integral_zero _ _, green_identity := fun _ => by simp,
     green_mul_curv_integrable := fun _ => by simp }⟩
instance : Add (GreenCurrent K μ) :=
  ⟨fun P₁ P₂ =>
    { divisor := P₁.divisor + P₂.divisor, potential := P₁.potential + P₂.potential,
      curvDensity := P₁.curvDensity + P₂.curvDensity,
      potential_continuous := P₁.potential_continuous.add P₂.potential_continuous,
      potential_integrable := P₁.potential_integrable.add P₂.potential_integrable,
      curvDensity_integrable := P₁.curvDensity_integrable.add P₂.curvDensity_integrable,
      curvDensity_integral_zero := by
        change ∫ x, P₁.curvDensity x + P₂.curvDensity x ∂μ = 0
        rw [integral_add P₁.curvDensity_integrable P₂.curvDensity_integrable,
          P₁.curvDensity_integral_zero, P₂.curvDensity_integral_zero, add_zero],
      green_identity := fun x => by
        change ∫ y, K.eval x y * (P₁.curvDensity y + P₂.curvDensity y) ∂μ =
          (∫ y, P₁.potential y + P₂.potential y ∂μ) - (P₁.potential x + P₂.potential x)
        simp_rw [mul_add]
        rw [integral_add (P₁.green_mul_curv_integrable x) (P₂.green_mul_curv_integrable x),
          integral_add P₁.potential_integrable P₂.potential_integrable,
          P₁.green_identity x, P₂.green_identity x]; ring,
      green_mul_curv_integrable := fun x => by
        have h : (fun y => K.eval x y * (P₁.curvDensity + P₂.curvDensity) y) =
            (fun y => K.eval x y * P₁.curvDensity y) + (fun y => K.eval x y * P₂.curvDensity y) :=
          by funext y; simp [mul_add]
        rw [h]; exact (P₁.green_mul_curv_integrable x).add (P₂.green_mul_curv_integrable x) }⟩
instance : Neg (GreenCurrent K μ) :=
  ⟨fun P =>
    { divisor := -P.divisor, potential := -P.potential, curvDensity := -P.curvDensity,
      potential_continuous := P.potential_continuous.neg,
      potential_integrable := P.potential_integrable.neg,
      curvDensity_integrable := P.curvDensity_integrable.neg,
      curvDensity_integral_zero := by
        change ∫ x, -P.curvDensity x ∂μ = 0
        rw [integral_neg, P.curvDensity_integral_zero, neg_zero],
      green_identity := fun x => by
        change ∫ y, K.eval x y * (-P.curvDensity y) ∂μ = (∫ y, -P.potential y ∂μ) - (-P.potential x)
        simp_rw [mul_neg]; rw [integral_neg, integral_neg, P.green_identity x]; ring,
      green_mul_curv_integrable := fun x => by
        have h : (fun y => K.eval x y * (-P.curvDensity) y) =
            -(fun y => K.eval x y * P.curvDensity y) := by funext y; simp
        rw [h]; exact (P.green_mul_curv_integrable x).neg }⟩
instance : Sub (GreenCurrent K μ) := ⟨fun P₁ P₂ => P₁ + -P₂⟩
@[simp] theorem zero_divisor : (0 : GreenCurrent K μ).divisor = 0 := rfl
@[simp] theorem zero_potential : (0 : GreenCurrent K μ).potential = 0 := rfl
@[simp] theorem zero_curvDensity : (0 : GreenCurrent K μ).curvDensity = 0 := rfl
@[simp] theorem add_divisor (P₁ P₂ : GreenCurrent K μ) :
    (P₁ + P₂).divisor = P₁.divisor + P₂.divisor := rfl
@[simp] theorem add_potential (P₁ P₂ : GreenCurrent K μ) :
    (P₁ + P₂).potential = P₁.potential + P₂.potential := rfl
@[simp] theorem add_curvDensity (P₁ P₂ : GreenCurrent K μ) :
    (P₁ + P₂).curvDensity = P₁.curvDensity + P₂.curvDensity := rfl
@[simp] theorem neg_divisor (P : GreenCurrent K μ) : (-P).divisor = -P.divisor := rfl
@[simp] theorem neg_potential (P : GreenCurrent K μ) : (-P).potential = -P.potential := rfl
@[simp] theorem neg_curvDensity (P : GreenCurrent K μ) : (-P).curvDensity = -P.curvDensity := rfl
@[simp] theorem sub_divisor (P₁ P₂ : GreenCurrent K μ) :
    (P₁ - P₂).divisor = P₁.divisor - P₂.divisor := (sub_eq_add_neg _ _).symm
@[simp] theorem sub_potential (P₁ P₂ : GreenCurrent K μ) :
    (P₁ - P₂).potential = P₁.potential - P₂.potential := (sub_eq_add_neg _ _).symm
@[simp] theorem sub_curvDensity (P₁ P₂ : GreenCurrent K μ) :
    (P₁ - P₂).curvDensity = P₁.curvDensity - P₂.curvDensity := (sub_eq_add_neg _ _).symm
instance : AddCommGroup (GreenCurrent K μ) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
@[simp] theorem eval_zero (x : X) : (0 : GreenCurrent K μ).eval x = 0 := by simp [eval]
@[simp] theorem eval_add (P₁ P₂ : GreenCurrent K μ) (x : X) :
    (P₁ + P₂).eval x = P₁.eval x + P₂.eval x := by
  simp only [eval, add_divisor, add_potential, Pi.add_apply, ArakelovGreenKernel.greenFunction_add]
  ring
@[simp] theorem eval_neg (P : GreenCurrent K μ) (x : X) : (-P).eval x = -P.eval x := by
  simp only [eval, neg_divisor, neg_potential, Pi.neg_apply, ArakelovGreenKernel.greenFunction_neg]
  ring
@[simp] theorem eval_sub (P₁ P₂ : GreenCurrent K μ) (x : X) :
    (P₁ - P₂).eval x = P₁.eval x - P₂.eval x := by
  change (P₁ + -P₂).eval x = _; rw [eval_add, eval_neg, sub_eq_add_neg]

/-- Canonical admissible Green current `(D, c, 0)` with divisor `D` and constant potential `c`. -/
@[expose] def canonicalCurrent (K : ArakelovGreenKernel X) (μ : Measure X) [IsProbabilityMeasure μ]
    (D : X →₀ ℤ) (c : ℝ) : GreenCurrent K μ where
  divisor := D; potential := fun _ => c; curvDensity := 0
  potential_continuous := continuous_const; potential_integrable := integrable_const c
  curvDensity_integrable := integrable_zero _ _ _; curvDensity_integral_zero := integral_zero _ _
  green_identity := fun _ => by simp [integral_const]
  green_mul_curv_integrable := fun _ => by simp

/-- Pure harmonic (constant-potential) Green current `(0, c, 0)`. -/
@[expose] def harmonicCurrent (K : ArakelovGreenKernel X) (μ : Measure X) [IsProbabilityMeasure μ]
    (c : ℝ) : GreenCurrent K μ := canonicalCurrent K μ 0 c
@[simp] theorem canonicalCurrent_divisor [IsProbabilityMeasure μ] (D : X →₀ ℤ) (c : ℝ) :
    (canonicalCurrent K μ D c).divisor = D := rfl
@[simp] theorem canonicalCurrent_potential [IsProbabilityMeasure μ] (D : X →₀ ℤ) (c : ℝ) (x : X) :
    (canonicalCurrent K μ D c).potential x = c := rfl
@[simp] theorem canonicalCurrent_curvDensity [IsProbabilityMeasure μ] (D : X →₀ ℤ) (c : ℝ) :
    (canonicalCurrent K μ D c).curvDensity = 0 := rfl
@[simp] theorem harmonicCurrent_divisor [IsProbabilityMeasure μ] (c : ℝ) :
    (harmonicCurrent K μ c).divisor = 0 := rfl
@[simp] theorem harmonicCurrent_potential [IsProbabilityMeasure μ] (c : ℝ) (x : X) :
    (harmonicCurrent K μ c).potential x = c := rfl
@[simp] theorem harmonicCurrent_curvDensity [IsProbabilityMeasure μ] (c : ℝ) :
    (harmonicCurrent K μ c).curvDensity = 0 := rfl

end GreenCurrent

/-- The Gillet–Soulé archimedean star-product height pairing:
`⟨P₁, P₂⟩_* = g_{D₁}(D₂) + ∫ g_{D₂}(x) (deg(D₁) + ρ₁(x)) dμ(x)`. -/
@[expose]
def starPairing (K : ArakelovGreenKernel X) (μ : Measure X) (P₁ P₂ : GreenCurrent K μ) : ℝ :=
  P₁.evalDiv P₂.divisor +
    ∫ x, P₂.eval x * ((divisorDegree P₁.divisor : ℝ) + P₁.curvDensity x) ∂μ
private theorem greenFunction_mul_curvDensity_eq_sum {K : ArakelovGreenKernel X} {μ : Measure X}
    (P₁ : GreenCurrent K μ) (D₂ : X →₀ ℤ) :
    (fun x => K.greenFunction D₂ x * P₁.curvDensity x) =
      fun x => ∑ q ∈ D₂.support, (D₂ q : ℝ) * (K.eval q x * P₁.curvDensity x) := by
  funext x
  rw [K.greenFunction_eq_sum_symm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => mul_assoc _ _ _

/-- Exact Green-identity evaluation of `∫ g_K(D₂; x) ρ₁(x) dμ(x)`. -/
theorem integral_greenFunction_mul_curvDensity {K : ArakelovGreenKernel X} {μ : Measure X}
    (P₁ : GreenCurrent K μ) (D₂ : X →₀ ℤ) :
    ∫ x, K.greenFunction D₂ x * P₁.curvDensity x ∂μ =
      (divisorDegree D₂ : ℝ) * (∫ y, P₁.potential y ∂μ) -
        D₂.sum fun q m => (m : ℝ) * P₁.potential q := by
  rw [greenFunction_mul_curvDensity_eq_sum,
    integral_finsetSum D₂.support fun q _ => (P₁.green_mul_curv_integrable q).const_mul _]
  simp only [integral_const_mul, P₁.green_identity, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  congr 1
  simp only [divisorDegree, divisorDegreeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Finsupp.sum, Int.cast_sum]

/-- Exact admissible expansion of the Gillet–Soulé star-product pairing. -/
theorem starPairing_eq_admissible {K : ArakelovGreenKernel X} {μ : Measure X}
    (hK : IsAdmissibleKernel K μ) (P₁ P₂ : GreenCurrent K μ)
    (h_u2_rho1 : Integrable (fun x => P₂.potential x * P₁.curvDensity x) μ) :
    starPairing K μ P₁ P₂ =
      K.divPairing P₁.divisor P₂.divisor +
        (divisorDegree P₁.divisor : ℝ) * (∫ x, P₂.potential x ∂μ) +
        (divisorDegree P₂.divisor : ℝ) * (∫ x, P₁.potential x ∂μ) +
        ∫ x, P₂.potential x * P₁.curvDensity x ∂μ := by
  unfold starPairing
  rw [P₁.evalDiv_eq_divPairing_add_potential P₂.divisor]
  have h1 := (hK.integrable_greenFunction P₂.divisor).mul_const (divisorDegree P₁.divisor : ℝ)
  have h2 : Integrable (fun x => K.greenFunction P₂.divisor x * P₁.curvDensity x) μ := by
    rw [greenFunction_mul_curvDensity_eq_sum]
    exact integrable_finsetSum _ fun q _ => (P₁.green_mul_curv_integrable q).const_mul _
  have h3 := P₂.potential_integrable.mul_const (divisorDegree P₁.divisor : ℝ)
  have h12 : Integrable (fun x => K.greenFunction P₂.divisor x * (divisorDegree P₁.divisor : ℝ) +
      K.greenFunction P₂.divisor x * P₁.curvDensity x) μ := h1.add h2
  have h34 : Integrable (fun x => P₂.potential x * (divisorDegree P₁.divisor : ℝ) +
      P₂.potential x * P₁.curvDensity x) μ := h3.add h_u2_rho1
  have hsplit : (fun x => P₂.eval x * ((divisorDegree P₁.divisor : ℝ) + P₁.curvDensity x)) =
      fun x => (K.greenFunction P₂.divisor x * (divisorDegree P₁.divisor : ℝ) +
        K.greenFunction P₂.divisor x * P₁.curvDensity x) +
        (P₂.potential x * (divisorDegree P₁.divisor : ℝ) + P₂.potential x * P₁.curvDensity x) := by
    funext x; simp only [GreenCurrent.eval]; ring
  rw [hsplit, integral_add h12 h34, integral_add h1 h2, integral_add h3 h_u2_rho1,
    integral_mul_const, integral_mul_const, hK.integral_greenFunction_eq_zero P₂.divisor,
    zero_mul, zero_add, integral_greenFunction_mul_curvDensity P₁ P₂.divisor]; ring

/-- Commutativity of `starPairing` under admissibility and curvature symmetry. -/
theorem starPairing_comm {K : ArakelovGreenKernel X} {μ : Measure X}
    (hK : IsAdmissibleKernel K μ) (P₁ P₂ : GreenCurrent K μ)
    (h12 : Integrable (fun x => P₂.potential x * P₁.curvDensity x) μ)
    (h21 : Integrable (fun x => P₁.potential x * P₂.curvDensity x) μ)
    (hcurv : ∫ x, P₂.potential x * P₁.curvDensity x ∂μ =
      ∫ x, P₁.potential x * P₂.curvDensity x ∂μ) :
    starPairing K μ P₁ P₂ = starPairing K μ P₂ P₁ := by
  rw [starPairing_eq_admissible hK P₁ P₂ h12, starPairing_eq_admissible hK P₂ P₁ h21,
    K.divPairing_comm P₁.divisor P₂.divisor, hcurv]; ring

/-- Commutativity of `starPairing` for harmonic/canonical currents (`ρ₁ = ρ₂ = 0`). -/
theorem starPairing_comm_of_curvDensity_zero {K : ArakelovGreenKernel X} {μ : Measure X}
    (hK : IsAdmissibleKernel K μ) (P₁ P₂ : GreenCurrent K μ)
    (h₁ : P₁.curvDensity = 0) (h₂ : P₂.curvDensity = 0) :
    starPairing K μ P₁ P₂ = starPairing K μ P₂ P₁ :=
  starPairing_comm hK P₁ P₂ (by simp [h₁]) (by simp [h₂]) (by simp [h₁, h₂])
@[simp] theorem starPairing_zero_left {K : ArakelovGreenKernel X} {μ : Measure X}
    (Q : GreenCurrent K μ) : starPairing K μ 0 Q = 0 := by simp [starPairing, GreenCurrent.evalDiv]
@[simp] theorem starPairing_zero_right {K : ArakelovGreenKernel X} {μ : Measure X}
    (P : GreenCurrent K μ) : starPairing K μ P 0 = 0 := by simp [starPairing, GreenCurrent.evalDiv]

/-- Bilinearity of `starPairing` in the first argument. -/
theorem starPairing_add_left {K : ArakelovGreenKernel X} {μ : Measure X}
    (P₁ P₂ Q : GreenCurrent K μ)
    (h₁ : Integrable (fun x => Q.eval x * ((divisorDegree P₁.divisor : ℝ) + P₁.curvDensity x)) μ)
    (h₂ : Integrable (fun x => Q.eval x * ((divisorDegree P₂.divisor : ℝ) + P₂.curvDensity x)) μ) :
    starPairing K μ (P₁ + P₂) Q = starPairing K μ P₁ Q + starPairing K μ P₂ Q := by
  unfold starPairing
  have hev : (P₁ + P₂).evalDiv Q.divisor = P₁.evalDiv Q.divisor + P₂.evalDiv Q.divisor := by
    simp only [GreenCurrent.evalDiv, GreenCurrent.eval_add, mul_add, Finsupp.sum]
    exact Finset.sum_add_distrib
  have hint : (fun x => Q.eval x *
      ((divisorDegree (P₁ + P₂).divisor : ℝ) + (P₁ + P₂).curvDensity x)) =
      fun x => Q.eval x * ((divisorDegree P₁.divisor : ℝ) + P₁.curvDensity x) +
        Q.eval x * ((divisorDegree P₂.divisor : ℝ) + P₂.curvDensity x) := by
    funext x; simp only [GreenCurrent.add_divisor, GreenCurrent.add_curvDensity, Pi.add_apply,
      divisorDegree_add, Int.cast_add]; ring
  rw [hev, hint, integral_add h₁ h₂]; ring

/-- Bilinearity of `starPairing` in the second argument. -/
theorem starPairing_add_right {K : ArakelovGreenKernel X} {μ : Measure X}
    (P Q₁ Q₂ : GreenCurrent K μ)
    (h₁ : Integrable (fun x => Q₁.eval x * ((divisorDegree P.divisor : ℝ) + P.curvDensity x)) μ)
    (h₂ : Integrable (fun x => Q₂.eval x * ((divisorDegree P.divisor : ℝ) + P.curvDensity x)) μ) :
    starPairing K μ P (Q₁ + Q₂) = starPairing K μ P Q₁ + starPairing K μ P Q₂ := by
  unfold starPairing
  have hev : P.evalDiv (Q₁ + Q₂).divisor = P.evalDiv Q₁.divisor + P.evalDiv Q₂.divisor :=
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by push_cast; ring)
  have hint : (fun x => (Q₁ + Q₂).eval x * ((divisorDegree P.divisor : ℝ) + P.curvDensity x)) =
      fun x => Q₁.eval x * ((divisorDegree P.divisor : ℝ) + P.curvDensity x) +
        Q₂.eval x * ((divisorDegree P.divisor : ℝ) + P.curvDensity x) := by
    funext x; simp only [GreenCurrent.eval_add]; ring
  rw [hev, hint, integral_add h₁ h₂]; ring

/-- Negation bilinearity of `starPairing` in the first argument. -/
theorem starPairing_neg_left {K : ArakelovGreenKernel X} {μ : Measure X}
    (P Q : GreenCurrent K μ) : starPairing K μ (-P) Q = -starPairing K μ P Q := by
  unfold starPairing
  have hev : (-P).evalDiv Q.divisor = -P.evalDiv Q.divisor := by
    simp only [GreenCurrent.evalDiv, GreenCurrent.eval_neg, mul_neg, Finsupp.sum,
      Finset.sum_neg_distrib]
  have hint : (fun x => Q.eval x * ((divisorDegree (-P).divisor : ℝ) + (-P).curvDensity x)) =
      fun x => -(Q.eval x * ((divisorDegree P.divisor : ℝ) + P.curvDensity x)) := by
    funext x; simp only [GreenCurrent.neg_divisor, GreenCurrent.neg_curvDensity, Pi.neg_apply,
      divisorDegree_neg, Int.cast_neg]; ring
  rw [hev, hint, integral_neg]; ring

/-- Adding a harmonic potential `c` to `P₁` shifts `starPairing` by `c * deg(D₂)`. -/
theorem starPairing_add_harmonic_left {K : ArakelovGreenKernel X} {μ : Measure X}
    [IsProbabilityMeasure μ] (P₁ P₂ : GreenCurrent K μ) (c : ℝ) :
    starPairing K μ (P₁ + GreenCurrent.harmonicCurrent K μ c) P₂ =
      starPairing K μ P₁ P₂ + c * (divisorDegree P₂.divisor : ℝ) := by
  unfold starPairing
  have hev : (P₁ + GreenCurrent.harmonicCurrent K μ c).evalDiv P₂.divisor =
      P₁.evalDiv P₂.divisor + c * (divisorDegree P₂.divisor : ℝ) := by
    have hpt : ∀ q, (P₁ + GreenCurrent.harmonicCurrent K μ c).eval q = P₁.eval q + c := fun q => by
      rw [GreenCurrent.eval_add]; simp [GreenCurrent.eval]
    simp only [GreenCurrent.evalDiv, hpt, mul_add, Finsupp.sum, Finset.sum_add_distrib]
    congr 1
    simp only [divisorDegree, divisorDegreeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Finsupp.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hint : (fun x => P₂.eval x *
      ((divisorDegree (P₁ + GreenCurrent.harmonicCurrent K μ c).divisor : ℝ) +
        (P₁ + GreenCurrent.harmonicCurrent K μ c).curvDensity x)) =
      fun x => P₂.eval x * ((divisorDegree P₁.divisor : ℝ) + P₁.curvDensity x) := by
    funext x; simp
  rw [hev, hint]; ring

/-- Adding a harmonic potential `c` to `P₂` shifts `starPairing` by `c * deg(D₁)`. -/
theorem starPairing_add_harmonic_right {K : ArakelovGreenKernel X} {μ : Measure X}
    [IsProbabilityMeasure μ] (P₁ P₂ : GreenCurrent K μ) (c : ℝ)
    (hInt : Integrable (fun x => P₂.eval x * ((divisorDegree P₁.divisor : ℝ) + P₁.curvDensity x))
      μ) :
    starPairing K μ P₁ (P₂ + GreenCurrent.harmonicCurrent K μ c) =
      starPairing K μ P₁ P₂ + c * (divisorDegree P₁.divisor : ℝ) := by
  have hfn : (fun x => (GreenCurrent.harmonicCurrent K μ c).eval x *
      ((divisorDegree P₁.divisor : ℝ) + P₁.curvDensity x)) =
      fun x => c * ((divisorDegree P₁.divisor : ℝ) + P₁.curvDensity x) := by
    funext x; simp [GreenCurrent.eval]
  have hcInt : Integrable _ μ :=
    hfn ▸ ((integrable_const _).add P₁.curvDensity_integrable).const_mul c
  rw [starPairing_add_right P₁ P₂ _ hInt hcInt]
  congr 1; unfold starPairing
  have h0 : P₁.evalDiv (GreenCurrent.harmonicCurrent K μ c).divisor = 0 := by
    simp [GreenCurrent.evalDiv]
  rw [h0, zero_add, hfn, integral_const_mul,
    integral_add (integrable_const _) P₁.curvDensity_integrable, integral_const,
    P₁.curvDensity_integral_zero]
  simp [Measure.real]

/-- Exact invariance of `starPairing` under adding harmonic potentials when `deg(D₂) = 0`. -/
theorem starPairing_add_harmonic_left_of_deg_zero {K : ArakelovGreenKernel X} {μ : Measure X}
    [IsProbabilityMeasure μ] (P₁ P₂ : GreenCurrent K μ) (c : ℝ)
    (hdeg : divisorDegree P₂.divisor = 0) :
    starPairing K μ (P₁ + GreenCurrent.harmonicCurrent K μ c) P₂ = starPairing K μ P₁ P₂ := by
  rw [starPairing_add_harmonic_left, hdeg]; simp

end GreenCurrents

/-! ### 4. Pullback Functoriality under Finite Branched Covers -/

section PullbackFunctoriality

/-- A finite branched cover `f : Y → X` of constant positive degree `d`, equipped with finite
fibers `f⁻¹(x)` and positive ramification indices `e_f(y)` summing to `d` over every fiber. -/
structure FiniteBranchedCover (Y X : Type*) where
  /-- Underlying map `f : Y → X`. -/
  toFun : Y → X
  /-- Constant positive covering degree `d = deg(f)`. -/
  deg : ℕ
  /-- Positivity of `d`. -/
  deg_pos : 0 < deg
  /-- Finite fiber `f⁻¹(x)`. -/
  fiber : X → Finset Y
  /-- Fiber membership `y ∈ f⁻¹(x) ↔ f(y) = x`. -/
  mem_fiber : ∀ x y, y ∈ fiber x ↔ toFun y = x
  /-- Ramification index `e_f(y) ≥ 1`. -/
  ramIdx : Y → ℕ
  /-- Positivity of every ramification index. -/
  ramIdx_pos : ∀ y, 0 < ramIdx y
  /-- Fundamental identity `∑_{y ∈ f⁻¹(x)} e_f(y) = d`. -/
  sum_ramIdx : ∀ x, ∑ y ∈ fiber x, ramIdx y = deg

namespace FiniteBranchedCover

variable {Y X : Type*} (f : FiniteBranchedCover Y X)

/-- Divisor pushforward homomorphism `f_* : (Y →₀ ℤ) →+ (X →₀ ℤ)`. -/
@[expose] def pushforwardHom : (Y →₀ ℤ) →+ (X →₀ ℤ) := Finsupp.mapDomain.addMonoidHom f.toFun

/-- Divisor pushforward `f_*(E)`. -/
@[expose] def pushforward (E : Y →₀ ℤ) : X →₀ ℤ := f.pushforwardHom E

/-- Point pullback divisor `f^*([x]) = ∑_{y ∈ f⁻¹(x)} e_f(y) [y]`. -/
@[expose] def pullbackPoint (x : X) : Y →₀ ℤ := ∑ y ∈ f.fiber x, Finsupp.single y (f.ramIdx y : ℤ)

/-- Divisor pullback homomorphism `f^* : (X →₀ ℤ) →+ (Y →₀ ℤ)`. -/
@[expose] def pullbackHom : (X →₀ ℤ) →+ (Y →₀ ℤ) where
  toFun D := D.sum fun x n => n • f.pullbackPoint x
  map_zero' := by simp
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun x a b => add_zsmul (f.pullbackPoint x) a b)

/-- Divisor pullback `f^*(D)`. -/
@[expose] def pullback (D : X →₀ ℤ) : Y →₀ ℤ := f.pullbackHom D
@[simp] theorem pushforward_zero : f.pushforward 0 = 0 := map_zero _
@[simp] theorem pushforward_add (E₁ E₂ : Y →₀ ℤ) :
    f.pushforward (E₁ + E₂) = f.pushforward E₁ + f.pushforward E₂ := map_add _ E₁ E₂
@[simp] theorem pushforward_single (y : Y) (n : ℤ) :
    f.pushforward (Finsupp.single y n) = Finsupp.single (f.toFun y) n := Finsupp.mapDomain_single
@[simp] theorem pullback_zero : f.pullback 0 = 0 := map_zero _
@[simp] theorem pullback_add (D₁ D₂ : X →₀ ℤ) :
    f.pullback (D₁ + D₂) = f.pullback D₁ + f.pullback D₂ := map_add _ D₁ D₂
@[simp] theorem pullback_single (x : X) (n : ℤ) :
    f.pullback (Finsupp.single x n) = n • f.pullbackPoint x := by simp [pullback, pullbackHom]

/-- Pushforward preserves divisor degree: `deg(f_* E) = deg(E)`. -/
@[simp]
theorem divisorDegree_pushforward (E : Y →₀ ℤ) :
    divisorDegree (f.pushforward E) = divisorDegree E := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single _ _ => simp

/-- Pullback multiplies divisor degree by `deg(f)`: `deg(f^* D) = d · deg(D)`. -/
@[simp]
theorem divisorDegree_pullback (D : X →₀ ℤ) :
    divisorDegree (f.pullback D) = (f.deg : ℤ) * divisorDegree D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [pullback_add, divisorDegree_add, h₁, h₂]; ring
  | single x n =>
    simp only [pullback_single, divisorDegree_zsmul, divisorDegree_single, pullbackPoint]
    have h1 := map_sum (divisorDegreeHom Y) (fun y => Finsupp.single y (f.ramIdx y : ℤ)) (f.fiber x)
    simp only [divisorDegreeHom_apply, divisorDegree_single] at h1
    rw [h1, ← Nat.cast_sum, f.sum_ramIdx x, mul_comm]

/-- Projection formula on divisors: `f_*(f^* D) = deg(f) • D`. -/
theorem pushforward_pullback (D : X →₀ ℤ) : f.pushforward (f.pullback D) = (f.deg : ℤ) • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂, smul_add]
  | single x n =>
    rw [pullback_single, show f.pushforward (n • f.pullbackPoint x) =
      n • f.pushforward (f.pullbackPoint x) from map_zsmul f.pushforwardHom n _]
    have hpt : f.pushforward (f.pullbackPoint x) = Finsupp.single x (f.deg : ℤ) := by
      change f.pushforwardHom (∑ y ∈ f.fiber x, Finsupp.single y (f.ramIdx y : ℤ)) = _
      rw [map_sum, Finset.sum_congr rfl fun y hy => by
        change f.pushforward (Finsupp.single y _) = Finsupp.single x (f.ramIdx y : ℤ)
        rw [pushforward_single, (f.mem_fiber x y).mp hy]]
      exact (map_sum (Finsupp.singleAddHom x) (fun y => (f.ramIdx y : ℤ)) (f.fiber x)).symm.trans
        (by rw [← Nat.cast_sum, f.sum_ramIdx x]; rfl)
    rw [hpt, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Pointwise evaluation of the pullback divisor: `(f^* D)(y) = e_f(y) · D(f(y))`. -/
theorem pullback_apply (D : X →₀ ℤ) (y : Y) :
    f.pullback D y = (f.ramIdx y : ℤ) * D (f.toFun y) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [pullback_add, Finsupp.add_apply, h₁, h₂]; ring
  | single x n =>
    simp only [pullback_single, Finsupp.smul_apply, zsmul_eq_mul, pullbackPoint]
    have happ : (∑ z ∈ f.fiber x, Finsupp.single z (f.ramIdx z : ℤ)) y =
        ∑ z ∈ f.fiber x, (Finsupp.single z (f.ramIdx z : ℤ)) y :=
      map_sum (Finsupp.applyAddHom y) _ _
    rw [happ]
    by_cases hfx : f.toFun y = x
    · have hsum : ∑ z ∈ f.fiber x, (Finsupp.single z (f.ramIdx z : ℤ)) y = (f.ramIdx y : ℤ) := by
        rw [Finset.sum_eq_single y]
        · exact Finsupp.single_eq_same
        · exact fun _ _ hzy => Finsupp.single_eq_of_ne (Ne.symm hzy)
        · exact fun hny => absurd ((f.mem_fiber x y).mpr hfx) hny
      simp [hsum, hfx, mul_comm]
    · have hzero : (∑ z ∈ f.fiber x, (Finsupp.single z (f.ramIdx z : ℤ)) y) = 0 :=
        Finset.sum_eq_zero fun z hz =>
          Finsupp.single_eq_of_ne (Ne.symm fun h => hfx (h ▸ (f.mem_fiber x z).mp hz))
      rw [hzero, mul_zero, Finsupp.single_eq_of_ne hfx, mul_zero]

/-- Pullback preserves disjointness of divisor supports. -/
theorem disjointSupport_pullback {D₁ D₂ : X →₀ ℤ} (h : DisjointSupport D₁ D₂) :
    DisjointSupport (f.pullback D₁) (f.pullback D₂) := by
  rw [DisjointSupport, Finset.disjoint_left]; intro y hy₁ hy₂
  rw [Finsupp.mem_support_iff, f.pullback_apply] at hy₁ hy₂
  exact Finset.disjoint_left.mp h (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hy₁))
    (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hy₂))

/-- Green-function pullback: `g_{K_Y}(f^* D; z) = g_{K_X}(D; f(z))` for `f(z) ∉ supp(D)`. -/
theorem greenFunction_pullback [MetricSpace Y] [MetricSpace X]
    (KY : ArakelovGreenKernel Y) (KX : ArakelovGreenKernel X)
    (hker : ∀ x z, x ≠ f.toFun z →
      ∑ y ∈ f.fiber x, (f.ramIdx y : ℝ) * KY.eval z y = KX.eval (f.toFun z) x)
    (D : X →₀ ℤ) (z : Y) (hz : f.toFun z ∉ D.support) :
    KY.greenFunction (f.pullback D) z = KX.greenFunction D (f.toFun z) := by
  have hpt : ∀ x, KY.greenFunction (f.pullbackPoint x) z =
      ∑ y ∈ f.fiber x, (f.ramIdx y : ℝ) * KY.eval z y := fun x => by
    change KY.greenFunctionHom z (∑ y ∈ f.fiber x, Finsupp.single y (f.ramIdx y : ℤ)) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => by
      change KY.greenFunction (Finsupp.single _ _) z = _; simp
  have haux : ∀ E : X →₀ ℤ, KY.greenFunction (f.pullback E) z =
      E.sum fun x n => (n : ℝ) * ∑ y ∈ f.fiber x, (f.ramIdx y : ℝ) * KY.eval z y := fun E => by
    induction E using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ =>
      rw [pullback_add, KY.greenFunction_add, h₁, h₂,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by push_cast; ring)]
    | single _ _ =>
      rw [pullback_single, KY.greenFunction_zsmul, hpt, Finsupp.sum_single_index (by simp)]
  rw [haux D]
  simp only [ArakelovGreenKernel.greenFunction, ArakelovGreenKernel.greenFunctionHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum]
  exact Finset.sum_congr rfl fun x hx => by rw [hker x z (fun heq => hz (heq ▸ hx))]

/-- Archimedean projection formula: `⟨f^* D, E⟩_Y = ⟨D, f_* E⟩_X`. -/
theorem divPairing_pullback_left [MetricSpace Y] [MetricSpace X]
    (KY : ArakelovGreenKernel Y) (KX : ArakelovGreenKernel X)
    (hker : ∀ x z, x ≠ f.toFun z →
      ∑ y ∈ f.fiber x, (f.ramIdx y : ℝ) * KY.eval z y = KX.eval (f.toFun z) x)
    (D : X →₀ ℤ) (E : Y →₀ ℤ) (hdisj : ∀ z ∈ E.support, f.toFun z ∉ D.support) :
    KY.divPairing (f.pullback D) E = KX.divPairing D (f.pushforward E) := by
  have hleft : KY.divPairing (f.pullback D) E =
      E.sum fun z m => (m : ℝ) * KX.greenFunction D (f.toFun z) := by
    simp only [ArakelovGreenKernel.divPairing, ArakelovGreenKernel.divPairingBilin,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum]
    exact Finset.sum_congr rfl fun z hz => by
      rw [f.greenFunction_pullback KY KX hker D z (hdisj z hz)]
  rw [hleft]
  change (E.sum fun z m => (m : ℝ) * KX.greenFunction D (f.toFun z)) =
    (Finsupp.mapDomain f.toFun E).sum fun x n => (n : ℝ) * KX.greenFunction D x
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ a b => by push_cast; ring)]

/-- Pullback degree scaling: `⟨f^* D₁, f^* D₂⟩_Y = deg(f) · ⟨D₁, D₂⟩_X`. -/
theorem divPairing_pullback_pullback [MetricSpace Y] [MetricSpace X]
    (KY : ArakelovGreenKernel Y) (KX : ArakelovGreenKernel X)
    (hker : ∀ x z, x ≠ f.toFun z →
      ∑ y ∈ f.fiber x, (f.ramIdx y : ℝ) * KY.eval z y = KX.eval (f.toFun z) x)
    (D₁ D₂ : X →₀ ℤ) (hdisj : DisjointSupport D₁ D₂) :
    KY.divPairing (f.pullback D₁) (f.pullback D₂) = (f.deg : ℝ) * KX.divPairing D₁ D₂ := by
  have hcond : ∀ z ∈ (f.pullback D₂).support, f.toFun z ∉ D₁.support := fun z hz hmem => by
    rw [Finsupp.mem_support_iff, f.pullback_apply] at hz
    exact Finset.disjoint_left.mp hdisj hmem (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hz))
  rw [f.divPairing_pullback_left KY KX hker D₁ (f.pullback D₂) hcond, f.pushforward_pullback,
    KX.divPairing_zsmul_right]; simp

/-- Pullback degree scaling for admissible canonical/harmonic star-product pairings. -/
theorem starPairing_pullback_canonical [MetricSpace Y] [MeasurableSpace Y]
    [MetricSpace X] [MeasurableSpace X]
    {KY : ArakelovGreenKernel Y} {μY : Measure Y} [IsProbabilityMeasure μY]
    {KX : ArakelovGreenKernel X} {μX : Measure X} [IsProbabilityMeasure μX]
    (hKY : IsAdmissibleKernel KY μY) (hKX : IsAdmissibleKernel KX μX)
    (hker : ∀ x z, x ≠ f.toFun z →
      ∑ y ∈ f.fiber x, (f.ramIdx y : ℝ) * KY.eval z y = KX.eval (f.toFun z) x)
    (D₁ D₂ : X →₀ ℤ) (hdisj : DisjointSupport D₁ D₂) (c₁ c₂ : ℝ) :
    starPairing KY μY (GreenCurrent.canonicalCurrent KY μY (f.pullback D₁) c₁)
        (GreenCurrent.canonicalCurrent KY μY (f.pullback D₂) c₂) =
      (f.deg : ℝ) * starPairing KX μX (GreenCurrent.canonicalCurrent KX μX D₁ c₁)
        (GreenCurrent.canonicalCurrent KX μX D₂ c₂) := by
  rw [starPairing_eq_admissible hKY _ _ (by simp), starPairing_eq_admissible hKX _ _ (by simp)]
  simp only [GreenCurrent.canonicalCurrent_divisor, GreenCurrent.canonicalCurrent_potential,
    GreenCurrent.canonicalCurrent_curvDensity, Pi.zero_apply, mul_zero, integral_zero, add_zero,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    f.divisorDegree_pullback, Int.cast_mul, Int.cast_natCast,
    f.divPairing_pullback_pullback KY KX hker D₁ D₂ hdisj]; ring

end FiniteBranchedCover

end PullbackFunctoriality

/-! ### 5. Compatibility with Exponential-Integral Kudla Green Kernels -/

section KudlaGreenKernel

/-- The Kudla exponential-integral kernel `ξ(u) = ∫_1^∞ e^{-u t} / t dt` for `u > 0`. -/
@[expose] def kudlaExpIntegral (u : ℝ) : ℝ := ∫ t in Ioi (1 : ℝ), Real.exp (-u * t) / t
private theorem integrableOn_exp_neg_div_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) / s) (Ioi a) := by
  refine ((integrableOn_exp_neg_Ioi a).const_mul a⁻¹).mono'
    (((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun _ hs => ne_of_gt (lt_trans ha hs))).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (lt_trans ha hs).le),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hs.le) (Real.exp_pos _).le

/-- Integrability of `t ↦ e^{-u t} / t` on `(1, ∞)` for every `u > 0`. -/
theorem integrableOn_kudlaIntegrand {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => Real.exp (-u * t) / t) (Ioi (1 : ℝ)) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 1).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      continuousOn_id (fun _ ht => ne_of_gt (lt_trans zero_lt_one ht))).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (lt_trans zero_lt_one ht).le)]
  exact div_le_self (Real.exp_pos _).le (le_of_lt ht)

/-- Positivity of the Kudla exponential integral: `ξ(u) > 0` for all `u > 0`. -/
theorem kudlaExpIntegral_pos {u : ℝ} (hu : 0 < u) : 0 < kudlaExpIntegral u := by
  unfold kudlaExpIntegral
  have h12 : ∫ t in Ioc (1 : ℝ) 2, Real.exp (-u * t) / t ≤
      ∫ t in Ioi (1 : ℝ), Real.exp (-u * t) / t :=
    setIntegral_mono_set (integrableOn_kudlaIntegrand hu)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
        div_nonneg (Real.exp_pos _).le (lt_trans zero_lt_one ht).le)
      (Filter.Eventually.of_forall fun _ ht => ht.1)
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-u * t) / t) (Icc (1 : ℝ) 2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      continuousOn_id (fun _ ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  have hint12 : IntervalIntegrable (fun t : ℝ => Real.exp (-u * t) / t) volume (1 : ℝ) 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hcont.integrableOn_Icc
  have hlow : Real.exp (-u * 2) / 2 ≤ ∫ t in Ioc (1 : ℝ) 2, Real.exp (-u * t) / t := by
    have hc : ∫ _t in (1 : ℝ)..2, (Real.exp (-u * 2) / 2) = Real.exp (-u * 2) / 2 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint12
      fun t ht => div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
        (lt_of_lt_of_le zero_lt_one ht.1) ht.2
  exact lt_of_lt_of_le (div_pos (Real.exp_pos _) two_pos) (le_trans hlow h12)

/-- Exponential decay upper bound `ξ(u) ≤ e^{-u} / u` for all `u > 0`. -/
theorem kudlaExpIntegral_le_exp_div {u : ℝ} (hu : 0 < u) :
    kudlaExpIntegral u ≤ Real.exp (-u) / u := by
  unfold kudlaExpIntegral
  have hexp := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 1
  have hle : ∫ t in Ioi (1 : ℝ), Real.exp (-u * t) / t ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-u * t) :=
    setIntegral_mono_on (integrableOn_kudlaIntegrand hu) hexp measurableSet_Ioi fun _ ht =>
      div_le_self (Real.exp_pos _).le (le_of_lt ht)
  have hderiv : ∀ t ∈ Ici (1 : ℝ),
      HasDerivAt (fun x => -Real.exp (-u * x) / u) (Real.exp (-u * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun x => -u * x) (-u) t := by
      simpa using (hasDerivAt_id t).const_mul (-u)
    convert (h1.exp.neg).div_const u using 1; field_simp [hu.ne']
  have htend : Tendsto (fun x => -Real.exp (-u * x) / u) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hu) tendsto_id)).neg.div_const u)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hexp htend
  rw [mul_one, zero_sub, neg_div, neg_neg] at hI
  linarith
private theorem continuous_ite_zero {g : ℝ → ℝ} {c : ℝ}
    (h0 : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 c)) (hne : ∀ t ≠ 0, ContinuousAt g t) :
    Continuous (fun t : ℝ => if t = 0 then c else g t) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, show (if (0 : ℝ) = 0 then c else g 0) = c by simp, Metric.tendsto_nhds]
    intro ε hε
    rcases Metric.tendsto_nhdsWithin_nhds.mp h0 ε hε with ⟨δ, hδ, hball⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
    by_cases hx0 : x = 0
    · subst hx0; simpa using hε
    · simpa [hx0] using hball hx0 hx
  · refine (hne t ht).congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with x hx; simp [hx]

/-- Smooth integrand `φ(s) = (1 - e^{-s}) / s` (`φ(0) = 1`) for the regular part of `ξ(u)`. -/
@[expose] def kudlaRegIntegrand (s : ℝ) : ℝ := if s = 0 then 1 else (1 - Real.exp (-s)) / s
theorem continuous_kudlaRegIntegrand : Continuous kudlaRegIntegrand := by
  have hderiv : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).exp
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1; norm_num
  refine continuous_ite_zero
    ((hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun x => by
      simp [slope_def_field, Real.exp_zero, div_eq_mul_inv])
    fun s hs => (continuousAt_const.sub
      (Real.continuous_exp.comp continuous_neg).continuousAt).div continuousAt_id hs
theorem kudlaRegIntegrand_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ kudlaRegIntegrand s ∧ kudlaRegIntegrand s ≤ 1 := by
  by_cases hs0 : s = 0
  · subst hs0; simp [kudlaRegIntegrand]
  · have hpos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    simp only [kudlaRegIntegrand, hs0, ↓reduceIte]
    exact ⟨div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)]) hpos.le,
      (div_le_one hpos).mpr (by linarith [Real.add_one_le_exp (-s)])⟩

/-- The Euler–Mascheroni Kudla constant `C_Kudla = ∫_1^∞ e^{-s}/s ds - ∫_0^1 (1 - e^{-s})/s ds`. -/
@[expose] def kudlaLogConst : ℝ := kudlaExpIntegral 1 - ∫ s in (0 : ℝ)..1, kudlaRegIntegrand s

/-- Smooth remainder `R_Kudla(u) = ∫_0^u (1 - e^{-s}) / s ds`. -/
@[expose] def kudlaLogRemainder (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, kudlaRegIntegrand s
theorem continuous_kudlaLogRemainder : Continuous kudlaLogRemainder :=
  intervalIntegral.continuous_primitive
    (fun a b => continuous_kudlaRegIntegrand.intervalIntegrable a b) 0
theorem kudlaLogRemainder_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ kudlaLogRemainder u ∧ kudlaLogRemainder u ≤ u := by
  unfold kudlaLogRemainder
  refine ⟨intervalIntegral.integral_nonneg hu fun _ hs => (kudlaRegIntegrand_bounds hs.1).1, ?_⟩
  calc ∫ s in (0 : ℝ)..u, kudlaRegIntegrand s
      ≤ ∫ _s in (0 : ℝ)..u, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hu (continuous_kudlaRegIntegrand.intervalIntegrable 0 u)
          intervalIntegrable_const fun _ hs => (kudlaRegIntegrand_bounds hs.1).2
    _ = u := by simp

/-- Change-of-variable identity `ξ(u) = ∫_u^∞ e^{-s} / s ds` for `u > 0`. -/
theorem kudlaExpIntegral_eq_integral_Ioi {u : ℝ} (hu : 0 < u) :
    kudlaExpIntegral u = ∫ s in Ioi u, Real.exp (-s) / s := by
  unfold kudlaExpIntegral
  have hmul := (MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ => Real.exp (-s) / s) (1 : ℝ) hu).symm
  rw [mul_one, smul_eq_mul] at hmul
  have hsimp : (fun t : ℝ => Real.exp (-(u * t)) / (u * t)) =
      fun t : ℝ => u⁻¹ * (Real.exp (-u * t) / t) := by
    funext t; rw [neg_mul_eq_neg_mul, div_mul_eq_div_div, div_eq_inv_mul]; ring
  rw [hsimp, integral_const_mul] at hmul
  exact (mul_left_cancel₀ (inv_ne_zero hu.ne') hmul).symm

/-- Exact logarithmic singularity decomposition for `u > 0`:
`ξ(u) = -log u + C_Kudla + R_Kudla(u)`. -/
theorem kudlaExpIntegral_eq_sub_log_add_regular {u : ℝ} (hu : 0 < u) :
    kudlaExpIntegral u = -Real.log u + kudlaLogConst + kudlaLogRemainder u := by
  rw [kudlaExpIntegral_eq_integral_Ioi hu]
  unfold kudlaLogConst kudlaLogRemainder kudlaExpIntegral
  have hsplit_union : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ s in Ioi a, Real.exp (-s) / s =
        (∫ s in Ioc a b, Real.exp (-s) / s) + ∫ s in Ioi b, Real.exp (-s) / s := by
    intro a b ha hab
    have hcontIcc : ContinuousOn (fun s : ℝ => Real.exp (-s) / s) (Icc a b) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
        (fun _ hs => ne_of_gt (lt_of_lt_of_le ha hs.1))
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hcontIcc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (integrableOn_exp_neg_div_Ioi (lt_of_lt_of_le ha hab)), Ioc_union_Ioi_eq_Ioi hab]
  have hsub_int : (∫ s in Ioi u, Real.exp (-s) / s) - ∫ s in Ioi (1 : ℝ), Real.exp (-s) / s =
      ∫ s in u..1, Real.exp (-s) / s := by
    by_cases hu1 : u ≤ 1
    · rw [hsplit_union u 1 hu hu1, intervalIntegral.integral_of_le hu1]; ring
    · have h1u : (1 : ℝ) ≤ u := le_of_not_ge hu1
      rw [hsplit_union 1 u one_pos h1u, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le h1u]; ring
  have h0 : (0 : ℝ) ∉ uIcc u 1 := fun hmem => absurd (lt_min hu one_pos) (not_lt.mpr hmem.1)
  have hpos : ∀ s ∈ uIcc u 1, 0 < s := fun _ hs => lt_of_lt_of_le (lt_min hu one_pos) hs.1
  have hlog_eq : ∫ s in u..1, (1 : ℝ) / s = -Real.log u := by
    simpa [one_div, Real.log_one] using integral_one_div h0
  have hreg_split : (∫ s in (0 : ℝ)..1, kudlaRegIntegrand s) -
      ∫ s in (0 : ℝ)..u, kudlaRegIntegrand s = ∫ s in u..1, kudlaRegIntegrand s := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (continuous_kudlaRegIntegrand.intervalIntegrable (μ := volume) 0 u)
      (continuous_kudlaRegIntegrand.intervalIntegrable (μ := volume) u 1)]
  have hcongr : ∫ s in u..1, kudlaRegIntegrand s =
      ∫ s in u..1, ((1 : ℝ) / s - Real.exp (-s) / s) :=
    intervalIntegral.integral_congr fun s hs => by
      simp only [kudlaRegIntegrand, (hpos s hs).ne', ↓reduceIte]; ring
  have hinv_cont : ContinuousOn (fun s : ℝ => (1 : ℝ) / s) (uIcc u 1) :=
    continuousOn_const.div continuousOn_id fun s hs => (hpos s hs).ne'
  have hexp_cont : ContinuousOn (fun s : ℝ => Real.exp (-s) / s) (uIcc u 1) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      fun s hs => (hpos s hs).ne'
  rw [intervalIntegral.integral_sub hinv_cont.intervalIntegrable hexp_cont.intervalIntegrable,
    hlog_eq] at hcongr
  have h1eq : ∫ t in Ioi (1 : ℝ), Real.exp (-1 * t) / t =
      ∫ s in Ioi (1 : ℝ), Real.exp (-s) / s := by simp only [neg_mul, one_mul]
  rw [h1eq]; linarith

/-- Derivative of the Kudla exponential integral: `ξ'(u) = -e^{-u} / u` for all `u > 0`. -/
theorem hasDerivAt_kudlaExpIntegral {u : ℝ} (hu : 0 < u) :
    HasDerivAt kudlaExpIntegral (-Real.exp (-u) / u) u := by
  have hrem := intervalIntegral.integral_hasDerivAt_right
    (continuous_kudlaRegIntegrand.intervalIntegrable 0 u)
    (continuous_kudlaRegIntegrand.stronglyMeasurableAtFilter volume (𝓝 u))
    continuous_kudlaRegIntegrand.continuousAt
  have hsum := (((Real.hasDerivAt_log hu.ne').neg).add_const kudlaLogConst).add hrem
  have heq : -(u⁻¹) + kudlaRegIntegrand u = -Real.exp (-u) / u := by
    simp only [kudlaRegIntegrand, hu.ne', ↓reduceIte]; field_simp [hu.ne']; ring
  rw [heq] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with x hx
  exact kudlaExpIntegral_eq_sub_log_add_regular hx

/-- Strict antitonicity of `ξ(u)` on `(0, ∞)`. -/
theorem kudlaExpIntegral_strictAnti {u₁ u₂ : ℝ} (h1 : 0 < u₁) (h12 : u₁ < u₂) :
    kudlaExpIntegral u₂ < kudlaExpIntegral u₁ :=
  (strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hx => (hasDerivAt_kudlaExpIntegral hx).continuousAt.continuousWithinAt)
    (fun _ hx => by
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_kudlaExpIntegral hx).deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) hx)) h1 (lt_trans h1 h12) h12

/-- Quantitative logarithmic asymptotic error bound `|ξ(u) - (-log u + C_Kudla)| ≤ u` (`u > 0`). -/
theorem abs_kudlaExpIntegral_sub_log_le {u : ℝ} (hu : 0 < u) :
    |kudlaExpIntegral u - (-Real.log u + kudlaLogConst)| ≤ u := by
  rw [kudlaExpIntegral_eq_sub_log_add_regular hu]
  have hsimp : -Real.log u + kudlaLogConst + kudlaLogRemainder u -
      (-Real.log u + kudlaLogConst) = kudlaLogRemainder u := by ring
  rw [hsimp, abs_of_nonneg (kudlaLogRemainder_bounds hu.le).1]
  exact (kudlaLogRemainder_bounds hu.le).2

/-- Constructive realization of the Kudla kernel `Ξ_v(x, y) = ξ(2π v d(x, y)²)` as an
`ArakelovGreenKernel X`. -/
@[expose]
def kudlaArakelovGreenKernel (X : Type*) [MetricSpace X] (v : ℝ) : ArakelovGreenKernel X where
  singCoeff := 1
  singCoeff_pos := one_pos
  reg x y := kudlaLogConst - Real.log (2 * Real.pi * v) +
    kudlaLogRemainder (2 * Real.pi * v * dist x y ^ 2)
  reg_symm x y := by rw [dist_comm]
  reg_continuous := continuous_const.add
    (continuous_kudlaLogRemainder.comp (continuous_const.mul (continuous_dist.pow 2)))

/-- Off-diagonal identification of `kudlaArakelovGreenKernel` with `ξ(2π v d(x, y)²)`. -/
theorem kudlaArakelovGreenKernel_eval_eq {X : Type*} [MetricSpace X] {v : ℝ} (hv : 0 < v)
    {x y : X} (hxy : x ≠ y) :
    (kudlaArakelovGreenKernel X v).eval x y =
      kudlaExpIntegral (2 * Real.pi * v * dist x y ^ 2) := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have h2pv : 0 < 2 * Real.pi * v := by positivity
  rw [ArakelovGreenKernel.eval_of_ne _ hxy,
    kudlaExpIntegral_eq_sub_log_add_regular (by positivity)]
  simp only [kudlaArakelovGreenKernel]
  rw [Real.log_mul h2pv.ne' (pow_pos hd 2).ne', Real.log_pow]
  push_cast; ring

end KudlaGreenKernel

/-! ### 6. Closed `0`-Binder Concrete Realizations and Drop-One-Hypothesis Counterexamples -/

section ConcreteRealizations

/-- Smooth regular part `t ↦ 2 log (t / tanh(t / 2))` (`2 log 2` at `t = 0`) of the hyperbolic
upper-half-plane Green kernel. -/
@[expose] def hyperbolicRegAux (t : ℝ) : ℝ :=
  if t = 0 then 2 * Real.log 2 else 2 * Real.log (t / Real.tanh (t / 2))
theorem continuous_hyperbolicRegAux : Continuous hyperbolicRegAux := by
  have hcont_tanh : Continuous fun x : ℝ => Real.tanh (x / 2) := by
    rw [show (fun x : ℝ => Real.tanh (x / 2)) = fun x => Real.sinh (x / 2) / Real.cosh (x / 2)
      from funext fun _ => Real.tanh_eq_sinh_div_cosh _]
    exact (Real.continuous_sinh.comp (continuous_id.div_const 2)).div
      (Real.continuous_cosh.comp (continuous_id.div_const 2)) fun _ => (Real.cosh_pos _).ne'
  have htanh_ne : ∀ t : ℝ, t ≠ 0 → Real.tanh (t / 2) ≠ 0 := fun t ht => by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr (div_ne_zero ht two_ne_zero)) (Real.cosh_pos _).ne'
  have hratio_pos : ∀ t : ℝ, t ≠ 0 → 0 < t / Real.tanh (t / 2) := fun t ht => by
    rw [Real.tanh_eq_sinh_div_cosh]
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · exact div_pos_of_neg_of_neg hlt
        (div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr (by linarith)) (Real.cosh_pos _))
    · exact div_pos hgt (div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _))
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
  have hsinh : HasDerivAt (fun x : ℝ => Real.sinh (x / 2)) (1 / 2) 0 := by
    simpa [Real.cosh_zero] using hhalf.sinh
  have hcosh : HasDerivAt (fun x : ℝ => Real.cosh (x / 2)) 0 0 := by
    simpa [Real.sinh_zero] using hhalf.cosh
  have htanh_d : HasDerivAt (fun x : ℝ => Real.tanh (x / 2)) (1 / 2) 0 := by
    have hdiv := hsinh.div hcosh (by simp [Real.cosh_zero])
    rw [show ((fun x : ℝ => Real.sinh (x / 2)) / fun x => Real.cosh (x / 2)) =
      fun x => Real.tanh (x / 2) from funext fun _ => (Real.tanh_eq_sinh_div_cosh _).symm] at hdiv
    simpa [Real.cosh_zero, Real.sinh_zero] using hdiv
  have htanh_div : Tendsto (fun x : ℝ => Real.tanh (x / 2) / x) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) :=
    (hasDerivAt_iff_tendsto_slope.mp htanh_d).congr fun x => by
      simp [slope_def_field, Real.tanh_eq_sinh_div_cosh, Real.sinh_zero]
  have hinv : Tendsto (fun x : ℝ => x / Real.tanh (x / 2)) (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    have hi : Tendsto (fun x : ℝ => (Real.tanh (x / 2) / x)⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)⁻¹) :=
      htanh_div.inv₀ (by norm_num)
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hi
    exact hi.congr fun x => inv_div (Real.tanh (x / 2)) x
  refine continuous_ite_zero (((Real.continuousAt_log two_ne_zero).tendsto.comp hinv).const_mul 2)
    fun t ht => continuousAt_const.mul <| ContinuousAt.comp (g := Real.log)
      (f := fun x : ℝ => x / Real.tanh (x / 2)) (Real.continuousAt_log (hratio_pos t ht).ne')
      (continuousAt_id.div hcont_tanh.continuousAt (htanh_ne t ht))

/-- Realization 1: Canonical `SL(2, ℝ)`-invariant hyperbolic Green kernel on `ℍ`. -/
@[expose] def hyperbolicGreenKernel : ArakelovGreenKernel ℍ where
  singCoeff := 1; singCoeff_pos := one_pos
  reg z w := hyperbolicRegAux (dist z w); reg_symm z w := by rw [dist_comm]
  reg_continuous := continuous_hyperbolicRegAux.comp continuous_dist

/-- Exact hyperbolic formula `g_ℍ(z, w) = -2 log tanh(d_ℍ(z, w) / 2)` for `z ≠ w`. -/
theorem hyperbolicGreenKernel_eval_eq {z w : ℍ} (h : z ≠ w) :
    hyperbolicGreenKernel.eval z w = -2 * Real.log (Real.tanh (dist z w / 2)) := by
  have hd : 0 < dist z w := dist_pos.mpr h
  have htanh : 0 < Real.tanh (dist z w / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  rw [ArakelovGreenKernel.eval_of_ne _ h]
  simp only [hyperbolicGreenKernel, hyperbolicRegAux, hd.ne', ↓reduceIte, mul_one]
  rw [Real.log_div hd.ne' htanh.ne']; ring

/-- Strict positivity of the hyperbolic Green kernel off the diagonal. -/
theorem hyperbolicGreenKernel_pos {z w : ℍ} (h : z ≠ w) : 0 < hyperbolicGreenKernel.eval z w := by
  rw [hyperbolicGreenKernel_eval_eq h]
  have hd : 0 < dist z w := dist_pos.mpr h
  rw [Real.tanh_eq_sinh_div_cosh]
  have h0 : 0 < Real.sinh (dist z w / 2) / Real.cosh (dist z w / 2) :=
    div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have h1 : Real.sinh (dist z w / 2) / Real.cosh (dist z w / 2) < 1 :=
    (div_lt_one (Real.cosh_pos _)).mpr (Real.sinh_lt_cosh _)
  linarith [Real.log_neg h0 h1]

/-- Full `SL(2, ℝ)`-invariance of the hyperbolic upper-half-plane Green kernel. -/
theorem hyperbolicGreenKernel_smul (g : SL(2, ℝ)) (z w : ℍ) :
    hyperbolicGreenKernel.eval (g • z) (g • w) = hyperbolicGreenKernel.eval z w := by
  by_cases h : z = w
  · subst h; simp
  · rw [hyperbolicGreenKernel_eval_eq (fun heq => h ((isometry_smul ℍ g).injective heq)),
      hyperbolicGreenKernel_eval_eq h, (isometry_smul ℍ g).dist_eq z w]

/-- Closed `0`-binder evaluation `g_ℍ(i, 2i) = 2 log 3`. -/
theorem hyperbolicGreenKernel_I_two_I :
    hyperbolicGreenKernel.eval UpperHalfPlane.I ⟨⟨0, 2⟩, by norm_num⟩ = 2 * Real.log 3 := by
  let w : ℍ := ⟨⟨0, 2⟩, by norm_num⟩
  have hne : UpperHalfPlane.I ≠ w := fun h => by
    have him := congrArg UpperHalfPlane.im h; norm_num [w] at him
  rw [hyperbolicGreenKernel_eval_eq hne]
  have hdist : dist UpperHalfPlane.I w = Real.log 2 := by
    rw [UpperHalfPlane.dist_of_re_eq (by simp [w])]
    change |Real.log 1 - Real.log 2| = Real.log 2
    rw [Real.log_one, zero_sub, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]
  rw [hdist, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hsq : Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) = 2 := by
    rw [← Real.exp_add, show Real.log 2 / 2 + Real.log 2 / 2 = Real.log 2 by ring,
      Real.exp_log two_pos]
  have hep : 0 < Real.exp (Real.log 2 / 2) := Real.exp_pos _
  have htanh : ((Real.exp (Real.log 2 / 2) - Real.exp (-(Real.log 2 / 2))) / 2) /
      ((Real.exp (Real.log 2 / 2) + Real.exp (-(Real.log 2 / 2))) / 2) = 1 / 3 := by
    rw [Real.exp_neg]; field_simp [hep.ne']; nlinarith [hsq]
  rw [htanh, one_div, Real.log_inv]; ring

/-- Realization 2 (closed `0`-binder): Kudla kernel on `ℝ` at `v = 1/(2π)`. -/
theorem kudlaArakelovGreenKernel_real_eval_zero_one :
    let K := kudlaArakelovGreenKernel ℝ (2 * Real.pi)⁻¹
    K.eval 0 1 = kudlaExpIntegral 1 ∧ 0 < K.eval 0 1 ∧
      K.eval 0 1 ≤ Real.exp (-1) ∧ |K.eval 0 1 - kudlaLogConst| ≤ 1 := by
  have hv : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  have hev : (kudlaArakelovGreenKernel ℝ (2 * Real.pi)⁻¹).eval 0 1 = kudlaExpIntegral 1 := by
    rw [kudlaArakelovGreenKernel_eval_eq hv (zero_ne_one' ℝ)]
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    rw [show dist (0 : ℝ) 1 = 1 by simp, one_pow, mul_one, mul_inv_cancel₀ h2pi]
  exact ⟨hev, hev ▸ kudlaExpIntegral_pos one_pos,
    hev ▸ (by simpa using kudlaExpIntegral_le_exp_div one_pos),
    hev ▸ (by simpa [Real.log_one] using abs_kudlaExpIntegral_sub_log_le one_pos)⟩

/-- Realization 3: The `4`-th roots of unity `{1, i, -1, -i} ⊂ ℂ`. -/
@[expose] def fourthRootPoint : Fin 4 → ℂ
  | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I

/-- Carrier type `FourthRoot` realizing `{1, i, -1, -i}` as a `MetricSpace` subtype of `ℂ`. -/
abbrev FourthRoot : Type := Set.range fourthRootPoint
theorem fourthRootPoint_injective : Function.Injective fourthRootPoint := fun a b hab => by
  fin_cases a <;> fin_cases b <;> simp_all [fourthRootPoint, Complex.ext_iff] <;> linarith

/-- Equivalence `Fin 4 ≃ FourthRoot`. -/
@[expose] def fourthRootEquiv : Fin 4 ≃ FourthRoot :=
  Equiv.ofInjective fourthRootPoint fourthRootPoint_injective

/-- Discrete measure `∑_i w_i δ_{ζ_i}` on `FourthRoot` with nonnegative real weights. -/
@[expose] def fourthRootWeightedMeasure (w : Fin 4 → NNReal) : Measure FourthRoot :=
  ∑ i : Fin 4, (w i : ENNReal) • Measure.dirac (fourthRootEquiv i)
private theorem fourthRootWeightedMeasure_prob (w : Fin 4 → NNReal) (h : ∑ i, w i = 1) :
    IsProbabilityMeasure (fourthRootWeightedMeasure w) :=
  ⟨by
    simp only [fourthRootWeightedMeasure, Fin.sum_univ_four, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    rw [Fin.sum_univ_four] at h
    exact_mod_cast h⟩
private theorem integrable_fourthRootWeightedMeasure (w : Fin 4 → NNReal) (f : FourthRoot → ℝ) :
    Integrable f (fourthRootWeightedMeasure w) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
private theorem integral_fourthRootWeightedMeasure (w : Fin 4 → NNReal) (f : FourthRoot → ℝ) :
    ∫ x, f x ∂(fourthRootWeightedMeasure w) = ∑ i : Fin 4, (w i : ℝ) * f (fourthRootEquiv i) := by
  rw [fourthRootWeightedMeasure, integral_finsetSum_measure fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top]
  exact Finset.sum_congr rfl fun _ _ => by simp [integral_dirac, NNReal.smul_def]

/-- Uniform probability measure `(1/4, 1/4, 1/4, 1/4)` on `FourthRoot`. -/
@[expose] def fourthRootUniformMeasure : Measure FourthRoot :=
  fourthRootWeightedMeasure fun _ => (1 / 4 : NNReal)
instance : IsProbabilityMeasure fourthRootUniformMeasure :=
  fourthRootWeightedMeasure_prob _ (by norm_num [Fin.sum_univ_four])

/-- Canonical admissible Arakelov Green kernel on `FourthRoot` (`r ≡ (4/3) log 2`). -/
@[expose] def fourthRootGreenKernel : ArakelovGreenKernel FourthRoot where
  singCoeff := 1; singCoeff_pos := one_pos
  reg _ _ := (4 / 3 : ℝ) * Real.log 2; reg_symm _ _ := rfl; reg_continuous := continuous_const
private theorem fourthRootGreenKernel_eval_equiv (a b : Fin 4) :
    fourthRootGreenKernel.eval (fourthRootEquiv a) (fourthRootEquiv b) =
      if a = b then 0 else if (a.val + b.val) % 2 = 0 then -(2 / 3 : ℝ) * Real.log 2
      else (1 / 3 : ℝ) * Real.log 2 := by
  by_cases hab : a = b
  · subst hab; simp
  · have hd : dist (fourthRootEquiv a) (fourthRootEquiv b) =
        if (a.val + b.val) % 2 = 0 then 2 else Real.sqrt 2 := by
      change dist (fourthRootPoint a) (fourthRootPoint b) = _
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
      fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;>
        simp only [fourthRootPoint, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply] <;>
        norm_num [h4]
    rw [ArakelovGreenKernel.eval_of_ne _ (fun h => hab (fourthRootEquiv.injective h)), hd]
    simp only [fourthRootGreenKernel, hab, ↓reduceIte, mul_one]
    split_ifs
    · ring
    · rw [Real.log_sqrt two_pos.le]; ring

/-- Closed `0`-binder admissibility of `(fourthRootGreenKernel, fourthRootUniformMeasure)`. -/
theorem isAdmissibleKernel_fourthRoot :
    IsAdmissibleKernel fourthRootGreenKernel fourthRootUniformMeasure := by
  refine ⟨fun _ => integrable_fourthRootWeightedMeasure _ _, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := fourthRootEquiv.surjective x
  rw [fourthRootUniformMeasure, integral_fourthRootWeightedMeasure]
  fin_cases a <;> simp [Fin.sum_univ_four, fourthRootGreenKernel_eval_equiv] <;> ring

/-- Closed `0`-binder star-product evaluation and degree-`0` harmonic invariance on `FourthRoot`. -/
theorem fourthRoot_starPairing_eval :
    let cc := GreenCurrent.canonicalCurrent fourthRootGreenKernel fourthRootUniformMeasure
    let P0 := cc (Finsupp.single (fourthRootEquiv 0) 1) 0
    let P1 := cc (Finsupp.single (fourthRootEquiv 1) 1) 0
    let P2 := cc (Finsupp.single (fourthRootEquiv 2) 1) 0
    let D02 := cc (Finsupp.single (fourthRootEquiv 0) 1 - Finsupp.single (fourthRootEquiv 2) 1) 0
    starPairing fourthRootGreenKernel fourthRootUniformMeasure P0 P1 = (1 / 3 : ℝ) * Real.log 2 ∧
      starPairing fourthRootGreenKernel fourthRootUniformMeasure P0 P2 =
        -(2 / 3 : ℝ) * Real.log 2 ∧
      starPairing fourthRootGreenKernel fourthRootUniformMeasure P0 P1 =
        starPairing fourthRootGreenKernel fourthRootUniformMeasure P1 P0 ∧
      starPairing fourthRootGreenKernel fourthRootUniformMeasure
        (P1 + GreenCurrent.harmonicCurrent fourthRootGreenKernel fourthRootUniformMeasure 5) D02 =
        starPairing fourthRootGreenKernel fourthRootUniformMeasure P1 D02 := by
  dsimp only
  have hadm := isAdmissibleKernel_fourthRoot
  refine ⟨?_, ?_, starPairing_comm_of_curvDensity_zero hadm _ _ rfl rfl,
    starPairing_add_harmonic_left_of_deg_zero _ _ 5 (by simp)⟩
  · rw [starPairing_eq_admissible hadm _ _ (by simp)]; simp [fourthRootGreenKernel_eval_equiv]
  · rw [starPairing_eq_admissible hadm _ _ (by simp)]; simp [fourthRootGreenKernel_eval_equiv]

/-- Realization 4: Canonical logarithmic Green kernel `g(z, w) = -2 log |z - w|` on `Circle`. -/
@[expose] def circleGreenKernel : ArakelovGreenKernel Circle where
  singCoeff := 1; singCoeff_pos := one_pos
  reg _ _ := 0; reg_symm _ _ := rfl; reg_continuous := continuous_const

/-- Square root section on `Circle` via `Circle.exp (Complex.arg z / 2)`. -/
@[expose] def circleSqrt (z : Circle) : Circle := Circle.exp (Complex.arg (z : ℂ) / 2)
private theorem circleSqrt_sq (z : Circle) : circleSqrt z * circleSqrt z = z := by
  ext
  change (Circle.exp (Complex.arg (z : ℂ) / 2) : ℂ) *
    (Circle.exp (Complex.arg (z : ℂ) / 2) : ℂ) = (z : ℂ)
  rw [Circle.coe_exp, ← Complex.exp_add]
  have harg : (↑(Complex.arg (z : ℂ) / 2) : ℂ) * Complex.I +
      (↑(Complex.arg (z : ℂ) / 2) : ℂ) * Complex.I = (Complex.arg (z : ℂ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  have hnorm : ‖(z : ℂ)‖ = 1 := by simp
  simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
theorem circle_neg_ne_self (w : Circle) : -w ≠ w := fun h => by
  have hc : -(w : ℂ) = (w : ℂ) := congrArg Subtype.val h
  have hw0 : (w : ℂ) = 0 := (mul_eq_zero.mp (by linear_combination -hc :
    (2 : ℂ) * (w : ℂ) = 0)).resolve_left two_ne_zero
  have hnorm : ‖(w : ℂ)‖ = 1 := by simp
  simp [hw0] at hnorm

/-- The degree-`2` unramified squaring cover `z ↦ z²` on `Circle`. -/
@[expose] def circleSquaringCover : FiniteBranchedCover Circle Circle where
  toFun z := z * z
  deg := 2; deg_pos := two_pos
  fiber x := Finset.cons (circleSqrt x) { -circleSqrt x }
    (Finset.notMem_singleton.mpr (circle_neg_ne_self (circleSqrt x)).symm)
  mem_fiber x y := by
    simp only [Finset.mem_cons, Finset.mem_singleton]
    refine ⟨fun h => h.elim (fun h1 => h1 ▸ circleSqrt_sq x)
      (fun h2 => by rw [h2, neg_mul_neg, circleSqrt_sq]), fun hsq => ?_⟩
    have hdiff : ((y : ℂ) - (circleSqrt x : ℂ)) * ((y : ℂ) + (circleSqrt x : ℂ)) = 0 := by
      have h1 : (y : ℂ) * (y : ℂ) = (x : ℂ) := congrArg Subtype.val hsq
      have h2 : (circleSqrt x : ℂ) * (circleSqrt x : ℂ) = (x : ℂ) :=
        congrArg Subtype.val (circleSqrt_sq x)
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hdiff with hsub | hadd
    · exact Or.inl (Subtype.ext (sub_eq_zero.mp hsub))
    · exact Or.inr (Subtype.ext (eq_neg_of_add_eq_zero_left hadd))
  ramIdx _ := 1; ramIdx_pos _ := one_pos; sum_ramIdx _ := by simp

/-- Exact Green-kernel pullback identity for `z ↦ z²` on `Circle`. -/
theorem circleSquaringCover_kernel_pullback (x z : Circle) (hne : x ≠ z * z) :
    ∑ y ∈ circleSquaringCover.fiber x,
      (circleSquaringCover.ramIdx y : ℝ) * circleGreenKernel.eval z y =
      circleGreenKernel.eval (z * z) x := by
  let w := circleSqrt x
  have hwsq : w * w = x := circleSqrt_sq x
  have hzw1 : z ≠ w := fun h => hne (by rw [← hwsq, h])
  have hzw2 : z ≠ -w := fun h => hne (by rw [← hwsq, h, neg_mul_neg])
  simp only [circleSquaringCover, Nat.cast_one, one_mul, Finset.sum_cons, Finset.sum_singleton]
  rw [ArakelovGreenKernel.eval_of_ne _ hzw1, ArakelovGreenKernel.eval_of_ne _ hzw2,
    ArakelovGreenKernel.eval_of_ne _ (Ne.symm hne)]
  simp only [circleGreenKernel, mul_one, add_zero]
  have hd1 : dist z w = ‖(z : ℂ) - (w : ℂ)‖ := Complex.dist_eq (z : ℂ) (w : ℂ)
  have hd2 : dist z (-w) = ‖(z : ℂ) + (w : ℂ)‖ := by
    change dist (z : ℂ) (-(w : ℂ)) = _; rw [Complex.dist_eq, sub_neg_eq_add]
  have hd3 : dist (z * z) x = ‖(z : ℂ) - (w : ℂ)‖ * ‖(z : ℂ) + (w : ℂ)‖ := by
    change dist ((z * z : Circle) : ℂ) (x : ℂ) = _
    rw [Complex.dist_eq, ← hwsq, ← norm_mul]; congr 1; simp only [Circle.coe_mul]; ring
  have hp1 : 0 < ‖(z : ℂ) - (w : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hzw1))
  have hp2 : 0 < ‖(z : ℂ) + (w : ℂ)‖ :=
    norm_pos_iff.mpr fun h0 => hzw2 (Subtype.ext (eq_neg_of_add_eq_zero_left h0))
  rw [hd1, hd2, hd3, Real.log_mul hp1.ne' hp2.ne']; ring

/-- Closed `0`-binder pullback scaling evaluation for `z ↦ z²` on `Circle`. -/
theorem circleSquaringCover_divPairing_pullback_eval :
    let d1 := Finsupp.single (1 : Circle) 1
    let d2 := Finsupp.single (-1 : Circle) 1
    circleGreenKernel.divPairing (circleSquaringCover.pullback d1)
        (circleSquaringCover.pullback d2) = 2 * circleGreenKernel.divPairing d1 d2 ∧
      circleGreenKernel.divPairing (circleSquaringCover.pullback d1)
        (circleSquaringCover.pullback d2) = -4 * Real.log 2 := by
  have hne : (1 : Circle) ≠ -1 := (circle_neg_ne_self 1).symm
  have hscale := circleSquaringCover.divPairing_pullback_pullback circleGreenKernel
    circleGreenKernel circleSquaringCover_kernel_pullback (Finsupp.single (1 : Circle) 1)
    (Finsupp.single (-1 : Circle) 1) (disjointSupport_single_single hne)
  have hbase : circleGreenKernel.divPairing (Finsupp.single (1 : Circle) 1)
      (Finsupp.single (-1 : Circle) 1) = -2 * Real.log 2 := by
    rw [ArakelovGreenKernel.divPairing_single_single, ArakelovGreenKernel.eval_of_ne _ hne]
    simp only [circleGreenKernel, Int.cast_one, one_mul, mul_one, add_zero]
    rw [show dist (1 : Circle) (-1 : Circle) = 2 by
      change dist (1 : ℂ) (-1 : ℂ) = 2; rw [Complex.dist_eq]; norm_num]
  refine ⟨by simpa [circleSquaringCover] using hscale, ?_⟩
  rw [hscale, hbase]; simp only [circleSquaringCover, Nat.cast_ofNat]; ring

/-! #### Sharp Drop-One-Hypothesis Counterexamples -/

/-- Counterexample 1 (self-intersection divergence): `g_ℍ(i, w)` is unbounded near `w = i`. -/
theorem hyperbolicGreenKernel_self_intersection_diverges (B : ℝ) :
    ∃ w : ℍ, w ≠ UpperHalfPlane.I ∧ B < hyperbolicGreenKernel.eval UpperHalfPlane.I w := by
  have hev := (hyperbolicGreenKernel.tendsto_eval_atTop UpperHalfPlane.I).eventually
    (Filter.eventually_gt_atTop B)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let δ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let w : ℍ := ⟨⟨0, Real.exp δ⟩, Real.exp_pos δ⟩
  have hdist : dist w UpperHalfPlane.I = δ := by
    rw [UpperHalfPlane.dist_of_re_eq (by simp [w])]
    change |Real.log (Real.exp δ) - Real.log 1| = δ
    rw [Real.log_exp, Real.log_one, sub_zero, abs_of_pos hδpos]
  have hne : w ≠ UpperHalfPlane.I := fun h => by rw [h, dist_self] at hdist; linarith
  exact ⟨w, hne, hball (hdist ▸ lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)) hne⟩

/-- Non-uniform probability measure `(1/2, 1/6, 1/6, 1/6)` on `FourthRoot`. -/
@[expose] def fourthRootSkewedMeasure : Measure FourthRoot :=
  fourthRootWeightedMeasure ![1 / 2, 1 / 6, 1 / 6, 1 / 6]
instance : IsProbabilityMeasure fourthRootSkewedMeasure :=
  fourthRootWeightedMeasure_prob _ (by norm_num [Fin.sum_univ_four])

/-- Counterexample 2 (dropping admissibility breaks star-product commutativity). -/
theorem nonAdmissible_fourthRoot_starPairing_not_comm :
    let cc := GreenCurrent.canonicalCurrent fourthRootGreenKernel fourthRootSkewedMeasure
    let P0 := cc (Finsupp.single (fourthRootEquiv 0) 1) 0
    let P2 := cc (Finsupp.single (fourthRootEquiv 2) 1) 0
    ¬ IsAdmissibleKernel fourthRootGreenKernel fourthRootSkewedMeasure ∧
      starPairing fourthRootGreenKernel fourthRootSkewedMeasure P0 P2 ≠
        starPairing fourthRootGreenKernel fourthRootSkewedMeasure P2 P0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint0 : ∫ y, fourthRootGreenKernel.eval (fourthRootEquiv 0) y ∂fourthRootSkewedMeasure =
      0 := by
    rw [fourthRootSkewedMeasure, integral_fourthRootWeightedMeasure]
    simp [Fin.sum_univ_four, fourthRootGreenKernel_eval_equiv]; ring
  have hint2 : ∫ y, fourthRootGreenKernel.eval (fourthRootEquiv 2) y ∂fourthRootSkewedMeasure =
      -(2 / 9 : ℝ) * Real.log 2 := by
    rw [fourthRootSkewedMeasure, integral_fourthRootWeightedMeasure]
    simp [Fin.sum_univ_four, fourthRootGreenKernel_eval_equiv]; ring
  refine ⟨fun hadm => by linarith [hadm.2 (fourthRootEquiv 2)], ?_⟩
  simp only [starPairing, GreenCurrent.evalDiv, GreenCurrent.eval,
    GreenCurrent.canonicalCurrent_divisor, GreenCurrent.canonicalCurrent_potential,
    GreenCurrent.canonicalCurrent_curvDensity, Pi.zero_apply, add_zero, divisorDegree_single,
    Int.cast_one, mul_one, Finsupp.sum_single_index, Int.cast_zero, zero_mul, one_mul,
    ArakelovGreenKernel.greenFunction_single]
  simp_rw [fourthRootGreenKernel.eval_symm _ (fourthRootEquiv 2),
    fourthRootGreenKernel.eval_symm _ (fourthRootEquiv 0)]
  rw [hint2, hint0]; linarith

/-- Counterexample 3 (dropping `deg(D₂) = 0` breaks harmonic-shift invariance). -/
theorem nonDegZero_harmonicShift_changes_starPairing :
    let cc := GreenCurrent.canonicalCurrent fourthRootGreenKernel fourthRootUniformMeasure
    let P0 := cc (Finsupp.single (fourthRootEquiv 0) 1) 0
    let P1 := cc (Finsupp.single (fourthRootEquiv 1) 1) 0
    let Q := P0 + GreenCurrent.harmonicCurrent fourthRootGreenKernel fourthRootUniformMeasure 1
    starPairing fourthRootGreenKernel fourthRootUniformMeasure Q P1 -
        starPairing fourthRootGreenKernel fourthRootUniformMeasure P0 P1 = 1 ∧
      starPairing fourthRootGreenKernel fourthRootUniformMeasure Q P1 ≠
        starPairing fourthRootGreenKernel fourthRootUniformMeasure P0 P1 := by
  have h := starPairing_add_harmonic_left
    (GreenCurrent.canonicalCurrent fourthRootGreenKernel fourthRootUniformMeasure
      (Finsupp.single (fourthRootEquiv 0) 1) 0)
    (GreenCurrent.canonicalCurrent fourthRootGreenKernel fourthRootUniformMeasure
      (Finsupp.single (fourthRootEquiv 1) 1) 0) 1
  simp only [GreenCurrent.canonicalCurrent_divisor, divisorDegree_single, Int.cast_one,
    mul_one] at h
  exact ⟨by linarith, by linarith⟩

end ConcreteRealizations

end PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
