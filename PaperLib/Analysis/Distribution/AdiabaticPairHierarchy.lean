module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Adiabatic Pair Hierarchies and External-Potential Perturbation Theory

General pseudo-Euclidean divergence calculus, first-order Bogoliubov--Epstein--Glaser `(L, V)`
adiabatic interaction pairs for conserved currents with tensor superpotentials, graded homogeneous
external-potential induced towers, and the higher-order spin-`s` external-potential pair conjecture
under standard Lean axioms:

1. **Pseudo-Euclidean signature divergence and first-order `(L, V)` pair calculus**:
   - `CausalPerturbation.sigDivergence`: coordinate divergence weighted by an arbitrary signature
     `sig : Fin d → ℝ` on `Fin d → ℝ`, with linearity, scalar multiplication, Leibniz product rule
     `sigDivergence_mul_scalar`, and compact-support vanishing `integral_sigDivergence_eq_zero`.
   - `CausalPerturbation.extPointDensity`, `CausalPerturbation.extSlDensity`, and
     `CausalPerturbation.extPairVector`: point-local density `L^P = j^P · U`, short-distance
     improved density `L = j^S · U - C · ∂U`, and pair vector `V_κ = -C_{κμ} U^μ` associated to a
     superpotential decomposition `j^P_μ = j^S_μ + ∂^κ C_{κμ}`.
   - `CausalPerturbation.extSlDensity_sub_sigDivergence_extPairVector` and
     `CausalPerturbation.integral_extSlDensity_eq_extPointDensity`: exact pointwise first-order
     adiabatic pair identity `L - ∂ · V = L^P` and equality of adiabatic first-order action
     integrals `∫ L = ∫ L^P` for compactly supported external potentials, together with a concrete
     non-vanishing superpotential witness `exists_nontrivial_firstOrderPair`.
2. **Graded external-potential induced towers and polynomial order dichotomy**:
   - `CausalPerturbation.InducedOrderMap`, `CausalPerturbation.IsHomogeneousInPotential`,
     `CausalPerturbation.TruncatesAtOrder`, `CausalPerturbation.HasInfiniteInducedOrder`, and
     `CausalPerturbation.inducedPartialSum`: homogeneous order-`n` functionals in the external
     potential `U` and partial Bogoliubov sums `∑_{1 ≤ n ≤ M} (n!)⁻¹ L_n(U)`.
   - `CausalPerturbation.spinZero_pair_tower_truncates_linear`: unconditional spin-`0` (`C = 0`)
     linear truncation theorem (`TruncatesAtOrder 1`, zero pair vector, strictly linear in `U`).
   - `CausalPerturbation.inducedPartialSum_eq_quadratic_of_truncatesAtOrder_two`: exact quadratic
     coupling polynomial `t * L_1(U) + (t^2 / 2) * L_2(U)` under order-`2` truncation.
   - `CausalPerturbation.exists_monomial_gt_degree_of_hasInfiniteInducedOrder`: unbounded monomial
     degree witnesses whenever `HasInfiniteInducedOrder` holds.
3. **Free massive spin-`s` currents and the higher-order external-potential pair conjecture**:
   - `CausalPerturbation.minkowskiSig`, `CausalPerturbation.IsUnitSpacelikeDir`,
     `CausalPerturbation.IsSpinSFreeField`, and `CausalPerturbation.spinSPointCurrent`: canonical
     4D Minkowski Fierz--Pauli wave equations and positive-charge conserved currents for integer
     spin `s : ℕ`.
   - `CausalPerturbation.ExternalPotentialPairConjecture`: canonical open conjecture (B. Schroer,
     *Nucl. Phys. B* 941 (2019), 91--144; cf. G. Velo and D. Zwanziger, *Phys. Rev.* 186 (1969),
     1337--1351; H. Epstein and V. Glaser, *Ann. Inst. H. Poincaré* A19 (1973), 211--295;
     M. Dütsch and K. Fredenhagen, *Commun. Math. Phys.* 203 (1999), 71--105; J. Mund,
     K.-H. Rehren, and B. Schroer, *Nucl. Phys. B* 924 (2017), 699--731) asserting all-orders
     time-ordered `(L, V_μ)` string-independence with quadratic truncation (`s = 1`) and infinite
     induced order (`s > 1`), together with conditional corollaries.

## Main declarations

- `CausalPerturbation.sigDivergence`, `CausalPerturbation.sigDivergence_add`,
  `CausalPerturbation.sigDivergence_sub`, `CausalPerturbation.sigDivergence_mul_scalar`,
  `CausalPerturbation.integral_sigDivergence_eq_zero`.
- `CausalPerturbation.extPointDensity`, `CausalPerturbation.extSlDensity`,
  `CausalPerturbation.extPairVector`,
  `CausalPerturbation.extSlDensity_sub_sigDivergence_extPairVector`,
  `CausalPerturbation.integral_extSlDensity_eq_extPointDensity`,
  `CausalPerturbation.exists_nontrivial_firstOrderPair`.
- `CausalPerturbation.InducedOrderMap`, `CausalPerturbation.IsHomogeneousInPotential`,
  `CausalPerturbation.TruncatesAtOrder`, `CausalPerturbation.HasInfiniteInducedOrder`,
  `CausalPerturbation.inducedPartialSum`, `CausalPerturbation.spinZeroInducedTower`,
  `CausalPerturbation.spinZero_pair_tower_truncates_linear`,
  `CausalPerturbation.inducedPartialSum_eq_quadratic_of_truncatesAtOrder_two`,
  `CausalPerturbation.exists_monomial_gt_degree_of_hasInfiniteInducedOrder`.
- `CausalPerturbation.minkowskiSig`, `CausalPerturbation.IsUnitSpacelikeDir`,
  `CausalPerturbation.isUnitSpacelikeDir_e3`, `CausalPerturbation.IsSpinSFreeField`,
  `CausalPerturbation.spinSPointCurrent`, `CausalPerturbation.IsCausalPairRealization`,
  `CausalPerturbation.ExternalPotentialPairConjecture`,
  `CausalPerturbation.externalPotentialPair_s1_quadratic_of_conjecture`,
  `CausalPerturbation.externalPotentialPair_higherSpin_unbounded_of_conjecture`.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped BigOperators ContDiff

namespace CausalPerturbation

/-! ### 1. Pseudo-Euclidean Signature Divergence and First-Order `(L, V)` Pair -/

section FirstOrderPair

private lemma fderiv_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (v : Fin d → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, fderiv ℝ (f i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    change fderiv ℝ (f a + fun y ↦ ∑ i ∈ s, f i y) x v = _
    rw [fderiv_add hfa hfs, add_apply,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasCompactSupport_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : X ↦ (∑ i ∈ (∅ : Finset ι), f i x)) = 0 := by ext; simp
    rw [h0]
    exact HasCompactSupport.zero
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Coordinate divergence `∑ μ, sig μ * ∂_μ V_μ(x)` on `Fin d → ℝ` weighted by metric signature
`sig : Fin d → ℝ`. -/
def sigDivergence {d : ℕ} (sig : Fin d → ℝ) (V : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ μ : Fin d, sig μ * fderiv ℝ (fun y ↦ V y μ) x (Pi.single μ (1 : ℝ))

theorem sigDivergence_def {d : ℕ} (sig : Fin d → ℝ) (V : (Fin d → ℝ) → Fin d → ℝ) :
    sigDivergence sig V =
      fun x ↦ ∑ μ : Fin d, sig μ * fderiv ℝ (fun y ↦ V y μ) x (Pi.single μ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem sigDivergence_apply {d : ℕ} (sig : Fin d → ℝ) (V : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) :
    sigDivergence sig V x =
      ∑ μ : Fin d, sig μ * fderiv ℝ (fun y ↦ V y μ) x (Pi.single μ (1 : ℝ)) := by rfl

/-- Divergence of the identically zero vector field vanishes. -/
theorem sigDivergence_zero {d : ℕ} (sig : Fin d → ℝ) (x : Fin d → ℝ) :
    sigDivergence sig 0 x = 0 := by
  simp [sigDivergence_apply]

/-- Negation of `sigDivergence`. -/
theorem sigDivergence_neg {d : ℕ} (sig : Fin d → ℝ) (V : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) :
    sigDivergence sig (-V) x = -sigDivergence sig V x := by
  simp only [sigDivergence_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change sig μ * fderiv ℝ (-(fun y ↦ V y μ)) x (Pi.single μ 1) = _
  rw [fderiv_neg, neg_apply]
  ring

/-- Constant scalar homogeneity of `sigDivergence`. -/
theorem sigDivergence_const_smul {d : ℕ} (sig : Fin d → ℝ) (c : ℝ)
    (V : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    sigDivergence sig (c • V) x = c * sigDivergence sig V x := by
  simp only [sigDivergence_apply, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change sig μ * fderiv ℝ (c • fun y ↦ V y μ) x (Pi.single μ 1) = _
  rw [fderiv_const_smul_field c, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

/-- Additivity of `sigDivergence` at a point where both vector fields are differentiable. -/
theorem sigDivergence_add {d : ℕ} (sig : Fin d → ℝ) {V W : (Fin d → ℝ) → Fin d → ℝ}
    {x : Fin d → ℝ} (hV : ∀ μ, DifferentiableAt ℝ (fun y ↦ V y μ) x)
    (hW : ∀ μ, DifferentiableAt ℝ (fun y ↦ W y μ) x) :
    sigDivergence sig (V + W) x = sigDivergence sig V x + sigDivergence sig W x := by
  simp only [sigDivergence_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change sig μ * fderiv ℝ ((fun y ↦ V y μ) + (fun y ↦ W y μ)) x (Pi.single μ 1) = _
  rw [fderiv_add (hV μ) (hW μ), add_apply]
  ring

/-- Subtractivity of `sigDivergence` at a point where both vector fields are differentiable. -/
theorem sigDivergence_sub {d : ℕ} (sig : Fin d → ℝ) {V W : (Fin d → ℝ) → Fin d → ℝ}
    {x : Fin d → ℝ} (hV : ∀ μ, DifferentiableAt ℝ (fun y ↦ V y μ) x)
    (hW : ∀ μ, DifferentiableAt ℝ (fun y ↦ W y μ) x) :
    sigDivergence sig (V - W) x = sigDivergence sig V x - sigDivergence sig W x := by
  simp only [sigDivergence_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change sig μ * fderiv ℝ ((fun y ↦ V y μ) - (fun y ↦ W y μ)) x (Pi.single μ 1) = _
  rw [fderiv_sub (hV μ) (hW μ), sub_apply]
  ring

/-- Leibniz rule for multiplying a vector field `V` by a scalar function `f` under
`sigDivergence`. -/
theorem sigDivergence_mul_scalar {d : ℕ} (sig : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    {V : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hV : ∀ μ, DifferentiableAt ℝ (fun y ↦ V y μ) x) :
    sigDivergence sig (fun y μ ↦ f y * V y μ) x =
      f x * sigDivergence sig V x +
        ∑ μ : Fin d, sig μ * fderiv ℝ f x (Pi.single μ (1 : ℝ)) * V x μ := by
  simp only [sigDivergence_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hd := (hf.hasFDerivAt.mul (hV μ).hasFDerivAt).fderiv
  change sig μ * fderiv ℝ (f * fun y ↦ V y μ) x (Pi.single μ 1) = _
  rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The integral of `sigDivergence sig V` over `Fin d → ℝ` vanishes for every `C^1` compactly
supported vector field `V`. -/
theorem integral_sigDivergence_eq_zero {d : ℕ} (sig : Fin d → ℝ)
    {V : (Fin d → ℝ) → Fin d → ℝ}
    (hV_cd : ∀ μ, ContDiff ℝ 1 (fun y ↦ V y μ))
    (hV_supp : ∀ μ, HasCompactSupport (fun y ↦ V y μ)) :
    ∫ x : Fin d → ℝ, sigDivergence sig V x = 0 := by
  simp_rw [sigDivergence_apply]
  rw [integral_finsetSum Finset.univ fun μ _ ↦
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hV_cd μ) (hV_supp μ)
      (Pi.single μ 1)).const_mul (sig μ)]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [integral_const_mul,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hV_cd μ) (hV_supp μ)
      (Pi.single μ 1), mul_zero]

/-- Point-local external-potential interaction density `L^P(x) = ∑ μ, sig μ * jP x μ * U x μ`. -/
def extPointDensity {d : ℕ} (sig : Fin d → ℝ) (jP U : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ μ : Fin d, sig μ * jP x μ * U x μ

theorem extPointDensity_def {d : ℕ} (sig : Fin d → ℝ) (jP U : (Fin d → ℝ) → Fin d → ℝ) :
    extPointDensity sig jP U = fun x ↦ ∑ μ : Fin d, sig μ * jP x μ * U x μ := by rfl

@[simp, grind =]
theorem extPointDensity_apply {d : ℕ} (sig : Fin d → ℝ) (jP U : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) :
    extPointDensity sig jP U x = ∑ μ : Fin d, sig μ * jP x μ * U x μ := by rfl

/-- String-local / short-distance improved first-order external-potential interaction density
`L(x) = ∑ μ, sig μ * jS x μ * U x μ - ∑ κ, ∑ μ, sig κ * sig μ * C x κ μ * ∂_κ U_μ(x)`. -/
def extSlDensity {d : ℕ} (sig : Fin d → ℝ) (jS : (Fin d → ℝ) → Fin d → ℝ)
    (C : (Fin d → ℝ) → Fin d → Fin d → ℝ) (U : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (∑ μ : Fin d, sig μ * jS x μ * U x μ) -
    ∑ κ : Fin d, ∑ μ : Fin d,
      sig κ * sig μ * C x κ μ * fderiv ℝ (fun y ↦ U y μ) x (Pi.single κ (1 : ℝ))

theorem extSlDensity_def {d : ℕ} (sig : Fin d → ℝ) (jS : (Fin d → ℝ) → Fin d → ℝ)
    (C : (Fin d → ℝ) → Fin d → Fin d → ℝ) (U : (Fin d → ℝ) → Fin d → ℝ) :
    extSlDensity sig jS C U = fun x ↦
      (∑ μ : Fin d, sig μ * jS x μ * U x μ) -
        ∑ κ : Fin d, ∑ μ : Fin d,
          sig κ * sig μ * C x κ μ * fderiv ℝ (fun y ↦ U y μ) x (Pi.single κ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem extSlDensity_apply {d : ℕ} (sig : Fin d → ℝ) (jS : (Fin d → ℝ) → Fin d → ℝ)
    (C : (Fin d → ℝ) → Fin d → Fin d → ℝ) (U : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) :
    extSlDensity sig jS C U x =
      (∑ μ : Fin d, sig μ * jS x μ * U x μ) -
        ∑ κ : Fin d, ∑ μ : Fin d,
          sig κ * sig μ * C x κ μ * fderiv ℝ (fun y ↦ U y μ) x (Pi.single κ (1 : ℝ)) := by rfl

/-- First-order adiabatic pair vector `V_κ(x) = -∑ μ, sig μ * C x κ μ * U x μ`. -/
def extPairVector {d : ℕ} (sig : Fin d → ℝ) (C : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (κ : Fin d) : ℝ :=
  -∑ μ : Fin d, sig μ * C x κ μ * U x μ

theorem extPairVector_def {d : ℕ} (sig : Fin d → ℝ) (C : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (U : (Fin d → ℝ) → Fin d → ℝ) :
    extPairVector sig C U = fun x κ ↦ -∑ μ : Fin d, sig μ * C x κ μ * U x μ := by rfl

@[simp, grind =]
theorem extPairVector_apply {d : ℕ} (sig : Fin d → ℝ) (C : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (κ : Fin d) :
    extPairVector sig C U x κ = -∑ μ : Fin d, sig μ * C x κ μ * U x μ := by rfl

/-- **First-order adiabatic pair theorem**: whenever `jP x μ = jS x μ + ∂^κ C_{κμ}(x)` holds at
`x` and `C`, `U` are differentiable at `x`, the improved density `extSlDensity` and pair vector
`extPairVector` satisfy `L(x) - ∂ · V(x) = L^P(x)` identically. -/
theorem extSlDensity_sub_sigDivergence_extPairVector {d : ℕ} (sig : Fin d → ℝ)
    {jP jS : (Fin d → ℝ) → Fin d → ℝ} {C : (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {U : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hdecomp : ∀ μ : Fin d, jP x μ = jS x μ +
      ∑ κ : Fin d, sig κ * fderiv ℝ (fun y ↦ C y κ μ) x (Pi.single κ (1 : ℝ)))
    (hC : ∀ κ μ : Fin d, DifferentiableAt ℝ (fun y ↦ C y κ μ) x)
    (hU : ∀ μ : Fin d, DifferentiableAt ℝ (fun y ↦ U y μ) x) :
    extSlDensity sig jS C U x - sigDivergence sig (extPairVector sig C U) x =
      extPointDensity sig jP U x := by
  have hdiv : sigDivergence sig (extPairVector sig C U) x =
      -(∑ κ : Fin d, ∑ μ : Fin d,
          sig κ * sig μ * fderiv ℝ (fun y ↦ C y κ μ) x (Pi.single κ 1) * U x μ) -
        ∑ κ : Fin d, ∑ μ : Fin d,
          sig κ * sig μ * C x κ μ * fderiv ℝ (fun y ↦ U y μ) x (Pi.single κ 1) := by
    simp only [sigDivergence_apply]
    have hκ : ∀ κ : Fin d, fderiv ℝ (fun y ↦ extPairVector sig C U y κ) x (Pi.single κ 1) =
        -∑ μ : Fin d, sig μ *
          (fderiv ℝ (fun y ↦ C y κ μ) x (Pi.single κ 1) * U x μ +
            C x κ μ * fderiv ℝ (fun y ↦ U y μ) x (Pi.single κ 1)) := by
      intro κ
      have hneg : (fun y ↦ extPairVector sig C U y κ) =
          -(fun y ↦ ∑ μ : Fin d, sig μ * C y κ μ * U y μ) :=
        funext fun y ↦ extPairVector_apply sig C U y κ
      rw [hneg, fderiv_neg, neg_apply, neg_inj]
      rw [fderiv_sum_apply Finset.univ (fun μ y ↦ sig μ * C y κ μ * U y μ) (Pi.single κ 1)
        fun μ _ ↦ ((hC κ μ).const_mul (sig μ)).mul (hU μ)]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hprod : (fun y ↦ sig μ * C y κ μ * U y μ) =
          (sig μ • ((fun y ↦ C y κ μ) * (fun y ↦ U y μ))) :=
        funext fun _ ↦ by simp [smul_eq_mul, mul_assoc]
      rw [hprod, fderiv_const_smul_field (sig μ), Pi.smul_apply, smul_apply,
        ((hC κ μ).hasFDerivAt.mul (hU μ).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hκ, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
      ← mul_assoc]
    ring
  rw [hdiv, extSlDensity_apply, extPointDensity_apply]
  have hsum_jP : ∑ μ : Fin d, sig μ * jP x μ * U x μ =
      (∑ μ : Fin d, sig μ * jS x μ * U x μ) +
        ∑ κ : Fin d, ∑ μ : Fin d,
          sig κ * sig μ * fderiv ℝ (fun y ↦ C y κ μ) x (Pi.single κ 1) * U x μ := by
    simp_rw [hdecomp, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    calc ∑ x_1 : Fin d, sig x_1 *
          (∑ κ : Fin d, sig κ * fderiv ℝ (fun y ↦ C y κ x_1) x (Pi.single κ 1)) * U x x_1
        = ∑ μ : Fin d, ∑ κ : Fin d,
            sig κ * sig μ * fderiv ℝ (fun y ↦ C y κ μ) x (Pi.single κ 1) * U x μ := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun κ _ ↦ by ring
      _ = ∑ κ : Fin d, ∑ μ : Fin d,
            sig κ * sig μ * fderiv ℝ (fun y ↦ C y κ μ) x (Pi.single κ 1) * U x μ :=
          Finset.sum_comm
  linarith

/-- **First-order adiabatic S-matrix equivalence**: for continuous `jS`, `C^1` superpotential `C`,
and `C^1` compactly supported external potential `U`, the total spacetime integrals of
`extSlDensity` and `extPointDensity` coincide (`∫ L = ∫ L^P`). -/
theorem integral_extSlDensity_eq_extPointDensity {d : ℕ} (sig : Fin d → ℝ)
    {jP jS : (Fin d → ℝ) → Fin d → ℝ} {C : (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {U : (Fin d → ℝ) → Fin d → ℝ}
    (hdecomp : ∀ x μ, jP x μ = jS x μ +
      ∑ κ : Fin d, sig κ * fderiv ℝ (fun y ↦ C y κ μ) x (Pi.single κ (1 : ℝ)))
    (hjS_cont : ∀ μ, Continuous (fun y ↦ jS y μ))
    (hC_cd : ∀ κ μ, ContDiff ℝ 1 (fun y ↦ C y κ μ))
    (hU_cd : ∀ μ, ContDiff ℝ 1 (fun y ↦ U y μ))
    (hU_supp : ∀ μ, HasCompactSupport (fun y ↦ U y μ)) :
    ∫ x : Fin d → ℝ, extSlDensity sig jS C U x =
      ∫ x : Fin d → ℝ, extPointDensity sig jP U x := by
  have hV_cd : ∀ κ, ContDiff ℝ 1 (fun y ↦ extPairVector sig C U y κ) := fun κ ↦ by
    simp only [extPairVector_def]
    exact ContDiff.neg (ContDiff.sum fun μ _ ↦
      (contDiff_const.mul (hC_cd κ μ)).mul (hU_cd μ))
  have hV_supp : ∀ κ, HasCompactSupport (fun y ↦ extPairVector sig C U y κ) := fun κ ↦ by
    simp only [extPairVector_def]
    exact HasCompactSupport.neg (hasCompactSupport_sum_finset Finset.univ _ fun μ _ ↦
      (hU_supp μ).mul_left)
  have hdiv_int : Integrable (sigDivergence sig (extPairVector sig C U)) := by
    simp only [sigDivergence_def]
    exact integrable_finsetSum Finset.univ fun κ _ ↦
      (TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hV_cd κ) (hV_supp κ)
        (Pi.single κ 1)).const_mul (sig κ)
  have hL_cont : Continuous (extSlDensity sig jS C U) := by
    simp only [extSlDensity_def]
    refine Continuous.sub
      (continuous_sum_finset Finset.univ _ fun μ _ ↦
        (continuous_const.mul (hjS_cont μ)).mul (hU_cd μ).continuous)
      (continuous_sum_finset Finset.univ _ fun κ _ ↦
        continuous_sum_finset Finset.univ _ fun μ _ ↦
          (continuous_const.mul (hC_cd κ μ).continuous).mul
            (((hU_cd μ).continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hL_supp : HasCompactSupport (extSlDensity sig jS C U) := by
    simp only [extSlDensity_def]
    refine HasCompactSupport.sub
      (hasCompactSupport_sum_finset Finset.univ _ fun μ _ ↦ (hU_supp μ).mul_left)
      (hasCompactSupport_sum_finset Finset.univ _ fun κ _ ↦
        hasCompactSupport_sum_finset Finset.univ _ fun μ _ ↦
          ((hU_supp μ).fderiv_apply ℝ (Pi.single κ (1 : ℝ))).mul_left)
  have hL_int : Integrable (extSlDensity sig jS C U) :=
    hL_cont.integrable_of_hasCompactSupport hL_supp
  have hpt : extPointDensity sig jP U =
      fun x ↦ extSlDensity sig jS C U x - sigDivergence sig (extPairVector sig C U) x :=
    funext fun x ↦ (extSlDensity_sub_sigDivergence_extPairVector sig (hdecomp x)
      (fun κ μ ↦ (hC_cd κ μ).differentiable one_ne_zero x)
      (fun μ ↦ (hU_cd μ).differentiable one_ne_zero x)).symm
  rw [hpt, integral_sub hL_int hdiv_int, integral_sigDivergence_eq_zero sig hV_cd hV_supp,
    sub_zero]

/-- Concrete 4D non-vacuity witness for `extSlDensity_sub_sigDivergence_extPairVector` where
`C` is antisymmetric, `extSlDensity` and `extPointDensity` differ pointwise (`L(0) ≠ L^P(0)`),
yet `L(0) - ∂ · V(0) = L^P(0)`. -/
theorem exists_nontrivial_firstOrderPair :
    ∃ (sig : Fin 4 → ℝ) (jP jS U : (Fin 4 → ℝ) → Fin 4 → ℝ)
      (C : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ),
      (∀ x κ μ, C x κ μ = -C x μ κ) ∧
      extSlDensity sig jS C U 0 ≠ extPointDensity sig jP U 0 ∧
      extSlDensity sig jS C U 0 - sigDivergence sig (extPairVector sig C U) 0 =
        extPointDensity sig jP U 0 := by
  let sig : Fin 4 → ℝ := ![1, -1, -1, -1]
  let C : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
    fun x κ μ ↦ if κ = 1 ∧ μ = 0 then x 1 else if κ = 0 ∧ μ = 1 then -x 1 else 0
  let jS : (Fin 4 → ℝ) → Fin 4 → ℝ := 0
  let jP : (Fin 4 → ℝ) → Fin 4 → ℝ :=
    fun x μ ↦ jS x μ + ∑ κ : Fin 4, sig κ * fderiv ℝ (fun y ↦ C y κ μ) x (Pi.single κ 1)
  let U : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ μ ↦ if μ = 0 then 1 else 0
  have hproj : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
  have hC_diff : ∀ κ μ : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ C y κ μ) 0 := by
    intro κ μ
    fin_cases κ <;> fin_cases μ <;> simp [C, hproj]
  have hU_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ U y μ) 0 := by
    intro μ
    exact differentiableAt_const _
  refine ⟨sig, jP, jS, U, C, ?_, ?_,
    extSlDensity_sub_sigDivergence_extPairVector sig (fun _ ↦ rfl) hC_diff hU_diff⟩
  · intro x κ μ
    fin_cases κ <;> fin_cases μ <;> simp [C]
  · have hL : extSlDensity sig jS C U 0 = 0 := by
      simp [extSlDensity_apply, jS, U]
    have hC10 : fderiv ℝ (fun y : Fin 4 → ℝ ↦ C y 1 0) 0 (Pi.single 1 1) = 1 := by
      have hfun : (fun y : Fin 4 → ℝ ↦ C y 1 0) = ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) :=
        funext fun y ↦ by simp [C]
      rw [hfun, ContinuousLinearMap.fderiv]
      simp
    have hLP : extPointDensity sig jP U 0 = -1 := by
      rw [extPointDensity_apply, Fin.sum_univ_four]
      simp only [U, jP, jS, sig, Fin.sum_univ_four, Fin.isValue, Pi.zero_apply, zero_add]
      have hC00 : fderiv ℝ (fun y : Fin 4 → ℝ ↦ C y 0 0) 0 (Pi.single 0 1) = 0 := by simp [C]
      have hC20 : fderiv ℝ (fun y : Fin 4 → ℝ ↦ C y 2 0) 0 (Pi.single 2 1) = 0 := by simp [C]
      have hC30 : fderiv ℝ (fun y : Fin 4 → ℝ ↦ C y 3 0) 0 (Pi.single 3 1) = 0 := by simp [C]
      rw [hC00, hC10, hC20, hC30]
      norm_num
    rw [hL, hLP]
    norm_num

end FirstOrderPair

/-! ### 2. Graded External-Potential Induced Tower and Polynomial Degree Laws -/

section InducedTower

/-- Type of interaction density functionals assigning a spacetime scalar density `(Fin d → ℝ) → ℝ`
to each external vector potential `U : (Fin d → ℝ) → Fin d → ℝ`. -/
abbrev InducedOrderMap (d : ℕ) : Type :=
  ((Fin d → ℝ) → Fin d → ℝ) → (Fin d → ℝ) → ℝ

/-- Homogeneity of degree `n : ℕ` in the external potential `U`:
`F (c • U) x = c ^ n * F U x` for all `c : ℝ`, `U`, and `x`. -/
def IsHomogeneousInPotential {d : ℕ} (n : ℕ) (F : InducedOrderMap d) : Prop :=
  ∀ (c : ℝ) (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ), F (c • U) x = c ^ n * F U x

theorem isHomogeneousInPotential_def {d : ℕ} (n : ℕ) (F : InducedOrderMap d) :
    IsHomogeneousInPotential n F =
      (∀ (c : ℝ) (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ),
        F (c • U) x = c ^ n * F U x) := by rfl

@[simp, grind =]
theorem isHomogeneousInPotential_iff {d : ℕ} {n : ℕ} {F : InducedOrderMap d} :
    IsHomogeneousInPotential n F ↔
      ∀ (c : ℝ) (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ),
        F (c • U) x = c ^ n * F U x := by rfl

theorem isHomogeneousInPotential_zero {d : ℕ} (n : ℕ) :
    IsHomogeneousInPotential n (0 : InducedOrderMap d) :=
  fun _ _ _ ↦ by simp

/-- `extPointDensity` is `1`-homogeneous in the external potential `U`. -/
theorem isHomogeneousInPotential_extPointDensity {d : ℕ} (sig : Fin d → ℝ)
    (jP : (Fin d → ℝ) → Fin d → ℝ) :
    IsHomogeneousInPotential 1 (extPointDensity sig jP) := by
  intro c U x
  simp only [extPointDensity_apply, Pi.smul_apply, smul_eq_mul, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ by ring

/-- `extSlDensity` is `1`-homogeneous in the external potential `U` without differentiability
assumptions. -/
theorem isHomogeneousInPotential_extSlDensity {d : ℕ} (sig : Fin d → ℝ)
    (jS : (Fin d → ℝ) → Fin d → ℝ) (C : (Fin d → ℝ) → Fin d → Fin d → ℝ) :
    IsHomogeneousInPotential 1 (extSlDensity sig jS C) := by
  intro c U x
  simp only [extSlDensity_apply, Pi.smul_apply, smul_eq_mul, pow_one]
  have h1 : (∑ μ : Fin d, sig μ * jS x μ * (c * U x μ)) =
      c * ∑ μ : Fin d, sig μ * jS x μ * U x μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  have h2 : (∑ κ : Fin d, ∑ μ : Fin d,
        sig κ * sig μ * C x κ μ * fderiv ℝ (fun y ↦ c * U y μ) x (Pi.single κ 1)) =
      c * ∑ κ : Fin d, ∑ μ : Fin d,
        sig κ * sig μ * C x κ μ * fderiv ℝ (fun y ↦ U y μ) x (Pi.single κ 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    change sig κ * sig μ * C x κ μ * fderiv ℝ (c • fun y ↦ U y μ) x (Pi.single κ 1) = _
    rw [fderiv_const_smul_field c, Pi.smul_apply, smul_apply, smul_eq_mul]
    ring
  linarith

/-- An induced hierarchy `L : ℕ → InducedOrderMap d` truncates at order `N : ℕ` if `L n = 0` for
every `n > N`. -/
def TruncatesAtOrder {d : ℕ} (N : ℕ) (L : ℕ → InducedOrderMap d) : Prop :=
  ∀ n : ℕ, N < n → L n = 0

theorem truncatesAtOrder_def {d : ℕ} (N : ℕ) (L : ℕ → InducedOrderMap d) :
    TruncatesAtOrder N L = (∀ n : ℕ, N < n → L n = 0) := by rfl

@[simp, grind =]
theorem truncatesAtOrder_iff {d : ℕ} {N : ℕ} {L : ℕ → InducedOrderMap d} :
    TruncatesAtOrder N L ↔ ∀ n : ℕ, N < n → L n = 0 := by rfl

/-- An induced hierarchy `L : ℕ → InducedOrderMap d` has infinite induced order if arbitrarily
high nonzero orders `L n ≠ 0` occur. -/
def HasInfiniteInducedOrder {d : ℕ} (L : ℕ → InducedOrderMap d) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ L n ≠ 0

theorem hasInfiniteInducedOrder_def {d : ℕ} (L : ℕ → InducedOrderMap d) :
    HasInfiniteInducedOrder L = (∀ N : ℕ, ∃ n : ℕ, N < n ∧ L n ≠ 0) := by rfl

@[simp, grind =]
theorem hasInfiniteInducedOrder_iff {d : ℕ} {L : ℕ → InducedOrderMap d} :
    HasInfiniteInducedOrder L ↔ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ L n ≠ 0 := by rfl

/-- `HasInfiniteInducedOrder L` holds if and only if `L` fails to truncate at every finite order
`N : ℕ`. -/
theorem hasInfiniteInducedOrder_iff_forall_not_truncatesAtOrder {d : ℕ}
    {L : ℕ → InducedOrderMap d} :
    HasInfiniteInducedOrder L ↔ ∀ N : ℕ, ¬ TruncatesAtOrder N L := by
  simp only [hasInfiniteInducedOrder_iff, truncatesAtOrder_iff]
  push Not
  rfl

/-- Partial Bogoliubov--Epstein--Glaser total interaction density
`∑_{1 ≤ n ≤ M} (n!)⁻¹ * L n U x`. -/
def inducedPartialSum {d : ℕ} (M : ℕ) (L : ℕ → InducedOrderMap d)
    (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M, ((n.factorial : ℝ)⁻¹) * L n U x

theorem inducedPartialSum_def {d : ℕ} (M : ℕ) (L : ℕ → InducedOrderMap d) :
    inducedPartialSum M L =
      fun U x ↦ ∑ n ∈ Finset.Icc 1 M, ((n.factorial : ℝ)⁻¹) * L n U x := by rfl

@[simp, grind =]
theorem inducedPartialSum_apply {d : ℕ} (M : ℕ) (L : ℕ → InducedOrderMap d)
    (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    inducedPartialSum M L U x = ∑ n ∈ Finset.Icc 1 M, ((n.factorial : ℝ)⁻¹) * L n U x := by rfl

/-- Canonical spin-`0` induced hierarchy (`C = 0`): `L_1 = extSlDensity sig jS 0` and `L_n = 0`
for all `n ≠ 1`. -/
def spinZeroInducedTower {d : ℕ} (sig : Fin d → ℝ) (jS : (Fin d → ℝ) → Fin d → ℝ) :
    ℕ → InducedOrderMap d
  | 1 => extSlDensity sig jS 0
  | _ => 0

theorem spinZeroInducedTower_def {d : ℕ} (sig : Fin d → ℝ) (jS : (Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) :
    spinZeroInducedTower sig jS n = if n = 1 then extSlDensity sig jS 0 else 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m => rfl

@[simp, grind =]
theorem spinZeroInducedTower_one {d : ℕ} (sig : Fin d → ℝ) (jS : (Fin d → ℝ) → Fin d → ℝ) :
    spinZeroInducedTower sig jS 1 = extSlDensity sig jS 0 := by rfl

@[simp, grind =]
theorem spinZeroInducedTower_of_ne_one {d : ℕ} (sig : Fin d → ℝ)
    (jS : (Fin d → ℝ) → Fin d → ℝ) {n : ℕ} (hn : n ≠ 1) :
    spinZeroInducedTower sig jS n = 0 := by
  rw [spinZeroInducedTower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- **Spin-`0` unconditional linear truncation theorem**: when the superpotential `C` vanishes,
the pair vector vanishes identically (`extPairVector sig 0 = 0`), `spinZeroInducedTower` truncates
at order `1` with `n`-homogeneity at all orders `n ≥ 1`, and for every `M ≥ 1` the partial sum
`inducedPartialSum M (spinZeroInducedTower sig jS) (t • U) x` is strictly linear in `t`. -/
theorem spinZero_pair_tower_truncates_linear {d : ℕ} (sig : Fin d → ℝ)
    (jS : (Fin d → ℝ) → Fin d → ℝ) :
    extPairVector sig (0 : (Fin d → ℝ) → Fin d → Fin d → ℝ) = 0 ∧
      TruncatesAtOrder 1 (spinZeroInducedTower sig jS) ∧
      (∀ n : ℕ, 1 ≤ n → IsHomogeneousInPotential n (spinZeroInducedTower sig jS n)) ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (t : ℝ) (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ),
        inducedPartialSum M (spinZeroInducedTower sig jS) (t • U) x =
          t * extPointDensity sig jS U x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x κ
    simp [extPairVector_apply]
  · intro n hn
    exact spinZeroInducedTower_of_ne_one sig jS (by omega)
  · intro n _
    by_cases h1 : n = 1
    · subst h1
      rw [spinZeroInducedTower_one]
      exact isHomogeneousInPotential_extSlDensity sig jS 0
    · rw [spinZeroInducedTower_of_ne_one sig jS h1]
      exact isHomogeneousInPotential_zero n
  · intro M hM t U x
    rw [inducedPartialSum_apply, Finset.sum_eq_single 1]
    · simp [spinZeroInducedTower_one, extSlDensity_apply, extPointDensity_apply, Finset.mul_sum,
        mul_left_comm, mul_assoc]
    · intro n _ hn
      rw [spinZeroInducedTower_of_ne_one sig jS hn]
      simp
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) hmem

/-- **Quadratic truncation degree theorem**: if `L` truncates at order `2` with `1`-homogeneous
`L 1` and `2`-homogeneous `L 2`, then for every cutoff `M ≥ 2`, the coupling evaluation
`t ↦ inducedPartialSum M L (t • U) x` equals `t * L 1 U x + (t ^ 2 / 2) * L 2 U x`. -/
theorem inducedPartialSum_eq_quadratic_of_truncatesAtOrder_two {d : ℕ}
    {L : ℕ → InducedOrderMap d} (htrunc : TruncatesAtOrder 2 L)
    (h1 : IsHomogeneousInPotential 1 (L 1)) (h2 : IsHomogeneousInPotential 2 (L 2))
    {M : ℕ} (hM : 2 ≤ M) (t : ℝ) (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    inducedPartialSum M L (t • U) x = t * L 1 U x + (t ^ 2 / 2) * L 2 U x := by
  rw [inducedPartialSum_apply]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 M := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by decide), h1 t U x, h2 t U x]
    norm_num [Nat.factorial]
    ring
  · intro n _ hn
    have hgt : 2 < n := by
      rw [Finset.mem_Icc] at *
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    rw [htrunc n hgt]
    simp

/-- **Unbounded polynomial degree theorem**: if `HasInfiniteInducedOrder L` holds and each `L n`
(`n ≥ 1`) is `n`-homogeneous in `U`, then for every degree bound `D : ℕ`, there exist `n > D`,
potential `U`, and point `x` such that `L n U x ≠ 0` and `t ↦ L n (t • U) x` is the nonzero
degree-`n` monomial `L n U x * t ^ n`. -/
theorem exists_monomial_gt_degree_of_hasInfiniteInducedOrder {d : ℕ}
    {L : ℕ → InducedOrderMap d} (hinf : HasInfiniteInducedOrder L)
    (hhom : ∀ n : ℕ, 1 ≤ n → IsHomogeneousInPotential n (L n)) (D : ℕ) :
    ∃ (n : ℕ), D < n ∧ ∃ (U : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ),
      L n U x ≠ 0 ∧ ∀ t : ℝ, L n (t • U) x = L n U x * t ^ n := by
  obtain ⟨n, hn, hne⟩ := hinf D
  have hn1 : 1 ≤ n := by omega
  have hex : ∃ U x, L n U x ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun U ↦ funext fun x ↦ h U x)
  obtain ⟨U, x, hUx⟩ := hex
  refine ⟨n, hn, U, x, hUx, fun t ↦ ?_⟩
  rw [hhom n hn1 t U x, mul_comm]

end InducedTower

/-! ### 3. Free Massive Spin-`s` Currents and the Higher-Order Pair Conjecture -/

section ExternalPotentialConjecture

/-- Mostly-minus 4D Minkowski signature weights `![1, -1, -1, -1]`. -/
def minkowskiSig : Fin 4 → ℝ := ![1, -1, -1, -1]

theorem minkowskiSig_def : minkowskiSig = ![1, -1, -1, -1] := by rfl

@[simp, grind =] theorem minkowskiSig_zero : minkowskiSig 0 = 1 := by rfl
@[simp, grind =] theorem minkowskiSig_one : minkowskiSig 1 = -1 := by rfl
@[simp, grind =] theorem minkowskiSig_two : minkowskiSig 2 = -1 := by rfl
@[simp, grind =] theorem minkowskiSig_three : minkowskiSig 3 = -1 := by rfl

/-- Unit spacelike string direction `e · e = -1` in 4D Minkowski signature `(+, -, -, -)`. -/
def IsUnitSpacelikeDir (e : Fin 4 → ℝ) : Prop :=
  (∑ μ : Fin 4, minkowskiSig μ * e μ ^ 2) = -1

theorem isUnitSpacelikeDir_def (e : Fin 4 → ℝ) :
    IsUnitSpacelikeDir e = ((∑ μ : Fin 4, minkowskiSig μ * e μ ^ 2) = -1) := by rfl

@[simp, grind =]
theorem isUnitSpacelikeDir_iff {e : Fin 4 → ℝ} :
    IsUnitSpacelikeDir e ↔ (∑ μ : Fin 4, minkowskiSig μ * e μ ^ 2) = -1 := by rfl

/-- The third spatial basis vector `![0, 0, 0, 1]` is a unit spacelike direction. -/
theorem isUnitSpacelikeDir_e3 : IsUnitSpacelikeDir ![0, 0, 0, 1] := by
  rw [isUnitSpacelikeDir_iff, Fin.sum_univ_four]
  norm_num

/-- Canonical 4D Fierz--Pauli wave-equation predicate for a smooth complex symmetric rank-`s`
tensor field `Φ : (Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ` of mass `m` (symmetric, Klein--Gordon
`(□ + m^2) Φ = 0`, divergence-free, and traceless). -/
def IsSpinSFreeField (s : ℕ) (m : ℝ) (Φ : (Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) : Prop :=
  (∀ idx, ContDiff ℝ ∞ (fun x ↦ Φ x idx)) ∧
    (∀ x (σ : Equiv.Perm (Fin s)) idx, Φ x (idx ∘ σ) = Φ x idx) ∧
    (∀ x idx,
      (∑ μ : Fin 4, (minkowskiSig μ : ℂ) *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Φ w idx) z (Pi.single μ (1 : ℝ)))
          x (Pi.single μ (1 : ℝ))) + (m ^ 2 : ℂ) * Φ x idx = 0) ∧
    (∀ (i : Fin s) x idx,
      (∑ μ : Fin 4, (minkowskiSig μ : ℂ) *
        fderiv ℝ (fun y ↦ Φ y (Function.update idx i μ)) x (Pi.single μ (1 : ℝ))) = 0) ∧
    (∀ (i j : Fin s), i ≠ j → ∀ x idx,
      (∑ μ : Fin 4, (minkowskiSig μ : ℂ) *
        Φ x (Function.update (Function.update idx i μ) j μ)) = 0)

theorem isSpinSFreeField_def (s : ℕ) (m : ℝ) (Φ : (Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) :
    IsSpinSFreeField s m Φ =
      ((∀ idx, ContDiff ℝ ∞ (fun x ↦ Φ x idx)) ∧
        (∀ x (σ : Equiv.Perm (Fin s)) idx, Φ x (idx ∘ σ) = Φ x idx) ∧
        (∀ x idx,
          (∑ μ : Fin 4, (minkowskiSig μ : ℂ) *
            fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Φ w idx) z (Pi.single μ (1 : ℝ)))
              x (Pi.single μ (1 : ℝ))) + (m ^ 2 : ℂ) * Φ x idx = 0) ∧
        (∀ (i : Fin s) x idx,
          (∑ μ : Fin 4, (minkowskiSig μ : ℂ) *
            fderiv ℝ (fun y ↦ Φ y (Function.update idx i μ)) x (Pi.single μ (1 : ℝ))) = 0) ∧
        (∀ (i j : Fin s), i ≠ j → ∀ x idx,
          (∑ μ : Fin 4, (minkowskiSig μ : ℂ) *
            Φ x (Function.update (Function.update idx i μ) j μ)) = 0)) := by rfl

@[simp, grind =]
theorem isSpinSFreeField_iff {s : ℕ} {m : ℝ} {Φ : (Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ} :
    IsSpinSFreeField s m Φ ↔
      (∀ idx, ContDiff ℝ ∞ (fun x ↦ Φ x idx)) ∧
        (∀ x (σ : Equiv.Perm (Fin s)) idx, Φ x (idx ∘ σ) = Φ x idx) ∧
        (∀ x idx,
          (∑ μ : Fin 4, (minkowskiSig μ : ℂ) *
            fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Φ w idx) z (Pi.single μ (1 : ℝ)))
              x (Pi.single μ (1 : ℝ))) + (m ^ 2 : ℂ) * Φ x idx = 0) ∧
        (∀ (i : Fin s) x idx,
          (∑ μ : Fin 4, (minkowskiSig μ : ℂ) *
            fderiv ℝ (fun y ↦ Φ y (Function.update idx i μ)) x (Pi.single μ (1 : ℝ))) = 0) ∧
        (∀ (i j : Fin s), i ≠ j → ∀ x idx,
          (∑ μ : Fin 4, (minkowskiSig μ : ℂ) *
            Φ x (Function.update (Function.update idx i μ) j μ)) = 0) := by rfl

/-- Canonical positive-charge point-local bilinear current of a complex rank-`s` tensor field on
4D Minkowski spacetime `(+, -, -, -)`. -/
def spinSPointCurrent (s : ℕ) (Φ : (Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ)
    (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ idx : Fin s → Fin 4, (∏ r : Fin s, -minkowskiSig (idx r)) *
    (Complex.I *
      (starRingEnd ℂ (Φ x idx) * fderiv ℝ (fun y ↦ Φ y idx) x (Pi.single μ (1 : ℝ)) -
        starRingEnd ℂ (fderiv ℝ (fun y ↦ Φ y idx) x (Pi.single μ (1 : ℝ))) * Φ x idx)).re

theorem spinSPointCurrent_def (s : ℕ) (Φ : (Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) :
    spinSPointCurrent s Φ = fun x μ ↦
      ∑ idx : Fin s → Fin 4, (∏ r : Fin s, -minkowskiSig (idx r)) *
        (Complex.I *
          (starRingEnd ℂ (Φ x idx) * fderiv ℝ (fun y ↦ Φ y idx) x (Pi.single μ (1 : ℝ)) -
            starRingEnd ℂ (fderiv ℝ (fun y ↦ Φ y idx) x (Pi.single μ (1 : ℝ))) *
              Φ x idx)).re := by rfl

@[simp, grind =]
theorem spinSPointCurrent_apply (s : ℕ) (Φ : (Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ)
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    spinSPointCurrent s Φ x μ =
      ∑ idx : Fin s → Fin 4, (∏ r : Fin s, -minkowskiSig (idx r)) *
        (Complex.I *
          (starRingEnd ℂ (Φ x idx) * fderiv ℝ (fun y ↦ Φ y idx) x (Pi.single μ (1 : ℝ)) -
            starRingEnd ℂ (fderiv ℝ (fun y ↦ Φ y idx) x (Pi.single μ (1 : ℝ))) *
              Φ x idx)).re := by rfl

/-- Predicate expressing that `(jS, C, L, T₂, S)` forms an Epstein--Glaser time-ordered
external-potential `(L, V_μ)` pair realization for integer spin `s` and mass `m` on 4D Minkowski
spacetime, with quadratic truncation at `s = 1` and infinite induced order for `s > 1`. -/
def IsCausalPairRealization (s : ℕ) (m : ℝ)
    (jS : (Fin 4 → ℝ) → ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (C : (Fin 4 → ℝ) → ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) →
      (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (L : (Fin 4 → ℝ) → ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) → ℕ → InducedOrderMap 4)
    (T₂ : ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) →
      ((Fin 4 → ℝ) → ℝ) →ₗ[ℝ] ((Fin 4 → ℝ) → ℝ) →ₗ[ℝ] ℂ)
    (S : (Fin 4 → ℝ) → ℕ → ((Fin 4 → ℝ) → Fin 4 → ℝ) →
      ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) → ℂ) : Prop :=
  (∀ e Φ, IsUnitSpacelikeDir e → IsSpinSFreeField s m Φ →
    (∀ x, sigDivergence minkowskiSig (jS e Φ) x = 0) ∧
    (∀ x μ, spinSPointCurrent s Φ x μ = jS e Φ x μ +
      ∑ κ : Fin 4, minkowskiSig κ *
        fderiv ℝ (fun y ↦ C e Φ y κ μ) x (Pi.single κ (1 : ℝ))) ∧
    L e Φ 0 = 0 ∧
    L e Φ 1 = extSlDensity minkowskiSig (jS e Φ) (C e Φ) ∧
    (∀ n : ℕ, 1 ≤ n → IsHomogeneousInPotential n (L e Φ n)) ∧
    (∀ (n : ℕ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ),
      1 ≤ n → (∀ μ, x ∉ tsupport (fun y ↦ U y μ)) → L e Φ n U x = 0)) ∧
  (∀ Φ, IsSpinSFreeField s m Φ →
    (∀ f₁ f₂, T₂ Φ f₁ f₂ = T₂ Φ f₂ f₁) ∧
    (∀ e U₁ U₂, IsUnitSpacelikeDir e →
      (∀ μ, ContDiff ℝ ∞ (fun y ↦ U₁ y μ) ∧ HasCompactSupport (fun y ↦ U₁ y μ)) →
      (∀ μ, ContDiff ℝ ∞ (fun y ↦ U₂ y μ) ∧ HasCompactSupport (fun y ↦ U₂ y μ)) →
      (∀ μ ν, Disjoint (tsupport (fun y ↦ U₁ y μ)) (tsupport (fun y ↦ U₂ y ν))) →
      T₂ Φ (L e Φ 1 U₁) (L e Φ 1 U₂) =
        T₂ Φ (extPointDensity minkowskiSig (spinSPointCurrent s Φ) U₁)
          (extPointDensity minkowskiSig (spinSPointCurrent s Φ) U₂))) ∧
  (∀ Φ U, IsSpinSFreeField s m Φ →
    (∀ μ, ContDiff ℝ ∞ (fun y ↦ U y μ) ∧ HasCompactSupport (fun y ↦ U y μ)) →
    (∀ e, IsUnitSpacelikeDir e →
      S e 0 U Φ = 1 ∧
      S e 1 U Φ = Complex.I * ((∫ x : Fin 4 → ℝ, L e Φ 1 U x : ℝ) : ℂ) ∧
      S e 2 U Φ = -(1 / 2 : ℂ) * T₂ Φ (L e Φ 1 U) (L e Φ 1 U) +
        (Complex.I / 2) * ((∫ x : Fin 4 → ℝ, L e Φ 2 U x : ℝ) : ℂ)) ∧
    (∀ n e₁ e₂, IsUnitSpacelikeDir e₁ → IsUnitSpacelikeDir e₂ →
      S e₁ n U Φ = S e₂ n U Φ)) ∧
  (s = 1 →
    (∀ e Φ, IsUnitSpacelikeDir e → IsSpinSFreeField s m Φ →
      TruncatesAtOrder 2 (L e Φ)) ∧
    ∃ Φ, IsSpinSFreeField s m Φ ∧ spinSPointCurrent s Φ ≠ 0 ∧
      ∀ e, IsUnitSpacelikeDir e → L e Φ 2 ≠ 0) ∧
  (1 < s →
    ∃ Φ, IsSpinSFreeField s m Φ ∧ spinSPointCurrent s Φ ≠ 0 ∧
      ∀ e, IsUnitSpacelikeDir e → HasInfiniteInducedOrder (L e Φ))

theorem isCausalPairRealization_iff {s : ℕ} {m : ℝ}
    {jS : (Fin 4 → ℝ) → ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    {C : (Fin 4 → ℝ) → ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) →
      (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {L : (Fin 4 → ℝ) → ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) → ℕ → InducedOrderMap 4}
    {T₂ : ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) →
      ((Fin 4 → ℝ) → ℝ) →ₗ[ℝ] ((Fin 4 → ℝ) → ℝ) →ₗ[ℝ] ℂ}
    {S : (Fin 4 → ℝ) → ℕ → ((Fin 4 → ℝ) → Fin 4 → ℝ) →
      ((Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) → ℂ} :
    IsCausalPairRealization s m jS C L T₂ S ↔
      (∀ e Φ, IsUnitSpacelikeDir e → IsSpinSFreeField s m Φ →
        (∀ x, sigDivergence minkowskiSig (jS e Φ) x = 0) ∧
        (∀ x μ, spinSPointCurrent s Φ x μ = jS e Φ x μ +
          ∑ κ : Fin 4, minkowskiSig κ *
            fderiv ℝ (fun y ↦ C e Φ y κ μ) x (Pi.single κ (1 : ℝ))) ∧
        L e Φ 0 = 0 ∧
        L e Φ 1 = extSlDensity minkowskiSig (jS e Φ) (C e Φ) ∧
        (∀ n : ℕ, 1 ≤ n → IsHomogeneousInPotential n (L e Φ n)) ∧
        (∀ (n : ℕ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ),
          1 ≤ n → (∀ μ, x ∉ tsupport (fun y ↦ U y μ)) → L e Φ n U x = 0)) ∧
      (∀ Φ, IsSpinSFreeField s m Φ →
        (∀ f₁ f₂, T₂ Φ f₁ f₂ = T₂ Φ f₂ f₁) ∧
        (∀ e U₁ U₂, IsUnitSpacelikeDir e →
          (∀ μ, ContDiff ℝ ∞ (fun y ↦ U₁ y μ) ∧ HasCompactSupport (fun y ↦ U₁ y μ)) →
          (∀ μ, ContDiff ℝ ∞ (fun y ↦ U₂ y μ) ∧ HasCompactSupport (fun y ↦ U₂ y μ)) →
          (∀ μ ν, Disjoint (tsupport (fun y ↦ U₁ y μ)) (tsupport (fun y ↦ U₂ y ν))) →
          T₂ Φ (L e Φ 1 U₁) (L e Φ 1 U₂) =
            T₂ Φ (extPointDensity minkowskiSig (spinSPointCurrent s Φ) U₁)
              (extPointDensity minkowskiSig (spinSPointCurrent s Φ) U₂))) ∧
      (∀ Φ U, IsSpinSFreeField s m Φ →
        (∀ μ, ContDiff ℝ ∞ (fun y ↦ U y μ) ∧ HasCompactSupport (fun y ↦ U y μ)) →
        (∀ e, IsUnitSpacelikeDir e →
          S e 0 U Φ = 1 ∧
          S e 1 U Φ = Complex.I * ((∫ x : Fin 4 → ℝ, L e Φ 1 U x : ℝ) : ℂ) ∧
          S e 2 U Φ = -(1 / 2 : ℂ) * T₂ Φ (L e Φ 1 U) (L e Φ 1 U) +
            (Complex.I / 2) * ((∫ x : Fin 4 → ℝ, L e Φ 2 U x : ℝ) : ℂ)) ∧
        (∀ n e₁ e₂, IsUnitSpacelikeDir e₁ → IsUnitSpacelikeDir e₂ →
          S e₁ n U Φ = S e₂ n U Φ)) ∧
      (s = 1 →
        (∀ e Φ, IsUnitSpacelikeDir e → IsSpinSFreeField s m Φ →
          TruncatesAtOrder 2 (L e Φ)) ∧
        ∃ Φ, IsSpinSFreeField s m Φ ∧ spinSPointCurrent s Φ ≠ 0 ∧
          ∀ e, IsUnitSpacelikeDir e → L e Φ 2 ≠ 0) ∧
      (1 < s →
        ∃ Φ, IsSpinSFreeField s m Φ ∧ spinSPointCurrent s Φ ≠ 0 ∧
          ∀ e, IsUnitSpacelikeDir e → HasInfiniteInducedOrder (L e Φ)) := by rfl

/-- **Schroer's external-potential `(L, V_μ)` pair conjecture** (B. Schroer, *Nucl. Phys. B* 941
(2019), 91--144; cf. G. Velo and D. Zwanziger, *Phys. Rev.* 186 (1969), 1337--1351): for every
integer spin `s ≥ 1` and mass `m > 0`, the Epstein--Glaser time-ordered external-potential
coupling of the massive spin-`s` conserved current `spinSPointCurrent s Φ` admits a causal pair
realization `IsCausalPairRealization s m jS C L T₂ S` (truncating at quadratic order when `s = 1`
and having infinite induced order when `s > 1`). -/
def ExternalPotentialPairConjecture : Prop :=
  ∀ (s : ℕ), 1 ≤ s → ∀ (m : ℝ), 0 < m →
    ∃ jS C L T₂ S, IsCausalPairRealization s m jS C L T₂ S

theorem externalPotentialPairConjecture_def :
    ExternalPotentialPairConjecture =
      (∀ (s : ℕ), 1 ≤ s → ∀ (m : ℝ), 0 < m →
        ∃ jS C L T₂ S, IsCausalPairRealization s m jS C L T₂ S) := by rfl

@[simp, grind =]
theorem externalPotentialPairConjecture_iff :
    ExternalPotentialPairConjecture ↔
      ∀ (s : ℕ), 1 ≤ s → ∀ (m : ℝ), 0 < m →
        ∃ jS C L T₂ S, IsCausalPairRealization s m jS C L T₂ S := by rfl

/-- Conditional spin-`1` corollary of `ExternalPotentialPairConjecture`: for any mass `m > 0` and
unit spacelike string direction `e`, there exist an on-shell spin-`1` state `Φ` and induced
sequence `Le : ℕ → InducedOrderMap 4` with `Le 2 ≠ 0` whose partial sum at every cutoff `M ≥ 2` is
an exact quadratic polynomial in the potential amplitude `t`. -/
theorem externalPotentialPair_s1_quadratic_of_conjecture
    (hconj : ExternalPotentialPairConjecture) {m : ℝ} (hm : 0 < m)
    {e : Fin 4 → ℝ} (he : IsUnitSpacelikeDir e) :
    ∃ (Φ : (Fin 4 → ℝ) → (Fin 1 → Fin 4) → ℂ) (Le : ℕ → InducedOrderMap 4),
      IsSpinSFreeField 1 m Φ ∧ spinSPointCurrent 1 Φ ≠ 0 ∧
        TruncatesAtOrder 2 Le ∧ Le 2 ≠ 0 ∧
        ∀ {M : ℕ}, 2 ≤ M → ∀ (t : ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ),
          inducedPartialSum M Le (t • U) x = t * Le 1 U x + (t ^ 2 / 2) * Le 2 U x := by
  rw [externalPotentialPairConjecture_iff] at hconj
  obtain ⟨jS, C, L, T₂, S, hreal⟩ := hconj 1 le_rfl m hm
  rw [isCausalPairRealization_iff] at hreal
  obtain ⟨htower, _, _, hs1, _⟩ := hreal
  obtain ⟨htrunc_all, Φ, hΦ, hjne, hL2ne⟩ := hs1 rfl
  have hhom := (htower e Φ he hΦ).2.2.2.2.1
  refine ⟨Φ, L e Φ, hΦ, hjne, htrunc_all e Φ he hΦ, hL2ne e he, fun hM t U x ↦ ?_⟩
  exact inducedPartialSum_eq_quadratic_of_truncatesAtOrder_two
    (htrunc_all e Φ he hΦ) (hhom 1 le_rfl) (hhom 2 (by decide)) hM t U x

/-- Conditional higher-spin (`s > 1`) corollary of `ExternalPotentialPairConjecture`: for any
integer spin `s > 1`, mass `m > 0`, unit spacelike direction `e`, and degree bound `D : ℕ`, there
exist an on-shell spin-`s` state `Φ`, an induced sequence `Le`, an order `n > D`, potential `U`,
and point `x` where `t ↦ Le n (t • U) x` is a nonzero monomial of degree `n > D`. -/
theorem externalPotentialPair_higherSpin_unbounded_of_conjecture
    (hconj : ExternalPotentialPairConjecture) {s : ℕ} (hs : 1 < s) {m : ℝ} (hm : 0 < m)
    {e : Fin 4 → ℝ} (he : IsUnitSpacelikeDir e) (D : ℕ) :
    ∃ (Φ : (Fin 4 → ℝ) → (Fin s → Fin 4) → ℂ) (Le : ℕ → InducedOrderMap 4) (n : ℕ),
      D < n ∧ IsSpinSFreeField s m Φ ∧ spinSPointCurrent s Φ ≠ 0 ∧
        HasInfiniteInducedOrder Le ∧
        ∃ (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ),
          Le n U x ≠ 0 ∧ ∀ t : ℝ, Le n (t • U) x = Le n U x * t ^ n := by
  rw [externalPotentialPairConjecture_iff] at hconj
  obtain ⟨jS, C, L, T₂, S, hreal⟩ := hconj s (by omega) m hm
  rw [isCausalPairRealization_iff] at hreal
  obtain ⟨htower, _, _, _, hsgt⟩ := hreal
  obtain ⟨Φ, hΦ, hjne, hinf⟩ := hsgt hs
  have hhom := (htower e Φ he hΦ).2.2.2.2.1
  obtain ⟨n, hn, U, x, hUx, hmon⟩ :=
    exists_monomial_gt_degree_of_hasInfiniteInducedOrder (hinf e he) hhom D
  exact ⟨Φ, L e Φ, n, hn, hΦ, hjne, hinf e he, U, x, hUx, hmon⟩

end ExternalPotentialConjecture

end CausalPerturbation

end
