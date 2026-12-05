module

public import PaperLib.NumberTheory.LocalField.LocalFourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Nonarchimedean Logarithmic Fourier Distribution (Section B.4.3)

Nonarchimedean local-field theory of Section B.4.3: the normalized logarithmic absolute value
$\log |x|_v / \log q_v$, multiplicative left-translation $\rho_v(g, f)(x) = f(g^{-1} x)$,
one-dimensional local Fourier transform and its self-dual additive Haar measure, integrability of
$(\log |\cdot|_v / \log q_v) \cdot g$ for $g \in C_c^\infty(F_v)$, the equivariance and punctured
evaluation of $f \mapsto \int_{F_v} (\log |x|_v / \log q_v) (\mathcal{F}_{\psi,\nu} f)(x)\,d\nu(x)$,
uniqueness among continuous kernels vanishing at $1$, and specialization to finite places of number
fields.

## Main declarations

* `TauCeti.HeckeAnalytic.localLogNormQuot`, `TauCeti.HeckeAnalytic.localLogNormQuot_def`,
  `TauCeti.HeckeAnalytic.localLogNormQuot_zero`, `TauCeti.HeckeAnalytic.localLogNormQuot_one`,
  `TauCeti.HeckeAnalytic.localLogNormQuot_mul`, `TauCeti.HeckeAnalytic.localLogNormQuot_coe_units`,
  `TauCeti.HeckeAnalytic.localLogNormQuot_eq_neg_of_mem_valuationSphere`,
  `TauCeti.HeckeAnalytic.continuousOn_localLogNormQuot`
* `TauCeti.HeckeAnalytic.localMulAction`, `TauCeti.HeckeAnalytic.localMulAction_def`,
  `TauCeti.HeckeAnalytic.localMulAction_one`, `TauCeti.HeckeAnalytic.localMulAction_mul`,
  `TauCeti.HeckeAnalytic.localMulAction_mem_localSchwartz`,
  `TauCeti.HeckeAnalytic.localMulAction_mem_puncturedLocalSchwartz`,
  `TauCeti.HeckeAnalytic.localMulAction_zero_apply`
* `TauCeti.HeckeAnalytic.localFourier1D`, `TauCeti.HeckeAnalytic.localFourier1DInv`,
  `TauCeti.HeckeAnalytic.localFourier1D_localMulAction`,
  `TauCeti.HeckeAnalytic.IsSelfDualAddHaar`, `TauCeti.HeckeAnalytic.exists_isSelfDualAddHaar`,
  `TauCeti.HeckeAnalytic.measureReal_valuationBall_of_isSelfDualAddHaar`,
  `TauCeti.HeckeAnalytic.isSelfDualAddHaar_unique`
* `TauCeti.HeckeAnalytic.integrable_localLogNormQuot_mul_of_mem_localSchwartz`,
  `TauCeti.HeckeAnalytic.localLogFourierPairing`,
  `TauCeti.HeckeAnalytic.localLogFourierPairing_def`,
  `TauCeti.HeckeAnalytic.localLogFourierPairing_localMulAction`,
  `TauCeti.HeckeAnalytic.localLogFourierPairing_indicator_valuationSphere_zero`,
  `TauCeti.HeckeAnalytic.localLogFourierPairing_of_mem_puncturedLocalSchwartz`,
  `TauCeti.HeckeAnalytic.localLogFourierPairing_of_mem_puncturedLocalSchwartz_localMulHaar`,
  `TauCeti.HeckeAnalytic.eq_localLogNormQuot_of_pairing_eq`
* `TauCeti.HeckeAnalytic.normalizedAbsoluteValue_adicCompletion_eq_norm`,
  `TauCeti.HeckeAnalytic.localLogNormQuot_adicCompletion`,
  `TauCeti.HeckeAnalytic.localLogFourierPairing_adicCompletion_localMulAction`,
  `TauCeti.HeckeAnalytic.localLogFourierPairing_adicCompletion_of_mem_puncturedLocalSchwartz`,
  `TauCeti.HeckeAnalytic.localLogFourierPairing_adicCompletion_of_mem_puncturedLocalSchwartz_haar`

## Source correspondence

* Nonarchimedean local-field logarithmic Fourier pairing, equivariance, punctured evaluation,
  uniqueness, and number-field finite-place specialization (Proposition B.4.3.1).
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal NNRat NumberField Pointwise WithZero

namespace TauCeti.HeckeAnalytic

/-! ### Normalized Logarithmic Absolute Value -/

section LocalLogNormQuot
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Normalized logarithmic absolute value $\log |x|_K / \log q_K \in \mathbb{C}$ on a
nonarchimedean local field $K$, where $q_K = |\kappa_K|$. -/
noncomputable def localLogNormQuot (x : K) : ℂ :=
  ((Real.log (normalizedAbsoluteValue K x : ℝ) / Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ)

/-- Definitional formula for `localLogNormQuot`. -/
theorem localLogNormQuot_def (x : K) : localLogNormQuot K x =
    ((Real.log (normalizedAbsoluteValue K x : ℝ) / Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) := rfl

private lemma one_lt_residueCard_real : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma log_residueCard_pos : 0 < Real.log (Nat.card 𝓀[K] : ℝ) :=
  Real.log_pos (one_lt_residueCard_real K)

/-- At $0$, the totalized logarithm gives `localLogNormQuot K 0 = 0`. -/
@[simp, grind =] theorem localLogNormQuot_zero : localLogNormQuot K 0 = 0 := by
  simp [localLogNormQuot]

/-- At $1$, `localLogNormQuot K 1 = 0`. -/
@[simp, grind =] theorem localLogNormQuot_one : localLogNormQuot K 1 = 0 := by
  simp [localLogNormQuot]

/-- On units $u \in K^\times$, `localLogNormQuot K u = -v_K(u)`. -/
theorem localLogNormQuot_coe_units (u : Kˣ) :
    localLogNormQuot K (u : K) = -((normalizedValuation K u).toAdd : ℂ) := by
  rw [localLogNormQuot_def, normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast,
    Real.log_zpow, mul_div_cancel_right₀ _ (log_residueCard_pos K).ne']; push_cast; rfl

/-- Multiplicativity of `localLogNormQuot` on nonzero elements of $K$. -/
theorem localLogNormQuot_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    localLogNormQuot K (x * y) = localLogNormQuot K x + localLogNormQuot K y := by
  let ux : Kˣ := Units.mk0 x hx; let uy : Kˣ := Units.mk0 y hy
  rw [show x * y = ((ux * uy : Kˣ) : K) from rfl, localLogNormQuot_coe_units,
    show x = (ux : K) from rfl, show y = (uy : K) from rfl, localLogNormQuot_coe_units,
    localLogNormQuot_coe_units, map_mul, toAdd_mul]; push_cast; ring

/-- On the valuation sphere $S_K(n)$, `localLogNormQuot K` takes the constant value $-n$. -/
theorem localLogNormQuot_eq_neg_of_mem_valuationSphere {n : ℤ} {x : K}
    (hx : x ∈ valuationSphere K n) : localLogNormQuot K x = -(n : ℂ) := by
  rw [localLogNormQuot_def, mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hx,
    NNRat.cast_zpow, NNRat.cast_natCast, Real.log_zpow,
    mul_div_cancel_right₀ _ (log_residueCard_pos K).ne']; push_cast; rfl

private lemma valuationBall_antitone : Antitone (valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

private lemma isOpen_valuationBall (n : ℤ) : IsOpen (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ n ▸ Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Kˣ).ne_zero)

private lemma isCompact_valuationBall (n : ℤ) : IsCompact (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

private lemma isOpen_valuationSphere (n : ℤ) : IsOpen (valuationSphere K n) := by
  rw [valuationSphere_eq_sdiff]
  exact (isOpen_valuationBall K n).sdiff (isCompact_valuationBall K (n + 1)).isClosed

private lemma isCompact_valuationSphere (n : ℤ) : IsCompact (valuationSphere K n) := by
  rw [valuationSphere_eq_sdiff]
  exact (isCompact_valuationBall K n).diff (isOpen_valuationBall K (n + 1))

private lemma normalizedValuationWithZero_eq_exp_mk0 {x : K} (hx : x ≠ 0) :
    normalizedValuationWithZero K x =
      WithZero.exp (normalizedValuation K (Units.mk0 x hx)).toAdd := by
  have hc := normalizedValuationWithZero_coe (Units.mk0 x hx)
  rwa [Units.val_mk0, ← ofAdd_toAdd (normalizedValuation K _), ← WithZero.exp_eq_coe_ofAdd] at hc

private lemma exists_valuationBall_subset_of_mem_nhds_zero {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ n : ℤ, valuationBall K n ⊆ U := by
  let e : (Fin 1 → K) ≃L[K] K := ContinuousLinearEquiv.funUnique (Fin 1) K K
  obtain ⟨n, hn⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero
    (e.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
  exact ⟨n, fun x hx ↦ by
    simpa [e] using hn (show e.symm x ∈ (localLatticeBox K 1 n : Set (Fin 1 → K)) by
      rw [SetLike.mem_coe, mem_localLatticeBox_iff]; intro _; exact hx)⟩

/-- `localLogNormQuot K` is locally constant, hence continuous, on $K \setminus \{0\}$. -/
theorem continuousOn_localLogNormQuot : ContinuousOn (localLogNormQuot K) {x : K | x ≠ 0} := by
  intro x hx; apply ContinuousAt.continuousWithinAt
  set n : ℤ := (normalizedValuation K (Units.mk0 x hx)).toAdd
  have hx_mem : x ∈ valuationSphere K n := by
    rw [mem_valuationSphere_iff_normalizedAbsoluteValue_eq,
      normalizedAbsoluteValue_apply_ne_zero x hx]
  exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
    ((isOpen_valuationSphere K n).mem_nhds hx_mem)
    fun _ hy ↦ (localLogNormQuot_eq_neg_of_mem_valuationSphere K hy).symm)

private lemma valuationBall_sdiff_zero_eq_iUnion (n : ℤ) :
    valuationBall K n \ {0} = ⋃ j : ℕ, valuationSphere K (n + j) := by
  ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion, mem_valuationBall_iff,
    mem_valuationSphere_iff]
  refine ⟨fun ⟨hx_ball, hx0⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · have hx_le := hx_ball.resolve_left hx0
    rw [normalizedValuationWithZero_eq_exp_mk0 K hx0, WithZero.exp_le_exp] at hx_le
    refine ⟨((normalizedValuation K (Units.mk0 x hx0)).toAdd - n).toNat, ?_⟩
    rw [normalizedValuationWithZero_eq_exp_mk0 K hx0, WithZero.exp_inj]; omega
  · have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hj; exact WithZero.exp_ne_zero hj.symm
    exact ⟨Or.inr (hj ▸ WithZero.exp_le_exp.mpr (by omega)), hx0⟩

private lemma pairwiseDisjoint_valuationSphere_shift (n : ℤ) :
    Pairwise (Function.onFun Disjoint fun j : ℕ ↦ valuationSphere K (n + j)) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦
    hij (by have h := WithZero.exp_injective (hxi.symm.trans hxj); omega)

end LocalLogNormQuot

/-! ### Multiplicative Left-Translation Action -/

section LocalMulAction
variable {K : Type*} [Field K]

/-- Multiplicative left-translation action $\rho(g, f)(x) = f(g^{-1} x)$ of $K^\times$. -/
def localMulAction (g : Kˣ) (f : K → ℂ) : K → ℂ := fun x ↦ f (((g⁻¹ : Kˣ) : K) * x)

/-- Definitional formula for `localMulAction`. -/
theorem localMulAction_def (g : Kˣ) (f : K → ℂ) :
    localMulAction g f = fun x ↦ f (((g⁻¹ : Kˣ) : K) * x) := rfl

@[simp, grind =] theorem localMulAction_apply (g : Kˣ) (f : K → ℂ) (x : K) :
    localMulAction g f x = f (((g⁻¹ : Kˣ) : K) * x) := rfl

/-- The identity unit acts trivially under `localMulAction`. -/
@[simp, grind =] theorem localMulAction_one (f : K → ℂ) : localMulAction (1 : Kˣ) f = f := by
  ext x; simp [localMulAction]

/-- `localMulAction` is a left group action of $K^\times$. -/
@[simp, grind =] theorem localMulAction_mul (g h : Kˣ) (f : K → ℂ) :
    localMulAction (g * h) f = localMulAction g (localMulAction h f) := by
  ext x; simp [localMulAction, mul_assoc]

/-- Evaluating `localMulAction g f` at $0$ fixes $f(0)$. -/
@[grind =] theorem localMulAction_zero_apply (g : Kˣ) (f : K → ℂ) :
    localMulAction g f 0 = f 0 := by simp [localMulAction]

section LocalMulActionSchwartz
variable [TopologicalSpace K] [IsTopologicalRing K]

/-- `localMulAction g` preserves the Schwartz--Bruhat space $C_c^\infty(K)$. -/
theorem localMulAction_mem_localSchwartz (g : Kˣ) {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    localMulAction g f ∈ localSchwartz K :=
  localSchwartz_comp_homeomorph hf (Homeomorph.smulOfNeZero ((g⁻¹ : Kˣ) : K) (g⁻¹ : Kˣ).ne_zero)

/-- `localMulAction g` preserves the punctured Schwartz--Bruhat space. -/
theorem localMulAction_mem_puncturedLocalSchwartz (g : Kˣ) {f : K → ℂ}
    (hf : f ∈ puncturedLocalSchwartz K) : localMulAction g f ∈ puncturedLocalSchwartz K := by
  have hfs := (mem_puncturedLocalSchwartz_iff.mp hf).1
  rw [mem_puncturedLocalSchwartz_iff_apply_zero (localMulAction_mem_localSchwartz g hfs),
    localMulAction_zero_apply]
  exact (mem_puncturedLocalSchwartz_iff_apply_zero hfs).mp hf

end LocalMulActionSchwartz
end LocalMulAction

/-! ### One-Dimensional Local Fourier Transform and Self-Dual Haar Measure -/

section LocalFourier1DBasic
variable {K : Type*} [CommRing K] [MeasurableSpace K]

/-- One-dimensional local Fourier transform
$(\mathcal{F}_{\psi,\nu} f)(y) = \int_K f(x)\,\psi(x y)\,d\nu(x)$. -/
noncomputable def localFourier1D (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) (y : K) : ℂ :=
  ∫ x, f x * ψ (x * y) ∂ν

/-- Definitional formula for `localFourier1D`. -/
theorem localFourier1D_def (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) (y : K) :
    localFourier1D ψ ν f y = ∫ x, f x * ψ (x * y) ∂ν := rfl

/-- Inverse one-dimensional local Fourier transform $\int_K f(x)\psi(-xy)\,d\nu$. -/
noncomputable def localFourier1DInv (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) (y : K) : ℂ :=
  ∫ x, f x * ψ (-(x * y)) ∂ν

/-- Definitional formula for `localFourier1DInv`. -/
theorem localFourier1DInv_def (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) (y : K) :
    localFourier1DInv ψ ν f y = ∫ x, f x * ψ (-(x * y)) ∂ν := rfl

/-- Evaluating `localFourier1D` at $0$ gives the total integral $\int_K f\,d\nu$. -/
@[simp, grind =] theorem localFourier1D_zero (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) :
    localFourier1D ψ ν f 0 = ∫ x, f x ∂ν := by simp [localFourier1D]

/-- Evaluating `localFourier1DInv` at $0$ gives the total integral $\int_K f\,d\nu$. -/
@[simp, grind =] theorem localFourier1DInv_zero (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) :
    localFourier1DInv ψ ν f 0 = ∫ x, f x ∂ν := by simp [localFourier1DInv]

/-- Complex-scalar homogeneity of `localFourier1D`. -/
theorem localFourier1D_smul (ψ : AddChar K ℂ) (ν : Measure K) (c : ℂ) (f : K → ℂ) :
    localFourier1D ψ ν (c • f) = c • localFourier1D ψ ν f := by
  ext y; simp only [localFourier1D, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Complex-scalar homogeneity of `localFourier1DInv`. -/
theorem localFourier1DInv_smul (ψ : AddChar K ℂ) (ν : Measure K) (c : ℂ) (f : K → ℂ) :
    localFourier1DInv ψ ν (c • f) = c • localFourier1DInv ψ ν f := by
  ext y; simp only [localFourier1DInv, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- `localFourier1DInv` is `localFourier1D` composed with negation. -/
theorem localFourier1DInv_eq_comp_neg (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) (y : K) :
    localFourier1DInv ψ ν f y = localFourier1D ψ ν f (-y) := by
  simp [localFourier1DInv, localFourier1D]

end LocalFourier1DBasic

section LocalFourier1DAdd
variable {K : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [MeasurableSpace K] [OpensMeasurableSpace K]

private lemma integrable_mul_addChar_1D {ψ : AddChar K ℂ} (hψ : Continuous ψ)
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν] {f : K → ℂ} (hf : f ∈ localSchwartz K) (y : K) :
    Integrable (fun x ↦ f x * ψ (x * y)) ν :=
  (hf.1.continuous.mul
    (hψ.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport hf.2.mul_right

/-- Additivity of `localFourier1D` on $C_c^\infty(K)$. -/
theorem localFourier1D_add {ψ : AddChar K ℂ} (hψ : Continuous ψ)
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν] {f g : K → ℂ}
    (hf : f ∈ localSchwartz K) (hg : g ∈ localSchwartz K) :
    localFourier1D ψ ν (f + g) = localFourier1D ψ ν f + localFourier1D ψ ν g := by
  ext y; simp only [localFourier1D, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_addChar_1D hψ ν hf y) (integrable_mul_addChar_1D hψ ν hg y)

/-- Additivity of `localFourier1DInv` on $C_c^\infty(K)$. -/
theorem localFourier1DInv_add {ψ : AddChar K ℂ} (hψ : Continuous ψ)
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν] {f g : K → ℂ}
    (hf : f ∈ localSchwartz K) (hg : g ∈ localSchwartz K) :
    localFourier1DInv ψ ν (f + g) = localFourier1DInv ψ ν f + localFourier1DInv ψ ν g := by
  ext y; simp only [localFourier1DInv_eq_comp_neg, Pi.add_apply]
  exact congrFun (localFourier1D_add hψ ν hf hg) (-y)

end LocalFourier1DAdd

section SelfDualDef
variable {K : Type*} [CommRing K] [TopologicalSpace K] [MeasurableSpace K]

/-- Self-dual additive Haar measure predicate for $\psi$ on $K$. -/
def IsSelfDualAddHaar (ψ : AddChar K ℂ) (ν : Measure K) : Prop :=
  ν.IsAddHaarMeasure ∧ ∀ f ∈ localSchwartz K, localFourier1D ψ ν f ∈ localSchwartz K ∧
    localFourier1DInv ψ ν (localFourier1D ψ ν f) = f ∧
    localFourier1D ψ ν (localFourier1DInv ψ ν f) = f

/-- Definitional formula for `IsSelfDualAddHaar`. -/
theorem isSelfDualAddHaar_def (ψ : AddChar K ℂ) (ν : Measure K) :
    IsSelfDualAddHaar ψ ν = (ν.IsAddHaarMeasure ∧ ∀ f ∈ localSchwartz K,
      localFourier1D ψ ν f ∈ localSchwartz K ∧ localFourier1DInv ψ ν (localFourier1D ψ ν f) = f ∧
      localFourier1D ψ ν (localFourier1DInv ψ ν f) = f) := rfl

/-- If `IsSelfDualAddHaar ψ ν`, then `localFourier1DInv ψ ν` also preserves `localSchwartz K`. -/
theorem IsSelfDualAddHaar.localFourier1DInv_mem_localSchwartz [IsTopologicalAddGroup K]
    {ψ : AddChar K ℂ} {ν : Measure K} (hν : IsSelfDualAddHaar ψ ν) {f : K → ℂ}
    (hf : f ∈ localSchwartz K) : localFourier1DInv ψ ν f ∈ localSchwartz K := by
  rw [show localFourier1DInv ψ ν f = localFourier1D ψ ν f ∘ Homeomorph.neg K from
    funext fun y ↦ localFourier1DInv_eq_comp_neg ψ ν f y]
  exact localSchwartz_comp_homeomorph (hν.2 f hf).1 (Homeomorph.neg K)

end SelfDualDef

section LocalFourier1DLocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma addHaar_map_mul_units (ν : Measure K) [ν.IsAddHaarMeasure] (g : Kˣ) :
    ν.map (fun x : K ↦ (g : K) * x) = ((normalizedAbsoluteValue K g : ℝ≥0∞)⁻¹) • ν := by
  have hmeas : Measurable (fun x : K ↦ (g : K) * x) :=
    (Homeomorph.smulOfNeZero (g : K) g.ne_zero).continuous.measurable
  ext s hs
  have hpre : (fun x : K ↦ (g : K) * x) ⁻¹' s = ((g⁻¹ : Kˣ) : K) • s := by
    ext x; simp only [mem_preimage, mem_smul_set, smul_eq_mul]
    exact ⟨fun hx ↦ ⟨(g : K) * x, hx, by simp⟩,
      fun ⟨y, hy, hxy⟩ ↦ by rwa [show (g : K) * x = y by rw [← hxy]; simp]⟩
  rw [Measure.map_apply hmeas hs, hpre, addHaar_smul_units ν g⁻¹ s, _root_.smul_apply, smul_eq_mul]
  congr 1; rw [Units.val_inv_eq_inv_val, map_inv₀]
  have hg0 : (normalizedAbsoluteValue K g : ℝ≥0) ≠ 0 := by
    exact_mod_cast (normalizedAbsoluteValue K).ne_zero_iff.mpr g.ne_zero
  change ((((normalizedAbsoluteValue K g)⁻¹ : ℚ≥0) : ℝ≥0) : ℝ≥0∞) =
    ((((normalizedAbsoluteValue K g : ℚ≥0) : ℝ≥0) : ℝ≥0∞)⁻¹)
  rw [NNRat.cast_inv, ENNReal.coe_inv hg0]

/-- **Dilation law for the one-dimensional local Fourier transform:**
$\mathcal{F}_{\psi, \nu}(\rho(g, f))(y) = |g|_K\,\rho(g^{-1}, \mathcal{F}_{\psi, \nu} f)(y)$. -/
theorem localFourier1D_localMulAction (ψ : AddChar K ℂ) (ν : Measure K) [ν.IsAddHaarMeasure]
    (g : Kˣ) (f : K → ℂ) (y : K) :
    localFourier1D ψ ν (localMulAction g f) y =
      (normalizedAbsoluteValue K g : ℝ) * localMulAction g⁻¹ (localFourier1D ψ ν f) y := by
  let e : K ≃ₜ K := Homeomorph.smulOfNeZero ((g⁻¹ : Kˣ) : K) (g⁻¹ : Kˣ).ne_zero
  have he_app (x : K) : e.toMeasurableEquiv x = ((g⁻¹ : Kˣ) : K) * x := rfl
  have h1 : localFourier1D ψ ν (localMulAction g f) y =
      ∫ x, f (e.toMeasurableEquiv x) * ψ (e.toMeasurableEquiv x * ((g : K) * y)) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [localMulAction_apply, he_app, mul_assoc,
        show (g⁻¹ : Kˣ) * (x * ((g : K) * y)) = x * y by rw [mul_left_comm]; simp])
  rw [h1, ← integral_map_equiv e.toMeasurableEquiv (fun u ↦ f u * ψ (u * ((g : K) * y)))]
  change ∫ u, f u * ψ (u * ((g : K) * y)) ∂(ν.map fun x : K ↦ ((g⁻¹ : Kˣ) : K) * x) = _
  rw [addHaar_map_mul_units ν g⁻¹, integral_smul_measure, Complex.real_smul]
  have hg0 : (normalizedAbsoluteValue K g : ℝ≥0) ≠ 0 := by
    exact_mod_cast (normalizedAbsoluteValue K).ne_zero_iff.mpr g.ne_zero
  have hg_inv : (normalizedAbsoluteValue K (g⁻¹ : Kˣ) : ℝ≥0∞)⁻¹ =
      (normalizedAbsoluteValue K g : ℝ≥0∞) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    change (((((normalizedAbsoluteValue K g)⁻¹ : ℚ≥0) : ℝ≥0) : ℝ≥0∞)⁻¹) =
      (((normalizedAbsoluteValue K g : ℚ≥0) : ℝ≥0) : ℝ≥0∞)
    rw [NNRat.cast_inv, ENNReal.coe_inv hg0, inv_inv]
  rw [hg_inv, show ((normalizedAbsoluteValue K g : ℝ≥0∞).toReal : ℂ) =
    ((normalizedAbsoluteValue K g : ℝ) : ℂ) by
      change (((((normalizedAbsoluteValue K g : ℚ≥0) : ℝ≥0) : ℝ≥0∞).toReal : ℝ) : ℂ) = _
      rw [ENNReal.coe_toReal]; rfl]
  simp [localMulAction, localFourier1D]

/-- Existence of a self-dual additive Haar measure for every smooth nontrivial unitary additive
character $\psi$ on $K$, transported from Poonen--Tate duality on $K^1$. -/
theorem exists_isSelfDualAddHaar {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    ∃ ν : Measure K, IsSelfDualAddHaar ψ ν := by
  let _ : MeasurableSpace (Fin 1 → K) := borel (Fin 1 → K)
  have _ : BorelSpace (Fin 1 → K) := ⟨rfl⟩
  let B : LinearMap.BilinForm K (Fin 1 → K) := Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) K)
  have hB (x y : Fin 1 → K) : B x y = x 0 * y 0 := by
    rw [Matrix.toBilin'_apply', Matrix.one_mulVec]; simp [dotProduct]
  have hB_nd : B.Nondegenerate := LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr <|
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      ext i; rw [Fin.eq_zero i]
      have h1 : B x (fun _ ↦ 1) = 0 := congrArg (fun l ↦ l (fun _ ↦ 1)) (LinearMap.mem_ker.mp hx)
      rwa [hB, mul_one] at h1
  obtain ⟨μ, μ', hμ, _, hself, hinv, _, _, _⟩ := poonenTate_local_fourier_plancherel hψ hB_nd
  have hμμ' : μ = μ' := hself (Or.inl ⟨fun x y ↦ by rw [hB, hB, mul_comm]⟩); subst hμμ'
  let e : (Fin 1 → K) ≃L[K] K := ContinuousLinearEquiv.funUnique (Fin 1) K K
  let ν : Measure K := μ.map e.toHomeomorph
  have hfwd (f : K → ℂ) (y : K) :
      localFourier1D ψ ν f y = localFourierTransform B ψ μ (f ∘ e) (e.symm y) := by
    rw [localFourier1D_def, localFourierTransform_def, show ν = μ.map e.toHomeomorph from rfl,
      e.toHomeomorph.measurableEmbedding.integral_map]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_apply]; rw [hB]; rfl)
  have hbwd (f : K → ℂ) (y : K) :
      localFourier1DInv ψ ν f y = localFourierTransform (-B.flip) ψ μ (f ∘ e) (e.symm y) := by
    rw [localFourier1DInv_def, localFourierTransform_def, show ν = μ.map e.toHomeomorph from rfl,
      e.toHomeomorph.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]; congr 2; change -(e x * y) = -(B (e.symm y) x)
    rw [hB, mul_comm]; rfl
  refine ⟨ν, e.toAddEquiv.isAddHaarMeasure_map μ e.continuous e.symm.continuous, fun f hf ↦ ?_⟩
  obtain ⟨hF_mem, _, hinv1, hinv2⟩ := hinv (f ∘ e) (localSchwartz_comp_homeomorph hf e.toHomeomorph)
  have hFf : localFourier1D ψ ν f = (localFourierTransform B ψ μ (f ∘ e)) ∘ e.symm :=
    funext (hfwd f)
  have hBf : localFourier1DInv ψ ν f = (localFourierTransform (-B.flip) ψ μ (f ∘ e)) ∘ e.symm :=
    funext (hbwd f)
  refine ⟨hFf ▸ localSchwartz_comp_homeomorph hF_mem e.symm.toHomeomorph, ?_, ?_⟩
  · ext y; rw [hbwd, show (localFourier1D ψ ν f) ∘ e = localFourierTransform B ψ μ (f ∘ e) by
      rw [hFf]; ext x; simp, hinv1]; simp
  · ext y; rw [hfwd, show (localFourier1DInv ψ ν f) ∘ e =
      localFourierTransform (-B.flip) ψ μ (f ∘ e) by rw [hBf]; ext x; simp, hinv2]; simp

private lemma measureReal_addHaar_valuationBall (ν : Measure K) [ν.IsAddHaarMeasure] (n : ℤ) :
    ν.real (valuationBall K n) = ν.real (valuationBall K 0) * (Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ) := by
  set r : ℝ≥0 := addHaarScalarFactor ν (localAddHaar K)
  have hν_eq : ν = (r : ℝ≥0∞) • localAddHaar K := isAddLeftInvariant_eq_smul_of_regular ν _
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hball (m : ℤ) : ν.real (valuationBall K m) = (r : ℝ) * (Nat.card 𝓀[K] : ℝ) ^ (-m : ℤ) := by
    rw [Measure.real, hν_eq, _root_.smul_apply, smul_eq_mul, localAddHaar_valuationBall,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq0,
      ENNReal.coe_toReal, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [hball n, hball 0, neg_zero, zpow_zero, mul_one]

omit [BorelSpace K] in
private lemma measureReal_addHaar_valuationBall_pos (ν : Measure K) [ν.IsAddHaarMeasure] (n : ℤ) :
    0 < ν.real (valuationBall K n) :=
  ENNReal.toReal_pos ((isOpen_valuationBall K n).measure_ne_zero ν ⟨0, zero_mem_valuationBall n⟩)
    (isCompact_valuationBall K n).measure_lt_top.ne

private lemma measureReal_addHaar_valuationSphere (ν : Measure K) [ν.IsAddHaarMeasure] (n : ℤ) :
    ν.real (valuationSphere K n) =
      ν.real (valuationBall K 0) * (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
        (Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ) := by
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [valuationSphere_eq_sdiff,
    measureReal_sdiff (valuationBall_antitone K (by omega)) (isOpen_valuationBall K _).measurableSet
      (isCompact_valuationBall K n).measure_lt_top.ne,
    measureReal_addHaar_valuationBall ν n, measureReal_addHaar_valuationBall ν (n + 1),
    show (-(n + 1) : ℤ) = -1 + -n by ring, zpow_add₀ hq_pos.ne', zpow_neg_one]; ring

private lemma localFourier1D_indicator_valuationBall {ψ : AddChar K ℂ} {c : ℤ}
    (hc_triv : ∀ x ∈ valuationBall K c, ψ x = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    (ν : Measure K) [ν.IsAddHaarMeasure] (n : ℤ) (y : K) :
    localFourier1D ψ ν ((valuationBall K n).indicator fun _ ↦ (1 : ℂ)) y =
      (ν.real (valuationBall K n) : ℂ) *
        (valuationBall K (c - n)).indicator (fun _ ↦ (1 : ℂ)) y := by
  rw [localFourier1D_def, show (fun x ↦ (valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x *
      ψ (x * y)) = (valuationBall K n).indicator (fun x ↦ ψ (x * y)) by
        ext x; by_cases hx : x ∈ valuationBall K n <;> simp [hx],
    integral_indicator (isOpen_valuationBall K n).measurableSet]
  by_cases hy : y ∈ valuationBall K (c - n)
  · rw [Set.indicator_of_mem hy, mul_one,
      setIntegral_congr_fun (isOpen_valuationBall K n).measurableSet fun x hx ↦
        hc_triv _ (by simpa only [add_sub_cancel] using mul_mem_valuationBall hx hy),
      setIntegral_const, Complex.real_smul, mul_one]
  · rw [Set.indicator_of_notMem hy, mul_zero]
    have hy_ne : y ≠ 0 := fun h0 ↦ hy (h0 ▸ zero_mem_valuationBall _)
    set k : ℤ := (normalizedValuation K (Units.mk0 y hy_ne)).toAdd
    have hk_lt : k < c - n := by
      by_contra hge; push Not at hge
      exact hy (Or.inr (normalizedValuationWithZero_eq_exp_mk0 K hy_ne ▸
        WithZero.exp_le_exp.mpr hge))
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hc_nontriv
    set u : K := x₀ * ((Units.mk0 y hy_ne)⁻¹ : Kˣ)
    have hu_mem : u ∈ valuationBall K n := valuationBall_antitone K (by omega : n ≤ (c - 1) + -k)
      (mul_mem_valuationBall hx₀_mem (Or.inr <| by
        rw [normalizedValuationWithZero_coe, map_inv, ← ofAdd_toAdd (normalizedValuation K _),
          ← ofAdd_neg, ← WithZero.exp_eq_coe_ofAdd]))
    have huy : u * y = x₀ := by
      dsimp only [u]; rw [mul_assoc]
      change x₀ * ((((Units.mk0 y hy_ne)⁻¹ : Kˣ) * (Units.mk0 y hy_ne : Kˣ) : Kˣ) : K) = x₀
      rw [inv_mul_cancel, Units.val_one, mul_one]
    set I : ℂ := ∫ x in valuationBall K n, ψ (x * y) ∂ν
    have hshift : ψ (u * y) * I = I := by
      have hmeas := (isOpen_valuationBall K n).measurableSet
      dsimp only [I]; rw [← integral_const_mul]
      simp_rw [show ∀ x : K, ψ (u * y) * ψ (x * y) = ψ ((x + u) * y) from fun x ↦ by
        rw [add_mul, add_comm (x * y), AddChar.map_add_eq_mul]]
      rw [← integral_indicator hmeas, ← integral_indicator hmeas]
      simp_rw [show ∀ x : K, (valuationBall K n).indicator (fun z ↦ ψ ((z + u) * y)) x =
          (valuationBall K n).indicator (fun z ↦ ψ (z * y)) (x + u) from fun x ↦ by
        have hmem_iff : x ∈ valuationBall K n ↔ x + u ∈ valuationBall K n :=
          ⟨fun hx ↦ add_mem_valuationBall hx hu_mem,
            fun hxu ↦ by simpa using add_mem_valuationBall hxu (neg_mem_valuationBall hu_mem)⟩
        by_cases hx : x ∈ valuationBall K n <;> simp [hx, hmem_iff.mp, mt hmem_iff.mpr]]
      exact integral_add_right_eq_self ((valuationBall K n).indicator fun z ↦ ψ (z * y)) u
    rw [huy] at hshift
    exact (mul_eq_zero.mp (show (ψ x₀ - 1) * I = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr hx₀_ne)

/-- **Exact conductor volume formula for a self-dual additive Haar measure:** if $\psi$ has
conductor $c \in \mathbb{Z}$ and $\nu$ is self-dual for $\psi$, then
$\nu(B_K(n)) = \sqrt{q_K^c}\,q_K^{-n}$ for every $n \in \mathbb{Z}$. -/
theorem measureReal_valuationBall_of_isSelfDualAddHaar {ψ : AddChar K ℂ} {c : ℤ}
    (hc_triv : ∀ x ∈ valuationBall K c, ψ x = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    {ν : Measure K} (hν : IsSelfDualAddHaar ψ ν) (n : ℤ) :
    ν.real (valuationBall K n) =
      Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * (Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ) := by
  have _ : ν.IsAddHaarMeasure := hν.1
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let f₀ : K → ℂ := (valuationBall K 0).indicator fun _ ↦ 1
  have hf₀ : f₀ ∈ localSchwartz K := localSchwartz_indicator_isCompact_isOpen
    (isCompact_valuationBall K 0) (isOpen_valuationBall K 0) 1
  have hF0 : localFourier1D ψ ν f₀ =
      (ν.real (valuationBall K 0) : ℂ) • (valuationBall K c).indicator fun _ ↦ (1 : ℂ) := by
    ext y; simpa [f₀, Pi.smul_apply, smul_eq_mul] using
      localFourier1D_indicator_valuationBall hc_triv hc_nontriv ν 0 y
  have hinv0 := congrFun (hν.2 f₀ hf₀).2.1 0
  rw [hF0, localFourier1DInv_smul, Pi.smul_apply, smul_eq_mul, localFourier1DInv_zero,
    integral_indicator_const _ (isOpen_valuationBall K c).measurableSet, Complex.real_smul,
    mul_one, show f₀ 0 = 1 from Set.indicator_of_mem (zero_mem_valuationBall 0) _] at hinv0
  have hprod : ν.real (valuationBall K 0) * ν.real (valuationBall K c) = 1 := by
    exact_mod_cast hinv0
  rw [measureReal_addHaar_valuationBall ν c] at hprod
  have hsq : ν.real (valuationBall K 0) ^ 2 = (Nat.card 𝓀[K] : ℝ) ^ c := by
    have h1 : ν.real (valuationBall K 0) ^ 2 * (Nat.card 𝓀[K] : ℝ) ^ (-c : ℤ) = 1 := by linarith
    rw [show ν.real (valuationBall K 0) ^ 2 =
        (ν.real (valuationBall K 0) ^ 2 * (Nat.card 𝓀[K] : ℝ) ^ (-c : ℤ)) *
          (Nat.card 𝓀[K] : ℝ) ^ c by
        rw [mul_assoc, ← zpow_add₀ hq_pos.ne', neg_add_cancel, zpow_zero, mul_one], h1, one_mul]
  rw [measureReal_addHaar_valuationBall ν n, ← hsq,
    Real.sqrt_sq (measureReal_addHaar_valuationBall_pos ν 0).le]

/-- **Uniqueness of the self-dual additive Haar measure** for a smooth nontrivial unitary
additive character $\psi$. -/
theorem isSelfDualAddHaar_unique {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {ν₁ ν₂ : Measure K} (hν₁ : IsSelfDualAddHaar ψ ν₁) (hν₂ : IsSelfDualAddHaar ψ ν₂) :
    ν₁ = ν₂ := by
  have _ : ν₁.IsAddHaarMeasure := hν₁.1; have _ : ν₂.IsAddHaarMeasure := hν₂.1
  obtain ⟨c, hc_triv, hc_nontriv⟩ := hψ.exists_conductor
  have heq : ν₁.real (valuationBall K 0) = ν₂.real (valuationBall K 0) := by
    rw [measureReal_valuationBall_of_isSelfDualAddHaar hc_triv hc_nontriv hν₁ 0,
      measureReal_valuationBall_of_isSelfDualAddHaar hc_triv hc_nontriv hν₂ 0]
  have hsmul : ν₁ = (addHaarScalarFactor ν₁ ν₂ : ℝ≥0∞) • ν₂ :=
    isAddLeftInvariant_eq_smul_of_regular ν₁ ν₂
  have hreal : ν₁.real (valuationBall K 0) =
      (addHaarScalarFactor ν₁ ν₂ : ℝ) * ν₂.real (valuationBall K 0) := by
    conv_lhs => rw [hsmul]
    rw [Measure.real, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← Measure.real]
  have hfac : addHaarScalarFactor ν₁ ν₂ = 1 := NNReal.coe_injective <|
    mul_right_cancel₀ (measureReal_addHaar_valuationBall_pos ν₂ 0).ne'
      (by rw [← hreal, heq, NNReal.coe_one, one_mul])
  rw [hsmul, hfac, ENNReal.coe_one, one_smul]

end LocalFourier1DLocalField

/-! ### Integrability, Logarithmic Fourier Pairing, and Equivariance -/

section LogFourierPairing
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K]

/-- The nonarchimedean logarithmic Fourier distribution pairing
$f \mapsto \int_K (\log |x|_K / \log q_K)\,(\mathcal{F}_{\psi, \nu} f)(x)\,d\nu(x)$. -/
noncomputable def localLogFourierPairing (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) : ℂ :=
  ∫ x, localLogNormQuot K x * localFourier1D ψ ν f x ∂ν

/-- Definitional formula for `localLogFourierPairing`. -/
theorem localLogFourierPairing_def (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) :
    localLogFourierPairing ψ ν f = ∫ x, localLogNormQuot K x * localFourier1D ψ ν f x ∂ν := rfl

/-- Complex-scalar homogeneity of `localLogFourierPairing`. -/
theorem localLogFourierPairing_smul (ψ : AddChar K ℂ) (ν : Measure K) (c : ℂ) (f : K → ℂ) :
    localLogFourierPairing ψ ν (c • f) = c * localLogFourierPairing ψ ν f := by
  rw [localLogFourierPairing_def, localLogFourierPairing_def, localFourier1D_smul]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (localLogNormQuot K _)]
  exact integral_const_mul c _

section LogFourierPairingBorel
variable [BorelSpace K]

private lemma valuationBall_sdiff_zero_ae_eq (ν : Measure K) [ν.IsAddHaarMeasure] (n : ℤ) :
    (valuationBall K n \ {0} : Set K) =ᵐ[ν] valuationBall K n := by
  have hν0 := addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField ν 0
  filter_upwards [show ∀ᵐ x ∂ν, x ≠ 0 by rw [ae_iff]; simpa using hν0] with x hx
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

private lemma zpow_neg_add_nat_eq (q : ℝ) (hq : 0 < q) (n : ℤ) (j : ℕ) :
    q ^ (-(n + (j : ℤ))) = q ^ (-n : ℤ) * (q⁻¹) ^ j := by
  rw [show -(n + (j : ℤ)) = -n + -(j : ℤ) by ring, zpow_add₀ hq.ne',
    zpow_neg q (j : ℤ), zpow_natCast, inv_pow]

private lemma integrableOn_localLogNormQuot_valuationBall (ν : Measure K) [ν.IsAddHaarMeasure]
    (n : ℤ) : IntegrableOn (localLogNormQuot K) (valuationBall K n) ν := by
  rw [← integrableOn_congr_set_ae (valuationBall_sdiff_zero_ae_eq ν n),
    valuationBall_sdiff_zero_eq_iUnion K n]
  let S : ℕ → Set K := fun j ↦ valuationSphere K (n + (j : ℤ))
  have hS_meas (j : ℕ) : MeasurableSet (S j) := (isOpen_valuationSphere K (n + j)).measurableSet
  set q : ℝ := (Nat.card 𝓀[K] : ℝ); have hq_gt_one : 1 < q := one_lt_residueCard_real K
  have hq_pos : 0 < q := by linarith
  set r : ℝ := q⁻¹; have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := inv_lt_one_of_one_lt₀ hq_gt_one
  refine integrableOn_iUnion_of_summable_integral_norm (fun j ↦ ?_) ?_
  · exact (integrableOn_const (isCompact_valuationSphere K (n + j)).measure_lt_top.ne).congr_fun
      (fun x hx ↦ (localLogNormQuot_eq_neg_of_mem_valuationSphere K hx).symm) (hS_meas j)
  · have hbound (j : ℕ) : ∫ x in S j, ‖localLogNormQuot K x‖ ∂ν ≤
        (ν.real (valuationBall K 0) * (1 - r) * q ^ (-n : ℤ)) *
          (|(n : ℝ)| * r ^ j + (j : ℝ) * r ^ j) := by
      have hcongr : EqOn (fun x ↦ ‖localLogNormQuot K x‖) (fun _ ↦ |(n : ℝ) + (j : ℝ)|) (S j) := by
        intro x hx; dsimp only
        rw [localLogNormQuot_eq_neg_of_mem_valuationSphere K hx, norm_neg, ← Complex.ofReal_intCast,
          Complex.norm_real, Real.norm_eq_abs]; push_cast; rfl
      rw [setIntegral_congr_fun (hS_meas j) hcongr, setIntegral_const, smul_eq_mul,
        measureReal_addHaar_valuationSphere ν (n + j), show (Nat.card 𝓀[K] : ℝ) = q from rfl,
        zpow_neg_add_nat_eq q hq_pos n j]
      have habs : |(n : ℝ) + (j : ℝ)| ≤ |(n : ℝ)| + (j : ℝ) := by
        have h1 := abs_add_le (n : ℝ) (j : ℝ)
        rwa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] at h1
      have hc : 0 ≤ ν.real (valuationBall K 0) * (1 - q⁻¹) * (q ^ (-n : ℤ) * r ^ j) :=
        mul_nonneg (mul_nonneg (measureReal_addHaar_valuationBall_pos ν 0).le (by linarith))
          (mul_nonneg (zpow_nonneg hq_pos.le _) (pow_nonneg hr_nonneg _))
      exact (mul_le_mul_of_nonneg_left habs hc).trans_eq (by dsimp only [r]; ring)
    exact Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound
      ((((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _).add
        (hasSum_coe_mul_geometric_of_norm_lt_one
          (by rwa [Real.norm_of_nonneg hr_nonneg])).summable).mul_left _)

/-- **Integrability of `localLogNormQuot K * g`** against any additive Haar measure $\nu$ on $K$,
for every Schwartz--Bruhat function $g \in C_c^\infty(K)$. -/
theorem integrable_localLogNormQuot_mul_of_mem_localSchwartz (ν : Measure K) [ν.IsAddHaarMeasure]
    {g : K → ℂ} (hg : g ∈ localSchwartz K) : Integrable (fun x ↦ localLogNormQuot K x * g x) ν := by
  obtain ⟨C, hC_bound⟩ := hg.2.isCompact.exists_bound_of_continuousOn hg.1.continuous.continuousOn
  set M : ℝ := max C 0
  have hg_le (x : K) : ‖g x‖ ≤ M := by
    by_cases hx : x ∈ tsupport g
    · exact (hC_bound x hx).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right C 0
  have hcov : tsupport g ⊆ ⋃ m : ℕ, valuationBall K (-(m : ℤ)) := fun x _ ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Set.mem_iUnion.mpr ⟨0, zero_mem_valuationBall 0⟩
    · refine Set.mem_iUnion.mpr ⟨(-(normalizedValuation K (Units.mk0 x hx0)).toAdd).toNat,
        Or.inr ?_⟩
      rw [normalizedValuationWithZero_eq_exp_mk0 K hx0, WithZero.exp_le_exp]; omega
  obtain ⟨t, ht⟩ := hg.2.isCompact.elim_finite_subcover (fun m : ℕ ↦ valuationBall K (-(m : ℤ)))
    (fun m ↦ isOpen_valuationBall K (-(m : ℤ))) hcov
  set m₀ : ℕ := t.sup id; set n : ℤ := -(m₀ : ℤ)
  have hsupp_sub : tsupport g ⊆ valuationBall K n := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (ht hx) with ⟨m, hm, hxm⟩
    have hle : m ≤ m₀ := Finset.le_sup (f := id) hm
    exact valuationBall_antitone K (by omega : n ≤ -(m : ℤ)) hxm
  have hdom : Integrable (fun x ↦ M * ‖(valuationBall K n).indicator (localLogNormQuot K) x‖) ν :=
    ((integrable_indicator_iff (isOpen_valuationBall K n).measurableSet).mpr
      (integrableOn_localLogNormQuot_valuationBall ν n)).norm.const_mul M
  have haesm : AEStronglyMeasurable (fun x ↦ localLogNormQuot K x * g x) ν := by
    have hν0 := addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField ν 0
    rw [← Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂ν, x ∈ ({0}ᶜ : Set K) by
      rw [ae_iff]; simpa using hν0)]
    exact ((continuousOn_localLogNormQuot K).mul
      hg.1.continuous.continuousOn).aestronglyMeasurable isOpen_compl_singleton.measurableSet
  refine hdom.mono' haesm (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ valuationBall K n
  · rw [Set.indicator_of_mem hx, norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg_le x) (norm_nonneg _)
  · have hgx0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp_sub h)
    rw [hgx0, mul_zero, norm_zero, Set.indicator_of_notMem hx, norm_zero, mul_zero]

private lemma setIntegral_valuationBall_localLogNormQuot (ν : Measure K) [ν.IsAddHaarMeasure]
    (m : ℤ) : ∫ x in valuationBall K m, localLogNormQuot K x ∂ν =
      -((ν.real (valuationBall K m) * ((m : ℝ) + ((Nat.card 𝓀[K] : ℝ) - 1)⁻¹) : ℝ) : ℂ) := by
  let S : ℕ → Set K := fun j ↦ valuationSphere K (m + (j : ℤ))
  have hS_meas (j : ℕ) : MeasurableSet (S j) := (isOpen_valuationSphere K (m + j)).measurableSet
  rw [← setIntegral_congr_set (valuationBall_sdiff_zero_ae_eq ν m),
    valuationBall_sdiff_zero_eq_iUnion K m]
  have hint_u : IntegrableOn (localLogNormQuot K) (⋃ j : ℕ, S j) ν := by
    change IntegrableOn (localLogNormQuot K) (⋃ j : ℕ, valuationSphere K (m + j)) ν
    rw [← valuationBall_sdiff_zero_eq_iUnion K m]
    exact (integrableOn_localLogNormQuot_valuationBall ν m).mono_set sdiff_subset
  change ∫ x in ⋃ j : ℕ, S j, localLogNormQuot K x ∂ν = _
  rw [integral_iUnion hS_meas (pairwiseDisjoint_valuationSphere_shift K m) hint_u]
  set q : ℝ := (Nat.card 𝓀[K] : ℝ); have hq_gt_one : 1 < q := one_lt_residueCard_real K
  have hq_pos : 0 < q := by linarith
  set r : ℝ := q⁻¹; have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := inv_lt_one_of_one_lt₀ hq_gt_one
  have hterm (j : ℕ) : ∫ x in S j, localLogNormQuot K x ∂ν =
      -(((ν.real (valuationBall K m) * (1 - r)) *
        ((m : ℝ) * r ^ j + (j : ℝ) * r ^ j) : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun (hS_meas j)
        (fun x hx ↦ localLogNormQuot_eq_neg_of_mem_valuationSphere K hx),
      setIntegral_const, Complex.real_smul, measureReal_addHaar_valuationSphere ν (m + j),
      measureReal_addHaar_valuationBall ν m, show (Nat.card 𝓀[K] : ℝ) = q from rfl,
      zpow_neg_add_nat_eq q hq_pos m j]
    exact_mod_cast (show (ν.real (valuationBall K 0) * (1 - q⁻¹) * (q ^ (-m : ℤ) * r ^ j)) *
        -((m : ℝ) + (j : ℝ)) = -((ν.real (valuationBall K 0) * q ^ (-m : ℤ) * (1 - r)) *
        ((m : ℝ) * r ^ j + (j : ℝ) * r ^ j)) by dsimp only [r]; ring)
  simp_rw [hterm, tsum_neg, ← Complex.ofReal_tsum, tsum_mul_left]
  rw [((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _).tsum_add
      (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr_nonneg])).summable,
    tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one,
    tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr_nonneg])]
  congr 2
  have h1r : 1 - r ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hr_div : r / (1 - r) = (q - 1)⁻¹ := by dsimp only [r]; field_simp [hq_pos.ne', hq1]
  rw [mul_assoc, show (1 - r) * ((m : ℝ) * (1 - r)⁻¹ + r / (1 - r) ^ 2) = (m : ℝ) + r / (1 - r) by
    field_simp [h1r], hr_div]

/-- Additivity of `localLogFourierPairing` on $C_c^\infty(K)$. -/
theorem localLogFourierPairing_add {ψ : AddChar K ℂ} (hψ : Continuous ψ)
    {ν : Measure K} (hν : IsSelfDualAddHaar ψ ν) {f g : K → ℂ}
    (hf : f ∈ localSchwartz K) (hg : g ∈ localSchwartz K) :
    localLogFourierPairing ψ ν (f + g) =
      localLogFourierPairing ψ ν f + localLogFourierPairing ψ ν g := by
  have _ : ν.IsAddHaarMeasure := hν.1
  rw [localLogFourierPairing_def, localLogFourierPairing_def, localLogFourierPairing_def,
    localFourier1D_add hψ ν hf hg]; simp_rw [Pi.add_apply, mul_add]
  exact integral_add (integrable_localLogNormQuot_mul_of_mem_localSchwartz ν (hν.2 f hf).1)
    (integrable_localLogNormQuot_mul_of_mem_localSchwartz ν (hν.2 g hg).1)

private lemma localLogFourierPairing_sum {ψ : AddChar K ℂ} (hψ : Continuous ψ)
    {ν : Measure K} (hν : IsSelfDualAddHaar ψ ν) {ι : Type*} (s : Finset ι)
    {g : ι → K → ℂ} (hg : ∀ i ∈ s, g i ∈ localSchwartz K) :
    localLogFourierPairing ψ ν (∑ i ∈ s, g i) = ∑ i ∈ s, localLogFourierPairing ψ ν (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, localLogFourierPairing_def]; simp [localFourier1D]
  | @insert a s ha ih =>
    have hgs : ∀ i ∈ s, g i ∈ localSchwartz K := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, localLogFourierPairing_add hψ hν
      (hg a (Finset.mem_insert_self a s)) (sum_mem hgs), ih hgs, Finset.sum_insert ha]

/-- **Multiplicative transformation law for the logarithmic Fourier pairing:** for any self-dual
additive Haar measure $\nu$, $f \in C_c^\infty(K)$, and $g \in K^\times$,
$$\int_K \frac{\log |x|_K}{\log q_K}\,\mathcal{F}_{\psi, \nu}(\rho(g, f))(x)\,d\nu(x)
  = \int_K \frac{\log |x|_K}{\log q_K}\,(\mathcal{F}_{\psi, \nu} f)(x)\,d\nu(x)
    - \frac{\log |g|_K}{\log q_K}\,f(0).$$ -/
theorem localLogFourierPairing_localMulAction {ψ : AddChar K ℂ} {ν : Measure K}
    (hν : IsSelfDualAddHaar ψ ν) {f : K → ℂ} (hf : f ∈ localSchwartz K) (g : Kˣ) :
    localLogFourierPairing ψ ν (localMulAction g f) =
      localLogFourierPairing ψ ν f - localLogNormQuot K g * f 0 := by
  have _ : ν.IsAddHaarMeasure := hν.1; have hFf_mem := (hν.2 f hf).1
  rw [localLogFourierPairing_def]
  simp_rw [localFourier1D_localMulAction ψ ν g f, localMulAction_apply, inv_inv]
  let e : K ≃ₜ K := Homeomorph.smulOfNeZero (g : K) g.ne_zero
  have he_app (x : K) : e.toMeasurableEquiv x = (g : K) * x := rfl
  rw [show (fun x ↦ localLogNormQuot K x *
        ((normalizedAbsoluteValue K g : ℝ) * localFourier1D ψ ν f ((g : K) * x))) =
      fun x ↦ ((normalizedAbsoluteValue K g : ℝ) : ℂ) *
        (localLogNormQuot K (((g⁻¹ : Kˣ) : K) * e.toMeasurableEquiv x) *
          localFourier1D ψ ν f (e.toMeasurableEquiv x)) by
        ext x; rw [he_app, show (((g⁻¹ : Kˣ) : K) * ((g : K) * x)) = x by simp]; ring,
    integral_const_mul, ← integral_map_equiv e.toMeasurableEquiv
      (fun u ↦ localLogNormQuot K (((g⁻¹ : Kˣ) : K) * u) * localFourier1D ψ ν f u)]
  change ((normalizedAbsoluteValue K g : ℝ) : ℂ) *
      (∫ u, localLogNormQuot K (((g⁻¹ : Kˣ) : K) * u) * localFourier1D ψ ν f u
        ∂(ν.map fun x : K ↦ (g : K) * x)) = _
  rw [addHaar_map_mul_units ν g, integral_smul_measure, Complex.real_smul, ← mul_assoc]
  have hcancel : ((normalizedAbsoluteValue K g : ℝ) : ℂ) *
      (((normalizedAbsoluteValue K g : ℝ≥0∞)⁻¹).toReal : ℂ) = 1 := by
    have hg_pos : (0 : ℝ) < (normalizedAbsoluteValue K g : ℝ) := by
      exact_mod_cast (normalizedAbsoluteValue K).pos g.ne_zero
    rw [show ((normalizedAbsoluteValue K g : ℝ≥0∞)⁻¹).toReal = (normalizedAbsoluteValue K g : ℝ)⁻¹
      by rw [ENNReal.toReal_inv]; rfl]
    exact_mod_cast mul_inv_cancel₀ hg_pos.ne'
  rw [hcancel, one_mul]
  have hae : (fun u ↦ localLogNormQuot K (((g⁻¹ : Kˣ) : K) * u) * localFourier1D ψ ν f u) =ᵐ[ν]
      fun u ↦ localLogNormQuot K u * localFourier1D ψ ν f u -
        localLogNormQuot K g * localFourier1D ψ ν f u := by
    have hν0 := addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField ν 0
    filter_upwards [show ∀ᵐ u ∂ν, u ≠ 0 by rw [ae_iff]; simpa using hν0] with u hu
    have hginv : localLogNormQuot K ((g⁻¹ : Kˣ) : K) = -localLogNormQuot K (g : K) := by
      rw [localLogNormQuot_coe_units, localLogNormQuot_coe_units, map_inv, toAdd_inv]
      push_cast; ring
    rw [localLogNormQuot_mul K (g⁻¹ : Kˣ).ne_zero hu, hginv]; ring
  rw [integral_congr_ae hae, integral_sub
      (integrable_localLogNormQuot_mul_of_mem_localSchwartz ν hFf_mem)
      ((localSchwartz_integrable ν hFf_mem).const_mul _),
    integral_const_mul, ← localFourier1DInv_zero ψ ν (localFourier1D ψ ν f),
    (hν.2 f hf).2.1, localLogFourierPairing_def]

end LogFourierPairingBorel
end LogFourierPairing

/-! ### Explicit Punctured-Schwartz Evaluation and Uniqueness -/

section PuncturedEvaluationAndUniqueness
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma exists_coset_representatives_unitFiltration {S : Set Kˣ} (hS : IsCompact S) (k : ℕ) :
    ∃ s : Finset Kˣ, (∀ a ∈ s, ∃ u ∈ S, a⁻¹ * u ∈ unitFiltration K k) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (a • (unitFiltration K k : Set Kˣ))
        (b • (unitFiltration K k : Set Kˣ))) ∧
      ∀ u ∈ S, ∃ a ∈ s, u ∈ a • (unitFiltration K k : Set Kˣ) := by
  classical
  let q : Kˣ → Kˣ ⧸ unitFiltration K k := QuotientGroup.mk
  have hdisc : DiscreteTopology (Kˣ ⧸ unitFiltration K k) := by
    rw [discreteTopology_iff_isOpen_singleton_one]
    have himg : q '' (unitFiltration K k : Set Kˣ) = {(1 : Kˣ ⧸ unitFiltration K k)} := by
      ext y; simp only [mem_image, SetLike.mem_coe, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientGroup.eq_one_iff x).mpr hx,
        fun hy ↦ hy ▸ ⟨1, (unitFiltration K k).one_mem, rfl⟩⟩
    rw [← himg]; exact QuotientGroup.isOpenMap_coe _ (isOpen_unitFiltration k)
  have hfin_q : (q '' S).Finite := (hS.image continuous_quotient_mk').finite_of_discrete
  choose rep hrep_spec using
    (Quotient.exists_rep : ∀ c : Kˣ ⧸ unitFiltration K k, ∃ a : Kˣ, q a = c)
  refine ⟨hfin_q.toFinset.image rep, fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_, fun u huS ↦ ?_⟩
  · rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
    rcases hfin_q.mem_toFinset.mp hc with ⟨u, huS, hqu⟩
    exact ⟨u, huS, QuotientGroup.eq.mp ((hrep_spec c).trans hqu.symm)⟩
  · rw [Set.disjoint_left]; intro x hxa hxb
    rcases Finset.mem_image.mp ha with ⟨ca, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, _, rfl⟩
    rcases hxa with ⟨ua, hua, rfl⟩; rcases hxb with ⟨ub, hub, heq⟩; simp only [smul_eq_mul] at heq
    have h1 : (rep ca)⁻¹ * rep cb = ua * ub⁻¹ := by
      calc (rep ca)⁻¹ * rep cb = (rep ca)⁻¹ * (rep cb * ub) * ub⁻¹ := by group
        _ = (rep ca)⁻¹ * (rep ca * ua) * ub⁻¹ := by rw [heq]
        _ = ua * ub⁻¹ := by group
    have hq_eq : q (rep ca) = q (rep cb) := QuotientGroup.eq.mpr
      (h1 ▸ (unitFiltration K k).mul_mem hua ((unitFiltration K k).inv_mem hub))
    rw [show q (rep ca) = ca from hrep_spec ca, show q (rep cb) = cb from hrep_spec cb] at hq_eq
    exact hab (congrArg rep hq_eq)
  · have hqu : q u ∈ hfin_q.toFinset := hfin_q.mem_toFinset.mpr ⟨u, huS, rfl⟩
    exact ⟨rep (q u), Finset.mem_image_of_mem rep hqu, (rep (q u))⁻¹ * u,
      QuotientGroup.eq.mp (hrep_spec (q u)), by simp [smul_eq_mul]⟩

private lemma coset_unitFiltration_indicator_mem_localSchwartz (a : Kˣ) (k : ℕ) :
    (Units.val '' (a • (unitFiltration K k : Set Kˣ))).indicator (fun _ ↦ (1 : ℂ)) ∈
      localSchwartz K :=
  localSchwartz_indicator_isCompact_isOpen
    (((isCompact_unitFiltration k).image (continuous_const_mul a)).image Units.continuous_val)
    ((IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).isOpenMap _
      ((isOpen_unitFiltration k).smul a)) 1

private lemma localMulAction_indicator_unitFiltration (a : Kˣ) (k : ℕ) :
    localMulAction a ((Units.val '' (unitFiltration K k : Set Kˣ)).indicator fun _ ↦ (1 : ℂ)) =
    (Units.val '' (a • (unitFiltration K k : Set Kˣ))).indicator fun _ ↦ (1 : ℂ) := by
  ext x; rw [localMulAction_apply]
  have hmem : (((a⁻¹ : Kˣ) : K) * x) ∈ Units.val '' (unitFiltration K k : Set Kˣ) ↔
      x ∈ Units.val '' (a • (unitFiltration K k : Set Kˣ)) := by
    simp only [mem_image, mem_smul_set, smul_eq_mul, SetLike.mem_coe]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨a * u, ⟨u, hu, rfl⟩, by simp [hux]⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, by simp [← h]⟩⟩
  by_cases hx : x ∈ Units.val '' (a • (unitFiltration K k : Set Kˣ))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]

private lemma exists_unitFiltration_coset_sum_of_mem_puncturedLocalSchwartz
    {f : K → ℂ} (hf : f ∈ puncturedLocalSchwartz K) :
    ∃ (k : ℕ) (s : Finset Kˣ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (a • (unitFiltration K k : Set Kˣ))
        (b • (unitFiltration K k : Set Kˣ))) ∧
      f = ∑ a ∈ s, f (a : K) •
        (Units.val '' (a • (unitFiltration K k : Set Kˣ))).indicator fun _ ↦ (1 : ℂ) := by
  classical
  rcases mem_puncturedLocalSchwartz_iff.mp hf with ⟨⟨hf_lc, hf_supp⟩, hf0⟩
  let S : Set Kˣ := Units.val ⁻¹' tsupport f
  have hS_img : Units.val '' S = tsupport f := by
    ext x; simp only [S, mem_image, mem_preimage]
    exact ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦
      ⟨Units.mk0 x (fun h0 ↦ hf0 (h0 ▸ hx)), by simpa using hx, Units.val_mk0 _⟩⟩
  have hS_compact : IsCompact S :=
    Units.isEmbedding_val₀.isCompact_iff.mpr (hS_img ▸ hf_supp.isCompact)
  have hconst_nhds (u : Kˣ) :
      ∃ m : ℕ, ∀ v ∈ unitFiltration K m, f ((u * v : Kˣ) : K) = f (u : K) := by
    have hev : {w : Kˣ | f (w : K) = f (u : K)} ∈ 𝓝 (u * 1) := by
      rw [mul_one]; exact (hf_lc.comp_continuous Units.continuous_val).eventually_eq u
    obtain ⟨m, -, hm⟩ := (hasBasis_nhds_one_unitFiltration (K := K)).mem_iff.mp
      ((continuous_const_mul u).continuousAt.preimage_mem_nhds hev)
    exact ⟨m, fun v hv ↦ hm hv⟩
  choose m hm using hconst_nhds
  obtain ⟨t₀, -, ht₀_cov⟩ := hS_compact.elim_nhds_subcover
    (fun u ↦ u • (unitFiltration K (m u) : Set Kˣ)) fun u _ ↦
    ((isOpen_unitFiltration (m u)).smul u).mem_nhds ⟨1, one_mem _, mul_one u⟩
  let k : ℕ := t₀.sup m
  have hf_inv (u : Kˣ) {v : Kˣ} (hv : v ∈ unitFiltration K k) :
      f ((u * v : Kˣ) : K) = f (u : K) := by
    by_cases hu_cov : ∃ z ∈ t₀, u ∈ z • (unitFiltration K (m z) : Set Kˣ)
    · rcases hu_cov with ⟨z, hz, w, hw, rfl⟩
      have hv_mz := unitFiltration_antitone (Finset.le_sup (f := m) hz) hv
      simp only [smul_eq_mul, mul_assoc]
      rw [hm z (w * v) ((unitFiltration K (m z)).mul_mem hw hv_mz), hm z w hw]
    · have hu0 : f (u : K) = 0 := by_contra fun hfu ↦ by
        rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport f hfu)) with ⟨z, hz, huz⟩
        exact hu_cov ⟨z, hz, huz⟩
      have huv0 : f ((u * v : Kˣ) : K) = 0 := by_contra fun hfuv ↦ by
        rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport f hfuv)) with ⟨z, hz, w, hw, hzw⟩
        have hv_mz := unitFiltration_antitone (Finset.le_sup (f := m) hz) hv
        refine hu_cov ⟨z, hz, w * v⁻¹,
          (unitFiltration K (m z)).mul_mem hw ((unitFiltration K (m z)).inv_mem hv_mz), ?_⟩
        simp only [smul_eq_mul] at hzw ⊢; rw [← mul_assoc, hzw, mul_inv_cancel_right]
      rw [huv0, hu0]
  obtain ⟨s, -, hdisj, hcov⟩ := exists_coset_representatives_unitFiltration hS_compact k
  refine ⟨k, s, hdisj, funext fun x ↦ ?_⟩; rw [Finset.sum_apply]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [image_eq_zero_of_notMem_tsupport hf0, eq_comm]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [Pi.smul_apply, Set.indicator_of_notMem (by rintro ⟨u, -, hu0⟩; exact u.ne_zero hu0),
        smul_zero]
  · let u : Kˣ := Units.mk0 x hx0; rw [show x = (u : K) from (Units.val_mk0 hx0).symm]
    by_cases hus : ∃ a ∈ s, u ∈ a • (unitFiltration K k : Set Kˣ)
    · rcases hus with ⟨a, ha, hua⟩
      have hu_img : (u : K) ∈ Units.val '' (a • (unitFiltration K k : Set Kˣ)) := ⟨u, hua, rfl⟩
      rw [Finset.sum_eq_single a]
      · rw [Pi.smul_apply, Set.indicator_of_mem hu_img, smul_eq_mul, mul_one]
        rcases hua with ⟨v, hv, huv⟩; rw [← huv]; exact hf_inv a hv
      · intro b hb hba
        have hnot : (u : K) ∉ Units.val '' (b • (unitFiltration K k : Set Kˣ)) := by
          rintro ⟨w, hwb, hwu⟩
          exact Set.disjoint_left.mp (hdisj a ha b hb hba.symm) hua ((Units.ext hwu) ▸ hwb)
        rw [Pi.smul_apply, Set.indicator_of_notMem hnot, smul_zero]
      · exact fun ha' ↦ (ha' ha).elim
    · push Not at hus
      have hfu0 : f (u : K) = 0 := by_contra fun hfu ↦ by
        rcases hcov u (subset_tsupport f hfu) with ⟨a, ha, hua⟩; exact hus a ha hua
      rw [hfu0, eq_comm]
      exact Finset.sum_eq_zero fun a ha ↦ by
        have hnot : (u : K) ∉ Units.val '' (a • (unitFiltration K k : Set Kˣ)) := by
          rintro ⟨w, hwa, hwu⟩; exact hus a ha ((Units.ext hwu) ▸ hwa)
        rw [Pi.smul_apply, Set.indicator_of_notMem hnot, smul_zero]

section PuncturedBorel
variable [MeasurableSpace K] [BorelSpace K]

/-- **Evaluation on the unit sphere:** for any smooth nontrivial unitary additive character
$\psi$ and self-dual additive Haar measure $\nu$, pairing against
$\mathbf{1}_{\mathcal{O}_K^\times}$ gives $-1$. -/
theorem localLogFourierPairing_indicator_valuationSphere_zero
    {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {ν : Measure K} (hν : IsSelfDualAddHaar ψ ν) :
    localLogFourierPairing ψ ν ((valuationSphere K 0).indicator fun _ ↦ (1 : ℂ)) = -1 := by
  have _ : ν.IsAddHaarMeasure := hν.1; obtain ⟨c, hc_triv, hc_nontriv⟩ := hψ.exists_conductor
  let f₀ : K → ℂ := (valuationBall K 0).indicator fun _ ↦ 1
  let f₁ : K → ℂ := (valuationBall K 1).indicator fun _ ↦ 1
  have hf₀ : f₀ ∈ localSchwartz K := localSchwartz_indicator_isCompact_isOpen
    (isCompact_valuationBall K 0) (isOpen_valuationBall K 0) 1
  have hf₁ : f₁ ∈ localSchwartz K := localSchwartz_indicator_isCompact_isOpen
    (isCompact_valuationBall K 1) (isOpen_valuationBall K 1) 1
  have hind_eq : ((valuationSphere K 0).indicator fun _ ↦ (1 : ℂ)) = f₀ + (-1 : ℂ) • f₁ := by
    ext x; dsimp only [f₀, f₁]
    rw [valuationSphere_eq_sdiff, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : x ∈ valuationBall K 0
    · by_cases h1 : x ∈ valuationBall K 1
      · rw [Set.indicator_of_notMem (show x ∉ _ \ _ from fun h ↦ h.2 h1),
          Set.indicator_of_mem h0, Set.indicator_of_mem h1]; ring
      · rw [Set.indicator_of_mem (show x ∈ _ \ _ from ⟨h0, h1⟩),
          Set.indicator_of_mem h0, Set.indicator_of_notMem h1]; ring
    · have h1 : x ∉ valuationBall K 1 := fun h ↦ h0 (valuationBall_antitone K (by omega) h)
      rw [Set.indicator_of_notMem (show x ∉ _ \ _ from fun h ↦ h0 h.1),
        Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]; ring
  have hpair_ball (n : ℤ) :
      localLogFourierPairing ψ ν ((valuationBall K n).indicator fun _ ↦ (1 : ℂ)) =
        -(((c - n : ℝ) + ((Nat.card 𝓀[K] : ℝ) - 1)⁻¹ : ℝ) : ℂ) := by
    rw [localLogFourierPairing_def]
    simp_rw [localFourier1D_indicator_valuationBall hc_triv hc_nontriv ν n]
    rw [show (fun x ↦ localLogNormQuot K x * ((ν.real (valuationBall K n) : ℂ) *
          (valuationBall K (c - n)).indicator (fun _ ↦ (1 : ℂ)) x)) =
        fun x ↦ (ν.real (valuationBall K n) : ℂ) *
          (valuationBall K (c - n)).indicator (localLogNormQuot K) x by
        ext x; by_cases hx : x ∈ valuationBall K (c - n) <;> simp [hx, mul_comm],
      integral_const_mul, integral_indicator (isOpen_valuationBall K (c - n)).measurableSet,
      setIntegral_valuationBall_localLogNormQuot ν (c - n)]
    have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hprod_one : ν.real (valuationBall K n) * ν.real (valuationBall K (c - n)) = 1 := by
      rw [measureReal_valuationBall_of_isSelfDualAddHaar hc_triv hc_nontriv hν n,
        measureReal_valuationBall_of_isSelfDualAddHaar hc_triv hc_nontriv hν (c - n)]
      have hsq := Real.mul_self_sqrt (zpow_nonneg hq_pos.le c)
      calc _ = (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c) * Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ c)) *
            ((Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ) * (Nat.card 𝓀[K] : ℝ) ^ (-(c - n) : ℤ)) := by ring
        _ = (Nat.card 𝓀[K] : ℝ) ^ c * (Nat.card 𝓀[K] : ℝ) ^ (-c : ℤ) := by
            rw [hsq, ← zpow_add₀ hq_pos.ne', show -n + -(c - n) = -c by ring]
        _ = 1 := by rw [← zpow_add₀ hq_pos.ne', add_neg_cancel, zpow_zero]
    rw [mul_neg, ← Complex.ofReal_mul, ← mul_assoc, hprod_one, one_mul]; push_cast; rfl
  rw [hind_eq, localLogFourierPairing_add hψ.1 hν hf₀ ((localSchwartz K).smul_mem _ hf₁),
    localLogFourierPairing_smul, hpair_ball 0, hpair_ball 1]; push_cast; ring

/-- **Explicit evaluation of the logarithmic Fourier pairing on punctured Schwartz functions:**
for any smooth nontrivial unitary additive character $\psi$, self-dual additive Haar measure $\nu$,
multiplicative Haar measure $\mu$ on $K^\times$, and $f \in C_c^\infty(K \setminus \{0\})$,
$$\int_K \frac{\log |x|_K}{\log q_K}\,(\mathcal{F}_{\psi, \nu} f)(x)\,d\nu(x)
  = -\mu(\mathcal{O}_K^\times)^{-1} \int_{K^\times} f(g)\,d\mu(g).$$ -/
theorem localLogFourierPairing_of_mem_puncturedLocalSchwartz [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ) {ν : Measure K} (hν : IsSelfDualAddHaar ψ ν)
    (μ : Measure Kˣ) [μ.IsHaarMeasure] {f : K → ℂ} (hf : f ∈ puncturedLocalSchwartz K) :
    localLogFourierPairing ψ ν f =
      -((μ.real (unitFiltration K 0 : Set Kˣ) : ℂ)⁻¹) * ∫ g : Kˣ, f g ∂μ := by
  have hμ0_pos : 0 < μ.real (unitFiltration K 0 : Set Kˣ) :=
    ENNReal.toReal_pos ((isOpen_unitFiltration 0).measure_ne_zero μ ⟨1, one_mem _⟩)
      (isCompact_unitFiltration 0).measure_lt_top.ne
  have hcoset_val (a : Kˣ) (k : ℕ) : localLogFourierPairing ψ ν
      ((Units.val '' (a • (unitFiltration K k : Set Kˣ))).indicator fun _ ↦ (1 : ℂ)) =
      -((μ.real (unitFiltration K 0 : Set Kˣ) : ℂ)⁻¹) *
        (μ.real (a • (unitFiltration K k : Set Kˣ)) : ℂ) := by
    have hinv_a (b : Kˣ) : localLogFourierPairing ψ ν
          ((Units.val '' (b • (unitFiltration K k : Set Kˣ))).indicator fun _ ↦ (1 : ℂ)) =
        localLogFourierPairing ψ ν
          ((Units.val '' (unitFiltration K k : Set Kˣ)).indicator fun _ ↦ (1 : ℂ)) := by
      rw [← localMulAction_indicator_unitFiltration b k,
        localLogFourierPairing_localMulAction hν
          (by simpa using coset_unitFiltration_indicator_mem_localSchwartz 1 k),
        Set.indicator_of_notMem (by rintro ⟨u, -, hu0⟩; exact u.ne_zero hu0), mul_zero, sub_zero]
    have hvol_smul (b : Kˣ) :
        μ.real (b • (unitFiltration K k : Set Kˣ)) = μ.real (unitFiltration K k : Set Kˣ) := by
      rw [Measure.real, Measure.real, measure_smul]
    rw [hinv_a a, hvol_smul a]
    obtain ⟨t, ht_near, ht_disj, ht_cov⟩ :=
      exists_coset_representatives_unitFiltration (isCompact_unitFiltration (K := K) 0) k
    have ht_sub (b : Kˣ) (hb : b ∈ t) :
        b • (unitFiltration K k : Set Kˣ) ⊆ (unitFiltration K 0 : Set Kˣ) := by
      rcases ht_near b hb with ⟨u, hu0, hbu⟩
      have hb0 : b ∈ unitFiltration K 0 := by
        rw [show b = u * (b⁻¹ * u)⁻¹ by group]
        exact (unitFiltration K 0).mul_mem hu0
          ((unitFiltration K 0).inv_mem (unitFiltration_antitone (Nat.zero_le k) hbu))
      rintro _ ⟨v, hv, rfl⟩
      exact (unitFiltration K 0).mul_mem hb0 (unitFiltration_antitone (Nat.zero_le k) hv)
    have hvol_U0 : μ.real (unitFiltration K 0 : Set Kˣ) =
        (t.card : ℝ) * μ.real (unitFiltration K k : Set Kˣ) := by
      have hU0_eq : (unitFiltration K 0 : Set Kˣ) = ⋃ b ∈ t, b • (unitFiltration K k : Set Kˣ) := by
        ext u; simp only [mem_iUnion]
        exact ⟨fun hu ↦ by rcases ht_cov u hu with ⟨b, hb, hub⟩; exact ⟨b, hb, hub⟩,
          fun ⟨b, hb, hub⟩ ↦ ht_sub b hb hub⟩
      rw [hU0_eq, measureReal_biUnion_finset (fun b hb c hc hbc ↦ ht_disj b hb c hc hbc)
          (fun b _ ↦ ((isOpen_unitFiltration k).smul b).measurableSet)
          (fun b _ ↦ ((isCompact_unitFiltration k).image
            (continuous_const_mul b)).measure_lt_top.ne)]
      simp_rw [hvol_smul, Finset.sum_const, nsmul_eq_mul]
    have hS0_ind : ((valuationSphere K 0).indicator fun _ ↦ (1 : ℂ)) =
        ∑ b ∈ t, (Units.val '' (b • (unitFiltration K k : Set Kˣ))).indicator fun _ ↦ (1 : ℂ) := by
      ext x; rw [← image_unitFiltration_zero_eq_valuationSphere_zero, Finset.sum_apply]
      by_cases hx : x ∈ Units.val '' (unitFiltration K 0 : Set Kˣ)
      · rw [Set.indicator_of_mem hx]; rcases hx with ⟨u, hu0, rfl⟩
        rcases ht_cov u hu0 with ⟨b, hb, hub⟩
        have hu_img : (u : K) ∈ Units.val '' (b • (unitFiltration K k : Set Kˣ)) := ⟨u, hub, rfl⟩
        rw [Finset.sum_eq_single b]
        · exact (Set.indicator_of_mem hu_img (fun _ : K ↦ (1 : ℂ))).symm
        · intro c hc hcb
          have hnot : (u : K) ∉ Units.val '' (c • (unitFiltration K k : Set Kˣ)) := by
            rintro ⟨w, hwc, hwu⟩
            exact Set.disjoint_left.mp (ht_disj b hb c hc hcb.symm) hub ((Units.ext hwu) ▸ hwc)
          exact Set.indicator_of_notMem hnot (fun _ : K ↦ (1 : ℂ))
        · exact fun hb' ↦ (hb' hb).elim
      · rw [Set.indicator_of_notMem hx, eq_comm]
        exact Finset.sum_eq_zero fun b hb ↦
          Set.indicator_of_notMem (fun h ↦ hx (Set.image_mono (ht_sub b hb) h))
            (fun _ : K ↦ (1 : ℂ))
    have hpair_S0 : (-1 : ℂ) = (t.card : ℂ) * localLogFourierPairing ψ ν
        ((Units.val '' (unitFiltration K k : Set Kˣ)).indicator fun _ ↦ (1 : ℂ)) := by
      rw [← localLogFourierPairing_indicator_valuationSphere_zero hψ hν, hS0_ind,
        localLogFourierPairing_sum hψ.1 hν t fun b _ ↦
          coset_unitFiltration_indicator_mem_localSchwartz b k]
      simp_rw [hinv_a, Finset.sum_const, nsmul_eq_mul]
    have ht_ne : (t.card : ℂ) ≠ 0 := fun h0 ↦ by
      have ht0 : (t.card : ℝ) = 0 := by exact_mod_cast h0
      rw [ht0, zero_mul] at hvol_U0; exact hμ0_pos.ne' hvol_U0
    have hvol_c : (μ.real (unitFiltration K 0 : Set Kˣ) : ℂ) =
        (t.card : ℂ) * (μ.real (unitFiltration K k : Set Kˣ) : ℂ) := by exact_mod_cast hvol_U0
    apply mul_left_cancel₀ ht_ne; rw [← hpair_S0]
    calc (-1 : ℂ) = -((μ.real (unitFiltration K 0 : Set Kˣ) : ℂ)⁻¹ *
            (μ.real (unitFiltration K 0 : Set Kˣ) : ℂ)) := by
          rw [inv_mul_cancel₀ (by exact_mod_cast hμ0_pos.ne')]
      _ = (t.card : ℂ) * (-((μ.real (unitFiltration K 0 : Set Kˣ) : ℂ)⁻¹) *
            (μ.real (unitFiltration K k : Set Kˣ) : ℂ)) := by rw [hvol_c]; ring
  obtain ⟨k, s, _, hf_eq⟩ := exists_unitFiltration_coset_sum_of_mem_puncturedLocalSchwartz hf
  have hL : localLogFourierPairing ψ ν f = ∑ a ∈ s, f (a : K) *
      (-((μ.real (unitFiltration K 0 : Set Kˣ) : ℂ)⁻¹) *
        (μ.real (a • (unitFiltration K k : Set Kˣ)) : ℂ)) := by
    conv_lhs => rw [hf_eq]
    rw [localLogFourierPairing_sum hψ.1 hν s fun a _ ↦
      (localSchwartz K).smul_mem _ (coset_unitFiltration_indicator_mem_localSchwartz a k)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [localLogFourierPairing_smul, hcoset_val a k]
  have hR_int : ∫ g : Kˣ, f (g : K) ∂μ =
      ∑ a ∈ s, f (a : K) * (μ.real (a • (unitFiltration K k : Set Kˣ)) : ℂ) := by
    have hpt (g : Kˣ) : f (g : K) = ∑ a ∈ s, f (a : K) *
        (a • (unitFiltration K k : Set Kˣ)).indicator (fun _ ↦ (1 : ℂ)) g := by
      conv_lhs => rw [hf_eq]; rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Pi.smul_apply, smul_eq_mul]; congr 1
      have hmem : (g : K) ∈ Units.val '' (a • (unitFiltration K k : Set Kˣ)) ↔
          g ∈ a • (unitFiltration K k : Set Kˣ) :=
        ⟨fun ⟨w, hw, hwg⟩ ↦ (Units.ext hwg) ▸ hw, fun hg ↦ ⟨g, hg, rfl⟩⟩
      by_cases hg : g ∈ a • (unitFiltration K k : Set Kˣ)
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hmem.mpr hg)]
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt hmem.mp hg)]
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum s fun a _ ↦
      Integrable.const_mul ((integrableOn_const ((isCompact_unitFiltration k).image
        (continuous_const_mul a)).measure_ne_top).integrable_indicator
        ((isOpen_unitFiltration k).smul a).measurableSet) _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul,
      integral_indicator_const _ ((isOpen_unitFiltration k).smul a).measurableSet,
      Complex.real_smul, mul_one]
  rw [hL, hR_int, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Under `localMulHaar K`, the punctured evaluation simplifies to
`- ∫ g : Kˣ, f g ∂localMulHaar K`. -/
theorem localLogFourierPairing_of_mem_puncturedLocalSchwartz_localMulHaar
    [MeasurableSpace Kˣ] [BorelSpace Kˣ] {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {ν : Measure K} (hν : IsSelfDualAddHaar ψ ν) {f : K → ℂ} (hf : f ∈ puncturedLocalSchwartz K) :
    localLogFourierPairing ψ ν f = - ∫ g : Kˣ, f g ∂(localMulHaar K) := by
  rw [localLogFourierPairing_of_mem_puncturedLocalSchwartz hψ hν (localMulHaar K) hf,
    Measure.real, localMulHaar_unitFiltration_zero_raw, ENNReal.toReal_one]; simp

/-- **Uniqueness of the logarithmic kernel:** if $J : K \to \mathbb{C}$ is continuous on
$K \setminus \{0\}$, satisfies $J(1) = 0$, is integrable against every Schwartz--Bruhat function,
and agrees with `localLogFourierPairing ψ ν` on `puncturedLocalSchwartz K`, then
$J(x) = \log |x|_K / \log q_K$ for every $x \ne 0$. -/
theorem eq_localLogNormQuot_of_pairing_eq {ψ : AddChar K ℂ} {ν : Measure K}
    (hν : IsSelfDualAddHaar ψ ν) {J : K → ℂ} (hJ_cont : ContinuousOn J {x : K | x ≠ 0})
    (hJ_one : J 1 = 0) (hJ_int : ∀ g ∈ localSchwartz K, Integrable (fun x ↦ J x * g x) ν)
    (hJ_pair : ∀ f ∈ puncturedLocalSchwartz K,
      ∫ x, J x * localFourier1D ψ ν f x ∂ν = localLogFourierPairing ψ ν f) :
    ∀ x : K, x ≠ 0 → J x = localLogNormQuot K x := by
  have _ : ν.IsAddHaarMeasure := hν.1
  let D : K → ℂ := fun x ↦ J x - localLogNormQuot K x
  have hD_cont : ContinuousOn D {x : K | x ≠ 0} := hJ_cont.sub (continuousOn_localLogNormQuot K)
  have hD_one : D 1 = 0 := by simp [D, hJ_one]
  have hball_s (a : K) (n : ℤ) :
      (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) ∈ localSchwartz K :=
    localSchwartz_indicator_isCompact_isOpen ((isCompact_valuationBall K n).vadd a)
      ((isOpen_valuationBall K n).vadd a) 1
  have hD_int_zero (g : K → ℂ) (hg : g ∈ zeroIntegralLocalSchwartz K ν) :
      ∫ x, D x * g x ∂ν = 0 := by
    rcases mem_zeroIntegralLocalSchwartz_iff.mp hg with ⟨hg_s, hg_int⟩
    have hf_p : localFourier1DInv ψ ν g ∈ puncturedLocalSchwartz K := by
      rw [mem_puncturedLocalSchwartz_iff_apply_zero (hν.localFourier1DInv_mem_localSchwartz hg_s),
        localFourier1DInv_zero]; exact hg_int
    have hpair := hJ_pair _ hf_p; rw [localLogFourierPairing_def, (hν.2 g hg_s).2.2] at hpair
    rw [show (fun x ↦ D x * g x) = fun x ↦ J x * g x - localLogNormQuot K x * g x by
        ext x; dsimp [D]; ring,
      integral_sub (hJ_int g hg_s) (integrable_localLogNormQuot_mul_of_mem_localSchwartz ν hg_s),
      hpair, sub_self]
  have hD_intOn (a : K) (n : ℤ) : IntegrableOn D (a +ᵥ valuationBall K n) ν := by
    have hint : Integrable (fun x ↦ D x *
        (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x) ν := by
      rw [show (fun x ↦ D x * (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x) =
          fun x ↦ J x * (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x -
            localLogNormQuot K x * (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x by
          ext x; dsimp [D]; ring]
      exact (hJ_int _ (hball_s a n)).sub
        (integrable_localLogNormQuot_mul_of_mem_localSchwartz ν (hball_s a n))
    rw [show (fun x ↦ D x * (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x) =
        (a +ᵥ valuationBall K n).indicator D by
        ext x; by_cases hx : x ∈ a +ᵥ valuationBall K n <;> simp [hx],
      integrable_indicator_iff ((isOpen_valuationBall K n).vadd a).measurableSet] at hint
    exact hint
  have havg_close (a : K) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
      ‖((ν.real (valuationBall K n) : ℂ)⁻¹) *
        (∫ u in a +ᵥ valuationBall K n, D u ∂ν) - D a‖ ≤ ε := by
    have hball : D ⁻¹' Metric.ball (D a) ε ∈ 𝓝 (a + 0) := by
      rw [add_zero]
      exact (hD_cont.continuousAt (isOpen_ne.mem_nhds ha)).preimage_mem_nhds
        (Metric.ball_mem_nhds (D a) hε)
    have hnhds : {v : K | ‖D (a + v) - D a‖ < ε} ∈ 𝓝 (0 : K) :=
      mem_of_superset ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds hball)
        fun v hv ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hv
    obtain ⟨n₀, hn₀⟩ := exists_valuationBall_subset_of_mem_nhds_zero K hnhds
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hpos := measureReal_addHaar_valuationBall_pos ν n
    have hvol : ν.real (a +ᵥ valuationBall K n) = ν.real (valuationBall K n) := by
      rw [measureReal_def, measure_vadd, ← measureReal_def]
    have hfin : ν (a +ᵥ valuationBall K n) ≠ ∞ :=
      ((isCompact_valuationBall K n).vadd a).measure_lt_top.ne
    have hrew : ((ν.real (valuationBall K n) : ℂ)⁻¹) *
          (∫ u in a +ᵥ valuationBall K n, D u ∂ν) - D a =
        ((ν.real (valuationBall K n) : ℂ)⁻¹) * ∫ u in a +ᵥ valuationBall K n, (D u - D a) ∂ν := by
      rw [integral_sub (hD_intOn a n) (integrableOn_const hfin), setIntegral_const, hvol,
        Complex.real_smul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hpos.ne'),
        one_mul]
    rw [hrew, norm_mul, norm_inv, Complex.norm_of_nonneg hpos.le]
    have hbound :
        ‖∫ u in a +ᵥ valuationBall K n, (D u - D a) ∂ν‖ ≤ ε * ν.real (valuationBall K n) :=
      (norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_on ((hD_intOn a n).sub (integrableOn_const hfin)).norm
          (integrableOn_const hfin) ((isOpen_valuationBall K n).vadd a).measurableSet
          fun u ⟨v, hv, huv⟩ ↦ by
            rw [← huv]; exact le_of_lt (hn₀ (valuationBall_antitone K hn hv))).trans_eq
          (by rw [setIntegral_const, hvol, smul_eq_mul, mul_comm])
    exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp [hpos.ne'])
  intro x hx; suffices hDx : D x = 0 from sub_eq_zero.mp hDx
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  obtain ⟨n₁, hn₁⟩ := havg_close x hx (half_pos hε)
  obtain ⟨n₂, hn₂⟩ := havg_close (1 : K) one_ne_zero (half_pos hε)
  set n : ℤ := max n₁ n₂
  let g_n : K → ℂ := (x +ᵥ valuationBall K n).indicator (fun _ ↦ 1) -
    ((1 : K) +ᵥ valuationBall K n).indicator (fun _ ↦ 1)
  have hg_int : ∫ u, g_n u ∂ν = 0 := by
    change ∫ u, ((x +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) u -
      ((1 : K) +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) u) ∂ν = 0
    rw [integral_sub (localSchwartz_integrable ν (hball_s x n))
        (localSchwartz_integrable ν (hball_s 1 n)),
      integral_indicator_const _ ((isOpen_valuationBall K n).vadd x).measurableSet,
      integral_indicator_const _ ((isOpen_valuationBall K n).vadd (1 : K)).measurableSet,
      measureReal_def, measure_vadd, measureReal_def, measure_vadd, sub_self]
  have hzero := hD_int_zero g_n ⟨sub_mem (hball_s x n) (hball_s 1 n), hg_int⟩
  have heq_int : ∫ u in x +ᵥ valuationBall K n, D u ∂ν =
      ∫ u in (1 : K) +ᵥ valuationBall K n, D u ∂ν := by
    rw [show (fun u ↦ D u * g_n u) = fun u ↦ (x +ᵥ valuationBall K n).indicator D u -
          ((1 : K) +ᵥ valuationBall K n).indicator D u by
        ext u; dsimp only [g_n, Pi.sub_apply]; rw [mul_sub]; congr 1
        · by_cases h : u ∈ x +ᵥ valuationBall K n <;> simp [h]
        · by_cases h : u ∈ (1 : K) +ᵥ valuationBall K n <;> simp [h],
      integral_sub ((integrable_indicator_iff ((isOpen_valuationBall K n).vadd x).measurableSet).mpr
          (hD_intOn x n))
        ((integrable_indicator_iff ((isOpen_valuationBall K n).vadd (1 : K)).measurableSet).mpr
          (hD_intOn (1 : K) n)),
      integral_indicator ((isOpen_valuationBall K n).vadd x).measurableSet,
      integral_indicator ((isOpen_valuationBall K n).vadd (1 : K)).measurableSet] at hzero
    exact sub_eq_zero.mp hzero
  set A : ℂ := ((ν.real (valuationBall K n) : ℂ)⁻¹) * ∫ u in x +ᵥ valuationBall K n, D u ∂ν
  have h1 : ‖A - D x‖ ≤ ε / 2 := hn₁ n (le_max_left n₁ n₂)
  have h2 : ‖A‖ ≤ ε / 2 := by
    have h := hn₂ n (le_max_right n₁ n₂); rwa [← heq_int, hD_one, sub_zero] at h
  calc ‖D x‖ = ‖(D x - A) + A‖ := by ring_nf
    _ ≤ ‖D x - A‖ + ‖A‖ := norm_add_le _ _
    _ = ‖A - D x‖ + ‖A‖ := by rw [norm_sub_rev]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = 0 + ε := by ring

end PuncturedBorel
end PuncturedEvaluationAndUniqueness

/-! ### Specialization to Finite Places of a Number Field -/

section NumberFieldSpecialization
variable {F : Type*} [Field F] [NumberField F]

/-- At a finite place $v$ of a number field $F$, `normalizedAbsoluteValue` on $F_v$ equals `‖·‖`. -/
theorem normalizedAbsoluteValue_adicCompletion_eq_norm
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (normalizedAbsoluteValue (v.adicCompletion F) x : ℝ) = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [normalizedAbsoluteValue_apply_ne_zero x hx,
      IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm,
      NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx]
    have hval : -(normalizedValuation (v.adicCompletion F) (Units.mk0 x hx)).toAdd =
        WithZero.log (Valued.v x) := by
      have h := IsDedekindDomain.HeightOneSpectrum.normalizedValuationWithZero_adicCompletion v x
      rw [normalizedValuationWithZero_eq_exp_mk0 (v.adicCompletion F) hx,
        show (Valued.v x)⁻¹ = WithZero.exp (-WithZero.log (Valued.v x)) by
          rw [WithZero.exp_neg, WithZero.exp_log ((Valued.v).ne_zero_iff.mpr hx)],
        WithZero.exp_inj] at h; omega
    rw [hval, NNRat.cast_zpow, NNRat.cast_natCast]

/-- At a finite place $v$ of $F$, `localLogNormQuot (v.adicCompletion F) x = log ‖x‖ / log N(v)`. -/
theorem localLogNormQuot_adicCompletion
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    localLogNormQuot (v.adicCompletion F) x =
      ((Real.log ‖x‖ / Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) := by
  rw [localLogNormQuot_def, normalizedAbsoluteValue_adicCompletion_eq_norm v x,
    IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm]

/-- Multiplicative transformation law of the logarithmic Fourier pairing at a finite place $v$. -/
theorem localLogFourierPairing_adicCompletion_localMulAction
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    {ψ : AddChar (v.adicCompletion F) ℂ} {ν : Measure (v.adicCompletion F)}
    (hν : IsSelfDualAddHaar ψ ν) {f : v.adicCompletion F → ℂ}
    (hf : f ∈ localSchwartz (v.adicCompletion F)) (g : (v.adicCompletion F)ˣ) :
    localLogFourierPairing ψ ν (localMulAction g f) = localLogFourierPairing ψ ν f -
      ((Real.log ‖(g : v.adicCompletion F)‖ /
        Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) * f 0 := by
  rw [localLogFourierPairing_localMulAction hν hf g, localLogNormQuot_adicCompletion v]

/-- Punctured-Schwartz evaluation of the logarithmic Fourier pairing at a finite place $v$. -/
theorem localLogFourierPairing_adicCompletion_of_mem_puncturedLocalSchwartz
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ]
    {ψ : AddChar (v.adicCompletion F) ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {ν : Measure (v.adicCompletion F)} (hν : IsSelfDualAddHaar ψ ν)
    {f : v.adicCompletion F → ℂ} (hf : f ∈ puncturedLocalSchwartz (v.adicCompletion F)) :
    localLogFourierPairing ψ ν f =
      - ∫ g : (v.adicCompletion F)ˣ, f g ∂(localMulHaar (v.adicCompletion F)) :=
  localLogFourierPairing_of_mem_puncturedLocalSchwartz_localMulHaar hψ hν hf

/-- Punctured-Schwartz evaluation at a finite place $v$ for any multiplicative Haar measure $\mu$
on $F_v^\times$, matching $\mu(\mathcal{O}_{F_v}^\times)^{-1} \int_{F_v^\times} f(g)\,d\mu(g)$. -/
theorem localLogFourierPairing_adicCompletion_of_mem_puncturedLocalSchwartz_haar
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ]
    {ψ : AddChar (v.adicCompletion F) ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {ν : Measure (v.adicCompletion F)} (hν : IsSelfDualAddHaar ψ ν)
    (μ : Measure (v.adicCompletion F)ˣ) [μ.IsHaarMeasure]
    {f : v.adicCompletion F → ℂ} (hf : f ∈ puncturedLocalSchwartz (v.adicCompletion F)) :
    localLogFourierPairing ψ ν f =
      -((μ.real (unitFiltration (v.adicCompletion F) 0 : Set (v.adicCompletion F)ˣ) : ℂ)⁻¹) *
        ∫ g : (v.adicCompletion F)ˣ, f g ∂μ :=
  localLogFourierPairing_of_mem_puncturedLocalSchwartz hψ hν μ hf

end NumberFieldSpecialization

end TauCeti.HeckeAnalytic
