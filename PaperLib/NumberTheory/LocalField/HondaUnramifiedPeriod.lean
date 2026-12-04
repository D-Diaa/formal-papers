module

public import PaperLib.NumberTheory.LocalField.LubinTatePeriod
public import PaperLib.RingTheory.FormalGroup.Honda
public import Mathlib.RingTheory.PowerSeries.Expand

import PaperLib.NumberTheory.LocalField.BoundedDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.NumberTheory.Padics.AlgebraicClosure
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.FormalGroup.FunctionalEquation
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Unramified Honda Formal Modules and Global Monna Valuation Formula

This module develops arbitrary-height unramified Honda formal modules and proves the global Monna
valuation formula unconditionally under standard Lean axioms:

1. **Unramified degree-`h` extensions and height-`h` Honda formal modules**: for any prime `p` and
   `h : ℕ+`, the unramified extension `F_h = ℚ_{p^h}` (`PaperLib.LubinTate.unramifiedExt`), its
   embeddings into `ℂ_[p]` and `𝓞_ℂ_[p]`, arithmetic Frobenius `unramifiedExtFrob`, continuous
   Galois action `padicComplexUnramGalEquiv`, integral formal endomorphisms `hondaEndo`, the
   period parameter `unramifiedPeriodParam p h = (p - 1)⁻¹ - (p ^ h - 1)⁻¹`, and the height-`h`
   Lubin--Tate period predicate `IsHondaUnramifiedPeriod`, together with the exact bridge at
   `h = 2` and the unconditional base case `h = 1`.
2. **Differential recurrence, Frobenius congruence, and global Monna valuation formula**: the
   formal-derivative recurrence `natCast_mul_eval_schneiderTeitelbaumPoly`, the `p`-th power
   functional equation `pow_exp_smul_log_hondaQuad`, and the unconditional theorem
   `complexVal_eval_schneiderTeitelbaumPoly_of_mem_int_of_complexVal` proving
   `v_p(P_n(Ω)) = w_p(n)` for every `n : ℕ` whenever `Ω : 𝓞_ℂ_[p]` has valuation
   `p / (p ^ 2 - 1)` and `P_m(Ω) ∈ 𝓞_ℂ_[p]` for all `m`.

## Main definitions

* `PaperLib.LubinTate.unramifiedExt`, `PaperLib.LubinTate.unramifiedExtToPadicComplex`,
  `PaperLib.LubinTate.unramifiedExtIntToPadicComplexInt`, `PaperLib.LubinTate.unramifiedExtFrob`,
  `PaperLib.LubinTate.padicComplexUnramGalEquiv`
* `PaperLib.LubinTate.hondaEndo`, `PaperLib.LubinTate.unramifiedPeriodParam`,
  `PaperLib.LubinTate.IsHondaUnramifiedPeriod`

## Main results

* `PaperLib.LubinTate.coeff_ofCoeffOne_honda_mem`, `PaperLib.LubinTate.hondaEndo_coeff_one`,
  `PaperLib.LubinTate.hondaEndo_eq_hondaQuadEndo`
* `PaperLib.LubinTate.unramifiedPeriodParam_one`, `PaperLib.LubinTate.unramifiedPeriodParam_two`,
  `PaperLib.LubinTate.isHondaUnramifiedPeriod_two_iff`,
  `PaperLib.LubinTate.heightOne_valuation_and_reciprocity_one`,
  `PaperLib.LubinTate.unramifiedPeriodParam_pos_of_two_le`,
  `PaperLib.LubinTate.unramifiedPeriodParam_lt_one`
* `PaperLib.LubinTate.natCast_mul_eval_schneiderTeitelbaumPoly`,
  `PaperLib.LubinTate.pow_exp_smul_log_hondaQuad`,
  `PaperLib.LubinTate.complexVal_eval_schneiderTeitelbaumPoly_of_mem_int_of_complexVal`

## Implementation notes

Paired 1-to-1
(`\label{sec:honda-unramified-period}`). Proved entirely under standard Lean axioms.

## References

* T. Honda, *On the theory of commutative formal groups*, Journal of the Mathematical Society of
  Japan **22**(2) (1970), 213--246, DOI: `10.2969/jmsj/02220213`.
* M. Hazewinkel, *Formal Groups and Applications*, 2nd ed., AMS Chelsea Publishing **375**,
  American Mathematical Society, 2012, DOI: `10.1090/chel/375`.
* P. Schneider and J. Teitelbaum, *`p`-adic Fourier theory*, Documenta Mathematica **6** (2001),
  447--481, Sections 2--3, DOI: `10.4171/dm/110`.
* K. Ardakov and L. Berger, *`p`-adic Fourier theory for $\mathbb{Q}_{p^2}$ and the Monna map*,
  Confluentes Mathematici **18** (2026), 71--79, Theorem A.
-/

public section

open scoped ValuativeRel PaperLib.FormalGroupHom
open LubinTate

namespace PaperLib.LubinTate

/-! ### 1. Unramified degree-`h` extensions and continuous Galois action -/

section UnramifiedExt

variable (p : ℕ) [Fact p.Prime] (h : ℕ+)

/-- The unique unramified extension of `ℚ_[p]` of degree `h` inside `PadicAlgCl p`. -/
@[expose] noncomputable def unramifiedExt : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) h

/-- The degree of `unramifiedExt p h` over `ℚ_[p]` is `h`. -/
theorem finrank_unramifiedExt : Module.finrank ℚ_[p] (unramifiedExt p h) = h :=
  TauCeti.finrank_unramifiedExtension h.pos.ne'

/-- `unramifiedExt p h` is finite-dimensional over `ℚ_[p]`. -/
instance instFiniteDimensionalUnramifiedExt : FiniteDimensional ℚ_[p] (unramifiedExt p h) :=
  TauCeti.finiteDimensional_unramifiedExtension ℚ_[p] (PadicAlgCl p) h

/-- Canonical valuative relation on `unramifiedExt p h` extending `ℚ_[p]`. -/
@[implicit_reducible]
noncomputable instance instValuativeRelUnramifiedExt : ValuativeRel (unramifiedExt p h) :=
  TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (PadicAlgCl p) (unramifiedExt p h)

/-- Canonical topology on `unramifiedExt p h` induced by its spectral norm. -/
@[implicit_reducible]
noncomputable instance instTopologicalSpaceUnramifiedExt : TopologicalSpace (unramifiedExt p h) :=
  TauCeti.finiteIntermediateFieldTopology ℚ_[p] (PadicAlgCl p) (unramifiedExt p h)

/-- The valuative relation on `unramifiedExt p h` extends that of `ℚ_[p]`. -/
instance instValuativeExtensionUnramifiedExt : ValuativeExtension ℚ_[p] (unramifiedExt p h) :=
  TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (PadicAlgCl p) (unramifiedExt p h)

/-- `unramifiedExt p h` is a nonarchimedean local field. -/
instance instIsNonarchimedeanLocalFieldUnramifiedExt :
    IsNonarchimedeanLocalField (unramifiedExt p h) :=
  TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (PadicAlgCl p)
    (unramifiedExt p h)

/-- `unramifiedExt p h / ℚ_[p]` is a Galois extension. -/
instance instIsGaloisUnramifiedExt : IsGalois ℚ_[p] (unramifiedExt p h) :=
  TauCeti.isGalois_unramifiedExtension ℚ_[p] (PadicAlgCl p) h

/-- `unramifiedExt p h / ℚ_[p]` is unramified. -/
instance instIsUnramifiedUnramifiedExt : TauCeti.IsUnramified ℚ_[p] (unramifiedExt p h) := by
  let _ : ValuativeRel (TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) h) :=
    instValuativeRelUnramifiedExt p h
  let _ : TopologicalSpace (TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) h) :=
    instTopologicalSpaceUnramifiedExt p h
  have _ : IsNonarchimedeanLocalField (TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) h) :=
    instIsNonarchimedeanLocalFieldUnramifiedExt p h
  have _ : ValuativeExtension ℚ_[p] (TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) h) :=
    instValuativeExtensionUnramifiedExt p h
  exact TauCeti.isUnramified_unramifiedExtension (K := ℚ_[p]) (Ω := PadicAlgCl p) (f := h)

/-- `unramifiedExt p h` has characteristic zero. -/
instance instCharZeroUnramifiedExt : CharZero (unramifiedExt p h) :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] (unramifiedExt p h)).injective

/-- Scalar multiplication by `unramifiedExt p h` on `PadicAlgCl p` is uniformly continuous. -/
instance instUniformContinuousConstSMulUnramifiedExt :
    UniformContinuousConstSMul (unramifiedExt p h) (PadicAlgCl p) :=
  uniformContinuousConstSMul_of_continuousConstSMul (unramifiedExt p h) (PadicAlgCl p)

/-- `ℚ_[p] → unramifiedExt p h → ℂ_[p]` forms a scalar tower. -/
instance instIsScalarTowerPadicUnramifiedExtPadicComplex :
    IsScalarTower ℚ_[p] (unramifiedExt p h) ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- `PadicAlgCl p` is an algebraic closure of `unramifiedExt p h`. -/
instance instIsAlgClosureUnramifiedExtPadicAlgCl :
    IsAlgClosure (unramifiedExt p h) (PadicAlgCl p) where
  isAlgClosed := inferInstance
  isAlgebraic := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (unramifiedExt p h)

/-- The canonical isometric ring embedding `unramifiedExt p h →+* ℂ_[p]`. -/
@[expose] noncomputable def unramifiedExtToPadicComplex : unramifiedExt p h →+* ℂ_[p] :=
  (UniformSpace.Completion.coeRingHom : PadicAlgCl p →+* ℂ_[p]).comp
    (unramifiedExt p h).val.toRingHom

/-- The canonical ring homomorphism `𝒪[unramifiedExt p h] →+* 𝓞_ℂ_[p]`. -/
@[expose] noncomputable def unramifiedExtIntToPadicComplexInt :
    𝒪[unramifiedExt p h] →+* 𝓞_ℂ_[p] :=
  ((unramifiedExtToPadicComplex p h).comp 𝒪[unramifiedExt p h].subtype).codRestrict _
    fun x ↦ by
      rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
        PadicComplex.valuation_coe]
      change ‖(((x : unramifiedExt p h) : PadicAlgCl p) : ℂ_[p])‖ ≤ 1
      rw [PadicComplex.norm_extends]
      exact (TauCeti.coe_mem_integerRing_iff_norm_le_one (unramifiedExt p h)
        (x : unramifiedExt p h)).mp x.2

/-- The arithmetic Frobenius automorphism of `unramifiedExt p h / ℚ_[p]`. -/
@[expose] noncomputable def unramifiedExtFrob : Gal(unramifiedExt p h / ℚ_[p]) :=
  TauCeti.frobeniusAlgEquiv

/-- The arithmetic Frobenius of `unramifiedExt p h / ℚ_[p]` has order `h`. -/
@[simp]
theorem orderOf_unramifiedExtFrob : orderOf (unramifiedExtFrob p h) = h := by
  rw [unramifiedExtFrob, TauCeti.orderOf_frobeniusAlgEquiv,
    TauCeti.IsUnramified.inertiaDegree_eq_finrank, finrank_unramifiedExt]

/-- Raising `unramifiedExtFrob p h` to the `h`-th power gives the identity. -/
@[simp]
theorem unramifiedExtFrob_pow : unramifiedExtFrob p h ^ (h : ℕ) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [orderOf_unramifiedExtFrob])

/-- The rational prime `p` is irreducible in `𝒪[unramifiedExt p h]`. -/
theorem irreducible_natCast_unramifiedExtInt : Irreducible (p : 𝒪[unramifiedExt p h]) := by
  have h0 : Irreducible (p : 𝒪[ℚ_[p]]) := TauCeti.Padic.irreducible_natCast_self p
  simpa only [map_natCast] using
    TauCeti.IsUnramified.irreducible_algebraMap (K := ℚ_[p]) (L := unramifiedExt p h) h0

private lemma isometry_algEquiv_padicAlgCl_unram
    (σ : PadicAlgCl p ≃ₐ[unramifiedExt p h] PadicAlgCl p) :
    Isometry (σ : PadicAlgCl p → PadicAlgCl p) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact AlgEquiv.norm_apply (σ.restrictScalars ℚ_[p]) (x - y)

/-- Continuous isometric extension of `σ : PadicAlgCl p ≃ₐ[unramifiedExt p h] PadicAlgCl p`
to an `unramifiedExt p h`-algebra automorphism of `ℂ_[p]`. -/
noncomputable def padicComplexUnramGalEquiv
    (σ : PadicAlgCl p ≃ₐ[unramifiedExt p h] PadicAlgCl p) :
    ℂ_[p] ≃ₐ[unramifiedExt p h] ℂ_[p] :=
  let e : ℂ_[p] ≃+* ℂ_[p] :=
    UniformSpace.Completion.mapRingEquiv σ.toRingEquiv
      (isometry_algEquiv_padicAlgCl_unram p h σ).continuous
      (isometry_algEquiv_padicAlgCl_unram p h σ.symm).continuous
  { e with
    commutes' := fun r ↦ by
      change UniformSpace.Completion.map (σ : PadicAlgCl p → PadicAlgCl p)
        (((r : unramifiedExt p h) : PadicAlgCl p) : ℂ_[p]) = _
      rw [UniformSpace.Completion.map_coe
        (isometry_algEquiv_padicAlgCl_unram p h σ).uniformContinuous]
      exact congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (σ.commutes r) }

/-- On `PadicAlgCl p`, `padicComplexUnramGalEquiv p h σ` restricts to `σ`. -/
@[simp]
theorem padicComplexUnramGalEquiv_coe
    (σ : PadicAlgCl p ≃ₐ[unramifiedExt p h] PadicAlgCl p) (x : PadicAlgCl p) :
    padicComplexUnramGalEquiv p h σ (x : ℂ_[p]) = (σ x : ℂ_[p]) :=
  UniformSpace.Completion.map_coe (isometry_algEquiv_padicAlgCl_unram p h σ).uniformContinuous x

/-- At height `2`, `padicComplexUnramGalEquiv p 2 σ` agrees pointwise with
`LubinTate.padicComplexGalEquiv p σ`. -/
theorem padicComplexUnramGalEquiv_two_eq
    (σ : PadicAlgCl p ≃ₐ[unramifiedQuadExt p] PadicAlgCl p) (z : ℂ_[p]) :
    padicComplexUnramGalEquiv p 2 σ z = LubinTate.padicComplexGalEquiv p σ z := by
  let σ' : PadicAlgCl p ≃ₐ[unramifiedExt p 2] PadicAlgCl p := σ
  have hcont2 : Continuous (LubinTate.padicComplexGalEquiv p σ) :=
    (Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, LubinTate.norm_padicComplexGalEquiv]).continuous
  refine UniformSpace.Completion.induction_on z ?_ fun x ↦ ?_
  · exact isClosed_eq UniformSpace.Completion.continuous_map hcont2
  · exact (padicComplexUnramGalEquiv_coe p 2 σ' x).trans
      (LubinTate.padicComplexGalEquiv_coe p σ x).symm

end UnramifiedExt

/-! ### 2. Height-`h` Honda formal endomorphisms and Lubin--Tate periods -/

section HondaHeightModule

variable (p : ℕ) [Fact p.Prime] (h : ℕ+)

private lemma frobenius_unram_mapsTo_integerRing :
    Set.MapsTo (unramifiedExtFrob p h).toRingHom
      (𝒪[unramifiedExt p h] : Set (unramifiedExt p h))
      (𝒪[unramifiedExt p h] : Set (unramifiedExt p h)) := fun x hx ↦ by
  have hmem := ((unramifiedExtFrob p h).integerRingEquiv ⟨x, hx⟩).2
  rwa [AlgEquiv.integerRingEquiv_apply, AlgEquiv.coe_smul_integerRing] at hmem

private lemma frobenius_unram_sub_pow_mem_p_mul :
    ∀ x ∈ (𝒪[unramifiedExt p h] : Set (unramifiedExt p h)),
      ∃ b ∈ (𝒪[unramifiedExt p h] : Set (unramifiedExt p h)),
        (unramifiedExtFrob p h).toRingHom x - x ^ p = (p : unramifiedExt p h) * b := by
  intro x hx; let y : 𝒪[unramifiedExt p h] := ⟨x, hx⟩
  have hval := TauCeti.valuation_frobeniusAlgEquiv_sub_pow (K := ℚ_[p]) y
  rw [Padic.natCard_residueField p] at hval
  let z : 𝒪[unramifiedExt p h] := (unramifiedExtFrob p h).integerRingEquiv y - y ^ p
  have hz_coe : (z : unramifiedExt p h) = (unramifiedExtFrob p h).toRingHom x - x ^ p := by
    simp [z, y]
  have hz_mem : z ∈ IsLocalRing.maximalIdeal 𝒪[unramifiedExt p h] :=
    (Valuation.mem_maximalIdeal_iff (v := ValuativeRel.valuation (unramifiedExt p h))).2
      (hz_coe ▸ hval)
  rw [(irreducible_natCast_unramifiedExtInt p h).maximalIdeal_eq,
    Ideal.mem_span_singleton] at hz_mem
  obtain ⟨b, hb⟩ := hz_mem
  exact ⟨(b : unramifiedExt p h), b.2, by rw [← hz_coe, hb, MulMemClass.coe_mul]; rfl⟩

private lemma p_mul_unramParam_mem (i : ℕ) :
    (p : unramifiedExt p h) * (if i = (h : ℕ) then (p : unramifiedExt p h)⁻¹ else 0) ∈
      (𝒪[unramifiedExt p h] : Set (unramifiedExt p h)) := by
  by_cases hi : i = (h : ℕ)
  · rw [ite_eq_left hi, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
    exact one_mem _
  · rw [ite_eq_right hi, mul_zero]; exact zero_mem _

private lemma frob_ringHom_pow_apply (k : ℕ) (x : unramifiedExt p h) :
    ((unramifiedExtFrob p h).toRingHom ^ k) x = (unramifiedExtFrob p h ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact congrArg (unramifiedExtFrob p h) ih

private lemma functionalEquationSum_hondaLog :
    (TauCeti.functionalEquationSum p (unramifiedExtFrob p h).toRingHom
        (fun i ↦ if i = (h : ℕ) then (p : unramifiedExt p h)⁻¹ else 0)
        (FormalGroup.hondaFormalGroup p h (unramifiedExt p h)).log :
      PowerSeries (unramifiedExt p h)) =
      (p : ℚ)⁻¹ • PowerSeries.expand (p ^ (h : ℕ))
        (pow_ne_zero (h : ℕ) (Fact.out : p.Prime).ne_zero)
        (FormalGroup.hondaFormalGroup p h (unramifiedExt p h)).log := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [TauCeti.powerSeries_coeff_functionalEquationSum, PowerSeries.coeff_smul]
  have hph_ne : p ^ (h : ℕ) ≠ 0 := pow_ne_zero (h : ℕ) (Fact.out : p.Prime).ne_zero
  by_cases hnh : (h : ℕ) ≤ n
  · rw [Finset.sum_eq_single (h : ℕ) (fun i _ hi ↦ by simp [hi])
      (fun hnot ↦ absurd (Finset.mem_Icc.2 ⟨h.pos, hnh⟩) hnot), ite_eq_left rfl]
    split_ifs with hdvd
    · obtain ⟨k, rfl⟩ := hdvd
      have hfrob : ((unramifiedExtFrob p h).toRingHom ^ (h : ℕ))
          (PowerSeries.coeff (p ^ (h : ℕ) * k / p ^ (h : ℕ))
            (FormalGroup.hondaFormalGroup p h (unramifiedExt p h)).log) =
          PowerSeries.coeff k (FormalGroup.hondaFormalGroup p h (unramifiedExt p h)).log := by
        rw [Nat.mul_div_cancel_left k (pow_pos (Fact.out : p.Prime).pos _),
          frob_ringHom_pow_apply, unramifiedExtFrob_pow, AlgEquiv.one_apply]
      rw [hfrob, PowerSeries.coeff_expand_mul _ hph_ne, Algebra.smul_def, eq_ratCast, Rat.cast_inv,
        Rat.cast_natCast]
    · rw [PowerSeries.coeff_expand_of_not_dvd _ hph_ne _ hdvd, smul_zero, mul_zero]
  · have hsum : ∑ i ∈ Finset.Icc 1 n,
        (if i = (h : ℕ) then (p : unramifiedExt p h)⁻¹ else 0) *
        (if p ^ i ∣ n then ((unramifiedExtFrob p h).toRingHom ^ i)
          (PowerSeries.coeff (n / p ^ i)
            (FormalGroup.hondaFormalGroup p h (unramifiedExt p h)).log) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hih : i ≠ (h : ℕ) := by rw [Finset.mem_Icc] at hi; omega
        simp [hih]
    rw [hsum]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hndvd : ¬ (p ^ (h : ℕ) ∣ n) := by
        intro hdvd
        have hle : p ^ (h : ℕ) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
        have hlt : (h : ℕ) < p ^ (h : ℕ) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
        omega
      rw [PowerSeries.coeff_expand_of_not_dvd _ hph_ne _ hndvd, smul_zero]

private lemma functionalEquationSum_smul_unram
    (c : unramifiedExt p h) (f : PowerSeries (unramifiedExt p h)) :
    (TauCeti.functionalEquationSum p (unramifiedExtFrob p h).toRingHom
        (fun i ↦ if i = (h : ℕ) then (p : unramifiedExt p h)⁻¹ else 0) (c • f) :
      PowerSeries (unramifiedExt p h)) =
      c • (TauCeti.functionalEquationSum p (unramifiedExtFrob p h).toRingHom
        (fun i ↦ if i = (h : ℕ) then (p : unramifiedExt p h)⁻¹ else 0) f :
        PowerSeries (unramifiedExt p h)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [TauCeti.powerSeries_coeff_functionalEquationSum, PowerSeries.coeff_smul,
    TauCeti.powerSeries_coeff_functionalEquationSum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = (h : ℕ)
  · subst hi; simp only [↓reduceIte]
    have hc : ((unramifiedExtFrob p h).toRingHom ^ (h : ℕ)) c = c := by
      rw [frob_ringHom_pow_apply, unramifiedExtFrob_pow, AlgEquiv.one_apply]
    split_ifs
    · rw [PowerSeries.coeff_smul, smul_eq_mul, map_mul, hc, mul_left_comm]
    · simp
  · simp [hi]

/-- Integrality of the power series coefficients of the formal endomorphism `[a]` on
`FormalGroup.hondaFormalGroup p h (unramifiedExt p h)` via Hazewinkel's functional equation
lemma. -/
theorem coeff_ofCoeffOne_honda_mem (a : 𝒪[unramifiedExt p h]) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.FormalGroupHom.ofCoeffOne
      (FormalGroup.hondaFormalGroup p h (unramifiedExt p h))
      (FormalGroup.hondaFormalGroup p h (unramifiedExt p h))
      (a : unramifiedExt p h)).toPowerSeries ∈ 𝒪[unramifiedExt p h] := by
  set F := unramifiedExt p h; set G := FormalGroup.hondaFormalGroup p h F
  set ψ := TauCeti.FormalGroupHom.ofCoeffOne G G (a : F)
  have hlog_fe : TauCeti.SatisfiesFunctionalEquation p (unramifiedExtFrob p h).toRingHom
      (fun i ↦ if i = (h : ℕ) then (p : F)⁻¹ else 0) (𝒪[F] : Subring F)
      (G.log : PowerSeries F) := by
    rw [TauCeti.powerSeries_satisfiesFunctionalEquation_iff]; intro m
    have hsub : G.log - (TauCeti.functionalEquationSum p (unramifiedExtFrob p h).toRingHom
        (fun i ↦ if i = (h : ℕ) then (p : F)⁻¹ else 0) G.log : PowerSeries F) = PowerSeries.X := by
      rw [functionalEquationSum_hondaLog, FormalGroup.log_hondaFormalGroup_sub_inv_smul_expand]
    rw [hsub, PowerSeries.coeff_X]; split_ifs <;> [exact one_mem _; exact zero_mem _]
  suffices hmv : ∀ d : Unit →₀ ℕ, MvPowerSeries.coeff d ψ.toPowerSeries ∈ (𝒪[F] : Subring F) from
    hmv (Finsupp.single () n)
  rw [← TauCeti.satisfiesFunctionalEquation_subst_iff (frobenius_unram_mapsTo_integerRing p h)
    (frobenius_unram_sub_pow_mem_p_mul p h) (p_mul_unramParam_mem p h) G.constantCoeff_log
    ⟨1, one_mem _, by simp⟩ hlog_fe ψ.zero_constantCoeff,
    TauCeti.FormalGroupHom.subst_log ψ, TauCeti.FormalGroupHom.coeff_one_ofCoeffOne,
    TauCeti.powerSeries_satisfiesFunctionalEquation_iff]
  intro m
  have hsub : ((a : F) • G.log) -
      (TauCeti.functionalEquationSum p (unramifiedExtFrob p h).toRingHom
        (fun i ↦ if i = (h : ℕ) then (p : F)⁻¹ else 0) ((a : F) • G.log) : PowerSeries F) =
      (a : F) • PowerSeries.X := by
    rw [functionalEquationSum_smul_unram, ← smul_sub, functionalEquationSum_hondaLog,
      FormalGroup.log_hondaFormalGroup_sub_inv_smul_expand]
  rw [hsub, PowerSeries.coeff_smul, PowerSeries.coeff_X]
  split_ifs
  · rw [smul_eq_mul, mul_one]; exact a.2
  · rw [smul_zero]; exact zero_mem _

/-- The formal `𝒪[unramifiedExt p h]`-endomorphism `[a]` of
`FormalGroup.hondaFormalGroup p h 𝒪[unramifiedExt p h]` with linear coefficient `a`. -/
noncomputable def hondaEndo (a : 𝒪[unramifiedExt p h]) :
    TauCeti.FormalGroupHom (FormalGroup.hondaFormalGroup p h 𝒪[unramifiedExt p h])
      (FormalGroup.hondaFormalGroup p h 𝒪[unramifiedExt p h]) :=
  let ψ := TauCeti.FormalGroupHom.ofCoeffOne
    (FormalGroup.hondaFormalGroup p h (unramifiedExt p h))
    (FormalGroup.hondaFormalGroup p h (unramifiedExt p h)) (a : unramifiedExt p h)
  let g : PowerSeries 𝒪[unramifiedExt p h] := PowerSeries.mk fun n ↦
    ⟨PowerSeries.coeff n ψ.toPowerSeries, coeff_ofCoeffOne_honda_mem p h a n⟩
  have htp := congrArg FormalGroup.toPowerSeries
    (FormalGroup.map_hondaFormalGroup p h 𝒪[unramifiedExt p h].subtype)
  let f : TauCeti.FormalGroupHom
      ((FormalGroup.hondaFormalGroup p h 𝒪[unramifiedExt p h]).map 𝒪[unramifiedExt p h].subtype)
      ((FormalGroup.hondaFormalGroup p h 𝒪[unramifiedExt p h]).map
        𝒪[unramifiedExt p h].subtype) :=
    { toPowerSeries := ψ.toPowerSeries, zero_constantCoeff := ψ.zero_constantCoeff,
      hom := by rw [htp]; exact ψ.hom }
  PaperLib.FormalGroupHom.ofMap 𝒪[unramifiedExt p h].subtype
    𝒪[unramifiedExt p h].subtype_injective g f (PowerSeries.ext fun n ↦ by simp [g, f])

/-- The linear coefficient of `hondaEndo p h a` is `a`. -/
@[simp]
theorem hondaEndo_coeff_one (a : 𝒪[unramifiedExt p h]) :
    PowerSeries.coeff 1 (hondaEndo p h a).toPowerSeries = a := by
  apply 𝒪[unramifiedExt p h].subtype_injective
  dsimp only [hondaEndo]
  rw [PaperLib.FormalGroupHom.ofMap_toPowerSeries, PowerSeries.coeff_mk]
  exact TauCeti.FormalGroupHom.coeff_one_ofCoeffOne _

/-- At height `2`, `hondaEndo p 2 a` coincides with `LubinTate.hondaQuadEndo p a`. -/
theorem hondaEndo_eq_hondaQuadEndo (a : 𝒪[unramifiedQuadExt p]) :
    hondaEndo p 2 a = hondaQuadEndo p a := by
  refine TauCeti.FormalGroupHom.ext (PowerSeries.ext fun n ↦ ?_)
  apply 𝒪[unramifiedQuadExt p].subtype_injective
  let a' : 𝒪[unramifiedExt p 2] := a
  have h1 : PowerSeries.coeff n (hondaEndo p 2 a').toPowerSeries =
      ⟨PowerSeries.coeff n (TauCeti.FormalGroupHom.ofCoeffOne
        (FormalGroup.hondaFormalGroup p 2 (unramifiedExt p 2))
        (FormalGroup.hondaFormalGroup p 2 (unramifiedExt p 2))
        (a' : unramifiedExt p 2)).toPowerSeries,
        coeff_ofCoeffOne_honda_mem p 2 a' n⟩ := by
    dsimp only [hondaEndo]
    rw [PaperLib.FormalGroupHom.ofMap_toPowerSeries, PowerSeries.coeff_mk]
  have h2 := congrArg (PowerSeries.coeff n) (hondaQuadEndo_toPowerSeries_map p a)
  rw [PowerSeries.coeff_map, ← TauCeti.FormalGroupHom.ofCoeffOne_toPowerSeries
    (F := hondaQuadFormalGroup p (unramifiedQuadExt p))
    (G := hondaQuadFormalGroup p (unramifiedQuadExt p)) (a : unramifiedQuadExt p)] at h2
  exact (congrArg Subtype.val h1).trans h2.symm

/-- The rational period valuation parameter `u_{p, h} = (p - 1)⁻¹ - (p ^ h - 1)⁻¹` attached to
Honda's height-`h` formal module over `ℚ_{p^h}`. -/
@[expose] def unramifiedPeriodParam (p : ℕ) (h : ℕ+) : ℚ :=
  ((p : ℚ) - 1)⁻¹ - ((p : ℚ) ^ (h : ℕ) - 1)⁻¹

/-- At height `h = 1`, `unramifiedPeriodParam p 1 = 0`. -/
@[simp]
theorem unramifiedPeriodParam_one (p : ℕ) : unramifiedPeriodParam p 1 = 0 := by
  simp [unramifiedPeriodParam]

/-- At height `h = 2`, `unramifiedPeriodParam p 2 = Padic.quadPeriodParam p`. -/
@[simp]
theorem unramifiedPeriodParam_two :
    unramifiedPeriodParam p 2 = Padic.quadPeriodParam p := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold unramifiedPeriodParam
  rw [Padic.quadPeriodParam_def]
  change ((p : ℚ) - 1)⁻¹ - ((p : ℚ) ^ 2 - 1)⁻¹ = (p : ℚ) / ((p : ℚ) ^ 2 - 1)
  field_simp [h1, h2]; ring

/-- For every prime `p` and height `h ≥ 2`, `0 < unramifiedPeriodParam p h`. -/
theorem unramifiedPeriodParam_pos_of_two_le (hh : 2 ≤ (h : ℕ)) :
    0 < unramifiedPeriodParam p h := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ (h : ℕ) := pow_le_pow_right₀ (by linarith) hh
  have hlt : (p : ℚ) - 1 < (p : ℚ) ^ (h : ℕ) - 1 := by nlinarith
  unfold unramifiedPeriodParam
  rw [sub_pos]
  exact inv_strictAnti₀ (by linarith) hlt

/-- For every prime `p` and height `h : ℕ+`, `unramifiedPeriodParam p h < 1`. -/
theorem unramifiedPeriodParam_lt_one : unramifiedPeriodParam p h < 1 := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpow : (p : ℚ) ≤ (p : ℚ) ^ (h : ℕ) := le_self_pow₀ (by linarith) h.pos.ne'
  have hinv1 : ((p : ℚ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv2 : 0 < ((p : ℚ) ^ (h : ℕ) - 1)⁻¹ := inv_pos.2 (by linarith)
  unfold unramifiedPeriodParam; linarith

/-- Predicate asserting that `Ω : 𝓞_ℂ_[p]` is a Lubin--Tate period of Honda's height-`h` formal
`𝒪[unramifiedExt p h]`-module `F_{p, h}`: there exists a nonzero formal group homomorphism
`η : F_{p, h} → 𝔾ₘ` over `𝓞_ℂ_[p]` whose base change to `ℂ_[p]` equals
`exp(Ω · log_{F_{p, h}}(Z)) - 1` and which generates `Hom_{𝓞_ℂ_[p]}(F_{p, h}, 𝔾ₘ)` via
precomposition with `hondaEndo p h`. -/
def IsHondaUnramifiedPeriod (Ω : 𝓞_ℂ_[p]) : Prop :=
  ∃ η : TauCeti.FormalGroupHom
      ((FormalGroup.hondaFormalGroup p h 𝒪[unramifiedExt p h]).map
        (unramifiedExtIntToPadicComplexInt p h))
      (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])),
    (η.map 𝓞_ℂ_[p].subtype).toPowerSeries =
      PowerSeries.subst ((Ω : ℂ_[p]) • (FormalGroup.hondaFormalGroup p h ℂ_[p]).log)
        (FormalGroup.𝔾ₘ (R := ℂ_[p])).exp ∧
    η ≠ 0 ∧
    ∀ f : TauCeti.FormalGroupHom
        ((FormalGroup.hondaFormalGroup p h 𝒪[unramifiedExt p h]).map
          (unramifiedExtIntToPadicComplexInt p h))
        (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])),
      ∃ a : 𝒪[unramifiedExt p h],
        η.comp ((hondaEndo p h a).map (unramifiedExtIntToPadicComplexInt p h)) = f

/-- At height `h = 2`, `IsHondaUnramifiedPeriod p 2 Ω` is equivalent to
`LubinTate.IsLubinTatePeriod p Ω`. -/
theorem isHondaUnramifiedPeriod_two_iff (Ω : 𝓞_ℂ_[p]) :
    IsHondaUnramifiedPeriod p 2 Ω ↔ LubinTate.IsLubinTatePeriod p Ω := by
  unfold IsHondaUnramifiedPeriod
  rw [LubinTate.isLubinTatePeriod_iff]
  refine exists_congr fun η ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [eq_top_iff]
  constructor
  · intro hgen f _
    obtain ⟨a, ha⟩ := hgen f
    let a' : 𝒪[unramifiedQuadExt p] := a
    let η' : TauCeti.FormalGroupHom
        ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
          (unramifiedQuadExtIntToPadicComplexInt p))
        (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p])) := η
    refine Submodule.mem_span_singleton.2 ⟨a', ?_⟩
    change a' • η' = f
    rw [smul_formalGroupHom_def, ← hondaEndo_eq_hondaQuadEndo p a']
    exact ha
  · intro hspan f
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hspan Submodule.mem_top)
    refine ⟨a, ?_⟩
    rw [hondaEndo_eq_hondaQuadEndo p a]
    exact ha

/-- Unconditional height-`1` base case under standard Lean axioms: at `h = 1`, `Ω = 1 : 𝓞_ℂ_[p]`
satisfies both the valuation formula `v_p(1) = unramifiedPeriodParam p 1` and the local
reciprocity equation `σ(1) = a * N_{F_1 / ℚ_p}(a)⁻¹ * 1` for every `a : 𝒪[unramifiedExt p 1]ˣ`
and every `σ : PadicAlgCl p ≃ₐ[unramifiedExt p 1] PadicAlgCl p`. -/
theorem heightOne_valuation_and_reciprocity_one :
    Padic.complexVal p ((1 : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((unramifiedPeriodParam p 1 : ℝ) : WithTop ℝ) ∧
    ∀ (a : 𝒪[unramifiedExt p 1]ˣ)
      (σ : PadicAlgCl p ≃ₐ[unramifiedExt p 1] PadicAlgCl p),
      padicComplexUnramGalEquiv p 1 σ ((1 : 𝓞_ℂ_[p]) : ℂ_[p]) =
        unramifiedExtToPadicComplex p 1
          ((a : unramifiedExt p 1) *
            (algebraMap ℚ_[p] (unramifiedExt p 1)
              (Algebra.norm ℚ_[p] ((a : 𝒪[unramifiedExt p 1]) : unramifiedExt p 1)))⁻¹) *
          ((1 : 𝓞_ℂ_[p]) : ℂ_[p]) := by
  refine ⟨by simp, fun a σ ↦ ?_⟩
  have hfin : Module.finrank ℚ_[p] (unramifiedExt p 1) = 1 := finrank_unramifiedExt p 1
  have hsurj : Function.Surjective (algebraMap ℚ_[p] (unramifiedExt p 1)) := by
    have hbot : (unramifiedExt p 1 : IntermediateField ℚ_[p] (PadicAlgCl p)) = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp hfin
    intro x
    have hx : (x : PadicAlgCl p) ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) :=
      hbot ▸ x.2
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨c, Subtype.ext hc⟩
  obtain ⟨c, hc⟩ := hsurj ((a : 𝒪[unramifiedExt p 1]) : unramifiedExt p 1)
  have hnorm : Algebra.norm ℚ_[p] ((a : 𝒪[unramifiedExt p 1]) : unramifiedExt p 1) = c := by
    rw [← hc, Algebra.norm_algebraMap, hfin, pow_one]
  have ha_ne : ((a : 𝒪[unramifiedExt p 1]) : unramifiedExt p 1) ≠ 0 := by
    intro h0
    have hu : (a : 𝒪[unramifiedExt p 1]) = 0 := Subtype.ext h0
    exact a.ne_zero hu
  rw [hnorm, hc, mul_inv_cancel₀ ha_ne, map_one, OneMemClass.coe_one, map_one, mul_one]

end HondaHeightModule

/-! ### 3. Differential recurrence, Frobenius congruence, and global Monna valuation formula -/

section MonnaValuationProof

variable (p : ℕ) [Fact p.Prime]

private lemma constantCoeff_smul_log_K {K : Type*} [Field K] [CharZero K] (x : K) :
    PowerSeries.constantCoeff (x • (hondaQuadFormalGroup p K).log) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff, FormalGroup.constantCoeff_log, smul_zero]

private lemma hasSubst_smul_log_K {K : Type*} [Field K] [CharZero K] (x : K) :
    PowerSeries.HasSubst (x • (hondaQuadFormalGroup p K).log) :=
  .of_constantCoeff_zero' (constantCoeff_smul_log_K p x)

private lemma coeff_X_mul_derivative_log {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.X * PowerSeries.derivative (hondaQuadFormalGroup p K).log) =
      if p ^ (2 * Nat.log (p ^ 2) m) = m then (p : K) ^ (Nat.log (p ^ 2) m) else 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by decide) hp1
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rcases m with _ | m
  · simp only [PowerSeries.coeff_zero_X_mul]
    rw [ite_eq_right]
    intro hk
    exact (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hk
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    by_cases hm : p ^ (2 * Nat.log (p ^ 2) (m + 1)) = m + 1
    · rw [ite_eq_left hm]
      set k := Nat.log (p ^ 2) (m + 1)
      rw [← hm, coeff_log_hondaQuadFormalGroup_pow_mul, eq_ratCast,
        Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast, ← Nat.cast_add_one, ← hm, Nat.cast_pow,
        pow_mul, sq, mul_pow, inv_pow]
      field_simp [hp_ne]
    · rw [ite_eq_right hm]
      have hne : ∀ k : ℕ, p ^ (2 * k) ≠ m + 1 := by
        intro k hk
        apply hm
        have hlog : Nat.log (p ^ 2) (m + 1) = k := by
          rw [← hk, pow_mul, Nat.log_pow hp2]
        rw [hlog, hk]
      rw [coeff_log_hondaQuadFormalGroup_eq_zero p K hne, zero_mul]

/-- **Formal differential recurrence for Schneider--Teitelbaum polynomials**: over any
characteristic-zero field `K` and for any `x : K` and `n : ℕ`,
`n * P_n(x) = x * ∑_{k ≤ n, p ^ (2 * k) ≤ n} p ^ k * P_{n - p ^ (2 * k)}(x)`. -/
theorem natCast_mul_eval_schneiderTeitelbaumPoly {K : Type*} [Field K] [CharZero K]
    (x : K) (n : ℕ) :
    (n : K) * (schneiderTeitelbaumPoly p K n).eval x =
      x * ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ p ^ (2 * k) ≤ n),
        (p : K) ^ k * (schneiderTeitelbaumPoly p K (n - p ^ (2 * k))).eval x := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by decide) hp1
  let F : PowerSeries K :=
    PowerSeries.subst (x • (hondaQuadFormalGroup p K).log) (PowerSeries.exp K)
  have hderiv : PowerSeries.derivative F =
      F * (x • PowerSeries.derivative (hondaQuadFormalGroup p K).log) := by
    dsimp only [F]
    rw [PowerSeries.derivative_subst (hasSubst_smul_log_K p x), PowerSeries.derivative_exp]
    exact congrArg (F * ·) (PowerSeries.derivative.map_smul x (hondaQuadFormalGroup p K).log)
  have hXderiv : PowerSeries.X * PowerSeries.derivative F =
      x • ((PowerSeries.X * PowerSeries.derivative (hondaQuadFormalGroup p K).log) * F) := by
    rw [hderiv, mul_smul_comm, mul_smul_comm, mul_left_comm, mul_comm F]
  have hcoeff := congrArg (PowerSeries.coeff n) hXderiv
  have hLHS : PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative F) =
      (n : K) * (schneiderTeitelbaumPoly p K n).eval x := by
    rcases n with _ | m
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm,
        eval_schneiderTeitelbaumPoly, Nat.cast_add_one]
  rw [hLHS, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  rw [hcoeff]; congr 1
  let S := (Finset.range (n + 1)).filter (fun m ↦ p ^ (2 * Nat.log (p ^ 2) m) = m)
  have hfilter :
      ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i
            (PowerSeries.X * PowerSeries.derivative (hondaQuadFormalGroup p K).log) *
          PowerSeries.coeff (n - i) F =
      ∑ i ∈ S,
          PowerSeries.coeff i
            (PowerSeries.X * PowerSeries.derivative (hondaQuadFormalGroup p K).log) *
          PowerSeries.coeff (n - i) F := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (n + 1))
      (p := fun m ↦ p ^ (2 * Nat.log (p ^ 2) m) = m), add_eq_left]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    rw [coeff_X_mul_derivative_log, ite_eq_right hi.2, zero_mul]
  rw [hfilter]
  refine (Finset.sum_nbij' (fun k ↦ p ^ (2 * k)) (fun m ↦ Nat.log (p ^ 2) m)
    ?_ ?_ ?_ ?_ ?_).symm
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk.2), ?_⟩
    have hlog : Nat.log (p ^ 2) (p ^ (2 * k)) = k := by rw [pow_mul, Nat.log_pow hp2]
    rw [hlog]
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    have hle : p ^ (2 * Nat.log (p ^ 2) m) ≤ n := hm.2.le.trans (Nat.le_of_lt_succ hm.1)
    have hlt : Nat.log (p ^ 2) m < p ^ (2 * Nat.log (p ^ 2) m) := by
      rw [pow_mul]; exact Nat.lt_pow_self hp2
    exact ⟨Nat.lt_succ_of_lt (lt_of_lt_of_le hlt hle), hle⟩
  · intro k _
    rw [pow_mul, Nat.log_pow hp2]
  · intro m hm
    exact (Finset.mem_filter.1 hm).2
  · intro k _
    have hlog : Nat.log (p ^ 2) (p ^ (2 * k)) = k := by rw [pow_mul, Nat.log_pow hp2]
    rw [coeff_X_mul_derivative_log, hlog, ite_eq_left rfl, eval_schneiderTeitelbaumPoly]

private lemma exp_subst_add_K {K : Type*} [Field K] [CharZero K]
    {u v : PowerSeries K} (hu : PowerSeries.constantCoeff u = 0)
    (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.subst (u + v) (PowerSeries.exp K) =
      PowerSeries.subst u (PowerSeries.exp K) * PowerSeries.subst v (PowerSeries.exp K) := by
  have hu' : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu
  have hv' : PowerSeries.HasSubst v := .of_constantCoeff_zero' hv
  have huv : PowerSeries.HasSubst (u + v) := .add hu' hv'
  have hp := PowerSeries.hasSubst_pair hu hv
  have hhom := (FormalGroup.𝔾ₘ (R := K)).expHom.hom_subst hp
  have hga : MvPowerSeries.subst ![u, v] (FormalGroup.𝔾ₐ (R := K)).toPowerSeries = u + v := by
    simp [FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hp, MvPowerSeries.subst_X hp]
  have hgm : MvPowerSeries.subst
      (fun i ↦ PowerSeries.subst (![u, v] i) (FormalGroup.𝔾ₘ (R := K)).exp)
      (FormalGroup.𝔾ₘ (R := K)).toPowerSeries =
      PowerSeries.subst u (FormalGroup.𝔾ₘ (R := K)).exp +
      PowerSeries.subst v (FormalGroup.𝔾ₘ (R := K)).exp +
      PowerSeries.subst u (FormalGroup.𝔾ₘ (R := K)).exp *
      PowerSeries.subst v (FormalGroup.𝔾ₘ (R := K)).exp := by
    have hq : MvPowerSeries.HasSubst (fun i : Fin 2 ↦
        PowerSeries.subst (![u, v] i) (FormalGroup.𝔾ₘ (R := K)).exp) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        · exact PowerSeries.constantCoeff_subst_eq_zero hu _
            (FormalGroup.𝔾ₘ (R := K)).constantCoeff_exp
        · exact PowerSeries.constantCoeff_subst_eq_zero hv _
            (FormalGroup.𝔾ₘ (R := K)).constantCoeff_exp
    rw [FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hq, MvPowerSeries.subst_add hq,
      MvPowerSeries.subst_mul hq, MvPowerSeries.subst_X hq, MvPowerSeries.subst_X hq]; rfl
  rw [FormalGroup.expHom_toPowerSeries, hga, hgm] at hhom
  have hexp_eq : PowerSeries.exp K = (FormalGroup.𝔾ₘ (R := K)).exp + 1 :=
    sub_eq_iff_eq_add.mp (FormalGroup.exp_𝔾ₘ (R := K)).symm
  rw [hexp_eq, PowerSeries.subst_add huv, PowerSeries.subst_add hu', PowerSeries.subst_add hv',
    hhom]; simp only [PowerSeries.subst_one]; ring

/-- **`p`-th power functional equation for `exp(x · log_{F_{p, 2}}(Z))`**: over any
characteristic-zero field `K` and any `x : K`,
`F_x(Z) ^ p = exp(p x Z) * F_x(Z ^ (p ^ 2))`. -/
theorem pow_exp_smul_log_hondaQuad {K : Type*} [Field K] [CharZero K] (x : K) :
    (PowerSeries.subst (x • (hondaQuadFormalGroup p K).log) (PowerSeries.exp K)) ^ p =
      PowerSeries.subst (((p : K) * x) • PowerSeries.X) (PowerSeries.exp K) *
        PowerSeries.expand (p ^ 2) (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
          (PowerSeries.subst (x • (hondaQuadFormalGroup p K).log) (PowerSeries.exp K)) := by
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 (Fact.out : p.Prime).ne_zero
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpow : ∀ m : ℕ,
      PowerSeries.subst ((m • x) • (hondaQuadFormalGroup p K).log) (PowerSeries.exp K) =
        (PowerSeries.subst (x • (hondaQuadFormalGroup p K).log) (PowerSeries.exp K)) ^ m := by
    intro m; induction m with
    | zero =>
      simp only [zero_smul, pow_zero]
      rw [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one]; rfl
    | succ m ih =>
      rw [add_smul, one_smul, add_smul, pow_succ,
        exp_subst_add_K (constantCoeff_smul_log_K p (m • x)) (constantCoeff_smul_log_K p x), ih]
  rw [← hpow p]
  have hlog := log_hondaQuadFormalGroup_sub_inv_smul_expand p K
  have hsplit : ((p • x) • (hondaQuadFormalGroup p K).log) =
      ((p : K) * x) • (PowerSeries.X : PowerSeries K) +
        PowerSeries.expand (p ^ 2) hp2_ne (x • (hondaQuadFormalGroup p K).log) := by
    have h1 : (p : K) • (hondaQuadFormalGroup p K).log =
        (p : K) • PowerSeries.X +
          PowerSeries.expand (p ^ 2) hp2_ne (hondaQuadFormalGroup p K).log := by
      have := congrArg ((p : K) • ·) hlog
      rw [smul_sub] at this
      have hpinv : (p : K) • ((p : ℚ)⁻¹ •
          PowerSeries.expand (p ^ 2) hp2_ne (hondaQuadFormalGroup p K).log) =
          PowerSeries.expand (p ^ 2) hp2_ne (hondaQuadFormalGroup p K).log := by
        rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ K),
          ← IsScalarTower.algebraMap_apply ℚ K (PowerSeries K), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), map_one, one_mul]
      rw [hpinv] at this
      exact eq_add_of_sub_eq this
    rw [nsmul_eq_mul, mul_comm, ← smul_smul, h1, smul_add, smul_smul, mul_comm x (p : K),
      map_smul]
  have h0_lin :
      PowerSeries.constantCoeff (((p : K) * x) • (PowerSeries.X : PowerSeries K)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul, PowerSeries.coeff_X]
    simp
  have h0_exp : PowerSeries.constantCoeff
      (PowerSeries.expand (p ^ 2) hp2_ne (x • (hondaQuadFormalGroup p K).log)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      show (0 : ℕ) = p ^ 2 * 0 from (mul_zero _).symm, PowerSeries.coeff_expand_mul _ hp2_ne,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_smul_log_K]
  rw [hsplit, exp_subst_add_K h0_lin h0_exp]
  exact congrArg (PowerSeries.subst (((p : K) * x) • (PowerSeries.X : PowerSeries K))
    (PowerSeries.exp K) * ·)
    (PowerSeries.expand_subst (p := p ^ 2) (hp := hp2_ne) (hasSubst_smul_log_K p x)
      (PowerSeries.exp K)).symm

private lemma add_pow_sub_pow_sub_pow_dvd {R : Type*} [CommRing R] (a b : R) :
    ∃ r : R, (a + b) ^ p = a ^ p + b ^ p + (p : R) * r := by
  have hp : p.Prime := Fact.out
  rw [add_pow]
  have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.2 (Nat.succ_pos p)
  have hp_mem : p ∈ (Finset.range (p + 1)).erase 0 :=
    Finset.mem_erase.2 ⟨hp.ne_zero, Finset.mem_range.2 (Nat.lt_succ_self p)⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hp_mem]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self]
  let S := ((Finset.range (p + 1)).erase 0).erase p
  have hdvd : ∀ k ∈ S, ∃ c : ℕ, p.choose k = p * c := fun k hk ↦ by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hk
    exact hp.dvd_choose_self hk.2.1 (by omega)
  choose c hc using hdvd
  refine ⟨∑ k ∈ S.attach, a ^ k.1 * b ^ (p - k.1) * (c k.1 k.2 : R), ?_⟩
  rw [Finset.mul_sum]
  have hsum : ∑ k ∈ S, a ^ k * b ^ (p - k) * (p.choose k : R) =
      ∑ k ∈ S.attach, (p : R) * (a ^ k.1 * b ^ (p - k.1) * (c k.1 k.2 : R)) := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc k.1 k.2, Nat.cast_mul]; ring
  rw [hsum]; ring

private lemma sum_pow_eq_sum_pow_add_prime_mul {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R) :
    ∃ r : R, (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p + (p : R) * r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero,
      add_zero]
  | insert a s ha ih =>
    obtain ⟨r₁, hr₁⟩ := ih
    obtain ⟨r₂, hr₂⟩ := add_pow_sub_pow_sub_pow_dvd p (f a) (∑ i ∈ s, f i)
    refine ⟨r₁ + r₂, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr₂, hr₁]; ring

private lemma exists_prime_mul_sub_pow_coeff_pow {R : Type*} [CommRing R] (f : PowerSeries R)
    (n : ℕ) :
    ∃ c : R, PowerSeries.coeff (p * n) (f ^ p) = (PowerSeries.coeff n f) ^ p + (p : R) * c := by
  let g : Polynomial R :=
    ∑ j ∈ Finset.range (p * n + 1), Polynomial.C (PowerSeries.coeff j f) * Polynomial.X ^ j
  have hfg : PowerSeries.X ^ (p * n + 1) ∣ f - (g : PowerSeries R) := by
    rw [PowerSeries.X_pow_dvd_iff]; intro m hm
    rw [map_sub, sub_eq_zero, Polynomial.coeff_coe]
    change PowerSeries.coeff m f = Polynomial.lcoeff R m g
    rw [map_sum]
    change PowerSeries.coeff m f =
      ∑ j ∈ Finset.range (p * n + 1),
        (Polynomial.C (PowerSeries.coeff j f) * Polynomial.X ^ j).coeff m
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; simp [hjm.symm]
    · intro hnot; exact absurd (Finset.mem_range.2 hm) hnot
  have hpow_dvd :
      PowerSeries.X ^ (p * n + 1) ∣ f ^ p - ((g ^ p : Polynomial R) : PowerSeries R) := by
    rw [Polynomial.coe_pow]
    exact dvd_trans hfg (sub_dvd_pow_sub_pow _ _ p)
  have hcoeff_eq : PowerSeries.coeff (p * n) (f ^ p) = (g ^ p).coeff (p * n) := by
    have h0 := (PowerSeries.X_pow_dvd_iff.1 hpow_dvd) (p * n) (Nat.lt_succ_self _)
    rw [map_sub, sub_eq_zero, Polynomial.coeff_coe] at h0
    exact h0
  obtain ⟨r, hr⟩ := sum_pow_eq_sum_pow_add_prime_mul p (Finset.range (p * n + 1))
    (fun j ↦ Polynomial.C (PowerSeries.coeff j f) * Polynomial.X ^ j)
  refine ⟨r.coeff (p * n), ?_⟩
  rw [hcoeff_eq, hr, Polynomial.coeff_add, Polynomial.coeff_natCast_mul]
  congr 1
  change Polynomial.lcoeff R (p * n) _ = _
  rw [map_sum]
  change ∑ j ∈ Finset.range (p * n + 1),
      ((Polynomial.C (PowerSeries.coeff j f) * Polynomial.X ^ j) ^ p).coeff (p * n) = _
  have hn_mem : n ∈ Finset.range (p * n + 1) := by
    rw [Finset.mem_range]
    have : 1 * n ≤ p * n := Nat.mul_le_mul_right n (Fact.out : p.Prime).one_lt.le
    omega
  rw [Finset.sum_eq_single n]
  · rw [mul_pow, ← map_pow, ← pow_mul, mul_comm n p, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hjn
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j p, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right (fun heq ↦ hjn (mul_left_cancel₀ (Fact.out : p.Prime).ne_zero heq.symm))]
  · intro hnot; exact absurd hn_mem hnot

private lemma coeff_exp_smul_X {K : Type*} [Field K] [CharZero K] (c : K) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.subst (c • (PowerSeries.X : PowerSeries K))
      (PowerSeries.exp K)) = c ^ k / (k.factorial : K) := by
  have h0 : PowerSeries.constantCoeff (c • (PowerSeries.X : PowerSeries K)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul, PowerSeries.coeff_X]
    simp
  rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp K) h0 k]
  rw [Finset.sum_eq_single k]
  · rw [smul_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, ite_eq_left rfl,
      PowerSeries.coeff_exp, smul_eq_mul, smul_eq_mul, mul_one, eq_ratCast, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast, one_div, div_eq_mul_inv, mul_comm]
  · intro j _ hjk
    rw [smul_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, ite_eq_right hjk.symm,
      smul_zero, smul_zero]
  · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hnot

private lemma one_le_complexVal_prime_mul_pow_div_factorial {Ω : 𝓞_ℂ_[p]}
    (hval : Padic.complexVal p (Ω : ℂ_[p]) = ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ))
    {k : ℕ} (hk : p ^ 2 ≤ k) :
    (1 : WithTop ℝ) ≤
      Padic.complexVal p (((p : ℂ_[p]) * (Ω : ℂ_[p])) ^ k / (k.factorial : ℂ_[p])) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hk_ne : k ≠ 0 := by
    have : 0 < p ^ 2 := sq_pos_of_pos hp_prime.pos
    omega
  rw [Padic.complexVal_div, Padic.complexVal_pow, Padic.complexVal_mul,
    Padic.complexVal_natCast_self, hval, Padic.complexVal_natCast p (Nat.factorial_ne_zero k)]
  have h1 : ((1 : ℝ) : WithTop ℝ) + ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ) =
      (((1 + (Padic.quadPeriodParam p : ℝ)) : ℝ) : WithTop ℝ) := rfl
  rw [← WithTop.coe_one, h1, ← WithTop.coe_natCast k, ← WithTop.coe_mul]
  change ((1 : ℝ) : WithTop ℝ) ≤
    (((k : ℝ) * (1 + (Padic.quadPeriodParam p : ℝ)) - (padicValNat p k.factorial : ℝ) : ℝ) :
      WithTop ℝ)
  rw [WithTop.coe_le_coe]
  have hleg : ((p - 1 : ℕ) : ℝ) * (padicValNat p k.factorial : ℝ) < (k : ℝ) := by
    have hnat := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hk_ne
    rw [← Nat.padicValNat_def] at hnat
    exact_mod_cast hnat
  have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
  rw [hsub1] at hleg
  have hfact_lt : (padicValNat p k.factorial : ℝ) < (k : ℝ) / ((p : ℝ) - 1) :=
    (lt_div_iff₀ (by linarith)).2 (by linarith)
  have hu : (Padic.quadPeriodParam p : ℝ) = (p : ℝ) / ((p : ℝ) ^ 2 - 1) := by
    exact_mod_cast Padic.quadPeriodParam_def p
  have hk_real : (p : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hcoeff : 1 + (p : ℝ) / ((p : ℝ) ^ 2 - 1) - 1 / ((p : ℝ) - 1) =
      ((p : ℝ) ^ 2 - 2) / ((p : ℝ) ^ 2 - 1) := by
    have h1' : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2' : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [h1', h2']; ring
  have hstep : (k : ℝ) * (((p : ℝ) ^ 2 - 2) / ((p : ℝ) ^ 2 - 1)) ≥ 1 := by
    have hnum : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 2 := by nlinarith
    have hden : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    have hprod : (p : ℝ) ^ 2 * (((p : ℝ) ^ 2 - 2) / ((p : ℝ) ^ 2 - 1)) ≤
        (k : ℝ) * (((p : ℝ) ^ 2 - 2) / ((p : ℝ) ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_right hk_real (div_nonneg hnum hden.le)
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 * (((p : ℝ) ^ 2 - 2) / ((p : ℝ) ^ 2 - 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hden]
      nlinarith
    linarith
  have hcomb : (k : ℝ) * (1 + (Padic.quadPeriodParam p : ℝ)) - (k : ℝ) / ((p : ℝ) - 1) =
      (k : ℝ) * (((p : ℝ) ^ 2 - 2) / ((p : ℝ) ^ 2 - 1)) := by
    rw [hu, ← hcoeff]; ring
  linarith

/-- **Unconditional global Monna valuation formula under standard Lean axioms**: if
`Ω : 𝓞_ℂ_[p]` satisfies `v_p(Ω) = p / (p ^ 2 - 1)` and `P_m(Ω) ∈ 𝓞_ℂ_[p]` for every `m : ℕ`, then
`v_p(P_n(Ω)) = w_p(n)` for every `n : ℕ`. -/
theorem complexVal_eval_schneiderTeitelbaumPoly_of_mem_int_of_complexVal {Ω : 𝓞_ℂ_[p]}
    (hint : ∀ m : ℕ, (schneiderTeitelbaumPoly p ℂ_[p] m).eval (Ω : ℂ_[p]) ∈ 𝓞_ℂ_[p])
    (hval : Padic.complexVal p (Ω : ℂ_[p]) = ((Padic.quadPeriodParam p : ℝ) : WithTop ℝ))
    (n : ℕ) :
    Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p])) =
      ((Padic.monnaWeight p n : ℝ) : WithTop ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp1 : 1 < p := hp_prime.one_lt
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_prime.ne_zero
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [schneiderTeitelbaumPoly_zero, Polynomial.eval_one, Padic.complexVal_one,
        Padic.monnaWeight_zero, Rat.cast_zero, WithTop.coe_zero]
    · by_cases hvp : padicValNat p n ≤ 1
      · -- Case 1: `v_p(n) ≤ 1` — use the formal differential recurrence.
        have hrec := natCast_mul_eval_schneiderTeitelbaumPoly p (Ω : ℂ_[p]) n
        let S := (Finset.range (n + 1)).filter (fun k ↦ p ^ (2 * k) ≤ n)
        have h0_mem : 0 ∈ S :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos n), Nat.pos_of_ne_zero hn0⟩
        let term : ℕ → ℂ_[p] := fun k ↦
          (Ω : ℂ_[p]) * ((p : ℂ_[p]) ^ k *
            (schneiderTeitelbaumPoly p ℂ_[p] (n - p ^ (2 * k))).eval (Ω : ℂ_[p]))
        have hsum_eq : (n : ℂ_[p]) * (schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p]) =
            ∑ k ∈ S, term k := by
          rw [hrec, Finset.mul_sum]
        have hterm_val : ∀ k ∈ S, Padic.complexVal p (term k) =
            ((((Padic.quadPeriodParam p : ℝ) + (k : ℝ) +
              (Padic.monnaWeight p (n - p ^ (2 * k)) : ℝ)) : ℝ) : WithTop ℝ) := by
          intro k hk
          have hle : p ^ (2 * k) ≤ n := (Finset.mem_filter.1 hk).2
          have hsub_lt : n - p ^ (2 * k) < n :=
            Nat.sub_lt (Nat.pos_of_ne_zero hn0) (pow_pos hp_pos _)
          dsimp only [term]
          rw [Padic.complexVal_mul, Padic.complexVal_mul, Padic.complexVal_pow,
            Padic.complexVal_natCast_self, hval, ih (n - p ^ (2 * k)) hsub_lt]
          rw [← WithTop.coe_one, ← WithTop.coe_natCast k, ← WithTop.coe_mul, mul_one,
            ← WithTop.coe_add, ← WithTop.coe_add]
          exact congrArg ((↑) : ℝ → WithTop ℝ) (by ring)
        have hval0_rat : Padic.quadPeriodParam p + Padic.monnaWeight p (n - 1) =
            Padic.monnaWeight p n + (padicValNat p n : ℚ) := by
          have hdiff := Padic.monnaWeight_sub_one_sub p (Nat.pos_of_ne_zero hn0)
          have hvp_cases : padicValNat p n = 0 ∨ padicValNat p n = 1 := by omega
          rcases hvp_cases with hv0 | hv1
          · rw [hv0] at hdiff ⊢
            simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, add_zero] at hdiff ⊢
            linarith
          · rw [hv1] at hdiff ⊢
            simp only [Nat.cast_one, zpow_neg_one] at hdiff ⊢
            have hp_ne_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp_prime.ne_zero
            have hsq : ((p : ℚ) ^ 2 - 1) * Padic.quadPeriodParam p = (p : ℚ) :=
              Padic.mul_sq_sub_one_quadPeriodParam p
            have h1 :
                Padic.quadPeriodParam p * (1 + ((p : ℚ) - ((p : ℚ) + 1) * (p : ℚ)⁻¹)) = 1 := by
              have h2 : 1 + ((p : ℚ) - ((p : ℚ) + 1) * (p : ℚ)⁻¹) =
                  ((p : ℚ) ^ 2 - 1) / (p : ℚ) := by
                field_simp [hp_ne_q]; ring
              rw [h2, mul_div_assoc', mul_comm (Padic.quadPeriodParam p), hsq, div_self hp_ne_q]
            linarith
        have hval0 : Padic.complexVal p (term 0) =
            ((((Padic.monnaWeight p n : ℝ) + (padicValNat p n : ℝ)) : ℝ) : WithTop ℝ) := by
          rw [hterm_val 0 h0_mem, mul_zero, pow_zero, Nat.cast_zero, add_zero]
          exact congrArg ((↑) : ℝ → WithTop ℝ) (by exact_mod_cast hval0_rat)
        have hmin : ∀ k ∈ S, k ≠ 0 →
            Padic.complexVal p (term 0) < Padic.complexVal p (term k) := by
          intro k hk hk0
          rw [hval0, hterm_val k hk, WithTop.coe_lt_coe]
          have hle : p ^ (2 * k) ≤ n := (Finset.mem_filter.1 hk).2
          have hadd : Padic.monnaWeight p n ≤
              Padic.monnaWeight p (n - p ^ (2 * k)) + Padic.monnaWeight p (p ^ (2 * k)) := by
            simpa [Nat.sub_add_cancel hle] using
              Padic.monnaWeight_add_le p (n - p ^ (2 * k)) (p ^ (2 * k))
          have hpow_w : Padic.monnaWeight p (p ^ (2 * k)) =
              ((p : ℚ) ^ 2) ^ (-(k : ℤ)) * Padic.quadPeriodParam p := by
            have := Padic.monnaWeight_mul_sq_pow p 1 k
            simpa [pow_mul] using this
          have hpow_lt : ((p : ℚ) ^ 2) ^ (-(k : ℤ)) < 1 := by
            rw [zpow_neg, zpow_natCast]
            have hp2_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
            have hgt1 : (1 : ℚ) < ((p : ℚ) ^ 2) ^ k :=
              one_lt_pow₀ (by nlinarith) hk0
            exact inv_lt_one_of_one_lt₀ hgt1
          have hu_pos : (0 : ℚ) < Padic.quadPeriodParam p := Padic.quadPeriodParam_pos p
          have hvp_le : (padicValNat p n : ℚ) ≤ (k : ℚ) := by
            exact_mod_cast (hvp.trans (Nat.pos_of_ne_zero hk0))
          have hrat_lt : Padic.monnaWeight p n + (padicValNat p n : ℚ) <
              Padic.quadPeriodParam p + (k : ℚ) + Padic.monnaWeight p (n - p ^ (2 * k)) := by
            have hmul_lt : ((p : ℚ) ^ 2) ^ (-(k : ℤ)) * Padic.quadPeriodParam p <
                Padic.quadPeriodParam p := by nlinarith
            linarith
          exact_mod_cast hrat_lt
        have hsum_val : Padic.complexVal p
            ((n : ℂ_[p]) * (schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p])) =
            ((((Padic.monnaWeight p n : ℝ) + (padicValNat p n : ℝ)) : ℝ) : WithTop ℝ) := by
          rw [hsum_eq, Padic.complexVal_sum_eq_of_lt p S term 0 h0_mem hmin, hval0]
        rw [Padic.complexVal_mul, Padic.complexVal_natCast p hn0] at hsum_val
        have hPn_ne : (schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p]) ≠ 0 := by
          intro h0
          rw [h0, Padic.complexVal_zero, WithTop.add_top] at hsum_val
          exact WithTop.top_ne_coe hsum_val
        obtain ⟨r, hr⟩ : ∃ r : ℝ,
            Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] n).eval (Ω : ℂ_[p])) = r :=
          ⟨_, Padic.complexVal_of_ne_zero p hPn_ne⟩
        rw [hr, ← WithTop.coe_add, WithTop.coe_eq_coe] at hsum_val
        rw [hr]
        exact congrArg ((↑) : ℝ → WithTop ℝ) (by linarith)
      · -- Case 2: `2 ≤ v_p(n)` — write `n = p * m` with `p ∣ m` and use the `p`-th power identity.
        have h2le : 2 ≤ padicValNat p n := by omega
        have hp2_dvd : p ^ 2 ∣ n := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def n hp_prime] at h2le
          exact (hp_prime.pow_dvd_iff_le_factorization hn0).2 h2le
        obtain ⟨r, rfl⟩ := hp2_dvd
        have hr0 : r ≠ 0 := by rintro rfl; simp at hn0
        let m := p * r
        have hm_eq : p ^ 2 * r = p * m := by dsimp only [m]; ring
        have hm_lt : m < p ^ 2 * r := by
          rw [hm_eq]; exact lt_mul_of_one_lt_left (mul_pos hp_pos (Nat.pos_of_ne_zero hr0)) hp1
        have ihm := ih m hm_lt
        have hwm_lt : (Padic.monnaWeight p m : ℝ) < 1 := by
          have h1 : Padic.monnaWeight p m = (p : ℚ)⁻¹ * Padic.monnaWeight p r :=
            Padic.monnaWeight_mul_prime p r
          have h2 : Padic.monnaWeight p r < (p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1) :=
            Padic.monnaWeight_lt_sq_div_sq_sub_one p r
          have hp_pos_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos
          have hp_ne_q : (p : ℚ) ≠ 0 := hp_pos_q.ne'
          have h3 : (p : ℚ)⁻¹ * ((p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1)) = Padic.quadPeriodParam p := by
            rw [Padic.quadPeriodParam_def]; field_simp [hp_ne_q]
          have h4 : Padic.monnaWeight p m < 1 := by
            calc Padic.monnaWeight p m
                = (p : ℚ)⁻¹ * Padic.monnaWeight p r := h1
              _ < (p : ℚ)⁻¹ * ((p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1)) :=
                  mul_lt_mul_of_pos_left h2 (inv_pos.2 hp_pos_q)
              _ = Padic.quadPeriodParam p := h3
              _ < 1 := Padic.quadPeriodParam_lt_one p
          exact_mod_cast h4
        let F : PowerSeries ℂ_[p] :=
          PowerSeries.subst ((Ω : ℂ_[p]) • (hondaQuadFormalGroup p ℂ_[p]).log)
            (PowerSeries.exp ℂ_[p])
        let Fint : PowerSeries 𝓞_ℂ_[p] :=
          PowerSeries.mk fun j ↦
            ⟨(schneiderTeitelbaumPoly p ℂ_[p] j).eval (Ω : ℂ_[p]), hint j⟩
        have hF_map : Fint.map 𝓞_ℂ_[p].subtype = F := PowerSeries.ext fun j ↦ by
          rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
          exact eval_schneiderTeitelbaumPoly p (Ω : ℂ_[p]) j
        obtain ⟨c, hc⟩ := exists_prime_mul_sub_pow_coeff_pow p Fint (p * m)
        have hLHS_eq : PowerSeries.coeff (p ^ 2 * m) (F ^ p) =
            ((schneiderTeitelbaumPoly p ℂ_[p] (p * m)).eval (Ω : ℂ_[p])) ^ p +
              (p : ℂ_[p]) * (c : ℂ_[p]) := by
          have hmul_eq : p ^ 2 * m = p * (p * m) := by ring
          rw [hmul_eq, ← hF_map, ← map_pow, PowerSeries.coeff_map, hc, map_add, map_pow, map_mul,
            map_natCast, PowerSeries.coeff_mk]
          rfl
        have hpow_id := congrArg (PowerSeries.coeff (p ^ 2 * m))
          (pow_exp_smul_log_hondaQuad p (Ω : ℂ_[p]))
        change PowerSeries.coeff (p ^ 2 * m) (F ^ p) = _ at hpow_id
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hpow_id
        have hRHS_eq :
            PowerSeries.coeff (p ^ 2 * m) (F ^ p) =
              (schneiderTeitelbaumPoly p ℂ_[p] m).eval (Ω : ℂ_[p]) +
                ∑ j ∈ Finset.range m,
                  (((p : ℂ_[p]) * (Ω : ℂ_[p])) ^ (p ^ 2 * (m - j)) /
                      ((p ^ 2 * (m - j)).factorial : ℂ_[p])) *
                    (schneiderTeitelbaumPoly p ℂ_[p] j).eval (Ω : ℂ_[p]) := by
          rw [hpow_id]
          let E : PowerSeries ℂ_[p] :=
            PowerSeries.subst (((p : ℂ_[p]) * (Ω : ℂ_[p])) • PowerSeries.X) (PowerSeries.exp ℂ_[p])
          have hsum_filter :
              ∑ i ∈ Finset.range (p ^ 2 * m + 1),
                  PowerSeries.coeff i E *
                    PowerSeries.coeff (p ^ 2 * m - i) (PowerSeries.expand (p ^ 2) hp2_ne F) =
              ∑ j ∈ Finset.range (m + 1),
                  PowerSeries.coeff (p ^ 2 * (m - j)) E * PowerSeries.coeff j F := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (p ^ 2 * m + 1))
              (p := fun i ↦ p ^ 2 ∣ p ^ 2 * m - i)]
            have hzero : ∑ i ∈ (Finset.range (p ^ 2 * m + 1)).filter
                (fun i ↦ ¬ p ^ 2 ∣ p ^ 2 * m - i),
                  PowerSeries.coeff i E *
                    PowerSeries.coeff (p ^ 2 * m - i) (PowerSeries.expand (p ^ 2) hp2_ne F) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                rw [Finset.mem_filter] at hi
                rw [PowerSeries.coeff_expand_of_not_dvd _ hp2_ne _ hi.2, mul_zero]
            rw [hzero, add_zero]
            refine (Finset.sum_nbij' (fun j ↦ p ^ 2 * (m - j)) (fun i ↦ (p ^ 2 * m - i) / p ^ 2)
              ?_ ?_ ?_ ?_ ?_).symm
            · intro j hj
              rw [Finset.mem_range] at hj
              have hle : p ^ 2 * (m - j) ≤ p ^ 2 * m := Nat.mul_le_mul_left _ (Nat.sub_le m j)
              have hsub : p ^ 2 * m - p ^ 2 * (m - j) = p ^ 2 * j := by
                rw [← Nat.mul_sub, Nat.sub_sub_self (Nat.le_of_lt_succ hj)]
              exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hle),
                by rw [hsub]; exact dvd_mul_right _ _⟩
            · intro i hi
              rw [Finset.mem_filter, Finset.mem_range] at hi
              have hle : (p ^ 2 * m - i) / p ^ 2 ≤ m := by
                exact Nat.div_le_of_le_mul (Nat.sub_le _ _)
              exact Finset.mem_range.2 (Nat.lt_succ_of_le hle)
            · intro j hj
              rw [Finset.mem_range] at hj
              have hsub : p ^ 2 * m - p ^ 2 * (m - j) = p ^ 2 * j := by
                rw [← Nat.mul_sub, Nat.sub_sub_self (Nat.le_of_lt_succ hj)]
              rw [hsub, Nat.mul_div_cancel_left j (sq_pos_of_pos hp_pos)]
            · intro i hi
              rw [Finset.mem_filter, Finset.mem_range] at hi
              obtain ⟨q, hq⟩ := hi.2
              have hle : i ≤ p ^ 2 * m := Nat.le_of_lt_succ hi.1
              rw [hq, Nat.mul_div_cancel_left q (sq_pos_of_pos hp_pos), Nat.mul_sub, ← hq,
                Nat.sub_sub_self hle]
            · intro j hj
              rw [Finset.mem_range] at hj
              have hsub : p ^ 2 * m - p ^ 2 * (m - j) = p ^ 2 * j := by
                rw [← Nat.mul_sub, Nat.sub_sub_self (Nat.le_of_lt_succ hj)]
              rw [hsub, PowerSeries.coeff_expand_mul _ hp2_ne]
          rw [hsum_filter, Finset.sum_range_succ, add_comm]
          congr 1
          · rw [Nat.sub_self, mul_zero, coeff_exp_smul_X, pow_zero, Nat.factorial_zero,
              Nat.cast_one, div_one, one_mul, eval_schneiderTeitelbaumPoly]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [coeff_exp_smul_X, eval_schneiderTeitelbaumPoly]
        have hdiff_eq :
            ((schneiderTeitelbaumPoly p ℂ_[p] (p * m)).eval (Ω : ℂ_[p])) ^ p =
              (schneiderTeitelbaumPoly p ℂ_[p] m).eval (Ω : ℂ_[p]) +
                ((∑ j ∈ Finset.range m,
                    (((p : ℂ_[p]) * (Ω : ℂ_[p])) ^ (p ^ 2 * (m - j)) /
                        ((p ^ 2 * (m - j)).factorial : ℂ_[p])) *
                      (schneiderTeitelbaumPoly p ℂ_[p] j).eval (Ω : ℂ_[p])) +
                  -((p : ℂ_[p]) * (c : ℂ_[p]))) := by
          have heq := hLHS_eq.symm.trans hRHS_eq
          linear_combination heq
        have htail_ge : (1 : WithTop ℝ) ≤
            Padic.complexVal p
              ((∑ j ∈ Finset.range m,
                  (((p : ℂ_[p]) * (Ω : ℂ_[p])) ^ (p ^ 2 * (m - j)) /
                      ((p ^ 2 * (m - j)).factorial : ℂ_[p])) *
                    (schneiderTeitelbaumPoly p ℂ_[p] j).eval (Ω : ℂ_[p])) +
                -((p : ℂ_[p]) * (c : ℂ_[p]))) := by
          refine le_trans (le_min ?_ ?_) (Padic.min_le_complexVal_add p _ _)
          · refine Padic.le_complexVal_sum p (Finset.range m) _ 1 fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [Padic.complexVal_mul]
            have hk : p ^ 2 ≤ p ^ 2 * (m - j) :=
              Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hj)
            have h1 := one_le_complexVal_prime_mul_pow_div_factorial p hval hk
            have h2 := Padic.zero_le_complexVal_of_mem_int p (hint j)
            simpa using add_le_add h1 h2
          · have hneg : Padic.complexVal p (-((p : ℂ_[p]) * (c : ℂ_[p]))) =
                Padic.complexVal p ((p : ℂ_[p]) * (c : ℂ_[p])) := by
              rw [show -((p : ℂ_[p]) * (c : ℂ_[p])) = (-1 : ℂ_[p]) * ((p : ℂ_[p]) * (c : ℂ_[p]))
                by ring, Padic.complexVal_mul]
              have hneg1 : Padic.complexVal p (-1 : ℂ_[p]) = 0 := by
                rw [Padic.complexVal_of_ne_zero p (by simp), norm_neg, norm_one, Real.log_one,
                  zero_div, neg_zero, WithTop.coe_zero]
              rw [hneg1, zero_add]
            rw [hneg, Padic.complexVal_mul, Padic.complexVal_natCast_self]
            have hc0 := Padic.zero_le_complexVal_of_mem_int p c.2
            simpa using add_le_add_right hc0 (1 : WithTop ℝ)
        have hlt_tail :
            Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] m).eval (Ω : ℂ_[p])) <
              Padic.complexVal p
                ((∑ j ∈ Finset.range m,
                    (((p : ℂ_[p]) * (Ω : ℂ_[p])) ^ (p ^ 2 * (m - j)) /
                        ((p ^ 2 * (m - j)).factorial : ℂ_[p])) *
                      (schneiderTeitelbaumPoly p ℂ_[p] j).eval (Ω : ℂ_[p])) +
                  -((p : ℂ_[p]) * (c : ℂ_[p]))) := by
          rw [ihm]
          exact lt_of_lt_of_le (by rw [← WithTop.coe_one]; exact WithTop.coe_lt_coe.2 hwm_lt)
            htail_ge
        have hpow_val :
            Padic.complexVal p
                (((schneiderTeitelbaumPoly p ℂ_[p] (p * m)).eval (Ω : ℂ_[p])) ^ p) =
              ((Padic.monnaWeight p m : ℝ) : WithTop ℝ) := by
          rw [hdiff_eq, Padic.complexVal_add_eq_left_of_lt p hlt_tail, ihm]
        rw [Padic.complexVal_pow] at hpow_val
        have hPpm_ne : (schneiderTeitelbaumPoly p ℂ_[p] (p * m)).eval (Ω : ℂ_[p]) ≠ 0 := by
          intro h0
          have hp_ne_wt : (p : WithTop ℝ) ≠ 0 := by
            rw [← WithTop.coe_natCast, ← WithTop.coe_zero]
            exact mt WithTop.coe_eq_coe.1 (Nat.cast_ne_zero.2 hp_prime.ne_zero)
          rw [h0, Padic.complexVal_zero, WithTop.mul_top hp_ne_wt] at hpow_val
          exact WithTop.top_ne_coe hpow_val
        obtain ⟨v, hv⟩ : ∃ v : ℝ,
            Padic.complexVal p ((schneiderTeitelbaumPoly p ℂ_[p] (p * m)).eval (Ω : ℂ_[p])) = v :=
          ⟨_, Padic.complexVal_of_ne_zero p hPpm_ne⟩
        rw [hv, ← WithTop.coe_natCast p, ← WithTop.coe_mul, WithTop.coe_eq_coe] at hpow_val
        rw [hm_eq, hv, Padic.monnaWeight_mul_prime]
        refine congrArg ((↑) : ℝ → WithTop ℝ) ?_
        have hp_ne_r : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp_prime.ne_zero
        push_cast
        have : v = (p : ℝ)⁻¹ * (Padic.monnaWeight p m : ℝ) := by
          rw [← hpow_val, inv_mul_cancel_left₀ hp_ne_r]
        exact this

end MonnaValuationProof

end PaperLib.LubinTate
