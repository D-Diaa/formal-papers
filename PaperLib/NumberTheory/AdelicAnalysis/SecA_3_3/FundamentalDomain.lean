/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.IdeleTopology
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Explicit measurable fundamental domains for norm-one ideles

This module constructs an explicit measurable strict fundamental domain
`NumberField.IdeleClassHaar.normOneIdeleFundamentalDomain K` for the right-translation action of
the diagonal subgroup `principalNormOneSubgroup K` (`Kˣ`) on the norm-one idele group
`normOneIdeleGroup K` (`𝕀_K¹`) of any number field `K`.

## Construction

1. **Breaking the torsion ambiguity on the Minkowski mixed space**: Mathlib's
   `NumberField.mixedEmbedding.fundamentalCone K` is a positive-real-invariant measurable cone in
   `mixedEmbedding.mixedSpace K` meeting every `(𝓞 K)ˣ`-orbit of nonzero-norm points in a single
   `torsion K`-orbit. Fixing an infinite place `w₀ : InfinitePlace K`, we cut out a measurable
   sector `torsionSector K`:
   - if `w₀` is real (so `torsion K = {±1}`), the half-space `0 < x_{w₀}`;
   - if `w₀` is complex (so `torsion K` acts faithfully by rotations of order `w_K = torsionOrder K`
     on the `ℂ`-coordinate `x_{w₀}`), the angular sector
     `Complex.arg x_{w₀} ∈ (-π, -π + 2π / w_K]`.
   Intersecting with `fundamentalCone K` yields a measurable positive-real-invariant strict
   fundamental domain `unitMixedDomain K` for the unit group `(𝓞 K)ˣ` on points of nonzero norm.
   Its intersection with `{x | norm x ≤ 1}` partitions `fundamentalCone.normLeOne K` into
   `torsionOrder K` pairwise disjoint unit translates, giving its exact Lebesgue volume
   `2 ^ r₁ * π ^ r₂ * regulator K / torsionOrder K`.

2. **Assembling the class-group cells in `𝕀_K¹`**: Transporting `unitMixedDomain K` to
   `(InfiniteAdeleRing K)ˣ` and intersecting with the norm-one ideles whose finite component lies
   in `FiniteAdeleRing.integralUnits (𝓞 K) K` defines the measurable base cell `baseNormOneCell K`.
   Picking one norm-one idele representative `classGroupNormOneRep K c` for each ideal class
   `c : ClassGroup (𝓞 K)`, the finite disjoint union
   `⋃ c : ClassGroup (𝓞 K), (classGroupNormOneRep K c * ·) '' baseNormOneCell K`
   meets every `Kˣ`-coset in `𝕀_K¹` in a **unique** point, hence is an `IsFundamentalDomain` for
   `(principalNormOneSubgroup K).op` with respect to every measure on `normOneIdeleGroup K`.

## Main definitions

* `NumberField.IdeleClassHaar.torsionSector`: measurable sector breaking the `torsion K`-action
  on `mixedEmbedding.mixedSpace K`.
* `NumberField.IdeleClassHaar.unitMixedDomain`: measurable strict fundamental domain for `(𝓞 K)ˣ`
  on nonzero-norm points of `mixedEmbedding.mixedSpace K`.
* `NumberField.IdeleClassHaar.infiniteIdelesEquivMixedUnits`: topological group isomorphism
  `(InfiniteAdeleRing K)ˣ ≃ₜ* (mixedEmbedding.mixedSpace K)ˣ`.
* `NumberField.IdeleClassHaar.baseNormOneCell`: norm-one ideles with infinite part in
  `unitMixedDomain K` and finite part in `FiniteAdeleRing.integralUnits (𝓞 K) K`.
* `NumberField.IdeleClassHaar.normOneIdeleFundamentalDomain`: measurable strict fundamental domain
  for `Kˣ` in `normOneIdeleGroup K`.

## Main results

* `NumberField.IdeleClassHaar.existsUnique_unit_smul_mem_unitMixedDomain`: every point of
  `mixedEmbedding.mixedSpace K` of nonzero norm has a unique `(𝓞 K)ˣ`-translate in
  `unitMixedDomain K`.
* `NumberField.IdeleClassHaar.volume_unitMixedDomain_normLeOne`: the Lebesgue volume of
  `unitMixedDomain K ∩ {x | norm x ≤ 1}` is `2 ^ r₁ * π ^ r₂ * regulator K / torsionOrder K`.
* `NumberField.IdeleClassHaar.existsUnique_principalNormOne_smul_mem`: every norm-one idele has a
  unique `Kˣ`-translate in `normOneIdeleFundamentalDomain K`.
* `NumberField.IdeleClassHaar.isFundamentalDomain_normOneIdeleFundamentalDomain`:
  `normOneIdeleFundamentalDomain K` is a fundamental domain for `(principalNormOneSubgroup K).op`
  with respect to every measure on `normOneIdeleGroup K`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.Units NumberField.mixedEmbedding TauCeti.GlobalNumberFields
open scoped Pointwise NumberField NNReal ENNReal

namespace NumberField.IdeleClassHaar

variable (K : Type*) [Field K] [NumberField K]

/-! ### Breaking the torsion action on the Minkowski mixed space -/

/-- A fixed choice of infinite place of `K`, used to define the angular sector breaking the
`torsion K`-action on `mixedSpace K`. -/
private def baseInfinitePlace : InfinitePlace K :=
  Classical.arbitrary (InfinitePlace K)

/-- A measurable sector in `mixedSpace K` selecting a unique representative from every
`torsion K`-orbit of points with nonzero norm:
* if `baseInfinitePlace K` is real, the half-space where that real coordinate is positive;
* if `baseInfinitePlace K` is complex, the angular wedge where the argument of that complex
  coordinate lies in `(-π, -π + 2π / torsionOrder K]`. -/
def torsionSector : Set (mixedSpace K) :=
  @dite _ ((baseInfinitePlace K).IsReal) (Classical.propDecidable _)
    (fun hw ↦ {x : mixedSpace K | 0 < x.1 ⟨baseInfinitePlace K, hw⟩})
    (fun hw ↦ {x : mixedSpace K |
      Complex.arg (x.2 ⟨baseInfinitePlace K, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩) ∈
        Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / (torsionOrder K : ℝ))})

/-- The measurable strict fundamental domain for the `(𝓞 K)ˣ`-action on nonzero-norm points of
`mixedSpace K`, obtained by intersecting Mathlib's `fundamentalCone K` with `torsionSector K`. -/
def unitMixedDomain : Set (mixedSpace K) :=
  fundamentalCone K ∩ torsionSector K

variable {K}

/-- `torsionSector K` is measurable in `mixedSpace K`. -/
theorem measurableSet_torsionSector : MeasurableSet (torsionSector K) := by
  unfold torsionSector
  split_ifs with hw
  · exact measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)
  · exact measurableSet_Ioc.preimage
      (Complex.measurable_arg.comp ((measurable_pi_apply _).comp measurable_snd))

/-- `unitMixedDomain K` is measurable in `mixedSpace K`. -/
theorem measurableSet_unitMixedDomain : MeasurableSet (unitMixedDomain K) :=
  (measurableSet_fundamentalCone K).inter measurableSet_torsionSector

/-- Every point of `unitMixedDomain K` has strictly positive mixed norm. -/
theorem norm_pos_of_mem_unitMixedDomain {x : mixedSpace K} (hx : x ∈ unitMixedDomain K) :
    0 < mixedEmbedding.norm x :=
  fundamentalCone.norm_pos_of_mem hx.1

/-- Every point of `unitMixedDomain K` is a unit of `mixedSpace K`. -/
theorem isUnit_of_mem_unitMixedDomain {x : mixedSpace K} (hx : x ∈ unitMixedDomain K) :
    IsUnit x :=
  TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mpr
    (norm_pos_of_mem_unitMixedDomain hx).ne'

/-- `torsionSector K` is invariant under positive real scalar multiplication. -/
theorem smul_mem_torsionSector_iff {c : ℝ} (hc : 0 < c) (x : mixedSpace K) :
    c • x ∈ torsionSector K ↔ x ∈ torsionSector K := by
  unfold torsionSector
  split_ifs with hw
  · simp only [Set.mem_ofPred_eq, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    exact mul_pos_iff_of_pos_left hc
  · simp only [Set.mem_ofPred_eq, Prod.smul_snd, Pi.smul_apply, Complex.real_smul]
    rw [Complex.arg_real_mul _ hc]

/-- `unitMixedDomain K` is invariant under positive real scalar multiplication. -/
theorem smul_mem_unitMixedDomain_iff {c : ℝ} (hc : 0 < c) (x : mixedSpace K) :
    c • x ∈ unitMixedDomain K ↔ x ∈ unitMixedDomain K := by
  simp only [unitMixedDomain, Set.mem_inter_iff,
    fundamentalCone.smul_mem_iff_mem (x := x) hc.ne', smul_mem_torsionSector_iff hc]

/-- At a complex place `w`, the complex coordinate of `ζ ∈ torsion K` under `mixedEmbedding K`
runs over all complex `torsionOrder K`-th roots of unity bijectively. -/
private theorem complex_torsion_coords_bijective {w : {w : InfinitePlace K // w.IsComplex}} :
    ∃ e : Fin (torsionOrder K) ≃ torsion K,
      ∀ k : Fin (torsionOrder K),
        (mixedEmbedding K ((e k : (𝓞 K)ˣ) : K)).2 w =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (torsionOrder K : ℂ)) := by
  classical
  let n : ℕ := torsionOrder K
  have hn_pos : 0 < n := torsionOrder_pos K
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have _ : NeZero n := ⟨hn_ne⟩
  let φ : torsion K →* (rootsOfUnity n ℂ) :=
    { toFun := fun ζ ↦
        ⟨Units.mk0 ((mixedEmbedding K ((ζ : (𝓞 K)ˣ) : K)).2 w) (by
            rw [mixedEmbedding_apply_isComplex]
            exact (map_ne_zero _).mpr (by
              have hne : ((ζ : (𝓞 K)ˣ) : 𝓞 K) ≠ 0 := Units.ne_zero _
              exact (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne_iff' (map_zero _) |>.mpr hne)),
          by
            rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0,
              Units.val_one, mixedEmbedding_apply_isComplex, ← map_pow]
            have hpow : (((ζ : (𝓞 K)ˣ) : K)) ^ n = 1 := by
              have h1 : (ζ : (𝓞 K)ˣ) ^ n = 1 := pow_torsionOrder_eq_one K ζ.2
              have h2 := congrArg (fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) h1
              simpa using h2
            rw [hpow, map_one]⟩
      map_one' := by
        ext
        simp
      map_mul' := fun a b ↦ by
        ext
        simp [mixedEmbedding_apply_isComplex] }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hval : (mixedEmbedding K ((a : (𝓞 K)ˣ) : K)).2 w =
        (mixedEmbedding K ((b : (𝓞 K)ˣ) : K)).2 w := by
      have h1 := congrArg (fun u : rootsOfUnity n ℂ ↦ ((u : ℂˣ) : ℂ)) hab
      simpa [φ] using h1
    rw [mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex] at hval
    have hK : ((a : (𝓞 K)ˣ) : K) = ((b : (𝓞 K)ˣ) : K) := w.1.embedding.injective hval
    exact Subtype.ext (Units.ext (RingOfIntegers.coe_injective hK))
  let _ : Fintype (torsion K) := Fintype.ofFinite (torsion K)
  let _ : Fintype (rootsOfUnity n ℂ) := Fintype.ofFinite (rootsOfUnity n ℂ)
  have hcard_fin : Fintype.card (torsion K) = Fintype.card (rootsOfUnity n ℂ) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity n]
    rfl
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_fin⟩
  let ψ : Fin n → rootsOfUnity n ℂ := fun k ↦
    ⟨Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (n : ℂ)))
        (Complex.exp_ne_zero _),
      by
        rw [Complex.mem_rootsOfUnity n]
        refine ⟨k.1, k.2, ?_⟩
        rw [Units.val_mk0]
        congr 1
        ring⟩
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (i : ℕ) / (n : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / (n : ℂ)) := by
      have := congrArg (fun u : rootsOfUnity n ℂ ↦ ((u : ℂˣ) : ℂ)) hij
      simpa [ψ] using this
    have hprim := Complex.isPrimitiveRoot_exp n hn_ne
    have hpow : Complex.exp (2 * Real.pi * Complex.I / n) ^ (i : ℕ) =
        Complex.exp (2 * Real.pi * Complex.I / n) ^ (j : ℕ) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      convert h1 using 2 <;> ring
    exact Fin.ext (hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)) hpow)
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity n]⟩
  refine ⟨(Equiv.ofBijective ψ hψ_bij).trans (Equiv.ofBijective φ hφ_bij).symm, fun k ↦ ?_⟩
  have hmem : φ (((Equiv.ofBijective φ hφ_bij).symm) (ψ k)) = ψ k :=
    (Equiv.ofBijective φ hφ_bij).apply_symm_apply (ψ k)
  exact congrArg (fun u : rootsOfUnity n ℂ ↦ ((u : ℂˣ) : ℂ)) hmem

/-- For every nonzero complex number `z` and positive `n`, there is a unique `k : Fin n` such that
`arg (exp (2π i k / n) * z) ∈ (-π, -π + 2π / n]`. -/
private theorem existsUnique_fin_arg_mul_exp_mem {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 0) :
    ∃! k : Fin n,
      Complex.arg (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (n : ℂ)) * z) ∈
        Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep_pos : (0 : ℝ) < 2 * Real.pi / (n : ℝ) := div_pos Real.two_pi_pos hn_pos
  have hstep_mul : (n : ℝ) * (2 * Real.pi / (n : ℝ)) = 2 * Real.pi := by
    field_simp [hn_pos.ne']
  have harg_eq : ∀ k : ℕ,
      Complex.arg (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (n : ℂ)) * z) =
        toIocMod Real.two_pi_pos (-Real.pi) (2 * Real.pi * (k : ℝ) / (n : ℝ) + Complex.arg z) := by
    intro k
    have hexp_ne : Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (n : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hang :
        (Complex.arg (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (n : ℂ)) * z) :
            Real.Angle) =
          ((2 * Real.pi * (k : ℝ) / (n : ℝ) + Complex.arg z : ℝ) : Real.Angle) := by
      rw [Complex.arg_mul_coe_angle hexp_ne hz]
      have harg_e :
          Complex.arg (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (n : ℂ))) =
            toIocMod Real.two_pi_pos (-Real.pi) (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
        rw [Complex.arg_exp]
        congr 1
        have h1 : (2 * Real.pi * Complex.I * (k : ℕ) / (n : ℂ)) =
            ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [h1, Complex.mul_I_im, Complex.ofReal_re]
      rw [harg_e, Real.Angle.coe_toIocMod, Real.Angle.coe_add]
    have hto := congrArg Real.Angle.toReal hang
    rw [Complex.arg_coe_angle_toReal_eq_arg, Real.Angle.toReal_coe] at hto
    exact hto
  let α : ℝ := (Complex.arg z + Real.pi) / (2 * Real.pi / (n : ℝ))
  have hα_pos : 0 < α := div_pos (by linarith [Complex.neg_pi_lt_arg z]) hstep_pos
  have hα_le : α ≤ (n : ℝ) := by
    rw [div_le_iff₀ hstep_pos, hstep_mul]
    linarith [Complex.arg_le_pi z]
  have hα_eq : Complex.arg z + Real.pi = α * (2 * Real.pi / (n : ℝ)) :=
    (div_eq_iff hstep_pos.ne').mp rfl
  let c : ℕ := Nat.ceil α
  have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : α ≤ 0 := by simpa [c, h0] using Nat.le_ceil α
    linarith
  have hc_le : c ≤ n := Nat.ceil_le.mpr hα_le
  let m : ℕ := c - 1
  have hm_lt : m < n := by omega
  have hm_lt_α : (m : ℝ) < α := (Nat.lt_ceil (a := α) (n := m)).mp (by omega)
  have hα_le_m1 : α ≤ (m : ℝ) + 1 := by
    have h1 : (c : ℝ) = (m : ℝ) + 1 := by
      have : c = m + 1 := by omega
      exact_mod_cast this
    rw [← h1]
    exact Nat.le_ceil α
  let k₀ : Fin n := ⟨(n - m) % n, Nat.mod_lt _ hn⟩
  have hk₀_mem :
      toIocMod Real.two_pi_pos (-Real.pi) (2 * Real.pi * (k₀ : ℕ) / (n : ℝ) + Complex.arg z) ∈
        Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / (n : ℝ)) := by
    let θ : ℝ := Complex.arg z - 2 * Real.pi * (m : ℝ) / (n : ℝ)
    have hθ_mem : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / (n : ℝ)) := by
      have h1 : θ = -Real.pi + (α - (m : ℝ)) * (2 * Real.pi / (n : ℝ)) := by
        dsimp only [θ]
        have h2 : 2 * Real.pi * (m : ℝ) / (n : ℝ) = (m : ℝ) * (2 * Real.pi / (n : ℝ)) := by ring
        rw [h2]
        linarith
      rw [h1]
      refine ⟨by nlinarith, by nlinarith⟩
    have hθ_in_Ioc : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      refine ⟨hθ_mem.1, hθ_mem.2.trans ?_⟩
      have hle : 2 * Real.pi / (n : ℝ) ≤ 2 * Real.pi :=
        div_le_self Real.two_pi_pos.le (by exact_mod_cast hn)
      linarith
    have hmod_eq :
        toIocMod Real.two_pi_pos (-Real.pi) (2 * Real.pi * (k₀ : ℕ) / (n : ℝ) + Complex.arg z) =
          θ := by
      rw [toIocMod_eq_iff]
      refine ⟨hθ_in_Ioc, ?_⟩
      by_cases hm0 : m = 0
      · refine ⟨0, ?_⟩
        have hk0 : (k₀ : ℕ) = 0 := by simp [k₀, hm0]
        simp [θ, hm0, hk0]
      · refine ⟨1, ?_⟩
        have hnm_lt : n - m < n := by omega
        have hk0 : (k₀ : ℕ) = n - m := by
          dsimp only [k₀]
          exact Nat.mod_eq_of_lt hnm_lt
        have hk0_cast : ((k₀ : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
          rw [hk0, Nat.cast_sub (le_of_lt hm_lt)]
        rw [hk0_cast, one_zsmul]
        dsimp only [θ]
        field_simp [hn_pos.ne']
        ring
    rw [hmod_eq]
    exact hθ_mem
  refine ⟨k₀, ?_, ?_⟩
  · dsimp only
    rw [harg_eq k₀.1]
    exact hk₀_mem
  · intro k hk
    rw [harg_eq k.1] at hk
    let r₁ := toIocMod Real.two_pi_pos (-Real.pi)
      (2 * Real.pi * (k : ℝ) / (n : ℝ) + Complex.arg z)
    let r₂ := toIocMod Real.two_pi_pos (-Real.pi)
      (2 * Real.pi * (k₀ : ℕ) / (n : ℝ) + Complex.arg z)
    let q₁ := toIocDiv Real.two_pi_pos (-Real.pi)
      (2 * Real.pi * (k : ℝ) / (n : ℝ) + Complex.arg z)
    let q₂ := toIocDiv Real.two_pi_pos (-Real.pi)
      (2 * Real.pi * (k₀ : ℕ) / (n : ℝ) + Complex.arg z)
    have h1' :
        r₁ + (q₁ : ℝ) * (2 * Real.pi) = 2 * Real.pi * (k : ℝ) / (n : ℝ) + Complex.arg z := by
      simp [r₁, q₁]
    have h2' :
        r₂ + (q₂ : ℝ) * (2 * Real.pi) = 2 * Real.pi * (k₀ : ℕ) / (n : ℝ) + Complex.arg z := by
      simp [r₂, q₂]
    have hdiff_small : |r₁ - r₂| < 2 * Real.pi / (n : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith [hk.1, hk.2, hk₀_mem.1, hk₀_mem.2]
    let d : ℤ := (k : ℤ) - (k₀ : ℤ) - (q₁ - q₂) * (n : ℤ)
    have hdiff_eq : r₁ - r₂ = (d : ℝ) * (2 * Real.pi / (n : ℝ)) := by
      have hsub : r₁ - r₂ = 2 * Real.pi * ((k : ℝ) - (k₀ : ℝ)) / (n : ℝ) -
          ((q₁ : ℝ) - (q₂ : ℝ)) * (2 * Real.pi) := by
        have : r₁ - r₂ = (2 * Real.pi * (k : ℝ) / (n : ℝ) - 2 * Real.pi * (k₀ : ℝ) / (n : ℝ)) -
            ((q₁ : ℝ) * (2 * Real.pi) - (q₂ : ℝ) * (2 * Real.pi)) := by linarith
        rw [this]
        ring
      rw [hsub]
      dsimp only [d]
      push_cast
      field_simp [hn_pos.ne']
    have hint_lt : |d| < 1 := by
      have hlt_real : |(d : ℝ)| < 1 := by
        have h3 : |(d : ℝ)| * (2 * Real.pi / (n : ℝ)) < 1 * (2 * Real.pi / (n : ℝ)) := by
          rw [one_mul, ← abs_of_pos hstep_pos, ← abs_mul, ← hdiff_eq, abs_of_pos hstep_pos]
          exact hdiff_small
        exact lt_of_mul_lt_mul_right h3 hstep_pos.le
      exact_mod_cast hlt_real
    have hd_zero : d = 0 := by
      rw [abs_lt] at hint_lt
      omega
    have hk_sub : (k : ℤ) - (k₀ : ℤ) = (q₁ - q₂) * (n : ℤ) := by
      dsimp only [d] at hd_zero
      omega
    have hq_zero : q₁ - q₂ = 0 := by
      have hk_lt : (k : ℤ) < (n : ℤ) := by exact_mod_cast k.2
      have hk0_lt : (k₀ : ℤ) < (n : ℤ) := by exact_mod_cast k₀.2
      have hk_nonneg : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
      have hk0_nonneg : (0 : ℤ) ≤ (k₀ : ℤ) := Int.natCast_nonneg _
      nlinarith
    have hk_eq_int : (k : ℤ) = (k₀ : ℤ) := by nlinarith
    exact Fin.ext (by exact_mod_cast hk_eq_int)

/-- For every point `x : mixedSpace K` of nonzero mixed norm, there is a unique torsion unit
`ζ : torsion K` such that `ζ • x ∈ torsionSector K`. -/
theorem existsUnique_torsion_smul_mem_torsionSector {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) :
    ∃! ζ : torsion K, (ζ : (𝓞 K)ˣ) • x ∈ torsionSector K := by
  have hne_all := (mixedEmbedding.norm_ne_zero_iff).mp hx
  unfold torsionSector
  split_ifs with hw
  · have hcoord_ne : x.1 ⟨baseInfinitePlace K, hw⟩ ≠ 0 := by
      simpa [normAtPlace_apply_of_isReal hw] using hne_all (baseInfinitePlace K)
    have htors : ∀ ζ : torsion K, (ζ : (𝓞 K)ˣ) = 1 ∨ (ζ : (𝓞 K)ˣ) = -1 :=
      TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal hw
    rcases lt_or_gt_of_ne hcoord_ne with hneg | hpos
    · refine ⟨⟨-1, neg_one_mem_torsion⟩, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, unitSMul_smul, Units.val_neg, Units.val_one, map_neg, map_one,
          Prod.fst_neg, Pi.neg_apply, neg_mul, one_mul]
        exact neg_pos.mpr hneg
      · intro ζ hζ
        rcases htors ζ with h1 | hneg1
        · exfalso
          simp only [Set.mem_ofPred_eq, h1, one_smul] at hζ
          linarith
        · exact Subtype.ext hneg1
    · refine ⟨1, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, one_smul]
        exact hpos
      · intro ζ hζ
        rcases htors ζ with h1 | hneg1
        · exact Subtype.ext h1
        · exfalso
          simp only [Set.mem_ofPred_eq, hneg1, unitSMul_smul, Units.val_neg, Units.val_one,
            map_neg, map_one, Prod.fst_neg, Pi.neg_apply, neg_mul, one_mul] at hζ
          linarith
  · let w : {w : InfinitePlace K // w.IsComplex} :=
      ⟨baseInfinitePlace K, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
    have hcoord_ne : x.2 w ≠ 0 := by
      simpa [w, normAtPlace_apply_of_isComplex w.2] using hne_all (baseInfinitePlace K)
    obtain ⟨e, he⟩ := complex_torsion_coords_bijective (K := K) (w := w)
    obtain ⟨k₀, hk₀, huniq⟩ :=
      existsUnique_fin_arg_mul_exp_mem (torsionOrder_pos K) hcoord_ne
    refine ⟨e k₀, ?_, ?_⟩
    · change Complex.arg (((e k₀ : (𝓞 K)ˣ) • x).2 w) ∈
        Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / (torsionOrder K : ℝ))
      rw [unitSMul_smul, Prod.snd_mul, Pi.mul_apply, he k₀]
      exact hk₀
    · intro ζ hζ
      have hk : e.symm ζ = k₀ := huniq (e.symm ζ) (by
        dsimp only
        have hζ' : (mixedEmbedding K ((e (e.symm ζ) : (𝓞 K)ˣ) : K)).2 w * x.2 w =
            ((ζ : (𝓞 K)ˣ) • x).2 w := by
          simp [unitSMul_smul]
        rw [← he (e.symm ζ), hζ']
        exact hζ)
      simp [← hk]

/-- **Strict fundamental domain property of `unitMixedDomain K`**: every point of `mixedSpace K`
of nonzero mixed norm has a unique `(𝓞 K)ˣ`-translate in `unitMixedDomain K`. -/
theorem existsUnique_unit_smul_mem_unitMixedDomain {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) :
    ∃! u : (𝓞 K)ˣ, u • x ∈ unitMixedDomain K := by
  obtain ⟨u₀, hu₀⟩ := fundamentalCone.exists_unit_smul_mem hx
  have hnorm_u₀x : mixedEmbedding.norm (u₀ • x) ≠ 0 :=
    (fundamentalCone.norm_pos_of_mem hu₀).ne'
  obtain ⟨ζ₀, hζ₀, hζ_uniq⟩ := existsUnique_torsion_smul_mem_torsionSector hnorm_u₀x
  refine ⟨(ζ₀ : (𝓞 K)ˣ) * u₀, ?_, ?_⟩
  · dsimp only
    rw [mul_smul]
    exact ⟨fundamentalCone.torsion_smul_mem_of_mem hu₀ ζ₀.2, hζ₀⟩
  · intro u hu
    have hratio_cone : (u * u₀⁻¹) • (u₀ • x) ∈ fundamentalCone K := by
      rw [mul_smul, inv_smul_smul]
      exact hu.1
    have hratio_tors : u * u₀⁻¹ ∈ torsion K :=
      (fundamentalCone.unit_smul_mem_iff_mem_torsion hu₀ (u * u₀⁻¹)).mp hratio_cone
    have hratio_sec : (⟨u * u₀⁻¹, hratio_tors⟩ : torsion K) • (u₀ • x) ∈ torsionSector K := by
      change (u * u₀⁻¹) • (u₀ • x) ∈ torsionSector K
      rw [mul_smul, inv_smul_smul]
      exact hu.2
    have heq : (⟨u * u₀⁻¹, hratio_tors⟩ : torsion K) = ζ₀ := hζ_uniq _ hratio_sec
    have heq' : u * u₀⁻¹ = (ζ₀ : (𝓞 K)ˣ) := congrArg Subtype.val heq
    exact eq_mul_of_mul_inv_eq heq'

/-- **Exact partition of `fundamentalCone.normLeOne K` by `torsion K`**: the unit-norm slice
`unitMixedDomain K ∩ {x | norm x ≤ 1}` has `torsionOrder K` pairwise disjoint torsion translates
covering `fundamentalCone.normLeOne K`. -/
theorem normLeOne_eq_iUnion_torsion_unitMixedDomain :
    fundamentalCone.normLeOne K =
      ⋃ ζ : torsion K,
        (ζ : (𝓞 K)ˣ) • (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_smul_set, Set.mem_inter_iff, Set.mem_ofPred_eq,
    fundamentalCone.normLeOne]
  constructor
  · rintro ⟨hx_cone, hx_le⟩
    have hx_ne : mixedEmbedding.norm x ≠ 0 := (fundamentalCone.norm_pos_of_mem hx_cone).ne'
    obtain ⟨ζ, hζ, _⟩ := existsUnique_torsion_smul_mem_torsionSector hx_ne
    refine ⟨ζ⁻¹, (ζ : (𝓞 K)ˣ) • x, ⟨⟨fundamentalCone.torsion_smul_mem_of_mem hx_cone ζ.2, hζ⟩, ?_⟩,
      ?_⟩
    · rwa [mixedEmbedding.unitSMul_smul, map_mul, mixedEmbedding.norm_unit, one_mul]
    · change ((ζ : (𝓞 K)ˣ)⁻¹) • ((ζ : (𝓞 K)ˣ) • x) = x
      rw [inv_smul_smul]
  · rintro ⟨ζ, y, ⟨⟨hy_cone, _⟩, hy_le⟩, rfl⟩
    refine ⟨fundamentalCone.torsion_smul_mem_of_mem hy_cone ζ.2, ?_⟩
    rwa [mixedEmbedding.unitSMul_smul, map_mul, mixedEmbedding.norm_unit, one_mul]

/-- Distinct torsion translates of `unitMixedDomain K ∩ {x | norm x ≤ 1}` are disjoint. -/
theorem pairwise_disjoint_torsion_unitMixedDomain :
    Pairwise (Function.onFun Disjoint fun ζ : torsion K ↦
      (ζ : (𝓞 K)ˣ) • (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1})) := by
  intro ζ₁ ζ₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨y₁, ⟨hy₁_dom, _⟩, rfl⟩ ⟨y₂, ⟨hy₂_dom, _⟩, hxy⟩
  dsimp only at hxy
  have hnorm : mixedEmbedding.norm y₁ ≠ 0 := (norm_pos_of_mem_unitMixedDomain hy₁_dom).ne'
  have hy₂_eq : ((ζ₂ : (𝓞 K)ˣ)⁻¹ * (ζ₁ : (𝓞 K)ˣ)) • y₁ = y₂ := by
    rw [mul_smul, ← hxy, inv_smul_smul]
  obtain ⟨u, _, huniq⟩ := existsUnique_unit_smul_mem_unitMixedDomain hnorm
  have h1 : (1 : (𝓞 K)ˣ) = u := huniq 1 (by simpa using hy₁_dom)
  have h2 : (ζ₂ : (𝓞 K)ˣ)⁻¹ * (ζ₁ : (𝓞 K)ˣ) = u := huniq _ (by
    change ((ζ₂ : (𝓞 K)ˣ)⁻¹ * (ζ₁ : (𝓞 K)ˣ)) • y₁ ∈ unitMixedDomain K
    rwa [hy₂_eq])
  have heq : (ζ₂ : (𝓞 K)ˣ) = (ζ₁ : (𝓞 K)ˣ) := inv_mul_eq_one.mp (h2.trans h1.symm)
  exact hne (Subtype.ext heq.symm)

variable (K) in
/-- **Lebesgue volume of the unit-norm slice of `unitMixedDomain K`**:
`volume (unitMixedDomain K ∩ {x | norm x ≤ 1}) =
  2 ^ nrRealPlaces K * π ^ nrComplexPlaces K * regulator K / torsionOrder K`. -/
theorem volume_unitMixedDomain_normLeOne
    [hR : Fintype {w : InfinitePlace K // IsReal w}]
    [hC : Fintype {w : InfinitePlace K // IsComplex w}] :
    volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) =
      ENNReal.ofReal
        ((2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * regulator K /
          (torsionOrder K : ℝ)) := by
  have hsubR : hR = @Subtype.fintype _ _ (Classical.decPred _) _ := Subsingleton.elim _ _
  have hsubC : hC = @Subtype.fintype _ _ (Classical.decPred _) _ := Subsingleton.elim _ _
  subst hsubR hsubC
  classical
  let S : Set (mixedSpace K) :=
    unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_unitMixedDomain.inter
      (measurableSet_Iic.preimage (mixedEmbedding.continuous_norm K).measurable)
  let _ : Fintype (torsion K) := Fintype.ofFinite (torsion K)
  have hvol_union : volume (fundamentalCone.normLeOne K) =
      (torsionOrder K : ℝ≥0∞) * volume S := by
    rw [normLeOne_eq_iUnion_torsion_unitMixedDomain,
      measure_iUnion pairwise_disjoint_torsion_unitMixedDomain
        (fun ζ ↦ MeasurableSet.const_smul hS_meas (ζ : (𝓞 K)ˣ))]
    simp only [measure_smul, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
    rfl
  have hcard_ne_zero : (torsionOrder K : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (torsionOrder_pos K).ne'
  have hcard_ne_top : (torsionOrder K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hvol_S : volume S = volume (fundamentalCone.normLeOne K) / (torsionOrder K : ℝ≥0∞) := by
    rw [hvol_union, mul_comm, ENNReal.mul_div_cancel_right hcard_ne_zero hcard_ne_top]
  rw [show unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1} = S from rfl,
    hvol_S, fundamentalCone.volume_normLeOne]
  have hden_pos : (0 : ℝ) < (torsionOrder K : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos K)
  rw [ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity [Real.pi_pos]), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow Real.pi_pos.le, ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
  rfl

/-! ### Topological group isomorphism `(InfiniteAdeleRing K)ˣ ≃ₜ* (mixedSpace K)ˣ` -/

variable (K) in
/-- **Topological group isomorphism between infinite ideles and units of the Minkowski mixed
space**, induced by `InfiniteAdeleRing.ringEquiv_mixedSpace K`. -/
def infiniteIdelesEquivMixedUnits :
    (InfiniteAdeleRing K)ˣ ≃ₜ* (mixedSpace K)ˣ where
  toMulEquiv := Units.mapEquiv (InfiniteAdeleRing.ringEquiv_mixedSpace K).toMulEquiv
  continuous_toFun := Units.continuous_iff.mpr
    ⟨(InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp Units.continuous_val,
      (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp Units.continuous_coe_inv⟩
  continuous_invFun := Units.continuous_iff.mpr
    ⟨(InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K).comp Units.continuous_val,
      (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K).comp Units.continuous_coe_inv⟩

omit [NumberField K] in
@[simp]
theorem coe_infiniteIdelesEquivMixedUnits (u : (InfiniteAdeleRing K)ˣ) :
    ((infiniteIdelesEquivMixedUnits K u : (mixedSpace K)ˣ) : mixedSpace K) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (u : InfiniteAdeleRing K) := by
  rw [infiniteIdelesEquivMixedUnits]
  rfl

omit [NumberField K] in
@[simp]
theorem coe_infiniteIdelesEquivMixedUnits_symm (u : (mixedSpace K)ˣ) :
    (((infiniteIdelesEquivMixedUnits K).symm u : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (u : mixedSpace K) := by
  rw [infiniteIdelesEquivMixedUnits]
  rfl

variable (K) in
/-- The infinite component of an idele, bundled as a continuous group homomorphism
`IdeleGroup (𝓞 K) K →ₜ* (InfiniteAdeleRing K)ˣ`. -/
def toInfiniteIdeleHom :
    IdeleGroup (𝓞 K) K →ₜ* (InfiniteAdeleRing K)ˣ where
  toMonoidHom := Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
  continuous_toFun := (Homeomorph.prodUnits.continuous).fst

variable (K) in
/-- The finite component of an idele, bundled as a continuous group homomorphism
`IdeleGroup (𝓞 K) K →ₜ* (FiniteAdeleRing (𝓞 K) K)ˣ`. -/
def toFiniteIdeleHom :
    IdeleGroup (𝓞 K) K →ₜ* (FiniteAdeleRing (𝓞 K) K)ˣ where
  toMonoidHom := IdeleGroup.toFiniteIdele (𝓞 K) K
  continuous_toFun := Units.continuous_iff.mpr
    ⟨(continuous_snd.comp Units.continuous_val).congr fun x ↦ by
        simp [IdeleGroup.coe_toFiniteIdele],
      (continuous_snd.comp Units.continuous_coe_inv).congr fun x ↦ by
        simp [← map_inv, IdeleGroup.coe_toFiniteIdele]⟩

@[simp]
theorem coe_toInfiniteIdeleHom (x : IdeleGroup (𝓞 K) K) :
    ((toInfiniteIdeleHom K x : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) =
      (x : AdeleRing (𝓞 K) K).1 := by
  rw [toInfiniteIdeleHom]
  rfl

@[simp]
theorem toFiniteIdeleHom_apply (x : IdeleGroup (𝓞 K) K) :
    toFiniteIdeleHom K x = IdeleGroup.toFiniteIdele (𝓞 K) K x := by
  rw [toFiniteIdeleHom]
  rfl

/-- Compatibility of `infiniteIdelesEquivMixedUnits ∘ toInfiniteIdeleHom` with the unit action
of `(𝓞 K)ˣ` on `mixedSpace K`: multiplying an idele by a principal unit `u : (𝓞 K)ˣ` acts on its
mixed-space image by `u • ·`. -/
theorem coe_mixed_toInfiniteIdeleHom_unitEmbedding (u : (𝓞 K)ˣ) (x : IdeleGroup (𝓞 K) K) :
    ((infiniteIdelesEquivMixedUnits K
        (toInfiniteIdeleHom K
          (IdeleGroup.unitEmbedding (𝓞 K) K
            (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) * x)) : (mixedSpace K)ˣ) :
        mixedSpace K) =
      u • ((infiniteIdelesEquivMixedUnits K (toInfiniteIdeleHom K x) : (mixedSpace K)ˣ) :
        mixedSpace K) := by
  rw [map_mul, map_mul, Units.val_mul, coe_infiniteIdelesEquivMixedUnits,
    coe_toInfiniteIdeleHom, mixedEmbedding.unitSMul_smul]
  congr 1
  rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  congr 1

/-- An idele lies in `ideleCongruenceSubgroup (Modulus.one K)` exactly when its finite component
lies in `FiniteAdeleRing.integralUnits (𝓞 K) K`. -/
theorem mem_ideleCongruenceSubgroup_one_iff_toFiniteIdele {x : IdeleGroup (𝓞 K) K} :
    x ∈ ideleCongruenceSubgroup (Modulus.one K) ↔
      IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
  rw [mem_ideleCongruenceSubgroup_one_iff, FiniteAdeleRing.mem_integralUnits_iff]
  refine forall_congr' fun v ↦ ?_
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_toFiniteIdele]

/-- A principal idele `unitEmbedding a` has everywhere-integral finite part exactly when `a` comes
from a global unit `u : (𝓞 K)ˣ`. -/
theorem unitEmbedding_toFiniteIdele_mem_integralUnits_iff {a : Kˣ} :
    IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.unitEmbedding (𝓞 K) K a) ∈
        FiniteAdeleRing.integralUnits (𝓞 K) K ↔
      ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom u = a := by
  rw [← mem_ideleCongruenceSubgroup_one_iff_toFiniteIdele,
    unitEmbedding_mem_ideleCongruenceSubgroup_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u, ?_, rfl⟩
    rw [mem_unitsCongruenceSubgroup]
    exact isCongrOne_one _

/-! ### Class-group cells and the explicit fundamental domain in `𝕀_K¹` -/

variable (K)

/-- A chosen norm-one idele representative for each ideal class `c : ClassGroup (𝓞 K)`, satisfying
`toClassGroup (toFiniteIdele (classGroupNormOneRep K c)) = c`. -/
def classGroupNormOneRep (c : ClassGroup (𝓞 K)) : normOneIdeleGroup K :=
  ⟨(ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c).choose,
    mem_normOneIdeleGroup_iff.mpr
      (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c).choose_spec.1⟩

/-- The finite component of `classGroupNormOneRep K c` represents the ideal class `c`. -/
theorem toClassGroup_classGroupNormOneRep (c : ClassGroup (𝓞 K)) :
    FiniteAdeleRing.toClassGroup (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K)) = c :=
  (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c).choose_spec.2

/-- **The base cell in `𝕀_K¹`**: norm-one ideles whose infinite component maps into
`unitMixedDomain K` and whose finite component lies in `FiniteAdeleRing.integralUnits (𝓞 K) K`. -/
def baseNormOneCell : Set (normOneIdeleGroup K) :=
  {x : normOneIdeleGroup K |
    ((infiniteIdelesEquivMixedUnits K (toInfiniteIdeleHom K (x : IdeleGroup (𝓞 K) K)) :
        (mixedSpace K)ˣ) : mixedSpace K) ∈ unitMixedDomain K ∧
      IdeleGroup.toFiniteIdele (𝓞 K) K (x : IdeleGroup (𝓞 K) K) ∈
        FiniteAdeleRing.integralUnits (𝓞 K) K}

/-- **Explicit measurable fundamental domain for `Kˣ` in `𝕀_K¹`**: the finite union of translates
of `baseNormOneCell K` by one norm-one idele representative for each ideal class in
`ClassGroup (𝓞 K)`. -/
def normOneIdeleFundamentalDomain : Set (normOneIdeleGroup K) :=
  ⋃ c : ClassGroup (𝓞 K), (classGroupNormOneRep K c * ·) '' baseNormOneCell K

variable {K}

/-- Membership characterization for `baseNormOneCell K`. -/
@[simp]
theorem mem_baseNormOneCell_iff {x : normOneIdeleGroup K} :
    x ∈ baseNormOneCell K ↔
      ((infiniteIdelesEquivMixedUnits K (toInfiniteIdeleHom K (x : IdeleGroup (𝓞 K) K)) :
          (mixedSpace K)ˣ) : mixedSpace K) ∈ unitMixedDomain K ∧
        IdeleGroup.toFiniteIdele (𝓞 K) K (x : IdeleGroup (𝓞 K) K) ∈
          FiniteAdeleRing.integralUnits (𝓞 K) K :=
  Iff.rfl

/-- Membership characterization for `normOneIdeleFundamentalDomain K`. -/
theorem mem_normOneIdeleFundamentalDomain_iff {x : normOneIdeleGroup K} :
    x ∈ normOneIdeleFundamentalDomain K ↔
      ∃ c : ClassGroup (𝓞 K), ∃ y ∈ baseNormOneCell K, classGroupNormOneRep K c * y = x := by
  simp only [normOneIdeleFundamentalDomain, Set.mem_iUnion, Set.mem_image]

/-- `baseNormOneCell K` is measurable in `normOneIdeleGroup K`. -/
theorem measurableSet_baseNormOneCell [MeasurableSpace (normOneIdeleGroup K)]
    [BorelSpace (normOneIdeleGroup K)] : MeasurableSet (baseNormOneCell K) := by
  let _ : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ := borel _
  have _ : BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ := ⟨rfl⟩
  have h1 : Measurable (fun x : normOneIdeleGroup K ↦
      ((infiniteIdelesEquivMixedUnits K (toInfiniteIdeleHom K (x : IdeleGroup (𝓞 K) K)) :
          (mixedSpace K)ˣ) : mixedSpace K)) :=
    (Units.continuous_val.comp
      ((infiniteIdelesEquivMixedUnits K).continuous.comp
        ((toInfiniteIdeleHom K).continuous.comp continuous_subtype_val))).measurable
  have h2 : Measurable (fun x : normOneIdeleGroup K ↦
      IdeleGroup.toFiniteIdele (𝓞 K) K (x : IdeleGroup (𝓞 K) K)) :=
    ((toFiniteIdeleHom K).continuous.comp continuous_subtype_val).measurable
  exact (measurableSet_unitMixedDomain.preimage h1).inter
    ((TauCeti.isOpen_integralUnits (𝓞 K) K).measurableSet.preimage h2)

/-- `normOneIdeleFundamentalDomain K` is measurable in `normOneIdeleGroup K`. -/
theorem measurableSet_normOneIdeleFundamentalDomain [MeasurableSpace (normOneIdeleGroup K)]
    [BorelSpace (normOneIdeleGroup K)] :
    MeasurableSet (normOneIdeleFundamentalDomain K) := by
  have _ : Finite (ClassGroup (𝓞 K)) := inferInstance
  have _ : Countable (ClassGroup (𝓞 K)) := Finite.to_countable
  refine MeasurableSet.iUnion fun c ↦ ?_
  have hemb : MeasurableEmbedding (fun x : normOneIdeleGroup K ↦ classGroupNormOneRep K c * x) :=
    (Homeomorph.mulLeft (classGroupNormOneRep K c)).measurableEmbedding
  exact hemb.measurableSet_image.mpr measurableSet_baseNormOneCell

/-- Every element of `(classGroupNormOneRep K c * ·) '' baseNormOneCell K` has ideal class `c`. -/
theorem toClassGroup_of_mem_classGroup_cell {c : ClassGroup (𝓞 K)} {x : normOneIdeleGroup K}
    (hx : x ∈ (classGroupNormOneRep K c * ·) '' baseNormOneCell K) :
    FiniteAdeleRing.toClassGroup (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K (x : IdeleGroup (𝓞 K) K)) = c := by
  rcases hx with ⟨y, hy, rfl⟩
  rw [Subgroup.coe_mul, map_mul, map_mul, toClassGroup_classGroupNormOneRep]
  have hy_ker : IdeleGroup.toFiniteIdele (𝓞 K) K (y : IdeleGroup (𝓞 K) K) ∈
      (FiniteAdeleRing.toClassGroup (𝓞 K) K).ker := by
    rw [FiniteAdeleRing.ker_toClassGroup]
    exact Subgroup.mem_sup_left hy.2
  rw [MonoidHom.mem_ker.mp hy_ker, mul_one]

/-- The class-group cells `(classGroupNormOneRep K c * ·) '' baseNormOneCell K` are pairwise
disjoint. -/
theorem pairwise_disjoint_classGroup_cells :
    Pairwise (Function.onFun Disjoint fun c : ClassGroup (𝓞 K) ↦
      (classGroupNormOneRep K c * ·) '' baseNormOneCell K) := by
  intro c₁ c₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((toClassGroup_of_mem_classGroup_cell hx₁).symm.trans
    (toClassGroup_of_mem_classGroup_cell hx₂))

/-- **Strict fundamental domain property of `normOneIdeleFundamentalDomain K`**: every norm-one
idele `x : normOneIdeleGroup K` has a unique `γ : (principalNormOneSubgroup K).op` such that
`γ • x ∈ normOneIdeleFundamentalDomain K`. -/
theorem existsUnique_principalNormOne_smul_mem (x : normOneIdeleGroup K) :
    ∃! γ : (principalNormOneSubgroup K).op, γ • x ∈ normOneIdeleFundamentalDomain K := by
  let c : ClassGroup (𝓞 K) :=
    FiniteAdeleRing.toClassGroup (𝓞 K) K
      (IdeleGroup.toFiniteIdele (𝓞 K) K (x : IdeleGroup (𝓞 K) K))
  have hquot_ker :
      IdeleGroup.toFiniteIdele (𝓞 K) K
          (((classGroupNormOneRep K c)⁻¹ * x : normOneIdeleGroup K) : IdeleGroup (𝓞 K) K) ∈
        (FiniteAdeleRing.toClassGroup (𝓞 K) K).ker := by
    rw [MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_mul, map_inv,
      toClassGroup_classGroupNormOneRep]
    exact inv_mul_cancel c
  rw [FiniteAdeleRing.ker_toClassGroup, Subgroup.mem_sup] at hquot_ker
  rcases hquot_ker with ⟨f_int, hf_int, _, ⟨a, rfl⟩, hfa⟩
  let y₀ : normOneIdeleGroup K :=
    (classGroupNormOneRep K c)⁻¹ * x *
      ⟨IdeleGroup.unitEmbedding (𝓞 K) K a⁻¹,
        mem_normOneIdeleGroup_iff.mpr (ideleNorm_unitEmbedding a⁻¹)⟩
  have hy₀_fin :
      IdeleGroup.toFiniteIdele (𝓞 K) K (y₀ : IdeleGroup (𝓞 K) K) ∈
        FiniteAdeleRing.integralUnits (𝓞 K) K := by
    have hval : IdeleGroup.toFiniteIdele (𝓞 K) K (y₀ : IdeleGroup (𝓞 K) K) = f_int := by
      dsimp only [y₀]
      rw [Subgroup.coe_mul, map_mul, ← hfa, IdeleGroup.toFiniteIdele_unitEmbedding, map_inv,
        mul_inv_cancel_right]
    rw [hval]
    exact hf_int
  let z₀ : mixedSpace K :=
    ((infiniteIdelesEquivMixedUnits K (toInfiniteIdeleHom K (y₀ : IdeleGroup (𝓞 K) K)) :
      (mixedSpace K)ˣ) : mixedSpace K)
  have hz₀_ne : mixedEmbedding.norm z₀ ≠ 0 :=
    TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp (Units.isUnit _)
  obtain ⟨u, hu_dom, _⟩ := existsUnique_unit_smul_mem_unitMixedDomain hz₀_ne
  let g₀ : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u * a⁻¹
  have hg₀_mem :
      MulOpposite.op (⟨IdeleGroup.unitEmbedding (𝓞 K) K g₀,
        mem_normOneIdeleGroup_iff.mpr (ideleNorm_unitEmbedding g₀)⟩ : normOneIdeleGroup K) ∈
      (principalNormOneSubgroup K).op := by
    change (⟨IdeleGroup.unitEmbedding (𝓞 K) K g₀, _⟩ : normOneIdeleGroup K) ∈
      principalNormOneSubgroup K
    exact mem_principalNormOneSubgroup_iff.mpr ⟨g₀, rfl⟩
  let γ₀ : (principalNormOneSubgroup K).op :=
    ⟨MulOpposite.op ⟨IdeleGroup.unitEmbedding (𝓞 K) K g₀,
        mem_normOneIdeleGroup_iff.mpr (ideleNorm_unitEmbedding g₀)⟩,
      hg₀_mem⟩
  have hγ₀_cell : γ₀ • x ∈ (classGroupNormOneRep K c * ·) '' baseNormOneCell K := by
    let y : normOneIdeleGroup K :=
      ⟨IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u),
        mem_normOneIdeleGroup_iff.mpr (ideleNorm_unitEmbedding _)⟩ * y₀
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · change ((infiniteIdelesEquivMixedUnits K
          (toInfiniteIdeleHom K
            (IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) *
              (y₀ : IdeleGroup (𝓞 K) K))) : (mixedSpace K)ˣ) : mixedSpace K) ∈ unitMixedDomain K
      rw [coe_mixed_toInfiniteIdeleHom_unitEmbedding]
      exact hu_dom
    · change IdeleGroup.toFiniteIdele (𝓞 K) K
          (IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) *
            (y₀ : IdeleGroup (𝓞 K) K)) ∈ FiniteAdeleRing.integralUnits (𝓞 K) K
      rw [map_mul]
      exact Subgroup.mul_mem _
        (unitEmbedding_toFiniteIdele_mem_integralUnits_iff.mpr ⟨u, rfl⟩) hy₀_fin
    · apply Subtype.ext
      change (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K) *
          (IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) *
            ((classGroupNormOneRep K c : IdeleGroup (𝓞 K) K)⁻¹ * (x : IdeleGroup (𝓞 K) K) *
              IdeleGroup.unitEmbedding (𝓞 K) K a⁻¹)) =
        (x : IdeleGroup (𝓞 K) K) * IdeleGroup.unitEmbedding (𝓞 K) K g₀
      rw [mul_left_comm (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K),
        ← mul_assoc (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K),
        ← mul_assoc (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K), mul_inv_cancel, one_mul]
      simp only [g₀, map_mul]
      ac_rfl
  refine ⟨γ₀, Set.mem_iUnion.mpr ⟨c, hγ₀_cell⟩, ?_⟩
  intro γ hγ
  rcases Set.mem_iUnion.mp hγ with ⟨c', y', hy'_cell, hy'_eq⟩
  have hγ_princ : (γ.1.unop : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
    mem_principalNormOneSubgroup_iff.mp γ.2
  rcases hγ_princ with ⟨k, hk⟩
  have hc'_eq : c' = c := by
    have h1 := toClassGroup_of_mem_classGroup_cell (c := c') ⟨y', hy'_cell, hy'_eq⟩
    have h2 : FiniteAdeleRing.toClassGroup (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K ((γ • x : normOneIdeleGroup K) : IdeleGroup (𝓞 K) K)) =
        c := by
      have hval : ((γ • x : normOneIdeleGroup K) : IdeleGroup (𝓞 K) K) =
          (x : IdeleGroup (𝓞 K) K) * IdeleGroup.unitEmbedding (𝓞 K) K k := by
        change (x : IdeleGroup (𝓞 K) K) * (γ.1.unop : IdeleGroup (𝓞 K) K) = _
        rw [hk]
      rw [hval, map_mul, map_mul, IdeleGroup.toFiniteIdele_unitEmbedding]
      have hk_ker : FiniteAdeleRing.unitEmbedding (𝓞 K) K k ∈
          (FiniteAdeleRing.toClassGroup (𝓞 K) K).ker := by
        rw [FiniteAdeleRing.ker_toClassGroup]
        exact Subgroup.mem_sup_right ⟨k, rfl⟩
      rw [MonoidHom.mem_ker.mp hk_ker, mul_one]
    exact h1.symm.trans h2
  subst hc'_eq
  rcases hγ₀_cell with ⟨y₁, hy₁_cell, hy₁_eq⟩
  have hy'_mul : (y' : IdeleGroup (𝓞 K) K) =
      IdeleGroup.unitEmbedding (𝓞 K) K (k * g₀⁻¹) * (y₁ : IdeleGroup (𝓞 K) K) := by
    have h1 : (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K) * (y' : IdeleGroup (𝓞 K) K) =
        (x : IdeleGroup (𝓞 K) K) * IdeleGroup.unitEmbedding (𝓞 K) K k := by
      have h1' := congrArg (Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) hy'_eq
      change (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K) * (y' : IdeleGroup (𝓞 K) K) =
        (x : IdeleGroup (𝓞 K) K) * (γ.1.unop : IdeleGroup (𝓞 K) K) at h1'
      rw [← hk] at h1'
      exact h1'
    have h2 : (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K) * (y₁ : IdeleGroup (𝓞 K) K) =
        (x : IdeleGroup (𝓞 K) K) * IdeleGroup.unitEmbedding (𝓞 K) K g₀ := by
      have h2' := congrArg (Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) hy₁_eq
      exact h2'
    have h3 : (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K) * (y' : IdeleGroup (𝓞 K) K) =
        (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K) *
          (IdeleGroup.unitEmbedding (𝓞 K) K (k * g₀⁻¹) * (y₁ : IdeleGroup (𝓞 K) K)) := by
      rw [h1, mul_left_comm (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K), h2, map_mul, map_inv,
        mul_assoc, mul_left_comm (IdeleGroup.unitEmbedding (𝓞 K) K g₀)⁻¹, inv_mul_cancel,
        mul_one, mul_comm]
    exact mul_left_cancel h3
  have hkg_int : IdeleGroup.toFiniteIdele (𝓞 K) K
      (IdeleGroup.unitEmbedding (𝓞 K) K (k * g₀⁻¹)) ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
    have hfin_eq : IdeleGroup.toFiniteIdele (𝓞 K) K
          (IdeleGroup.unitEmbedding (𝓞 K) K (k * g₀⁻¹)) =
        IdeleGroup.toFiniteIdele (𝓞 K) K (y' : IdeleGroup (𝓞 K) K) *
          (IdeleGroup.toFiniteIdele (𝓞 K) K (y₁ : IdeleGroup (𝓞 K) K))⁻¹ := by
      rw [hy'_mul, map_mul (IdeleGroup.toFiniteIdele (𝓞 K) K), mul_inv_cancel_right]
    rw [hfin_eq]
    exact Subgroup.mul_mem _ hy'_cell.2 (Subgroup.inv_mem _ hy₁_cell.2)
  obtain ⟨v, hv⟩ := unitEmbedding_toFiniteIdele_mem_integralUnits_iff.mp hkg_int
  have hv_dom : v • ((infiniteIdelesEquivMixedUnits K
      (toInfiniteIdeleHom K (y₁ : IdeleGroup (𝓞 K) K)) : (mixedSpace K)ˣ) : mixedSpace K) ∈
      unitMixedDomain K := by
    rw [← coe_mixed_toInfiniteIdeleHom_unitEmbedding, hv, ← hy'_mul]
    exact hy'_cell.1
  have hy₁_ne : mixedEmbedding.norm
      ((infiniteIdelesEquivMixedUnits K
        (toInfiniteIdeleHom K (y₁ : IdeleGroup (𝓞 K) K)) : (mixedSpace K)ˣ) : mixedSpace K) ≠
      0 := (norm_pos_of_mem_unitMixedDomain hy₁_cell.1).ne'
  obtain ⟨w, _, hw_uniq⟩ := existsUnique_unit_smul_mem_unitMixedDomain hy₁_ne
  have hv_eq_one : v = 1 :=
    (hw_uniq v hv_dom).trans (hw_uniq 1 (by simpa using hy₁_cell.1)).symm
  have hkg_eq_one : k * g₀⁻¹ = 1 := by
    rw [← hv, hv_eq_one, map_one]
  have hk_eq_g₀ : k = g₀ := eq_of_mul_inv_eq_one hkg_eq_one
  apply Subtype.ext
  apply MulOpposite.unop_injective
  apply Subtype.ext
  change (γ.1.unop : IdeleGroup (𝓞 K) K) = IdeleGroup.unitEmbedding (𝓞 K) K g₀
  rw [← hk, hk_eq_g₀]

/-- **`normOneIdeleFundamentalDomain K` is a fundamental domain for `Kˣ` in `𝕀_K¹`** with respect
to every Borel measure `μ₁` on `normOneIdeleGroup K`. -/
theorem isFundamentalDomain_normOneIdeleFundamentalDomain [MeasurableSpace (normOneIdeleGroup K)]
    [BorelSpace (normOneIdeleGroup K)] (μ₁ : Measure (normOneIdeleGroup K)) :
    IsFundamentalDomain (principalNormOneSubgroup K).op (normOneIdeleFundamentalDomain K) μ₁ := by
  refine ⟨measurableSet_normOneIdeleFundamentalDomain.nullMeasurableSet, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x ↦
      (existsUnique_principalNormOne_smul_mem x).exists
  · intro γ₁ γ₂ hne
    have hdisj : Disjoint (γ₁ • normOneIdeleFundamentalDomain K)
        (γ₂ • normOneIdeleFundamentalDomain K) := by
      rw [Set.disjoint_left]
      rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
      dsimp only at hxy
      obtain ⟨γ, _, huniq⟩ := existsUnique_principalNormOne_smul_mem (γ₁ • y₁)
      have h1 : γ₁⁻¹ = γ := huniq γ₁⁻¹ (by simpa [inv_smul_smul] using hy₁)
      have h2 : γ₂⁻¹ = γ := huniq γ₂⁻¹ (by
        change γ₂⁻¹ • (γ₁ • y₁) ∈ normOneIdeleFundamentalDomain K
        rw [← hxy, inv_smul_smul]
        exact hy₂)
      exact hne (inv_injective (h1.trans h2.symm))
    change μ₁ (γ₁ • normOneIdeleFundamentalDomain K ∩ γ₂ • normOneIdeleFundamentalDomain K) = 0
    rw [hdisj.inter_eq, measure_empty]

end NumberField.IdeleClassHaar
