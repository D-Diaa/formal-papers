/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ArtinConductor
public import PaperLib.NumberTheory.LocalField.ArtinConductor
public import PaperLib.NumberTheory.Ramification.LowerRamification

import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.NumberTheory.LocalField.Different.Hilbert
import TauCeti.NumberTheory.LocalField.Discriminant.Tower
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.LocalField.TamelyRamified.Basic
import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Ramification
import TauCeti.RepresentationTheory.Augmentation.Basic
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.LocalField
import TauCeti.RingTheory.LocalRing.RamificationGroup

/-!
# Higher Ramification, Swan Conductors, and the Deligne–Milnor Formula

Higher-ramification bridges, upper-numbering integral formulas for the Swan and Artin conductors,
total dimension `dimtot(V) = dim V + sw(V)`, regular and tower-induced Swan formulas, the trait
vanishing-cycle sequence `0 → k_triv → k[Gal(L/K)] → R⁰Φ → 0`, the Deligne–Milnor identity, and
explicit wild/tame/Artin–Schreier witnesses under standard Lean axioms.

## Main declarations

- `AlgebraicGeometry.MilnorSwanCharacteristic.isRamificationFiltration_localLower`,
  `herbrand_piecewiseLinear_jump_spec`, `hasseArf_abelian_herbrand_lowerJump_int`,
  `upperSwanIntegrandLocal`, `setIntegral_upperSwanIntegrandLocal_eq_swanConductor`
- `AlgebraicGeometry.MilnorSwanCharacteristic.totalDimension`, `totalDimensionRat`,
  `artinSwanConductor_exactAdditivity_nonneg`, `swanConductor_leftRegular`,
  `swanConductor_indFDRep_tower`, `swanConductor_indFDRep_intermediateField`
- `AlgebraicGeometry.MilnorSwanCharacteristic.totalDimensionEulerChar`, `traitVanishingQuotient`,
  `totalDimension_rankPlusSwan_deligneMilnor`, `dyadicSqrtNegOne_traitVanishing_witness`,
  `triadicSqrtThree_traitVanishing_witness`, `exists_artinSchreier_localField_witness`
-/

public section
noncomputable section

open CategoryTheory IntermediateField MeasureTheory Polynomial ValuativeRel
open LocalFieldsRamification TauCeti TauCeti.LocalFieldsRamification
open scoped WithZero

namespace AlgebraicGeometry.MilnorSwanCharacteristic

/-! ### 1. Ramification filtrations, Herbrand, Hasse–Arf, and upper-numbering Swan integral -/

section FiltrationHerbrand

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- The lower ramification groups form a `Representation.IsRamificationFiltration`. -/
theorem isRamificationFiltration_localLower :
    Representation.IsRamificationFiltration (fun i : ℕ ↦ lowerRamificationGroup K L i) :=
  Representation.isRamificationFiltration_iff.mpr <|
    let ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
    ⟨fun _ _ hij ↦ lowerRamificationGroup_antitone K L (Nat.cast_le.mpr hij), N, hN N le_rfl⟩

/-- Agreement of `lowerRamificationGroup K L i` with `Algebra.lowerRamificationGroup`. -/
theorem lowerRamificationGroup_natCast_eq_algebra
    [IsFractionRing 𝒪[K] K] [IsIntegralClosure 𝒪[L] 𝒪[K] L] (i : ℕ) :
    lowerRamificationGroup K L i = Algebra.lowerRamificationGroup 𝒪[K] K L 𝒪[L] i := by
  ext σ; rw [mem_lowerRamificationGroup_iff, Algebra.mem_lowerRamificationGroup_iff,
    show ((i : ℤ) + 1).toNat = i + 1 by omega]
  exact forall_congr' fun x ↦ by rw [show galRestrict 𝒪[K] K L 𝒪[L] σ x = σ • x from
    Subtype.ext (algebraMap_galRestrict_apply (A := 𝒪[K]) (K := K) (L := L) (B := 𝒪[L]) σ x)]

/-- **Hasse–Arf lower-jump image integrality** for abelian `L/K`. -/
theorem hasseArf_abelian_herbrand_lowerJump_int [IsAbelianGalois K L]
    {u : RamificationIndexDomain} (hu : LowerJump K L u) : ∃ z : ℤ, (herbrand K L u : ℝ) = z :=
  TauCeti.LocalFieldsRamification.hasseArf K L ((upperJump_herbrand_iff K L u).mpr hu)

section GaloisHerbrand
variable [IsGalois K L]

/-- **Herbrand piecewise-linear and jump specification** for `Gal(L/K)`. -/
theorem herbrand_piecewiseLinear_jump_spec :
    StrictMono (herbrand K L) ∧ StrictMono (inverseHerbrand K L) ∧
      (∀ u : RamificationIndexDomain,
        upperRamificationGroup K L (herbrand K L u) = lowerRamificationGroupReal K L u) ∧
      (∀ u : RamificationIndexDomain, UpperJump K L (herbrand K L u) ↔ LowerJump K L u) ∧
      (∀ (m : ℕ) {u : RamificationIndexDomain}, (m : ℝ) ≤ u → (u : ℝ) ≤ m + 1 →
        (herbrand K L u : ℝ) = (∑ i ∈ Finset.Icc 1 m,
          (Nat.card (lowerRamificationGroup K L i) : ℝ) + (u - m) * Nat.card
            (lowerRamificationGroup K L (m + 1 : ℕ))) / Nat.card (lowerRamificationGroup K L 0)) :=
  ⟨herbrand_strictMono K L, inverseHerbrand_strictMono K L, upperRamificationGroup_herbrand K L,
    upperJump_herbrand_iff K L, fun m _ h1 h2 ↦ coe_herbrand_of_mem_Icc K L m h1 h2⟩

/-- On `[m, m + 1]`, the Herbrand increment equals `(v - u) * (#G_{m+1} / #G_0)`. -/
theorem herbrand_sub_eq_slope_mul_on_unitInterval (m : ℕ) {u v : RamificationIndexDomain}
    (hu1 : (m : ℝ) ≤ u) (hu2 : (u : ℝ) ≤ m + 1) (hv1 : (m : ℝ) ≤ v) (hv2 : (v : ℝ) ≤ m + 1) :
    (herbrand K L v : ℝ) - (herbrand K L u : ℝ) = ((v : ℝ) - u) * ((Nat.card
      (lowerRamificationGroup K L (m + 1 : ℕ)) : ℝ) / Nat.card (lowerRamificationGroup K L 0)) := by
  rw [coe_herbrand_of_mem_Icc K L m hv1 hv2, coe_herbrand_of_mem_Icc K L m hu1 hu2]; ring

/-- Unit-step Herbrand increment: `φ(m + 1) - φ(m) = #G_{m+1} / #G_0`. -/
theorem herbrand_succ_sub_herbrand (m : ℕ) :
    (herbrand K L ⟨((m + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (m + 1)⟩ : ℝ) -
      (herbrand K L ⟨(m : ℝ), Nat.cast_mem_ramificationIndexDomain m⟩ : ℝ) =
      (Nat.card (lowerRamificationGroup K L (m + 1 : ℕ)) : ℝ) /
        Nat.card (lowerRamificationGroup K L 0) := by
  simpa using herbrand_sub_eq_slope_mul_on_unitInterval K L m
    (u := ⟨(m : ℝ), Nat.cast_mem_ramificationIndexDomain m⟩)
    (v := ⟨((m + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (m + 1)⟩)
    le_rfl (by linarith) (by push_cast; linarith) (by push_cast; linarith)

/-- Nonnegativity of `herbrand` at any natural number `m`. -/
theorem herbrand_natCast_nonneg (m : ℕ) :
    (0 : ℝ) ≤ (herbrand K L ⟨(m : ℝ), Nat.cast_mem_ramificationIndexDomain m⟩ : ℝ) := by
  have h0 : (herbrand K L ⟨((0 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain 0⟩ : ℝ) = 0 :=
    by rw [herbrand_of_coe_le_zero K L (by simp)]; simp
  simpa [h0] using Subtype.coe_le_coe.mpr <| (herbrand_strictMono K L).monotone <|
    (Subtype.mk_le_mk (hx := Nat.cast_mem_ramificationIndexDomain 0)
      (hy := Nat.cast_mem_ramificationIndexDomain m)).mpr (by exact_mod_cast Nat.zero_le m)

/-- For `u` in `(φ(m), φ(m + 1)]`, `G^u = G_{m + 1}`. -/
theorem upperRamificationGroup_eq_lowerRamificationGroup_succ_of_mem_Ioc (m : ℕ) {u : ℝ}
    (hu1 : (herbrand K L ⟨(m : ℝ), Nat.cast_mem_ramificationIndexDomain m⟩ : ℝ) < u)
    (hu2 : u ≤ (herbrand K L ⟨((m + 1 : ℕ) : ℝ),
      Nat.cast_mem_ramificationIndexDomain (m + 1)⟩ : ℝ)) :
    have hu : (-1 : ℝ) ≤ u := le_trans (by norm_num) ((herbrand_natCast_nonneg K L m).trans hu1.le)
    upperRamificationGroup K L ⟨u, hu⟩ = lowerRamificationGroup K L (m + 1 : ℕ) := by
  intro hu
  have hψ1 : (m : ℝ) < (inverseHerbrand K L ⟨u, hu⟩ : ℝ) := Subtype.coe_lt_coe.mpr <| by
    simpa [inverseHerbrand_herbrand] using (inverseHerbrand_strictMono K L)
      (show herbrand K L ⟨(m : ℝ), Nat.cast_mem_ramificationIndexDomain m⟩ < ⟨u, hu⟩ from hu1)
  have hψ2 : (inverseHerbrand K L ⟨u, hu⟩ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    simpa [inverseHerbrand_herbrand] using Subtype.coe_le_coe.mpr
      ((inverseHerbrand_strictMono K L).monotone (show ⟨u, hu⟩ ≤ herbrand K L
        ⟨((m + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (m + 1)⟩ from hu2))
  have hceil : ⌈(inverseHerbrand K L ⟨u, hu⟩ : ℝ)⌉ = ((m + 1 : ℕ) : ℤ) :=
    Int.ceil_eq_iff.mpr ⟨by push_cast at hψ1 ⊢; linarith, by push_cast at hψ2 ⊢; linarith⟩
  rw [upperRamificationGroup_def, lowerRamificationGroupReal_def, hceil]

/-- Beyond `φ(N)` when `G_{N+1} = ⊥`, `G^u = ⊥`. -/
theorem upperRamificationGroup_eq_bot_of_herbrand_lt {N : ℕ}
    (hN : lowerRamificationGroup K L (N + 1 : ℕ) = ⊥) {u : ℝ}
    (huN : (herbrand K L ⟨(N : ℝ), Nat.cast_mem_ramificationIndexDomain N⟩ : ℝ) < u) :
    have hu : (-1 : ℝ) ≤ u := le_trans (by norm_num) ((herbrand_natCast_nonneg K L N).trans huN.le)
    upperRamificationGroup K L ⟨u, hu⟩ = ⊥ := by
  intro hu
  have hψ : (N : ℝ) < (inverseHerbrand K L ⟨u, hu⟩ : ℝ) := Subtype.coe_lt_coe.mpr <| by
    simpa [inverseHerbrand_herbrand] using (inverseHerbrand_strictMono K L)
      (show herbrand K L ⟨(N : ℝ), Nat.cast_mem_ramificationIndexDomain N⟩ < ⟨u, hu⟩ from huN)
  rw [upperRamificationGroup_def, lowerRamificationGroupReal_def]
  exact eq_bot_iff.mpr
    ((lowerRamificationGroup_antitone K L (Int.lt_ceil.mpr (by exact_mod_cast hψ))).trans hN.le)

/-- The upper-numbering Swan integrand `u ↦ dim V - dim V^{G^u}` for `u ≥ -1` (else `0`). -/
def upperSwanIntegrandLocal {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) (u : ℝ) : ℝ :=
  if hu : (-1 : ℝ) ≤ u then (Module.finrank k V : ℝ) - (Module.finrank k
    (Representation.invariants (Subgroup.resFDRep (upperRamificationGroup K L ⟨u, hu⟩) V).ρ) : ℝ)
  else 0

/-- Definitional expansion of `upperSwanIntegrandLocal`. -/
theorem upperSwanIntegrandLocal_def {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) (u : ℝ) :
    upperSwanIntegrandLocal K L V u = if hu : (-1 : ℝ) ≤ u then (Module.finrank k V : ℝ) -
      (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (upperRamificationGroup K L ⟨u, hu⟩) V).ρ) : ℝ) else 0 := (rfl)

/-- Evaluation of `upperSwanIntegrandLocal` at `u ≥ -1`. -/
@[simp, grind =] theorem upperSwanIntegrandLocal_of_neg_one_le {k : Type*} [Field k]
    (V : FDRep k (L ≃ₐ[K] L)) {u : ℝ} (hu : (-1 : ℝ) ≤ u) :
    upperSwanIntegrandLocal K L V u = (Module.finrank k V : ℝ) - (Module.finrank k
      (Representation.invariants (Subgroup.resFDRep (upperRamificationGroup K L ⟨u, hu⟩) V).ρ) :
      ℝ) := by rw [upperSwanIntegrandLocal_def, dite_eq_left hu]

/-- `upperSwanIntegrandLocal` vanishes below `-1`. -/
@[simp, grind =] theorem upperSwanIntegrandLocal_of_lt_neg_one {k : Type*} [Field k]
    (V : FDRep k (L ≃ₐ[K] L)) {u : ℝ} (hu : u < -1) : upperSwanIntegrandLocal K L V u = 0 :=
  by rw [upperSwanIntegrandLocal_def, dite_eq_right (not_le.mpr hu)]

/-- On `(φ(m), φ(m + 1)]`, `upperSwanIntegrandLocal` equals `dim V - dim V^{G_{m+1}}`. -/
theorem upperSwanIntegrandLocal_eq_of_mem_Ioc_herbrand {k : Type*} [Field k]
    (V : FDRep k (L ≃ₐ[K] L)) (m : ℕ) {u : ℝ}
    (hu1 : (herbrand K L ⟨(m : ℝ), Nat.cast_mem_ramificationIndexDomain m⟩ : ℝ) < u)
    (hu2 : u ≤ (herbrand K L ⟨((m + 1 : ℕ) : ℝ),
      Nat.cast_mem_ramificationIndexDomain (m + 1)⟩ : ℝ)) :
    upperSwanIntegrandLocal K L V u = (Module.finrank k V : ℝ) - (Module.finrank k
      (Representation.invariants (Subgroup.resFDRep
        (lowerRamificationGroup K L (m + 1 : ℕ)) V).ρ) : ℝ) := by
  rw [upperSwanIntegrandLocal_of_neg_one_le K L V
    (le_trans (by norm_num) ((herbrand_natCast_nonneg K L m).trans hu1.le))]
  congr 2; exact congrArg (fun H ↦ Module.finrank k (Representation.invariants
    (Subgroup.resFDRep H V).ρ))
    (upperRamificationGroup_eq_lowerRamificationGroup_succ_of_mem_Ioc K L m hu1 hu2)

/-- Beyond `φ(N)` when `G_{N+1} = ⊥`, `upperSwanIntegrandLocal` vanishes identically. -/
theorem upperSwanIntegrandLocal_eq_zero_of_herbrand_lt {k : Type*} [Field k]
    (V : FDRep k (L ≃ₐ[K] L)) {N : ℕ} (hN : lowerRamificationGroup K L (N + 1 : ℕ) = ⊥)
    {u : ℝ} (huN : (herbrand K L ⟨(N : ℝ), Nat.cast_mem_ramificationIndexDomain N⟩ : ℝ) < u) :
    upperSwanIntegrandLocal K L V u = 0 := by
  have hu : (-1 : ℝ) ≤ u := le_trans (by norm_num) ((herbrand_natCast_nonneg K L N).trans huN.le)
  have htop : Representation.invariants
      (Subgroup.resFDRep (upperRamificationGroup K L ⟨u, hu⟩) V).ρ = ⊤ :=
    (invariants_res_eq_top_iff V _).mpr fun σ hσ ↦ by
      rw [upperRamificationGroup_eq_bot_of_herbrand_lt K L hN huN, Subgroup.mem_bot] at hσ
      subst hσ; exact map_one V.ρ
  rw [upperSwanIntegrandLocal_of_neg_one_le K L V hu, htop, finrank_top]; exact sub_self _

private lemma upperSwanIntegrandLocal_pieces {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) :
    ∃ a : ℝ, 0 ≤ a ∧ IntegrableOn (upperSwanIntegrandLocal K L V) (Set.Ioc 0 a) ∧
      IntegrableOn (upperSwanIntegrandLocal K L V) (Set.Ioi a) ∧
      ∫ u in Set.Ioc 0 a, upperSwanIntegrandLocal K L V u = (swanConductorRat K L V : ℝ) ∧
      ∫ u in Set.Ioi a, upperSwanIntegrandLocal K L V u = 0 := by
  let φ : ℕ → ℝ := fun m ↦ (herbrand K L ⟨(m : ℝ), Nat.cast_mem_ramificationIndexDomain m⟩ : ℝ)
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [herbrand_of_coe_le_zero K L (by simp)]; simp
  have hstep : ∀ m : ℕ, IntervalIntegrable (upperSwanIntegrandLocal K L V) volume (φ m)
      (φ (m + 1)) ∧ ∫ u in (φ m)..(φ (m + 1)), upperSwanIntegrandLocal K L V u =
        ((Nat.card (lowerRamificationGroup K L (m + 1 : ℕ)) : ℝ) /
          Nat.card (lowerRamificationGroup K L 0)) * ((Module.finrank k V : ℝ) - (Module.finrank k
            (Representation.invariants (Subgroup.resFDRep
              (lowerRamificationGroup K L (m + 1 : ℕ)) V).ρ) : ℝ)) := fun m ↦ by
    have hm_le : φ m ≤ φ (m + 1) := Subtype.coe_le_coe.mpr ((herbrand_strictMono K L).monotone
      (Subtype.mk_le_mk.mpr (by exact_mod_cast Nat.le_succ m)))
    have hEqOn : Set.EqOn (fun _ ↦ (Module.finrank k V : ℝ) - (Module.finrank k
        (Representation.invariants (Subgroup.resFDRep
          (lowerRamificationGroup K L (m + 1 : ℕ)) V).ρ) : ℝ))
        (upperSwanIntegrandLocal K L V) (Set.Ioc (φ m) (φ (m + 1))) :=
      fun u hu ↦ (upperSwanIntegrandLocal_eq_of_mem_Ioc_herbrand K L V m hu.1 hu.2).symm
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hm_le).mpr ((integrableOn_const
      (hs := measure_Ioc_lt_top.ne)).congr_fun hEqOn measurableSet_Ioc), ?_⟩
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦
        (hEqOn (by rwa [Set.uIoc_of_le hm_le] at hu)).symm),
      intervalIntegral.integral_const, smul_eq_mul, herbrand_succ_sub_herbrand]
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hN1 : lowerRamificationGroup K L (N + 1 : ℕ) = ⊥ := hN (N + 1) (Nat.le_succ N)
  have h0N : 0 ≤ φ N := by simpa [hφ0] using herbrand_natCast_nonneg K L N
  refine ⟨φ N, h0N, (intervalIntegrable_iff_integrableOn_Ioc_of_le h0N).mp (hφ0 ▸
      Nat.rec IntervalIntegrable.refl (fun j ih ↦ ih.trans (hstep j).1) N),
    (integrableOn_zero (μ := volume) (s := Set.Ioi (φ N))).congr_fun
      (fun u hu ↦ (upperSwanIntegrandLocal_eq_zero_of_herbrand_lt K L V hN1 hu).symm)
      measurableSet_Ioi, ?_, by rw [setIntegral_congr_fun measurableSet_Ioi
        (fun u hu ↦ upperSwanIntegrandLocal_eq_zero_of_herbrand_lt K L V hN1 hu), integral_zero]⟩
  rw [← intervalIntegral.integral_of_le h0N, ← hφ0,
    ← intervalIntegral.sum_integral_adjacent_intervals (fun m _ ↦ (hstep m).1),
    Finset.sum_congr rfl fun m _ ↦ (hstep m).2, swanConductorRat_eq_sum_range K L V hN1]
  push_cast; rfl

/-- The upper-numbering Swan integrand is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_upperSwanIntegrandLocal_Ioi {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) :
    IntegrableOn (upperSwanIntegrandLocal K L V) (Set.Ioi (0 : ℝ)) :=
  let ⟨_, ha, h1, h2, _, _⟩ := upperSwanIntegrandLocal_pieces K L V
  (Set.Ioc_union_Ioi_eq_Ioi ha) ▸ h1.union h2

/-- **Upper-numbering integral formula for `swanConductorRat`** over `(0, ∞)`. -/
theorem setIntegral_upperSwanIntegrandLocal_eq_swanConductorRat {k : Type*} [Field k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    ∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrandLocal K L V u = (swanConductorRat K L V : ℝ) := by
  obtain ⟨a, ha, h1, h2, hIoc, hIoi⟩ := upperSwanIntegrandLocal_pieces K L V
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2, hIoc, hIoi, add_zero]

/-- **Upper-numbering integral formula for `swanConductor`** over `(0, ∞)`. -/
theorem setIntegral_upperSwanIntegrandLocal_eq_swanConductor {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    ∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrandLocal K L V u = (swanConductor K L V : ℝ) := by
  rw [setIntegral_upperSwanIntegrandLocal_eq_swanConductorRat K L V, ← natCast_swanConductor_rat,
    Rat.cast_natCast]

/-- **Upper-numbering integral formula for `artinConductor`** over `(-1, ∞)`. -/
theorem setIntegral_Ioi_neg_one_upperSwanIntegrandLocal_eq_artinConductor {k : Type*} [Field k]
    [CharZero k] (V : FDRep k (L ≃ₐ[K] L)) :
    ∫ u in Set.Ioi (-1 : ℝ), upperSwanIntegrandLocal K L V u = (artinConductor K L V : ℝ) := by
  have hEqOn : Set.EqOn (upperSwanIntegrandLocal K L V) (fun _ ↦ (Module.finrank k V : ℝ) -
      (Module.finrank k (Representation.invariants (Subgroup.resFDRep
        (lowerRamificationGroup K L 0) V).ρ) : ℝ)) (Set.Ioc (-1 : ℝ) 0) := fun u hu ↦ by
    have hceil : ⌈u⌉ = (0 : ℤ) :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [hu.1], by push_cast; linarith [hu.2]⟩
    rw [upperSwanIntegrandLocal_of_neg_one_le K L V hu.1.le,
      upperRamificationGroup_of_coe_le_zero K L hu.2, lowerRamificationGroupReal_def, hceil]
  have hIoc : ∫ u in Set.Ioc (-1 : ℝ) 0, upperSwanIntegrandLocal K L V u =
      (Module.finrank k V : ℝ) - (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) : ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hEqOn,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hle : Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) ≤ Module.finrank k V :=
    Submodule.finrank_le _
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (-1 : ℝ) ≤ 0),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun u hu ↦ (hEqOn hu).symm) measurableSet_Ioc)
      (integrableOn_upperSwanIntegrandLocal_Ioi K L V), hIoc,
    setIntegral_upperSwanIntegrandLocal_eq_swanConductor, artinConductor_eq_swanConductor_add,
    Nat.cast_add, Nat.cast_sub hle]; ring

end GaloisHerbrand
end FiltrationHerbrand

/-! ### 2. Total dimension, Swan formulas for regular/induced reps, and exact additivity -/

section TotalDimensionRational

/-- Rational **total dimension** `dimtot_ℚ(G_•, ρ) = dim_E V + sw_ℚ(G_•, ρ)`. -/
def totalDimensionRat {E G V : Type*} [Field E] [Group G] [Finite G]
    [AddCommGroup V] [Module E V] (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) : ℚ :=
  (Module.finrank E V : ℚ) + Representation.swanConductorRat G_fil ρ

/-- Definitional formula for `totalDimensionRat`. -/
theorem totalDimensionRat_def {E G V : Type*} [Field E] [Group G] [Finite G] [AddCommGroup V]
    [Module E V] (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) :
    totalDimensionRat G_fil ρ =
      (Module.finrank E V : ℚ) + Representation.swanConductorRat G_fil ρ := (rfl)

/-- Nonnegativity of `totalDimensionRat`. -/
theorem totalDimensionRat_nonneg {E G V : Type*} [Field E] [Group G] [Finite G] [AddCommGroup V]
    [Module E V] (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) :
    0 ≤ totalDimensionRat G_fil ρ :=
  add_nonneg (Nat.cast_nonneg _) (Representation.swanConductorRat_nonneg G_fil ρ)

/-- `Module.finrank E V ≤ totalDimensionRat G_fil ρ`. -/
theorem finrank_le_totalDimensionRat {E G V : Type*} [Field E] [Group G] [Finite G] [AddCommGroup V]
    [Module E V] (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) :
    (Module.finrank E V : ℚ) ≤ totalDimensionRat G_fil ρ :=
  le_add_of_nonneg_right (Representation.swanConductorRat_nonneg G_fil ρ)

/-- Decomposition `dimtot_ℚ(G_•, ρ) = dim V^{G₀} + f_ℚ(G_•, ρ)` for a ramification filtration. -/
theorem totalDimensionRat_eq_finrank_invariants_add_artinConductorRat
    {E G V : Type*} [Field E] [Group G] [Finite G] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {G_fil : ℕ → Subgroup G}
    (hG : Representation.IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    totalDimensionRat G_fil ρ =
      (Module.finrank E (Representation.invariants (ρ.comp (G_fil 0).subtype)) : ℚ) +
        Representation.artinConductorRat G_fil ρ := by
  rw [totalDimensionRat_def, Representation.artinConductorRat_eq_tameDefect_add_swanConductorRat hG,
    Representation.tameDefect_def, Representation.invariantCodim_def,
    Nat.cast_sub (Submodule.finrank_le _)]; ring

/-- `totalDimensionRat G_fil ρ = finrank E V` iff `G_fil 1 ≤ ρ.ker` (tame equivalence). -/
theorem totalDimensionRat_eq_finrank_iff_tame {E G V : Type*} [Field E] [Group G] [Finite G]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {G_fil : ℕ → Subgroup G}
    (hG : Representation.IsRamificationFiltration G_fil) (ρ : Representation E G V) :
    totalDimensionRat G_fil ρ = (Module.finrank E V : ℚ) ↔ G_fil 1 ≤ ρ.ker :=
  by rw [totalDimensionRat_def, add_eq_left, Representation.swanConductorRat_eq_zero_iff hG]

/-- Base-change invariance of `totalDimensionRat` in arbitrary characteristic. -/
@[simp, grind =] theorem totalDimensionRat_baseChange (F : Type*) {E G V : Type*} [Field E]
    [Field F] [Algebra E F] [Group G] [Finite G] [AddCommGroup V] [Module E V]
    (G_fil : ℕ → Subgroup G) (ρ : Representation E G V) :
    totalDimensionRat G_fil (ρ.baseChange F) = totalDimensionRat G_fil ρ := by
  simp only [totalDimensionRat_def, Module.finrank_baseChange,
    Representation.swanConductorRat_baseChange]

/-- Direct-sum additivity of `totalDimensionRat`. -/
@[grind =] theorem totalDimensionRat_prod {E G V₁ V₂ : Type*} [Field E] [Group G] [Finite G]
    [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁] [AddCommGroup V₂] [Module E V₂]
    [FiniteDimensional E V₂] {G_fil : ℕ → Subgroup G}
    (hG : Representation.IsRamificationFiltration G_fil) (ρ₁ : Representation E G V₁)
    (ρ₂ : Representation E G V₂) :
    totalDimensionRat G_fil (ρ₁.prod ρ₂) =
      totalDimensionRat G_fil ρ₁ + totalDimensionRat G_fil ρ₂ := by
  simp only [totalDimensionRat_def, Module.finrank_prod, Nat.cast_add,
    Representation.swanConductorRat_prod hG]; ring

end TotalDimensionRational

section TotalDimensionLocal

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [IsGalois K L]

private lemma finrank_leftRegular_eq (k : Type*) [Field k] :
    Module.finrank k (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) =
      ramificationIndex K L * inertiaDegree K L := by
  rw [FDRep.finrank_ofShrink, Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis _ k),
    IsGalois.card_aut_eq_finrank, ← ramificationIndex_mul_inertiaDegree]

private lemma card_mul_finrank_invariants {k G : Type*} [Field k] [Group G]
    (H : Subgroup G) [Fintype H] [Invertible (Nat.card H : k)] (V : FDRep k G) :
    (Nat.card H : k) * Module.finrank k (Representation.invariants (Subgroup.resFDRep H V).ρ) =
      ∑ g : H, (Subgroup.resFDRep H V).character g := by
  rw [← FDRep.average_char_eq_finrank_invariants, ← mul_assoc,
    mul_inv_cancel₀ (Invertible.ne_zero _), one_mul]

/-- The `ℕ`-valued **total dimension** `dimtot(V) = dim_k V + sw(V)` over char-`0` `k`. -/
def totalDimension {k : Type*} [Field k] [CharZero k] (V : FDRep k (L ≃ₐ[K] L)) : ℕ :=
  Module.finrank k V + LocalFieldsRamification.swanConductor K L V

/-- Definitional formula for `totalDimension`. -/
theorem totalDimension_def {k : Type*} [Field k] [CharZero k] (V : FDRep k (L ≃ₐ[K] L)) :
    totalDimension K L V = Module.finrank k V + LocalFieldsRamification.swanConductor K L V := (rfl)

/-- `Module.finrank k V ≤ totalDimension K L V`. -/
theorem finrank_le_totalDimension {k : Type*} [Field k] [CharZero k] (V : FDRep k (L ≃ₐ[K] L)) :
    Module.finrank k V ≤ totalDimension K L V := Nat.le_add_right _ _

/-- `swanConductor K L V ≤ totalDimension K L V`. -/
theorem swanConductor_le_totalDimension {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    LocalFieldsRamification.swanConductor K L V ≤ totalDimension K L V := Nat.le_add_left _ _

/-- `swanConductor K L V ≤ artinConductor K L V`. -/
theorem swanConductor_le_artinConductor {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    LocalFieldsRamification.swanConductor K L V ≤ LocalFieldsRamification.artinConductor K L V := by
  rw [artinConductor_eq_swanConductor_add]; exact Nat.le_add_right _ _

/-- Rational identification `(totalDimension K L V : ℚ) = totalDimensionRat (fun i ↦ G_i) V.ρ`. -/
theorem natCast_totalDimension_eq_totalDimensionRat {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    (totalDimension K L V : ℚ) =
      totalDimensionRat (fun i : ℕ ↦ lowerRamificationGroup K L i) V.ρ := by
  rw [totalDimension_def, totalDimensionRat_def, Nat.cast_add, natCast_swanConductor_rat]
  congr 1; obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  rw [TauCeti.LocalFieldsRamification.swanConductorRat_eq_sum_range K L V
      (hN (N + 1) (Nat.le_succ N)), Representation.swanConductorRat_def,
    Representation.swanConductorNum_eq_sum_range (isRamificationFiltration_localLower K L)
      (hN N le_rfl) V.ρ, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, Representation.invariantCodim_def,
    Nat.cast_sub (R := ℚ) (Submodule.finrank_le _), Nat.cast_zero, div_mul_eq_mul_div]; rfl

/-- **Tame-invariants + Artin decomposition**: `dimtot(V) = dim(V^{G_0}) + a(V)`. -/
theorem totalDimension_eq_tameInvariants_add_artinConductor {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    totalDimension K L V = Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) +
      LocalFieldsRamification.artinConductor K L V := by
  have hle : Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) ≤ Module.finrank k V :=
    Submodule.finrank_le _
  rw [totalDimension_def, artinConductor_eq_swanConductor_add]; omega

/-- **Tame equivalence**: `totalDimension K L V = Module.finrank k V` iff `G_1(L/K)` acts trivially
on `V`. -/
theorem totalDimension_eq_finrank_iff_tame {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    totalDimension K L V = Module.finrank k V ↔ ∀ σ ∈ lowerRamificationGroup K L 1, V.ρ σ = 1 := by
  rw [totalDimension_def, Nat.add_eq_left, swanConductor_eq_zero_iff]

/-- Isomorphic representations have equal total dimension. -/
theorem totalDimension_congr {k : Type*} [Field k] [CharZero k] {V W : FDRep k (L ≃ₐ[K] L)}
    (e : V ≅ W) : totalDimension K L V = totalDimension K L W := by
  rw [totalDimension_def, totalDimension_def, (FDRep.isoToLinearEquiv e).finrank_eq,
    swanConductor_congr K L e]

/-- Base change preserves `totalDimension`. -/
@[simp, grind =] theorem totalDimension_baseChange {k k' : Type*} [Field k] [CharZero k]
    [Field k'] [CharZero k'] [Algebra k k'] (V : FDRep k (L ≃ₐ[K] L)) :
    totalDimension K L (FDRep.ofShrink (Representation.baseChange k' V.ρ)) =
      totalDimension K L V := by
  simp only [totalDimension_def, FDRep.finrank_ofShrink, Module.finrank_baseChange,
    swanConductor_baseChange]

/-- Additivity of `totalDimension` on biproducts `V ⊞ W`. -/
@[simp, grind =] theorem totalDimension_biprod {k : Type*} [Field k] [CharZero k]
    (V W : FDRep k (L ≃ₐ[K] L)) :
    totalDimension K L (Limits.biprod V W) = totalDimension K L V + totalDimension K L W := by
  have hfin : Module.finrank k (Limits.biprod V W : FDRep k (L ≃ₐ[K] L)) =
      Module.finrank k V + Module.finrank k W := Nat.cast_injective (R := k) <| by
    simpa [FDRep.char_one] using congrFun (FDRep.char_biprod V W) 1
  rw [totalDimension_def, totalDimension_def, totalDimension_def, hfin, swanConductor_biprod]; omega

/-- Additivity of `totalDimension` on short exact sequences in `FDRep k Gal(L/K)`. -/
theorem totalDimension_add_of_shortExact {k : Type*} [Field k] [CharZero k]
    {S : ShortComplex (FDRep k (L ≃ₐ[K] L))} (hS : S.ShortExact) :
    totalDimension K L S.X₂ = totalDimension K L S.X₁ + totalDimension K L S.X₃ := by
  have : NeZero (Nat.card (L ≃ₐ[K] L) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨s⟩ := TauCeti.FDRep.nonempty_splitting_of_shortExact hS
  rw [totalDimension_congr K L s.isoBinaryBiproduct, totalDimension_biprod]

/-- The trivial one-dimensional representation has total dimension `1`. -/
@[simp, grind =] theorem totalDimension_trivial (k : Type*) [Field k] [CharZero k] :
    totalDimension K L (FDRep.of (Representation.trivial k (L ≃ₐ[K] L) k)) = 1 := by
  rw [totalDimension_def, (swanConductor_eq_zero_iff K L _).mpr fun _ _ ↦ rfl, add_zero]
  exact Module.finrank_self k

/-- Any subsingleton representation has total dimension `0`. -/
theorem totalDimension_of_subsingleton {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) [Subsingleton V] : totalDimension K L V = 0 := by
  rw [totalDimension_def, Module.finrank_zero_of_subsingleton,
    (swanConductor_eq_zero_iff K L V).mpr fun _ _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _]

/-- The `G_0(L/K)`-invariant dimension of `k[Gal(L/K)]` equals `f(L/K)`. -/
theorem finrank_invariants_leftRegular_inertia (k : Type*) [Field k] [CharZero k] :
    Module.finrank k (Representation.invariants (Subgroup.resFDRep
      (lowerRamificationGroup K L 0)
      (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L)))).ρ) = inertiaDegree K L := by
  classical
  set G := L ≃ₐ[K] L; set reg := FDRep.ofShrink (Representation.leftRegular k G)
  set G0 := lowerRamificationGroup K L 0
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype G0 := Fintype.ofFinite G0
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := k).mpr (Nat.card_pos (α := G0)).ne')
  have hchar : ∀ g : G, reg.character g = if g = 1 then (Nat.card G : k) else 0 := fun g ↦ by
    rw [FDRep.character_ofShrink, show Representation.leftRegular k G =
      Representation.ofMulAction k G G from rfl, TauCeti.char_ofMulAction]
    by_cases hg : g = 1
    · subst hg; rw [ite_eq_left rfl, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ one_smul G _)]
    · have : IsEmpty {x : G // g • x = x} :=
        ⟨fun ⟨x, hx⟩ ↦ hg (mul_right_cancel (hx.trans (one_mul x).symm))⟩
      rw [ite_eq_right hg, Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.cast_zero]
  apply Nat.cast_injective (R := k)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (ramificationIndex_pos (K := K) (L := L)).ne')
  have hsum : (∑ g : G0, (Subgroup.resFDRep G0 reg).character g) = (Nat.card G : k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G0)),
      show (Subgroup.resFDRep G0 reg).character 1 = (Nat.card G : k) by
        change reg.character 1 = _; rw [hchar 1, ite_eq_left rfl],
      Finset.sum_eq_zero fun g hg ↦ by
        have hne : (g : G) ≠ 1 := Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hg)
        change reg.character (g : G) = 0; rw [hchar (g : G), ite_eq_right hne], add_zero]
  rw [show (ramificationIndex K L : k) * (Module.finrank k (Representation.invariants
      (Subgroup.resFDRep G0 reg).ρ) : k) = (Nat.card G : k) by
      rw [← natCard_lowerRamificationGroup_zero K L, card_mul_finrank_invariants G0 reg, hsum],
    IsGalois.card_aut_eq_finrank, ← ramificationIndex_mul_inertiaDegree]; push_cast; ring

/-- **Swan conductor of the left regular representation**:
`sw(k[Gal(L/K)]) = f(L/K) * (d(L/K) - (e(L/K) - 1))`. -/
@[grind =] theorem swanConductor_leftRegular (k : Type*) [Field k] [CharZero k] :
    LocalFieldsRamification.swanConductor K L
        (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) =
      inertiaDegree K L * (differentExponent K L - (ramificationIndex K L - 1)) := by
  have hrel := artinConductor_eq_swanConductor_add K L
    (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L)))
  rw [artinConductor_leftRegular, discriminantExponent_eq_inertiaDegree_mul_differentExponent,
    finrank_leftRegular_eq, finrank_invariants_leftRegular_inertia] at hrel
  have he1 := ramificationIndex_pos (K := K) (L := L)
  zify [he1, ramificationIndex_sub_one_le_differentExponent K L,
    Nat.le_mul_of_pos_left (inertiaDegree K L) he1] at hrel ⊢; linarith

/-- **Tame characterization on the left regular representation**:
`sw(k[Gal(L/K)]) = 0 ↔ IsTamelyRamified K L`. -/
theorem swanConductor_leftRegular_eq_zero_iff (k : Type*) [Field k] [CharZero k] :
    LocalFieldsRamification.swanConductor K L
        (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) = 0 ↔
      IsTamelyRamified K L := by
  rw [swanConductor_leftRegular, mul_eq_zero,
    or_iff_right (inertiaDegree_pos (K := K) (L := L)).ne', Nat.sub_eq_zero_iff_le,
    show (differentExponent K L ≤ ramificationIndex K L - 1) ↔
      (differentExponent K L = ramificationIndex K L - 1) from
      ⟨fun h ↦ le_antisymm h (ramificationIndex_sub_one_le_differentExponent K L), le_of_eq⟩,
    differentExponent_eq_ramificationIndex_sub_one_iff]

/-- **Total dimension of the left regular representation**:
`dimtot(k[Gal(L/K)]) = f(L/K) * (d(L/K) + 1)`. -/
@[simp, grind =] theorem totalDimension_leftRegular (k : Type*) [Field k] [CharZero k] :
    totalDimension K L (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) =
      inertiaDegree K L * (differentExponent K L + 1) := by
  rw [totalDimension_def, finrank_leftRegular_eq, swanConductor_leftRegular]
  zify [ramificationIndex_pos (K := K) (L := L), ramificationIndex_sub_one_le_differentExponent K L]
  ring

end TotalDimensionLocal

section TowerSwan

variable (K E L : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K E] [ValuativeExtension K E] [Algebra E L] [ValuativeExtension E L] [Module.Finite E L]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [IsGalois K L] [IsScalarTower K E L]

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension E L]
  [ValuativeExtension K L] in
private lemma finrank_indFDRep_tower_dim {k : Type*} [Field k] (U : FDRep k (L ≃ₐ[E] L)) :
    Module.finrank k (indFDRep ((Action.res (FGModuleCat k)
      (restrictScalarsRangeEquiv K E L).toMonoidHom).obj U)) =
      ramificationIndex K E * inertiaDegree K E * Module.finrank k U := by
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have : Module.Finite K E := Module.Finite.left K E L
  have hmul := (AlgEquiv.restrictScalarsHom (S := E) (A := L) K).range.index_mul_card
  rw [Nat.card_congr (restrictScalarsRangeEquiv K E L).toEquiv, IsGalois.card_aut_eq_finrank K L,
    IsGalois.card_aut_eq_finrank E L, ← Module.finrank_mul_finrank K E L] at hmul
  rw [TauCeti.finrank_indFDRep, Nat.mul_right_cancel (Module.finrank_pos (R := E) (M := L)) hmul,
    ← ramificationIndex_mul_inertiaDegree (K := K) (L := E)]; rfl

private lemma finrank_invariants_indFDRep_tower {k : Type*} [Field k] [CharZero k]
    (U : FDRep k (L ≃ₐ[E] L)) :
    have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
    Module.finrank k (Representation.invariants (Subgroup.resFDRep
      (lowerRamificationGroup K L 0) (indFDRep ((Action.res (FGModuleCat k)
        (restrictScalarsRangeEquiv K E L).toMonoidHom).obj U))).ρ) =
      inertiaDegree K E * Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup E L 0) U).ρ) := by
  classical
  intro _; have : Module.Finite K E := Module.Finite.left K E L
  set G := L ≃ₐ[K] L; set H := (AlgEquiv.restrictScalarsHom (S := E) (A := L) K).range
  set eH := restrictScalarsRangeEquiv K E L
  set UH : FDRep k H := (Action.res (FGModuleCat k) eH.toMonoidHom).obj U
  set IndU := indFDRep UH
  set G0 := lowerRamificationGroup K L 0; set H0 := lowerRamificationGroup E L 0
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype G0 := Fintype.ofFinite G0; let _ : Fintype H0 := Fintype.ofFinite H0
  have hH_unit : IsUnit (Nat.card H : k) := (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := k).mpr (Nat.card_pos (α := G0)).ne')
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := k).mpr (Nat.card_pos (α := H0)).ne')
  have hcomap : G0.comap (AlgEquiv.restrictScalarsHom (S := E) (A := L) K) = H0 :=
    comap_restrictScalarsHom_lowerRamificationGroup K L E 0
  have hsplit : (∑ τ : G0, if hτ : (τ : G) ∈ H then UH.character ⟨τ, hτ⟩ else 0) =
      ∑ η : H0, U.character (η : L ≃ₐ[E] L) := by
    rw [← Finset.sum_subset (Finset.filter_subset _ Finset.univ)
      (fun τ _ hτ ↦ dite_eq_right (by simpa using hτ))]
    refine Finset.sum_bij (fun τ hτ ↦ (⟨eH ⟨τ, (Finset.mem_filter.mp hτ).2⟩, by
        rw [← hcomap, Subgroup.mem_comap]
        change ((eH ⟨τ, (Finset.mem_filter.mp hτ).2⟩).restrictScalars K : G) ∈ G0
        rw [restrictScalars_restrictScalarsRangeEquiv]; exact τ.2⟩ : H0))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Subtype.ext (congrArg (fun x : H ↦
        (x : G)) (eH.injective (Subtype.ext_iff.mp hab))))
      (fun η _ ↦ ⟨⟨(η : L ≃ₐ[E] L).restrictScalars K, (SetLike.ext_iff.mp hcomap _).mpr η.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨η, rfl⟩⟩, Subtype.ext <| by
          apply eH.symm.injective; rw [MulEquiv.symm_apply_apply]; apply Subtype.ext
          rw [← restrictScalars_restrictScalarsRangeEquiv K E L (eH.symm η),
            MulEquiv.apply_symm_apply]⟩)
      (fun τ hτ ↦ by rw [dite_eq_left (Finset.mem_filter.mp hτ).2]; rfl)
  have hconj : ∀ x : G, (∑ σ : G0,
      if hx : x⁻¹ * (σ : G) * x ∈ H then UH.character ⟨x⁻¹ * (σ : G) * x, hx⟩ else 0) =
      (Nat.card H0 : k) * Module.finrank k
        (Representation.invariants (Subgroup.resFDRep H0 U).ρ) := fun x ↦ by
    let eConj : G0 ≃ G0 :=
      { toFun := fun σ ↦ ⟨x⁻¹ * (σ : G) * x, (inferInstance : G0.Normal).conj_mem' _ σ.2 x⟩
        invFun := fun τ ↦ ⟨x * (τ : G) * x⁻¹, (inferInstance : G0.Normal).conj_mem _ τ.2 x⟩
        left_inv := fun _ ↦ Subtype.ext (by group)
        right_inv := fun _ ↦ Subtype.ext (by group) }
    exact (Fintype.sum_equiv eConj _ _ fun _ ↦ rfl).trans
      (hsplit.trans (card_mul_finrank_invariants H0 U).symm)
  have hLHS : (Nat.card G0 : k) * Module.finrank k (Representation.invariants
      (Subgroup.resFDRep G0 IndU).ρ) = (Nat.card G : k) * (Nat.card H : k)⁻¹ * (Nat.card H0 : k) *
      Module.finrank k (Representation.invariants (Subgroup.resFDRep H0 U).ρ) := by
    rw [show (Nat.card G0 : k) * Module.finrank k (Representation.invariants
        (Subgroup.resFDRep G0 IndU).ρ) = ∑ σ : G0, IndU.character (σ : G) from
        card_mul_finrank_invariants G0 IndU]
    simp_rw [fun σ : G0 ↦ show IndU.character (σ : G) = (Nat.card H : k)⁻¹ * ∑ x : G,
      if hx : x⁻¹ * (σ : G) * x ∈ H then UH.character ⟨x⁻¹ * (σ : G) * x, hx⟩ else 0 by
        convert character_ind hH_unit UH (σ : G)]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hconj, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    ring
  apply Nat.cast_injective (R := k)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (ramificationIndex_pos (K := E) (L := L)).ne')
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (ramificationIndex_pos (K := K) (L := E)).ne')
  rw [show (ramificationIndex K E : k) * ((ramificationIndex E L : k) * (Module.finrank k
      (Representation.invariants (Subgroup.resFDRep G0 IndU).ρ) : k)) = (Nat.card G0 : k) *
      (Module.finrank k (Representation.invariants (Subgroup.resFDRep G0 IndU).ρ) : k) by
      rw [natCard_lowerRamificationGroup_zero, ramificationIndex_tower (K := K) (L := E) L]
      push_cast; ring, hLHS, show Nat.card G = ramificationIndex K E * inertiaDegree K E *
      Nat.card H by rw [Nat.card_congr eH.toEquiv, IsGalois.card_aut_eq_finrank K L,
        IsGalois.card_aut_eq_finrank E L, ← Module.finrank_mul_finrank K E L,
        ← ramificationIndex_mul_inertiaDegree (K := K) (L := E)],
    natCard_lowerRamificationGroup_zero E L]; push_cast
  field_simp [Nat.cast_ne_zero.mpr Nat.card_pos.ne']

/-- **Tower induction formula for `swanConductor`** in a scalar tower `L/E/K`. -/
theorem swanConductor_indFDRep_tower {k : Type*} [Field k] [CharZero k]
    (U : FDRep k (L ≃ₐ[E] L)) :
    have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
    LocalFieldsRamification.swanConductor K L
        (indFDRep ((Action.res (FGModuleCat k)
          (restrictScalarsRangeEquiv K E L).toMonoidHom).obj U)) =
      inertiaDegree K E *
        ((differentExponent K E - (ramificationIndex K E - 1)) * Module.finrank k U +
          LocalFieldsRamification.swanConductor E L U) := by
  intro _; have : Module.Finite K E := Module.Finite.left K E L
  have : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  set IndU := indFDRep ((Action.res (FGModuleCat k)
    (restrictScalarsRangeEquiv K E L).toMonoidHom).obj U)
  have hle1 : Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L 0) IndU).ρ) ≤ Module.finrank k IndU :=
    Submodule.finrank_le _
  have hle2 : Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup E L 0) U).ρ) ≤ Module.finrank k U :=
    Submodule.finrank_le _
  have hrel_KL := congrArg (Nat.cast (R := ℤ)) (artinConductor_eq_swanConductor_add K L IndU)
  have hrel_EL := congrArg (Nat.cast (R := ℤ)) (artinConductor_eq_swanConductor_add E L U)
  rw [Nat.cast_add, Nat.cast_sub hle1] at hrel_KL
  rw [Nat.cast_add, Nat.cast_sub hle2] at hrel_EL
  zify [ramificationIndex_pos (K := K) (L := E),
    ramificationIndex_sub_one_le_differentExponent K E]
  have h1 : (Module.finrank k IndU : ℤ) = (ramificationIndex K E : ℤ) * (inertiaDegree K E : ℤ) *
      (Module.finrank k U : ℤ) := by exact_mod_cast finrank_indFDRep_tower_dim K E L U
  have h2 : (Module.finrank k (Representation.invariants (Subgroup.resFDRep
      (lowerRamificationGroup K L 0) IndU).ρ) : ℤ) = (inertiaDegree K E : ℤ) * (Module.finrank k
      (Representation.invariants (Subgroup.resFDRep (lowerRamificationGroup E L 0) U).ρ) : ℤ) :=
    by exact_mod_cast finrank_invariants_indFDRep_tower K E L U
  have h3 : (LocalFieldsRamification.artinConductor K L IndU : ℤ) = (inertiaDegree K E : ℤ) *
      ((differentExponent K E : ℤ) * (Module.finrank k U : ℤ) +
        (LocalFieldsRamification.artinConductor E L U : ℤ)) :=
    by exact_mod_cast artinConductor_indFDRep_tower K E L U
  linear_combination h3 - hrel_KL + (inertiaDegree K E : ℤ) * hrel_EL - h1 + h2

/-- **Tower induction formula for `totalDimension`** in a scalar tower `L/E/K`. -/
theorem totalDimension_indFDRep_tower {k : Type*} [Field k] [CharZero k]
    (U : FDRep k (L ≃ₐ[E] L)) :
    have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
    totalDimension K L (indFDRep ((Action.res (FGModuleCat k)
          (restrictScalarsRangeEquiv K E L).toMonoidHom).obj U)) =
      inertiaDegree K E * (differentExponent K E * Module.finrank k U + totalDimension E L U) := by
  intro _; have : Module.Finite K E := Module.Finite.left K E L
  have : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  rw [totalDimension_def, totalDimension_def, finrank_indFDRep_tower_dim K E L U,
    swanConductor_indFDRep_tower K E L U]
  zify [ramificationIndex_pos (K := K) (L := E), ramificationIndex_sub_one_le_differentExponent K E]
  ring

end TowerSwan

section IntermediateFieldSwan

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [IsGalois K L]

/-- **Intermediate-field induction formula for `swanConductor`** along `E : IntermediateField K L`.
-/
theorem swanConductor_indFDRep_intermediateField {k : Type*} [Field k] [CharZero k]
    (E : IntermediateField K L) (U : FDRep k E.fixingSubgroup) :
    let _ := finiteIntermediateFieldValuativeRel K L E
    let _ := finiteIntermediateFieldTopology K L E
    have := finiteIntermediateField_isNonarchimedeanLocalField K L E
    have := finiteIntermediateField_valuativeExtension K L E
    LocalFieldsRamification.swanConductor K L (indFDRep U) = inertiaDegree K E *
      ((differentExponent K E - (ramificationIndex K E - 1)) * Module.finrank k U +
        LocalFieldsRamification.swanConductor E L
          ((Action.res (FGModuleCat k) E.fixingSubgroupEquiv.symm.toMonoidHom).obj U)) := by
  classical
  let _ := finiteIntermediateFieldValuativeRel K L E; let _ := finiteIntermediateFieldTopology K L E
  have := finiteIntermediateField_isNonarchimedeanLocalField K L E
  have := finiteIntermediateField_valuativeExtension K L E
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  set UE := (Action.res (FGModuleCat k) E.fixingSubgroupEquiv.symm.toMonoidHom).obj U
  set H := (AlgEquiv.restrictScalarsHom (S := E) (A := L) K).range
  set IndUE := indFDRep ((Action.res (FGModuleCat k)
    (restrictScalarsRangeEquiv K E L).toMonoidHom).obj UE)
  have hrange : H = E.fixingSubgroup := by
    ext σ; exact ⟨fun ⟨τ, hτ⟩ ⟨x, hx⟩ ↦ hτ ▸ τ.commutes ⟨x, hx⟩,
      fun hσ ↦ ⟨E.fixingSubgroupEquiv ⟨σ, hσ⟩, rfl⟩⟩
  have hchar_eq : (indFDRep U).character = IndUE.character := by
    funext g
    rw [character_ind (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit U g,
      character_ind (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit _ g,
      show Nat.card E.fixingSubgroup = Nat.card H by rw [hrange]]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x⁻¹ * g * x ∈ E.fixingSubgroup
    · have hxH : x⁻¹ * g * x ∈ H := hrange.symm ▸ hx
      rw [dite_eq_left hx, dite_eq_left hxH]
      exact congrArg U.character (E.fixingSubgroup.subtype_injective
        (restrictScalars_restrictScalarsRangeEquiv K E L _)).symm
    · have hxH : x⁻¹ * g * x ∉ H := hrange.symm ▸ hx; rw [dite_eq_right hx, dite_eq_right hxH]
  have hsw_eq : LocalFieldsRamification.swanConductor K L (indFDRep U) =
      LocalFieldsRamification.swanConductor K L IndUE := Nat.cast_injective (R := k) <| by
    rw [cast_swanConductor_eq_inv_card_mul_sum, cast_swanConductor_eq_inv_card_mul_sum, hchar_eq]
  rw [hsw_eq, swanConductor_indFDRep_tower K E L UE]; rfl

/-- **Intermediate-field induction formula for `totalDimension`** along `E : IntermediateField K L`.
-/
theorem totalDimension_indFDRep_intermediateField {k : Type*} [Field k] [CharZero k]
    (E : IntermediateField K L) (U : FDRep k E.fixingSubgroup) :
    let _ := finiteIntermediateFieldValuativeRel K L E
    let _ := finiteIntermediateFieldTopology K L E
    have := finiteIntermediateField_isNonarchimedeanLocalField K L E
    have := finiteIntermediateField_valuativeExtension K L E
    totalDimension K L (indFDRep U) = inertiaDegree K E * (differentExponent K E *
      Module.finrank k U + totalDimension E L
        ((Action.res (FGModuleCat k) E.fixingSubgroupEquiv.symm.toMonoidHom).obj U)) := by
  let _ := finiteIntermediateFieldValuativeRel K L E; let _ := finiteIntermediateFieldTopology K L E
  have := finiteIntermediateField_isNonarchimedeanLocalField K L E
  have := finiteIntermediateField_valuativeExtension K L E
  have : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  have hdim_ind : Module.finrank k (indFDRep U) =
      ramificationIndex K E * inertiaDegree K E * Module.finrank k U := by
    have hmul := E.fixingSubgroup.index_mul_card
    rw [IsGalois.card_fixingSubgroup_eq_finrank, IsGalois.card_aut_eq_finrank K L,
      ← Module.finrank_mul_finrank K E L] at hmul
    rw [TauCeti.finrank_indFDRep U, Nat.mul_right_cancel (Module.finrank_pos (R := E) (M := L))
      hmul, ← ramificationIndex_mul_inertiaDegree (K := K) (L := E)]
  simp only [totalDimension_def]
  rw [hdim_ind, swanConductor_indFDRep_intermediateField K L E U,
    show Module.finrank k ((Action.res (FGModuleCat k)
      E.fixingSubgroupEquiv.symm.toMonoidHom).obj U) = Module.finrank k U from rfl]
  zify [ramificationIndex_pos (K := K) (L := E), ramificationIndex_sub_one_le_differentExponent K E]
  ring

/-- **Exact additivity, nonnegativity, tame equivalence, and conductor–discriminant recovery** for
local Artin/Swan conductors and total dimensions. -/
theorem artinSwanConductor_exactAdditivity_nonneg (k : Type*) [Field k] [CharZero k] :
    (∀ V : FDRep k (L ≃ₐ[K] L), (0 : ℚ) ≤ artinConductorRat K L V ∧
      (0 : ℚ) ≤ swanConductorRat K L V ∧ LocalFieldsRamification.artinConductor K L V =
        LocalFieldsRamification.swanConductor K L V + (Module.finrank k V -
          Module.finrank k (Representation.invariants
            (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ))) ∧
    (∀ {S : ShortComplex (FDRep k (L ≃ₐ[K] L))}, S.ShortExact →
      LocalFieldsRamification.artinConductor K L S.X₂ =
        LocalFieldsRamification.artinConductor K L S.X₁ +
          LocalFieldsRamification.artinConductor K L S.X₃ ∧
      LocalFieldsRamification.swanConductor K L S.X₂ =
        LocalFieldsRamification.swanConductor K L S.X₁ +
          LocalFieldsRamification.swanConductor K L S.X₃ ∧
      totalDimension K L S.X₂ = totalDimension K L S.X₁ + totalDimension K L S.X₃) ∧
    (∀ V : FDRep k (L ≃ₐ[K] L), LocalFieldsRamification.swanConductor K L V = 0 ↔
        ∀ σ ∈ lowerRamificationGroup K L 1, V.ρ σ = 1) ∧
    (LocalFieldsRamification.artinConductor K L
        (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) = discriminantExponent K L ∧
      LocalFieldsRamification.swanConductor K L
        (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) =
        inertiaDegree K L * (differentExponent K L - (ramificationIndex K L - 1))) :=
  ⟨fun V ↦ ⟨artinConductorRat_nonneg K L V, swanConductorRat_nonneg K L V,
      artinConductor_eq_swanConductor_add K L V⟩,
    fun hS ↦ ⟨artinConductor_add_of_shortExact K L hS,
      swanConductor_add_of_shortExact K L hS, totalDimension_add_of_shortExact K L hS⟩,
    fun V ↦ swanConductor_eq_zero_iff K L V,
    ⟨artinConductor_leftRegular K L k, swanConductor_leftRegular K L k⟩⟩

end IntermediateFieldSwan

/-! ### 3. Deligne–Milnor vanishing-cycle formula and concrete wild/tame witnesses -/

section TraitVanishingSeq

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Module.Finite K L]

/-- Canonical `Gal(L/K)`-equivariant inclusion `k_triv ↪ k[Gal(L/K)]` (`1 ↦ ∑ g`). -/
def traitVanishingIncl (k : Type*) [Field k] :
    FDRep.of (Representation.trivial k (L ≃ₐ[K] L) k) ⟶
      FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L)) :=
  let G := L ≃ₐ[K] L; let reg := FDRep.ofShrink (Representation.leftRegular k G)
  let v₀ : reg :=
    (FDRep.ofShrinkEquiv (Representation.leftRegular k G)).symm (TauCeti.permutationSum k G)
  ⟨InducedCategory.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k reg v₀)), fun g ↦
    InducedCategory.hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun c ↦ by
      change (LinearMap.toSpanSingleton k reg v₀) c =
        reg.ρ g ((LinearMap.toSpanSingleton k reg v₀) c)
      rw [LinearMap.toSpanSingleton_apply, map_smul]; congr 1
      have hcomm :=
        (FDRep.ofShrinkEquiv (Representation.leftRegular k G)).symm.toIntertwiningMap.2 g
      exact ((congrFun (congrArg DFunLike.coe hcomm) (TauCeti.permutationSum k G)).symm.trans <|
        congrArg (FDRep.ofShrinkEquiv (Representation.leftRegular k G)).symm
          (TauCeti.ofMulAction_permutationSum (k := k) (G := G) (X := G) g)).symm⟩

instance mono_traitVanishingIncl (k : Type*) [Field k] : Mono (traitVanishingIncl K L k) := by
  apply CategoryTheory.ConcreteCategory.mono_of_injective; intro a b hab; set G := L ≃ₐ[K] L
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (a - b) • (FDRep.ofShrinkEquiv
      (Representation.leftRegular k G)).symm (TauCeti.permutationSum k G) = 0 by
      rw [sub_smul, sub_eq_zero]; exact hab)).resolve_right fun h0 ↦
    TauCeti.permutationSum_ne_zero (k := k) (X := G) ((FDRep.ofShrinkEquiv
      (Representation.leftRegular k G)).symm.injective (h0.trans (map_zero _).symm)))

/-- The canonical trait vanishing-cycle quotient representation `R⁰Φ`. -/
def traitVanishingQuotient (k : Type*) [Field k] : FDRep k (L ≃ₐ[K] L) :=
  Limits.cokernel (traitVanishingIncl K L k)

/-- The short exact sequence `0 → k_triv → k[Gal(L/K)] → R⁰Φ → 0` for `R⁰Φ`. -/
def traitVanishingShortComplex (k : Type*) [Field k] : ShortComplex (FDRep k (L ≃ₐ[K] L)) :=
  ShortComplex.cokernelSequence (traitVanishingIncl K L k)

/-- Definitional formula for `traitVanishingQuotient`. -/
theorem traitVanishingQuotient_def (k : Type*) [Field k] :
    traitVanishingQuotient K L k = Limits.cokernel (traitVanishingIncl K L k) := (rfl)

/-- Definitional formula for `traitVanishingShortComplex`. -/
theorem traitVanishingShortComplex_def (k : Type*) [Field k] :
    traitVanishingShortComplex K L k = ShortComplex.cokernelSequence (traitVanishingIncl K L k) :=
  (rfl)

/-- The vanishing-cycle sequence `0 → k_triv → k[Gal(L/K)] → R⁰Φ → 0` is short exact. -/
theorem traitVanishingShortComplex_shortExact (k : Type*) [Field k] :
    (traitVanishingShortComplex K L k).ShortExact :=
  TauCeti.cokernelSequence_shortExact (traitVanishingIncl K L k)

end TraitVanishingSeq

section DeligneMilnor

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [IsGalois K L]

/-- Graded Euler characteristic `χ_tot(H, S) = ∑ q ∈ S, (-1)^q * dimtot(H q)`. -/
def totalDimensionEulerChar {k : Type*} [Field k] [CharZero k]
    (H : ℕ → FDRep k (L ≃ₐ[K] L)) (S : Finset ℕ) : ℤ :=
  ∑ q ∈ S, (-1 : ℤ) ^ q * (totalDimension K L (H q) : ℤ)

/-- Definitional formula for `totalDimensionEulerChar`. -/
theorem totalDimensionEulerChar_def {k : Type*} [Field k] [CharZero k]
    (H : ℕ → FDRep k (L ≃ₐ[K] L)) (S : Finset ℕ) : totalDimensionEulerChar K L H S =
      ∑ q ∈ S, (-1 : ℤ) ^ q * (totalDimension K L (H q) : ℤ) := (rfl)

@[simp, grind =] theorem totalDimensionEulerChar_empty {k : Type*} [Field k] [CharZero k]
    (H : ℕ → FDRep k (L ≃ₐ[K] L)) : totalDimensionEulerChar K L H ∅ = 0 :=
  by rw [totalDimensionEulerChar_def, Finset.sum_empty]

@[simp, grind =] theorem totalDimensionEulerChar_singleton {k : Type*} [Field k] [CharZero k]
    (H : ℕ → FDRep k (L ≃ₐ[K] L)) (q : ℕ) : totalDimensionEulerChar K L H {q} =
      (-1 : ℤ) ^ q * (totalDimension K L (H q) : ℤ) :=
  by rw [totalDimensionEulerChar_def, Finset.sum_singleton]

@[simp, grind =] theorem totalDimensionEulerChar_insert {k : Type*} [Field k] [CharZero k]
    (H : ℕ → FDRep k (L ≃ₐ[K] L)) {q : ℕ} {S : Finset ℕ} (hq : q ∉ S) :
    totalDimensionEulerChar K L H (insert q S) = (-1 : ℤ) ^ q * (totalDimension K L (H q) : ℤ) +
      totalDimensionEulerChar K L H S :=
  by rw [totalDimensionEulerChar_def, totalDimensionEulerChar_def, Finset.sum_insert hq]

/-- Single-degree collapse of `totalDimensionEulerChar`. -/
theorem totalDimensionEulerChar_eq_single_degree {k : Type*} [Field k] [CharZero k]
    (H : ℕ → FDRep k (L ≃ₐ[K] L)) (S : Finset ℕ) {m : ℕ} (hm : m ∈ S)
    (hvan : ∀ q ∈ S, q ≠ m → Subsingleton (H q)) :
    totalDimensionEulerChar K L H S = (-1 : ℤ) ^ m * (totalDimension K L (H m) : ℤ) := by
  rw [totalDimensionEulerChar_def, ← Finset.add_sum_erase S _ hm, Finset.sum_eq_zero, add_zero]
  intro q hq; have := hvan q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
  rw [totalDimension_of_subsingleton, Nat.cast_zero, mul_zero]

/-- Dimension of the trait vanishing-cycle quotient: `dim_k R⁰Φ = e(L/K) * f(L/K) - 1`. -/
@[simp] theorem finrank_traitVanishingQuotient (k : Type*) [Field k] [CharZero k] :
    Module.finrank k (traitVanishingQuotient K L k) =
      ramificationIndex K L * inertiaDegree K L - 1 := by
  have : NeZero (Nat.card (L ≃ₐ[K] L) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨s⟩ := TauCeti.FDRep.nonempty_splitting_of_shortExact
    (traitVanishingShortComplex_shortExact K L k)
  have hiso := (FDRep.isoToLinearEquiv s.isoBinaryBiproduct).finrank_eq
  have hbip : Module.finrank k (Limits.biprod (traitVanishingShortComplex K L k).X₁
      (traitVanishingShortComplex K L k).X₃ : FDRep k (L ≃ₐ[K] L)) =
      Module.finrank k (traitVanishingShortComplex K L k).X₁ +
        Module.finrank k (traitVanishingShortComplex K L k).X₃ := Nat.cast_injective (R := k) <| by
    simpa [FDRep.char_one] using congrFun (FDRep.char_biprod
      (traitVanishingShortComplex K L k).X₁ (traitVanishingShortComplex K L k).X₃) 1
  have hreg : Module.finrank k (traitVanishingShortComplex K L k).X₂ =
      ramificationIndex K L * inertiaDegree K L := finrank_leftRegular_eq K L k
  have htriv : Module.finrank k (traitVanishingShortComplex K L k).X₁ = 1 := Module.finrank_self k
  change Module.finrank k (traitVanishingShortComplex K L k).X₃ = _; omega

/-- Artin conductor of `R⁰Φ`: `a(R⁰Φ) = δ(L/K)`. -/
@[simp, grind =] theorem artinConductor_traitVanishingQuotient (k : Type*) [Field k] [CharZero k] :
    LocalFieldsRamification.artinConductor K L (traitVanishingQuotient K L k) =
      discriminantExponent K L := by
  have hadd := artinConductor_add_of_shortExact K L (traitVanishingShortComplex_shortExact K L k)
  change LocalFieldsRamification.artinConductor K L
    (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) = _ at hadd
  rw [artinConductor_leftRegular, (artinConductor_eq_zero_iff K L
    (traitVanishingShortComplex K L k).X₁).mpr fun _ _ ↦ rfl, zero_add] at hadd; exact hadd.symm

/-- Swan conductor of `R⁰Φ`: `sw(R⁰Φ) = f(L/K) * (d(L/K) - (e(L/K) - 1))`. -/
@[simp, grind =] theorem swanConductor_traitVanishingQuotient (k : Type*) [Field k] [CharZero k] :
    LocalFieldsRamification.swanConductor K L (traitVanishingQuotient K L k) =
      inertiaDegree K L * (differentExponent K L - (ramificationIndex K L - 1)) := by
  have hadd := swanConductor_add_of_shortExact K L (traitVanishingShortComplex_shortExact K L k)
  change LocalFieldsRamification.swanConductor K L
    (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) = _ at hadd
  rw [swanConductor_leftRegular, (swanConductor_eq_zero_iff K L
    (traitVanishingShortComplex K L k).X₁).mpr fun _ _ ↦ rfl, zero_add] at hadd; exact hadd.symm

/-- Tame characterization on `R⁰Φ`: `sw(R⁰Φ) = 0 ↔ IsTamelyRamified K L`. -/
theorem swanConductor_traitVanishingQuotient_eq_zero_iff (k : Type*) [Field k] [CharZero k] :
    LocalFieldsRamification.swanConductor K L (traitVanishingQuotient K L k) = 0 ↔
      IsTamelyRamified K L :=
  by rw [swanConductor_traitVanishingQuotient, ← swanConductor_leftRegular K L k,
    swanConductor_leftRegular_eq_zero_iff]

/-- Total dimension of `R⁰Φ`: `dimtot(R⁰Φ) = f(L/K) * (d(L/K) + 1) - 1`. -/
@[simp, grind =] theorem totalDimension_traitVanishingQuotient (k : Type*) [Field k] [CharZero k] :
    totalDimension K L (traitVanishingQuotient K L k) =
      inertiaDegree K L * (differentExponent K L + 1) - 1 := by
  have hadd := totalDimension_add_of_shortExact K L (traitVanishingShortComplex_shortExact K L k)
  change totalDimension K L (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) =
    totalDimension K L (traitVanishingShortComplex K L k).X₁ +
      totalDimension K L (traitVanishingQuotient K L k) at hadd
  rw [totalDimension_leftRegular, show totalDimension K L
    (traitVanishingShortComplex K L k).X₁ = 1 from totalDimension_trivial K L k] at hadd; omega

/-- **Deligne–Milnor vanishing-cycle formula** for graded Euler characteristics and totally ramified
vanishing-cycle quotients `R⁰Φ`. -/
theorem totalDimension_rankPlusSwan_deligneMilnor (k : Type*) [Field k] [CharZero k] :
    (∀ (H : ℕ → FDRep k (L ≃ₐ[K] L)) (S : Finset ℕ) {n : ℕ},
      1 ≤ n → n - 1 ∈ S → (∀ q ∈ S, q ≠ n - 1 → Subsingleton (H q)) →
      -totalDimensionEulerChar K L H S = (-1 : ℤ) ^ n * ((Module.finrank k (H (n - 1)) : ℤ) +
        (LocalFieldsRamification.swanConductor K L (H (n - 1)) : ℤ))) ∧
    (IsTotallyRamified K L →
      totalDimension K L (traitVanishingQuotient K L k) =
        Module.finrank k (traitVanishingQuotient K L k) +
          LocalFieldsRamification.swanConductor K L (traitVanishingQuotient K L k) ∧
      totalDimension K L (traitVanishingQuotient K L k) = differentExponent K L ∧
      (LocalFieldsRamification.swanConductor K L (traitVanishingQuotient K L k) = 0 ↔
        IsTamelyRamified K L) ∧
      ∀ {ξ : 𝒪[L]}, Irreducible ξ → (totalDimension K L (traitVanishingQuotient K L k) : ℕ∞) =
        IsDiscreteValuationRing.addVal 𝒪[L] (Polynomial.aeval ξ (minpoly 𝒪[K] ξ).derivative)) := by
  refine ⟨fun H S n hn hmem hvan ↦ ?_, fun htr ↦ ?_⟩
  · rw [totalDimensionEulerChar_eq_single_degree K L H S hmem hvan, totalDimension_def,
      Nat.cast_add, show (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n - 1)) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]; ring_nf]; ring
  · have hdt : totalDimension K L (traitVanishingQuotient K L k) = differentExponent K L := by
      rw [totalDimension_traitVanishingQuotient, htr.inertiaDegree_eq_one, one_mul]; omega
    refine ⟨totalDimension_def K L _, hdt, swanConductor_traitVanishingQuotient_eq_zero_iff K L k,
      fun {ξ} hξ ↦ ?_⟩
    rw [hdt, htr.addVal_aeval_derivative_minpoly_eq_discriminantExponent hξ,
      discriminantExponent_eq_inertiaDegree_mul_differentExponent, htr.inertiaDegree_eq_one,
      one_mul]

end DeligneMilnor

section ConcreteWitnesses

local instance instFactPrimeTwoMilnorSwan : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeMilnorSwan : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance instIsGaloisDyadicSqrtNegOneMilnorSwan : IsGalois ℚ_[2] DyadicSqrtNegOne :=
  have : Algebra.IsQuadraticExtension ℚ_[2] DyadicSqrtNegOne :=
    ⟨QuadraticAlgebra.finrank_eq_two (-1 : ℚ_[2]) 0⟩
  Algebra.IsQuadraticExtension.isGalois ℚ_[2] DyadicSqrtNegOne

local instance instIsGaloisTriadicSqrtThreeMilnorSwan : IsGalois ℚ_[3] TriadicSqrtThree :=
  Algebra.IsQuadraticExtension.isGalois ℚ_[3] TriadicSqrtThree

/-- Wild Deligne–Milnor witness on `ℚ₂(i)/ℚ₂`: `R⁰Φ` has rank `1`, Swan `1`, `dimtot = 2`. -/
theorem dyadicSqrtNegOne_traitVanishing_witness (k : Type*) [Field k] [CharZero k] :
    IsTotallyRamified ℚ_[2] DyadicSqrtNegOne ∧
      Module.finrank k (traitVanishingQuotient ℚ_[2] DyadicSqrtNegOne k) = 1 ∧
      LocalFieldsRamification.swanConductor ℚ_[2] DyadicSqrtNegOne
        (traitVanishingQuotient ℚ_[2] DyadicSqrtNegOne k) = 1 ∧
      totalDimension ℚ_[2] DyadicSqrtNegOne (traitVanishingQuotient ℚ_[2] DyadicSqrtNegOne k) = 2 ∧
      totalDimension ℚ_[2] DyadicSqrtNegOne (FDRep.ofShrink (Representation.leftRegular k
        (DyadicSqrtNegOne ≃ₐ[ℚ_[2]] DyadicSqrtNegOne))) = 3 := by
  simp [isTotallyRamified_iff_ramificationIndex_eq_finrank,
    DyadicSqrtNegOne.ramificationIndex_eq_two, QuadraticAlgebra.finrank_eq_two,
    DyadicSqrtNegOne.differentExponent_eq_two]

/-- Tame Deligne–Milnor witness on `ℚ₃(√3)/ℚ₃`: `R⁰Φ` has rank `1`, Swan `0`, `dimtot = 1`. -/
theorem triadicSqrtThree_traitVanishing_witness (k : Type*) [Field k] [CharZero k] :
    IsTotallyRamified ℚ_[3] TriadicSqrtThree ∧
      Module.finrank k (traitVanishingQuotient ℚ_[3] TriadicSqrtThree k) = 1 ∧
      LocalFieldsRamification.swanConductor ℚ_[3] TriadicSqrtThree
        (traitVanishingQuotient ℚ_[3] TriadicSqrtThree k) = 0 ∧
      totalDimension ℚ_[3] TriadicSqrtThree (traitVanishingQuotient ℚ_[3] TriadicSqrtThree k) = 1 ∧
      totalDimension ℚ_[3] TriadicSqrtThree (FDRep.ofShrink (Representation.leftRegular k
        (TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree))) = 2 := by
  simp [TriadicSqrtThree.isTotallyRamified, TriadicSqrtThree.ramificationIndex_eq_two,
    TriadicSqrtThree.differentExponent_eq_one]

/-- Model Artin–Schreier filtration on `Multiplicative (ZMod p)` (`G_i = ⊤` iff `i ≤ m`). -/
def artinSchreierFiltration (p m i : ℕ) : Subgroup (Multiplicative (ZMod p)) :=
  if i ≤ m then ⊤ else ⊥

/-- Definitional formula for `artinSchreierFiltration`. -/
theorem artinSchreierFiltration_def (p m i : ℕ) :
    artinSchreierFiltration p m i = if i ≤ m then ⊤ else ⊥ := (rfl)

@[simp, grind =] theorem artinSchreierFiltration_of_le (p m : ℕ) {i : ℕ} (hi : i ≤ m) :
    artinSchreierFiltration p m i = ⊤ := by
  rw [artinSchreierFiltration_def, ite_eq_left_iff]; exact fun h ↦ absurd hi h

@[simp, grind =] theorem artinSchreierFiltration_of_lt (p m : ℕ) {i : ℕ} (hi : m < i) :
    artinSchreierFiltration p m i = ⊥ := by
  rw [artinSchreierFiltration_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hi)

/-- `artinSchreierFiltration p m` is a `Representation.IsRamificationFiltration`. -/
theorem isRamificationFiltration_artinSchreierFiltration (p m : ℕ) :
    Representation.IsRamificationFiltration (artinSchreierFiltration p m) :=
  Representation.isRamificationFiltration_iff.mpr ⟨fun _ j hij ↦ by
    by_cases hj : j ≤ m
    · rw [artinSchreierFiltration_of_le p m (hij.trans hj), artinSchreierFiltration_of_le p m hj]
    · rw [artinSchreierFiltration_of_lt p m (not_le.mp hj)]; exact bot_le,
    m + 1, artinSchreierFiltration_of_lt p m (Nat.lt_succ_self m)⟩

/-- **Artin–Schreier Deligne–Milnor evaluation**: for degree-`p` totally ramified `L/K` with
`G_m = ⊤` and `G_{m+1} = ⊥`, `dim R⁰Φ = p - 1`, `sw(R⁰Φ) = (p - 1) * m`, and
`dimtot(R⁰Φ) = (p - 1) * (m + 1)`. -/
theorem artinSchreier_localField_traitVanishing_eq {K L : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [IsGalois K L]
    {p m : ℕ} (htr : IsTotallyRamified K L) (hfin : Module.finrank K L = p)
    (hm : lowerRamificationGroup K L m = ⊤) (hm1 : lowerRamificationGroup K L (m + 1 : ℕ) = ⊥)
    (k : Type*) [Field k] [CharZero k] :
    Module.finrank k (traitVanishingQuotient K L k) = p - 1 ∧
      LocalFieldsRamification.swanConductor K L (traitVanishingQuotient K L k) = (p - 1) * m ∧
      totalDimension K L (traitVanishingQuotient K L k) = (p - 1) * (m + 1) := by
  have hm0 := hm.trans ((lowerRamificationGroup_zero_eq_top_iff K L).mpr htr).symm
  have he := ((isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp htr).trans hfin
  have hdim : Module.finrank k (traitVanishingQuotient K L k) = p - 1 := by
    rw [finrank_traitVanishingQuotient, he, htr.inertiaDegree_eq_one, mul_one]
  have htot : totalDimension K L (traitVanishingQuotient K L k) = (p - 1) * (m + 1) := by
    rw [(totalDimension_rankPlusSwan_deligneMilnor K L k).2 htr |>.2.1,
      differentExponent_eq_of_lowerRamificationGroup_eq_at_zero_eq_bot K L hm0 hm1,
      natCard_lowerRamificationGroup_zero, he, mul_comm]
  have hsum := totalDimension_def K L (traitVanishingQuotient K L k)
  rw [hdim, htot] at hsum; have hmul : (p - 1) * (m + 1) = (p - 1) + (p - 1) * m := by ring
  exact ⟨hdim, by omega, htot⟩

private lemma addVal_eq_toNat_normalizedValuation_of_irreducible {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] {π : 𝒪[L]}
    (hπ : Irreducible π) {z : 𝒪[L]} (hz : (z : L) ≠ 0) {k : ℕ}
    (hk : (normalizedValuation L (Units.mk0 (z : L) hz)).toAdd = (k : ℤ)) :
    IsDiscreteValuationRing.addVal 𝒪[L] z = k := by
  obtain ⟨u, n, hu, hux⟩ := exists_eq_mul_zpow_of_irreducible hπ (Units.mk0 (z : L) hz)
  have hn : n = k := (hk.symm.trans <| by
    simpa [map_mul, (normalizedValuation_eq_one_iff u).mpr hu, normalizedValuation_irreducible hπ]
      using congrArg (fun x : Lˣ ↦ (normalizedValuation L x).toAdd) hux).symm
  subst hn
  have huO : (u : L) ∈ 𝒪[L] := (mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr
    (by rw [(normalizedValuation_eq_one_iff u).mpr hu, toAdd_one])
  have hu_unit : IsUnit (⟨(u : L), huO⟩ : 𝒪[L]) := by
    rw [isUnit_iff_normalizedValuationWithZero_eq_one]
    simpa [normalizedValuationWithZero_coe] using
      congrArg (fun x : Multiplicative ℤ ↦ (x : ℤᵐ⁰)) ((normalizedValuation_eq_one_iff u).mpr hu)
  rw [show z = ⟨(u : L), huO⟩ * π ^ k from Subtype.ext (by
      simpa [SubmonoidClass.coe_pow] using congrArg Units.val hux),
    IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu_unit,
    zero_add, IsDiscreteValuationRing.addVal_pow,
    TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr hπ, nsmul_eq_mul, mul_one]

private lemma zmod_cast_normalizedValuation_one {p : ℕ} [Fact (Nat.Prime p)] {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharP L p]
    {z : ZMod p} (hz : z ≠ 0) (hr0 : ZMod.castHom (dvd_rfl : p ∣ p) L z ≠ 0) :
    normalizedValuation L (Units.mk0 (ZMod.castHom (dvd_rfl : p ∣ p) L z) hr0) = 1 :=
  normalizedValuation_eq_one_of_isOfFinOrder <| isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt, Units.ext <| by
      simpa [map_pow] using
        congrArg (ZMod.castHom (dvd_rfl : p ∣ p) L) (ZMod.pow_card_sub_one_eq_one hz)⟩

private lemma laurent_not_mem_artinSchreier_range (p : ℕ) [Fact (Nat.Prime p)] {m : ℕ}
    (hm : 1 ≤ m) (hcop : m.Coprime p) (w : LaurentSeries (ZMod p)) :
    w ^ p - w ≠ HahnSeries.single (-(m : ℤ)) 1 := by
  classical
  have hp : p.Prime := Fact.out; intro hw; let u := HahnSeries.single (-(m : ℤ)) (1 : ZMod p)
  have hu_ne : u ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ZMod p) ≠ 0)
    (by simpa [u] using congrArg (fun f : LaurentSeries (ZMod p) ↦ f.coeff (-(m : ℤ))) h0)
  have hvu : (Valued.v u : ℤᵐ⁰) = WithZero.exp (m : ℤ) := by
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hu_ne, HahnSeries.order_single one_ne_zero,
      neg_neg]
  have hw_gt : (1 : ℤᵐ⁰) < Valued.v w := not_le.mp fun hw1 ↦ by
    have hsub := Valuation.map_sub_le (v := (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰))
      (by rw [map_pow]; exact pow_le_one' hw1 p) hw1
    rw [hw, hvu, ← WithZero.exp_zero, WithZero.exp_le_exp] at hsub; omega
  have hv_eq : Valued.v (w ^ p - w) = (Valued.v w) ^ p := by
    rw [Valuation.map_sub_eq_of_lt_left (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰)
      (by rw [map_pow]; exact lt_self_pow₀ hw_gt hp.one_lt), map_pow]
  rw [hw, hvu, TauCeti.LaurentSeries.valuation_eq_exp_neg_order (fun h0 ↦ by simp [h0] at hw_gt),
    ← WithZero.exp_nsmul] at hv_eq
  exact hp.not_dvd_one (by rw [← hcop]; exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp
    ⟨-w.order, by simpa [smul_eq_mul] using WithZero.exp_injective hv_eq⟩) dvd_rfl)

private lemma laurent_normalizedValuation_toAdd (F : Type*) [Field F] [Finite F]
    (z : LaurentSeries F) (hz : z ≠ 0) :
    (normalizedValuation (LaurentSeries F) (Units.mk0 z hz)).toAdd = z.order := by
  classical
  have hv_surj : Function.Surjective (Valued.v : Valuation (LaurentSeries F) ℤᵐ⁰) := fun γ ↦ by
    rcases eq_or_ne γ 0 with rfl | hγ
    · exact ⟨0, map_zero _⟩
    · obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp hγ
      have hne : HahnSeries.single (-Multiplicative.toAdd n) (1 : F) ≠ 0 := fun h0 ↦
        (one_ne_zero : (1 : F) ≠ 0) (by
          simpa using congrArg (fun g : LaurentSeries F ↦ g.coeff (-Multiplicative.toAdd n)) h0)
      exact ⟨_, by rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hne,
        HahnSeries.order_single one_ne_zero, neg_neg, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd, hn]⟩
  have h1 := Valuation.normalizedValuationWithZero_eq_inv_of_surjective
    (K := LaurentSeries F) (Valued.v : Valuation (LaurentSeries F) ℤᵐ⁰) hv_surj z
  change normalizedValuationWithZero (LaurentSeries F)
    ((Units.mk0 z hz : (LaurentSeries F)ˣ) : LaurentSeries F) = (Valued.v z)⁻¹ at h1
  rw [normalizedValuationWithZero_coe, TauCeti.LaurentSeries.valuation_eq_exp_neg_order hz,
    ← WithZero.exp_neg, neg_neg, WithZero.exp_eq_coe_ofAdd] at h1
  rw [WithZero.coe_inj.mp h1, toAdd_ofAdd]

private lemma artinSchreier_laurent_lowerIndex {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] {p m a : ℕ} [Fact (Nat.Prime p)] [CharP K p] [CharP L p] (hm : 1 ≤ m)
    {u : K} {y : L} {x₁L yL : Lˣ} {b : ℤ} {π : 𝒪[L]} (hy : y ^ p - y = algebraMap K L u)
    (hgen : K⟮y⟯ = ⊤) (hπ_irr : Irreducible π) (hadj : Algebra.adjoin 𝒪[K] {π} = ⊤)
    (hyL_coe : (yL : L) = y) (hπ_coe : (π : L) = (yL ^ a * x₁L ^ b : Lˣ))
    (hx₁σ : ∀ σ : L ≃ₐ[K] L, σ ((x₁L ^ b : Lˣ) : L) = ((x₁L ^ b : Lˣ) : L))
    (hyL_val : (normalizedValuation L yL).toAdd = -(m : ℤ))
    (hx₁L_val : (normalizedValuation L x₁L).toAdd = p)
    (ha_pos : 1 ≤ a) (ha_lt : a < p) (hb : -(a : ℤ) * (m : ℤ) + b * p = 1)
    {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) : TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ = (m + 1 : ℕ) := by
  classical
  let F := ZMod p; rw [TauCeti.IsLocalRing.lowerIndex_eq_addVal_of_adjoin_singleton_eq_top hadj σ]
  let c : F := (TauCeti.ArtinSchreier.translationHom hy σ).toAdd
  have hc_ne : c ≠ 0 := fun hc0 ↦ hσ <| TauCeti.ArtinSchreier.translationHom_injective hy hgen <|
    by rw [map_one]; exact Multiplicative.toAdd.injective (hc0.trans toAdd_one.symm)
  have hdiff_coe : ((σ • π - π : 𝒪[L]) : L) =
      ((y + (ZMod.cast c : L)) ^ a - y ^ a) * ((x₁L ^ b : Lˣ) : L) := by
    change σ (π : L) - (π : L) = _; rw [hπ_coe, Units.val_mul, Units.val_pow_eq_pow_val,
      hyL_coe, map_mul, map_pow, TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom hy σ,
      hx₁σ σ, ← sub_mul]
  have hbin : (y + (ZMod.cast c : L)) ^ a - y ^ a = (a : L) * (ZMod.cast c : L) * y ^ (a - 1) +
      ∑ j ∈ Finset.range (a - 1), (a.choose j : L) * y ^ j * (ZMod.cast c : L) ^ (a - j) := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, tsub_self, pow_zero,
      mul_one, mul_one, add_sub_cancel_right]
    conv_lhs => rw [show a = (a - 1) + 1 by omega, Finset.sum_range_succ]
    rw [show a - 1 + 1 - (a - 1) = 1 by omega, pow_one, Nat.choose_succ_self_right, add_comm]
    congr 1; · rw [Nat.sub_add_cancel ha_pos]; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.sub_add_cancel ha_pos]; ring
  have hmon_val : ∀ (j : ℕ) (r : F) (hr : r ≠ 0) (hL : ZMod.castHom (dvd_rfl : p ∣ p) L r ≠ 0)
      (x : Lˣ), x = Units.mk0 (ZMod.castHom (dvd_rfl : p ∣ p) L r) hL * (yL ^ j * x₁L ^ b) →
      (normalizedValuation L x).toAdd = -(j : ℤ) * m + b * p := fun j r hr hL x hx ↦ by
    rw [hx, map_mul, zmod_cast_normalizedValuation_one hr hL, one_mul, map_mul, map_pow, map_zpow,
      toAdd_mul, toAdd_pow, toAdd_zpow, nsmul_eq_mul, zsmul_eq_mul, Int.cast_id, hyL_val,
      hx₁L_val]; ring
  let lead := (a : L) * (ZMod.cast c : L) * y ^ (a - 1) * ((x₁L ^ b : Lˣ) : L)
  let err := ∑ j ∈ Finset.range (a - 1),
    ((a.choose j : L) * y ^ j * (ZMod.cast c : L) ^ (a - j)) * ((x₁L ^ b : Lˣ) : L)
  have hdiff_split : ((σ • π - π : 𝒪[L]) : L) = lead + err :=
    by rw [hdiff_coe, hbin, add_mul, Finset.sum_mul]
  have hac_ne : ((a : F) * c) ≠ 0 := mul_ne_zero (fun hd ↦ by
    rw [ZMod.natCast_eq_zero_iff] at hd; exact (Nat.le_of_dvd ha_pos hd).not_gt ha_lt) hc_ne
  have hacL_ne : ZMod.castHom (dvd_rfl : p ∣ p) L ((a : F) * c) ≠ 0 := fun h0 ↦
    hac_ne ((ZMod.castHom (dvd_rfl : p ∣ p) L).injective (by simpa using h0))
  have hcast_ac : (a : L) * (ZMod.cast c : L) = ZMod.castHom (dvd_rfl : p ∣ p) L ((a : F) * c) :=
    by rw [map_mul, map_natCast]; rfl
  have hlead_ne : lead ≠ 0 := by
    dsimp [lead]; rw [hcast_ac]
    exact mul_ne_zero (mul_ne_zero hacL_ne (pow_ne_zero _ (hyL_coe ▸ yL.ne_zero)))
      (Units.ne_zero _)
  let leadL := Units.mk0 lead hlead_ne
  have hlead_val : (normalizedValuation L leadL).toAdd = (m + 1 : ℤ) := by
    rw [hmon_val (a - 1) ((a : F) * c) hac_ne hacL_ne leadL (Units.ext <| by
        change lead = _; dsimp [lead]; rw [hcast_ac, hyL_coe, mul_assoc]; rfl),
      show ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 by omega]; linarith
  have herr_lt : valuation L err < valuation L lead := by
    have hpos_v : 0 < valuation L lead :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff (valuation L)).mpr hlead_ne)
    refine Valuation.map_sum_lt' (valuation L) hpos_v fun j hj ↦ ?_
    have hj_lt : j < a - 1 := Finset.mem_range.mp hj
    set term := ((a.choose j : L) * y ^ j * (ZMod.cast c : L) ^ (a - j)) * ((x₁L ^ b : Lˣ) : L)
    rcases eq_or_ne term 0 with h0 | hne
    · rw [h0, map_zero]; exact hpos_v
    · let z : F := (a.choose j : F) * c ^ (a - j)
      have hz_eq : ZMod.castHom (dvd_rfl : p ∣ p) L z =
          (a.choose j : L) * (ZMod.cast c : L) ^ (a - j) := by
        rw [map_mul, map_natCast, map_pow]; rfl
      have hcoeff_ne : ZMod.castHom (dvd_rfl : p ∣ p) L z ≠ 0 := fun h0 ↦ hne <| by
        dsimp [term]; rw [show (a.choose j : L) * y ^ j * (ZMod.cast c : L) ^ (a - j) =
          ZMod.castHom (dvd_rfl : p ∣ p) L z * y ^ j by rw [hz_eq]; ring, h0, zero_mul, zero_mul]
      let termL := Units.mk0 term hne
      have hterm_val := hmon_val j z (fun h0 ↦ hcoeff_ne (by rw [h0, map_zero])) hcoeff_ne termL
        (Units.ext <| by rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mul,
          Units.val_pow_eq_pow_val, hyL_coe, hz_eq]; dsimp [term]; ring)
      have hlt_add : (normalizedValuation L leadL).toAdd < (normalizedValuation L termL).toAdd := by
        rw [hlead_val, hterm_val, show -(j : ℤ) * m + b * p = 1 + ((a - j : ℕ) : ℤ) * m by
            rw [show ((a - j : ℕ) : ℤ) = (a : ℤ) - j by omega]; linarith]
        have h2 : (2 : ℤ) ≤ ((a - j : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ a - j)
        have hmul : (2 : ℤ) * m ≤ ((a - j : ℕ) : ℤ) * m :=
          mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg m)
        omega
      rw [lt_iff_not_ge]; change ¬ valuation L (leadL : L) ≤ valuation L (termL : L)
      rw [← toAdd_normalizedValuation_le_iff_valuation_le termL leadL]; exact hlt_add.not_ge
  have hdiff_ne : ((σ • π - π : 𝒪[L]) : L) ≠ 0 := fun h0 ↦
    (Valuation.ne_zero_iff (valuation L)).mpr hlead_ne <| by
      simpa [hdiff_split, Valuation.map_add_eq_of_lt_left _ herr_lt] using congrArg (valuation L) h0
  have hnv_diff : (normalizedValuation L (Units.mk0 ((σ • π - π : 𝒪[L]) : L) hdiff_ne)).toAdd =
      (m + 1 : ℤ) := by
    rw [← hlead_val, (toAdd_normalizedValuation_eq_iff_valuation_eq _ leadL).mpr (by
      rw [Units.val_mk0, Units.val_mk0, hdiff_split, Valuation.map_add_eq_of_lt_left _ herr_lt])]
  exact_mod_cast addVal_eq_toNat_normalizedValuation_of_irreducible hπ_irr hdiff_ne hnv_diff

/-- **Concrete Artin–Schreier local-field non-vacuity witness**: for prime `p` and `1 ≤ m`
coprime to `p`, there exists a degree-`p` totally ramified Galois local field extension `L/K` of
char `p` with `G_m = ⊤`, `G_{m+1} = ⊥`, and `dimtot(R⁰Φ) = (p - 1) * (m + 1)`. -/
theorem exists_artinSchreier_localField_witness (p : ℕ) [Fact (Nat.Prime p)] {m : ℕ}
    (hm : 1 ≤ m) (hcop : m.Coprime p) :
    ∃ (K L : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
      (_ : IsNonarchimedeanLocalField K) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : ValuativeExtension K L)
      (_ : Module.Finite K L) (_ : IsGalois K L),
      CharP K p ∧ IsTotallyRamified K L ∧ Module.finrank K L = p ∧
      LocalFieldsRamification.lowerRamificationGroup K L m = ⊤ ∧
      LocalFieldsRamification.lowerRamificationGroup K L (m + 1 : ℕ) = ⊥ ∧
      ∀ (k : Type*) [Field k] [CharZero k],
        totalDimension K L (traitVanishingQuotient K L k) = (p - 1) * (m + 1) := by
  classical
  have hp : p.Prime := Fact.out; let F := ZMod p; let K := LaurentSeries F
  have hcharK : CharP K p := charP_of_injective_ringHom (algebraMap F K).injective p
  have hsingle_ne : ∀ r : ℤ, HahnSeries.single r (1 : F) ≠ 0 := fun r h0 ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg (fun g : K ↦ g.coeff r) h0)
  let u := HahnSeries.single (-(m : ℤ)) (1 : F); have hu_ne := hsingle_ne (-(m : ℤ))
  have hu_as := laurent_not_mem_artinSchreier_range p hm hcop
  let f : K[X] := Polynomial.X ^ p - Polynomial.X - Polynomial.C u
  have hirr := TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C (K := K) p hu_as
  have : Fact (Irreducible f) := ⟨hirr⟩; let L := AdjoinRoot f; let y : L := AdjoinRoot.root f
  have hy : y ^ p - y = algebraMap K L u :=
    TauCeti.ArtinSchreier.root_pow_sub_root_of_dvd (R := K) (u := u) dvd_rfl
  have hgen : K⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top f
  have hfin : Module.Finite K L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hgal := TauCeti.ArtinSchreier.isGalois hy hgen
  have hdeg := TauCeti.ArtinSchreier.finrank_eq hy hgen hu_as
  let : ValuativeRel L := algebraicExtensionValuativeRel K L
  let : TopologicalSpace L := algebraicExtensionNormedFieldTopology K L
  have : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField K L
  have : ValuativeExtension K L := algebraicExtension_valuativeExtension K L
  let uK := Units.mk0 u hu_ne; let x₁ := HahnSeries.single (1 : ℤ) (1 : F)
  let x₁K := Units.mk0 x₁ (hsingle_ne 1)
  have huK_val : (normalizedValuation K uK).toAdd = -(m : ℤ) := by
    rw [laurent_normalizedValuation_toAdd F u hu_ne, HahnSeries.order_single one_ne_zero]
  have hx₁K_val : (normalizedValuation K x₁K).toAdd = 1 := by
    rw [laurent_normalizedValuation_toAdd F x₁ (hsingle_ne 1), HahnSeries.order_single one_ne_zero]
  have hy_ne : y ≠ 0 := fun h0 ↦ hu_ne ((algebraMap K L).injective <| by
    simpa [h0, zero_pow hp.ne_zero] using hy.symm)
  let yL := Units.mk0 y hy_ne
  have hyL_neg : (normalizedValuation L yL).toAdd < 0 := not_le.mp fun hle ↦ by
    have hyO : y ∈ 𝒪[L] := (mem_integer_iff_toAdd_normalizedValuation_nonneg yL).mpr hle
    have hsubO : y ^ p - y ∈ 𝒪[L] := sub_mem (pow_mem hyO p) hyO; rw [hy] at hsubO
    have hnn := (mem_integer_iff_toAdd_normalizedValuation_nonneg
      (Units.map (algebraMap K L : K →* L) uK)).mp hsubO
    rw [toAdd_normalizedValuation_algebraMap, huK_val] at hnn
    have hpos : (0 : ℤ) < ramificationIndex K L := by
      exact_mod_cast ramificationIndex_pos (K := K) (L := L)
    have hm1 : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  have hval_yp : valuation L y < valuation L (y ^ p) := lt_iff_not_ge.mpr <| by
    change ¬ valuation L ((yL ^ p : Lˣ) : L) ≤ valuation L (yL : L)
    rw [← toAdd_normalizedValuation_le_iff_valuation_le yL (yL ^ p), map_pow, toAdd_pow,
      nsmul_eq_mul]
    have hmul : (p : ℤ) * (normalizedValuation L yL).toAdd ≤ 2 * (normalizedValuation L yL).toAdd :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast hp.two_le) hyL_neg.le
    omega
  have hnv_yp : normalizedValuation L (yL ^ p) =
      normalizedValuation L (Units.map (algebraMap K L : K →* L) uK) :=
    Multiplicative.toAdd.injective <| (toAdd_normalizedValuation_eq_iff_valuation_eq _ _).mpr <| by
      change valuation L (y ^ p) = valuation L (algebraMap K L u)
      rw [← hy, Valuation.map_sub_eq_of_lt_left (valuation L) hval_yp]
  have he_eq : ramificationIndex K L = p := le_antisymm (by
      have hmul := ramificationIndex_mul_inertiaDegree K L; rw [hdeg] at hmul
      have hf : 1 ≤ inertiaDegree K L := inertiaDegree_pos (K := K) (L := L); nlinarith)
    (Nat.le_of_dvd (ramificationIndex_pos (K := K) (L := L))
      (dvd_ramificationIndex_of_normalizedValuation_pow_eq (K := K) (L := L) (α := yL) (x := uK)
        (q := p) (by rw [huK_val, Int.natAbs_neg, Int.natAbs_natCast]; exact hcop)
        (by simpa [map_pow] using hnv_yp)))
  have htr := (isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mpr (he_eq.trans hdeg.symm)
  have hyL_val : (normalizedValuation L yL).toAdd = -(m : ℤ) := mul_left_cancel₀
    (Nat.cast_ne_zero.mpr hp.ne_zero) <| by
      simpa [map_pow, toAdd_pow, nsmul_eq_mul, toAdd_normalizedValuation_algebraMap, he_eq,
        huK_val] using congrArg Multiplicative.toAdd hnv_yp
  have hm_unit : (-(m : F)) ≠ 0 := fun h0 ↦ hp.not_dvd_one <| by
    rw [neg_eq_zero, ZMod.natCast_eq_zero_iff] at h0; rw [← hcop]; exact Nat.dvd_gcd h0 dvd_rfl
  let a₀ : F := (-(m : F))⁻¹; let a : ℕ := a₀.val
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ inv_ne_zero hm_unit <|
    (ZMod.natCast_zmod_val a₀).symm.trans (by rw [show a₀.val = 0 from h0, Nat.cast_zero])
  obtain ⟨b, hb⟩ : ∃ b : ℤ, -(a : ℤ) * (m : ℤ) + b * p = 1 := by
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (-(a : ℤ) * (m : ℤ) - 1) p).mp <| by
      have hmul : (a : F) * (-(m : F)) = 1 := by rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hm_unit]
      push_cast; linear_combination hmul
    exact ⟨-c, by linarith⟩
  let x₁L := Units.map (algebraMap K L : K →* L) x₁K
  have hx₁L_val : (normalizedValuation L x₁L).toAdd = p := by
    rw [toAdd_normalizedValuation_algebraMap, he_eq, hx₁K_val, mul_one]
  let πL := yL ^ a * x₁L ^ b
  have hπL_val : (normalizedValuation L πL).toAdd = 1 := by
    rw [map_mul, map_pow, map_zpow, toAdd_mul, toAdd_pow, toAdd_zpow, nsmul_eq_mul, zsmul_eq_mul,
      Int.cast_id, hyL_val, hx₁L_val]; linarith
  let π : 𝒪[L] := ⟨(πL : L),
    (mem_integer_iff_toAdd_normalizedValuation_nonneg πL).mpr (by rw [hπL_val]; omega)⟩
  have hπ_irr : Irreducible π := by
    rw [← TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible]
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
    exact_mod_cast addVal_eq_toNat_normalizedValuation_of_irreducible hϖ πL.ne_zero (k := 1)
      (by simpa [π] using hπL_val)
  have hadj := htr.adjoin_eq_top_of_irreducible hπ_irr
  have hcharL : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  have hidx : ∀ σ : L ≃ₐ[K] L, σ ≠ 1 → TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ = (m + 1 : ℕ) :=
    fun σ hσ ↦ artinSchreier_laurent_lowerIndex hm hy hgen hπ_irr hadj rfl rfl (fun τ ↦ by
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀]; exact congrArg (· ^ b) (τ.commutes x₁))
      hyL_val hx₁L_val ha_pos (ZMod.val_lt a₀) hb hσ
  have hm_bot : LocalFieldsRamification.lowerRamificationGroup K L (m + 1 : ℕ) = ⊥ ∧
      LocalFieldsRamification.lowerRamificationGroup K L m = ⊤ :=
    ⟨eq_bot_iff.mpr fun σ hσ ↦ by_contra fun hne ↦ by
      rw [LocalFieldsRamification.mem_lowerRamificationGroup_iff_le_lowerIndex, hidx σ hne] at hσ
      exact absurd (by exact_mod_cast hσ : (((m + 1 : ℕ) : ℤ) + 1).toNat ≤ m + 1) (by omega),
    eq_top_iff.mpr fun σ _ ↦ (eq_or_ne σ 1).elim (fun h1 ↦ h1 ▸ Subgroup.one_mem _) fun h1 ↦ by
      rw [LocalFieldsRamification.mem_lowerRamificationGroup_iff_le_lowerIndex, hidx σ h1,
        show ((m : ℤ) + 1).toNat = m + 1 by omega]⟩
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hfin, hgal,
    hcharK, htr, hdeg, hm_bot.2, hm_bot.1,
    fun k _ _ ↦ (artinSchreier_localField_traitVanishing_eq htr hdeg hm_bot.2 hm_bot.1 k).2.2⟩

end ConcreteWitnesses
end AlgebraicGeometry.MilnorSwanCharacteristic
end
