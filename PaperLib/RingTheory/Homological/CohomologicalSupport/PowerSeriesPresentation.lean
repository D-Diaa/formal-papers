/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Regular Local Ring Structure of Multivariate Formal Power Series

For a finite variable type `σ`, this module establishes the presentation of the maximal ideal and
regularity of `MvPowerSeries σ R` directly from `Mathlib` and `TauCeti`:

1. `PaperLib.CohomologicalSupport.mvPowerSeries_X_mem_maximalIdeal`: every variable
   `MvPowerSeries.X s` lies in `IsLocalRing.maximalIdeal (MvPowerSeries σ R)` over any commutative
   local ring `R`.
2. `PaperLib.CohomologicalSupport.mvPowerSeries_ker_constantCoeff_eq_span_range_X`: over any
   commutative ring `R`, `RingHom.ker MvPowerSeries.constantCoeff` equals
   `Ideal.span (Set.range X)`.
3. `PaperLib.CohomologicalSupport.mvPowerSeries_maximalIdeal_eq_span_range_X`: over a field `k`,
   `IsLocalRing.maximalIdeal (MvPowerSeries σ k)` equals `Ideal.span (Set.range X)`.
4. `PaperLib.CohomologicalSupport.mvPowerSeries_isRegularLocalRing` and
   `PaperLib.CohomologicalSupport.mvPowerSeries_isRegularLocalRing_of_field`: over any regular
   local ring `R` (and in particular any field `k`), `MvPowerSeries σ R` is a regular local ring
   (`IsRegularLocalRing`), proved inductively via `MvPowerSeries.finSuccEquiv` and
   `TauCeti.PowerSeries.isRegularLocalRing`.

## Main declarations

* `PaperLib.CohomologicalSupport.mvPowerSeries_X_mem_maximalIdeal`
* `PaperLib.CohomologicalSupport.mvPowerSeries_ker_constantCoeff_eq_span_range_X`
* `PaperLib.CohomologicalSupport.mvPowerSeries_maximalIdeal_eq_span_range_X`
* `PaperLib.CohomologicalSupport.mvPowerSeries_isRegularLocalRing`
* `PaperLib.CohomologicalSupport.mvPowerSeries_isRegularLocalRing_of_field`

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press (1998), ISBN 0-521-56674-6.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  ISBN 9781139171762, doi:10.1017/CBO9781139171762.
-/

public section

namespace PaperLib.CohomologicalSupport

open IsLocalRing

/-- Over any local commutative ring `R`, every variable `MvPowerSeries.X s` lies in the maximal
ideal of `MvPowerSeries σ R`. -/
theorem mvPowerSeries_X_mem_maximalIdeal {R σ : Type*} [CommRing R] [IsLocalRing R] (s : σ) :
    (MvPowerSeries.X s : MvPowerSeries σ R) ∈ maximalIdeal (MvPowerSeries σ R) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    MvPowerSeries.constantCoeff_X]
  exact not_isUnit_zero

private lemma mvPowerSeries_constantCoeff_finSuccEquiv {R : Type*} [CommRing R] (n : ℕ)
    (φ : MvPowerSeries (Fin (n + 1)) R) :
    MvPowerSeries.constantCoeff (PowerSeries.constantCoeff (MvPowerSeries.finSuccEquiv R n φ)) =
      MvPowerSeries.constantCoeff φ := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_coeff_finSuccEquiv, Finsupp.cons_zero_zero]

private lemma mvPowerSeries_ker_constantCoeff_fin (R : Type*) [CommRing R] :
    ∀ n : ℕ,
      RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) R →+* R) =
        Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R))
  | 0 => by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i)
    intro φ hφ
    have h0 : φ = 0 := (MvPowerSeries.isEmptyEquiv (Fin 0) R).injective <| by
      simpa [MvPowerSeries.isEmptyEquiv] using RingHom.mem_ker.mp hφ
    rw [h0]
    exact Ideal.zero_mem _
  | n + 1 => by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · intro φ hφ
      let e := (MvPowerSeries.finSuccEquiv R n).toRingEquiv
      let J : Ideal (MvPowerSeries (Fin (n + 1)) R) :=
        Ideal.span (Set.range (MvPowerSeries.X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R))
      have hc : PowerSeries.constantCoeff (e φ) ∈
          RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) R →+* R) := by
        rw [RingHom.mem_ker]
        change MvPowerSeries.constantCoeff
          (PowerSeries.constantCoeff (MvPowerSeries.finSuccEquiv R n φ)) = 0
        rw [mvPowerSeries_constantCoeff_finSuccEquiv]
        exact RingHom.mem_ker.mp hφ
      rw [mvPowerSeries_ker_constantCoeff_fin R n] at hc
      have hX_map :
          (PowerSeries.X : PowerSeries (MvPowerSeries (Fin n) R)) ∈ J.map e.toRingHom := by
        rw [← MvPowerSeries.finSuccEquiv_X_zero]
        exact Ideal.mem_map_of_mem e.toRingHom (Ideal.subset_span ⟨0, rfl⟩)
      have hC_map : Ideal.map PowerSeries.C
          (Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R))) ≤
            J.map e.toRingHom := by
        rw [Ideal.map_span]
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        change PowerSeries.C (MvPowerSeries.X j) ∈ J.map e.toRingHom
        rw [← MvPowerSeries.finSuccEquiv_X_succ (R := R) j]
        exact Ideal.mem_map_of_mem e.toRingHom (Ideal.subset_span ⟨j.succ, rfl⟩)
      have htail : e φ - PowerSeries.C (PowerSeries.constantCoeff (e φ)) ∈
          RingHom.ker (PowerSeries.constantCoeff : PowerSeries (MvPowerSeries (Fin n) R) →+* _)
            := by
        rw [RingHom.mem_ker, map_sub, PowerSeries.constantCoeff_C, sub_self]
      rw [PowerSeries.ker_constantCoeff, Ideal.mem_span_singleton] at htail
      obtain ⟨g, hg⟩ := htail
      have he_mem : e φ ∈ J.map e.toRingHom := by
        have hdecomp : e φ = PowerSeries.C (PowerSeries.constantCoeff (e φ)) +
            PowerSeries.X * g := by
          rw [← hg]; ring
        rw [hdecomp]
        exact Ideal.add_mem _ (hC_map (Ideal.mem_map_of_mem _ hc)) (Ideal.mul_mem_right g _ hX_map)
      have hback := Ideal.mem_map_of_mem e.symm.toRingHom he_mem
      rw [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id] at hback
      simpa [e] using hback
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

/-- Over any commutative ring `R` and finite variable type `σ`, the kernel of
`MvPowerSeries.constantCoeff` is generated by the variables `MvPowerSeries.X s`. -/
theorem mvPowerSeries_ker_constantCoeff_eq_span_range_X (R σ : Type*) [CommRing R] [Finite σ] :
    RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries σ R →+* R) =
      Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) := by
  cases nonempty_fintype σ
  let eqv := Fintype.equivFin σ
  let e : MvPowerSeries σ R ≃+* MvPowerSeries (Fin (Fintype.card σ)) R :=
    (MvPowerSeries.renameEquiv R eqv).toRingEquiv
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro φ hφ
    have hker_e : e φ ∈ RingHom.ker
        (MvPowerSeries.constantCoeff : MvPowerSeries (Fin (Fintype.card σ)) R →+* R) := by
      rw [RingHom.mem_ker] at hφ ⊢
      simpa [e, MvPowerSeries.constantCoeff_rename] using hφ
    rw [mvPowerSeries_ker_constantCoeff_fin R (Fintype.card σ)] at hker_e
    have hmap : Ideal.span (Set.range (MvPowerSeries.X : Fin (Fintype.card σ) → _)) =
        (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))).map e.toRingHom := by
      rw [Ideal.map_span]
      congr 1
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨MvPowerSeries.X (eqv.symm i), ⟨eqv.symm i, rfl⟩, ?_⟩
        change MvPowerSeries.rename eqv (MvPowerSeries.X (eqv.symm i)) = MvPowerSeries.X i
        simp [MvPowerSeries.rename_X]
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        refine ⟨eqv s, ?_⟩
        change MvPowerSeries.X (eqv s) = MvPowerSeries.rename eqv (MvPowerSeries.X s)
        simp [MvPowerSeries.rename_X]
    rw [hmap] at hker_e
    have hback := Ideal.mem_map_of_mem e.symm.toRingHom hker_e
    rw [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id] at hback
    simpa [e] using hback
  · rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

/-- Over a field `k` and finite variable type `σ`, the maximal ideal of `MvPowerSeries σ k` is
generated by the variables `MvPowerSeries.X s`. -/
theorem mvPowerSeries_maximalIdeal_eq_span_range_X (k σ : Type*) [Field k] [Finite σ] :
    maximalIdeal (MvPowerSeries σ k) =
      Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ k)) := by
  rw [← mvPowerSeries_ker_constantCoeff_eq_span_range_X k σ]
  ext φ
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    RingHom.mem_ker, isUnit_iff_ne_zero, not_not]

private lemma mvPowerSeries_isRegularLocalRing_fin (R : Type*) [CommRing R]
    [IsRegularLocalRing R] :
    ∀ n : ℕ, IsRegularLocalRing (MvPowerSeries (Fin n) R)
  | 0 => IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv.symm
  | n + 1 => by
    let _ := mvPowerSeries_isRegularLocalRing_fin R n
    have _ : IsRegularLocalRing (PowerSeries (MvPowerSeries (Fin n) R)) :=
      TauCeti.PowerSeries.isRegularLocalRing
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv R n).toRingEquiv.symm

/-- Over any regular local ring `R` and finite variable type `σ`, `MvPowerSeries σ R` is a
regular local ring. -/
theorem mvPowerSeries_isRegularLocalRing (R σ : Type*) [CommRing R] [IsRegularLocalRing R]
    [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ R) := by
  cases nonempty_fintype σ
  let _ := mvPowerSeries_isRegularLocalRing_fin R (Fintype.card σ)
  exact IsRegularLocalRing.of_ringEquiv
    (MvPowerSeries.renameEquiv R (Fintype.equivFin σ)).toRingEquiv.symm

/-- Over a field `k` and finite variable type `σ`, `MvPowerSeries σ k` is a regular local ring.
-/
theorem mvPowerSeries_isRegularLocalRing_of_field (k σ : Type*) [Field k] [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ k) :=
  mvPowerSeries_isRegularLocalRing k σ

end PaperLib.CohomologicalSupport
