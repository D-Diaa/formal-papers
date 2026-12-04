/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.LocalRing.CoefficientField

import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPowerSeries.Evaluation
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Equicharacteristic Regular Local Cohen Structure Theorem

This module proves the **equicharacteristic Cohen Structure Theorem for complete regular local
rings**, together with its `k`-algebra refinements over formally smooth, perfect, and
characteristic-zero coefficient fields:

1. **Injectivity from Krull dimension and equicharacteristic regular isomorphism**:
   * `IsRegularLocalRing.bijective_of_surjective_mvPowerSeries_residueField`: any surjective ring
     homomorphism from `MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R)` onto a
     regular local ring `R` is bijective, since both source and target are integral domains of equal
     finite Krull dimension `(maximalIdeal R).spanFinrank`.
   * `IsRegularLocalRing.exists_ringEquiv_mvPowerSeries_residueField` and
     `IsRegularLocalRing.nonempty_ringEquiv_mvPowerSeries_residueField`: every regular local ring
     `R` that is `maximalIdeal R`-adically complete and contains a field `k` admits a coefficient
     field `s : ResidueField R →+* R` and a local ring isomorphism
     `MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+* R` extending `s` on
     constants and mapping the coordinate indeterminates to a minimal generating set of
     `maximalIdeal R`.
2. **`k`-algebra refinements for formally smooth, perfect, and characteristic-zero bases**:
   * `IsRegularLocalRing.exists_algEquiv_mvPowerSeries_residueField_of_formallySmooth` and
     `IsRegularLocalRing.nonempty_algEquiv_mvPowerSeries_residueField_of_formallySmooth`: when
     `ResidueField R` is formally smooth over `k`, `TauCeti.residueFieldSection k R` upgrades the
     presentation to a `k`-algebra isomorphism `≃ₐ[k] R`.
   * `IsRegularLocalRing.exists_algEquiv_mvPowerSeries_residueField_of_perfectField`,
     `IsRegularLocalRing.exists_algEquiv_mvPowerSeries_residueField_of_charZero`, and
     `IsRegularLocalRing.nonempty_algEquiv_mvPowerSeries_residueField_of_charZero`: unconditional
     `k`-algebra isomorphisms whenever `k` is perfect (in particular, of characteristic zero).

## Main results

* `IsRegularLocalRing.bijective_of_surjective_mvPowerSeries_residueField`
* `IsRegularLocalRing.exists_ringEquiv_mvPowerSeries_residueField`
* `IsRegularLocalRing.nonempty_ringEquiv_mvPowerSeries_residueField`
* `IsRegularLocalRing.exists_algEquiv_mvPowerSeries_residueField_of_formallySmooth`
* `IsRegularLocalRing.nonempty_algEquiv_mvPowerSeries_residueField_of_formallySmooth`
* `IsRegularLocalRing.exists_algEquiv_mvPowerSeries_residueField_of_perfectField`
* `IsRegularLocalRing.exists_algEquiv_mvPowerSeries_residueField_of_charZero`
* `IsRegularLocalRing.nonempty_algEquiv_mvPowerSeries_residueField_of_charZero`

## References

* I. S. Cohen, *On the Structure and Ideal Theory of Complete Local Rings*,
  Trans. Amer. Math. Soc. 59 (1946), 54–106, doi:10.1090/s0002-9947-1946-0016094-3.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  ISBN 978-0-521-36764-6, doi:10.1017/cbo9781139171762.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995,
  ISBN 978-0-387-94268-1, doi:10.1007/978-1-4612-5350-1.
-/

public section

open IsLocalRing

namespace IsRegularLocalRing

universe u v

section SurjectiveBijective

private lemma residue_apply_eq_constantCoeff
    {R : Type u} [CommRing R] [IsLocalRing R] {σ : Type*} [Finite σ]
    {φ : MvPowerSeries σ (ResidueField R) →+* R}
    {s : ResidueField R →+* R} (hs : ∀ a, residue R (s a) = a)
    (hC : φ.comp MvPowerSeries.C = s)
    (hX : Ideal.span (Set.range fun i ↦ φ (MvPowerSeries.X i)) = maximalIdeal R)
    (f : MvPowerSeries σ (ResidueField R)) :
    residue R (φ f) = MvPowerSeries.constantCoeff f := by
  let c := MvPowerSeries.constantCoeff f
  let g := f - MvPowerSeries.C c
  have hg_ker : g ∈ RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := ResidueField R)) := by
    rw [RingHom.mem_ker, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  rw [MvPowerSeries.ker_constantCoeff_eq_span_range_X] at hg_ker
  have hφg_mem : φ g ∈ maximalIdeal R := by
    have hmap : φ g ∈ (Ideal.span (Set.range (MvPowerSeries.X (σ := σ) (R := ResidueField R)))).map
        φ :=
      Ideal.mem_map_of_mem φ hg_ker
    rw [Ideal.map_span, ← Set.range_comp] at hmap
    exact hX ▸ hmap
  have hφg_res : residue R (φ g) = 0 := by
    change Ideal.Quotient.mk (maximalIdeal R) (φ g) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hφg_mem
  have hf_split : f = MvPowerSeries.C c + g := (add_sub_cancel (MvPowerSeries.C c) f).symm
  conv_lhs => rw [hf_split]
  rw [map_add, map_add, hφg_res, add_zero]
  have hCc : φ (MvPowerSeries.C c) = s c := RingHom.congr_fun hC c
  rw [hCc, hs c]

/-- Any surjective ring homomorphism from `MvPowerSeries (Fin (maximalIdeal R).spanFinrank)`
over `ResidueField R` onto a regular local ring `R` is bijective: both rings are integral domains
of equal finite Krull dimension `(maximalIdeal R).spanFinrank`. -/
theorem bijective_of_surjective_mvPowerSeries_residueField
    {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (φ : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R)
    (hφ : Function.Surjective φ) :
    Function.Bijective φ := by
  let d := (maximalIdeal R).spanFinrank
  let A := MvPowerSeries (Fin d) (ResidueField R)
  have : IsRegularLocalRing A := MvPowerSeries.isRegularLocalRing_fin d (ResidueField R)
  have : IsDomain A := TauCeti.IsRegularLocalRing.isDomain
  have hker_eq : RingHom.ker φ = ⊥ := by
    by_contra hne
    have hlt : (⊥ : Ideal A) < RingHom.ker φ := bot_lt_iff_ne_bot.mpr hne
    have hdrop := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
    have hdim_ker : ringKrullDim (A ⧸ RingHom.ker φ) = (d : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ),
        ← IsRegularLocalRing.spanFinrank_maximalIdeal]
    have hdim_bot : ringKrullDim (A ⧸ (⊥ : Ideal A)) = (d : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A),
        MvPowerSeries.ringKrullDim_fin_of_field (ResidueField R) d]
    rw [hdim_ker, hdim_bot] at hdrop
    have hle : d + 1 ≤ d := by exact_mod_cast hdrop
    omega
  exact ⟨(RingHom.injective_iff_ker_eq_bot φ).mpr hker_eq, hφ⟩

end SurjectiveBijective

section EquicharCohenRing

/-- **Equicharacteristic Cohen Structure Theorem (ring isomorphism form)**: every complete regular
local ring `R` containing a field `k` admits a coefficient-field section `s : ResidueField R →+* R`
and a ring isomorphism
`e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+* R` such that `e`
restricts to `s` on constants, maps the coordinate indeterminates to a minimal generating family of
`maximalIdeal R`, intertwines `MvPowerSeries.constantCoeff` with `residue R`, and satisfies
`IsLocalHom` in both directions. -/
theorem exists_ringEquiv_mvPowerSeries_residueField
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (k : Type v) [Field k] [Algebra k R] :
    ∃ (s : ResidueField R →+* R)
      (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+* R),
      (∀ a, residue R (s a) = a) ∧
      (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R).comp
        MvPowerSeries.C = s ∧
      Ideal.span (Set.range fun i ↦ e (MvPowerSeries.X i)) = maximalIdeal R ∧
      (∀ f, residue R (e f) = MvPowerSeries.constantCoeff f) ∧
      IsLocalHom
        (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R) ∧
      IsLocalHom
        (e.symm : R →+* MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R)) := by
  obtain ⟨s, hs, φ, hφ, hC, hX⟩ := TauCeti.exists_surjective_mvPowerSeries_spanFinrank k R
    (maximalIdeal R).fg_of_isNoetherianRing
  have hbij : Function.Bijective φ := bijective_of_surjective_mvPowerSeries_residueField φ hφ
  let e := RingEquiv.ofBijective φ hbij
  have he_coe : (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R) =
      φ := rfl
  refine ⟨s, e, hs, by simpa [he_coe] using hC, hX, fun f ↦ ?_,
    e.surjective.isLocalHom, e.symm.surjective.isLocalHom⟩
  exact residue_apply_eq_constantCoeff hs hC hX f

/-- **Equicharacteristic Cohen Structure Theorem (nonempty ring isomorphism)**: every complete
regular local ring `R` containing a field `k` is isomorphic as a ring to the multivariate formal
power series ring `MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R)`. -/
theorem nonempty_ringEquiv_mvPowerSeries_residueField
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (k : Type v) [Field k] [Algebra k R] :
    Nonempty (MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+* R) :=
  let ⟨_, e, _⟩ := exists_ringEquiv_mvPowerSeries_residueField R k
  ⟨e⟩

end EquicharCohenRing

section EquicharCohenAlgebra

/-- **Equicharacteristic Cohen Structure Theorem (`k`-algebra isomorphism for formally smooth
residue field)**: if `R` is a complete regular local `k`-algebra over a field `k` such that
`ResidueField R` is formally smooth over `k`, then the canonical `k`-algebra coefficient section
`TauCeti.residueFieldSection k R` extends to a `k`-algebra isomorphism
`e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃ₐ[k] R`. -/
theorem exists_algEquiv_mvPowerSeries_residueField_of_formallySmooth
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (k : Type v) [Field k] [Algebra k R] [Algebra.FormallySmooth k (ResidueField R)] :
    ∃ e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃ₐ[k] R,
      (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R).comp
          MvPowerSeries.C =
        (TauCeti.residueFieldSection k R).toRingHom ∧
      Ideal.span (Set.range fun i ↦ e (MvPowerSeries.X i)) = maximalIdeal R ∧
      (∀ f, residue R (e f) = MvPowerSeries.constantCoeff f) ∧
      IsLocalHom
        (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R) ∧
      IsLocalHom
        (e.symm : R →+* MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R)) := by
  let d := (maximalIdeal R).spanFinrank
  obtain ⟨x, hx⟩ :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
      (maximalIdeal R).fg_of_isNoetherianRing d).mp le_rfl
  let s : ResidueField R →ₐ[k] R := TauCeti.residueFieldSection k R
  have hs : ∀ a, residue R (s a) = a := TauCeti.residue_residueFieldSection k R
  obtain ⟨φ, hφ, hC, hX⟩ := MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete
    s.toRingHom (fun a ↦ ⟨a, hs a⟩) x hx
  have hbij : Function.Bijective φ := bijective_of_surjective_mvPowerSeries_residueField φ hφ
  let eRing := RingEquiv.ofBijective φ hbij
  let e : MvPowerSeries (Fin d) (ResidueField R) ≃ₐ[k] R :=
    { eRing with
      commutes' := fun c ↦ by
        change φ (algebraMap k (MvPowerSeries (Fin d) (ResidueField R)) c) = algebraMap k R c
        rw [MvPowerSeries.algebraMap_apply]
        exact (RingHom.congr_fun hC (algebraMap k (ResidueField R) c)).trans (s.commutes c) }
  have he_coe : (e : MvPowerSeries (Fin d) (ResidueField R) →+* R) = φ := rfl
  have hX_span : Ideal.span (Set.range fun i ↦ e (MvPowerSeries.X i)) = maximalIdeal R := by
    change Ideal.span (Set.range fun i ↦ φ (MvPowerSeries.X i)) = maximalIdeal R
    rwa [funext hX]
  refine ⟨e, by simpa [he_coe] using hC, hX_span, fun f ↦ ?_,
    e.surjective.isLocalHom, e.symm.surjective.isLocalHom⟩
  exact residue_apply_eq_constantCoeff hs hC hX_span f

/-- **Equicharacteristic Cohen Structure Theorem (nonempty `k`-algebra isomorphism for formally
smooth residue field)**: when `R` is a complete regular local `k`-algebra over a field `k` with
`Algebra.FormallySmooth k (ResidueField R)`, `MvPowerSeries (Fin (maximalIdeal R).spanFinrank)
(ResidueField R)` is isomorphic to `R` as a `k`-algebra. -/
theorem nonempty_algEquiv_mvPowerSeries_residueField_of_formallySmooth
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (k : Type v) [Field k] [Algebra k R] [Algebra.FormallySmooth k (ResidueField R)] :
    Nonempty (MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃ₐ[k] R) :=
  let ⟨e, _⟩ := exists_algEquiv_mvPowerSeries_residueField_of_formallySmooth R k
  ⟨e⟩

/-- **Equicharacteristic Cohen Structure Theorem over a perfect field**: when `k` is a perfect field
(`PerfectField k`), `ResidueField R` is automatically formally smooth over `k`, so any complete
regular local `k`-algebra `R` admits a `k`-algebra isomorphism
`MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃ₐ[k] R`. -/
theorem exists_algEquiv_mvPowerSeries_residueField_of_perfectField
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (k : Type v) [Field k] [PerfectField k] [Algebra k R] :
    ∃ e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃ₐ[k] R,
      (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R).comp
          MvPowerSeries.C =
        (TauCeti.residueFieldSection k R).toRingHom ∧
      Ideal.span (Set.range fun i ↦ e (MvPowerSeries.X i)) = maximalIdeal R ∧
      (∀ f, residue R (e f) = MvPowerSeries.constantCoeff f) ∧
      IsLocalHom
        (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R) ∧
      IsLocalHom
        (e.symm : R →+* MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R)) :=
  have : Algebra.FormallySmooth k (ResidueField R) := TauCeti.formallySmooth_of_perfectField
  exists_algEquiv_mvPowerSeries_residueField_of_formallySmooth R k

/-- **Equicharacteristic Cohen Structure Theorem in characteristic zero**: any complete regular
local ring `R` containing a field `k` of characteristic zero (`CharZero k`) admits a `k`-algebra
isomorphism `MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃ₐ[k] R` extending
`TauCeti.residueFieldSection k R` on constants. -/
theorem exists_algEquiv_mvPowerSeries_residueField_of_charZero
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (k : Type v) [Field k] [CharZero k] [Algebra k R] :
    ∃ e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃ₐ[k] R,
      (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R).comp
          MvPowerSeries.C =
        (TauCeti.residueFieldSection k R).toRingHom ∧
      Ideal.span (Set.range fun i ↦ e (MvPowerSeries.X i)) = maximalIdeal R ∧
      (∀ f, residue R (e f) = MvPowerSeries.constantCoeff f) ∧
      IsLocalHom
        (e : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R) ∧
      IsLocalHom
        (e.symm : R →+* MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R)) :=
  exists_algEquiv_mvPowerSeries_residueField_of_perfectField R k

/-- **Equicharacteristic Cohen Structure Theorem in characteristic zero (nonempty `k`-algebra
isomorphism)**: any complete regular local `k`-algebra `R` over a field `k` of characteristic zero
is `k`-algebra isomorphic to `MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R)`. -/
theorem nonempty_algEquiv_mvPowerSeries_residueField_of_charZero
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (k : Type v) [Field k] [CharZero k] [Algebra k R] :
    Nonempty (MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃ₐ[k] R) :=
  let ⟨e, _⟩ := exists_algEquiv_mvPowerSeries_residueField_of_charZero R k
  ⟨e⟩

end EquicharCohenAlgebra

end IsRegularLocalRing

end
