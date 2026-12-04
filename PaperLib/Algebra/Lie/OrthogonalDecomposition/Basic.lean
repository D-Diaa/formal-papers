/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.GeneralLinear.Finrank
public import TauCeti.Algebra.Lie.Pi

import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.Subalgebra.Cartan

/-!
# Abelian Cartan Subalgebras and Orthogonal Decompositions (ODAC)

This module develops the general theory of abelian Cartan subalgebras and orthogonal
decompositions into abelian Cartan subalgebras (ODAC) for finite-rank free Lie algebras over
arbitrary commutative rings, together with the coordinate-projection and Killing-form theory of
direct products of Lie algebras over finite product rings `∀ i, R i`.

## Main definitions

* `PaperLib.LieSubalgebra.IsAbelianCartan`: predicate that a Lie subalgebra is both abelian and a
  Cartan subalgebra.
* `PaperLib.LieAlgebra.IsODAC`, `PaperLib.LieAlgebra.HasODACOfCard`,
  `PaperLib.LieAlgebra.HasODAC`: orthogonal decompositions into abelian Cartan subalgebras with
  respect to the Killing form on finite-rank free Lie algebras.
* `PaperLib.LieAlgebra.Pi.instLieAlgebraPi`: componentwise `LieAlgebra` structure on `∀ i, L i`
  over the product ring `∀ i, R i`.
* `PaperLib.LieSubalgebra.projPi`, `PaperLib.LieSubalgebra.piPi`: coordinate projections and
  products of Lie subalgebras over product rings.
* `PaperLib.Module.Basis.piPi`: uniform product basis of `∀ i, L i` over `∀ i, R i`.

## Main results

* `PaperLib.LieSubalgebra.isAbelianCartan_iff_isLieAbelian_and_normalizer_eq`,
  `PaperLib.LieSubalgebra.IsCartanSubalgebra.center_le`,
  `PaperLib.LieSubalgebra.isAbelianCartan_map_lieEquiv_iff`,
  `PaperLib.LieSubalgebra.eq_top_of_isAbelianCartan_of_isLieAbelian`: structural properties of
  abelian Cartan subalgebras.
* `PaperLib.LieAlgebra.hasODACOfCard_one_iff_isLieAbelian`,
  `PaperLib.LieAlgebra.hasODACOfCard_iff_eq_one_of_isLieAbelian`,
  `PaperLib.LieAlgebra.not_hasODAC_of_center_ne_bot_of_not_isLieAbelian`: abelian characterization
  and center obstruction to ODAC existence.
* `PaperLib.LieAlgebra.killingForm_pi_apply`, `PaperLib.LieAlgebra.isODAC_projPi`,
  `PaperLib.LieAlgebra.isODAC_piPi_iff`, `PaperLib.LieAlgebra.hasODACOfCard_pi_iff`,
  `PaperLib.LieAlgebra.hasODAC_pi_iff`: product Killing-form splitting and sharp product ODAC
  characterizations.
* `PaperLib.LieAlgebra.SpecialLinear.hasODACOfCard_sl_fin_two_zmod_three`,
  `PaperLib.LieAlgebra.SpecialLinear.not_hasODAC_sl_fin_two_zmod_two`: positive (`sl₂(ℤ/3ℤ)`) and
  negative (`sl₂(ℤ/2ℤ)`) ODAC examples.

## References

* A. I. Kostrikin and P. H. Tiep, *Orthogonal Decompositions and Integral Lattices*, De Gruyter
  Expositions in Mathematics 15, De Gruyter, 1994, doi:10.1515/9783110901757.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics 9, Springer, 1972, doi:10.1007/978-1-4612-6398-2.
* N. Bourbaki, *Lie Groups and Lie Algebras: Chapters 1–3*, Springer, 1989.
-/

public section

open scoped DirectSum

/-! ### Abelian Cartan subalgebras -/

namespace PaperLib.LieSubalgebra

open _root_.LieSubalgebra

section AbelianCartan

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A Lie subalgebra `H` is an *abelian Cartan subalgebra* if it is both abelian and a Cartan
subalgebra. -/
def IsAbelianCartan (H : LieSubalgebra R L) : Prop :=
  IsLieAbelian H ∧ H.IsCartanSubalgebra

theorem isAbelianCartan_def (H : LieSubalgebra R L) :
    IsAbelianCartan H = (IsLieAbelian H ∧ H.IsCartanSubalgebra) := by
  rfl

@[grind =]
theorem isAbelianCartan_iff (H : LieSubalgebra R L) :
    IsAbelianCartan H ↔ IsLieAbelian H ∧ H.IsCartanSubalgebra :=
  Iff.rfl

/-- Since every abelian Lie algebra is nilpotent, a Lie subalgebra is an abelian Cartan subalgebra
if and only if it is abelian and self-normalizing. -/
theorem isAbelianCartan_iff_isLieAbelian_and_normalizer_eq (H : LieSubalgebra R L) :
    IsAbelianCartan H ↔ IsLieAbelian H ∧ H.normalizer = H :=
  ⟨fun ⟨hab, hC⟩ ↦ ⟨hab, hC.self_normalizing⟩, fun ⟨hab, hnorm⟩ ↦ ⟨hab, ⟨inferInstance, hnorm⟩⟩⟩

theorem IsAbelianCartan.isLieAbelian {H : LieSubalgebra R L} (hH : IsAbelianCartan H) :
    IsLieAbelian H :=
  hH.1

theorem IsAbelianCartan.isCartanSubalgebra {H : LieSubalgebra R L} (hH : IsAbelianCartan H) :
    H.IsCartanSubalgebra :=
  hH.2

theorem IsAbelianCartan.normalizer_eq_self {H : LieSubalgebra R L} (hH : IsAbelianCartan H) :
    H.normalizer = H :=
  hH.2.self_normalizing

/-- Every Cartan subalgebra of `L` contains the center of `L`. -/
theorem IsCartanSubalgebra.center_le {H : LieSubalgebra R L} (hH : H.IsCartanSubalgebra) :
    (_root_.LieAlgebra.center R L : LieSubalgebra R L) ≤ H := by
  intro z hz
  rw [← hH.self_normalizing, H.mem_normalizer_iff]
  intro y _
  have hzy : ⁅z, y⁆ = 0 := by
    rw [← lie_skew, neg_eq_zero]
    exact (LieModule.mem_maxTrivSubmodule R L L z).mp hz y
  rw [hzy]
  exact H.zero_mem

/-- Every abelian Cartan subalgebra of `L` contains the center of `L`. -/
theorem IsAbelianCartan.center_le {H : LieSubalgebra R L} (hH : IsAbelianCartan H) :
    (_root_.LieAlgebra.center R L : LieSubalgebra R L) ≤ H :=
  IsCartanSubalgebra.center_le hH.isCartanSubalgebra

/-- Lie algebra equivalences preserve and reflect abelian Cartan subalgebras. -/
theorem isAbelianCartan_map_lieEquiv_iff (e : L ≃ₗ⁅R⁆ L') (H : LieSubalgebra R L) :
    IsAbelianCartan (H.map (e : L →ₗ⁅R⁆ L')) ↔ IsAbelianCartan H := by
  rw [isAbelianCartan_iff, isAbelianCartan_iff,
    (lie_abelian_iff_equiv_lie_abelian (e.lieSubalgebraMap H)).symm,
    isCartanSubalgebra_map_lieEquiv_iff]

/-- The whole Lie algebra `⊤` is an abelian Cartan subalgebra if and only if `L` is abelian. -/
theorem isAbelianCartan_top_iff_isLieAbelian :
    IsAbelianCartan (⊤ : LieSubalgebra R L) ↔ IsLieAbelian L := by
  rw [isAbelianCartan_iff_isLieAbelian_and_normalizer_eq]
  have hnorm : (⊤ : LieSubalgebra R L).normalizer = ⊤ :=
    top_unique (_root_.LieSubalgebra.le_normalizer ⊤)
  refine ⟨fun ⟨hab, _⟩ ↦ ⟨fun x y ↦ ?_⟩, fun hab ↦ ⟨?_, hnorm⟩⟩
  · have h := hab.trivial ⟨x, trivial⟩ ⟨y, trivial⟩
    simpa [Subtype.ext_iff] using h
  · exact ⟨fun x y ↦ Subtype.ext (hab.trivial x.1 y.1)⟩

/-- Every abelian Cartan subalgebra of an abelian Lie algebra is the whole algebra `⊤`. -/
theorem eq_top_of_isAbelianCartan_of_isLieAbelian [IsLieAbelian L] {H : LieSubalgebra R L}
    (hH : IsAbelianCartan H) : H = ⊤ := by
  refine top_unique ?_
  have hc : (_root_.LieAlgebra.center R L : LieSubalgebra R L) = ⊤ := by
    ext x
    simp [(_root_.LieAlgebra.isLieAbelian_iff_center_eq_top R L).mp inferInstance]
  rw [← hc]
  exact hH.center_le

end AbelianCartan

end PaperLib.LieSubalgebra

/-! ### Orthogonal decompositions into abelian Cartan subalgebras (ODAC) -/

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

section ODAC

/-- A family `H : ι → LieSubalgebra R L` of Lie subalgebras of a Lie algebra `L` is an
*orthogonal decomposition into abelian Cartan subalgebras* (ODAC) if `L` is a finite-rank free
`R`-module (ensuring the Killing form is well-defined), each `H i` is an abelian Cartan subalgebra,
the underlying submodules form an internal direct sum, and distinct summands are pairwise orthogonal
under the Killing form of `L`. -/
def IsODAC {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [DecidableEq ι] (H : ι → LieSubalgebra R L) : Prop :=
  Module.Free R L ∧ Module.Finite R L ∧
    (∀ i, LieSubalgebra.IsAbelianCartan (H i)) ∧
    DirectSum.IsInternal (fun i ↦ (H i).toSubmodule) ∧
    Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, killingForm R L x y = 0

/-- `L` admits an orthogonal decomposition into `k` abelian Cartan subalgebras. -/
def HasODACOfCard (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (k : ℕ) : Prop :=
  ∃ H : Fin k → LieSubalgebra R L, IsODAC H

/-- `L` admits an orthogonal decomposition into finitely many abelian Cartan subalgebras. -/
def HasODAC (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  ∃ k : ℕ, HasODACOfCard R L k

section BasicAPI

variable {R L L' ι ι' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

theorem isODAC_def [DecidableEq ι] (H : ι → LieSubalgebra R L) :
    IsODAC H = (Module.Free R L ∧ Module.Finite R L ∧
      (∀ i, LieSubalgebra.IsAbelianCartan (H i)) ∧
      DirectSum.IsInternal (fun i ↦ (H i).toSubmodule) ∧
      Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, killingForm R L x y = 0) := by
  rfl

@[grind =]
theorem isODAC_iff [DecidableEq ι] (H : ι → LieSubalgebra R L) :
    IsODAC H ↔ Module.Free R L ∧ Module.Finite R L ∧
      (∀ i, LieSubalgebra.IsAbelianCartan (H i)) ∧
      DirectSum.IsInternal (fun i ↦ (H i).toSubmodule) ∧
      Pairwise fun i j ↦ ∀ x ∈ H i, ∀ y ∈ H j, killingForm R L x y = 0 :=
  Iff.rfl

theorem hasODACOfCard_def (k : ℕ) :
    HasODACOfCard R L k = ∃ H : Fin k → LieSubalgebra R L, IsODAC H := by
  rfl

@[grind =]
theorem hasODACOfCard_iff (k : ℕ) :
    HasODACOfCard R L k ↔ ∃ H : Fin k → LieSubalgebra R L, IsODAC H :=
  Iff.rfl

theorem hasODAC_def :
    HasODAC R L = ∃ k : ℕ, HasODACOfCard R L k := by
  rfl

@[grind =]
theorem hasODAC_iff :
    HasODAC R L ↔ ∃ k : ℕ, HasODACOfCard R L k :=
  Iff.rfl

theorem IsODAC.module_free [DecidableEq ι] {H : ι → LieSubalgebra R L} (hH : IsODAC H) :
    Module.Free R L :=
  hH.1

theorem IsODAC.module_finite [DecidableEq ι] {H : ι → LieSubalgebra R L} (hH : IsODAC H) :
    Module.Finite R L :=
  hH.2.1

theorem IsODAC.isAbelianCartan [DecidableEq ι] {H : ι → LieSubalgebra R L} (hH : IsODAC H)
    (i : ι) : LieSubalgebra.IsAbelianCartan (H i) :=
  hH.2.2.1 i

theorem IsODAC.isInternal [DecidableEq ι] {H : ι → LieSubalgebra R L} (hH : IsODAC H) :
    DirectSum.IsInternal (fun i ↦ (H i).toSubmodule) :=
  hH.2.2.2.1

theorem IsODAC.killingForm_eq_zero [DecidableEq ι] {H : ι → LieSubalgebra R L} (hH : IsODAC H)
    {i j : ι} (hij : i ≠ j) {x y : L} (hx : x ∈ H i) (hy : y ∈ H j) :
    killingForm R L x y = 0 :=
  hH.2.2.2.2 hij x hx y hy

/-- Reindexing an ODAC along an equivalence of index types yields an ODAC. -/
theorem IsODAC.reindex [DecidableEq ι] [DecidableEq ι'] {H : ι → LieSubalgebra R L}
    (hH : IsODAC H) (e : ι' ≃ ι) : IsODAC (H ∘ e) := by
  refine ⟨hH.module_free, hH.module_finite, fun i ↦ hH.isAbelianCartan (e i), ?_,
    fun i j hij x hx y hy ↦ hH.killingForm_eq_zero (e.injective.ne hij) hx hy⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hInt := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hH.isInternal
  refine ⟨hInt.1.comp e.injective, ?_⟩
  simpa only [Function.comp_apply, e.iSup_comp (g := fun i ↦ (H i).toSubmodule)] using hInt.2

/-- A Lie algebra equivalence transports an ODAC to an ODAC. -/
theorem IsODAC.map_lieEquiv [DecidableEq ι]
    {H : ι → LieSubalgebra R L} (hH : IsODAC H) (e : L ≃ₗ⁅R⁆ L') :
    IsODAC (fun i ↦ (H i).map (e : L →ₗ⁅R⁆ L')) := by
  have := hH.module_free
  have := hH.module_finite
  refine ⟨Module.Free.of_equiv e.toLinearEquiv, Module.Finite.equiv e.toLinearEquiv,
    fun i ↦ (LieSubalgebra.isAbelianCartan_map_lieEquiv_iff e (H i)).mpr
      (hH.isAbelianCartan i), ?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have hInt := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hH.isInternal
    let o : Submodule R L ≃o Submodule R L' := Submodule.orderIsoMapComap e.toLinearEquiv
    have hmap (i : ι) : ((H i).map (e : L →ₗ⁅R⁆ L')).toSubmodule = o (H i).toSubmodule := rfl
    simp_rw [hmap]
    refine ⟨(iSupIndep_map_orderIso_iff o).mpr hInt.1, ?_⟩
    rw [← map_iSup o, hInt.2, map_top]
  · intro i j hij x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := hx'
    obtain ⟨y, hy, rfl⟩ := hy'
    change killingForm R L' (e x) (e y) = 0
    rw [killingForm_of_equiv_apply]
    exact hH.killingForm_eq_zero hij hx hy

/-- Transporting a family of subalgebras along a Lie equivalence yields an ODAC if and only if the
original family is an ODAC. -/
theorem isODAC_map_lieEquiv_iff [DecidableEq ι]
    (e : L ≃ₗ⁅R⁆ L') (H : ι → LieSubalgebra R L) :
    IsODAC (fun i ↦ (H i).map (e : L →ₗ⁅R⁆ L')) ↔ IsODAC H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_lieEquiv e⟩
  have h' := h.map_lieEquiv e.symm
  have heq : (fun i ↦ ((H i).map (e : L →ₗ⁅R⁆ L')).map (e.symm : L' →ₗ⁅R⁆ L)) = H := by
    funext i
    ext x
    simp [_root_.LieSubalgebra.mem_map]
  rwa [heq] at h'

/-- Existence of a `k`-term ODAC is invariant under Lie algebra equivalence. -/
theorem hasODACOfCard_congr (e : L ≃ₗ⁅R⁆ L') (k : ℕ) :
    HasODACOfCard R L k ↔ HasODACOfCard R L' k :=
  ⟨fun ⟨H, hH⟩ ↦ ⟨fun i ↦ (H i).map (e : L →ₗ⁅R⁆ L'), hH.map_lieEquiv e⟩,
    fun ⟨H, hH⟩ ↦ ⟨fun i ↦ (H i).map (e.symm : L' →ₗ⁅R⁆ L), hH.map_lieEquiv e.symm⟩⟩

/-- Existence of an ODAC is invariant under Lie algebra equivalence. -/
theorem hasODAC_congr (e : L ≃ₗ⁅R⁆ L') :
    HasODAC R L ↔ HasODAC R L' :=
  exists_congr (hasODACOfCard_congr e)

/-- A trivial (subsingleton) Lie algebra admits a `k`-term ODAC for every `k : ℕ`. -/
theorem hasODACOfCard_of_subsingleton [Subsingleton L] (k : ℕ) : HasODACOfCard R L k := by
  refine ⟨fun _ ↦ ⊤, inferInstance, inferInstance, fun _ ↦ ?_, ?_, fun _ _ _ _ _ _ _ ↦ ?_⟩
  · exact LieSubalgebra.isAbelianCartan_top_iff_isLieAbelian.mpr inferInstance
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro i
      rw [disjoint_iff, eq_bot_iff]
      intro x _
      exact Subsingleton.elim x 0
    · rw [eq_top_iff]
      intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
  · simp [Subsingleton.elim _ (0 : L)]

/-- `L` admits an ODAC if and only if it admits an ODAC with at least one summand. -/
theorem hasODAC_iff_exists_succ :
    HasODAC R L ↔ ∃ k : ℕ, HasODACOfCard R L (k + 1) := by
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩⟩
  rintro ⟨k, hk⟩
  cases k with
  | zero =>
    obtain ⟨H, hH⟩ := hk
    have htop : (⊤ : Submodule R L) = ⊥ := by
      have hs := hH.isInternal.submodule_iSup_eq_top
      simpa using hs.symm
    have : Subsingleton L := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x ∈ (⊥ : Submodule R L) := by rw [← htop]; trivial
      have hy : y ∈ (⊥ : Submodule R L) := by rw [← htop]; trivial
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]
    exact ⟨0, hasODACOfCard_of_subsingleton 1⟩
  | succ k => exact ⟨k, hk⟩

/-- A finite-rank free Lie algebra `L` admits a `1`-term ODAC if and only if `L` is abelian. -/
theorem hasODACOfCard_one_iff_isLieAbelian [Module.Free R L] [Module.Finite R L] :
    HasODACOfCard R L 1 ↔ IsLieAbelian L := by
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨H, hH⟩
    have htop : (H 0).toSubmodule = ⊤ := by
      have hs := hH.isInternal.submodule_iSup_eq_top
      simpa [iSup_unique] using hs
    have hH0 : H 0 = ⊤ := by
      ext x
      simpa [_root_.LieSubalgebra.mem_toSubmodule] using SetLike.ext_iff.mp htop x
    have hAC := hH.isAbelianCartan 0
    rw [hH0] at hAC
    exact LieSubalgebra.isAbelianCartan_top_iff_isLieAbelian.mp hAC
  · refine ⟨fun _ ↦ ⊤, inferInstance, inferInstance,
      fun _ ↦ LieSubalgebra.isAbelianCartan_top_iff_isLieAbelian.mpr hab, ?_,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨iSupIndep_subsingleton _, by simp⟩

/-- A nontrivial finite-rank free abelian Lie algebra admits a `k`-term ODAC if and only if
`k = 1`. -/
theorem hasODACOfCard_iff_eq_one_of_isLieAbelian [Module.Free R L] [Module.Finite R L]
    [Nontrivial L] [IsLieAbelian L] (k : ℕ) :
    HasODACOfCard R L k ↔ k = 1 := by
  refine ⟨?_, fun hk ↦ hk ▸ hasODACOfCard_one_iff_isLieAbelian.mpr inferInstance⟩
  rintro ⟨H, hH⟩
  have htop (i : Fin k) : H i = ⊤ :=
    LieSubalgebra.eq_top_of_isAbelianCartan_of_isLieAbelian (hH.isAbelianCartan i)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk0'
    have hs := hH.isInternal.submodule_iSup_eq_top
    have hbot : (⊤ : Submodule R L) = ⊥ := by simpa using hs.symm
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    have hmem : x ∈ (⊥ : Submodule R L) := by rw [← hbot]; trivial
    exact hx ((Submodule.mem_bot R).mp hmem)
  have hk_le : k ≤ 1 := by
    by_contra hk2
    have hlt : 1 < k := Nat.lt_of_not_ge hk2
    let i0 : Fin k := ⟨0, hk_pos⟩
    let i1 : Fin k := ⟨1, hlt⟩
    have hne : i0 ≠ i1 := fun h ↦ zero_ne_one (congrArg Fin.val h)
    have hdisj : Disjoint (H i0).toSubmodule (H i1).toSubmodule :=
      hH.isInternal.submodule_iSupIndep.pairwiseDisjoint hne
    rw [htop i0, htop i1, _root_.LieSubalgebra.top_toSubmodule] at hdisj
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    have hmem : x ∈ (⊥ : Submodule R L) := disjoint_iff.mp hdisj ▸ (⟨trivial, trivial⟩ :
      x ∈ (⊤ : Submodule R L) ⊓ (⊤ : Submodule R L))
    exact hx ((Submodule.mem_bot R).mp hmem)
  exact le_antisymm hk_le hk_pos

/-- Every abelian finite-rank free Lie algebra admits an ODAC. -/
theorem hasODAC_of_isLieAbelian [Module.Free R L] [Module.Finite R L] [IsLieAbelian L] :
    HasODAC R L :=
  ⟨1, hasODACOfCard_one_iff_isLieAbelian.mpr inferInstance⟩

/-- **Center obstruction to ODAC**: a non-abelian finite-rank free Lie algebra with nontrivial
center admits no orthogonal decomposition into abelian Cartan subalgebras. Indeed, every Cartan
subalgebra contains the center, whereas any ODAC of a non-abelian Lie algebra has at least two
distinct (hence disjoint) summands. -/
theorem not_hasODAC_of_center_ne_bot_of_not_isLieAbelian
    (hnonab : ¬ IsLieAbelian L) (hZ : _root_.LieAlgebra.center R L ≠ ⊥) :
    ¬ HasODAC R L := by
  rintro ⟨k, H, hH⟩
  have := hH.module_free
  have := hH.module_finite
  have h1 : k ≠ 1 := by
    rintro rfl
    exact hnonab (hasODACOfCard_one_iff_isLieAbelian.mp ⟨H, hH⟩)
  have h0 : k ≠ 0 := by
    rintro rfl
    have hs := hH.isInternal.submodule_iSup_eq_top
    have hbot : (⊤ : Submodule R L) = ⊥ := by simpa using hs.symm
    have hsub : Subsingleton L := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x ∈ (⊥ : Submodule R L) := by rw [← hbot]; trivial
      have hy : y ∈ (⊥ : Submodule R L) := by rw [← hbot]; trivial
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]
    exact hnonab inferInstance
  have h2 : 2 ≤ k := by omega
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ zero_ne_one (congrArg Fin.val h)
  have hdisj : Disjoint (H i0).toSubmodule (H i1).toSubmodule :=
    hH.isInternal.submodule_iSupIndep.pairwiseDisjoint hne
  have hz0 : (_root_.LieAlgebra.center R L : Submodule R L) ≤ (H i0).toSubmodule :=
    (hH.isAbelianCartan i0).center_le
  have hz1 : (_root_.LieAlgebra.center R L : Submodule R L) ≤ (H i1).toSubmodule :=
    (hH.isAbelianCartan i1).center_le
  have hzbot : (_root_.LieAlgebra.center R L : Submodule R L) = ⊥ :=
    eq_bot_iff.mpr <| (le_inf hz0 hz1).trans (disjoint_iff.mp hdisj).le
  exact hZ ((LieSubmodule.toSubmodule_eq_bot _).mp hzbot)

end BasicAPI

end ODAC

end PaperLib.LieAlgebra

/-! ### Direct products of Lie algebras over product rings `∀ i, R i` -/

namespace PaperLib.LieAlgebra.Pi

section ProductRing

variable {ι : Type*} {R L : ι → Type*} [∀ i, CommRing (R i)] [∀ i, LieRing (L i)]
  [∀ i, LieAlgebra (R i) (L i)]

/-- Componentwise `LieAlgebra` structure on `∀ i, L i` over the product ring `∀ i, R i`. -/
scoped instance instLieAlgebraPi : LieAlgebra (∀ i, R i) (∀ i, L i) where
  lie_smul r x y := funext fun i ↦ lie_smul (r i) (x i) (y i)

end ProductRing

end PaperLib.LieAlgebra.Pi

open scoped PaperLib.LieAlgebra.Pi

namespace PaperLib.LieSubalgebra

open _root_.LieSubalgebra

section PiProjection

variable {ι : Type*} {R L : ι → Type*} [∀ i, CommRing (R i)] [∀ i, LieRing (L i)]
  [∀ i, LieAlgebra (R i) (L i)]

/-- The `i`-th coordinate projection of a Lie subalgebra `H` of `∀ i, L i` over `∀ i, R i`,
consisting of those `x : L i` whose single-coordinate lift `Pi.single i x` belongs to `H`. -/
def projPi [DecidableEq ι] (H : LieSubalgebra (∀ i, R i) (∀ i, L i)) (i : ι) :
    LieSubalgebra (R i) (L i) where
  carrier := {x : L i | Pi.single i x ∈ H}
  add_mem' {x y} hx hy := by
    change Pi.single i (x + y) ∈ H
    rw [Pi.single_add]
    exact H.add_mem hx hy
  zero_mem' := by
    change Pi.single i (0 : L i) ∈ H
    rw [Pi.single_zero]
    exact H.zero_mem
  smul_mem' c {x} hx := by
    change Pi.single i (c • x) ∈ H
    have hsmul : Pi.single i (c • x) = (Pi.single i c : ∀ j, R j) • Pi.single i x := by
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    rw [hsmul]
    exact H.smul_mem (Pi.single i c) hx
  lie_mem' {x y} hx hy := by
    change Pi.single i ⁅x, y⁆ ∈ H
    have hlie : Pi.single i ⁅x, y⁆ = ⁅Pi.single i x, Pi.single i y⁆ := by
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    rw [hlie]
    exact H.lie_mem hx hy

theorem projPi_def [DecidableEq ι] (H : LieSubalgebra (∀ i, R i) (∀ i, L i)) (i : ι) :
    (projPi H i : Set (L i)) = {x : L i | Pi.single i x ∈ H} := by
  rfl

@[simp, grind =]
theorem mem_projPi_iff [DecidableEq ι] (H : LieSubalgebra (∀ i, R i) (∀ i, L i)) (i : ι)
    (x : L i) : x ∈ projPi H i ↔ Pi.single i x ∈ H :=
  Iff.rfl

/-- Coordinate projection `projPi H i` agrees with the image of `H` under evaluation at `i`,
because multiplying by the `i`-th coordinate idempotent `Pi.single i 1` projects any element of
`H` to its `i`-th coordinate inside `H`. -/
theorem mem_projPi_iff_exists [DecidableEq ι] (H : LieSubalgebra (∀ i, R i) (∀ i, L i)) (i : ι)
    (x : L i) : x ∈ projPi H i ↔ ∃ h ∈ H, h i = x := by
  refine ⟨fun hx ↦ ⟨Pi.single i x, hx, Pi.single_eq_same i x⟩, fun ⟨h, hh, hhi⟩ ↦ ?_⟩
  rw [mem_projPi_iff]
  have hsingle : Pi.single i x = (Pi.single i (1 : R i) : ∀ j, R j) • h := by
    ext j
    by_cases hij : j = i
    · subst hij; simp [hhi]
    · simp [Pi.single_eq_of_ne hij]
  rw [hsingle]
  exact H.smul_mem _ hh

/-- Over a finite index type, membership in a Lie subalgebra of `∀ i, L i` over `∀ i, R i` is
determined coordinatewise by its projections `projPi H i`. -/
theorem pi_mem_iff_forall_projPi [Finite ι] [DecidableEq ι]
    (H : LieSubalgebra (∀ i, R i) (∀ i, L i)) (x : ∀ i, L i) :
    x ∈ H ↔ ∀ i, x i ∈ projPi H i := by
  have := Fintype.ofFinite ι
  refine ⟨fun hx i ↦ (mem_projPi_iff_exists H i (x i)).mpr ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
  have hsum : x = ∑ i : ι, Pi.single i (x i) := by
    ext j
    simp
  rw [hsum]
  exact H.sum_mem fun i _ ↦ (mem_projPi_iff H i (x i)).mp (hx i)

/-- The product of a family of Lie subalgebras `H i ≤ L i` as a Lie subalgebra of `∀ i, L i` over
the product ring `∀ i, R i`. -/
def piPi (H : ∀ i, LieSubalgebra (R i) (L i)) : LieSubalgebra (∀ i, R i) (∀ i, L i) where
  carrier := {x : ∀ i, L i | ∀ i, x i ∈ H i}
  add_mem' hx hy i := (H i).add_mem (hx i) (hy i)
  zero_mem' i := (H i).zero_mem
  smul_mem' r _ hx i := (H i).smul_mem (r i) (hx i)
  lie_mem' hx hy i := (H i).lie_mem (hx i) (hy i)

theorem piPi_def (H : ∀ i, LieSubalgebra (R i) (L i)) :
    (piPi H : Set (∀ i, L i)) = {x : ∀ i, L i | ∀ i, x i ∈ H i} := by
  rfl

@[grind =]
theorem mem_piPi_iff (H : ∀ i, LieSubalgebra (R i) (L i)) (x : ∀ i, L i) :
    x ∈ piPi H ↔ ∀ i, x i ∈ H i :=
  Iff.rfl

@[simp]
theorem projPi_piPi [DecidableEq ι] (H : ∀ i, LieSubalgebra (R i) (L i)) (i : ι) :
    projPi (piPi H) i = H i := by
  ext x
  rw [mem_projPi_iff, mem_piPi_iff]
  refine ⟨fun h ↦ by simpa using h i, fun hx j ↦ ?_⟩
  by_cases hij : j = i
  · subst hij; simpa using hx
  · simp [Pi.single_eq_of_ne hij, (H j).zero_mem]

@[simp]
theorem piPi_projPi [Finite ι] [DecidableEq ι] (H : LieSubalgebra (∀ i, R i) (∀ i, L i)) :
    piPi (fun i ↦ projPi H i) = H := by
  ext x
  rw [mem_piPi_iff, pi_mem_iff_forall_projPi]

/-- Taking normalizers commutes with coordinate projection `projPi`. -/
theorem normalizer_projPi [DecidableEq ι] (H : LieSubalgebra (∀ i, R i) (∀ i, L i)) (i : ι) :
    (projPi H i).normalizer = projPi H.normalizer i := by
  ext x
  rw [mem_normalizer_iff, mem_projPi_iff, mem_normalizer_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hlie : ⁅Pi.single i x, y⁆ = Pi.single i ⁅x, y i⁆ := by
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    rw [hlie]
    exact (mem_projPi_iff H i _).mp (hx (y i) ((mem_projPi_iff_exists H i (y i)).mpr ⟨y, hy, rfl⟩))
  · rw [mem_projPi_iff]
    have hlie : Pi.single i ⁅x, y⁆ = ⁅Pi.single i x, Pi.single i y⁆ := by
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    rw [hlie]
    exact hx (Pi.single i y) hy

/-- Coordinate projections of an abelian Cartan subalgebra over `∀ i, R i` are abelian Cartan
subalgebras. -/
theorem isAbelianCartan_projPi [DecidableEq ι] {H : LieSubalgebra (∀ i, R i) (∀ i, L i)}
    (hH : IsAbelianCartan H) (i : ι) : IsAbelianCartan (projPi H i) := by
  rw [isAbelianCartan_iff_isLieAbelian_and_normalizer_eq]
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩, ?_⟩
  · have hbr := hH.isLieAbelian.trivial ⟨Pi.single i x, hx⟩ ⟨Pi.single i y, hy⟩
    have hval := congrArg (fun z : H ↦ z.1 i) hbr
    simpa using hval
  · rw [normalizer_projPi, hH.normalizer_eq_self]

/-- Over a finite index type, a product of Lie subalgebras `piPi H` is abelian Cartan if and only
if each factor `H i` is abelian Cartan. -/
theorem isAbelianCartan_piPi_iff [Finite ι] (H : ∀ i, LieSubalgebra (R i) (L i)) :
    IsAbelianCartan (piPi H) ↔ ∀ i, IsAbelianCartan (H i) := by
  classical
  refine ⟨fun h i ↦ projPi_piPi H i ▸ isAbelianCartan_projPi h i, fun h ↦ ?_⟩
  rw [isAbelianCartan_iff_isLieAbelian_and_normalizer_eq]
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| funext fun i ↦ ?_⟩, ?_⟩
  · have hbr := (h i).isLieAbelian.trivial ⟨x i, hx i⟩ ⟨y i, hy i⟩
    simpa [Subtype.ext_iff] using hbr
  · rw [← piPi_projPi (piPi H).normalizer]
    congr 1
    funext i
    rw [← normalizer_projPi, projPi_piPi, (h i).normalizer_eq_self]

end PiProjection

end PaperLib.LieSubalgebra

/-! ### Uniform product bases and the Killing form over product rings -/

namespace PaperLib.Module.Basis

section PiPi

variable {ι β : Type*} {R L : ι → Type*} [∀ i, CommRing (R i)]
  [∀ i, AddCommGroup (L i)] [∀ i, Module (R i) (L i)]

/-- Given a family of bases `b i : Basis β (R i) (L i)` sharing a finite index type `β`,
construct the product basis of `∀ i, L i` over the product ring `∀ i, R i`. -/
noncomputable def piPi [Fintype β] (b : ∀ i, _root_.Module.Basis β (R i) (L i)) :
    _root_.Module.Basis β (∀ i, R i) (∀ i, L i) :=
  _root_.Module.Basis.ofEquivFun
    { toFun := fun x j i ↦ (b i).repr (x i) j
      invFun := fun c i ↦ (b i).equivFun.symm (fun j ↦ c j i)
      left_inv := fun x ↦ funext fun i ↦ by
        change (b i).equivFun.symm ((b i).equivFun (x i)) = x i
        exact (b i).equivFun.symm_apply_apply (x i)
      right_inv := fun c ↦ funext fun j ↦ funext fun i ↦ by
        change (b i).equivFun ((b i).equivFun.symm (fun k ↦ c k i)) j = c j i
        rw [(b i).equivFun.apply_symm_apply]
      map_add' := fun x y ↦ funext fun j ↦ funext fun i ↦ by simp
      map_smul' := fun r x ↦ funext fun j ↦ funext fun i ↦ by simp }

theorem piPi_def [Fintype β] (b : ∀ i, _root_.Module.Basis β (R i) (L i)) :
    piPi b = _root_.Module.Basis.ofEquivFun
      { toFun := fun x j i ↦ (b i).repr (x i) j
        invFun := fun c i ↦ (b i).equivFun.symm (fun j ↦ c j i)
        left_inv := fun x ↦ funext fun i ↦ (b i).equivFun.symm_apply_apply (x i)
        right_inv := fun c ↦ funext fun j ↦ funext fun i ↦
          congrFun ((b i).equivFun.apply_symm_apply (fun k ↦ c k i)) j
        map_add' := fun x y ↦ funext fun j ↦ funext fun i ↦ by simp
        map_smul' := fun r x ↦ funext fun j ↦ funext fun i ↦ by simp } := by
  rfl

@[simp, grind =]
theorem piPi_repr_apply [Fintype β] (b : ∀ i, _root_.Module.Basis β (R i) (L i))
    (x : ∀ i, L i) (j : β) (i : ι) :
    (piPi b).repr x j i = (b i).repr (x i) j := by
  simp [piPi]

@[simp, grind =]
theorem piPi_apply [Fintype β] (b : ∀ i, _root_.Module.Basis β (R i) (L i)) (j : β) (i : ι) :
    piPi b j i = b i j := by
  classical
  have hrepr : ∀ k : β, (b i).repr (piPi b j i) k = (b i).repr (b i j) k := by
    intro k
    rw [← piPi_repr_apply b (piPi b j) k i, _root_.Module.Basis.repr_self,
      _root_.Module.Basis.repr_self]
    by_cases hkj : j = k
    · subst hkj; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hkj)]
  exact (b i).repr.injective (Finsupp.ext hrepr)

/-- A family of uniform finite bases `b i : Basis β (R i) (L i)` witnesses `Module.Free` for
`∀ i, L i` over `∀ i, R i`. -/
theorem free_pi_of_basis [Finite β] (b : ∀ i, _root_.Module.Basis β (R i) (L i)) :
    _root_.Module.Free (∀ i, R i) (∀ i, L i) := by
  have := Fintype.ofFinite β
  exact _root_.Module.Free.of_basis (piPi b)

/-- A family of uniform finite bases `b i : Basis β (R i) (L i)` witnesses `Module.Finite` for
`∀ i, L i` over `∀ i, R i`. -/
theorem finite_pi_of_basis [Finite β] (b : ∀ i, _root_.Module.Basis β (R i) (L i)) :
    _root_.Module.Finite (∀ i, R i) (∀ i, L i) := by
  have := Fintype.ofFinite β
  exact _root_.Module.Finite.of_basis (piPi b)

end PiPi

end PaperLib.Module.Basis

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

section KillingFormPi

variable {ι : Type*} {R L : ι → Type*} [∀ i, CommRing (R i)] [∀ i, LieRing (L i)]
  [∀ i, LieAlgebra (R i) (L i)]

private theorem single_smul_single {ι : Type*} [DecidableEq ι] {R L : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, AddCommGroup (L i)] [∀ i, _root_.Module (R i) (L i)]
    (i : ι) (r : R i) (x : L i) :
    (Pi.single i r : ∀ j, R j) • Pi.single i x = Pi.single i (r • x) := by
  ext j
  by_cases hij : j = i
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij]

private theorem single_one_smul_eq_single {ι : Type*} [DecidableEq ι] {R L : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, AddCommGroup (L i)] [∀ i, _root_.Module (R i) (L i)]
    (i : ι) (x : ∀ j, L j) :
    (Pi.single i (1 : R i) : ∀ j, R j) • x = Pi.single i (x i) := by
  ext j
  by_cases hij : j = i
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij]

private theorem trace_piEnd_apply [_root_.Module.Free (∀ i, R i) (∀ i, L i)]
    [_root_.Module.Finite (∀ i, R i) (∀ i, L i)]
    (f : ∀ i, _root_.Module.End (R i) (L i)) (i : ι) :
    LinearMap.trace (∀ j, R j) (∀ j, L j)
        ({ toFun := fun x j ↦ f j (x j)
           map_add' := fun x y ↦ funext fun j ↦ map_add (f j) (x j) (y j)
           map_smul' := fun r x ↦ funext fun j ↦ map_smul (f j) (r j) (x j) } :
          _root_.Module.End (∀ j, R j) (∀ j, L j)) i =
      LinearMap.trace (R i) (L i) (f i) := by
  classical
  let F : _root_.Module.End (∀ j, R j) (∀ j, L j) :=
    { toFun := fun x j ↦ f j (x j)
      map_add' := fun x y ↦ funext fun j ↦ map_add (f j) (x j) (y j)
      map_smul' := fun r x ↦ funext fun j ↦ map_smul (f j) (r j) (x j) }
  let B := _root_.Module.Free.chooseBasis (∀ j, R j) (∀ j, L j)
  let β := _root_.Module.Free.ChooseBasisIndex (∀ j, R j) (∀ j, L j)
  have : Fintype β := Fintype.ofFinite β
  let eᵢ : ∀ j, R j := Pi.single i 1
  have hsingle_repr (x : L i) (k : β) :
      Pi.single i (B.repr (Pi.single i x) k i) = B.repr (Pi.single i x) k := by
    have h1 : eᵢ • Pi.single i x = Pi.single i x := by
      rw [single_smul_single, one_smul]
    calc
      Pi.single i (B.repr (Pi.single i x) k i) = eᵢ * B.repr (Pi.single i x) k := by
        ext j; by_cases hij : j = i
        · subst hij; simp [eᵢ]
        · simp [eᵢ, Pi.single_eq_of_ne hij]
      _ = B.repr (eᵢ • Pi.single i x) k := by
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      _ = B.repr (Pi.single i x) k := by rw [h1]
  let bi : _root_.Module.Basis β (R i) (L i) := _root_.Module.Basis.ofEquivFun
    { toFun := fun x k ↦ B.repr (Pi.single i x) k i
      invFun := fun c ↦ (B.equivFun.symm (fun k ↦ Pi.single i (c k))) i
      left_inv := fun x ↦ by
        dsimp only
        rw [show (fun k ↦ Pi.single i (B.repr (Pi.single i x) k i)) = B.equivFun (Pi.single i x)
          from funext (hsingle_repr x), B.equivFun.symm_apply_apply, Pi.single_eq_same]
      right_inv := fun c ↦ funext fun k ↦ by
        dsimp only
        let y : ∀ j, L j := B.equivFun.symm (fun m ↦ Pi.single i (c m))
        have hy_eval : B.equivFun y = fun m ↦ Pi.single i (c m) := B.equivFun.apply_symm_apply _
        have hy : Pi.single i (y i) = y := by
          rw [← single_one_smul_eq_single (R := R)]
          apply B.equivFun.injective
          funext m
          rw [map_smul, Pi.smul_apply, smul_eq_mul, hy_eval]
          ext j; by_cases hij : j = i
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
        change B.repr (Pi.single i (y i)) k i = c k
        rw [hy, show B.repr y k = Pi.single i (c k) from congrFun hy_eval k, Pi.single_eq_same]
      map_add' := fun x y ↦ funext fun k ↦ by simp [Pi.single_add]
      map_smul' := fun r x ↦ funext fun k ↦ by
        rw [← single_smul_single, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Pi.mul_apply, Pi.single_eq_same, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
  have hbi_apply (k : β) : bi k = B k i := by
    have hfun : (fun m : β ↦ Pi.single i ((Pi.single k (1 : R i) : β → R i) m)) =
        B.equivFun (eᵢ • B k) := by
      funext m
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change Pi.single i ((Pi.single k (1 : R i) : β → R i) m) = eᵢ * B.repr (B k) m
      rw [_root_.Module.Basis.repr_self]
      by_cases hmk : m = k
      · subst hmk; simp [eᵢ]
      · rw [Pi.single_eq_of_ne hmk, Finsupp.single_eq_of_ne hmk, Pi.single_zero, mul_zero]
    change (B.equivFun.symm (fun m ↦ Pi.single i ((Pi.single k (1 : R i) : β → R i) m))) i = B k i
    rw [hfun, B.equivFun.symm_apply_apply]
    change eᵢ i • B k i = B k i
    simp [eᵢ]
  have hmat (k : β) : LinearMap.toMatrix B B F k k i = LinearMap.toMatrix bi bi (f i) k k := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hbi_apply]
    change B.repr (F (B k)) k i = B.repr (Pi.single i (f i (B k i))) k i
    have hsingle : Pi.single i (f i (B k i)) = eᵢ • F (B k) :=
      (single_one_smul_eq_single i (F (B k))).symm
    rw [hsingle, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    simp [eᵢ]
  rw [LinearMap.trace_eq_matrix_trace (∀ j, R j) B F,
    LinearMap.trace_eq_matrix_trace (R i) bi (f i)]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hmat k

/-- **Killing form of a product of Lie algebras over a product ring**: the `i`-th coordinate of
the Killing form of `∀ j, L j` over `∀ j, R j` is the Killing form of the `i`-th factor `L i`
over `R i`. -/
@[simp]
theorem killingForm_pi_apply [_root_.Module.Free (∀ i, R i) (∀ i, L i)]
    [_root_.Module.Finite (∀ i, R i) (∀ i, L i)]
    (x y : ∀ i, L i) (i : ι) :
    killingForm (∀ j, R j) (∀ j, L j) x y i = killingForm (R i) (L i) (x i) (y i) := by
  rw [killingForm_apply_apply, killingForm_apply_apply]
  exact trace_piEnd_apply (fun j ↦ ad (R j) (L j) (x j) ∘ₗ ad (R j) (L j) (y j)) i

end KillingFormPi

/-! ### Sharp product ODAC characterizations -/

section ProductInternal

variable {ι κ : Type*} {R L : ι → Type*}
  [∀ i, CommRing (R i)] [∀ i, LieRing (L i)] [∀ i, LieAlgebra (R i) (L i)]

private theorem isInternal_projPi [DecidableEq ι] [DecidableEq κ]
    {H : κ → LieSubalgebra (∀ i, R i) (∀ i, L i)}
    (hInt : DirectSum.IsInternal (fun j ↦ (H j).toSubmodule)) (i : ι) :
    DirectSum.IsInternal (fun j ↦ (LieSubalgebra.projPi (H j) i).toSubmodule) := by
  let liftSingle :
      (⨁ j, (LieSubalgebra.projPi (H j) i).toSubmodule) →+ (⨁ j, (H j).toSubmodule) :=
    DirectSum.map fun j ↦
      { toFun := fun x ↦ ⟨Pi.single i x.1, x.2⟩
        map_zero' := Subtype.ext (Pi.single_zero i)
        map_add' := fun x y ↦ Subtype.ext (Pi.single_add i x.1 y.1) }
  have hcomm (s : ⨁ j, (LieSubalgebra.projPi (H j) i).toSubmodule) :
      DirectSum.coeAddMonoidHom (fun j ↦ (H j).toSubmodule) (liftSingle s) =
        Pi.single i
          (DirectSum.coeAddMonoidHom (fun j ↦ (LieSubalgebra.projPi (H j) i).toSubmodule) s) := by
    induction s using DirectSum.induction_on with
    | zero => simp
    | of j x => simp [liftSingle]
    | add x y hx hy => simp [hx, hy, Pi.single_add]
  refine ⟨fun s t hst ↦ ?_, fun x ↦ ?_⟩
  · have hEq : liftSingle s = liftSingle t := hInt.injective (by rw [hcomm, hcomm, hst])
    refine DirectSum.ext fun j ↦ Subtype.ext ?_
    simpa [liftSingle, DirectSum.map_apply] using
      congrArg (fun u : ⨁ j, (H j).toSubmodule ↦ (u j).1 i) hEq
  · obtain ⟨s, hs⟩ := hInt.surjective (Pi.single i x)
    let projMap :
        (⨁ j, (H j).toSubmodule) →+ (⨁ j, (LieSubalgebra.projPi (H j) i).toSubmodule) :=
      DirectSum.map fun j ↦
        { toFun := fun y ↦ ⟨y.1 i, (LieSubalgebra.mem_projPi_iff_exists (H j) i (y.1 i)).mpr
            ⟨y.1, y.2, rfl⟩⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
    refine ⟨projMap s, ?_⟩
    have hproj (u : ⨁ j, (H j).toSubmodule) :
        DirectSum.coeAddMonoidHom (fun j ↦ (LieSubalgebra.projPi (H j) i).toSubmodule)
            (projMap u) =
          (DirectSum.coeAddMonoidHom (fun j ↦ (H j).toSubmodule) u) i := by
      induction u using DirectSum.induction_on with
      | zero => simp
      | of j y => simp [projMap]
      | add u v hu hv => simp [hu, hv]
    rw [hproj, hs, Pi.single_eq_same]

private theorem isInternal_piPi [Finite ι] [DecidableEq κ]
    {H : ∀ i, κ → LieSubalgebra (R i) (L i)}
    (hInt : ∀ i, DirectSum.IsInternal (fun j ↦ (H i j).toSubmodule)) :
    DirectSum.IsInternal (fun j ↦ (LieSubalgebra.piPi (fun i ↦ H i j)).toSubmodule) := by
  classical
  have := Fintype.ofFinite ι
  let evalSum (i : ι) :
      (⨁ j, (LieSubalgebra.piPi (fun k ↦ H k j)).toSubmodule) →+ (⨁ j, (H i j).toSubmodule) :=
    DirectSum.map fun j ↦
      { toFun := fun y ↦ ⟨y.1 i, y.2 i⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
  have heval (i : ι) (s : ⨁ j, (LieSubalgebra.piPi (fun k ↦ H k j)).toSubmodule) :
      DirectSum.coeAddMonoidHom (fun j ↦ (H i j).toSubmodule) (evalSum i s) =
        (DirectSum.coeAddMonoidHom
          (fun j ↦ (LieSubalgebra.piPi (fun k ↦ H k j)).toSubmodule) s) i := by
    induction s using DirectSum.induction_on with
    | zero => simp
    | of j y => simp [evalSum]
    | add u v hu hv => simp [hu, hv]
  refine ⟨fun s t hst ↦ ?_, fun x ↦ ?_⟩
  · have hcoord (i : ι) : evalSum i s = evalSum i t :=
      (hInt i).injective (by rw [heval, heval, hst])
    refine DirectSum.ext fun j ↦ Subtype.ext <| funext fun i ↦ ?_
    simpa [evalSum, DirectSum.map_apply] using
      congrArg (fun u : ⨁ j, (H i j).toSubmodule ↦ (u j).1) (hcoord i)
  · choose s hs using fun i ↦ (hInt i).surjective (x i)
    let liftCoord (i : ι) :
        (⨁ j, (H i j).toSubmodule) →+ (⨁ j, (LieSubalgebra.piPi (fun k ↦ H k j)).toSubmodule) :=
      DirectSum.map fun j ↦
        { toFun := fun y ↦ ⟨Pi.single i y.1, fun k ↦ by
            by_cases hki : k = i
            · subst hki; simp
            · simp [Pi.single_eq_of_ne hki, (H k j).zero_mem]⟩
          map_zero' := Subtype.ext (Pi.single_zero i)
          map_add' := fun a b ↦ Subtype.ext (Pi.single_add i a.1 b.1) }
    have hlift (i : ι) (u : ⨁ j, (H i j).toSubmodule) :
        DirectSum.coeAddMonoidHom (fun j ↦ (LieSubalgebra.piPi (fun k ↦ H k j)).toSubmodule)
            (liftCoord i u) =
          Pi.single i (DirectSum.coeAddMonoidHom (fun j ↦ (H i j).toSubmodule) u) := by
      induction u using DirectSum.induction_on with
      | zero => simp
      | of j y => simp [liftCoord]
      | add u v hu hv => simp [hu, hv, Pi.single_add]
    refine ⟨∑ i : ι, liftCoord i (s i), ?_⟩
    rw [map_sum]
    ext k
    simp [hlift, hs]

end ProductInternal

section ProductODAC

variable {ι κ : Type*} {R L : ι → Type*}
  [∀ i, CommRing (R i)] [∀ i, LieRing (L i)] [∀ i, LieAlgebra (R i) (L i)]
  [_root_.Module.Free (∀ i, R i) (∀ i, L i)] [_root_.Module.Finite (∀ i, R i) (∀ i, L i)]
  [∀ i, _root_.Module.Free (R i) (L i)] [∀ i, _root_.Module.Finite (R i) (L i)]

/-- Coordinate projection sends any ODAC of `∀ i, L i` over `∀ i, R i` to an ODAC of `L i` over
`R i`. -/
theorem isODAC_projPi [DecidableEq ι] [DecidableEq κ]
    {H : κ → LieSubalgebra (∀ i, R i) (∀ i, L i)} (hH : IsODAC H) (i : ι) :
    IsODAC (fun j ↦ LieSubalgebra.projPi (H j) i) := by
  refine ⟨inferInstance, inferInstance,
    fun j ↦ LieSubalgebra.isAbelianCartan_projPi (hH.isAbelianCartan j) i,
    isInternal_projPi hH.isInternal i, fun j₁ j₂ hne x hx y hy ↦ ?_⟩
  simpa [killingForm_pi_apply] using
    congrArg (fun r : ∀ k, R k ↦ r i) (hH.killingForm_eq_zero hne hx hy)

/-- Over a finite index type `ι`, a product family `j ↦ piPi (fun i ↦ H i j)` is an ODAC of
`∀ i, L i` over `∀ i, R i` if and only if each coordinate family `H i` is an ODAC of `L i` over
`R i`. -/
theorem isODAC_piPi_iff [Finite ι] [DecidableEq κ] (H : ∀ i, κ → LieSubalgebra (R i) (L i)) :
    IsODAC (fun j ↦ LieSubalgebra.piPi (fun i ↦ H i j)) ↔ ∀ i, IsODAC (H i) := by
  classical
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hp := isODAC_projPi h i
    rwa [show (fun j ↦ LieSubalgebra.projPi (LieSubalgebra.piPi (fun k ↦ H k j)) i) = H i from
      funext fun j ↦ LieSubalgebra.projPi_piPi (fun k ↦ H k j) i] at hp
  · refine ⟨inferInstance, inferInstance,
      fun j ↦ (LieSubalgebra.isAbelianCartan_piPi_iff (fun i ↦ H i j)).mpr
        fun i ↦ (h i).isAbelianCartan j,
      isInternal_piPi (fun i ↦ (h i).isInternal), fun j₁ j₂ hne x hx y hy ↦ ?_⟩
    ext i
    rw [killingForm_pi_apply, Pi.zero_apply]
    exact (h i).killingForm_eq_zero hne (hx i) (hy i)

/-- **Product ODAC cardinality characterization**: over a finite product ring `∀ i, R i`, the
product Lie algebra `∀ i, L i` admits a `k`-term ODAC if and only if every factor `L i` admits a
`k`-term ODAC. -/
theorem hasODACOfCard_pi_iff [Finite ι] (k : ℕ) :
    HasODACOfCard (∀ i, R i) (∀ i, L i) k ↔ ∀ i, HasODACOfCard (R i) (L i) k := by
  classical
  refine ⟨fun ⟨H, hH⟩ i ↦ ⟨fun j ↦ LieSubalgebra.projPi (H j) i, isODAC_projPi hH i⟩, fun h ↦ ?_⟩
  choose H hH using h
  exact ⟨fun j ↦ LieSubalgebra.piPi (fun i ↦ H i j), (isODAC_piPi_iff H).mpr hH⟩

/-- **Product ODAC characterization**: over a finite product ring `∀ i, R i`, the product Lie
algebra `∀ i, L i` admits an ODAC if and only if there is a common cardinality `k` for which every
factor `L i` admits a `k`-term ODAC. -/
theorem hasODAC_pi_iff [Finite ι] :
    HasODAC (∀ i, R i) (∀ i, L i) ↔ ∃ k : ℕ, ∀ i, HasODACOfCard (R i) (L i) k :=
  exists_congr hasODACOfCard_pi_iff

/-- Lie-equivalence version of `hasODACOfCard_pi_iff`. -/
theorem hasODACOfCard_iff_forall_of_lieEquivPi [Finite ι] {M : Type*} [LieRing M]
    [LieAlgebra (∀ i, R i) M] (φ : M ≃ₗ⁅∀ i, R i⁆ (∀ i, L i)) (k : ℕ) :
    HasODACOfCard (∀ i, R i) M k ↔ ∀ i, HasODACOfCard (R i) (L i) k :=
  (hasODACOfCard_congr φ k).trans (hasODACOfCard_pi_iff k)

/-- Lie-equivalence version of `hasODAC_pi_iff`. -/
theorem hasODAC_iff_exists_forall_of_lieEquivPi [Finite ι] {M : Type*} [LieRing M]
    [LieAlgebra (∀ i, R i) M] (φ : M ≃ₗ⁅∀ i, R i⁆ (∀ i, L i)) :
    HasODAC (∀ i, R i) M ↔ ∃ k : ℕ, ∀ i, HasODACOfCard (R i) (L i) k :=
  (hasODAC_congr φ).trans hasODAC_pi_iff

end ProductODAC

end PaperLib.LieAlgebra

/-! ### Concrete positive and negative ODAC examples -/

namespace PaperLib.LieAlgebra.SpecialLinear

open _root_.LieAlgebra.SpecialLinear _root_.LieAlgebra

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def slTwoZMod3Gen : Fin 3 → sl (Fin 2) (ZMod 3)
  | 0 => TauCeti.slFinTwoBasis (ZMod 3) 2
  | 1 => TauCeti.slFinTwoBasis (ZMod 3) 0 + TauCeti.slFinTwoBasis (ZMod 3) 1
  | 2 => TauCeti.slFinTwoBasis (ZMod 3) 0 - TauCeti.slFinTwoBasis (ZMod 3) 1

private theorem slTwoZMod3Gen_bracket_01 :
    ⁅slTwoZMod3Gen 0, slTwoZMod3Gen 1⁆ = (2 : ZMod 3) • slTwoZMod3Gen 2 := by
  simp only [slTwoZMod3Gen, lie_add, TauCeti.lie_slFinTwoBasis_two_zero,
    TauCeti.lie_slFinTwoBasis_two_one]
  module

private theorem slTwoZMod3Gen_bracket_02 :
    ⁅slTwoZMod3Gen 0, slTwoZMod3Gen 2⁆ = (2 : ZMod 3) • slTwoZMod3Gen 1 := by
  simp only [slTwoZMod3Gen, lie_sub, TauCeti.lie_slFinTwoBasis_two_zero,
    TauCeti.lie_slFinTwoBasis_two_one]
  module

private theorem slTwoZMod3Gen_bracket_12 :
    ⁅slTwoZMod3Gen 1, slTwoZMod3Gen 2⁆ = -(2 : ZMod 3) • slTwoZMod3Gen 0 := by
  simp only [slTwoZMod3Gen, add_lie, lie_sub, lie_self, TauCeti.lie_slFinTwoBasis_zero_one]
  rw [← lie_skew (TauCeti.slFinTwoBasis (ZMod 3) 1), TauCeti.lie_slFinTwoBasis_zero_one]
  module

private noncomputable def slTwoZMod3Line (i : Fin 3) :
    LieSubalgebra (ZMod 3) (sl (Fin 2) (ZMod 3)) :=
  _root_.LieSubalgebra.lieSpan (ZMod 3) (sl (Fin 2) (ZMod 3)) {slTwoZMod3Gen i}

private theorem slTwoZMod3Line_toSubmodule (i : Fin 3) :
    (slTwoZMod3Line i).toSubmodule = Submodule.span (ZMod 3) {slTwoZMod3Gen i} := by
  refine le_antisymm ?_
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (_root_.LieSubalgebra.subset_lieSpan (Set.mem_singleton _))))
  let S : LieSubalgebra (ZMod 3) (sl (Fin 2) (ZMod 3)) :=
    { Submodule.span (ZMod 3) {slTwoZMod3Gen i} with
      lie_mem' := fun {x y} hx hy ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
        simp }
  exact (_root_.LieSubalgebra.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
    (Submodule.subset_span (Set.mem_singleton _))) : slTwoZMod3Line i ≤ S)

private theorem mem_slTwoZMod3Line_iff (i : Fin 3) (x : sl (Fin 2) (ZMod 3)) :
    x ∈ slTwoZMod3Line i ↔ ∃ c : ZMod 3, c • slTwoZMod3Gen i = x := by
  rw [← _root_.LieSubalgebra.mem_toSubmodule, slTwoZMod3Line_toSubmodule,
    Submodule.mem_span_singleton]

private theorem zmod3_two_mul_eq_zero {a : ZMod 3} (h : (2 : ZMod 3) * a = 0) : a = 0 := by
  have hinv : (2 : ZMod 3) * 2 = 1 := by decide
  calc a = 1 * a := (one_mul a).symm
    _ = ((2 : ZMod 3) * 2) * a := by rw [hinv]
    _ = 2 * ((2 : ZMod 3) * a) := by ring
    _ = 0 := by rw [h, mul_zero]

private noncomputable def slTwoZMod3Basis :
    _root_.Module.Basis (Fin 3) (ZMod 3) (sl (Fin 2) (ZMod 3)) :=
  _root_.Module.Basis.ofEquivFun <|
    (TauCeti.slFinTwoBasis (ZMod 3)).equivFun.trans
      { toFun := fun v ↦ ![v 2, (2 : ZMod 3) * (v 0 + v 1), (2 : ZMod 3) * (v 0 - v 1)]
        invFun := fun c ↦ ![c 1 + c 2, c 1 - c 2, c 0]
        left_inv := fun v ↦ by
          funext i; fin_cases i <;> simp <;> ring_nf <;>
            simp [show (4 : ZMod 3) = 1 from by decide]
        right_inv := fun c ↦ by
          funext i; fin_cases i <;> simp <;> ring_nf <;>
            simp [show (4 : ZMod 3) = 1 from by decide]
        map_add' := fun u v ↦ by funext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v ↦ by funext i; fin_cases i <;> simp <;> ring }

private theorem slTwoZMod3Basis_apply (i : Fin 3) :
    slTwoZMod3Basis i = slTwoZMod3Gen i := by
  apply (TauCeti.slFinTwoBasis (ZMod 3)).equivFun.injective
  funext k
  let δ : Fin 3 → ZMod 3 := Pi.single i 1
  have hlhs : (TauCeti.slFinTwoBasis (ZMod 3)).equivFun (slTwoZMod3Basis i) k =
      ![δ 1 + δ 2, δ 1 - δ 2, δ 0] k := by
    rw [slTwoZMod3Basis, _root_.Module.Basis.coe_ofEquivFun]
    simp only [LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [hlhs]
  fin_cases i
  · change ![0, 0, (1 : ZMod 3)] k =
      (TauCeti.slFinTwoBasis (ZMod 3)).repr (TauCeti.slFinTwoBasis (ZMod 3) 2) k
    rw [_root_.Module.Basis.repr_self]
    fin_cases k <;> simp
  · change ![(1 : ZMod 3), 1, 0] k =
      (TauCeti.slFinTwoBasis (ZMod 3)).repr
        (TauCeti.slFinTwoBasis (ZMod 3) 0 + TauCeti.slFinTwoBasis (ZMod 3) 1) k
    rw [map_add, _root_.Module.Basis.repr_self, _root_.Module.Basis.repr_self]
    fin_cases k <;> simp
  · change ![(1 : ZMod 3), -1, 0] k =
      (TauCeti.slFinTwoBasis (ZMod 3)).repr
        (TauCeti.slFinTwoBasis (ZMod 3) 0 - TauCeti.slFinTwoBasis (ZMod 3) 1) k
    rw [map_sub, _root_.Module.Basis.repr_self, _root_.Module.Basis.repr_self]
    fin_cases k <;> simp

private theorem slTwoZMod3Line_isInternal :
    DirectSum.IsInternal (fun i : Fin 3 ↦ (slTwoZMod3Line i).toSubmodule) := by
  simp_rw [slTwoZMod3Line_toSubmodule, ← slTwoZMod3Basis_apply]
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨slTwoZMod3Basis.linearIndependent.iSupIndep_span_singleton, ?_⟩
  rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range]
  exact slTwoZMod3Basis.span_eq

private theorem slTwoZMod3Line_isAbelianCartan (i : Fin 3) :
    LieSubalgebra.IsAbelianCartan (slTwoZMod3Line i) := by
  rw [LieSubalgebra.isAbelianCartan_iff_isLieAbelian_and_normalizer_eq]
  refine ⟨?_, le_antisymm ?_ (slTwoZMod3Line i).le_normalizer⟩
  · rw [slTwoZMod3Line, _root_.LieSubalgebra.isLieAbelian_lieSpan_iff]
    rintro x rfl y rfl
    exact lie_self _
  · intro x hx
    set c0 : ZMod 3 := slTwoZMod3Basis.repr x 0
    set c1 : ZMod 3 := slTwoZMod3Basis.repr x 1
    set c2 : ZMod 3 := slTwoZMod3Basis.repr x 2
    have hxrepr : x = c0 • slTwoZMod3Gen 0 + c1 • slTwoZMod3Gen 1 + c2 • slTwoZMod3Gen 2 := by
      have h := (slTwoZMod3Basis.sum_repr x).symm
      rw [Fin.sum_univ_three] at h
      simpa only [slTwoZMod3Basis_apply] using h
    have hnorm := ((slTwoZMod3Line i).mem_normalizer_iff x).mp hx (slTwoZMod3Gen i)
      (_root_.LieSubalgebra.subset_lieSpan (Set.mem_singleton _))
    obtain ⟨c, hc⟩ := (mem_slTwoZMod3Line_iff i _).mp hnorm
    have hlin : ∀ g : Fin 3 → ZMod 3,
        g 0 • slTwoZMod3Gen 0 + g 1 • slTwoZMod3Gen 1 + g 2 • slTwoZMod3Gen 2 = 0 →
        ∀ j : Fin 3, g j = 0 := by
      intro g hg
      have hli := Fintype.linearIndependent_iff.mp slTwoZMod3Basis.linearIndependent g
      exact hli (by simpa only [Fin.sum_univ_three, slTwoZMod3Basis_apply] using hg)
    fin_cases i
    · have hbr : ⁅x, slTwoZMod3Gen 0⁆ =
          (-(2 : ZMod 3) * c2) • slTwoZMod3Gen 1 + (-(2 : ZMod 3) * c1) • slTwoZMod3Gen 2 := by
        conv_lhs => rw [hxrepr]
        simp only [add_lie, smul_lie, lie_self, smul_zero, zero_add]
        rw [← lie_skew (slTwoZMod3Gen 1) (slTwoZMod3Gen 0), slTwoZMod3Gen_bracket_01,
          ← lie_skew (slTwoZMod3Gen 2) (slTwoZMod3Gen 0), slTwoZMod3Gen_bracket_02]
        module
      have hzero := hlin ![-c, -(2 : ZMod 3) * c2, -(2 : ZMod 3) * c1] (by
        have hc' : ⁅x, slTwoZMod3Gen 0⁆ = c • slTwoZMod3Gen 0 := hc.symm
        calc (-c) • slTwoZMod3Gen 0 + (-(2 : ZMod 3) * c2) • slTwoZMod3Gen 1 +
              (-(2 : ZMod 3) * c1) • slTwoZMod3Gen 2
            = (-c) • slTwoZMod3Gen 0 + ⁅x, slTwoZMod3Gen 0⁆ := by rw [hbr]; module
          _ = (-c) • slTwoZMod3Gen 0 + c • slTwoZMod3Gen 0 := by rw [hc']
          _ = 0 := by module)
      have hb2 : c2 = 0 := zmod3_two_mul_eq_zero (neg_eq_zero.mp (by simpa using hzero 1))
      have hb1 : c1 = 0 := zmod3_two_mul_eq_zero (neg_eq_zero.mp (by simpa using hzero 2))
      rw [mem_slTwoZMod3Line_iff]
      exact ⟨c0, by rw [hxrepr, hb1, hb2]; simp [Fin.isValue]⟩
    · have hbr : ⁅x, slTwoZMod3Gen 1⁆ =
          ((2 : ZMod 3) * c2) • slTwoZMod3Gen 0 + ((2 : ZMod 3) * c0) • slTwoZMod3Gen 2 := by
        conv_lhs => rw [hxrepr]
        simp only [add_lie, smul_lie, lie_self, smul_zero, add_zero]
        rw [slTwoZMod3Gen_bracket_01,
          ← lie_skew (slTwoZMod3Gen 2) (slTwoZMod3Gen 1), slTwoZMod3Gen_bracket_12]
        module
      have hzero := hlin ![(2 : ZMod 3) * c2, -c, (2 : ZMod 3) * c0] (by
        have hc' : ⁅x, slTwoZMod3Gen 1⁆ = c • slTwoZMod3Gen 1 := hc.symm
        calc ((2 : ZMod 3) * c2) • slTwoZMod3Gen 0 + (-c) • slTwoZMod3Gen 1 +
              ((2 : ZMod 3) * c0) • slTwoZMod3Gen 2
            = (-c) • slTwoZMod3Gen 1 + ⁅x, slTwoZMod3Gen 1⁆ := by rw [hbr]; module
          _ = (-c) • slTwoZMod3Gen 1 + c • slTwoZMod3Gen 1 := by rw [hc']
          _ = 0 := by module)
      have hb2 : c2 = 0 := zmod3_two_mul_eq_zero (by simpa using hzero 0)
      have hb0 : c0 = 0 := zmod3_two_mul_eq_zero (by simpa using hzero 2)
      rw [mem_slTwoZMod3Line_iff]
      exact ⟨c1, by rw [hxrepr, hb0, hb2]; simp [Fin.isValue]⟩
    · have hbr : ⁅x, slTwoZMod3Gen 2⁆ =
          (-(2 : ZMod 3) * c1) • slTwoZMod3Gen 0 + ((2 : ZMod 3) * c0) • slTwoZMod3Gen 1 := by
        conv_lhs => rw [hxrepr]
        simp only [add_lie, smul_lie, lie_self, smul_zero, add_zero]
        rw [slTwoZMod3Gen_bracket_02, slTwoZMod3Gen_bracket_12]
        module
      have hzero := hlin ![-(2 : ZMod 3) * c1, (2 : ZMod 3) * c0, -c] (by
        have hc' : ⁅x, slTwoZMod3Gen 2⁆ = c • slTwoZMod3Gen 2 := hc.symm
        calc (-(2 : ZMod 3) * c1) • slTwoZMod3Gen 0 + ((2 : ZMod 3) * c0) • slTwoZMod3Gen 1 +
              (-c) • slTwoZMod3Gen 2
            = ⁅x, slTwoZMod3Gen 2⁆ + (-c) • slTwoZMod3Gen 2 := by rw [← hbr]
          _ = c • slTwoZMod3Gen 2 + (-c) • slTwoZMod3Gen 2 := by rw [hc']
          _ = 0 := by module)
      have hb1 : c1 = 0 := zmod3_two_mul_eq_zero (neg_eq_zero.mp (by simpa using hzero 0))
      have hb0 : c0 = 0 := zmod3_two_mul_eq_zero (by simpa using hzero 1)
      rw [mem_slTwoZMod3Line_iff]
      exact ⟨c2, by rw [hxrepr, hb0, hb1]; simp [Fin.isValue]⟩

private theorem killingForm_slTwoZMod3Gen_eq_zero {i j : Fin 3} (hij : i ≠ j) :
    killingForm (ZMod 3) (sl (Fin 2) (ZMod 3)) (slTwoZMod3Gen i) (slTwoZMod3Gen j) = 0 := by
  have hk := TauCeti.killingForm_slFinTwoBasis (R := ZMod 3)
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp only [slTwoZMod3Gen, map_add, hk]; decide
  · simp only [slTwoZMod3Gen, map_sub, hk]; decide
  · simp only [slTwoZMod3Gen, map_add, LinearMap.add_apply, hk]; decide
  · exact (hij rfl).elim
  · simp only [slTwoZMod3Gen, map_add, map_sub, LinearMap.add_apply, hk]; decide
  · simp only [slTwoZMod3Gen, map_sub, LinearMap.sub_apply, hk]; decide
  · simp only [slTwoZMod3Gen, map_add, map_sub, LinearMap.sub_apply, hk]; decide
  · exact (hij rfl).elim

/-- **Positive `[Nontrivial]` ODAC witness**: `sl (Fin 2) (ZMod 3)` admits a `3`-term orthogonal
decomposition into abelian Cartan subalgebras, spanned by `h`, `e + f`, and `e - f`. -/
theorem hasODACOfCard_sl_fin_two_zmod_three :
    HasODACOfCard (ZMod 3) (sl (Fin 2) (ZMod 3)) 3 := by
  refine ⟨slTwoZMod3Line, inferInstance, inferInstance,
    slTwoZMod3Line_isAbelianCartan, slTwoZMod3Line_isInternal, ?_⟩
  intro i j hij x hx y hy
  obtain ⟨a, rfl⟩ := (mem_slTwoZMod3Line_iff i x).mp hx
  obtain ⟨b, rfl⟩ := (mem_slTwoZMod3Line_iff j y).mp hy
  simp [killingForm_slTwoZMod3Gen_eq_zero hij]

/-- **Negative `[Nontrivial]` ODAC witness**: `sl (Fin 2) (ZMod 2)` admits no ODAC, because it is
non-abelian while the identity matrix `I₂` spans a nontrivial center in characteristic `2`. -/
theorem not_hasODAC_sl_fin_two_zmod_two :
    ¬ HasODAC (ZMod 2) (sl (Fin 2) (ZMod 2)) := by
  refine not_hasODAC_of_center_ne_bot_of_not_isLieAbelian ?_ ?_
  · exact sl_non_abelian (Fin 2) (ZMod 2) (by decide)
  · intro hbot
    let I₂ : sl (Fin 2) (ZMod 2) := ⟨(1 : Matrix (Fin 2) (Fin 2) (ZMod 2)), by
      change Matrix.trace (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0
      simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
      decide⟩
    have hI₂_mem : I₂ ∈ _root_.LieAlgebra.center (ZMod 2) (sl (Fin 2) (ZMod 2)) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro X
      apply Subtype.ext
      rw [_root_.LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
      simp [I₂]
    rw [hbot, LieSubmodule.mem_bot] at hI₂_mem
    have h00 := congrArg (fun M : sl (Fin 2) (ZMod 2) ↦ M.val 0 0) hI₂_mem
    simp [I₂] at h00

end Witnesses

end PaperLib.LieAlgebra.SpecialLinear
