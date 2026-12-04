module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.DoubleFlagCriterion

import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalWitness
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.CrossRatioObstruction
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ExceptionalObstruction
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ExceptionalWitness
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.GramObstruction
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.OrthogonalObstruction
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.OrthogonalWitness

/-!
# Proof Assembly for the Littelmann--Stembridge Classification

This module assembles the complete proof under standard Lean axioms of the Littelmann--Stembridge
classification of
spherical symmetric double flag varieties across all nine Dynkin families (`A_l`, `B_l`, `C_l`,
`D_l`, `E_6`, `E_7`, `E_8`, `F_4`, `G_2`) by combining the geometric-Lie equivalence from
`DoubleFlagCriterion` with the explicit open-orbit witnesses (`ClassicalWitness`,
`OrthogonalWitness`, `ExceptionalWitness`) and the non-sphericity obstructions
(`CrossRatioObstruction`, `GramObstruction`, `OrthogonalObstruction`, `ExceptionalObstruction`).

## Main declarations

Under `TauCeti.DynkinType`:
* `isLieSphericalDoubleFlag_iff_inSphericalMaximalList`: Lie-algebraic symmetric double-flag
  classification over an algebraically closed field of characteristic `0`.

Under `TauCeti.DynkinType.ChevalleyDatum`:
* `littelmann_stembridge_spherical_doubleFlag_iff_proof`: geometric symmetric double-flag
  classification for a Chevalley datum over an algebraically closed field of characteristic `0`.
-/

public section

universe u

open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

namespace TauCeti.DynkinType

/-- Lie-algebraic Littelmann--Stembridge classification: for any valid Dynkin type `t`
(`ht : t.Valid`), any algebraically closed field `K` of characteristic `0`
(`[Field K] [IsAlgClosed K] [CharZero K]`), and any proper parabolic subset
`J : Set (Fin t.rank)` (`hJ : J ≠ Set.univ`), `t.IsLieSphericalDoubleFlag ht K J` holds if and
only if `J = {i}ᶜ` for some `i : Fin t.rank` with `t.InSphericalMaximalList (i.1 + 1)`. -/
theorem isLieSphericalDoubleFlag_iff_inSphericalMaximalList
    {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ) :
    t.IsLieSphericalDoubleFlag ht K J ↔
      ∃ i : Fin t.rank, J = {i}ᶜ ∧ t.InSphericalMaximalList (i.1 + 1) := by
  cases t with
  | A l =>
    have hl : 1 ≤ l := valid_A.mp ht
    constructor
    · intro hsph
      have hex : ∃ i : Fin (DynkinType.A l).rank, i ∉ J := by
        by_contra h
        exact hJ (Set.eq_univ_iff_forall.mpr fun i ↦ by by_contra hi; exact h ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_, (inSphericalMaximalList_A l (i.1 + 1)).mpr ⟨hl, by omega, i.isLt⟩⟩
      ext j
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro hj hji; exact hi (hji ▸ hj)
      · intro hne
        by_contra hj
        exact not_isLieSphericalDoubleFlag_A_of_not_maximal l ht K hne hj hi hsph
    · rintro ⟨i, rfl, _⟩
      exact isLieSphericalDoubleFlag_A_compl_singleton l ht K i
  | B l =>
    have hl : 2 ≤ l := valid_B.mp ht
    let i0 : Fin (DynkinType.B l).rank := ⟨0, by change 0 < l; omega⟩
    let il : Fin (DynkinType.B l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
    constructor
    · intro hsph
      by_cases h0 : J = {i0}ᶜ
      · exact ⟨i0, h0, (inSphericalMaximalList_B l _).mpr ⟨hl, Or.inl rfl⟩⟩
      · by_cases hlast : J = {il}ᶜ
        · exact ⟨il, hlast,
            (inSphericalMaximalList_B l _).mpr ⟨hl, Or.inr (by dsimp [il]; omega)⟩⟩
        · exact (not_isLieSphericalDoubleFlag_B l ht K hJ h0 hlast hsph).elim
    · rintro ⟨i, rfl, hi⟩
      rcases ((inSphericalMaximalList_B l _).mp hi).2 with h1 | hl'
      · have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
        subst heq
        exact isLieSphericalDoubleFlag_B_compl_zero l ht K
      · have heq : i = il := Fin.ext (by dsimp [il]; omega)
        subst heq
        exact isLieSphericalDoubleFlag_B_compl_last l ht K
  | C l =>
    have hl3 : 3 ≤ l := valid_C.mp ht
    have hl2 : 2 ≤ l := by omega
    let i0 : Fin (DynkinType.C l).rank := ⟨0, by change 0 < l; omega⟩
    let il : Fin (DynkinType.C l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
    constructor
    · intro hsph
      by_cases h0 : J = {i0}ᶜ
      · exact ⟨i0, h0, (inSphericalMaximalList_C l _).mpr ⟨hl2, Or.inl rfl⟩⟩
      · by_cases hlast : J = {il}ᶜ
        · exact ⟨il, hlast,
            (inSphericalMaximalList_C l _).mpr ⟨hl2, Or.inr (by dsimp [il]; omega)⟩⟩
        · exact (not_isLieSphericalDoubleFlag_C l ht K hJ h0 hlast hsph).elim
    · rintro ⟨i, rfl, hi⟩
      rcases ((inSphericalMaximalList_C l _).mp hi).2 with h1 | hl'
      · have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
        subst heq
        exact isLieSphericalDoubleFlag_C_compl_zero l ht K
      · have heq : i = il := Fin.ext (by dsimp [il]; omega)
        subst heq
        exact isLieSphericalDoubleFlag_C_compl_last l ht K
  | D l =>
    have hl : 4 ≤ l := valid_D.mp ht
    let i0 : Fin (DynkinType.D l).rank := ⟨0, by change 0 < l; omega⟩
    let ipen : Fin (DynkinType.D l).rank := ⟨l - 2, by change l - 2 < l; omega⟩
    let il : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
    constructor
    · intro hsph
      by_cases h0 : J = {i0}ᶜ
      · exact ⟨i0, h0, (inSphericalMaximalList_D l _).mpr ⟨hl, Or.inl rfl⟩⟩
      · by_cases hpen : J = {ipen}ᶜ
        · exact ⟨ipen, hpen,
            (inSphericalMaximalList_D l _).mpr ⟨hl, Or.inr (Or.inl (by dsimp [ipen]; omega))⟩⟩
        · by_cases hlast : J = {il}ᶜ
          · exact ⟨il, hlast,
              (inSphericalMaximalList_D l _).mpr ⟨hl, Or.inr (Or.inr (by dsimp [il]; omega))⟩⟩
          · exact (not_isLieSphericalDoubleFlag_D l ht K hJ h0 hpen hlast hsph).elim
    · rintro ⟨i, rfl, hi⟩
      rcases ((inSphericalMaximalList_D l _).mp hi).2 with h1 | hpen' | hl'
      · have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
        subst heq
        exact isLieSphericalDoubleFlag_D_compl_zero l ht K
      · have heq : i = ipen := Fin.ext (by dsimp [ipen]; omega)
        subst heq
        exact isLieSphericalDoubleFlag_D_compl_penult l ht K
      · have heq : i = il := Fin.ext (by dsimp [il]; omega)
        subst heq
        exact isLieSphericalDoubleFlag_D_compl_last l ht K
  | E6 =>
    let i0 : Fin DynkinType.E6.rank := ⟨0, by decide⟩
    let i5 : Fin DynkinType.E6.rank := ⟨5, by decide⟩
    constructor
    · intro hsph
      by_cases h0 : J = {i0}ᶜ
      · exact ⟨i0, h0, (inSphericalMaximalList_E6 _).mpr (Or.inl rfl)⟩
      · by_cases h5 : J = {i5}ᶜ
        · exact ⟨i5, h5, (inSphericalMaximalList_E6 _).mpr (Or.inr rfl)⟩
        · exact (not_isLieSphericalDoubleFlag_E6 ht K hJ h0 h5 hsph).elim
    · rintro ⟨i, rfl, hi⟩
      rcases (inSphericalMaximalList_E6 _).mp hi with h1 | h6
      · have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
        subst heq
        exact isLieSphericalDoubleFlag_E6_compl_zero ht K
      · have heq : i = i5 := Fin.ext (by dsimp [i5]; omega)
        subst heq
        exact isLieSphericalDoubleFlag_E6_compl_five ht K
  | E7 =>
    let i6 : Fin DynkinType.E7.rank := ⟨6, by decide⟩
    constructor
    · intro hsph
      by_cases h6 : J = {i6}ᶜ
      · exact ⟨i6, h6, (inSphericalMaximalList_E7 _).mpr rfl⟩
      · exact (not_isLieSphericalDoubleFlag_E7 ht K hJ h6 hsph).elim
    · rintro ⟨i, rfl, hi⟩
      have h7 : i.1 + 1 = 7 := (inSphericalMaximalList_E7 _).mp hi
      have heq : i = i6 := Fin.ext (by dsimp [i6]; omega)
      subst heq
      exact isLieSphericalDoubleFlag_E7_compl_six ht K
  | E8 =>
    constructor
    · intro hsph; exact (not_isLieSphericalDoubleFlag_E8 ht K hJ hsph).elim
    · rintro ⟨_, _, hi⟩; exact (not_inSphericalMaximalList_E8 _ hi).elim
  | F4 =>
    constructor
    · intro hsph; exact (not_isLieSphericalDoubleFlag_F4 ht K hJ hsph).elim
    · rintro ⟨_, _, hi⟩; exact (not_inSphericalMaximalList_F4 _ hi).elim
  | G2 =>
    constructor
    · intro hsph; exact (not_isLieSphericalDoubleFlag_G2 ht K hJ hsph).elim
    · rintro ⟨_, _, hi⟩; exact (not_inSphericalMaximalList_G2 _ hi).elim

namespace ChevalleyDatum

/-- Complete proof under standard Lean axioms of the Littelmann--Stembridge classification for
spherical symmetric
double flag varieties: for any valid Dynkin type `t` (`ht : t.Valid`), Chevalley datum
`D : ChevalleyDatum t ht`, algebraically closed field `K` of characteristic `0`
(`[Field K] [IsAlgClosed K] [CharZero K]`), and proper parabolic subset `J : Set (Fin t.rank)`
(`hJ : J ≠ Set.univ`), `HasOpenBorelDoubleFlagOrbit D K J J` holds if and only if `J = {i}ᶜ` for
some `i : Fin t.rank` with `t.InSphericalMaximalList (i.1 + 1)`. -/
theorem littelmann_stembridge_spherical_doubleFlag_iff_proof
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ) :
    HasOpenBorelDoubleFlagOrbit D K J J ↔
      ∃ i : Fin t.rank, J = {i}ᶜ ∧ t.InSphericalMaximalList (i.1 + 1) := by
  rw [D.hasOpenBorelDoubleFlagOrbit_iff_isLieSphericalDoubleFlag K J]
  exact isLieSphericalDoubleFlag_iff_inSphericalMaximalList K hJ

end ChevalleyDatum

end TauCeti.DynkinType
