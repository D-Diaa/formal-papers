/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceFieldDescent
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceFieldNorm
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.MilnorNorm

/-!
# Milnor `K₂` Transfer and Projection Formulas for Congruence Covers

This module defines Kato's Milnor `K₂` transfer
`PaperLib.NumberTheory.ModularForms.meromorphicComapMilnorNorm` along `compactifiedQuotientComap`
for congruence subgroup towers `Γ(K) ≤ Δ ≤ H ≤ SL(2, ℤ)` and proves the left and right projection
formulas.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.meromorphicComapMilnorNorm`: Milnor `K₂` norm transfer
  `K₂(ℂ(X_Δ)) →+ K₂(ℂ(X_H))`.

## Main results

* `PaperLib.NumberTheory.ModularForms.meromorphicComapMilnorNorm_symbol₂_comap_left`,
  `PaperLib.NumberTheory.ModularForms.meromorphicComapMilnorNorm_symbol₂_comap_right`: left and
  right projection formulas against `compactifiedQuotientComap` and `subgroupFunctionFieldNorm`.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [H. Bass and J. Tate, *The Milnor ring of a global field*][bass-tate1973] (1973), Lecture Notes
  in Math. 342, Springer-Verlag, 349--446.
-/

public section

noncomputable section

open TauCeti TauCeti.RiemannSurface _root_.Subgroup.CompactifiedQuotient
open _root_.CongruenceSubgroup PaperLib.CongruenceSubgroup PaperLib.MilnorK
open scoped MatrixGroups

namespace PaperLib.NumberTheory.ModularForms

/-- Kato's Milnor `K₂` transfer `K₂(ℂ(X_Δ)) →+ K₂(ℂ(X_H))` along `compactifiedQuotientComap`
for congruence subgroups `Γ(K) ≤ Δ ≤ H`. -/
def meromorphicComapMilnorNorm {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : Gamma K ≤ Δ) (hΔH : Δ ≤ H) :
    MilnorKTheory.MilnorKGroup
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) 2 →+
      MilnorKTheory.MilnorKGroup
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) 2 :=
  let _instAlg := (_root_.Subgroup.compactifiedQuotientComap
    (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
  have _instFin := finiteDimensional_meromorphicFunction_of_le hK hΔH
  have _instSep := isSeparable_meromorphicFunction_of_le hK hΔH
  milnorK2Norm _ _

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.meromorphicComapMilnorNorm`. -/
theorem meromorphicComapMilnorNorm_def {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    (x : MilnorKTheory.MilnorKGroup
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) 2) :
    let _instAlg : Algebra
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
      (_root_.Subgroup.compactifiedQuotientComap
        (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
    have _instFin := finiteDimensional_meromorphicFunction_of_le hK hΔH
    have _instSep := isSeparable_meromorphicFunction_of_le hK hΔH
    meromorphicComapMilnorNorm K hK hΔH x =
      milnorK2Norm
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) x := by
  rw [meromorphicComapMilnorNorm]

/-- Left projection formula for `meromorphicComapMilnorNorm` against
`compactifiedQuotientComap`. -/
theorem meromorphicComapMilnorNorm_symbol₂_comap_left {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (v : (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
    meromorphicComapMilnorNorm K hK hΔH
        (MilnorKTheory.symbol₂
          (Units.map (_root_.Subgroup.compactifiedQuotientComap
            (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toMonoidHom u)
          v) =
      MilnorKTheory.symbol₂ u
        (Units.mk0 (subgroupFunctionFieldNorm hΔH (v : MeromorphicFunction _))
          (by
            let _instAlg := (_root_.Subgroup.compactifiedQuotientComap
              (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
            have _instFin := finiteDimensional_meromorphicFunction_of_le hK hΔH
            rw [subgroupFunctionFieldNorm_def]
            exact Algebra.norm_ne_zero_iff.mpr v.ne_zero)) := by
  let _instAlg := (_root_.Subgroup.compactifiedQuotientComap
    (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
  have _instFin := finiteDimensional_meromorphicFunction_of_le hK hΔH
  have _instSep := isSeparable_meromorphicFunction_of_le hK hΔH
  rw [meromorphicComapMilnorNorm_def]
  have h1 : Units.map (_root_.Subgroup.compactifiedQuotientComap
      (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toMonoidHom u =
      Units.map (algebraMap
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom u := by
    ext; rfl
  have hne_norm : Algebra.norm
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr v.ne_zero
  have h2 : Units.mk0 (subgroupFunctionFieldNorm hΔH (v : MeromorphicFunction _))
      (by rw [subgroupFunctionFieldNorm_def]; exact hne_norm) =
      Units.mk0 (Algebra.norm
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient))
        hne_norm := by
    apply Units.ext
    exact subgroupFunctionFieldNorm_def hΔH _
  rw [h1, h2]
  exact milnorK2Norm_symbol₂_algebraMap_left _ _ u v

/-- Right projection formula for `meromorphicComapMilnorNorm` against
`compactifiedQuotientComap`. -/
theorem meromorphicComapMilnorNorm_symbol₂_comap_right {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    (v : (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
    meromorphicComapMilnorNorm K hK hΔH
        (MilnorKTheory.symbol₂ v
          (Units.map (_root_.Subgroup.compactifiedQuotientComap
            (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toMonoidHom u)) =
      MilnorKTheory.symbol₂
        (Units.mk0 (subgroupFunctionFieldNorm hΔH (v : MeromorphicFunction _))
          (by
            let _instAlg := (_root_.Subgroup.compactifiedQuotientComap
              (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
            have _instFin := finiteDimensional_meromorphicFunction_of_le hK hΔH
            rw [subgroupFunctionFieldNorm_def]
            exact Algebra.norm_ne_zero_iff.mpr v.ne_zero))
        u := by
  let _instAlg := (_root_.Subgroup.compactifiedQuotientComap
    (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
  have _instFin := finiteDimensional_meromorphicFunction_of_le hK hΔH
  have _instSep := isSeparable_meromorphicFunction_of_le hK hΔH
  rw [meromorphicComapMilnorNorm_def]
  have h1 : Units.map (_root_.Subgroup.compactifiedQuotientComap
      (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toMonoidHom u =
      Units.map (algebraMap
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom u := by
    ext; rfl
  have hne_norm : Algebra.norm
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr v.ne_zero
  have h2 : Units.mk0 (subgroupFunctionFieldNorm hΔH (v : MeromorphicFunction _))
      (by rw [subgroupFunctionFieldNorm_def]; exact hne_norm) =
      Units.mk0 (Algebra.norm
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient))
        hne_norm := by
    apply Units.ext
    exact subgroupFunctionFieldNorm_def hΔH _
  rw [h1, h2]
  exact milnorK2Norm_symbol₂_algebraMap_right _ _ v u

end PaperLib.NumberTheory.ModularForms

end
