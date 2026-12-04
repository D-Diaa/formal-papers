/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.LocalMonodromy

import TauCeti.Analysis.Complex.Fuchsian.Compactification.Divisor
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Closed-Form Dimension Formulas for Character Eigenspaces via Riemann–Roch

For finite-index subgroups `Γ ≤ H ≤ SL(2, ℤ)` with `Γ.Normal`, `Γ ≤ Γ(3)`, and `-1 ∈ H`, a
weight `k ≥ 2`, and a character `χ : H →* ℂˣ` trivial on `Γ` with `χ(-1) = (-1)^k`, this module:

1. Computes exact degrees of `floorDivisor` and `floorCuspDivisor` via the projection formula for
   `X(Γ) → X(H)`.
2. Proves specialty vanishing for `k ≥ 3` and exact weight-2 specialty (`0` for modular forms,
   `if χ = 1 then 1 else 0` for cusp forms) via `canonicalQuot`.
3. Deduces closed-form formulas `finrank_modularFormEigenspace_eq` and
   `finrank_cuspFormEigenspace_eq`.

## References

- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §3.5 and §7.5.
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §2.6.
- N.-P. Skoruppa, *Über den Zusammenhang zwischen Jacobiformen und Modulformen halbganzen
  Gewichts*, Bonner Mathematische Schriften 159, 1985.
-/

public noncomputable section

open ModularForm

namespace PaperLib.VectorValuedModular

open UpperHalfPlane Matrix Matrix.SpecialLinearGroup Subgroup Subgroup.CompactifiedQuotient
open TauCeti TauCeti.RiemannSurface TauCeti.Fuchsian AlgebraicGeometry
open Filter Topology Complex
open scoped MatrixGroups ModularForm Manifold Pointwise

private instance compactSpace_compactifiedQuotient_cyclic (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] : CompactSpace (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  Γ.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- For finite-index `Γ ≤ H ≤ SL(2, ℤ)`, `Γ.map sl2zToPSL2R` has finite relative index in
`H.map sl2zToPSL2R`. -/
theorem isFiniteRelIndex_sl2z {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hle : Γ ≤ H) : (Γ.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) := by
  refine ⟨fun h0 ↦ ?_⟩
  have h1 : Γ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hle
  have h2 : H.map sl2zToPSL2R ≤ psl2zToPSL2R.range := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hmul := Subgroup.relIndex_mul_relIndex (H := Γ.map sl2zToPSL2R) (K := H.map sl2zToPSL2R)
    (L := psl2zToPSL2R.range) h1 h2
  rw [h0, zero_mul] at hmul
  exact Subgroup.IsFiniteRelIndex.relIndex_ne_zero (H := Γ.map sl2zToPSL2R)
    (K := psl2zToPSL2R.range) hmul.symm

/-! ### 4. Degree Formulas for `floorDivisor` and `floorCuspDivisor` -/

theorem degree_compactifiedQuotientMap_mul_index {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] (hle : Γ ≤ H) (hneg : (-1 : SL(2, ℤ)) ∈ H) :
    let _ : (Γ.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) :=
      isFiniteRelIndex_sl2z hle
    RiemannSurface.degree
        (compactifiedQuotientFiniteHolomorphicMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) *
      H.index = Γ.withCenter.index := by
  let _ : (Γ.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) :=
    isFiniteRelIndex_sl2z hle
  let pMap := compactifiedQuotientFiniteHolomorphicMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
  have hfun : (jMapToSphere Γ : (Γ.map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) =
      ((jMapToSphere H).comp pMap : (Γ.map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) := by
    funext x
    cases x with
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | _ z =>
        simp [pMap, jMapToSphere_ofQuotient, coe_compactifiedQuotientFiniteHolomorphicMap,
          compactifiedQuotientMap_ofQuotient]
    | ofCusp C =>
      simp [pMap, jMapToSphere_ofCusp, coe_compactifiedQuotientFiniteHolomorphicMap,
        compactifiedQuotientMap_ofCusp]
  have hdeg : RiemannSurface.degree (jMapToSphere Γ) =
      RiemannSurface.degree (jMapToSphere H) * RiemannSurface.degree pMap := by
    have hcomp := RiemannSurface.degree_comp (jMapToSphere H) pMap
    have heq : jMapToSphere Γ = (jMapToSphere H).comp pMap := by
      cases h1 : jMapToSphere Γ
      cases h2 : (jMapToSphere H).comp pMap
      rw [h1, h2] at hfun
      simp only [FiniteHolomorphicMap.mk.injEq]
      exact hfun
    rw [heq, hcomp]
  have hwc : H.withCenter = H := by
    rw [Subgroup.withCenter_eq_self_iff]
    intro c hc
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hc with rfl | rfl
    · exact H.one_mem
    · exact hneg
  rw [degree_jMapToSphere Γ, degree_jMapToSphere H, hwc] at hdeg
  linarith

private lemma divisor_degree_eq_finsum {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (D : Divisor ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)) :
    (D.degree : ℂ) = ∑ᶠ y : (H.map sl2zToPSL2R).CompactifiedQuotient,
      (D.coeff (pointPlaceEquiv H y) : ℂ) := by
  classical
  rw [Divisor.degree_eq_sum_support, Int.cast_sum]
  have hdeg1 : ∀ P ∈ D.support, ((D P * (P.degree : ℤ) : ℤ) : ℂ) = (D.coeff P : ℂ) := fun P _ ↦ by
    rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField (isFunctionField_meromorphicFunction H),
      Nat.cast_one, mul_one]; rfl
  rw [Finset.sum_congr rfl hdeg1]
  rw [finsum_eq_sum_of_support_subset _ (s := D.support.image (pointPlaceEquiv H).symm) (by
    intro y hy
    simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hy
    exact Finset.mem_image.mpr ⟨pointPlaceEquiv H y, Finsupp.mem_support_iff.mpr hy,
      Equiv.symm_apply_apply _ _⟩)]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ (pointPlaceEquiv H).symm.injective h)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Equiv.apply_symm_apply]

private lemma ramIdx_eq_two_of_ellipticTwo {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) (hneg : (-1 : SL(2, ℤ)) ∈ H)
    {c : SL(2, ℤ) ⧸ H} (hc : c ∈ ellipticTwoCosets H) :
    ramIdx hle (ellipticTwoPoint H c) = 2 := by
  induction c using Quotient.inductionOn' with
  | _ g =>
    rw [ellipticTwoPoint_mk]
    have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
        (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) =
        ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I)) :=
      compactifiedQuotientMap_ofQuotient _ _
    rw [← hmap, ramIdx_eq_localMultiplicity hle]
    have hmul := localMultiplicity_jMapToSphere_eq_mul_compactifiedQuotientMap hle
      (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I)))
    rw [hmap] at hmul
    have hjΓ : localMultiplicity (jMapToSphere Γ)
        (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) = 2 := by
      rw [localMultiplicity_jMapToSphere_ofQuotient_of_gamma3 hΓ]
      have horb : (Quotient.mk'' (g⁻¹ • UpperHalfPlane.I) :
          MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.I :=
        Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩)
      rw [horb, TauCeti.ModularGroup.ellipticOrder_I]
    have hjH : localMultiplicity (jMapToSphere H)
        (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) = 1 := by
      have hst := localMultiplicity_jMapToSphere_mul_natCard_stabilizer H (g⁻¹ • UpperHalfPlane.I)
      have horb : (Quotient.mk'' (g⁻¹ • UpperHalfPlane.I) :
          MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.I :=
        Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩)
      rw [horb, TauCeti.ModularGroup.ellipticOrder_I,
        (natCard_stabilizer_I_eq_two_iff hneg g).mpr hc] at hst
      omega
    rw [hjΓ, hjH, one_mul] at hmul
    exact hmul.symm

private lemma ramIdx_eq_three_of_ellipticThree {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) (hneg : (-1 : SL(2, ℤ)) ∈ H)
    {c : SL(2, ℤ) ⧸ H} (hc : c ∈ ellipticThreeCosets H) :
    ramIdx hle (ellipticThreePoint H c) = 3 := by
  induction c using Quotient.inductionOn' with
  | _ g =>
    rw [ellipticThreePoint_mk]
    have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
        (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) =
        ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ)) :=
      compactifiedQuotientMap_ofQuotient _ _
    rw [← hmap, ramIdx_eq_localMultiplicity hle]
    have hmul := localMultiplicity_jMapToSphere_eq_mul_compactifiedQuotientMap hle
      (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ)))
    rw [hmap] at hmul
    have hjΓ : localMultiplicity (jMapToSphere Γ)
        (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) = 3 := by
      rw [localMultiplicity_jMapToSphere_ofQuotient_of_gamma3 hΓ]
      have horb : (Quotient.mk'' (g⁻¹ • UpperHalfPlane.ρ) :
          MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.ρ :=
        Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩)
      rw [horb, TauCeti.ModularGroup.ellipticOrder_ρ]
    have hjH : localMultiplicity (jMapToSphere H)
        (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) = 1 := by
      have hst := localMultiplicity_jMapToSphere_mul_natCard_stabilizer H (g⁻¹ • UpperHalfPlane.ρ)
      have horb : (Quotient.mk'' (g⁻¹ • UpperHalfPlane.ρ) :
          MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.ρ :=
        Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩)
      rw [horb, TauCeti.ModularGroup.ellipticOrder_ρ,
        (natCard_stabilizer_rho_eq_three_iff hneg g).mpr hc] at hst
      omega
    rw [hjΓ, hjH, one_mul] at hmul
    exact hmul.symm

private lemma ramIdx_eq_one_of_not_branch {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) (hneg : (-1 : SL(2, ℤ)) ∈ H)
    {y : (H.map sl2zToPSL2R).CompactifiedQuotient}
    (hy2 : ∀ c ∈ ellipticTwoCosets H, ellipticTwoPoint H c ≠ y)
    (hy3 : ∀ c ∈ ellipticThreeCosets H, ellipticThreePoint H c ≠ y)
    (hyC : ∀ C : (H.map sl2zToPSL2R).CuspOrbit, ofCusp C ≠ y) :
    ramIdx hle y = 1 := by
  cases y with
  | ofCusp C => exact (hyC C rfl).elim
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | _ z =>
      have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
          (ofQuotient (Quotient.mk _ z)) = ofQuotient (Quotient.mk _ z) :=
        compactifiedQuotientMap_ofQuotient _ _
      rw [← hmap, ramIdx_eq_localMultiplicity hle]
      have hmul := localMultiplicity_jMapToSphere_eq_mul_compactifiedQuotientMap hle
        (ofQuotient (Quotient.mk _ z))
      rw [hmap, localMultiplicity_jMapToSphere_ofQuotient_of_gamma3 hΓ] at hmul
      have hst := localMultiplicity_jMapToSphere_mul_natCard_stabilizer H z
      -- Show `Nat.card (stabilizer (H.map sl2zToPSL2R) z) = 1`.
      by_cases hI : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
          Quotient.mk'' UpperHalfPlane.I
      · obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hI.symm)
        have hz_eq : z = g⁻¹ • UpperHalfPlane.I := by
          change g • z = UpperHalfPlane.I at hg
          rw [← hg, inv_smul_smul]
        rw [hz_eq] at hmul hst
        have hnot2 : (g : SL(2, ℤ) ⧸ H) ∉ ellipticTwoCosets H := fun hc ↦
          hy2 (g : SL(2, ℤ) ⧸ H) hc (by rw [ellipticTwoPoint_mk, ← hz_eq])
        have hst1 : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R)
            (g⁻¹ • UpperHalfPlane.I)) = 1 := by
          have horb : (Quotient.mk'' (g⁻¹ • UpperHalfPlane.I) :
              MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.I :=
            Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩)
          rw [horb, TauCeti.ModularGroup.ellipticOrder_I] at hst
          have hdvd : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R)
              (g⁻¹ • UpperHalfPlane.I)) ∣ 2 :=
            ⟨localMultiplicity (jMapToSphere H)
              (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))), by linarith⟩
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
          · exact h1
          · exact (hnot2 ((natCard_stabilizer_I_eq_two_iff hneg g).mp h2)).elim
        rw [hst1, mul_one] at hst
        rw [← hst] at hmul
        have hpos : 0 < localMultiplicity (jMapToSphere H)
            (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) :=
          RiemannSurface.localMultiplicity_pos (jMapToSphere H) _
        have : localMultiplicity (jMapToSphere H)
            (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) * 1 =
          localMultiplicity (jMapToSphere H)
            (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) *
          localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
            (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) := by
          rw [mul_one]; exact hmul
        rw [hz_eq]
        exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
      · by_cases hρ : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
            Quotient.mk'' UpperHalfPlane.ρ
        · obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hρ.symm)
          have hz_eq : z = g⁻¹ • UpperHalfPlane.ρ := by
            change g • z = UpperHalfPlane.ρ at hg
            rw [← hg, inv_smul_smul]
          rw [hz_eq] at hmul hst
          have hnot3 : (g : SL(2, ℤ) ⧸ H) ∉ ellipticThreeCosets H := fun hc ↦
            hy3 (g : SL(2, ℤ) ⧸ H) hc (by rw [ellipticThreePoint_mk, ← hz_eq])
          have hst1 : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R)
              (g⁻¹ • UpperHalfPlane.ρ)) = 1 := by
            have horb : (Quotient.mk'' (g⁻¹ • UpperHalfPlane.ρ) :
                MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.ρ :=
              Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩)
            rw [horb, TauCeti.ModularGroup.ellipticOrder_ρ] at hst
            have hdvd : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R)
                (g⁻¹ • UpperHalfPlane.ρ)) ∣ 3 :=
              ⟨localMultiplicity (jMapToSphere H)
                (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))), by linarith⟩
            rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
            · exact h1
            · exact (hnot3 ((natCard_stabilizer_rho_eq_three_iff hneg g).mp h3)).elim
          rw [hst1, mul_one] at hst
          rw [← hst] at hmul
          have hpos : 0 < localMultiplicity (jMapToSphere H)
              (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) :=
            RiemannSurface.localMultiplicity_pos (jMapToSphere H) _
          have : localMultiplicity (jMapToSphere H)
              (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) * 1 =
            localMultiplicity (jMapToSphere H)
              (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) *
            localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
              (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) := by
            rw [mul_one]; exact hmul
          rw [hz_eq]
          exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
        · have hell : TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' z) = 1 := by
            rw [TauCeti.ModularGroup.ellipticOrder_mk]
            exact TauCeti.ModularGroup.card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ
              z hI hρ
          rw [hell] at hmul
          exact Nat.eq_one_of_mul_eq_one_left hmul.symm

/-- Exact degree formula for `floorDivisor`. -/
theorem degree_floorDivisor_eq {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal] [Fintype (H.map sl2zToPSL2R).CuspOrbit]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H)
    (hneg : (-1 : SL(2, ℤ)) ∈ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    ((floorDivisor hΓ hle hk χ e he u hu hu_coc).degree : ℂ) =
      (H.index : ℂ) * (k : ℂ) / 12 -
        ∑ c ∈ (ellipticTwoCosets H).attach,
          scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
            (ellipticTwoChar χ c.1 c.2 : ℂ)) -
        ∑ c ∈ (ellipticThreeCosets H).attach,
          scalarAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
            (ellipticThreeChar χ c.1 c.2 : ℂ)) -
        ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
          scalarAlpha (cuspChar H hneg χ C : ℂ) := by
  classical
  let _ : (Γ.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) :=
    isFiniteRelIndex_sl2z hle
  let pMap := compactifiedQuotientFiniteHolomorphicMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
  let D := twistedDivisor hΓ hk e he u hu
  let F := floorDivisor hΓ hle hk χ e he u hu hu_coc
  -- 1. Projection formula: `(D.degree : ℂ) = deg(pMap) * ∑ᶠ y, (D(lift y) : ℂ) / (ramIdx y : ℂ)`.
  let g_wt : (H.map sl2zToPSL2R).CompactifiedQuotient → ℂ := fun y ↦
    (D.coeff (pointPlaceEquiv Γ (liftPoint hle y)) : ℂ) / (ramIdx hle y : ℂ)
  have hg_fin : (Function.support g_wt).Finite := by
    refine ((D.support.image (fun Q ↦ compactifiedQuotientMap
        (Subgroup.map_mono (f := sl2zToPSL2R) hle)
          ((pointPlaceEquiv Γ).symm Q))).finite_toSet).subset ?_
    intro y hy
    simp only [Function.mem_support, g_wt, ne_eq, div_eq_zero_iff, Int.cast_eq_zero,
      Nat.cast_eq_zero, not_or] at hy
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨pointPlaceEquiv Γ (liftPoint hle y), Finsupp.mem_support_iff.mpr hy.1, ?_⟩
    rw [Equiv.symm_apply_apply, compactifiedQuotientMap_liftPoint]
  have hproj := RiemannSurface.finsum_localMultiplicity_mul_comp (R := ℂ)
    (f := (pMap : (Γ.map sl2zToPSL2R).CompactifiedQuotient → _))
    (d := RiemannSurface.degree pMap)
    (fun y ↦ pMap.finite_fiber y)
    (fun y ↦ RiemannSurface.fiberMultiplicitySum_eq_degree
      pMap.holomorphic pMap.not_eventuallyConst y) hg_fin
  have hlhs_proj : (∑ᶠ x, (localMultiplicity pMap x : ℂ) * g_wt (pMap x)) = (D.degree : ℂ) := by
    rw [divisor_degree_eq_finsum D]
    congr 1; funext x
    dsimp only [g_wt, pMap]
    rw [coe_compactifiedQuotientFiniteHolomorphicMap,
      coeff_twistedDivisor_eq_of_map_eq hΓ hle hk χ he hu hu_coc
        (compactifiedQuotientMap_liftPoint hle _),
      ramIdx_eq_localMultiplicity hle x]
    have hpos : (localMultiplicity
        (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (localMultiplicity_compactifiedQuotientMap_pos hle x).ne'
    exact mul_div_cancel₀ _ hpos
  rw [hlhs_proj] at hproj
  have hD_deg : (D.degree : ℂ) = (Γ.withCenter.index : ℂ) * (k : ℂ) / 12 := by
    have h1 : D.degree = (divisorOfModularForm hΓ hk e he).degree := by
      dsimp only [D]
      rw [twistedDivisor_def, Divisor.degree_sub,
        Divisor.degree_principal (isFunctionField_meromorphicFunction Γ), sub_zero]
    have h12 := twelve_mul_degree_divisorOfModularForm hΓ hk e he
    have h12C : (12 : ℂ) * (D.degree : ℂ) = (k : ℂ) * (Γ.withCenter.index : ℂ) := by
      rw [h1]; exact_mod_cast h12
    linear_combination h12C / 12
  have hdeg_p : RiemannSurface.degree pMap * H.index = Γ.withCenter.index :=
    degree_compactifiedQuotientMap_mul_index hle hneg
  have hdeg_p_pos : (RiemannSurface.degree pMap : ℂ) ≠ 0 := by
    have hidx : 0 < Γ.withCenter.index := Subgroup.index_pos
    have : 0 < RiemannSurface.degree pMap := by
      by_contra h0; push Not at h0
      have h0' : RiemannSurface.degree pMap = 0 := Nat.le_zero.mp h0
      rw [h0', zero_mul] at hdeg_p; omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hsum_g : (∑ᶠ y, g_wt y) = (H.index : ℂ) * (k : ℂ) / 12 := by
    apply mul_left_cancel₀ hdeg_p_pos
    rw [← hproj, hD_deg]
    have hdegC : (RiemannSurface.degree pMap : ℂ) * (H.index : ℂ) = (Γ.withCenter.index : ℂ) := by
      exact_mod_cast hdeg_p
    linear_combination (k : ℂ) / 12 * hdegC.symm
  -- 2. Express `F.degree` as `∑ᶠ y, (g_wt y - rem y)` where `rem y` is supported on branch points.
  let rem : (H.map sl2zToPSL2R).CompactifiedQuotient → ℂ := fun y ↦
    g_wt y - (F.coeff (pointPlaceEquiv H y) : ℂ)
  have hrem_eq : ∀ y, rem y =
      ((D.coeff (pointPlaceEquiv Γ (liftPoint hle y)) % (ramIdx hle y : ℤ) : ℤ) : ℂ) /
        (ramIdx hle y : ℂ) := fun y ↦ by
    dsimp only [rem, g_wt, F]
    have hF_y : (floorDivisor hΓ hle hk χ e he u hu hu_coc).coeff (pointPlaceEquiv H y) =
        D.coeff (pointPlaceEquiv Γ (liftPoint hle y)) / (ramIdx hle y : ℤ) := by
      have h := coeff_floorDivisor hΓ hle hk χ e he u hu hu_coc (liftPoint hle y)
      rw [compactifiedQuotientMap_liftPoint, ← ramIdx_eq_localMultiplicity hle,
        compactifiedQuotientMap_liftPoint] at h
      exact h
    rw [hF_y]
    have hpos : (ramIdx hle y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ramIdx_pos hle y).ne'
    have hdiv : (D.coeff (pointPlaceEquiv Γ (liftPoint hle y)) : ℂ) =
        (ramIdx hle y : ℂ) * ((D.coeff (pointPlaceEquiv Γ (liftPoint hle y)) /
          (ramIdx hle y : ℤ) : ℤ) : ℂ) +
        ((D.coeff (pointPlaceEquiv Γ (liftPoint hle y)) % (ramIdx hle y : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast (Int.mul_ediv_add_emod _ _).symm
    field_simp [hpos]; linear_combination hdiv
  let E2_pts : Finset (H.map sl2zToPSL2R).CompactifiedQuotient :=
    (ellipticTwoCosets H).image (ellipticTwoPoint H)
  let E3_pts : Finset (H.map sl2zToPSL2R).CompactifiedQuotient :=
    (ellipticThreeCosets H).image (ellipticThreePoint H)
  let C_pts : Finset (H.map sl2zToPSL2R).CompactifiedQuotient :=
    Finset.univ.image (ofCusp (Γ := H.map sl2zToPSL2R))
  let B_pts := E2_pts ∪ E3_pts ∪ C_pts
  have hrem_supp : Function.support rem ⊆ (B_pts : Set _) := by
    intro y hy
    by_contra hnot
    apply hy
    rw [hrem_eq y]
    have hy2 : ∀ c ∈ ellipticTwoCosets H, ellipticTwoPoint H c ≠ y := fun c hc hEq ↦ hnot <|
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨c, hc, hEq⟩)))
    have hy3 : ∀ c ∈ ellipticThreeCosets H, ellipticThreePoint H c ≠ y := fun c hc hEq ↦ hnot <|
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c, hc, hEq⟩)))
    have hyC : ∀ C : (H.map sl2zToPSL2R).CuspOrbit, ofCusp C ≠ y := fun C hEq ↦ hnot <|
      Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨C, Finset.mem_univ _, hEq⟩))
    rw [ramIdx_eq_one_of_not_branch hΓ hle hneg hy2 hy3 hyC]
    simp
  have hF_fin : (Function.support (fun y ↦ (F.coeff (pointPlaceEquiv H y) : ℂ))).Finite := by
    refine (F.support.image (pointPlaceEquiv H).symm).finite_toSet.subset ?_
    intro y hy
    simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hy
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨pointPlaceEquiv H y,
      Finsupp.mem_support_iff.mpr hy, Equiv.symm_apply_apply _ _⟩)
  have hF_deg : (F.degree : ℂ) = (∑ᶠ y, g_wt y) - ∑ᶠ y, rem y := by
    rw [divisor_degree_eq_finsum F]
    have hsub : (fun y ↦ (F.coeff (pointPlaceEquiv H y) : ℂ)) = fun y ↦ g_wt y - rem y :=
      funext fun y ↦ by dsimp only [rem]; ring
    rw [hsub, finsum_sub_distrib hg_fin (B_pts.finite_toSet.subset hrem_supp)]
  rw [hF_deg, hsum_g, finsum_eq_sum_of_support_subset _ hrem_supp]
  -- 3. Disjointness of `E2_pts`, `E3_pts`, `C_pts`.
  have hdisj23 : Disjoint E2_pts E3_pts := by
    rw [Finset.disjoint_left]
    intro y hy2 hy3
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hy2
    obtain ⟨c₃, _, hEq⟩ := Finset.mem_image.mp hy3
    induction c₂ using Quotient.inductionOn' with
    | _ g₂ =>
      induction c₃ using Quotient.inductionOn' with
      | _ g₃ =>
        rw [ellipticTwoPoint_mk, ellipticThreePoint_mk] at hEq
        have hq : (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ)
            (g₃⁻¹ • UpperHalfPlane.ρ)) =
            Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ)
              (g₂⁻¹ • UpperHalfPlane.I) :=
          ofQuotient.inj hEq
        obtain ⟨⟨_, h, _, rfl⟩, hsmul⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hq)
        have horb : (Quotient.mk'' UpperHalfPlane.I :
            MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.ρ := by
          apply Quotient.sound
          exact MulAction.orbitRel_apply.mpr ⟨g₂ * h⁻¹ * g₃⁻¹, by
            change (g₂ * h⁻¹ * g₃⁻¹) • UpperHalfPlane.ρ = UpperHalfPlane.I
            have hsmul' : h • (g₂⁻¹ • UpperHalfPlane.I) = g₃⁻¹ • UpperHalfPlane.ρ := by
              simpa [UpperHalfPlane.sl2zToPSL2R_smul] using hsmul
            rw [mul_smul, mul_smul, ← hsmul', inv_smul_smul, smul_inv_smul]⟩
        have hord := congrArg TauCeti.ModularGroup.ellipticOrder horb
        rw [TauCeti.ModularGroup.ellipticOrder_I, TauCeti.ModularGroup.ellipticOrder_ρ] at hord
        norm_num at hord
  have hdisj23C : Disjoint (E2_pts ∪ E3_pts) C_pts := by
    rw [Finset.disjoint_left]
    intro y hy hyC
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hyC
    rcases Finset.mem_union.mp hy with h2 | h3
    · obtain ⟨c, _, hEq⟩ := Finset.mem_image.mp h2
      induction c using Quotient.inductionOn' with
      | _ g => rw [ellipticTwoPoint_mk] at hEq; cases hEq
    · obtain ⟨c, _, hEq⟩ := Finset.mem_image.mp h3
      induction c using Quotient.inductionOn' with
      | _ g => rw [ellipticThreePoint_mk] at hEq; cases hEq
  dsimp only [B_pts]
  rw [Finset.sum_union hdisj23C, Finset.sum_union hdisj23]
  -- 4. Evaluate each of the 3 sums using local monodromy.
  have hsum2 : ∑ y ∈ E2_pts, rem y =
      ∑ c ∈ (ellipticTwoCosets H).attach,
        scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
          (ellipticTwoChar χ c.1 c.2 : ℂ)) := by
    rw [Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h ↦ injOn_ellipticTwoPoint hneg hc₁ hc₂ h),
      ← Finset.sum_attach (ellipticTwoCosets H)]
    refine Finset.sum_congr rfl fun ⟨c, hc⟩ _ ↦ ?_
    induction c using Quotient.inductionOn' with
    | _ g =>
      rw [hrem_eq, ramIdx_eq_two_of_ellipticTwo hΓ hle hneg hc]
      have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
          (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) =
          ellipticTwoPoint H (g : SL(2, ℤ) ⧸ H) := by
        rw [ellipticTwoPoint_mk, compactifiedQuotientMap_ofQuotient]; rfl
      rw [coeff_twistedDivisor_eq_of_map_eq hΓ hle hk χ he hu hu_coc
        ((compactifiedQuotientMap_liftPoint hle _).trans hmap.symm)]
      rw [← ellipticTwo_monodromy hΓ hk χ he hu hu_coc g hc]
      have hsc := scalarAlpha_exp_int_div (e := 2) (by norm_num : 0 < 2)
        (D.coeff (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I)))))
      simpa [D] using hsc.symm
  have hsum3 : ∑ y ∈ E3_pts, rem y =
      ∑ c ∈ (ellipticThreeCosets H).attach,
        scalarAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
          (ellipticThreeChar χ c.1 c.2 : ℂ)) := by
    rw [Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h ↦ injOn_ellipticThreePoint hneg hc₁ hc₂ h),
      ← Finset.sum_attach (ellipticThreeCosets H)]
    refine Finset.sum_congr rfl fun ⟨c, hc⟩ _ ↦ ?_
    induction c using Quotient.inductionOn' with
    | _ g =>
      rw [hrem_eq, ramIdx_eq_three_of_ellipticThree hΓ hle hneg hc]
      have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
          (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) =
          ellipticThreePoint H (g : SL(2, ℤ) ⧸ H) := by
        rw [ellipticThreePoint_mk, compactifiedQuotientMap_ofQuotient]; rfl
      rw [coeff_twistedDivisor_eq_of_map_eq hΓ hle hk χ he hu hu_coc
        ((compactifiedQuotientMap_liftPoint hle _).trans hmap.symm)]
      rw [← ellipticThree_monodromy hΓ hk χ he hu hu_coc g hc]
      have hsc := scalarAlpha_exp_int_div (e := 3) (by norm_num : 0 < 3)
        (D.coeff (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ)))))
      simpa [D] using hsc.symm
  have hsumC : ∑ y ∈ C_pts, rem y =
      ∑ C : (H.map sl2zToPSL2R).CuspOrbit, scalarAlpha (cuspChar H hneg χ C : ℂ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    obtain ⟨g, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
        (ofCusp (Γ.cuspOrbitOfSL2Z g)) = ofCusp (H.cuspOrbitOfSL2Z g) := by
      rw [compactifiedQuotientMap_ofCusp]
      congr 1
      exact Subtype.ext (by simp [Subgroup.cuspOrbitMap_val, Subgroup.cuspOrbitOfSL2Z_val])
    rw [hrem_eq, ← hmap, ramIdx_eq_localMultiplicity hle,
      coeff_twistedDivisor_eq_of_map_eq hΓ hle hk χ he hu hu_coc
        (compactifiedQuotientMap_liftPoint hle _),
      ← cusp_monodromy hΓ hle hneg hk χ he hu hu_coc g,
      scalarAlpha_exp_int_div (localMultiplicity_compactifiedQuotientMap_pos hle _)]
  rw [hsum2, hsum3, hsumC]
  ring

/-- Exact degree difference between `floorDivisor` and `floorCuspDivisor`. -/
theorem degree_floorCuspDivisor_eq {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal] [Fintype (H.map sl2zToPSL2R).CuspOrbit]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H)
    (hneg : (-1 : SL(2, ℤ)) ∈ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    ((floorCuspDivisor hΓ hle hk χ e he u hu hu_coc).degree : ℂ) =
      ((floorDivisor hΓ hle hk χ e he u hu hu_coc).degree : ℂ) -
        ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
          if (cuspChar H hneg χ C : ℂ) = 1 then (1 : ℂ) else 0 := by
  classical
  let F := floorDivisor hΓ hle hk χ e he u hu hu_coc
  let Fc := floorCuspDivisor hΓ hle hk χ e he u hu hu_coc
  have hdiff : ∀ y, (Fc.coeff (pointPlaceEquiv H y) : ℂ) - (F.coeff (pointPlaceEquiv H y) : ℂ) =
      match y with
      | ofQuotient _ => 0
      | ofCusp C => -(if (cuspChar H hneg χ C : ℂ) = 1 then (1 : ℂ) else 0) := by
    intro y
    cases y with
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | _ z =>
        have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
            (ofQuotient (Quotient.mk _ z)) = ofQuotient (Quotient.mk _ z) :=
          compactifiedQuotientMap_ofQuotient _ _
        conv_lhs => rw [← hmap]
        dsimp only [Fc, F]
        rw [coeff_floorCuspDivisor, coeff_floorDivisor, coeff_cuspDivisor_ofQuotient, sub_zero,
          sub_self]
    | ofCusp C =>
      obtain ⟨g, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
      have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
          (ofCusp (Γ.cuspOrbitOfSL2Z g)) = ofCusp (H.cuspOrbitOfSL2Z g) := by
        rw [compactifiedQuotientMap_ofCusp]
        congr 1
        exact Subtype.ext (by simp [Subgroup.cuspOrbitMap_val, Subgroup.cuspOrbitOfSL2Z_val])
      conv_lhs => rw [← hmap]
      dsimp only [Fc, F]
      rw [coeff_floorCuspDivisor, coeff_floorDivisor, coeff_cuspDivisor_ofCusp]
      have hmon := cusp_monodromy hΓ hle hneg hk χ he hu hu_coc g
      have hint := int_sub_one_ediv_eq (localMultiplicity_compactifiedQuotientMap_pos hle _) _ hmon
      change (((_ - 1) / _ : ℤ) : ℂ) - ((_ / _ : ℤ) : ℂ) = _
      rw [hint]
      ring
  have hsub : ((Fc - F).degree : ℂ) =
      -(∑ C : (H.map sl2zToPSL2R).CuspOrbit,
        if (cuspChar H hneg χ C : ℂ) = 1 then (1 : ℂ) else 0) := by
    rw [divisor_degree_eq_finsum (Fc - F)]
    have hcoeff : ∀ y, ((Fc - F).coeff (pointPlaceEquiv H y) : ℂ) =
        (Fc.coeff (pointPlaceEquiv H y) : ℂ) - (F.coeff (pointPlaceEquiv H y) : ℂ) := fun y ↦ by
      rw [WeilDivisor.coeff_sub, Int.cast_sub]
    simp_rw [hcoeff, hdiff]
    let C_pts : Finset (H.map sl2zToPSL2R).CompactifiedQuotient :=
      Finset.univ.image (ofCusp (Γ := H.map sl2zToPSL2R))
    rw [finsum_eq_sum_of_support_subset _ (s := C_pts) (by
      intro y hy
      cases y with
      | ofQuotient _ => simp at hy
      | ofCusp C => exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩))]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl), Finset.sum_neg_distrib]
  rw [Divisor.degree_sub, Int.cast_sub] at hsub
  linear_combination hsub

/-! ### 5. Specialty Vanishing (`k ≥ 2`) and Closed-Form Character Dimension Formulas -/

private lemma dense_setOf_ne_zero {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    Dense {z : ℍ | e z ≠ 0} := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro z
  by_contra hnot
  have hU : {w : ℍ | e w ≠ 0}ᶜ ∈ 𝓝 z :=
    Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hnot)
      (Set.compl_subset_compl.mpr subset_closure)
  have hzero : (e : ℍ → ℂ) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hU] with w hw
    simpa using hw
  have hdiff := UpperHalfPlane.mdifferentiable_iff.mp e.holo'
  have hana := hdiff.analyticOnNhd isOpen_upperHalfPlaneSet
  have hevC : ((e : ℍ → ℂ) ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] 0 := by
    obtain ⟨V, hVsub, hVopen, hzV⟩ := eventually_nhds_iff.mp hzero
    have hV_im : ((↑) : ℍ → ℂ) '' V ∈ 𝓝 (z : ℂ) :=
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hVopen).mem_nhds ⟨z, hzV, rfl⟩
    filter_upwards [hV_im] with w hw
    rcases hw with ⟨u, huV, rfl⟩
    have hu_eq : ofComplex (u : ℂ) = u := ofComplex_apply_of_im_pos u.im_pos
    simpa [Function.comp_apply, hu_eq] using hVsub u huV
  have hEq := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (Convex.isPreconnected (convex_halfSpace_im_gt 0)) z.im_pos hevC
  apply he
  ext w
  simpa [Function.comp_apply, ofComplex_apply_of_im_pos w.im_pos] using hEq w.im_pos

private lemma eq_of_eqOn_dense_ofQuotient {Γ : Subgroup SL(2, ℤ)}
    {S : Set ℍ} (hS : Dense S)
    {φ ψ : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ z ∈ S, φ (ofQuotient (Quotient.mk _ z)) = ψ (ofQuotient (Quotient.mk _ z))) :
    φ = ψ := by
  have hdense_X : Dense ((ofQuotient ∘ Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ)) ''
      S) := by
    have h1 : DenseRange (ofQuotient (Γ := Γ.map sl2zToPSL2R)) :=
      dense_range_ofQuotient (Γ := Γ.map sl2zToPSL2R)
    have hdense_q : Dense (Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ) '' S) :=
      Quotient.mk_surjective.denseRange.dense_image continuous_quotient_mk' hS
    rw [Set.image_comp]
    exact h1.dense_image continuous_ofQuotient hdense_q
  apply MeromorphicFunction.ext
  have hEqOn : Set.EqOn φ ψ ((ofQuotient ∘ Quotient.mk _) '' S) := by
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz
  exact congrFun (Continuous.ext_on hdense_X φ.continuous ψ.continuous hEqOn)

private lemma galoisAut_canonicalQuot {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3)
    {e : ModularForm (Γ.map (mapGL ℝ)) 2} (he : e ≠ 0) (g : SL(2, ℤ)) :
    galoisAut Γ g (canonicalQuot hΓ e) =
      (quotMeromorphic hΓ (modularFormSlash g⁻¹ e) e)⁻¹ * canonicalQuot hΓ e := by
  have hne_ge : modularFormSlash g⁻¹ e ≠ 0 := modularFormSlash_ne_zero g⁻¹ he
  have hq_ne : quotMeromorphic hΓ (modularFormSlash g⁻¹ e) e ≠ 0 :=
    (quotMeromorphic_eq_zero_iff hΓ he).not.mpr hne_ge
  apply mul_left_cancel₀ hq_ne
  rw [← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
  -- Verify equality on the dense set `{z : ℍ | e z ≠ 0 ∧ (e ∣ g⁻¹) z ≠ 0}`.
  have hd1 : Dense {z : ℍ | e z ≠ 0} := dense_setOf_ne_zero he
  have hd2 : Dense {z : ℍ | (modularFormSlash g⁻¹ e) z ≠ 0} := dense_setOf_ne_zero hne_ge
  have ho1 : IsOpen {z : ℍ | e z ≠ 0} := isOpen_ne.preimage e.holo'.continuous
  have hd : Dense ({z : ℍ | e z ≠ 0} ∩ {z : ℍ | (modularFormSlash g⁻¹ e) z ≠ 0}) :=
    hd1.inter_of_isOpen_left hd2 ho1
  apply eq_of_eqOn_dense_ofQuotient hd
  rintro z ⟨hez, hgez⟩
  have hgz_ne : e (g⁻¹ • z) ≠ 0 := by
    have hgez' : (modularFormSlash g⁻¹ e) z ≠ 0 := hgez
    rw [modularFormSlash_coe, ModularForm.SL_slash_apply] at hgez'
    exact left_ne_zero_of_mul hgez'
  have hv1 := quotMeromorphic_ofQuotient_of_ne_zero hΓ (modularFormSlash g⁻¹ e) e hez
  have hv2 : (galoisAut Γ g (canonicalQuot hΓ e)) (ofQuotient (Quotient.mk _ z)) =
      ((E₄ (g⁻¹ • z) ^ 2 * E₆ (g⁻¹ • z) /
        (e (g⁻¹ • z) * ModularForm.discriminant (g⁻¹ • z)) : ℂ) : OnePoint ℂ) := by
    rw [galoisAut_apply_ofQuotient, canonicalQuot_ofQuotient_of_ne_zero hΓ e hgz_ne]
  rw [MeromorphicFunction.mul_apply_of_eq_coe hv1 hv2,
    canonicalQuot_ofQuotient_of_ne_zero hΓ e hez]
  congr 1
  set g' : SL(2, ℤ) := g⁻¹
  have hE4 := congrFun (E₄.slash_action_eq' (mapGL ℝ g') ⟨g', rfl⟩) z
  have hE6 := congrFun (E₆.slash_action_eq' (mapGL ℝ g') ⟨g', rfl⟩) z
  have hΔ := congrFun (CuspForm.discriminant.slash_action_eq' (mapGL ℝ g') ⟨g', rfl⟩) z
  have hden_ne : UpperHalfPlane.denom g' z ≠ 0 := UpperHalfPlane.denom_ne_zero g' z
  have h4 : E₄ (g' • z) = E₄ z * (UpperHalfPlane.denom g' z) ^ (4 : ℤ) := by
    change ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] g') z = E₄ z at hE4
    rw [ModularForm.SL_slash_apply, _root_.zpow_neg] at hE4
    have hpow : (UpperHalfPlane.denom g' z) ^ (4 : ℤ) ≠ 0 := zpow_ne_zero _ hden_ne
    field_simp [hpow] at hE4 ⊢; rw [hE4, mul_comm]
  have h6 : E₆ (g' • z) = E₆ z * (UpperHalfPlane.denom g' z) ^ (6 : ℤ) := by
    change ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] g') z = E₆ z at hE6
    rw [ModularForm.SL_slash_apply, _root_.zpow_neg] at hE6
    have hpow : (UpperHalfPlane.denom g' z) ^ (6 : ℤ) ≠ 0 := zpow_ne_zero _ hden_ne
    field_simp [hpow] at hE6 ⊢; rw [hE6, mul_comm]
  have hD : ModularForm.discriminant (g' • z) =
      ModularForm.discriminant z * (UpperHalfPlane.denom g' z) ^ (12 : ℤ) := by
    change (ModularForm.discriminant ∣[(12 : ℤ)] g') z = ModularForm.discriminant z at hΔ
    rw [ModularForm.SL_slash_apply, _root_.zpow_neg] at hΔ
    have hpow : (UpperHalfPlane.denom g' z) ^ (12 : ℤ) ≠ 0 := zpow_ne_zero _ hden_ne
    field_simp [hpow] at hΔ ⊢; rw [hΔ, mul_comm]
  rw [modularFormSlash_coe, ModularForm.SL_slash_apply, h4, h6, hD]
  have hΔz : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hpow2 : (UpperHalfPlane.denom g' z) ^ (-2 : ℤ) =
      ((UpperHalfPlane.denom g' z) ^ 2)⁻¹ := by
    rw [_root_.zpow_neg]; norm_cast
  have hpow4 : (UpperHalfPlane.denom g' z) ^ (4 : ℤ) = (UpperHalfPlane.denom g' z) ^ 4 := by
    norm_cast
  have hpow6 : (UpperHalfPlane.denom g' z) ^ (6 : ℤ) = (UpperHalfPlane.denom g' z) ^ 6 := by
    norm_cast
  have hpow12 : (UpperHalfPlane.denom g' z) ^ (12 : ℤ) = (UpperHalfPlane.denom g' z) ^ 12 := by
    norm_cast
  rw [hpow2, hpow4, hpow6, hpow12]
  field_simp [hez, hgz_ne, hΔz, hden_ne]

private lemma coeff_canonicalDivisor_hurwitz {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] (hle : Γ ≤ H)
    (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    (canonicalDivisor Γ).coeff (pointPlaceEquiv Γ x) =
      (localMultiplicity
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x : ℤ) *
        (canonicalDivisor H).coeff
          (pointPlaceEquiv H
            (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x)) +
      ((localMultiplicity
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x : ℤ) - 1) := by
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | _ z =>
      rw [compactifiedQuotientMap_ofQuotient, coeff_canonicalDivisor_ofQuotient,
        coeff_canonicalDivisor_ofQuotient]
      have hmul := localMultiplicity_jMapToSphere_eq_mul_compactifiedQuotientMap hle
        (ofQuotient (Quotient.mk _ z))
      rw [compactifiedQuotientMap_ofQuotient] at hmul
      have hmulZ : (localMultiplicity (jMapToSphere Γ) (ofQuotient (Quotient.mk _ z)) : ℤ) =
          (localMultiplicity (jMapToSphere H) (ofQuotient (Quotient.mk _ z)) : ℤ) *
          (localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
            (ofQuotient (Quotient.mk _ z)) : ℤ) := by exact_mod_cast hmul
      linarith
  | ofCusp C =>
    obtain ⟨g, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
    have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
        (ofCusp (Γ.cuspOrbitOfSL2Z g)) = ofCusp (H.cuspOrbitOfSL2Z g) := by
      rw [compactifiedQuotientMap_ofCusp]
      congr 1
      exact Subtype.ext (by simp [Subgroup.cuspOrbitMap_val, Subgroup.cuspOrbitOfSL2Z_val])
    rw [hmap, coeff_canonicalDivisor_ofCusp, coeff_canonicalDivisor_ofCusp,
      ← cuspWidth_eq_localMultiplicity, ← cuspWidth_eq_localMultiplicity]
    have hcw : (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℤ) =
        (cuspWidth H (H.cuspOrbitOfSL2Z g) : ℤ) *
        (localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
          (ofCusp (Γ.cuspOrbitOfSL2Z g)) : ℤ) := by
      exact_mod_cast cuspWidth_eq_mul_localMultiplicity hle g
    linarith

private lemma scalarAlpha_re_le_half_of_orderTwo (d : ℤ) :
    (scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / 2))).re ≤ 1 / 2 := by
  have h := scalarAlpha_exp_int_div (e := 2) (by norm_num : 0 < 2) d
  have h2 : ((2 : ℕ) : ℂ) = 2 := by norm_num
  have h2Z : ((2 : ℕ) : ℤ) = 2 := by norm_num
  rw [h2, h2Z] at h
  rw [h]
  have h1 : 0 ≤ d % 2 := Int.emod_nonneg d (by norm_num)
  have h2' : d % 2 < 2 := Int.emod_lt_of_pos d (by norm_num)
  have hcase : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hcase with h | h <;> simp [h]

private lemma scalarAlpha_re_le_two_thirds_of_orderThree (d : ℤ) :
    (scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / 3))).re ≤ 2 / 3 := by
  have h := scalarAlpha_exp_int_div (e := 3) (by norm_num : 0 < 3) d
  have h3 : ((3 : ℕ) : ℂ) = 3 := by norm_num
  have h3Z : ((3 : ℕ) : ℤ) = 3 := by norm_num
  rw [h3, h3Z] at h
  rw [h]
  have h1 : 0 ≤ d % 3 := Int.emod_nonneg d (by norm_num)
  have h2 : d % 3 < 3 := Int.emod_lt_of_pos d (by norm_num)
  have hcase : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hcase with h | h | h <;> simp [h] <;> norm_num

private lemma scalarAlpha_re_lt_one {e : ℕ} (he : 0 < e) (d : ℤ) :
    (scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (e : ℂ)))).re < 1 := by
  rw [scalarAlpha_exp_int_div he d]
  have hlt : ((d % (e : ℤ) : ℤ) : ℝ) < (e : ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos d (Int.natCast_pos.mpr he)
  have hpos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hre : (((d % (e : ℤ) : ℤ) : ℂ) / (e : ℂ)).re =
      ((d % (e : ℤ) : ℤ) : ℝ) / (e : ℝ) := by
    have : (((d % (e : ℤ) : ℤ) : ℂ) / (e : ℂ)) =
        ((((d % (e : ℤ) : ℤ) : ℝ) / (e : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre, div_lt_one hpos]
  exact hlt

private lemma scalarAlpha_add_one_if_re_le_one {e : ℕ} (he : 0 < e) (d : ℤ) :
    (scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (e : ℂ))) +
      if Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (e : ℂ)) = 1 then 1 else 0).re ≤ 1 := by
  by_cases h1 : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (e : ℂ)) = 1
  · have hmod0 : d % (e : ℤ) = 0 := (exp_int_div_eq_one_iff_emod_eq_zero he d).mp h1
    rw [scalarAlpha_exp_int_div he d, hmod0, h1]; simp
  · simp only [h1, ↓reduceIte, add_zero]
    exact (scalarAlpha_re_lt_one he d).le

/-- Specialty vanishing for `floorDivisor` at all weights `k ≥ 2`. -/
theorem dim_canonical_sub_floorDivisor_eq_zero {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H)
    (hneg : (-1 : SL(2, ℤ)) ∈ H) {k : ℤ} (hk : 2 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    Divisor.dim (canonicalDivisor H - floorDivisor hΓ hle (by omega) χ e he u hu hu_coc) = 0 := by
  let _ : Fintype (H.map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
  have hneg_deg : (canonicalDivisor H - floorDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree <
      0 := by
    rw [Divisor.degree_sub]
    have hW : (canonicalDivisor H).degree =
        2 * (genus ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℤ) - 2 :=
      (isRiemannRochDivisor_canonicalDivisor H).degree_eq
        (isFunctionField_meromorphicFunction H) (isIntegrallyClosedIn_meromorphicFunction H)
    have hg := twelve_mul_one_sub_genus H hneg
    have hF := degree_floorDivisor_eq hΓ hle hneg (by omega) χ e he u hu hu_coc
    -- Compare real parts after multiplying by 12.
    have hF_re := congrArg Complex.re hF
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero,
      Complex.re_sum] at hF_re
    have h2_bound : ∑ c ∈ (ellipticTwoCosets H).attach,
        (scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
          (ellipticTwoChar χ c.1 c.2 : ℂ))).re ≤
        ((ellipticTwoCosets H).card : ℝ) / 2 := by
      have hle' : ∑ c ∈ (ellipticTwoCosets H).attach,
          (scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
            (ellipticTwoChar χ c.1 c.2 : ℂ))).re ≤
          ∑ _c ∈ (ellipticTwoCosets H).attach, (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun ⟨c, hc⟩ _ ↦ ?_
        induction c using Quotient.inductionOn' with
        | _ g =>
          rw [← ellipticTwo_monodromy hΓ (by omega) χ he hu hu_coc g hc]
          exact scalarAlpha_re_le_half_of_orderTwo _
      simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at hle'
      linarith
    have h3_bound : ∑ c ∈ (ellipticThreeCosets H).attach,
        (scalarAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
          (ellipticThreeChar χ c.1 c.2 : ℂ))).re ≤
        2 * ((ellipticThreeCosets H).card : ℝ) / 3 := by
      have hle' : ∑ c ∈ (ellipticThreeCosets H).attach,
          (scalarAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
            (ellipticThreeChar χ c.1 c.2 : ℂ))).re ≤
          ∑ _c ∈ (ellipticThreeCosets H).attach, (2 / 3 : ℝ) := by
        refine Finset.sum_le_sum fun ⟨c, hc⟩ _ ↦ ?_
        induction c using Quotient.inductionOn' with
        | _ g =>
          rw [← ellipticThree_monodromy hΓ (by omega) χ he hu hu_coc g hc]
          exact scalarAlpha_re_le_two_thirds_of_orderThree _
      simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at hle'
      linarith
    have hC_bound : ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
        (scalarAlpha (cuspChar H hneg χ C : ℂ)).re <
        (Nat.card (H.map sl2zToPSL2R).CuspOrbit : ℝ) := by
      have hne : (Finset.univ : Finset (H.map sl2zToPSL2R).CuspOrbit).Nonempty :=
        ⟨H.cuspOrbitOfSL2Z 1, Finset.mem_univ _⟩
      have hlt' : ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
          (scalarAlpha (cuspChar H hneg χ C : ℂ)).re <
          ∑ _C : (H.map sl2zToPSL2R).CuspOrbit, (1 : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty hne fun C _ ↦ ?_
        obtain ⟨g, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
        rw [← cusp_monodromy hΓ hle hneg (by omega) χ he hu hu_coc g]
        exact scalarAlpha_re_lt_one (localMultiplicity_compactifiedQuotientMap_pos hle _) _
      simpa [Finset.sum_const, Nat.card_eq_fintype_card] using hlt'
    have hgR : (12 : ℝ) * (1 - (genus ℂ
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℝ)) =
        -(H.index : ℝ) + 3 * ((ellipticTwoCosets H).card : ℝ) +
          4 * ((ellipticThreeCosets H).card : ℝ) +
          6 * (Nat.card (H.map sl2zToPSL2R).CuspOrbit : ℝ) := by exact_mod_cast hg
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hidxR : (0 : ℝ) ≤ (H.index : ℝ) := Nat.cast_nonneg _
    have hW_lt : ((canonicalDivisor H).degree : ℝ) <
        ((floorDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree : ℝ) := by
      have hWR : ((canonicalDivisor H).degree : ℝ) =
          2 * (genus ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℝ) - 2 := by
        exact_mod_cast hW
      nlinarith
    have : (canonicalDivisor H).degree <
        (floorDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree := by
      exact_mod_cast hW_lt
    omega
  rw [Divisor.dim_def, riemannRochSpace_eq_bot_of_degree_neg (isFunctionField_meromorphicFunction H)
    hneg_deg, finrank_bot]

/-- Exact specialty for `floorCuspDivisor` at all weights `k ≥ 2`:
`1` iff `k = 2 ∧ χ = 1`, else `0`. -/
theorem dim_canonical_sub_floorCuspDivisor_eq {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H)
    (hneg : (-1 : SL(2, ℤ)) ∈ H) {k : ℤ} (hk : 2 ≤ k)
    (χ : H →* ℂˣ) [Decidable (χ = 1)]
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    Divisor.dim (canonicalDivisor H - floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc) =
      if k = 2 ∧ χ = 1 then 1 else 0 := by
  by_cases hk2 : k = 2
  · subst hk2
    -- At `k = 2`, use `w := u * canonicalQuot hΓ e` with `galoisAut Γ h w = χ(h) • w`.
    let w : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient := u * canonicalQuot hΓ e
    have hw_ne : w ≠ 0 := mul_ne_zero hu (canonicalQuot_ne_zero hΓ he)
    have hw_gal : ∀ h : H, galoisAut Γ h.1 w = (χ h : ℂ) • w := fun h ↦ by
      dsimp only [w]
      rw [map_mul, hu_coc h, galoisAut_canonicalQuot hΓ he h.1, characterCocycle_def]
      have hq_ne : quotMeromorphic hΓ (modularFormSlash h.1⁻¹ e) e ≠ 0 :=
        (quotMeromorphic_eq_zero_iff hΓ he).not.mpr (modularFormSlash_ne_zero h.1⁻¹ he)
      rw [smul_mul_assoc, mul_comm (quotMeromorphic hΓ _ e) u, smul_mul_assoc]
      congr 1
      rw [mul_assoc, ← mul_assoc (quotMeromorphic hΓ _ e), mul_inv_cancel₀ hq_ne, one_mul]
    have hw_div : Divisor.principal (isFunctionField_meromorphicFunction Γ)
        (Units.mk0 w hw_ne) =
        canonicalDivisor Γ - (twistedDivisor hΓ (by omega) e he u hu - cuspDivisor Γ) := by
      have hcan := divisor_canonicalQuot_eq hΓ he
      have hpr : Divisor.principal (isFunctionField_meromorphicFunction Γ) (Units.mk0 w hw_ne) =
          Divisor.principal (isFunctionField_meromorphicFunction Γ) (Units.mk0 u hu) +
          Divisor.principal (isFunctionField_meromorphicFunction Γ)
            (Units.mk0 (canonicalQuot hΓ e) (canonicalQuot_ne_zero hΓ he)) := by
        ext P
        simp only [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0, w]
        exact Place.ord_mul P hu (canonicalQuot_ne_zero hΓ he)
      rw [hpr, twistedDivisor_def]
      rw [← hcan]; abel
    by_cases hχ1 : χ = 1
    · subst hχ1
      simp only [and_self, ↓reduceIte]
      have hw_inv : ∀ h ∈ H, galoisAut Γ h w = w := fun h hh ↦ by
        have := hw_gal ⟨h, hh⟩
        simpa using this
      obtain ⟨φ, hφ_eq⟩ := (mem_range_compactifiedQuotientComap_iff hle w).mp hw_inv
      have hφ_ne : φ ≠ 0 := fun h0 ↦ hw_ne (by rw [← hφ_eq, h0, map_zero])
      have hdiv_eq : canonicalDivisor H - floorCuspDivisor hΓ hle (by omega) 1 e he u hu hu_coc =
          Divisor.principal (isFunctionField_meromorphicFunction H) (Units.mk0 φ hφ_ne) := by
        ext P
        obtain ⟨y, rfl⟩ := (pointPlaceEquiv H).surjective P
        set x := liftPoint hle y
        have hxy : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x = y :=
          compactifiedQuotientMap_liftPoint hle y
        rw [WeilDivisor.coeff_sub, Divisor.coeff_principal, Units.val_mk0, ← hxy,
          coeff_floorCuspDivisor, hxy]
        have hord := congrArg (fun D : Divisor ℂ _ ↦ D.coeff (pointPlaceEquiv Γ x)) hw_div
        simp only [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub] at hord
        rw [← hφ_eq, place_ord_compactifiedQuotientComap hle x hφ_ne, hxy] at hord
        have hhur := coeff_canonicalDivisor_hurwitz hle x
        rw [hxy] at hhur
        set e_x := localMultiplicity
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x
        have he_pos : (0 : ℤ) < (e_x : ℤ) :=
          Int.natCast_pos.mpr (localMultiplicity_compactifiedQuotientMap_pos hle x)
        have hnum : (twistedDivisor hΓ (by omega) e he u hu).coeff (pointPlaceEquiv Γ x) -
            (cuspDivisor Γ).coeff (pointPlaceEquiv Γ x) =
            (e_x : ℤ) * ((canonicalDivisor H).coeff (pointPlaceEquiv H y) -
              (pointPlaceEquiv H y).ord φ) + ((e_x : ℤ) - 1) := by linarith
        have hed : ((twistedDivisor hΓ (by omega) e he u hu).coeff (pointPlaceEquiv Γ x) -
              (cuspDivisor Γ).coeff (pointPlaceEquiv Γ x)) / (e_x : ℤ) =
            (canonicalDivisor H).coeff (pointPlaceEquiv H y) - (pointPlaceEquiv H y).ord φ := by
          rw [hnum, add_comm, Int.add_mul_ediv_left _ _ he_pos.ne',
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        change (canonicalDivisor H).coeff (pointPlaceEquiv H y) -
            (((twistedDivisor hΓ (by omega) e he u hu).coeff (pointPlaceEquiv Γ x) -
              (cuspDivisor Γ).coeff (pointPlaceEquiv Γ x)) / (e_x : ℤ)) = _
        rw [hed]; ring
      rw [hdiv_eq]
      exact Divisor.dim_principal_of_isIntegrallyClosedIn (isFunctionField_meromorphicFunction H)
        (isIntegrallyClosedIn_meromorphicFunction H) (Units.mk0 φ hφ_ne)
    · simp only [hχ1, and_false, ↓reduceIte]
      -- Show `riemannRochSpace (canonicalDivisor H - floorCuspDivisor) = ⊥`.
      rw [Divisor.dim_def]
      have hbot : riemannRochSpace
          (canonicalDivisor H - floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc) = ⊥ := by
        rw [eq_bot_iff]
        intro ψ hψ
        by_contra hψ_ne
        let ω : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
          compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ * w
        have hcomap_ne : compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ ≠
            0 := fun h0 ↦ hψ_ne (compactifiedQuotientComap_injective _ (h0.trans (map_zero _).symm))
        have hω_ne : ω ≠ 0 := mul_ne_zero hcomap_ne hw_ne
        have hω_mem0 : ω ∈ riemannRochSpace
            (0 : Divisor ℂ (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient)) := by
          rw [mem_riemannRochSpace_iff_neg_le_ord hω_ne]
          intro Q
          obtain ⟨x, rfl⟩ := (pointPlaceEquiv Γ).surjective Q
          set y := compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x
          have hψ_ord := (mem_riemannRochSpace_iff_neg_le_ord hψ_ne).mp hψ (pointPlaceEquiv H y)
          rw [WeilDivisor.coeff_sub, coeff_floorCuspDivisor] at hψ_ord
          have hord_w := congrArg (fun D : Divisor ℂ _ ↦ D.coeff (pointPlaceEquiv Γ x)) hw_div
          simp only [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub] at hord_w
          have hhur := coeff_canonicalDivisor_hurwitz hle x
          rw [Place.ord_mul _ hcomap_ne hw_ne, place_ord_compactifiedQuotientComap hle x hψ_ne]
          set e_x := localMultiplicity
            (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x
          have he_pos : (0 : ℤ) < (e_x : ℤ) :=
            Int.natCast_pos.mpr (localMultiplicity_compactifiedQuotientMap_pos hle x)
          set m := (twistedDivisor hΓ (by omega) e he u hu).coeff (pointPlaceEquiv Γ x) -
            (cuspDivisor Γ).coeff (pointPlaceEquiv Γ x)
          have hmod_lt : m % (e_x : ℤ) ≤ (e_x : ℤ) - 1 := by
            have := Int.emod_lt_of_pos m he_pos; omega
          have hdiv_m : (e_x : ℤ) * (m / (e_x : ℤ)) + m % (e_x : ℤ) = m :=
            Int.mul_ediv_add_emod m (e_x : ℤ)
          change -(0 : ℤ) ≤ _
          change -((canonicalDivisor H).coeff (pointPlaceEquiv H y) - m / (e_x : ℤ)) ≤
            (pointPlaceEquiv H y).ord ψ at hψ_ord
          nlinarith
        rw [riemannRochSpace_zero_of_isIntegrallyClosedIn (isFunctionField_meromorphicFunction Γ)
          (isIntegrallyClosedIn_meromorphicFunction Γ)] at hω_mem0
        obtain ⟨c, hc⟩ := hω_mem0
        apply hχ1
        ext h
        have hgal_c : galoisAut Γ h.1 ω = ω := by
          rw [← hc]; exact (galoisAut Γ h.1).commutes c
        have hgal_ω : galoisAut Γ h.1 ω = (χ h : ℂ) • ω := by
          dsimp only [ω]
          rw [map_mul, galoisAut_compactifiedQuotientComap hle h.2 ψ, hw_gal h, mul_smul_comm]
        have hsmul : (χ h : ℂ) • ω = (1 : ℂ) • ω := by rw [one_smul, ← hgal_ω, hgal_c]
        have hsub : ((χ h : ℂ) - 1) • ω = 0 := by rw [sub_smul, hsmul, sub_self]
        have hval : (χ h : ℂ) = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hω_ne)
        simpa using hval
      rw [hbot, finrank_bot]
  · simp only [hk2, false_and, ↓reduceIte]
    let _ : Fintype (H.map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
    have hk3 : 3 ≤ k := by omega
    have hneg_deg :
        (canonicalDivisor H - floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree <
          0 := by
      rw [Divisor.degree_sub]
      have hW : (canonicalDivisor H).degree =
          2 * (genus ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℤ) - 2 :=
        (isRiemannRochDivisor_canonicalDivisor H).degree_eq
          (isFunctionField_meromorphicFunction H) (isIntegrallyClosedIn_meromorphicFunction H)
      have hg := twelve_mul_one_sub_genus H hneg
      have hF := degree_floorDivisor_eq hΓ hle hneg (by omega) χ e he u hu hu_coc
      have hFc := degree_floorCuspDivisor_eq hΓ hle hneg (by omega) χ e he u hu hu_coc
      rw [hF] at hFc
      have hFc_re := congrArg Complex.re hFc
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero,
        Complex.re_sum] at hFc_re
      have h2_bound : ∑ c ∈ (ellipticTwoCosets H).attach,
          (scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
            (ellipticTwoChar χ c.1 c.2 : ℂ))).re ≤
          ((ellipticTwoCosets H).card : ℝ) / 2 := by
        have hle' : ∑ c ∈ (ellipticTwoCosets H).attach,
            (scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
              (ellipticTwoChar χ c.1 c.2 : ℂ))).re ≤
            ∑ _c ∈ (ellipticTwoCosets H).attach, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun ⟨c, hc⟩ _ ↦ ?_
          induction c using Quotient.inductionOn' with
          | _ g =>
            rw [← ellipticTwo_monodromy hΓ (by omega) χ he hu hu_coc g hc]
            exact scalarAlpha_re_le_half_of_orderTwo _
        simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at hle'
        linarith
      have h3_bound : ∑ c ∈ (ellipticThreeCosets H).attach,
          (scalarAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
            (ellipticThreeChar χ c.1 c.2 : ℂ))).re ≤
          2 * ((ellipticThreeCosets H).card : ℝ) / 3 := by
        have hle' : ∑ c ∈ (ellipticThreeCosets H).attach,
            (scalarAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
              (ellipticThreeChar χ c.1 c.2 : ℂ))).re ≤
            ∑ _c ∈ (ellipticThreeCosets H).attach, (2 / 3 : ℝ) := by
          refine Finset.sum_le_sum fun ⟨c, hc⟩ _ ↦ ?_
          induction c using Quotient.inductionOn' with
          | _ g =>
            rw [← ellipticThree_monodromy hΓ (by omega) χ he hu hu_coc g hc]
            exact scalarAlpha_re_le_two_thirds_of_orderThree _
        simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at hle'
        linarith
      have hC_bound : ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
          ((scalarAlpha (cuspChar H hneg χ C : ℂ)).re +
            (if (cuspChar H hneg χ C : ℂ) = 1 then (1 : ℂ) else 0).re) ≤
          (Nat.card (H.map sl2zToPSL2R).CuspOrbit : ℝ) := by
        have hle' : ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
            ((scalarAlpha (cuspChar H hneg χ C : ℂ)).re +
              (if (cuspChar H hneg χ C : ℂ) = 1 then (1 : ℂ) else 0).re) ≤
            ∑ _C : (H.map sl2zToPSL2R).CuspOrbit, (1 : ℝ) := by
          refine Finset.sum_le_sum fun C _ ↦ ?_
          obtain ⟨g, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
          rw [← Complex.add_re, ← cusp_monodromy hΓ hle hneg (by omega) χ he hu hu_coc g]
          exact scalarAlpha_add_one_if_re_le_one
            (localMultiplicity_compactifiedQuotientMap_pos hle _) _
        simpa [Finset.sum_const, Nat.card_eq_fintype_card] using hle'
      rw [Finset.sum_add_distrib] at hC_bound
      have hgR : (12 : ℝ) * (1 - (genus ℂ
          (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℝ)) =
          -(H.index : ℝ) + 3 * ((ellipticTwoCosets H).card : ℝ) +
            4 * ((ellipticThreeCosets H).card : ℝ) +
            6 * (Nat.card (H.map sl2zToPSL2R).CuspOrbit : ℝ) := by exact_mod_cast hg
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hidxR : (1 : ℝ) ≤ (H.index : ℝ) := by exact_mod_cast Subgroup.index_pos (H := H)
      have hW_lt : ((canonicalDivisor H).degree : ℝ) <
          ((floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree : ℝ) := by
        have hWR : ((canonicalDivisor H).degree : ℝ) =
            2 * (genus ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℝ) -
              2 := by exact_mod_cast hW
        nlinarith
      have : (canonicalDivisor H).degree <
          (floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree := by
        exact_mod_cast hW_lt
      omega
    rw [Divisor.dim_def, riemannRochSpace_eq_bot_of_degree_neg
      (isFunctionField_meromorphicFunction H) hneg_deg, finrank_bot]

/-- **Closed-Form Dimension Formula for `modularFormEigenspace`**:
for finite-index `Γ ≤ H ≤ SL(2, ℤ)` with `Γ.Normal`, `Γ ≤ Γ(3)`, `-1 ∈ H`, `k ≥ 2`, and
`χ : H →* ℂˣ` trivial on `Γ` with `χ(-1) = (-1)^k`. -/
theorem finrank_modularFormEigenspace_eq {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal] [Fintype (H.map sl2zToPSL2R).CuspOrbit]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H)
    (hneg : (-1 : SL(2, ℤ)) ∈ H) {k : ℤ} (hk : 2 ≤ k)
    (χ : H →* ℂˣ) (hχΓ : ∀ γ : H, γ.1 ∈ Γ → χ γ = 1)
    (hχneg : ∀ h : H, h.1 = (-1 : SL(2, ℤ)) → (χ h : ℂ) = (-1 : ℂ) ^ k) :
    (Module.finrank ℂ (modularFormEigenspace Γ H χ k) : ℂ) =
      ((k : ℂ) - 1) * (H.index : ℂ) / 12 +
        ∑ c ∈ (ellipticTwoCosets H).attach,
          (1 / 4 - scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
            (ellipticTwoChar χ c.1 c.2 : ℂ))) +
        ∑ c ∈ (ellipticThreeCosets H).attach,
          (1 / 3 - scalarAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
            (ellipticThreeChar χ c.1 c.2 : ℂ))) +
        ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
          (1 / 2 - scalarAlpha (cuspChar H hneg χ C : ℂ)) := by
  let e := baseForm Γ hΓ (by omega : 1 ≤ k)
  have he : e ≠ 0 := baseForm_ne_zero Γ hΓ (by omega : 1 ≤ k)
  obtain ⟨u, hu, hu_coc⟩ := exists_cocycle_trivializer hΓ hle χ hχΓ hχneg he
  have hfin :=
    (riemannRochEquivModularFormEigenspace hΓ hle (by omega) χ e he u hu hu_coc).finrank_eq
  rw [← hfin, ← Divisor.dim_def]
  have hrr := (Divisor.isRiemannRochDivisor_iff.mp (isRiemannRochDivisor_canonicalDivisor H))
    (floorDivisor hΓ hle (by omega) χ e he u hu hu_coc)
  rw [dim_canonical_sub_floorDivisor_eq_zero hΓ hle hneg hk χ e he u hu hu_coc,
    Nat.cast_zero, add_zero] at hrr
  have hrrC : ((Divisor.dim (floorDivisor hΓ hle (by omega) χ e he u hu hu_coc) : ℕ) : ℂ) =
      ((floorDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree : ℂ) +
        (1 - (genus ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℂ)) := by
    have hrr' : ((Divisor.dim (floorDivisor hΓ hle (by omega) χ e he u hu hu_coc) : ℤ) : ℂ) =
        ((floorDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree : ℂ) + 1 -
          (genus ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℂ) := by
      exact_mod_cast hrr
    simpa [sub_eq_add_neg, add_assoc] using hrr'
  rw [hrrC, degree_floorDivisor_eq hΓ hle hneg (by omega) χ e he u hu hu_coc]
  have hgC : (12 : ℂ) * (1 - (genus ℂ
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℂ)) =
      -(H.index : ℂ) + 3 * ((ellipticTwoCosets H).card : ℂ) +
        4 * ((ellipticThreeCosets H).card : ℂ) +
        6 * (Nat.card (H.map sl2zToPSL2R).CuspOrbit : ℂ) := by
    exact_mod_cast twelve_mul_one_sub_genus H hneg
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  linear_combination hgC / 12

/-- **Closed-Form Dimension Formula for `cuspFormEigenspace`**:
for finite-index `Γ ≤ H ≤ SL(2, ℤ)` with `Γ.Normal`, `Γ ≤ Γ(3)`, `-1 ∈ H`, `k ≥ 2`, and
`χ : H →* ℂˣ` trivial on `Γ` with `χ(-1) = (-1)^k`. -/
theorem finrank_cuspFormEigenspace_eq {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal] [Fintype (H.map sl2zToPSL2R).CuspOrbit]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H)
    (hneg : (-1 : SL(2, ℤ)) ∈ H) {k : ℤ} (hk : 2 ≤ k)
    (χ : H →* ℂˣ) [Decidable (χ = 1)] (hχΓ : ∀ γ : H, γ.1 ∈ Γ → χ γ = 1)
    (hχneg : ∀ h : H, h.1 = (-1 : SL(2, ℤ)) → (χ h : ℂ) = (-1 : ℂ) ^ k) :
    (Module.finrank ℂ (cuspFormEigenspace Γ H χ k) : ℂ) =
      (Module.finrank ℂ (modularFormEigenspace Γ H χ k) : ℂ) -
        (∑ C : (H.map sl2zToPSL2R).CuspOrbit,
          if (cuspChar H hneg χ C : ℂ) = 1 then (1 : ℂ) else 0) +
        if k = 2 ∧ χ = 1 then (1 : ℂ) else 0 := by
  let e := baseForm Γ hΓ (by omega : 1 ≤ k)
  have he : e ≠ 0 := baseForm_ne_zero Γ hΓ (by omega : 1 ≤ k)
  obtain ⟨u, hu, hu_coc⟩ := exists_cocycle_trivializer hΓ hle χ hχΓ hχneg he
  have hfinM :=
    (riemannRochEquivModularFormEigenspace hΓ hle (by omega) χ e he u hu hu_coc).finrank_eq
  have hfinS :=
    (riemannRochEquivCuspFormEigenspace hΓ hle (by omega) χ e he u hu hu_coc).finrank_eq
  rw [← hfinM, ← hfinS, ← Divisor.dim_def, ← Divisor.dim_def]
  have hrrM := (Divisor.isRiemannRochDivisor_iff.mp (isRiemannRochDivisor_canonicalDivisor H))
    (floorDivisor hΓ hle (by omega) χ e he u hu hu_coc)
  have hrrS := (Divisor.isRiemannRochDivisor_iff.mp (isRiemannRochDivisor_canonicalDivisor H))
    (floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc)
  rw [dim_canonical_sub_floorDivisor_eq_zero hΓ hle hneg hk χ e he u hu hu_coc,
    Nat.cast_zero, add_zero] at hrrM
  rw [dim_canonical_sub_floorCuspDivisor_eq hΓ hle hneg hk χ e he u hu hu_coc] at hrrS
  have hdiff : ((Divisor.dim (floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc) : ℕ) : ℂ) -
      ((Divisor.dim (floorDivisor hΓ hle (by omega) χ e he u hu hu_coc) : ℕ) : ℂ) =
      ((floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree : ℂ) -
        ((floorDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree : ℂ) +
        (if k = 2 ∧ χ = 1 then (1 : ℂ) else 0) := by
    have hZ : (Divisor.dim (floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc) : ℤ) -
        (Divisor.dim (floorDivisor hΓ hle (by omega) χ e he u hu hu_coc) : ℤ) =
        (floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree -
          (floorDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree +
          ((if k = 2 ∧ χ = 1 then 1 else 0 : ℕ) : ℤ) := by linarith
    have hC : ((Divisor.dim (floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc) : ℕ) : ℂ) -
        ((Divisor.dim (floorDivisor hΓ hle (by omega) χ e he u hu hu_coc) : ℕ) : ℂ) =
        ((floorCuspDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree : ℂ) -
          ((floorDivisor hΓ hle (by omega) χ e he u hu hu_coc).degree : ℂ) +
          (((if k = 2 ∧ χ = 1 then 1 else 0 : ℕ) : ℂ)) := by exact_mod_cast hZ
    simpa [apply_ite (Nat.cast (R := ℂ))] using hC
  rw [degree_floorCuspDivisor_eq hΓ hle hneg (by omega) χ e he u hu hu_coc] at hdiff
  linear_combination hdiff

end PaperLib.VectorValuedModular
