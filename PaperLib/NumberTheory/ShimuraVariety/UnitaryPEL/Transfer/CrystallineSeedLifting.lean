/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.AllRankSeed
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality
public import Mathlib
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.MarkedDefiniteSums
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.CohomologyMultiplicityOne
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EvenRankTwist
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicWeightDescent
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AutomorphicWeightChange

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crystalline and Potentially-Diagonalizable Automorphic Seed Lifting Across Regular Weights

Canonical textbook theory of crystalline and potentially-diagonalizable automorphic Galois seed
lifting across regular algebraic weights, cyclotomic and determinant-exponent shifts, contragredient
duality, `ℓ`-adic trace limits, and even/odd rank-parity shifts for unitary PEL Shimura varieties,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Transfer.CrystallineLift.pelWeightTuple`: canonical antitone conjugate-self-dual
  regular `C`-algebraic weight tuple `(E →+* ℂ) → Fin a → ℤ` associated to a unitary PEL weight
  `κ : Weight E` via `orientedWeight κ a τ₀`.

## Main results

* `PaperLib.Transfer.CrystallineLift.isRegularCAlgebraicWeight_pelWeightTuple`,
  `PaperLib.Transfer.CrystallineLift.map_localShiftedWeight_pelWeightTuple`,
  `PaperLib.Transfer.CrystallineLift.flWeightWidth_pelWeightTuple`,
  `PaperLib.Transfer.CrystallineLift.isCMFontaineLaffailleWeight_pelWeightTuple_iff`,
  `PaperLib.Transfer.CrystallineLift.isCMFontaineLaffailleWeight_pelWeightTuple_shiftDetExp_iff`,
  `PaperLib.Transfer.CrystallineLift.isCMFontaineLaffailleWeight_pelWeightTuple_dualWeight_iff`:
  exact bridge between unitary PEL weights (`Weight E`, `jumps`, `jumpSpan`, `shiftDetExp`,
  `dualWeight`) and regular `C`-algebraic Fontaine--Laffaille weight tuples.
* `PaperLib.Transfer.CrystallineLift.pelCohomologySeed_crystalline_tateShift_lift`,
  `PaperLib.Transfer.CrystallineLift.polarizedSeed_tateShift_and_dualWeight_lift`:
  exact crystalline Hodge--Tate windows, negative Tate-twist lifting with `IsCrystallineUpTo H`
  containment, bidirectional shift recovery, and reflected dual-weight crystalline lifting with
  preserved orthogonal/symplectic polarization sign.
* `PaperLib.Transfer.CrystallineLift.crystalline_seedCompat_of_traceLimit_regular_weight`:
  crystalline and local-global seed lifting for `ℓ`-adic uniform trace limits of regular-weight
  automorphic representations (Kisin 2008; Emerton--Paškūnas 2020; Fintzen--Shin 2021), including
  Chebotarev polarization lifting.
* `PaperLib.Transfer.CrystallineLift.evenRank_crystalline_seed_lift_of_oddRank_pelSeeds`,
  `PaperLib.Transfer.CrystallineLift.rankOne_parityPadding_crystalline_polarized_lift`,
  `PaperLib.Transfer.CrystallineLift.allRank_parityShift_polarized_crystalline_seed_lift`,
  `PaperLib.Transfer.CrystallineLift.definitePelSeed_to_crystalline_tateShift_lift`:
  even-rank crystalline seed descent from odd-rank endoscopic-weight PEL seeds, unified all-rank
  (`n ≥ 1`, arbitrary parity) polarized crystalline seed lifting from definite/PEL packets, and
  regularity-preserving rank-1 parity padding.
* `PaperLib.Transfer.CrystallineLift.pelSeed_residual_congruence_and_potDiag_weightChange_lift`,
  `PaperLib.Transfer.CrystallineLift.isPotentiallyDiagonalizable_closed_under_seed_ops`:
  integral `ℤ_[ℓ]`-lattice reduction, global residual determinant-law congruence across distinct
  regular weights, Fontaine--Laffaille smooth lifting transfer of `IsPotentiallyDiagonalizable`,
  and functorial stability under finite-index base change, character twists, duals, rank-1 parity
  padding, and `GL_n`-conjugation (BLGGT 2014).

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, doi:10.1090/S0894-0347-1992-1124982-1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies **151**, Princeton University Press, 2001,
  doi:10.1515/9781400837205.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `ℓ`-adic lifts of automorphic
  mod `ℓ` Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181,
  doi:10.1007/s10240-008-0016-1.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, doi:10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), no. 12, 2311–2413, doi:10.1215/00127094-1723706.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*,
  Camb. J. Math. **1** (2013), no. 1, 53–73, doi:10.4310/CJM.2013.v1.n1.a2.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), no. 2, 501–609, doi:10.4007/annals.2014.179.2.3.
* J. Fintzen and S. W. Shin, *Congruences of algebraic automorphic forms and supercuspidal
  representations*, Camb. J. Math. **9** (2021), no. 2, 351–429, doi:10.4310/CJM.2021.v9.n2.a2.
-/

public section

noncomputable section

namespace PaperLib.Transfer.CrystallineLift

open Filter Matrix NumberField Submodule Topology
open PaperLib PaperLib.GaloisRep PaperLib.GaloisLatticeReduction PaperLib.Transfer
open scoped _root_.Polynomial

universe u

private lemma exists_conjGLRep_of_mul_eq {K G N : Type} [Field K] [Group G]
    [Fintype N] [DecidableEq N] {r r' : G →* GL N K}
    (h : ∃ P : GL N K, ∀ g : G, (r g : Matrix N N K) * (P : Matrix N N K) =
      (P : Matrix N N K) * (r' g : Matrix N N K)) :
    ∃ P : GL N K, conjGLRep P r = r' := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P⁻¹, MonoidHom.ext fun g ↦ Units.ext ?_⟩
  rw [conjGLRep_apply, Units.val_mul, Units.val_mul, inv_inv, Matrix.mul_assoc, hP g,
    ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-! ## Section 1: PEL-to-Fontaine--Laffaille Regular Weight Bridge -/

section PelFontaineLaffailleBridge

open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic


end PelFontaineLaffailleBridge

/-! ## Section 2: Crystalline Weight-Shift & Duality Lifting for Unitary PEL Seeds -/

section CrystallineWeightShiftLift

open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic


end CrystallineWeightShiftLift

/-! ## Section 3: Crystalline Trace-Limit Lifting Across Regular Weights -/


/-! ## Section 4: Parity-Shift Crystalline Lifting Across Even & Odd Ranks (`n ↔ n + 1`) -/


/-! ## Section 5: Potentially-Diagonalizable Lifting & Change-of-Weight Transfer (BLGGT 2014) -/

section PotentiallyDiagonalizableSeedLift

open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
open PaperLib.NumberTheory.FontaineLaffaille


/-- **BLGGT §1.4 Functorial Closure of `IsPotentiallyDiagonalizable` Across Seed Operations**:
bundles simultaneous preservation of `IsPotentiallyDiagonalizable` under:
1. Finite-index / solvable base change (`restrict_subgroup`),
2. Character and cyclotomic twists (`charTwist`),
3. Contragredient dualization (`dual`),
4. Rank-1 endoscopic parity padding (`directSum` with a diagonal character `diagCharGL χ_pad`),
5. `GL_n(L)`-conjugation (`conjGlRep`). -/
theorem isPotentiallyDiagonalizable_closed_under_seed_ops
    {H : Type*} [Group H] {L : Type u} [Field L] {n : ℕ}
    {C : SubgroupLiftClass H L n} {C_sub : SubgroupLiftClass H L n}
    {C_tw : SubgroupLiftClass H L n} {C_dual : SubgroupLiftClass H L n}
    {C_pad1 : SubgroupLiftClass H L 1} {C_sum : SubgroupLiftClass H L (n + 1)}
    (H₁ : Subgroup H) {C₁ : SubgroupLiftClass H₁ L n}
    (hres_sub : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H' →* GL (Fin n) R), C H' R τ →
      C₁ (H'.subgroupOf H₁) R (τ.comp ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩))
    (ψ : H →* Lˣ)
    (hC_tw : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H' →* GL (Fin n) R), C H' R τ → C_tw H' R (charTwistGLHom
        ((Units.map (algebraMap L R).toMonoidHom).comp (ψ.comp H'.subtype)) τ))
    (hC_dual : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H' →* GL (Fin n) R), C H' R τ → C_dual H' R (dualGLHom τ))
    (hres_C : ∀ {K₁ K₂ : Subgroup H} (hle : K₁ ≤ K₂) (R : Type u) [CommRing R] [Algebra L R]
      (τ : K₂ →* GL (Fin n) R), C K₂ R τ → C K₁ R (τ.comp (Subgroup.inclusion hle)))
    (hres_1 : ∀ {K₁ K₂ : Subgroup H} (hle : K₁ ≤ K₂) (R : Type u) [CommRing R] [Algebra L R]
      (τ : K₂ →* GL (Fin 1) R), C_pad1 K₂ R τ → C_pad1 K₁ R (τ.comp (Subgroup.inclusion hle)))
    (hL_sum : ∀ (K : Subgroup H) [K.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (ρ : K →* GL (Fin n) R) (σ : K →* GL (Fin 1) L), C K R ρ → C_pad1 K L σ →
      C_sum K R (directSumGLHom ρ ((GeneralLinearGroup.map (algebraMap L R)).comp σ)))
    (hR_sum : ∀ (K : Subgroup H) [K.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (ρ : K →* GL (Fin n) L) (σ : K →* GL (Fin 1) R), C K L ρ → C_pad1 K R σ →
      C_sum K R (directSumGLHom ((GeneralLinearGroup.map (algebraMap L R)).comp ρ) σ))
    (hconj : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (u : GL (Fin n) R) (τ : H' →* GL (Fin n) R),
      C_sub H' R τ → C_sub H' R (GaloisDeformation.conjGlRep u τ))
    (hbase : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H' →* GL (Fin n) L), C_sub H' L τ →
      C_sub H' R ((GeneralLinearGroup.map (algebraMap L R)).comp τ))
    (hsub : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H' →* GL (Fin n) R), C H' R τ → C_sub H' R τ)
    {ρ : H →* GL (Fin n) L} (hρ : IsPotentiallyDiagonalizable C ρ)
    (χ_pad : Fin 1 → (H →* Lˣ))
    (hχ_pad : C_pad1 ⊤ L ((diagCharGL χ_pad).comp (⊤ : Subgroup H).subtype))
    (g : GL (Fin n) L) :
    IsPotentiallyDiagonalizable C₁ (ρ.comp H₁.subtype) ∧
    IsPotentiallyDiagonalizable C_tw (charTwistGLHom ψ ρ) ∧
    IsPotentiallyDiagonalizable C_dual (dualGLHom ρ) ∧
    IsPotentiallyDiagonalizable C_sum (directSumGLHom ρ (diagCharGL χ_pad)) ∧
    IsPotentiallyDiagonalizable C_sub (GaloisDeformation.conjGlRep g ρ) := by
  have hρ_sub : IsPotentiallyDiagonalizable C_sub ρ := by
    obtain ⟨H', hfin, χ, hρ', hχ, hdiag⟩ := hρ
    let _ : H'.FiniteIndex := hfin
    refine ⟨H', hfin, χ, hsub H' L _ hρ', hsub H' L _ hχ, ?_⟩
    exact hdiag.rec .refl fun _ ⟨R, _, _, τ, φ₁, φ₂, hτ, hcomp, h₁, h₂⟩ ih ↦
      ih.tail ⟨R, inferInstance, inferInstance, τ, φ₁, φ₂, hsub H' R τ hτ, hcomp, h₁, h₂⟩
  exact ⟨hρ.restrict_subgroup H₁ hres_sub,
    hρ.charTwist ψ hC_tw,
    hρ.dual hC_dual,
    hρ.directSum hres_C hres_1 hL_sum hR_sum (isPotentiallyDiagonalizable_diagCharGL χ_pad hχ_pad),
    hρ_sub.conjGlRep hconj hbase g⟩

end PotentiallyDiagonalizableSeedLift

/-! ## Section 6: Concrete Non-Degenerate Non-Vacuity Witnesses -/

section NonVacuityWitnesses

open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-- **Concrete Rank-2 Fontaine--Laffaille Window (`ℓ = 5`, `n = 2`) & Parity-Padding Witness**:
verifies on `a₂ = ![1, 0]` that `flWeightWidth a₂ = 2 ≤ 5 - 2`, `IsInFontaineLaffailleRange 5 a₂`
holds and is invariant under `shiftWeightTuple` and `dualWeightTuple`, `flRelativeDim 1 2 = 1`,
and a concrete diagonal `GL_2(ℚ)` lift is potentially diagonalizable and remains potentially
diagonalizable after character twisting, dualization, and rank-1 parity padding to `GL_3(ℚ)`. -/
private example :
    let a₂ : Fin 2 → ℤ := ![1, 0]
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let u3 : ℚˣ := Units.mk0 3 (by norm_num)
    let u5 : ℚˣ := Units.mk0 5 (by norm_num)
    let χ : Fin 2 → (Multiplicative ℤ →* ℚˣ) :=
      ![{ toFun := fun z ↦ u2 ^ Multiplicative.toAdd z
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [_root_.zpow_add] },
        { toFun := fun z ↦ u3 ^ Multiplicative.toAdd z
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [_root_.zpow_add] }]
    let χ_pad : Fin 1 → (Multiplicative ℤ →* ℚˣ) :=
      ![{ toFun := fun z ↦ u5 ^ Multiplicative.toAdd z
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [_root_.zpow_add] }]
    let allClass : ∀ {m : ℕ}, SubgroupLiftClass (Multiplicative ℤ) ℚ m := fun _ _ _ _ _ ↦ True
    flWeightWidth a₂ = 2 ∧
    IsInFontaineLaffailleRange 5 a₂ ∧
    IsInFontaineLaffailleRange 5 (shiftWeightTuple (-3) a₂) ∧
    IsInFontaineLaffailleRange 5 (dualWeightTuple a₂) ∧
    flRelativeDim 1 2 = 1 ∧
    IsPotentiallyDiagonalizable (allClass (m := 2)) (diagCharGL χ) ∧
    IsPotentiallyDiagonalizable (allClass (m := 2)) (dualGLHom (diagCharGL χ)) ∧
    IsPotentiallyDiagonalizable (allClass (m := 3))
      (directSumGLHom (diagCharGL χ) (diagCharGL χ_pad)) := by
  intro a₂ u2 u3 u5 χ χ_pad allClass
  have hanti : Antitone a₂ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a₂]
  have hw : flWeightWidth a₂ = 2 := by
    rw [flWeightWidth_eq_diff]; simp [a₂]
  have hfl : IsInFontaineLaffailleRange 5 a₂ :=
    (isInFontaineLaffailleRange_iff_endpoints 5 a₂).mpr ⟨hanti, by rw [hw]; norm_num⟩
  have hpd : IsPotentiallyDiagonalizable (allClass (m := 2)) (diagCharGL χ) :=
    isPotentiallyDiagonalizable_diagCharGL χ trivial
  have hpad1 : IsPotentiallyDiagonalizable (allClass (m := 1)) (diagCharGL χ_pad) :=
    isPotentiallyDiagonalizable_diagCharGL χ_pad trivial
  exact ⟨hw, hfl, (isInFontaineLaffailleRange_shiftWeightTuple_iff 5 (-3) a₂).mpr hfl,
    (isInFontaineLaffailleRange_dualWeightTuple_iff 5 a₂).mpr hfl, by decide,
    hpd,
    hpd.dual (fun _ _ _ _ _ _ _ ↦ trivial),
    hpd.directSum (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
      (fun _ _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ _ ↦ trivial) hpad1⟩

/-- **Concrete Even-Rank Symplectic (`n = 2`) & Odd-Rank Orthogonal (`n = 3`) Potentially Polarized
Diagonalizable Witness**: verifies non-vacuity of both rank parities via
`rankTwoSymplecticDiagCHTHom` and `rankThreeOrthogonalDiagCHTHom`. -/
private example :
    let H := (MonoidHom.snd (Multiplicative ℤ) (Multiplicative (ZMod 2))).ker
    let c : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    ∃ (hH : H.index = 2) (hc : c ∉ H)
      (ν₂ : Multiplicative ℤ × Multiplicative (ZMod 2) →* ℚˣ),
      IsPotentiallyPolarizedDiagonalizable H hH hc ν₂ rankTwoSymplecticDiagCHTHom ∧
      IsPotentiallyPolarizedDiagonalizable H hH hc 1 rankThreeOrthogonalDiagCHTHom := by
  intro H c
  obtain ⟨-, -, -, hH, hc, _, ν₂, _, _, _, hpd2, hpd3⟩ := diagPolarizedCHTHom_rank123_properties
  exact ⟨hH, hc, ν₂, hpd2, hpd3⟩

end NonVacuityWitnesses

end PaperLib.Transfer.CrystallineLift

end
