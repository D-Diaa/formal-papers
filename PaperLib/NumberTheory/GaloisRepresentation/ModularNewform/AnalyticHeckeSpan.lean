/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Generator
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveSpan
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeBase

/-!
# Places of `X₁(L; ℓ)` and Analytic-to-Span Identification of Diamond and Hecke Operators

For $L \ge 5$ and prime $\ell \nmid L$, this module establishes the exact correspondence between the
algebraic function-field span endomorphism `CastelnuovoCorrespondence.spanPicZeroEnd` on
$\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$ and the analytic operators
`ModularCurveHecke.analyticDiamondPicZero` and `ModularCurveHecke.analyticHeckeTPicZero`:

1. **Function-field degree and places on $X_1(L; \ell)$**: proves
   `finrank_ratFunc_meromorphicFunction_X1Upper0`
   ($[\mathcal{M}(X_1(L; \ell)) : \mathbb{C}(j)] = \deg j_{X_1(L; \ell)}$), constructs the canonical
   bijection `placeEquivX1Upper0 : X1Upper0 L ℓ ≃ Place ℂ (ℳ(X1Upper0 L ℓ))`, and identifies
   analytic vanishing orders with algebraic place orders (`order_eq_ord_placeEquivX1Upper0`).
2. **Pullback and pushforward comparison for finite holomorphic maps**: for any finite holomorphic
   map $\beta : X_1(L; \ell) \to X_1(L)$, identifies algebraic `Divisor.conorm` with
   `RiemannSurface.divisorPullback β` and algebraic `Divisor.norm` with `WeilDivisor.pushforward β`.
3. **Analytic span & dual-symbol identifications**: proves that `spanPicZeroEnd` for
   `(heckeComap₂, heckeComap₁)` restricts on $n$-torsion to `analyticHeckeTPicZero`, that
   `spanPicZeroEnd` for `(analyticDiamondAut u, id)` restricts on $n$-torsion to
   `analyticDiamondPicZero u`, and that `ModularSymbolFreeness.cuspidalDiamondDual` and
   `cuspidalHeckeTDual` coincide with the duals of `ModularCurveHecke.cuspidalDiamondSymbol` and
   `cuspidalHeckeT`.

All results are proved under standard Lean axioms.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics **81**, Springer, 1981.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press, 1971, Ch. 7.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer, 2009.
-/

public noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  Set Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry TauCeti.Fuchsian
  TauCeti.ModularGroup UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveDescent
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
open PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness
open PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeBase
open scoped IntermediateField Manifold MatrixGroups ModularForm Pointwise Topology
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke

namespace PaperLib.GaloisRepresentation.ModularNewform.AnalyticHeckeSpan

/-! ### Section 1: Degree and Places of `X₁(L; ℓ)` -/

section PlacesX1Upper0

private theorem jGamma1Upper0_ofQuotient_mk' (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (z : ℍ) :
    jGamma1Upper0 L ℓ (.ofQuotient (Quotient.mk'' z)) =
      (TauCeti.ModularForm.j z : OnePoint ℂ) := by
  change (jFiniteHolomorphicMap.comp
    (compactifiedQuotientFiniteHolomorphicMap
      (Gamma1Upper0 L ℓ).map_sl2zToPSL2R_le_range_psl2zToPSL2R))
    (.ofQuotient (Quotient.mk'' z)) = _
  rw [RiemannSurface.FiniteHolomorphicMap.coe_comp, Function.comp_apply,
    coe_jFiniteHolomorphicMap, coe_compactifiedQuotientFiniteHolomorphicMap,
    Subgroup.compactifiedQuotientMap_ofQuotient, Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk,
    jSphere_ofQuotient, jQuotient_mk]

private theorem jGamma1Upper0_ofCusp' (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (C : ((Gamma1Upper0 L ℓ).map sl2zToPSL2R).CuspOrbit) :
    jGamma1Upper0 L ℓ (.ofCusp C) = (∞ : OnePoint ℂ) := by
  change (jFiniteHolomorphicMap.comp
    (compactifiedQuotientFiniteHolomorphicMap
      (Gamma1Upper0 L ℓ).map_sl2zToPSL2R_le_range_psl2zToPSL2R)) (.ofCusp C) = _
  rw [RiemannSurface.FiniteHolomorphicMap.coe_comp, Function.comp_apply,
    coe_jFiniteHolomorphicMap, coe_compactifiedQuotientFiniteHolomorphicMap,
    Subgroup.compactifiedQuotientMap_ofCusp, jSphere_ofCusp]

private theorem branchValues_jGamma1Upper0_subset' (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    ((jGamma1Upper0 L ℓ).branchValues : Set (OnePoint ℂ)) ⊆
      {((0 : ℂ) : OnePoint ℂ), ((1728 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
  intro y hy
  change y ∈ (jFiniteHolomorphicMap.comp
    (compactifiedQuotientFiniteHolomorphicMap
      (Gamma1Upper0 L ℓ).map_sl2zToPSL2R_le_range_psl2zToPSL2R)).branchValues at hy
  rw [RiemannSurface.FiniteHolomorphicMap.branchValues_comp] at hy
  have hjbr : jFiniteHolomorphicMap.branchValues = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false,
      RiemannSurface.FiniteHolomorphicMap.mem_branchValues_iff]
    rintro ⟨u, -, hlt⟩
    have hle := RiemannSurface.localMultiplicity_le_degree jFiniteHolomorphicMap u
    have hdeg : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
      rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
        congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
    omega
  rw [hjbr, Set.union_empty] at hy
  rcases hy with ⟨u, hu, rfl⟩
  rw [coe_jFiniteHolomorphicMap]
  rcases TauCeti.Fuchsian.branchValues_subset_ellipticOrbits_union_cusps
    (Gamma1Upper0 L ℓ).map_sl2zToPSL2R_le_range_psl2zToPSL2R hu with ⟨q, hq, rfl⟩ | ⟨C, rfl⟩
  · rw [ellipticOrbits_psl2zToPSL2RRange] at hq
    rcases hq with rfl | rfl
    · exact Or.inl (coe_jBiholomorph ▸ jBiholomorph_ρ)
    · exact Or.inr (Or.inl (coe_jBiholomorph ▸ jBiholomorph_I))
  · exact Or.inr (Or.inr (jSphere_ofCusp C))

private lemma gl2_fix_I_mul_irrational' {t : ℝ} (ht : 0 < t) (hirr : ∀ q : ℚ, t ^ 2 ≠ (q : ℝ))
    {M : GL (Fin 2) ℚ} (hdet : M.det = 1)
    (hfix : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M •
      (⟨Complex.I * t, by simp [ht]⟩ : ℍ) = ⟨Complex.I * t, by simp [ht]⟩) :
    (M : Matrix (Fin 2) (Fin 2) ℚ) = 1 ∨ (M : Matrix (Fin 2) (Fin 2) ℚ) = -1 := by
  set z₀ : ℍ := ⟨Complex.I * t, by simp [ht]⟩
  have hdetR : (0 : ℝ) < (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M).det := by
    have h : (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M).det : ℝˣ) : ℝ) =
        ((M.det : ℚ) : ℝ) := by
      change ((M.1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)).det = (algebraMap ℚ ℝ) M.1.det
      exact ((algebraMap ℚ ℝ).map_det M.1).symm
    rw [h, hdet]; norm_num
  have hcoe := congrArg UpperHalfPlane.coe hfix
  rw [UpperHalfPlane.coe_smul_of_det_pos hdetR, UpperHalfPlane.num, UpperHalfPlane.denom] at hcoe
  simp only [Matrix.GeneralLinearGroup.map_apply, z₀] at hcoe
  set a : ℚ := (M : Matrix (Fin 2) (Fin 2) ℚ) 0 0
  set b : ℚ := (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1
  set c : ℚ := (M : Matrix (Fin 2) (Fin 2) ℚ) 1 0
  set d : ℚ := (M : Matrix (Fin 2) (Fin 2) ℚ) 1 1
  have hden0 : ((c : ℝ) : ℂ) * (Complex.I * t) + ((d : ℝ) : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply, z₀, c, d] using
      UpperHalfPlane.denom_ne_zero (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M) z₀
  have hmul : ((a : ℝ) : ℂ) * (Complex.I * t) + ((b : ℝ) : ℂ) =
      (Complex.I * t) * (((c : ℝ) : ℂ) * (Complex.I * t) + ((d : ℝ) : ℂ)) :=
    (div_eq_iff hden0).mp (by simpa [a, b, c, d] using hcoe)
  have hre := congrArg Complex.re hmul
  have him := congrArg Complex.im hmul
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, sub_zero, mul_zero, zero_sub, add_zero, zero_add, Complex.add_im,
    Complex.mul_im, one_mul] at hre him
  have hc0 : c = 0 := by
    by_contra hc
    have ht2 : t ^ 2 = ((-b / c : ℚ) : ℝ) := by
      push_cast; field_simp [(Rat.cast_ne_zero.mpr hc : (c : ℝ) ≠ 0)]; linarith
    exact hirr (-b / c) ht2
  have hb0 : b = 0 := by
    rw [hc0] at hre
    have hbr : (b : ℝ) = 0 := by simp only [Rat.cast_zero, zero_mul] at hre; linarith
    exact_mod_cast hbr
  have had : a = d := by
    have : (a : ℝ) = (d : ℝ) := mul_right_cancel₀ ht.ne' (by linarith)
    exact_mod_cast this
  have hdet_eq : a * d - b * c = 1 := by
    have h1 : (M.1 : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := congrArg Units.val hdet
    rwa [Matrix.det_fin_two] at h1
  rw [hb0, hc0, mul_zero, sub_zero, ← had, ← sq] at hdet_eq
  rcases sq_eq_one_iff.mp hdet_eq with ha1 | ham1
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hb0, hc0, ← had]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ham1, hb0, hc0, ← had]

private lemma exists_separating_point_X1Upper0' :
    ∃ (t : ℝ) (ht : 0 < t), (∀ q : ℚ, t ^ 2 ≠ (q : ℝ)) ∧
      (⟨Complex.I * t, by simp [ht]⟩ : ℍ) ∉
        (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.I}) ∪
          (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.ρ}) := by
  have hSL_count : Countable SL(2, ℤ) :=
    Function.Injective.countable (f := fun A : SL(2, ℤ) ↦ fun i j ↦ (A : Matrix _ _ ℤ) i j)
      fun A B h ↦ Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  let B : Set ℍ := (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.I}) ∪
    (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.ρ})
  have hB_count : B.Countable := (Set.countable_iUnion fun _ ↦ Set.countable_singleton _).union
    (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
  let S : Set ℝ := (Set.range fun q : ℚ ↦ Real.sqrt (q : ℝ)) ∪
    ((fun z : ℍ ↦ (z : ℂ).im) '' B)
  have hS_count : S.Countable := (Set.countable_range _).union (hB_count.image _)
  have hIoi_uncount : ¬(Set.Ioi (0 : ℝ)).Countable := by
    intro h
    have hR : (Set.univ : Set ℝ).Countable := by
      have hunion : (Set.univ : Set ℝ) = Set.Ioi 0 ∪ {0} ∪ (Neg.neg '' Set.Ioi 0) := by
        ext r; simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff,
          Set.mem_image, true_iff]
        rcases lt_trichotomy r 0 with hlt | rfl | hgt
        · exact Or.inr ⟨-r, neg_pos.mpr hlt, neg_neg r⟩
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl hgt)
      rw [hunion]
      exact (h.union (Set.countable_singleton 0)).union (h.image _)
    exact Set.not_countable_univ hR
  obtain ⟨t, ht_pos, ht_not⟩ : (Set.Ioi (0 : ℝ) \ S).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun hemp ↦
      hIoi_uncount (hS_count.mono (Set.sdiff_eq_empty.1 hemp))
  refine ⟨t, ht_pos, fun q hq ↦ ht_not (Or.inl ⟨q, ?_⟩), fun hz ↦ ht_not (Or.inr ?_)⟩
  · dsimp only; rw [← hq, Real.sqrt_sq (Set.mem_Ioi.mp ht_pos).le]
  · refine ⟨⟨Complex.I * t, by simp [Set.mem_Ioi.mp ht_pos]⟩, hz, by simp⟩

/-- **Function-field degree of $X_1(L; \ell)$ over $\mathbb{C}(j)$**:
$[\mathcal{M}(X_1(L; \ell)) : \mathbb{C}(j)] = \deg(j_{X_1(L; \ell)})$. -/
theorem finrank_ratFunc_meromorphicFunction_X1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
      (ratFuncHomX1Upper0 L ℓ).toRingHom.toAlgebra
    Module.finrank (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) =
      RiemannSurface.degree (jGamma1Upper0 L ℓ) := by
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    (ratFuncHomX1Upper0 L ℓ).toRingHom.toAlgebra
  have hrat_eq : algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) =
      (ratFuncHomX1Upper0 L ℓ).toRingHom := rfl
  obtain ⟨t, ht_pos, hirr, hz₀_not⟩ := exists_separating_point_X1Upper0'
  let z₀ : ℍ := ⟨Complex.I * t, by simp [ht_pos]⟩
  let y₀ : OnePoint ℂ := (TauCeti.ModularForm.j z₀ : OnePoint ℂ)
  have hy₀ : y₀ ∉ (jGamma1Upper0 L ℓ).branchValues := by
    intro hy
    rcases branchValues_jGamma1Upper0_subset' L ℓ hy with hj0 | hj1728 | hjinf
    · obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp
        ((OnePoint.coe_injective hj0).trans TauCeti.ModularForm.j_ρ.symm).symm
      exact hz₀_not (Or.inr (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩))
    · obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp
        ((OnePoint.coe_injective hj1728).trans TauCeti.ModularForm.j_I.symm).symm
      exact hz₀_not (Or.inl (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩))
    · exact OnePoint.coe_ne_infty _ hjinf
  let s : Set (X1Upper0 L ℓ) := (jGamma1Upper0 L ℓ) ⁻¹' {y₀}
  have hs_int : ∀ x ∈ s, ∃ w : ℍ, x = .ofQuotient (Quotient.mk'' w) ∧
      ∃ σ : SL(2, ℤ), σ • z₀ = w := fun x hx ↦ by
    cases x with
    | ofCusp C =>
      rw [Set.mem_preimage, Set.mem_singleton_iff, jGamma1Upper0_ofCusp'] at hx
      exact (OnePoint.coe_ne_infty _ hx.symm).elim
    | ofQuotient p =>
      induction p using Quotient.inductionOn' with
      | h w =>
        rw [Set.mem_preimage, Set.mem_singleton_iff, jGamma1Upper0_ofQuotient_mk',
          OnePoint.coe_eq_coe] at hx
        obtain ⟨σ, hσ⟩ := j_eq_j_iff.mp hx.symm
        exact ⟨w, rfl, σ, hσ⟩
  let A₁ := heckeComap₁ L ℓ (tateA L)
  let B₁ := heckeComap₁ L ℓ (tateB L)
  let A₂ := heckeComap₂ hcop (tateA L)
  let B₂ := heckeComap₂ hcop (tateB L)
  have hsep_quad : ∀ x₁ ∈ s, ∀ x₂ ∈ s,
      A₁ x₁ = A₁ x₂ → B₁ x₁ = B₁ x₂ → A₂ x₁ = A₂ x₂ → B₂ x₁ = B₂ x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hA1 hB1 hA2 hB2
    obtain ⟨w₁, rfl, σ, hσ⟩ := hs_int x₁ hx₁
    obtain ⟨w₂, rfl, -, -⟩ := hs_int x₂ hx₂
    simp only [A₁, B₁, A₂, B₂, heckeComap₁_apply_ofQuotient_mk,
      heckeComap₂_apply_ofQuotient_mk] at hA1 hB1 hA2 hB2
    have h1 := (tateA_eq_and_tateB_eq_iff_ofQuotient_eq (by omega) w₁ w₂).mp ⟨hA1, hB1⟩
    have h2 := (tateA_eq_and_tateB_eq_iff_ofQuotient_eq (by omega)
      (heckeDivEll ℓ w₁) (heckeDivEll ℓ w₂)).mp ⟨hA2, hB2⟩
    rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'', orbitRel_apply,
      mem_orbit_iff] at h1 h2
    obtain ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, hγw⟩ := h1
    obtain ⟨⟨_, ⟨δ, hδ, rfl⟩⟩, hδw⟩ := h2
    change sl2zToPSL2R γ • w₂ = w₁ at hγw
    change sl2zToPSL2R δ • heckeDivEll ℓ w₂ = heckeDivEll ℓ w₁ at hδw
    rw [sl2zToPSL2R_smul] at hγw hδw
    have hℓpos : (0 : ℚ) < (ℓ : ℚ) := Nat.cast_pos.mpr (NeZero.pos ℓ)
    let Dmat : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, (ℓ : ℚ)]
    have hDdet : Dmat.det = (ℓ : ℚ) := by simp [Dmat, Matrix.det_fin_two_of]
    let D : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero Dmat (hDdet ▸ hℓpos.ne')
    have hDR_det : (0 : ℝ) < (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D).det := by
      have h : (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D).det : ℝˣ) : ℝ) =
          ((D.det : ℚ) : ℝ) := by
        change ((D.1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)).det =
          (algebraMap ℚ ℝ) D.1.det
        exact ((algebraMap ℚ ℝ).map_det D.1).symm
      rw [h]; change (0 : ℝ) < (Dmat.det : ℝ); rw [hDdet]; exact_mod_cast hℓpos
    have hD_smul (w : ℍ) : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D • w =
        heckeDivEll ℓ w := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos hDR_det, UpperHalfPlane.num, UpperHalfPlane.denom]
      change (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :
          ℂ) * (w : ℂ) +
        ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
        (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) *
          (w : ℂ) +
        ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) =
        (w : ℂ) / (ℓ : ℂ)
      simp [D, Dmat, Matrix.GeneralLinearGroup.map_apply]
    have hSL_smul (g : SL(2, ℤ)) (w : ℍ) :
        Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (Matrix.SpecialLinearGroup.mapGL ℚ g) • w =
          g • w := by
      have heq : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
          (Matrix.SpecialLinearGroup.mapGL ℚ g) = Matrix.SpecialLinearGroup.mapGL ℝ g := by
        apply Units.ext; ext i j; simp
      rw [heq]; rfl
    let gQ : SL(2, ℤ) →* GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ
    have hSL_inv (g : SL(2, ℤ)) (w : ℍ) :
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (gQ g))⁻¹ • w = g⁻¹ • w := by
      rw [← map_inv, ← map_inv]; exact hSL_smul g⁻¹ w
    let M : GL (Fin 2) ℚ := (gQ σ)⁻¹ * (D⁻¹ * gQ δ * D * (gQ γ)⁻¹) * gQ σ
    have hM_det : M.det = 1 := by
      simp [M, gQ, map_mul, map_inv, Matrix.SpecialLinearGroup.det_mapGL]
    have hM_fix : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M • z₀ = z₀ := by
      simp only [M, map_mul, map_inv, mul_smul]
      rw [hSL_smul σ z₀, hσ, ← hγw, hSL_inv γ (γ • w₂), inv_smul_smul,
        hD_smul w₂, hSL_smul δ, hδw, ← hD_smul w₁, inv_smul_smul, ← hσ,
        hSL_inv σ, inv_smul_smul]
    have hM_pm := gl2_fix_I_mul_irrational' ht_pos hirr hM_det hM_fix
    have hconj_pm : ((D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 ∨
        ((D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = -1 := by
      have hsub : (D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) = gQ σ * M * (gQ σ)⁻¹ := by
        simp [M, mul_assoc]
      rw [hsub]
      rcases hM_pm with h1 | hm1
      · left; have hM1 : M = 1 := Units.ext h1; rw [hM1, mul_one, mul_inv_cancel]; rfl
      · right; have hMm1 : M = -1 := Units.ext hm1
        rw [hMm1, mul_neg, mul_one, neg_mul, mul_inv_cancel]; rfl
    have hγ01_dvd : (ℓ : ℤ) ∣ γ 0 1 := by
      have hmul_eq (ε : ℚ) (hε : ((D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ) = ε • (1 : Matrix (Fin 2) (Fin 2) ℚ)) :
          (ℓ : ℚ) * (δ 0 1 : ℚ) = ε * (γ 0 1 : ℚ) := by
        have hunit : ((gQ δ * D : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
            ε • ((D * gQ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
          have h1 := congrArg (fun X ↦ (D : Matrix (Fin 2) (Fin 2) ℚ) * X *
            (gQ γ : Matrix (Fin 2) (Fin 2) ℚ)) hε
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
          have hL' : (D : Matrix (Fin 2) (Fin 2) ℚ) *
              ((D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
              (gQ γ : Matrix (Fin 2) (Fin 2) ℚ) =
              ((gQ δ * D : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
            change ((D * (D⁻¹ * gQ δ * D * (gQ γ)⁻¹) * gQ γ : GL (Fin 2) ℚ) :
              Matrix (Fin 2) (Fin 2) ℚ) = _
            congr 1; group
          rw [hL'] at h1; exact h1
        have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) hunit
        have hDcoe : (D : Matrix (Fin 2) (Fin 2) ℚ) = Dmat := rfl
        rw [Units.val_mul, Units.val_mul, hDcoe] at h01
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Dmat, gQ,
          Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
          Matrix.map_apply, eq_intCast, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h01
        linarith
      rcases hconj_pm with h1 | hm1
      · have h := hmul_eq 1 (by simpa using h1)
        exact ⟨δ 0 1, by exact_mod_cast (by push_cast; linarith :
          ((γ 0 1 : ℤ) : ℚ) = ((ℓ : ℤ) * δ 0 1 : ℤ))⟩
      · have h := hmul_eq (-1) (by simpa using hm1)
        exact ⟨-δ 0 1, by exact_mod_cast (by push_cast; linarith :
          ((γ 0 1 : ℤ) : ℚ) = ((ℓ : ℤ) * (-δ 0 1) : ℤ))⟩
    rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'', orbitRel_apply, mem_orbit_iff]
    exact ⟨⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ ⟨hγ, hγ01_dvd⟩⟩, by
      change sl2zToPSL2R γ • w₂ = w₁; rwa [sl2zToPSL2R_smul]⟩
  refine RiemannSurface.MeromorphicFunction.finrank_ratFunc_eq_degree_of_pairwise_separated_fiber
    (jGamma1Upper0 L ℓ) hrat_eq hy₀ fun x₁ hx₁ x₂ hx₂ hne ↦ ?_
  by_contra hall
  push Not at hall
  exact hne (hsep_quad x₁ hx₁ x₂ hx₂ (hall A₁) (hall B₁) (hall A₂) (hall B₂))

private def regularSubringAtX1Upper0 (L ℓ : ℕ) (x : X1Upper0 L ℓ) :
    ValuationSubring (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) where
  toSubring :=
    { carrier := { f : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) | f x ≠ (∞ : OnePoint ℂ) }
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq, RiemannSurface.MeromorphicFunction.add_apply ha hb]; simp
      neg_mem' := fun ha ↦ by
        rw [Set.mem_ofPred_eq, RiemannSurface.MeromorphicFunction.neg_apply ha]; simp
      mul_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq, RiemannSurface.MeromorphicFunction.mul_apply ha hb]; simp }
  mem_or_inv_mem' f := by
    by_cases hf : f x = (∞ : OnePoint ℂ)
    · exact Or.inr <| by
        change f⁻¹ x ≠ (∞ : OnePoint ℂ)
        rw [RiemannSurface.MeromorphicFunction.inv_apply_of_eq_infty hf]; simp
    · exact Or.inl hf

private lemma regularSubringAtX1Upper0_hk (L ℓ : ℕ) (x : X1Upper0 L ℓ) (c : ℂ) :
    algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) c ∈
      regularSubringAtX1Upper0 L ℓ x := by
  change (algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) c) x ≠ (∞ : OnePoint ℂ)
  rw [RiemannSurface.MeromorphicFunction.coe_algebraMap]; exact OnePoint.coe_ne_infty _

private lemma regularSubringAtX1Upper0_ne_top (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (x : X1Upper0 L ℓ) :
    regularSubringAtX1Upper0 L ℓ x ≠ ⊤ := by
  intro htop
  obtain ⟨u, hu, hu0⟩ :=
    RiemannSurface.MeromorphicFunction.exists_ne_zero_apply_eq_zero (jGamma1Upper0 L ℓ x)
  let g := RiemannSurface.MeromorphicFunction.comap (jGamma1Upper0 L ℓ)
    (jGamma1Upper0 L ℓ).holomorphic (jGamma1Upper0 L ℓ).nonconstant u
  have hg0 : g ≠ 0 := fun h ↦ hu (RiemannSurface.MeromorphicFunction.comapₐ_injective
    (jGamma1Upper0 L ℓ) (jGamma1Upper0 L ℓ).holomorphic (jGamma1Upper0 L ℓ).nonconstant
    (by simpa [g, RiemannSurface.MeromorphicFunction.comapₐ_apply] using h))
  have hord : (0 : WithTop ℤ) < RiemannSurface.MeromorphicFunction.order x g :=
    RiemannSurface.MeromorphicFunction.order_pos_iff.mpr
      (by rw [RiemannSurface.MeromorphicFunction.comap_apply, hu0])
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp
    (((RiemannSurface.MeromorphicFunction.order x).ne_top_iff).mpr hg0)
  have hinv : RiemannSurface.MeromorphicFunction.order x g⁻¹ < 0 := by
    rw [AddValuation.map_inv, ← hk, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
      WithTop.coe_lt_zero]
    have hkpos : 0 < k := WithTop.coe_pos.mp (hk ▸ hord); omega
  exact (htop.symm ▸ trivial : g⁻¹ ∈ regularSubringAtX1Upper0 L ℓ x)
    (RiemannSurface.MeromorphicFunction.order_neg_iff.mp hinv)

/-- Algebraic place of $\mathcal{M}(X_1(L; \ell)) / \mathbb{C}$ attached to $x \in X_1(L; \ell)$. -/
def placeOfPointX1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L)
    (x : X1Upper0 L ℓ) :
    TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
  TauCeti.Place.ofValuationSubring (isFunctionField_X1Upper0 hL hcop)
    (regularSubringAtX1Upper0_hk L ℓ x) (regularSubringAtX1Upper0_ne_top L ℓ x)

theorem integers_placeOfPointX1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (x : X1Upper0 L ℓ)
    (f : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :
    f ∈ (placeOfPointX1Upper0 hL hcop x).integers ↔ f x ≠ (∞ : OnePoint ℂ) := by
  have h := TauCeti.Place.integers_ofValuationSubring (isFunctionField_X1Upper0 hL hcop)
    (regularSubringAtX1Upper0_hk L ℓ x) (regularSubringAtX1Upper0_ne_top L ℓ x)
  unfold placeOfPointX1Upper0; rw [h]; rfl

private lemma order_unit_eq_zero_gen {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]
    (x : X) (P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction X))
    (hint : ∀ f, f ∈ P.integers ↔ f x ≠ (∞ : OnePoint ℂ)) (v : P.integersˣ) :
    RiemannSurface.MeromorphicFunction.order x (v : RiemannSurface.MeromorphicFunction X) = 0 := by
  have hv_ne : (v : RiemannSurface.MeromorphicFunction X) ≠ 0 :=
    fun h ↦ Units.ne_zero v (Subtype.ext h)
  have h1 : 0 ≤ RiemannSurface.MeromorphicFunction.order x
      (v : RiemannSurface.MeromorphicFunction X) :=
    RiemannSurface.MeromorphicFunction.order_nonneg_iff.mpr ((hint _).mp v.1.2)
  have h2 : 0 ≤ RiemannSurface.MeromorphicFunction.order x
      ((v : RiemannSurface.MeromorphicFunction X)⁻¹) := by
    have hinv : ((v⁻¹ : P.integersˣ) : RiemannSurface.MeromorphicFunction X) =
        (v : RiemannSurface.MeromorphicFunction X)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg Subtype.val v.inv_mul)
    exact hinv ▸ RiemannSurface.MeromorphicFunction.order_nonneg_iff.mpr ((hint _).mp (v⁻¹).1.2)
  rw [AddValuation.map_inv] at h2
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp
    (((RiemannSurface.MeromorphicFunction.order x).ne_top_iff).mpr hv_ne)
  rw [← hz] at h1 h2 ⊢
  rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_nonneg] at h2
  have hz1 : 0 ≤ z := WithTop.coe_nonneg.mp h1
  rw [show z = 0 by omega]; rfl

private lemma order_eq_of_unit_mul_unif_gen {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]
    (x : X) {t v : RiemannSurface.MeromorphicFunction X} (ht0 : t ≠ 0) (hv0 : v ≠ 0)
    (hvo : RiemannSurface.MeromorphicFunction.order x v = 0) (n : ℤ) :
    RiemannSurface.MeromorphicFunction.order x (t ^ n * v) =
      (n : WithTop ℤ) * RiemannSurface.MeromorphicFunction.order x t := by
  have _ := hv0
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp
    (((RiemannSurface.MeromorphicFunction.order x).ne_top_iff).mpr ht0)
  rw [(RiemannSurface.MeromorphicFunction.order x).map_mul, hvo, add_zero]
  cases n with
  | ofNat m =>
    change (RiemannSurface.MeromorphicFunction.order x) (t ^ (m : ℤ)) =
      ((m : ℤ) : WithTop ℤ) * (RiemannSurface.MeromorphicFunction.order x) t
    rw [zpow_natCast, (RiemannSurface.MeromorphicFunction.order x).map_pow, ← hk]
    change ((m • k : ℤ) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ) * (k : WithTop ℤ)
    rw [nsmul_eq_mul]; rfl
  | negSucc m =>
    rw [zpow_negSucc, AddValuation.map_inv,
      (RiemannSurface.MeromorphicFunction.order x).map_pow, ← hk]
    change ((-((m + 1) • k) : ℤ) : WithTop ℤ) =
      ((Int.negSucc m : ℤ) : WithTop ℤ) * (k : WithTop ℤ)
    rw [nsmul_eq_mul, Int.negSucc_eq]
    exact congrArg ((↑) : ℤ → WithTop ℤ) (by push_cast; ring)

private abbrev ratFuncAlgX1Upper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
  (ratFuncHomX1Upper0 L ℓ).toRingHom.toAlgebra

private lemma ratFuncTowerX1Upper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    let _ := ratFuncAlgX1Upper0 L ℓ
    IsScalarTower ℂ (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
  let _ := ratFuncAlgX1Upper0 L ℓ
  IsScalarTower.of_algebraMap_eq fun c ↦ ((ratFuncHomX1Upper0 L ℓ).commutes c).symm

private lemma ratFuncIntegralX1Upper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    let _ := ratFuncAlgX1Upper0 L ℓ
    Algebra.IsIntegral (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
  let _ := ratFuncAlgX1Upper0 L ℓ
  ⟨fun g ↦ RiemannSurface.MeromorphicFunction.isIntegral_ratFunc (jGamma1Upper0 L ℓ) g rfl⟩

private lemma placeOfPointX1Upper0_restrict_eq {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (x : X1Upper0 L ℓ) :
    let _ := ratFuncAlgX1Upper0 L ℓ
    let _ := ratFuncTowerX1Upper0 L ℓ
    let _ := ratFuncIntegralX1Upper0 L ℓ
    (placeOfPointX1Upper0 hL hcop x).restrict ℂ (RatFunc ℂ) =
      PaperLib.ModularCurve.spherePlace (jGamma1Upper0 L ℓ x) := by
  let _ := ratFuncAlgX1Upper0 L ℓ
  let _ := ratFuncTowerX1Upper0 L ℓ
  let _ := ratFuncIntegralX1Upper0 L ℓ
  apply TauCeti.Place.integers_injective; ext r
  rw [TauCeti.Place.mem_integers_restrict_iff, integers_placeOfPointX1Upper0,
    PaperLib.ModularCurve.mem_integers_spherePlace_iff]
  change (ratFuncHomX1Upper0 L ℓ r) x ≠ (∞ : OnePoint ℂ) ↔ _
  rw [ratFuncHomX1Upper0_apply, RiemannSurface.MeromorphicFunction.comap_apply]

private lemma order_uniformizer_eq_nat_X1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (x : X1Upper0 L ℓ)
    {P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))}
    (hP : P = placeOfPointX1Upper0 hL hcop x)
    {t : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)}
    (ht : P.valuation.IsUniformizer t) :
    ∃ k : ℕ, 1 ≤ k ∧ RiemannSurface.MeromorphicFunction.order x t = (k : WithTop ℤ) := by
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := fun hz ↦ by rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  have htinv_inf : t⁻¹ x = (∞ : OnePoint ℂ) := by
    by_contra hne; have hmem := (hP ▸ integers_placeOfPointX1Upper0 hL hcop x t⁻¹).mpr hne
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_inv, ht1] at hmem; omega
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp
    (((RiemannSurface.MeromorphicFunction.order x).ne_top_iff).mpr ht0)
  have hlt := RiemannSurface.MeromorphicFunction.order_neg_iff.mpr htinv_inf
  rw [AddValuation.map_inv, ← hz, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
    WithTop.coe_lt_zero] at hlt
  exact ⟨z.toNat, by omega, hz.symm.trans (congrArg ((↑) : ℤ → WithTop ℤ)
    (Int.toNat_of_nonneg (by omega)).symm)⟩

private lemma order_algebraMap_unif_mul_X1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (x : X1Upper0 L ℓ)
    {P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))}
    (hP : P = placeOfPointX1Upper0 hL hcop x)
    {t : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)}
    (ht : P.valuation.IsUniformizer t) {k : ℕ}
    (hk : RiemannSurface.MeromorphicFunction.order x t = (k : WithTop ℤ)) :
    (P.ord (ratFuncHomX1Upper0 L ℓ
      (TauCeti.Place.exists_isUniformizer
        (PaperLib.ModularCurve.spherePlace (jGamma1Upper0 L ℓ x))).choose) : ℤ) * (k : ℤ) =
      (RiemannSurface.localMultiplicity (jGamma1Upper0 L ℓ) x : ℤ) := by
  let y := jGamma1Upper0 L ℓ x
  let u := (TauCeti.Place.exists_isUniformizer (PaperLib.ModularCurve.spherePlace y)).choose
  have hu1 : (PaperLib.ModularCurve.spherePlace y).ord u = 1 :=
    (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp
      (TauCeti.Place.exists_isUniformizer (PaperLib.ModularCurve.spherePlace y)).choose_spec
  have hu0 : u ≠ 0 := fun hz ↦ by rw [hz, TauCeti.Place.ord_zero] at hu1; omega
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := fun hz ↦ by rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  let g := ratFuncHomX1Upper0 L ℓ u
  have hg0 : g ≠ 0 := fun h ↦ hu0 ((ratFuncHomX1Upper0 L ℓ).injective (h.trans (map_zero _).symm))
  obtain ⟨v, hv⟩ := TauCeti.Place.exists_eq_zpow_mul_unit P ht hg0
  have hv_ne : (v : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) ≠ 0 :=
    fun h ↦ Units.ne_zero v (Subtype.ext h)
  have hv0 := order_unit_eq_zero_gen x P (fun f ↦ hP ▸ integers_placeOfPointX1Upper0 hL hcop x f) v
  have hord_alg : RiemannSurface.MeromorphicFunction.order x g =
      (((P.ord g : ℤ) * (k : ℤ) : ℤ) : WithTop ℤ) := by
    have hmul := order_eq_of_unit_mul_unif_gen x ht0 hv_ne hv0 (P.ord g)
    conv_lhs => rw [hv]
    rw [hmul, hk]; push_cast; rfl
  have hg_comap : g = RiemannSurface.MeromorphicFunction.comap (jGamma1Upper0 L ℓ)
      (jGamma1Upper0 L ℓ).holomorphic (jGamma1Upper0 L ℓ).nonconstant
      (RiemannSurface.MeromorphicFunction.ratFuncEquiv u) :=
    ratFuncHomX1Upper0_apply L ℓ u
  have hord_an : RiemannSurface.MeromorphicFunction.order x g =
      ((RiemannSurface.localMultiplicity (jGamma1Upper0 L ℓ) x : ℤ) : WithTop ℤ) := by
    rw [hg_comap, RiemannSurface.MeromorphicFunction.order_apply,
      RiemannSurface.MeromorphicFunction.meromorphicOrderAt_finitePart_comap,
      ← RiemannSurface.MeromorphicFunction.order_apply,
      ← PaperLib.ModularCurve.ord_spherePlace_eq_order y hu0, hu1, WithTop.coe_one, one_mul]
    push_cast; rfl
  exact WithTop.coe_inj.mp (hord_alg.symm.trans hord_an)

private lemma ramificationIdx_placeOfPointX1Upper0_le {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L]
    [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (x : X1Upper0 L ℓ) :
    let _ := ratFuncAlgX1Upper0 L ℓ
    let _ := ratFuncTowerX1Upper0 L ℓ
    TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1Upper0 hL hcop x) ≤
      RiemannSurface.localMultiplicity (jGamma1Upper0 L ℓ) x := by
  intro _ _
  let _ := ratFuncIntegralX1Upper0 L ℓ
  let P := placeOfPointX1Upper0 hL hcop x; obtain ⟨t, ht⟩ := TauCeti.Place.exists_isUniformizer P
  obtain ⟨k, hk1, hk2⟩ := order_uniformizer_eq_nat_X1Upper0 hL hcop x rfl ht
  have heq := order_algebraMap_unif_mul_X1Upper0 hL hcop x rfl ht hk2
  let u := (TauCeti.Place.exists_isUniformizer
    (PaperLib.ModularCurve.spherePlace (jGamma1Upper0 L ℓ x))).choose
  have hu1 : (PaperLib.ModularCurve.spherePlace (jGamma1Upper0 L ℓ x)).ord u = 1 :=
    (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp
      (TauCeti.Place.exists_isUniformizer
        (PaperLib.ModularCurve.spherePlace (jGamma1Upper0 L ℓ x))).choose_spec
  change (P.ord (algebraMap (RatFunc ℂ) _ u) : ℤ) * (k : ℤ) = _ at heq
  rw [TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P u,
    placeOfPointX1Upper0_restrict_eq hL hcop x, hu1, mul_one] at heq
  exact (Nat.le_mul_of_pos_right _ hk1).trans_eq (by exact_mod_cast heq)

private lemma continuousAt_esymm_X1Upper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (f : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))
    {y : OnePoint ℂ} (hf_fib : ∀ x ∈ (jGamma1Upper0 L ℓ) ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ)) (k : ℕ) :
    ContinuousAt (fun y' ↦
      ((RiemannSurface.fiberMultiset (jGamma1Upper0 L ℓ) y').map f.finitePart).esymm k) y := by
  have han := RiemannSurface.analyticAt_esymm_map_fiberMultiset (jGamma1Upper0 L ℓ).holomorphic
    (jGamma1Upper0 L ℓ).not_eventuallyConst (IsManifold.chart_mem_maximalAtlas y)
    (mem_chart_source ℂ y)
    (fun x hx ↦ by
      filter_upwards [f.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (hf_fib x hx))]
        with x' hx' using RiemannSurface.MeromorphicFunction.mdifferentiableAt_finitePart hx') k
  refine (han.continuousAt.comp ((chartAt ℂ y).continuousAt (mem_chart_source ℂ y))).congr ?_
  filter_upwards [(chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with y' hy'
  simp only [Function.comp_apply, (chartAt ℂ y).left_inv hy']

private lemma exists_placeOfPointX1Upper0_eq_of_restrict_eq {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L]
    [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (y : OnePoint ℂ)
    {P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))} :
    let _ := ratFuncAlgX1Upper0 L ℓ
    let _ := ratFuncTowerX1Upper0 L ℓ
    let _ := ratFuncIntegralX1Upper0 L ℓ
    P.restrict ℂ (RatFunc ℂ) = PaperLib.ModularCurve.spherePlace y →
    ∃ x ∈ (jGamma1Upper0 L ℓ) ⁻¹' {y}, placeOfPointX1Upper0 hL hcop x = P := by
  intro _ _ _ hP
  let _decP : DecidableEq (TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))) :=
    Classical.typeDecidableEq _
  let fib := ((jGamma1Upper0 L ℓ).finite_fiber y).toFinset
  let S := fib.image (placeOfPointX1Upper0 hL hcop)
  by_contra hnot
  obtain ⟨f, hf⟩ := TauCeti.Place.exists_forall_mem_ord_eq (insert P S)
    (fun Q ↦ if Q = P then -1 else 1)
  have hfP : P.ord f = -1 := by simpa using hf P (Finset.mem_insert_self P S)
  have hf_fib : ∀ x ∈ (jGamma1Upper0 L ℓ) ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ) := fun x hx ↦ by
    rw [← integers_placeOfPointX1Upper0 hL hcop x f, TauCeti.Place.mem_integers_iff_ord_nonneg]
    have hQ := hf (placeOfPointX1Upper0 hL hcop x) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (((jGamma1Upper0 L ℓ).finite_fiber y).mem_toFinset.mpr hx)))
    have hne : placeOfPointX1Upper0 hL hcop x ≠ P := fun h ↦ hnot ⟨x, hx, h⟩
    simp [hne] at hQ; omega
  set d := RiemannSurface.degree (jGamma1Upper0 L ℓ)
  set Q : OnePoint ℂ → _root_.Polynomial ℂ := fun y' ↦
    (((RiemannSurface.fiberMultiset (jGamma1Upper0 L ℓ) y').map f.finitePart).map fun v ↦
      _root_.Polynomial.X - _root_.Polynomial.C v).prod
  have hcard (y' : OnePoint ℂ) :
      Multiset.card ((RiemannSurface.fiberMultiset (jGamma1Upper0 L ℓ) y').map f.finitePart) =
        d := by
    rw [Multiset.card_map, (jGamma1Upper0 L ℓ).card_fiberMultiset]
  have hQ (i : ℕ) (hi : i ≤ d) : (fun y' ↦ (Q y').coeff i) = fun y' ↦ (-1) ^ (d - i) *
      ((RiemannSurface.fiberMultiset (jGamma1Upper0 L ℓ) y').map f.finitePart).esymm (d - i) := by
    funext y'; simp only [Q]; rw [Multiset.prod_X_sub_C_coeff _ (hcard y' ▸ hi), hcard]
  have hmero (i : Fin d) (y' : OnePoint ℂ) :
      RiemannSurface.MeromorphicAt (fun w ↦ (Q w).coeff i) y' := by
    rw [hQ i i.2.le]; exact (RiemannSurface.meromorphicAt_const _ y').mul
      (RiemannSurface.MeromorphicFunction.meromorphicAt_esymm_map_finitePart_fiberMultiset
        (jGamma1Upper0 L ℓ) f _ y')
  set A : Fin d → RiemannSurface.MeromorphicFunction (OnePoint ℂ) :=
    fun i ↦ RiemannSurface.MeromorphicFunction.ofMeromorphic (hmero i)
  have hcoeff_mem (i : Fin d) : RiemannSurface.MeromorphicFunction.ratFuncEquiv.symm (A i) ∈
      (P.restrict ℂ (RatFunc ℂ)).integers := by
    rw [hP, PaperLib.ModularCurve.mem_integers_spherePlace_iff]
    have hcont : ContinuousAt (fun y' ↦ (Q y').coeff i) y := by
      rw [hQ i i.2.le]; exact continuousAt_const.mul (continuousAt_esymm_X1Upper0 L ℓ f hf_fib _)
    simp [A, RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ hcont]
  let q : _root_.Polynomial ↥(P.restrict ℂ (RatFunc ℂ)).integers :=
    TauCeti.Polynomial.monicOfCoeff fun i ↦
      ⟨RiemannSurface.MeromorphicFunction.ratFuncEquiv.symm (A i), hcoeff_mem i⟩
  have heval_zero : (TauCeti.Polynomial.monicOfCoeff A).eval₂
      (RiemannSurface.MeromorphicFunction.comapₐ (jGamma1Upper0 L ℓ)
        (jGamma1Upper0 L ℓ).holomorphic (jGamma1Upper0 L ℓ).nonconstant).toRingHom f = 0 := by
    refine RiemannSurface.MeromorphicFunction.eq_of_forall_apply_eq
      (p := fun x ↦ ∀ x' ∈ (jGamma1Upper0 L ℓ) ⁻¹' {jGamma1Upper0 L ℓ x}, f x' ≠ (∞ : OnePoint ℂ))
      (fun x₀ ↦ ?_) fun x hx ↦ ?_
    · have hB : ((jGamma1Upper0 L ℓ) ⁻¹'
          ((jGamma1Upper0 L ℓ) '' {x | f x = (∞ : OnePoint ℂ)})).Finite :=
        (f.finite_setOf_eq_infty.image (jGamma1Upper0 L ℓ)).preimage' fun w _ ↦
          (jGamma1Upper0 L ℓ).finite_fiber w
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.1 hB.compl_mem_codiscrete x₀]
        with x hx x' hx' hfx' using hx ⟨x', hfx', hx'⟩
    · have hcoeff (i : ℕ) (hi : i ∈ Finset.range (d + 1)) :
          (RiemannSurface.MeromorphicFunction.comapₐ (jGamma1Upper0 L ℓ)
            (jGamma1Upper0 L ℓ).holomorphic (jGamma1Upper0 L ℓ).nonconstant).toRingHom
              ((TauCeti.Polynomial.monicOfCoeff A).coeff i) x =
            ↑((Q (jGamma1Upper0 L ℓ x)).coeff i) := by
        have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          RiemannSurface.MeromorphicFunction.comapₐ_apply,
          RiemannSurface.MeromorphicFunction.comap_apply]
        rcases hi'.lt_or_eq with hin | rfl
        · rw [← Fin.val_mk hin, TauCeti.Polynomial.coeff_monicOfCoeff A ⟨i, hin⟩]
          exact RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
            (by rw [hQ i hi']
                exact continuousAt_const.mul (continuousAt_esymm_X1Upper0 L ℓ f hx _))
        · rw [TauCeti.Polynomial.coeff_monicOfCoeff_self,
            RiemannSurface.MeromorphicFunction.coe_one,
            congrFun (hQ d le_rfl) (jGamma1Upper0 L ℓ x),
            Nat.sub_self, pow_zero, Multiset.esymm_zero, one_mul]
      rw [_root_.Polynomial.eval₂_eq_sum_range, TauCeti.Polynomial.natDegree_monicOfCoeff,
        RiemannSurface.MeromorphicFunction.coe_zero,
        RiemannSurface.MeromorphicFunction.sum_apply_of_eq_coe fun i hi ↦
          RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe (hcoeff i hi)
            (RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe
              (RiemannSurface.MeromorphicFunction.coe_finitePart (hx x rfl)).symm i),
        ← _root_.Polynomial.eval_eq_sum_range' (by
          simp only [Q]
          rw [_root_.Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]; omega),
        _root_.Polynomial.eval_multiset_prod, Multiset.map_map]
      refine congrArg _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨f.finitePart x, ?_, by simp⟩))
      exact Multiset.mem_map_of_mem _ ((RiemannSurface.mem_fiberMultiset
        ((jGamma1Upper0 L ℓ).finite_fiber (jGamma1Upper0 L ℓ x))).2
        ⟨rfl, RiemannSurface.localMultiplicity_pos (jGamma1Upper0 L ℓ) x⟩)
  have hq_eval : _root_.Polynomial.eval₂ (algebraMap (P.restrict ℂ (RatFunc ℂ)).integers
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))) f q = 0 := by
    have hcomp : algebraMap (P.restrict ℂ (RatFunc ℂ)).integers
        (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) =
        ((RiemannSurface.MeromorphicFunction.comapₐ (jGamma1Upper0 L ℓ)
          (jGamma1Upper0 L ℓ).holomorphic (jGamma1Upper0 L ℓ).nonconstant).toRingHom.comp
          RiemannSurface.MeromorphicFunction.ratFuncEquiv.toRingHom).comp
          (algebraMap (P.restrict ℂ (RatFunc ℂ)).integers (RatFunc ℂ)) :=
      RingHom.ext fun z ↦ by
        rw [IsScalarTower.algebraMap_apply (P.restrict ℂ (RatFunc ℂ)).integers (RatFunc ℂ)
          (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) z]
        rfl
    rw [hcomp, ← _root_.Polynomial.eval₂_map, ← _root_.Polynomial.eval₂_map]
    have hm : (q.map (algebraMap (P.restrict ℂ (RatFunc ℂ)).integers (RatFunc ℂ))).map
        RiemannSurface.MeromorphicFunction.ratFuncEquiv.toRingHom =
        TauCeti.Polynomial.monicOfCoeff A := by
      dsimp only [q]; rw [TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.map_monicOfCoeff]
      simp
    rw [hm, heval_zero]
  have hf_mem := TauCeti.Place.mem_integers_of_isIntegral P
    (R := ↥(P.restrict ℂ (RatFunc ℂ)).integers)
    (fun r ↦ (TauCeti.Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) P (r : RatFunc ℂ)).mp r.2)
    ⟨q, TauCeti.Polynomial.monic_monicOfCoeff _, hq_eval⟩
  rw [TauCeti.Place.mem_integers_iff_ord_nonneg, hfP] at hf_mem; omega

private lemma fiber_ramificationIdx_eq_and_injOn_X1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L]
    [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (y : OnePoint ℂ) :
    let _ := ratFuncAlgX1Upper0 L ℓ
    let _ := ratFuncTowerX1Upper0 L ℓ
    (((jGamma1Upper0 L ℓ).finite_fiber y).toFinset : Set (X1Upper0 L ℓ)).InjOn
        (placeOfPointX1Upper0 hL hcop) ∧
      ∀ x ∈ (jGamma1Upper0 L ℓ) ⁻¹' {y},
        TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1Upper0 hL hcop x) =
          RiemannSurface.localMultiplicity (jGamma1Upper0 L ℓ) x := by
  let _ := ratFuncAlgX1Upper0 L ℓ
  let _ := ratFuncTowerX1Upper0 L ℓ
  let _decX : DecidableEq (X1Upper0 L ℓ) := Classical.typeDecidableEq _
  let _decP : DecidableEq (TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))) :=
    Classical.typeDecidableEq _
  have _fd := finiteDimensional_ratFunc_meromorphicFunction_X1Upper0 hL hcop
  have hrel (P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))) :
      TauCeti.Place.relativeDegree ℂ (RatFunc ℂ) P = 1 := by
    have h1 := (P.restrict ℂ (RatFunc ℂ)).degree_eq_one_of_isAlgClosed_of_isFunctionField
      (IsFunctionField.ratFunc ℂ)
    let e := (TauCeti.Place.residueFieldEquivOfDegreeEqOne
      (P.restrict ℂ (RatFunc ℂ)) h1).toRingEquiv
    have : IsAlgClosed (P.restrict ℂ (RatFunc ℂ)).ResidueField := IsAlgClosed.of_ringEquiv ℂ _ e
    have : CharZero (P.restrict ℂ (RatFunc ℂ)).ResidueField := RingHom.charZero e.symm.toRingHom
    exact TauCeti.Place.relativeDegree_eq_one_of_isSepClosed ℂ (RatFunc ℂ) P
  let fib := ((jGamma1Upper0 L ℓ).finite_fiber y).toFinset
  let s := fib.image (placeOfPointX1Upper0 hL hcop)
  have hs (P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))) :
      P ∈ s ↔ P.restrict ℂ (RatFunc ℂ) = PaperLib.ModularCurve.spherePlace y := by
    refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
      rw [placeOfPointX1Upper0_restrict_eq hL hcop,
        ((jGamma1Upper0 L ℓ).finite_fiber y).mem_toFinset.mp hx]
    · obtain ⟨x, hx, hxp⟩ := exists_placeOfPointX1Upper0_eq_of_restrict_eq hL hcop y hP
      exact hxp ▸ Finset.mem_image_of_mem _
        (((jGamma1Upper0 L ℓ).finite_fiber y).mem_toFinset.mpr hx)
  have hdeg_eq : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P =
      ∑ x ∈ fib, RiemannSurface.localMultiplicity (jGamma1Upper0 L ℓ) x := by
    have h := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      ℂ (RatFunc ℂ) (PaperLib.ModularCurve.spherePlace y) hs
    simp_rw [hrel, mul_one] at h
    rw [h, finrank_ratFunc_meromorphicFunction_X1Upper0 hL hcop,
      RiemannSurface.degree_eq_fiber_sum (jGamma1Upper0 L ℓ) y]
  have hsum_le1 : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P ≤
      ∑ x ∈ fib, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1Upper0 hL hcop x) :=
    Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
  have hsum_le2 : ∑ x ∈ fib,
        TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1Upper0 hL hcop x) ≤
      ∑ x ∈ fib, RiemannSurface.localMultiplicity (jGamma1Upper0 L ℓ) x :=
    Finset.sum_le_sum fun x _ ↦ ramificationIdx_placeOfPointX1Upper0_le hL hcop x
  have hsum_eq2 : ∑ x ∈ fib,
        TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1Upper0 hL hcop x) =
      ∑ x ∈ fib, RiemannSurface.localMultiplicity (jGamma1Upper0 L ℓ) x := by omega
  refine ⟨fun x₁ hx₁ x₂ hx₂ hpeq ↦ ?_, fun x hx ↦
    (Finset.sum_eq_sum_iff_of_le fun x' _ ↦
      ramificationIdx_placeOfPointX1Upper0_le hL hcop x').mp hsum_eq2 x
        (((jGamma1Upper0 L ℓ).finite_fiber y).mem_toFinset.mpr hx)⟩
  by_contra hne
  have himg : s = (fib.erase x₁).image (placeOfPointX1Upper0 hL hcop) := by
    ext Q; simp only [s, Finset.mem_image, Finset.mem_erase]
    refine ⟨fun hQ ↦ ?_, fun hQ ↦ ?_⟩
    · rcases hQ with ⟨x, hx, hQx⟩
      by_cases hx1 : x = x₁
      · exact ⟨x₂, ⟨Ne.symm hne, hx₂⟩, hQx ▸ hx1 ▸ hpeq.symm⟩
      · exact ⟨x, ⟨hx1, hx⟩, hQx⟩
    · rcases hQ with ⟨x, ⟨-, hx⟩, hQx⟩; exact ⟨x, hx, hQx⟩
  have hle_er : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P ≤
      ∑ x ∈ fib.erase x₁,
        TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1Upper0 hL hcop x) := by
    rw [himg]; exact Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
  have hpos1 := TauCeti.Place.ramificationIdx_pos (RatFunc ℂ) (placeOfPointX1Upper0 hL hcop x₁)
  have hadd := Finset.add_sum_erase fib
    (fun x ↦ TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1Upper0 hL hcop x)) hx₁
  omega

/-- Canonical bijection $X_1(L; \ell) \simeq \mathrm{Place}(\mathcal{M}(X_1(L; \ell)) / \mathbb{C})$
for $L \ge 5$ and $\gcd(\ell, L) = 1$. -/
def placeEquivX1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    X1Upper0 L ℓ ≃ TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) := by
  let _ := ratFuncAlgX1Upper0 L ℓ
  let _ := ratFuncTowerX1Upper0 L ℓ
  let _ := ratFuncIntegralX1Upper0 L ℓ
  refine Equiv.ofBijective (placeOfPointX1Upper0 hL hcop) ⟨fun x₁ x₂ h ↦ ?_, fun P ↦ ?_⟩
  · have hr := congrArg (fun Q : TauCeti.Place ℂ
        (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) ↦ Q.restrict ℂ (RatFunc ℂ)) h
    rw [placeOfPointX1Upper0_restrict_eq hL hcop x₁,
      placeOfPointX1Upper0_restrict_eq hL hcop x₂] at hr
    exact (fiber_ramificationIdx_eq_and_injOn_X1Upper0 hL hcop (jGamma1Upper0 L ℓ x₁)).1
      (((jGamma1Upper0 L ℓ).finite_fiber _).mem_toFinset.mpr rfl)
      (((jGamma1Upper0 L ℓ).finite_fiber _).mem_toFinset.mpr
        (PaperLib.ModularCurve.spherePlace_injective hr).symm) h
  · obtain ⟨y, hy⟩ := PaperLib.ModularCurve.spherePlace_surjective (P.restrict ℂ (RatFunc ℂ))
    obtain ⟨x, -, hx⟩ := exists_placeOfPointX1Upper0_eq_of_restrict_eq hL hcop y hy.symm
    exact ⟨x, hx⟩

@[simp]
theorem placeEquivX1Upper0_apply {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (x : X1Upper0 L ℓ) :
    placeEquivX1Upper0 hL hcop x = placeOfPointX1Upper0 hL hcop x := by
  unfold placeEquivX1Upper0; rfl

/-- Analytic vanishing orders on $X_1(L; \ell)$ agree with algebraic place orders. -/
theorem order_eq_ord_placeEquivX1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (x : X1Upper0 L ℓ)
    {f : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)} (hf : f ≠ 0) :
    RiemannSurface.MeromorphicFunction.order x f =
      ((placeEquivX1Upper0 hL hcop x).ord f : WithTop ℤ) := by
  let _ := ratFuncAlgX1Upper0 L ℓ
  let _ := ratFuncTowerX1Upper0 L ℓ
  let _ := ratFuncIntegralX1Upper0 L ℓ
  let P := placeEquivX1Upper0 hL hcop x
  have hPeq : P = placeOfPointX1Upper0 hL hcop x := placeEquivX1Upper0_apply hL hcop x
  obtain ⟨t, ht⟩ := TauCeti.Place.exists_isUniformizer P
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := fun hz ↦ by rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  obtain ⟨k, _, hk2⟩ := order_uniformizer_eq_nat_X1Upper0 hL hcop x hPeq ht
  have hk_eq_one : k = 1 := by
    have heq := order_algebraMap_unif_mul_X1Upper0 hL hcop x hPeq ht hk2
    let u := (TauCeti.Place.exists_isUniformizer
      (PaperLib.ModularCurve.spherePlace (jGamma1Upper0 L ℓ x))).choose
    have hu1 : (PaperLib.ModularCurve.spherePlace (jGamma1Upper0 L ℓ x)).ord u = 1 :=
      (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp
        (TauCeti.Place.exists_isUniformizer
          (PaperLib.ModularCurve.spherePlace (jGamma1Upper0 L ℓ x))).choose_spec
    change (P.ord (algebraMap (RatFunc ℂ) _ u) : ℤ) * (k : ℤ) = _ at heq
    rw [TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P u, hPeq,
      placeOfPointX1Upper0_restrict_eq hL hcop x, hu1, mul_one,
      (fiber_ramificationIdx_eq_and_injOn_X1Upper0 hL hcop (jGamma1Upper0 L ℓ x)).2 x rfl] at heq
    have hmul_pos : 0 < (RiemannSurface.localMultiplicity (jGamma1Upper0 L ℓ) x : ℤ) :=
      Int.natCast_pos.mpr (RiemannSurface.localMultiplicity_pos (jGamma1Upper0 L ℓ) x)
    nlinarith
  obtain ⟨v, hv⟩ := TauCeti.Place.exists_eq_zpow_mul_unit P ht hf
  have hv_ne : (v : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) ≠ 0 :=
    fun h ↦ Units.ne_zero v (Subtype.ext h)
  have hv0 := order_unit_eq_zero_gen x P
    (fun g ↦ hPeq ▸ integers_placeOfPointX1Upper0 hL hcop x g) v
  have hmul := order_eq_of_unit_mul_unif_gen x ht0 hv_ne hv0 (P.ord f)
  conv_lhs => rw [hv]
  rw [hmul, hk2, hk_eq_one, Nat.cast_one, mul_one]

end PlacesX1Upper0

/-! ### Section 2: Pullback / Pushforward and Span Comparison on `Pic⁰` -/

section SpanComparison

/-- The canonical $\mathbb{C}$-algebra isomorphism from the domain of a field embedding
$\iota : F \to_{\mathbb{C}} E$ onto its `IntermediateField` image `ι.fieldRange`. -/
noncomputable def fieldRangeEquiv {F E : Type*} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E]
    (ι : F →ₐ[ℂ] E) : F ≃ₐ[ℂ] ι.fieldRange :=
  AlgEquiv.ofInjectiveField ι

/-- Along any finite holomorphic map $\beta : X_1(L; \ell) \to X_1(L)$, restricting
`placeEquivX1Upper0 x` to the pullback subfield equals transporting `placeEquivX1 (β x)`. -/
theorem placeEquivX1Upper0_restrict_comapₐ {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L)
    (β : RiemannSurface.FiniteHolomorphicMap (X1Upper0 L ℓ) (X1 L))
    [FiniteDimensional (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic
      β.nonconstant).fieldRange (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))]
    (x : X1Upper0 L ℓ) :
    let ι := RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant
    (placeEquivX1Upper0 hL hcop x).restrict ℂ ι.fieldRange =
      (placeEquivX1 hL (β x)).map (fieldRangeEquiv ι) := by
  intro ι
  let e := fieldRangeEquiv ι
  apply TauCeti.Place.integers_injective
  ext ⟨g, hg⟩
  obtain ⟨f, rfl⟩ := hg
  have hsymm : e.symm ⟨ι f, ⟨f, rfl⟩⟩ = f := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]; rfl
  rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_map_iff]
  change ι f ∈ (placeEquivX1Upper0 hL hcop x).integers ↔
    e.symm ⟨ι f, ⟨f, rfl⟩⟩ ∈ (placeEquivX1 hL (β x)).integers
  rw [hsymm, placeEquivX1Upper0_apply, placeEquivX1_apply, integers_placeOfPointX1Upper0,
    integers_placeOfPointX1, RiemannSurface.MeromorphicFunction.comapₐ_apply,
    RiemannSurface.MeromorphicFunction.comap_apply]

/-- The algebraic ramification index of `placeEquivX1Upper0 x` over `(comapₐ β).fieldRange` equals
the analytic local multiplicity `RiemannSurface.localMultiplicity β x`. -/
theorem ramificationIdx_placeEquivX1Upper0_comapₐ {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L)
    (β : RiemannSurface.FiniteHolomorphicMap (X1Upper0 L ℓ) (X1 L))
    [FiniteDimensional (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic
      β.nonconstant).fieldRange (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))]
    (x : X1Upper0 L ℓ) :
    let ι := RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant
    TauCeti.Place.ramificationIdx ι.fieldRange (placeEquivX1Upper0 hL hcop x) =
      RiemannSurface.localMultiplicity β x := by
  intro ι
  let e := fieldRangeEquiv ι
  let P := placeEquivX1 hL (β x)
  let Q := placeEquivX1Upper0 hL hcop x
  obtain ⟨t, ht⟩ := TauCeti.Place.exists_isUniformizer P
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := fun hz ↦ by rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  have hιt0 : ι t ≠ 0 := (map_ne_zero ι).mpr ht0
  have halg : Q.ord (ι t) = (TauCeti.Place.ramificationIdx ι.fieldRange Q : ℤ) := by
    have h1 := TauCeti.Place.ord_algebraMap_restrict ℂ ι.fieldRange Q (e t)
    change Q.ord (ι t) = _ at h1
    rw [h1, placeEquivX1Upper0_restrict_comapₐ hL hcop β x, TauCeti.Place.ord_map_apply, ht1,
      mul_one]
  have han : ((Q.ord (ι t) : ℤ) : WithTop ℤ) =
      ((RiemannSurface.localMultiplicity β x : ℤ) : WithTop ℤ) := by
    rw [← order_eq_ord_placeEquivX1Upper0 hL hcop x hιt0,
      RiemannSurface.MeromorphicFunction.comapₐ_apply,
      RiemannSurface.MeromorphicFunction.order_apply,
      RiemannSurface.MeromorphicFunction.meromorphicOrderAt_finitePart_comap,
      ← RiemannSurface.MeromorphicFunction.order_apply,
      order_eq_ord_placeEquivX1 hL (β x) ht0, ht1, WithTop.coe_one, one_mul]
    push_cast; rfl
  exact_mod_cast (halg.symm.trans (WithTop.coe_inj.mp han))

/-- Over $\mathbb{C}$, the relative residue degree of `placeEquivX1Upper0 x` over
`(comapₐ β).fieldRange` is $1$. -/
theorem relativeDegree_placeEquivX1Upper0_comapₐ {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L)
    (β : RiemannSurface.FiniteHolomorphicMap (X1Upper0 L ℓ) (X1 L))
    [FiniteDimensional (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic
      β.nonconstant).fieldRange (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))]
    (x : X1Upper0 L ℓ) :
    let ι := RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant
    TauCeti.Place.relativeDegree ℂ ι.fieldRange (placeEquivX1Upper0 hL hcop x) = 1 := by
  intro ι
  let hK : IsFunctionField ℂ ι.fieldRange := (isFunctionField_X1Upper0 hL hcop).of_isAlgebraic_top
  let Q := placeEquivX1Upper0 hL hcop x
  have h1 := (Q.restrict ℂ ι.fieldRange).degree_eq_one_of_isAlgClosed_of_isFunctionField hK
  let e := (TauCeti.Place.residueFieldEquivOfDegreeEqOne (Q.restrict ℂ ι.fieldRange) h1).toRingEquiv
  have : IsAlgClosed (Q.restrict ℂ ι.fieldRange).ResidueField := IsAlgClosed.of_ringEquiv ℂ _ e
  have : CharZero (Q.restrict ℂ ι.fieldRange).ResidueField := RingHom.charZero e.symm.toRingHom
  exact TauCeti.Place.relativeDegree_eq_one_of_isSepClosed ℂ ι.fieldRange Q

/-- Algebraic `Divisor.conorm` along `comapₐ β` coincides with `RiemannSurface.divisorPullback β`
under the place equivalences `placeEquivX1` and `placeEquivX1Upper0`. -/
theorem conorm_comapₐ_eq_divisorPullback {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L)
    (β : RiemannSurface.FiniteHolomorphicMap (X1Upper0 L ℓ) (X1 L))
    [FiniteDimensional (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic
      β.nonconstant).fieldRange (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))]
    (D : WeilDivisor (X1 L)) :
    let ι := RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant
    Divisor.conorm ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))
        (Finsupp.domCongr (Place.mapEquiv (fieldRangeEquiv ι))
          (Finsupp.domCongr (placeEquivX1 hL) D)) =
      Finsupp.domCongr (placeEquivX1Upper0 hL hcop) (RiemannSurface.divisorPullback β D) := by
  intro ι
  let _e := fieldRangeEquiv ι
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨x, rfl⟩ := (placeEquivX1Upper0 hL hcop).surjective Q
  rw [Divisor.coeff_conorm, ramificationIdx_placeEquivX1Upper0_comapₐ hL hcop β x,
    placeEquivX1Upper0_restrict_comapₐ hL hcop β x, ← Place.mapEquiv_apply (fieldRangeEquiv ι)]
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]
  exact (RiemannSurface.coeff_divisorPullback β D x).symm

/-- Algebraic `Divisor.norm` along `comapₐ β` coincides with `WeilDivisor.pushforward β` under
the place equivalences `placeEquivX1Upper0` and `placeEquivX1`. -/
theorem norm_comapₐ_eq_pushforward {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L)
    (β : RiemannSurface.FiniteHolomorphicMap (X1Upper0 L ℓ) (X1 L))
    [FiniteDimensional (RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic
      β.nonconstant).fieldRange (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))]
    (E : WeilDivisor (X1Upper0 L ℓ)) :
    let ι := RiemannSurface.MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant
    Finsupp.domCongr (Place.mapEquiv (fieldRangeEquiv ι)).symm
        (Divisor.norm ι.fieldRange (Finsupp.domCongr (placeEquivX1Upper0 hL hcop) E)) =
      Finsupp.domCongr (placeEquivX1 hL) (WeilDivisor.pushforward β E) := by
  intro ι
  let e := fieldRangeEquiv ι
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E₁ E₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single x n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [WeilDivisor.domCongr_ofPoint, Divisor.norm_ofPoint,
      relativeDegree_placeEquivX1Upper0_comapₐ hL hcop β x, Nat.cast_one, one_zsmul,
      placeEquivX1Upper0_restrict_comapₐ hL hcop β x, ← Place.mapEquiv_apply e,
      WeilDivisor.domCongr_ofPoint, Equiv.symm_apply_apply, WeilDivisor.pushforward_ofPoint,
      WeilDivisor.domCongr_ofPoint]

private theorem spanPicZeroEnd_divisorClass {F E : Type*} [Field F] [Field E]
    [Algebra ℂ F] [Algebra ℂ E] (hF : IsFunctionField ℂ F) (hE : IsFunctionField ℂ E)
    (ι₁ ι₂ : F →ₐ[ℂ] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (D : Divisor ℂ F) (hD : Divisor.degree D = 0) :
    (spanPicZeroEnd hF hE ι₁ ι₂
        ⟨(Place.orderSystem hF).divisorClass D, by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
        (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass
        (Finsupp.domCongr (Place.mapEquiv (fieldRangeEquiv ι₂)).symm
          (Divisor.norm ι₂.fieldRange
            (Divisor.conorm ℂ E (Finsupp.domCongr (Place.mapEquiv (fieldRangeEquiv ι₁)) D)))) := by
  let e₁ := fieldRangeEquiv ι₁
  let e₂ := fieldRangeEquiv ι₂
  let hF₁ : IsFunctionField ℂ ι₁.fieldRange := hE.of_isAlgebraic_top
  let hF₂ : IsFunctionField ℂ ι₂.fieldRange := hE.of_isAlgebraic_top
  rw [CastelnuovoCorrespondence.spanPicZeroEnd_apply]
  have hD1 : Divisor.degree (Finsupp.domCongr (Place.mapEquiv e₁) D) = 0 := by
    rw [Place.mapEquiv_eq_equivOfRingEquiv, Divisor.degree_domCongr_equivOfRingEquiv, hD]
  have hstep1 : degreeZeroClassGroupEquivOfAlgEquiv hF hF₁ e₁
      ⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ =
      ⟨(Place.orderSystem hF₁).divisorClass (Finsupp.domCongr (Place.mapEquiv e₁) D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD1⟩ :=
    Subtype.ext (by
      refine (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply (RingEquiv.refl ℂ)
        e₁.toRingEquiv (fun z ↦ e₁.commutes z) hF hF₁ _).trans ?_
      refine (Divisor.classGroupEquivOfRingEquiv_divisorClass (RingEquiv.refl ℂ)
        e₁.toRingEquiv (fun z ↦ e₁.commutes z) hF hF₁ D).trans ?_
      rw [← Place.mapEquiv_eq_equivOfRingEquiv e₁])
  have hD2 : Divisor.degree (Divisor.conorm ℂ E (Finsupp.domCongr (Place.mapEquiv e₁) D)) = 0 := by
    rw [Divisor.degree_conorm_of_finrank_eq_one ℂ _ hF₁ (Module.finrank_self ℂ), hD1, mul_zero]
  have hstep2 : PaperLib.FunctionField.conormDegreeZeroClassGroup hF₁ hE
      ⟨(Place.orderSystem hF₁).divisorClass (Finsupp.domCongr (Place.mapEquiv e₁) D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD1⟩ =
      ⟨(Place.orderSystem hE).divisorClass
        (Divisor.conorm ℂ E (Finsupp.domCongr (Place.mapEquiv e₁) D)), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD2⟩ :=
    Subtype.ext (by
      rw [PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
        Divisor.conormClassGroup_divisorClass])
  have hD3 : Divisor.degree (Divisor.norm ι₂.fieldRange
      (Divisor.conorm ℂ E (Finsupp.domCongr (Place.mapEquiv e₁) D))) = 0 := by
    rw [Divisor.degree_norm, hD2]
  have hstep3 : Divisor.normDegreeZeroClassGroup ι₂.fieldRange hF₂ hE
      ⟨(Place.orderSystem hE).divisorClass
        (Divisor.conorm ℂ E (Finsupp.domCongr (Place.mapEquiv e₁) D)), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD2⟩ =
      ⟨(Place.orderSystem hF₂).divisorClass (Divisor.norm ι₂.fieldRange
        (Divisor.conorm ℂ E (Finsupp.domCongr (Place.mapEquiv e₁) D))), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD3⟩ :=
    Subtype.ext (by
      rw [Divisor.coe_normDegreeZeroClassGroup_apply, Divisor.normClassGroup_divisorClass])
  change ((degreeZeroClassGroupEquivOfAlgEquiv hF hF₂ e₂).symm
      (Divisor.normDegreeZeroClassGroup ι₂.fieldRange hF₂ hE
        (PaperLib.FunctionField.conormDegreeZeroClassGroup hF₁ hE
          (degreeZeroClassGroupEquivOfAlgEquiv hF hF₁ e₁ _))) :
      (Place.orderSystem hF).ClassGroup) = _
  rw [hstep1, hstep2, hstep3]
  refine (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_symm_apply (RingEquiv.refl ℂ)
    e₂.toRingEquiv (fun z ↦ e₂.commutes z) hF hF₂ _).trans ?_
  refine (Divisor.classGroupEquivOfRingEquiv_symm_divisorClass (RingEquiv.refl ℂ)
    e₂.toRingEquiv (fun z ↦ e₂.commutes z) hF hF₂ _).trans ?_
  rw [← Place.mapEquiv_eq_equivOfRingEquiv e₂]

private theorem lift_torsion_eq {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : IsFunctionField K F) (n : ℕ)
    (φ : AddMonoid.End (Divisor.degreeClass hF).ker)
    (ψ : _root_.AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ) →
      _root_.AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ))
    (c : _root_.AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ))
    (h : ∀ (D : Divisor K F) (hD : Divisor.degree D = 0),
      (Place.orderSystem hF).divisorClass D = c.1.1 →
      (φ ⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
        (Place.orderSystem hF).ClassGroup) = (ψ c).1.1) :
    restrictPicZeroEndToTorsion hF n φ c = ψ c := by
  refine Subtype.ext (Subtype.ext ?_)
  refine (congrArg Subtype.val (coe_restrictPicZeroEndToTorsion_apply hF n φ c)).trans ?_
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.1.1
  have hDdeg : Divisor.degree D = 0 := by
    have h0 := AddMonoidHom.mem_ker.mp c.1.2
    rwa [← hD, Divisor.degreeClass_divisorClass] at h0
  have hc1 : c.1 = ⟨(Place.orderSystem hF).divisorClass D, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hDdeg⟩ :=
    Subtype.ext hD.symm
  exact (congrArg (fun x ↦ (φ x : (Place.orderSystem hF).ClassGroup)) hc1).trans (h D hDdeg hD)

/-- **Analytic Hecke span identification**: on $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$, the
algebraic correspondence span `spanPicZeroEnd` attached to `(heckeComap₂ hcop, heckeComap₁ L ℓ)`
coincides with `ModularCurveHecke.analyticHeckeTPicZero hL hℓ hℓL`. -/
theorem restrictPicZeroEndToTorsion_spanPicZeroEnd_heckeComap_eq
    {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] {n : ℕ}
    (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L)
    [hfd₂ : FiniteDimensional
      (heckeComap₂ (L := L) (ℓ := ℓ) (hℓ.coprime_iff_not_dvd.mpr hℓL)).fieldRange
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))]
    [hfd₁ : FiniteDimensional (heckeComap₁ L ℓ).fieldRange
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))]
    (c : _root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) :
    restrictPicZeroEndToTorsion (isFunctionField_X1 hL) n
        (spanPicZeroEnd (isFunctionField_X1 hL)
          (isFunctionField_X1Upper0 hL (hℓ.coprime_iff_not_dvd.mpr hℓL))
          (heckeComap₂ (hℓ.coprime_iff_not_dvd.mpr hℓL)) (heckeComap₁ L ℓ)) c =
      analyticHeckeTPicZero hL hℓ hℓL c := by
  have hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hℓL
  let _ : FiniteDimensional (RiemannSurface.MeromorphicFunction.comapₐ (heckeProj₂ hcop)
      (heckeProj₂ hcop).holomorphic (heckeProj₂ hcop).nonconstant).fieldRange
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) := hfd₂
  let _ : FiniteDimensional (RiemannSurface.MeromorphicFunction.comapₐ (heckeProj₁ L ℓ)
      (heckeProj₁ L ℓ).holomorphic (heckeProj₁ L ℓ).nonconstant).fieldRange
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) := hfd₁
  refine lift_torsion_eq (isFunctionField_X1 hL) n _ (analyticHeckeTPicZero hL hℓ hℓL) c
    fun D hD hcls ↦ ?_
  rw [← analyticHeckeTPicZero_divisorClass hL hℓ hℓL c hcls]
  change (spanPicZeroEnd (isFunctionField_X1 hL) (isFunctionField_X1Upper0 hL hcop)
      (RiemannSurface.MeromorphicFunction.comapₐ (heckeProj₂ hcop)
        (heckeProj₂ hcop).holomorphic (heckeProj₂ hcop).nonconstant)
      (RiemannSurface.MeromorphicFunction.comapₐ (heckeProj₁ L ℓ)
        (heckeProj₁ L ℓ).holomorphic (heckeProj₁ L ℓ).nonconstant)
      ⟨(Place.orderSystem (isFunctionField_X1 hL)).divisorClass D, _⟩ :
      (Place.orderSystem (isFunctionField_X1 hL)).ClassGroup) = _
  rw [spanPicZeroEnd_divisorClass (isFunctionField_X1 hL) (isFunctionField_X1Upper0 hL hcop)
    _ _ D hD]
  congr 1
  set E₀ : WeilDivisor (X1 L) := (Finsupp.domCongr (placeEquivX1 hL)).symm D
  have hDE₀ : D = Finsupp.domCongr (placeEquivX1 hL) E₀ := (AddEquiv.apply_symm_apply _ D).symm
  conv_lhs => rw [hDE₀]
  rw [conorm_comapₐ_eq_divisorPullback hL hcop (heckeProj₂ hcop) E₀,
    norm_comapₐ_eq_pushforward hL hcop (heckeProj₁ L ℓ)]
  rfl

private theorem spanPicZeroEnd_aut_divisorClass {F : Type*} [Field F] [Algebra ℂ F]
    (hF : IsFunctionField ℂ F) (σ : F ≃ₐ[ℂ] F)
    [FiniteDimensional σ.toAlgHom.fieldRange F] [FiniteDimensional (AlgHom.id ℂ F).fieldRange F]
    (D : Divisor ℂ F) (hD : Divisor.degree D = 0) :
    (spanPicZeroEnd hF hF σ.toAlgHom (AlgHom.id ℂ F)
        ⟨(Place.orderSystem hF).divisorClass D, by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
        (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass (σ • D) := by
  rw [CorrSpanFunctoriality.spanPicZeroEnd_eq_comp, CorrSpanFunctoriality.algHomNormPicZero_id,
    CorrSpanFunctoriality.algHomConormPicZero_algEquiv, AddMonoidHom.id_comp]
  change (degreeZeroClassGroupEquivOfAlgEquiv hF hF σ
    ⟨(Place.orderSystem hF).divisorClass D, _⟩ : (Place.orderSystem hF).ClassGroup) = _
  refine (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply (RingEquiv.refl ℂ)
    σ.toRingEquiv (fun z ↦ σ.commutes z) hF hF _).trans ?_
  refine (Divisor.classGroupEquivOfRingEquiv_divisorClass (RingEquiv.refl ℂ)
    σ.toRingEquiv (fun z ↦ σ.commutes z) hF hF D).trans ?_
  rw [← Place.mapEquiv_eq_equivOfRingEquiv σ]
  congr 1
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [WeilDivisor.coeff_smul]
  change (Finsupp.equivMapDomain (Place.mapEquiv σ) D) Q = D (σ⁻¹ • Q)
  rw [Finsupp.equivMapDomain_apply]
  congr 1
  rw [Equiv.symm_apply_eq, Place.mapEquiv_apply]
  apply Place.ext; apply Valuation.ext; intro y
  rw [Place.valuation_map, Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm,
    AlgEquiv.apply_symm_apply]

/-- **Analytic diamond span identification**: on $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$,
`spanPicZeroEnd` attached to `(analyticDiamondAut hL u, id)` coincides with
`ModularCurveHecke.analyticDiamondPicZero hL u`. -/
theorem restrictPicZeroEndToTorsion_spanPicZeroEnd_analyticDiamondAut_eq
    {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (u : (ZMod L)ˣ)
    (c : _root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) :
    let _ := finiteDimensional_algEquiv_fieldRange (analyticDiamondAut hL u)
    let _ := finiteDimensional_id_fieldRange ℂ (RiemannSurface.MeromorphicFunction (X1 L))
    restrictPicZeroEndToTorsion (isFunctionField_X1 hL) n
        (spanPicZeroEnd (isFunctionField_X1 hL) (isFunctionField_X1 hL)
          (analyticDiamondAut hL u).toAlgHom (AlgHom.id ℂ _)) c =
      analyticDiamondPicZero hL u c := by
  intro _ _
  refine lift_torsion_eq (isFunctionField_X1 hL) n _ (analyticDiamondPicZero hL u) c
    fun D hD hcls ↦ ?_
  exact (spanPicZeroEnd_aut_divisorClass (isFunctionField_X1 hL)
    (analyticDiamondAut hL u) D hD).trans
    ((Divisor.smul_divisorClass (hF := isFunctionField_X1 hL)
      (analyticDiamondAut hL u) D).symm.trans
      ((congrArg (analyticDiamondAut hL u • ·) hcls).trans
        (analyticDiamondPicZero_coe_coe hL u c).symm))

/-- `ModularSymbolFreeness.kerDiamond` coincides with `ModularCurveHecke.cuspidalDiamondSymbol`. -/
theorem kerDiamond_eq_cuspidalDiamondSymbol {L : ℕ} [NeZero L] (u : (ZMod L)ˣ) :
    kerDiamond L u = cuspidalDiamondSymbol u := by
  ext x
  exact coe_kerDiamond_apply L u x

/-- `ModularSymbolFreeness.kerHeckeT` coincides with `ModularCurveHecke.cuspidalHeckeT`. -/
theorem kerHeckeT_eq_cuspidalHeckeT {L ℓ : ℕ} [NeZero L] [NeZero ℓ]
    (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L) :
    kerHeckeT L ℓ = cuspidalHeckeT hℓ hℓL := by
  ext x
  exact coe_kerHeckeT_apply L ℓ x

/-- `ModularSymbolFreeness.cuspidalDiamondDual` agrees with precomposition by
`ModularCurveHecke.cuspidalDiamondSymbol`. -/
theorem cuspidalDiamondDual_eq {L n : ℕ} [NeZero L] (u : (ZMod L)ˣ)
    (φ : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) :
    cuspidalDiamondDual L n u φ = φ.comp (cuspidalDiamondSymbol u).toAddMonoidHom := by
  ext x
  rw [cuspidalDiamondDual_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    kerDiamond_eq_cuspidalDiamondSymbol]

/-- `ModularSymbolFreeness.cuspidalHeckeTDual` agrees with precomposition by
`ModularCurveHecke.cuspidalHeckeT`. -/
theorem cuspidalHeckeTDual_eq {L ℓ n : ℕ} [NeZero L] [NeZero ℓ]
    (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L)
    (φ : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) :
    cuspidalHeckeTDual L ℓ n φ = φ.comp (cuspidalHeckeT hℓ hℓL).toAddMonoidHom := by
  ext x
  rw [cuspidalHeckeTDual_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    kerHeckeT_eq_cuspidalHeckeT hℓ hℓL]

end SpanComparison

end PaperLib.GaloisRepresentation.ModularNewform.AnalyticHeckeSpan
