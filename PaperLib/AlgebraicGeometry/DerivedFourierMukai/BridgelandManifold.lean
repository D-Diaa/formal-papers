/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.BridgelandStability.BoundedHeart
public import PaperLib.AlgebraicGeometry.BridgelandStability.CoveringGroup
public import PaperLib.AlgebraicGeometry.Stability.BridgelandStability.HeartEquivalence
public import PaperLib.AlgebraicGeometry.BridgelandStability.Induced
public import PaperLib.AlgebraicGeometry.BridgelandStability.SupportWallCrossing
public import Mathlib.Topology.IsLocalHomeomorph

import PaperLib.AlgebraicGeometry.DerivedFourierMukai.DeformedSlicing

/-!
# Numerical Grothendieck Groups, Bridgeland Deformation Charts & Wall-Chamber Structure

This module develops the universe-polymorphic triangulated numerical Grothendieck group
`K_num(D)` of an essentially small triangulated category equipped with a biadditive Euler pairing
(together with bounded `t`-structure heart compatibility and Serre-functor radical coincidence),
lifts the universal-cover action of `GL⁺(2, ℝ)` to `BridgelandStabilitySpace D v`, proves
Bridgeland's local injectivity theorem (`d(P_σ, P_τ) < 1/4` and `Z_σ = Z_τ ⟹ σ = τ`), rank-zero
base local homeomorphism, deck non-injectivity, and Bridgeland's deformation local-homeomorphism
theorem (`chargeProj : Stab_v(D) → (V →L[ℝ] ℂ)`) unconditionally under standard Lean axioms by
gluing thin-slice deformed stability conditions, and derives complex chart homeomorphisms and the
open-dense wall-and-chamber structure on `Stab_v(D)`.

## Main declarations

* `CategoryTheory.Triangulated.leftNumericalRadical`,
  `CategoryTheory.Triangulated.rightNumericalRadical`,
  `CategoryTheory.Triangulated.numericalRadical`, and
  `CategoryTheory.Triangulated.NumericalGrothendieckGroup`: two-sided numerical radical and
  numerical Grothendieck group `K_num(D) = K₀(D) / numericalRadical χ` for a biadditive pairing
  `χ : TriangulatedK0 D →+ TriangulatedK0 D →+ ℤ`, with `numericalClass`, shift/triangle laws,
  bounded `t`-structure heart surjection `heartNumericalHom`, and Serre-duality radical coincidence
  `leftNumericalRadical_eq_rightNumericalRadical_of_serreSymm`.
* `CategoryTheory.Triangulated.BridgelandStabilitySpace.instMulActionUniversalCoverGL2Pos`,
  `CategoryTheory.Triangulated.BridgelandStabilitySpace.actRight`, and
  `CategoryTheory.Triangulated.BridgelandStabilitySpace.chargeProj`: universal-cover action and
  `1`-Lipschitz continuous central charge forgetful projection `Stab_v(D) → (V →L[ℝ] ℂ)`.
* `CategoryTheory.Triangulated.BridgelandPreStability.eq_of_charge_eq_of_slicing_edist_lt_quarter`,
  `CategoryTheory.Triangulated.BridgelandStabilitySpace.injOn_chargeProj_eball_eighth`,
  `BridgelandStabilitySpace.isLocalHomeomorph_chargeProj_of_subsingleton`,
  and `CategoryTheory.Triangulated.BridgelandStabilitySpace.not_injective_chargeProj`: Bridgeland's
  local injectivity lemma (`Lemma 6.4`), rank-zero base local homeomorphism, and deck
  non-global-injectivity proved unconditionally under standard Lean axioms.
* `CategoryTheory.Triangulated.bridgeland_deformation_isLocalHomeomorph`,
  `CategoryTheory.Triangulated.BridgelandStabilitySpace.isOpenMap_chargeProj`, and
  `CategoryTheory.Triangulated.BridgelandStabilitySpace.exists_openPartialHomeomorph_chargeProj`:
  constructive Bridgeland--Bayer deformation local-homeomorphism theorem and local chart
  homeomorphisms.
* `CategoryTheory.Triangulated.stabilityDeterminantWall`,
  `CategoryTheory.Triangulated.stabilityMarginalWall`, and
  `CategoryTheory.Triangulated.stabilityChamberComplement`: determinant and marginal walls and
  open-dense finite-wall chamber complements inside `BridgelandStabilitySpace D v`.

* Bridgeland (2007), *Stability conditions on triangulated categories*, Ann. of Math. (2) 166,
  317--345, Theorem 1.2, Section 6 (Lemma 6.4), and Section 9
* Kontsevich--Soibelman (2008), *Stability structures, motivic Donaldson--Thomas invariants and
  cluster transformations*, and Bayer (2019), *A short proof of the deformation property of
  Bridgeland stability conditions*, Math. Ann. 375, 1597--1613, Theorem 1.2
  (`\label{thm:bm-bridgeland-deformation}`, `\label{thm:bm-wall-chamber}`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open scoped ENNReal

namespace CategoryTheory.Triangulated

/-! ### 1. Triangulated Numerical Grothendieck Group & Heart Compatibility -/

section NumericalGrothendieck

universe w v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]

/-- Left numerical radical `{x ∈ K₀(D) | ∀ y, χ x y = 0}` of a biadditive Euler pairing
`χ : TriangulatedK0 D →+ TriangulatedK0 D →+ ℤ`. -/
def leftNumericalRadical (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) :
    AddSubgroup (TauCeti.TriangulatedK0 D) :=
  χ.ker

/-- Definitional unfolding of `leftNumericalRadical`. -/
theorem leftNumericalRadical_def (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) :
    leftNumericalRadical χ = χ.ker := rfl

/-- Membership characterization of `leftNumericalRadical χ`. -/
@[simp, grind =]
theorem mem_leftNumericalRadical_iff
    {χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ}
    {x : TauCeti.TriangulatedK0 D} :
    x ∈ leftNumericalRadical χ ↔ ∀ y : TauCeti.TriangulatedK0 D, χ x y = 0 := by
  rw [leftNumericalRadical_def, AddMonoidHom.mem_ker, DFunLike.ext_iff]
  rfl

/-- Right numerical radical `{y ∈ K₀(D) | ∀ x, χ x y = 0}` of a biadditive Euler pairing
`χ : TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ`. -/
def rightNumericalRadical (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) :
    AddSubgroup (TauCeti.TriangulatedK0 D) :=
  χ.flip.ker

/-- Definitional unfolding of `rightNumericalRadical`. -/
theorem rightNumericalRadical_def
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) :
    rightNumericalRadical χ = χ.flip.ker := rfl

/-- Membership characterization of `rightNumericalRadical χ`. -/
@[simp, grind =]
theorem mem_rightNumericalRadical_iff
    {χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ}
    {y : TauCeti.TriangulatedK0 D} :
    y ∈ rightNumericalRadical χ ↔ ∀ x : TauCeti.TriangulatedK0 D, χ x y = 0 := by
  rw [rightNumericalRadical_def, AddMonoidHom.mem_ker, DFunLike.ext_iff]
  rfl

/-- Two-sided **numerical radical** `leftNumericalRadical χ ⊓ rightNumericalRadical χ` inside
`TriangulatedK0 D`. -/
def numericalRadical (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) :
    AddSubgroup (TauCeti.TriangulatedK0 D) :=
  leftNumericalRadical χ ⊓ rightNumericalRadical χ

/-- Definitional unfolding of `numericalRadical`. -/
theorem numericalRadical_def (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) :
    numericalRadical χ = leftNumericalRadical χ ⊓ rightNumericalRadical χ := rfl

/-- Membership characterization of `numericalRadical χ`. -/
@[simp, grind =]
theorem mem_numericalRadical_iff
    {χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ}
    {x : TauCeti.TriangulatedK0 D} :
    x ∈ numericalRadical χ ↔
      (∀ y : TauCeti.TriangulatedK0 D, χ x y = 0) ∧
        (∀ y : TauCeti.TriangulatedK0 D, χ y x = 0) := by
  rw [numericalRadical_def, AddSubgroup.mem_inf, mem_leftNumericalRadical_iff,
    mem_rightNumericalRadical_iff]

/-- Under a Serre-duality automorphism `s : TriangulatedK0 D ≃+ TriangulatedK0 D` satisfying
`χ x y = χ y (s x)` for all `x, y`, `s` is automatically an isometry of `χ`, and the left, right,
and two-sided numerical radicals coincide. -/
theorem leftNumericalRadical_eq_rightNumericalRadical_of_serreSymm
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ)
    (s : TauCeti.TriangulatedK0 D ≃+ TauCeti.TriangulatedK0 D)
    (hserre : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = χ y (s x)) :
    leftNumericalRadical χ = rightNumericalRadical χ ∧
      numericalRadical χ = leftNumericalRadical χ := by
  have hiso : ∀ u v : TauCeti.TriangulatedK0 D, χ u v = χ (s u) (s v) := fun u v ↦
    (hserre u v).trans (hserre v (s u))
  have hlr : leftNumericalRadical χ = rightNumericalRadical χ := by
    ext x
    rw [mem_leftNumericalRadical_iff, mem_rightNumericalRadical_iff]
    refine ⟨fun hx y ↦ ?_, fun hx y ↦ ?_⟩
    · calc χ y x = χ y (s (s.symm x)) := by rw [s.apply_symm_apply]
        _ = χ (s.symm x) y := (hserre (s.symm x) y).symm
        _ = χ (s (s.symm x)) (s y) := hiso (s.symm x) y
        _ = χ x (s y) := by rw [s.apply_symm_apply]
        _ = 0 := hx (s y)
    · calc χ x y = χ (s (s.symm x)) (s (s.symm y)) := by
            rw [s.apply_symm_apply, s.apply_symm_apply]
        _ = χ (s.symm x) (s.symm y) := (hiso (s.symm x) (s.symm y)).symm
        _ = χ (s.symm y) (s (s.symm x)) := hserre (s.symm x) (s.symm y)
        _ = χ (s.symm y) x := by rw [s.apply_symm_apply]
        _ = 0 := hx (s.symm y)
  exact ⟨hlr, by rw [numericalRadical_def, hlr, inf_idem]⟩

/-- The **triangulated numerical Grothendieck group** `K_num(D, χ) = K₀(D) ⧸ numericalRadical χ`. -/
abbrev NumericalGrothendieckGroup
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) : Type w :=
  TauCeti.TriangulatedK0 D ⧸ numericalRadical χ

/-- Canonical quotient homomorphism `K₀(D) →+ NumericalGrothendieckGroup χ`. -/
def numericalGrothendieckMk (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) :
    TauCeti.TriangulatedK0 D →+ NumericalGrothendieckGroup χ :=
  QuotientAddGroup.mk' (numericalRadical χ)

/-- Definitional unfolding of `numericalGrothendieckMk`. -/
theorem numericalGrothendieckMk_def
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) :
    numericalGrothendieckMk χ = QuotientAddGroup.mk' (numericalRadical χ) := rfl

/-- Surjectivity of `numericalGrothendieckMk χ`. -/
theorem surjective_numericalGrothendieckMk
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) :
    Function.Surjective (numericalGrothendieckMk χ) :=
  QuotientAddGroup.mk'_surjective (numericalRadical χ)

/-- Kernel characterization of `numericalGrothendieckMk χ`. -/
@[simp, grind =]
theorem numericalGrothendieckMk_eq_zero_iff
    {χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ}
    {x : TauCeti.TriangulatedK0 D} :
    numericalGrothendieckMk χ x = 0 ↔ x ∈ numericalRadical χ :=
  QuotientAddGroup.eq_zero_iff x

/-- Numerical Grothendieck class `[E]_num ∈ NumericalGrothendieckGroup χ` of an object `E : D`. -/
noncomputable def numericalClass
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (E : D) :
    NumericalGrothendieckGroup χ :=
  numericalGrothendieckMk χ (TauCeti.TriangulatedK0.of E)

/-- Definitional unfolding of `numericalClass`. -/
theorem numericalClass_def
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (E : D) :
    numericalClass χ E = numericalGrothendieckMk χ (TauCeti.TriangulatedK0.of E) := rfl

/-- Isomorphic objects in `D` define equal classes in `NumericalGrothendieckGroup χ`. -/
theorem numericalClass_congr
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) {E F : D} (e : E ≅ F) :
    numericalClass χ E = numericalClass χ F := by
  rw [numericalClass_def, numericalClass_def, TauCeti.TriangulatedK0.of_congr e]

/-- Every zero object in `D` has zero numerical Grothendieck class. -/
theorem numericalClass_of_isZero
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) {E : D} (hE : IsZero E) :
    numericalClass χ E = 0 := by
  rw [numericalClass_def, TauCeti.TriangulatedK0.of_eq_zero_of_isZero hE, map_zero]

/-- Additivity of `numericalClass χ` along distinguished triangles in `D`. -/
theorem numericalClass_distTriang
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) {T : Triangle D}
    (hT : T ∈ distTriang D) :
    numericalClass χ T.obj₂ = numericalClass χ T.obj₁ + numericalClass χ T.obj₃ := by
  rw [numericalClass_def, numericalClass_def, numericalClass_def,
    TauCeti.TriangulatedK0.of_distTriang hT, map_add]

/-- Shift sign rule `[E⟦n⟧]_num = (-1)^n • [E]_num` in `NumericalGrothendieckGroup χ`. -/
@[simp, grind =]
theorem numericalClass_shift
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (E : D) (n : ℤ) :
    numericalClass χ (E⟦n⟧) = (n.negOnePow : ℤ) • numericalClass χ E := by
  rw [numericalClass_def, numericalClass_def, TauCeti.TriangulatedK0.of_shift, map_zsmul]

/-- Canonical homomorphism `K₀(heart t) →+ NumericalGrothendieckGroup χ` induced by a `t`-structure
`t` on a triangulated category `D`. -/
noncomputable def heartNumericalHom [IsTriangulated D]
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (t : TStructure D) :
    TauCeti.AbelianK0 t.heart.FullSubcategory →+ NumericalGrothendieckGroup χ :=
  (numericalGrothendieckMk χ).comp t.heartToTriangulatedK0

/-- Evaluation of `heartNumericalHom χ t` on `[A] ∈ K₀(heart t)`. -/
@[simp, grind =]
theorem heartNumericalHom_of [IsTriangulated D]
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (t : TStructure D)
    (A : t.heart.FullSubcategory) :
    heartNumericalHom χ t (TauCeti.AbelianK0.of A) = numericalClass χ A.obj := by
  rw [heartNumericalHom, AddMonoidHom.comp_apply, t.heartToTriangulatedK0_of, numericalClass_def]

/-- When `t` is a bounded `t`-structure on `D`, `heartNumericalHom χ t` is surjective onto
`NumericalGrothendieckGroup χ`. -/
theorem surjective_heartNumericalHom [IsTriangulated D]
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ)
    (t : TStructure D) [t.IsBounded] :
    Function.Surjective (heartNumericalHom χ t) := by
  intro y
  obtain ⟨x, rfl⟩ := surjective_numericalGrothendieckMk χ y
  refine ⟨t.heartK0Equiv.symm x, ?_⟩
  have h1 : t.heartToTriangulatedK0 (t.heartK0Equiv.symm x) = x := by
    rw [← t.heartK0Equiv_toAddMonoidHom]
    exact t.heartK0Equiv.apply_symm_apply x
  simp [heartNumericalHom, h1]

/-- Alternating heart cohomology expansion of `numericalClass χ X` for any bounded `t`-structure
`t` on `D`. -/
theorem numericalClass_eq_sum_heartCohomology [IsTriangulated D]
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ)
    (t : TStructure D) [t.IsBounded] (X : D) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((t.heartCohomology n).obj X)) :
    numericalClass χ X =
      ∑ n ∈ s, (n.negOnePow : ℤ) •
        numericalClass χ (t.heart.ι.obj ((t.heartCohomology n).obj X)) := by
  rw [numericalClass_def, t.of_eq_sum_heartCohomology X hs, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_zsmul, numericalClass_def]

end NumericalGrothendieck

/-! ### 2. Group Action, Central Charge Projection & Bridgeland Local Injectivity -/

section StabilityManifoldAPI

universe w v u uV

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]

section PreStabilityLocalInjectivity

variable [Pretriangulated D] [IsTriangulated D] [EssentiallySmall.{w} D]

omit [IsTriangulated D] [EssentiallySmall.{w} D] in
private lemma edist_slicing_lt_phase_bounds {P Q : Slicing D} {ε : ℝ}
    (hε : 0 < ε) (hd : P.edist Q < ENNReal.ofReal ε) {E : D} (hE : ¬ IsZero E) :
    |P.topPhase E hE - Q.topPhase E hE| < ε ∧ |P.botPhase E hE - Q.botPhase E hE| < ε := by
  have hle : ENNReal.ofReal
      (max |P.topPhase E hE - Q.topPhase E hE| |P.botPhase E hE - Q.botPhase E hE|) ≤
        P.edist Q := by
    rw [Slicing.edist_def]
    exact le_iSup₂ (f := fun (X : D) (hX : ¬ IsZero X) ↦
      ENNReal.ofReal (max |P.topPhase X hX - Q.topPhase X hX|
        |P.botPhase X hX - Q.botPhase X hX|)) E hE
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hε).mp (hle.trans_lt hd)
  exact ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt⟩

omit [IsTriangulated D] [EssentiallySmall.{w} D] in
private lemma sliceIoc_zero_one_of_phases {P : Slicing D} {E : D} (hE : ¬ IsZero E)
    (hbot : 0 < P.botPhase E hE) (htop : P.topPhase E hE ≤ 1) :
    P.sliceIoc 0 1 E := by
  let T := (P.exists_harderNarasimhan E).some
  have hm : 0 < T.length := (P.tower_length_pos_iff T).mpr hE
  rw [P.botPhase_eq_tower_phase hE T] at hbot
  rw [P.topPhase_eq_tower_phase hE T] at htop
  refine (P.mem_sliceIoc_iff 0 1 E).mpr ⟨⟨T, fun i ↦ ?_⟩, ⟨T, fun i ↦ ?_⟩⟩
  · exact hbot.trans_le (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega)))
  · exact (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans htop

private lemma sum_strict_phase_lt {m : ℕ} (z : Fin m → ℂ)
    (hz : ∀ i, (z i).MemSemiClosedUpperHalfPlane)
    (hanti : StrictAnti fun i ↦ (z i).bridgelandPhase) (hm : 0 < m) :
    (∑ i, z i).MemSemiClosedUpperHalfPlane ∧
      (∑ i, z i).bridgelandPhase ≤ (z ⟨0, hm⟩).bridgelandPhase ∧
      (1 < m → (∑ i, z i).bridgelandPhase < (z ⟨0, hm⟩).bridgelandPhase) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨by simpa using hz 0, by simp, fun h1 ↦ by omega⟩
    · obtain ⟨hsum', hle', _⟩ := ih (fun j ↦ z j.succ) (fun j ↦ hz j.succ)
        (fun i j hij ↦ hanti (Fin.succ_lt_succ_iff.mpr hij)) hn
      have hlt_sum : (z 0 + ∑ j : Fin n, z j.succ).bridgelandPhase < (z 0).bridgelandPhase := by
        rw [add_comm]
        exact (Complex.bridgelandPhase_add_lt_iff hsum' (hz 0)).mpr
          (hle'.trans_lt (hanti (Fin.mk_lt_mk.mpr zero_lt_one)))
      rw [Fin.sum_univ_succ]
      exact ⟨(hz 0).add hsum', hlt_sum.le, fun _ ↦ hlt_sum⟩

private lemma slice_half_of_charge_eq_of_edist_lt_quarter {σ τ : BridgelandPreStability D}
    (hZ : σ.charge = τ.charge)
    (hd : σ.slicing.edist τ.slicing < ENNReal.ofReal (1 / 4 : ℝ))
    {E : D} (hEσ : σ.slicing.slice (1 / 2 : ℝ) E) :
    τ.slicing.slice (1 / 2 : ℝ) E := by
  by_cases hE0 : IsZero E
  · exact (τ.slicing.slice (1 / 2 : ℝ)).prop_of_isZero hE0
  have hphE_σ_top : σ.slicing.topPhase E hE0 = 1 / 2 := σ.slicing.topPhase_eq_of_slice hE0 hEσ
  have hphE_σ_bot : σ.slicing.botPhase E hE0 = 1 / 2 := σ.slicing.botPhase_eq_of_slice hE0 hEσ
  obtain ⟨htopE, hbotE⟩ := edist_slicing_lt_phase_bounds (by norm_num) hd hE0
  rw [hphE_σ_top] at htopE
  rw [hphE_σ_bot] at hbotE
  have hτ_top_lt : τ.slicing.topPhase E hE0 < 3 / 4 := by linarith [(abs_lt.mp htopE).1]
  have hτ_bot_gt : 1 / 4 < τ.slicing.botPhase E hE0 := by linarith [(abs_lt.mp hbotE).2]
  let T := (τ.slicing.exists_harderNarasimhan E).some
  have hm : 0 < T.length := (τ.slicing.tower_length_pos_iff T).mpr hE0
  have hT_Ioo : ∀ i : Fin T.length, T.phase i ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ) := fun i ↦ by
    refine ⟨?_, ?_⟩
    · calc (1 / 4 : ℝ) < τ.slicing.botPhase E hE0 := hτ_bot_gt
        _ = T.phase ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩ :=
            τ.slicing.botPhase_eq_tower_phase hE0 T
        _ ≤ T.phase i := T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    · calc T.phase i ≤ T.phase ⟨0, hm⟩ :=
            T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
        _ = τ.slicing.topPhase E hE0 := (τ.slicing.topPhase_eq_tower_phase hE0 T).symm
        _ < 3 / 4 := hτ_top_lt
  have hT_Ioc : ∀ i : Fin T.length, T.phase i ∈ Set.Ioc 0 1 := fun i ↦
    ⟨by linarith [(hT_Ioo i).1], by linarith [(hT_Ioo i).2]⟩
  have hZ_half : (τ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase = 1 / 2 := by
    rw [← hZ]
    exact σ.bridgelandPhase_charge_of_slice ⟨by norm_num, by norm_num⟩ hEσ hE0
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hlen1 | hlen2
  · have hsum_ph : (τ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase = T.phase ⟨0, hm⟩ := by
      have hK0 : TauCeti.TriangulatedK0.of E = TauCeti.TriangulatedK0.of (T.grade ⟨0, hm⟩) := by
        rw [BridgelandPreStability.triangulatedK0_of_tower T]
        have hfin : (Finset.univ : Finset (Fin T.length)) = {⟨0, hm⟩} := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by omega)
        rw [hfin, Finset.sum_singleton]
      rw [hK0]
      exact τ.bridgelandPhase_charge_of_slice (hT_Ioc ⟨0, hm⟩) (T.grade_mem ⟨0, hm⟩)
        (T.not_isZero_grade ⟨0, hm⟩)
    have hph0 : T.phase ⟨0, hm⟩ = 1 / 2 := hsum_ph.symm.trans hZ_half
    have hbot_eq_top : τ.slicing.botPhase E hE0 = τ.slicing.topPhase E hE0 := by
      rw [τ.slicing.topPhase_eq_tower_phase hE0 T, τ.slicing.botPhase_eq_tower_phase hE0 T]
      exact congrArg T.phase (Fin.ext (by omega))
    have hslice_top := (τ.slicing.botPhase_eq_topPhase_iff E hE0).mp hbot_eq_top
    rwa [τ.slicing.topPhase_eq_tower_phase hE0 T, hph0] at hslice_top
  · exfalso
    obtain ⟨Q, f, g, h, TQ, hlenQ, hΔ, hphQ⟩ := T.exists_split_triangle 1 (by omega)
    let G₁ := T.obj ⟨1, by omega⟩
    have hIsoG₁ : G₁ ≅ T.grade ⟨0, hm⟩ := by
      have hZ0 : IsZero (T.obj 0) := T.isZero_zero
      have : IsIso (T.mor₂ ⟨0, hm⟩) :=
        (Triangle.distinguished_iff_of_isZero₁ _ hZ0).mp (T.distinguished ⟨0, hm⟩)
      exact asIso (T.mor₂ ⟨0, hm⟩)
    have hG₁_nz : ¬ IsZero G₁ := fun hZ ↦ T.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso hIsoG₁.symm)
    have hG₁_slice : τ.slicing.slice (T.phase ⟨0, hm⟩) G₁ :=
      (τ.slicing.slice (T.phase ⟨0, hm⟩)).prop_of_iso hIsoG₁.symm (T.grade_mem ⟨0, hm⟩)
    have hG₁_Ioc : σ.slicing.sliceIoc 0 1 G₁ := by
      obtain ⟨htG, hbG⟩ := edist_slicing_lt_phase_bounds (by norm_num) hd hG₁_nz
      rw [τ.slicing.topPhase_eq_of_slice hG₁_nz hG₁_slice] at htG
      rw [τ.slicing.botPhase_eq_of_slice hG₁_nz hG₁_slice] at hbG
      exact sliceIoc_zero_one_of_phases hG₁_nz
        (by linarith [(abs_lt.mp hbG).1, (hT_Ioo ⟨0, hm⟩).1])
        (by linarith [(abs_lt.mp htG).2, (hT_Ioo ⟨0, hm⟩).2])
    have hQ_nz : ¬ IsZero Q := by
      intro hQZ
      have hposQ : 0 < TQ.length := by omega
      exact (τ.slicing.tower_length_pos_iff TQ).mp hposQ hQZ
    have hQ_Ioc : σ.slicing.sliceIoc 0 1 Q := by
      obtain ⟨htQ, hbQ⟩ := edist_slicing_lt_phase_bounds (by norm_num) hd hQ_nz
      have hmQ : 0 < TQ.length := by omega
      have htopQ_lt : τ.slicing.topPhase Q hQ_nz < 3 / 4 := by
        rw [τ.slicing.topPhase_eq_tower_phase hQ_nz TQ, hphQ ⟨0, hmQ⟩]
        exact (hT_Ioo ⟨1, by omega⟩).2
      have hbotQ_gt : 1 / 4 < τ.slicing.botPhase Q hQ_nz := by
        rw [τ.slicing.botPhase_eq_tower_phase hQ_nz TQ,
          hphQ ⟨TQ.length - 1, Nat.sub_lt hmQ zero_lt_one⟩]
        exact (hT_Ioo ⟨1 + (TQ.length - 1), by omega⟩).1
      exact sliceIoc_zero_one_of_phases hQ_nz
        (by linarith [(abs_lt.mp hbQ).1]) (by linarith [(abs_lt.mp htQ).2])
    have hE_Ioc : σ.slicing.sliceIoc 0 1 E :=
      sliceIoc_zero_one_of_phases hE0 (by linarith) (by linarith)
    have hE_char := (σ.slice_iff_of_sliceIoc ⟨by norm_num, by norm_num⟩ hE_Ioc).mp hEσ
    rcases hE_char with hZ0 | ⟨hphE_half, hsub⟩
    · exact hE0 hZ0
    have hle_G₁ := hsub G₁ Q f g h hΔ hG₁_Ioc hQ_Ioc hG₁_nz
    rw [hphE_half, hZ, TauCeti.TriangulatedK0.of_congr hIsoG₁,
      τ.bridgelandPhase_charge_of_slice (hT_Ioc ⟨0, hm⟩) (T.grade_mem ⟨0, hm⟩)
        (T.not_isZero_grade ⟨0, hm⟩)] at hle_G₁
    have hstrict := (sum_strict_phase_lt
      (fun i ↦ τ.charge (TauCeti.TriangulatedK0.of (T.grade i)))
      (fun i ↦ τ.charge_mem_upperHalfPlane_of_slice (hT_Ioc i) (T.grade_mem i)
        (T.not_isZero_grade i))
      (fun i j hij ↦ by
        dsimp only
        rw [τ.bridgelandPhase_charge_of_slice (hT_Ioc i) (T.grade_mem i) (T.not_isZero_grade i),
          τ.bridgelandPhase_charge_of_slice (hT_Ioc j) (T.grade_mem j) (T.not_isZero_grade j)]
        exact T.phase_strictAnti hij) hm).2.2 hlen2
    rw [← map_sum, ← BridgelandPreStability.triangulatedK0_of_tower T, hZ_half,
      τ.bridgelandPhase_charge_of_slice (hT_Ioc ⟨0, hm⟩) (T.grade_mem ⟨0, hm⟩)
        (T.not_isZero_grade ⟨0, hm⟩)] at hstrict
    linarith

/-- **Bridgeland's Local Injectivity Lemma** (Bridgeland 2007, Lemma 6.4): any two Bridgeland
pre-stability conditions `σ, τ` on a triangulated category `D` with equal central charges
`σ.charge = τ.charge` and slicing distance `σ.slicing.edist τ.slicing < 1 / 4` are equal, proved
unconditionally under standard Lean axioms. -/
theorem BridgelandPreStability.eq_of_charge_eq_of_slicing_edist_lt_quarter
    {σ τ : BridgelandPreStability D} (hZ : σ.charge = τ.charge)
    (hd : σ.slicing.edist τ.slicing < ENNReal.ofReal (1 / 4 : ℝ)) :
    σ = τ := by
  have hsub : ∀ {σ₁ σ₂ : BridgelandPreStability D},
      σ₁.charge = σ₂.charge →
      σ₁.slicing.edist σ₂.slicing < ENNReal.ofReal (1 / 4 : ℝ) →
      ∀ (φ : ℝ), σ₁.slicing.slice φ ≤ σ₂.slicing.slice φ := by
    intro σ₁ σ₂ hZ₁₂ hd₁₂ φ E hE
    let g := Complex.UniversalCoverGL2Pos.rotate (1 / 2 - φ)
    have hZ_rot : (g • σ₁).charge = (g • σ₂).charge := by
      ext x
      simp [hZ₁₂]
    have hd_rot : (g • σ₁).slicing.edist (g • σ₂).slicing < ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [BridgelandPreStability.smul_slicing, BridgelandPreStability.smul_slicing,
        Slicing.edist_rotate_smul]
      exact hd₁₂
    have hE_rot : (g • σ₁).slicing.slice (1 / 2 : ℝ) E := by
      rw [BridgelandPreStability.smul_slicing, Slicing.smul_slice,
        Complex.UniversalCoverGL2Pos.rotate_inv,
        Complex.UniversalCoverGL2Pos.rotate_phaseMap_apply]
      convert hE using 2
      ring
    have hτ_rot := slice_half_of_charge_eq_of_edist_lt_quarter hZ_rot hd_rot hE_rot
    rw [BridgelandPreStability.smul_slicing, Slicing.smul_slice,
      Complex.UniversalCoverGL2Pos.rotate_inv,
      Complex.UniversalCoverGL2Pos.rotate_phaseMap_apply] at hτ_rot
    convert hτ_rot using 2
    ring
  refine BridgelandPreStability.ext hZ (Slicing.ext (funext fun φ ↦ le_antisymm
    (hsub hZ hd φ) (hsub hZ.symm (by rwa [Slicing.edist_comm]) φ)))

end PreStabilityLocalInjectivity

section StabilitySpaceActionAndProj

variable [Pretriangulated D] [EssentiallySmall.{w} D]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {v : TauCeti.TriangulatedK0 D →+ V}

namespace BridgelandStabilitySpace

/-- Continuous `ℝ`-linear map `ℂ →L[ℝ] ℂ` associated with `g : Complex.UniversalCoverGL2Pos`. -/
noncomputable def gl2ContinuousLinearMap (g : Complex.UniversalCoverGL2Pos) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap g.linEquiv.toLinearMap

/-- Evaluation of `gl2ContinuousLinearMap g`. -/
@[simp, grind =]
theorem gl2ContinuousLinearMap_apply (g : Complex.UniversalCoverGL2Pos) (z : ℂ) :
    gl2ContinuousLinearMap g z = g.linEquiv z := rfl

/-- Left action of `Complex.UniversalCoverGL2Pos` on `BridgelandStabilitySpace D v`. -/
noncomputable instance instMulActionUniversalCoverGL2Pos :
    MulAction Complex.UniversalCoverGL2Pos (BridgelandStabilitySpace D v) where
  smul g σ :=
    { linearCharge := (gl2ContinuousLinearMap g).comp σ.linearCharge
      slicing := g • σ.slicing
      exists_pos_charge_eq := fun φ E hslice hE ↦
        (g • σ.toPreStability).exists_pos_charge_eq φ hslice hE
      hasSupportProperty := σ.hasSupportProperty.smul g }
  one_smul σ := by
    refine BridgelandStabilitySpace.ext ?_ (one_smul _ σ.slicing)
    ext x
    change (1 : Complex.UniversalCoverGL2Pos).linEquiv (σ.linearCharge x) = σ.linearCharge x
    simp
  mul_smul g₁ g₂ σ := by
    refine BridgelandStabilitySpace.ext ?_ (mul_smul g₁ g₂ σ.slicing)
    ext x
    change (g₁ * g₂).linEquiv (σ.linearCharge x) = g₁.linEquiv (g₂.linEquiv (σ.linearCharge x))
    simp

/-- Linear charge of `g • σ` evaluates as `g.linEquiv (σ.linearCharge x)`. -/
@[simp, grind =]
theorem smul_linearCharge_apply (g : Complex.UniversalCoverGL2Pos)
    (σ : BridgelandStabilitySpace D v) (x : V) :
    (g • σ).linearCharge x = g.linEquiv (σ.linearCharge x) := rfl

/-- Slicing of `g • σ` equals `g • σ.slicing`. -/
@[simp, grind =]
theorem smul_slicing (g : Complex.UniversalCoverGL2Pos) (σ : BridgelandStabilitySpace D v) :
    (g • σ).slicing = g • σ.slicing := rfl

/-- Underlying `BridgelandPreStability` of `g • σ` equals `g • σ.toPreStability`. -/
@[simp, grind =]
theorem toPreStability_smul (g : Complex.UniversalCoverGL2Pos)
    (σ : BridgelandStabilitySpace D v) :
    (g • σ).toPreStability = g • σ.toPreStability := by
  refine BridgelandPreStability.ext (AddMonoidHom.ext fun _ ↦ rfl) rfl

/-- Bridgeland's right action `σ.actRight g = g⁻¹ • σ` on `BridgelandStabilitySpace D v`. -/
noncomputable def actRight (σ : BridgelandStabilitySpace D v)
    (g : Complex.UniversalCoverGL2Pos) : BridgelandStabilitySpace D v :=
  g⁻¹ • σ

/-- Definitional unfolding of `BridgelandStabilitySpace.actRight`. -/
theorem actRight_def (σ : BridgelandStabilitySpace D v) (g : Complex.UniversalCoverGL2Pos) :
    σ.actRight g = g⁻¹ • σ := rfl

variable (D v) in
/-- Central charge forgetful projection `chargeProj : Stab_v(D) → (V →L[ℝ] ℂ)` sending a stability
condition `σ` to its continuous `ℝ`-linear central charge `σ.linearCharge`. -/
def chargeProj : BridgelandStabilitySpace D v → (V →L[ℝ] ℂ) :=
  fun σ ↦ σ.linearCharge

/-- Definitional evaluation of `chargeProj`. -/
@[simp, grind =]
theorem chargeProj_apply (σ : BridgelandStabilitySpace D v) :
    chargeProj D v σ = σ.linearCharge := rfl

variable (v) in
/-- `chargeProj D v` is `1`-Lipschitz with respect to the Bridgeland metric on `Stab_v(D)` and the
operator-norm metric on `V →L[ℝ] ℂ`. -/
theorem lipschitzWith_chargeProj : LipschitzWith 1 (chargeProj D v) := by
  intro σ τ
  rw [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm, BridgelandStabilitySpace.edist_def]
  exact le_add_self

variable (v) in
/-- Continuity of the central charge forgetful projection `chargeProj D v`. -/
theorem continuous_chargeProj : Continuous (chargeProj D v) :=
  (lipschitzWith_chargeProj v).continuous

variable (v) in
/-- Every deck transformation `deck k` (`k : ℤ`) preserves `chargeProj D v`. -/
@[grind =]
theorem chargeProj_deck_smul (k : ℤ) (σ : BridgelandStabilitySpace D v) :
    chargeProj D v (Complex.UniversalCoverGL2Pos.deck k • σ) = chargeProj D v σ := by
  ext x
  simp

variable (v) in
/-- **Non-Global-Injectivity Sharpness under Standard Lean Axioms**: whenever `D` contains a
nonzero object and `Stab_v(D)` is nonempty, `chargeProj D v` is *not* globally injective, because
the central deck shift `deck 1` (`[2]`) fixes `linearCharge` while moving `slicing` to metric
distance `2`. -/
theorem not_injective_chargeProj (hne : Nonempty (BridgelandStabilitySpace D v))
    (hD : ∃ X : D, ¬ IsZero X) :
    ¬ Function.Injective (chargeProj D v) := by
  obtain ⟨σ⟩ := hne
  intro hinj
  have heq : Complex.UniversalCoverGL2Pos.deck 1 • σ = σ :=
    hinj (chargeProj_deck_smul v 1 σ)
  have hdist0 : ((Complex.UniversalCoverGL2Pos.deck 1 • σ).slicing).edist σ.slicing = 0 := by
    rw [heq, Slicing.edist_self]
  rw [smul_slicing, Slicing.deck_smul,
    σ.slicing.edist_translate_self (2 * (1 : ℤ)) hD] at hdist0
  norm_num at hdist0

/-- **Local Injectivity of `chargeProj` on `Stab_v(D)` under Standard Lean Axioms**: if `D` is
triangulated, `chargeProj D v σ = chargeProj D v τ`, and
`σ.slicing.edist τ.slicing < ENNReal.ofReal (1 / 4)`, then `σ = τ`. -/
theorem eq_of_chargeProj_eq_of_slicing_edist_lt_quarter [IsTriangulated D]
    {σ τ : BridgelandStabilitySpace D v}
    (hZ : chargeProj D v σ = chargeProj D v τ)
    (hd : σ.slicing.edist τ.slicing < ENNReal.ofReal (1 / 4 : ℝ)) :
    σ = τ := by
  have hpre : σ.toPreStability = τ.toPreStability := by
    refine BridgelandPreStability.eq_of_charge_eq_of_slicing_edist_lt_quarter ?_ hd
    refine AddMonoidHom.ext fun x ↦ ?_
    change σ.linearCharge (v x) = τ.linearCharge (v x)
    rw [show σ.linearCharge = τ.linearCharge from hZ]
  exact BridgelandStabilitySpace.ext hZ (congrArg BridgelandPreStability.slicing hpre)

variable (v) in
/-- **Metric-Ball Local Injectivity of `chargeProj` under Standard Lean Axioms**: on every open
extended-metric ball `Metric.eball σ₀ (ENNReal.ofReal (1 / 8))`, `chargeProj D v` is injective. -/
theorem injOn_chargeProj_eball_eighth [IsTriangulated D]
    (σ₀ : BridgelandStabilitySpace D v) :
    Set.InjOn (chargeProj D v) (Metric.eball σ₀ (ENNReal.ofReal (1 / 8 : ℝ))) := by
  intro σ₁ h₁ σ₂ h₂ hZ
  rw [Metric.mem_eball, edist_comm] at h₁ h₂
  have hs₁ : σ₀.slicing.edist σ₁.slicing < ENNReal.ofReal (1 / 8 : ℝ) := by
    refine lt_of_le_of_lt ?_ h₁
    rw [BridgelandStabilitySpace.edist_def]
    exact le_self_add
  have hs₂ : σ₀.slicing.edist σ₂.slicing < ENNReal.ofReal (1 / 8 : ℝ) := by
    refine lt_of_le_of_lt ?_ h₂
    rw [BridgelandStabilitySpace.edist_def]
    exact le_self_add
  have hs₁₂ : σ₁.slicing.edist σ₂.slicing < ENNReal.ofReal (1 / 4 : ℝ) := by
    calc σ₁.slicing.edist σ₂.slicing
      _ ≤ σ₁.slicing.edist σ₀.slicing + σ₀.slicing.edist σ₂.slicing :=
          σ₁.slicing.edist_triangle σ₀.slicing σ₂.slicing
      _ = σ₀.slicing.edist σ₁.slicing + σ₀.slicing.edist σ₂.slicing := by
          rw [Slicing.edist_comm]
      _ < ENNReal.ofReal (1 / 8 : ℝ) + ENNReal.ofReal (1 / 8 : ℝ) :=
          ENNReal.add_lt_add hs₁ hs₂
      _ = ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  exact eq_of_chargeProj_eq_of_slicing_edist_lt_quarter hZ hs₁₂

variable (v) in
/-- **Unconditional Rank-Zero Base Case of `IsLocalHomeomorph (chargeProj D v)` under Standard Lean
Axioms**: whenever `V` is subsingleton (`dim_ℝ V = 0`), `chargeProj D v` is unconditionally a local
homeomorphism. -/
theorem isLocalHomeomorph_chargeProj_of_subsingleton [Subsingleton V] :
    IsLocalHomeomorph (chargeProj D v) := by
  rcases isEmpty_or_nonempty (BridgelandStabilitySpace D v) with hemp | hne
  · intro x
    exact isEmptyElim x
  · obtain ⟨σ₀⟩ := hne
    have hallZero : ∀ E : D, IsZero E := fun E ↦ by
      by_contra hE
      let T := (σ₀.slicing.exists_harderNarasimhan E).some
      have hm : 0 < T.length := (σ₀.slicing.tower_length_pos_iff T).mpr hE
      obtain ⟨m, hm_pos, hZ⟩ := σ₀.exists_pos_charge_eq (T.phase ⟨0, hm⟩)
        (T.grade_mem ⟨0, hm⟩) (T.not_isZero_grade ⟨0, hm⟩)
      have hv0 : v (TauCeti.TriangulatedK0.of (T.grade ⟨0, hm⟩)) = 0 := Subsingleton.elim _ _
      rw [hv0, map_zero] at hZ
      have hnorm := congrArg norm hZ.symm
      have hexp : (Real.pi * (T.phase ⟨0, hm⟩ : ℂ) * Complex.I : ℂ) =
          ((Real.pi * T.phase ⟨0, hm⟩ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [norm_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm_pos.le, hexp,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
      linarith
    let instU1 : Unique (BridgelandStabilitySpace D v) :=
      { default := σ₀
        uniq := fun σ ↦ BridgelandStabilitySpace.ext (Subsingleton.elim _ _)
          (Slicing.ext (funext fun φ ↦ funext fun E ↦ propext
            ⟨fun _ ↦ (σ₀.slicing.slice φ).prop_of_isZero (hallZero E),
             fun _ ↦ (σ.slicing.slice φ).prop_of_isZero (hallZero E)⟩)) }
    let instU2 : Unique (V →L[ℝ] ℂ) :=
      { default := 0
        uniq := fun L ↦ by
          ext x
          rw [Subsingleton.elim x 0, map_zero, zero_apply] }
    let eHomeo : BridgelandStabilitySpace D v ≃ₜ (V →L[ℝ] ℂ) :=
      @Homeomorph.homeomorphOfUnique (BridgelandStabilitySpace D v) (V →L[ℝ] ℂ)
        inferInstance inferInstance instU1 instU2
    have heq : chargeProj D v = eHomeo := by
      ext σ x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    rw [heq]
    exact eHomeo.isLocalHomeomorph

end BridgelandStabilitySpace

end StabilitySpaceActionAndProj

end StabilityManifoldAPI

/-! ### 3. Bridgeland Deformation Theorem, Complex Charts & Wall-Chamber Structure -/

section DeformationAndChambers

universe w v u uV

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Bridgeland's Deformation Theorem** (Bridgeland 2007, *Ann. of Math.* (2) 166, Theorem 1.2,
and Bayer 2019, *Math. Ann.* 375, Theorem 1.2): for any essentially small triangulated category `D`,
finite-dimensional real normed space `V`, group homomorphism `v : K₀(D) →+ V`, and discrete
additive subgroup `Γ ≤ V` containing `range v`, the central charge forgetful projection
`chargeProj D v : Stab_v(D) → (V →L[ℝ] ℂ)` is a local homeomorphism. -/
theorem bridgeland_deformation_isLocalHomeomorph [IsTriangulated D] [FiniteDimensional ℝ V]
    (v : TauCeti.TriangulatedK0 D →+ V) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, v x ∈ Γ) :
    IsLocalHomeomorph (BridgelandStabilitySpace.chargeProj D v) := by
  classical
  intro σ₀
  let Z₀ : V →L[ℝ] ℂ := BridgelandStabilitySpace.chargeProj D v σ₀
  let r₀ : ℝ := min (thinDeformRadius σ₀ (1 / 64)) (1 / 32)
  have hr₀_pos : 0 < r₀ :=
    lt_min (thinDeformRadius_pos σ₀ (by norm_num) le_rfl) (by norm_num)
  have hr₀_le_def : r₀ ≤ thinDeformRadius σ₀ (1 / 64) := min_le_left _ _
  have hr₀_le_32 : r₀ ≤ 1 / 32 := min_le_right _ _
  have hW_def {W : V →L[ℝ] ℂ} (hW : W ∈ Metric.ball Z₀ r₀) :
      ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64) := by
    have hd : ‖W - Z₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hW
    exact hd.trans_le hr₀_le_def
  let s : (V →L[ℝ] ℂ) → BridgelandStabilitySpace D v := fun W ↦
    if hW : W ∈ Metric.ball Z₀ r₀ then deformedStability σ₀ Γ hv (hW_def hW) else σ₀
  have hs_eq {W : V →L[ℝ] ℂ} (hW : W ∈ Metric.ball Z₀ r₀) :
      s W = deformedStability σ₀ Γ hv (hW_def hW) := dite_eq_left hW
  have hs_charge {W : V →L[ℝ] ℂ} (hW : W ∈ Metric.ball Z₀ r₀) :
      BridgelandStabilitySpace.chargeProj D v (s W) = W := by
    rw [hs_eq hW, BridgelandStabilitySpace.chargeProj_apply, deformedStability_linearCharge]
  have hs_edist {W : V →L[ℝ] ℂ} (hW : W ∈ Metric.ball Z₀ r₀) :
      σ₀.slicing.edist (s W).slicing ≤ ENNReal.ofReal (1 / 64) := by
    rw [hs_eq hW]
    exact edist_slicing_deformedStability_le σ₀ Γ hv (hW := hW_def hW)
      (by norm_num) le_rfl (hW_def hW)
  have hs_cont : ContinuousOn s (Metric.ball Z₀ r₀) := by
    rw [Metric.isOpen_ball.continuousOn_iff]
    intro W₁ hW₁
    rw [EMetric.continuousAt_iff']
    intro ε_enn hε_enn
    obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε_enn := by
      by_cases htop : ε_enn = ⊤
      · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
      · refine ⟨ε_enn.toReal, ENNReal.toReal_pos hε_enn.ne' htop, ?_⟩
        rw [ENNReal.ofReal_toReal htop]
    let σ₁ : BridgelandStabilitySpace D v := s W₁
    have hσ₁_charge : σ₁.linearCharge = W₁ := hs_charge hW₁
    have hσ₁_edist : σ₀.slicing.edist σ₁.slicing ≤ ENNReal.ofReal (1 / 64) := hs_edist hW₁
    let ε' : ℝ := min (1 / 64) (δ / 3)
    have hε'_pos : 0 < ε' := lt_min (by norm_num) (by linarith)
    have hε'_le64 : ε' ≤ 1 / 64 := min_le_left _ _
    have hε'_le_δ : ε' ≤ δ / 3 := min_le_right _ _
    have hW₁_norm : ‖W₁ - Z₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hW₁
    let r₁ : ℝ := min (thinDeformRadius σ₁ ε') (min (δ / 3) (r₀ - ‖W₁ - Z₀‖))
    have hr₁_pos : 0 < r₁ :=
      lt_min (thinDeformRadius_pos σ₁ hε'_pos hε'_le64) (lt_min (by linarith) (by linarith))
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds W₁ hr₁_pos) fun W hW_ball ↦ ?_
    have hWW₁ : ‖W - W₁‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hW_ball
    have hW_in_r₀ : W ∈ Metric.ball Z₀ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖W - Z₀‖ ≤ ‖W - W₁‖ + ‖W₁ - Z₀‖ := norm_sub_le_norm_sub_add_norm_sub W W₁ Z₀
      have hr₁_sub : r₁ ≤ r₀ - ‖W₁ - Z₀‖ := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hW_σ₁_ε' : ‖W - σ₁.linearCharge‖ < thinDeformRadius σ₁ ε' := by
      rw [hσ₁_charge]
      exact hWW₁.trans_le (min_le_left _ _)
    have hW_σ₁_64 : ‖W - σ₁.linearCharge‖ < thinDeformRadius σ₁ (1 / 64) :=
      hW_σ₁_ε'.trans_le (thinDeformRadius_mono σ₁ hε'_pos.le hε'_le64 le_rfl)
    let τ' : BridgelandStabilitySpace D v := deformedStability σ₁ Γ hv hW_σ₁_64
    have hτ'_edist : σ₁.slicing.edist τ'.slicing ≤ ENNReal.ofReal ε' :=
      edist_slicing_deformedStability_le σ₁ Γ hv (hW := hW_σ₁_64) hε'_pos hε'_le64 hW_σ₁_ε'
    have hsW_τ'_lt : (s W).slicing.edist τ'.slicing < ENNReal.ofReal (1 / 4) := by
      calc (s W).slicing.edist τ'.slicing
        _ ≤ (s W).slicing.edist σ₀.slicing + σ₀.slicing.edist τ'.slicing :=
            (s W).slicing.edist_triangle σ₀.slicing τ'.slicing
        _ ≤ (s W).slicing.edist σ₀.slicing +
              (σ₀.slicing.edist σ₁.slicing + σ₁.slicing.edist τ'.slicing) :=
            add_le_add le_rfl (σ₀.slicing.edist_triangle σ₁.slicing τ'.slicing)
        _ = σ₀.slicing.edist (s W).slicing +
              (σ₀.slicing.edist σ₁.slicing + σ₁.slicing.edist τ'.slicing) := by
            rw [Slicing.edist_comm]
        _ ≤ ENNReal.ofReal (1 / 64) +
              (ENNReal.ofReal (1 / 64) + ENNReal.ofReal (1 / 64)) :=
            add_le_add (hs_edist hW_in_r₀)
              (add_le_add hσ₁_edist (hτ'_edist.trans (ENNReal.ofReal_le_ofReal hε'_le64)))
        _ = ENNReal.ofReal (3 / 64) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
        _ < ENNReal.ofReal (1 / 4) :=
            (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    have hsW_eq : s W = τ' :=
      BridgelandStabilitySpace.eq_of_chargeProj_eq_of_slicing_edist_lt_quarter
        (hs_charge hW_in_r₀) hsW_τ'_lt
    change edist (s W) σ₁ < ε_enn
    rw [hsW_eq, BridgelandStabilitySpace.edist_def, Slicing.edist_comm]
    have hnorm_le : ‖τ'.linearCharge - σ₁.linearCharge‖ ≤ δ / 3 := by
      change ‖W - σ₁.linearCharge‖ ≤ δ / 3
      rw [hσ₁_charge]
      have hr₁_δ : r₁ ≤ δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
      exact hWW₁.le.trans hr₁_δ
    calc σ₁.slicing.edist τ'.slicing + ENNReal.ofReal ‖τ'.linearCharge - σ₁.linearCharge‖
      _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) :=
          add_le_add (hτ'_edist.trans (ENNReal.ofReal_le_ofReal hε'_le_δ))
            (ENNReal.ofReal_le_ofReal hnorm_le)
      _ = ENNReal.ofReal (2 * δ / 3) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          ring_nf
      _ < ENNReal.ofReal δ :=
          (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (by linarith)
      _ ≤ ε_enn := hδ_le
  let src : Set (BridgelandStabilitySpace D v) :=
    BridgelandStabilitySpace.chargeProj D v ⁻¹' Metric.ball Z₀ r₀ ∩
      Metric.eball σ₀ (ENNReal.ofReal (1 / 16))
  let e : OpenPartialHomeomorph (BridgelandStabilitySpace D v) (V →L[ℝ] ℂ) :=
    { toFun := BridgelandStabilitySpace.chargeProj D v
      invFun := s
      source := src
      target := Metric.ball Z₀ r₀
      map_source' := fun _ h ↦ h.1
      map_target' := fun W hW ↦ by
        refine ⟨?_, ?_⟩
        · rw [Set.mem_preimage, hs_charge hW]
          exact hW
        · rw [Metric.mem_eball, BridgelandStabilitySpace.edist_def, Slicing.edist_comm]
          have hW_norm : ‖(s W).linearCharge - σ₀.linearCharge‖ ≤ 1 / 32 := by
            have hch : (s W).linearCharge = W := hs_charge hW
            have hd : ‖W - Z₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hW
            rw [hch]
            exact hd.le.trans hr₀_le_32
          calc σ₀.slicing.edist (s W).slicing +
                ENNReal.ofReal ‖(s W).linearCharge - σ₀.linearCharge‖
            _ ≤ ENNReal.ofReal (1 / 64) + ENNReal.ofReal (1 / 32) :=
                add_le_add (hs_edist hW) (ENNReal.ofReal_le_ofReal hW_norm)
            _ = ENNReal.ofReal (3 / 64) := by
                rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
                norm_num
            _ < ENNReal.ofReal (1 / 16) :=
                (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      left_inv' := fun σ hσ ↦ by
        have hch : BridgelandStabilitySpace.chargeProj D v
            (s (BridgelandStabilitySpace.chargeProj D v σ)) =
              BridgelandStabilitySpace.chargeProj D v σ := hs_charge hσ.1
        have hσ_ed : σ₀.slicing.edist σ.slicing < ENNReal.ofReal (1 / 16) := by
          have hb : edist σ σ₀ < ENNReal.ofReal (1 / 16) := hσ.2
          rw [BridgelandStabilitySpace.edist_def, Slicing.edist_comm] at hb
          exact lt_of_le_of_lt le_self_add hb
        have htot : (s (BridgelandStabilitySpace.chargeProj D v σ)).slicing.edist σ.slicing <
            ENNReal.ofReal (1 / 4) := by
          calc (s (BridgelandStabilitySpace.chargeProj D v σ)).slicing.edist σ.slicing
            _ ≤ (s (BridgelandStabilitySpace.chargeProj D v σ)).slicing.edist σ₀.slicing +
                  σ₀.slicing.edist σ.slicing :=
                (s (BridgelandStabilitySpace.chargeProj D v σ)).slicing.edist_triangle
                  σ₀.slicing σ.slicing
            _ = σ₀.slicing.edist (s (BridgelandStabilitySpace.chargeProj D v σ)).slicing +
                  σ₀.slicing.edist σ.slicing := by
                rw [Slicing.edist_comm]
            _ < ENNReal.ofReal (1 / 32) + ENNReal.ofReal (1 / 16) :=
                ENNReal.add_lt_add
                  (lt_of_le_of_lt (hs_edist hσ.1)
                    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)))
                  hσ_ed
            _ = ENNReal.ofReal (3 / 32) := by
                rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
                norm_num
            _ ≤ ENNReal.ofReal (1 / 4) :=
                ENNReal.ofReal_le_ofReal (by norm_num)
        exact BridgelandStabilitySpace.eq_of_chargeProj_eq_of_slicing_edist_lt_quarter hch htot
      right_inv' := fun W hW ↦ hs_charge hW
      open_source :=
        (Metric.isOpen_ball.preimage
          (BridgelandStabilitySpace.continuous_chargeProj v)).inter Metric.isOpen_eball
      open_target := Metric.isOpen_ball
      continuousOn_toFun := (BridgelandStabilitySpace.continuous_chargeProj v).continuousOn
      continuousOn_invFun := hs_cont }
  refine ⟨e, ⟨Metric.mem_ball_self hr₀_pos, ?_⟩, rfl⟩
  rw [Metric.mem_eball, edist_self]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

/-- Under the hypotheses of Bridgeland's deformation theorem, `chargeProj D v` is an open map. -/
theorem BridgelandStabilitySpace.isOpenMap_chargeProj [IsTriangulated D] [FiniteDimensional ℝ V]
    (v : TauCeti.TriangulatedK0 D →+ V) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, v x ∈ Γ) :
    IsOpenMap (BridgelandStabilitySpace.chargeProj D v) :=
  (bridgeland_deformation_isLocalHomeomorph v Γ hv).isOpenMap

/-- Under the hypotheses of Bridgeland's deformation theorem, the image of `chargeProj D v` is an
open subset of `V →L[ℝ] ℂ`. -/
theorem BridgelandStabilitySpace.isOpen_range_chargeProj [IsTriangulated D] [FiniteDimensional ℝ V]
    (v : TauCeti.TriangulatedK0 D →+ V) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, v x ∈ Γ) :
    IsOpen (Set.range (BridgelandStabilitySpace.chargeProj D v)) :=
  (BridgelandStabilitySpace.isOpenMap_chargeProj v Γ hv).isOpen_range

/-- Local complex chart homeomorphism around every stability condition `σ ∈ Stab_v(D)`: there
exists an `OpenPartialHomeomorph` from `Stab_v(D)` to `V →L[ℝ] ℂ` containing `σ` in its open source
and agreeing with `chargeProj D v` on `source`. -/
theorem BridgelandStabilitySpace.exists_openPartialHomeomorph_chargeProj
    [IsTriangulated D] [FiniteDimensional ℝ V]
    (v : TauCeti.TriangulatedK0 D →+ V) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, v x ∈ Γ) (σ : BridgelandStabilitySpace D v) :
    ∃ e : OpenPartialHomeomorph (BridgelandStabilitySpace D v) (V →L[ℝ] ℂ),
      σ ∈ e.source ∧ Set.EqOn (BridgelandStabilitySpace.chargeProj D v) e e.source := by
  obtain ⟨e, hmem, heq⟩ := bridgeland_deformation_isLocalHomeomorph v Γ hv σ
  exact ⟨e, hmem, fun τ _ ↦ congrFun heq τ⟩

variable (D) in
/-- Determinant wall `{σ ∈ Stab_v(D) | Im(Z_σ x) Re(Z_σ y) = Im(Z_σ y) Re(Z_σ x)}` pulled back to
`BridgelandStabilitySpace D v`. -/
def stabilityDeterminantWall (v : TauCeti.TriangulatedK0 D →+ V) (x y : V) :
    Set (BridgelandStabilitySpace D v) :=
  BridgelandStabilitySpace.chargeProj D v ⁻¹' determinantWall V x y

/-- Definitional unfolding of `stabilityDeterminantWall`. -/
theorem stabilityDeterminantWall_def (v : TauCeti.TriangulatedK0 D →+ V) (x y : V) :
    stabilityDeterminantWall D v x y =
      BridgelandStabilitySpace.chargeProj D v ⁻¹' determinantWall V x y := rfl

/-- Membership characterization of `stabilityDeterminantWall D v x y`. -/
@[simp, grind =]
theorem mem_stabilityDeterminantWall_iff {v : TauCeti.TriangulatedK0 D →+ V} {x y : V}
    {σ : BridgelandStabilitySpace D v} :
    σ ∈ stabilityDeterminantWall D v x y ↔
      (σ.linearCharge x).im * (σ.linearCharge y).re =
        (σ.linearCharge y).im * (σ.linearCharge x).re :=
  mem_determinantWall_iff

/-- Every `stabilityDeterminantWall D v x y` is closed in `BridgelandStabilitySpace D v`. -/
theorem isClosed_stabilityDeterminantWall (v : TauCeti.TriangulatedK0 D →+ V) (x y : V) :
    IsClosed (stabilityDeterminantWall D v x y) :=
  (isClosed_determinantWall x y).preimage (BridgelandStabilitySpace.continuous_chargeProj v)

variable (D) in
/-- Wall of marginal stability `{σ ∈ Stab_v(D) | Z_σ ∈ marginalWall V x y}` inside `Stab_v(D)`. -/
def stabilityMarginalWall (v : TauCeti.TriangulatedK0 D →+ V) (x y : V) :
    Set (BridgelandStabilitySpace D v) :=
  BridgelandStabilitySpace.chargeProj D v ⁻¹' marginalWall V x y

/-- Definitional unfolding of `stabilityMarginalWall`. -/
theorem stabilityMarginalWall_def (v : TauCeti.TriangulatedK0 D →+ V) (x y : V) :
    stabilityMarginalWall D v x y =
      BridgelandStabilitySpace.chargeProj D v ⁻¹' marginalWall V x y := rfl

/-- Phase alignment criterion for `stabilityMarginalWall D v x y` on upper-half-plane vectors. -/
theorem mem_stabilityMarginalWall_iff_bridgelandPhase_eq {v : TauCeti.TriangulatedK0 D →+ V}
    {x y : V} {σ : BridgelandStabilitySpace D v}
    (hx : (σ.linearCharge x).MemSemiClosedUpperHalfPlane)
    (hy : (σ.linearCharge y).MemSemiClosedUpperHalfPlane) :
    σ ∈ stabilityMarginalWall D v x y ↔
      (σ.linearCharge x).bridgelandPhase = (σ.linearCharge y).bridgelandPhase :=
  mem_marginalWall_iff_bridgelandPhase_eq hx hy

/-- For `ℝ`-linearly independent classes `x, y ∈ V`, `stabilityDeterminantWall D v x y` is nowhere
dense in `BridgelandStabilitySpace D v`. -/
theorem isNowhereDense_stabilityDeterminantWall [IsTriangulated D] [FiniteDimensional ℝ V]
    (v : TauCeti.TriangulatedK0 D →+ V) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, v x ∈ Γ) {x y : V}
    (hli : LinearIndependent ℝ ![x, y]) :
    IsNowhereDense (stabilityDeterminantWall D v x y) := by
  have hcont := BridgelandStabilitySpace.continuous_chargeProj v
  have hopen := BridgelandStabilitySpace.isOpenMap_chargeProj v Γ hv
  have hnd := isNowhereDense_determinantWall hli
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem] at hnd ⊢
  intro σ hσ
  have hcl : closure (stabilityDeterminantWall D v x y) ⊆
      BridgelandStabilitySpace.chargeProj D v ⁻¹' closure (determinantWall V x y) :=
    hcont.closure_preimage_subset (determinantWall V x y)
  have hop : IsOpen (BridgelandStabilitySpace.chargeProj D v ''
      interior (closure (stabilityDeterminantWall D v x y))) :=
    hopen _ isOpen_interior
  have hsub : BridgelandStabilitySpace.chargeProj D v ''
      interior (closure (stabilityDeterminantWall D v x y)) ⊆
        closure (determinantWall V x y) := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact hcl (interior_subset hτ)
  exact hnd (BridgelandStabilitySpace.chargeProj D v σ)
    (hop.subset_interior_iff.mpr hsub ⟨σ, hσ, rfl⟩)

/-- For `ℝ`-linearly independent classes `x, y ∈ V`, `stabilityMarginalWall D v x y` is nowhere
dense in `BridgelandStabilitySpace D v`. -/
theorem isNowhereDense_stabilityMarginalWall [IsTriangulated D] [FiniteDimensional ℝ V]
    (v : TauCeti.TriangulatedK0 D →+ V) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, v x ∈ Γ) {x y : V}
    (hli : LinearIndependent ℝ ![x, y]) :
    IsNowhereDense (stabilityMarginalWall D v x y) :=
  (isNowhereDense_stabilityDeterminantWall v Γ hv hli).mono
    (Set.preimage_mono fun _ h ↦ h.1)

variable (D) in
/-- Open **chamber complement** `Stab_v(D) \ ⋃_{(x, y) ∈ W} stabilityDeterminantWall D v x y`
away from a finite family `W : Finset (V × V)` of walls. -/
def stabilityChamberComplement (v : TauCeti.TriangulatedK0 D →+ V) (W : Finset (V × V)) :
    Set (BridgelandStabilitySpace D v) :=
  (⋃ p ∈ W, stabilityDeterminantWall D v p.1 p.2)ᶜ

/-- Definitional unfolding of `stabilityChamberComplement`. -/
theorem stabilityChamberComplement_def (v : TauCeti.TriangulatedK0 D →+ V) (W : Finset (V × V)) :
    stabilityChamberComplement D v W = (⋃ p ∈ W, stabilityDeterminantWall D v p.1 p.2)ᶜ := rfl

/-- For any finite wall family `W`, `stabilityChamberComplement D v W` is open in `Stab_v(D)`. -/
theorem isOpen_stabilityChamberComplement (v : TauCeti.TriangulatedK0 D →+ V)
    (W : Finset (V × V)) :
    IsOpen (stabilityChamberComplement D v W) :=
  (W.finite_toSet.isClosed_biUnion fun p _ ↦
    isClosed_stabilityDeterminantWall v p.1 p.2).isOpen_compl

/-- **Open-Dense Wall-Chamber Theorem**: for any finite family `W : Finset (V × V)` of `ℝ`-linearly
independent class pairs, the wall-free chamber locus `stabilityChamberComplement D v W` is open and
dense in `BridgelandStabilitySpace D v`. -/
theorem dense_stabilityChamberComplement [IsTriangulated D] [FiniteDimensional ℝ V]
    (v : TauCeti.TriangulatedK0 D →+ V) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, v x ∈ Γ) (W : Finset (V × V))
    (hli : ∀ p ∈ W, LinearIndependent ℝ ![p.1, p.2]) :
    Dense (stabilityChamberComplement D v W) := by
  have hnd : IsNowhereDense (⋃ p ∈ W, stabilityDeterminantWall D v p.1 p.2) := by
    classical
    induction W using Finset.induction_on with
    | empty => simp [isNowhereDense_empty]
    | @insert p₀ S hp₀ ih =>
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact (isNowhereDense_stabilityDeterminantWall v Γ hv
        (hli p₀ (Finset.mem_insert_self p₀ S))).union
        (ih fun p hp ↦ hli p (Finset.mem_insert_of_mem hp))
  have hclosed : IsClosed (⋃ p ∈ W, stabilityDeterminantWall D v p.1 p.2) :=
    W.finite_toSet.isClosed_biUnion fun p _ ↦ isClosed_stabilityDeterminantWall v p.1 p.2
  rw [stabilityChamberComplement_def]
  exact (isClosed_isNowhereDense_iff_compl.mp ⟨hclosed, hnd⟩).2

end DeformationAndChambers

/-! ### 4. Authentic Non-Degenerate Witnesses on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` -/

section ConcreteWitnesses

attribute [local instance] HasDerivedCategory.standard

/-- Local `EssentiallySmall` instance on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoundedDerivedRatManifold :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{0} _

/-- Explicit non-degenerate witness on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` under standard
Lean axioms: `chargeProj` is locally injective on the `1/8`-ball around
`boundedDerivedRatStabilityPoint`, yet is *not* globally injective on `Stab_v(D^b(FGMod_ℚ))` due
to `deck 1`. -/
theorem boundedDerivedRat_localInjectivity_and_deck_witness :
    let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
    Set.InjOn (BridgelandStabilitySpace.chargeProj D boundedDerivedRatEuclideanMap)
      (Metric.eball boundedDerivedRatStabilityPoint (ENNReal.ofReal (1 / 8 : ℝ))) ∧
      ¬ Function.Injective
        (BridgelandStabilitySpace.chargeProj D boundedDerivedRatEuclideanMap) :=
  ⟨BridgelandStabilitySpace.injOn_chargeProj_eball_eighth
      boundedDerivedRatEuclideanMap boundedDerivedRatStabilityPoint,
    BridgelandStabilitySpace.not_injective_chargeProj boundedDerivedRatEuclideanMap
      ⟨boundedDerivedRatStabilityPoint⟩
      ⟨boundedDerivedRatLineObj, hasSupportProperty_boundedDerivedRatPreStability.1⟩⟩

end ConcreteWitnesses

end CategoryTheory.Triangulated
