module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier

import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GolayUniqueness
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four
import TauCeti.InformationTheory.Coding.A2
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
import TauCeti.InformationTheory.Coding.D4
import TauCeti.InformationTheory.Coding.TernaryGolay
import TauCeti.InformationTheory.Coding.Weight.Divisibility
import TauCeti.LinearAlgebra.FiniteBilinearModule.CoordinatePower
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.A1TwentyFour
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.A2Twelfth
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.D4Six.Glue
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Glue.GolayRows
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Glue.IdentifiedRows
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.TableRow.D4Sixth
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.GlueAlphabet.CosetMinimum
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.GlueAlphabet.Quaternary
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Glued
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.OrthogonalSum
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Triality

/-!
# Uniqueness of Glue Codes for the Three Code-Based Rootful Niemeier Types

This module proves, under standard Lean axioms, that for each of the three code-based rootful
Niemeier root systems — $D_4^6$ (Hexacode), $A_2^{12}$ (extended ternary Golay code), and
$A_1^{24}$ (extended binary Golay code) — every root-free Lagrangian glue subgroup `H` produces a
glued lattice isometric to the canonical Niemeier lattice:
- `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_d4Sixth`
- `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_a2Twelfth`
- `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_a1TwentyFourth`
- `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_of_isGolay`

Each case translates the glue-minimum and Lagrangian hypotheses into code parameters, applies the
corresponding code-uniqueness theorem from `PaperLib.CodingTheory`, and lifts the resulting code
equivalence to an isometry of the glued lattice via root-lattice automorphisms (triality and
coordinate reflection for $D_4$, sign changes for $A_2$, and coordinate permutations for $A_1$).
-/

public section

namespace PaperLib.NiemeierClassification

open PaperLib TauCeti TauCeti.IntegralLattice TauCeti.DynkinType TauCeti.RootfulNiemeierType

/-! ### Part 1: Type $D_4^6$ (Hexacode) -/

section D4Sixth

/-- Negating the last coordinate on `ℚ⁴`, as a linear equivalence. -/
private def checkerboardFlipLinearEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun x i := if i = 3 then -x i else x i
  invFun x i := if i = 3 then -x i else x i
  map_add' x y := by
    ext i
    by_cases hi : i = 3 <;> simp [hi]
    ring
  map_smul' c x := by
    ext i
    by_cases hi : i = 3 <;> simp [hi]
  left_inv x := by
    ext i
    by_cases hi : i = 3 <;> simp [hi]
  right_inv x := by
    ext i
    by_cases hi : i = 3 <;> simp [hi]

private lemma checkerboardFlip_mem_carrier {x : Fin 4 → ℚ} (hx : x ∈ checkerboardCarrier 4) :
    checkerboardFlipLinearEquiv x ∈ checkerboardCarrier 4 := by
  rw [mem_checkerboardCarrier_iff] at hx ⊢
  obtain ⟨hint, m, hm⟩ := hx
  obtain ⟨z3, hz3⟩ := hint 3
  refine ⟨fun i ↦ ?_, m - z3, ?_⟩
  · by_cases hi : i = 3
    · subst hi; exact ⟨-z3, by simp [checkerboardFlipLinearEquiv, hz3]⟩
    · obtain ⟨zi, hzi⟩ := hint i
      exact ⟨zi, by simp [checkerboardFlipLinearEquiv, hi, hzi]⟩
  · simp only [Fin.sum_univ_four, checkerboardFlipLinearEquiv, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk] at hm ⊢
    norm_num at hm ⊢
    linarith [hz3]

/-- The reflection of the `D₄` checkerboard lattice negating the fourth coordinate. It fixes the
vector class and swaps the spinor and cospinor classes in the discriminant group. -/
private noncomputable def checkerboardFlip :
    Isometry (checkerboardLattice 4) (checkerboardLattice 4) where
  toIsometryEquiv :=
    { toLinearEquiv := checkerboardFlipLinearEquiv
      map_app' x y := by
        rw [checkerboardLattice_form_apply, checkerboardLattice_form_apply]
        simp only [Fin.sum_univ_four, checkerboardFlipLinearEquiv]
        norm_num }
  map_carrier := by
    rw [checkerboardLattice_carrier]
    refine le_antisymm ?_ fun x hx ↦ ⟨checkerboardFlipLinearEquiv x,
      checkerboardFlip_mem_carrier hx, checkerboardFlipLinearEquiv.apply_symm_apply x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact checkerboardFlip_mem_carrier hx

private lemma checkerboardFlip_apply (x : Fin 4 → ℚ) (i : Fin 4) :
    checkerboardFlip x i = if i = 3 then -x i else x i := rfl

private lemma discriminantGroupEquiv_checkerboardFlip_vector :
    checkerboardFlip.discriminantGroupEquiv (checkerboardVectorClass 4) =
      checkerboardVectorClass 4 := by
  conv_lhs => rw [checkerboardVectorClass_def]
  rw [Isometry.discriminantGroupEquiv_mk, mk_eq_checkerboardVectorClass_iff,
    Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum ![0, 0, 0, -2] (fun i ↦ ?_) ⟨-1, by decide⟩
  fin_cases i <;>
    simp [checkerboardFlip_apply, checkerboardVector_apply, Fin.top_eq_last]
  norm_num

private lemma discriminantGroupEquiv_checkerboardFlip_spinor :
    checkerboardFlip.discriminantGroupEquiv (checkerboardSpinorClass 4) =
      checkerboardCospinorClass 4 := by
  rw [checkerboardSpinorClass_def, Isometry.discriminantGroupEquiv_mk,
    mk_eq_checkerboardCospinorClass_iff, Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum 0 (fun i ↦ ?_) ⟨0, by decide⟩
  fin_cases i <;>
    simp [checkerboardFlip_apply, checkerboardSpinor_apply, checkerboardCospinor_apply,
      Fin.top_eq_last]
  norm_num

private lemma discriminantGroupEquiv_checkerboardFlip_cospinor :
    checkerboardFlip.discriminantGroupEquiv (checkerboardCospinorClass 4) =
      checkerboardSpinorClass 4 := by
  rw [checkerboardCospinorClass_def, Isometry.discriminantGroupEquiv_mk,
    mk_eq_checkerboardSpinorClass_iff, Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum 0 (fun i ↦ ?_) ⟨0, by decide⟩
  fin_cases i <;>
    simp [checkerboardFlip_apply, checkerboardSpinor_apply, checkerboardCospinor_apply,
      Fin.top_eq_last]
  norm_num

private lemma discriminantGroupEquiv_checkerboardFlip_quaternary
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (y : F) :
    checkerboardFlip.discriminantGroupEquiv
        (typeD4QuaternaryDiscriminantQuadraticIsometry hF hω y) =
      typeD4QuaternaryDiscriminantQuadraticIsometry hF hω (y ^ 2) := by
  obtain ⟨i, rfl⟩ := (finFourEquiv hF hω).surjective y
  have hω3 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hω4 : (ω ^ 2) ^ 2 = ω := by linear_combination ω * hω3
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, finFourEquiv_apply, Matrix.cons_val]
  · simp only [zero_pow (by decide : 2 ≠ 0), map_zero]
    exact map_zero _
  · rw [one_pow, typeD4QuaternaryDiscriminantQuadraticIsometry_one,
      discriminantGroupEquiv_checkerboardFlip_vector]
  · rw [typeD4QuaternaryDiscriminantQuadraticIsometry_root,
      typeD4QuaternaryDiscriminantQuadraticIsometry_root_sq,
      discriminantGroupEquiv_checkerboardFlip_spinor]
  · rw [hω4, typeD4QuaternaryDiscriminantQuadraticIsometry_root,
      typeD4QuaternaryDiscriminantQuadraticIsometry_root_sq,
      discriminantGroupEquiv_checkerboardFlip_cospinor]

private noncomputable def typeD4Flip (ht : (D 4).IsSimplyLaced) :
    Isometry ((D 4).rootLattice ht) ((D 4).rootLattice ht) :=
  (rootLatticeIsometryCheckerboard 4 le_rfl ht).symm.conjMulEquiv checkerboardFlip

private lemma discriminantGroupEquiv_typeD4Flip_glueAlphabet
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hv : (D 4).Valid) (ht : (D 4).IsSimplyLaced) (x : (D 4).glueAlphabet ht) :
    (typeD4Flip ht).discriminantGroupEquiv ((D 4).glueAlphabetIsometry hv ht x) =
      (D 4).glueAlphabetIsometry hv ht
        ((typeD4GlueAlphabetQuaternaryIsometry hF hω).symm
          ((typeD4GlueAlphabetQuaternaryIsometry hF hω x) ^ 2)) := by
  rw [glueAlphabetIsometry_D_four_apply hF hω hv ht x,
    glueAlphabetIsometry_D_four_apply hF hω hv ht,
    QuadraticMap.IsometryEquiv.apply_symm_apply]
  let z : (checkerboardLattice 4).DiscriminantGroup :=
    typeD4QuaternaryDiscriminantQuadraticIsometry hF hω
      (typeD4GlueAlphabetQuaternaryIsometry hF hω x)
  change ((rootLatticeIsometryCheckerboard 4 le_rfl ht).symm.conjMulEquiv
    checkerboardFlip).discriminantGroupEquiv
      ((rootLatticeIsometryCheckerboard 4 le_rfl ht).symm.discriminantGroupEquiv z) = _
  rw [Isometry.discriminantGroupEquiv_conjMulEquiv_apply]
  exact congrArg (rootLatticeIsometryCheckerboard 4 le_rfl ht).symm.discriminantGroupEquiv
    (discriminantGroupEquiv_checkerboardFlip_quaternary hF hω _)

/-- Every additive automorphism of a field `F` of cardinality `4` is either multiplication by a
nonzero scalar `a` or Frobenius squaring followed by multiplication by `a`, hence is realized by an
isometry of the `D₄` root lattice. -/
private lemma exists_typeD4Isometry_of_addEquiv
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hv : (D 4).Valid) (ht : (D 4).IsSimplyLaced) (α : F ≃+ F) :
    ∃ f : Isometry ((D 4).rootLattice ht) ((D 4).rootLattice ht),
      ∀ x : (D 4).glueAlphabet ht,
        (D 4).glueAlphabetIsometry hv ht
            ((typeD4GlueAlphabetQuaternaryIsometry hF hω).symm
              (α (typeD4GlueAlphabetQuaternaryIsometry hF hω x))) =
          f.discriminantQuadraticIsometry ((D 4).isEven_rootLattice ht)
            ((D 4).glueAlphabetIsometry hv ht x) := by
  classical
  have h2 : (2 : F) = 0 := two_eq_zero_of_natCard_eq_four hF
  have hω3 : ω ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  obtain ⟨hω0, hω1⟩ := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mp hω
  have h1ω : 1 + ω = ω ^ 2 := by linear_combination -hω + (1 + ω) * h2
  have hα1_ne : α 1 ≠ 0 := fun h ↦ one_ne_zero (α.injective (h.trans (map_zero α).symm))
  let a : Fˣ := Units.mk0 (α 1) hα1_ne
  have ha_val : (a : F) = α 1 := rfl
  have hfour : ∀ z : F, z = 0 ∨ z = 1 ∨ z = ω ∨ z = ω ^ 2 := fun z ↦ by
    have : Fintype F := Fintype.ofFinite F
    have hz : z ∈ (Finset.univ : Finset F) := Finset.mem_univ z
    rw [univ_eq_zero_one_root_sq hF hω] at hz
    simpa [Finset.mem_insert, Finset.mem_singleton] using hz
  have hβ_ne0 : (a⁻¹ : Fˣ) * α ω ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (fun h ↦ hω0 (α.injective (h.trans (map_zero α).symm)))
  have hβ_ne1 : (a⁻¹ : Fˣ) * α ω ≠ 1 := fun h ↦ by
    have hαeq : α ω = α 1 := by
      calc α ω = (a : F) * ((a⁻¹ : Fˣ) * α ω) := by simp
        _ = α 1 := by rw [h, mul_one, ha_val]
    exact hω1 (α.injective hαeq)
  rcases hfour ((a⁻¹ : Fˣ) * α ω) with h | h | h | h
  · exact absurd h hβ_ne0
  · exact absurd h hβ_ne1
  · refine ⟨typeD4ScalarIsometry ht hF hω a, fun x ↦ ?_⟩
    have hdq : (typeD4ScalarIsometry ht hF hω a).discriminantQuadraticIsometry
        ((D 4).isEven_rootLattice ht) ((D 4).glueAlphabetIsometry hv ht x) =
        (typeD4ScalarIsometry ht hF hω a).discriminantGroupEquiv
          ((D 4).glueAlphabetIsometry hv ht x) :=
      Isometry.discriminantQuadraticIsometry_apply _ _ _
    rw [hdq, discriminantGroupEquiv_typeD4ScalarIsometry_glueAlphabetIsometry ht hv hF hω a x]
    congr 2
    have hαω : α ω = (a : F) * ω := by
      calc α ω = (a : F) * ((a⁻¹ : Fˣ) * α ω) := by simp
        _ = (a : F) * ω := by rw [h]
    rcases hfour (typeD4GlueAlphabetQuaternaryIsometry hF hω x) with hy | hy | hy | hy
    · simp [hy]
    · simp [hy, ha_val]
    · simp [hy, hαω]
    · rw [hy, ← h1ω, map_add, ← ha_val, hαω, mul_add, mul_one]
  · refine ⟨(typeD4Flip ht).trans (typeD4ScalarIsometry ht hF hω a), fun x ↦ ?_⟩
    let z : ((D 4).rootLattice ht).DiscriminantGroup := (D 4).glueAlphabetIsometry hv ht x
    have hdq :
        ((typeD4Flip ht).trans (typeD4ScalarIsometry ht hF hω a)).discriminantQuadraticIsometry
          ((D 4).isEven_rootLattice ht) z =
        ((typeD4Flip ht).trans (typeD4ScalarIsometry ht hF hω a)).discriminantGroupEquiv z :=
      Isometry.discriminantQuadraticIsometry_apply _ _ _
    change _ = ((typeD4Flip ht).trans
      (typeD4ScalarIsometry ht hF hω a)).discriminantQuadraticIsometry _ z
    rw [hdq, Isometry.discriminantGroupEquiv_trans, LinearEquiv.trans_apply]
    change _ = (typeD4ScalarIsometry ht hF hω a).discriminantGroupEquiv
      ((typeD4Flip ht).discriminantGroupEquiv ((D 4).glueAlphabetIsometry hv ht x))
    rw [discriminantGroupEquiv_typeD4Flip_glueAlphabet hF hω hv ht x,
      discriminantGroupEquiv_typeD4ScalarIsometry_glueAlphabetIsometry ht hv hF hω a,
      QuadraticMap.IsometryEquiv.apply_symm_apply]
    congr 2
    have hαω : α ω = (a : F) * ω ^ 2 := by
      calc α ω = (a : F) * ((a⁻¹ : Fˣ) * α ω) := by simp
        _ = (a : F) * ω ^ 2 := by rw [h]
    have hω4 : (ω ^ 2) ^ 2 = ω := by linear_combination ω * hω3
    rcases hfour (typeD4GlueAlphabetQuaternaryIsometry hF hω x) with hy | hy | hy | hy
    · simp [hy]
    · simp [hy, ha_val]
    · simp [hy, hαω]
    · rw [hy, hω4, ← h1ω, map_add, ← ha_val, hαω]
      linear_combination (a : F) * hω - (a : F) * ω * h2

private lemma d4SixthGlueModuleIsometry_eq_piGlueAlphabetCongr (w : d4Sixth.glueModule) :
    d4SixthGlueModuleIsometry w =
      piGlueAlphabetCongr d4Sixth.componentType d4Sixth.isSimplyLaced_componentType
        (finCongr length_components_d4Sixth.symm) (fun _ ↦ componentType_d4Sixth _) w := by
  ext j
  rw [piGlueAlphabetCongr_apply]
  have h1 := glueModuleIsometry_apply d4Sixth (fun _ : Fin 6 ↦ isSimplyLaced_D 4)
    (rfl : d4Sixth.components.length = 6) (fun i ↦ (componentType_d4Sixth i).symm) w j
  exact h1

/-- Any root-free Lagrangian glue subgroup of `D₄⁶` yields a glued lattice isometric to the
canonical Niemeier lattice of type `D₄⁶`. -/
theorem nonempty_isometry_gluedLattice_d4Sixth
    (H : AddSubgroup d4Sixth.glueModule)
    (hH : d4Sixth.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (d4Sixth.componentType i).glueMinimum
        (d4Sixth.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (gluedLattice d4Sixth.componentType d4Sixth.isSimplyLaced_componentType
        d4Sixth.valid_componentType H hH.isIsotropic)
      d4Sixth.lattice) := by
  classical
  let F := GaloisField 2 2
  have hF : Nat.card F = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  let ψ : FiniteQuadraticModule.Isometry d4Sixth.glueModule
      ((typeD4QuaternaryQuadraticModule hF).coordinatePower (Fin 6)) :=
    d4SixthGlueModuleIsometry.trans (d4SixQuaternaryIsometry hF hω)
  let K : AddSubgroup (Fin 6 → F) := H.map ψ.toAddEquiv
  have hKLag : ((typeD4QuaternaryQuadraticModule hF).coordinatePower (Fin 6)).IsLagrangian K :=
    (FiniteQuadraticModule.Isometry.isLagrangian_map_iff _ ψ H).mpr hH
  have hKcard : Nat.card K = 64 := by
    have hsq := FiniteBilinearModule.IsLagrangian.card_sq _ hKLag.toFiniteBilinearModule
      ((isNondegenerate_typeD4QuaternaryQuadraticModule hF).coordinatePower (Fin 6))
    have hcard_amb :
        Nat.card ((typeD4QuaternaryQuadraticModule hF).coordinatePower (Fin 6)) = 4096 := by
      change Nat.card (Fin 6 → F) = 4096
      rw [Nat.card_fun, Nat.card_fin, hF]
      norm_num
    rw [hcard_amb] at hsq
    nlinarith
  have hKmin : ∀ u ∈ K, u ≠ 0 → 4 ≤ hammingNorm u := by
    intro u hu hu0
    rcases hu with ⟨w, hwH, rfl⟩
    have hw0 : w ≠ 0 := fun hw ↦ hu0 (by simp [hw])
    have h4 := hmin w hwH hw0
    have hsum1 : ∑ i, (d4Sixth.componentType i).glueMinimum
        (d4Sixth.isSimplyLaced_componentType i) (w i) =
        ∑ j, (D 4).glueMinimum (isSimplyLaced_D 4) (d4SixthGlueModuleIsometry w j) := by
      rw [d4SixthGlueModuleIsometry_eq_piGlueAlphabetCongr w]
      exact (sum_glueMinimum_piGlueAlphabetCongr d4Sixth.componentType
        d4Sixth.isSimplyLaced_componentType (fun _ ↦ isSimplyLaced_D 4)
        (finCongr length_components_d4Sixth.symm) (fun _ ↦ componentType_d4Sixth _) w).symm
    have hsum2 : ∑ j, (D 4).glueMinimum (isSimplyLaced_D 4) (d4SixthGlueModuleIsometry w j) =
        (hammingNorm (ψ w) : ℚ) := by
      rw [sum_glueMinimum_eq_hammingNorm hF hω]
      congr 2
      ext j
      exact (d4SixQuaternaryIsometry_apply hF hω (d4SixthGlueModuleIsometry w) j).symm
    rw [hsum1, hsum2] at h4
    exact_mod_cast h4
  obtain ⟨e, σ, heσ⟩ :=
    CodingTheory.exists_equiv_hexacode_of_card_64_minDist_four hF hω K hKcard hKmin
  let α : Fin 6 → (F ≃+ F) := fun j ↦
    (e j).trans
      { toFun := fun x ↦ ((d4SixHexacodeScaling hω j)⁻¹ : Fˣ) * x
        invFun := fun x ↦ (d4SixHexacodeScaling hω j : Fˣ) * x
        left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
        right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
        map_add' := fun x y ↦ mul_add _ x y }
  have hα_apply : ∀ j x, (d4SixHexacodeScaling hω j : F) * α j x = e j x := fun j x ↦ by
    change (d4SixHexacodeScaling hω j : F) * (((d4SixHexacodeScaling hω j)⁻¹ : Fˣ) * e j x) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  let g : Fin 6 → (D 4).glueAlphabet (isSimplyLaced_D 4) → (D 4).glueAlphabet (isSimplyLaced_D 4) :=
    fun j x ↦ (typeD4GlueAlphabetQuaternaryIsometry hF hω).symm
      (α j (typeD4GlueAlphabetQuaternaryIsometry hF hω x))
  have hf_ex : ∀ j : Fin 6, ∃ f : Isometry ((D 4).rootLattice (isSimplyLaced_D 4))
      ((D 4).rootLattice (isSimplyLaced_D 4)),
      ∀ x, (D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4) (g j x) =
        f.discriminantQuadraticIsometry ((D 4).isEven_rootLattice (isSimplyLaced_D 4))
          ((D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4) x) :=
    fun j ↦ exists_typeD4Isometry_of_addEquiv hF hω (valid_D.mpr le_rfl) (isSimplyLaced_D 4) (α j)
  choose f hfg using hf_ex
  let τ : Fin 6 ≃ Fin d4Sixth.components.length :=
    σ.trans (finCongr length_components_d4Sixth.symm)
  let Φ : FiniteQuadraticModule.Isometry d4Sixth.glueModule d4SixGlueModule :=
    piGlueAlphabetCongr d4Sixth.componentType d4Sixth.isSimplyLaced_componentType τ
      (fun _ ↦ componentType_d4Sixth _)
  let H₁ : AddSubgroup d4SixGlueModule := H.map Φ.toAddEquiv
  have hH₁ : d4SixGlueModule.IsIsotropic H₁ :=
    (FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ Φ H).mpr hH.isIsotropic
  have hΦ_apply : ∀ (w : d4Sixth.glueModule) (j : Fin 6),
      Φ w j = d4SixthGlueModuleIsometry w (σ j) := fun w j ↦ by
    rw [d4SixthGlueModuleIsometry_eq_piGlueAlphabetCongr w]
    change piGlueAlphabetCongr d4Sixth.componentType d4Sixth.isSimplyLaced_componentType τ _ w j = _
    rw [piGlueAlphabetCongr_apply, piGlueAlphabetCongr_apply]
    rfl
  have hΦH : ∀ w : d4Sixth.glueModule, Φ w ∈ H₁ ↔ w ∈ H := fun w ↦ by
    simp only [H₁, AddSubgroup.mem_map]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ (Φ.injective huw) ▸ hu, fun hw ↦ ⟨w, hw, rfl⟩⟩
  have hgH : ∀ v : d4SixGlueModule, (fun j ↦ g j (v j)) ∈ d4SixGlueSubgroup ↔ v ∈ H₁ := by
    intro v
    obtain ⟨w, rfl⟩ := EquivLike.surjective Φ v
    rw [hΦH w, mem_d4SixGlueSubgroup_iff hF hω]
    have hcode : d4SixHexacodeIsometry hF hω (fun j ↦ g j (Φ w j)) =
        fun j ↦ e j (ψ w (σ j)) := by
      ext j
      rw [d4SixHexacodeIsometry_apply, d4SixQuaternaryIsometry_apply,
        ← coe_d4SixHexacodeScaling hω j]
      simp only [g, QuadraticMap.IsometryEquiv.apply_symm_apply, hα_apply, hΦ_apply]
      exact congrArg (e j)
        (d4SixQuaternaryIsometry_apply hF hω (d4SixthGlueModuleIsometry w) (σ j)).symm
    rw [hcode, ← heσ (ψ w)]
    simp only [K, AddSubgroup.mem_map]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ (ψ.injective huw) ▸ hu, fun hw ↦ ⟨w, hw, rfl⟩⟩
  let e1 := gluedLatticeIsometryOfEq d4Sixth.componentType d4Sixth.isSimplyLaced_componentType
    d4Sixth.valid_componentType H hH.isIsotropic (fun _ ↦ valid_D.mpr le_rfl) hH₁ τ
    (fun _ ↦ componentType_d4Sixth _) hΦH
  let e2 := gluedLatticePiIsometry (fun _ : Fin 6 ↦ D 4) (fun _ ↦ isSimplyLaced_D 4)
    (fun _ ↦ valid_D.mpr le_rfl) H₁ hH₁ (fun _ ↦ valid_D.mpr le_rfl)
    isLagrangian_d4SixGlueSubgroup.isIsotropic f g hfg hgH
  let e3 := gluedLatticeIsometryOfEq d4Sixth.componentType d4Sixth.isSimplyLaced_componentType
    d4Sixth.valid_componentType d4Sixth.glueSubgroup d4Sixth.isIsotropic_glueSubgroup
    (fun _ ↦ valid_D.mpr le_rfl) isLagrangian_d4SixGlueSubgroup.isIsotropic
    (finCongr length_components_d4Sixth.symm) (fun _ ↦ componentType_d4Sixth _)
    (fun w ↦ by
      rw [← d4SixthGlueModuleIsometry_eq_piGlueAlphabetCongr w]
      exact d4SixthGlueModuleIsometry_mem_d4SixGlueSubgroup_iff w)
  exact ⟨(e1.trans e2).trans (e3.symm.trans (Isometry.ofEq d4Sixth.lattice_def.symm))⟩

end D4Sixth

/-! ### Part 2: Type $A_2^{12}$ (Extended Ternary Golay Code) -/

section A2Twelfth

private lemma hammingNorm_a2TwelfthGolayIsometry (w : Fin 12 → ZMod 3) :
    hammingNorm (show Fin 12 → ZMod 3 from a2TwelfthGolayIsometry w) = hammingNorm w := by
  let w₀ : a2TwelfthGlueModule := w
  simp only [hammingNorm]
  refine Finset.card_bij (fun j _ ↦ a2TwelfthDestinationToSource j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj ⊢
    have hj' : a2TwelfthGolayIsometry w₀ j ≠ 0 := hj
    rw [a2TwelfthGolayIsometry_apply w₀ j] at hj'
    intro h0
    apply hj'
    change a2TwelfthSign j • w (a2TwelfthDestinationToSource j) = 0
    rw [h0, smul_zero]
  · intro j₁ _ j₂ _ h
    exact a2TwelfthDestinationToSource.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hk
    refine ⟨a2TwelfthDestinationToSource.symm k, ?_, Equiv.apply_symm_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hval : a2TwelfthGolayIsometry w₀ (a2TwelfthDestinationToSource.symm k) =
        a2TwelfthSign (a2TwelfthDestinationToSource.symm k) • w k := by
      rw [a2TwelfthGolayIsometry_apply w₀, Equiv.apply_symm_apply]
      rfl
    intro h0
    have h0' : a2TwelfthSign (a2TwelfthDestinationToSource.symm k) • w k = 0 :=
      hval.symm.trans h0
    apply hk
    have h1 := congrArg (fun z : ZMod 3 ↦
      (a2TwelfthSign (a2TwelfthDestinationToSource.symm k))⁻¹ • z) h0'
    rw [inv_smul_smul, smul_zero] at h1
    exact h1

/-- Any root-free Lagrangian glue subgroup of `A₂¹²` yields a glued lattice isometric to the
canonical Niemeier lattice of type `A₂¹²`. -/
theorem nonempty_isometry_gluedLattice_a2Twelfth
    (H : AddSubgroup a2Twelfth.glueModule)
    (hH : a2Twelfth.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (a2Twelfth.componentType i).glueMinimum
        (a2Twelfth.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (gluedLattice a2Twelfth.componentType a2Twelfth.isSimplyLaced_componentType
        a2Twelfth.valid_componentType H hH.isIsotropic)
      a2Twelfth.lattice) := by
  let ψ : FiniteQuadraticModule.Isometry a2Twelfth.glueModule
      ((typeAStandardQuadraticModule 2).coordinatePower (Fin 12)) :=
    a2TwelfthGlueIsometry.trans a2TwelfthGolayIsometry
  let ψAdd : a2Twelfth.glueModule ≃+ (Fin 12 → ZMod 3) := ψ.toAddEquiv
  let H' : AddSubgroup (Fin 12 → ZMod 3) := H.map ψAdd
  have hH'Lag : ((typeAStandardQuadraticModule 2).coordinatePower (Fin 12)).IsLagrangian H' :=
    (FiniteQuadraticModule.Isometry.isLagrangian_map_iff _ ψ H).mpr hH
  let C : Submodule (ZMod 3) (Fin 12 → ZMod 3) := AddSubgroup.toZModSubmodule 3 H'
  have hCcard : Nat.card C = 729 := by
    have hsq := FiniteBilinearModule.IsLagrangian.card_sq _ hH'Lag.toFiniteBilinearModule
      ((isNondegenerate_typeAStandardQuadraticModule 2).coordinatePower (Fin 12))
    have hcard_amb :
        Nat.card ((typeAStandardQuadraticModule 2).coordinatePower (Fin 12)) = 531441 := by
      change Nat.card (Fin 12 → ZMod 3) = 531441
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      norm_num
    rw [hcard_amb] at hsq
    have hsq' : Nat.card H' ^ 2 = 729 ^ 2 := by exact hsq
    have hH'card : Nat.card H' = 729 :=
      Nat.pow_left_injective (by decide : 2 ≠ 0) hsq'
    have hCe : C ≃ H' := Equiv.subtypeEquivRight fun _ ↦ AddSubgroup.mem_toZModSubmodule 3
    rw [Nat.card_congr hCe]
    exact hH'card
  have hCself : C.IsSelfOrthogonal := by
    have h3 : ∀ x : Fin 12 → ZMod 3, x ∈ H' → 3 ∣ hammingNorm x :=
      (isIsotropic_coordinatePower_typeAStandardQuadraticModule_two_iff H').mp hH'Lag.isIsotropic
    rw [Submodule.isSelfOrthogonal_iff]
    intro x hx y hy
    have hx0 : x ⬝ᵥ x = 0 :=
      (dotProduct_self_eq_zero_iff_three_dvd_hammingNorm x).mpr (h3 x hx)
    have hy0 : y ⬝ᵥ y = 0 :=
      (dotProduct_self_eq_zero_iff_three_dvd_hammingNorm y).mpr (h3 y hy)
    have hxy0 : (x + y) ⬝ᵥ (x + y) = 0 :=
      (dotProduct_self_eq_zero_iff_three_dvd_hammingNorm (x + y)).mpr (h3 (x +
        y) (H'.add_mem hx hy))
    have h2 : (2 : ZMod 3) * (x ⬝ᵥ y) = 0 := by
      have hexp : (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + (2 : ZMod 3) * (x ⬝ᵥ y) + y ⬝ᵥ y := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]
        ring
      rw [hexp, hx0, hy0, zero_add, add_zero] at hxy0
      exact hxy0
    have h2ne : (2 : ZMod 3) ≠ 0 := by decide
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hCmin : ∀ x ∈ C, x ≠ 0 → 6 ≤ hammingNorm x := by
    intro x hx hx0
    rcases (AddSubgroup.mem_toZModSubmodule 3).mp hx with ⟨w, hwH, rfl⟩
    have hw0 : w ≠ 0 := fun hw ↦ hx0 (by rw [hw, map_zero])
    have h4 := hmin w hwH hw0
    have hsum : ∑ i, (a2Twelfth.componentType i).glueMinimum
        (a2Twelfth.isSimplyLaced_componentType i) (w i) =
        (2 / 3 : ℚ) * (hammingNorm (ψAdd w) : ℚ) := by
      rw [← sum_glueMinimum_a2TwelfthGlueIsometry w]
      let w₁ : Fin 12 → ZMod 3 := a2TwelfthGlueIsometry w
      change ∑ j, (A 2).glueMinimum (isSimplyLaced_A 2) (w₁ j) = _
      rw [sum_glueMinimum_A_two_eq_two_div_three_mul_hammingNorm (isSimplyLaced_A 2) w₁,
        ← hammingNorm_a2TwelfthGolayIsometry w₁]
      rfl
    rw [hsum] at h4
    have h6 : (6 : ℚ) ≤ (hammingNorm (ψAdd w) : ℚ) := by linarith
    exact_mod_cast h6
  obtain ⟨u, σ, huσ⟩ :=
    CodingTheory.exists_signedPerm_eq_ternaryGolay_of_selfOrthogonal_minDist_six
      C hCcard hCself hCmin
  let τ : Equiv.Perm (Fin 12) :=
    a2TwelfthDestinationToSource.symm.trans (σ.trans a2TwelfthDestinationToSource)
  let s : Fin 12 → ℤˣ := fun k ↦
    (a2TwelfthSign (a2TwelfthDestinationToSource.symm k))⁻¹ *
      u (a2TwelfthDestinationToSource.symm k) *
      a2TwelfthSign (σ (a2TwelfthDestinationToSource.symm k))
  let τ' : Fin 12 ≃ Fin a2Twelfth.components.length :=
    τ.trans (finCongr length_components_a2Twelfth.symm)
  let Φ : FiniteQuadraticModule.Isometry a2Twelfth.glueModule a2TwelfthGlueModule :=
    piGlueAlphabetCongr a2Twelfth.componentType a2Twelfth.isSimplyLaced_componentType τ'
      (fun _ ↦ componentType_a2Twelfth _)
  let H₁ : AddSubgroup a2TwelfthGlueModule := H.map Φ.toAddEquiv
  have hH₁ : a2TwelfthGlueModule.IsIsotropic H₁ :=
    (FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ Φ H).mpr hH.isIsotropic
  have hΦ_apply : ∀ (w : a2Twelfth.glueModule) (k : Fin 12),
      Φ w k = a2TwelfthGlueIsometry w (τ k) := fun w k ↦ by
    change piGlueAlphabetCongr a2Twelfth.componentType a2Twelfth.isSimplyLaced_componentType τ'
      _ w k = _
    rw [a2TwelfthGlueIsometry_def, piGlueAlphabetCongr_apply, piGlueAlphabetCongr_apply]
    rfl
  have hΦH : ∀ w : a2Twelfth.glueModule, Φ w ∈ H₁ ↔ w ∈ H := fun w ↦ by
    simp only [H₁, AddSubgroup.mem_map]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ (Φ.injective hvw) ▸ hv, fun hw ↦ ⟨w, hw, rfl⟩⟩
  have hfg : ∀ (k : Fin 12) (x : (A 2).glueAlphabet (isSimplyLaced_A 2)),
      (A 2).glueAlphabetIsometry (valid_A.mpr one_le_two) (isSimplyLaced_A 2) (s k • x) =
        (Isometry.unitsSMul (s k)
          ((A 2).rootLattice (isSimplyLaced_A 2))).discriminantQuadraticIsometry
          ((A 2).isEven_rootLattice (isSimplyLaced_A 2))
          ((A 2).glueAlphabetIsometry (valid_A.mpr one_le_two) (isSimplyLaced_A 2) x) := by
    intro k x
    let z : ((A 2).rootLattice (isSimplyLaced_A 2)).DiscriminantGroup :=
      (A 2).glueAlphabetIsometry (valid_A.mpr one_le_two) (isSimplyLaced_A 2) x
    have hdq : (Isometry.unitsSMul (s k)
        ((A 2).rootLattice (isSimplyLaced_A 2))).discriminantQuadraticIsometry
        ((A 2).isEven_rootLattice (isSimplyLaced_A 2)) z =
        (Isometry.unitsSMul (s k)
          ((A 2).rootLattice (isSimplyLaced_A 2))).discriminantGroupEquiv z :=
      Isometry.discriminantQuadraticIsometry_apply _ _ _
    change _ = (Isometry.unitsSMul (s k)
      ((A 2).rootLattice (isSimplyLaced_A 2))).discriminantQuadraticIsometry _ z
    rw [hdq, Isometry.discriminantGroupEquiv_unitsSMul_apply, Units.smul_def, map_zsmul]
    rfl
  have hgH : ∀ v : a2TwelfthGlueModule, (fun k ↦ s k • v k) ∈ a2TwelfthGlueSubgroup ↔ v ∈ H₁ := by
    intro v
    obtain ⟨w, rfl⟩ := EquivLike.surjective Φ v
    rw [hΦH w, mem_a2TwelfthGlueSubgroup_iff]
    let ψw : Fin 12 → ZMod 3 := ψAdd w
    have hgolay : (show Fin 12 → ZMod 3 from a2TwelfthGolayIsometry (fun k ↦ s k • Φ w k)) =
        fun j ↦ ((u j : ℤ) : ZMod 3) * ψw (σ j) := by
      ext j
      change a2TwelfthGolayIsometry (fun k ↦ s k • Φ w k) j = _
      rw [a2TwelfthGolayIsometry_apply, hΦ_apply]
      let xj : ZMod 3 := a2TwelfthGlueIsometry w (a2TwelfthDestinationToSource (σ j))
      have hψw : ψw (σ j) = a2TwelfthSign (σ j) • xj := by
        have h1 : ψ w (σ j) = a2TwelfthGolayIsometry (a2TwelfthGlueIsometry w) (σ j) :=
          congrFun (QuadraticMap.IsometryEquiv.trans_apply
            a2TwelfthGlueIsometry a2TwelfthGolayIsometry w) (σ j)
        exact h1.trans (a2TwelfthGolayIsometry_apply _ _)
      rw [hψw]
      simp only [τ, s, Equiv.trans_apply, Equiv.symm_apply_apply]
      change a2TwelfthSign j •
        (((a2TwelfthSign j)⁻¹ * u j * a2TwelfthSign (σ j)) • xj) =
        ((u j : ℤ) : ZMod 3) * (a2TwelfthSign (σ j) • xj)
      rw [← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul,
        Units.smul_def, zsmul_eq_mul]
    have hmem : (show Fin 12 → ZMod 3 from a2TwelfthGolayIsometry (fun k ↦ s k • Φ w k)) ∈
        TernaryGolay.code ↔ w ∈ H := by
      rw [hgolay, ← huσ ψw]
      simp only [C, AddSubgroup.mem_toZModSubmodule, H', AddSubgroup.mem_map]
      exact ⟨fun ⟨y, hy, hyw⟩ ↦ (ψAdd.injective hyw) ▸ hy, fun hw ↦ ⟨w, hw, rfl⟩⟩
    exact hmem
  let e1 := gluedLatticeIsometryOfEq a2Twelfth.componentType a2Twelfth.isSimplyLaced_componentType
    a2Twelfth.valid_componentType H hH.isIsotropic (fun _ ↦ valid_A.mpr one_le_two) hH₁ τ'
    (fun _ ↦ componentType_a2Twelfth _) hΦH
  let e2 := gluedLatticePiIsometry (fun _ : Fin 12 ↦ A 2) (fun _ ↦ isSimplyLaced_A 2)
    (fun _ ↦ valid_A.mpr one_le_two) H₁ hH₁ (fun _ ↦ valid_A.mpr one_le_two)
    isLagrangian_a2TwelfthGlueSubgroup.isIsotropic
    (fun k ↦ Isometry.unitsSMul (s k) ((A 2).rootLattice (isSimplyLaced_A 2)))
    (fun k x ↦ s k • x) hfg hgH
  let e3 := gluedLatticeIsometryOfEq a2Twelfth.componentType a2Twelfth.isSimplyLaced_componentType
    a2Twelfth.valid_componentType a2Twelfth.glueSubgroup a2Twelfth.isIsotropic_glueSubgroup
    (fun _ ↦ valid_A.mpr one_le_two) isLagrangian_a2TwelfthGlueSubgroup.isIsotropic
    (finCongr length_components_a2Twelfth.symm) (fun _ ↦ componentType_a2Twelfth _)
    (fun w ↦ by
      rw [← a2TwelfthGlueIsometry_def]
      exact a2TwelfthGlueIsometry_mem_a2TwelfthGlueSubgroup_iff w)
  exact ⟨(e1.trans e2).trans (e3.symm.trans (Isometry.ofEq a2Twelfth.lattice_def.symm))⟩

end A2Twelfth

/-! ### Part 3: Type $A_1^{24}$ (Extended Binary Golay Code) -/

section A1TwentyFourth

private lemma quadratic_coordinatePower_zmodStandard_two {ι : Type*} [Fintype ι]
    (x : ι → ZMod 2) :
    ((FiniteQuadraticModule.zmodStandard 2 even_two).coordinatePower ι).quadratic x =
      (((hammingNorm x : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [FiniteQuadraticModule.coordinatePower_quadratic]
  have hterm : ∀ i : ι, (FiniteQuadraticModule.zmodStandard 2 even_two).quadratic (x i) =
      (((if x i ≠ 0 then (1 : ℚ) else 0) / 4 : ℚ) : AddCircle (1 : ℚ)) := fun i ↦ by
    rw [FiniteQuadraticModule.zmodStandard_quadratic, FiniteQuadraticModule.zmodStandardMap_val]
    generalize x i = a
    fin_cases a
    · change ((((0 : ℚ) ^ 2 / (2 * 2) : ℚ)) : AddCircle (1 : ℚ)) =
        (((0 : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ))
      norm_num
    · change ((((1 : ℚ) ^ 2 / (2 * 2) : ℚ)) : AddCircle (1 : ℚ)) =
        (((1 : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ))
      norm_num
  simp_rw [hterm]
  rw [← QuotientAddGroup.mk_sum, ← Finset.sum_div]
  congr 2
  simp only [hammingNorm, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

private lemma four_dvd_hammingNorm_of_quadratic_eq_zero {ι : Type*} [Fintype ι] {x : ι → ZMod 2}
    (hx : ((FiniteQuadraticModule.zmodStandard 2 even_two).coordinatePower ι).quadratic x = 0) :
    4 ∣ hammingNorm x := by
  rw [quadratic_coordinatePower_zmodStandard_two] at hx
  rw [AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨k, hk⟩ := hx
  have hk' : (hammingNorm x : ℚ) = 4 * (k : ℚ) := by
    have : (k : ℚ) = (hammingNorm x : ℚ) / 4 := by simpa using hk
    linarith
  have hkZ : (hammingNorm x : ℤ) = 4 * k := by exact_mod_cast hk'
  exact Int.natCast_dvd_natCast.mp ⟨k, hkZ⟩

private lemma hammingNorm_a1TableToGolayIsometry (w : a1TwentyFourGlueModule) :
    hammingNorm (a1TableToGolayIsometry w : Fin 24 → ZMod 2) =
      hammingNorm (fun j ↦ typeA1GlueAlphabetZModStandardIsometry (w j)) := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun j _ ↦ a1TableToGolayPerm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj ⊢
    rwa [a1TableToGolayIsometry_apply] at hj
  · intro j₁ _ j₂ _ h
    exact a1TableToGolayPerm.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hk
    refine ⟨a1TableToGolayPerm.symm k, ?_, Equiv.apply_symm_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rw [a1TableToGolayIsometry_apply, Equiv.apply_symm_apply]
    exact hk

/-- Any root-free Lagrangian glue subgroup of `A₁²⁴` yields a glued lattice isometric to the
canonical Niemeier lattice of type `A₁²⁴`. -/
theorem nonempty_isometry_gluedLattice_a1TwentyFourth
    (H : AddSubgroup a1TwentyFourth.glueModule)
    (hH : a1TwentyFourth.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (a1TwentyFourth.componentType i).glueMinimum
        (a1TwentyFourth.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (gluedLattice a1TwentyFourth.componentType a1TwentyFourth.isSimplyLaced_componentType
        a1TwentyFourth.valid_componentType H hH.isIsotropic)
      a1TwentyFourth.lattice) := by
  let ψ : FiniteQuadraticModule.Isometry a1TwentyFourth.glueModule
      ((FiniteQuadraticModule.zmodStandard 2 even_two).coordinatePower (Fin 24)) :=
    a1TwentyFourthGlueIsometry.trans a1TableToGolayIsometry
  let H' : AddSubgroup (Fin 24 → ZMod 2) := H.map ψ.toAddEquiv
  have hH'Lag :
      ((FiniteQuadraticModule.zmodStandard 2 even_two).coordinatePower (Fin 24)).IsLagrangian H' :=
    (FiniteQuadraticModule.Isometry.isLagrangian_map_iff _ ψ H).mpr hH
  let C : Submodule (ZMod 2) (Fin 24 → ZMod 2) := AddSubgroup.toZModSubmodule 2 H'
  have hCcard : Nat.card C = 4096 := by
    have hsq := FiniteBilinearModule.IsLagrangian.card_sq _ hH'Lag.toFiniteBilinearModule
      ((FiniteQuadraticModule.isNondegenerate_zmodStandard 2 even_two).coordinatePower (Fin 24))
    have hcard_amb :
        Nat.card ((FiniteQuadraticModule.zmodStandard 2 even_two).coordinatePower (Fin 24)) =
          16777216 := by
      change Nat.card (Fin 24 → ZMod 2) = 16777216
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      norm_num
    rw [hcard_amb] at hsq
    have hH'card : Nat.card H' = 4096 :=
      Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
    have hCe : C ≃ H' := Equiv.subtypeEquivRight fun _ ↦ AddSubgroup.mem_toZModSubmodule 2
    rw [Nat.card_congr hCe]
    exact hH'card
  have hCde : BinaryCode.IsDoublyEven C := by
    rw [BinaryCode.isDoublyEven_iff]
    intro x hx
    exact four_dvd_hammingNorm_of_quadratic_eq_zero
      ((FiniteQuadraticModule.isIsotropic_def _).mp
        (FiniteQuadraticModule.IsLagrangian.isIsotropic _ hH'Lag) x
        ((AddSubgroup.mem_toZModSubmodule 2).mp hx))
  have hCmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x := by
    intro x hx hx0
    rcases (AddSubgroup.mem_toZModSubmodule 2).mp hx with ⟨w, hwH, rfl⟩
    have hw0 : w ≠ 0 := fun hw ↦ hx0 (by rw [hw, map_zero])
    have h4 := hmin w hwH hw0
    rw [← sum_glueMinimum_a1TwentyFourthGlueIsometry w,
      sum_glueMinimum_A_one_eq_hammingNorm_div_two,
      ← hammingNorm_a1TableToGolayIsometry (a1TwentyFourthGlueIsometry w)] at h4
    change 4 ≤ (hammingNorm (ψ.toAddEquiv w : Fin 24 → ZMod 2) : ℚ) / 2 at h4
    have h8 : (8 : ℚ) ≤ (hammingNorm (ψ.toAddEquiv w : Fin 24 → ZMod 2) : ℚ) := by linarith
    exact_mod_cast h8
  obtain ⟨σ, hσ⟩ :=
    CodingTheory.exists_perm_eq_binaryGolay_of_doublyEven_minDist_eight C hCcard hCde hCmin
  have hσ_iff : ∀ x : Fin 24 → ZMod 2,
      (fun j ↦ x (σ j)) ∈ BinaryGolay.code ↔ x ∈ C := fun x ↦ by
    rw [← hσ, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hyeq : y = x := funext fun j ↦ by
        have := congrFun hyx (σ.symm j)
        simpa [LinearEquiv.funCongrLeft_apply] using this
      exact hyeq ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  let τ : Equiv.Perm (Fin 24) :=
    a1TableToGolayPerm.symm.trans (σ.trans a1TableToGolayPerm)
  let ρ : Equiv.Perm (Fin a1TwentyFourth.components.length) :=
    (finCongr length_components_a1TwentyFourth).trans
      (τ.trans (finCongr length_components_a1TwentyFourth.symm))
  have hρH : ∀ w : a1TwentyFourth.glueModule,
      piGlueAlphabetCongr a1TwentyFourth.componentType a1TwentyFourth.isSimplyLaced_componentType
        ρ (fun _ ↦ by rw [componentType_a1TwentyFourth, componentType_a1TwentyFourth]) w ∈
          a1TwentyFourth.glueSubgroup ↔ w ∈ H := by
    intro w
    rw [mem_glueSubgroup_a1TwentyFourth_iff]
    have hgolay : a1TableToGolayIsometry
        (a1TwentyFourthGlueIsometry
          (piGlueAlphabetCongr a1TwentyFourth.componentType
            a1TwentyFourth.isSimplyLaced_componentType ρ
            (fun _ ↦ by rw [componentType_a1TwentyFourth, componentType_a1TwentyFourth]) w)) =
        fun j ↦ ψ w (σ j) := by
      ext j
      rw [a1TableToGolayIsometry_apply, a1TwentyFourthGlueIsometry_def, piGlueAlphabetCongr_apply,
        piGlueAlphabetCongr_apply]
      have hrhs : ψ w (σ j) = typeA1GlueAlphabetZModStandardIsometry
          ((a1TwentyFourthGlueIsometry w) (a1TableToGolayPerm (σ j))) := by
        rw [QuadraticMap.IsometryEquiv.trans_apply, a1TableToGolayIsometry_apply]
      rw [hrhs, a1TwentyFourthGlueIsometry_def, piGlueAlphabetCongr_apply]
      congr 1
      have hidx : ρ (finCongr length_components_a1TwentyFourth.symm (a1TableToGolayPerm j)) =
          finCongr length_components_a1TwentyFourth.symm (a1TableToGolayPerm (σ j)) := by
        simp [ρ, τ]
      generalize h1 : ρ (finCongr length_components_a1TwentyFourth.symm (a1TableToGolayPerm j)) = i₁
      rw [h1] at hidx
      subst hidx
      rw [FiniteQuadraticModule.Isometry.ofEq_apply, FiniteQuadraticModule.Isometry.ofEq_apply,
        FiniteQuadraticModule.Isometry.ofEq_apply, cast_cast]
    rw [hgolay, hσ_iff]
    simp only [C, AddSubgroup.mem_toZModSubmodule, H', AddSubgroup.mem_map]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ (ψ.injective hvw) ▸ hv, fun hw ↦ ⟨w, hw, rfl⟩⟩
  let e := gluedLatticeIsometryOfEq a1TwentyFourth.componentType
    a1TwentyFourth.isSimplyLaced_componentType a1TwentyFourth.valid_componentType H hH.isIsotropic
    a1TwentyFourth.valid_componentType a1TwentyFourth.isIsotropic_glueSubgroup ρ
    (fun _ ↦ by rw [componentType_a1TwentyFourth, componentType_a1TwentyFourth]) hρH
  exact ⟨e.trans (Isometry.ofEq a1TwentyFourth.lattice_def.symm)⟩

end A1TwentyFourth

/-! ### Part 4: Combined Theorem for the Three Code-Based Niemeier Types -/

/-- For each of the three code-based rootful Niemeier types (`D₄⁶`, `A₂¹²`, `A₁²⁴`), any
root-free Lagrangian glue subgroup yields a glued lattice isometric to the canonical Niemeier
lattice of that type. -/
theorem nonempty_isometry_gluedLattice_of_isGolay
    (r : TauCeti.RootfulNiemeierType)
    (hr : r ∈ ([.d4Sixth, .a2Twelfth, .a1TwentyFourth] : List TauCeti.RootfulNiemeierType))
    (H : AddSubgroup r.glueModule)
    (hH : r.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i)) :
    Nonempty (TauCeti.IntegralLattice.Isometry
      (TauCeti.DynkinType.gluedLattice r.componentType r.isSimplyLaced_componentType
        r.valid_componentType H hH.isIsotropic)
      r.lattice) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact nonempty_isometry_gluedLattice_d4Sixth H hH hmin
  · exact nonempty_isometry_gluedLattice_a2Twelfth H hH hmin
  · exact nonempty_isometry_gluedLattice_a1TwentyFourth H hH hmin

end PaperLib.NiemeierClassification
