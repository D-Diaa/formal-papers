module

public import PaperLib.LinearAlgebra.RootSystem.WeightLattice
public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineCoxeter
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Alcove

import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Wall

/-!
# Weight-Space Alcove Paths and the Affine Coxeter Bijection

Develops the weight-space geometry of alcoves and alcove paths for a finite reduced irreducible
crystallographic root pairing `P : RootPairing ι R M N` with base `b : P.Base` over an
Archimedean linearly ordered field `R`, by instantiating `TauCeti` and `AffineCoxeter` on the
dual pairing `P.flip` and base `b.flip`.

In weight space `M`:
- `weightAlcove P b := P.flip.fundamentalAlcove b.flip` is `A_∘ = {ν | 0 < ⟨ν, α^∨⟩ < 1}`.
- `weightAffineWall P j k := {ν | ⟨ν, α_j^∨⟩ = k}` is `H_{α_j, k}`, with reflection
  `weightAffineRefl P j k := P.flip.affineCoreflection j k`.
- `weightAlcoveShift P b lam` is `A_λ = A_∘ + λ`, reached from `A_∘` by
  `alcoveTranslation P b hlam ∈ P.flip.affineWeylGroup` for `λ ∈ P.weightLattice`.

## Main declarations

* `RootPairing.AlcovePath.weightAlcove`, `weightAffineWall`, `weightAffineRefl`,
  `weightAlcoveShift`, `corootInt`, `IsAlcove`, `alcoveTranslation`
* `RootPairing.AlcovePath.IsAlcoveStep`, `IsAlcovePathFrom`, `IsAlcovePath`, `alcoveStepLevels`,
  `alcoveStepCoLevels`, `IsAlcovePath.append`, `alcoveStepLevels_append`,
  `alcoveStepCoLevels_append`
* `RootPairing.AlcovePath.wordToAlcoveRoots`, `alcovePathEquivAffineWord`,
  `IsReducedAlcovePath`, `isReducedAlcovePath_iff_isReduced` (YBD moves are in
  `PaperLib.LinearAlgebra.RootSystem.AlcovePathYBD`)
-/

public section

open Set

namespace RootPairing.AlcovePath

/-! ### Weight-Space Alcove Geometry -/

section Geometry

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The **weight-space affine root hyperplane** `H_{α_j, k} = {ν ∈ M | ⟨ν, α_j^∨⟩ = k}`. -/
def weightAffineWall (j : ι) (k : ℤ) : Set M := {ν | P.coroot' j ν = (k : R)}

/-- Definitional unfolding of `weightAffineWall`. -/
lemma weightAffineWall_def (j : ι) (k : ℤ) :
    weightAffineWall P j k = {ν | P.coroot' j ν = (k : R)} := (rfl)

@[simp, grind =] theorem mem_weightAffineWall {j : ι} {k : ℤ} {ν : M} :
    ν ∈ weightAffineWall P j k ↔ P.coroot' j ν = (k : R) := Iff.rfl

/-- The **weight-space affine reflection** `r̂_{α_j, k}` across `H_{α_j, k}`, defined as
`P.flip.affineCoreflection j k`: `r̂_{α_j, k}(ν) = ν - (⟨ν, α_j^∨⟩ - k) α_j`. -/
def weightAffineRefl (j : ι) (k : ℤ) : M ≃ᵃ[R] M := P.flip.affineCoreflection j (k : R)

/-- Definitional unfolding of `weightAffineRefl`. -/
lemma weightAffineRefl_def (j : ι) (k : ℤ) :
    weightAffineRefl P j k = P.flip.affineCoreflection j (k : R) := (rfl)

@[simp, grind =] theorem weightAffineRefl_apply (j : ι) (k : ℤ) (ν : M) :
    weightAffineRefl P j k ν = P.reflection j ν + (k : R) • P.root j :=
  P.flip.affineCoreflection_apply j (k : R) ν

theorem weightAffineRefl_apply_eq_sub (j : ι) (k : ℤ) (ν : M) :
    weightAffineRefl P j k ν = ν - (P.coroot' j ν - (k : R)) • P.root j :=
  P.flip.affineCoreflection_apply_eq_sub j (k : R) ν

@[simp] theorem weightAffineRefl_mul_self (j : ι) (k : ℤ) :
    weightAffineRefl P j k * weightAffineRefl P j k = 1 :=
  P.flip.affineCoreflection_mul_self j (k : R)

@[simp] theorem weightAffineRefl_mem_affineWeylGroup (j : ι) (k : ℤ) :
    weightAffineRefl P j k ∈ P.flip.affineWeylGroup :=
  P.flip.affineCoreflection_mem_affineWeylGroup j k

/-- Integer value of `⟨λ, α_j^∨⟩` when it is an integer cast in `R` (`0` otherwise). -/
noncomputable def corootInt (j : ι) (lam : M) : ℤ :=
  @dite _ (∃ z : ℤ, P.coroot' j lam = (z : R)) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `corootInt`. -/
lemma corootInt_def (j : ι) (lam : M) :
    corootInt P j lam =
      @dite _ (∃ z : ℤ, P.coroot' j lam = (z : R)) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := (rfl)

theorem cast_corootInt {j : ι} {lam : M} (hlam : lam ∈ P.weightLattice) :
    (corootInt P j lam : R) = P.coroot' j lam := by
  have hex : ∃ z : ℤ, P.coroot' j lam = (z : R) := P.mem_weightLattice.mp hlam j
  rw [corootInt_def, dite_eq_left hex]; exact hex.choose_spec.symm

theorem corootInt_eq_of_eq [CharZero R] {j : ι} {lam : M} {z : ℤ}
    (hz : P.coroot' j lam = (z : R)) : corootInt P j lam = z :=
  Int.cast_injective <| by
    have hex : ∃ w : ℤ, P.coroot' j lam = (w : R) := ⟨z, hz⟩
    rw [corootInt_def, dite_eq_left hex]; exact hex.choose_spec.symm.trans hz

@[simp] theorem corootInt_zero [CharZero R] (j : ι) : corootInt P j 0 = 0 :=
  corootInt_eq_of_eq P (by simp)

theorem corootInt_add [CharZero R] {lam mu : M} (hlam : lam ∈ P.weightLattice)
    (hmu : mu ∈ P.weightLattice) (j : ι) :
    corootInt P j (lam + mu) = corootInt P j lam + corootInt P j mu :=
  corootInt_eq_of_eq P <| by
    rw [map_add, ← cast_corootInt P hlam, ← cast_corootInt P hmu, Int.cast_add]

theorem corootInt_neg [CharZero R] {lam : M} (hlam : lam ∈ P.weightLattice) (j : ι) :
    corootInt P j (-lam) = -corootInt P j lam :=
  corootInt_eq_of_eq P <| by rw [map_neg, ← cast_corootInt P hlam, Int.cast_neg]

theorem corootInt_reflectionPerm_self [CharZero R] {lam : M} (hlam : lam ∈ P.weightLattice)
    (j : ι) : corootInt P (P.reflectionPerm j j) lam = -corootInt P j lam :=
  corootInt_eq_of_eq P <| by
    rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply, ← cast_corootInt P hlam, Int.cast_neg]

section AlcoveDef

variable (b : P.Base) [CharZero R] [Finite ι] [Nonempty ι] [Preorder R]

/-- The **fundamental alcove `A_∘` in weight space `M`**: `P.flip.fundamentalAlcove b.flip`. -/
def weightAlcove : Set M := P.flip.fundamentalAlcove b.flip

/-- Definitional unfolding of `weightAlcove`. -/
lemma weightAlcove_def : weightAlcove P b = P.flip.fundamentalAlcove b.flip := (rfl)

@[simp, grind =] theorem mem_weightAlcove {ν : M} :
    ν ∈ weightAlcove P b ↔
      (∀ i ∈ b.support, 0 < P.coroot' i ν) ∧ P.coroot' b.flip.highestRoot ν < 1 := by
  rw [weightAlcove_def, RootPairing.mem_fundamentalAlcove]; rfl

/-- The **shifted alcove `A_λ = A_∘ + λ`** in weight space `M`. -/
def weightAlcoveShift (lam : M) : Set M :=
  AffineEquiv.constVAdd R M lam '' weightAlcove P b

/-- Definitional unfolding of `weightAlcoveShift`. -/
lemma weightAlcoveShift_def (lam : M) :
    weightAlcoveShift P b lam = AffineEquiv.constVAdd R M lam '' weightAlcove P b := (rfl)

@[simp, grind =] theorem mem_weightAlcoveShift {lam ν : M} :
    ν ∈ weightAlcoveShift P b lam ↔ ν - lam ∈ weightAlcove P b := by
  simp only [weightAlcoveShift_def, Set.mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add]
  exact ⟨fun ⟨_, hx, h⟩ ↦ by rwa [← h, add_sub_cancel_left],
    fun h ↦ ⟨ν - lam, h, add_sub_cancel lam ν⟩⟩

@[simp] theorem weightAlcoveShift_zero : weightAlcoveShift P b 0 = weightAlcove P b := by
  ext ν; simp

theorem weightAlcoveShift_add (lam mu : M) :
    weightAlcoveShift P b (lam + mu) =
      AffineEquiv.constVAdd R M lam '' weightAlcoveShift P b mu := by
  rw [weightAlcoveShift_def, weightAlcoveShift_def, ← Set.image_comp]; congr 1; ext ν; simp

/-- A subset `A ⊆ M` is a **weight-space alcove** if it is `g '' weightAlcove P b` for some
`g ∈ P.flip.affineWeylGroup`. -/
def IsAlcove (A : Set M) : Prop := ∃ g ∈ P.flip.affineWeylGroup, A = g '' weightAlcove P b

/-- Definitional unfolding of `IsAlcove`. -/
lemma isAlcove_def (A : Set M) :
    IsAlcove P b A = ∃ g ∈ P.flip.affineWeylGroup, A = g '' weightAlcove P b := (rfl)

@[simp, grind =] theorem isAlcove_iff {A : Set M} :
    IsAlcove P b A ↔ ∃ g ∈ P.flip.affineWeylGroup, A = g '' weightAlcove P b := Iff.rfl

theorem isAlcove_weightAlcove : IsAlcove P b (weightAlcove P b) := ⟨1, one_mem _, by simp⟩

theorem isAlcove_image_of_mem_affineWeylGroup {g : M ≃ᵃ[R] M} (hg : g ∈ P.flip.affineWeylGroup)
    {A : Set M} (hA : IsAlcove P b A) : IsAlcove P b (g '' A) := by
  obtain ⟨h, hh, rfl⟩ := hA
  exact ⟨g * h, mul_mem hg hh, by rw [AffineEquiv.coe_mul, Set.image_comp]⟩

end AlcoveDef

end Geometry

/-! ### Alcove Translation and Extended Affine Action -/

section AlcoveTranslation

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]

theorem weightAlcove_nonempty : (weightAlcove P b).Nonempty :=
  RootPairing.fundamentalAlcove_nonempty b.flip

variable [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- Characterization of `weightAlcove P b` by `0 < ⟨ν, α^∨⟩ < 1` for all positive roots `α`. -/
theorem mem_weightAlcove_iff_forall_isPos {ν : M} :
    ν ∈ weightAlcove P b ↔ ∀ j, b.IsPos j → 0 < P.coroot' j ν ∧ P.coroot' j ν < 1 := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  rw [weightAlcove_def, RootPairing.mem_fundamentalAlcove_iff_forall_isPos]
  exact forall_congr' fun j ↦ by rw [b.isPos_flip_iff]; rfl

/-- An element of `P.flip.affineWeylGroup` is uniquely determined by its image on `weightAlcove`. -/
theorem eq_of_image_weightAlcove_eq {g₁ g₂ : P.flip.affineWeylGroup}
    (h : g₁.1 '' weightAlcove P b = g₂.1 '' weightAlcove P b) : g₁ = g₂ := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  refine eq_of_inv_mul_eq_one (Subtype.ext (P.flip.eq_one_of_mem_affineWeylGroup_of_mapsTo b.flip
    (weightAlcove_nonempty P b) (g₁⁻¹ * g₂).2 fun x hx ↦ ?_))
  obtain ⟨y, hy, hyx⟩ := h ▸ mem_image_of_mem g₂.1 hx
  rwa [show (g₁⁻¹ * g₂).1 x = y from by change g₁.1.symm (g₂.1 x) = y; simp [← hyx]]

/-- Every element of `P.flip.extendedAffineWeylGroup` maps alcoves to alcoves. -/
theorem IsAlcove.image_extendedAffineWeylGroup [Archimedean R] {f : M ≃ᵃ[R] M}
    (hf : f ∈ P.flip.extendedAffineWeylGroup) {A : Set M} (hA : IsAlcove P b A) :
    IsAlcove P b (f '' A) := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  obtain ⟨h, hh, rfl⟩ := hA
  obtain ⟨g, hg, hstab⟩ :=
    RootPairing.exists_mem_affineWeylGroup_mul_mem_fundamentalAlcoveStabilizer b.flip
      (mul_mem hf (P.flip.affineWeylGroup_le_extendedAffineWeylGroup hh))
  refine ⟨g⁻¹, inv_mem hg, ?_⟩
  have h1 := ((P.flip.mem_fundamentalAlcoveStabilizer b.flip).mp hstab).2
  rw [← Set.image_comp, ← AffineEquiv.coe_mul]
  have hinv : (g⁻¹ : M ≃ᵃ[R] M) '' ((g * (f * h)) '' weightAlcove P b) =
      (f * h) '' weightAlcove P b := by
    rw [← Set.image_comp, ← AffineEquiv.coe_mul]; congr 1; ext x; exact g.symm_apply_apply _
  rw [← hinv, weightAlcove_def, h1]

/-- For every `λ ∈ P.weightLattice`, a unique `g ∈ P.flip.affineWeylGroup` maps `A_∘` to `A_λ`. -/
theorem existsUnique_alcoveTranslation [Archimedean R] {lam : M} (hlam : lam ∈ P.weightLattice) :
    ∃! g : P.flip.affineWeylGroup, g.1 '' weightAlcove P b = weightAlcoveShift P b lam := by
  have ht := P.flip.constVAdd_mem_extendedAffineWeylGroup_iff.mpr
    (show lam ∈ P.flip.coweightLattice by rwa [RootPairing.coweightLattice_flip])
  obtain ⟨g, hg, hAg⟩ := (isAlcove_weightAlcove P b).image_extendedAffineWeylGroup P b ht
  exact ⟨⟨g, hg⟩, hAg.symm, fun g' hg' ↦ eq_of_image_weightAlcove_eq P b (hg'.trans hAg)⟩

/-- The unique element `v_λ ∈ P.flip.affineWeylGroup` carrying `A_∘` onto `A_λ = A_∘ + λ`. -/
noncomputable def alcoveTranslation [Archimedean R] {lam : M} (hlam : lam ∈ P.weightLattice) :
    P.flip.affineWeylGroup := (existsUnique_alcoveTranslation P b hlam).choose

theorem image_alcoveTranslation_weightAlcove [Archimedean R] {lam : M}
    (hlam : lam ∈ P.weightLattice) :
    (alcoveTranslation P b hlam).1 '' weightAlcove P b = weightAlcoveShift P b lam :=
  (existsUnique_alcoveTranslation P b hlam).choose_spec.1

theorem eq_alcoveTranslation_of_image_weightAlcove [Archimedean R] {lam : M}
    (hlam : lam ∈ P.weightLattice) {g : P.flip.affineWeylGroup}
    (hg : g.1 '' weightAlcove P b = weightAlcoveShift P b lam) : g = alcoveTranslation P b hlam :=
  (existsUnique_alcoveTranslation P b hlam).choose_spec.2 g hg

theorem isAlcove_weightAlcoveShift [Archimedean R] {lam : M} (hlam : lam ∈ P.weightLattice) :
    IsAlcove P b (weightAlcoveShift P b lam) :=
  ⟨(alcoveTranslation P b hlam).1, (alcoveTranslation P b hlam).2,
    (image_alcoveTranslation_weightAlcove P b hlam).symm⟩

@[simp] theorem alcoveTranslation_zero [Archimedean R] :
    alcoveTranslation P b (zero_mem P.weightLattice) = 1 :=
  (eq_alcoveTranslation_of_image_weightAlcove P b (zero_mem P.weightLattice) (by simp)).symm

/-- The fundamental-alcove stabilizer component `ω_λ = v_λ⁻¹ t_λ ∈ Ω` in `t_λ = v_λ ω_λ`. -/
noncomputable def alcoveStabilizerPart [Archimedean R] {lam : M} (hlam : lam ∈ P.weightLattice) :
    P.flip.fundamentalAlcoveStabilizer b.flip :=
  ⟨(alcoveTranslation P b hlam).1⁻¹ * AffineEquiv.constVAdd R M lam, by
    rw [RootPairing.mem_fundamentalAlcoveStabilizer]
    refine ⟨mul_mem (inv_mem (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
      (alcoveTranslation P b hlam).2)) (P.flip.constVAdd_mem_extendedAffineWeylGroup_iff.mpr
        (by rwa [RootPairing.coweightLattice_flip])), ?_⟩
    rw [AffineEquiv.coe_mul, Set.image_comp]
    change (alcoveTranslation P b hlam).1.symm '' weightAlcoveShift P b lam = weightAlcove P b
    rw [← image_alcoveTranslation_weightAlcove P b hlam, ← Set.image_comp]; ext x; simp⟩

theorem alcoveTranslation_mul_alcoveStabilizerPart [Archimedean R] {lam : M}
    (hlam : lam ∈ P.weightLattice) :
    (alcoveTranslation P b hlam).1 * (alcoveStabilizerPart P b hlam).1 =
      AffineEquiv.constVAdd R M lam := by
  change (alcoveTranslation P b hlam).1 *
    ((alcoveTranslation P b hlam).1⁻¹ * AffineEquiv.constVAdd R M lam) = _
  group

end AlcoveTranslation

/-! ### Affine Root Permutations and Wall Crossing -/

section AlcoveSteps

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]

/-- The **outward-pointing affine root** `(γ_a, k_a)` of wall `a : Option b.flip.support` of
`A_∘`: negative on `A_∘` and positive on `s_a(A_∘)`. -/
noncomputable def wallNegRoot (a : Option b.flip.support) : ι × ℤ :=
  AffineCoxeter.affRootNeg P.flip (AffineCoxeter.wallPosRoot P.flip b.flip a)

/-- Definitional unfolding of `wallNegRoot`. -/
lemma wallNegRoot_def (a : Option b.flip.support) :
    wallNegRoot P b a =
      AffineCoxeter.affRootNeg P.flip (AffineCoxeter.wallPosRoot P.flip b.flip a) := (rfl)

@[simp] theorem wallNegRoot_none : wallNegRoot P b none = (b.flip.highestRoot, 1) := by
  rw [wallNegRoot_def, AffineCoxeter.wallPosRoot_none]
  refine AffineCoxeter.affRoot_eq_of_forall_sub_eq P.flip fun x ↦ ?_
  rw [AffineCoxeter.root'_affRootNeg_sub]
  change -(P.coroot' (P.flip.reflectionPerm b.flip.highestRoot b.flip.highestRoot) x -
    ((-1 : ℤ) : R)) = P.coroot' b.flip.highestRoot x - ((1 : ℤ) : R)
  rw [P.flip_reflectionPerm, P.coroot'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg,
    Int.cast_one]; ring

@[simp] theorem wallNegRoot_some (i : b.flip.support) :
    wallNegRoot P b (some i) = (P.reflectionPerm i.1 i.1, 0) := by
  rw [wallNegRoot_def, AffineCoxeter.wallPosRoot_some]
  refine AffineCoxeter.affRoot_eq_of_forall_sub_eq P.flip fun x ↦ ?_
  rw [AffineCoxeter.root'_affRootNeg_sub]
  change -(P.coroot' i.1 x - ((0 : ℤ) : R)) =
    P.coroot' (P.reflectionPerm i.1 i.1) x - ((0 : ℤ) : R)
  rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_zero, sub_zero, sub_zero]

/-- Distinct walls of `A_∘` have distinct outward-pointing root directions. -/
theorem wallNegRoot_fst_injective [P.IsCrystallographic] :
    Function.Injective (fun a : Option b.flip.support ↦ (wallNegRoot P b a).1) := by
  have hht_pos : 0 < b.flip.height b.flip.highestRoot :=
    (RootPairing.Base.isPos_iff b.flip).mp b.flip.isPos_highestRoot
  have hht_neg : ∀ i ∈ b.flip.support, b.flip.height (P.reflectionPerm i i) = -1 := fun i hi ↦ by
    rw [← P.flip_reflectionPerm, b.flip.height_reflectionPerm, P.flip.pairingIn_same,
      b.flip.height_one_of_mem_support hi]; ring
  intro a₁ a₂ h
  rcases a₁ with _ | i₁ <;> rcases a₂ with _ | i₂
  · rfl
  · simp only [wallNegRoot_none, wallNegRoot_some] at h
    have := hht_neg i₂.1 i₂.2; rw [← h] at this; omega
  · simp only [wallNegRoot_none, wallNegRoot_some] at h
    have := hht_neg i₁.1 i₁.2; rw [h] at this; omega
  · simp only [wallNegRoot_some] at h
    exact congrArg some (Subtype.ext (P.root.injective <| by
      simpa [P.root_reflectionPerm, P.reflection_apply_self] using congrArg P.root h))

omit [Finite ι] [Nonempty ι] in
theorem affRootAct_affRootNeg {f : M ≃ᵃ[R] M} (hf : f ∈ P.flip.extendedAffineWeylGroup)
    (p : ι × ℤ) :
    AffineCoxeter.affRootAct P.flip hf (AffineCoxeter.affRootNeg P.flip p) =
      AffineCoxeter.affRootNeg P.flip (AffineCoxeter.affRootAct P.flip hf p) := by
  refine AffineCoxeter.affRoot_eq_of_forall_sub_eq P.flip fun y ↦ ?_
  obtain ⟨z, rfl⟩ := f.surjective y
  rw [AffineCoxeter.root'_affRootAct_sub, AffineCoxeter.root'_affRootNeg_sub,
    AffineCoxeter.root'_affRootNeg_sub, AffineCoxeter.root'_affRootAct_sub]

omit [Finite ι] [Nonempty ι] in
private lemma coroot'_affRootAct_linear {f : M ≃ᵃ[R] M}
    (hf : f ∈ P.flip.extendedAffineWeylGroup) (p : ι × ℤ) (v : M) :
    P.coroot' (AffineCoxeter.affRootAct P.flip hf p).1 (f.linear v) = P.coroot' p.1 v := by
  have h1 := AffineCoxeter.root'_affRootAct_sub P.flip hf p v
  have h0 := AffineCoxeter.root'_affRootAct_sub P.flip hf p 0
  have hz : P.flip.root' p.1 (0 : M) = 0 := map_zero _
  rw [hz, zero_sub] at h0; rw [AffineEquiv.apply_eq_linear_add, map_add] at h1
  change P.coroot' (AffineCoxeter.affRootAct P.flip hf p).1 (f.linear v) +
      P.coroot' (AffineCoxeter.affRootAct P.flip hf p).1 (f 0) -
      ((AffineCoxeter.affRootAct P.flip hf p).2 : R) = P.coroot' p.1 v - (p.2 : R) at h1
  change P.coroot' (AffineCoxeter.affRootAct P.flip hf p).1 (f 0) -
      ((AffineCoxeter.affRootAct P.flip hf p).2 : R) = -(p.2 : R) at h0
  linarith

/-- Action of `f ∈ P.flip.extendedAffineWeylGroup` on root indices `ι`. -/
noncomputable def affRootPerm {f : M ≃ᵃ[R] M} (hf : f ∈ P.flip.extendedAffineWeylGroup)
    (j : ι) : ι := (AffineCoxeter.affRootAct P.flip hf (j, 0)).1

omit [Finite ι] [Nonempty ι] in
theorem affRootAct_fst_eq_affRootPerm {f : M ≃ᵃ[R] M}
    (hf : f ∈ P.flip.extendedAffineWeylGroup) (p : ι × ℤ) :
    (AffineCoxeter.affRootAct P.flip hf p).1 = affRootPerm P hf p.1 :=
  P.coroot.injective (P.flip.toPerfPair.injective (LinearMap.ext fun y ↦ by
    obtain ⟨v, rfl⟩ := f.linear.surjective y
    exact (coroot'_affRootAct_linear P hf p v).trans
      (coroot'_affRootAct_linear P hf (p.1, 0) v).symm))

omit [Finite ι] [Nonempty ι] in
theorem coroot'_affRootPerm {f : M ≃ᵃ[R] M} (hf : f ∈ P.flip.extendedAffineWeylGroup)
    (j : ι) (v : M) : P.coroot' (affRootPerm P hf j) (f.linear v) = P.coroot' j v :=
  coroot'_affRootAct_linear P hf (j, 0) v

omit [Finite ι] [Nonempty ι] in
theorem root_affRootPerm {f : M ≃ᵃ[R] M} (hf : f ∈ P.flip.extendedAffineWeylGroup) (j : ι) :
    P.root (affRootPerm P hf j) = f.linear (P.root j) := by
  obtain ⟨π, hπroot, hπcoroot⟩ :=
    P.flip.exists_root'_apply_eq_and_apply_coroot_eq_of_mem_closure_range_coreflection
      (inv_mem (P.flip.mem_extendedAffineWeylGroup_iff.mp hf).1)
  have hcor : P.coroot' (affRootPerm P hf j) = P.coroot' (π j) := LinearMap.ext fun y ↦ by
    have h1 := coroot'_affRootPerm P hf j (f.linear.symm y)
    rw [LinearEquiv.apply_symm_apply] at h1; exact h1.trans (hπroot j y)
  rw [P.coroot.injective (P.flip.toPerfPair.injective hcor)]
  have h2 := congrArg f.linear (hπcoroot j)
  rw [← mul_apply_eq_comp, mul_inv_cancel] at h2; simpa using h2

omit [Finite ι] [Nonempty ι] in
theorem affRootPerm_injective {f : M ≃ᵃ[R] M} (hf : f ∈ P.flip.extendedAffineWeylGroup) :
    Function.Injective (affRootPerm P hf) := fun _ _ h ↦ P.root.injective (f.linear.injective
  (by rw [← root_affRootPerm P hf, ← root_affRootPerm P hf, h]))

omit [Finite ι] [Nonempty ι] in
@[simp] theorem affRootPerm_one (j : ι) :
    affRootPerm P (one_mem P.flip.extendedAffineWeylGroup) j = j := by simp [affRootPerm]

omit [Finite ι] [Nonempty ι] in
theorem affRootPerm_mul {f g : M ≃ᵃ[R] M} (hf : f ∈ P.flip.extendedAffineWeylGroup)
    (hg : g ∈ P.flip.extendedAffineWeylGroup) (j : ι) :
    affRootPerm P (mul_mem hf hg) j = affRootPerm P hf (affRootPerm P hg j) := by
  rw [affRootPerm, AffineCoxeter.affRootAct_mul, affRootAct_fst_eq_affRootPerm]; rfl

omit [Finite ι] [Nonempty ι] in
theorem pairing_affRootPerm {f : M ≃ᵃ[R] M} (hf : f ∈ P.flip.extendedAffineWeylGroup) (i j : ι) :
    P.pairing (affRootPerm P hf i) (affRootPerm P hf j) = P.pairing i j := by
  rw [← P.root_coroot'_eq_pairing, root_affRootPerm P hf, coroot'_affRootPerm P hf,
    P.root_coroot'_eq_pairing]

omit [Finite ι] [Nonempty ι] in
theorem pairingIn_affRootPerm [P.IsCrystallographic] {f : M ≃ᵃ[R] M}
    (hf : f ∈ P.flip.extendedAffineWeylGroup) (i j : ι) :
    P.pairingIn ℤ (affRootPerm P hf i) (affRootPerm P hf j) = P.pairingIn ℤ i j :=
  FaithfulSMul.algebraMap_injective ℤ R <| by
    simp only [RootPairing.algebraMap_pairingIn, pairing_affRootPerm]

omit [Finite ι] [Nonempty ι] in
theorem affRootPerm_reflectionPerm {f : M ≃ᵃ[R] M} (hf : f ∈ P.flip.extendedAffineWeylGroup)
    (i j : ι) :
    affRootPerm P hf (P.reflectionPerm i j) =
      P.reflectionPerm (affRootPerm P hf i) (affRootPerm P hf j) :=
  P.root.injective <| by
    rw [root_affRootPerm P hf, P.root_reflectionPerm, P.reflection_apply, map_sub, map_smul,
      ← root_affRootPerm P hf, ← root_affRootPerm P hf, P.root_reflectionPerm, P.reflection_apply,
      P.root_coroot'_eq_pairing, P.root_coroot'_eq_pairing, pairing_affRootPerm P hf]

theorem affRootPerm_affineSimpleRefl [P.IsCrystallographic] (a : Option b.flip.support) (j : ι) :
    affRootPerm P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
      (AffineCoxeter.affineSimpleRefl P.flip b.flip a).2) j =
      P.reflectionPerm (wallNegRoot P b a).1 j := by
  apply P.root.injective; rw [root_affRootPerm]
  have hlin : (AffineCoxeter.affineSimpleRefl P.flip b.flip a).1.linear =
      P.reflection (wallNegRoot P b a).1 := by
    rw [AffineCoxeter.coe_affineSimpleRefl, AffineCoxeter.affineWallReflection_eq_wallParam,
      P.flip.linear_affineCoreflection, P.flip.coreflection_eq_flip_reflection]
    change P.reflection (AffineCoxeter.wallParam P.flip b.flip a).1 =
      P.reflection (wallNegRoot P b a).1
    rcases a with _ | i
    · rw [AffineCoxeter.wallParam_none, wallNegRoot_none]
    · rw [AffineCoxeter.wallParam_some, wallNegRoot_some]; ext x
      simp [RootPairing.reflection_apply, two_smul]
  rw [hlin, P.root_reflectionPerm]

omit [Finite ι] [Nonempty ι] in
theorem affRootAct_constVAdd {lam : M} (hlam : lam ∈ P.weightLattice) (p : ι × ℤ) :
    AffineCoxeter.affRootAct P.flip (P.flip.constVAdd_mem_extendedAffineWeylGroup_iff.mpr
      (show lam ∈ P.flip.coweightLattice by rwa [RootPairing.coweightLattice_flip])) p =
      (p.1, p.2 + corootInt P p.1 lam) := by
  refine AffineCoxeter.affRoot_eq_of_forall_sub_eq P.flip fun y ↦ ?_
  have h := AffineCoxeter.root'_affRootAct_sub P.flip
    (P.flip.constVAdd_mem_extendedAffineWeylGroup_iff.mpr
      (show lam ∈ P.flip.coweightLattice by rwa [RootPairing.coweightLattice_flip])) p (y - lam)
  simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, add_sub_cancel] at h
  change P.coroot' _ y - _ = P.coroot' p.1 (y - lam) - (p.2 : R) at h
  change P.coroot' _ y - _ = P.coroot' p.1 y - ((p.2 + corootInt P p.1 lam : ℤ) : R)
  rw [h, map_sub, ← cast_corootInt P hlam, Int.cast_add]; ring

/-- Two weight-space alcoves `A, B ⊆ M` are **adjacent across `H_{γ, l}` with `γ` pointing from
`A` to `B`** if `⟨ν, γ^∨⟩ < l` on `A`, `⟨ν, γ^∨⟩ > l` on `B`, and `A, B` lie on the same side of
every other affine root hyperplane. -/
def IsAlcoveStep (A B : Set M) (γ : ι) (l : ℤ) : Prop :=
  IsAlcove P b A ∧ IsAlcove P b B ∧
    (∀ ν ∈ A, P.coroot' γ ν < (l : R)) ∧ (∀ ν ∈ B, (l : R) < P.coroot' γ ν) ∧
    ∀ (β : ι) (k : ℤ), (β, k) ≠ (γ, l) → (β, k) ≠ (P.reflectionPerm γ γ, -l) →
      ∀ νA ∈ A, ∀ νB ∈ B, ((k : R) < P.coroot' β νA ↔ (k : R) < P.coroot' β νB)

/-- Definitional unfolding of `IsAlcoveStep`. -/
lemma isAlcoveStep_def (A B : Set M) (γ : ι) (l : ℤ) :
    IsAlcoveStep P b A B γ l =
      (IsAlcove P b A ∧ IsAlcove P b B ∧
        (∀ ν ∈ A, P.coroot' γ ν < (l : R)) ∧ (∀ ν ∈ B, (l : R) < P.coroot' γ ν) ∧
        ∀ (β : ι) (k : ℤ), (β, k) ≠ (γ, l) → (β, k) ≠ (P.reflectionPerm γ γ, -l) →
          ∀ νA ∈ A, ∀ νB ∈ B, ((k : R) < P.coroot' β νA ↔ (k : R) < P.coroot' β νB)) := (rfl)

theorem IsAlcoveStep.symm {A B : Set M} {γ : ι} {l : ℤ} (h : IsAlcoveStep P b A B γ l) :
    IsAlcoveStep P b B A (P.reflectionPerm γ γ) (-l) := by
  refine ⟨h.2.1, h.1, fun ν hν ↦ ?_, fun ν hν ↦ ?_, fun β k h1 h2 νB hνB νA hνA ↦ ?_⟩
  · have := h.2.2.2.1 ν hν
    rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg]; linarith
  · have := h.2.2.1 ν hν
    rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg]; linarith
  · exact (h.2.2.2.2 β k (by simpa [RootPairing.reflectionPerm_self] using h2) h1
      νA hνA νB hνB).symm

omit [Finite ι] [Nonempty ι] in
private lemma coroot'_affRootAct_sub_eq {f : M ≃ᵃ[R] M}
    (hf : f ∈ P.flip.extendedAffineWeylGroup) (p : ι × ℤ) (z : M) :
    P.coroot' (AffineCoxeter.affRootAct P.flip hf p).1 (f z) -
      ((AffineCoxeter.affRootAct P.flip hf p).2 : R) = P.coroot' p.1 z - (p.2 : R) :=
  AffineCoxeter.root'_affRootAct_sub P.flip hf p z

omit [Finite ι] [Nonempty ι] [LinearOrder R] [IsStrictOrderedRing R] in
private lemma coroot'_affRootNeg_sub_eq (p : ι × ℤ) (z : M) :
    P.coroot' (AffineCoxeter.affRootNeg P.flip p).1 z -
      ((AffineCoxeter.affRootNeg P.flip p).2 : R) = -(P.coroot' p.1 z - (p.2 : R)) :=
  AffineCoxeter.root'_affRootNeg_sub P.flip p z

omit [Finite ι] [Nonempty ι] in
private lemma affRootAct_affRootNeg_pair {f : M ≃ᵃ[R] M}
    (hf : f ∈ P.flip.extendedAffineWeylGroup) (p : ι × ℤ) :
    AffineCoxeter.affRootAct P.flip hf (AffineCoxeter.affRootNeg P.flip p) =
      (P.reflectionPerm (AffineCoxeter.affRootAct P.flip hf p).1
        (AffineCoxeter.affRootAct P.flip hf p).1,
        -(AffineCoxeter.affRootAct P.flip hf p).2) := by
  rw [affRootAct_affRootNeg]
  refine AffineCoxeter.affRoot_eq_of_forall_sub_eq P.flip fun z ↦ ?_
  rw [AffineCoxeter.root'_affRootNeg_sub]
  change -(P.coroot' _ z - _) = P.coroot' (P.reflectionPerm _ _) z - _
  rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg]; ring

private lemma affineWallReflection_eq_wallNegRoot (a : Option b.flip.support) :
    b.flip.affineWallReflection a =
      P.flip.affineCoreflection (wallNegRoot P b a).1 (wallNegRoot P b a).2 := by
  have hc := AffineCoxeter.affineCoreflection_reflectionPerm_self P.flip
    (AffineCoxeter.wallPosRoot P.flip b.flip a).1 (AffineCoxeter.wallPosRoot P.flip b.flip a).2
  have hw := AffineCoxeter.affineCoreflection_wallPosRoot P.flip b.flip a
  have hneg : wallNegRoot P b a =
      (P.flip.reflectionPerm (AffineCoxeter.wallPosRoot P.flip b.flip a).1
        (AffineCoxeter.wallPosRoot P.flip b.flip a).1,
        -(AffineCoxeter.wallPosRoot P.flip b.flip a).2) := by
    rcases a with _ | i
    · rw [wallNegRoot_none, AffineCoxeter.wallPosRoot_none, P.flip_reflectionPerm]; simp
    · simp [wallNegRoot_some, AffineCoxeter.wallPosRoot_some]
  rw [hneg]; exact (hc.trans hw).symm

private lemma coroot'_wallNegRoot_lt (a : Option b.flip.support) {z : M}
    (hz : z ∈ weightAlcove P b) :
    P.coroot' (wallNegRoot P b a).1 z < ((wallNegRoot P b a).2 : R) := by
  have hpos := (RootPairing.mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos b.flip).mp hz a
  rcases a with _ | i
  · simp only [wallNegRoot_none, Int.cast_one]
    rw [RootPairing.Base.affineSimpleRoot_none, sub_pos] at hpos; exact hpos
  · simp only [wallNegRoot_some, P.coroot'_reflectionPerm_self, LinearMap.neg_apply,
      Int.cast_zero, neg_lt_zero]
    rwa [RootPairing.Base.affineSimpleRoot_some] at hpos

section AlcoveStepHelpers

variable [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

private lemma isAlcoveStep_mp [Archimedean R] {g h : P.flip.affineWeylGroup} {γ : ι} {l : ℤ}
    (hstep : IsAlcoveStep P b (g.1 '' weightAlcove P b) (h.1 '' weightAlcove P b) γ l) :
    ∃ a : Option b.flip.support, h = g * AffineCoxeter.affineSimpleRefl P.flip b.flip a ∧
      (γ, l) = AffineCoxeter.affRootAct P.flip
        (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2) (wallNegRoot P b a) := by
  have : P.flip.IsReduced := P.instFlipIsReduced; have : P.flip.IsIrreducible := inferInstance
  have hg_ext := P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2
  set u := g⁻¹ * h; set q := AffineCoxeter.affRootAct P.flip (inv_mem hg_ext) (γ, l)
  set x₀ := AffineCoxeter.alcoveBasepoint P.flip b.flip
  have hx₀ := AffineCoxeter.alcoveBasepoint_mem P.flip b.flip
  have hgx₀ := mem_image_of_mem g.1 hx₀; have hhx₀ := mem_image_of_mem h.1 hx₀
  have hgu : g.1 (u.1 x₀) = h.1 x₀ := g.1.apply_symm_apply _
  have hq_inv : AffineCoxeter.affRootAct P.flip hg_ext q = (γ, l) := by
    dsimp only [q]; rw [← AffineCoxeter.affRootAct_symm_eq_inv]
    exact (AffineCoxeter.affRootAct P.flip hg_ext).apply_symm_apply _
  have hq_val : ∀ z, P.coroot' q.1 z - (q.2 : R) = P.coroot' γ (g.1 z) - (l : R) := fun z ↦ by
    simpa [hq_inv] using (coroot'_affRootAct_sub_eq P hg_ext q z).symm
  have hsep : AffineCoxeter.affineSepSet P.flip b.flip (u.1 x₀) =
      {AffineCoxeter.affRootNeg P.flip q} := by
    ext r; rw [AffineCoxeter.mem_affineSepSet_iff_lt_lt, Set.mem_singleton_iff]; constructor
    · rintro ⟨hr1, hr2⟩; by_contra hne; set p := AffineCoxeter.affRootAct P.flip hg_ext r
      have hp1 : p ≠ (γ, l) := fun hp ↦ by
        have hrq := (AffineCoxeter.affRootAct P.flip hg_ext).injective (hp.trans hq_inv.symm)
        change (r.2 : R) < P.coroot' r.1 x₀ at hr1; rw [hrq] at hr1
        linarith [hstep.2.2.1 (g.1 x₀) hgx₀, hq_val x₀]
      have hp2 : p ≠ (P.reflectionPerm γ γ, -l) := fun hp ↦ hne <|
        (AffineCoxeter.affRootAct P.flip hg_ext).injective <| by
          have := affRootAct_affRootNeg_pair P hg_ext q
          rw [hq_inv] at this; exact hp.trans this.symm
      have hsame := hstep.2.2.2.2 p.1 p.2 hp1 hp2 (g.1 x₀) hgx₀ (h.1 x₀) hhx₀
      have hs1 := coroot'_affRootAct_sub_eq P hg_ext r x₀
      have hs2 := coroot'_affRootAct_sub_eq P hg_ext r (u.1 x₀); rw [hgu] at hs2
      change (r.2 : R) < P.coroot' r.1 x₀ at hr1
      change P.coroot' r.1 (u.1 x₀) < (r.2 : R) at hr2; linarith [hsame.mp (by linarith)]
    · rintro rfl
      have hn1 := coroot'_affRootNeg_sub_eq P q x₀
      have hn2 := coroot'_affRootNeg_sub_eq P q (u.1 x₀)
      have hv1 := hq_val x₀; have hv2 := hq_val (u.1 x₀); rw [hgu] at hv2
      change ((AffineCoxeter.affRootNeg P.flip q).2 : R) <
          P.coroot' (AffineCoxeter.affRootNeg P.flip q).1 x₀ ∧
        P.coroot' (AffineCoxeter.affRootNeg P.flip q).1 (u.1 x₀) <
          ((AffineCoxeter.affRootNeg P.flip q).2 : R)
      exact ⟨by linarith [hstep.2.2.1 (g.1 x₀) hgx₀], by linarith [hstep.2.2.2.1 (h.1 x₀) hhx₀]⟩
  obtain ⟨ω, hω_prod, hω_len⟩ := AffineCoxeter.exists_affineWordProd_eq_length P.flip b.flip u
  rw [AffineCoxeter.alcoveLength_def, hsep, Set.ncard_singleton] at hω_len
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hω_len
  have hu : u = AffineCoxeter.affineSimpleRefl P.flip b.flip a := by
    simpa [AffineCoxeter.affineWordProd_cons] using hω_prod.symm
  have hsep_a : AffineCoxeter.affineSepSet P.flip b.flip (u.1 x₀) =
      {AffineCoxeter.wallPosRoot P.flip b.flip a} := by
    rw [hu]; simpa [x₀, AffineCoxeter.affineSepSet_alcoveBasepoint] using
      (AffineCoxeter.affineSepSet_wallReflection P.flip b.flip
        (AffineCoxeter.alcoveBasepoint_regular P.flip b.flip) a).2
        (by rw [AffineCoxeter.affineSepSet_alcoveBasepoint]; simp)
  have hq_eq : q = wallNegRoot P b a := by
    rw [wallNegRoot_def, ← Set.singleton_eq_singleton_iff.mp (hsep.symm.trans hsep_a),
      AffineCoxeter.affRootNeg_invol]
  exact ⟨a, by rw [← hu]; simp [u], hq_eq ▸ hq_inv.symm⟩

private lemma isAlcoveStep_mpr {g : P.flip.affineWeylGroup}
    {a : Option b.flip.support} {γ : ι} {l : ℤ}
    (hgl : (γ, l) = AffineCoxeter.affRootAct P.flip
      (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2) (wallNegRoot P b a)) :
    IsAlcoveStep P b (g.1 '' weightAlcove P b)
      ((g * AffineCoxeter.affineSimpleRefl P.flip b.flip a).1 '' weightAlcove P b) γ l := by
  have : P.flip.IsReduced := P.instFlipIsReduced; have : P.flip.IsIrreducible := inferInstance
  have hg_ext := P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2
  have hwall : ∀ z, P.coroot' γ (g.1 z) - (l : R) =
      P.coroot' (wallNegRoot P b a).1 z - ((wallNegRoot P b a).2 : R) := fun z ↦ by
    simpa [← hgl] using coroot'_affRootAct_sub_eq P hg_ext (wallNegRoot P b a) z
  refine ⟨⟨g.1, g.2, rfl⟩, ⟨_, (g * AffineCoxeter.affineSimpleRefl P.flip b.flip a).2, rfl⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; linarith [hwall z, coroot'_wallNegRoot_lt P b a hz]
  · rintro _ ⟨z, hz, rfl⟩
    have hval : (g * AffineCoxeter.affineSimpleRefl P.flip b.flip a).1 z =
        g.1 (b.flip.affineWallReflection a z) := by simp [AffineCoxeter.coe_affineSimpleRefl]
    have hrefl : P.coroot' (wallNegRoot P b a).1 (b.flip.affineWallReflection a z) -
        ((wallNegRoot P b a).2 : R) =
        -(P.coroot' (wallNegRoot P b a).1 z - ((wallNegRoot P b a).2 : R)) := by
      rw [affineWallReflection_eq_wallNegRoot]
      have hself := P.flip.root'_affineCoreflection_self (wallNegRoot P b a).1
        ((wallNegRoot P b a).2 : R) z
      change P.coroot' (wallNegRoot P b a).1 _ =
        2 * ((wallNegRoot P b a).2 : R) - P.coroot' (wallNegRoot P b a).1 z at hself; linarith
    rw [hval]
    linarith [hwall (b.flip.affineWallReflection a z), hrefl, coroot'_wallNegRoot_lt P b a hz]
  · rintro β k hne1 hne2 _ ⟨zA, hzA, rfl⟩ _ ⟨zB, hzB, rfl⟩
    set r := AffineCoxeter.affRootAct P.flip (inv_mem hg_ext) (β, k)
    have hr_inv : AffineCoxeter.affRootAct P.flip hg_ext r = (β, k) := by
      dsimp only [r]; rw [← AffineCoxeter.affRootAct_symm_eq_inv]
      exact (AffineCoxeter.affRootAct P.flip hg_ext).apply_symm_apply _
    have hr_sub : ∀ z, P.coroot' β (g.1 z) - (k : R) = P.coroot' r.1 z - (r.2 : R) := fun z ↦ by
      simpa [hr_inv] using coroot'_affRootAct_sub_eq P hg_ext r z
    have hne_neg : r ≠ wallNegRoot P b a := fun hr ↦ hne1 (hr_inv.symm.trans (by rw [hr, hgl]))
    have hne_pos : r ≠ AffineCoxeter.wallPosRoot P.flip b.flip a := fun hr ↦ hne2 <| by
      have h1 : AffineCoxeter.affRootAct P.flip hg_ext r =
          AffineCoxeter.affRootNeg P.flip (γ, l) := by
        rw [hr, hgl, ← affRootAct_affRootNeg P hg_ext, wallNegRoot_def,
          AffineCoxeter.affRootNeg_invol]
      have h3 : AffineCoxeter.affRootNeg P.flip (γ, l) = (P.reflectionPerm γ γ, -l) := by
        refine AffineCoxeter.affRoot_eq_of_forall_sub_eq P.flip fun z ↦ ?_
        rw [AffineCoxeter.root'_affRootNeg_sub]
        change -(P.coroot' γ z - (l : R)) = P.coroot' (P.reflectionPerm γ γ) z - ((-l : ℤ) : R)
        rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg]; ring
      exact hr_inv.symm.trans (h1.trans h3)
    have hpos_iff : ∀ (p : ι × ℤ) z, z ∈ weightAlcove P b →
        ((p.2 : R) < P.coroot' p.1 z ↔ AffineCoxeter.IsAffineRootPos P.flip b.flip p) :=
      fun p z hz ↦ by
        rw [AffineCoxeter.isAffineRootPos_iff_lt_alcoveBasepoint]
        exact ((RootPairing.mem_fundamentalAlcove_iff_of_mem
          (AffineCoxeter.alcoveBasepoint_mem P.flip b.flip)).mp hz p.1 p.2).1
    set w := AffineCoxeter.wallParam P.flip b.flip a
    have hwall_perm : P.coroot' r.1 (b.flip.affineWallReflection a zB) - (r.2 : R) =
        P.coroot' (AffineCoxeter.affWallPerm P.flip w.1 w.2 r).1 zB -
          ((AffineCoxeter.affWallPerm P.flip w.1 w.2 r).2 : R) := by
      have hsub := coroot'_affRootAct_sub_eq P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
        (P.flip.affineCoreflection_mem_affineWeylGroup w.1 w.2))
        (AffineCoxeter.affWallPerm P.flip w.1 w.2 r) zB
      rwa [AffineCoxeter.affRootAct_affineCoreflection,
        ← AffineCoxeter.affineWallReflection_eq_wallParam,
        AffineCoxeter.affWallPerm_invol] at hsub
    have hp1 : r ≠ w := by rcases a with _ | i <;>
      [simpa [w, wallNegRoot_none, AffineCoxeter.wallParam_none] using hne_neg;
       simpa [w, AffineCoxeter.wallPosRoot_some, AffineCoxeter.wallParam_some] using hne_pos]
    have hp2 : r ≠ (P.flip.reflectionPerm w.1 w.1, -w.2) := by
      rw [P.flip_reflectionPerm]; rcases a with _ | i <;>
        [simpa [w, AffineCoxeter.wallPosRoot_none, AffineCoxeter.wallParam_none] using hne_pos;
         simpa [w, wallNegRoot_some, AffineCoxeter.wallParam_some] using hne_neg]
    have hrA : (k : R) < P.coroot' β (g.1 zA) ↔ (r.2 : R) < P.coroot' r.1 zA := by
      have := hr_sub zA; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hrB : (k : R) < P.coroot' β ((g * AffineCoxeter.affineSimpleRefl P.flip b.flip a).1 zB) ↔
        ((AffineCoxeter.affWallPerm P.flip w.1 w.2 r).2 : R) <
          P.coroot' (AffineCoxeter.affWallPerm P.flip w.1 w.2 r).1 zB := by
      have hvalB : (g * AffineCoxeter.affineSimpleRefl P.flip b.flip a).1 zB =
          g.1 (b.flip.affineWallReflection a zB) := by simp [AffineCoxeter.coe_affineSimpleRefl]
      rw [hvalB]; have := hr_sub (b.flip.affineWallReflection a zB)
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hrA, hrB, hpos_iff r zA hzA, hpos_iff _ zB hzB]
    exact (AffineCoxeter.isAffineRootPos_affWallPerm_wallParam P.flip b.flip a hp1 hp2).symm

/-- **Algebraic characterization of adjacent alcove steps**: `g(A_∘) →^{γ, l} h(A_∘)` holds iff
`h = g * s_a` for some wall reflection `s_a` of `A_∘` and `(γ, l) = g • wallNegRoot P b a`. -/
theorem isAlcoveStep_iff_exists_affineSimpleRefl [Archimedean R]
    (g h : P.flip.affineWeylGroup) (γ : ι) (l : ℤ) :
    IsAlcoveStep P b (g.1 '' weightAlcove P b) (h.1 '' weightAlcove P b) γ l ↔
      ∃ a : Option b.flip.support, h = g * AffineCoxeter.affineSimpleRefl P.flip b.flip a ∧
        (γ, l) = AffineCoxeter.affRootAct P.flip
          (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2) (wallNegRoot P b a) :=
  ⟨isAlcoveStep_mp P b, fun ⟨_, ha, hgl⟩ ↦ ha ▸ isAlcoveStep_mpr P b hgl⟩

/-- An adjacent alcove step `A →^{γ, l} B` reflects `A` onto `B` across `H_{γ, l}`. -/
theorem IsAlcoveStep.eq_image_weightAffineRefl [Archimedean R] {A B : Set M} {γ : ι} {l : ℤ}
    (hstep : IsAlcoveStep P b A B γ l) : B = weightAffineRefl P γ l '' A := by
  obtain ⟨g, hg, rfl⟩ := hstep.1; obtain ⟨h, hh, rfl⟩ := hstep.2.1
  obtain ⟨a, hgh, hgl⟩ :=
    (isAlcoveStep_iff_exists_affineSimpleRefl P b ⟨g, hg⟩ ⟨h, hh⟩ γ l).mp hstep
  have hconj : g * b.flip.affineWallReflection a * g⁻¹ = weightAffineRefl P γ l := by
    have h1 := AffineCoxeter.conj_affineCoreflection_eq_affRootAct P.flip
      (P.flip.affineWeylGroup_le_extendedAffineWeylGroup hg) (wallNegRoot P b a)
    rw [← hgl] at h1
    change g * P.flip.affineCoreflection (wallNegRoot P b a).1 ((wallNegRoot P b a).2 : R) * g⁻¹ =
      weightAffineRefl P γ l at h1
    rw [← h1, affineWallReflection_eq_wallNegRoot]
  have hh_eq : h = weightAffineRefl P γ l * g := by
    have hval := congrArg (fun x : P.flip.affineWeylGroup ↦ x.1) hgh
    simp only [Subgroup.coe_mul, AffineCoxeter.coe_affineSimpleRefl] at hval
    rw [hval, ← hconj]; group
  rw [hh_eq, AffineEquiv.coe_mul, Set.image_comp]

/-- Given an alcove `A` and step root `γ`, the adjacent alcove `B` and level `l` are unique. -/
theorem IsAlcoveStep.unique [Archimedean R] {A B₁ B₂ : Set M} {γ : ι} {l₁ l₂ : ℤ}
    (h₁ : IsAlcoveStep P b A B₁ γ l₁) (h₂ : IsAlcoveStep P b A B₂ γ l₂) :
    B₁ = B₂ ∧ l₁ = l₂ := by
  obtain ⟨g, hg, rfl⟩ := h₁.1
  obtain ⟨h₁', hh₁', rfl⟩ := h₁.2.1; obtain ⟨h₂', hh₂', rfl⟩ := h₂.2.1
  obtain ⟨a₁, ha₁, hgl₁⟩ :=
    (isAlcoveStep_iff_exists_affineSimpleRefl P b ⟨g, hg⟩ ⟨h₁', hh₁'⟩ γ l₁).mp h₁
  obtain ⟨a₂, ha₂, hgl₂⟩ :=
    (isAlcoveStep_iff_exists_affineSimpleRefl P b ⟨g, hg⟩ ⟨h₂', hh₂'⟩ γ l₂).mp h₂
  have hfst : (wallNegRoot P b a₁).1 = (wallNegRoot P b a₂).1 := by
    have h1 := congrArg Prod.fst hgl₁; have h2 := congrArg Prod.fst hgl₂
    rw [affRootAct_fst_eq_affRootPerm] at h1 h2
    exact affRootPerm_injective P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup hg)
      (h1.symm.trans h2)
  obtain rfl : a₁ = a₂ := wallNegRoot_fst_injective P b hfst
  have hh : h₁' = h₂' := congrArg (fun x : P.flip.affineWeylGroup ↦ x.1) (ha₁.trans ha₂.symm)
  exact ⟨by rw [hh], congrArg Prod.snd (hgl₁.trans hgl₂.symm)⟩

/-- Translating an adjacent alcove step by `λ ∈ P.weightLattice` preserves `γ` and shifts the
wall level by `⟨λ, γ^∨⟩`. -/
theorem IsAlcoveStep.image_constVAdd [Archimedean R] {lam : M} (hlam : lam ∈ P.weightLattice)
    {A B : Set M} {γ : ι} {l : ℤ} (hstep : IsAlcoveStep P b A B γ l) :
    IsAlcoveStep P b (AffineEquiv.constVAdd R M lam '' A)
      (AffineEquiv.constVAdd R M lam '' B) γ (l + corootInt P γ lam) := by
  have ht := P.flip.constVAdd_mem_extendedAffineWeylGroup_iff.mpr
    (show lam ∈ P.flip.coweightLattice by rwa [RootPairing.coweightLattice_flip])
  refine ⟨hstep.1.image_extendedAffineWeylGroup P b ht,
    hstep.2.1.image_extendedAffineWeylGroup P b ht, ?_, ?_, ?_⟩
  · rintro _ ⟨ν, hν, rfl⟩
    simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, map_add, Int.cast_add,
      cast_corootInt P hlam]
    linarith [hstep.2.2.1 ν hν]
  · rintro _ ⟨ν, hν, rfl⟩
    simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, map_add, Int.cast_add,
      cast_corootInt P hlam]
    linarith [hstep.2.2.2.1 ν hν]
  · rintro β k hne1 hne2 _ ⟨νA, hνA, rfl⟩ _ ⟨νB, hνB, rfl⟩
    set k' : ℤ := k - corootInt P β lam
    have hne1' : (β, k') ≠ (γ, l) := fun h ↦ by
      obtain ⟨rfl, _⟩ := Prod.mk.inj h; exact hne1 (Prod.ext rfl (by omega))
    have hne2' : (β, k') ≠ (P.reflectionPerm γ γ, -l) := fun h ↦ by
      obtain ⟨rfl, _⟩ := Prod.mk.inj h
      have := corootInt_reflectionPerm_self P hlam γ; exact hne2 (Prod.ext rfl (by omega))
    have hsame := hstep.2.2.2.2 β k' hne1' hne2' νA hνA νB hνB
    have hcast : (k' : R) = (k : R) - P.coroot' β lam := by
      simp only [k', Int.cast_sub, cast_corootInt P hlam]
    rw [hcast] at hsame; simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, map_add]
    exact ⟨fun h ↦ by linarith [hsame.mp (by linarith)],
      fun h ↦ by linarith [hsame.mpr (by linarith)]⟩

end AlcoveStepHelpers

end AlcoveSteps

/-! ### Alcove Paths, Step Levels, Colevels, and Concatenation -/

section AlcovePaths

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]

/-- `IsAlcovePathFrom P b A B Γ` asserts that `Γ = [γ₁, …, γₘ]` is the root-step sequence of an
alcove path from `A₀ = A` to `Aₘ = B`. -/
def IsAlcovePathFrom : Set M → Set M → List ι → Prop
  | A, B, [] => IsAlcove P b A ∧ A = B
  | A, B, γ :: Γ => ∃ (A' : Set M) (l : ℤ), IsAlcoveStep P b A A' γ l ∧ IsAlcovePathFrom A' B Γ

@[simp] theorem isAlcovePathFrom_nil (A B : Set M) :
    IsAlcovePathFrom P b A B [] ↔ IsAlcove P b A ∧ A = B := Iff.rfl

@[simp] theorem isAlcovePathFrom_cons (A B : Set M) (γ : ι) (Γ : List ι) :
    IsAlcovePathFrom P b A B (γ :: Γ) ↔
      ∃ (A' : Set M) (l : ℤ), IsAlcoveStep P b A A' γ l ∧ IsAlcovePathFrom P b A' B Γ := Iff.rfl

theorem IsAlcovePathFrom.start_isAlcove {A B : Set M} {Γ : List ι}
    (h : IsAlcovePathFrom P b A B Γ) : IsAlcove P b A := by
  cases Γ with | nil => exact h.1 | cons _ _ => obtain ⟨_, _, hstep, _⟩ := h; exact hstep.1

theorem IsAlcovePathFrom.end_isAlcove {A B : Set M} {Γ : List ι}
    (h : IsAlcovePathFrom P b A B Γ) : IsAlcove P b B := by
  induction Γ generalizing A with
  | nil => exact h.2 ▸ h.1
  | cons _ _ ih => obtain ⟨_, _, _, hrest⟩ := h; exact ih hrest

theorem IsAlcovePathFrom.append {A B C : Set M} {Γ₁ Γ₂ : List ι}
    (h₁ : IsAlcovePathFrom P b A B Γ₁) (h₂ : IsAlcovePathFrom P b B C Γ₂) :
    IsAlcovePathFrom P b A C (Γ₁ ++ Γ₂) := by
  induction Γ₁ generalizing A with
  | nil => exact h₁.2 ▸ h₂
  | cons _ _ ih => obtain ⟨A', l, hstep, hrest⟩ := h₁; exact ⟨A', l, hstep, ih hrest⟩

theorem isAlcovePathFrom_append_iff {A C : Set M} {Γ₁ Γ₂ : List ι} :
    IsAlcovePathFrom P b A C (Γ₁ ++ Γ₂) ↔
      ∃ B : Set M, IsAlcovePathFrom P b A B Γ₁ ∧ IsAlcovePathFrom P b B C Γ₂ := by
  constructor
  · induction Γ₁ generalizing A with
    | nil => intro h; exact ⟨A, ⟨h.start_isAlcove P b, rfl⟩, h⟩
    | cons _ _ ih =>
      intro h; obtain ⟨A', l, hstep, hrest⟩ := h; obtain ⟨B, hB₁, hB₂⟩ := ih hrest
      exact ⟨B, ⟨A', l, hstep, hB₁⟩, hB₂⟩
  · rintro ⟨B, h₁, h₂⟩; exact h₁.append P b h₂

/-- `IsAlcovePath P b lam Γ` (`Γ ∈ AP(λ)`) asserts that `Γ` is the root-step sequence of an alcove
path from `A_∘` to `A_λ = A_∘ + λ`. -/
def IsAlcovePath (lam : M) (Γ : List ι) : Prop :=
  IsAlcovePathFrom P b (weightAlcove P b) (weightAlcoveShift P b lam) Γ

/-- Definitional unfolding of `IsAlcovePath`. -/
lemma isAlcovePath_def (lam : M) (Γ : List ι) :
    IsAlcovePath P b lam Γ =
      IsAlcovePathFrom P b (weightAlcove P b) (weightAlcoveShift P b lam) Γ := (rfl)

@[simp] theorem isAlcovePath_zero_nil : IsAlcovePath P b 0 [] :=
  ⟨isAlcove_weightAlcove P b, by simp⟩

/-- The sequence of wall levels `[l₁, …, lₘ]` crossed by `Γ` starting at alcove `A`. -/
noncomputable def alcoveStepLevelsFrom : Set M → List ι → List ℤ
  | _, [] => []
  | A, γ :: Γ => @dite _ (∃ p : Set M × ℤ, IsAlcoveStep P b A p.1 γ p.2) (Classical.propDecidable _)
      (fun h ↦ h.choose.2 :: alcoveStepLevelsFrom h.choose.1 Γ)
      (fun _ ↦ 0 :: alcoveStepLevelsFrom A Γ)

@[simp] theorem alcoveStepLevelsFrom_nil (A : Set M) :
    alcoveStepLevelsFrom P b A [] = [] := (rfl)

@[simp] theorem length_alcoveStepLevelsFrom (A : Set M) (Γ : List ι) :
    (alcoveStepLevelsFrom P b A Γ).length = Γ.length := by
  induction Γ generalizing A with
  | nil => rfl | cons _ _ ih => unfold alcoveStepLevelsFrom; split_ifs <;> simp [ih]

/-- The sequence of wall levels `[l₁, …, lₘ]` crossed by an alcove path `Γ` starting from `A_∘`. -/
noncomputable def alcoveStepLevels (Γ : List ι) : List ℤ :=
  alcoveStepLevelsFrom P b (weightAlcove P b) Γ

/-- Definitional unfolding of `alcoveStepLevels`. -/
lemma alcoveStepLevels_def (Γ : List ι) :
    alcoveStepLevels P b Γ = alcoveStepLevelsFrom P b (weightAlcove P b) Γ := (rfl)

@[simp] theorem alcoveStepLevels_nil : alcoveStepLevels P b [] = [] := (rfl)

@[simp] theorem length_alcoveStepLevels (Γ : List ι) : (alcoveStepLevels P b Γ).length = Γ.length :=
  length_alcoveStepLevelsFrom P b (weightAlcove P b) Γ

/-- The sequence of **colevels** `l_t' = ⟨λ, γ_t^∨⟩ - l_t` of an alcove path `Γ` relative to `λ`. -/
noncomputable def alcoveStepCoLevels (lam : M) (Γ : List ι) : List ℤ :=
  List.zipWith (fun γ l ↦ corootInt P γ lam - l) Γ (alcoveStepLevels P b Γ)

/-- Definitional unfolding of `alcoveStepCoLevels`. -/
lemma alcoveStepCoLevels_def (lam : M) (Γ : List ι) :
    alcoveStepCoLevels P b lam Γ =
      List.zipWith (fun γ l ↦ corootInt P γ lam - l) Γ (alcoveStepLevels P b Γ) := (rfl)

@[simp] theorem alcoveStepCoLevels_nil (lam : M) : alcoveStepCoLevels P b lam [] = [] := (rfl)

@[simp] theorem length_alcoveStepCoLevels (lam : M) (Γ : List ι) :
    (alcoveStepCoLevels P b lam Γ).length = Γ.length := by simp [alcoveStepCoLevels_def]

theorem getElem_alcoveStepCoLevels (lam : M) (Γ : List ι) {t : ℕ}
    (ht : t < (alcoveStepCoLevels P b lam Γ).length) :
    (alcoveStepCoLevels P b lam Γ)[t] =
      corootInt P (Γ[t]'(by simpa using ht)) lam -
        (alcoveStepLevels P b Γ)[t]'(by simpa using ht) := by
  simp [alcoveStepCoLevels_def]

theorem cast_getElem_alcoveStepCoLevels {lam : M} (hlam : lam ∈ P.weightLattice) (Γ : List ι)
    {t : ℕ} (ht : t < (alcoveStepCoLevels P b lam Γ).length) :
    ((alcoveStepCoLevels P b lam Γ)[t] : R) =
      P.coroot' (Γ[t]'(by simpa using ht)) lam -
        ((alcoveStepLevels P b Γ)[t]'(by simpa using ht) : R) := by
  rw [getElem_alcoveStepCoLevels, Int.cast_sub, cast_corootInt P hlam]

variable [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Archimedean R]

theorem alcoveStepLevelsFrom_cons_of_step {A A' : Set M} {γ : ι} {l : ℤ}
    (hstep : IsAlcoveStep P b A A' γ l) (Γ : List ι) :
    alcoveStepLevelsFrom P b A (γ :: Γ) = l :: alcoveStepLevelsFrom P b A' Γ := by
  have hex : ∃ p : Set M × ℤ, IsAlcoveStep P b A p.1 γ p.2 := ⟨(A', l), hstep⟩
  have heq : alcoveStepLevelsFrom P b A (γ :: Γ) =
      hex.choose.2 :: alcoveStepLevelsFrom P b hex.choose.1 Γ := by
    rw [alcoveStepLevelsFrom, dite_eq_left hex]
  obtain ⟨hA', hl⟩ := IsAlcoveStep.unique P b hex.choose_spec hstep; rw [heq, hA', hl]

theorem alcoveStepLevelsFrom_append {A B : Set M} {Γ₁ : List ι}
    (h₁ : IsAlcovePathFrom P b A B Γ₁) (Γ₂ : List ι) :
    alcoveStepLevelsFrom P b A (Γ₁ ++ Γ₂) =
      alcoveStepLevelsFrom P b A Γ₁ ++ alcoveStepLevelsFrom P b B Γ₂ := by
  induction Γ₁ generalizing A with
  | nil => simp [h₁.2]
  | cons _ _ ih =>
    obtain ⟨_, _, hstep, hrest⟩ := h₁
    rw [List.cons_append, alcoveStepLevelsFrom_cons_of_step P b hstep,
      alcoveStepLevelsFrom_cons_of_step P b hstep, ih hrest, List.cons_append]

theorem IsAlcovePathFrom.image_constVAdd {lam : M} (hlam : lam ∈ P.weightLattice)
    {A B : Set M} {Ξ : List ι} (hΞ : IsAlcovePathFrom P b A B Ξ) :
    IsAlcovePathFrom P b (AffineEquiv.constVAdd R M lam '' A)
      (AffineEquiv.constVAdd R M lam '' B) Ξ := by
  induction Ξ generalizing A with
  | nil =>
    exact ⟨hΞ.1.image_extendedAffineWeylGroup P b
      (P.flip.constVAdd_mem_extendedAffineWeylGroup_iff.mpr
        (by rwa [RootPairing.coweightLattice_flip])), by rw [hΞ.2]⟩
  | cons ξ _ ih =>
    obtain ⟨A', l, hstep, hrest⟩ := hΞ
    exact ⟨AffineEquiv.constVAdd R M lam '' A', l + corootInt P ξ lam,
      hstep.image_constVAdd P b hlam, ih hrest⟩

theorem alcoveStepLevelsFrom_image_constVAdd {lam : M} (hlam : lam ∈ P.weightLattice)
    {A B : Set M} {Ξ : List ι} (hΞ : IsAlcovePathFrom P b A B Ξ) :
    alcoveStepLevelsFrom P b (AffineEquiv.constVAdd R M lam '' A) Ξ =
      List.zipWith (fun ξ k ↦ corootInt P ξ lam + k) Ξ (alcoveStepLevelsFrom P b A Ξ) := by
  induction Ξ generalizing A with
  | nil => rfl
  | cons _ _ ih =>
    obtain ⟨_, _, hstep, hrest⟩ := hΞ
    rw [alcoveStepLevelsFrom_cons_of_step P b (hstep.image_constVAdd P b hlam),
      alcoveStepLevelsFrom_cons_of_step P b hstep, ih hrest, List.zipWith_cons_cons, add_comm]

/-- **Concatenation of alcove paths**: if `Γ ∈ AP(λ)` and `Ξ ∈ AP(μ)` with `λ ∈ P.weightLattice`,
then `Γ ++ Ξ ∈ AP(λ + μ)`. -/
theorem IsAlcovePath.append {lam mu : M} (hlam : lam ∈ P.weightLattice) {Γ Ξ : List ι}
    (hΓ : IsAlcovePath P b lam Γ) (hΞ : IsAlcovePath P b mu Ξ) :
    IsAlcovePath P b (lam + mu) (Γ ++ Ξ) := by
  rw [isAlcovePath_def, weightAlcoveShift_add]
  exact IsAlcovePathFrom.append P b hΓ (hΞ.image_constVAdd P b hlam)

/-- **Wall levels of a concatenated alcove path**: for `Γ ∈ AP(λ)` (`λ ∈ P.weightLattice`) and
`Ξ ∈ AP(μ)`, the levels of `Γ ++ Ξ` keep those of `Γ` and shift each level `k_q` of `Ξ` by
`⟨λ, ξ_q^∨⟩`. -/
theorem alcoveStepLevels_append {lam mu : M} (hlam : lam ∈ P.weightLattice) {Γ Ξ : List ι}
    (hΓ : IsAlcovePath P b lam Γ) (hΞ : IsAlcovePath P b mu Ξ) :
    alcoveStepLevels P b (Γ ++ Ξ) =
      alcoveStepLevels P b Γ ++
        List.zipWith (fun ξ k ↦ corootInt P ξ lam + k) Ξ (alcoveStepLevels P b Ξ) := by
  rw [alcoveStepLevels_def, alcoveStepLevelsFrom_append P b hΓ, ← alcoveStepLevels_def,
    weightAlcoveShift_def, alcoveStepLevelsFrom_image_constVAdd P b hlam hΞ, ← alcoveStepLevels_def]

/-- Cast form of `alcoveStepLevels_append` at a suffix index `Γ.length + q`. -/
theorem cast_getElem_alcoveStepLevels_append_right {lam mu : M} (hlam : lam ∈ P.weightLattice)
    {Γ Ξ : List ι} (hΓ : IsAlcovePath P b lam Γ) (hΞ : IsAlcovePath P b mu Ξ)
    {q : ℕ} (hq : q < Ξ.length) :
    ((alcoveStepLevels P b (Γ ++ Ξ))[Γ.length + q]'(by simp; omega) : R) =
      P.coroot' (Ξ[q]'hq) lam + ((alcoveStepLevels P b Ξ)[q]'(by simpa using hq) : R) := by
  have hget : (alcoveStepLevels P b (Γ ++ Ξ))[Γ.length + q]'(by simp; omega) =
      corootInt P (Ξ[q]'hq) lam + (alcoveStepLevels P b Ξ)[q]'(by simpa using hq) := by
    simp only [alcoveStepLevels_append P b hlam hΓ hΞ]
    rw [List.getElem_append_right (by simp)]; simp [List.getElem_zipWith]
  rw [hget, Int.cast_add, cast_corootInt P hlam]

/-- **Colevels of a concatenated alcove path**: on the `Γ` prefix, colevels shift by `⟨μ, γ_t^∨⟩`,
while on the `Ξ` suffix they coincide with the colevels of `Ξ`. -/
theorem alcoveStepCoLevels_append {lam mu : M} (hlam : lam ∈ P.weightLattice)
    (hmu : mu ∈ P.weightLattice) {Γ Ξ : List ι} (hΓ : IsAlcovePath P b lam Γ)
    (hΞ : IsAlcovePath P b mu Ξ) :
    alcoveStepCoLevels P b (lam + mu) (Γ ++ Ξ) =
      List.zipWith (fun γ l' ↦ corootInt P γ mu + l') Γ (alcoveStepCoLevels P b lam Γ) ++
        alcoveStepCoLevels P b mu Ξ := by
  rw [alcoveStepCoLevels_def, alcoveStepLevels_append P b hlam hΓ hΞ, List.zipWith_append (by simp)]
  congr 1 <;> refine List.ext_getElem (by simp) fun _ _ _ ↦ ?_
  · simp [alcoveStepCoLevels_def, List.getElem_zipWith, corootInt_add P hlam hmu]; ring
  · simp [alcoveStepCoLevels_def, List.getElem_zipWith, corootInt_add P hlam hmu]

end AlcovePaths

/-! ### Bijection with Affine Coxeter Words and Reduced Alcove Paths -/

section CoxeterBijection

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]

/-- The root-step sequence produced by a Coxeter word `ω` starting from alcove `g(A_∘)`. -/
noncomputable def wordToAlcoveRootsFrom [P.IsCrystallographic] (g : P.flip.affineWeylGroup) :
    List (Option b.flip.support) → List ι
  | [] => []
  | a :: ω =>
    (AffineCoxeter.affRootAct P.flip
      (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2) (wallNegRoot P b a)).1 ::
      wordToAlcoveRootsFrom (g * AffineCoxeter.affineSimpleRefl P.flip b.flip a) ω

@[simp] theorem wordToAlcoveRootsFrom_nil [P.IsCrystallographic] (g : P.flip.affineWeylGroup) :
    wordToAlcoveRootsFrom P b g [] = [] := (rfl)

@[simp] theorem wordToAlcoveRootsFrom_cons [P.IsCrystallographic] (g : P.flip.affineWeylGroup)
    (a : Option b.flip.support) (ω : List (Option b.flip.support)) :
    wordToAlcoveRootsFrom P b g (a :: ω) =
      affRootPerm P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2) (wallNegRoot P b a).1 ::
        wordToAlcoveRootsFrom P b (g * AffineCoxeter.affineSimpleRefl P.flip b.flip a) ω := by
  rw [wordToAlcoveRootsFrom, affRootAct_fst_eq_affRootPerm]

@[simp] theorem length_wordToAlcoveRootsFrom [P.IsCrystallographic] (g : P.flip.affineWeylGroup)
    (ω : List (Option b.flip.support)) : (wordToAlcoveRootsFrom P b g ω).length = ω.length := by
  induction ω generalizing g with | nil => rfl | cons _ _ ih => simp [ih]

theorem wordToAlcoveRootsFrom_append [P.IsCrystallographic] (g : P.flip.affineWeylGroup)
    (ω₁ ω₂ : List (Option b.flip.support)) :
    wordToAlcoveRootsFrom P b g (ω₁ ++ ω₂) = wordToAlcoveRootsFrom P b g ω₁ ++
      wordToAlcoveRootsFrom P b (g * AffineCoxeter.affineWordProd P.flip b.flip ω₁) ω₂ := by
  induction ω₁ generalizing g with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, wordToAlcoveRootsFrom_cons, ih,
      AffineCoxeter.affineWordProd_cons, mul_assoc]

theorem wordToAlcoveRootsFrom_mul [P.IsCrystallographic] (g h : P.flip.affineWeylGroup)
    (ω : List (Option b.flip.support)) :
    wordToAlcoveRootsFrom P b (g * h) ω = (wordToAlcoveRootsFrom P b h ω).map
      (affRootPerm P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2)) := by
  induction ω generalizing h with
  | nil => rfl
  | cons _ _ ih =>
    simp only [wordToAlcoveRootsFrom_cons, List.map_cons, mul_assoc, ih]
    exact congrArg (· :: _) (affRootPerm_mul P
      (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2)
      (P.flip.affineWeylGroup_le_extendedAffineWeylGroup h.2) _)

/-- The root-step sequence `Γ = wordToAlcoveRoots P b ω` of the alcove path from `A_∘` to
`(affineWordProd ω)(A_∘)` traced by `ω`. -/
noncomputable def wordToAlcoveRoots [P.IsCrystallographic] (ω : List (Option b.flip.support)) :
    List ι := wordToAlcoveRootsFrom P b 1 ω

/-- Definitional unfolding of `wordToAlcoveRoots`. -/
lemma wordToAlcoveRoots_def [P.IsCrystallographic] (ω : List (Option b.flip.support)) :
    wordToAlcoveRoots P b ω = wordToAlcoveRootsFrom P b 1 ω := (rfl)

@[simp] theorem wordToAlcoveRoots_nil [P.IsCrystallographic] :
    wordToAlcoveRoots P b [] = [] := (rfl)

@[simp] theorem length_wordToAlcoveRoots [P.IsCrystallographic]
    (ω : List (Option b.flip.support)) : (wordToAlcoveRoots P b ω).length = ω.length :=
  length_wordToAlcoveRootsFrom P b 1 ω

theorem wordToAlcoveRootsFrom_injective [P.IsCrystallographic] (g : P.flip.affineWeylGroup) :
    Function.Injective (wordToAlcoveRootsFrom P b g) := by
  intro ω₁ ω₂ h
  induction ω₁ generalizing ω₂ g with
  | nil => cases ω₂ with | nil => rfl | cons _ _ => simp at h
  | cons a₁ _ ih =>
    cases ω₂ with | nil => simp at h | cons a₂ _ =>
      simp only [wordToAlcoveRootsFrom_cons, List.cons.injEq] at h
      obtain rfl : a₁ = a₂ := wallNegRoot_fst_injective P b
        (affRootPerm_injective P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2) h.1)
      exact congrArg (a₁ :: ·) (ih _ h.2)

/-- Distinct Coxeter words trace distinct root-step sequences. -/
theorem wordToAlcoveRoots_injective [P.IsCrystallographic] :
    Function.Injective (wordToAlcoveRoots P b) := wordToAlcoveRootsFrom_injective P b 1

variable [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Archimedean R]

theorem isAlcovePathFrom_wordToAlcoveRootsFrom (g : P.flip.affineWeylGroup)
    (ω : List (Option b.flip.support)) :
    IsAlcovePathFrom P b (g.1 '' weightAlcove P b)
      ((g * AffineCoxeter.affineWordProd P.flip b.flip ω).1 '' weightAlcove P b)
      (wordToAlcoveRootsFrom P b g ω) := by
  have : P.flip.IsIrreducible := inferInstance
  induction ω generalizing g with
  | nil =>
    simp only [wordToAlcoveRootsFrom_nil, AffineCoxeter.affineWordProd_nil, mul_one,
      isAlcovePathFrom_nil]
    exact ⟨⟨g.1, g.2, rfl⟩, trivial⟩
  | cons a ω ih =>
    set p := AffineCoxeter.affRootAct P.flip
      (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2) (wallNegRoot P b a)
    have hstep := (isAlcoveStep_iff_exists_affineSimpleRefl P b g
      (g * AffineCoxeter.affineSimpleRefl P.flip b.flip a) p.1 p.2).mpr ⟨a, rfl, rfl⟩
    rw [wordToAlcoveRootsFrom_cons, isAlcovePathFrom_cons]
    refine ⟨(g * AffineCoxeter.affineSimpleRefl P.flip b.flip a).1 '' weightAlcove P b, p.2,
      by simpa [p, affRootAct_fst_eq_affRootPerm] using hstep,
      by simpa [AffineCoxeter.affineWordProd_cons, mul_assoc] using
        ih (g * AffineCoxeter.affineSimpleRefl P.flip b.flip a)⟩

theorem exists_wordToAlcoveRootsFrom_of_isAlcovePathFrom (g h : P.flip.affineWeylGroup)
    {Γ : List ι}
    (hΓ : IsAlcovePathFrom P b (g.1 '' weightAlcove P b) (h.1 '' weightAlcove P b) Γ) :
    ∃ ω : List (Option b.flip.support),
      g * AffineCoxeter.affineWordProd P.flip b.flip ω = h ∧
        wordToAlcoveRootsFrom P b g ω = Γ := by
  induction Γ generalizing g with
  | nil => exact ⟨[], by simp [eq_of_image_weightAlcove_eq P b hΓ.2], rfl⟩
  | cons γ _ ih =>
    obtain ⟨A', l, hstep, hrest⟩ := hΓ; obtain ⟨g', hg', rfl⟩ := hstep.2.1
    obtain ⟨a, ha_eq, hgl⟩ :=
      (isAlcoveStep_iff_exists_affineSimpleRefl P b g ⟨g', hg'⟩ γ l).mp hstep
    obtain ⟨ω, hω_prod, hω_roots⟩ := ih ⟨g', hg'⟩ hrest
    refine ⟨a :: ω, by rw [AffineCoxeter.affineWordProd_cons, ← mul_assoc, ← ha_eq, hω_prod], ?_⟩
    have hfst := congrArg Prod.fst hgl; rw [affRootAct_fst_eq_affRootPerm] at hfst
    rw [wordToAlcoveRootsFrom_cons, ← ha_eq, hω_roots, ← hfst]

/-- A word `ω` spelling `alcoveTranslation P b hlam` traces an alcove path in `AP(λ)`. -/
theorem isAlcovePath_wordToAlcoveRoots {lam : M} (hlam : lam ∈ P.weightLattice)
    {ω : List (Option b.flip.support)}
    (hω : AffineCoxeter.affineWordProd P.flip b.flip ω = alcoveTranslation P b hlam) :
    IsAlcovePath P b lam (wordToAlcoveRoots P b ω) := by
  have h := isAlcovePathFrom_wordToAlcoveRootsFrom P b 1 ω
  rw [one_mul, hω, image_alcoveTranslation_weightAlcove] at h
  simpa [isAlcovePath_def, wordToAlcoveRoots_def] using h

/-- **Bijection between alcove paths in `AP(λ)` and affine Coxeter words for `v_λ`**. -/
noncomputable def alcovePathEquivAffineWord {lam : M} (hlam : lam ∈ P.weightLattice) :
    {Γ : List ι // IsAlcovePath P b lam Γ} ≃
      {ω : List (Option b.flip.support) //
        AffineCoxeter.affineWordProd P.flip b.flip ω = alcoveTranslation P b hlam} :=
  (Equiv.ofBijective
    (fun ω : {ω : List (Option b.flip.support) //
        AffineCoxeter.affineWordProd P.flip b.flip ω = alcoveTranslation P b hlam} ↦
      (⟨wordToAlcoveRoots P b ω.1, isAlcovePath_wordToAlcoveRoots P b hlam ω.2⟩ :
        {Γ : List ι // IsAlcovePath P b lam Γ}))
    ⟨fun _ _ h ↦ Subtype.ext (wordToAlcoveRoots_injective P b (congrArg Subtype.val h)),
     fun ⟨Γ, hΓ⟩ ↦ by
      have hΓ' : IsAlcovePathFrom P b ((1 : P.flip.affineWeylGroup).1 '' weightAlcove P b)
          ((alcoveTranslation P b hlam).1 '' weightAlcove P b) Γ := by
        simpa [isAlcovePath_def, image_alcoveTranslation_weightAlcove] using hΓ
      obtain ⟨ω, hω_prod, hω_roots⟩ :=
        exists_wordToAlcoveRootsFrom_of_isAlcovePathFrom P b 1 (alcoveTranslation P b hlam) hΓ'
      rw [one_mul] at hω_prod; exact ⟨⟨ω, hω_prod⟩, Subtype.ext hω_roots⟩⟩).symm

@[simp] theorem alcovePathEquivAffineWord_symm_apply {lam : M} (hlam : lam ∈ P.weightLattice)
    (ω : {ω : List (Option b.flip.support) //
      AffineCoxeter.affineWordProd P.flip b.flip ω = alcoveTranslation P b hlam}) :
    ((alcovePathEquivAffineWord P b hlam).symm ω).1 = wordToAlcoveRoots P b ω.1 := (rfl)

@[simp] theorem wordToAlcoveRoots_alcovePathEquivAffineWord {lam : M} (hlam : lam ∈ P.weightLattice)
    (Γ : {Γ : List ι // IsAlcovePath P b lam Γ}) :
    wordToAlcoveRoots P b (alcovePathEquivAffineWord P b hlam Γ).1 = Γ.1 :=
  congrArg Subtype.val ((alcovePathEquivAffineWord P b hlam).symm_apply_apply Γ)

@[simp] theorem length_alcovePathEquivAffineWord {lam : M} (hlam : lam ∈ P.weightLattice)
    (Γ : {Γ : List ι // IsAlcovePath P b lam Γ}) :
    (alcovePathEquivAffineWord P b hlam Γ).1.length = Γ.1.length := by
  rw [← length_wordToAlcoveRoots P b, wordToAlcoveRoots_alcovePathEquivAffineWord]

/-- An alcove path `Γ` from `A` to `B` is **reduced** if it has minimal length. -/
def IsReducedAlcovePathFrom (A B : Set M) (Γ : List ι) : Prop :=
  IsAlcovePathFrom P b A B Γ ∧ ∀ Γ' : List ι, IsAlcovePathFrom P b A B Γ' → Γ.length ≤ Γ'.length

/-- An alcove path `Γ ∈ AP(λ)` is **reduced** (`Γ ∈ RAP(λ)`) if it has minimal length among all
alcove paths from `A_∘` to `A_λ = A_∘ + λ`. -/
def IsReducedAlcovePath (lam : M) (Γ : List ι) : Prop :=
  IsReducedAlcovePathFrom P b (weightAlcove P b) (weightAlcoveShift P b lam) Γ

omit [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Archimedean R] in
/-- Definitional unfolding of `IsReducedAlcovePath`. -/
lemma isReducedAlcovePath_def (lam : M) (Γ : List ι) :
    IsReducedAlcovePath P b lam Γ =
      (IsAlcovePath P b lam Γ ∧ ∀ Γ' : List ι, IsAlcovePath P b lam Γ' → Γ.length ≤ Γ'.length) :=
  (rfl)

omit [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Archimedean R] in
@[simp, grind =] theorem isReducedAlcovePath_iff {lam : M} {Γ : List ι} :
    IsReducedAlcovePath P b lam Γ ↔
      IsAlcovePath P b lam Γ ∧ ∀ Γ' : List ι, IsAlcovePath P b lam Γ' → Γ.length ≤ Γ'.length :=
  Iff.rfl

/-- **Reduced alcove paths correspond to reduced affine Coxeter words**: `Γ ∈ RAP(λ)` holds iff
its corresponding word `ω` is reduced in `affineCoxeterSystem P.flip b.flip`. -/
theorem isReducedAlcovePath_iff_isReduced {lam : M} (hlam : lam ∈ P.weightLattice)
    (Γ : {Γ : List ι // IsAlcovePath P b lam Γ}) :
    IsReducedAlcovePath P b lam Γ.1 ↔
      (AffineCoxeter.affineCoxeterSystem P.flip b.flip).IsReduced
        (alcovePathEquivAffineWord P b hlam Γ).1 := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  set cs := AffineCoxeter.affineCoxeterSystem P.flip b.flip
  set ω := alcovePathEquivAffineWord P b hlam Γ
  have hprod : cs.wordProd ω.1 = alcoveTranslation P b hlam := by
    rw [AffineCoxeter.affineCoxeterSystem_wordProd, ω.2]
  constructor
  · intro hred; rw [CoxeterSystem.IsReduced, hprod]
    obtain ⟨ω₀, hω₀_red, hω₀_prod⟩ := cs.exists_isReduced (alcoveTranslation P b hlam)
    have hle₁ : cs.length (alcoveTranslation P b hlam) ≤ ω.1.length := by
      simpa [hprod] using cs.length_wordProd_le ω.1
    have hle_g := hred.2 (wordToAlcoveRoots P b ω₀) (isAlcovePath_wordToAlcoveRoots P b hlam <| by
      rw [← AffineCoxeter.affineCoxeterSystem_wordProd]; exact hω₀_prod.symm)
    have hlen_g : ω.1.length = Γ.1.length := length_alcovePathEquivAffineWord P b hlam Γ
    have hlen_0 : (wordToAlcoveRoots P b ω₀).length = ω₀.length := length_wordToAlcoveRoots P b ω₀
    have hlen_c : ω₀.length = cs.length (alcoveTranslation P b hlam) := by
      have := hω₀_red.eq; rw [← hω₀_prod] at this; exact this.symm
    exact le_antisymm hle₁ (by omega)
  · intro hred; refine ⟨Γ.2, fun Γ' hΓ' ↦ ?_⟩
    set ω' := alcovePathEquivAffineWord P b hlam ⟨Γ', hΓ'⟩
    have hle := cs.length_wordProd_le ω'.1
    rw [AffineCoxeter.affineCoxeterSystem_wordProd, ω'.2] at hle
    calc Γ.1.length = ω.1.length := (length_alcovePathEquivAffineWord P b hlam Γ).symm
      _ = cs.length (alcoveTranslation P b hlam) := hred.eq.symm.trans (congrArg cs.length hprod)
      _ ≤ ω'.1.length := hle
      _ = Γ'.length := length_alcovePathEquivAffineWord P b hlam ⟨Γ', hΓ'⟩

/-- Every reduced alcove path in `RAP(λ)` has length equal to the alcove length of `v_λ`. -/
theorem length_of_isReducedAlcovePath {lam : M} (hlam : lam ∈ P.weightLattice) {Γ : List ι}
    (hΓ : IsReducedAlcovePath P b lam Γ) :
    Γ.length = AffineCoxeter.alcoveLength P.flip b.flip (alcoveTranslation P b hlam).1 := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  have hred := (isReducedAlcovePath_iff_isReduced P b hlam ⟨Γ, hΓ.1⟩).mp hΓ
  rw [← length_alcovePathEquivAffineWord P b hlam ⟨Γ, hΓ.1⟩, ← hred.eq,
    AffineCoxeter.affineCoxeterSystem_wordProd, (alcovePathEquivAffineWord P b hlam ⟨Γ, hΓ.1⟩).2,
    AffineCoxeter.length_affineCoxeterSystem]

end CoxeterBijection

end RootPairing.AlcovePath
