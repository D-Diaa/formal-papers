module

public import PaperLib.RepresentationTheory.Character.Center
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.RepresentationTheory.Induction.Clifford.LiesOver
public import TauCeti.RepresentationTheory.Symmetric.Standard

import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import Mathlib.Data.Fintype.Shrink
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.Clifford.Surjectivity
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction

/-!
# Schur's Center-Index Bounds, Central-Type Character Equality, and Itô's Degree Theorem

Over an algebraically closed field `k` of characteristic zero, the degrees of the finite-dimensional
irreducible representations of a finite group `G` — and hence all character degrees
`TauCeti.characterDegree k i` in `TauCeti.characterTable k G` — satisfy three progressively sharper
structural constraints governed by scalar-acting and normal abelian subgroups:

1. **Scalar-subgroup divisibility and Schur's center-index bounds**: for every irreducible
   representation `ρ` (or simple `W : FDRep k G`), the degree divides `[G : H]` for every subgroup
   `H ≤ ρ.scalarCenter`, and in particular divides both `[G : ρ.scalarCenter]` and
   `[G : Subgroup.center G]` on every row of `TauCeti.characterTable k G`.
2. **Squared character-degree inequality and central-type vanishing criterion**: Frobenius
   reciprocity along the extracted scalar character `ρ.scalarCenterHom` bounds the squared degree by
   `dim_k(V) ^ 2 ≤ [G : ρ.scalarCenter] ≤ [G : Subgroup.center G]`; over `ℂ`, equality
   `characterDegree ℂ i ^ 2 = [G : Z(ρ_i)]` holds if and only if `irreducibleCharacter ℂ i` vanishes
   identically outside `(irreducibleRepresentation ℂ i).scalarCenter`.
3. **Clifford inertia scalar-center inclusion and Itô's theorem**: for any normal abelian subgroup
   `A ◁ G`, any simple `V : FDRep k A`, and any simple `U : FDRep k (TauCeti.inertia V)` lying over
   `V`, the subgroup `A.subgroupOf (TauCeti.inertia V)` lies inside `U.scalarCenter`. Combining
   Clifford surjectivity with scalar-center index divisibility yields an induction-free proof of
   Itô's theorem (`Module.finrank k W ∣ A.index` and `TauCeti.characterDegree k i ∣ A.index`),
   complemented by dihedral sharpness (`characterDegree k i ∣ 2` on `DihedralGroup n`, strictly
   improving `[D_6 : Z(D_6)] = 6` and `|D_6| = 12` on `DihedralGroup 6`) and symmetric-group
   counterexamples showing that neither normality nor commutativity of `A` can be omitted.

All results are proved constructively from Clifford theory, Frobenius reciprocity, and character
orthogonality under standard Lean axioms.

## Main declarations

* `FDRep.finrank_dvd_index_of_le_scalarCenter`,
  `Representation.finrank_dvd_index_of_le_scalarCenter`,
  `Representation.characterDegree_dvd_index_scalarCenter`,
  `Representation.characterDegree_dvd_index_of_le_scalarCenter`,
  `Representation.characterDegree_dvd_index_center`: divisibility of irreducible dimensions and
  character-table row degrees by indices of subgroups of the scalar-action center and `Z(G)`.
* `FDRep.sq_finrank_le_index_scalarCenter`, `FDRep.sq_finrank_le_index_center`,
  `Representation.sq_finrank_le_index_scalarCenter`, `Representation.sq_finrank_le_index_center`,
  `Representation.sq_characterDegree_le_index_scalarCenter`,
  `Representation.sq_characterDegree_le_index_center`,
  `Representation.sq_characterDegree_eq_index_scalarCenter_iff`: squared degree upper bounds and
  complex vanishing characterization of equality `d_i ^ 2 = [G : Z(ρ_i)]`.
* `FDRep.subgroupOf_le_scalarCenter_of_liesOver_inertia`,
  `FDRep.finrank_dvd_index_of_isMulCommutative`,
  `Representation.finrank_dvd_index_of_isMulCommutative`,
  `Representation.characterDegree_dvd_index_of_isMulCommutative`,
  `Representation.characterDegree_le_index_of_isMulCommutative`: Clifford inertia scalar-center
  containment and Itô's theorem for bundled representations, unbundled representations, and
  character-table degrees.
* `Representation.characterDegree_dihedralGroup_dvd_two`,
  `Representation.dihedralGroup_six_characterDegree_sharpness`,
  `Representation.not_finrank_standardRepresentation_dvd_index_closure_swap`,
  `Representation.not_finrank_standardRepresentation_dvd_index_top`: dihedral degree bound, strict
  improvement over Burnside and Schur bounds on `DihedralGroup 6`, and sharpness of the normality
  and commutativity hypotheses on `Equiv.Perm (Fin 3)`.
-/

public section

open CategoryTheory

universe u v w

/-! ### 1. Scalar-Subgroup and Center-Index Character-Degree Divisibility -/

namespace FDRep

section ScalarSubgroupDvd

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]

/-- Over an algebraically closed field `k` of characteristic zero, the dimension of a simple
representation `W : FDRep k G` of a finite group `G` divides `H.index` for every subgroup
`H ≤ W.scalarCenter`. -/
theorem finrank_dvd_index_of_le_scalarCenter (W : FDRep k G) [Simple W] {H : Subgroup G}
    (hH : H ≤ W.scalarCenter) : Module.finrank k W ∣ H.index :=
  W.finrank_dvd_index_scalarCenter.trans (Subgroup.index_dvd_of_le hH)

end ScalarSubgroupDvd

end FDRep

namespace Representation

section ScalarSubgroupDvd

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  [Group G] [Finite G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Over an algebraically closed field `k` of characteristic zero, the dimension of a
finite-dimensional irreducible representation `ρ : Representation k G V` of a finite group `G`
divides `H.index` for every subgroup `H ≤ ρ.scalarCenter`. -/
theorem finrank_dvd_index_of_le_scalarCenter (ρ : Representation k G V) [ρ.IsIrreducible]
    {H : Subgroup G} (hH : H ≤ ρ.scalarCenter) : Module.finrank k V ∣ H.index :=
  ρ.finrank_dvd_index_scalarCenter.trans (Subgroup.index_dvd_of_le hH)

end ScalarSubgroupDvd

section CharacterDegreeSchur

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]

/-- **Schur's scalar-center index divisibility for character-table rows**: over an algebraically
closed field `k` of characteristic zero, every irreducible character degree
`TauCeti.characterDegree k i` of a finite group `G` divides the index of the scalar-action center
`(TauCeti.irreducibleRepresentation k i).scalarCenter`. -/
theorem characterDegree_dvd_index_scalarCenter (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterDegree k i ∣ (TauCeti.irreducibleRepresentation k i).scalarCenter.index := by
  simpa using (TauCeti.irreducibleRepresentation k i).finrank_dvd_index_scalarCenter

/-- Every irreducible character degree `TauCeti.characterDegree k i` divides `H.index` for any
subgroup `H ≤ (TauCeti.irreducibleRepresentation k i).scalarCenter`. -/
theorem characterDegree_dvd_index_of_le_scalarCenter (i : Fin (Nat.card (ConjClasses G)))
    {H : Subgroup G} (hH : H ≤ (TauCeti.irreducibleRepresentation k i).scalarCenter) :
    TauCeti.characterDegree k i ∣ H.index :=
  (characterDegree_dvd_index_scalarCenter i).trans (Subgroup.index_dvd_of_le hH)

/-- **Schur's center-index theorem for character-table rows**: over an algebraically closed field
`k` of characteristic zero, every irreducible character degree `TauCeti.characterDegree k i` of a
finite group `G` divides `(Subgroup.center G).index`. -/
theorem characterDegree_dvd_index_center (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterDegree k i ∣ (Subgroup.center G).index :=
  characterDegree_dvd_index_of_le_scalarCenter i
    (TauCeti.irreducibleRepresentation k i).center_le_scalarCenter

end CharacterDegreeSchur

end Representation

/-! ### 2. Squared Character-Degree Bounds and Central-Type Vanishing Criterion -/

namespace FDRep

section SquaredDegreeBound

private theorem sq_finrank_le_index_scalarCenter_sameUniv {k G : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] (W : FDRep k G) [Simple W] :
    Module.finrank k W ^ 2 ≤ W.scalarCenter.index := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hW : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  have : Nontrivial W := hW.nontrivial
  let Z := Representation.scalarCenter W.ρ
  let _ : Fintype Z := Fintype.ofFinite Z
  let ω := Representation.scalarCenterHom W.ρ
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq k
    (FDRep.character_mem_irreducibleCharacters W)
  have hchar : (FDRep.of (TauCeti.irreducibleRepresentation k i)).character = W.character := by
    rw [FDRep.character_of, TauCeti.character_irreducibleRepresentation, hi]
  obtain ⟨iso⟩ := FDRep.nonempty_iso_of_character_eq _ W hchar
  let M : FDRep k G := TauCeti.indFDRep (FDRep.ofLinearCharacter ω)
  have hM_dim : Module.finrank k M = W.scalarCenter.index := by
    rw [W.scalarCenter_def, TauCeti.finrank_indFDRep, FDRep.finrank_ofLinearCharacter, mul_one]
  have hres_hom : Module.finrank k (FDRep.ofLinearCharacter ω ⟶ Subgroup.resFDRep Z W) =
      Module.finrank k W := by
    apply Nat.cast_injective (R := k)
    rw [← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
      TauCeti.ClassFunction.characterPairing_apply]
    have hterm : ∀ z : Z,
        (TauCeti.ClassFunction.ofFDRep (Subgroup.resFDRep Z W) : Z → k) z *
          (TauCeti.ClassFunction.ofFDRep (FDRep.ofLinearCharacter ω) : Z → k) z⁻¹ =
        (Module.finrank k W : k) := fun z ↦ by
      rw [TauCeti.ClassFunction.ofFDRep_apply, TauCeti.ClassFunction.ofFDRep_apply]
      change FDRep.character ((Action.res (FGModuleCat k) Z.subtype).obj W) z * _ = _
      rw [FDRep.character_actionRes, Subgroup.coe_subtype, ← FDRep.character_ρ,
        Representation.char_apply_of_mem_scalarCenter W.ρ z, FDRep.char_ofLinearCharacter, map_inv,
        mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  have hhom_W : Module.finrank k (M ⟶ W) = Module.finrank k W := by
    rw [FDRep.finrank_hom_indFDRep, hres_hom]
  have hhom_i : Module.finrank k
      (Representation.IntertwiningMap M.ρ (TauCeti.irreducibleRepresentation k i)) =
      Module.finrank k W := by
    have heq1 : Module.finrank k (M ⟶ FDRep.of (TauCeti.irreducibleRepresentation k i)) =
        Module.finrank k (M ⟶ W) :=
      (LinearEquiv.ofBijective
        { toFun := fun f ↦ f ≫ iso.hom
          map_add' := fun f g ↦ Preadditive.add_comp _ _ _ f g iso.hom
          map_smul' := fun c f ↦ Linear.smul_comp _ _ _ c f iso.hom }
        ⟨fun f g h ↦ (cancel_mono iso.hom).mp h,
          fun f ↦ ⟨f ≫ iso.inv, by simp⟩⟩).finrank_eq
    have heq2 : Module.finrank k (M ⟶ FDRep.of (TauCeti.irreducibleRepresentation k i)) =
        Module.finrank k
          (Representation.IntertwiningMap M.ρ (TauCeti.irreducibleRepresentation k i)) := by
      apply Nat.cast_injective (R := k)
      rw [← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
        ← TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank,
        TauCeti.ClassFunction.ofFDRep_eq_ofCharacter, TauCeti.ClassFunction.ofFDRep_eq_ofCharacter,
        FDRep.of_ρ']
    exact heq2.symm.trans (heq1.trans hhom_W)
  have hdeg_i : TauCeti.characterDegree k i = Module.finrank k W := by
    have h1 := congrFun hi 1
    rw [TauCeti.irreducibleCharacter_one, FDRep.char_one] at h1
    exact_mod_cast h1
  have hsum_char := congrFun (TauCeti.character_eq_sum_nsmul_irreducibleCharacter M) 1
  rw [FDRep.char_one, Finset.sum_apply] at hsum_char
  simp only [Pi.smul_apply, TauCeti.irreducibleCharacter_one, nsmul_eq_mul] at hsum_char
  have hsum_nat : Module.finrank k M =
      ∑ j : Fin (Nat.card (ConjClasses G)),
        Module.finrank k
          (Representation.IntertwiningMap M.ρ (TauCeti.irreducibleRepresentation k j)) *
          TauCeti.characterDegree k j := by
    exact_mod_cast hsum_char
  have hle := Finset.single_le_sum
    (f := fun j ↦ Module.finrank k
      (Representation.IntertwiningMap M.ρ (TauCeti.irreducibleRepresentation k j)) *
      TauCeti.characterDegree k j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [hhom_i, hdeg_i, ← sq, ← hsum_nat, hM_dim] at hle
  exact hle

/-- **Squared degree bound via the scalar-action center** (`FDRep` form): over an algebraically
closed field `k` of characteristic zero, every simple representation `W : FDRep k G` of a finite
group `G` satisfies `Module.finrank k W ^ 2 ≤ W.scalarCenter.index`. -/
theorem sq_finrank_le_index_scalarCenter {k : Type u} {G : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] (W : FDRep k G) [Simple W] :
    Module.finrank k W ^ 2 ≤ W.scalarCenter.index := by
  let eqv : Shrink.{u} G ≃* G := Shrink.mulEquiv
  let W₀ : FDRep k (Shrink.{u} G) := (Action.res (FGModuleCat k) eqv.toMonoidHom).obj W
  have hW₀_irr : Representation.IsIrreducible W₀.ρ := by
    change Representation.IsIrreducible (W.ρ.comp eqv.toMonoidHom)
    rw [MonoidHom.isIrreducible_comp_surjective_iff eqv.toMonoidHom eqv.surjective]
    exact FDRep.isIrreducible_of_simple W
  let _ : Simple W₀ := FDRep.simple_of_isIrreducible W₀
  have hsc : W₀.scalarCenter = W.scalarCenter.comap eqv.toMonoidHom := by
    ext x
    rw [FDRep.mem_scalarCenter_iff, Subgroup.mem_comap, FDRep.mem_scalarCenter_iff]
    rfl
  have hidx : W₀.scalarCenter.index = W.scalarCenter.index := by
    rw [hsc]
    exact Subgroup.index_comap_of_surjective W.scalarCenter eqv.surjective
  have hdim : Module.finrank k W₀ = Module.finrank k W := rfl
  rw [← hdim, ← hidx]
  exact sq_finrank_le_index_scalarCenter_sameUniv W₀

/-- **Squared degree bound via the group center** (`FDRep` form): over an algebraically closed field
`k` of characteristic zero, every simple representation `W : FDRep k G` of a finite group `G`
satisfies `Module.finrank k W ^ 2 ≤ (Subgroup.center G).index`. -/
theorem sq_finrank_le_index_center {k : Type u} {G : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] (W : FDRep k G) [Simple W] :
    Module.finrank k W ^ 2 ≤ (Subgroup.center G).index := by
  have hW : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  have hle : Subgroup.center G ≤ W.scalarCenter := by
    rw [W.scalarCenter_def]
    exact Representation.center_le_scalarCenter W.ρ
  exact W.sq_finrank_le_index_scalarCenter.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le hle))

end SquaredDegreeBound

end FDRep

namespace Representation

section SquaredDegreeBound

private lemma simple_ofShrink_aux {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [hρ : ρ.IsIrreducible] :
    Simple (FDRep.ofShrink ρ) := by
  have hirr : IsIrreducible (FDRep.ofShrink ρ).ρ :=
    isIrreducible_of_linearEquiv (FDRep.ofShrinkEquiv ρ).symm.toLinearEquiv
      (fun g v ↦ IntertwiningMap.isIntertwining _ _
        (FDRep.ofShrinkEquiv ρ).symm.toIntertwiningMap g v) hρ
  exact FDRep.simple_of_isIrreducible (FDRep.ofShrink ρ)

/-- **Squared degree bound via the scalar-action center** (`Representation` form): over an
algebraically closed field `k` of characteristic zero, every finite-dimensional irreducible
representation `ρ : Representation k G V` of a finite group `G` satisfies
`Module.finrank k V ^ 2 ≤ ρ.scalarCenter.index`. -/
theorem sq_finrank_le_index_scalarCenter {k : Type u} {G : Type v} {V : Type w} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k V ^ 2 ≤ ρ.scalarCenter.index := by
  let _ : Simple (FDRep.ofShrink ρ) := simple_ofShrink_aux ρ
  have hsc : (FDRep.ofShrink ρ).scalarCenter = ρ.scalarCenter := by
    rw [FDRep.scalarCenter_def]
    exact scalarCenter_eq_of_equiv (FDRep.ofShrinkEquiv ρ)
  rw [← FDRep.finrank_ofShrink ρ, ← hsc]
  exact (FDRep.ofShrink ρ).sq_finrank_le_index_scalarCenter

/-- **Squared degree bound via the group center** (`Representation` form): over an algebraically
closed field `k` of characteristic zero, every finite-dimensional irreducible representation
`ρ : Representation k G V` of a finite group `G` satisfies
`Module.finrank k V ^ 2 ≤ (Subgroup.center G).index`. -/
theorem sq_finrank_le_index_center {k : Type u} {G : Type v} {V : Type w} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k V ^ 2 ≤ (Subgroup.center G).index := by
  let _ : Simple (FDRep.ofShrink ρ) := simple_ofShrink_aux ρ
  rw [← FDRep.finrank_ofShrink ρ]
  exact (FDRep.ofShrink ρ).sq_finrank_le_index_center

/-- **Squared character-degree bound via the scalar-action center**: over an algebraically closed
field `k` of characteristic zero, every row `i` of `TauCeti.characterTable k G` satisfies
`TauCeti.characterDegree k i ^ 2 ≤ (TauCeti.irreducibleRepresentation k i).scalarCenter.index`. -/
theorem sq_characterDegree_le_index_scalarCenter {k : Type u} {G : Type v} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterDegree k i ^ 2 ≤
      (TauCeti.irreducibleRepresentation k i).scalarCenter.index := by
  simpa using (TauCeti.irreducibleRepresentation k i).sq_finrank_le_index_scalarCenter

/-- **Squared character-degree bound via the group center**: over an algebraically closed field `k`
of characteristic zero, every row `i` of `TauCeti.characterTable k G` satisfies
`TauCeti.characterDegree k i ^ 2 ≤ (Subgroup.center G).index`. -/
theorem sq_characterDegree_le_index_center {k : Type u} {G : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterDegree k i ^ 2 ≤ (Subgroup.center G).index := by
  simpa using (TauCeti.irreducibleRepresentation k i).sq_finrank_le_index_center

/-- **Central-type character equality criterion**: for a finite group `G` over `ℂ`, an irreducible
character `TauCeti.irreducibleCharacter ℂ i` attains the upper bound
`TauCeti.characterDegree ℂ i ^ 2 = (TauCeti.irreducibleRepresentation ℂ i).scalarCenter.index` if
and only if `TauCeti.irreducibleCharacter ℂ i g = 0` for every element `g` outside
`(TauCeti.irreducibleRepresentation ℂ i).scalarCenter`. -/
theorem sq_characterDegree_eq_index_scalarCenter_iff {G : Type v} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterDegree ℂ i ^ 2 =
        (TauCeti.irreducibleRepresentation ℂ i).scalarCenter.index ↔
      ∀ g : G, g ∉ (TauCeti.irreducibleRepresentation ℂ i).scalarCenter →
        TauCeti.irreducibleCharacter ℂ i g = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  set Z := (TauCeti.irreducibleRepresentation ℂ i).scalarCenter
  set d := TauCeti.characterDegree ℂ i
  have horth := TauCeti.card_inv_mul_sum_characterTable_mul_conj (G := G) i i
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at horth
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsum_C : ∑ g : G,
      TauCeti.characterTable ℂ G i (ConjClasses.mk g) *
        (starRingEnd ℂ) (TauCeti.characterTable ℂ G i (ConjClasses.mk g)) =
      (Nat.card G : ℂ) := by
    calc ∑ g : G, _
        = (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g : G, _) := by
          rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
      _ = (Nat.card G : ℂ) := by rw [horth, mul_one]
  have hterm : ∀ g : G,
      TauCeti.characterTable ℂ G i (ConjClasses.mk g) *
        (starRingEnd ℂ) (TauCeti.characterTable ℂ G i (ConjClasses.mk g)) =
      (‖TauCeti.irreducibleCharacter ℂ i g‖ : ℂ) ^ 2 := fun g ↦ by
    rw [TauCeti.characterTable_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hsum_R : ∑ g : G, ‖TauCeti.irreducibleCharacter ℂ i g‖ ^ 2 = (Nat.card G : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    rw [← Finset.sum_congr rfl fun g _ ↦ hterm g, hsum_C]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Z)
    (fun g ↦ ‖TauCeti.irreducibleCharacter ℂ i g‖ ^ 2)
  have hZ_term : ∀ g ∈ Finset.univ.filter (· ∈ Z),
      ‖TauCeti.irreducibleCharacter ℂ i g‖ ^ 2 = (d : ℝ) ^ 2 := by
    intro g hg
    have hgZ : g ∈ Z := (Finset.mem_filter.mp hg).2
    have hnorm := ((TauCeti.irreducibleRepresentation ℂ i).mem_scalarCenter_iff_norm_char_eq_finrank
      (isOfFinOrder_of_finite g)).mp hgZ
    rw [TauCeti.character_irreducibleRepresentation, Module.finrank_fin_fun] at hnorm
    rw [hnorm]
  have hZ_card : (Finset.univ.filter (· ∈ Z)).card = Nat.card Z := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter (· ∈ Z))
      fun g ↦ Finset.mem_filter_univ g]
  have hZ_sum : ∑ g ∈ Finset.univ.filter (· ∈ Z),
      ‖TauCeti.irreducibleCharacter ℂ i g‖ ^ 2 = (Nat.card Z : ℝ) * (d : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl hZ_term, Finset.sum_const, hZ_card, nsmul_eq_mul]
  have hG_card : (Nat.card G : ℝ) = (Nat.card Z : ℝ) * (Z.index : ℝ) := by
    exact_mod_cast Z.card_mul_index.symm
  rw [hZ_sum, hsum_R, hG_card] at hsplit
  have hZ_pos : (0 : ℝ) < (Nat.card Z : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hrem : ∑ g ∈ Finset.univ.filter (fun g ↦ g ∉ Z),
      ‖TauCeti.irreducibleCharacter ℂ i g‖ ^ 2 =
      (Nat.card Z : ℝ) * ((Z.index : ℝ) - (d : ℝ) ^ 2) := by linarith
  refine ⟨fun heq g hg ↦ ?_, fun hall ↦ ?_⟩
  · have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ Z),
        ‖TauCeti.irreducibleCharacter ℂ i x‖ ^ 2 = 0 := by
      have heq_R : (d : ℝ) ^ 2 = (Z.index : ℝ) := by exact_mod_cast heq
      rw [hrem, heq_R, sub_self, mul_zero]
    have hg_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg _).mp hzero g
      ((Finset.mem_filter_univ g).mpr hg)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hg_zero)
  · have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ Z),
        ‖TauCeti.irreducibleCharacter ℂ i x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [hall x (Finset.mem_filter.mp hx).2, norm_zero, sq, zero_mul]
    rw [hzero] at hrem
    have hsub : (Z.index : ℝ) - (d : ℝ) ^ 2 = 0 :=
      (mul_eq_zero.mp hrem.symm).resolve_left hZ_pos.ne'
    have heq_R : (d : ℝ) ^ 2 = (Z.index : ℝ) := by linarith
    exact_mod_cast heq_R

end SquaredDegreeBound

end Representation

/-! ### 3. Clifford Inertia Scalar-Center Inclusion and Itô's Theorem -/

namespace FDRep

section ItoTheorem

/-- **Clifford inertia scalar-center inclusion**: let `A` be a normal abelian subgroup of a group
`G`, let `V : FDRep k A` be simple over an algebraically closed field `k`, and let
`U : FDRep k (TauCeti.inertia V)` be a simple representation of the inertia group lying over `V`.
Then the pullback `A.subgroupOf (TauCeti.inertia V)` is contained in `U.scalarCenter`. -/
theorem subgroupOf_le_scalarCenter_of_liesOver_inertia {k G : Type u} [Field k] [IsAlgClosed k]
    [Group G] {A : Subgroup G} [A.Normal] [IsMulCommutative A] (V : FDRep k A) [Simple V]
    (U : FDRep k (TauCeti.inertia V)) [Simple U]
    (hU : U.LiesOver (Subgroup.inclusion (TauCeti.le_inertia V)) V) :
    A.subgroupOf (TauCeti.inertia V) ≤ U.scalarCenter := by
  intro t ht
  have hV_irr : Representation.IsIrreducible V.ρ := FDRep.isIrreducible_of_simple V
  have : Nontrivial V := hV_irr.nontrivial
  let a : A := ⟨t.1, Subgroup.mem_subgroupOf.mp ht⟩
  have ha_cent : a ∈ Subgroup.center A :=
    Subgroup.mem_center_iff.mpr fun b ↦ mul_comm' b a
  have ha_sc : a ∈ Representation.scalarCenter V.ρ :=
    Representation.center_le_scalarCenter V.ρ ha_cent
  let u : kˣ := Representation.scalarCenterHom V.ρ ⟨a, ha_sc⟩
  have hV_act : V.ρ a = (u : k) • (1 : Module.End k V) :=
    Representation.apply_coe_eq_scalarCenterHom_smul V.ρ ⟨a, ha_sc⟩
  have ht_eq : Subgroup.inclusion (TauCeti.le_inertia V) a = t := Subtype.ext rfl
  let l : U →ₗ[k] U := U.ρ t - (u : k) • (1 : Module.End k U)
  have hl : l = 0 := by
    refine V.linearMap_eq_zero_of_comp_intertwiningMap_eq_zero U hU l fun g ↦ ?_
    ext v
    dsimp only [l]
    rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, _root_.one_apply_eq_self,
      LinearMap.zero_apply]
    have hg := (Representation.IntertwiningMap.isIntertwining _ _ g a v).symm
    change U.ρ (Subgroup.inclusion (TauCeti.le_inertia V) a) (g v) = g (V.ρ a v) at hg
    rw [ht_eq, hV_act, LinearMap.smul_apply, _root_.one_apply_eq_self, map_smul] at hg
    exact sub_eq_zero.mpr hg
  exact FDRep.mem_scalarCenter_iff.mpr ⟨u, sub_eq_zero.mp hl⟩

private theorem finrank_dvd_index_of_isMulCommutative_sameUniv {k G : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (W : FDRep k G) [Simple W] :
    Module.finrank k W ∣ A.index := by
  have hW : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  have : Nontrivial W := hW.nontrivial
  obtain ⟨σ, hσ⟩ := Representation.exists_isAtom (W.ρ.comp A.subtype)
  let V : FDRep k A := FDRep.of σ.toRepresentation
  have hV_irr : Representation.IsIrreducible V.ρ :=
    Representation.isIrreducible_toRepresentation_of_isAtom hσ
  let _ : Simple V := FDRep.simple_of_isIrreducible V
  obtain ⟨U, hU_simple, hU_lies, ⟨iso⟩⟩ :=
    FDRep.exists_simple_liesOver_inertia_nonempty_iso_indFDRep V W
      (W.liesOver_of_ne_bot A.subtype hσ.1)
  have hdvd_U : Module.finrank k U ∣ (A.subgroupOf (TauCeti.inertia V)).index :=
    U.finrank_dvd_index_of_le_scalarCenter
      (subgroupOf_le_scalarCenter_of_liesOver_inertia V U hU_lies)
  have hdim_W : Module.finrank k W = (TauCeti.inertia V).index * Module.finrank k U := by
    rw [← (FDRep.isoToLinearEquiv iso).finrank_eq, TauCeti.finrank_indFDRep]
  have hidx_A : (TauCeti.inertia V).index * (A.subgroupOf (TauCeti.inertia V)).index = A.index := by
    rw [mul_comm]
    exact Subgroup.relIndex_mul_index (TauCeti.le_inertia V)
  rw [hdim_W, ← hidx_A]
  exact mul_dvd_mul_left (TauCeti.inertia V).index hdvd_U

/-- **Itô's Theorem** (`FDRep` form): over an algebraically closed field `k` of characteristic
zero, for every normal abelian subgroup `A` of a finite group `G` and every simple representation
`W : FDRep k G`, the degree `Module.finrank k W` divides `A.index`. -/
theorem finrank_dvd_index_of_isMulCommutative {k : Type u} {G : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (W : FDRep k G) [Simple W] :
    Module.finrank k W ∣ A.index := by
  let eqv : Shrink.{u} G ≃* G := Shrink.mulEquiv
  let W₀ : FDRep k (Shrink.{u} G) := (Action.res (FGModuleCat k) eqv.toMonoidHom).obj W
  have hW₀_irr : Representation.IsIrreducible W₀.ρ := by
    change Representation.IsIrreducible (W.ρ.comp eqv.toMonoidHom)
    rw [MonoidHom.isIrreducible_comp_surjective_iff eqv.toMonoidHom eqv.surjective]
    exact FDRep.isIrreducible_of_simple W
  let _ : Simple W₀ := FDRep.simple_of_isIrreducible W₀
  let A₀ : Subgroup (Shrink.{u} G) := A.comap eqv.toMonoidHom
  have hA₀_norm : A₀.Normal := Subgroup.Normal.comap ‹A.Normal› eqv.toMonoidHom
  have hA₀_comm : IsMulCommutative A₀ :=
    IsMulCommutative.of_setLike_mul_comm fun x hx y hy ↦
      eqv.injective (by
        rw [map_mul, map_mul]
        exact setLike_mul_comm (Subgroup.mem_comap.mp hx) (Subgroup.mem_comap.mp hy))
  have hdvd₀ : Module.finrank k W₀ ∣ A₀.index :=
    finrank_dvd_index_of_isMulCommutative_sameUniv A₀ W₀
  have hidx : A₀.index = A.index := Subgroup.index_comap_of_surjective A eqv.surjective
  have hdim : Module.finrank k W₀ = Module.finrank k W := rfl
  rwa [hdim, hidx] at hdvd₀

end ItoTheorem

end FDRep

namespace Representation

section ItoTheorem

/-- **Itô's Theorem** (`Representation` form): over an algebraically closed field `k` of
characteristic zero, for every normal abelian subgroup `A` of a finite group `G` and every
finite-dimensional irreducible representation `ρ : Representation k G V`, the degree
`Module.finrank k V` divides `A.index`. -/
theorem finrank_dvd_index_of_isMulCommutative {k : Type u} {G : Type v} {V : Type w} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k V ∣ A.index := by
  let _ : Simple (FDRep.ofShrink ρ) := simple_ofShrink_aux ρ
  rw [← FDRep.finrank_ofShrink ρ]
  exact FDRep.finrank_dvd_index_of_isMulCommutative A (FDRep.ofShrink ρ)

/-- **Itô's Theorem for character-table degrees**: over an algebraically closed field `k` of
characteristic zero, for every normal abelian subgroup `A` of a finite group `G` and every row `i`
of `TauCeti.characterTable k G`, `TauCeti.characterDegree k i ∣ A.index`. -/
theorem characterDegree_dvd_index_of_isMulCommutative {k : Type u} {G : Type v} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterDegree k i ∣ A.index := by
  simpa using finrank_dvd_index_of_isMulCommutative A (TauCeti.irreducibleRepresentation k i)

/-- Every irreducible character degree `TauCeti.characterDegree k i` of a finite group `G` over an
algebraically closed field `k` of characteristic zero is bounded above by `A.index` for every
normal abelian subgroup `A` of `G`. -/
theorem characterDegree_le_index_of_isMulCommutative {k : Type u} {G : Type v} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterDegree k i ≤ A.index :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (characterDegree_dvd_index_of_isMulCommutative A i)

end ItoTheorem

/-! ### 4. Dihedral Degree Bounds and Hypothesis-Sharpness Witnesses -/

section SharpnessWitnesses

/-- Every irreducible character degree of a finite dihedral group `DihedralGroup n` (`[NeZero n]`)
over an algebraically closed field `k` of characteristic zero divides `2`, by Itô's theorem applied
to the cyclic normal rotation subgroup `TauCeti.dihedralRotations n` of index `2`. -/
theorem characterDegree_dihedralGroup_dvd_two {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℕ) [NeZero n] (i : Fin (Nat.card (ConjClasses (DihedralGroup n)))) :
    TauCeti.characterDegree k i ∣ 2 := by
  rw [← TauCeti.index_dihedralRotations n]
  exact characterDegree_dvd_index_of_isMulCommutative (TauCeti.dihedralRotations n) i

/-- **Strict sharpness of Itô's bound over Burnside's and Schur's bounds on `DihedralGroup 6`**:
`DihedralGroup 6` has order `12` and center index `6`, yet every complex irreducible character
degree divides `2` (`= [D_6 : dihedralRotations 6]`) and at least one row attains degree `2`. -/
theorem dihedralGroup_six_characterDegree_sharpness :
    Nat.card (DihedralGroup 6) = 12 ∧
      (Subgroup.center (DihedralGroup 6)).index = 6 ∧
      (∀ i : Fin (Nat.card (ConjClasses (DihedralGroup 6))),
        TauCeti.characterDegree ℂ i ∣ 2) ∧
      (∃ i : Fin (Nat.card (ConjClasses (DihedralGroup 6))),
        TauCeti.characterDegree ℂ i = 2) := by
  have hcard : Nat.card (DihedralGroup 6) = 12 := DihedralGroup.nat_card
  have hcent_card : Nat.card (Subgroup.center (DihedralGroup 6)) = 2 := by
    rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide),
      Nat.card_zpowers, DihedralGroup.orderOf_r, ZMod.val_natCast]
    norm_num
  have hcent_idx : (Subgroup.center (DihedralGroup 6)).index = 6 := by
    have hmul := (Subgroup.center (DihedralGroup 6)).index_mul_card
    rw [hcent_card, hcard] at hmul
    omega
  have hdvd : ∀ i : Fin (Nat.card (ConjClasses (DihedralGroup 6))),
      TauCeti.characterDegree ℂ i ∣ 2 :=
    characterDegree_dihedralGroup_dvd_two 6
  refine ⟨hcard, hcent_idx, hdvd, ?_⟩
  have hnot_comm : ¬ IsMulCommutative (DihedralGroup 6) :=
    DihedralGroup.not_commutative (by omega) (by omega)
  have hex : ∃ i : Fin (Nat.card (ConjClasses (DihedralGroup 6))),
      TauCeti.characterDegree ℂ i ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hnot_comm ((TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one (k := ℂ)).mpr hall)
  obtain ⟨i, hi_ne⟩ := hex
  exact ⟨i, (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ (hdvd i)).resolve_left hi_ne⟩

/-- **Sharpness of the normality hypothesis in Itô's theorem**: in `Equiv.Perm (Fin 3)`, the
cyclic subgroup generated by `Equiv.swap 0 1` is abelian of index `3`, yet is not normal and its
index is not divisible by the dimension `2` of the irreducible complex standard representation
`TauCeti.standardRepresentation ℂ (Fin 3)`. -/
theorem not_finrank_standardRepresentation_dvd_index_closure_swap :
    let H : Subgroup (Equiv.Perm (Fin 3)) :=
      Subgroup.closure ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))
    IsMulCommutative H ∧
      ¬ H.Normal ∧
      H.index = 3 ∧
      (TauCeti.standardRepresentation ℂ (Fin 3)).IsIrreducible ∧
      ¬ (Module.finrank ℂ
          (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule ∣
        H.index) := by
  set H : Subgroup (Equiv.Perm (Fin 3)) :=
    Subgroup.closure ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))
  have hH_zpow : H = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
    (Subgroup.zpowers_eq_closure (Equiv.swap (0 : Fin 3) 1)).symm
  have hcomm : IsMulCommutative H := by
    rw [hH_zpow]
    infer_instance
  have hle_stab : H ≤ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
    rw [Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
      MulAction.mem_stabilizer_iff]
    decide
  have hnot_norm : ¬ H.Normal := by
    intro hN
    have hconj := hN.conj_mem (Equiv.swap (0 : Fin 3) 1)
      (Subgroup.subset_closure rfl) (Equiv.swap (1 : Fin 3) 2)
    have hfix : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        (Equiv.swap (1 : Fin 3) 2)⁻¹) (2 : Fin 3) = 2 :=
      MulAction.mem_stabilizer_iff.mp (hle_stab hconj)
    revert hfix
    decide
  have hswap : (Equiv.swap (0 : Fin 3) 1).IsSwap := ⟨0, 1, by decide, rfl⟩
  have hcard_H : Nat.card H = 2 := by
    rw [hH_zpow, Nat.card_zpowers, hswap.orderOf]
  have hcard_G : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hidx : H.index = 3 := by
    have hmul := H.index_mul_card
    rw [hcard_H, hcard_G] at hmul
    omega
  have hirr : (TauCeti.standardRepresentation ℂ (Fin 3)).IsIrreducible :=
    TauCeti.isIrreducible_standardRepresentation_fin_three (by norm_num)
  have hdim : Module.finrank ℂ
      (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule = 2 := by
    rw [TauCeti.finrank_augmentationSubrepresentation, Fintype.card_fin]
  refine ⟨hcomm, hnot_norm, hidx, hirr, ?_⟩
  rw [hdim, hidx]
  decide

/-- **Sharpness of the commutativity hypothesis in Itô's theorem**: in `Equiv.Perm (Fin 3)`, the
improper subgroup `⊤` is normal of index `1`, yet is non-abelian and its index is not divisible by
the dimension `2` of `TauCeti.standardRepresentation ℂ (Fin 3)`. -/
theorem not_finrank_standardRepresentation_dvd_index_top :
    let N : Subgroup (Equiv.Perm (Fin 3)) := ⊤
    N.Normal ∧
      ¬ IsMulCommutative N ∧
      N.index = 1 ∧
      (TauCeti.standardRepresentation ℂ (Fin 3)).IsIrreducible ∧
      ¬ (Module.finrank ℂ
          (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule ∣
        N.index) := by
  have hnot_comm : ¬ IsMulCommutative (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
    intro hcomm
    have heq := mul_comm'
      (⟨Equiv.swap (0 : Fin 3) 1, Subgroup.mem_top _⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 3))))
      ⟨Equiv.swap (1 : Fin 3) 2, Subgroup.mem_top _⟩
    have hval := congrArg Subtype.val heq
    revert hval
    decide
  have hidx : (⊤ : Subgroup (Equiv.Perm (Fin 3))).index = 1 := Subgroup.index_top
  have hirr : (TauCeti.standardRepresentation ℂ (Fin 3)).IsIrreducible :=
    TauCeti.isIrreducible_standardRepresentation_fin_three (by norm_num)
  have hdim : Module.finrank ℂ
      (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule = 2 := by
    rw [TauCeti.finrank_augmentationSubrepresentation, Fintype.card_fin]
  refine ⟨inferInstance, hnot_comm, hidx, hirr, ?_⟩
  rw [hdim, hidx]
  decide

end SharpnessWitnesses

end Representation

end
