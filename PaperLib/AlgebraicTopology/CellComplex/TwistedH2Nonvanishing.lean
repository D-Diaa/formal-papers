module

public import PaperLib.AlgebraicTopology.CellComplex.D2Complex.TwistedH2

import PaperLib.AlgebraicTopology.CellComplex.D2Complex.PresentationBridge
import PaperLib.AlgebraicTopology.Cellular.Twisted
import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
import TauCeti.Topology.CWComplex.Abstract.TwoCellAttachment
import TauCeti.Topology.UnitInterval.OpenSquare

/-!
# Twisted $H_2$-Nonvanishing for Finite $2$-Complexes

This module exports the unconditional twisted $H_2$-nonvanishing theorem
(`PaperLib.hasTwistedH2Nonvanishing_of_finite_twoComplex`) for finite path-connected Hausdorff
$2$-dimensional CW complexes under standard Lean axioms, together with concrete `[Nontrivial]`
positive and sharpness witnesses on presentation $2$-complexes.

## Main declarations

* `PaperLib.twistedH2NonvanishingForFiniteTwoComplexes`:
  unconditional twisted $H_2$-nonvanishing theorem for finite path-connected Hausdorff
  $2$-complexes.
* `PaperLib.exists_nontrivial_finite_twoComplex_hasTwistedH2Nonvanishing`:
  positive `[Nontrivial]` witness on the presentation $2$-complex of $\mathbb{Z}/2\mathbb{Z}$.
* `PaperLib.exists_nontrivial_finite_twoComplex_torsionFree_isZero_twistedH2`:
  sharpness witness on the $1$-complex presentation of $\mathbb{Z}$ (where
  $\pi_1(Z, z_0) \cong \mathbb{Z}$ is torsion-free) showing that removing the finite-order
  torsion hypothesis allows $H_2(Z; \mathbb{C}_\rho) = 0$ for a nontrivial character.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Set TauCeti Topology Topology.RelCWComplex

namespace PaperLib

/-- **Twisted $H_2$-Nonvanishing for Finite $2$-Complexes**:
For every finite path-connected Hausdorff $2$-dimensional CW complex `Z` with basepoint `z₀` and
every complex character `ρ : FundamentalGroup Z z₀ →* ℂˣ` taking a nontrivial value on some
element of finite order in `FundamentalGroup Z z₀`, the second twisted singular homology
$H_2(Z; \mathbb{C}_\rho)$ is nonzero. -/
theorem twistedH2NonvanishingForFiniteTwoComplexes
    (Z : Type) [TopologicalSpace Z] [T2Space Z] [CWComplex (@univ Z)]
    [RelCWComplex.Finite (@univ Z)] [PathConnectedSpace Z] (z₀ : Z)
    (hdimZ : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (@univ Z) n)) :
    PaperLib.HasTwistedH2Nonvanishing Z z₀ :=
  PaperLib.hasTwistedH2Nonvanishing_of_finite_twoComplex Z z₀ hdimZ

section Witnesses

/-- Concrete `[Nontrivial]` positive witness: the presentation $2$-complex of
$\mathbb{Z}/2\mathbb{Z} = \langle x \mid x^2 \rangle$ is a nontrivial finite path-connected
Hausdorff $2$-complex satisfying `PaperLib.HasTwistedH2Nonvanishing`, with an explicit order-$2$
element and sign character witnessing nonzero second twisted homology. -/
theorem exists_nontrivial_finite_twoComplex_hasTwistedH2Nonvanishing :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CWComplex (@univ Z))
      (_ : RelCWComplex.Finite (@univ Z)) (_ : PathConnectedSpace Z) (z₀ : Z),
      Nontrivial Z ∧
      (∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (@univ Z) n)) ∧
      PaperLib.HasTwistedH2Nonvanishing Z z₀ ∧
      ∃ (ρ : FundamentalGroup Z z₀ →* ℂˣ) (g : FundamentalGroup Z z₀),
        IsOfFinOrder g ∧ ρ g ≠ 1 ∧
        ¬ IsZero ((TauCeti.LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
          (PaperLib.characterRep ρ)).twistedHomology 2) := by
  let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}
  have hR : R.Finite := Set.finite_singleton _
  let Z := TauCeti.PresentationComplex R
  let z₀ : Z := TauCeti.PresentationComplex.basepoint R
  have _ : RelCWComplex.Finite (univ : Set Z) := finite_cwComplex_presentationComplex R hR
  have hdimZ : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set Z) n) :=
    fun _ hn ↦ PresentationComplex.isEmpty_cell R hn
  have hntZ : Nontrivial Z := ⟨⟨z₀, TwoCellAttachment.cell _ ⟨_, Set.mem_singleton _⟩
      unitInterval.squareCentre,
    TwoCellAttachment.incl_ne_cell unitInterval.squareCentre_mem_Ioo_prod_Ioo (WedgeSum.base _)⟩⟩
  let χ : PresentedGroup R →* ℂˣ :=
    PresentedGroup.toGroup (f := fun _ : Unit ↦ (-1 : ℂˣ)) (by rintro _ rfl; simp)
  let ρ : FundamentalGroup Z z₀ →* ℂˣ :=
    χ.comp (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).toMonoidHom
  let g : FundamentalGroup Z z₀ :=
    (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).symm (PresentedGroup.of ())
  have hfin : IsOfFinOrder g := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨2, by decide, ?_⟩
    apply (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).injective
    rw [map_pow, MulEquiv.apply_symm_apply, map_one]
    change PresentedGroup.mk R (FreeGroup.of () ^ 2) = 1
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hne : ρ g ≠ 1 := by
    have hval : ρ g = -1 := by
      change χ (PresentationComplex.fundamentalGroupMulEquiv R g) = -1
      rw [MulEquiv.apply_symm_apply]
      exact PresentedGroup.toGroup.of _
    rw [hval]
    intro h
    have h0 := congrArg Units.val h
    norm_num at h0
  have hHas : PaperLib.HasTwistedH2Nonvanishing Z z₀ :=
    PaperLib.hasTwistedH2Nonvanishing_of_finite_twoComplex Z z₀ hdimZ
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, z₀,
    hntZ, hdimZ, hHas, ρ, g, hfin, hne,
    PaperLib.not_isZero_twistedHomology_two_of_finite_twoComplex z₀ hdimZ ρ hfin hne⟩

/-- Concrete `[Nontrivial]` sharpness witness: on the presentation $2$-complex of the free group
$\mathbb{Z} = \langle x \mid \emptyset \rangle$ (which is a nontrivial finite path-connected
Hausdorff $2$-complex with no $2$-cells and torsion-free fundamental group
$\pi_1(Z, z_0) \cong \mathbb{Z}$), there exists a nontrivial character
$\rho : \pi_1(Z, z_0) \to \mathbb{C}^\times$ (`ρ g ≠ 1`) whose second twisted homology vanishes,
showing that the finite-order hypothesis on `g` in `twistedH2NonvanishingForFiniteTwoComplexes`
cannot be dropped. -/
theorem exists_nontrivial_finite_twoComplex_torsionFree_isZero_twistedH2 :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CWComplex (@univ Z))
      (_ : RelCWComplex.Finite (@univ Z)) (_ : PathConnectedSpace Z) (z₀ : Z),
      Nontrivial Z ∧
      (∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (@univ Z) n)) ∧
      (∀ h : FundamentalGroup Z z₀, IsOfFinOrder h → h = 1) ∧
      ∃ (ρ : FundamentalGroup Z z₀ →* ℂˣ) (g : FundamentalGroup Z z₀),
        ρ g ≠ 1 ∧
        IsZero ((TauCeti.LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
          (PaperLib.characterRep ρ)).twistedHomology 2) := by
  let R : Set (FreeGroup Unit) := ∅
  have hR : R.Finite := Set.finite_empty
  let Z := TauCeti.PresentationComplex R
  let z₀ : Z := TauCeti.PresentationComplex.basepoint R
  have _ : RelCWComplex.Finite (univ : Set Z) := finite_cwComplex_presentationComplex R hR
  have hdimZ : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set Z) n) :=
    fun _ hn ↦ PresentationComplex.isEmpty_cell R hn
  let toInt : PresentedGroup R →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ : Unit ↦ Multiplicative.ofAdd (1 : ℤ)) (by rintro _ ⟨⟩)
  let fromInt : Multiplicative ℤ →* PresentedGroup R :=
    { toFun := fun n ↦ (PresentedGroup.of () : PresentedGroup R) ^ Multiplicative.toAdd n
      map_one' := by simp only [toAdd_one, zpow_zero]
      map_mul' := fun a b ↦ by simp only [toAdd_mul, zpow_add] }
  have hcomp : fromInt.comp (toInt.comp (PresentedGroup.mk R)) = PresentedGroup.mk R := by
    apply FreeGroup.ext_hom
    intro u
    cases u
    change fromInt (toInt (PresentedGroup.of ())) = PresentedGroup.of ()
    rw [PresentedGroup.toGroup.of]
    change (PresentedGroup.of () : PresentedGroup R) ^ Multiplicative.toAdd
      (Multiplicative.ofAdd (1 : ℤ)) = PresentedGroup.of ()
    simp only [toAdd_ofAdd, zpow_one]
  have hleftInv : ∀ x : PresentedGroup R, fromInt (toInt x) = x := by
    intro x
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    exact DFunLike.congr_fun hcomp w
  have htf : ∀ h : FundamentalGroup Z z₀, IsOfFinOrder h → h = 1 := by
    intro h hh
    let e := PresentationComplex.fundamentalGroupMulEquiv R
    rw [isOfFinOrder_iff_pow_eq_one] at hh
    obtain ⟨n, hn, hpow⟩ := hh
    have hpow' : (toInt (e h)) ^ n = 1 := by
      rw [← map_pow, ← map_pow, hpow, map_one, map_one]
    have hadd : (n : ℤ) * Multiplicative.toAdd (toInt (e h)) = 0 := by
      have h0 := congrArg Multiplicative.toAdd hpow'
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at h0
      exact h0
    have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
    have htoInt1 : toInt (e h) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      exact (mul_eq_zero.mp hadd).resolve_left hn0
    have he1 : e h = 1 := by
      rw [← hleftInv (e h), htoInt1, map_one]
    exact e.injective (he1.trans (map_one e).symm)
  let χ : PresentedGroup R →* ℂˣ :=
    PresentedGroup.toGroup (f := fun _ : Unit ↦ (-1 : ℂˣ)) (by rintro _ ⟨⟩)
  let ρ : FundamentalGroup Z z₀ →* ℂˣ :=
    χ.comp (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).toMonoidHom
  let g : FundamentalGroup Z z₀ :=
    (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).symm (PresentedGroup.of ())
  have hne : ρ g ≠ 1 := by
    have hval : ρ g = -1 := by
      change χ (PresentationComplex.fundamentalGroupMulEquiv R g) = -1
      rw [MulEquiv.apply_symm_apply]
      exact PresentedGroup.toGroup.of _
    rw [hval]
    intro h
    have h0 := congrArg Units.val h
    norm_num at h0
  have hntZ : Nontrivial Z := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have _ : Subsingleton (FundamentalGroup Z z₀) := inferInstance
    exact hne (by rw [Subsingleton.elim g 1, map_one])
  have _ : IsEmpty (cell (univ : Set Z) 2) := (PresentationComplex.cellTwoEquiv R).isEmpty
  let L := TauCeti.LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
    (PaperLib.characterRep ρ)
  let eU : TopCat.of (univ : Set Z) ≅ TopCat.of Z := TopCat.isoOfHomeo (Homeomorph.Set.univ Z)
  have hzero : IsZero (L.twistedHomology 2) :=
    (isZero_twistedHomology_of_isEmpty_cell (univ : Set Z)
      ((TauCeti.LocalCoefficientSystem.pullback eU.hom.hom).obj L) 2).of_iso
      (@asIso _ _ _ _ (TauCeti.LocalCoefficientSystem.twistedHomologyMap eU.hom L 2)
        ((Homeomorph.Set.univ Z).toHomotopyEquiv.isIso_twistedHomologyMap L 2)).symm
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, z₀,
    hntZ, hdimZ, htf, ρ, g, hne, hzero⟩

end Witnesses

end PaperLib

end
