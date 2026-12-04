/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerCharacter
public import PaperLib.RepresentationTheory.BrauerBlock.SchurSplit
public import PaperLib.RepresentationTheory.Rep.ScottFixedSubspace
public import PaperLib.RepresentationTheory.Unipotent.Basic
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Invariants

import Mathlib.RingTheory.WittVector.Complete
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Unipotent.PowerOrder

/-!
# Cyclic Brauer Fixed-Point Averages, Witt Modular Realization, and Finite-Field Descent

This module connects cyclic Brauer character sums to modular fixed-point dimensions, builds
complete discrete valuation ring $r$-modular systems from Witt vectors over perfect fields,
descends representations over $\overline{\mathbb{F}}_r$ to finite fields preserving all
fixed-point dimensions, and records characteristic-$r$ unipotence of $r$-groups and elementary
abelian vector groups, all proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.RepresentationTheory.BrauerBlock.isPRegularElem_of_mem_zpowers`,
  `PaperLib.RepresentationTheory.BrauerBlock.invariants_comp_zpowers_eq_fixedSubspace`,
  `PaperLib.RepresentationTheory.BrauerBlock.finrank_invariants_baseChange_eq`:
  cyclic $p$-regularity closure, identification of cyclic subgroup invariants with single-element
  fixed subspaces, and non-flat base-change invariance of `Module.finrank` for coprime finite
  groups.
- `PaperLib.RepresentationTheory.BrauerBlock.finrankInvariantsK0_decompositionMapK0`,
  `PaperLib.RepresentationTheory.BrauerBlock.sum_brauerCharacter_zpowers_eq`,
  `PaperLib.RepresentationTheory.BrauerBlock.sum_brauerCharacter_zpowers_ne_zero_iff`,
  `PaperLib.RepresentationTheory.BrauerBlock.sum_brauerCharacter_asModuleFG_zpowers_eq`,
  `PaperLib.RepresentationTheory.BrauerBlock.sum_brauerCharacter_asModuleFG_zpowers_ne_zero_iff`:
  preservation of invariant dimensions under the decomposition map at coprime order and the cyclic
  Brauer fixed-point sum formula $\sum_{x \in \langle g \rangle} \varphi_M(x) =
  |\langle g \rangle| \cdot \dim_F(M^g)$ with its nonvanishing criterion.
- `PaperLib.RepresentationTheory.BrauerBlock.wittVector_charZero`,
  `PaperLib.RepresentationTheory.BrauerBlock.wittVector_charZero_fractionRing`,
  `PaperLib.RepresentationTheory.BrauerBlock.wittVector_charZero_algebraicClosure_fractionRing`,
  `PaperLib.RepresentationTheory.BrauerBlock.wittVector_isSchurSplit_algClosure_monoidAlgebra`,
  `PaperLib.RepresentationTheory.BrauerBlock.wittVector_maximalIdeal_eq_span_p`,
  `PaperLib.RepresentationTheory.BrauerBlock.wittVector_isAdicComplete_maximalIdeal_of_perfectRing`,
  `PaperLib.RepresentationTheory.BrauerBlock.wittVector_ker_constantCoeff_eq_maximalIdeal`:
  characteristic-zero, Schur-splitting, and $\mathfrak{m}$-adically complete DVR properties for
  $W(F)$ over a characteristic-$r$ (perfect) field $F$.
- `PaperLib.RepresentationTheory.BrauerBlock.exists_finiteField_representation_fixedPoint_iff`:
  descent of finite-dimensional $\overline{\mathbb{F}}_r$-representations to finite subfields
  preserving all fixed-point dimensions.
- `PaperLib.RepresentationTheory.BrauerBlock.isUnipotent_of_isPGroup_of_charP`,
  `PaperLib.RepresentationTheory.BrauerBlock.multiplicative_pow_eq_one_of_charP`,
  `PaperLib.RepresentationTheory.BrauerBlock.isPGroup_multiplicative_of_charP`:
  unipotence of characteristic-$r$ representations of $r$-groups and exponent-$r$ $r$-group
  structure on multiplicative additive modules over characteristic-$r$ semirings.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Graduate Texts in Mathematics 42,
  Springer-Verlag, Part III, §§14.1, 16.1, 18.1–18.2.
* J. L. Alperin, *Local Representation Theory* (1986), Cambridge Studies in Advanced Mathematics
  11, Cambridge University Press.
* [J.-P. Serre, *Corps locaux*][serre1968] (1968), 2nd ed., Publications de l'Université de
  Nancago VIII, Hermann, Paris, Ch. II, §6, MR354618.
* [M. Hazewinkel, *Witt vectors. Part 1*][Haze09] (2009), Handbook of Algebra 6, Elsevier,
  319–472, doi:10.1016/s1570-7954(08)00207-6, ISBN 9780444532572.
* [J. Commelin and R. Y. Lewis, *Formalizing the Ring of Witt Vectors*][CL21] (2021), CPP 2021,
  ACM, doi:10.1145/3437992.3439919, ISBN 9781450382991.

## Tags

Brauer character, fixed-point formula, Witt vectors, modular system, finite-field descent, p-group
-/

public section

namespace PaperLib.RepresentationTheory.BrauerBlock

open CategoryTheory _root_.MonoidAlgebra
open TauCeti
open scoped MonoidAlgebra TensorProduct

universe u

private lemma nontrivial_fixedSubspace_iff {F G V : Type*} [Ring F] [Monoid G] [AddCommGroup V]
    [Module F V] (ρ : Representation F G V) (g : G) :
    Nontrivial (ρ.fixedSubspace g) ↔ ∃ v : V, v ≠ 0 ∧ ρ g v = v :=
  ⟨fun _ ↦ let ⟨w, hw⟩ := exists_ne (0 : ρ.fixedSubspace g)
      ⟨w.1, fun h ↦ hw (Subtype.ext h), (ρ.mem_fixedSubspace_iff g w.1).mp w.2⟩,
   fun ⟨v, hv0, hvg⟩ ↦ ⟨⟨⟨v, (ρ.mem_fixedSubspace_iff g v).mpr hvg⟩, 0,
      fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩⟩

/-! ### 1. Cyclic Brauer Fixed-Point Formula -/

/-- Every element of the cyclic subgroup generated by a $p$-regular element is $p$-regular. -/
theorem isPRegularElem_of_mem_zpowers {p : ℕ} {G : Type*} [Group G] {g x : G}
    (hg : IsPRegularElem p g) (hx : x ∈ Subgroup.zpowers g) : IsPRegularElem p x := by
  obtain ⟨n, rfl⟩ := hx
  exact hg.zpow n

/-- Restricting a representation to the cyclic subgroup $\langle g \rangle$ has invariant
subspace equal to the single-element fixed subspace `Representation.fixedSubspace`. -/
theorem invariants_comp_zpowers_eq_fixedSubspace {R G V : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (g : G) :
    Representation.invariants (ρ.comp (Subgroup.zpowers g).subtype) = ρ.fixedSubspace g := by
  ext v
  have hgen : ∀ x : Subgroup.zpowers g, x ∈ Subgroup.zpowers (⟨g, Subgroup.mem_zpowers g⟩ :
      Subgroup.zpowers g) := fun ⟨_, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩
  rw [Representation.mem_invariants_iff_of_forall_mem_zpowers _ ⟨g, Subgroup.mem_zpowers g⟩ hgen,
    Representation.mem_fixedSubspace_iff]
  rfl

/-- When $|H|$ is invertible in a commutative ring $R$ and the invariant submodule $V^H$ is free
over $R$, base change to any field $R$-algebra $S$ preserves `Module.finrank` of $H$-invariants
(requiring `[Module.Finite R ρ.invariants]` when interpreting `Module.finrank` as finite rank). -/
theorem finrank_invariants_baseChange_eq {R S H V : Type*} [CommRing R] [StrongRankCondition R]
    [Field S] [Algebra R S] [Group H] [Fintype H] [Invertible (Fintype.card H : R)]
    [AddCommGroup V] [Module R V] (ρ : Representation R H V)
    [Module.Free R ρ.invariants] :
    Module.finrank S (ρ.baseChange S).invariants = Module.finrank R ρ.invariants := by
  -- Step 1: Exhibit `ρ.invariants` as a split direct summand of `V` via `averageMap`.
  let _ : Invertible (Fintype.card H : S) := by
    simpa only [map_natCast] using (Invertible.map (algebraMap R S) (Fintype.card H : R))
  let ι : ρ.invariants →ₗ[R] V := ρ.invariants.subtype
  let π : V →ₗ[R] ρ.invariants := ρ.averageMap.codRestrict ρ.invariants ρ.averageMap_invariant
  have hπι : π ∘ₗ ι = LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext (ρ.averageMap_id x.1 x.2)
  have hιπ : ι ∘ₗ π = ρ.averageMap := LinearMap.ext fun _ ↦ rfl
  -- Step 2: Base-change the splitting to `S` using commutation of `averageMap` with `baseChange`.
  have hcomp₁ : (π.baseChange S) ∘ₗ (ι.baseChange S) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hπι, LinearMap.baseChange_id]
  have hcomp₂ : (ι.baseChange S) ∘ₗ (π.baseChange S) = (ρ.baseChange S).averageMap := by
    rw [← LinearMap.baseChange_comp, hιπ, (Representation.averageMap_baseChange (A := S) ρ).symm]
  have hinj : Function.Injective (ι.baseChange S) :=
    Function.LeftInverse.injective (g := π.baseChange S) fun z ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hcomp₁ z
  have hrange : LinearMap.range (ι.baseChange S) = (ρ.baseChange S).invariants := by
    rw [← (ρ.baseChange S).isProj_averageMap.range, ← hcomp₂]
    refine le_antisymm ?_ (LinearMap.range_comp_le_range _ _)
    rintro y ⟨x, rfl⟩
    refine ⟨(ι.baseChange S) x, ?_⟩
    change (ι.baseChange S) ((π.baseChange S) ((ι.baseChange S) x)) = (ι.baseChange S) x
    rw [show (π.baseChange S) ((ι.baseChange S) x) = x by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hcomp₁ x]
  -- Step 3: Transport `finrank` along `S ⊗[R] ρ.invariants ≃ₗ[S] (ρ.baseChange S).invariants`.
  let e : (S ⊗[R] ρ.invariants) ≃ₗ[S] (ρ.baseChange S).invariants :=
    (LinearEquiv.ofInjective (ι.baseChange S) hinj).trans (LinearEquiv.ofEq _ _ hrange)
  rw [← e.finrank_eq, Module.finrank_baseChange]

@[elab_as_elim]
private lemma fdRepK0_ind {k G : Type u} [Field k] [Monoid G] [Finite G]
    {motive : ExactK0 (finiteModulesExactStructure k[G]) → Prop}
    (x : ExactK0 (finiteModulesExactStructure k[G])) (h0 : motive 0)
    (hadd : ∀ a b, motive a → motive b → motive (a + b)) (hneg : ∀ a, motive a → motive (-a))
    (hof : ∀ V : FDRep k G, motive (fdRepK0RingEquiv k G (ExactK0.of V))) : motive x := by
  obtain ⟨y, rfl⟩ := (fdRepK0RingEquiv k G).surjective x
  induction y using ExactK0.induction_on with
  | zero => simpa using h0
  | add _ _ ha hb => rw [map_add]; exact hadd _ _ ha hb
  | neg _ ha => rw [map_neg]; exact hneg _ ha
  | of V => exact hof V

private lemma sum_groupAlgebraCharacterK0_eq {K H : Type u} [Field K] [CharZero K] [Group H]
    [Fintype H] (z : ExactK0 (finiteModulesExactStructure K[H])) :
    let _ : NeZero (Nat.card H : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    ∑ x : H, groupAlgebraCharacterK0 K H z x =
      (Nat.card H : K) * (finrankInvariantsK0 (k := K) (G := H) z : K) := by
  let _ : NeZero (Nat.card H : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : Invertible (Nat.card H : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine fdRepK0_ind z (by simp)
    (fun a b ha hb ↦ by
      simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, Int.cast_add, mul_add]
      rw [ha, hb])
    (fun a ha ↦ by
      simp only [map_neg, Pi.neg_apply, Finset.sum_neg_distrib, Int.cast_neg, mul_neg]
      rw [ha])
    fun V ↦ ?_
  have hcard : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have havg := Representation.card_inv_mul_sum_char_eq_finrank V.ρ
  have hsum : ∑ x : H, V.character x =
      (Nat.card H : K) * (Module.finrank K (Representation.invariants V.ρ) : K) := by
    calc ∑ x : H, V.character x
        = (Nat.card H : K) * ((Nat.card H : K)⁻¹ * ∑ x : H, V.character x) := by
            rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
      _ = (Nat.card H : K) * (Module.finrank K (Representation.invariants V.ρ) : K) := by
            exact congrArg ((Nat.card H : K) * ·) havg
  let _ : Module.Finite K[H] (Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite K K[H] _
  dsimp only
  rw [groupAlgebraCharacterK0_fdRepK0RingEquiv_of, fdRepK0RingEquiv_of, finrankInvariantsK0_of V,
    Int.cast_natCast]
  exact hsum

section CyclicBrauerFixedPoint

variable {r : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]
  [Field F] [Algebra R F] [CharP F r]
  (hπ_surj : Function.Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)

/-- On any finite group $H$ of order coprime to $r$, the modular decomposition homomorphism
$d_H : G_0(K[H]) \to G_0(F[H])$ preserves invariant dimensions. -/
theorem finrankInvariantsK0_decompositionMapK0 {H : Type u} [Group H] [Finite H]
    (hH : ¬ r ∣ Nat.card H) (z : ExactK0 (finiteModulesExactStructure K[H])) :
    have _ : NeZero (Nat.card H : F) := ⟨(CharP.cast_eq_zero_iff F r _).not.mpr hH⟩
    have _ : NeZero (Nat.card H : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    finrankInvariantsK0 (k := F) (G := H) (decompositionMapK0 (K := K) hπ_surj hπ_ker z) =
      finrankInvariantsK0 (k := K) (G := H) z := by
  let _ := Fintype.ofFinite H
  have _ : NeZero (Nat.card H : F) := ⟨(CharP.cast_eq_zero_iff F r _).not.mpr hH⟩
  have _ : NeZero (Nat.card H : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have huR : IsUnit (Fintype.card H : R) := by
    rw [Fintype.card_eq_nat_card, ← IsLocalRing.notMem_maximalIdeal, ← hπ_ker, RingHom.mem_ker,
      map_natCast]
    exact (CharP.cast_eq_zero_iff F r (Nat.card H)).not.mpr hH
  let _ : Invertible (Fintype.card H : R) := huR.invertible
  dsimp only
  refine fdRepK0_ind z (by simp)
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
    (fun a ha ↦ by simp only [map_neg, ha]) fun V ↦ ?_
  let _ : Module R (V : Type u) := Module.compHom (V : Type u) (algebraMap R K)
  have : IsScalarTower R K (V : Type u) := IsScalarTower.of_compHom R K (V : Type u)
  obtain ⟨L, -, hLfin, hLfree, ⟨eLK⟩⟩ := exists_stableLattice_of_finiteDimensional (R := R) V.ρ
  let _ := hLfin
  let _ := hLfree
  let ρL := L.toRepresentation
  have _ : Module.Finite R ρL.invariants := inferInstance
  have _ : Module.Free R ρL.invariants := Module.free_of_finite_type_torsion_free'
  rw [decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker V ρL eLK]
  let VF : FDRep F H := FDRep.of (Representation.baseChange F ρL)
  let _ : Module.Finite F[H] (Representation.asModule VF.ρ) :=
    Module.Finite.of_restrictScalars_finite F F[H] _
  let _ : Module.Finite K[H] (Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite K K[H] _
  rw [fdRepK0RingEquiv_of, finrankInvariantsK0_of V]
  change finrankInvariantsK0 (k := F) (G := H)
    (ExactK0.of (FGModuleCat.of F[H] (Representation.asModule VF.ρ))) = _
  rw [finrankInvariantsK0_of VF]
  exact_mod_cast (finrank_invariants_baseChange_eq (S := F) ρL).trans
    ((finrank_invariants_baseChange_eq (S := K) ρL).symm.trans eLK.invariantsLinearEquiv.finrank_eq)

variable [Fact r.Prime] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Group G] [Finite G]

/-- **Cyclic Brauer fixed-point formula**: for an $r$-regular element $g \in G$ and a finitely
generated $F[G]$-module $M$, the sum of the Brauer character $\varphi_M$ over $\langle g \rangle$
equals $|\langle g \rangle| \cdot \dim_F(M^g)$ in $K$. -/
theorem sum_brauerCharacter_zpowers_eq (M : FGModuleCat.{u} F[G]) (g : G)
    (hg : IsPRegularElem r g) [Fintype (Subgroup.zpowers g)] :
    ∑ x : Subgroup.zpowers g,
        brauerCharacter (p := r) (K := K) hπ_surj hπ_ker M
          ⟨x.1, isPRegularElem_of_mem_zpowers hg x.2⟩ =
      let _ : Module F M.obj := Module.restrictScalars F F[G] M.obj
      have _ : IsScalarTower F F[G] M.obj := IsScalarTower.restrictScalars F F[G] M.obj
      (Nat.card (Subgroup.zpowers g) *
        Module.finrank F
          ((Representation.ofModule' (k := F) (G := G) M.obj).fixedSubspace g) : K) := by
  -- Step 1: Lift the restriction `y = Res^G_H([M])` along the Cartan isomorphism on `H = ⟨g⟩`.
  let H := Subgroup.zpowers g
  have hH : ¬ r ∣ Nat.card H := hg.not_dvd_natCard_zpowers
  have _ : NeZero (Nat.card H : F) := ⟨(CharP.cast_eq_zero_iff F r _).not.mpr hH⟩
  have _ : NeZero (Nat.card H : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let y : ExactK0 (finiteModulesExactStructure F[H]) := resK0 F H.subtype (ExactK0.of M)
  let z : ExactK0 (finiteModulesExactStructure K[H]) :=
    brauerLiftK0 (K := K) hπ_surj hπ_ker ((cartanLinearEquivK0 F H).symm y)
  have hdec_z : decompositionMapK0 (K := K) hπ_surj hπ_ker z = y := by
    change decompositionMapK0 (K := K) hπ_surj hπ_ker
      (brauerLiftK0 (K := K) hπ_surj hπ_ker ((cartanLinearEquivK0 F H).symm y)) = y
    rw [decompositionMapK0_brauerLiftK0, ← cartanLinearEquivK0_apply,
      LinearEquiv.apply_symm_apply]
  -- Step 2: Identify `φ_M(x)` with the ordinary character `ch_H(z)(x)` for every `x ∈ H`.
  have hterm : ∀ x : H,
      brauerCharacter (p := r) (K := K) hπ_surj hπ_ker M
          ⟨x.1, isPRegularElem_of_mem_zpowers hg x.2⟩ =
        groupAlgebraCharacterK0 K H z x := by
    intro x
    let S := Subgroup.zpowers x.1
    have hxreg : IsPRegularElem r x.1 := isPRegularElem_of_mem_zpowers hg x.2
    let _ : Finite S := hxreg.finite_zpowers
    have hS : ¬ r ∣ Nat.card S := hxreg.not_dvd_natCard_zpowers
    have _ : NeZero (Nat.card S : F) := ⟨(CharP.cast_eq_zero_iff F r _).not.mpr hS⟩
    let ι : S →* H := Subgroup.inclusion (Subgroup.zpowers_le.mpr x.2)
    have hcomp : H.subtype.comp ι = S.subtype := by ext; rfl
    let u₁ : ExactK0 (finiteModulesExactStructure K[S]) :=
      brauerLiftK0 (K := K) hπ_surj hπ_ker
        ((cartanLinearEquivK0 F S).symm (resK0 F S.subtype (ExactK0.of M)))
    let u₂ : ExactK0 (finiteModulesExactStructure K[S]) := resK0 K ι z
    have hdu : decompositionMapK0 (K := K) hπ_surj hπ_ker u₁ =
        decompositionMapK0 (K := K) hπ_surj hπ_ker u₂ := by
      rw [show decompositionMapK0 (K := K) hπ_surj hπ_ker u₁ = resK0 F S.subtype (ExactK0.of M) by
            change decompositionMapK0 (K := K) hπ_surj hπ_ker
              (brauerLiftK0 (K := K) hπ_surj hπ_ker _) = _
            rw [decompositionMapK0_brauerLiftK0, ← cartanLinearEquivK0_apply,
              LinearEquiv.apply_symm_apply],
        show decompositionMapK0 (K := K) hπ_surj hπ_ker u₂ = resK0 F S.subtype (ExactK0.of M) by
            rw [show u₂ = resK0 K ι z from rfl, decompositionMapK0_resK0, hdec_z,
              show y = resK0 F H.subtype (ExactK0.of M) from rfl, ← AddMonoidHom.comp_apply,
              ← resK0_comp, hcomp]]
    let s₀ : pRegularSet r S :=
      ⟨⟨x.1, Subgroup.mem_zpowers x.1⟩, isPRegularElem_subtype_iff.mpr hxreg⟩
    have hbr := congrArg (fun w ↦ brauerCharacterK0 (p := r) (K := K) hπ_surj hπ_ker w s₀) hdu
    rw [brauerCharacterK0_decompositionMapK0, brauerCharacterK0_decompositionMapK0] at hbr
    rw [brauerCharacter_def, brauerCharacterK0_apply]
    change groupAlgebraCharacterK0 K S u₁ s₀.1 = groupAlgebraCharacterK0 K H z x
    rw [hbr]
    change groupAlgebraCharacterK0 K S (resK0 K ι z) ⟨x.1, Subgroup.mem_zpowers x.1⟩ = _
    rw [groupAlgebraCharacterK0_resK0]
    rfl
  -- Step 3: Sum over `H`, transfer invariant dimension via `d_H`, and pass from `M^H` to `M^g`.
  simp_rw [hterm]
  rw [sum_groupAlgebraCharacterK0_eq z,
    ← finrankInvariantsK0_decompositionMapK0 hπ_surj hπ_ker hH z, hdec_z]
  let _ : Module F M.obj := Module.restrictScalars F F[G] M.obj
  have : IsScalarTower F F[G] M.obj := IsScalarTower.restrictScalars F F[G] M.obj
  have : Module.Finite F[G] M.obj := M.2
  have : Module.Finite F M.obj := .trans F[G] M.obj
  let ρ := Representation.ofModule' (k := F) (G := G) M.obj
  let W : FDRep F G := FDRep.of ρ
  let _ : Module.Finite F[G] (Representation.asModule W.ρ) :=
    Module.Finite.of_restrictScalars_finite F F[G] _
  let WH : FDRep F H := (Action.res (FGModuleCat F) H.subtype).obj W
  let _ : Module.Finite F[H] (Representation.asModule WH.ρ) :=
    Module.Finite.of_restrictScalars_finite F F[H] _
  have hW : fdRepK0RingEquiv F G (ExactK0.of W) = ExactK0.of M := by
    rw [fdRepK0RingEquiv_of]
    exact ExactK0.of_congr (TauCeti.Representation.ofModule'AsModuleEquiv M.obj).toFGModuleCatIso
  have hy : y = fdRepK0RingEquiv F H (ExactK0.of WH) := by
    rw [show y = resK0 F H.subtype (ExactK0.of M) from rfl, ← hW, resK0_fdRepK0RingEquiv_of]
  rw [hy, fdRepK0RingEquiv_of, finrankInvariantsK0_of WH, Int.cast_natCast]
  congr 1
  change (Module.finrank F (Representation.invariants (ρ.comp H.subtype)) : K) =
    (Module.finrank F (ρ.fixedSubspace g) : K)
  rw [invariants_comp_zpowers_eq_fixedSubspace ρ g]

/-- **Cyclic Brauer fixed-point nonvanishing criterion**: for an $r$-regular element $g \in G$,
the Brauer character sum $\sum_{x \in \langle g \rangle} \varphi_M(x)$ is nonzero if and only if
$g$ fixes a nonzero vector of $M$. -/
theorem sum_brauerCharacter_zpowers_ne_zero_iff (M : FGModuleCat.{u} F[G]) (g : G)
    (hg : IsPRegularElem r g) [Fintype (Subgroup.zpowers g)] :
    (∑ x : Subgroup.zpowers g,
        brauerCharacter (p := r) (K := K) hπ_surj hπ_ker M
          ⟨x.1, isPRegularElem_of_mem_zpowers hg x.2⟩ ≠ 0) ↔
      let _ : Module F M.obj := Module.restrictScalars F F[G] M.obj
      have _ : IsScalarTower F F[G] M.obj := IsScalarTower.restrictScalars F F[G] M.obj
      ∃ v : M.obj, v ≠ 0 ∧ Representation.ofModule' (k := F) (G := G) M.obj g v = v := by
  let _ : Module F M.obj := Module.restrictScalars F F[G] M.obj
  have : IsScalarTower F F[G] M.obj := IsScalarTower.restrictScalars F F[G] M.obj
  have : Module.Finite F[G] M.obj := M.2
  have : Module.Finite F M.obj := .trans F[G] M.obj
  let ρ := Representation.ofModule' (k := F) (G := G) M.obj
  rw [sum_brauerCharacter_zpowers_eq hπ_surj hπ_ker M g hg]
  dsimp only
  rw [← Nat.cast_mul, Nat.cast_ne_zero, mul_ne_zero_iff, and_iff_right Nat.card_pos.ne',
    Nat.ne_zero_iff_zero_lt, Module.finrank_pos_iff]
  exact nontrivial_fixedSubspace_iff ρ g

/-- Representation-level form of
`PaperLib.RepresentationTheory.BrauerBlock.sum_brauerCharacter_zpowers_eq` for a
finite-dimensional $F$-representation $\rho$ via `TauCeti.asModuleFG`. -/
theorem sum_brauerCharacter_asModuleFG_zpowers_eq {V : Type u} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ρ : Representation F G V) (g : G) (hg : IsPRegularElem r g)
    [Fintype (Subgroup.zpowers g)] :
    have _ : Module.Finite F[G] ρ.asModule := Module.Finite.of_restrictScalars_finite F F[G] _
    ∑ x : Subgroup.zpowers g,
        brauerCharacter (p := r) (K := K) hπ_surj hπ_ker (asModuleFG ρ)
          ⟨x.1, isPRegularElem_of_mem_zpowers hg x.2⟩ =
      (Nat.card (Subgroup.zpowers g) * Module.finrank F (ρ.fixedSubspace g) : K) := by
  let _ : Module.Finite F[G] ρ.asModule := Module.Finite.of_restrictScalars_finite F F[G] _
  dsimp only
  rw [sum_brauerCharacter_zpowers_eq hπ_surj hπ_ker (asModuleFG ρ) g hg]
  dsimp only
  let _ : Module F (asModuleFG ρ).obj := Module.restrictScalars F F[G] (asModuleFG ρ).obj
  have : IsScalarTower F F[G] (asModuleFG ρ).obj :=
    IsScalarTower.restrictScalars F F[G] (asModuleFG ρ).obj
  let ρM := Representation.ofModule' (k := F) (G := G) (asModuleFG ρ).obj
  let e : ρM.Equiv ρ :=
    TauCeti.Representation.equivOfAsModuleLinearEquiv
      (TauCeti.Representation.ofModule'AsModuleEquiv (asModuleFG ρ).obj)
  let eFix : ρM.fixedSubspace g ≃ₗ[F] ρ.fixedSubspace g :=
    (LinearEquiv.ofEq _ _ (invariants_comp_zpowers_eq_fixedSubspace ρM g)).symm.trans
      (((e.res (Subgroup.zpowers g).subtype).invariantsLinearEquiv).trans
        (LinearEquiv.ofEq _ _ (invariants_comp_zpowers_eq_fixedSubspace ρ g)))
  rw [eFix.finrank_eq]

/-- Representation-level form of
`PaperLib.RepresentationTheory.BrauerBlock.sum_brauerCharacter_zpowers_ne_zero_iff` for a
finite-dimensional $F$-representation $\rho$. -/
theorem sum_brauerCharacter_asModuleFG_zpowers_ne_zero_iff {V : Type u} [AddCommGroup V]
    [Module F V] [Module.Finite F V] (ρ : Representation F G V) (g : G)
    (hg : IsPRegularElem r g) [Fintype (Subgroup.zpowers g)] :
    have _ : Module.Finite F[G] ρ.asModule := Module.Finite.of_restrictScalars_finite F F[G] _
    (∑ x : Subgroup.zpowers g,
        brauerCharacter (p := r) (K := K) hπ_surj hπ_ker (asModuleFG ρ)
          ⟨x.1, isPRegularElem_of_mem_zpowers hg x.2⟩ ≠ 0) ↔
      ∃ v : V, v ≠ 0 ∧ ρ g v = v := by
  let _ : Module.Finite F[G] ρ.asModule := Module.Finite.of_restrictScalars_finite F F[G] _
  dsimp only
  rw [sum_brauerCharacter_asModuleFG_zpowers_eq hπ_surj hπ_ker ρ g hg, ← Nat.cast_mul,
    Nat.cast_ne_zero, mul_ne_zero_iff, and_iff_right Nat.card_pos.ne', Nat.ne_zero_iff_zero_lt,
    Module.finrank_pos_iff]
  exact nontrivial_fixedSubspace_iff ρ g

end CyclicBrauerFixedPoint

/-! ### 2. Witt Modular System Builders for Perfect Fields -/

section FieldBuilders

variable {r : ℕ} {F : Type u} [Field F] [Fact r.Prime] [CharP F r]

/-- Over a field $F$ of prime characteristic $r$, the Witt vector ring $W(F)$ has
characteristic zero. -/
theorem wittVector_charZero : CharZero (WittVector r F) := by
  rcases CharP.exists (WittVector r F) with ⟨q, _⟩
  rcases CharP.char_is_prime_or_zero (WittVector r F) q with hq_prime | rfl
  · have hqp : q = r :=
      (hq_prime.dvd_iff_eq (Fact.out : r.Prime).ne_one).mp <|
        (CharP.cast_eq_zero_iff F r q).mp <| by
          rw [← map_natCast (WittVector.constantCoeff (p := r) (R := F)),
            CharP.cast_eq_zero (WittVector r F) q, map_zero]
    have hq0 : (q : WittVector r F) = 0 := CharP.cast_eq_zero (WittVector r F) q
    rw [hqp] at hq0
    exact absurd hq0 (WittVector.p_ne_zero r F)
  · exact CharP.charP_to_charZero (WittVector r F)

/-- Over a field $F$ of prime characteristic $r$, the fraction field of $W(F)$ has
characteristic zero. -/
theorem wittVector_charZero_fractionRing : CharZero (FractionRing (WittVector r F)) := by
  have : CharZero (WittVector r F) := wittVector_charZero
  exact IsFractionRing.charZero_of_isFractionRing (WittVector r F)

/-- Over a field $F$ of prime characteristic $r$, the algebraic closure of
$\mathrm{Frac}(W(F))$ has characteristic zero. -/
theorem wittVector_charZero_algebraicClosure_fractionRing :
    CharZero (AlgebraicClosure (FractionRing (WittVector r F))) := by
  have : CharZero (FractionRing (WittVector r F)) := wittVector_charZero_fractionRing
  exact AlgebraicClosure.instCharZero (FractionRing (WittVector r F))

/-- For any finite group $G$, the group algebra over the algebraic closure of $\mathrm{Frac}(W(F))$
is Schur-split. -/
theorem wittVector_isSchurSplit_algClosure_monoidAlgebra {G : Type*}
    [Group G] [Finite G] :
    Algebra.IsSchurSplit (AlgebraicClosure (FractionRing (WittVector r F)))
      ((AlgebraicClosure (FractionRing (WittVector r F)))[G]) := by
  let _ := Fintype.ofFinite G
  let _ : Module.Finite (AlgebraicClosure (FractionRing (WittVector r F)))
      ((AlgebraicClosure (FractionRing (WittVector r F)))[G]) :=
    .of_basis (MonoidAlgebra.basis G _)
  exact Algebra.IsSchurSplit.of_isAlgClosed _ _

end FieldBuilders

section PerfectFieldBuilders

variable {r : ℕ} {F : Type u} [Field F] [Fact r.Prime] [CharP F r] [PerfectRing F r]

/-- Over a perfect field $F$ of prime characteristic $r$, the maximal ideal of the Witt vector
ring $W(F)$ is generated by $r$. -/
theorem wittVector_maximalIdeal_eq_span_p :
    IsLocalRing.maximalIdeal (WittVector r F) = Ideal.span {(r : WittVector r F)} :=
  (IsLocalRing.eq_maximalIdeal
    (PrincipalIdealRing.isMaximal_of_irreducible (WittVector.irreducible r))).symm

/-- Over a perfect field $F$ of prime characteristic $r$, $W(F)$ is complete with respect to its
maximal ideal. -/
theorem wittVector_isAdicComplete_maximalIdeal_of_perfectRing :
    IsAdicComplete (IsLocalRing.maximalIdeal (WittVector r F)) (WittVector r F) := by
  rw [wittVector_maximalIdeal_eq_span_p]
  exact WittVector.isAdicCompleteIdealSpanP

/-- Over a perfect field $F$ of prime characteristic $r$, the kernel of `WittVector.constantCoeff`
equals the maximal ideal of $W(F)$. -/
theorem wittVector_ker_constantCoeff_eq_maximalIdeal :
    RingHom.ker (WittVector.constantCoeff (p := r) (R := F)) =
      IsLocalRing.maximalIdeal (WittVector r F) :=
  WittVector.ker_constantCoeff.trans (wittVector_maximalIdeal_eq_span_p (r := r) (F := F)).symm

end PerfectFieldBuilders

/-! ### 3. Descent of $\overline{\mathbb{F}}_r$-Representations to Finite Fields -/

private lemma finrank_ker_map_mulVecLin {F₀ F : Type*} [Field F₀] [Field F] {d : ℕ}
    (φ : F₀ →+* F) (A : Matrix (Fin d) (Fin d) F₀) :
    Module.finrank F₀ (LinearMap.ker A.mulVecLin) =
      Module.finrank F (LinearMap.ker (A.map φ).mulVecLin) := by
  have hrn₀ := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrnF := LinearMap.finrank_range_add_finrank_ker (A.map φ).mulVecLin
  have hrank : Module.finrank F (LinearMap.range (A.map φ).mulVecLin) =
      Module.finrank F₀ (LinearMap.range A.mulVecLin) :=
    Matrix.rank_map A φ
  rw [Module.finrank_fin_fun] at hrn₀ hrnF
  omega

/-- **Finite-field descent preserving fixed-point dimensions**: any finite-dimensional
representation $\rho$ of a finite group $G$ over $\overline{\mathbb{F}}_r$ descends to a
representation $\rho_0$ on $F_0^d$ ($d = \dim V$) over a finite subfield $F_0 \subset
\overline{\mathbb{F}}_r$ of characteristic $r$ having identical fixed-point dimensions
$\dim_{F_0}((F_0^d)^g) = \dim_{\overline{\mathbb{F}}_r}(V^g)$ for every $g \in G$. -/
theorem exists_finiteField_representation_fixedPoint_iff {r : ℕ} [Fact r.Prime]
    {G : Type*} [Group G] [Finite G] {V : Type*} [AddCommGroup V]
    [Module (AlgebraicClosure (ZMod r)) V] [Module.Finite (AlgebraicClosure (ZMod r)) V]
    (ρ : Representation (AlgebraicClosure (ZMod r)) G V) :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : Finite F₀) (_ : CharP F₀ r) (d : ℕ)
      (ρ₀ : Representation F₀ G (Fin d → F₀)),
      d = Module.finrank (AlgebraicClosure (ZMod r)) V ∧
      (∀ g : G,
        Module.finrank F₀ (ρ₀.fixedSubspace g) =
          Module.finrank (AlgebraicClosure (ZMod r)) (ρ.fixedSubspace g)) ∧
      (∀ g : G,
        (∃ v : Fin d → F₀, v ≠ 0 ∧ ρ₀ g v = v) ↔ (∃ v : V, v ≠ 0 ∧ ρ g v = v)) ∧
      (Nontrivial V → Nontrivial (Fin d → F₀)) := by
  -- Step 1: Adjoin matrix entries of `ρ` in a finite basis `b` to obtain a finite subfield `F₀`.
  let F := AlgebraicClosure (ZMod r)
  let d := Module.finrank F V
  let b : Module.Basis (Fin d) F V := Module.finBasis F V
  let M : G → Matrix (Fin d) (Fin d) F := fun g ↦ LinearMap.toMatrix b b (ρ g)
  let S : Set F := Set.range fun t : G × Fin d × Fin d ↦ M t.1 t.2.1 t.2.2
  have hSfin : Finite S := Set.finite_range _
  let F₀ : IntermediateField (ZMod r) F := IntermediateField.adjoin (ZMod r) S
  have hF₀fd : FiniteDimensional (ZMod r) F₀ :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hF₀fin : Finite F₀ := Module.finite_of_finite (ZMod r)
  have hF₀char : CharP F₀ r :=
    charP_of_injective_algebraMap (algebraMap (ZMod r) F₀).injective r
  let M₀ : G → Matrix (Fin d) (Fin d) F₀ := fun g i j ↦
    ⟨M g i j, IntermediateField.subset_adjoin (ZMod r) S ⟨(g, i, j), rfl⟩⟩
  have hM₀_map (g : G) : (M₀ g).map (algebraMap F₀ F) = M g := by
    ext i j; rfl
  have hM₀_one : M₀ 1 = 1 := by
    refine Matrix.map_injective (algebraMap F₀ F).injective ?_
    dsimp only
    rw [hM₀_map, Matrix.map_one (algebraMap F₀ F) (map_zero _) (map_one _)]
    simp [M]
  have hM₀_mul (g h : G) : M₀ (g * h) = M₀ g * M₀ h := by
    refine Matrix.map_injective (algebraMap F₀ F).injective ?_
    dsimp only
    rw [hM₀_map, Matrix.map_mul, hM₀_map, hM₀_map]
    simp [M, map_mul, LinearMap.toMatrix_mul]
  let ρ₀ : Representation F₀ G (Fin d → F₀) :=
    { toFun := fun g ↦ (M₀ g).toLin'
      map_one' := by rw [hM₀_one, Matrix.toLin'_one]; rfl
      map_mul' := fun g h ↦ by rw [hM₀_mul, Matrix.toLin'_mul]; rfl }
  -- Step 2: Match `finrank (ρ₀.fixedSubspace g)` and `finrank (ρ.fixedSubspace g)` via rank.
  have hdim (g : G) : Module.finrank F₀ (ρ₀.fixedSubspace g) =
      Module.finrank F (ρ.fixedSubspace g) := by
    have hA_map : (M₀ g - 1).map (algebraMap F₀ F) = M g - 1 := by
      rw [Matrix.map_sub (algebraMap F₀ F) (map_sub _), hM₀_map,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hker₀ : ρ₀.fixedSubspace g = LinearMap.ker (M₀ g - 1).mulVecLin := by
      ext v
      simp only [Representation.mem_fixedSubspace_iff, LinearMap.mem_ker,
        Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
      rfl
    have hkerF : Module.finrank F (ρ.fixedSubspace g) =
        Module.finrank F (LinearMap.ker (M g - 1).mulVecLin) := by
      have hconj : (M g - 1).mulVecLin ∘ₗ b.equivFun.toLinearMap =
          b.equivFun.toLinearMap ∘ₗ ρ.dispMap g := by
        apply b.ext
        intro j
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Representation.dispMap_apply, map_sub, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.one_mulVec]
        congr 1
        ext i
        simp [M, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct]
      let eKer : ρ.fixedSubspace g ≃ₗ[F] LinearMap.ker (M g - 1).mulVecLin :=
        { toFun := fun v ↦ ⟨b.equivFun v.1, by
            rw [LinearMap.mem_ker]
            have h1 := LinearMap.congr_fun hconj v.1
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
            rw [h1]
            have hv : ρ.dispMap g v.1 = 0 := by
              rw [← LinearMap.mem_ker, ← Representation.fixedSubspace_def]; exact v.2
            rw [hv, map_zero]⟩
          invFun := fun w ↦ ⟨b.equivFun.symm w.1, by
            rw [Representation.fixedSubspace_def, LinearMap.mem_ker]
            apply b.equivFun.injective
            rw [map_zero]
            have h1 := LinearMap.congr_fun hconj (b.equivFun.symm w.1)
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.apply_symm_apply] at h1
            rw [← h1]
            exact LinearMap.mem_ker.mp w.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
          left_inv := fun v ↦ Subtype.ext (b.equivFun.symm_apply_apply v.1)
          right_inv := fun w ↦ Subtype.ext (b.equivFun.apply_symm_apply w.1) }
      exact eKer.finrank_eq
    rw [hker₀, hkerF, ← hA_map]
    exact finrank_ker_map_mulVecLin (algebraMap F₀ F) (M₀ g - 1)
  -- Step 3: Deduce fixed-point nonvanishing equivalence and nontriviality transfer.
  refine ⟨F₀, inferInstance, hF₀fin, hF₀char, d, ρ₀, rfl, hdim, fun g ↦ ?_, fun hnt ↦ ?_⟩
  · have hpos : (0 < Module.finrank F₀ (ρ₀.fixedSubspace g)) ↔
        (0 < Module.finrank F (ρ.fixedSubspace g)) := by rw [hdim g]
    rw [Module.finrank_pos_iff, Module.finrank_pos_iff] at hpos
    exact (nontrivial_fixedSubspace_iff ρ₀ g).symm.trans
      (hpos.trans (nontrivial_fixedSubspace_iff ρ g))
  · have hdpos : 0 < d := Module.finrank_pos (R := F) (M := V)
    exact Module.nontrivial_of_finrank_pos (R := F₀) (by rw [Module.finrank_fin_fun]; exact hdpos)

/-! ### 4. Finite $r$-Group Fixed Points and Elementary Abelian $r$-Groups -/

/-- Every representation of an $r$-group over a commutative ring of prime characteristic $r$ is
unipotent. -/
theorem isUnipotent_of_isPGroup_of_charP {r : ℕ} {F H V : Type*} [CommRing F] [Fact r.Prime]
    [CharP F r] [Group H] [AddCommGroup V] [Module F V] (hH : IsPGroup r H)
    (ρ : Representation F H V) : ρ.IsUnipotent := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := hH h
  refine ⟨r ^ k, ?_⟩
  have hpoly : ((Polynomial.X - 1 : Polynomial F) ^ (r ^ k)) = Polynomial.X ^ (r ^ k) - 1 := by
    rw [sub_pow_char_pow, one_pow]
  have heval := congrArg (Polynomial.aeval (ρ h)) hpoly
  simp only [map_pow, map_sub, Polynomial.aeval_X, map_one] at heval
  rw [heval, ← map_pow, hk, map_one, sub_self]

/-- In the multiplicative group of an additive module over a semiring of characteristic $r$, every
element has exponent dividing $r$. -/
theorem multiplicative_pow_eq_one_of_charP {r : ℕ} {F₀ W : Type*} [Semiring F₀] [CharP F₀ r]
    [AddCommGroup W] [Module F₀ W] (w : Multiplicative W) : w ^ r = 1 := by
  rw [← ofAdd_toAdd w, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul F₀, CharP.cast_eq_zero F₀ r,
    zero_smul, ofAdd_zero]

/-- The multiplicative group of any module over a semiring of characteristic $r$ is an $r$-group
(elementary abelian when $r$ is prime). -/
theorem isPGroup_multiplicative_of_charP {r : ℕ} {F₀ W : Type*} [Semiring F₀] [CharP F₀ r]
    [AddCommGroup W] [Module F₀ W] : IsPGroup r (Multiplicative W) := fun w ↦
  ⟨1, by rw [pow_one]; exact multiplicative_pow_eq_one_of_charP (F₀ := F₀) w⟩

/-! ### 5. Concrete Witt $2$-Modular Separation and Fixed-Point Checks -/

section WittCyclicThreeExample

/-- Canonical $W(\mathbb{F}_2)$-algebra structure on $\mathbb{F}_2 = \mathrm{ZMod}\,2$ via
`WittVector.constantCoeff`. -/
noncomputable local instance instAlgebraWittVectorZModTwo :
    Algebra (WittVector 2 (ZMod 2)) (ZMod 2) :=
  (WittVector.constantCoeff (p := 2) (R := ZMod 2)).toAlgebra

private def cyclicThreeCompanion : Module.End (ZMod 2) (ZMod 2 × ZMod 2) where
  toFun p := (p.2, p.1 + p.2)
  map_add' _ _ := Prod.ext rfl (by dsimp; ring)
  map_smul' _ _ := Prod.ext rfl (by dsimp; ring)

private lemma cyclicThreeCompanion_pow_three : cyclicThreeCompanion ^ 3 = 1 := by
  apply LinearMap.ext
  rintro ⟨a, b⟩
  rw [pow_three]
  change cyclicThreeCompanion (cyclicThreeCompanion (cyclicThreeCompanion (a, b))) = (a, b)
  dsimp [cyclicThreeCompanion]
  apply Prod.ext <;> (dsimp; revert a b; decide)

private def cyclicThreeRotRep :
    Representation (ZMod 2) (Multiplicative (ZMod 3)) (ZMod 2 × ZMod 2) where
  toFun g := cyclicThreeCompanion ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g h := by
    change cyclicThreeCompanion ^ ((Multiplicative.toAdd g + Multiplicative.toAdd h).val) =
      cyclicThreeCompanion ^ (Multiplicative.toAdd g).val *
        cyclicThreeCompanion ^ (Multiplicative.toAdd h).val
    rw [← pow_add, ZMod.val_add]
    have hmod : ∀ n : ℕ, cyclicThreeCompanion ^ (n % 3) = cyclicThreeCompanion ^ n := fun n ↦ by
      conv_rhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, cyclicThreeCompanion_pow_three,
        one_pow, one_mul]
    exact hmod _

-- Concrete Witt $2$-modular $C_3$ separation check: trivial module $\mathbb{F}_2$ has cyclic
-- Brauer character sum $3 \neq 0$ (nonzero $g$-fixed vector), whereas the companion rotation on
-- $\mathbb{F}_2 \times \mathbb{F}_2$ has cyclic Brauer character sum $0$ (no nonzero fixed vector).
example :
    let G := Multiplicative (ZMod 3)
    let R := WittVector 2 (ZMod 2)
    let K := FractionRing R
    let g : G := Multiplicative.ofAdd (1 : ZMod 3)
    have _ : PerfectRing (ZMod 2) 2 := inferInstance
    have _ : IsAdicComplete (IsLocalRing.maximalIdeal R) R :=
      wittVector_isAdicComplete_maximalIdeal_of_perfectRing
    have _ : CharZero K := wittVector_charZero_fractionRing
    have hsurj : Function.Surjective (algebraMap R (ZMod 2)) :=
      WittVector.constantCoeff_surjective 2
    have hker : RingHom.ker (algebraMap R (ZMod 2)) = IsLocalRing.maximalIdeal R :=
      wittVector_ker_constantCoeff_eq_maximalIdeal
    ∃ (hg : IsPRegularElem 2 g) (ρ₁ : Representation (ZMod 2) G (ZMod 2))
      (ρ₂ : Representation (ZMod 2) G (ZMod 2 × ZMod 2)),
      have _ : Module.Finite ((ZMod 2)[G]) ρ₁.asModule :=
        Module.Finite.of_restrictScalars_finite (ZMod 2) _ _
      have _ : Module.Finite ((ZMod 2)[G]) ρ₂.asModule :=
        Module.Finite.of_restrictScalars_finite (ZMod 2) _ _
      Nontrivial G ∧ Nontrivial (ZMod 2) ∧ Nontrivial (ZMod 2 × ZMod 2) ∧
      (∑ x : Subgroup.zpowers g,
        brauerCharacter (p := 2) (K := K) hsurj hker (asModuleFG ρ₁)
          ⟨x.1, isPRegularElem_of_mem_zpowers hg x.2⟩ = 3) ∧
      (∃ v : ZMod 2, v ≠ 0 ∧ ρ₁ g v = v) ∧
      (∑ x : Subgroup.zpowers g,
        brauerCharacter (p := 2) (K := K) hsurj hker (asModuleFG ρ₂)
          ⟨x.1, isPRegularElem_of_mem_zpowers hg x.2⟩ = 0) ∧
      (¬ ∃ v : ZMod 2 × ZMod 2, v ≠ 0 ∧ ρ₂ g v = v) := by
  let G := Multiplicative (ZMod 3)
  let R := WittVector 2 (ZMod 2)
  let K := FractionRing R
  let g : G := Multiplicative.ofAdd (1 : ZMod 3)
  have _ : PerfectRing (ZMod 2) 2 := inferInstance
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal R) R :=
    wittVector_isAdicComplete_maximalIdeal_of_perfectRing
  have _ : CharZero K := wittVector_charZero_fractionRing
  have hsurj : Function.Surjective (algebraMap R (ZMod 2)) :=
    WittVector.constantCoeff_surjective 2
  have hker : RingHom.ker (algebraMap R (ZMod 2)) = IsLocalRing.maximalIdeal R :=
    wittVector_ker_constantCoeff_eq_maximalIdeal
  have hg3 : g ^ 3 = 1 := by
    change (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1
    rw [← ofAdd_nsmul]
    rfl
  have hgne1 : g ≠ 1 := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hord : orderOf g = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hg3) with
      h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hgne1
    · exact h3
  have hg : IsPRegularElem 2 g :=
    (isPRegularElem_of_prime_iff Fact.out g).mpr ⟨isOfFinOrder_of_finite g, by rw [hord]; decide⟩
  let ρ₁ := Representation.trivial (ZMod 2) G (ZMod 2)
  let ρ₂ := cyclicThreeRotRep
  let _ : Module.Finite ((ZMod 2)[G]) ρ₁.asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod 2) _ _
  let _ : Module.Finite ((ZMod 2)[G]) ρ₂.asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod 2) _ _
  have hcard : Nat.card (Subgroup.zpowers g) = 3 := by rw [Nat.card_zpowers, hord]
  have hfix₁ : Module.finrank (ZMod 2) (ρ₁.fixedSubspace g) = 1 := by
    have htop : ρ₁.fixedSubspace g = ⊤ := by ext v; simp [ρ₁]
    rw [htop, finrank_top, Module.finrank_self]
  have hnofix₂ : ¬ ∃ v : ZMod 2 × ZMod 2, v ≠ 0 ∧ ρ₂ g v = v := by
    rintro ⟨⟨a, b⟩, hv0, hfix⟩
    have hval1 : (1 : ZMod 3).val = 1 := rfl
    have h1 : (b, a + b) = (a, b) := by
      simpa [ρ₂, cyclicThreeRotRep, g, hval1, cyclicThreeCompanion] using hfix
    have hab : b = a := congrArg Prod.fst h1
    have hba : a + b = b := congrArg Prod.snd h1
    have ha0 : a = 0 := by simpa using hba
    exact hv0 (Prod.ext ha0 (hab.trans ha0))
  have hfix₂ : Module.finrank (ZMod 2) (ρ₂.fixedSubspace g) = 0 := by
    have hbot : ρ₂.fixedSubspace g = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      by_contra hv0
      exact hnofix₂ ⟨v, hv0, (ρ₂.mem_fixedSubspace_iff g v).mp hv⟩
    rw [hbot, finrank_bot]
  refine ⟨hg, ρ₁, ρ₂, ⟨⟨g, 1, hgne1⟩⟩, inferInstance, inferInstance, ?_, ⟨1, one_ne_zero, rfl⟩,
    ?_, hnofix₂⟩
  · rw [sum_brauerCharacter_asModuleFG_zpowers_eq hsurj hker ρ₁ g hg, hcard, hfix₁]
    norm_num
  · rw [sum_brauerCharacter_asModuleFG_zpowers_eq hsurj hker ρ₂ g hg, hcard, hfix₂]
    norm_num

-- Non-vacuity check coupling `isPGroup_multiplicative_of_charP` with `TauCeti`'s common
-- fixed-vector theorem `Representation.exists_common_fixed_vector_of_isPGroup`.
example {r : ℕ} {F₀ W V : Type*} [Field F₀] [Fact r.Prime] [CharP F₀ r]
    [AddCommGroup W] [Module F₀ W] [AddCommGroup V] [Module F₀ V]
    [FiniteDimensional F₀ V] [Nontrivial V] (ρ : Representation F₀ (Multiplicative W) V) :
    ∃ v : V, v ≠ 0 ∧ ∀ w : Multiplicative W, ρ w v = v :=
  Representation.exists_common_fixed_vector_of_isPGroup
    (isPGroup_multiplicative_of_charP (F₀ := F₀) (W := W)) ρ

end WittCyclicThreeExample

end PaperLib.RepresentationTheory.BrauerBlock

end
