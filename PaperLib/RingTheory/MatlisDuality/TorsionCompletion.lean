module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
public import TauCeti.RingTheory.MatlisDuality.Endomorphism
public import TauCeti.RingTheory.SimpleModule.Socle

import PaperLib.RingTheory.AdicCompletion.Module
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Adic Power-Torsion, Completion Submodule Lattices, and Injective-Hull Descent

Let `R` be a commutative local ring with maximal ideal `𝔪` and residue field `κ`. Building on
`TauCeti.RingTheory.AdicCompletion.Torsion` and `TauCeti.RingTheory.MatlisDuality.Endomorphism`,
this module establishes the maximal-ideal-power torsion, completion submodule-lattice, and
injective-hull descent theorems over local rings:

1. **Artinian modules, socle essentiality, and finite dimensionality over arbitrary local rings**:
   Every element of an Artinian module over any commutative local ring `R` lies in
   `(maximalIdeal R).primaryComponent M` (`IsArtinian.mem_primaryComponent_maximalIdeal`), with no
   Noetherian assumption on `R`. Over any commutative ring, `Submodule.torsionBySet R M I` is
   essential in every `I`-power-torsion module
   (`TauCeti.isEssential_torsionBySet_of_mem_primaryComponent`); over a local ring it equals
   `TauCeti.socle R M` (`IsLocalRing.socle_eq_torsionBySet_maximalIdeal`), is finite-dimensional
   over `R ⧸ maximalIdeal R` (`IsArtinian.finite_quotient_maximalIdeal_torsionBySet`) and
   `R`-linearly isomorphic to `Fin n → ResidueField R`
   (`IsArtinian.exists_linearEquiv_pi_residueField_torsionBySet_maximalIdeal`), and embeds any
   Artinian module into `Fin n → E` for any injective `E` containing `κ`
   (`TauCeti.exists_injective_pi_of_isArtinian`).
2. **Completion submodule lattice, endomorphism ring, and invariants on `I`-power-torsion modules**:
   Restriction of scalars gives an order isomorphism
   `TauCeti.AdicCompletion.torsionSubmoduleOrderIso` between submodules over `AdicCompletion I R`
   and submodules over `R`, preserving `IsArtinian`, `IsNoetherian`, `IsFiniteLength`,
   `Module.length`, `TauCeti.IsEssential`, and `TauCeti.IsIndecomposableModule`, together with the
   endomorphism ring isomorphism `TauCeti.AdicCompletion.torsionEndRingEquiv` and the
   `AdicCompletion I R`-linear Hom equivalence
   `TauCeti.AdicCompletion.torsionRestrictScalarsLinearEquiv`.
3. **Smallness, finiteness, and descent of the residue-field injective hull**:
   `AdicCompletion.small` propagates `Small.{v}` to `AdicCompletion I M` (alongside
   `AdicCompletion.finite_of_finite` from `PaperLib.RingTheory.AdicCompletion.Module`). Over a
   Noetherian local ring `R`, `AdicCompletion.residueFieldEquiv` identifies the residue fields of
   `R` and its completion, and for any injective hull `hι : TauCeti.IsInjectiveEnvelope ι`, `E` is
   injective over the completion (`TauCeti.IsInjectiveEnvelope.moduleInjective_adicCompletion`)
   with completed hull map `hι.adicCompletionResidueFieldMap`
   (`TauCeti.IsInjectiveEnvelope.isInjectiveEnvelope_adicCompletionResidueFieldMap`) and canonical
   endomorphism ring isomorphism
   `TauCeti.IsInjectiveEnvelope.adicCompletionRingEquivEndAdicCompletion`.

## Main declarations

- `TauCeti.isEssential_torsionBySet_of_mem_primaryComponent`,
  `IsLocalRing.socle_eq_torsionBySet_maximalIdeal`
- `IsArtinian.mem_primaryComponent_maximalIdeal`, `IsArtinian.primaryComponent_maximalIdeal_eq_top`,
  `IsArtinian.finite_quotient_maximalIdeal_torsionBySet`,
  `IsArtinian.exists_linearEquiv_pi_residueField_torsionBySet_maximalIdeal`,
  `TauCeti.exists_injective_pi_of_isArtinian`
- `TauCeti.AdicCompletion.torsionSubmoduleOrderIso`,
  `TauCeti.AdicCompletion.torsionEndRingEquiv`,
  `TauCeti.AdicCompletion.torsionRestrictScalarsLinearEquiv`,
  `TauCeti.AdicCompletion.isArtinian_adicCompletion_iff`,
  `TauCeti.AdicCompletion.isNoetherian_adicCompletion_iff`,
  `TauCeti.AdicCompletion.length_adicCompletion_eq`,
  `TauCeti.AdicCompletion.isEssential_restrictScalars_iff`,
  `TauCeti.AdicCompletion.isIndecomposableModule_adicCompletion_iff`
- `AdicCompletion.small`, `AdicCompletion.residueFieldEquiv` (with
  `AdicCompletion.finite_of_finite` imported from `PaperLib.RingTheory.AdicCompletion.Module`)
- `TauCeti.IsInjectiveEnvelope.adicCompletionResidueFieldMap`,
  `TauCeti.IsInjectiveEnvelope.moduleInjective_adicCompletion`,
  `TauCeti.IsInjectiveEnvelope.isInjectiveEnvelope_adicCompletionResidueFieldMap`,
  `TauCeti.IsInjectiveEnvelope.adicCompletionRingEquivEndAdicCompletion`
-/

public section

noncomputable section

open IsLocalRing

universe u v w

/-! ### 1. Artinian modules and socle essentiality over arbitrary local rings -/

namespace TauCeti

section PrimaryEssential

variable {R : Type u} [CommRing R] {M : Type w} [AddCommMonoid M] [Module R M]

/-- In any module `M` over a commutative ring `R` whose elements all lie in `I.primaryComponent M`,
the submodule `Submodule.torsionBySet R M I` of elements annihilated by `I` is essential in `M`. -/
theorem isEssential_torsionBySet_of_mem_primaryComponent {I : Ideal R}
    (hM : ∀ x : M, x ∈ I.primaryComponent M) :
    IsEssential (Submodule.torsionBySet R M I) := by
  classical
  refine isEssential_iff_forall_exists_smul.mpr fun x hx0 ↦ ?_
  have hex : ∃ n : ℕ, x ∈ Submodule.torsionBySet R M ↑(I ^ n) :=
    (I.primaryComponent_mem M x).mp (hM x)
  let n := Nat.find hex
  have hn : x ∈ Submodule.torsionBySet R M ↑(I ^ n) := Nat.find_spec hex
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hx0 <| by
    have htop : x ∈ Submodule.torsionBySet R M ↑(I ^ 0) := h0 ▸ hn
    simpa using (Submodule.mem_torsionBySet_iff _ _).mp htop ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have hnot : x ∉ Submodule.torsionBySet R M ↑(I ^ k) :=
    Nat.find_min hex (show k < n by omega)
  rw [Submodule.mem_torsionBySet_iff] at hnot
  push Not at hnot
  obtain ⟨⟨r, hr⟩, hrx⟩ := hnot
  refine ⟨r, (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ ?_, hrx⟩
  rw [← mul_smul]
  exact (Submodule.mem_torsionBySet_iff _ _).mp hn
    ⟨a * r, hk ▸ pow_succ' I k ▸ Ideal.mul_mem_mul ha hr⟩

end PrimaryEssential

end TauCeti

namespace IsLocalRing

section Socle

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type w} [AddCommGroup M] [Module R M]

/-- Over a commutative local ring `R`, the socle `TauCeti.socle R M` of any `R`-module `M` equals
the submodule `Submodule.torsionBySet R M (maximalIdeal R)` annihilated by the maximal ideal. -/
theorem socle_eq_torsionBySet_maximalIdeal :
    TauCeti.socle R M = Submodule.torsionBySet R M (maximalIdeal R) := by
  apply le_antisymm
  · refine TauCeti.socle_le fun S hS ↦ ?_
    have : IsSimpleModule R S := hS
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
    have h𝔪_eq : 𝔪 = maximalIdeal R := eq_maximalIdeal h𝔪
    intro x hxS
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨a, ha⟩
    have ha' : a • (⟨x, hxS⟩ : S) = 0 := by
      apply e.injective
      rw [map_smul, map_zero]
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e ⟨x, hxS⟩)
      rw [← hb, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem, h𝔪_eq]
      exact Ideal.mul_mem_right b _ ha
    exact congrArg Subtype.val ha'
  · rw [TauCeti.le_socle_iff_isSemisimpleModule]
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
    have htor : Module.IsTorsionBySet R (Submodule.torsionBySet R M (maximalIdeal R))
        (maximalIdeal R) := Submodule.torsionBySet_isTorsionBySet (R := R) (M := M) (maximalIdeal R)
    have hss : IsSemisimpleModule (R ⧸ maximalIdeal R)
        (Submodule.torsionBySet R M (maximalIdeal R)) := inferInstance
    exact htor.isSemisimpleModule_iff.mp hss

/-- Over a commutative local ring `R`, if every element of `M` is annihilated by a power of
`maximalIdeal R`, then `Submodule.torsionBySet R M (maximalIdeal R)` is essential in `M`. -/
theorem isEssential_torsionBySet_maximalIdeal
    (hM : ∀ x : M, x ∈ (maximalIdeal R).primaryComponent M) :
    TauCeti.IsEssential (Submodule.torsionBySet R M (maximalIdeal R)) :=
  TauCeti.isEssential_torsionBySet_of_mem_primaryComponent hM

/-- Over a commutative local ring `R`, if every element of `M` is annihilated by a power of
`maximalIdeal R`, then `TauCeti.socle R M` is essential in `M`. -/
theorem isEssential_socle_of_mem_primaryComponent
    (hM : ∀ x : M, x ∈ (maximalIdeal R).primaryComponent M) :
    TauCeti.IsEssential (TauCeti.socle R M) := by
  rw [socle_eq_torsionBySet_maximalIdeal]
  exact isEssential_torsionBySet_maximalIdeal hM

end Socle

end IsLocalRing

namespace IsArtinian

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type w} [AddCommGroup M] [Module R M]
  [IsArtinian R M]

/-- Every element of an Artinian module over an arbitrary commutative local ring `R` lies in
`(maximalIdeal R).primaryComponent M` (no Noetherian assumption on `R` is needed). -/
theorem mem_primaryComponent_maximalIdeal (x : M) :
    x ∈ (maximalIdeal R).primaryComponent M := by
  by_cases hx : x = 0
  · rw [hx]
    exact Submodule.zero_mem _
  let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M x
  let J : Ideal R := LinearMap.ker f
  have hJ_ne_top : J ≠ ⊤ := Ideal.ne_top_iff_one _ |>.mpr fun h1 ↦ hx (by simpa [J, f] using h1)
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  have : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hinj : Function.Injective ((LinearMap.range f).subtype ∘ₗ f.quotKerEquivRange.toLinearMap) :=
    (LinearMap.range f).injective_subtype.comp f.quotKerEquivRange.injective
  have : IsArtinianRing (R ⧸ J) := isArtinian_of_tower R (isArtinian_of_injective _ hinj)
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson (R ⧸ J)
  rw [ringJacobson_eq_maximalIdeal (R ⧸ J),
    ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, Ideal.zero_eq_bot] at hn
  refine ((maximalIdeal R).primaryComponent_mem M x).mpr ⟨n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff]
  rintro ⟨r, hr⟩
  have hmem : Ideal.Quotient.mk J r ∈ (⊥ : Ideal (R ⧸ J)) :=
    hn ▸ Ideal.mem_map_of_mem (Ideal.Quotient.mk J) hr
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hmem)

variable (R M) in
/-- For any Artinian module `M` over a commutative local ring `R`, the `(maximalIdeal R)`-primary
component of `M` is `⊤`. -/
@[simp]
theorem primaryComponent_maximalIdeal_eq_top :
    (maximalIdeal R).primaryComponent M = ⊤ :=
  Submodule.eq_top_iff'.mpr mem_primaryComponent_maximalIdeal

/-- In any Artinian module `M` over a commutative local ring `R`, the submodule
`Submodule.torsionBySet R M (maximalIdeal R)` is essential. -/
theorem isEssential_torsionBySet_maximalIdeal :
    TauCeti.IsEssential (Submodule.torsionBySet R M (maximalIdeal R)) :=
  IsLocalRing.isEssential_torsionBySet_maximalIdeal mem_primaryComponent_maximalIdeal

/-- In any Artinian module `M` over a commutative local ring `R`, the `(maximalIdeal R)`-socle
`Submodule.torsionBySet R M (maximalIdeal R)` is finite-dimensional over `R ⧸ maximalIdeal R`. -/
instance finite_quotient_maximalIdeal_torsionBySet :
    Module.Finite (R ⧸ maximalIdeal R) (Submodule.torsionBySet R M (maximalIdeal R)) := by
  classical
  let S := Submodule.torsionBySet R M (maximalIdeal R)
  let K := R ⧸ maximalIdeal R
  let _ : Field K := Ideal.Quotient.field (maximalIdeal R)
  have : IsArtinian K S := isArtinian_of_tower R (inferInstance : IsArtinian R S)
  let b := Module.Free.chooseBasis K S
  have : Finite (Module.Free.ChooseBasisIndex K S) :=
    WellFoundedLT.finite_of_iSupIndep b.linearIndependent.iSupIndep_span_singleton fun i ↦
      mt Submodule.span_singleton_eq_bot.mp (b.ne_zero i)
  exact Module.Finite.of_basis b

/-- In any Artinian module `M` over a commutative local ring `R`, the `(maximalIdeal R)`-socle
`Submodule.torsionBySet R M (maximalIdeal R)` is `R`-linearly isomorphic to a finite direct power
`Fin n → ResidueField R`. -/
theorem exists_linearEquiv_pi_residueField_torsionBySet_maximalIdeal :
    ∃ n : ℕ,
      Nonempty (Submodule.torsionBySet R M (maximalIdeal R) ≃ₗ[R] (Fin n → ResidueField R)) := by
  classical
  let S := Submodule.torsionBySet R M (maximalIdeal R)
  let K := R ⧸ maximalIdeal R
  let _ : Field K := Ideal.Quotient.field (maximalIdeal R)
  let b := Module.Free.chooseBasis K S
  let _ : Fintype (Module.Free.ChooseBasisIndex K S) := Fintype.ofFinite _
  let n := Fintype.card (Module.Free.ChooseBasisIndex K S)
  let eK : S ≃ₗ[R] (Fin n → K) :=
    (b.equivFun.trans (LinearEquiv.funCongrLeft K K (Fintype.equivFin _).symm)).restrictScalars R
  exact ⟨n, ⟨eK.trans (LinearEquiv.piCongrRight fun _ ↦
    TauCeti.quotientEquivResidueField (maximalIdeal.isMaximal R))⟩⟩

end IsArtinian

namespace TauCeti

section FiniteCogeneration

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {M : Type w} [AddCommGroup M] [Module R M] [IsArtinian R M]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R] [Module.Injective R E]

/-- **Finite cogeneration of Artinian modules over any local ring.** If `M` is an Artinian module
over a commutative local ring `R` and `E` is an injective `R`-module receiving an injective
`R`-linear map from `ResidueField R`, then `M` embeds `R`-linearly into `Fin n → E` for some
`n : ℕ`. Neither Noetherianness of `R` nor essentiality of `ι` is required. -/
theorem exists_injective_pi_of_isArtinian {ι : ResidueField R →ₗ[R] E}
    (hι : Function.Injective ι) :
    ∃ (n : ℕ) (j : M →ₗ[R] (Fin n → E)), Function.Injective j := by
  let S := Submodule.torsionBySet R M (maximalIdeal R)
  obtain ⟨n, ⟨eR⟩⟩ :=
    IsArtinian.exists_linearEquiv_pi_residueField_torsionBySet_maximalIdeal (R := R) (M := M)
  let embPi : (Fin n → ResidueField R) →ₗ[R] (Fin n → E) :=
    LinearMap.pi fun i ↦ ι ∘ₗ LinearMap.proj i
  have hembPi : Function.Injective embPi := fun u v huv ↦ funext fun i ↦ hι (congrFun huv i)
  obtain ⟨j, hj⟩ :=
    Module.Injective.extension_property R (Fin n → E) S M S.subtype S.injective_subtype
      (embPi ∘ₗ eR.toLinearMap)
  have hess : IsEssential (LinearMap.range S.subtype) := by
    rw [Submodule.range_subtype]
    exact IsArtinian.isEssential_torsionBySet_maximalIdeal
  refine ⟨n, j, hess.injective_of_injective_comp ?_⟩
  rw [hj]
  exact hembPi.comp eR.injective

end FiniteCogeneration

end TauCeti

/-! ### 2. Submodule lattice, endomorphism ring, and invariants over the adic completion -/

namespace TauCeti.AdicCompletion

section SubmoduleLattice

variable {R : Type u} [CommRing R] {I : Ideal R}
  {M : Type w} [AddCommGroup M] [Module R M]
  (hM : ∀ x : M, x ∈ I.primaryComponent M)

/-- For an `I`-power-torsion `R`-module `M`, an element `x : M` is annihilated by the `n`-th power
of `I.map (algebraMap R (AdicCompletion I R))` under the canonical completion action if and only if
`x` is annihilated by `I ^ n`. -/
theorem mem_torsionBySet_map_algebraMap_pow_iff (n : ℕ) (x : M) :
    let _ := torsionModule hM
    x ∈ Submodule.torsionBySet (_root_.AdicCompletion I R) M
      ↑((I.map (algebraMap R (_root_.AdicCompletion I R))) ^ n) ↔
      x ∈ Submodule.torsionBySet R M ↑(I ^ n) := by
  intro _
  constructor
  · intro hx
    rw [Submodule.mem_torsionBySet_iff] at hx ⊢
    rintro ⟨r, hr⟩
    have hrmem : algebraMap R (_root_.AdicCompletion I R) r ∈
        (I.map (algebraMap R (_root_.AdicCompletion I R))) ^ n := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hr
    simpa only [algebraMap_smul] using hx ⟨_, hrmem⟩
  · intro hx
    have hle : (I ^ n).map (algebraMap R (_root_.AdicCompletion I R)) ≤
        Ideal.torsionOf (_root_.AdicCompletion I R) M x := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, Ideal.mem_torsionOf_iff, algebraMap_smul]
      exact (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨r, hr⟩
    rw [Ideal.map_pow] at hle
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨a, ha⟩
    exact (Ideal.mem_torsionOf_iff _ _).mp (hle ha)

/-- Under the canonical completion action on an `I`-power-torsion `R`-module `M`, every element of
`M` lies in the primary component of `I.map (algebraMap R (AdicCompletion I R))`. -/
theorem mem_primaryComponent_map_algebraMap (x : M) :
    let _ := torsionModule hM
    x ∈ (I.map (algebraMap R (_root_.AdicCompletion I R))).primaryComponent M := by
  intro _
  obtain ⟨n, hn⟩ := (I.primaryComponent_mem M x).mp (hM x)
  exact ((I.map (algebraMap R (_root_.AdicCompletion I R))).primaryComponent_mem M x).mpr
    ⟨n, (mem_torsionBySet_map_algebraMap_pow_iff hM n x).mpr hn⟩

/-- Restriction of scalars identifies the submodule lattice of an `I`-power-torsion module `M` over
`AdicCompletion I R` with its submodule lattice over `R`. -/
def torsionSubmoduleOrderIso :
    let _ := torsionModule hM
    Submodule (_root_.AdicCompletion I R) M ≃o Submodule R M :=
  let _ := torsionModule hM
  { toFun := Submodule.restrictScalars R
    invFun := fun N ↦
      { carrier := N
        add_mem' := N.add_mem
        zero_mem' := N.zero_mem
        smul_mem' := fun a {x} hx ↦ by
          obtain ⟨n, hn⟩ := (I.primaryComponent_mem M x).mp (hM x)
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (_root_.AdicCompletion.evalₐ I n a)
          rw [a.torsion_smul_eq hM x r hn hr.symm]
          exact N.smul_mem r hx }
    left_inv := fun _ ↦ Submodule.ext fun _ ↦ Iff.rfl
    right_inv := fun _ ↦ Submodule.ext fun _ ↦ Iff.rfl
    map_rel_iff' := Iff.rfl }

/-- Forward application of `TauCeti.AdicCompletion.torsionSubmoduleOrderIso` is
`Submodule.restrictScalars R`. -/
@[simp]
theorem torsionSubmoduleOrderIso_apply
    (N : let _ := torsionModule hM; Submodule (_root_.AdicCompletion I R) M) :
    let _ := torsionModule hM
    torsionSubmoduleOrderIso hM N = N.restrictScalars R := by rfl

/-- Membership in `(torsionSubmoduleOrderIso hM).symm N` coincides with membership in `N`. -/
@[simp]
theorem mem_torsionSubmoduleOrderIso_symm_iff (N : Submodule R M) (x : M) :
    let _ := torsionModule hM
    x ∈ (torsionSubmoduleOrderIso hM).symm N ↔ x ∈ N := by rfl

/-- Underlying carrier set of `(torsionSubmoduleOrderIso hM).symm N` equals that of `N`. -/
@[simp]
theorem coe_torsionSubmoduleOrderIso_symm (N : Submodule R M) :
    let _ := torsionModule hM
    (((torsionSubmoduleOrderIso hM).symm N : Submodule (_root_.AdicCompletion I R) M) : Set M) =
      N := by rfl

/-- Restriction of scalars identifies the endomorphism ring of an `I`-power-torsion module `M` over
`AdicCompletion I R` with its endomorphism ring over `R`. -/
def torsionEndRingEquiv :
    let _ := torsionModule hM
    Module.End (_root_.AdicCompletion I R) M ≃+* Module.End R M :=
  let _ := torsionModule hM
  { toFun := fun f ↦ f.restrictScalars R
    invFun := fun f ↦
      { toFun := f
        map_add' := f.map_add
        map_smul' := f.map_adicCompletion_smul hM hM }
    left_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
    right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

/-- Explicit characterization of `torsionEndRingEquiv` via restriction of scalars. -/
theorem torsionEndRingEquiv_def
    (f : let _ := torsionModule hM; Module.End (_root_.AdicCompletion I R) M) :
    let _ := torsionModule hM
    torsionEndRingEquiv hM f = f.restrictScalars R := by rfl

/-- Forward evaluation of `TauCeti.AdicCompletion.torsionEndRingEquiv` preserves function values. -/
@[simp, grind =]
theorem torsionEndRingEquiv_apply
    (f : let _ := torsionModule hM; Module.End (_root_.AdicCompletion I R) M) (x : M) :
    torsionEndRingEquiv hM f x = f x := by rfl

/-- Inverse evaluation of `TauCeti.AdicCompletion.torsionEndRingEquiv` preserves function values. -/
@[simp, grind =]
theorem torsionEndRingEquiv_symm_apply (f : Module.End R M) (x : M) :
    (torsionEndRingEquiv hM).symm f x = f x := by rfl

/-- An `I`-power-torsion `R`-module `M` is Artinian over `AdicCompletion I R` if and only if it is
Artinian over `R`. -/
theorem isArtinian_adicCompletion_iff :
    let _ := torsionModule hM
    IsArtinian (_root_.AdicCompletion I R) M ↔ IsArtinian R M := by
  intro _
  exact ⟨fun _ ↦ (torsionSubmoduleOrderIso hM).symm.toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (torsionSubmoduleOrderIso hM).toOrderEmbedding.wellFoundedLT⟩

/-- An `I`-power-torsion `R`-module `M` is Noetherian over `AdicCompletion I R` if and only if it
is Noetherian over `R`. -/
theorem isNoetherian_adicCompletion_iff :
    let _ := torsionModule hM
    IsNoetherian (_root_.AdicCompletion I R) M ↔ IsNoetherian R M := by
  intro _
  rw [isNoetherian_iff, isNoetherian_iff]
  exact ⟨fun _ ↦ (torsionSubmoduleOrderIso hM).symm.dual.toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (torsionSubmoduleOrderIso hM).dual.toOrderEmbedding.wellFoundedLT⟩

/-- An `I`-power-torsion `R`-module `M` has finite length over `AdicCompletion I R` if and only if
it has finite length over `R`. -/
theorem isFiniteLength_adicCompletion_iff :
    let _ := torsionModule hM
    IsFiniteLength (_root_.AdicCompletion I R) M ↔ IsFiniteLength R M := by
  intro _
  have h1 : IsNoetherian (_root_.AdicCompletion I R) M ↔ IsNoetherian R M :=
    isNoetherian_adicCompletion_iff hM
  have h2 : IsArtinian (_root_.AdicCompletion I R) M ↔ IsArtinian R M :=
    isArtinian_adicCompletion_iff hM
  rw [isFiniteLength_iff_isNoetherian_isArtinian, isFiniteLength_iff_isNoetherian_isArtinian,
    h1, h2]

/-- The length of an `I`-power-torsion `R`-module `M` over `AdicCompletion I R` equals its length
over `R`. -/
theorem length_adicCompletion_eq :
    let _ := torsionModule hM
    Module.length (_root_.AdicCompletion I R) M = Module.length R M := by
  intro _
  rw [Module.length, Module.length, WithBot.unbot_inj]
  exact Order.krullDim_eq_of_orderIso (torsionSubmoduleOrderIso hM)

/-- For a submodule `N` of an `I`-power-torsion module `M` over `AdicCompletion I R`, its
restriction of scalars `N.restrictScalars R` is essential over `R` if and only if `N` is essential
over `AdicCompletion I R`. -/
theorem isEssential_restrictScalars_iff
    (N : let _ := torsionModule hM; Submodule (_root_.AdicCompletion I R) M) :
    let _ := torsionModule hM
    IsEssential (N.restrictScalars R) ↔ IsEssential N := by
  intro _
  let e := torsionSubmoduleOrderIso hM
  have heN : e N = N.restrictScalars R := rfl
  rw [isEssential_iff, isEssential_iff]
  constructor
  · intro h K hK
    apply e.injective
    rw [map_bot]
    exact h (e K) (by rw [← heN, ← e.map_inf, hK, map_bot])
  · intro h K hK
    simpa using congrArg e (h (e.symm K) (by
      apply e.injective
      simpa [e, ← OrderIso.map_inf] using hK))

/-- The completion-submodule `(torsionSubmoduleOrderIso hM).symm N` is essential over
`AdicCompletion I R` if and only if `N` is essential over `R`. -/
@[simp]
theorem isEssential_torsionSubmoduleOrderIso_symm_iff (N : Submodule R M) :
    let _ := torsionModule hM
    IsEssential ((torsionSubmoduleOrderIso hM).symm N) ↔ IsEssential N := by
  intro _
  exact (isEssential_restrictScalars_iff hM ((torsionSubmoduleOrderIso hM).symm N)).symm

/-- An `I`-power-torsion `R`-module `M` is indecomposable over `AdicCompletion I R` if and only if
it is indecomposable over `R`. -/
theorem isIndecomposableModule_adicCompletion_iff :
    let _ := torsionModule hM
    IsIndecomposableModule (_root_.AdicCompletion I R) M ↔ IsIndecomposableModule R M := by
  intro _
  let e := torsionSubmoduleOrderIso hM
  rw [isIndecomposableModule_iff_nontrivial_and_forall_isCompl,
    isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
  refine and_congr_right fun _ ↦ ⟨fun h N P hNP ↦ ?_, fun h N P hNP ↦ ?_⟩
  · rcases h (e.symm N) (e.symm P) (e.symm.isCompl hNP) with hN | hP
    · exact Or.inl (by simpa using congrArg e hN)
    · exact Or.inr (by simpa using congrArg e hP)
  · rcases h (e N) (e P) (e.isCompl hNP) with hN | hP
    · exact Or.inl (e.injective (by simpa using hN))
    · exact Or.inr (e.injective (by simpa using hP))

end SubmoduleLattice

section RestrictScalars

variable {R : Type u} [CommRing R] {I : Ideal R}
  {M : Type w} [AddCommGroup M] [Module R M]
  {N : Type v} [AddCommGroup N] [Module R N]
  (hM : ∀ x : M, x ∈ I.primaryComponent M)
  (hN : ∀ y : N, y ∈ I.primaryComponent N)

/-- Restriction of scalars upgrades `TauCeti.AdicCompletion.torsionRestrictScalarsEquiv` to an
`AdicCompletion I R`-linear equivalence between completion-linear maps and `R`-linear maps on
`I`-power-torsion modules `M` and `N`. -/
def torsionRestrictScalarsLinearEquiv :
    let _ := torsionModule hM
    let _ := torsionModule hN
    (M →ₗ[_root_.AdicCompletion I R] N) ≃ₗ[_root_.AdicCompletion I R] (M →ₗ[R] N) :=
  let _ := torsionModule hM
  let _ := torsionModule hN
  { toEquiv := (torsionRestrictScalarsEquiv hM hN).toEquiv
    map_add' := (torsionRestrictScalarsEquiv hM hN).map_add
    map_smul' := fun a f ↦ LinearMap.ext fun x ↦ by
      change torsionRestrictScalarsEquiv hM hN (a • f) x =
        a • torsionRestrictScalarsEquiv hM hN f x
      simp }

/-- Forward evaluation of `TauCeti.AdicCompletion.torsionRestrictScalarsLinearEquiv` preserves
function values. -/
@[simp, grind =]
theorem torsionRestrictScalarsLinearEquiv_apply
    (f : let _ := torsionModule hM; let _ := torsionModule hN;
      M →ₗ[_root_.AdicCompletion I R] N) (x : M) :
    torsionRestrictScalarsLinearEquiv hM hN f x = f x :=
  torsionRestrictScalarsEquiv_apply hM hN f x

/-- Inverse evaluation of `TauCeti.AdicCompletion.torsionRestrictScalarsLinearEquiv` preserves
function values. -/
@[simp, grind =]
theorem torsionRestrictScalarsLinearEquiv_symm_apply (f : M →ₗ[R] N) (x : M) :
    (torsionRestrictScalarsLinearEquiv hM hN).symm f x = f x :=
  torsionRestrictScalarsEquiv_symm_apply hM hN f x

end RestrictScalars

end TauCeti.AdicCompletion

/-! ### 3. Smallness and descent of the residue-field injective hull -/

namespace AdicCompletion

section Small

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- If an `R`-module `M` is `v`-small, then its `I`-adic completion `AdicCompletion I M` is also
`v`-small; in particular `[Small.{v} R]` makes `AdicCompletion I R` `v`-small. -/
instance small {M : Type w} [AddCommGroup M] [Module R M] [Small.{v} M] :
    Small.{v} (AdicCompletion I M) := by
  have hq (n : ℕ) : Small.{v} (M ⧸ (I ^ n • ⊤ : Submodule R M)) :=
    small_of_surjective (Submodule.Quotient.mk_surjective _)
  let target : Type v :=
    ∀ n : ULift.{v} ℕ, Shrink.{v} (M ⧸ (I ^ n.down • ⊤ : Submodule R M))
  let f : AdicCompletion I M → target := fun x n ↦ equivShrink _ (x.val n.down)
  refine small_of_injective (β := target) (f := f) fun x y hxy ↦ ?_
  ext k
  exact (equivShrink _).injective (congrFun hxy (ULift.up k))

end Small

section ResidueField

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The canonical ring isomorphism between the residue field of a Noetherian local ring `R` and the
residue field of its `(maximalIdeal R)`-adic completion. -/
def residueFieldEquiv :
    ResidueField R ≃+* ResidueField (AdicCompletion (maximalIdeal R) R) :=
  RingEquiv.ofBijective
    (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)))
    (residueField_map_bijective R)

/-- Explicit characterization of `AdicCompletion.residueFieldEquiv` as `ResidueField.map` of
`algebraMap`. -/
theorem residueFieldEquiv_def (c : ResidueField R) :
    residueFieldEquiv R c =
      ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) c := by rfl

variable {R}

/-- `AdicCompletion.residueFieldEquiv R` sends `IsLocalRing.residue R r` to the residue class of
`algebraMap R (AdicCompletion (maximalIdeal R) R) r`. -/
@[simp, grind =]
theorem residueFieldEquiv_residue (r : R) :
    residueFieldEquiv R (residue R r) =
      residue (AdicCompletion (maximalIdeal R) R)
        (algebraMap R (AdicCompletion (maximalIdeal R) R) r) := by rfl

/-- Applying `(AdicCompletion.residueFieldEquiv R).symm` to the residue class of
`algebraMap R (AdicCompletion (maximalIdeal R) R) r` recovers `IsLocalRing.residue R r`. -/
@[simp, grind =]
theorem residueFieldEquiv_symm_residue_algebraMap (r : R) :
    (residueFieldEquiv R).symm
      (residue (AdicCompletion (maximalIdeal R) R)
        (algebraMap R (AdicCompletion (maximalIdeal R) R) r)) = residue R r :=
  (residueFieldEquiv R).symm_apply_eq.mpr (residueFieldEquiv_residue r).symm

/-- Over a commutative Noetherian local ring `R`, applying
`(AdicCompletion.residueFieldEquiv R).symm` to the residue class of
`AdicCompletion.of (maximalIdeal R) R r` recovers `IsLocalRing.residue R r`. -/
theorem residueFieldEquiv_symm_residue_of (r : R) :
    (residueFieldEquiv R).symm
      (residue (AdicCompletion (maximalIdeal R) R)
        (of (maximalIdeal R) R r)) = residue R r :=
  residueFieldEquiv_symm_residue_algebraMap r

end ResidueField

end AdicCompletion

namespace TauCeti.IsInjectiveEnvelope

section CompletionDescent

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E]
  {ι : ResidueField R →ₗ[R] E}

/-- Given an injective hull `ι : ResidueField R →ₗ[R] E` over a Noetherian local ring `R`,
transporting `ι` across `(AdicCompletion.residueFieldEquiv R).symm` defines a canonical
`AdicCompletion (maximalIdeal R) R`-linear embedding of the completed residue field into `E`. -/
def adicCompletionResidueFieldMap (hι : IsInjectiveEnvelope ι) :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    ResidueField (_root_.AdicCompletion (maximalIdeal R) R) →ₗ[
      _root_.AdicCompletion (maximalIdeal R) R] E :=
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  { toFun := fun c ↦ ι ((_root_.AdicCompletion.residueFieldEquiv R).symm c)
    map_add' := fun c₁ c₂ ↦ by simp
    map_smul' := fun a c ↦ by
      obtain ⟨u, hu⟩ :=
        (_root_.AdicCompletion.residueFieldEquiv R).surjective
          (residue (_root_.AdicCompletion (maximalIdeal R) R) a)
      obtain ⟨r, rfl⟩ := residue_surjective u
      obtain ⟨v, rfl⟩ := (_root_.AdicCompletion.residueFieldEquiv R).surjective c
      obtain ⟨s, rfl⟩ := residue_surjective v
      have ha_mem : a - algebraMap R (_root_.AdicCompletion (maximalIdeal R) R) r ∈
          maximalIdeal (_root_.AdicCompletion (maximalIdeal R) R) := by
        rw [← residue_eq_zero_iff, map_sub, ← hu,
          _root_.AdicCompletion.residueFieldEquiv_residue, sub_self]
      have hs_torR : ι (residue R s) ∈ Submodule.torsionBySet R E ↑(maximalIdeal R ^ 1) := by
        rw [pow_one, Submodule.mem_torsionBySet_iff]
        rintro ⟨m, hm⟩
        rw [← map_smul, Algebra.smul_def, ResidueField.algebraMap_eq,
          (residue_eq_zero_iff m).mpr hm, zero_mul, map_zero]
      have hs_torRhat : ι (residue R s) ∈
          Submodule.torsionBySet (_root_.AdicCompletion (maximalIdeal R) R) E
            ↑(maximalIdeal (_root_.AdicCompletion (maximalIdeal R) R) ^ 1) := by
        rw [_root_.AdicCompletion.maximalIdeal_eq_map]
        exact (AdicCompletion.mem_torsionBySet_map_algebraMap_pow_iff
          hι.mem_primaryComponent 1 _).mpr hs_torR
      have ha_mem' : a - algebraMap R (_root_.AdicCompletion (maximalIdeal R) R) r ∈
          maximalIdeal (_root_.AdicCompletion (maximalIdeal R) R) ^ 1 := by rwa [pow_one]
      have hkill :
          (a - algebraMap R (_root_.AdicCompletion (maximalIdeal R) R) r) • ι (residue R s) = 0 :=
        (Submodule.mem_torsionBySet_iff _ _).mp hs_torRhat ⟨_, ha_mem'⟩
      have hsmulE : a • ι (residue R s) = r • ι (residue R s) := by
        rw [sub_smul, algebraMap_smul, sub_eq_zero] at hkill
        exact hkill
      have hac : a • _root_.AdicCompletion.residueFieldEquiv R (residue R s) =
          _root_.AdicCompletion.residueFieldEquiv R (residue R (r * s)) := by
        rw [Algebra.smul_def, ResidueField.algebraMap_eq, ← hu, map_mul, ← map_mul]
      simp only [RingHom.id_apply, hac, RingEquiv.symm_apply_apply, hsmulE, ← map_smul]
      rw [Algebra.smul_def, ResidueField.algebraMap_eq, map_mul] }

/-- Evaluation of `adicCompletionResidueFieldMap` on a completed residue-field element `c`. -/
@[simp, grind =]
theorem adicCompletionResidueFieldMap_apply (hι : IsInjectiveEnvelope ι)
    (c : ResidueField (_root_.AdicCompletion (maximalIdeal R) R)) :
    hι.adicCompletionResidueFieldMap c =
      ι ((_root_.AdicCompletion.residueFieldEquiv R).symm c) := by rfl

/-- Applying `adicCompletionResidueFieldMap` after `AdicCompletion.residueFieldEquiv R` recovers
`ι`. -/
theorem adicCompletionResidueFieldMap_equiv_apply (hι : IsInjectiveEnvelope ι)
    (x : ResidueField R) :
    hι.adicCompletionResidueFieldMap (_root_.AdicCompletion.residueFieldEquiv R x) = ι x := by
  simp

/-- Restricting the range of `hι.adicCompletionResidueFieldMap` to `R` recovers the range of `ι`. -/
theorem restrictScalars_range_adicCompletionResidueFieldMap (hι : IsInjectiveEnvelope ι) :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    (LinearMap.range hι.adicCompletionResidueFieldMap).restrictScalars R = LinearMap.range ι := by
  intro _
  ext y
  simp only [Submodule.restrictScalars_mem, LinearMap.mem_range,
    adicCompletionResidueFieldMap_apply]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨_, hc⟩,
    fun ⟨x, hx⟩ ↦ ⟨_root_.AdicCompletion.residueFieldEquiv R x, by simpa using hx⟩⟩

variable [Small.{v} R]

/-- **Injectivity of the residue-field hull over the completion.** Let `R` be a Noetherian local
ring and `ι : ResidueField R →ₗ[R] E` an injective hull of its residue field. Equipped with its
canonical `(maximalIdeal R)`-adic completion action, `E` is an injective module over
`AdicCompletion (maximalIdeal R) R`. -/
theorem moduleInjective_adicCompletion (hι : IsInjectiveEnvelope ι) :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    Module.Injective (_root_.AdicCompletion (maximalIdeal R) R) E := by
  intro _
  have := hι.moduleInjective
  let Rhat := _root_.AdicCompletion (maximalIdeal R) R
  let mhat := maximalIdeal Rhat
  refine Module.Baer.injective fun J g ↦ ?_
  have hmemRhat (x : E) : x ∈ mhat.primaryComponent E := by
    rw [show mhat = (maximalIdeal R).map (algebraMap R Rhat) from
      _root_.AdicCompletion.maximalIdeal_eq_map]
    exact AdicCompletion.mem_primaryComponent_map_algebraMap hι.mem_primaryComponent x
  obtain ⟨n, hn⟩ :=
    mhat.exists_forall_mem_torsionBySet_pow_of_mem_primaryComponent g fun y ↦ hmemRhat (g y)
  obtain ⟨k, hk⟩ := mhat.exists_pow_inf_eq_pow_smul J
  let m := n + k
  have hvanish {y : J} (hy : (y : Rhat) ∈ mhat ^ m) : g y = 0 := by
    have hsmul_le : mhat ^ n • J ≤ (LinearMap.ker g).map J.subtype := by
      refine Submodule.smul_le.mpr fun a ha z hz ↦ ?_
      refine ⟨a • ⟨z, hz⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      rw [map_smul]
      exact (Submodule.mem_torsionBySet_iff _ _).mp (hn ⟨z, hz⟩) ⟨a, ha⟩
    have hmem_inf : (y : Rhat) ∈ mhat ^ m • (⊤ : Ideal Rhat) ⊓ J := by
      rw [smul_eq_mul, Ideal.mul_top]
      exact ⟨hy, y.prop⟩
    rw [hk m (Nat.le_add_left k n), show m - k = n by omega] at hmem_inf
    obtain ⟨y', hy'ker, hy'eq⟩ :=
      hsmul_le (Submodule.smul_mono le_rfl inf_le_right hmem_inf)
    exact J.injective_subtype hy'eq ▸ hy'ker
  let π : Rhat →ₗ[Rhat] Rhat ⧸ (mhat ^ m) := (mhat ^ m).mkQ
  let φ : J →ₗ[Rhat] Rhat ⧸ (mhat ^ m) := π ∘ₗ J.subtype
  have hker_le : LinearMap.ker φ ≤ LinearMap.ker g := fun y hy ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hy
    exact hvanish hy
  let g₀ : LinearMap.range φ →ₗ[Rhat] E :=
    (LinearMap.ker φ).liftQ g hker_le ∘ₗ (LinearMap.quotKerEquivRange φ).symm.toLinearMap
  have hg₀ (y : J) : g₀ (φ.rangeRestrict y) = g y := by
    have hsymm : (LinearMap.quotKerEquivRange φ).symm (φ.rangeRestrict y) =
        (LinearMap.ker φ).mkQ y :=
      (LinearMap.quotKerEquivRange φ).symm_apply_eq.mpr rfl
    simp [g₀, hsymm]
  let P : Submodule R (Rhat ⧸ (mhat ^ m)) := (LinearMap.range φ).restrictScalars R
  obtain ⟨h₀, hh₀⟩ :=
    Module.Injective.extension_property R E P (Rhat ⧸ (mhat ^ m)) P.subtype P.injective_subtype
      (g₀.restrictScalars R)
  let hR : Rhat →ₗ[R] E := h₀ ∘ₗ (π.restrictScalars R)
  have hhR_smul (a z : Rhat) : hR (a * z) = a • hR z := by
    obtain ⟨r, hr⟩ :=
      _root_.AdicCompletion.exists_sub_algebraMap_mem_map_pow
        (maximalIdeal R).fg_of_isNoetherianRing m a
    have har : a - algebraMap R Rhat r ∈ mhat ^ m := by
      rw [show mhat = (maximalIdeal R).map (algebraMap R Rhat) from
        _root_.AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
      exact hr
    have hπ : π (a * z) = r • π z := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R Rhat (Rhat ⧸ (mhat ^ m)),
        Ideal.Quotient.algebraMap_eq]
      change Ideal.Quotient.mk (mhat ^ m) (a * z) =
        Ideal.Quotient.mk (mhat ^ m) (algebraMap R Rhat r) * Ideal.Quotient.mk (mhat ^ m) z
      rw [← map_mul, Ideal.Quotient.eq, ← sub_mul]
      exact Ideal.mul_mem_right z _ har
    have hz_torR : hR z ∈ Submodule.torsionBySet R E ↑(maximalIdeal R ^ m) := by
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨s, hs⟩
      have hs_π : s • π z = 0 := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R Rhat (Rhat ⧸ (mhat ^ m)),
          Ideal.Quotient.algebraMap_eq]
        have hsmem : algebraMap R Rhat s ∈ mhat ^ m := by
          rw [show mhat = (maximalIdeal R).map (algebraMap R Rhat) from
            _root_.AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
          exact Ideal.mem_map_of_mem _ hs
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hsmem, zero_mul]
      simp [hR, ← h₀.map_smul, hs_π]
    have hz_torRhat : hR z ∈ Submodule.torsionBySet Rhat E ↑(mhat ^ m) := by
      rw [show mhat = (maximalIdeal R).map (algebraMap R Rhat) from
        _root_.AdicCompletion.maximalIdeal_eq_map]
      exact (AdicCompletion.mem_torsionBySet_map_algebraMap_pow_iff
        hι.mem_primaryComponent m (hR z)).mpr hz_torR
    have hkill : (a - algebraMap R Rhat r) • hR z = 0 :=
      (Submodule.mem_torsionBySet_iff _ _).mp hz_torRhat ⟨_, har⟩
    have ha_smul : a • hR z = r • hR z := by
      rw [sub_smul, algebraMap_smul, sub_eq_zero] at hkill
      exact hkill
    calc
      hR (a * z) = h₀ (π (a * z)) := rfl
      _ = h₀ (r • π z) := by rw [hπ]
      _ = r • hR z := h₀.map_smul r (π z)
      _ = a • hR z := ha_smul.symm
  refine ⟨{ toFun := hR, map_add' := hR.map_add, map_smul' := hhR_smul }, fun x hx ↦ ?_⟩
  have hcomp := LinearMap.congr_fun hh₀ ⟨φ ⟨x, hx⟩, LinearMap.mem_range_self φ ⟨x, hx⟩⟩
  exact hcomp.trans (hg₀ ⟨x, hx⟩)

/-- **Descent of the residue-field injective hull to the adic completion.** Over a Noetherian local
ring `R`, any injective hull `ι : ResidueField R →ₗ[R] E` induces an injective hull
`hι.adicCompletionResidueFieldMap` over `AdicCompletion (maximalIdeal R) R`. -/
theorem isInjectiveEnvelope_adicCompletionResidueFieldMap (hι : IsInjectiveEnvelope ι) :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    IsInjectiveEnvelope hι.adicCompletionResidueFieldMap := by
  intro _
  refine
    { moduleInjective := hι.moduleInjective_adicCompletion
      injective := fun c₁ c₂ hc ↦
        (_root_.AdicCompletion.residueFieldEquiv R).symm.injective (hι.injective hc)
      isEssential_range := ?_ }
  refine (AdicCompletion.isEssential_restrictScalars_iff hι.mem_primaryComponent _).mp ?_
  have hrange : (LinearMap.range hι.adicCompletionResidueFieldMap).restrictScalars R =
      LinearMap.range ι := hι.restrictScalars_range_adicCompletionResidueFieldMap
  rw [hrange]
  exact hι.isEssential_range

/-- Canonical ring isomorphism between `AdicCompletion (maximalIdeal R) R` and the completion-linear
endomorphism ring `Module.End (AdicCompletion (maximalIdeal R) R) E` of an injective hull `E` of
`ResidueField R`. -/
def adicCompletionRingEquivEndAdicCompletion (hι : IsInjectiveEnvelope ι) :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    _root_.AdicCompletion (maximalIdeal R) R ≃+*
      Module.End (_root_.AdicCompletion (maximalIdeal R) R) E :=
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  hι.adicCompletionEquivEnd.toRingEquiv.trans
    (AdicCompletion.torsionEndRingEquiv hι.mem_primaryComponent).symm

/-- Explicit characterization of `adicCompletionRingEquivEndAdicCompletion` via
`adicCompletionEquivEnd` and `torsionEndRingEquiv`. -/
theorem adicCompletionRingEquivEndAdicCompletion_def (hι : IsInjectiveEnvelope ι)
    (a : _root_.AdicCompletion (maximalIdeal R) R) :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    hι.adicCompletionRingEquivEndAdicCompletion a =
      (AdicCompletion.torsionEndRingEquiv hι.mem_primaryComponent).symm
        (hι.adicCompletionEquivEnd a) := by rfl

/-- Forward evaluation of `adicCompletionRingEquivEndAdicCompletion` acts by the torsion completion
scalar action `a • x`. -/
@[simp, grind =]
theorem adicCompletionRingEquivEndAdicCompletion_apply (hι : IsInjectiveEnvelope ι)
    (a : _root_.AdicCompletion (maximalIdeal R) R) (x : E) :
    hι.adicCompletionRingEquivEndAdicCompletion a x =
      (let _ := AdicCompletion.torsionModule hι.mem_primaryComponent; a • x) := by
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  rw [hι.adicCompletionRingEquivEndAdicCompletion_def,
    AdicCompletion.torsionEndRingEquiv_symm_apply,
    hι.adicCompletionEquivEnd_apply hι.mem_primaryComponent a x]

/-- Inverse evaluation of `adicCompletionRingEquivEndAdicCompletion` applies
`adicCompletionEquivEnd.symm` after restricting scalars via `torsionEndRingEquiv`. -/
@[simp, grind =]
theorem adicCompletionRingEquivEndAdicCompletion_symm_apply (hι : IsInjectiveEnvelope ι)
    (φ : let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
      Module.End (_root_.AdicCompletion (maximalIdeal R) R) E) :
    hι.adicCompletionRingEquivEndAdicCompletion.symm φ =
      hι.adicCompletionEquivEnd.symm
        (AdicCompletion.torsionEndRingEquiv hι.mem_primaryComponent φ) := by rfl

/-- The injective hull `E` of the residue field of a Noetherian local ring `R` is indecomposable
over `R`. -/
theorem isIndecomposableModule (hι : IsInjectiveEnvelope ι) : IsIndecomposableModule R E := by
  have : IsLocalRing (Module.End R E) := RingEquiv.isLocalRing hι.adicCompletionEquivEnd.toRingEquiv
  exact isIndecomposableModule_of_isLocalRing_end

end CompletionDescent

end TauCeti.IsInjectiveEnvelope
