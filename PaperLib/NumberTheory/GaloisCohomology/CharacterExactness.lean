/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Module.CharacterModule
public import TauCeti.GroupTheory.Index.Exact

/-!
# Pontryagin Character Exactness, Annihilator Duality, and Nine-Term Cardinality Calculus

This module develops contravariant Pontryagin character duality with values in `ℚ ⧸ ℤ`
(`AddCircle (1 : ℚ)`) on discrete abelian groups (`CharacterModule M`) inside
`namespace GaloisCohomology.CharacterExactness`, building on
`TauCeti.Algebra.Module.CharacterModule` and `TauCeti.GroupTheory.Index.Exact`.

Because `AddCircle (1 : ℚ)` is a divisible (hence injective) abelian group whose characters
separate points of every discrete abelian group, contravariant character duality preserves and
reflects injectivity, surjectivity, bijectivity, three-term exactness, and nine-term exactness
with no finiteness assumptions. For finite abelian groups, canonical evaluation induces the
Pontryagin bidual isomorphism `bidualAddEquiv` and the double-annihilator and subgroup-order
identities, whereas on `ℤ` canonical evaluation fails to be surjective onto the discrete double
character module (`not_surjective_eval_int`).

## Main declarations

* `GaloisCohomology.CharacterExactness.dualHom`, `injective_iff_dual_surjective`,
  `surjective_iff_dual_injective`, `bijective_iff_dual_bijective`, `exact_iff_dual_exact`,
  `linearMap_exact_iff_dual_exact`: contravariant character duality and unconditional faithful
  exactness on discrete abelian groups and `R`-modules.
* `GaloisCohomology.CharacterExactness.bidualAddEquiv`, `orthogonalSubgroup`,
  `quotientDualAddEquiv`, `subgroupDualAddEquiv`, `comap_eval_orthogonal_orthogonal`,
  `orthogonal_orthogonal_eq_map_eval`, `natCard_mul_natCard_orthogonal`, `kerDualAddEquiv`:
  finite Pontryagin biduality, orthogonal annihilators, and kernel-cokernel duality.
* `GaloisCohomology.CharacterExactness.NineTermExact`, `nineTermExact_iff_dual`,
  `nineTerm_natCard_alternating`, `natCard_quotient_nsmul_eq_natCard_torsion`: nine-term
  exactness reversal, alternating cardinality identity, and finite `n`-cotorsion order.
* `GaloisCohomology.CharacterExactness.intDualAddEquiv`, `not_surjective_eval_int`,
  `nineTermExact_zmod_two_six_three`, `nineTermExact_zmod_three_six_two`: sharpness on `ℤ` and
  concrete non-vacuity witnesses on `ZMod 2`, `ZMod 3`, and `ZMod 6`.

## References

* J. S. Milne (2006), *Arithmetic Duality Theorems*, 2nd ed., BookSurge, Ch. I §4.
* J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften 323, Springer, Ch. VIII §6.
-/

public section

namespace PaperLib.GaloisCohomology.CharacterExactness

/-! ### Contravariant Character Homomorphism and Unconditional Faithful Exactness -/

section FaithfulExactness

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The contravariant Pontryagin dual homomorphism `CharacterModule B →+ CharacterModule A`
associated to an additive group homomorphism `f : A →+ B`, sending `χ` to `χ ∘ f`. -/
@[expose] def dualHom (f : A →+ B) : CharacterModule B →+ CharacterModule A :=
  (CharacterModule.dual f.toIntLinearMap).toAddMonoidHom

/-- Evaluating `dualHom f χ` at `a : A` computes `χ (f a)`. -/
@[simp]
theorem dualHom_apply (f : A →+ B) (χ : CharacterModule B) (a : A) :
    dualHom f χ a = χ (f a) :=
  rfl

/-- Contravariant character duality preserves the identity homomorphism. -/
@[simp]
theorem dualHom_id :
    dualHom (AddMonoidHom.id A) = AddMonoidHom.id (CharacterModule A) :=
  AddMonoidHom.ext fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl

/-- Contravariant character duality sends the zero homomorphism to zero. -/
@[simp]
theorem dualHom_zero :
    dualHom (0 : A →+ B) = 0 :=
  AddMonoidHom.ext fun χ ↦ DFunLike.ext _ _ fun _ ↦ map_zero χ

/-- Contravariant character duality reverses composition of homomorphisms. -/
theorem dualHom_comp (f : A →+ B) (g : B →+ C) :
    dualHom (g.comp f) = (dualHom f).comp (dualHom g) :=
  AddMonoidHom.ext fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl

/-- Contravariant character duality intertwines multiplication by `n : ℕ` with itself. -/
@[simp]
theorem dualHom_nsmul (n : ℕ) :
    dualHom (nsmulAddMonoidHom n : A →+ A) = nsmulAddMonoidHom n := by
  refine AddMonoidHom.ext fun χ ↦ DFunLike.ext _ _ fun a ↦ ?_
  rw [dualHom_apply, nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply, map_nsmul]
  rfl

/-- An additive group homomorphism `f : A →+ B` is injective if and only if its Pontryagin dual
`dualHom f : CharacterModule B →+ CharacterModule A` is surjective. -/
theorem injective_iff_dual_surjective (f : A →+ B) :
    Function.Injective f ↔ Function.Surjective (dualHom f) :=
  (CharacterModule.dual_surjective_iff_injective (f := f.toIntLinearMap)).symm

/-- An additive group homomorphism `f : A →+ B` is surjective if and only if its Pontryagin dual
`dualHom f : CharacterModule B →+ CharacterModule A` is injective. -/
theorem surjective_iff_dual_injective (f : A →+ B) :
    Function.Surjective f ↔ Function.Injective (dualHom f) :=
  (CharacterModule.dual_injective_iff_surjective (f := f.toIntLinearMap)).symm

/-- An additive group homomorphism `f : A →+ B` is bijective if and only if its Pontryagin dual
`dualHom f : CharacterModule B →+ CharacterModule A` is bijective. -/
theorem bijective_iff_dual_bijective (f : A →+ B) :
    Function.Bijective f ↔ Function.Bijective (dualHom f) :=
  (CharacterModule.dual_bijective_iff_bijective (f := f.toIntLinearMap)).symm

/-- **Faithful contravariant exactness on discrete abelian groups.** A pair of homomorphisms
`A →[f] B →[g] C` is exact at `B` if and only if the dual pair
`CharacterModule C →[dualHom g] CharacterModule B →[dualHom f] CharacterModule A` is exact at
`CharacterModule B`, with no finiteness assumptions. -/
theorem exact_iff_dual_exact (f : A →+ B) (g : B →+ C) :
    Function.Exact f g ↔ Function.Exact (dualHom g) (dualHom f) := by
  constructor
  · intro hfg ψ
    constructor
    · intro hψ
      have hker : g.ker ≤ (ψ : B →+ AddCircle (1 : ℚ)).ker := by
        intro b hb
        obtain ⟨a, rfl⟩ := (hfg b).mp hb
        have ha : dualHom f ψ a = 0 := DFunLike.congr_fun hψ a
        exact ha
      let ψbar : CharacterModule (B ⧸ g.ker) := QuotientAddGroup.lift g.ker ψ hker
      let gbar : B ⧸ g.ker →+ C := QuotientAddGroup.kerLift g
      have hgbar_inj : Function.Injective gbar := QuotientAddGroup.kerLift_injective g
      obtain ⟨χ, hχ⟩ := (injective_iff_dual_surjective gbar).mp hgbar_inj ψbar
      refine ⟨χ, DFunLike.ext _ _ fun b ↦ ?_⟩
      have hb := DFunLike.congr_fun hχ (QuotientAddGroup.mk' g.ker b)
      exact hb
    · rintro ⟨χ, rfl⟩
      refine DFunLike.ext _ _ fun a ↦ ?_
      rw [dualHom_apply, dualHom_apply, (hfg (f a)).mpr ⟨a, rfl⟩, map_zero]
      rfl
  · intro hdual b
    constructor
    · intro hgb
      suffices hq : QuotientAddGroup.mk' f.range b = 0 by
        exact (QuotientAddGroup.eq_zero_iff b).mp hq
      refine CharacterModule.eq_zero_of_character_apply fun ψbar ↦ ?_
      let ψ : CharacterModule B := dualHom (QuotientAddGroup.mk' f.range) ψbar
      have hψ0 : dualHom f ψ = 0 := by
        refine DFunLike.ext _ _ fun a ↦ ?_
        have hfa : QuotientAddGroup.mk' f.range (f a) = 0 :=
          (QuotientAddGroup.eq_zero_iff (f a)).mpr ⟨a, rfl⟩
        change ψbar (QuotientAddGroup.mk' f.range (f a)) = 0
        rw [hfa, map_zero]
      obtain ⟨χ, hχ⟩ := (hdual ψ).mp hψ0
      have hb := DFunLike.congr_fun hχ b
      change χ (g b) = ψbar (QuotientAddGroup.mk' f.range b) at hb
      rw [← hb, hgb, map_zero]
    · rintro ⟨a, rfl⟩
      refine CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_
      have h0 : dualHom f (dualHom g χ) = 0 := (hdual (dualHom g χ)).mpr ⟨χ, rfl⟩
      exact DFunLike.congr_fun h0 a

/-- **Faithful contravariant exactness of `CharacterModule.dual` for `R`-linear maps.** Over any
commutative ring `R`, `A →ₗ[R] B →ₗ[R] C` is exact if and only if
`CharacterModule.dual g` followed by `CharacterModule.dual f` is exact. -/
theorem linearMap_exact_iff_dual_exact {R : Type*} [CommRing R]
    [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    Function.Exact f g ↔ Function.Exact (CharacterModule.dual g) (CharacterModule.dual f) :=
  exact_iff_dual_exact f.toAddMonoidHom g.toAddMonoidHom

end FaithfulExactness

/-! ### Pontryagin Biduality, Orthogonal Annihilators, and Kernel–Cokernel Duality -/

section BidualAndAnnihilators

/-- Canonical evaluation embeds and surjects any finite abelian group onto its double character
module `CharacterModule (CharacterModule M)`. -/
theorem eval_bijective (M : Type*) [AddCommGroup M] [Finite M] :
    Function.Bijective
      (AddMonoidHom.eval : M →+ CharacterModule (CharacterModule M)) := by
  let f : M → CharacterModule (CharacterModule M) :=
    fun m ↦ (AddMonoidHom.eval : M →+ CharacterModule (CharacterModule M)) m
  change Function.Bijective f
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨TauCeti.CharacterModule.eval_injective M, ?_⟩
  rw [TauCeti.natCard_characterModule, TauCeti.natCard_characterModule]

/-- **Pontryagin bidual additive equivalence** `M ≃+ CharacterModule (CharacterModule M)` for a
finite abelian group `M`, induced by canonical evaluation `AddMonoidHom.eval`. -/
@[expose] noncomputable def bidualAddEquiv (M : Type*) [AddCommGroup M] [Finite M] :
    M ≃+ CharacterModule (CharacterModule M) :=
  AddEquiv.ofBijective (AddMonoidHom.eval : M →+ CharacterModule (CharacterModule M))
    (eval_bijective M)

/-- Evaluating `bidualAddEquiv M m` on a character `χ` gives `χ m`. -/
@[simp]
theorem bidualAddEquiv_apply {M : Type*} [AddCommGroup M] [Finite M]
    (m : M) (χ : CharacterModule M) :
    bidualAddEquiv M m χ = χ m :=
  rfl

/-- Evaluating any character `χ` at `(bidualAddEquiv M).symm Φ` recovers `Φ χ`. -/
@[simp]
theorem bidualAddEquiv_symm_apply_apply {M : Type*} [AddCommGroup M] [Finite M]
    (Φ : CharacterModule (CharacterModule M)) (χ : CharacterModule M) :
    χ ((bidualAddEquiv M).symm Φ) = Φ χ := by
  have h := (bidualAddEquiv M).apply_symm_apply Φ
  exact DFunLike.congr_fun h χ

variable {M : Type*} [AddCommGroup M]

/-- The **orthogonal annihilator subgroup** `U^⊥ ≤ CharacterModule M` consisting of characters
that vanish identically on `U ≤ M`. -/
@[expose] def orthogonalSubgroup (U : AddSubgroup M) : AddSubgroup (CharacterModule M) where
  carrier := {χ : CharacterModule M | ∀ u ∈ U, χ u = 0}
  zero_mem' _ _ := rfl
  add_mem' {χ₁ χ₂} h₁ h₂ u hu := by
    change χ₁ u + χ₂ u = 0
    rw [h₁ u hu, h₂ u hu, add_zero]
  neg_mem' {χ} h u hu := by
    change -(χ u) = 0
    rw [h u hu, neg_zero]

/-- Membership in `orthogonalSubgroup U` means vanishing on every element of `U`. -/
theorem mem_orthogonalSubgroup_iff {U : AddSubgroup M} {χ : CharacterModule M} :
    χ ∈ orthogonalSubgroup U ↔ ∀ u ∈ U, χ u = 0 :=
  Iff.rfl

/-- The orthogonal annihilator of the trivial subgroup `⊥` is the whole character module `⊤`. -/
@[simp]
theorem orthogonalSubgroup_bot :
    orthogonalSubgroup (⊥ : AddSubgroup M) = ⊤ := by
  ext χ
  simp only [mem_orthogonalSubgroup_iff, AddSubgroup.mem_bot, forall_eq, map_zero,
    AddSubgroup.mem_top]

/-- The orthogonal annihilator of the full group `⊤` is the zero character subgroup `⊥`. -/
@[simp]
theorem orthogonalSubgroup_top :
    orthogonalSubgroup (⊤ : AddSubgroup M) = ⊥ := by
  ext χ
  simp only [mem_orthogonalSubgroup_iff, AddSubgroup.mem_top, forall_true_left,
    AddSubgroup.mem_bot]
  refine ⟨fun h ↦ DFunLike.ext _ _ h, fun h u ↦ ?_⟩
  rw [h]
  rfl

/-- Taking orthogonal annihilators reverses subgroup inclusions. -/
theorem orthogonalSubgroup_antitone :
    Antitone (orthogonalSubgroup (M := M)) :=
  fun _ _ hUV _ hχ u hu ↦ hχ u (hUV hu)

/-- The orthogonal annihilator of a supremum of two subgroups is the intersection of their
orthogonal annihilators. -/
theorem orthogonalSubgroup_sup (U V : AddSubgroup M) :
    orthogonalSubgroup (U ⊔ V) = orthogonalSubgroup U ⊓ orthogonalSubgroup V := by
  ext χ
  simp only [mem_orthogonalSubgroup_iff, AddSubgroup.mem_inf]
  constructor
  · exact fun h ↦ ⟨fun u hu ↦ h u (AddSubgroup.mem_sup_left hu),
      fun v hv ↦ h v (AddSubgroup.mem_sup_right hv)⟩
  · rintro ⟨hU, hV⟩ m hm
    have hle : U ⊔ V ≤ (χ : M →+ AddCircle (1 : ℚ)).ker := sup_le hU hV
    exact hle hm

/-- **Quotient–annihilator duality**: characters of `M ⧸ U` correspond canonically to characters
of `M` lying in `orthogonalSubgroup U`. -/
@[expose] def quotientDualAddEquiv (U : AddSubgroup M) :
    CharacterModule (M ⧸ U) ≃+ orthogonalSubgroup U where
  toFun ψ := ⟨dualHom (QuotientAddGroup.mk' U) ψ, fun u hu ↦ by
    change ψ (QuotientAddGroup.mk' U u) = 0
    rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff u).mpr hu, map_zero]⟩
  invFun χ := QuotientAddGroup.lift U χ.1 (fun u hu ↦ χ.2 u hu)
  left_inv ψ := DFunLike.ext _ _ fun q ↦ QuotientAddGroup.induction_on q fun _ ↦ rfl
  right_inv χ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Evaluating `quotientDualAddEquiv U ψ` at `m : M` applies `ψ` to the coset of `m`. -/
@[simp]
theorem coe_quotientDualAddEquiv_apply (U : AddSubgroup M)
    (ψ : CharacterModule (M ⧸ U)) (m : M) :
    (quotientDualAddEquiv U ψ : CharacterModule M) m = ψ (m : M ⧸ U) :=
  rfl

/-- Evaluating `(quotientDualAddEquiv U).symm χ` on the coset of `m` evaluates `χ` at `m`. -/
@[simp]
theorem quotientDualAddEquiv_symm_apply_mk (U : AddSubgroup M)
    (χ : orthogonalSubgroup U) (m : M) :
    (quotientDualAddEquiv U).symm χ (m : M ⧸ U) = (χ : CharacterModule M) m :=
  rfl

/-- **Subgroup–quotient duality**: characters of `U ≤ M` identify with the quotient of
`CharacterModule M` by `orthogonalSubgroup U` via restriction along `U.subtype`. -/
@[expose] noncomputable def subgroupDualAddEquiv (U : AddSubgroup M) :
    CharacterModule U ≃+ (CharacterModule M ⧸ orthogonalSubgroup U) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (dualHom U.subtype)
    ((injective_iff_dual_surjective U.subtype).mp U.subtype_injective)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (by
      ext χ
      rw [AddMonoidHom.mem_ker, mem_orthogonalSubgroup_iff]
      exact ⟨fun h u hu ↦ DFunLike.congr_fun h ⟨u, hu⟩,
        fun h ↦ DFunLike.ext _ _ fun u ↦ h u.1 u.2⟩))

/-- The inverse of `subgroupDualAddEquiv U` sends the coset of `χ : CharacterModule M` to its
restriction to `U`. -/
@[simp]
theorem subgroupDualAddEquiv_symm_mk (U : AddSubgroup M) (χ : CharacterModule M) (u : U) :
    (subgroupDualAddEquiv U).symm (χ : CharacterModule M ⧸ orthogonalSubgroup U) u =
      χ (u : M) :=
  rfl

/-- Applying `subgroupDualAddEquiv U` to the restriction `dualHom U.subtype χ` recovers the coset
of `χ` modulo `orthogonalSubgroup U`. -/
@[simp]
theorem subgroupDualAddEquiv_dualHom_subtype (U : AddSubgroup M) (χ : CharacterModule M) :
    subgroupDualAddEquiv U (dualHom U.subtype χ) =
      (χ : CharacterModule M ⧸ orthogonalSubgroup U) := by
  apply (subgroupDualAddEquiv U).symm.injective
  rw [AddEquiv.symm_apply_apply]
  exact DFunLike.ext _ _ fun _ ↦ rfl

/-- **Double annihilator pullback law**: for every subgroup `U` of a discrete abelian group `M`,
the preimage of `orthogonalSubgroup (orthogonalSubgroup U)` under canonical evaluation equals
`U`. -/
theorem comap_eval_orthogonal_orthogonal (U : AddSubgroup M) :
    (orthogonalSubgroup (orthogonalSubgroup U)).comap
      (AddMonoidHom.eval : M →+ CharacterModule (CharacterModule M)) = U := by
  refine le_antisymm ?_ ?_
  · intro m hm
    rw [← QuotientAddGroup.eq_zero_iff]
    refine CharacterModule.eq_zero_of_character_apply fun ψ ↦ ?_
    have hψ := hm (quotientDualAddEquiv U ψ) (quotientDualAddEquiv U ψ).2
    exact hψ
  · intro u hu χ hχ
    exact hχ u hu

/-- **Finite double annihilator identity**: when `M` is finite, canonical evaluation maps `U`
onto `orthogonalSubgroup (orthogonalSubgroup U)`. -/
theorem orthogonal_orthogonal_eq_map_eval [Finite M] (U : AddSubgroup M) :
    orthogonalSubgroup (orthogonalSubgroup U) =
      U.map (AddMonoidHom.eval : M →+ CharacterModule (CharacterModule M)) := by
  let ev : M →+ CharacterModule (CharacterModule M) := AddMonoidHom.eval
  change orthogonalSubgroup (orthogonalSubgroup U) = U.map ev
  ext Φ
  obtain ⟨m, rfl⟩ : ∃ m : M, ev m = Φ := (eval_bijective M).2 Φ
  rw [AddSubgroup.mem_map]
  constructor
  · intro hΦ
    have hmU : m ∈ U := by
      rw [← comap_eval_orthogonal_orthogonal U]
      exact hΦ
    exact ⟨m, hmU, rfl⟩
  · rintro ⟨u, hu, heq⟩
    have hum : u = m := TauCeti.CharacterModule.eval_injective M heq
    rw [← hum]
    intro χ hχ
    exact hχ u hu

/-- **Lagrange–Pontryagin annihilator cardinality formula**: for any subgroup `U` of a finite
abelian group `M`, `Nat.card U * Nat.card (orthogonalSubgroup U) = Nat.card M`. -/
theorem natCard_mul_natCard_orthogonal (U : AddSubgroup M) [Finite M] :
    Nat.card U * Nat.card (orthogonalSubgroup U) = Nat.card M := by
  have hcardM : Nat.card M = Nat.card (CharacterModule M) := by
    have hb := Nat.card_congr (bidualAddEquiv M).toEquiv
    rw [TauCeti.natCard_characterModule] at hb
    exact hb
  have hcardU : Nat.card U = Nat.card (CharacterModule M ⧸ orthogonalSubgroup U) := by
    rw [← TauCeti.natCard_characterModule U]
    exact Nat.card_congr (subgroupDualAddEquiv U).toEquiv
  rw [hcardU, hcardM]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (orthogonalSubgroup U) |>.symm

/-- The kernel of `dualHom f` is the orthogonal annihilator of `f.range`. -/
theorem ker_dualHom_eq_orthogonalSubgroup_range {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) :
    (dualHom f).ker = orthogonalSubgroup f.range := by
  ext χ
  rw [AddMonoidHom.mem_ker, mem_orthogonalSubgroup_iff]
  constructor
  · rintro h _ ⟨a, rfl⟩
    exact DFunLike.congr_fun h a
  · intro h
    exact DFunLike.ext _ _ fun a ↦ h (f a) ⟨a, rfl⟩

/-- **Kernel–cokernel duality**: the kernel of `dualHom f : CharacterModule B →+ CharacterModule A`
is canonically isomorphic to the character module of the cokernel `B ⧸ f.range`. -/
@[expose] def kerDualAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    (dualHom f).ker ≃+ CharacterModule (B ⧸ f.range) where
  toFun χ := QuotientAddGroup.lift f.range χ.1 (by
    rintro _ ⟨a, rfl⟩
    exact DFunLike.congr_fun χ.2 a)
  invFun ψ := ⟨dualHom (QuotientAddGroup.mk' f.range) ψ, DFunLike.ext _ _ fun a ↦ by
    have hfa : (QuotientAddGroup.mk' f.range) (f a) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := f.range) (f a)).mpr ⟨a, rfl⟩
    change ψ ((QuotientAddGroup.mk' f.range) (f a)) = 0
    rw [hfa, map_zero]⟩
  left_inv χ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  right_inv ψ := DFunLike.ext _ _ fun q ↦ QuotientAddGroup.induction_on q fun _ ↦ rfl
  map_add' _ _ := DFunLike.ext _ _ fun q ↦ QuotientAddGroup.induction_on q fun _ ↦ rfl

/-- Evaluating `kerDualAddEquiv f χ` on the coset of `b : B` computes `χ b`. -/
@[simp]
theorem kerDualAddEquiv_apply_mk {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (χ : (dualHom f).ker) (b : B) :
    kerDualAddEquiv f χ (b : B ⧸ f.range) = (χ : CharacterModule B) b :=
  rfl

/-- Evaluating `(kerDualAddEquiv f).symm ψ` at `b : B` applies `ψ` to the coset of `b`. -/
@[simp]
theorem coe_kerDualAddEquiv_symm_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (ψ : CharacterModule (B ⧸ f.range)) (b : B) :
    ((kerDualAddEquiv f).symm ψ : CharacterModule B) b = ψ (b : B ⧸ f.range) :=
  rfl

end BidualAndAnnihilators

/-! ### Nine-Term Exact Sequence Reversal and Alternating Cardinality Calculus -/

section NineTermDuality

variable {A₀ B₀ C₀ A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
  [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
  [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]
  [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]

/-- Exactness of a nine-term sequence of discrete abelian groups
`0 → A₀ →[f₀] B₀ →[g₀] C₀ →[h₀] A₁ →[f₁] B₁ →[g₁] C₁ →[h₁] A₂ →[f₂] B₂ →[g₂] C₂ → 0`
at all nine nodes (`Injective f₀`, seven interior `Function.Exact` pairs, and `Surjective g₂`). -/
structure NineTermExact
    (f₀ : A₀ →+ B₀) (g₀ : B₀ →+ C₀) (h₀ : C₀ →+ A₁)
    (f₁ : A₁ →+ B₁) (g₁ : B₁ →+ C₁) (h₁ : C₁ →+ A₂)
    (f₂ : A₂ →+ B₂) (g₂ : B₂ →+ C₂) : Prop where
  injective_f₀ : Function.Injective f₀
  exact_f₀_g₀ : Function.Exact f₀ g₀
  exact_g₀_h₀ : Function.Exact g₀ h₀
  exact_h₀_f₁ : Function.Exact h₀ f₁
  exact_f₁_g₁ : Function.Exact f₁ g₁
  exact_g₁_h₁ : Function.Exact g₁ h₁
  exact_h₁_f₂ : Function.Exact h₁ f₂
  exact_f₂_g₂ : Function.Exact f₂ g₂
  surjective_g₂ : Function.Surjective g₂

/-- Applying `dualHom` to a nine-term exact sequence produces an exact reversed nine-term
sequence on character modules. -/
theorem NineTermExact.dual
    {f₀ : A₀ →+ B₀} {g₀ : B₀ →+ C₀} {h₀ : C₀ →+ A₁}
    {f₁ : A₁ →+ B₁} {g₁ : B₁ →+ C₁} {h₁ : C₁ →+ A₂}
    {f₂ : A₂ →+ B₂} {g₂ : B₂ →+ C₂}
    (h : NineTermExact f₀ g₀ h₀ f₁ g₁ h₁ f₂ g₂) :
    NineTermExact (dualHom g₂) (dualHom f₂) (dualHom h₁)
      (dualHom g₁) (dualHom f₁) (dualHom h₀)
      (dualHom g₀) (dualHom f₀) where
  injective_f₀ := (surjective_iff_dual_injective g₂).mp h.surjective_g₂
  exact_f₀_g₀ := (exact_iff_dual_exact f₂ g₂).mp h.exact_f₂_g₂
  exact_g₀_h₀ := (exact_iff_dual_exact h₁ f₂).mp h.exact_h₁_f₂
  exact_h₀_f₁ := (exact_iff_dual_exact g₁ h₁).mp h.exact_g₁_h₁
  exact_f₁_g₁ := (exact_iff_dual_exact f₁ g₁).mp h.exact_f₁_g₁
  exact_g₁_h₁ := (exact_iff_dual_exact h₀ f₁).mp h.exact_h₀_f₁
  exact_h₁_f₂ := (exact_iff_dual_exact g₀ h₀).mp h.exact_g₀_h₀
  exact_f₂_g₂ := (exact_iff_dual_exact f₀ g₀).mp h.exact_f₀_g₀
  surjective_g₂ := (injective_iff_dual_surjective f₀).mp h.injective_f₀

/-- Reflecting nine-term exactness from the Pontryagin dual sequence back to the original
sequence, with no finiteness assumptions. -/
theorem NineTermExact.of_dual
    {f₀ : A₀ →+ B₀} {g₀ : B₀ →+ C₀} {h₀ : C₀ →+ A₁}
    {f₁ : A₁ →+ B₁} {g₁ : B₁ →+ C₁} {h₁ : C₁ →+ A₂}
    {f₂ : A₂ →+ B₂} {g₂ : B₂ →+ C₂}
    (h : NineTermExact (dualHom g₂) (dualHom f₂) (dualHom h₁)
      (dualHom g₁) (dualHom f₁) (dualHom h₀)
      (dualHom g₀) (dualHom f₀)) :
    NineTermExact f₀ g₀ h₀ f₁ g₁ h₁ f₂ g₂ where
  injective_f₀ := (injective_iff_dual_surjective f₀).mpr h.surjective_g₂
  exact_f₀_g₀ := (exact_iff_dual_exact f₀ g₀).mpr h.exact_f₂_g₂
  exact_g₀_h₀ := (exact_iff_dual_exact g₀ h₀).mpr h.exact_h₁_f₂
  exact_h₀_f₁ := (exact_iff_dual_exact h₀ f₁).mpr h.exact_g₁_h₁
  exact_f₁_g₁ := (exact_iff_dual_exact f₁ g₁).mpr h.exact_f₁_g₁
  exact_g₁_h₁ := (exact_iff_dual_exact g₁ h₁).mpr h.exact_h₀_f₁
  exact_h₁_f₂ := (exact_iff_dual_exact h₁ f₂).mpr h.exact_g₀_h₀
  exact_f₂_g₂ := (exact_iff_dual_exact f₂ g₂).mpr h.exact_f₀_g₀
  surjective_g₂ := (surjective_iff_dual_injective g₂).mpr h.injective_f₀

/-- **Nine-term Pontryagin exactness reversal.** A nine-term sequence of discrete abelian groups
is exact at all nine nodes if and only if its reversed `dualHom` sequence is exact at all nine
nodes. -/
theorem nineTermExact_iff_dual
    (f₀ : A₀ →+ B₀) (g₀ : B₀ →+ C₀) (h₀ : C₀ →+ A₁)
    (f₁ : A₁ →+ B₁) (g₁ : B₁ →+ C₁) (h₁ : C₁ →+ A₂)
    (f₂ : A₂ →+ B₂) (g₂ : B₂ →+ C₂) :
    NineTermExact f₀ g₀ h₀ f₁ g₁ h₁ f₂ g₂ ↔
      NineTermExact (dualHom g₂) (dualHom f₂) (dualHom h₁)
        (dualHom g₁) (dualHom f₁) (dualHom h₀)
        (dualHom g₀) (dualHom f₀) :=
  ⟨NineTermExact.dual, NineTermExact.of_dual⟩

/-- **Nine-term alternating `Nat.card` identity** from unbundled exactness hypotheses:
`|A₀| * |C₀| * |B₁| * |A₂| * |C₂| = |B₀| * |A₁| * |C₁| * |B₂|`. -/
theorem nineTerm_natCard_alternating
    (f₀ : A₀ →+ B₀) (g₀ : B₀ →+ C₀) (h₀ : C₀ →+ A₁)
    (f₁ : A₁ →+ B₁) (g₁ : B₁ →+ C₁) (h₁ : C₁ →+ A₂)
    (f₂ : A₂ →+ B₂) (g₂ : B₂ →+ C₂)
    (hf₀ : Function.Injective f₀)
    (hfg₀ : Function.Exact f₀ g₀)
    (hgh₀ : Function.Exact g₀ h₀)
    (hhf₀ : Function.Exact h₀ f₁)
    (hfg₁ : Function.Exact f₁ g₁)
    (hgh₁ : Function.Exact g₁ h₁)
    (hhf₁ : Function.Exact h₁ f₂)
    (hfg₂ : Function.Exact f₂ g₂)
    (hg₂ : Function.Surjective g₂) :
    Nat.card A₀ * Nat.card C₀ * Nat.card B₁ * Nat.card A₂ * Nat.card C₂ =
      Nat.card B₀ * Nat.card A₁ * Nat.card C₁ * Nat.card B₂ :=
  AddMonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact f₀ g₀ h₀ f₁ g₁ h₁ f₂ g₂
    hf₀ hfg₀.addMonoidHom_ker_eq.symm hgh₀.addMonoidHom_ker_eq.symm
    hhf₀.addMonoidHom_ker_eq.symm hfg₁.addMonoidHom_ker_eq.symm
    hgh₁.addMonoidHom_ker_eq.symm hhf₁.addMonoidHom_ker_eq.symm
    hfg₂.addMonoidHom_ker_eq.symm hg₂

/-- **Nine-term alternating `Nat.card` identity** for a bundled `NineTermExact` sequence. -/
theorem NineTermExact.natCard_alternating
    {f₀ : A₀ →+ B₀} {g₀ : B₀ →+ C₀} {h₀ : C₀ →+ A₁}
    {f₁ : A₁ →+ B₁} {g₁ : B₁ →+ C₁} {h₁ : C₁ →+ A₂}
    {f₂ : A₂ →+ B₂} {g₂ : B₂ →+ C₂}
    (h : NineTermExact f₀ g₀ h₀ f₁ g₁ h₁ f₂ g₂) :
    Nat.card A₀ * Nat.card C₀ * Nat.card B₁ * Nat.card A₂ * Nat.card C₂ =
      Nat.card B₀ * Nat.card A₁ * Nat.card C₁ * Nat.card B₂ :=
  nineTerm_natCard_alternating f₀ g₀ h₀ f₁ g₁ h₁ f₂ g₂
    h.injective_f₀ h.exact_f₀_g₀ h.exact_g₀_h₀ h.exact_h₀_f₁
    h.exact_f₁_g₁ h.exact_g₁_h₁ h.exact_h₁_f₂ h.exact_f₂_g₂ h.surjective_g₂

/-- **Order equality between `n`-cotorsion and `n`-torsion** for any finite abelian group `G`:
`|G ⧸ nG| = |G[n]|`. -/
theorem natCard_quotient_nsmul_eq_natCard_torsion
    (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) :
    Nat.card (G ⧸ (nsmulAddMonoidHom n : G →+ G).range) =
      Nat.card (nsmulAddMonoidHom n : G →+ G).ker := by
  set φ : G →+ G := nsmulAddMonoidHom n
  have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have hk := AddSubgroup.card_ker_mul_card_range φ
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (hq.symm.trans hk.symm)

end NineTermDuality

/-! ### Sharpness on `ℤ` and Concrete Non-Vacuity Witnesses on `ZMod 2`, `ZMod 3`, `ZMod 6` -/

section SharpnessAndWitnesses

/-- Canonical additive equivalence `CharacterModule ℤ ≃+ AddCircle (1 : ℚ)` given by evaluating a
character at `1 : ℤ`. -/
@[expose] def intDualAddEquiv : CharacterModule ℤ ≃+ AddCircle (1 : ℚ) where
  toFun χ := χ 1
  invFun x :=
    { toFun := fun m ↦ m • x
      map_zero' := zero_zsmul x
      map_add' := fun m₁ m₂ ↦ add_zsmul x m₁ m₂ }
  left_inv χ := by
    refine DFunLike.ext _ _ fun m ↦ ?_
    change m • χ 1 = χ m
    rw [← map_zsmul χ m 1, smul_eq_mul, mul_one]
  right_inv x := one_zsmul x
  map_add' _ _ := rfl

/-- `intDualAddEquiv` evaluates a character of `ℤ` at `1`. -/
@[simp]
theorem intDualAddEquiv_apply (χ : CharacterModule ℤ) :
    intDualAddEquiv χ = χ 1 :=
  rfl

/-- `intDualAddEquiv.symm x` sends `m : ℤ` to `m • x`. -/
@[simp]
theorem intDualAddEquiv_symm_apply (x : AddCircle (1 : ℚ)) (m : ℤ) :
    intDualAddEquiv.symm x m = m • x :=
  rfl

/-- `intDualAddEquiv` maps `CharacterModule.int.divByNat n` (`m ↦ m / n`) to `(n : ℚ)⁻¹` in
`AddCircle (1 : ℚ)`. -/
theorem intDualAddEquiv_divByNat (n : ℕ) :
    intDualAddEquiv (CharacterModule.int.divByNat n) = (((n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  rw [intDualAddEquiv_apply]
  erw [CharacterModule.int.divByNat, LinearMap.toAddMonoidHom_coe,
    LinearMap.toSpanSingleton_apply_one]

private def twoPrimaryCircleSubgroup : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x : AddCircle (1 : ℚ) | ∃ k : ℕ, (2 ^ k) • x = 0}
  zero_mem' := ⟨0, smul_zero 1⟩
  add_mem' {x y} hx hy := by
    obtain ⟨j, hj⟩ := hx
    obtain ⟨k, hk⟩ := hy
    refine ⟨j + k, ?_⟩
    rw [smul_add, pow_add, mul_comm (2 ^ j) (2 ^ k), mul_smul, hj, smul_zero,
      mul_comm (2 ^ k) (2 ^ j), mul_smul, hk, smul_zero, add_zero]
  neg_mem' {x} hx := by
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

private def threeTorsionCircleSubgroup : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x : AddCircle (1 : ℚ) | (3 : ℕ) • x = 0}
  zero_mem' := smul_zero 3
  add_mem' {x y} hx hy := by
    change (3 : ℕ) • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change (3 : ℕ) • (-x) = 0
    rw [smul_neg, hx, neg_zero]

private theorem eq_zero_of_two_pow_smul_and_three_smul {M : Type*} [AddCommGroup M] :
    ∀ (k : ℕ) {x : M}, (2 ^ k) • x = 0 → (3 : ℕ) • x = 0 → x = 0
  | 0, x, h2, _ => by simpa only [pow_zero, one_smul] using h2
  | k + 1, x, h2, h3 => by
    have h2' : (2 ^ k) • ((2 : ℕ) • x) = 0 := by
      rw [← mul_smul, ← pow_succ]
      exact h2
    have h3' : (3 : ℕ) • ((2 : ℕ) • x) = 0 := by
      rw [← mul_smul, mul_comm 3 2, mul_smul, h3, smul_zero]
    have h2x : (2 : ℕ) • x = 0 := eq_zero_of_two_pow_smul_and_three_smul k h2' h3'
    have hsum : (2 : ℕ) • x + (1 : ℕ) • x = 0 := by
      rw [← add_smul]
      exact h3
    rw [h2x, zero_add, one_smul] at hsum
    exact hsum

private def twoThreeAddHom :
    twoPrimaryCircleSubgroup × threeTorsionCircleSubgroup →+ AddCircle (1 : ℚ) where
  toFun p := (p.1 : AddCircle (1 : ℚ)) + (p.2 : AddCircle (1 : ℚ))
  map_zero' := add_zero 0
  map_add' p q := by
    change (p.1 : AddCircle (1 : ℚ)) + q.1 + (p.2 + q.2) =
      (p.1 : AddCircle (1 : ℚ)) + p.2 + (q.1 + q.2)
    exact add_add_add_comm p.1.1 q.1.1 p.2.1 q.2.1

private theorem twoThreeAddHom_injective :
    Function.Injective twoThreeAddHom := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a, k, hk⟩, ⟨b, hb⟩⟩ hab
  change a + b = 0 at hab
  have ha_eq : a = -b := eq_neg_of_add_eq_zero_left hab
  have ha3 : (3 : ℕ) • a = 0 := by
    rw [ha_eq, smul_neg, hb, neg_zero]
  have ha0 : a = 0 := eq_zero_of_two_pow_smul_and_three_smul k hk ha3
  have hb0 : b = 0 := by
    rw [ha0, zero_add] at hab
    exact hab
  exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)

private theorem natAbs_eq_zero_of_forall_two_pow_dvd {n : ℤ}
    (h : ∀ k : ℕ, 2 ^ k ∣ n.natAbs) : n = 0 := by
  by_contra hn
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hle : 2 ^ n.natAbs ≤ n.natAbs := Nat.le_of_dvd hpos (h n.natAbs)
  exact (Nat.lt_two_pow_self (n := n.natAbs)).not_ge hle

/-- **Sharpness of finiteness in discrete Pontryagin biduality**: canonical evaluation
`AddMonoidHom.eval : ℤ →+ CharacterModule (CharacterModule ℤ)` is not surjective. -/
theorem not_surjective_eval_int :
    ¬ Function.Surjective
      (AddMonoidHom.eval : ℤ →+ CharacterModule (CharacterModule ℤ)) := by
  intro hsurj
  let φ₀ : CharacterModule (twoPrimaryCircleSubgroup × threeTorsionCircleSubgroup) :=
    { toFun := fun p ↦ (p.2 : AddCircle (1 : ℚ))
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  obtain ⟨Ψ, hΨ⟩ :=
    (injective_iff_dual_surjective twoThreeAddHom).mp twoThreeAddHom_injective φ₀
  let Φ : CharacterModule (CharacterModule ℤ) := Ψ.comp intDualAddEquiv.toAddMonoidHom
  obtain ⟨n, hn⟩ := hsurj Φ
  have hΨ_eq : ∀ x : AddCircle (1 : ℚ), Ψ x = n • x := by
    intro x
    have hx := DFunLike.congr_fun hn (intDualAddEquiv.symm x)
    change n • x = Ψ (intDualAddEquiv (intDualAddEquiv.symm x)) at hx
    rw [intDualAddEquiv.apply_symm_apply] at hx
    exact hx.symm
  have hdvd : ∀ k : ℕ, 2 ^ k ∣ n.natAbs := by
    intro k
    let qk : ℚ := ((2 ^ k : ℕ) : ℚ)⁻¹
    let xk : AddCircle (1 : ℚ) := (qk : AddCircle (1 : ℚ))
    have h2pos : ((2 ^ k : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero k (by decide : 2 ≠ 0))
    have hxk_mem : xk ∈ twoPrimaryCircleSubgroup := by
      refine ⟨k, ?_⟩
      change (2 ^ k) • (qk : AddCircle (1 : ℚ)) = 0
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel₀ h2pos]
      exact AddCircle.coe_period (1 : ℚ)
    have hΨxk : Ψ xk = 0 := by
      have hp := DFunLike.congr_fun hΨ (⟨xk, hxk_mem⟩, 0)
      change Ψ (xk + 0) = 0 at hp
      rwa [add_zero] at hp
    have hnxk : n • (qk : AddCircle (1 : ℚ)) = 0 := by
      rw [← hΨ_eq xk, hΨxk]
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hnxk
    obtain ⟨m, hm⟩ := hnxk
    rw [zsmul_eq_mul, mul_one] at hm
    have hmq : (m : ℚ) * ((2 ^ k : ℕ) : ℚ) = (n : ℚ) := by
      calc
        (m : ℚ) * ((2 ^ k : ℕ) : ℚ) = (n : ℚ) * qk * ((2 ^ k : ℕ) : ℚ) := by
          rw [hm]
        _ = (n : ℚ) := inv_mul_cancel_right₀ h2pos (n : ℚ)
    have hmz : m * (2 ^ k : ℤ) = n := by exact_mod_cast hmq
    have hmdvd : (2 ^ k : ℤ) ∣ n := by
      refine ⟨m, ?_⟩
      rw [mul_comm]
      exact hmz.symm
    exact Int.natAbs_dvd_natAbs.mpr hmdvd
  have hn0 : n = 0 := natAbs_eq_zero_of_forall_two_pow_dvd hdvd
  let y : AddCircle (1 : ℚ) := ((3⁻¹ : ℚ) : AddCircle (1 : ℚ))
  have hy_mem : y ∈ threeTorsionCircleSubgroup := by
    change (3 : ℕ) • ((3⁻¹ : ℚ) : AddCircle (1 : ℚ)) = 0
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    norm_num [AddCircle.coe_period]
  have hΨy : Ψ y = y := by
    have hp := DFunLike.congr_fun hΨ (0, ⟨y, hy_mem⟩)
    change Ψ (0 + y) = y at hp
    rwa [zero_add] at hp
  have hy0 : y = 0 := by
    have hy_eval := hΨ_eq y
    rw [hΨy, hn0, zero_zsmul] at hy_eval
    exact hy_eval
  change ((3⁻¹ : ℚ) : AddCircle (1 : ℚ)) = 0 at hy0
  rw [AddCircle.coe_eq_zero_iff] at hy0
  obtain ⟨m, hm⟩ := hy0
  rw [zsmul_eq_mul, mul_one] at hm
  have hm3 : (3 : ℚ) * (m : ℚ) = 1 := by
    rw [hm]
    norm_num
  have hm3z : 3 * m = 1 := by exact_mod_cast hm3
  omega

/-- On `ℤ`, the image of `⊤` under canonical evaluation is strictly smaller than its double
orthogonal annihilator `orthogonalSubgroup (orthogonalSubgroup ⊤)`. -/
theorem map_eval_top_ne_orthogonal_orthogonal_int :
    (⊤ : AddSubgroup ℤ).map
        (AddMonoidHom.eval : ℤ →+ CharacterModule (CharacterModule ℤ)) ≠
      orthogonalSubgroup (orthogonalSubgroup (⊤ : AddSubgroup ℤ)) := by
  rw [orthogonalSubgroup_top, orthogonalSubgroup_bot]
  intro heq
  apply not_surjective_eval_int
  intro Φ
  have hΦ : Φ ∈ (⊤ : AddSubgroup ℤ).map
      (AddMonoidHom.eval : ℤ →+ CharacterModule (CharacterModule ℤ)) := by
    rw [heq]
    exact AddSubgroup.mem_top Φ
  obtain ⟨n, _, hn⟩ := AddSubgroup.mem_map.mp hΦ
  exact ⟨n, hn⟩

/-- The subgroup `U₂ = {0, 3} ≤ ZMod 6` of `2`-torsion elements. -/
@[expose] def zmodSixOrderTwoSubgroup : AddSubgroup (ZMod 6) :=
  (nsmulAddMonoidHom 2 : ZMod 6 →+ ZMod 6).ker

/-- The subgroup `U₃ = {0, 2, 4} ≤ ZMod 6` of `3`-torsion elements. -/
@[expose] def zmodSixOrderThreeSubgroup : AddSubgroup (ZMod 6) :=
  (nsmulAddMonoidHom 3 : ZMod 6 →+ ZMod 6).ker

/-- Canonical injection `ZMod 2 →+ ZMod 6` sending `1` to `3`. -/
@[expose] def zmodTwoToSixHom : ZMod 2 →+ ZMod 6 where
  toFun x := (3 : ℕ) • (x.val : ZMod 6)
  map_zero' := by decide
  map_add' := by decide

/-- `zmodTwoToSixHom` sends the generator `1 : ZMod 2` to `3 : ZMod 6`. -/
@[simp]
theorem zmodTwoToSixHom_one : zmodTwoToSixHom 1 = 3 :=
  rfl

/-- Canonical injection `ZMod 3 →+ ZMod 6` sending `1` to `2`. -/
@[expose] def zmodThreeToSixHom : ZMod 3 →+ ZMod 6 where
  toFun x := (2 : ℕ) • (x.val : ZMod 6)
  map_zero' := by decide
  map_add' := by decide

/-- `zmodThreeToSixHom` sends the generator `1 : ZMod 3` to `2 : ZMod 6`. -/
@[simp]
theorem zmodThreeToSixHom_one : zmodThreeToSixHom 1 = 2 :=
  rfl

private theorem exact_of_forall_iff {α β γ : Type*} [Zero γ] {f : α → β} {g : β → γ}
    (h : ∀ y : β, g y = 0 ↔ ∃ x : α, f x = y) : Function.Exact f g :=
  h

/-- First concrete nontrivial `NineTermExact` witness: the `(2, 3)`-periodic multiplication
sequence from `ZMod 2` through seven copies of `ZMod 6` onto `ZMod 3`. -/
theorem nineTermExact_zmod_two_six_three :
    NineTermExact
      zmodTwoToSixHom
      (nsmulAddMonoidHom 2 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 3 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 2 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 3 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 2 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 3 : ZMod 6 →+ ZMod 6)
      (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)).toAddMonoidHom where
  injective_f₀ := by decide
  exact_f₀_g₀ := exact_of_forall_iff (by decide)
  exact_g₀_h₀ := exact_of_forall_iff (by decide)
  exact_h₀_f₁ := exact_of_forall_iff (by decide)
  exact_f₁_g₁ := exact_of_forall_iff (by decide)
  exact_g₁_h₁ := exact_of_forall_iff (by decide)
  exact_h₁_f₂ := exact_of_forall_iff (by decide)
  exact_f₂_g₂ := exact_of_forall_iff (by decide)
  surjective_g₂ := by decide

/-- Second concrete nontrivial `NineTermExact` witness: the transposed `(3, 2)`-periodic
multiplication sequence from `ZMod 3` through seven copies of `ZMod 6` onto `ZMod 2`. -/
theorem nineTermExact_zmod_three_six_two :
    NineTermExact
      zmodThreeToSixHom
      (nsmulAddMonoidHom 3 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 2 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 3 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 2 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 3 : ZMod 6 →+ ZMod 6)
      (nsmulAddMonoidHom 2 : ZMod 6 →+ ZMod 6)
      (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom where
  injective_f₀ := by decide
  exact_f₀_g₀ := exact_of_forall_iff (by decide)
  exact_g₀_h₀ := exact_of_forall_iff (by decide)
  exact_h₀_f₁ := exact_of_forall_iff (by decide)
  exact_f₁_g₁ := exact_of_forall_iff (by decide)
  exact_g₁_h₁ := exact_of_forall_iff (by decide)
  exact_h₁_f₂ := exact_of_forall_iff (by decide)
  exact_f₂_g₂ := exact_of_forall_iff (by decide)
  surjective_g₂ := by decide

/-- The image of `zmodTwoToSixHom` equals the `2`-torsion subgroup `zmodSixOrderTwoSubgroup`. -/
theorem range_zmodTwoToSixHom :
    zmodTwoToSixHom.range = zmodSixOrderTwoSubgroup :=
  nineTermExact_zmod_two_six_three.exact_f₀_g₀.addMonoidHom_ker_eq.symm

/-- The image of `zmodThreeToSixHom` equals the `3`-torsion subgroup
`zmodSixOrderThreeSubgroup`. -/
theorem range_zmodThreeToSixHom :
    zmodThreeToSixHom.range = zmodSixOrderThreeSubgroup :=
  nineTermExact_zmod_three_six_two.exact_f₀_g₀.addMonoidHom_ker_eq.symm

/-- The orthogonal annihilator of `zmodSixOrderTwoSubgroup` inside `CharacterModule (ZMod 6)`
has cardinality `3`. -/
theorem natCard_orthogonal_zmodSixOrderTwo :
    Nat.card (orthogonalSubgroup zmodSixOrderTwoSubgroup) = 3 := by
  have hmul := natCard_mul_natCard_orthogonal zmodSixOrderTwoSubgroup
  have hker : zmodSixOrderTwoSubgroup = zmodTwoToSixHom.range :=
    nineTermExact_zmod_two_six_three.exact_f₀_g₀.addMonoidHom_ker_eq
  have hU : Nat.card zmodSixOrderTwoSubgroup = 2 := by
    rw [hker, ← Nat.card_congr
      (AddMonoidHom.ofInjective nineTermExact_zmod_two_six_three.injective_f₀).toEquiv,
      Nat.card_zmod 2]
  rw [hU, Nat.card_zmod 6] at hmul
  omega

/-- The orthogonal annihilator of `zmodSixOrderThreeSubgroup` inside `CharacterModule (ZMod 6)`
has cardinality `2`. -/
theorem natCard_orthogonal_zmodSixOrderThree :
    Nat.card (orthogonalSubgroup zmodSixOrderThreeSubgroup) = 2 := by
  have hmul := natCard_mul_natCard_orthogonal zmodSixOrderThreeSubgroup
  have hker : zmodSixOrderThreeSubgroup = zmodThreeToSixHom.range :=
    nineTermExact_zmod_three_six_two.exact_f₀_g₀.addMonoidHom_ker_eq
  have hU : Nat.card zmodSixOrderThreeSubgroup = 3 := by
    rw [hker, ← Nat.card_congr
      (AddMonoidHom.ofInjective nineTermExact_zmod_three_six_two.injective_f₀).toEquiv,
      Nat.card_zmod 3]
  rw [hU, Nat.card_zmod 6] at hmul
  omega

/-- Concrete witness that `bidualAddEquiv (ZMod 6)` maps `1` to a nonzero double character. -/
theorem bidualAddEquiv_zmodSix_ne_zero :
    bidualAddEquiv (ZMod 6) (1 : ZMod 6) ≠ 0 := by
  rw [map_ne_zero_iff (bidualAddEquiv (ZMod 6)) (bidualAddEquiv (ZMod 6)).injective]
  decide

/-- Concrete witness that `bidualAddEquiv (ZMod 2 × ZMod 3)` maps `(1, 1)` to a nonzero double
character. -/
theorem bidualAddEquiv_prod_zmod_ne_zero :
    bidualAddEquiv (ZMod 2 × ZMod 3) ((1, 1) : ZMod 2 × ZMod 3) ≠ 0 := by
  rw [map_ne_zero_iff (bidualAddEquiv (ZMod 2 × ZMod 3))
    (bidualAddEquiv (ZMod 2 × ZMod 3)).injective]
  decide

end SharpnessAndWitnesses

end PaperLib.GaloisCohomology.CharacterExactness
