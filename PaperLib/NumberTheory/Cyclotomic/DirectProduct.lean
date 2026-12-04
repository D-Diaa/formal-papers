/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# Direct-Product Galois Decompositions, Character Factorizations, and Cyclotomic Transport

This module develops the group-theoretic, Galois-theoretic, and character-theoretic API for
multiplicative direct-product decompositions `e : G ≃* γ × Γ` and level-`n` cyclotomic extensions,
proved unconditionally under standard Lean axioms:

1. **Projection-kernel subgroups and quotients**: normal subgroups `H_Γ = ker(π₁ ∘ e)` and
   `H_γ = ker(π₂ ∘ e)`, subgroup and quotient equivalences, complementarity, `p`-group transport,
   and cardinality and index formulas.
2. **Galois fixed subfields**: fixed intermediate fields `K^{H_Γ}` and `K^{H_γ}`, fixing
   subgroups, base and relative degree formulas, and intermediate-field lattice complementarity.
3. **Character coproducts and factor orders**: canonical character equivalences
   `PaperLib.MonoidHom.coprodMulEquiv` and `PaperLib.MulEquiv.decompCharMulEquiv` together with
   factor order and coprimality laws.
4. **Cyclotomic Galois and character transport**: canonical equivalences across level-`n`
   cyclotomic extensions intertwining `IsCyclotomicExtension.autEquivPow`, with nontrivial
   concrete witnesses on `ZMod 6` and `ℚ(ζ₁₅) / ℚ`.

## Main definitions

* `PaperLib.MulEquiv.fstKerSubgroup`, `PaperLib.MulEquiv.sndKerSubgroup`,
  `PaperLib.MulEquiv.fstKerSubgroupMulEquiv`, `PaperLib.MulEquiv.sndKerSubgroupMulEquiv`,
  `PaperLib.MulEquiv.quotientFstKerMulEquiv`, `PaperLib.MulEquiv.quotientSndKerMulEquiv`.
* `PaperLib.MulEquiv.fstKerFixedField`, `PaperLib.MulEquiv.sndKerFixedField`.
* `PaperLib.MonoidHom.coprodMulEquiv`, `PaperLib.MulEquiv.decompCharMulEquiv`.
* `PaperLib.IsCyclotomicExtension.cyclotomicGalMulEquiv`,
  `PaperLib.IsCyclotomicExtension.cyclotomicCharMulEquiv`.
* `PaperLib.MulEquiv.zmodSixDecompMulEquiv`,
  `PaperLib.IsCyclotomicExtension.cyclotomicFifteenDecompMulEquiv`.

## Main results

* `PaperLib.MulEquiv.isCompl_sndKerSubgroup_fstKerSubgroup`,
  `PaperLib.MulEquiv.isPGroup_fstKerSubgroup_iff`, `PaperLib.MulEquiv.isPGroup_sndKerSubgroup_iff`,
  `PaperLib.MulEquiv.natCard_eq_mul_of_mulEquiv_prod`,
  `PaperLib.MulEquiv.card_eq_mul_of_mulEquiv_prod`, `PaperLib.MulEquiv.index_fstKerSubgroup`,
  `PaperLib.MulEquiv.index_sndKerSubgroup`: complementarity, `p`-group transport, cardinality, and
  index laws for direct-product projection kernels.
* `PaperLib.MulEquiv.finrank_top_fstKerFixedField`, `PaperLib.MulEquiv.finrank_fstKerFixedField`,
  `PaperLib.MulEquiv.finrank_top_sndKerFixedField`, `PaperLib.MulEquiv.finrank_sndKerFixedField`,
  `PaperLib.MulEquiv.isCompl_fstKerFixedField_sndKerFixedField`: degree and lattice complementarity
  laws for fixed subfields of direct-product Galois groups.
* `PaperLib.MonoidHom.comp_inl_mul_comp_inr_apply`,
  `PaperLib.MonoidHom.pow_natCard_comp_inl_eq_one`,
  `PaperLib.MonoidHom.pow_natCard_comp_inr_eq_one`,
  `PaperLib.MonoidHom.orderOf_comp_inl_dvd_natCard`,
  `PaperLib.MonoidHom.orderOf_comp_inr_dvd_natCard`,
  `PaperLib.MonoidHom.coprime_orderOf_comp_inl_of_coprime_natCard`,
  `PaperLib.MonoidHom.coprime_orderOf_comp_inr_of_coprime_natCard`: character factorization and
  factor order divisibility/coprimality laws.
* `PaperLib.IsCyclotomicExtension.autEquivPow_cyclotomicGalMulEquiv`,
  `PaperLib.IsCyclotomicExtension.cyclotomicGalMulEquiv_autEquivPow_symm`,
  `PaperLib.IsCyclotomicExtension.cyclotomicGalMulEquiv_refl`,
  `PaperLib.IsCyclotomicExtension.cyclotomicGalMulEquiv_symm`,
  `PaperLib.IsCyclotomicExtension.cyclotomicGalMulEquiv_trans`,
  `PaperLib.IsCyclotomicExtension.cyclotomicCharMulEquiv_refl`,
  `PaperLib.IsCyclotomicExtension.cyclotomicCharMulEquiv_symm`,
  `PaperLib.IsCyclotomicExtension.cyclotomicCharMulEquiv_trans`: intertwining and functoriality of
  cyclotomic Galois and character transport.
* `PaperLib.MulEquiv.nontrivial_fstKerSubgroup_zmodSixDecomp`,
  `PaperLib.MulEquiv.nontrivial_sndKerSubgroup_zmodSixDecomp`,
  `PaperLib.MulEquiv.isPGroup_fstKerSubgroup_zmodSixDecomp`,
  `PaperLib.MulEquiv.isPGroup_sndKerSubgroup_zmodSixDecomp`,
  `PaperLib.IsCyclotomicExtension.finrank_cyclotomicFifteen_fixedFields`,
  `PaperLib.IsCyclotomicExtension.nontrivial_cyclotomicChar_fifteen`: nontrivial realizations on
  `ZMod 6` and `CyclotomicField 15 ℚ / ℚ`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. I,
  Sections 8--9 and Ch. VI, Sections 1 and 3, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Springer-Verlag, Berlin, Ch. I, Section 10, doi:10.1007/978-3-662-03983-0,
  ISBN 3-540-65399-6.

## Tags

cyclotomic extension, Galois group, direct product, character factorization, fixed field
-/

public section

namespace PaperLib

section DirectProductSubgroups

namespace MulEquiv

variable {G γ Γ : Type*} [Group G] [Group γ] [Group Γ]

/-- Given a multiplicative isomorphism `e : G ≃* γ × Γ`, the normal subgroup
`H_Γ = ker(π₁ ∘ e) ≤ G` corresponding to `{1} × Γ`. -/
@[expose] def fstKerSubgroup (e : G ≃* γ × Γ) : Subgroup G :=
  ((_root_.MonoidHom.fst γ Γ).comp e.toMonoidHom).ker

/-- Definitional characterization of `PaperLib.MulEquiv.fstKerSubgroup` as the kernel of
`π₁ ∘ e`. -/
theorem fstKerSubgroup_def (e : G ≃* γ × Γ) :
    fstKerSubgroup e = ((_root_.MonoidHom.fst γ Γ).comp e.toMonoidHom).ker := rfl

/-- `PaperLib.MulEquiv.fstKerSubgroup` is a normal subgroup of `G`. -/
instance instNormalFstKerSubgroup (e : G ≃* γ × Γ) : (fstKerSubgroup e).Normal :=
  inferInstanceAs ((_root_.MonoidHom.fst γ Γ).comp e.toMonoidHom).ker.Normal

/-- Membership characterization for `PaperLib.MulEquiv.fstKerSubgroup`: `g ∈ fstKerSubgroup e` iff
`(e g).1 = 1`. -/
@[simp, grind =]
theorem mem_fstKerSubgroup_iff (e : G ≃* γ × Γ) {g : G} :
    g ∈ fstKerSubgroup e ↔ (e g).1 = 1 := Iff.rfl

/-- Given a multiplicative isomorphism `e : G ≃* γ × Γ`, the normal subgroup
`H_γ = ker(π₂ ∘ e) ≤ G` corresponding to `γ × {1}`. -/
@[expose] def sndKerSubgroup (e : G ≃* γ × Γ) : Subgroup G :=
  ((_root_.MonoidHom.snd γ Γ).comp e.toMonoidHom).ker

/-- Definitional characterization of `PaperLib.MulEquiv.sndKerSubgroup` as the kernel of
`π₂ ∘ e`. -/
theorem sndKerSubgroup_def (e : G ≃* γ × Γ) :
    sndKerSubgroup e = ((_root_.MonoidHom.snd γ Γ).comp e.toMonoidHom).ker := rfl

/-- `PaperLib.MulEquiv.sndKerSubgroup` is a normal subgroup of `G`. -/
instance instNormalSndKerSubgroup (e : G ≃* γ × Γ) : (sndKerSubgroup e).Normal :=
  inferInstanceAs ((_root_.MonoidHom.snd γ Γ).comp e.toMonoidHom).ker.Normal

/-- Membership characterization for `PaperLib.MulEquiv.sndKerSubgroup`: `g ∈ sndKerSubgroup e` iff
`(e g).2 = 1`. -/
@[simp, grind =]
theorem mem_sndKerSubgroup_iff (e : G ≃* γ × Γ) {g : G} :
    g ∈ sndKerSubgroup e ↔ (e g).2 = 1 := Iff.rfl

/-- The canonical multiplicative isomorphism `fstKerSubgroup e ≃* Γ` sending `x` to `(e x.1).2`
with inverse `y ↦ e⁻¹ (1, y)`. -/
@[expose] def fstKerSubgroupMulEquiv (e : G ≃* γ × Γ) : fstKerSubgroup e ≃* Γ where
  toFun x := (e x.1).2
  invFun y := ⟨e.symm (1, y), by simp⟩
  left_inv x := Subtype.ext <| e.injective <| Prod.ext
    (by simp [(mem_fstKerSubgroup_iff e).mp x.2]) (by simp)
  right_inv y := by simp
  map_mul' x y := by simp

/-- Forward evaluation of `PaperLib.MulEquiv.fstKerSubgroupMulEquiv`. -/
@[simp, grind =]
theorem fstKerSubgroupMulEquiv_apply (e : G ≃* γ × Γ) (x : fstKerSubgroup e) :
    fstKerSubgroupMulEquiv e x = (e x.1).2 := rfl

/-- Inverse evaluation of `PaperLib.MulEquiv.fstKerSubgroupMulEquiv`. -/
theorem fstKerSubgroupMulEquiv_symm_apply (e : G ≃* γ × Γ) (y : Γ) :
    (fstKerSubgroupMulEquiv e).symm y = ⟨e.symm (1, y), by simp⟩ := rfl

/-- Underlying group element of `(fstKerSubgroupMulEquiv e).symm y`. -/
@[simp, grind =]
theorem coe_fstKerSubgroupMulEquiv_symm_apply (e : G ≃* γ × Γ) (y : Γ) :
    ((fstKerSubgroupMulEquiv e).symm y : G) = e.symm (1, y) := rfl

/-- The canonical multiplicative isomorphism `sndKerSubgroup e ≃* γ` sending `x` to `(e x.1).1`
with inverse `x ↦ e⁻¹ (x, 1)`. -/
@[expose] def sndKerSubgroupMulEquiv (e : G ≃* γ × Γ) : sndKerSubgroup e ≃* γ where
  toFun x := (e x.1).1
  invFun x := ⟨e.symm (x, 1), by simp⟩
  left_inv x := Subtype.ext <| e.injective <| Prod.ext
    (by simp) (by simp [(mem_sndKerSubgroup_iff e).mp x.2])
  right_inv x := by simp
  map_mul' x y := by simp

/-- Forward evaluation of `PaperLib.MulEquiv.sndKerSubgroupMulEquiv`. -/
@[simp, grind =]
theorem sndKerSubgroupMulEquiv_apply (e : G ≃* γ × Γ) (x : sndKerSubgroup e) :
    sndKerSubgroupMulEquiv e x = (e x.1).1 := rfl

/-- Inverse evaluation of `PaperLib.MulEquiv.sndKerSubgroupMulEquiv`. -/
theorem sndKerSubgroupMulEquiv_symm_apply (e : G ≃* γ × Γ) (x : γ) :
    (sndKerSubgroupMulEquiv e).symm x = ⟨e.symm (x, 1), by simp⟩ := rfl

/-- Underlying group element of `(sndKerSubgroupMulEquiv e).symm x`. -/
@[simp, grind =]
theorem coe_sndKerSubgroupMulEquiv_symm_apply (e : G ≃* γ × Γ) (x : γ) :
    ((sndKerSubgroupMulEquiv e).symm x : G) = e.symm (x, 1) := rfl

/-- The canonical quotient group isomorphism `(G ⧸ fstKerSubgroup e) ≃* γ` induced by the
surjective homomorphism `π₁ ∘ e : G →* γ`. -/
@[expose] noncomputable def quotientFstKerMulEquiv (e : G ≃* γ × Γ) : G ⧸ fstKerSubgroup e ≃* γ :=
  QuotientGroup.quotientKerEquivOfSurjective ((_root_.MonoidHom.fst γ Γ).comp e.toMonoidHom)
    (fun x ↦ ⟨e.symm (x, 1), by simp⟩)

/-- Definitional unfolding of `PaperLib.MulEquiv.quotientFstKerMulEquiv`. -/
theorem quotientFstKerMulEquiv_def (e : G ≃* γ × Γ) :
    quotientFstKerMulEquiv e =
      QuotientGroup.quotientKerEquivOfSurjective ((_root_.MonoidHom.fst γ Γ).comp e.toMonoidHom)
        (fun x ↦ ⟨e.symm (x, 1), by simp⟩) := rfl

/-- Forward evaluation of `PaperLib.MulEquiv.quotientFstKerMulEquiv` on cosets. -/
@[simp, grind =]
theorem quotientFstKerMulEquiv_apply (e : G ≃* γ × Γ) (g : G) :
    quotientFstKerMulEquiv e (QuotientGroup.mk g) = (e g).1 := rfl

/-- Inverse evaluation of `PaperLib.MulEquiv.quotientFstKerMulEquiv`. -/
@[simp, grind =]
theorem quotientFstKerMulEquiv_symm_apply (e : G ≃* γ × Γ) (x : γ) :
    (quotientFstKerMulEquiv e).symm x = QuotientGroup.mk (e.symm (x, 1)) :=
  (quotientFstKerMulEquiv e).symm_apply_eq.mpr (by simp)

/-- The canonical quotient group isomorphism `(G ⧸ sndKerSubgroup e) ≃* Γ` induced by the
surjective homomorphism `π₂ ∘ e : G →* Γ`. -/
@[expose] noncomputable def quotientSndKerMulEquiv (e : G ≃* γ × Γ) : G ⧸ sndKerSubgroup e ≃* Γ :=
  QuotientGroup.quotientKerEquivOfSurjective ((_root_.MonoidHom.snd γ Γ).comp e.toMonoidHom)
    (fun y ↦ ⟨e.symm (1, y), by simp⟩)

/-- Definitional unfolding of `PaperLib.MulEquiv.quotientSndKerMulEquiv`. -/
theorem quotientSndKerMulEquiv_def (e : G ≃* γ × Γ) :
    quotientSndKerMulEquiv e =
      QuotientGroup.quotientKerEquivOfSurjective ((_root_.MonoidHom.snd γ Γ).comp e.toMonoidHom)
        (fun y ↦ ⟨e.symm (1, y), by simp⟩) := rfl

/-- Forward evaluation of `PaperLib.MulEquiv.quotientSndKerMulEquiv` on cosets. -/
@[simp, grind =]
theorem quotientSndKerMulEquiv_apply (e : G ≃* γ × Γ) (g : G) :
    quotientSndKerMulEquiv e (QuotientGroup.mk g) = (e g).2 := rfl

/-- Inverse evaluation of `PaperLib.MulEquiv.quotientSndKerMulEquiv`. -/
@[simp, grind =]
theorem quotientSndKerMulEquiv_symm_apply (e : G ≃* γ × Γ) (y : Γ) :
    (quotientSndKerMulEquiv e).symm y = QuotientGroup.mk (e.symm (1, y)) :=
  (quotientSndKerMulEquiv e).symm_apply_eq.mpr (by simp)

/-- The projection-kernel subgroups `sndKerSubgroup e` and `fstKerSubgroup e` intersect
trivially in `G`. -/
theorem sndKerSubgroup_inf_fstKerSubgroup (e : G ≃* γ × Γ) :
    sndKerSubgroup e ⊓ fstKerSubgroup e = ⊥ := by
  ext g
  simp only [Subgroup.mem_inf, mem_sndKerSubgroup_iff, mem_fstKerSubgroup_iff, Subgroup.mem_bot]
  exact ⟨fun ⟨h2, h1⟩ ↦ e.injective (Prod.ext (by simp [h1]) (by simp [h2])),
    fun hg ↦ by subst hg; simp⟩

/-- The projection-kernel subgroups `sndKerSubgroup e` and `fstKerSubgroup e` generate `G`. -/
theorem sndKerSubgroup_sup_fstKerSubgroup (e : G ≃* γ × Γ) :
    sndKerSubgroup e ⊔ fstKerSubgroup e = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hg : g = e.symm ((e g).1, 1) * e.symm (1, (e g).2) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, e.symm_apply_apply]
  exact hg ▸ Subgroup.mul_mem_sup (by simp) (by simp)

/-- The normal subgroups `sndKerSubgroup e` and `fstKerSubgroup e` are complementary in the
subgroup lattice of `G`. -/
theorem isCompl_sndKerSubgroup_fstKerSubgroup (e : G ≃* γ × Γ) :
    IsCompl (sndKerSubgroup e) (fstKerSubgroup e) :=
  ⟨disjoint_iff.mpr (sndKerSubgroup_inf_fstKerSubgroup e),
    codisjoint_iff.mpr (sndKerSubgroup_sup_fstKerSubgroup e)⟩

/-- For any `p : ℕ`, `fstKerSubgroup e` is a `p`-group if and only if `Γ` is a `p`-group. -/
theorem isPGroup_fstKerSubgroup_iff {p : ℕ} (e : G ≃* γ × Γ) :
    IsPGroup p (fstKerSubgroup e) ↔ IsPGroup p Γ :=
  ⟨fun h ↦ h.of_equiv (fstKerSubgroupMulEquiv e),
    fun h ↦ h.of_equiv (fstKerSubgroupMulEquiv e).symm⟩

/-- For any `p : ℕ`, `sndKerSubgroup e` is a `p`-group if and only if `γ` is a `p`-group. -/
theorem isPGroup_sndKerSubgroup_iff {p : ℕ} (e : G ≃* γ × Γ) :
    IsPGroup p (sndKerSubgroup e) ↔ IsPGroup p γ :=
  ⟨fun h ↦ h.of_equiv (sndKerSubgroupMulEquiv e),
    fun h ↦ h.of_equiv (sndKerSubgroupMulEquiv e).symm⟩

/-- For `e : G ≃* γ × Γ`, `Nat.card G = Nat.card γ * Nat.card Γ`. -/
theorem natCard_eq_mul_of_mulEquiv_prod (e : G ≃* γ × Γ) :
    Nat.card G = Nat.card γ * Nat.card Γ := by
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]

/-- For finite groups `G, γ, Γ` with `e : G ≃* γ × Γ`,
`Fintype.card G = Fintype.card γ * Fintype.card Γ`. -/
theorem card_eq_mul_of_mulEquiv_prod [Fintype G] [Fintype γ] [Fintype Γ] (e : G ≃* γ × Γ) :
    Fintype.card G = Fintype.card γ * Fintype.card Γ := by
  rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]

/-- The `Nat.card` of `PaperLib.MulEquiv.fstKerSubgroup e` equals `Nat.card Γ`. -/
theorem natCard_fstKerSubgroup (e : G ≃* γ × Γ) :
    Nat.card (fstKerSubgroup e) = Nat.card Γ :=
  Nat.card_congr (fstKerSubgroupMulEquiv e).toEquiv

/-- When `Γ` and `fstKerSubgroup e` are finite,
`Fintype.card (fstKerSubgroup e) = Fintype.card Γ`. -/
theorem card_fstKerSubgroup [Fintype Γ] (e : G ≃* γ × Γ) [Fintype (fstKerSubgroup e)] :
    Fintype.card (fstKerSubgroup e) = Fintype.card Γ :=
  Fintype.card_congr (fstKerSubgroupMulEquiv e).toEquiv

/-- The `Nat.card` of `PaperLib.MulEquiv.sndKerSubgroup e` equals `Nat.card γ`. -/
theorem natCard_sndKerSubgroup (e : G ≃* γ × Γ) :
    Nat.card (sndKerSubgroup e) = Nat.card γ :=
  Nat.card_congr (sndKerSubgroupMulEquiv e).toEquiv

/-- When `γ` and `sndKerSubgroup e` are finite,
`Fintype.card (sndKerSubgroup e) = Fintype.card γ`. -/
theorem card_sndKerSubgroup [Fintype γ] (e : G ≃* γ × Γ) [Fintype (sndKerSubgroup e)] :
    Fintype.card (sndKerSubgroup e) = Fintype.card γ :=
  Fintype.card_congr (sndKerSubgroupMulEquiv e).toEquiv

/-- The subgroup index `(fstKerSubgroup e).index` equals `Nat.card γ`. -/
theorem index_fstKerSubgroup (e : G ≃* γ × Γ) :
    (fstKerSubgroup e).index = Nat.card γ :=
  Nat.card_congr (quotientFstKerMulEquiv e).toEquiv

/-- The subgroup index `(sndKerSubgroup e).index` equals `Nat.card Γ`. -/
theorem index_sndKerSubgroup (e : G ≃* γ × Γ) :
    (sndKerSubgroup e).index = Nat.card Γ :=
  Nat.card_congr (quotientSndKerMulEquiv e).toEquiv

end MulEquiv

end DirectProductSubgroups

section GaloisFixedSubfields

namespace MulEquiv

variable {F K γ Γ : Type*} [Field F] [Field K] [Algebra F K] [Group γ] [Group Γ]

private lemma finrank_fixedField_eq_index [FiniteDimensional F K] [IsGalois F K]
    (H : Subgroup Gal(K/F)) :
    Module.finrank F (IntermediateField.fixedField H) = H.index := by
  have hmul :
      Module.finrank F (IntermediateField.fixedField H) *
          Module.finrank (IntermediateField.fixedField H) K =
        H.index * Module.finrank (IntermediateField.fixedField H) K := by
    rw [Module.finrank_mul_finrank F (IntermediateField.fixedField H) K,
      ← IsGalois.card_aut_eq_finrank F K, ← Subgroup.index_mul_card H,
      IntermediateField.finrank_fixedField_eq_card]
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos hmul

/-- For `e : Gal(K/F) ≃* γ × Γ`, the intermediate field `K^{H_Γ}` fixed pointwise by
`PaperLib.MulEquiv.fstKerSubgroup e`. -/
@[expose] def fstKerFixedField (e : Gal(K/F) ≃* γ × Γ) : IntermediateField F K :=
  IntermediateField.fixedField (fstKerSubgroup e)

/-- Definitional characterization of `PaperLib.MulEquiv.fstKerFixedField`. -/
theorem fstKerFixedField_def (e : Gal(K/F) ≃* γ × Γ) :
    fstKerFixedField e = IntermediateField.fixedField (fstKerSubgroup e) := rfl

/-- Membership characterization for `PaperLib.MulEquiv.fstKerFixedField`. -/
theorem mem_fstKerFixedField_iff (e : Gal(K/F) ≃* γ × Γ) {x : K} :
    x ∈ fstKerFixedField e ↔ ∀ g : fstKerSubgroup e, g • x = x := Iff.rfl

/-- For `e : Gal(K/F) ≃* γ × Γ`, the intermediate field `K^{H_γ}` fixed pointwise by
`PaperLib.MulEquiv.sndKerSubgroup e`. -/
@[expose] def sndKerFixedField (e : Gal(K/F) ≃* γ × Γ) : IntermediateField F K :=
  IntermediateField.fixedField (sndKerSubgroup e)

/-- Definitional characterization of `PaperLib.MulEquiv.sndKerFixedField`. -/
theorem sndKerFixedField_def (e : Gal(K/F) ≃* γ × Γ) :
    sndKerFixedField e = IntermediateField.fixedField (sndKerSubgroup e) := rfl

/-- Membership characterization for `PaperLib.MulEquiv.sndKerFixedField`. -/
theorem mem_sndKerFixedField_iff (e : Gal(K/F) ≃* γ × Γ) {x : K} :
    x ∈ sndKerFixedField e ↔ ∀ g : sndKerSubgroup e, g • x = x := Iff.rfl

/-- In a finite-dimensional extension `K/F` with `e : Gal(K/F) ≃* γ × Γ`, the relative degree
`Module.finrank (fstKerFixedField e) K` equals `Nat.card Γ`. -/
theorem finrank_top_fstKerFixedField [FiniteDimensional F K] (e : Gal(K/F) ≃* γ × Γ) :
    Module.finrank (fstKerFixedField e) K = Nat.card Γ :=
  (IntermediateField.finrank_fixedField_eq_card (fstKerSubgroup e)).trans
    (natCard_fstKerSubgroup e)

/-- In a finite Galois extension `K/F` with `e : Gal(K/F) ≃* γ × Γ`, the base degree
`Module.finrank F (fstKerFixedField e)` equals `Nat.card γ`. -/
theorem finrank_fstKerFixedField [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* γ × Γ) :
    Module.finrank F (fstKerFixedField e) = Nat.card γ :=
  (finrank_fixedField_eq_index (fstKerSubgroup e)).trans (index_fstKerSubgroup e)

/-- In a finite-dimensional extension `K/F` with `e : Gal(K/F) ≃* γ × Γ`, the relative degree
`Module.finrank (sndKerFixedField e) K` equals `Nat.card γ`. -/
theorem finrank_top_sndKerFixedField [FiniteDimensional F K] (e : Gal(K/F) ≃* γ × Γ) :
    Module.finrank (sndKerFixedField e) K = Nat.card γ :=
  (IntermediateField.finrank_fixedField_eq_card (sndKerSubgroup e)).trans
    (natCard_sndKerSubgroup e)

/-- In a finite Galois extension `K/F` with `e : Gal(K/F) ≃* γ × Γ`, the base degree
`Module.finrank F (sndKerFixedField e)` equals `Nat.card Γ`. -/
theorem finrank_sndKerFixedField [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* γ × Γ) :
    Module.finrank F (sndKerFixedField e) = Nat.card Γ :=
  (finrank_fixedField_eq_index (sndKerSubgroup e)).trans (index_sndKerSubgroup e)

/-- The fixing subgroup of `fstKerFixedField e` in `Gal(K/F)` is `fstKerSubgroup e`. -/
@[simp, grind =]
theorem fixingSubgroup_fstKerFixedField [FiniteDimensional F K] (e : Gal(K/F) ≃* γ × Γ) :
    (fstKerFixedField e).fixingSubgroup = fstKerSubgroup e :=
  IntermediateField.fixingSubgroup_fixedField (fstKerSubgroup e)

/-- The fixing subgroup of `sndKerFixedField e` in `Gal(K/F)` is `sndKerSubgroup e`. -/
@[simp, grind =]
theorem fixingSubgroup_sndKerFixedField [FiniteDimensional F K] (e : Gal(K/F) ≃* γ × Γ) :
    (sndKerFixedField e).fixingSubgroup = sndKerSubgroup e :=
  IntermediateField.fixingSubgroup_fixedField (sndKerSubgroup e)

/-- In a finite Galois extension `K/F`, `fstKerFixedField e ⊓ sndKerFixedField e = ⊥`. -/
theorem fstKerFixedField_inf_sndKerFixedField [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* γ × Γ) :
    fstKerFixedField e ⊓ sndKerFixedField e = ⊥ := by
  have h := (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := K)).symm.map_inf
    (OrderDual.toDual (sndKerSubgroup e)) (OrderDual.toDual (fstKerSubgroup e))
  rw [← toDual_sup, sndKerSubgroup_sup_fstKerSubgroup e] at h
  simpa [fstKerFixedField_def, sndKerFixedField_def, inf_comm] using h.symm

/-- In a finite Galois extension `K/F`, `fstKerFixedField e ⊔ sndKerFixedField e = ⊤`. -/
theorem fstKerFixedField_sup_sndKerFixedField [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* γ × Γ) :
    fstKerFixedField e ⊔ sndKerFixedField e = ⊤ := by
  have h := (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := K)).symm.map_sup
    (OrderDual.toDual (sndKerSubgroup e)) (OrderDual.toDual (fstKerSubgroup e))
  rw [← toDual_inf, sndKerSubgroup_inf_fstKerSubgroup e] at h
  simpa [fstKerFixedField_def, sndKerFixedField_def, sup_comm] using h.symm

/-- In a finite Galois extension `K/F`, the fixed subfields `fstKerFixedField e` and
`sndKerFixedField e` are complementary in the lattice of intermediate fields of `K/F`. -/
theorem isCompl_fstKerFixedField_sndKerFixedField [FiniteDimensional F K] [IsGalois F K]
    (e : Gal(K/F) ≃* γ × Γ) :
    IsCompl (fstKerFixedField e) (sndKerFixedField e) :=
  ⟨disjoint_iff.mpr (fstKerFixedField_inf_sndKerFixedField e),
    codisjoint_iff.mpr (fstKerFixedField_sup_sndKerFixedField e)⟩

end MulEquiv

end GaloisFixedSubfields

section CharacterFactorizations

variable {G γ Γ M : Type*} [MulOneClass G] [MulOneClass γ] [MulOneClass Γ] [CommMonoid M]

namespace MonoidHom

/-- Every homomorphism `φ : γ × Γ →* M` into a commutative monoid satisfies
`φ.comp (.inl γ Γ) x * φ.comp (.inr γ Γ) y = φ (x, y)`. -/
theorem comp_inl_mul_comp_inr_apply (φ : γ × Γ →* M) (x : γ) (y : Γ) :
    φ.comp (_root_.MonoidHom.inl γ Γ) x * φ.comp (_root_.MonoidHom.inr γ Γ) y = φ (x, y) := by
  simp only [_root_.MonoidHom.comp_apply, _root_.MonoidHom.inl_apply,
    _root_.MonoidHom.inr_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- The coproduct of two trivial homomorphisms is trivial. -/
theorem coprod_one_one : (1 : γ →* M).coprod (1 : Γ →* M) = 1 := by
  ext ⟨x, y⟩; simp

/-- Pointwise multiplication of coproduct homomorphisms into a commutative monoid. -/
theorem coprod_mul_coprod (φ₁ ψ₁ : γ →* M) (φ₂ ψ₂ : Γ →* M) :
    φ₁.coprod φ₂ * ψ₁.coprod ψ₂ = (φ₁ * ψ₁).coprod (φ₂ * ψ₂) := by
  ext ⟨x, y⟩
  simp only [_root_.MonoidHom.mul_apply, _root_.MonoidHom.coprod_apply]
  exact mul_mul_mul_comm (φ₁ x) (φ₂ y) (ψ₁ x) (ψ₂ y)

/-- Restriction along the first product inclusion commutes with natural-number powers. -/
theorem pow_comp_inl (φ : γ × Γ →* M) (n : ℕ) :
    (φ ^ n).comp (_root_.MonoidHom.inl γ Γ) = φ.comp (_root_.MonoidHom.inl γ Γ) ^ n := by
  ext x; simp

/-- Restriction along the second product inclusion commutes with natural-number powers. -/
theorem pow_comp_inr (φ : γ × Γ →* M) (n : ℕ) :
    (φ ^ n).comp (_root_.MonoidHom.inr γ Γ) = φ.comp (_root_.MonoidHom.inr γ Γ) ^ n := by
  ext y; simp

/-- The canonical multiplicative isomorphism
`(γ × Γ →* M) ≃* (γ →* M) × (Γ →* M)` sending `φ` to `(φ ∘ ι₁, φ ∘ ι₂)` with inverse
`MonoidHom.coprod`. -/
@[expose] def coprodMulEquiv : (γ × Γ →* M) ≃* (γ →* M) × (Γ →* M) where
  toFun φ := (φ.comp (_root_.MonoidHom.inl γ Γ), φ.comp (_root_.MonoidHom.inr γ Γ))
  invFun p := p.1.coprod p.2
  left_inv φ := _root_.MonoidHom.coprod_unique φ
  right_inv p := Prod.ext
    (_root_.MonoidHom.coprod_comp_inl p.1 p.2) (_root_.MonoidHom.coprod_comp_inr p.1 p.2)
  map_mul' φ ψ := Prod.ext
    (_root_.MonoidHom.mul_comp φ ψ (_root_.MonoidHom.inl γ Γ))
    (_root_.MonoidHom.mul_comp φ ψ (_root_.MonoidHom.inr γ Γ))

/-- Forward evaluation of `PaperLib.MonoidHom.coprodMulEquiv`. -/
@[simp, grind =]
theorem coprodMulEquiv_apply (φ : γ × Γ →* M) :
    coprodMulEquiv φ = (φ.comp (_root_.MonoidHom.inl γ Γ), φ.comp (_root_.MonoidHom.inr γ Γ)) :=
  rfl

/-- Inverse evaluation of `PaperLib.MonoidHom.coprodMulEquiv`. -/
@[simp, grind =]
theorem coprodMulEquiv_symm_apply (p : (γ →* M) × (Γ →* M)) :
    coprodMulEquiv.symm p = p.1.coprod p.2 := rfl

end MonoidHom

namespace MulEquiv

/-- Given `e : G ≃* γ × Γ`, the induced multiplicative isomorphism of character monoids
`(G →* M) ≃* (γ →* M) × (Γ →* M)`. -/
@[expose] def decompCharMulEquiv (e : G ≃* γ × Γ) : (G →* M) ≃* (γ →* M) × (Γ →* M) :=
  e.monoidHomCongrLeft.trans PaperLib.MonoidHom.coprodMulEquiv

/-- Definitional unfolding of `PaperLib.MulEquiv.decompCharMulEquiv`. -/
theorem decompCharMulEquiv_def (e : G ≃* γ × Γ) :
    decompCharMulEquiv (M := M) e =
      e.monoidHomCongrLeft.trans PaperLib.MonoidHom.coprodMulEquiv := rfl

/-- Forward evaluation of `PaperLib.MulEquiv.decompCharMulEquiv`. -/
@[simp, grind =]
theorem decompCharMulEquiv_apply (e : G ≃* γ × Γ) (φ : G →* M) :
    decompCharMulEquiv e φ =
      ((φ.comp e.symm.toMonoidHom).comp (_root_.MonoidHom.inl γ Γ),
        (φ.comp e.symm.toMonoidHom).comp (_root_.MonoidHom.inr γ Γ)) := rfl

/-- Pointwise inverse evaluation of `PaperLib.MulEquiv.decompCharMulEquiv`. -/
@[simp, grind =]
theorem decompCharMulEquiv_symm_apply (e : G ≃* γ × Γ) (p : (γ →* M) × (Γ →* M)) (g : G) :
    (decompCharMulEquiv e).symm p g = p.1 (e g).1 * p.2 (e g).2 := rfl

end MulEquiv

end CharacterFactorizations

section CharacterOrders

variable {γ Γ M : Type*} [Group γ] [Group Γ] [CommMonoid M]

namespace MonoidHom

/-- Raising the first factor restriction `φ.comp (.inl γ Γ)` to `Nat.card γ` yields `1`. -/
theorem pow_natCard_comp_inl_eq_one (φ : γ × Γ →* M) :
    φ.comp (_root_.MonoidHom.inl γ Γ) ^ Nat.card γ = 1 := by
  ext x
  rw [_root_.MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, _root_.MonoidHom.one_apply]

/-- Raising the second factor restriction `φ.comp (.inr γ Γ)` to `Nat.card Γ` yields `1`. -/
theorem pow_natCard_comp_inr_eq_one (φ : γ × Γ →* M) :
    φ.comp (_root_.MonoidHom.inr γ Γ) ^ Nat.card Γ = 1 := by
  ext y
  rw [_root_.MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, _root_.MonoidHom.one_apply]

/-- The multiplicative order of `φ.comp (.inl γ Γ)` divides `Nat.card γ`. -/
theorem orderOf_comp_inl_dvd_natCard (φ : γ × Γ →* M) :
    orderOf (φ.comp (_root_.MonoidHom.inl γ Γ)) ∣ Nat.card γ :=
  orderOf_dvd_of_pow_eq_one (pow_natCard_comp_inl_eq_one φ)

/-- The multiplicative order of `φ.comp (.inr γ Γ)` divides `Nat.card Γ`. -/
theorem orderOf_comp_inr_dvd_natCard (φ : γ × Γ →* M) :
    orderOf (φ.comp (_root_.MonoidHom.inr γ Γ)) ∣ Nat.card Γ :=
  orderOf_dvd_of_pow_eq_one (pow_natCard_comp_inr_eq_one φ)

/-- If `Nat.card γ` is coprime to `p`, then `orderOf (φ.comp (.inl γ Γ))` is coprime to `p`. -/
theorem coprime_orderOf_comp_inl_of_coprime_natCard {p : ℕ}
    (hcop : Nat.Coprime (Nat.card γ) p) (φ : γ × Γ →* M) :
    Nat.Coprime (orderOf (φ.comp (_root_.MonoidHom.inl γ Γ))) p :=
  hcop.coprime_dvd_left (orderOf_comp_inl_dvd_natCard φ)

/-- If `Nat.card Γ` is coprime to `p`, then `orderOf (φ.comp (.inr γ Γ))` is coprime to `p`. -/
theorem coprime_orderOf_comp_inr_of_coprime_natCard {p : ℕ}
    (hcop : Nat.Coprime (Nat.card Γ) p) (φ : γ × Γ →* M) :
    Nat.Coprime (orderOf (φ.comp (_root_.MonoidHom.inr γ Γ))) p :=
  hcop.coprime_dvd_left (orderOf_comp_inr_dvd_natCard φ)

end MonoidHom

end CharacterOrders

section CyclotomicTransport

namespace IsCyclotomicExtension

open _root_.IsCyclotomicExtension (autEquivPow)

section OneExtension

variable {n : ℕ} [NeZero n] {K₁ L₁ M : Type*} [Field K₁] [CommRing L₁] [IsDomain L₁]
  [Algebra K₁ L₁] [IsCyclotomicExtension {n} K₁ L₁]

section TwoExtensions

variable {K₂ L₂ : Type*} [Field K₂] [CommRing L₂] [IsDomain L₂] [Algebra K₂ L₂]
  [IsCyclotomicExtension {n} K₂ L₂]

/-- For nonzero `n : ℕ` and level-`n` cyclotomic extensions `L₁/K₁` and `L₂/K₂` with
irreducible `n`-th cyclotomic polynomials, the canonical Galois group isomorphism
`Gal(L₁/K₁) ≃* Gal(L₂/K₂)` intertwining `autEquivPow`. -/
@[expose] noncomputable def cyclotomicGalMulEquiv
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) :
    Gal(L₁/K₁) ≃* Gal(L₂/K₂) :=
  (autEquivPow L₁ h₁).trans (autEquivPow L₂ h₂).symm

/-- Definitional unfolding of `PaperLib.IsCyclotomicExtension.cyclotomicGalMulEquiv`. -/
theorem cyclotomicGalMulEquiv_def
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) :
    cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₂) h₁ h₂ =
      (autEquivPow L₁ h₁).trans (autEquivPow L₂ h₂).symm := rfl

/-- Forward evaluation of `PaperLib.IsCyclotomicExtension.cyclotomicGalMulEquiv`. -/
@[simp, grind =]
theorem cyclotomicGalMulEquiv_apply
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) (σ : Gal(L₁/K₁)) :
    cyclotomicGalMulEquiv h₁ h₂ σ = (autEquivPow L₂ h₂).symm (autEquivPow L₁ h₁ σ) := rfl

/-- Inverse evaluation of `PaperLib.IsCyclotomicExtension.cyclotomicGalMulEquiv`. -/
theorem cyclotomicGalMulEquiv_symm_apply
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) (τ : Gal(L₂/K₂)) :
    (cyclotomicGalMulEquiv h₁ h₂).symm τ = (autEquivPow L₁ h₁).symm (autEquivPow L₂ h₂ τ) := rfl

/-- `cyclotomicGalMulEquiv` intertwines the cyclotomic power characters `autEquivPow`. -/
theorem autEquivPow_cyclotomicGalMulEquiv
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) (σ : Gal(L₁/K₁)) :
    autEquivPow L₂ h₂ (cyclotomicGalMulEquiv h₁ h₂ σ) = autEquivPow L₁ h₁ σ := by
  simp

/-- `cyclotomicGalMulEquiv` transports `(autEquivPow L₁ h₁).symm u` to
`(autEquivPow L₂ h₂).symm u`. -/
theorem cyclotomicGalMulEquiv_autEquivPow_symm
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) (u : (ZMod n)ˣ) :
    cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₂) h₁ h₂ ((autEquivPow L₁ h₁).symm u) =
      (autEquivPow L₂ h₂).symm u := by
  simp

/-- Symmetry of `cyclotomicGalMulEquiv`: `Θ₁,₂⁻¹ = Θ₂,₁`. -/
@[simp, grind =]
theorem cyclotomicGalMulEquiv_symm
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) :
    (cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₂) h₁ h₂).symm =
      cyclotomicGalMulEquiv (L₁ := L₂) (L₂ := L₁) h₂ h₁ := rfl

/-- The canonical multiplicative isomorphism of character monoids
`(Gal(L₁/K₁) →* M) ≃* (Gal(L₂/K₂) →* M)` induced by `cyclotomicGalMulEquiv`. -/
@[expose] noncomputable def cyclotomicCharMulEquiv [CommMonoid M]
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) :
    (Gal(L₁/K₁) →* M) ≃* (Gal(L₂/K₂) →* M) :=
  (cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₂) h₁ h₂).monoidHomCongrLeft

/-- Definitional unfolding of `PaperLib.IsCyclotomicExtension.cyclotomicCharMulEquiv`. -/
theorem cyclotomicCharMulEquiv_def [CommMonoid M]
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) :
    cyclotomicCharMulEquiv (M := M) (L₁ := L₁) (L₂ := L₂) h₁ h₂ =
      (cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₂) h₁ h₂).monoidHomCongrLeft := rfl

/-- Pointwise forward evaluation of `PaperLib.IsCyclotomicExtension.cyclotomicCharMulEquiv`. -/
@[simp, grind =]
theorem cyclotomicCharMulEquiv_apply [CommMonoid M]
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂))
    (χ : Gal(L₁/K₁) →* M) (τ : Gal(L₂/K₂)) :
    cyclotomicCharMulEquiv (M := M) h₁ h₂ χ τ =
      χ ((cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₂) h₁ h₂).symm τ) := rfl

/-- Pointwise inverse evaluation of `PaperLib.IsCyclotomicExtension.cyclotomicCharMulEquiv`. -/
theorem cyclotomicCharMulEquiv_symm_apply [CommMonoid M]
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂))
    (ψ : Gal(L₂/K₂) →* M) (σ : Gal(L₁/K₁)) :
    (cyclotomicCharMulEquiv (M := M) h₁ h₂).symm ψ σ =
      ψ (cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₂) h₁ h₂ σ) := rfl

/-- Symmetry of `cyclotomicCharMulEquiv`: `(Θ₁,₂^*)⁻¹ = Θ₂,₁^*`. -/
@[simp, grind =]
theorem cyclotomicCharMulEquiv_symm [CommMonoid M]
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂)) :
    (cyclotomicCharMulEquiv (M := M) (L₁ := L₁) (L₂ := L₂) h₁ h₂).symm =
      cyclotomicCharMulEquiv (M := M) (L₁ := L₂) (L₂ := L₁) h₂ h₁ := by
  rw [cyclotomicCharMulEquiv_def, _root_.MulEquiv.symm_monoidHomCongrLeft,
    cyclotomicGalMulEquiv_symm, cyclotomicCharMulEquiv_def]

section ThreeExtensions

variable {K₃ L₃ : Type*} [Field K₃] [CommRing L₃] [IsDomain L₃] [Algebra K₃ L₃]
  [IsCyclotomicExtension {n} K₃ L₃]

/-- Transitivity of `cyclotomicGalMulEquiv`: `Θ₂,₃ ∘ Θ₁,₂ = Θ₁,₃`. -/
@[simp, grind =]
theorem cyclotomicGalMulEquiv_trans
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂))
    (h₃ : Irreducible (Polynomial.cyclotomic n K₃)) :
    (cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₂) h₁ h₂).trans
        (cyclotomicGalMulEquiv (L₁ := L₂) (L₂ := L₃) h₂ h₃) =
      cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₃) h₁ h₃ := by
  ext σ; simp

/-- Transitivity of `cyclotomicCharMulEquiv`: `Θ₂,₃^* ∘ Θ₁,₂^* = Θ₁,₃^*`. -/
@[simp, grind =]
theorem cyclotomicCharMulEquiv_trans [CommMonoid M]
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁))
    (h₂ : Irreducible (Polynomial.cyclotomic n K₂))
    (h₃ : Irreducible (Polynomial.cyclotomic n K₃)) :
    (cyclotomicCharMulEquiv (M := M) (L₁ := L₁) (L₂ := L₂) h₁ h₂).trans
        (cyclotomicCharMulEquiv (M := M) (L₁ := L₂) (L₂ := L₃) h₂ h₃) =
      cyclotomicCharMulEquiv (M := M) (L₁ := L₁) (L₂ := L₃) h₁ h₃ := by
  rw [cyclotomicCharMulEquiv_def, cyclotomicCharMulEquiv_def,
    ← _root_.MulEquiv.monoidHomCongrLeft_trans, cyclotomicGalMulEquiv_trans,
    cyclotomicCharMulEquiv_def]

end ThreeExtensions

end TwoExtensions

/-- Reflexivity coherence of `cyclotomicGalMulEquiv`: `Θ₁,₁ = id`. -/
@[simp, grind =]
theorem cyclotomicGalMulEquiv_refl (h₁ : Irreducible (Polynomial.cyclotomic n K₁)) :
    cyclotomicGalMulEquiv (L₁ := L₁) (L₂ := L₁) h₁ h₁ = _root_.MulEquiv.refl Gal(L₁/K₁) :=
  _root_.MulEquiv.self_trans_symm (autEquivPow L₁ h₁)

/-- Reflexivity coherence of `cyclotomicCharMulEquiv`: `Θ₁,₁^* = id`. -/
@[simp, grind =]
theorem cyclotomicCharMulEquiv_refl [CommMonoid M]
    (h₁ : Irreducible (Polynomial.cyclotomic n K₁)) :
    cyclotomicCharMulEquiv (M := M) (L₁ := L₁) (L₂ := L₁) h₁ h₁ =
      _root_.MulEquiv.refl (Gal(L₁/K₁) →* M) := by
  rw [cyclotomicCharMulEquiv_def, cyclotomicGalMulEquiv_refl,
    _root_.MulEquiv.monoidHomCongrLeft_refl]

end OneExtension

end IsCyclotomicExtension

end CyclotomicTransport

section Witnesses

private lemma not_isPGroup_of_natCard_eq_prime {H : Type*} [Group H] [Finite H]
    {p q : ℕ} [Fact p.Prime] (hp : p ≠ q) (hcard : Nat.card H = q) (hq : q.Prime) :
    ¬ IsPGroup p H := by
  rw [IsPGroup.iff_card, hcard]
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · rw [pow_zero] at hk
    exact hq.ne_one hk
  · have hdvd : p ∣ q := hk ▸ dvd_pow_self p (Nat.succ_ne_zero k)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp hdvd)

namespace MulEquiv

/-- Concrete Chinese Remainder direct-product decomposition
`Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 3)`. -/
def zmodSixDecompMulEquiv :
    Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toAddEquiv.toMultiplicative.trans
    (_root_.MulEquiv.prodMultiplicative (ZMod 2) (ZMod 3))

/-- `zmodSixDecompMulEquiv`'s `fstKerSubgroup` is nontrivial of cardinality `3`. -/
theorem nontrivial_fstKerSubgroup_zmodSixDecomp :
    Nontrivial (fstKerSubgroup zmodSixDecompMulEquiv) := by
  rw [← Finite.one_lt_card_iff_nontrivial, natCard_fstKerSubgroup zmodSixDecompMulEquiv,
    Nat.card_eq_fintype_card]
  decide

/-- `zmodSixDecompMulEquiv`'s `sndKerSubgroup` is nontrivial of cardinality `2`. -/
theorem nontrivial_sndKerSubgroup_zmodSixDecomp :
    Nontrivial (sndKerSubgroup zmodSixDecompMulEquiv) := by
  rw [← Finite.one_lt_card_iff_nontrivial, natCard_sndKerSubgroup zmodSixDecompMulEquiv,
    Nat.card_eq_fintype_card]
  decide

/-- Positive and negative `p`-group witness on `fstKerSubgroup zmodSixDecompMulEquiv`: it is a
`3`-group and not a `2`-group. -/
theorem isPGroup_fstKerSubgroup_zmodSixDecomp :
    IsPGroup 3 (fstKerSubgroup zmodSixDecompMulEquiv) ∧
      ¬ IsPGroup 2 (fstKerSubgroup zmodSixDecompMulEquiv) := by
  rw [isPGroup_fstKerSubgroup_iff zmodSixDecompMulEquiv,
    isPGroup_fstKerSubgroup_iff zmodSixDecompMulEquiv]
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨IsPGroup.of_card (n := 1) (by simp),
    not_isPGroup_of_natCard_eq_prime (by decide) hcard Nat.prime_three⟩

/-- Positive and negative `p`-group witness on `sndKerSubgroup zmodSixDecompMulEquiv`: it is a
`2`-group and not a `3`-group. -/
theorem isPGroup_sndKerSubgroup_zmodSixDecomp :
    IsPGroup 2 (sndKerSubgroup zmodSixDecompMulEquiv) ∧
      ¬ IsPGroup 3 (sndKerSubgroup zmodSixDecompMulEquiv) := by
  rw [isPGroup_sndKerSubgroup_iff zmodSixDecompMulEquiv,
    isPGroup_sndKerSubgroup_iff zmodSixDecompMulEquiv]
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨IsPGroup.of_card (n := 1) (by simp),
    not_isPGroup_of_natCard_eq_prime (by decide) hcard Nat.prime_two⟩

end MulEquiv

namespace IsCyclotomicExtension

open _root_.IsCyclotomicExtension (autEquivPow)

private theorem isCyclotomicExtension_fifteen_rat :
    IsCyclotomicExtension ({15} : Set ℕ) ℚ (CyclotomicField 15 ℚ) := by
  have : NeZero ((15 : ℕ) : ℚ) := ⟨by decide⟩
  convert CyclotomicField.isCyclotomicExtension 15 ℚ
  exact Algebra.algebra_ext _ _ fun q ↦ RingHom.congr_fun (Subsingleton.elim _ _) q

/-- Canonical direct-product decomposition
`Gal(CyclotomicField 15 ℚ / ℚ) ≃* (ZMod 3)ˣ × (ZMod 5)ˣ` on the `15`-th cyclotomic field over
`ℚ`. -/
noncomputable def cyclotomicFifteenDecompMulEquiv :
    Gal(CyclotomicField 15 ℚ / ℚ) ≃* (ZMod 3)ˣ × (ZMod 5)ˣ :=
  have : IsCyclotomicExtension ({15} : Set ℕ) ℚ (CyclotomicField 15 ℚ) :=
    isCyclotomicExtension_fifteen_rat
  (autEquivPow (CyclotomicField 15 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 15))).trans
    ((Units.mapEquiv
        (ZMod.chineseRemainder (by decide : Nat.Coprime 3 5)).toMulEquiv).trans
      _root_.MulEquiv.prodUnits)

/-- Non-vacuity witness for Galois fixed subfields on `ℚ(ζ₁₅) / ℚ`: the two complementary fixed
subfields have degrees `2` and `4` over `ℚ`. -/
theorem finrank_cyclotomicFifteen_fixedFields :
    Module.finrank ℚ
        (PaperLib.MulEquiv.fstKerFixedField cyclotomicFifteenDecompMulEquiv) = 2 ∧
      Module.finrank ℚ
          (PaperLib.MulEquiv.sndKerFixedField cyclotomicFifteenDecompMulEquiv) = 4 := by
  have : IsCyclotomicExtension ({15} : Set ℕ) ℚ (CyclotomicField 15 ℚ) :=
    isCyclotomicExtension_fifteen_rat
  have : FiniteDimensional ℚ (CyclotomicField 15 ℚ) :=
    _root_.IsCyclotomicExtension.finiteDimensional ({15} : Set ℕ) ℚ (CyclotomicField 15 ℚ)
  have : IsGalois ℚ (CyclotomicField 15 ℚ) :=
    _root_.IsCyclotomicExtension.isGalois ({15} : Set ℕ) ℚ (CyclotomicField 15 ℚ)
  rw [PaperLib.MulEquiv.finrank_fstKerFixedField cyclotomicFifteenDecompMulEquiv,
    PaperLib.MulEquiv.finrank_sndKerFixedField cyclotomicFifteenDecompMulEquiv,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- Non-vacuity witness showing that the character group of `Gal(CyclotomicField 15 ℚ / ℚ)` valued
in `(ZMod 15)ˣ` is nontrivial. -/
theorem nontrivial_cyclotomicChar_fifteen :
    Nontrivial (Gal(CyclotomicField 15 ℚ / ℚ) →* (ZMod 15)ˣ) := by
  have : IsCyclotomicExtension ({15} : Set ℕ) ℚ (CyclotomicField 15 ℚ) :=
    isCyclotomicExtension_fifteen_rat
  let hirr := Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 15)
  refine ⟨(autEquivPow (CyclotomicField 15 ℚ) hirr).toMonoidHom, 1, fun h ↦ ?_⟩
  have hu : (-1 : (ZMod 15)ˣ) = 1 := by
    have happ := DFunLike.congr_fun h ((autEquivPow (CyclotomicField 15 ℚ) hirr).symm (-1))
    simpa using happ
  exact absurd hu (by decide)

end IsCyclotomicExtension

end Witnesses

end PaperLib

end
