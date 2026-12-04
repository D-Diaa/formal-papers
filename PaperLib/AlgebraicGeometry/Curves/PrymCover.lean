/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Curves.Clifford
public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
public import PaperLib.AlgebraicGeometry.RiemannRoch.Curve.Cohomology
public import PaperLib.Geometry.Complex.TorusCharacter

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Double Covers, Anti-Invariant Homology, and Prym Quotients

This module develops the homological, group-theoretic, torsor-theoretic, and curve-numerical
foundations for involutive double covers and Prym varieties: anti-invariant and invariant subgroups
under a group involution, double-cover homology exact sequences and character-group splittings, the
Prym quotient isomorphism $J^- / p^*(J_C[2]) \simeq J / p^*(J_C)$ for $2$-divisible commutative
groups, canonical torsor descent invariance across subgroup orbits, and curve-numerical formulas
(Riemann–Hurwitz genus $4g - 3$, quadratic differential dimension $3g - 3$, and Prym Euler
characteristic vanishing). All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `AddCommGroup.antiInvariantSubgroup`, `AddCommGroup.invariantSubgroup`: the anti-invariant
  subgroup $\{x \in A \mid \sigma(x) = -x\}$ and invariant subgroup $\{x \in A \mid \sigma(x) = x\}$
  of an additive automorphism $\sigma : A \simeq_+ A$.
* `TauCeti.characterGroupAntiInvariantEquivQuotient`: the split multiplicative isomorphism
  $\mathrm{Char}(A^-) \simeq^* \mathrm{Char}(A) / \mathrm{im}(\mathrm{res}_{p_*})$.
* `CommGroup.antiInvariantSubgroup`, `CommGroup.twoTorsionSubgroup`: the multiplicative
  anti-invariant subgroup $\{y \in J \mid y \sigma(y) = 1\}$ and the $2$-torsion subgroup
  $J_C[2] = \{x \in J_C \mid x^2 = 1\}$.
* `CommGroup.prymAntiInvQuotientHom`, `CommGroup.prymAntiInvEquivQuotient`: the canonical Prym
  quotient homomorphism $J^- / p^*(J_C[2]) \to^* J / p^*(J_C)$ and its isomorphism under
  $2$-divisibility of $J$.

## Main results

* `AddCommGroup.pUp_injective_of_doubleCover`, `AddCommGroup.ker_pDown_eq_antiInvariantSubgroup`,
  `AddCommGroup.exact_antiInvariantSubgroup_subtype`,
  `AddCommGroup.range_comp_pDown_eq_invariantSubgroup`: double-cover pullback injectivity, exactness
  of $0 \to A^- \to A \to B \to 0$, and dual $\mathbb{Z}$-cohomology invariance.
* `TauCeti.ker_characterRes_antiInvariantSubgroup_eq_range_characterRes`: exactness on algebraic
  character groups.
* `CommGroup.range_inf_antiInvariantSubgroup_eq_map_twoTorsionSubgroup`,
  `CommGroup.prymAntiInvQuotientHom_injective`: $2$-torsion intersection kernel and injectivity of
  the Prym quotient map.
* `MulAction.equivSubgroupOrbitsQuotientGroup_smul_eq`,
  `MulAction.prymTorsorOrbitEquivQuotient_invariant`: basepoint-shift invariance for canonical
  torsor descent across subgroup orbits.
* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.Hom.genus_eq_four_mul_sub_three`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.Hom.genus_eq_four_mul_sub_three_of_charZero`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.Hom.genus_eq_four_mul_sub_three_of_tame`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.finrankCohomologyZero_curveCanonicalClass_sq`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.finrankCohomologyZero_sub_h1_eq_zero_of_genus`:
  double-cover genus $4g - 3$, quadratic differential dimension $3g - 3$, and Prym Euler
  characteristic vanishing.
* `AddCommGroup.doubleCoverHomology_witness_intProd`,
  `AddCommGroup.not_doubleCoverHomology_zmod2Prod`,
  `CommGroup.prymQuotient_witness_complexUnitsProd`,
  `CommGroup.not_surjective_prymAntiInvQuotientHom_intProd`: nontrivial positive witnesses and
  sharpness counterexamples.

## References

* D. Mumford, *Prym Varieties I*, in *Contributions to Analysis*, Academic Press, New York, 1974,
  DOI: 10.1016/b978-0-12-044850-0.50032-0.
* A. Beauville, *Variétés de Prym et jacobiennes intermédiaires*, Ann. Sci. Éc. Norm. Supér. (4)
  **10** (1977), 309–391, DOI: 10.24033/asens.1329.
* A. Beauville, *Prym varieties and the Schottky problem*, Invent. Math. **41** (1977), 149–196,
  DOI: 10.1007/bf01418373.
* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, Springer-Verlag, Berlin, 1992,
  DOI: 10.1007/978-3-662-02788-2.
* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves:
  Volume I*, Springer-Verlag, New York, 1985, DOI: 10.1007/978-1-4757-5323-3.
-/

public section

/-! ### Anti-invariant subgroups and double-cover homology exact sequences -/

namespace AddCommGroup

section Subgroups

/-- The anti-invariant additive subgroup `{x : A | σ x = -x}` of an additive automorphism `σ`. -/
@[expose] def antiInvariantSubgroup (A : Type*) [AddCommGroup A] (σ : A ≃+ A) : AddSubgroup A where
  carrier := {x : A | σ x = -x}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, neg_add]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, ha]

/-- Definitional equation for `AddCommGroup.antiInvariantSubgroup`. -/
theorem antiInvariantSubgroup_def (A : Type*) [AddCommGroup A] (σ : A ≃+ A) :
    (antiInvariantSubgroup A σ : Set A) = {x : A | σ x = -x} := rfl

/-- Membership characterization for `AddCommGroup.antiInvariantSubgroup`. -/
@[simp, grind =]
theorem mem_antiInvariantSubgroup_iff {A : Type*} [AddCommGroup A] (σ : A ≃+ A) (x : A) :
    x ∈ antiInvariantSubgroup A σ ↔ σ x = -x := Iff.rfl

/-- The invariant additive subgroup `{x : A | σ x = x}` of an additive automorphism `σ`. -/
@[expose] def invariantSubgroup (A : Type*) [AddCommGroup A] (σ : A ≃+ A) : AddSubgroup A where
  carrier := {x : A | σ x = x}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, ha]

/-- Definitional equation for `AddCommGroup.invariantSubgroup`. -/
theorem invariantSubgroup_def (A : Type*) [AddCommGroup A] (σ : A ≃+ A) :
    (invariantSubgroup A σ : Set A) = {x : A | σ x = x} := rfl

/-- Membership characterization for `AddCommGroup.invariantSubgroup`. -/
@[simp, grind =]
theorem mem_invariantSubgroup_iff {A : Type*} [AddCommGroup A] (σ : A ≃+ A) (x : A) :
    x ∈ invariantSubgroup A σ ↔ σ x = x := Iff.rfl

end Subgroups

section HomologyExactSequence

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [IsAddTorsionFree B]

/-- For an involutive double-cover pair `(pDown, pUp)` onto a torsion-free group `B`, the pullback
map `pUp : B →+ A` is injective. -/
theorem pUp_injective_of_doubleCover {pDown : A →+ B} {pUp : B →+ A}
    (hDownUp : pDown.comp pUp = (2 : ℕ) • AddMonoidHom.id B) :
    Function.Injective pUp := by
  intro b₁ b₂ hEq
  have h2 : (2 : ℕ) • b₁ = (2 : ℕ) • b₂ := by
    have h1 := congrArg pDown hEq
    change (pDown.comp pUp) b₁ = (pDown.comp pUp) b₂ at h1
    rwa [hDownUp] at h1
  exact eq_of_nsmul_eq_nsmul_of_addCommute two_ne_zero (AddCommute.all _ _) h2

/-- Under the double-cover trace/transfer identities onto a torsion-free group `B`, the kernel of
`pDown : A →+ B` equals the anti-invariant subgroup `antiInvariantSubgroup A σ`. -/
theorem ker_pDown_eq_antiInvariantSubgroup {σ : A ≃+ A} {pDown : A →+ B} {pUp : B →+ A}
    (hDownUp : pDown.comp pUp = (2 : ℕ) • AddMonoidHom.id B)
    (hUpDown : pUp.comp pDown = AddMonoidHom.id A + σ.toAddMonoidHom) :
    pDown.ker = antiInvariantSubgroup A σ := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_antiInvariantSubgroup_iff]
  constructor
  · intro hx
    have h0 : x + σ x = 0 := by
      have h1 := DFunLike.congr_fun hUpDown x
      simp only [AddMonoidHom.comp_apply, hx, map_zero, AddMonoidHom.add_apply,
        AddMonoidHom.id_apply, AddEquiv.coe_toAddMonoidHom] at h1
      exact h1.symm
    exact eq_neg_of_add_eq_zero_right h0
  · intro hσx
    apply pUp_injective_of_doubleCover hDownUp
    have h1 := DFunLike.congr_fun hUpDown x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.id_apply,
      AddEquiv.coe_toAddMonoidHom, hσx, add_neg_cancel] at h1
    rw [h1, map_zero]

/-- Exactness of the short sequence $0 \to A^- \to A \xrightarrow{p_*} B \to 0$ at $A$. -/
theorem exact_antiInvariantSubgroup_subtype {σ : A ≃+ A} {pDown : A →+ B} {pUp : B →+ A}
    (hDownUp : pDown.comp pUp = (2 : ℕ) • AddMonoidHom.id B)
    (hUpDown : pUp.comp pDown = AddMonoidHom.id A + σ.toAddMonoidHom) :
    Function.Exact (antiInvariantSubgroup A σ).subtype pDown := by
  intro x
  rw [← AddMonoidHom.mem_ker, ker_pDown_eq_antiInvariantSubgroup hDownUp hUpDown]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

/-- Dual `ℤ`-cohomology identification: under the involutive double-cover identities, pulling back
`B →+ ℤ` along `pDown` identifies `Hom(B, ℤ)` with the `σ`-invariant subgroup of `Hom(A, ℤ)`. -/
theorem range_comp_pDown_eq_invariantSubgroup {σ : A ≃+ A}
    (hσ : σ.trans σ = AddEquiv.refl A) {pDown : A →+ B}
    (hpDown : Function.Surjective pDown) {pUp : B →+ A}
    (hDownUp : pDown.comp pUp = (2 : ℕ) • AddMonoidHom.id B)
    (hUpDown : pUp.comp pDown = AddMonoidHom.id A + σ.toAddMonoidHom) :
    Set.range (fun φ : B →+ ℤ ↦ φ.comp pDown) =
      (invariantSubgroup (A →+ ℤ) σ.symm.addMonoidHomCongrLeft : Set (A →+ ℤ)) := by
  have hpUp_inj := pUp_injective_of_doubleCover hDownUp
  have hpDown_inv : pDown.comp σ.toAddMonoidHom = pDown := by
    ext x
    apply hpUp_inj
    have h1 := DFunLike.congr_fun hUpDown (σ x)
    have h2 := DFunLike.congr_fun hUpDown x
    have hσσ : σ (σ x) = x := DFunLike.congr_fun hσ x
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.add_apply,
      AddMonoidHom.id_apply, hσσ] at h1 h2
    change pUp (pDown (σ x)) = pUp (pDown x)
    rw [h1, h2, add_comm]
  ext ψ
  simp only [Set.mem_range, SetLike.mem_coe, mem_invariantSubgroup_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    ext x
    change φ ((pDown.comp σ.toAddMonoidHom) x) = φ (pDown x)
    rw [hpDown_inv]
  · intro hψ
    have hker : pDown.ker ≤ ψ.ker := by
      intro x hx
      rw [ker_pDown_eq_antiInvariantSubgroup hDownUp hUpDown, mem_antiInvariantSubgroup_iff] at hx
      have hEval : ψ (σ x) = ψ x := DFunLike.congr_fun hψ x
      rw [hx, map_neg] at hEval
      rw [AddMonoidHom.mem_ker]
      omega
    let qEquiv : A ⧸ pDown.ker ≃+ B := QuotientAddGroup.quotientKerEquivOfSurjective pDown hpDown
    let φ : B →+ ℤ := (QuotientAddGroup.lift pDown.ker ψ hker).comp qEquiv.symm.toAddMonoidHom
    refine ⟨φ, AddMonoidHom.ext fun x ↦ ?_⟩
    change QuotientAddGroup.lift pDown.ker ψ hker (qEquiv.symm (pDown x)) = ψ x
    have hmk : qEquiv (QuotientAddGroup.mk x) = pDown x := rfl
    rw [← hmk, AddEquiv.symm_apply_apply]
    rfl

end HomologyExactSequence

end AddCommGroup

namespace TauCeti

section CharacterExactness

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [IsAddTorsionFree B]

/-- Exactness on algebraic character groups: the kernel of restriction to the anti-invariant
subgroup `A⁻` equals the image of pullback along `pDown : A →+ B`. -/
theorem ker_characterRes_antiInvariantSubgroup_eq_range_characterRes {σ : A ≃+ A}
    {pDown : A →+ B} (hpDown : Function.Surjective pDown) {pUp : B →+ A}
    (hDownUp : pDown.comp pUp = (2 : ℕ) • AddMonoidHom.id B)
    (hUpDown : pUp.comp pDown = AddMonoidHom.id A + σ.toAddMonoidHom) :
    (characterRes (AddCommGroup.antiInvariantSubgroup A σ).subtype).ker =
      (characterRes pDown).range := by
  have hker_eq : pDown.ker = AddCommGroup.antiInvariantSubgroup A σ :=
    AddCommGroup.ker_pDown_eq_antiInvariantSubgroup hDownUp hUpDown
  ext χ
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hχ
    have hvan : ∀ x ∈ pDown.ker, χ (Multiplicative.ofAdd x) = 1 := by
      intro x hx
      rw [hker_eq] at hx
      have hx' := DFunLike.congr_fun hχ (Multiplicative.ofAdd ⟨x, hx⟩)
      simpa only [characterRes_apply, toAdd_ofAdd, AddSubgroup.coe_subtype,
        MonoidHom.one_apply] using hx'
    let L : A ⧸ pDown.ker →+ Additive ℂˣ := QuotientAddGroup.lift pDown.ker
      { toFun := fun x ↦ Additive.ofMul (χ (Multiplicative.ofAdd x))
        map_zero' := by simp
        map_add' := fun x y ↦ by
          change Additive.ofMul (χ (Multiplicative.ofAdd (x + y))) = _
          rw [ofAdd_add, map_mul, ofMul_mul] }
      (fun x hx ↦ by
        change Additive.ofMul (χ (Multiplicative.ofAdd x)) = 0
        rw [hvan x hx, ofMul_one])
    let qEquiv : A ⧸ pDown.ker ≃+ B := QuotientAddGroup.quotientKerEquivOfSurjective pDown hpDown
    let ψ : CharacterGroup B :=
      { toFun := fun b ↦ Additive.toMul (L (qEquiv.symm b.toAdd))
        map_one' := by simp
        map_mul' := fun b₁ b₂ ↦ by
          change Additive.toMul (L (qEquiv.symm (b₁ * b₂).toAdd)) = _
          rw [toAdd_mul, map_add, map_add, toMul_add] }
    refine ⟨ψ, MonoidHom.ext fun a ↦ ?_⟩
    change Additive.toMul (L (qEquiv.symm (pDown a.toAdd))) = χ a
    have hmk : qEquiv (QuotientAddGroup.mk a.toAdd) = pDown a.toAdd := rfl
    rw [← hmk, AddEquiv.symm_apply_apply]
    change χ (Multiplicative.ofAdd a.toAdd) = χ a
    rw [ofAdd_toAdd]
  · rintro ⟨ψ, rfl⟩
    refine MonoidHom.ext fun x ↦ ?_
    let y : AddCommGroup.antiInvariantSubgroup A σ := Multiplicative.toAdd x
    have hx : pDown (y : A) = 0 := by
      rw [← AddMonoidHom.mem_ker, hker_eq]
      exact y.2
    change ψ (Multiplicative.ofAdd (pDown (y : A))) = 1
    rw [hx, ofAdd_zero, map_one]

/-- Split isomorphism on algebraic character groups: when `pDown : A →+ B` admits an additive
section `s : B →+ A`, `CharacterGroup A⁻` is canonically isomorphic to
`CharacterGroup A ⧸ (characterRes pDown).range`. -/
@[expose] noncomputable def characterGroupAntiInvariantEquivQuotient {σ : A ≃+ A}
    {pDown : A →+ B} (hpDown : Function.Surjective pDown) {pUp : B →+ A}
    (hDownUp : pDown.comp pUp = (2 : ℕ) • AddMonoidHom.id B)
    (hUpDown : pUp.comp pDown = AddMonoidHom.id A + σ.toAddMonoidHom)
    (s : B →+ A) (hs : pDown.comp s = AddMonoidHom.id B) :
    CharacterGroup (AddCommGroup.antiInvariantSubgroup A σ) ≃*
      CharacterGroup A ⧸ (characterRes pDown).range :=
  let ι := (AddCommGroup.antiInvariantSubgroup A σ).subtype
  have hker : (characterRes ι).ker = (characterRes pDown).range :=
    ker_characterRes_antiInvariantSubgroup_eq_range_characterRes hpDown hDownUp hUpDown
  let r : A →+ AddCommGroup.antiInvariantSubgroup A σ :=
    { toFun := fun a ↦ ⟨a - s (pDown a), by
        rw [← AddCommGroup.ker_pDown_eq_antiInvariantSubgroup hDownUp hUpDown,
          AddMonoidHom.mem_ker, map_sub, ← AddMonoidHom.comp_apply pDown s, hs,
          AddMonoidHom.id_apply, sub_self]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a₁ a₂ ↦ Subtype.ext (by simp only [map_add, AddSubgroup.coe_add]; abel) }
  have hsurj : Function.Surjective (characterRes ι) := fun χ ↦ by
    refine ⟨characterRes r χ, MonoidHom.ext fun x ↦ ?_⟩
    let y : AddCommGroup.antiInvariantSubgroup A σ := Multiplicative.toAdd x
    have hx : pDown (y : A) = 0 := by
      rw [← AddMonoidHom.mem_ker, AddCommGroup.ker_pDown_eq_antiInvariantSubgroup hDownUp hUpDown]
      exact y.2
    have hrx : r (y : A) = y := by
      apply Subtype.ext
      change (y : A) - s (pDown (y : A)) = (y : A)
      rw [hx, map_zero, sub_zero]
    change χ (Multiplicative.ofAdd (r (y : A))) = χ x
    rw [hrx]
    change χ (Multiplicative.ofAdd (Multiplicative.toAdd x)) = χ x
    rw [ofAdd_toAdd]
  ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (characterRes ι) hsurj)).symm

end CharacterExactness

end TauCeti

/-! ### Prym quotient isomorphism and canonical torsor descent -/

namespace CommGroup

section Subgroups

/-- The anti-invariant subgroup `{y : J | y * σ y = 1}` of a multiplicative automorphism `σ`. -/
@[expose] def antiInvariantSubgroup (J : Type*) [CommGroup J] (σ : J ≃* J) : Subgroup J where
  carrier := {y : J | y * σ y = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, mul_mul_mul_comm, ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_inv, ← mul_inv, ha, inv_one]

/-- Definitional equation for `CommGroup.antiInvariantSubgroup`. -/
theorem antiInvariantSubgroup_def (J : Type*) [CommGroup J] (σ : J ≃* J) :
    (antiInvariantSubgroup J σ : Set J) = {y : J | y * σ y = 1} := rfl

/-- Membership characterization for `CommGroup.antiInvariantSubgroup`. -/
@[simp, grind =]
theorem mem_antiInvariantSubgroup_iff {J : Type*} [CommGroup J] (σ : J ≃* J) (y : J) :
    y ∈ antiInvariantSubgroup J σ ↔ y * σ y = 1 := Iff.rfl

/-- The $2$-torsion subgroup `{x : JC | x ^ 2 = 1}` of a commutative group `JC`. -/
@[expose] def twoTorsionSubgroup (JC : Type*) [CommGroup JC] : Subgroup JC where
  carrier := {x : JC | x ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [inv_pow, ha, inv_one]

/-- Definitional equation for `CommGroup.twoTorsionSubgroup`. -/
theorem twoTorsionSubgroup_def (JC : Type*) [CommGroup JC] :
    (twoTorsionSubgroup JC : Set JC) = {x : JC | x ^ 2 = 1} := rfl

/-- Membership characterization for `CommGroup.twoTorsionSubgroup`. -/
@[simp, grind =]
theorem mem_twoTorsionSubgroup_iff {JC : Type*} [CommGroup JC] (x : JC) :
    x ∈ twoTorsionSubgroup JC ↔ x ^ 2 = 1 := Iff.rfl

end Subgroups

section PrymQuotient

variable {JC J : Type*} [CommGroup JC] [CommGroup J]

/-- Intersection of `pUp.range` and `antiInvariantSubgroup J σ` equals the image of $2$-torsion
`(twoTorsionSubgroup JC).map pUp`. -/
theorem range_inf_antiInvariantSubgroup_eq_map_twoTorsionSubgroup {σ : J ≃* J}
    {pUp : JC →* J} (hpUp : Function.Injective pUp) {normMap : J →* JC}
    (hNormUp : ∀ x, normMap (pUp x) = x ^ 2)
    (hUpNorm : ∀ y, pUp (normMap y) = y * σ y)
    (hσUp : ∀ x, σ (pUp x) = pUp x) :
    pUp.range ⊓ antiInvariantSubgroup J σ = (twoTorsionSubgroup JC).map pUp := by
  ext y
  simp only [Subgroup.mem_inf, MonoidHom.mem_range, mem_antiInvariantSubgroup_iff,
    Subgroup.mem_map, mem_twoTorsionSubgroup_iff]
  constructor
  · rintro ⟨⟨x, rfl⟩, hy⟩
    refine ⟨x, hpUp ?_, rfl⟩
    rw [← hNormUp x, hUpNorm (pUp x), hy, map_one]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [hσUp x, ← sq, ← map_pow, hx, map_one]

/-- Canonical Prym quotient homomorphism
`J⁻ ⧸ (JC[2]).map pUp →* J ⧸ pUp.range`. -/
@[expose] noncomputable def prymAntiInvQuotientHom (σ : J ≃* J) (pUp : JC →* J) :
    (antiInvariantSubgroup J σ) ⧸
        ((twoTorsionSubgroup JC).map pUp).subgroupOf (antiInvariantSubgroup J σ) →*
      J ⧸ pUp.range :=
  QuotientGroup.lift _ ((QuotientGroup.mk' pUp.range).comp (antiInvariantSubgroup J σ).subtype)
    (fun _ hy ↦ by
      rw [Subgroup.mem_subgroupOf] at hy
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      obtain ⟨x, _, hx⟩ := hy
      exact ⟨x, hx⟩)

/-- Definitional equation for `CommGroup.prymAntiInvQuotientHom`. -/
theorem prymAntiInvQuotientHom_def (σ : J ≃* J) (pUp : JC →* J) :
    prymAntiInvQuotientHom σ pUp =
      QuotientGroup.lift _
        ((QuotientGroup.mk' pUp.range).comp (antiInvariantSubgroup J σ).subtype)
        (fun _ hy ↦ by
          rw [Subgroup.mem_subgroupOf] at hy
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff]
          obtain ⟨x, _, hx⟩ := hy
          exact ⟨x, hx⟩) := rfl

/-- Evaluation of `CommGroup.prymAntiInvQuotientHom` on a quotient representative. -/
@[simp, grind =]
theorem prymAntiInvQuotientHom_mk (σ : J ≃* J) (pUp : JC →* J)
    (y : antiInvariantSubgroup J σ) :
    prymAntiInvQuotientHom σ pUp (QuotientGroup.mk y) = QuotientGroup.mk (y : J) := rfl

/-- The canonical Prym quotient homomorphism `prymAntiInvQuotientHom` is injective. -/
theorem prymAntiInvQuotientHom_injective {σ : J ≃* J} {pUp : JC →* J}
    (hpUp : Function.Injective pUp) {normMap : J →* JC}
    (hNormUp : ∀ x, normMap (pUp x) = x ^ 2)
    (hUpNorm : ∀ y, pUp (normMap y) = y * σ y)
    (hσUp : ∀ x, σ (pUp x) = pUp x) :
    Function.Injective (prymAntiInvQuotientHom σ pUp) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker, prymAntiInvQuotientHom_mk, QuotientGroup.eq_one_iff] at hq
  have hy_mem : (y : J) ∈ pUp.range ⊓ antiInvariantSubgroup J σ := ⟨hq, y.2⟩
  rw [range_inf_antiInvariantSubgroup_eq_map_twoTorsionSubgroup hpUp hNormUp hUpNorm hσUp] at hy_mem
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact hy_mem

/-- **Prym group isomorphism**: when `J` is $2$-divisible,
`J(Σ)⁻ / p^*(J(C)[2]) ≃* J(Σ) / p^*(J(C))`. -/
@[expose] noncomputable def prymAntiInvEquivQuotient {σ : J ≃* J}
    (hσ : σ.trans σ = MulEquiv.refl J) {pUp : JC →* J}
    (hpUp : Function.Injective pUp) {normMap : J →* JC}
    (hNormUp : ∀ x, normMap (pUp x) = x ^ 2)
    (hUpNorm : ∀ y, pUp (normMap y) = y * σ y)
    (hσUp : ∀ x, σ (pUp x) = pUp x)
    (hdiv : ∀ y : J, ∃ n : J, n ^ 2 = y) :
    (antiInvariantSubgroup J σ) ⧸
        ((twoTorsionSubgroup JC).map pUp).subgroupOf (antiInvariantSubgroup J σ) ≃*
      J ⧸ pUp.range :=
  MulEquiv.ofBijective (prymAntiInvQuotientHom σ pUp)
    ⟨prymAntiInvQuotientHom_injective hpUp hNormUp hUpNorm hσUp, fun q ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨n, hn⟩ := hdiv y
      have hσσ : σ (σ n) = n := DFunLike.congr_fun hσ n
      let y' : antiInvariantSubgroup J σ :=
        ⟨n * (σ n)⁻¹, by
          rw [mem_antiInvariantSubgroup_iff, map_mul, map_inv, hσσ]
          calc
            n * (σ n)⁻¹ * (σ n * n⁻¹) = (n * n⁻¹) * ((σ n)⁻¹ * σ n) := by ac_rfl
            _ = 1 := by simp⟩
      refine ⟨QuotientGroup.mk y', ?_⟩
      rw [prymAntiInvQuotientHom_mk, QuotientGroup.eq]
      refine ⟨normMap n, ?_⟩
      rw [hUpNorm n, ← hn, sq]
      change n * σ n = (n * (σ n)⁻¹)⁻¹ * (n * n)
      rw [mul_inv, inv_inv]
      calc
        n * σ n = (n⁻¹ * n) * n * σ n := by simp
        _ = n⁻¹ * σ n * (n * n) := by ac_rfl⟩

/-- Definitional equation for `CommGroup.prymAntiInvEquivQuotient`. -/
theorem prymAntiInvEquivQuotient_def {σ : J ≃* J}
    (hσ : σ.trans σ = MulEquiv.refl J) {pUp : JC →* J}
    (hpUp : Function.Injective pUp) {normMap : J →* JC}
    (hNormUp : ∀ x, normMap (pUp x) = x ^ 2)
    (hUpNorm : ∀ y, pUp (normMap y) = y * σ y)
    (hσUp : ∀ x, σ (pUp x) = pUp x)
    (hdiv : ∀ y : J, ∃ n : J, n ^ 2 = y) :
    (prymAntiInvEquivQuotient hσ hpUp hNormUp hUpNorm hσUp hdiv).toMonoidHom =
      prymAntiInvQuotientHom σ pUp := rfl

/-- Evaluation of `CommGroup.prymAntiInvEquivQuotient` on a quotient representative. -/
@[simp, grind =]
theorem prymAntiInvEquivQuotient_mk {σ : J ≃* J}
    (hσ : σ.trans σ = MulEquiv.refl J) {pUp : JC →* J}
    (hpUp : Function.Injective pUp) {normMap : J →* JC}
    (hNormUp : ∀ x, normMap (pUp x) = x ^ 2)
    (hUpNorm : ∀ y, pUp (normMap y) = y * σ y)
    (hσUp : ∀ x, σ (pUp x) = pUp x)
    (hdiv : ∀ y : J, ∃ n : J, n ^ 2 = y)
    (y : antiInvariantSubgroup J σ) :
    prymAntiInvEquivQuotient hσ hpUp hNormUp hUpNorm hσUp hdiv (QuotientGroup.mk y) =
      QuotientGroup.mk (y : J) := rfl

end PrymQuotient

end CommGroup

namespace MulAction

section TorsorDescent

/-- **Canonical torsor descent invariance**: for a free and transitive `MulAction G T` of a
commutative group `G` and any subgroup `H ≤ G`, shifting the basepoint `t₀ ∈ T` by `h ∈ H` leaves
the induced bijection `(Quotient (MulAction.orbitRel H T)) ≃ G ⧸ H` completely unchanged. -/
theorem equivSubgroupOrbitsQuotientGroup_smul_eq {G T : Type*} [CommGroup G] [MulAction G T]
    [IsPretransitive G T] [IsCancelSMul G T] (H : Subgroup G) (t₀ : T) (h : H) :
    equivSubgroupOrbitsQuotientGroup ((h : G) • t₀) H =
      equivSubgroupOrbitsQuotientGroup t₀ H := by
  ext q
  obtain ⟨y, rfl⟩ := Quotient.mk''_surjective q
  change (equivSubgroupOrbitsQuotientGroup ((h : G) • t₀) H) ⟦y⟧ =
    (equivSubgroupOrbitsQuotientGroup t₀ H) ⟦y⟧
  have h1 := (equivSubgroupOrbitsQuotientGroup ((h : G) • t₀) H).symm_apply_apply ⟦y⟧
  have h0 := (equivSubgroupOrbitsQuotientGroup t₀ H).symm_apply_apply ⟦y⟧
  obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective
    ((equivSubgroupOrbitsQuotientGroup ((h : G) • t₀) H) ⟦y⟧)
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective ((equivSubgroupOrbitsQuotientGroup t₀ H) ⟦y⟧)
  rw [← hg₁] at h1
  rw [← hg₀] at h0
  rw [← hg₁, ← hg₀]
  have hq₁ : Quotient.mk'' (g₁⁻¹ • ((h : G) • t₀)) = Quotient.mk'' y := h1
  have hq₀ : Quotient.mk'' (g₀⁻¹ • t₀) = Quotient.mk'' y := h0
  rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff] at hq₁ hq₀
  obtain ⟨k₁, hk₁⟩ := hq₁
  obtain ⟨k₀, hk₀⟩ := hq₀
  have hk₁' : (k₁ : G) • y = g₁⁻¹ • ((h : G) • t₀) := hk₁
  have hk₀' : (k₀ : G) • y = g₀⁻¹ • t₀ := hk₀
  have hsmul : ((k₁ : G)⁻¹ * g₁⁻¹ * (h : G)) • t₀ = ((k₀ : G)⁻¹ * g₀⁻¹) • t₀ := by
    calc
      ((k₁ : G)⁻¹ * g₁⁻¹ * (h : G)) • t₀ = (k₁ : G)⁻¹ • (g₁⁻¹ • ((h : G) • t₀)) := by
        rw [mul_smul, mul_smul]
      _ = (k₁ : G)⁻¹ • ((k₁ : G) • y) := by rw [hk₁']
      _ = y := inv_smul_smul (k₁ : G) y
      _ = (k₀ : G)⁻¹ • ((k₀ : G) • y) := (inv_smul_smul (k₀ : G) y).symm
      _ = (k₀ : G)⁻¹ • (g₀⁻¹ • t₀) := by rw [hk₀']
      _ = ((k₀ : G)⁻¹ * g₀⁻¹) • t₀ := by rw [mul_smul]
  have heq : (k₁ : G)⁻¹ * g₁⁻¹ * (h : G) = (k₀ : G)⁻¹ * g₀⁻¹ :=
    IsCancelSMul.right_cancel _ _ t₀ hsmul
  rw [QuotientGroup.eq]
  have hmem : g₁⁻¹ * g₀ = (k₁ : G) * (k₀ : G)⁻¹ * (h : G)⁻¹ := by
    have hmul := congrArg (fun z ↦ (k₁ : G) * z * (h : G)⁻¹) heq
    calc
      g₁⁻¹ * g₀ = ((k₁ : G) * ((k₁ : G)⁻¹ * g₁⁻¹ * (h : G)) * (h : G)⁻¹) * g₀ := by
        simp [mul_assoc]
      _ = ((k₁ : G) * ((k₀ : G)⁻¹ * g₀⁻¹) * (h : G)⁻¹) * g₀ := by rw [hmul]
      _ = (k₁ : G) * (k₀ : G)⁻¹ * (h : G)⁻¹ * (g₀⁻¹ * g₀) := by ac_rfl
      _ = (k₁ : G) * (k₀ : G)⁻¹ * (h : G)⁻¹ := by simp
  rw [hmem]
  exact H.mul_mem (H.mul_mem k₁.2 (H.inv_mem k₀.2)) (H.inv_mem h.2)

/-- **Canonical Prym torsor descent**: for any `MulAction` torsor `T` over
`G := CommGroup.antiInvariantSubgroup J σ` and any subgroup `H ≤ G`, shifting a chosen
basepoint `t₀ ∈ T` to `t₁ = h • t₀` in the same `H`-orbit leaves the induced bijection
`Quotient (MulAction.orbitRel H T) ≃ G ⧸ H` completely unchanged. -/
theorem prymTorsorOrbitEquivQuotient_invariant {J : Type*} [CommGroup J] (σ : J ≃* J)
    (T : Type*) [MulAction (CommGroup.antiInvariantSubgroup J σ) T]
    [IsPretransitive (CommGroup.antiInvariantSubgroup J σ) T]
    [IsCancelSMul (CommGroup.antiInvariantSubgroup J σ) T]
    (H : Subgroup (CommGroup.antiInvariantSubgroup J σ)) (t₀ : T) (h : H) :
    equivSubgroupOrbitsQuotientGroup ((h : CommGroup.antiInvariantSubgroup J σ) • t₀) H =
      equivSubgroupOrbitsQuotientGroup t₀ H :=
  equivSubgroupOrbitsQuotientGroup_smul_eq H t₀ h

end TorsorDescent

end MulAction

/-! ### Curve double-cover genus, quadratic differentials, and Prym Euler characteristic -/

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

open scoped PaperLib.AlgebraicGeometry.Curves

variable {k : Type*} [Field k]

/-- **Double-cover genus formula** for a separable degree-$2$ morphism `p : X ⟶ C` with
ramification degree `4g(C) - 4`: `g(X) = 4g(C) - 3`. -/
theorem Hom.genus_eq_four_mul_sub_three {X C : RegularProperCurveCat k} (p : X ⟶ C)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hC : IsIntegrallyClosedIn k C.toScheme.functionField)
    (hp : PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable p)
    (hdeg : PaperLib.AlgebraicGeometry.Curves.Hom.degree p = 2) (hgC : 2 ≤ C.toScheme.genus k)
    (hram : SchemeWeilDivisor.relativeDegree (X.toScheme ↘ _root_.AlgebraicGeometry.Spec (.of k))
      (PaperLib.AlgebraicGeometry.Curves.Hom.ramificationDivisor p hp) =
      4 * (C.toScheme.genus k : ℤ) - 4) :
    X.toScheme.genus k = 4 * C.toScheme.genus k - 3 := by
  have hrh := PaperLib.AlgebraicGeometry.Curves.Hom.riemann_hurwitz p hX hC hp
  rw [hdeg, hram] at hrh
  omega

/-- **Double-cover genus formula in characteristic zero** for a degree-$2$ morphism
`p : X ⟶ C` with ramification degree `4g(C) - 4`: `g(X) = 4g(C) - 3`. -/
theorem Hom.genus_eq_four_mul_sub_three_of_charZero [CharZero k]
    {X C : RegularProperCurveCat k} (p : X ⟶ C)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hC : IsIntegrallyClosedIn k C.toScheme.functionField)
    (hdeg : PaperLib.AlgebraicGeometry.Curves.Hom.degree p = 2) (hgC : 2 ≤ C.toScheme.genus k)
    (hram : SchemeWeilDivisor.relativeDegree (X.toScheme ↘ _root_.AlgebraicGeometry.Spec (.of k))
      (PaperLib.AlgebraicGeometry.Curves.Hom.ramificationDivisor p
        (PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.of_charZero p)) =
      4 * (C.toScheme.genus k : ℤ) - 4) :
    X.toScheme.genus k = 4 * C.toScheme.genus k - 3 :=
  p.genus_eq_four_mul_sub_three hX hC
    (PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.of_charZero p) hdeg hgC hram

/-- **Tame double-cover genus formula** when `tameRamificationDivisor p hp =
ramificationDivisor p hp`: `g(X) = 4g(C) - 3`. -/
theorem Hom.genus_eq_four_mul_sub_three_of_tame {X C : RegularProperCurveCat k} (p : X ⟶ C)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hC : IsIntegrallyClosedIn k C.toScheme.functionField)
    (hp : PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable p)
    (htame : PaperLib.AlgebraicGeometry.Curves.Hom.tameRamificationDivisor p hp =
      PaperLib.AlgebraicGeometry.Curves.Hom.ramificationDivisor p hp)
    (hdeg : PaperLib.AlgebraicGeometry.Curves.Hom.degree p = 2) (hgC : 2 ≤ C.toScheme.genus k)
    (hram : SchemeWeilDivisor.relativeDegree (X.toScheme ↘ _root_.AlgebraicGeometry.Spec (.of k))
      (PaperLib.AlgebraicGeometry.Curves.Hom.tameRamificationDivisor p hp) =
      4 * (C.toScheme.genus k : ℤ) - 4) :
    X.toScheme.genus k = 4 * C.toScheme.genus k - 3 :=
  p.genus_eq_four_mul_sub_three hX hC hp hdeg hgC (htame ▸ hram)

/-- **Dimension of quadratic differentials**: for a regular proper curve `C` of genus `g ≥ 2` with
exact constant field `k`, `dim_k H⁰(C, ω_C^⊗2) = 3g - 3`. -/
theorem finrankCohomologyZero_curveCanonicalClass_sq (C : RegularProperCurveCat k)
    [IsIntegrallyClosedIn k C.toScheme.functionField] (hg : 2 ≤ C.toScheme.genus k) :
    (LineBundleClass.finrankCohomologyZero k (curveCanonicalClass k C.toScheme ^ 2) : ℤ) =
      3 * (C.toScheme.genus k : ℤ) - 3 := by
  have hlaw := isCurveRiemannRochLaw_cohomology k (C := C.toScheme)
  have hdegκ : LineBundleClass.eulerDegreeAddHom k
      (Additive.ofMul (curveCanonicalClass k C.toScheme)) = 2 * (C.toScheme.genus k : ℤ) - 2 :=
    hlaw.deg_canonical
  have hdeg2 : LineBundleClass.eulerDegreeAddHom k
      (Additive.ofMul (curveCanonicalClass k C.toScheme ^ 2)) =
      4 * (C.toScheme.genus k : ℤ) - 4 := by
    rw [sq, ofMul_mul, map_add, hdegκ]
    ring
  have hlt : 2 * (C.toScheme.genus k : ℤ) - 2 <
      LineBundleClass.eulerDegreeAddHom k
        (Additive.ofMul (curveCanonicalClass k C.toScheme ^ 2)) := by
    rw [hdeg2]
    omega
  rw [hlaw.h0_eq_of_two_mul_genus_sub_two_lt_deg hlt, hdeg2]
  ring

/-- **Prym Euler characteristic vanishing**: on a regular proper curve `X` of genus `4g - 3`
(`g ≥ 2`) with exact constant field `k`, every line bundle `ℳ` of class `M` and degree `4g - 4`
has Euler characteristic `h⁰(X, M) - h¹(X, ℳ) = 0`. -/
theorem finrankCohomologyZero_sub_h1_eq_zero_of_genus
    (X : RegularProperCurveCat k) [hk : IsIntegrallyClosedIn k X.toScheme.functionField]
    {g : ℕ} (hg : 2 ≤ g) (hgX : X.toScheme.genus k = 4 * g - 3)
    {M : LineBundleClass X.toScheme} {ℳ : InvertibleSheaf X.toScheme}
    (hℳ : LineBundleClass.mk ℳ = M)
    (hdeg : LineBundleClass.eulerDegreeAddHom k (Additive.ofMul M) = 4 * (g : ℤ) - 4) :
    (LineBundleClass.finrankCohomologyZero k M : ℤ) - (InvertibleSheaf.h1 k ℳ : ℤ) = 0 := by
  have hrr := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk ℳ
  have hdegℳ : ℳ.eulerDegree k = 4 * (g : ℤ) - 4 := by
    rw [← LineBundleClass.eulerDegree_mk, hℳ]
    simpa only [LineBundleClass.eulerDegreeAddHom_apply, toMul_ofMul] using hdeg
  have h0ℳ : LineBundleClass.finrankCohomologyZero k M = ℳ.h0 k := by
    rw [← hℳ, LineBundleClass.finrankCohomologyZero_mk, InvertibleSheaf.h0_def]
  have hgX' : (X.toScheme.genus k : ℤ) = 4 * (g : ℤ) - 3 := by
    rw [hgX]
    omega
  rw [h0ℳ, hrr, hdegℳ, hgX']
  ring

end TauCeti.AlgebraicGeometry.RegularProperCurveCat

/-! ### Nontrivial `[Nontrivial]` witnesses and sharpness counterexamples -/

namespace AddCommGroup

/-- **Positive homology witness on `ℤ × ℤ`**: with `σ(a, b) = (b, a)`, `pDown(a, b) = a + b`,
and `pUp c = (c, c)`, all double-cover identities hold, `antiInvariantSubgroup (ℤ × ℤ) σ` is
nontrivial, the sequence $0 \to A^- \to \mathbb{Z}^2 \to \mathbb{Z} \to 0$ is exact, and
`CharacterGroup (antiInvariantSubgroup (ℤ × ℤ) σ)` splits as
`CharacterGroup (ℤ × ℤ) ⧸ (characterRes pDown).range`. -/
theorem doubleCoverHomology_witness_intProd :
    let σ : (ℤ × ℤ) ≃+ (ℤ × ℤ) := AddEquiv.prodComm
    let pDown : (ℤ × ℤ) →+ ℤ := (AddMonoidHom.id ℤ).coprod (AddMonoidHom.id ℤ)
    let pUp : ℤ →+ (ℤ × ℤ) := (AddMonoidHom.id ℤ).prod (AddMonoidHom.id ℤ)
    Nontrivial (antiInvariantSubgroup (ℤ × ℤ) σ) ∧
      σ.toAddMonoidHom.comp pUp = pUp ∧
      Function.Injective pUp ∧
      pDown.ker = antiInvariantSubgroup (ℤ × ℤ) σ ∧
      Function.Exact (antiInvariantSubgroup (ℤ × ℤ) σ).subtype pDown ∧
      Set.range (fun φ : ℤ →+ ℤ ↦ φ.comp pDown) =
        (invariantSubgroup ((ℤ × ℤ) →+ ℤ) σ.symm.addMonoidHomCongrLeft : Set ((ℤ × ℤ) →+ ℤ)) ∧
      Nonempty (TauCeti.CharacterGroup (antiInvariantSubgroup (ℤ × ℤ) σ) ≃*
        TauCeti.CharacterGroup (ℤ × ℤ) ⧸ (TauCeti.characterRes pDown).range) := by
  intro σ pDown pUp
  have hσ : σ.trans σ = AddEquiv.refl (ℤ × ℤ) := rfl
  have hσUp : σ.toAddMonoidHom.comp pUp = pUp := rfl
  have hpDown : Function.Surjective pDown := fun c ↦ ⟨(c, 0), add_zero c⟩
  have hDownUp : pDown.comp pUp = (2 : ℕ) • AddMonoidHom.id ℤ := by
    refine AddMonoidHom.ext fun c ↦ ?_
    change c + c = 2 • c
    exact (two_nsmul c).symm
  have hUpDown : pUp.comp pDown = AddMonoidHom.id (ℤ × ℤ) + σ.toAddMonoidHom := by
    ext ⟨a, b⟩
    · rfl
    · exact add_comm a b
  let s : ℤ →+ ℤ × ℤ :=
    { toFun := fun c ↦ (c, 0), map_zero' := rfl, map_add' := fun _ _ ↦ by simp }
  have hs : pDown.comp s = AddMonoidHom.id ℤ :=
    AddMonoidHom.ext fun c ↦ add_zero c
  have hne : (⟨(1, -1), by simp [σ]⟩ : antiInvariantSubgroup (ℤ × ℤ) σ) ≠ 0 :=
    fun h0 ↦ absurd (congrArg (fun z ↦ z.1.1) h0) one_ne_zero
  exact ⟨⟨⟨_, 0, hne⟩⟩, hσUp, pUp_injective_of_doubleCover hDownUp,
    ker_pDown_eq_antiInvariantSubgroup hDownUp hUpDown,
    exact_antiInvariantSubgroup_subtype hDownUp hUpDown,
    range_comp_pDown_eq_invariantSubgroup hσ hpDown hDownUp hUpDown,
    ⟨TauCeti.characterGroupAntiInvariantEquivQuotient hpDown hDownUp hUpDown s hs⟩⟩

/-- **Sharpness counterexample with $2$-torsion (`ZMod 2 × ZMod 2`)**: on `A = B = ZMod 2 × ZMod 2`
with `σ = id`, `pDown = id`, and `pUp = 0`, all algebraic double-cover identities hold, yet
`IsAddTorsionFree B` fails and `pUp` is not injective, `pDown.ker ≠ antiInvariantSubgroup A σ`,
and exactness fails at `A`. -/
theorem not_doubleCoverHomology_zmod2Prod :
    Nontrivial (ZMod 2 × ZMod 2) ∧
      ((AddEquiv.refl (ZMod 2 × ZMod 2)).trans (AddEquiv.refl (ZMod 2 × ZMod 2)) =
        AddEquiv.refl (ZMod 2 × ZMod 2)) ∧
      Function.Surjective (AddMonoidHom.id (ZMod 2 × ZMod 2)) ∧
      ((AddMonoidHom.id (ZMod 2 × ZMod 2)).comp (0 : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2) =
        (2 : ℕ) • AddMonoidHom.id (ZMod 2 × ZMod 2)) ∧
      ((0 : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2).comp (AddMonoidHom.id (ZMod 2 × ZMod 2)) =
        AddMonoidHom.id (ZMod 2 × ZMod 2) +
          (AddEquiv.refl (ZMod 2 × ZMod 2)).toAddMonoidHom) ∧
      ¬ Function.Injective (0 : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2) ∧
      (AddMonoidHom.id (ZMod 2 × ZMod 2)).ker ≠
        antiInvariantSubgroup (ZMod 2 × ZMod 2) (AddEquiv.refl (ZMod 2 × ZMod 2)) ∧
      ¬ Function.Exact
        (antiInvariantSubgroup (ZMod 2 × ZMod 2) (AddEquiv.refl (ZMod 2 × ZMod 2))).subtype
        (AddMonoidHom.id (ZMod 2 × ZMod 2)) := by
  have h2 : (2 : ℕ) • AddMonoidHom.id (ZMod 2 × ZMod 2) = 0 := by
    ext ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;> decide
  have hid2 : AddMonoidHom.id (ZMod 2 × ZMod 2) +
      (AddEquiv.refl (ZMod 2 × ZMod 2)).toAddMonoidHom = 0 := by
    ext ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;> decide
  refine ⟨inferInstance, rfl, Function.surjective_id, by rw [h2]; rfl, by rw [hid2]; rfl,
    ?_, ?_, ?_⟩
  · intro hinj
    have h01 : ((1 : ZMod 2), (0 : ZMod 2)) = (0, 0) := hinj rfl
    exact absurd (congrArg Prod.fst h01) (by decide)
  · intro hker
    have hmem : ((1 : ZMod 2), (0 : ZMod 2)) ∈
        antiInvariantSubgroup (ZMod 2 × ZMod 2) (AddEquiv.refl (ZMod 2 × ZMod 2)) := by
      simp only [mem_antiInvariantSubgroup_iff, AddEquiv.refl_apply, Prod.neg_mk, Prod.mk.injEq]
      decide
    rw [← hker, AddMonoidHom.mem_ker, AddMonoidHom.id_apply] at hmem
    exact absurd (congrArg Prod.fst hmem) (by decide)
  · intro hex
    have hmem : ((1 : ZMod 2), (0 : ZMod 2)) ∈
        antiInvariantSubgroup (ZMod 2 × ZMod 2) (AddEquiv.refl (ZMod 2 × ZMod 2)) := by
      simp only [mem_antiInvariantSubgroup_iff, AddEquiv.refl_apply, Prod.neg_mk, Prod.mk.injEq]
      decide
    have h0 := (hex ((1 : ZMod 2), (0 : ZMod 2))).mpr ⟨⟨_, hmem⟩, rfl⟩
    exact absurd (congrArg Prod.fst h0) (by decide)

end AddCommGroup

namespace CommGroup

/-- **Positive Prym quotient witness on `ℂˣ × ℂˣ`**: with `σ(u, v) = (v, u)`, `pUp z = (z, z)`,
and `norm(u, v) = u * v`, `ℂˣ × ℂˣ` is $2$-divisible, both sides of `prymAntiInvEquivQuotient`
are nontrivial, and `prymAntiInvEquivQuotient` yields an explicit multiplicative isomorphism. -/
theorem prymQuotient_witness_complexUnitsProd :
    let σ : (ℂˣ × ℂˣ) ≃* (ℂˣ × ℂˣ) := MulEquiv.prodComm
    let pUp : ℂˣ →* (ℂˣ × ℂˣ) := (MonoidHom.id ℂˣ).prod (MonoidHom.id ℂˣ)
    Nontrivial (antiInvariantSubgroup (ℂˣ × ℂˣ) σ) ∧
      Nontrivial ((ℂˣ × ℂˣ) ⧸ pUp.range) ∧
      Nonempty ((antiInvariantSubgroup (ℂˣ × ℂˣ) σ) ⧸
        ((twoTorsionSubgroup ℂˣ).map pUp).subgroupOf
          (antiInvariantSubgroup (ℂˣ × ℂˣ) σ) ≃*
        (ℂˣ × ℂˣ) ⧸ pUp.range) := by
  intro σ pUp
  let normMap : (ℂˣ × ℂˣ) →* ℂˣ := (MonoidHom.id ℂˣ).coprod (MonoidHom.id ℂˣ)
  have hσ : σ.trans σ = MulEquiv.refl (ℂˣ × ℂˣ) := rfl
  have hpUp : Function.Injective pUp := fun _ _ h ↦ congrArg Prod.fst h
  have hNormUp : ∀ x : ℂˣ, normMap (pUp x) = x ^ 2 := fun x ↦ (sq x).symm
  have hUpNorm : ∀ y : ℂˣ × ℂˣ, pUp (normMap y) = y * σ y := fun ⟨u, v⟩ ↦
    Prod.ext rfl (mul_comm u v)
  have hσUp : ∀ x : ℂˣ, σ (pUp x) = pUp x := fun _ ↦ rfl
  have hdiv : ∀ y : ℂˣ × ℂˣ, ∃ n : ℂˣ × ℂˣ, n ^ 2 = y := fun ⟨u, v⟩ ↦ by
    obtain ⟨wu, hwu⟩ := IsAlgClosed.isSquare (u : ℂ)
    obtain ⟨wv, hwv⟩ := IsAlgClosed.isSquare (v : ℂ)
    have hwu0 : wu ≠ 0 := fun h ↦ u.ne_zero (by rw [hwu, h, mul_zero])
    have hwv0 : wv ≠ 0 := fun h ↦ v.ne_zero (by rw [hwv, h, mul_zero])
    refine ⟨(Units.mk0 wu hwu0, Units.mk0 wv hwv0), ?_⟩
    ext1 <;> apply Units.ext <;> simp [sq, hwu, hwv]
  let twoU : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero
  have hanti_ne : (⟨(twoU, twoU⁻¹), by simp [σ]⟩ :
      antiInvariantSubgroup (ℂˣ × ℂˣ) σ) ≠ 1 := by
    intro h1
    have h21 : (twoU : ℂ) = 1 := congrArg (fun z ↦ ((z.1.1 : ℂˣ) : ℂ)) h1
    change (2 : ℂ) = 1 at h21
    norm_num at h21
  have hquot_ne : QuotientGroup.mk (twoU, (1 : ℂˣ)) ≠
      (1 : (ℂˣ × ℂˣ) ⧸ pUp.range) := by
    intro h1
    rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range] at h1
    obtain ⟨z, hz⟩ := h1
    have h2z : z = twoU := congrArg Prod.fst hz
    have h1z : z = 1 := congrArg Prod.snd hz
    have h21 : ((twoU : ℂˣ) : ℂ) = (1 : ℂ) := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (h2z.symm.trans h1z)
    change (2 : ℂ) = 1 at h21
    norm_num at h21
  exact ⟨⟨⟨_, 1, hanti_ne⟩⟩, ⟨⟨_, 1, hquot_ne⟩⟩,
    ⟨prymAntiInvEquivQuotient hσ hpUp hNormUp hUpNorm hσUp hdiv⟩⟩

/-- **Sharpness counterexample without $2$-divisibility (`ℤ × ℤ` multiplicative)**: on
`JC = Multiplicative ℤ` and `J = Multiplicative ℤ × Multiplicative ℤ` with `σ(u, v) = (v, u)`,
`pUp z = (z, z)`, and `norm(u, v) = u * v`, all Prym norm/involution identities hold, yet
$2$-divisibility fails and `prymAntiInvQuotientHom` is not surjective (missing `[(1, 0)]`). -/
theorem not_surjective_prymAntiInvQuotientHom_intProd :
    let σ : (Multiplicative ℤ × Multiplicative ℤ) ≃* (Multiplicative ℤ × Multiplicative ℤ) :=
      MulEquiv.prodComm
    let pUp : Multiplicative ℤ →* (Multiplicative ℤ × Multiplicative ℤ) :=
      (MonoidHom.id (Multiplicative ℤ)).prod (MonoidHom.id (Multiplicative ℤ))
    let normMap : (Multiplicative ℤ × Multiplicative ℤ) →* Multiplicative ℤ :=
      (MonoidHom.id (Multiplicative ℤ)).coprod (MonoidHom.id (Multiplicative ℤ))
    Nontrivial (Multiplicative ℤ × Multiplicative ℤ) ∧
      Function.Injective pUp ∧
      (∀ x, normMap (pUp x) = x ^ 2) ∧
      (∀ y, pUp (normMap y) = y * σ y) ∧
      (∀ x, σ (pUp x) = pUp x) ∧
      ¬ (∀ y : Multiplicative ℤ × Multiplicative ℤ,
        ∃ n : Multiplicative ℤ × Multiplicative ℤ, n ^ 2 = y) ∧
      ¬ Function.Surjective (prymAntiInvQuotientHom σ pUp) := by
  intro σ pUp normMap
  refine ⟨inferInstance, fun _ _ h ↦ congrArg Prod.fst h, fun x ↦ (sq x).symm,
    fun ⟨u, v⟩ ↦ Prod.ext rfl (mul_comm u v), fun _ ↦ rfl, fun hdiv ↦ ?_, fun hsurj ↦ ?_⟩
  · obtain ⟨⟨n₁, n₂⟩, hn⟩ :=
      hdiv ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) :
        Multiplicative ℤ × Multiplicative ℤ)
    have h1 : (n₁ ^ 2).toAdd = (1 : ℤ) := congrArg (fun p ↦ p.1.toAdd) hn
    rw [toAdd_pow, nsmul_eq_mul] at h1
    omega
  · obtain ⟨q, hq⟩ :=
      hsurj (QuotientGroup.mk ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) :
        Multiplicative ℤ × Multiplicative ℤ))
    obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := QuotientGroup.mk_surjective q
    rw [prymAntiInvQuotientHom_mk, QuotientGroup.eq] at hq
    obtain ⟨c, hc⟩ := hq
    have hAnti : a.toAdd + b.toAdd = 0 := by
      have h := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ p.1.toAdd) hab
      simpa [σ] using h
    have hFst : -(a.toAdd) + 1 = c.toAdd := by
      have h := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ p.1.toAdd) hc
      simpa [pUp] using h.symm
    have hSnd : -(b.toAdd) + 0 = c.toAdd := by
      have h := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ p.2.toAdd) hc
      simpa [pUp] using h.symm
    omega

end CommGroup
