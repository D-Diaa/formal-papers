module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Group

/-!
# Subgroup Fusion Categories: Core API, Group-Induced Systems, and Equivalences

Category-theoretic foundation of fusion systems over an arbitrary (not necessarily finite)
multiplicative group $P$ following Aschbacher--Kessar--Oliver, Craven, and Puig: conjugation and
image-corestriction subgroup homomorphisms, the core carrier `PaperLib.SubgroupFusion P` (morphisms
`Hom`, isomorphisms `Iso`, automorphism groups `Aut`, `autP`, `innSubgroup`, outer automorphisms
`Out`, and $\mathcal{F}$-conjugacy `IsConjugate`), group-induced systems `ofGroupHom` (for arbitrary
possibly infinite ambient groups $G$), `ofSubgroup`, and `universal`, fusion-system isomorphisms
`Equiv` / `IsIso` with transport of automorphisms and group-induced systems, and `[Nontrivial]`
positive and negative witnesses.

## Main definitions

- `PaperLib.Subgroup.conjHom`, `PaperLib.Subgroup.rangeHom`, `PaperLib.Subgroup.rangeInvHom`,
  `PaperLib.Subgroup.normalizerConjHom`:
  conjugation homomorphisms, image corestriction and inversion, and the normalizer conjugation
  action.
- `PaperLib.SubgroupFusion`, `PaperLib.SubgroupFusion.Hom`, `PaperLib.SubgroupFusion.Iso`,
  `PaperLib.SubgroupFusion.Aut`, `PaperLib.SubgroupFusion.autP`,
  `PaperLib.SubgroupFusion.innSubgroup`, `PaperLib.SubgroupFusion.Out`,
  `PaperLib.SubgroupFusion.IsConjugate`:
  core fusion category carrier, isomorphism sets, automorphism hierarchy, and conjugacy.
- `PaperLib.SubgroupFusion.ofGroupHom`, `PaperLib.SubgroupFusion.ofSubgroup`,
  `PaperLib.SubgroupFusion.universal`:
  arbitrary-group-induced and universal fusion systems.
- `PaperLib.SubgroupFusion.subgroupMapEquiv`, `PaperLib.SubgroupFusion.mapHom`,
  `PaperLib.SubgroupFusion.Equiv`, `PaperLib.SubgroupFusion.IsIso`,
  `PaperLib.SubgroupFusion.ofGroupHomEquiv`, `PaperLib.SubgroupFusion.ofSubgroupMapEquiv`:
  fusion-system isomorphisms and transport constructions.

## Main results

- `PaperLib.Subgroup.ker_normalizerConjHom`: kernel of the normalizer conjugation action is
  $C_P(Q)$.
- `PaperLib.SubgroupFusion.hom_of_coe_eq`, `PaperLib.SubgroupFusion.inclusion_mem`,
  `PaperLib.SubgroupFusion.codRestrict_mem`, `PaperLib.SubgroupFusion.restrict_mem`,
  `PaperLib.SubgroupFusion.iso_symm`, `PaperLib.SubgroupFusion.equivalence_isConjugate`:
  domain/codomain restriction API, Axiom (II) inversion, and equivalence of
  $\mathcal{F}$-conjugacy.
- `PaperLib.SubgroupFusion.ofGroupHom_isConjugate_iff`: conjugacy in group-induced fusion
  systems.
- `PaperLib.SubgroupFusion.Equiv.autMulEquiv`, `PaperLib.SubgroupFusion.Equiv.autP_map`,
  `PaperLib.SubgroupFusion.Equiv.outMulEquiv`:
  transport of automorphisms and outer automorphisms under fusion-system isomorphisms.
- `PaperLib.SubgroupFusion.isConjugate_universal_zmod_two_prod`,
  `PaperLib.SubgroupFusion.not_isConjugate_ofSubgroup_top_zmod_prod`,
  `PaperLib.SubgroupFusion.not_isIso_ofSubgroup_top_universal_zmod_two_prod`:
  positive and negative `[Nontrivial]` witnesses for `SubgroupFusion`, `IsConjugate`, and `IsIso`.

## References

- M. Aschbacher, R. Kessar, and B. Oliver, *Fusion Systems in Algebra and Topology*,
  London Math. Soc. Lecture Note Ser. 391, Cambridge Univ. Press, 2011,
  doi:10.1017/cbo9781139003841.
- C. Broto, R. Levi, and B. Oliver, *The homotopy theory of fusion systems*, J. Amer. Math. Soc.
  16 (2003), 779–856, doi:10.1090/s0894-0347-03-00434-x.
- D. A. Craven, *The Theory of Fusion Systems*, Cambridge Stud. Adv. Math. 131, Cambridge Univ.
  Press, 2011, doi:10.1017/cbo9780511794506.
- L. Puig, *Frobenius categories*, J. Algebra 303 (2006), 309–357,
  doi:10.1016/j.jalgebra.2006.01.023.
-/

public section

open scoped Pointwise

universe u v w

namespace PaperLib

/-! ### Subgroup Conjugation and Range Maps -/

namespace Subgroup

section SubgroupMaps

variable {P : Type u} [Group P]

/-- Conjugation homomorphism $Q \to R$ induced by $p \in P$ satisfying $p Q p^{-1} \le R$. -/
@[expose] def conjHom (Q R : _root_.Subgroup P) (p : P) (hp : ∀ q ∈ Q, p * q * p⁻¹ ∈ R) :
    Q →* R where
  toFun x := ⟨p * x.1 * p⁻¹, hp x.1 x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

/-- Ambient value of `conjHom Q R p hp` on an element `x : Q`. -/
@[simp] theorem conjHom_apply {Q R : _root_.Subgroup P} (p : P)
    (hp : ∀ q ∈ Q, p * q * p⁻¹ ∈ R) (x : Q) :
    (conjHom Q R p hp x : P) = p * (x : P) * p⁻¹ := rfl

/-- Conjugation by `1` coincides with the subgroup inclusion `Q ≤ R`. -/
@[simp] theorem conjHom_one {Q R : _root_.Subgroup P} (h : Q ≤ R) :
    conjHom Q R 1 (fun q hq ↦ by simpa using h hq) = _root_.Subgroup.inclusion h := by
  ext x; simp

/-- Corestriction of `φ : Q →* R` onto its image `(R.subtype.comp φ).range` in `P`. -/
@[expose] def rangeHom {Q R : _root_.Subgroup P} (φ : Q →* R) :
    Q →* (R.subtype.comp φ).range :=
  (R.subtype.comp φ).rangeRestrict

/-- Ambient value of `rangeHom φ` on an element `x : Q`. -/
@[simp] theorem rangeHom_apply {Q R : _root_.Subgroup P} (φ : Q →* R) (x : Q) :
    (rangeHom φ x : P) = (φ x : P) := rfl

/-- Inverse isomorphism from `(R.subtype.comp φ).range` back to `Q` for injective `φ`. -/
@[expose] noncomputable def rangeInvHom {Q R : _root_.Subgroup P} (φ : Q →* R)
    (hφ : Function.Injective φ) :
    (R.subtype.comp φ).range →* Q :=
  (MonoidHom.ofInjective (fun _ _ h ↦ hφ (Subtype.ext h))).symm.toMonoidHom

/-- Left-inverse identity for `rangeInvHom` composed with `rangeHom`. -/
@[simp] theorem rangeInvHom_apply_rangeHom {Q R : _root_.Subgroup P} (φ : Q →* R)
    (hφ : Function.Injective φ) (x : Q) : rangeInvHom φ hφ (rangeHom φ x) = x :=
  (MonoidHom.ofInjective (fun _ _ h ↦ hφ (Subtype.ext h))).symm_apply_apply x

/-- Right-inverse identity for `rangeHom` composed with `rangeInvHom`. -/
@[simp] theorem rangeHom_rangeInvHom {Q R : _root_.Subgroup P} (φ : Q →* R)
    (hφ : Function.Injective φ) (y : (R.subtype.comp φ).range) :
    rangeHom φ (rangeInvHom φ hφ y) = y :=
  (MonoidHom.ofInjective (fun _ _ h ↦ hφ (Subtype.ext h))).apply_symm_apply y

/-- Conjugation homomorphism from the normalizer $N_P(Q)$ to $\mathrm{Aut}(Q)$. -/
@[expose] def normalizerConjHom (Q : _root_.Subgroup P) :
    _root_.Subgroup.normalizer (Q : Set P) →* MulAut Q where
  toFun n :=
    { toFun := fun x ↦
        ⟨n.1 * x.1 * n.1⁻¹, (_root_.Subgroup.mem_normalizer_iff.mp n.2 x.1).mp x.2⟩
      invFun := fun x ↦ ⟨n.1⁻¹ * x.1 * n.1,
        by simpa using (_root_.Subgroup.mem_normalizer_iff.mp (inv_mem n.2) x.1).mp x.2⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun _ ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp [mul_assoc]

/-- Ambient value of `normalizerConjHom Q n` on an element `x : Q`. -/
@[simp] theorem normalizerConjHom_apply (Q : _root_.Subgroup P)
    (n : _root_.Subgroup.normalizer (Q : Set P)) (x : Q) :
    (normalizerConjHom Q n x : P) = (n : P) * (x : P) * (n : P)⁻¹ := rfl

/-- The kernel of the normalizer conjugation action $N_P(Q) \to \mathrm{Aut}(Q)$ is $C_P(Q)$. -/
theorem ker_normalizerConjHom (Q : _root_.Subgroup P) :
    (normalizerConjHom Q).ker =
      (_root_.Subgroup.centralizer (Q : Set P)).subgroupOf
        (_root_.Subgroup.normalizer (Q : Set P)) := by
  ext n; simp only [MonoidHom.mem_ker, DFunLike.ext_iff, Subtype.ext_iff, normalizerConjHom_apply,
    MulAut.one_apply, _root_.Subgroup.mem_subgroupOf, _root_.Subgroup.mem_centralizer_iff,
    SetLike.mem_coe]
  exact ⟨fun h q hq ↦ (mul_inv_eq_iff_eq_mul.mp (h ⟨q, hq⟩)).symm,
    fun h x ↦ mul_inv_eq_iff_eq_mul.mpr (h x.1 x.2).symm⟩

end SubgroupMaps

end Subgroup

/-! ### Core Carrier `SubgroupFusion` -/

/- `homSet` uses `Set (Q →* R)` rather than a direct `... → Prop` field because
`linter.structurePropField` forbids `... → Prop`-valued structure fields; `SubgroupFusion.Hom`
exposes the canonical membership predicate. -/
/-- A fusion category (fusion system) over an arbitrary multiplicative group `P`. -/
structure SubgroupFusion (P : Type u) [Group P] where
  /-- Morphism sets in the fusion system between subgroups `Q` and `R` of `P`. -/
  homSet : ∀ (Q R : _root_.Subgroup P), Set (Q →* R)
  /-- Every fusion morphism is an injective group homomorphism. -/
  injective' : ∀ {Q R : _root_.Subgroup P} {φ : Q →* R}, φ ∈ homSet Q R → Function.Injective φ
  /-- Identity morphisms belong to the fusion system. -/
  id_mem' : ∀ Q : _root_.Subgroup P, MonoidHom.id Q ∈ homSet Q Q
  /-- Fusion morphisms are closed under composition. -/
  comp_mem' : ∀ {Q R T : _root_.Subgroup P} {φ : Q →* R} {ψ : R →* T},
    φ ∈ homSet Q R → ψ ∈ homSet R T → ψ.comp φ ∈ homSet Q T
  /-- Axiom (I): every conjugation homomorphism induced by an element of `P` is in the system. -/
  conj_mem' : ∀ {Q R : _root_.Subgroup P} (p : P) (hp : ∀ q ∈ Q, p * q * p⁻¹ ∈ R),
    Subgroup.conjHom Q R p hp ∈ homSet Q R
  /-- Axiom (IIa): corestriction of any morphism onto its image subgroup is in the system. -/
  range_mem' : ∀ {Q R : _root_.Subgroup P} {φ : Q →* R},
    φ ∈ homSet Q R → Subgroup.rangeHom φ ∈ homSet Q (R.subtype.comp φ).range
  /-- Axiom (IIb): inverse of the image isomorphism of any morphism is in the system. -/
  rangeInv_mem' : ∀ {Q R : _root_.Subgroup P} {φ : Q →* R} (hφ : φ ∈ homSet Q R),
    Subgroup.rangeInvHom φ (injective' hφ) ∈ homSet (R.subtype.comp φ).range Q

namespace SubgroupFusion

section CoreAPI

variable {P : Type u} [Group P]

/-- Membership predicate `ℱ.Hom Q R φ` asserting that `φ : Q →* R` is an `ℱ`-morphism. -/
@[expose] def Hom (ℱ : SubgroupFusion P) (Q R : _root_.Subgroup P) (φ : Q →* R) : Prop :=
  φ ∈ ℱ.homSet Q R

/-- Definitional unfolding of `ℱ.Hom Q R φ`. -/
theorem hom_def (ℱ : SubgroupFusion P) (Q R : _root_.Subgroup P) (φ : Q →* R) :
    ℱ.Hom Q R φ ↔ φ ∈ ℱ.homSet Q R := Iff.rfl

/-- Extensionality for `SubgroupFusion` by morphism membership. -/
@[ext]
theorem ext {ℱ₁ ℱ₂ : SubgroupFusion P}
    (h : ∀ (Q R : _root_.Subgroup P) (φ : Q →* R), ℱ₁.Hom Q R φ ↔ ℱ₂.Hom Q R φ) : ℱ₁ = ℱ₂ := by
  cases ℱ₁ with | mk hs₁ _ _ _ _ _ _ =>
  cases ℱ₂ with | mk hs₂ _ _ _ _ _ _ =>
  have hsets : hs₁ = hs₂ := funext fun Q ↦ funext fun R ↦ Set.ext (h Q R)
  subst hsets; rfl

/-- Two fusion systems over `P` are equal iff they have the same morphisms on all subgroups. -/
theorem hom_ext_iff (ℱ₁ ℱ₂ : SubgroupFusion P) :
    ℱ₁ = ℱ₂ ↔ ∀ (Q R : _root_.Subgroup P) (φ : Q →* R), ℱ₁.Hom Q R φ ↔ ℱ₂.Hom Q R φ :=
  ⟨by rintro rfl _ _ _; rfl, fun h ↦ ext h⟩

/-- Every morphism in `ℱ.Hom Q R` is injective. -/
theorem injective (ℱ : SubgroupFusion P) {Q R : _root_.Subgroup P} {φ : Q →* R}
    (hφ : ℱ.Hom Q R φ) :
    Function.Injective φ := ℱ.injective' hφ

/-- The identity homomorphism on `Q` belongs to `ℱ.Hom Q Q`. -/
@[simp] theorem id_mem (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    ℱ.Hom Q Q (MonoidHom.id Q) :=
  ℱ.id_mem' Q

/-- Fusion morphisms are closed under composition. -/
theorem comp_mem (ℱ : SubgroupFusion P) {Q R T : _root_.Subgroup P} {φ : Q →* R} {ψ : R →* T}
    (hφ : ℱ.Hom Q R φ) (hψ : ℱ.Hom R T ψ) : ℱ.Hom Q T (ψ.comp φ) := ℱ.comp_mem' hφ hψ

/-- Conjugation by any `p : P` mapping `Q` into `R` belongs to `ℱ.Hom Q R`. -/
theorem conj_mem (ℱ : SubgroupFusion P) {Q R : _root_.Subgroup P} (p : P)
    (hp : ∀ q ∈ Q, p * q * p⁻¹ ∈ R) : ℱ.Hom Q R (Subgroup.conjHom Q R p hp) := ℱ.conj_mem' p hp

/-- Corestriction of any `φ ∈ ℱ.Hom Q R` onto its image subgroup lies in `ℱ`. -/
theorem range_mem (ℱ : SubgroupFusion P) {Q R : _root_.Subgroup P} {φ : Q →* R}
    (hφ : ℱ.Hom Q R φ) :
    ℱ.Hom Q (R.subtype.comp φ).range (Subgroup.rangeHom φ) := ℱ.range_mem' hφ

/-- Inverse isomorphism from the image subgroup of `φ ∈ ℱ.Hom Q R` back to `Q` lies in `ℱ`. -/
theorem rangeInv_mem (ℱ : SubgroupFusion P) {Q R : _root_.Subgroup P} {φ : Q →* R}
    (hφ : ℱ.Hom Q R φ) :
    ℱ.Hom (R.subtype.comp φ).range Q (Subgroup.rangeInvHom φ (ℱ.injective hφ)) :=
  ℱ.rangeInv_mem' hφ

/-- Any homomorphism `φ' : Q →* R'` agreeing elementwise in `P` with `φ ∈ ℱ.Hom Q R` also lies
in `ℱ.Hom Q R'`. -/
theorem hom_of_coe_eq (ℱ : SubgroupFusion P) {Q R R' : _root_.Subgroup P} {φ : Q →* R}
    {φ' : Q →* R'}
    (hφ : ℱ.Hom Q R φ) (hcoe : ∀ x : Q, (φ' x : P) = (φ x : P)) : ℱ.Hom Q R' φ' := by
  have him : (R.subtype.comp φ).range ≤ R' := by
    rintro y ⟨x, rfl⟩; rw [MonoidHom.comp_apply, _root_.Subgroup.coe_subtype, ← hcoe x]
    exact (φ' x).2
  have hinc : ℱ.Hom (R.subtype.comp φ).range R' (_root_.Subgroup.inclusion him) := by
    convert ℱ.conj_mem 1 (fun q hq ↦ by simpa using him hq); ext x; simp
  exact (show φ' = (_root_.Subgroup.inclusion him).comp (Subgroup.rangeHom φ) by
    ext x; exact hcoe x) ▸ ℱ.comp_mem (ℱ.range_mem hφ) hinc

/-- Every subgroup inclusion `Q ≤ R` belongs to `ℱ.Hom Q R`. -/
@[simp] theorem inclusion_mem (ℱ : SubgroupFusion P) {Q R : _root_.Subgroup P} (h : Q ≤ R) :
    ℱ.Hom Q R (_root_.Subgroup.inclusion h) :=
  ℱ.hom_of_coe_eq (ℱ.conj_mem 1 (fun q hq ↦ by simpa using h hq)) (fun _ ↦ by simp)

/-- Codomain extension of `φ ∈ ℱ.Hom Q R` along `R ≤ R'` belongs to `ℱ.Hom Q R'`. -/
theorem codRestrict_mem (ℱ : SubgroupFusion P) {Q R R' : _root_.Subgroup P} {φ : Q →* R}
    (h : R ≤ R') (hφ : ℱ.Hom Q R φ) :
    ℱ.Hom Q R' ((_root_.Subgroup.inclusion h).comp φ) :=
  ℱ.comp_mem hφ (ℱ.inclusion_mem h)

/-- Domain restriction of `φ ∈ ℱ.Hom Q R` along `Q' ≤ Q` belongs to `ℱ.Hom Q' R`. -/
theorem restrict_mem (ℱ : SubgroupFusion P) {Q' Q R : _root_.Subgroup P} {φ : Q →* R}
    (h : Q' ≤ Q) (hφ : ℱ.Hom Q R φ) :
    ℱ.Hom Q' R (φ.comp (_root_.Subgroup.inclusion h)) :=
  ℱ.comp_mem (ℱ.inclusion_mem h) hφ

/-- Congruence of `ℱ.Hom` under equalities of domain/codomain subgroups and ambient values. -/
theorem hom_congr (ℱ : SubgroupFusion P) {Q₁ Q₂ R₁ R₂ : _root_.Subgroup P}
    {φ₁ : Q₁ →* R₁} {φ₂ : Q₂ →* R₂} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    (hcoe : ∀ x : Q₁, (φ₁ x : P) = (φ₂ ⟨x.1, hQ ▸ x.2⟩ : P)) :
    ℱ.Hom Q₁ R₁ φ₁ ↔ ℱ.Hom Q₂ R₂ φ₂ := by
  subst hQ hR; rw [show φ₁ = φ₂ by ext x; exact hcoe x]

/-- The set of `ℱ`-isomorphisms between `Q` and `R`. -/
@[expose] def Iso (ℱ : SubgroupFusion P) (Q R : _root_.Subgroup P) : Set (Q ≃* R) :=
  { e : Q ≃* R | ℱ.Hom Q R e.toMonoidHom }

/-- Definitional unfolding of `ℱ.Iso Q R`. -/
theorem iso_def (ℱ : SubgroupFusion P) (Q R : _root_.Subgroup P) :
    ℱ.Iso Q R = { e : Q ≃* R | ℱ.Hom Q R e.toMonoidHom } := rfl

/-- Membership characterization for `ℱ.Iso Q R`. -/
@[simp, grind =] theorem mem_iso_iff (ℱ : SubgroupFusion P) {Q R : _root_.Subgroup P}
    {e : Q ≃* R} :
    e ∈ ℱ.Iso Q R ↔ ℱ.Hom Q R e.toMonoidHom := Iff.rfl

/-- The identity isomorphism on `Q` belongs to `ℱ.Iso Q Q`. -/
theorem iso_refl (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : MulEquiv.refl Q ∈ ℱ.Iso Q Q := by
  simp [mem_iso_iff]

/-- By Axiom (II), the inverse of any isomorphism in `ℱ.Iso Q R` belongs to `ℱ.Iso R Q`. -/
theorem iso_symm (ℱ : SubgroupFusion P) {Q R : _root_.Subgroup P} {e : Q ≃* R}
    (he : e ∈ ℱ.Iso Q R) :
    e.symm ∈ ℱ.Iso R Q := by
  rw [mem_iso_iff] at he ⊢
  have him : R ≤ (R.subtype.comp e.toMonoidHom).range := fun y hy ↦
    ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  have heq : e.symm.toMonoidHom =
      (Subgroup.rangeInvHom e.toMonoidHom (ℱ.injective he)).comp
        (_root_.Subgroup.inclusion him) := by
    refine MonoidHom.ext fun y ↦ e.injective ?_
    have hval : (e ((Subgroup.rangeInvHom e.toMonoidHom (ℱ.injective he))
        (_root_.Subgroup.inclusion him y)) : P) = (y : P) :=
      congrArg (fun z : (R.subtype.comp e.toMonoidHom).range ↦ (z : P))
        (Subgroup.rangeHom_rangeInvHom e.toMonoidHom (ℱ.injective he)
          (_root_.Subgroup.inclusion him y))
    exact (e.apply_symm_apply y).trans (Subtype.ext hval.symm)
  exact heq ▸ ℱ.comp_mem (ℱ.inclusion_mem him) (ℱ.rangeInv_mem he)

/-- Composition of `ℱ`-isomorphisms belongs to `ℱ.Iso`. -/
theorem iso_trans (ℱ : SubgroupFusion P) {Q R T : _root_.Subgroup P} {e₁ : Q ≃* R}
    {e₂ : R ≃* T}
    (he₁ : e₁ ∈ ℱ.Iso Q R) (he₂ : e₂ ∈ ℱ.Iso R T) : e₁.trans e₂ ∈ ℱ.Iso Q T :=
  ℱ.comp_mem ((mem_iso_iff ℱ).mp he₁) ((mem_iso_iff ℱ).mp he₂)

/-- The `ℱ`-automorphism group $\mathrm{Aut}_{\mathcal{F}}(Q) \le \mathrm{Aut}(Q)$. -/
@[expose] def Aut (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : _root_.Subgroup (MulAut Q) where
  carrier := { e : MulAut Q | ℱ.Hom Q Q e.toMonoidHom }
  one_mem' := ℱ.hom_of_coe_eq (ℱ.id_mem Q) (fun _ ↦ rfl)
  mul_mem' {e₁ e₂} he₁ he₂ := ℱ.comp_mem he₂ he₁
  inv_mem' {e} he := ℱ.iso_symm (by simpa using he)

/-- Definitional unfolding of the carrier of `ℱ.Aut Q`. -/
theorem aut_def (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    (ℱ.Aut Q : Set (MulAut Q)) = { e : MulAut Q | ℱ.Hom Q Q e.toMonoidHom } := rfl

/-- Membership characterization for `ℱ.Aut Q`. -/
@[simp, grind =] theorem mem_aut_iff (ℱ : SubgroupFusion P) {Q : _root_.Subgroup P}
    {e : MulAut Q} :
    e ∈ ℱ.Aut Q ↔ ℱ.Hom Q Q e.toMonoidHom := Iff.rfl

/-- The group $\mathrm{Aut}_P(Q) \le \mathrm{Aut}(Q)$ induced by conjugation from $N_P(Q)$. -/
@[expose] def autP (_ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : _root_.Subgroup (MulAut Q) :=
  (Subgroup.normalizerConjHom Q).range

/-- Definitional unfolding of `ℱ.autP Q`. -/
theorem autP_def (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    ℱ.autP Q = (Subgroup.normalizerConjHom Q).range := rfl

/-- Membership characterization for `ℱ.autP Q`. -/
@[grind =] theorem mem_autP_iff (ℱ : SubgroupFusion P) {Q : _root_.Subgroup P} {e : MulAut Q} :
    e ∈ ℱ.autP Q ↔ ∃ n ∈ _root_.Subgroup.normalizer (Q : Set P), ∀ x : Q,
      (e x : P) = n * (x : P) * n⁻¹ := by
  simp only [autP, MonoidHom.mem_range, Subtype.exists, DFunLike.ext_iff, Subtype.ext_iff,
    Subgroup.normalizerConjHom_apply]
  exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, fun x ↦ (h x).symm⟩,
    fun ⟨n, hn, h⟩ ↦ ⟨n, hn, fun x ↦ (h x).symm⟩⟩

/-- Every $P$-automorphism of $Q$ belongs to $\mathrm{Aut}_{\mathcal{F}}(Q)$. -/
theorem autP_le_aut (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : ℱ.autP Q ≤ ℱ.Aut Q :=
  fun _ he ↦
    let ⟨n, hn, hne⟩ := (ℱ.mem_autP_iff).mp he
    (mem_aut_iff ℱ).mpr (ℱ.hom_of_coe_eq
      (ℱ.conj_mem n (fun q hq ↦ (_root_.Subgroup.mem_normalizer_iff.mp hn q).mp hq)) hne)

/-- The inner automorphism group $\mathrm{Inn}(Q) \le \mathrm{Aut}(Q)$. -/
@[expose] def innSubgroup (Q : _root_.Subgroup P) : _root_.Subgroup (MulAut Q) :=
  (MulAut.conj (G := Q)).range

/-- Definitional unfolding of `innSubgroup Q`. -/
theorem innSubgroup_def (Q : _root_.Subgroup P) :
    innSubgroup Q = (MulAut.conj (G := Q)).range := rfl

/-- Membership characterization for `innSubgroup Q`. -/
@[grind =] theorem mem_innSubgroup_iff {Q : _root_.Subgroup P} {e : MulAut Q} :
    e ∈ innSubgroup Q ↔ ∃ q : Q, e = MulAut.conj q := by simp [innSubgroup, eq_comm]

/-- The inner automorphism subgroup $\mathrm{Inn}(Q)$ is normal in $\mathrm{Aut}(Q)$. -/
instance instNormalInnSubgroup (Q : _root_.Subgroup P) : (innSubgroup Q).Normal :=
  ⟨fun _ he f ↦ let ⟨q, hq⟩ := (mem_innSubgroup_iff).mp he
    (mem_innSubgroup_iff).mpr ⟨f q, by ext x; simp [hq, MulAut.mul_apply, MulAut.conj_apply]⟩⟩

/-- Inner automorphisms of $Q$ lie in $\mathrm{Aut}_P(Q)$. -/
theorem innSubgroup_le_autP (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    innSubgroup Q ≤ ℱ.autP Q := fun _ he ↦
  let ⟨q, hq⟩ := (mem_innSubgroup_iff).mp he
  (ℱ.mem_autP_iff).mpr ⟨q.1, _root_.Subgroup.le_normalizer q.2, fun x ↦ by simp [hq]⟩

/-- Inner automorphisms of $Q$ lie in $\mathrm{Aut}_{\mathcal{F}}(Q)$. -/
theorem innSubgroup_le_aut (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    innSubgroup Q ≤ ℱ.Aut Q := (ℱ.innSubgroup_le_autP Q).trans (ℱ.autP_le_aut Q)

/-- The outer automorphism group $\mathrm{Out}_{\mathcal{F}}(Q) = \mathrm{Aut}_{\mathcal{F}}(Q) /
\mathrm{Inn}(Q)$. -/
abbrev Out (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :=
  ↥(ℱ.Aut Q) ⧸ (innSubgroup Q).subgroupOf (ℱ.Aut Q)

/-- Two subgroups $Q, R \le P$ are $\mathcal{F}$-conjugate if `ℱ.Iso Q R` is nonempty. -/
@[expose] def IsConjugate (ℱ : SubgroupFusion P) (Q R : _root_.Subgroup P) : Prop :=
  (ℱ.Iso Q R).Nonempty

/-- Definitional unfolding of `ℱ.IsConjugate Q R`. -/
theorem isConjugate_def (ℱ : SubgroupFusion P) (Q R : _root_.Subgroup P) :
    ℱ.IsConjugate Q R ↔ (ℱ.Iso Q R).Nonempty := Iff.rfl

/-- Characterization of `ℱ.IsConjugate Q R` via existence of a morphism-realized `Q ≃* R`. -/
@[grind =] theorem isConjugate_iff (ℱ : SubgroupFusion P) (Q R : _root_.Subgroup P) :
    ℱ.IsConjugate Q R ↔ ∃ e : Q ≃* R, ℱ.Hom Q R e.toMonoidHom := Iff.rfl

/-- Reflexivity of $\mathcal{F}$-conjugacy. -/
theorem isConjugate_refl (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : ℱ.IsConjugate Q Q :=
  ⟨MulEquiv.refl Q, ℱ.iso_refl Q⟩

/-- Symmetry of $\mathcal{F}$-conjugacy. -/
theorem isConjugate_symm (ℱ : SubgroupFusion P) {Q R : _root_.Subgroup P}
    (h : ℱ.IsConjugate Q R) :
    ℱ.IsConjugate R Q := let ⟨e, he⟩ := h; ⟨e.symm, ℱ.iso_symm he⟩

/-- Transitivity of $\mathcal{F}$-conjugacy. -/
theorem isConjugate_trans (ℱ : SubgroupFusion P) {Q R T : _root_.Subgroup P}
    (h₁ : ℱ.IsConjugate Q R) (h₂ : ℱ.IsConjugate R T) : ℱ.IsConjugate Q T :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, ℱ.iso_trans he₁ he₂⟩

/-- $\mathcal{F}$-conjugacy is an equivalence relation on `Subgroup P`. -/
theorem equivalence_isConjugate (ℱ : SubgroupFusion P) : Equivalence ℱ.IsConjugate :=
  ⟨ℱ.isConjugate_refl, ℱ.isConjugate_symm, ℱ.isConjugate_trans⟩

end CoreAPI

/-! ### Canonical Group-Induced and Universal Fusion Systems -/

section GroupInduced

/-- The fusion system $\mathcal{F}_P(f, G)$ induced on `P` by an injective homomorphism `f : P →* G`
into an arbitrary (possibly infinite) group `G`. -/
@[expose] def ofGroupHom {P : Type u} {G : Type v} [Group P] [Group G]
    (f : P →* G) (hf : Function.Injective f) : SubgroupFusion P where
  homSet Q R := { φ : Q →* R | ∃ g : G, ∀ x : Q, f (φ x) = g * f x.1 * g⁻¹ }
  injective' := fun ⟨_, hg⟩ x y hxy ↦ Subtype.ext (hf (mul_left_cancel (mul_right_cancel
    (((congrArg (fun z ↦ f z.1) hxy).symm.trans (hg x)).symm.trans (hg y)))))
  id_mem' _ := ⟨1, fun _ ↦ by simp⟩
  comp_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦
    ⟨g₂ * g₁, fun x ↦ by rw [MonoidHom.comp_apply, hg₂ _, hg₁ x]; group⟩
  conj_mem' p _ := ⟨f p, fun _ ↦ by simp [mul_assoc]⟩
  range_mem' := fun ⟨g, hg⟩ ↦ ⟨g, fun x ↦ by simpa using hg x⟩
  rangeInv_mem' {Q R φ} := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun y ↦ by
    have hinj : Function.Injective φ := fun x₁ x₂ hxy ↦ Subtype.ext (hf (mul_left_cancel
      (mul_right_cancel (((congrArg (fun z : R ↦ f z.1) hxy).symm.trans (hg x₁)).symm.trans
        (hg x₂)))))
    let x := Subgroup.rangeInvHom φ hinj y
    have hy : (φ x : P) = (y : P) :=
      congrArg Subtype.val (Subgroup.rangeHom_rangeInvHom φ hinj y)
    have hgx := hg x; change f (φ x) = g * f x.1 * g⁻¹ at hgx; rw [← hy, hgx]; group; rfl⟩

/-- Definitional unfolding of morphisms in `ofGroupHom f hf`. -/
theorem ofGroupHom_def {P : Type u} {G : Type v} [Group P] [Group G]
    (f : P →* G) (hf : Function.Injective f) (Q R : _root_.Subgroup P) (φ : Q →* R) :
    (ofGroupHom f hf).Hom Q R φ ↔ ∃ g : G, ∀ x : Q, f (φ x) = g * f x.1 * g⁻¹ := Iff.rfl

/-- Characterization of morphisms in `ofGroupHom f hf`. -/
@[grind =] theorem ofGroupHom_hom_iff {P : Type u} {G : Type v} [Group P] [Group G]
    (f : P →* G) (hf : Function.Injective f) {Q R : _root_.Subgroup P} {φ : Q →* R} :
    (ofGroupHom f hf).Hom Q R φ ↔ ∃ g : G, ∀ x : Q, f (φ x) = g * f x.1 * g⁻¹ := Iff.rfl

/-- Subgroups `Q, R ≤ P` are `(ofGroupHom f hf)`-conjugate iff `f(R) = g f(Q) g⁻¹` for some
`g : G`. -/
theorem ofGroupHom_isConjugate_iff {P : Type u} {G : Type v} [Group P] [Group G]
    (f : P →* G) (hf : Function.Injective f) {Q R : _root_.Subgroup P} :
    (ofGroupHom f hf).IsConjugate Q R ↔ ∃ g : G, R.map f = MulAut.conj g • (Q.map f) := by
  have hsmul : ∀ a w : G, (MulAut.conj a)⁻¹ • w = a⁻¹ * w * a := fun _ _ ↦ rfl
  refine ⟨fun ⟨e, g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · ext y; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      hsmul]
    exact ⟨fun ⟨r, hr, hfr⟩ ↦ ⟨(e.symm ⟨r, hr⟩).1, (e.symm ⟨r, hr⟩).2, by
        have h := hg (e.symm ⟨r, hr⟩)
        simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h; rw [← hfr, h]; group⟩,
      fun ⟨q, hq, hEq⟩ ↦ ⟨(e ⟨q, hq⟩).1, (e ⟨q, hq⟩).2, by
        have h := hg ⟨q, hq⟩; simp only [MulEquiv.coe_toMonoidHom] at h; rw [h, hEq]; group⟩⟩
  · have hmap : ∀ q ∈ Q, ∃ r ∈ R, g * f q * g⁻¹ = f r := fun q hq ↦ by
      obtain ⟨r, hr, hfr⟩ := _root_.Subgroup.mem_map.mp
        (hg ▸ _root_.Subgroup.smul_mem_pointwise_smul _ _ _
          (_root_.Subgroup.mem_map_of_mem f hq))
      exact ⟨r, hr, hfr.symm⟩
    have hmapInv : ∀ r ∈ R, ∃ q ∈ Q, g⁻¹ * f r * g = f q := fun r hr ↦ by
      obtain ⟨q, hq, hfq⟩ := _root_.Subgroup.mem_map.mp
        (_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp
          (hg ▸ _root_.Subgroup.mem_map_of_mem f hr))
      exact ⟨q, hq, by simpa [hsmul] using hfq.symm⟩
    classical
    let toFun : Q → R := fun q ↦ ⟨(hmap q.1 q.2).choose, (hmap q.1 q.2).choose_spec.1⟩
    let invFun : R → Q := fun r ↦ ⟨(hmapInv r.1 r.2).choose, (hmapInv r.1 r.2).choose_spec.1⟩
    have hto : ∀ q : Q, f (toFun q).1 = g * f q.1 * g⁻¹ := fun q ↦ (hmap q.1 q.2).choose_spec.2.symm
    have hinv : ∀ r : R, f (invFun r).1 = g⁻¹ * f r.1 * g :=
      fun r ↦ (hmapInv r.1 r.2).choose_spec.2.symm
    let e : Q ≃* R :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun _ ↦ Subtype.ext (hf (by rw [hinv, hto]; group))
        right_inv := fun _ ↦ Subtype.ext (hf (by rw [hto, hinv]; group))
        map_mul' := fun _ _ ↦ Subtype.ext (hf (by
          rw [_root_.Subgroup.coe_mul, map_mul, hto, hto, hto,
            _root_.Subgroup.coe_mul, map_mul]; group)) }
    exact ⟨e, g, hto⟩

/-- The fusion system $\mathcal{F}_P(G)$ realized by a subgroup `P : Subgroup G`. -/
@[expose] def ofSubgroup {G : Type u} [Group G] (P : _root_.Subgroup G) : SubgroupFusion P :=
  ofGroupHom P.subtype P.subtype_injective

/-- Definitional unfolding of `ofSubgroup P`. -/
theorem ofSubgroup_def {G : Type u} [Group G] (P : _root_.Subgroup G) :
    ofSubgroup P = ofGroupHom P.subtype P.subtype_injective := rfl

/-- Characterization of morphisms in `ofSubgroup P`. -/
@[grind =] theorem ofSubgroup_hom_iff {G : Type u} [Group G] (P : _root_.Subgroup G)
    {Q R : _root_.Subgroup P} {φ : Q →* R} :
    (ofSubgroup P).Hom Q R φ ↔ ∃ g : G, ∀ x : Q, (φ x : G) = g * (x : G) * g⁻¹ := Iff.rfl

/-- Subgroups `Q, R ≤ P` are `(ofSubgroup P)`-conjugate iff they are conjugate in `G`. -/
theorem ofSubgroup_isConjugate_iff {G : Type u} [Group G] (P : _root_.Subgroup G)
    {Q R : _root_.Subgroup P} :
    (ofSubgroup P).IsConjugate Q R ↔
      ∃ g : G, R.map P.subtype = MulAut.conj g • (Q.map P.subtype) :=
  ofGroupHom_isConjugate_iff P.subtype P.subtype_injective

/-- The universal fusion system on `P` containing every injective homomorphism. -/
@[expose] def universal (P : Type u) [Group P] : SubgroupFusion P where
  homSet _ _ := { φ | Function.Injective φ }
  injective' h := h
  id_mem' _ := Function.injective_id
  comp_mem' hφ hψ := hψ.comp hφ
  conj_mem' _ _ _ _ hxy :=
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val hxy)))
  range_mem' {_ R φ} hφ _ _ hxy :=
    hφ (Subtype.ext (congrArg (fun z : (R.subtype.comp φ).range ↦ (z : P)) hxy))
  rangeInv_mem' hφ := (MonoidHom.ofInjective (fun _ _ h ↦ hφ (Subtype.ext h))).symm.injective

/-- Definitional unfolding of morphisms in `universal P`. -/
theorem universal_def {P : Type u} [Group P] (Q R : _root_.Subgroup P) (φ : Q →* R) :
    (universal P).Hom Q R φ ↔ Function.Injective φ := Iff.rfl

/-- Characterization of morphisms in `universal P`. -/
@[simp, grind =] theorem universal_hom_iff {P : Type u} [Group P] {Q R : _root_.Subgroup P}
    {φ : Q →* R} :
    (universal P).Hom Q R φ ↔ Function.Injective φ := Iff.rfl

end GroupInduced

/-! ### Isomorphisms of Fusion Systems (`SubgroupFusion.Equiv` and `SubgroupFusion.IsIso`) -/

section FusionEquiv

/-- Restriction of a group isomorphism `e : P ≃* P'` to `Q ≃* Q.map e.toMonoidHom`. -/
@[expose] def subgroupMapEquiv {P : Type u} {P' : Type v} [Group P] [Group P']
    (e : P ≃* P') (Q : _root_.Subgroup P) : Q ≃* Q.map e.toMonoidHom where
  toFun x := ⟨e x.1, _root_.Subgroup.mem_map_of_mem e.toMonoidHom x.2⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := _root_.Subgroup.mem_map.mp y.2; simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)

/-- Ambient value of `subgroupMapEquiv e Q` on an element `q : Q`. -/
@[grind =] theorem subgroupMapEquiv_coe {P : Type u} {P' : Type v} [Group P] [Group P']
    (e : P ≃* P') (Q : _root_.Subgroup P) (q : Q) :
    ((subgroupMapEquiv e Q q : Q.map e.toMonoidHom) : P') = e q.1 := rfl

/-- Ambient value of `(subgroupMapEquiv e Q).symm` on an element `y : Q.map e`. -/
@[grind =] theorem subgroupMapEquiv_symm_coe {P : Type u} {P' : Type v} [Group P] [Group P']
    (e : P ≃* P') (Q : _root_.Subgroup P) (y : Q.map e.toMonoidHom) :
    (((subgroupMapEquiv e Q).symm y : Q) : P) = e.symm y.1 := rfl

/-- Transport of `φ : Q →* R` along a group isomorphism `e : P ≃* P'`. -/
@[expose] def mapHom {P : Type u} {P' : Type v} [Group P] [Group P'] (e : P ≃* P')
    {Q R : _root_.Subgroup P} (φ : Q →* R) : Q.map e.toMonoidHom →* R.map e.toMonoidHom :=
  ((subgroupMapEquiv e R).toMonoidHom.comp φ).comp (subgroupMapEquiv e Q).symm.toMonoidHom

/-- Evaluation of `mapHom e φ` on the image of `q : Q` under `subgroupMapEquiv e Q`. -/
@[grind =] theorem mapHom_apply {P : Type u} {P' : Type v} [Group P] [Group P'] (e : P ≃* P')
    {Q R : _root_.Subgroup P} (φ : Q →* R) (q : Q) :
    (mapHom e φ (subgroupMapEquiv e Q q) : P') = e (φ q).1 :=
  congrArg (fun z : Q ↦ e (φ z).1) ((subgroupMapEquiv e Q).symm_apply_apply q)

/-- `mapHom e` sends identity homomorphisms to identity homomorphisms. -/
@[simp] theorem mapHom_id {P : Type u} {P' : Type v} [Group P] [Group P'] (e : P ≃* P')
    (Q : _root_.Subgroup P) :
    mapHom e (MonoidHom.id Q) = MonoidHom.id (Q.map e.toMonoidHom) := by
  ext x; obtain ⟨q, rfl⟩ := (subgroupMapEquiv e Q).surjective x; exact mapHom_apply e _ q

/-- `mapHom e` preserves composition of subgroup homomorphisms. -/
theorem mapHom_comp {P : Type u} {P' : Type v} [Group P] [Group P'] (e : P ≃* P')
    {Q R T : _root_.Subgroup P} (φ : Q →* R) (ψ : R →* T) :
    mapHom e (ψ.comp φ) = (mapHom e ψ).comp (mapHom e φ) := by
  ext x; obtain ⟨q, rfl⟩ := (subgroupMapEquiv e Q).surjective x
  change (mapHom e (ψ.comp φ) (subgroupMapEquiv e Q q) : P') =
    (mapHom e ψ (mapHom e φ (subgroupMapEquiv e Q q)) : P')
  rw [mapHom_apply, show mapHom e φ (subgroupMapEquiv e Q q) = subgroupMapEquiv e R (φ q) from
    Subtype.ext (mapHom_apply e φ q), mapHom_apply]; rfl

private lemma map_symm_map_eq {P : Type u} {P' : Type v} [Group P] [Group P']
    (e : P ≃* P') (Q : _root_.Subgroup P) :
    (Q.map e.toMonoidHom).map e.symm.toMonoidHom = Q := by
  rw [_root_.Subgroup.map_map]; convert _root_.Subgroup.map_id Q using 2; ext x; simp

private lemma map_map_symm_eq {P : Type u} {P' : Type v} [Group P] [Group P']
    (e : P ≃* P') (Q' : _root_.Subgroup P') :
    (Q'.map e.symm.toMonoidHom).map e.toMonoidHom = Q' := by
  rw [_root_.Subgroup.map_map]; convert _root_.Subgroup.map_id Q' using 2; ext x; simp

private lemma equiv_map_centralizer {P : Type u} {P' : Type v} [Group P] [Group P']
    (e : P ≃* P') (Q : _root_.Subgroup P) :
    (_root_.Subgroup.centralizer (Q : Set P)).map e.toMonoidHom =
      _root_.Subgroup.centralizer ((Q.map e.toMonoidHom : _root_.Subgroup P') : Set P') := by
  ext y; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  exact ⟨fun ⟨x, hx, hy⟩ z ⟨q, hq, hqz⟩ ↦ by
      subst hy hqz; simpa [← map_mul] using congrArg e (hx q hq),
    fun hy ↦ ⟨e.symm y, fun q hq ↦ e.injective
      (by simpa [map_mul] using hy (e q) (_root_.Subgroup.mem_map_of_mem e.toMonoidHom hq)),
      e.apply_symm_apply y⟩⟩

private lemma equiv_map_normalizer {P : Type u} {P' : Type v} [Group P] [Group P']
    (e : P ≃* P') (Q : _root_.Subgroup P) :
    (_root_.Subgroup.normalizer (Q : Set P)).map e.toMonoidHom =
      _root_.Subgroup.normalizer ((Q.map e.toMonoidHom : _root_.Subgroup P') : Set P') := by
  ext y; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_normalizer_iff]; constructor
  · rintro ⟨x, hx, rfl⟩ z; have h := hx (e.symm z)
    exact ⟨fun ⟨q, hq, hqz⟩ ↦ ⟨x * e.symm z * x⁻¹, h.mp (by simpa [← hqz] using hq),
        by simp [map_mul, map_inv]⟩,
      fun ⟨q, hq, hqz⟩ ↦ ⟨e.symm z, h.mpr ((e.injective
        (by simpa [map_mul, map_inv] using hqz.symm) : x * e.symm z * x⁻¹ = q) ▸ hq), by simp⟩⟩
  · intro hy; refine ⟨e.symm y, fun z ↦ ?_, e.apply_symm_apply y⟩; have h := hy (e z)
    exact ⟨fun hz ↦ by
        obtain ⟨q, hq, hqz⟩ := _root_.Subgroup.mem_map.mp
          (h.mp (_root_.Subgroup.mem_map_of_mem e.toMonoidHom hz))
        exact (e.injective (by simpa [map_mul, map_inv] using hqz.symm) :
          e.symm y * z * (e.symm y)⁻¹ = q) ▸ hq,
      fun hz ↦ by
        obtain ⟨q, hq, hqz⟩ := _root_.Subgroup.mem_map.mp
          (h.mpr ⟨e.symm y * z * (e.symm y)⁻¹, hz, by simp [map_mul, map_inv]⟩)
        exact e.injective hqz ▸ hq⟩

/-- An isomorphism of fusion systems `ℱ.Equiv ℰ` consists of a group isomorphism `P ≃* P'`
preserving fusion morphisms in both directions. -/
@[ext]
structure Equiv {P : Type u} {P' : Type v} [Group P] [Group P']
    (ℱ : SubgroupFusion P) (ℰ : SubgroupFusion P') where
  /-- Underlying group isomorphism between the base groups. -/
  toMulEquiv : P ≃* P'
  /-- Compatibility on fusion morphisms. -/
  map_hom_iff : ∀ {Q R : _root_.Subgroup P} (φ : Q →* R),
    ℱ.Hom Q R φ ↔ ℰ.Hom (Q.map toMulEquiv.toMonoidHom) (R.map toMulEquiv.toMonoidHom)
      (mapHom toMulEquiv φ)

namespace Equiv

/-- The identity isomorphism of a fusion system. -/
@[expose] def refl {P : Type u} [Group P] (ℱ : SubgroupFusion P) : ℱ.Equiv ℱ where
  toMulEquiv := MulEquiv.refl P
  map_hom_iff {Q _} φ := ℱ.hom_congr (by simp) (by simp) fun x ↦
    ((Subtype.ext rfl : (⟨x.1, by simp [x.2]⟩ : Q.map (MulEquiv.refl P).toMonoidHom) =
      subgroupMapEquiv (MulEquiv.refl P) Q x) ▸ mapHom_apply (MulEquiv.refl P) φ x).symm

/-- Underlying group isomorphism of `Equiv.refl ℱ`. -/
@[simp] theorem refl_toMulEquiv {P : Type u} [Group P] (ℱ : SubgroupFusion P) :
    (Equiv.refl ℱ).toMulEquiv = MulEquiv.refl P := rfl

/-- The inverse of a fusion-system isomorphism. -/
@[expose] def symm {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) : ℰ.Equiv ℱ where
  toMulEquiv := e.toMulEquiv.symm
  map_hom_iff {Q' R'} φ' := by
    have hQ := map_map_symm_eq e.toMulEquiv Q'
    have hR := map_map_symm_eq e.toMulEquiv R'
    refine (ℰ.hom_congr hQ.symm hR.symm fun x ↦ ?_).trans
      (e.map_hom_iff (mapHom e.toMulEquiv.symm φ')).symm
    have hx1 : (⟨x.1, hQ.symm ▸ x.2⟩ :
        (Q'.map e.toMulEquiv.symm.toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        subgroupMapEquiv e.toMulEquiv _ (subgroupMapEquiv e.toMulEquiv.symm Q' x) :=
      Subtype.ext (e.toMulEquiv.apply_symm_apply x.1).symm
    rw [hx1, mapHom_apply, mapHom_apply, e.toMulEquiv.apply_symm_apply]

/-- Underlying group isomorphism of `e.symm`. -/
@[simp] theorem symm_toMulEquiv {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) :
    e.symm.toMulEquiv = e.toMulEquiv.symm := rfl

/-- Composition of fusion-system isomorphisms. -/
@[expose] def trans {P : Type u} {P' : Type v} {P'' : Type w} [Group P] [Group P'] [Group P'']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} {𝒢 : SubgroupFusion P''}
    (e₁ : ℱ.Equiv ℰ) (e₂ : ℰ.Equiv 𝒢) : ℱ.Equiv 𝒢 where
  toMulEquiv := e₁.toMulEquiv.trans e₂.toMulEquiv
  map_hom_iff {Q R} φ := by
    have hmap : ∀ A : _root_.Subgroup P,
        (A.map e₁.toMulEquiv.toMonoidHom).map e₂.toMulEquiv.toMonoidHom =
          A.map (e₁.toMulEquiv.trans e₂.toMulEquiv).toMonoidHom :=
      fun A ↦ _root_.Subgroup.map_map _ _ _
    refine (e₁.map_hom_iff φ).trans ((e₂.map_hom_iff (mapHom e₁.toMulEquiv φ)).trans
      (𝒢.hom_congr (hmap Q) (hmap R) fun x ↦ ?_))
    obtain ⟨y, hy, hyx⟩ := _root_.Subgroup.mem_map.mp x.2
    obtain ⟨q, hq, hqy⟩ := _root_.Subgroup.mem_map.mp hy
    have hxq : x.1 = e₂.toMulEquiv (e₁.toMulEquiv q) := by rw [← hyx, ← hqy]; rfl
    have hx1 : (⟨x.1, (hmap Q) ▸ x.2⟩ : Q.map (e₁.toMulEquiv.trans e₂.toMulEquiv).toMonoidHom) =
        subgroupMapEquiv (e₁.toMulEquiv.trans e₂.toMulEquiv) Q ⟨q, hq⟩ := Subtype.ext hxq
    have hx2 : x = subgroupMapEquiv e₂.toMulEquiv (Q.map e₁.toMulEquiv.toMonoidHom)
        (subgroupMapEquiv e₁.toMulEquiv Q ⟨q, hq⟩) := Subtype.ext hxq
    have hmid : mapHom e₁.toMulEquiv φ (subgroupMapEquiv e₁.toMulEquiv Q ⟨q, hq⟩) =
        subgroupMapEquiv e₁.toMulEquiv R (φ ⟨q, hq⟩) := Subtype.ext (mapHom_apply _ _ _)
    rw [hx1, hx2, mapHom_apply, hmid, subgroupMapEquiv_coe, mapHom_apply]; rfl

/-- Underlying group isomorphism of `e₁.trans e₂`. -/
@[simp] theorem trans_toMulEquiv {P : Type u} {P' : Type v} {P'' : Type w}
    [Group P] [Group P'] [Group P'']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} {𝒢 : SubgroupFusion P''}
    (e₁ : ℱ.Equiv ℰ) (e₂ : ℰ.Equiv 𝒢) :
    (e₁.trans e₂).toMulEquiv = e₁.toMulEquiv.trans e₂.toMulEquiv := rfl

/-- Round-trip subgroup image under `e.toMulEquiv` followed by `e.toMulEquiv.symm`. -/
theorem map_symm_map {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    (Q.map e.toMulEquiv.toMonoidHom).map e.toMulEquiv.symm.toMonoidHom = Q :=
  map_symm_map_eq e.toMulEquiv Q

/-- Round-trip subgroup image under `e.toMulEquiv.symm` followed by `e.toMulEquiv`. -/
theorem map_map_symm {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q' : _root_.Subgroup P') :
    (Q'.map e.toMulEquiv.symm.toMonoidHom).map e.toMulEquiv.toMonoidHom = Q' :=
  map_map_symm_eq e.toMulEquiv Q'

/-- `e : ℱ.Equiv ℰ` preserves centralizers of subgroups. -/
theorem map_centralizer {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    (_root_.Subgroup.centralizer (Q : Set P)).map e.toMulEquiv.toMonoidHom =
      _root_.Subgroup.centralizer
        ((Q.map e.toMulEquiv.toMonoidHom : _root_.Subgroup P') : Set P') :=
  equiv_map_centralizer e.toMulEquiv Q

/-- `e : ℱ.Equiv ℰ` preserves normalizers of subgroups. -/
theorem map_normalizer {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    (_root_.Subgroup.normalizer (Q : Set P)).map e.toMulEquiv.toMonoidHom =
      _root_.Subgroup.normalizer ((Q.map e.toMulEquiv.toMonoidHom : _root_.Subgroup P') : Set P') :=
  equiv_map_normalizer e.toMulEquiv Q

/-- Transport of subgroup isomorphism `Q ≃* R` along `e : ℱ.Equiv ℰ`. -/
@[expose] def mapIso {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) {Q R : _root_.Subgroup P}
    (φ : Q ≃* R) : Q.map e.toMulEquiv.toMonoidHom ≃* R.map e.toMulEquiv.toMonoidHom :=
  ((subgroupMapEquiv e.toMulEquiv Q).symm.trans φ).trans (subgroupMapEquiv e.toMulEquiv R)

/-- Underlying homomorphism of `e.mapIso φ`. -/
@[simp] theorem mapIso_toMonoidHom {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) {Q R : _root_.Subgroup P}
    (φ : Q ≃* R) : (e.mapIso φ).toMonoidHom = mapHom e.toMulEquiv φ.toMonoidHom := rfl

/-- Ambient evaluation of `e.mapIso φ` on `subgroupMapEquiv e.toMulEquiv Q q`. -/
@[grind =] theorem mapIso_apply_coe {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) {Q R : _root_.Subgroup P}
    (φ : Q ≃* R) (q : Q) :
    (e.mapIso φ (subgroupMapEquiv e.toMulEquiv Q q) : P') = e.toMulEquiv (φ q).1 :=
  mapHom_apply e.toMulEquiv φ.toMonoidHom q

/-- On automorphisms of `Q`, `e.mapIso` agrees with
`MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)`. -/
theorem mapIso_eq_mulAutCongr {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P)
    (α : MulAut Q) : e.mapIso α = MulAut.congr (subgroupMapEquiv e.toMulEquiv Q) α :=
  MulEquiv.ext fun _ ↦ rfl

/-- `e.mapIso` preserves membership in `Iso`. -/
theorem iso_iff {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) {Q R : _root_.Subgroup P}
    (φ : Q ≃* R) :
    φ ∈ ℱ.Iso Q R ↔ e.mapIso φ ∈ ℰ.Iso (Q.map e.toMulEquiv.toMonoidHom)
      (R.map e.toMulEquiv.toMonoidHom) := e.map_hom_iff φ.toMonoidHom

/-- `e : ℱ.Equiv ℰ` preserves conjugacy of subgroups. -/
theorem isConjugate_iff {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q R : _root_.Subgroup P) :
    ℱ.IsConjugate Q R ↔
      ℰ.IsConjugate (Q.map e.toMulEquiv.toMonoidHom) (R.map e.toMulEquiv.toMonoidHom) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨e.mapIso φ, (e.iso_iff φ).mp hφ⟩, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  let φ : Q ≃* R := ((subgroupMapEquiv e.toMulEquiv Q).trans ψ).trans
    (subgroupMapEquiv e.toMulEquiv R).symm
  refine ⟨φ, (e.iso_iff φ).mpr ?_⟩
  rwa [show e.mapIso φ = ψ from MulEquiv.ext fun x ↦ by
    change subgroupMapEquiv e.toMulEquiv R ((subgroupMapEquiv e.toMulEquiv R).symm
      (ψ (subgroupMapEquiv e.toMulEquiv Q ((subgroupMapEquiv e.toMulEquiv Q).symm x)))) = ψ x
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]]

/-- Transport of `ℱ.Aut Q` to `ℰ.Aut (Q.map e)` along `e : ℱ.Equiv ℰ`. -/
@[expose] def autMulEquiv {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    ℱ.Aut Q ≃* ℰ.Aut (Q.map e.toMulEquiv.toMonoidHom) where
  toFun α := ⟨MulAut.congr (subgroupMapEquiv e.toMulEquiv Q) α.1, by
    rw [← e.mapIso_eq_mulAutCongr Q α.1]
    exact (ℰ.mem_aut_iff).mpr ((ℰ.mem_iso_iff).mp ((e.iso_iff α.1).mp ((ℱ.mem_iso_iff).mpr
      ((ℱ.mem_aut_iff).mp α.2))))⟩
  invFun β := ⟨(MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).symm β.1,
    (ℱ.mem_aut_iff).mpr ((ℱ.mem_iso_iff).mp ((e.iso_iff _).mpr (by
      rw [e.mapIso_eq_mulAutCongr,
        (MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).apply_symm_apply β.1]
      exact (ℰ.mem_iso_iff).mp ((ℰ.mem_aut_iff).mp β.2))))⟩
  left_inv α := Subtype.ext ((MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).symm_apply_apply α.1)
  right_inv β := Subtype.ext ((MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).apply_symm_apply β.1)
  map_mul' α₁ α₂ := Subtype.ext (map_mul (MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)) α₁.1 α₂.1)

/-- Underlying `MulAut` value of `e.autMulEquiv Q α`. -/
@[grind =] theorem autMulEquiv_val {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P)
    (α : ℱ.Aut Q) :
    (e.autMulEquiv Q α).1 = MulAut.congr (subgroupMapEquiv e.toMulEquiv Q) α.1 := rfl

/-- Action of `e.autMulEquiv Q` on elements of `Q.map e`. -/
theorem autMulEquiv_apply_coe {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P)
    (α : ℱ.Aut Q) (q : Q) :
    (((e.autMulEquiv Q α).1 (subgroupMapEquiv e.toMulEquiv Q q) : Q.map e.toMulEquiv.toMonoidHom) :
      P') = e.toMulEquiv (α.1 q).1 := by
  rw [autMulEquiv_val, ← e.mapIso_eq_mulAutCongr Q α.1]
  exact mapIso_apply_coe e α.1 q

/-- Conjugation by `subgroupMapEquiv e.toMulEquiv Q` maps `ℱ.autP Q` onto `ℰ.autP (Q.map e)`. -/
theorem autP_map {P : Type u} {P' : Type v} [Group P] [Group P']
    (ℱ : SubgroupFusion P) (ℰ : SubgroupFusion P') (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    (ℱ.autP Q).map (MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).toMonoidHom =
      ℰ.autP (Q.map e.toMulEquiv.toMonoidHom) := by
  ext β; simp only [_root_.Subgroup.mem_map, mem_autP_iff, MulEquiv.coe_toMonoidHom,
    MulAut.congr_apply]
  constructor
  · rintro ⟨α, ⟨n, hn, hα⟩, rfl⟩
    refine ⟨e.toMulEquiv n, equiv_map_normalizer e.toMulEquiv Q ▸
      _root_.Subgroup.mem_map_of_mem e.toMulEquiv.toMonoidHom hn, fun x ↦ ?_⟩
    obtain ⟨q, rfl⟩ := (subgroupMapEquiv e.toMulEquiv Q).surjective x
    have h1 : (((subgroupMapEquiv e.toMulEquiv Q).symm.trans
        (α.trans (subgroupMapEquiv e.toMulEquiv Q))) (subgroupMapEquiv e.toMulEquiv Q q) : P') =
        e.toMulEquiv (α q).1 := by
      change (subgroupMapEquiv e.toMulEquiv Q
        (α ((subgroupMapEquiv e.toMulEquiv Q).symm (subgroupMapEquiv e.toMulEquiv Q q))) : P') = _
      rw [MulEquiv.symm_apply_apply]; rfl
    rw [h1, hα q, map_mul, map_mul, map_inv]; rfl
  · rintro ⟨m, hm, hβ⟩
    have hm' : e.toMulEquiv.symm m ∈ _root_.Subgroup.normalizer (Q : Set P) := by
      obtain ⟨x, hx, hxm⟩ :=
        _root_.Subgroup.mem_map.mp ((equiv_map_normalizer e.toMulEquiv Q).symm ▸ hm)
      simpa [← hxm] using hx
    refine ⟨(MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).symm β,
      ⟨e.toMulEquiv.symm m, hm', fun q ↦ e.toMulEquiv.injective ?_⟩,
      (MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).apply_symm_apply β⟩
    have h2 : (((MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).symm β q : Q) : P) =
        e.toMulEquiv.symm (β (subgroupMapEquiv e.toMulEquiv Q q)).1 := rfl
    rw [h2, e.toMulEquiv.apply_symm_apply, hβ (subgroupMapEquiv e.toMulEquiv Q q),
      map_mul, map_mul, map_inv, e.toMulEquiv.apply_symm_apply]; rfl

/-- Transport of `ℱ.Out Q` to `ℰ.Out (Q.map e)` along `e : ℱ.Equiv ℰ`. -/
@[expose] noncomputable def outMulEquiv {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    ℱ.Out Q ≃* ℰ.Out (Q.map e.toMulEquiv.toMonoidHom) :=
  QuotientGroup.congr ((innSubgroup Q).subgroupOf (ℱ.Aut Q))
    ((innSubgroup (Q.map e.toMulEquiv.toMonoidHom)).subgroupOf
      (ℰ.Aut (Q.map e.toMulEquiv.toMonoidHom)))
    (e.autMulEquiv Q) (by
      ext β; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_subgroupOf,
        mem_innSubgroup_iff]
      constructor
      · rintro ⟨α, ⟨q, hq⟩, rfl⟩; refine ⟨subgroupMapEquiv e.toMulEquiv Q q, ?_⟩
        ext x; obtain ⟨y, rfl⟩ := (subgroupMapEquiv e.toMulEquiv Q).surjective x
        change (((e.autMulEquiv Q α).1 (subgroupMapEquiv e.toMulEquiv Q y) :
          Q.map e.toMulEquiv.toMonoidHom) : P') = _
        rw [autMulEquiv_apply_coe e Q α y, show (α.1 y).1 = q.1 * y.1 * q.1⁻¹ by rw [hq]; rfl,
          map_mul, map_mul, map_inv]; rfl
      · rintro ⟨q', hq'⟩; obtain ⟨q, rfl⟩ := (subgroupMapEquiv e.toMulEquiv Q).surjective q'
        have hmem : MulAut.conj q ∈ ℱ.Aut Q :=
          ℱ.innSubgroup_le_aut Q ((mem_innSubgroup_iff).mpr ⟨q, rfl⟩)
        refine ⟨⟨MulAut.conj q, hmem⟩, ⟨q, rfl⟩, Subtype.ext (MulEquiv.ext fun x ↦ Subtype.ext ?_)⟩
        obtain ⟨y, rfl⟩ := (subgroupMapEquiv e.toMulEquiv Q).surjective x
        have h1 := congrArg (fun γ : MulAut (Q.map e.toMulEquiv.toMonoidHom) ↦
          (γ (subgroupMapEquiv e.toMulEquiv Q y) : P')) hq'
        change (((e.autMulEquiv Q ⟨MulAut.conj q, hmem⟩).1
          (subgroupMapEquiv e.toMulEquiv Q y) : Q.map e.toMulEquiv.toMonoidHom) : P') = _
        rw [autMulEquiv_apply_coe e Q ⟨MulAut.conj q, hmem⟩ y, h1]
        simp only [MulAut.conj_apply, _root_.Subgroup.coe_mul, _root_.Subgroup.coe_inv,
          map_mul, map_inv]; rfl)

end Equiv

/-- Two fusion systems are isomorphic if there exists an `Equiv` between them. -/
@[expose] def IsIso {P : Type u} {P' : Type v} [Group P] [Group P']
    (ℱ : SubgroupFusion P) (ℰ : SubgroupFusion P') : Prop := Nonempty (ℱ.Equiv ℰ)

/-- Definitional unfolding of `ℱ.IsIso ℰ`. -/
theorem isIso_def {P : Type u} {P' : Type v} [Group P] [Group P']
    (ℱ : SubgroupFusion P) (ℰ : SubgroupFusion P') : ℱ.IsIso ℰ ↔ Nonempty (ℱ.Equiv ℰ) := Iff.rfl

/-- Reflexivity of fusion-system isomorphism `IsIso`. -/
theorem isIso_refl {P : Type u} [Group P] (ℱ : SubgroupFusion P) : ℱ.IsIso ℱ := ⟨Equiv.refl ℱ⟩

/-- Symmetry of fusion-system isomorphism `IsIso`. -/
theorem isIso_symm {P : Type u} {P' : Type v} [Group P] [Group P']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} (h : ℱ.IsIso ℰ) : ℰ.IsIso ℱ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of fusion-system isomorphism `IsIso`. -/
theorem isIso_trans {P : Type u} {P' : Type v} {P'' : Type w} [Group P] [Group P'] [Group P'']
    {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'} {𝒢 : SubgroupFusion P''}
    (h₁ : ℱ.IsIso ℰ) (h₂ : ℰ.IsIso 𝒢) : ℱ.IsIso 𝒢 := let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Transport of `ofGroupHom` along compatible group isomorphisms. -/
@[expose] def ofGroupHomEquiv {P₁ P₂ G₁ G₂ : Type*} [Group P₁] [Group P₂] [Group G₁] [Group G₂]
    {f₁ : P₁ →* G₁} (hf₁ : Function.Injective f₁) {f₂ : P₂ →* G₂} (hf₂ : Function.Injective f₂)
    (eP : P₁ ≃* P₂) (eG : G₁ ≃* G₂) (hcomm : ∀ x, eG (f₁ x) = f₂ (eP x)) :
    (ofGroupHom f₁ hf₁).Equiv (ofGroupHom f₂ hf₂) where
  toMulEquiv := eP
  map_hom_iff {Q _} φ := by
    simp only [ofGroupHom_hom_iff]; refine ⟨fun ⟨g, hg⟩ ↦ ⟨eG g, fun y ↦ ?_⟩,
      fun ⟨g', hg'⟩ ↦ ⟨eG.symm g', fun x ↦ eG.injective ?_⟩⟩
    · obtain ⟨x, rfl⟩ := (subgroupMapEquiv eP Q).surjective y
      rw [mapHom_apply, subgroupMapEquiv_coe, ← hcomm, ← hcomm, hg x, map_mul, map_mul, map_inv]
    · have h1 := hg' (subgroupMapEquiv eP Q x)
      rw [mapHom_apply, subgroupMapEquiv_coe, ← hcomm, ← hcomm] at h1
      simpa [map_mul, map_inv] using h1

/-- Transport of `ofSubgroup` along a group isomorphism `eG : G₁ ≃* G₂`. -/
@[expose] def ofSubgroupMapEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (eG : G₁ ≃* G₂) (S : _root_.Subgroup G₁) :
    (ofSubgroup S).Equiv (ofSubgroup (S.map eG.toMonoidHom)) :=
  ofGroupHomEquiv S.subtype_injective (S.map eG.toMonoidHom).subtype_injective
    (subgroupMapEquiv eG S) eG fun x ↦ (subgroupMapEquiv_coe eG S x).symm

end FusionEquiv

/-! ### `[Nontrivial]` Positive and Negative Witnesses for Core Fusion Operations -/

section CoreWitnesses

/-- Positive `[Nontrivial]` witness for `IsConjugate` between distinct subgroups: the two coordinate
factors of $C_2 \times C_2$ are conjugate in `universal`. -/
theorem isConjugate_universal_zmod_two_prod :
    (SubgroupFusion.universal (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).IsConjugate
      (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range
      (MonoidHom.inr (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range := by
  let A := Multiplicative (ZMod 2)
  let Q₁ := (MonoidHom.inl A A).range
  let Q₂ := (MonoidHom.inr A A).range
  let swap : Q₁ ≃* Q₂ :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨⟨y, x⟩, by
        obtain ⟨a, ha⟩ := h; refine ⟨a, ?_⟩
        have h1 : a = x := congrArg Prod.fst ha
        have h2 : (1 : A) = y := congrArg Prod.snd ha
        exact Prod.ext h2 h1⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨⟨y, x⟩, by
        obtain ⟨a, ha⟩ := h; refine ⟨a, ?_⟩
        have h1 : (1 : A) = x := congrArg Prod.fst ha
        have h2 : a = y := congrArg Prod.snd ha
        exact Prod.ext h2 h1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_mul' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ rfl }
  exact ⟨swap, (universal_hom_iff).mpr swap.injective⟩

/-- Negative `[Nontrivial]` witness for `IsConjugate`: the two coordinate factors of
$C_p \times C_p$ are not conjugate in `ofSubgroup ⊤`. -/
theorem not_isConjugate_ofSubgroup_top_zmod_prod (p : ℕ) [Fact p.Prime] :
    let A := Multiplicative (ZMod p)
    let Q₁ : _root_.Subgroup (↥(⊤ : _root_.Subgroup (A × A))) :=
      (_root_.Subgroup.topEquiv.symm.toMonoidHom.comp (MonoidHom.inl A A)).range
    let Q₂ : _root_.Subgroup (↥(⊤ : _root_.Subgroup (A × A))) :=
      (_root_.Subgroup.topEquiv.symm.toMonoidHom.comp (MonoidHom.inr A A)).range
    ¬ (SubgroupFusion.ofSubgroup (⊤ : _root_.Subgroup (A × A))).IsConjugate Q₁ Q₂ := by
  intro A Q₁ Q₂ ⟨e, g, hg⟩
  let x : Q₁ := ⟨⟨(Multiplicative.ofAdd 1, 1), trivial⟩, ⟨Multiplicative.ofAdd 1, rfl⟩⟩
  have hx : ((e x : ↥(⊤ : _root_.Subgroup (A × A))) : A × A) = (Multiplicative.ofAdd 1, 1) := by
    have h := hg x; simp only [MulEquiv.coe_toMonoidHom] at h
    exact h.trans (mul_inv_cancel_comm _ _)
  obtain ⟨a, ha⟩ := (e x).2
  have h1 : (1 : A) = Multiplicative.ofAdd (1 : ZMod p) :=
    (congrArg (fun z : ↥(⊤ : _root_.Subgroup (A × A)) ↦ z.1.1) ha).trans (congrArg Prod.fst hx)
  exact one_ne_zero (congrArg Multiplicative.toAdd h1).symm

/-- Negative `[Nontrivial]` witness for `IsIso`: `ofSubgroup ⊤` and `universal` are non-isomorphic
fusion systems on $C_2 \times C_2$. -/
theorem not_isIso_ofSubgroup_top_universal_zmod_two_prod :
    let P := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    ¬ (SubgroupFusion.ofSubgroup (⊤ : _root_.Subgroup P)).IsIso (SubgroupFusion.universal P) := by
  intro P ⟨e⟩
  have htop : (⊤ : _root_.Subgroup (↥(⊤ : _root_.Subgroup P))).map e.toMulEquiv.toMonoidHom = ⊤ :=
    _root_.Subgroup.map_top_of_surjective _ e.toMulEquiv.surjective
  let swapAut : MulAut (⊤ : _root_.Subgroup P) :=
    { toFun := fun ⟨⟨x, y⟩, _⟩ ↦ ⟨⟨y, x⟩, trivial⟩
      invFun := fun ⟨⟨x, y⟩, _⟩ ↦ ⟨⟨y, x⟩, trivial⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_mul' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let β : (universal P).Aut
      ((⊤ : _root_.Subgroup (↥(⊤ : _root_.Subgroup P))).map e.toMulEquiv.toMonoidHom) :=
    ⟨MulAut.congr (MulEquiv.subgroupCongr htop.symm) swapAut, by
      rw [mem_aut_iff, universal_hom_iff]; exact MulEquiv.injective _⟩
  let α := (e.autMulEquiv ⊤).symm β
  have hα_one : α = 1 := by
    obtain ⟨g, hg⟩ := (ofSubgroup_hom_iff _).mp ((mem_aut_iff _).mp α.2)
    refine Subtype.ext (MulEquiv.ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    exact (hg x).trans (mul_inv_cancel_comm _ _)
  have hβ_one : β = 1 := by
    rw [← (e.autMulEquiv ⊤).apply_symm_apply β]
    change e.autMulEquiv ⊤ α = 1
    rw [hα_one, map_one]
  have hswap_one : swapAut = 1 := by
    have h1 := congrArg Subtype.val hβ_one
    exact (MulAut.congr (MulEquiv.subgroupCongr htop.symm)).injective
      (h1.trans (map_one _).symm)
  exact (by decide : (1 : ZMod 2) ≠ 0) (by
    simpa [swapAut] using (congrArg (fun γ : MulAut (⊤ : _root_.Subgroup P) ↦
      (γ ⟨(Multiplicative.ofAdd 1, 1), trivial⟩).1.1) hswap_one).symm)

end CoreWitnesses

end SubgroupFusion

end PaperLib
