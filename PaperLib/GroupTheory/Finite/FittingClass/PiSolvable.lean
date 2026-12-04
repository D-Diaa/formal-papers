module

public import PaperLib.GroupTheory.Finite.FittingClass.Basic
public import PaperLib.GroupTheory.Finite.PiNilpotent

import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import Mathlib.GroupTheory.Nilpotent
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# $\pi$-Soluble Groups and Locally $\pi$-Nilpotent Groups

This module develops the theory of $\pi$-soluble groups (`PaperLib.Group.IsPiSolvable`,
`PaperLib.GroupClass.piSolvableClass`) and locally $\pi$-nilpotent groups
(`PaperLib.Group.IsLocallyPiNilpotent`, `PaperLib.GroupClass.locallyPiNilpotentClass`,
corresponding to $\mathfrak{N}^\pi = \mathfrak{E}_{\pi'}\mathfrak{N}_\pi$ on finite groups),
including closure properties, formation and Fitting-class structures, prime-by-prime and
minimal-normal characterizations, radical formulas when $O_{\pi^c}(G) = \bot$, and a private
separation witness on $\mathrm{Sym}(3)$.

## Main definitions

- `PaperLib.Group.IsPiSolvable`, `PaperLib.GroupClass.piSolvableClass`,
  `PaperLib.GroupClass.piSolvableFormation`, `PaperLib.GroupClass.piSolvableFittingClass`:
  $\pi$-soluble groups and their bundled formation and Fitting class.
- `PaperLib.Group.IsLocallyPiNilpotent`, `PaperLib.GroupClass.locallyPiNilpotentClass`,
  `PaperLib.GroupClass.locallyPiNilpotentFittingClass`: locally $\pi$-nilpotent groups and their
  bundled Fitting class.

## Main results

- **$\pi$-Soluble groups (`\label{def:fitting-class-pisolvable-groups}`,
  `\label{thm:fitting-class-pisolvable-closure}`)**:
  `PaperLib.Group.isPiSolvable_iff_nonAbelianSimpleSubquotientClass`,
  `PaperLib.GroupClass.piSolvableClass_eq_nonAbelianSimpleSubquotientClass`,
  `PaperLib.Group.IsPiSolvable.of_isSolvable`, `PaperLib.Group.IsPiSolvable.of_isPiGroup_compl`,
  `PaperLib.Group.IsPiSolvable.subgroup`, `PaperLib.Group.IsPiSolvable.quotient`,
  `PaperLib.Group.IsPiSolvable.extension`, `PaperLib.Group.IsPiSolvable.prod`,
  `PaperLib.GroupClass.isFormation_piSolvableClass`,
  `PaperLib.GroupClass.isNonemptyFittingClass_piSolvableClass`,
  `PaperLib.Group.isPiSolvable_iff_forall_isPSolvable`,
  `PaperLib.Group.isPiSolvable_singleton_iff`,
  `PaperLib.Group.IsPiSolvable.isSolvable_of_isPiGroup`,
  `PaperLib.Subgroup.IsMinimalNormal.isPGroup_or_isPiGroup_compl_of_isPiSolvable`.
- **Locally $\pi$-nilpotent groups (`\label{def:fitting-class-pisolvable-locally-nilpotent}`,
  `\label{thm:fitting-class-pisolvable-locally-nilpotent}`)**:
  `PaperLib.Group.isLocallyPiNilpotent_singleton_iff`,
  `PaperLib.Group.IsLocallyPiNilpotent.of_isNilpotent`,
  `PaperLib.Group.IsLocallyPiNilpotent.quotient`, `PaperLib.Group.IsLocallyPiNilpotent.subgroup`,
  `PaperLib.Group.isLocallyPiNilpotent_iff_fittingProduct`,
  `PaperLib.GroupClass.isNonemptyFittingClass_locallyPiNilpotentClass`,
  `PaperLib.Group.IsLocallyPiNilpotent.isPiSolvable`,
  `PaperLib.GroupClass.fittingRadical_locallyPiNilpotentClass_of_piCore_eq_bot`.

## References

- K. Doerk and T. Hawkes, *Finite Soluble Groups*, De Gruyter Expositions in Mathematics 4,
  Walter de Gruyter, Berlin, 1992, doi:10.1515/9783110870138.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in
  Mathematics 80, Springer-Verlag, New York, 1996, doi:10.1007/978-1-4419-8594-1.
- D. Gorenstein, *Finite Groups*, American Mathematical Society, Providence, RI, 2007,
  ISBN 978-0-8218-4342-0.
-/

public section

open scoped IsMulCommutative Pointwise

universe u v

namespace PaperLib

open _root_.Group

/-! ### 1. $\pi$-Soluble groups `Group.IsPiSolvable` and `GroupClass.piSolvableClass` -/

namespace Group

section PiSolvableDef

/-- A group $G$ is *$\pi$-soluble* (`Group.IsPiSolvable π G`) if every simple subquotient $A$ of
$G$ (in the same universe as $G$) is either abelian or a $\pi^c$-group. -/
def IsPiSolvable (π : Set ℕ) (G : Type u) [Group G] : Prop :=
  ∀ (A : Type u) [Group A], IsSimpleSubquotient A G → IsMulCommutative A ∨ IsPiGroup πᶜ A

/-- Definitional expansion of `Group.IsPiSolvable`. -/
theorem isPiSolvable_def (π : Set ℕ) (G : Type u) [Group G] :
    IsPiSolvable π G =
      (∀ (A : Type u) [Group A],
        IsSimpleSubquotient A G → IsMulCommutative A ∨ IsPiGroup πᶜ A) := by
  rfl

/-- Logical characterization of `Group.IsPiSolvable`. -/
@[grind =]
theorem isPiSolvable_iff (π : Set ℕ) (G : Type u) [Group G] :
    IsPiSolvable π G ↔
      ∀ (A : Type u) [Group A], IsSimpleSubquotient A G → IsMulCommutative A ∨ IsPiGroup πᶜ A := by
  rfl

end PiSolvableDef

end Group

namespace GroupClass

/-- The class $\mathfrak{S}^\pi$ of $\pi$-soluble groups. -/
def piSolvableClass (π : Set ℕ) : GroupClass.{u} := fun G _ ↦ Group.IsPiSolvable π G

/-- Definitional expansion of `GroupClass.piSolvableClass`. -/
theorem piSolvableClass_def (π : Set ℕ) :
    piSolvableClass.{u} π = fun (G : Type u) [Group G] ↦ Group.IsPiSolvable π G := by rfl

/-- Membership characterization for `GroupClass.piSolvableClass`. -/
@[simp, grind =]
theorem piSolvableClass_apply (π : Set ℕ) (G : Type u) [Group G] :
    piSolvableClass π G ↔ Group.IsPiSolvable π G := by rfl

end GroupClass

namespace Group

section PiSolvableClosure

open GroupClass

private lemma isPiSolvable_iff_subquotient {π : Set ℕ} {G : Type u} [Group G] :
    IsPiSolvable π G ↔
      ∀ (H : Subgroup G) (K : Subgroup H) [K.Normal], IsSimpleGroup (H ⧸ K) →
        IsMulCommutative (H ⧸ K) ∨ IsPiGroup πᶜ (H ⧸ K) := by
  rw [isPiSolvable_iff]
  constructor
  · intro h H K _ hS
    refine h (H ⧸ K) ?_
    rw [isSimpleSubquotient_iff]
    exact ⟨hS, H, K, ‹_›, ⟨MulEquiv.refl _⟩⟩
  · intro h A _ hA
    rw [isSimpleSubquotient_iff] at hA
    obtain ⟨hS, H, K, hKnorm, ⟨e⟩⟩ := hA
    have hS' : IsSimpleGroup (H ⧸ K) := (e.isSimpleGroup_congr).mp hS
    rcases h H K hS' with hcomm | hpi
    · exact Or.inl ⟨⟨fun a b ↦ e.injective (by simp [mul_comm' (e a) (e b)])⟩⟩
    · exact Or.inr (hpi.of_equiv e.symm)

/-- Equivalence between `Group.IsPiSolvable π G` and the non-abelian simple-subquotient class
`nonAbelianSimpleSubquotientClass (piGroupClass πᶜ) G`. -/
theorem isPiSolvable_iff_nonAbelianSimpleSubquotientClass (π : Set ℕ) (G : Type u) [Group G] :
    IsPiSolvable π G ↔ nonAbelianSimpleSubquotientClass (piGroupClass.{u} πᶜ) G := by
  rw [isPiSolvable_iff, nonAbelianSimpleSubquotientClass_apply]
  refine ⟨fun h A _ hA hNA ↦ (piGroupClass_apply πᶜ A).mpr ((h A hA).resolve_left hNA),
    fun h A _ hA ↦ ?_⟩
  by_cases hNA : IsMulCommutative A
  · exact Or.inl hNA
  · exact Or.inr ((piGroupClass_apply πᶜ A).mp (h A hA hNA))

end PiSolvableClosure

end Group

namespace GroupClass

/-- Equality of group classes
`piSolvableClass π = nonAbelianSimpleSubquotientClass (piGroupClass πᶜ)`. -/
theorem piSolvableClass_eq_nonAbelianSimpleSubquotientClass (π : Set ℕ) :
    piSolvableClass.{u} π =
      nonAbelianSimpleSubquotientClass.{u} (piGroupClass.{u} πᶜ) := by
  funext G _
  exact propext (Group.isPiSolvable_iff_nonAbelianSimpleSubquotientClass π G)

/-- `piSolvableClass π` is isomorphism-closed (`IsGroupClass`). -/
theorem isGroupClass_piSolvableClass (π : Set ℕ) : IsGroupClass (piSolvableClass.{u} π) := by
  rw [piSolvableClass_eq_nonAbelianSimpleSubquotientClass]
  exact isGroupClass_nonAbelianSimpleSubquotientClass _

/-- `piSolvableClass π` is subgroup-closed (`IsSubgroupClosed`). -/
theorem isSubgroupClosed_piSolvableClass (π : Set ℕ) :
    IsSubgroupClosed (piSolvableClass.{u} π) := by
  rw [piSolvableClass_eq_nonAbelianSimpleSubquotientClass]
  exact isSubgroupClosed_nonAbelianSimpleSubquotientClass _

/-- `piSolvableClass π` is quotient-closed (`IsQuotientClosed`). -/
theorem isQuotientClosed_piSolvableClass (π : Set ℕ) :
    IsQuotientClosed (piSolvableClass.{u} π) := by
  rw [piSolvableClass_eq_nonAbelianSimpleSubquotientClass]
  exact isQuotientClosed_nonAbelianSimpleSubquotientClass _

/-- `piSolvableClass π` is subdirect-closed (`IsSubdirectClosed`). -/
theorem isSubdirectClosed_piSolvableClass (π : Set ℕ) :
    IsSubdirectClosed (piSolvableClass.{u} π) := by
  rw [piSolvableClass_eq_nonAbelianSimpleSubquotientClass]
  exact isSubdirectClosed_nonAbelianSimpleSubquotientClass _

/-- `piSolvableClass π` is extension-closed (`IsExtensionClosed`). -/
theorem isExtensionClosed_piSolvableClass (π : Set ℕ) :
    IsExtensionClosed (piSolvableClass.{u} π) := by
  rw [piSolvableClass_eq_nonAbelianSimpleSubquotientClass]
  exact isExtensionClosed_nonAbelianSimpleSubquotientClass _

/-- `piSolvableClass π` is a formation (`IsFormation`). -/
theorem isFormation_piSolvableClass (π : Set ℕ) : IsFormation (piSolvableClass.{u} π) := by
  rw [piSolvableClass_eq_nonAbelianSimpleSubquotientClass]
  exact isFormation_nonAbelianSimpleSubquotientClass _

/-- The bundled formation $\mathfrak{S}^\pi$ of $\pi$-soluble groups. -/
def piSolvableFormation (π : Set ℕ) : Formation.{u} :=
  ⟨piSolvableClass π, isFormation_piSolvableClass π⟩

/-- Underlying group class of `GroupClass.piSolvableFormation`. -/
@[simp]
theorem coe_piSolvableFormation (π : Set ℕ) :
    (piSolvableFormation.{u} π : GroupClass.{u}) = piSolvableClass.{u} π := by rfl

end GroupClass

namespace Group

section PiSolvableBasic

open GroupClass

/-- Every subsingleton group is $\pi$-soluble. -/
theorem IsPiSolvable.of_subsingleton {π : Set ℕ} {G : Type u} [Group G] [Subsingleton G] :
    IsPiSolvable π G :=
  (isGroupClass_piSolvableClass π).of_subsingleton G

/-- Every solvable group is $\pi$-soluble. -/
theorem IsPiSolvable.of_isSolvable {π : Set ℕ} {G : Type u} [Group G] [Group.IsSolvable G] :
    IsPiSolvable π G :=
  (isPiSolvable_iff_nonAbelianSimpleSubquotientClass π G).mpr
    (apply_le (solvableClass_le_nonAbelianSimpleSubquotientClass (piGroupClass.{u} πᶜ)) G
      ((solvableClass_apply G).mpr ‹_›))

/-- Every $\pi^c$-group is $\pi$-soluble. -/
theorem IsPiSolvable.of_isPiGroup_compl {π : Set ℕ} {G : Type u} [Group G]
    (hG : IsPiGroup πᶜ G) : IsPiSolvable π G := by
  rw [isPiSolvable_iff_subquotient]
  intro H K _ _
  exact Or.inr ((hG.to_subgroup H).to_quotient K)

/-- Injections pull back $\pi$-solubility (across arbitrary universes). -/
theorem IsPiSolvable.of_injective {π : Set ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    (hH : IsPiSolvable π H) {f : G →* H} (hf : Function.Injective f) : IsPiSolvable π G := by
  rw [isPiSolvable_iff_subquotient] at hH ⊢
  intro H₁ K₁ _ hS₁
  let e₁ : H₁ ≃* H₁.map f := H₁.equivMapOfInjective f hf
  let K₂ : Subgroup (H₁.map f) := K₁.map e₁.toMonoidHom
  have hK₂norm : K₂.Normal := Subgroup.Normal.map ‹_› e₁.toMonoidHom e₁.surjective
  let eQ : (H₁ ⧸ K₁) ≃* (↥(H₁.map f) ⧸ K₂) := QuotientGroup.congr K₁ K₂ e₁ rfl
  have hS₂ : IsSimpleGroup (↥(H₁.map f) ⧸ K₂) := eQ.isSimpleGroup_congr.mp hS₁
  rcases hH (H₁.map f) K₂ hS₂ with hcomm | hpi
  · exact Or.inl ⟨⟨fun a b ↦ eQ.injective (by simp [mul_comm' (eQ a) (eQ b)])⟩⟩
  · exact Or.inr (hpi.of_equiv eQ.symm)

/-- Surjections push forward $\pi$-solubility (across arbitrary universes). -/
theorem IsPiSolvable.of_surjective {π : Set ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsPiSolvable π G) {f : G →* H} (hf : Function.Surjective f) : IsPiSolvable π H := by
  rw [isPiSolvable_iff_subquotient] at hG ⊢
  intro H₂ K₂ _ hS₂
  let H₁ : Subgroup G := H₂.comap f
  let g : H₁ →* H₂ := (f.domRestrict H₁).codRestrict H₂ fun x ↦ x.2
  have hg_surj : Function.Surjective g := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  let qg : H₁ →* H₂ ⧸ K₂ := (QuotientGroup.mk' K₂).comp g
  have hqg_surj : Function.Surjective qg := (QuotientGroup.mk'_surjective K₂).comp hg_surj
  let eQ : (H₁ ⧸ qg.ker) ≃* (H₂ ⧸ K₂) := QuotientGroup.quotientKerEquivOfSurjective qg hqg_surj
  have hS₁ : IsSimpleGroup (H₁ ⧸ qg.ker) := eQ.isSimpleGroup_congr.mpr hS₂
  rcases hG H₁ qg.ker hS₁ with hcomm | hpi
  · exact Or.inl ⟨⟨fun a b ↦ eQ.symm.injective (by simp [mul_comm' (eQ.symm a) (eQ.symm b)])⟩⟩
  · exact Or.inr (hpi.of_equiv eQ)

/-- Group isomorphisms transport $\pi$-solubility (across arbitrary universes). -/
theorem IsPiSolvable.of_mulEquiv {π : Set ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsPiSolvable π G) (e : G ≃* H) : IsPiSolvable π H :=
  hG.of_surjective (f := e.toMonoidHom) e.surjective

/-- Every subgroup of a $\pi$-soluble group is $\pi$-soluble. -/
theorem IsPiSolvable.subgroup {π : Set ℕ} {G : Type u} [Group G] (hG : IsPiSolvable π G)
    (K : Subgroup G) : IsPiSolvable π K :=
  (isSubgroupClosed_iff.mp (isSubgroupClosed_piSolvableClass π)) G K hG

/-- Every quotient $G / N$ of a $\pi$-soluble group $G$ is $\pi$-soluble. -/
theorem IsPiSolvable.quotient {π : Set ℕ} {G : Type u} [Group G] (hG : IsPiSolvable π G)
    (N : Subgroup G) [N.Normal] : IsPiSolvable π (G ⧸ N) :=
  (isQuotientClosed_iff.mp (isQuotientClosed_piSolvableClass π)) G N hG

/-- Extension closure: if $N \trianglelefteq G$ and $G / N$ are $\pi$-soluble, then $G$ is
$\pi$-soluble. -/
theorem IsPiSolvable.extension {π : Set ℕ} {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (hN : IsPiSolvable π N) (hQ : IsPiSolvable π (G ⧸ N)) : IsPiSolvable π G :=
  (isExtensionClosed_iff.mp (isExtensionClosed_piSolvableClass π)) G N hN hQ

/-- Direct products of $\pi$-soluble groups are $\pi$-soluble. -/
theorem IsPiSolvable.prod {π : Set ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsPiSolvable π G) (hH : IsPiSolvable π H) : IsPiSolvable π (G × H) := by
  let N : Subgroup (G × H) := (MonoidHom.snd G H).ker
  let eN : G ≃* N :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      invFun := fun x ↦ x.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hh⟩ ↦ Subtype.ext (Prod.ext rfl (Eq.symm hh))
      map_mul' := fun _ _ ↦ by ext <;> simp }
  let eQ : (G × H) ⧸ N ≃* H :=
    QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G H) Prod.snd_surjective
  exact IsPiSolvable.extension N (hG.of_mulEquiv eN) (hH.of_mulEquiv eQ.symm)

/-- Normal-subgroup characterization: for $N \trianglelefteq G$, $G$ is $\pi$-soluble if and only
if both $N$ and $G / N$ are $\pi$-soluble. -/
theorem isPiSolvable_iff_of_normal {π : Set ℕ} {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    IsPiSolvable π G ↔ IsPiSolvable π N ∧ IsPiSolvable π (G ⧸ N) :=
  ⟨fun h ↦ ⟨h.subgroup N, h.quotient N⟩, fun ⟨hN, hQ⟩ ↦ IsPiSolvable.extension N hN hQ⟩

end PiSolvableBasic

end Group

namespace MulEquiv

/-- Group isomorphisms preserve $\pi$-solubility. -/
theorem isPiSolvable_congr {π : Set ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : Group.IsPiSolvable π G ↔ Group.IsPiSolvable π H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

end MulEquiv

namespace GroupClass

/-- `piSolvableClass π` is a nonempty Fitting class (`IsNonemptyFittingClass`). -/
theorem isNonemptyFittingClass_piSolvableClass (π : Set ℕ) :
    IsNonemptyFittingClass (piSolvableClass.{u} π) := by
  refine isNonemptyFittingClass_iff.mpr ⟨isGroupClass_piSolvableClass π,
    IsSubgroupClosed.isSnClosed (isSubgroupClosed_piSolvableClass π), ?_⟩
  rw [isNormalJoinClosed_iff]
  intro G _ _ N₁ N₂ _ _ hN₁ hN₂
  rw [piSolvableClass_apply] at hN₁ hN₂ ⊢
  let M := N₁ ⊔ N₂
  let M₁ : Subgroup M := N₁.subgroupOf M
  have hM₁_norm : M₁.Normal := Subgroup.normal_subgroupOf
  have hM₁_iso : M₁ ≃* N₁ := Subgroup.subgroupOfEquivOfLe le_sup_left
  have hM₁_pi : Group.IsPiSolvable π M₁ := hN₁.of_mulEquiv hM₁_iso.symm
  let q₁ := QuotientGroup.mk' M₁
  let φ : N₂ →* M ⧸ M₁ := q₁.comp (Subgroup.inclusion le_sup_right)
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective M₁ z
    change x ∈ (N₁ ⊔ N₂ : Subgroup G) at hx
    rw [← SetLike.mem_coe, Subgroup.mul_normal N₁ N₂] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨⟨b, hb⟩, ?_⟩
    have ha' : (⟨a, Subgroup.mem_sup_left ha⟩ : M) ∈ M₁ := ha
    have ha1 : q₁ ⟨a, Subgroup.mem_sup_left ha⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr ha'
    have hmul : (⟨a * b, hx⟩ : M) =
        ⟨a, Subgroup.mem_sup_left ha⟩ * ⟨b, Subgroup.mem_sup_right hb⟩ := rfl
    change q₁ ⟨b, Subgroup.mem_sup_right hb⟩ = q₁ ⟨a * b, hx⟩
    rw [hmul, map_mul, ha1, one_mul]
  exact Group.IsPiSolvable.extension M₁ hM₁_pi (hN₂.of_surjective hφ_surj)

/-- The bundled nonempty Fitting class $\mathfrak{S}^\pi$ of $\pi$-soluble groups. -/
def piSolvableFittingClass (π : Set ℕ) : FittingClass.{u} :=
  ⟨piSolvableClass π, isNonemptyFittingClass_piSolvableClass π⟩

/-- Underlying group class of `GroupClass.piSolvableFittingClass`. -/
@[simp]
theorem coe_piSolvableFittingClass (π : Set ℕ) :
    (piSolvableFittingClass.{u} π : GroupClass.{u}) = piSolvableClass.{u} π := by rfl

end GroupClass

namespace Group

section PiSolvableFinite

/-- **Prime-by-prime characterization of finite $\pi$-soluble groups**: a finite group $G$ is
$\pi$-soluble if and only if $G$ is $p$-soluble for every prime $p \in \pi$. -/
theorem isPiSolvable_iff_forall_isPSolvable {π : Set ℕ} {G : Type u} [Group G] [Finite G] :
    IsPiSolvable π G ↔ ∀ p ∈ π, p.Prime → IsPSolvable p G := by
  rw [isPiSolvable_iff]
  constructor
  · intro h p hpπ hp
    rw [isPSolvable_iff_forall_isSimpleSubquotient hp]
    intro A _ hA
    have : Finite A := hA.finite
    rcases h A hA with hcomm | hpi
    · exact Or.inl hcomm
    · exact Or.inr fun hdvd ↦ (isPiGroup_iff_prime_dvd_card.mp hpi) p hp hdvd hpπ
  · intro h A _ hA
    have : Finite A := hA.finite
    by_cases hcomm : IsMulCommutative A
    · exact Or.inl hcomm
    · refine Or.inr (isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd hpπ ↦ ?_)
      have hps : IsPSolvable p G := h p hpπ hp
      rw [isPSolvable_iff_forall_isSimpleSubquotient hp] at hps
      exact (hps A hA).elim hcomm fun hndvd ↦ hndvd hdvd

/-- For a prime $p$, $\{p\}$-solubility of a finite group coincides with $p$-solubility. -/
theorem isPiSolvable_singleton_iff {p : ℕ} {G : Type u} [Group G] [Finite G] (hp : p.Prime) :
    IsPiSolvable {p} G ↔ IsPSolvable p G := by
  rw [isPiSolvable_iff_forall_isPSolvable]
  exact ⟨fun h ↦ h p rfl hp, fun h q hq _ ↦ Set.mem_singleton_iff.mp hq ▸ h⟩

/-- Every finite $\pi$-soluble $\pi$-group is solvable. -/
theorem IsPiSolvable.isSolvable_of_isPiGroup {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (hG : IsPiSolvable π G) (hpi : IsPiGroup π G) : Group.IsSolvable G := by
  rw [isSolvable_iff_forall_isSimpleSubquotient_isMulCommutative]
  intro A _ hA
  rcases (isPiSolvable_iff π G).mp hG A hA with hcomm | hcompl
  · exact hcomm
  · rw [isSimpleSubquotient_iff] at hA
    obtain ⟨_, H, K, _, ⟨e⟩⟩ := hA
    have hApi : IsPiGroup π A := ((hpi.to_subgroup H).to_quotient K).of_equiv e.symm
    have hsub : Subsingleton A :=
      IsPiGroup.subsingleton_of_disjoint disjoint_compl_right hApi hcompl
    exact ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩

end PiSolvableFinite

end Group

private lemma upperPSeries_eq_bot_of_piCore_eq_bot_of_pCore_eq_bot {p : ℕ} {N : Type*}
    [Group N] (h1 : Subgroup.piCore ({p}ᶜ : Set ℕ) N = ⊥) (h2 : Subgroup.pCore p N = ⊥) :
    ∀ n : ℕ, Subgroup.upperPSeries p N n = ⊥
  | 0 => Subgroup.upperPSeries_zero p N
  | n + 1 => by
    have ih := upperPSeries_eq_bot_of_piCore_eq_bot_of_pCore_eq_bot h1 h2 n
    let U := Subgroup.upperPSeries p N n
    let e : (N ⧸ U) ≃* N := (QuotientGroup.quotientMulEquivOfEq ih).trans QuotientGroup.quotientBot
    rw [Subgroup.upperPSeries_succ]
    by_cases hmod : n % 2 = 0
    · simp only [hmod, ↓reduceIte]
      have hmap : (Subgroup.piCore ({p}ᶜ : Set ℕ) (N ⧸ U)).map e.toMonoidHom = ⊥ := by
        rw [MulEquiv.map_piCore, h1]
      have hcore : Subgroup.piCore ({p}ᶜ : Set ℕ) (N ⧸ U) = ⊥ :=
        (Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp hmap
      rw [hcore, MonoidHom.comap_bot, QuotientGroup.ker_mk']
      exact ih
    · simp only [hmod, ↓reduceIte]
      have hmap : (Subgroup.pCore p (N ⧸ U)).map (e : (N ⧸ U) →* N) = ⊥ := by
        rw [MulEquiv.map_pCore, h2]
      have hcore : Subgroup.pCore p (N ⧸ U) = ⊥ :=
        (Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp hmap
      rw [hcore, MonoidHom.comap_bot, QuotientGroup.ker_mk']
      exact ih

/-- **Minimal normal subgroup dichotomy in finite $\pi$-soluble groups**: every minimal normal
subgroup $N$ of a finite $\pi$-soluble group $G$ is either an elementary abelian $p$-group for
some prime $p \in \pi$ or a $\pi^c$-group. -/
theorem Subgroup.IsMinimalNormal.isPGroup_or_isPiGroup_compl_of_isPiSolvable
    {π : Set ℕ} {G : Type u} [Group G] [Finite G] (hG : Group.IsPiSolvable π G)
    {N : Subgroup G} (hN : Subgroup.IsMinimalNormal N) :
    (∃ p ∈ π, p.Prime ∧ IsMulCommutative N ∧ IsPGroup p N) ∨ IsPiGroup πᶜ N := by
  have hchar : Group.IsCharacteristicallySimple N := hN.isCharacteristicallySimple
  rcases hN.isMulCommutative_or_isPerfect_and_center_eq_bot with hcomm | ⟨hperf, _⟩
  · have h1lt : 1 < Nat.card N := (N.one_lt_card_iff_ne_bot).mpr hN.ne_bot
    let p := (Nat.card N).minFac
    have hp : p.Prime := Nat.minFac_prime h1lt.ne'
    have : Fact p.Prime := ⟨hp⟩
    let P : Subgroup N :=
      { carrier := {x : N | ∃ k : ℕ, x ^ p ^ k = 1}
        one_mem' := ⟨0, by simp⟩
        mul_mem' := by
          rintro a b ⟨ka, ha⟩ ⟨kb, hb⟩
          exact ⟨ka + kb, by
            rw [Commute.mul_pow (mul_comm' a b), pow_add, pow_mul, ha, one_pow, one_mul,
              pow_mul', hb, one_pow]⟩
        inv_mem' := by rintro a ⟨ka, ha⟩; exact ⟨ka, by rw [inv_pow, ha, inv_one]⟩ }
    have hPchar : P.Characteristic := by
      rw [Subgroup.characteristic_iff_comap_le]
      rintro ϕ x ⟨k, hk⟩
      exact ⟨k, by simpa [← map_pow] using congrArg ϕ.symm hk⟩
    have : N.Normal := hN.normal
    have hPmap_norm : (P.map N.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
    have hPne : P.map N.subtype ≠ ⊥ := by
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p (Nat.minFac_dvd _)
      have hxP : x ∈ P := ⟨1, by rw [pow_one, ← hx, pow_orderOf_eq_one]⟩
      intro hbot
      have hx1 : (x : G) = 1 := by
        have hmem : (x : G) ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_map_of_mem N.subtype hxP
        simpa using hmem
      have hx1' : x = 1 := Subtype.ext hx1
      rw [hx1', orderOf_one] at hx
      exact hp.ne_one hx.symm
    have hPeq : P.map N.subtype = N :=
      (hN.eq_bot_or_eq_self hPmap_norm (Subgroup.map_subtype_le P)).resolve_left hPne
    have hNP : IsPGroup p N := fun x ↦ by
      have hx : (x : G) ∈ P.map N.subtype := hPeq.symm ▸ x.2
      obtain ⟨y, hyP, hyx⟩ := Subgroup.mem_map.mp hx
      exact Subtype.ext hyx ▸ hyP
    by_cases hpπ : p ∈ π
    · exact Or.inl ⟨p, hpπ, hp, hcomm, hNP⟩
    · refine Or.inr ((isPiGroup_singleton_iff_isPGroup.mpr hNP).mono ?_)
      intro q hq
      rw [Set.mem_singleton_iff.mp hq]
      exact hpπ
  · refine Or.inr (isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd hpπ ↦ ?_)
    have : Fact p.Prime := ⟨hp⟩
    have hNp : Group.IsPSolvable p N :=
      ((Group.isPiSolvable_iff_forall_isPSolvable.mp hG) p hpπ hp).subgroup N
    have hpiCore_eq : Subgroup.piCore ({p}ᶜ : Set ℕ) N = ⊥ := by
      rcases hchar.eq_bot_or_eq_top_of_characteristic _
          (Subgroup.instCharacteristicPiCore ({p}ᶜ : Set ℕ) N) with hbot | htop
      · exact hbot
      · exfalso
        have hpi : IsPiGroup ({p}ᶜ : Set ℕ) N :=
          (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) N).of_equiv
            (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)).symm
        exact (isPiGroup_iff_prime_dvd_card.mp hpi) p hp hdvd rfl
    have hpCore_eq : Subgroup.pCore p N = ⊥ := by
      rcases hchar.eq_bot_or_eq_top_of_characteristic _
          (inferInstance : (Subgroup.pCore p N).Characteristic) with hbot | htop
      · exact hbot
      · exfalso
        have hP : IsPGroup p N := Subgroup.pCore_eq_top_iff.mp htop
        have : Group.IsNilpotent N := hP.isNilpotent
        have : Group.IsSolvable N := inferInstance
        have hlt := Group.IsSolvable.commutator_lt_of_ne_bot (G := N) top_ne_bot
        change _root_.commutator ↥N < ⊤ at hlt
        rw [hperf.commutator_eq_top] at hlt
        exact hlt.ne rfl
    obtain ⟨n, hn⟩ := (Group.isPSolvable_iff p N).mp hNp
    rw [upperPSeries_eq_bot_of_piCore_eq_bot_of_pCore_eq_bot hpiCore_eq hpCore_eq n] at hn
    exact (bot_ne_top (α := Subgroup N) hn).elim

/-! ### 2. Locally $\pi$-nilpotent groups `Group.IsLocallyPiNilpotent` -/

namespace Group

section LocallyPiNilpotentDef

/-- A group $G$ is *locally $\pi$-nilpotent* (`Group.IsLocallyPiNilpotent π G`) if $G$ is
$p$-nilpotent for every prime $p \in \pi$. On finite groups, this coincides with the Fitting product
$\mathfrak{E}_{\pi'}\mathfrak{N}_\pi$ (`Group.isLocallyPiNilpotent_iff_fittingProduct`) and
strictly strengthens `Group.IsPiNilpotent`. -/
def IsLocallyPiNilpotent (π : Set ℕ) (G : Type u) [Group G] : Prop :=
  ∀ p ∈ π, p.Prime → IsPNilpotent p G

/-- Definitional expansion of `Group.IsLocallyPiNilpotent`. -/
theorem isLocallyPiNilpotent_def (π : Set ℕ) (G : Type u) [Group G] :
    IsLocallyPiNilpotent π G = (∀ p ∈ π, p.Prime → IsPNilpotent p G) := by rfl

/-- Characterization of `Group.IsLocallyPiNilpotent`. -/
@[grind =]
theorem isLocallyPiNilpotent_iff (π : Set ℕ) (G : Type u) [Group G] :
    IsLocallyPiNilpotent π G ↔ ∀ p ∈ π, p.Prime → IsPNilpotent p G := by rfl

end LocallyPiNilpotentDef

end Group

namespace GroupClass

/-- The class $\mathfrak{N}^\pi$ of locally $\pi$-nilpotent groups. -/
def locallyPiNilpotentClass (π : Set ℕ) : GroupClass.{u} :=
  fun G _ ↦ Group.IsLocallyPiNilpotent π G

/-- Definitional expansion of `GroupClass.locallyPiNilpotentClass`. -/
theorem locallyPiNilpotentClass_def (π : Set ℕ) :
    locallyPiNilpotentClass.{u} π =
      fun (G : Type u) [Group G] ↦ Group.IsLocallyPiNilpotent π G := by rfl

/-- Membership characterization for `GroupClass.locallyPiNilpotentClass`. -/
@[simp, grind =]
theorem locallyPiNilpotentClass_apply (π : Set ℕ) (G : Type u) [Group G] :
    locallyPiNilpotentClass π G ↔ Group.IsLocallyPiNilpotent π G := by rfl

end GroupClass

namespace Group

section LocallyPiNilpotentBasic

/-- For a prime $p$, local $\{p\}$-nilpotency coincides with $p$-nilpotency. -/
theorem isLocallyPiNilpotent_singleton_iff {p : ℕ} {G : Type u} [Group G] (hp : p.Prime) :
    IsLocallyPiNilpotent {p} G ↔ IsPNilpotent p G := by
  rw [isLocallyPiNilpotent_iff]
  exact ⟨fun h ↦ h p rfl hp, fun h q hq _ ↦ Set.mem_singleton_iff.mp hq ▸ h⟩

/-- Every subsingleton group is locally $\pi$-nilpotent. -/
theorem IsLocallyPiNilpotent.of_subsingleton {π : Set ℕ} {G : Type u} [Group G] [Subsingleton G] :
    IsLocallyPiNilpotent π G := fun p _ _ ↦ by
  rw [isPNilpotent_iff]
  exact Subsingleton.elim _ _

/-- Every finite nilpotent group is locally $\pi$-nilpotent. -/
theorem IsLocallyPiNilpotent.of_isNilpotent {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    [Group.IsNilpotent G] : IsLocallyPiNilpotent π G := fun p _ hp ↦ by
  have : Fact p.Prime := ⟨hp⟩
  exact isPiNilpotent_singleton_iff_isPNilpotent.mp (IsNilpotent.isPiNilpotent {p})

/-- Surjective homomorphisms preserve local $\pi$-nilpotency. -/
theorem IsLocallyPiNilpotent.of_surjective {π : Set ℕ} {G : Type u} {H : Type v}
    [Group G] [Group H] (hG : IsLocallyPiNilpotent π G) (f : G →* H)
    (hf : Function.Surjective f) : IsLocallyPiNilpotent π H :=
  fun p hpπ hp ↦ (hG p hpπ hp).of_surjective f hf

/-- Every quotient $G / N$ of a locally $\pi$-nilpotent group is locally $\pi$-nilpotent. -/
theorem IsLocallyPiNilpotent.quotient {π : Set ℕ} {G : Type u} [Group G]
    (hG : IsLocallyPiNilpotent π G) (N : Subgroup G) [N.Normal] :
    IsLocallyPiNilpotent π (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Every subgroup of a finite locally $\pi$-nilpotent group is locally $\pi$-nilpotent. -/
theorem IsLocallyPiNilpotent.subgroup {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (hG : IsLocallyPiNilpotent π G) (K : Subgroup G) : IsLocallyPiNilpotent π K :=
  fun p hpπ hp ↦ (hG p hpπ hp).subgroup K

end LocallyPiNilpotentBasic

end Group

namespace MulEquiv

/-- Group isomorphisms preserve local $\pi$-nilpotency. -/
theorem isLocallyPiNilpotent_congr {π : Set ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : Group.IsLocallyPiNilpotent π G ↔ Group.IsLocallyPiNilpotent π H :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

end MulEquiv

namespace Group

open GroupClass

/-- **Fitting-product characterization of finite locally $\pi$-nilpotent groups**: a finite group
$G$ is locally $\pi$-nilpotent if and only if $G \in \mathfrak{E}_{\pi'}\mathfrak{N}_\pi$, i.e.,
$G / O_{\pi^c}(G)$ is a nilpotent $\pi$-group. -/
theorem isLocallyPiNilpotent_iff_fittingProduct {π : Set ℕ} {G : Type u} [Group G] [Finite G] :
    IsLocallyPiNilpotent π G ↔
      fittingProduct (piGroupClass.{u} πᶜ) (nilpotentPiClass.{u} π) G := by
  classical
  let O := Subgroup.piCore πᶜ G
  let q := QuotientGroup.mk' O
  let eO : (G ⧸ fittingRadical (piGroupClass.{u} πᶜ) G) ≃* (G ⧸ O) :=
    QuotientGroup.quotientMulEquivOfEq (fittingRadical_piGroupClass_eq_piCore πᶜ G)
  rw [fittingProduct_apply, nilpotentPiClass_apply]
  have hiff : (Group.IsNilpotent (G ⧸ fittingRadical (piGroupClass.{u} πᶜ) G) ∧
      IsPiGroup π (G ⧸ fittingRadical (piGroupClass.{u} πᶜ) G)) ↔
      (Group.IsNilpotent (G ⧸ O) ∧ IsPiGroup π (G ⧸ O)) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨Group.nilpotent_of_surjective eO.toMonoidHom eO.surjective,
        h2.of_equiv eO⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Group.nilpotent_of_surjective eO.symm.toMonoidHom eO.symm.surjective,
        h2.of_equiv eO.symm⟩⟩
  rw [hiff]
  constructor
  · intro hG
    let S : Finset ℕ := (Nat.card G).primeFactors.filter (· ∈ π)
    let φ : G →* (p : S) → (G ⧸ Subgroup.piCore ({(p : ℕ)}ᶜ : Set ℕ) G) :=
      MonoidHom.pi fun p ↦ QuotientGroup.mk' (Subgroup.piCore ({(p : ℕ)}ᶜ : Set ℕ) G)
    have hker : φ.ker = O := by
      refine le_antisymm ?_ ?_
      · refine Subgroup.le_piCore_of_isPiGroup
          (isPiGroup_iff_prime_dvd_card.mpr fun q hq hdvd ↦ ?_)
        intro hqπ
        have hqG : q ∣ Nat.card G := hdvd.trans (Subgroup.card_subgroup_dvd_card φ.ker)
        have hqS : q ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hq, hqG, Nat.card_pos.ne'⟩, hqπ⟩
        have hle_q : φ.ker ≤ Subgroup.piCore ({q}ᶜ : Set ℕ) G := fun x hx ↦ by
          have hx' := congrFun (MonoidHom.mem_ker.mp hx) ⟨q, hqS⟩
          exact (QuotientGroup.eq_one_iff x).mp hx'
        have hpi_q : IsPiGroup ({q}ᶜ : Set ℕ) φ.ker :=
          (Subgroup.isPiGroup_piCore ({q}ᶜ : Set ℕ) G).to_le hle_q
        exact (isPiGroup_iff_prime_dvd_card.mp hpi_q) q hq hdvd rfl
      · intro x hx
        rw [MonoidHom.mem_ker]
        ext ⟨p, hpS⟩
        have hpπ : p ∈ π := (Finset.mem_filter.mp hpS).2
        have hsub : πᶜ ⊆ ({p}ᶜ : Set ℕ) :=
          fun r (hr : r ∉ π) (hrp : r ∈ ({p} : Set ℕ)) ↦ hr (Set.mem_singleton_iff.mp hrp ▸ hpπ)
        have hle_p : O ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
          Subgroup.le_piCore_of_isPiGroup ((Subgroup.isPiGroup_piCore πᶜ G).mono hsub)
        exact (QuotientGroup.eq_one_iff x).mpr (hle_p hx)
    let e : (G ⧸ O) ≃* φ.range :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
    have hfactor : ∀ p : S,
        Group.IsNilpotent (G ⧸ Subgroup.piCore ({(p : ℕ)}ᶜ : Set ℕ) G) ∧
          IsPiGroup π (G ⧸ Subgroup.piCore ({(p : ℕ)}ᶜ : Set ℕ) G) := fun ⟨p, hpS⟩ ↦ by
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
      have hpπ : p ∈ π := (Finset.mem_filter.mp hpS).2
      have hP : IsPGroup p (G ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) G) :=
        isPNilpotent_iff_isPGroup_quotient_piCore.mp (hG p hpπ hp)
      have : Fact p.Prime := ⟨hp⟩
      exact ⟨hP.isNilpotent, (isPiGroup_singleton_iff_isPGroup.mpr hP).mono
        (Set.singleton_subset_iff.mpr hpπ)⟩
    have hnilFactor : ∀ p : S,
        Group.IsNilpotent (G ⧸ Subgroup.piCore ({(p : ℕ)}ᶜ : Set ℕ) G) :=
      fun p ↦ (hfactor p).1
    have hnilProd : Group.IsNilpotent ((p : S) → (G ⧸ Subgroup.piCore ({(p : ℕ)}ᶜ : Set ℕ) G)) :=
      inferInstance
    have hpiProd : IsPiGroup π ((p : S) → (G ⧸ Subgroup.piCore ({(p : ℕ)}ᶜ : Set ℕ) G)) :=
      IsPiGroup.pi fun p ↦ (hfactor p).2
    refine ⟨?_, (hpiProd.to_subgroup φ.range).of_equiv e.symm⟩
    have : Group.IsNilpotent φ.range := inferInstance
    exact Group.nilpotent_of_surjective e.symm.toMonoidHom e.symm.surjective
  · rintro ⟨hnilQ, _⟩ p hpπ hp
    have : Fact p.Prime := ⟨hp⟩
    have hQ_pnil : IsPNilpotent p (G ⧸ O) :=
      isPiNilpotent_singleton_iff_isPNilpotent.mp (IsNilpotent.isPiNilpotent {p})
    let M : Subgroup G := (Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ O)).comap q
    have hMnorm : M.Normal := Subgroup.Normal.comap (Subgroup.instNormalPiCore _ _) q
    have hsub : πᶜ ⊆ ({p}ᶜ : Set ℕ) :=
      fun r (hr : r ∉ π) (hrp : r ∈ ({p} : Set ℕ)) ↦ hr (Set.mem_singleton_iff.mp hrp ▸ hpπ)
    have hMpi : IsPiGroup ({p}ᶜ : Set ℕ) M := by
      refine (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) (G ⧸ O)).comap_of_ker_isPiGroup q ?_
      rw [QuotientGroup.ker_mk']
      exact (Subgroup.isPiGroup_piCore πᶜ G).mono hsub
    have hMle : M ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G := Subgroup.le_piCore_of_isPiGroup hMpi
    have hOM : O ≤ M := (QuotientGroup.ker_mk' O).symm.le.trans (MonoidHom.ker_le_comap q _)
    let eGM : ((G ⧸ O) ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ O)) ≃* (G ⧸ M) := by
      have hmap : M.map q = Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ O) :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective O) _
      exact (QuotientGroup.quotientMulEquivOfEq hmap.symm).trans
        (QuotientGroup.quotientQuotientEquivQuotient O M hOM)
    have hGM_p : IsPGroup p (G ⧸ M) :=
      (isPNilpotent_iff_isPGroup_quotient_piCore.mp hQ_pnil).of_equiv eGM
    have hsurj : Function.Surjective
        (QuotientGroup.map M (Subgroup.piCore ({p}ᶜ : Set ℕ) G) (MonoidHom.id G) hMle) := fun z ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ z
      exact ⟨QuotientGroup.mk' M g, rfl⟩
    exact isPNilpotent_iff_isPGroup_quotient_piCore.mpr (hGM_p.of_surjective _ hsurj)

end Group

namespace GroupClass

/-- `locallyPiNilpotentClass π` is a nonempty Fitting class (`IsNonemptyFittingClass`). -/
theorem isNonemptyFittingClass_locallyPiNilpotentClass (π : Set ℕ) :
    IsNonemptyFittingClass (locallyPiNilpotentClass.{u} π) := by
  have hprod : IsNonemptyFittingClass
      (fittingProduct (piGroupClass.{u} πᶜ) (nilpotentPiClass.{u} π)) :=
    isNonemptyFittingClass_fittingProduct (isNonemptyFittingClass_piGroupClass πᶜ)
      (isNonemptyFittingClass_nilpotentPiClass π)
  refine isNonemptyFittingClass_iff.mpr
    ⟨isGroupClass_iff.mpr ⟨fun G _ _ ↦ Group.IsLocallyPiNilpotent.of_subsingleton,
      fun e hG ↦ (MulEquiv.isLocallyPiNilpotent_congr e).mp hG⟩, ?_, ?_⟩
  · rw [isSnClosed_iff]
    intro G _ _ N _ hG
    rw [locallyPiNilpotentClass_apply, Group.isLocallyPiNilpotent_iff_fittingProduct] at hG ⊢
    exact hprod.of_normal N hG
  · rw [isNormalJoinClosed_iff]
    intro G _ _ N₁ N₂ _ _ hN₁ hN₂
    rw [locallyPiNilpotentClass_apply, Group.isLocallyPiNilpotent_iff_fittingProduct] at hN₁ hN₂ ⊢
    exact hprod.sup_of_normal N₁ N₂ hN₁ hN₂

/-- The bundled nonempty Fitting class $\mathfrak{N}^\pi$ of locally $\pi$-nilpotent groups. -/
def locallyPiNilpotentFittingClass (π : Set ℕ) : FittingClass.{u} :=
  ⟨locallyPiNilpotentClass π, isNonemptyFittingClass_locallyPiNilpotentClass π⟩

/-- Underlying group class of `GroupClass.locallyPiNilpotentFittingClass`. -/
@[simp]
theorem coe_locallyPiNilpotentFittingClass (π : Set ℕ) :
    (locallyPiNilpotentFittingClass.{u} π : GroupClass.{u}) =
      locallyPiNilpotentClass.{u} π := by rfl

end GroupClass

namespace Group

/-- Every finite nilpotent group is locally $\pi$-nilpotent. -/
theorem IsNilpotent.isLocallyPiNilpotent {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    [Group.IsNilpotent G] : IsLocallyPiNilpotent π G :=
  Group.IsLocallyPiNilpotent.of_isNilpotent

/-- Every finite locally $\pi$-nilpotent group is $\pi$-soluble. -/
theorem IsLocallyPiNilpotent.isPiSolvable {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (hG : IsLocallyPiNilpotent π G) : IsPiSolvable π G :=
  isPiSolvable_iff_forall_isPSolvable.mpr fun p hpπ hp ↦ (hG p hpπ hp).isPSolvable

end Group

namespace GroupClass

/-- **Locally $\pi$-nilpotent radical under $O_{\pi^c}(G) = \bot$**: in any finite group $G$ with
$O_{\pi^c}(G) = \bot$, the $\mathfrak{N}^\pi$-radical equals $F(G) \cap O_\pi(G)$ (and in
particular is a normal nilpotent $\pi$-subgroup satisfying
$G_{\mathfrak{N}^\pi} \le F(G)$ and $G_{\mathfrak{N}^\pi} \le O_\pi(G)$). -/
theorem fittingRadical_locallyPiNilpotentClass_of_piCore_eq_bot {π : Set ℕ} {G : Type u}
    [Group G] [Finite G] (hbot : Subgroup.piCore πᶜ G = ⊥) :
    fittingRadical (locallyPiNilpotentClass.{u} π) G =
      Subgroup.fittingSubgroup G ⊓ Subgroup.piCore π G := by
  let R := fittingRadical (locallyPiNilpotentClass.{u} π) G
  have hF : IsNonemptyFittingClass (locallyPiNilpotentClass.{u} π) :=
    isNonemptyFittingClass_locallyPiNilpotentClass π
  have hR_mem : Group.IsLocallyPiNilpotent π R := hF.mem_fittingRadical
  have hR_compl : Subgroup.piCore πᶜ R = ⊥ := by
    let C := Subgroup.piCore πᶜ R
    have hCchar : C.Characteristic := Subgroup.instCharacteristicPiCore πᶜ R
    have hCnorm : (C.map R.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
    have hCpi : IsPiGroup πᶜ (C.map R.subtype) :=
      (Subgroup.isPiGroup_piCore πᶜ R).map R.subtype
    have hCle : C.map R.subtype ≤ Subgroup.piCore πᶜ G := Subgroup.le_piCore_of_isPiGroup hCpi
    rw [hbot, le_bot_iff, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype] at hCle
    exact le_bot_iff.mp hCle
  have hR_prod := Group.isLocallyPiNilpotent_iff_fittingProduct.mp hR_mem
  rw [fittingProduct_apply, nilpotentPiClass_apply] at hR_prod
  let eR : (R ⧸ fittingRadical (piGroupClass.{u} πᶜ) R) ≃* (R ⧸ (⊥ : Subgroup R)) :=
    QuotientGroup.quotientMulEquivOfEq ((fittingRadical_piGroupClass_eq_piCore πᶜ R).trans hR_compl)
  let e : R ≃* (R ⧸ fittingRadical (piGroupClass.{u} πᶜ) R) :=
    QuotientGroup.quotientBot.symm.trans eR.symm
  have hR_nilQ : Group.IsNilpotent (R ⧸ fittingRadical (piGroupClass.{u} πᶜ) R) := hR_prod.1
  have hR_nil : Group.IsNilpotent R :=
    Group.nilpotent_of_surjective e.symm.toMonoidHom e.symm.surjective
  have hR_pi : IsPiGroup π R := hR_prod.2.of_equiv e.symm
  refine le_antisymm
    (le_inf Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
      (Subgroup.le_piCore_of_isPiGroup hR_pi)) ?_
  have hinf_norm : (Subgroup.fittingSubgroup G ⊓ Subgroup.piCore π G).Normal :=
    Subgroup.normal_inf_normal _ _
  have hinf_nil : Group.IsNilpotent ↥(Subgroup.fittingSubgroup G ⊓ Subgroup.piCore π G) :=
    Group.nilpotent_of_mulEquiv
      (Subgroup.subgroupOfEquivOfLe (inf_le_left :
        Subgroup.fittingSubgroup G ⊓ Subgroup.piCore π G ≤ Subgroup.fittingSubgroup G))
  exact le_fittingRadical_of_normal _
    ((locallyPiNilpotentClass_apply π _).mpr Group.IsLocallyPiNilpotent.of_isNilpotent)

end GroupClass

namespace Group

/-- **Strict separation witness between `Group.IsPiNilpotent` and
`Group.IsLocallyPiNilpotent`**: on $\mathrm{Sym}(3)$ with $\pi = \{2, 3\}$, $\mathrm{Sym}(3)$
is $\{2, 3\}$-nilpotent (`IsPiNilpotent {2, 3}`) because $|\mathrm{Sym}(3)| = 6$, yet fails to be
locally $\{2, 3\}$-nilpotent because it is not $3$-nilpotent. -/
private theorem witness_isPiNilpotent_not_isLocallyPiNilpotent_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsPiNilpotent ({2, 3} : Set ℕ) (Equiv.Perm (Fin 3)) ∧
      ¬ IsLocallyPiNilpotent ({2, 3} : Set ℕ) (Equiv.Perm (Fin 3)) := by
  have hpi : IsPiGroup ({2, 3} : Set ℕ) (Equiv.Perm (Fin 3)) :=
    isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ by
      have hcard : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        decide
      rw [hcard] at hdvd
      rcases hp.dvd_mul.mp hdvd with h2 | h3
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
  have hpiNil : IsPiNilpotent ({2, 3} : Set ℕ) (Equiv.Perm (Fin 3)) :=
    isPiNilpotent_iff.mpr (hpi.to_quotient _)
  have hnotLoc : ¬ IsLocallyPiNilpotent ({2, 3} : Set ℕ) (Equiv.Perm (Fin 3)) := fun h ↦ by
    have : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
    have h3 : IsPNilpotent 3 (Equiv.Perm (Fin 3)) := h 3 (by simp) Nat.prime_three
    exact not_isPiNilpotent_three_perm_fin_three.2.2
      (isPiNilpotent_singleton_iff_isPNilpotent.mpr h3)
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, hpiNil, hnotLoc⟩

end Group

end PaperLib
