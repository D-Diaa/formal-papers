/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.InverseSemigroup.WagnerPreston.SymmetricInverseOrder
public import PaperLib.GroupTheory.Semigroup.InverseQuotient

import PaperLib.GroupTheory.Semigroup.ReesQuotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.TFAE

/-!
# Inverse Semigroups: Natural Partial Order, Wagner–Preston Embedding, $\sigma$, and Munn Theory

This module develops a unified, universe-polymorphic theory of inverse semigroups on top of
`InverseSemigroup`, `InverseSemigroup.PartialPerm`, `Semigroup.IdempotentPoset`,
`InverseSemigroup.minGroupCon`, `InverseSemigroup.MaxGroupQuotient`,
`PaperLib.GroupTheory.InverseWreathCohom.munnCongr`,
`PaperLib.GroupTheory.InverseWreathCohom.IsFundamental`, and `InverseSemigroup.ExelMonoid`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.GroupTheory.InverseSemigroup.idempotentPosetInfSemigroupOrderIso`: canonical order
  isomorphism `Semigroup.IdempotentPoset (InfSemigroup E) ≃o E` for any meet-semilattice `E`.
* `PaperLib.GroupTheory.InverseSemigroup.compatInf`: explicit compatible binary meet candidate
  `a * (star b * b)` in an inverse semigroup.
* `PaperLib.GroupTheory.InverseSemigroup.wagnerPrestonOrderEmbedding`: bundled order embedding
  `(S, naturalPartialOrder S) ↪o PartialPerm S` induced by `wagnerPrestonHom`.
* `PaperLib.GroupTheory.InverseSemigroup.wagnerPrestonGroupUnitHom`,
  `PaperLib.GroupTheory.InverseSemigroup.wagnerPrestonCayleyHom`: group unit lift and Cayley
  permutation embedding `G →* Equiv.Perm G` via `(PartialPerm G)ˣ ≃* Equiv.Perm G`.
* `PaperLib.GroupTheory.InverseSemigroup.maxGroupQuotientMap`,
  `PaperLib.GroupTheory.InverseSemigroup.maxGroupQuotientCongr`: functoriality of the maximal
  group quotient `MaxGroupQuotient`.

## Main results

* `PaperLib.GroupTheory.InverseSemigroup.idempotents_commute_semilattice`,
  `PaperLib.GroupTheory.InverseSemigroup.idempotentSemilattice_val_inf`,
  `PaperLib.GroupTheory.InverseSemigroup.idempotentSemilattice_le_iff`,
  `PaperLib.GroupTheory.InverseSemigroup.idempotentSemilattice_inf_isGLB`,
  `PaperLib.GroupTheory.InverseSemigroup.generalizedInverse_laws`,
  `PaperLib.GroupTheory.InverseSemigroup.inverseSemigroup_ext_of_toSemigroup_eq`,
  `PaperLib.GroupTheory.InverseSemigroup.hasUniqueInverses_iff_existsUnique_inverseSemigroup`:
  Lawson–Munn characterization of unique inverses, meet-semilattice order on idempotents,
  generalized inverse laws, and uniqueness of extending `InverseSemigroup` instances.
* `PaperLib.GroupTheory.InverseSemigroup.ehresmannLawson_naturalPartialOrder`,
  `PaperLib.GroupTheory.InverseSemigroup.naturalLE_four_way_tfae`,
  `PaperLib.GroupTheory.InverseSemigroup.compatInf_isGLB`,
  `PaperLib.GroupTheory.InverseSemigroup.domIdem_compatInf`,
  `PaperLib.GroupTheory.InverseSemigroup.ranIdem_compatInf`,
  `PaperLib.GroupTheory.InverseSemigroup.greenR_iff_eq_of_naturalLE`,
  `PaperLib.GroupTheory.InverseSemigroup.greenL_iff_eq_of_naturalLE`:
  Ehresmann–Lawson natural partial order, greatest lower bounds of compatible pairs, and Green
  cancellation under `NaturalLE`.
* `PaperLib.GroupTheory.InverseSemigroup.wagnerPreston_symmetricInverse_embedding`,
  `PaperLib.GroupTheory.InverseSemigroup.wagnerPrestonHom_compatInf_mem_iff`,
  `PaperLib.GroupTheory.InverseSemigroup.wagnerPreston_group_cayley_embedding`:
  Wagner–Preston embedding into `PartialPerm S` preserving meets of compatible pairs, and Cayley
  specialization for groups.
* `PaperLib.GroupTheory.InverseSemigroup.minGroupCon_characterizations`,
  `PaperLib.GroupTheory.InverseSemigroup.minGroupCon_universal_minimality`,
  `PaperLib.GroupTheory.InverseSemigroup.isEUnitary_tfae`,
  `PaperLib.GroupTheory.InverseSemigroup.munnCongr_eq_ker_munnRepHom`,
  `PaperLib.GroupTheory.InverseSemigroup.munnCongr_le_greenH`,
  `PaperLib.GroupTheory.InverseSemigroup.isFundamental_munnQuotient`,
  `PaperLib.GroupTheory.InverseSemigroup.munnCongr_maximality_and_fundamental`:
  minimum group congruence $\sigma$, five-way $E$-unitary equivalence, and Munn congruence $\mu$
  with fundamentality of $S / \mu$.

## References

* M. Petrich, *Inverse Semigroups* (1984), John Wiley & Sons, New York, Chs. I–III, ISBN
  0-471-87545-7.
* J. M. Howie, *Fundamentals of Semigroup Theory* (1995), Oxford University Press, Ch. 5, ISBN
  0-19-851194-9.
* M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries* (1998), World Scientific
  Publishing Co., Singapore, Chs. 1–3, 5, ISBN 981-02-3316-7.

## Tags

inverse semigroup, natural partial order, Wagner-Preston theorem, Munn congruence, E-unitary
-/

public section

namespace PaperLib.GroupTheory.InverseSemigroup

open _root_.InverseSemigroup
open PaperLib.GroupTheory.InverseWreathCohom (munnCongr munnRel munnCongr_iff munnRel_iff
  IsIdempotentSeparating isIdempotentSeparating_iff le_munnCongr_iff_isIdempotentSeparating
  munnRel_iff_munnRepHom_eq munnRel_idempotent_separating
  IsFundamental isFundamental_iff isFundamental_iff_munnCongr_eq_bot
  isFundamental_iff_forall_idempotentSeparating_eq_bot
  isFundamental_iff_centralizer_idempotents isFundamental_symmetricInverseMonoid
  unitsMulEquivPerm domIdem ranIdem val_domIdem val_ranIdem domIdem_star ranIdem_star
  restrictElem corestrictElem domIdem_restrictElem ranIdem_corestrictElem)

/-! ### 1. Idempotent Semilattice, Generalized Inverse Laws, and Unique Inverses -/

section IdempotentsAndUniqueInverses

/-- **Lawson–Munn characterization**: a semigroup $S$ has unique semigroup inverses if and only
if $S$ is regular and all idempotents in $S$ commute. -/
theorem idempotents_commute_semilattice {S : Type*} [Semigroup S] :
    Semigroup.HasUniqueInverses S ↔
      Semigroup.IsRegular S ∧ ∀ e f : S, e * e = e → f * f = f → e * f = f * e :=
  PaperLib.GroupTheory.InverseWreathCohom.idempotents_commute_unique_inverse

/-- The binary meet in `Semigroup.IdempotentPoset S` has underlying element $e f$. -/
theorem idempotentSemilattice_val_inf {S : Type*} [_root_.InverseSemigroup S]
    (e f : Semigroup.IdempotentPoset S) :
    (e ⊓ f).val = e.val * f.val :=
  Semigroup.IdempotentPoset.val_inf e f

/-- On `Semigroup.IdempotentPoset S`, the Rees order coincides both with $e = e f$ and with
the natural partial order `NaturalLE`. -/
theorem idempotentSemilattice_le_iff {S : Type*} [_root_.InverseSemigroup S]
    {e f : Semigroup.IdempotentPoset S} :
    (e ≤ f ↔ e.val = e.val * f.val) ∧ (e ≤ f ↔ NaturalLE e.val f.val) := by
  have h1 : e ≤ f ↔ e.val = e.val * f.val :=
    Semigroup.IdempotentPoset.le_iff_mul_eq_left.trans eq_comm
  refine ⟨h1, h1.trans ?_⟩
  rw [naturalLE_iff, star_eq_self_of_mem_idempotents e.isIdempotent, mul_assoc,
    e.isIdempotent.eq, _root_.InverseSemigroup.comm_of_idempotent f.isIdempotent e.isIdempotent]

/-- The meet `e ⊓ f` of two idempotents is their greatest lower bound in `(S, NaturalLE)`. -/
theorem idempotentSemilattice_inf_isGLB {S : Type*} [_root_.InverseSemigroup S]
    (e f : Semigroup.IdempotentPoset S) :
    @IsGLB S (naturalPartialOrder S).toLE {e.val, f.val} (e ⊓ f).val := by
  let : PartialOrder S := naturalPartialOrder S
  obtain ⟨hle1, hle2, hglb⟩ :=
    isGLB_pair_of_mem_idempotents e.isIdempotent f.isIdempotent
  refine ⟨?_, ?_⟩
  · rintro x (hx | hx)
    · exact hx ▸ hle1
    · exact hx ▸ hle2
  · intro u hu
    exact hglb u (hu (Set.mem_insert _ _)) (hu (Set.mem_insert_of_mem _ rfl))

/-- For any meet-semilattice $E$, the idempotent semilattice of `InfSemigroup E` is
order-isomorphic to $E$. -/
@[expose] def idempotentPosetInfSemigroupOrderIso (E : Type*) [SemilatticeInf E] :
    Semigroup.IdempotentPoset (InfSemigroup E) ≃o E where
  toFun e := e.val.toInf
  invFun x := ⟨InfSemigroup.ofInf x, mem_idempotents_infSemigroup (InfSemigroup.ofInf x)⟩
  left_inv e := by ext; rfl
  right_inv _ := rfl
  map_rel_iff' {e f} := by
    change e.val.toInf ≤ f.val.toInf ↔ e ≤ f
    rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left, InfSemigroup.ext_iff,
      InfSemigroup.toInf_mul, inf_eq_left]

/-- Evaluation of `idempotentPosetInfSemigroupOrderIso`. -/
@[simp, grind =] lemma idempotentPosetInfSemigroupOrderIso_apply {E : Type*} [SemilatticeInf E]
    (e : Semigroup.IdempotentPoset (InfSemigroup E)) :
    idempotentPosetInfSemigroupOrderIso E e = e.val.toInf := rfl

/-- Evaluation of the inverse of `idempotentPosetInfSemigroupOrderIso`. -/
@[simp, grind =] lemma idempotentPosetInfSemigroupOrderIso_symm_apply
    {E : Type*} [SemilatticeInf E] (x : E) :
    ((idempotentPosetInfSemigroupOrderIso E).symm x).val = InfSemigroup.ofInf x := rfl

/-- **Generalized inverse laws** in an inverse semigroup: anti-multiplicativity, involutivity,
fixation of idempotents, and uniqueness of the semigroup inverse. -/
theorem generalizedInverse_laws {S : Type*} [_root_.InverseSemigroup S] :
    (∀ x y : S, star (x * y) = star y * star x) ∧
    (∀ x : S, star (star x) = x) ∧
    (∀ e : S, e ∈ idempotents S → star e = e) ∧
    (∀ x y : S, IsSemigroupInverse x y ↔ y = star x) :=
  ⟨star_mul, star_star, fun _ he ↦ star_eq_self_of_mem_idempotents he,
    isSemigroupInverse_iff_eq_star⟩

/-- **Generalized inverse laws** derived directly from `Semigroup.HasUniqueInverses S`. -/
theorem generalizedInverse_laws_of_hasUniqueInverses {S : Type*} [Semigroup S]
    (h : Semigroup.HasUniqueInverses S) :
    let inv : S → S := fun x ↦ Classical.choose (h x).exists
    (∀ x y : S, inv (x * y) = inv y * inv x) ∧
    (∀ x : S, inv (inv x) = x) ∧
    (∀ e : S, e * e = e → inv e = e) ∧
    (∀ x : S, IsSemigroupInverse x (inv x)) := by
  obtain ⟨h1, h2, h3⟩ := PaperLib.GroupTheory.InverseWreathCohom.unique_inverse_laws h
  exact ⟨h1, h2, h3, fun x ↦ Classical.choose_spec (h x).exists⟩

/-- Two `InverseSemigroup` instances extending the same `Semigroup` structure are equal. -/
theorem inverseSemigroup_ext_of_toSemigroup_eq {S : Type*}
    {I₁ I₂ : _root_.InverseSemigroup S} (h : I₁.toSemigroup = I₂.toSemigroup) :
    I₁ = I₂ := by
  have hstar : ∀ x : S, I₁.star x = I₂.star x := by
    intro x
    have hinv₂ : @IsSemigroupInverse S I₁.toSemigroup x (I₂.star x) := by
      rw [h]
      exact @isSemigroupInverse_star S I₂ x
    exact ((@isSemigroupInverse_iff_eq_star S I₁ x (I₂.star x)).mp hinv₂).symm
  cases I₁ with | @mk toS₁ st₁ _ _ =>
  cases I₂ with | @mk toS₂ st₂ _ _ =>
  dsimp only at h
  subst h
  congr 1
  cases st₁ with | @mk inv₁ _ =>
  cases st₂ with | @mk inv₂ _ =>
  congr 1
  cases inv₁ with | @mk s₁ _ =>
  cases inv₂ with | @mk s₂ _ =>
  congr 1
  cases s₁ with | mk f₁ =>
  cases s₂ with | mk f₂ =>
  congr 1
  exact funext hstar

/-- Exact correspondence: a semigroup $S$ has unique inverses if and only if it admits a unique
`InverseSemigroup S` instance extending its given `Semigroup S` structure. -/
theorem hasUniqueInverses_iff_existsUnique_inverseSemigroup
    {S : Type*} [instS : Semigroup S] :
    Semigroup.HasUniqueInverses S ↔
      ∃! I : _root_.InverseSemigroup S, I.toSemigroup = instS := by
  refine ⟨fun h ↦ ⟨h.toInverseSemigroup, rfl, fun I hI ↦
      inverseSemigroup_ext_of_toSemigroup_eq hI⟩, ?_⟩
  rintro ⟨I, hI, _⟩
  cases hI
  exact _root_.InverseSemigroup.hasUniqueInverses S

end IdempotentsAndUniqueInverses

/-! ### 2. Ehresmann–Lawson Natural Partial Order, Compatible Meets, and Green Cancellation -/

section NaturalOrderAndCompatibleMeets

/-- Four-way equivalence for the natural partial order `NaturalLE` on an inverse semigroup. -/
theorem naturalLE_four_way_tfae {S : Type*} [_root_.InverseSemigroup S] (a b : S) :
    [NaturalLE a b,
     ∃ e ∈ idempotents S, a = b * e,
     a = a * star a * b,
     ∃ f ∈ idempotents S, a = f * b].TFAE := by
  tfae_have 1 ↔ 2 := (exists_mul_idempotent_iff a b).symm
  tfae_have 1 ↔ 3 := (naturalLE_tfae a b).out 1 3
  tfae_have 1 ↔ 4 := (exists_idempotent_mul_iff a b).symm
  tfae_finish

/-- **Ehresmann–Lawson natural partial order**: `naturalPartialOrder S` matches `NaturalLE`,
satisfies all four idempotent-restriction characterizations, and is compatible with multiplication
and `star`. -/
theorem ehresmannLawson_naturalPartialOrder (S : Type*) [_root_.InverseSemigroup S] :
    (∀ a b : S, (naturalPartialOrder S).le a b ↔ NaturalLE a b) ∧
    (∀ a b : S, NaturalLE a b ↔ a = b * star a * a) ∧
    (∀ a b : S, NaturalLE a b ↔ ∃ e ∈ idempotents S, a = b * e) ∧
    (∀ a b : S, NaturalLE a b ↔ a = a * star a * b) ∧
    (∀ a b : S, NaturalLE a b ↔ ∃ f ∈ idempotents S, a = f * b) ∧
    (∀ a₁ b₁ a₂ b₂ : S, NaturalLE a₁ b₁ → NaturalLE a₂ b₂ →
      NaturalLE (a₁ * a₂) (b₁ * b₂)) ∧
    (∀ a b : S, NaturalLE a b → NaturalLE (star a) (star b)) :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ naturalLE_iff,
    fun a b ↦ (exists_mul_idempotent_iff a b).symm,
    fun a b ↦ (naturalLE_four_way_tfae a b).out 1 3,
    fun a b ↦ (exists_idempotent_mul_iff a b).symm,
    fun _ _ _ _ h₁ h₂ ↦ h₁.mul_mono h₂,
    fun _ _ h ↦ h.star_mono⟩

/-- Any semigroup homomorphism between inverse semigroups maps idempotents to idempotents. -/
theorem map_mem_idempotents {S T : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T]
    (f : S →ₙ* T) {e : S} (he : e ∈ idempotents S) :
    f e ∈ idempotents T := by
  rw [mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp he]

/-- Any semigroup homomorphism between inverse semigroups preserves `NaturalLE`. -/
theorem naturalLE_map {S T : Type*} [_root_.InverseSemigroup S] [_root_.InverseSemigroup T]
    (f : S →ₙ* T) {a b : S} (h : NaturalLE a b) :
    NaturalLE (f a) (f b) := by
  rw [naturalLE_iff] at h ⊢
  calc f a = f (b * star a * a) := congrArg f h
    _ = f b * star (f a) * f a := by
      rw [map_mul, map_mul, _root_.InverseSemigroup.map_star]

/-- Any semigroup homomorphism between inverse semigroups preserves `AreCompatible`. -/
theorem areCompatible_map {S T : Type*} [_root_.InverseSemigroup S] [_root_.InverseSemigroup T]
    (f : S →ₙ* T) {a b : S} (h : AreCompatible a b) :
    AreCompatible (f a) (f b) := by
  rw [areCompatible_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · simpa only [map_mul, _root_.InverseSemigroup.map_star] using map_mem_idempotents f h.1
  · simpa only [map_mul, _root_.InverseSemigroup.map_star] using map_mem_idempotents f h.2

/-- Explicit binary meet candidate $a (b^* b)$ for two elements of an inverse semigroup. When
`AreCompatible a b`, this is the greatest lower bound of $\{a, b\}$ under `NaturalLE`. -/
@[expose] def compatInf {S : Type*} [_root_.InverseSemigroup S] (a b : S) : S :=
  a * (star b * b)

/-- Definitional unfolding of `compatInf`. -/
lemma compatInf_def {S : Type*} [_root_.InverseSemigroup S] (a b : S) :
    compatInf a b = a * (star b * b) := rfl

private lemma star_mul_symm_of_areCompatible {S : Type*} [_root_.InverseSemigroup S]
    {a b : S} (h : AreCompatible a b) : star b * a = star a * b := by
  have h1 := star_eq_self_of_mem_idempotents (areCompatible_iff.mp h).1
  simpa only [star_mul, star_star] using h1

private lemma mul_star_symm_of_areCompatible {S : Type*} [_root_.InverseSemigroup S]
    {a b : S} (h : AreCompatible a b) : b * star a = a * star b := by
  have h2 := star_eq_self_of_mem_idempotents (areCompatible_iff.mp h).2
  simpa only [star_mul, star_star] using h2

/-- For compatible elements $a, b$, `compatInf a b = compatInf b a`, i.e.
$a (b^* b) = b (a^* a)$. -/
theorem compatInf_comm {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (h : AreCompatible a b) :
    compatInf a b = compatInf b a := by
  rw [compatInf_def, compatInf_def]
  have h2 : a * star b ∈ idempotents S := (areCompatible_iff.mp h).2
  have hsym := mul_star_symm_of_areCompatible h
  calc a * (star b * b)
      = (a * star b) * b := (mul_assoc a (star b) b).symm
    _ = ((a * star b) * (a * star b)) * b := by rw [mem_idempotents_iff.mp h2]
    _ = (b * star a) * (a * star b) * b := by rw [hsym]
    _ = b * ((star a * a) * (star b * b)) := by simp only [mul_assoc]
    _ = b * ((star b * b) * (star a * a)) := by
          rw [_root_.InverseSemigroup.comm_of_idempotent
            (star_mul_self_mem_idempotents a) (star_mul_self_mem_idempotents b)]
    _ = (b * star b * b) * (star a * a) := by simp only [mul_assoc]
    _ = b * (star a * a) := by rw [_root_.InverseSemigroup.mul_star_mul_self b]

/-- For compatible elements $a, b$, `compatInf a b` also equals the left corestriction
$(b b^*) a$. -/
theorem compatInf_eq_corestrict {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (h : AreCompatible a b) :
    compatInf a b = (b * star b) * a := by
  rw [compatInf_def]
  have h1 := star_mul_symm_of_areCompatible h
  have h2 := mul_star_symm_of_areCompatible h
  calc a * (star b * b) = (a * star b) * b := (mul_assoc _ _ _).symm
    _ = (b * star a) * b := by rw [← h2]
    _ = b * (star a * b) := mul_assoc _ _ _
    _ = b * (star b * a) := by rw [← h1]
    _ = (b * star b) * a := (mul_assoc _ _ _).symm

/-- `compatInf a b` always lies below `a` in `NaturalLE`. -/
theorem compatInf_le_left {S : Type*} [_root_.InverseSemigroup S] (a b : S) :
    NaturalLE (compatInf a b) a :=
  (exists_mul_idempotent_iff (compatInf a b) a).mp
    ⟨star b * b, star_mul_self_mem_idempotents b, compatInf_def a b⟩

/-- When `AreCompatible a b`, `compatInf a b` lies below `b` in `NaturalLE`. -/
theorem compatInf_le_right {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (h : AreCompatible a b) :
    NaturalLE (compatInf a b) b := by
  rw [compatInf_comm h]
  exact compatInf_le_left b a

/-- Any common lower bound $u \le a, b$ under `NaturalLE` lies below `compatInf a b`. -/
theorem le_compatInf {S : Type*} [_root_.InverseSemigroup S] {u a b : S}
    (hua : NaturalLE u a) (hub : NaturalLE u b) :
    NaturalLE u (compatInf a b) := by
  have hmul : NaturalLE (u * (star u * u)) (a * (star b * b)) :=
    hua.mul_mono (hub.star_mono.mul_mono hub)
  rwa [← mul_assoc u (star u) u, _root_.InverseSemigroup.mul_star_mul_self u] at hmul

/-- **Greatest lower bound of compatible elements**: whenever `AreCompatible a b`, `compatInf a b`
is the exact greatest lower bound of $\{a, b\}$ in `(S, naturalPartialOrder S)`. -/
theorem compatInf_isGLB {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (h : AreCompatible a b) :
    @IsGLB S (naturalPartialOrder S).toLE {a, b} (compatInf a b) := by
  let : PartialOrder S := naturalPartialOrder S
  refine ⟨?_, ?_⟩
  · rintro x (hx | hx)
    · rw [hx]
      exact compatInf_le_left a b
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact compatInf_le_right h
  · intro u hu
    exact le_compatInf (hu (Set.mem_insert _ _)) (hu (Set.mem_insert_of_mem _ rfl))

/-- Domain idempotent of `compatInf a b`: $d(a \wedge b) = d(a) \sqcap d(b)$. -/
theorem domIdem_compatInf {S : Type*} [_root_.InverseSemigroup S] (a b : S) :
    domIdem (compatInf a b) = domIdem a ⊓ domIdem b :=
  domIdem_restrictElem a (domIdem b)

/-- Range idempotent of `compatInf a b` for compatible $a, b$:
$r(a \wedge b) = r(a) \sqcap r(b)$. -/
theorem ranIdem_compatInf {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (h : AreCompatible a b) :
    ranIdem (compatInf a b) = ranIdem a ⊓ ranIdem b := by
  have hcore : compatInf a b = corestrictElem (ranIdem b) a := compatInf_eq_corestrict h
  rw [hcore, ranIdem_corestrictElem, inf_comm]

/-- Involution `star` distributes over `compatInf` on compatible elements. -/
theorem star_compatInf {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (h : AreCompatible a b) :
    star (compatInf a b) = compatInf (star a) (star b) := by
  rw [compatInf_eq_corestrict h, compatInf_def, star_mul,
    star_eq_self_of_mem_idempotents (mul_star_self_mem_idempotents b), star_star]

/-- Every semigroup homomorphism between inverse semigroups preserves `compatInf`. -/
theorem map_compatInf {S T : Type*} [_root_.InverseSemigroup S] [_root_.InverseSemigroup T]
    (f : S →ₙ* T) (a b : S) :
    f (compatInf a b) = compatInf (f a) (f b) := by
  rw [compatInf_def, compatInf_def, map_mul, map_mul, _root_.InverseSemigroup.map_star]

/-- Green's $\mathcal{R}$-cancellation under `NaturalLE`: $a \mathrel{\mathcal{R}} b$ and
$a \le b$ imply $a = b$. -/
theorem greenR_cancel_of_naturalLE {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (hr : Semigroup.GreenR a b) (hle : NaturalLE a b) : a = b :=
  eq_of_greenR_of_naturalLE hr hle

/-- Green's $\mathcal{L}$-cancellation under `NaturalLE`: $a \mathrel{\mathcal{L}} b$ and
$a \le b$ imply $a = b$. -/
theorem greenL_cancel_of_naturalLE {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (hl : Semigroup.GreenL a b) (hle : NaturalLE a b) : a = b :=
  eq_of_greenL_of_naturalLE hl hle

/-- Under `NaturalLE a b`, $a \mathrel{\mathcal{R}} b$ holds if and only if $a = b$. -/
theorem greenR_iff_eq_of_naturalLE {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (hle : NaturalLE a b) : Semigroup.GreenR a b ↔ a = b :=
  ⟨fun hr ↦ greenR_cancel_of_naturalLE hr hle, fun h ↦ h ▸ Semigroup.GreenR.refl a⟩

/-- Under `NaturalLE a b`, $a \mathrel{\mathcal{L}} b$ holds if and only if $a = b$. -/
theorem greenL_iff_eq_of_naturalLE {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (hle : NaturalLE a b) : Semigroup.GreenL a b ↔ a = b :=
  ⟨fun hl ↦ greenL_cancel_of_naturalLE hl hle, fun h ↦ h ▸ Semigroup.GreenL.refl a⟩

end NaturalOrderAndCompatibleMeets

/-! ### 3. Wagner–Preston Embedding and Cayley Group Embedding -/

section WagnerPrestonAndCayley

/-- In `PartialPerm X`, the compatible meet `compatInf f g` of compatible partial bijections is
literally their graph intersection. -/
theorem partialPerm_mem_compatInf_iff {X : Type*} {f g : PartialPerm X}
    (h : AreCompatible f g) (x y : X) :
    y ∈ (compatInf f g).toPEquiv x ↔ y ∈ f.toPEquiv x ∧ y ∈ g.toPEquiv x := by
  rw [compatInf_def, PartialPerm.star_mul_self_eq_partialId_ran, PartialPerm.toPEquiv_mul,
    PEquiv.mem_trans]
  constructor
  · rintro ⟨z, hfz, hzg⟩
    obtain ⟨hzran, rfl⟩ := PartialPerm.mem_toPEquiv_partialId_iff.mp hzg
    obtain ⟨x', hx'⟩ := PartialPerm.mem_ran_iff.mp hzran
    have hfg : x' ∈ (f * star g).toPEquiv x := by
      rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
      exact ⟨z, hfz, by rw [PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem]; exact hx'⟩
    have hx'x : x' = x :=
      PartialPerm.mem_idempotents_iff_eq.mp (areCompatible_iff.mp h).2 x x' hfg
    exact ⟨hfz, hx'x ▸ hx'⟩
  · rintro ⟨hf, hg⟩
    exact ⟨y, hf, PartialPerm.mem_toPEquiv_partialId_iff.mpr
      ⟨PartialPerm.mem_ran_iff.mpr ⟨x, hg⟩, rfl⟩⟩

/-- `wagnerPrestonHom` sends compatible meets `compatInf a b` to graph intersection in
`PartialPerm S`. -/
theorem wagnerPrestonHom_compatInf_mem_iff {S : Type*} [_root_.InverseSemigroup S]
    {a b : S} (h : AreCompatible a b) (x y : S) :
    y ∈ (wagnerPrestonHom (compatInf a b)).toPEquiv x ↔
      y ∈ (wagnerPrestonHom a).toPEquiv x ∧ y ∈ (wagnerPrestonHom b).toPEquiv x := by
  rw [map_compatInf]
  exact partialPerm_mem_compatInf_iff (areCompatible_map wagnerPrestonHom h) x y

/-- Bundled order embedding `(S, naturalPartialOrder S) ↪o PartialPerm S` given by
`wagnerPrestonHom`. -/
@[expose] noncomputable def wagnerPrestonOrderEmbedding (S : Type*) [_root_.InverseSemigroup S] :
    @OrderEmbedding S (PartialPerm S)
      (naturalPartialOrder S).toLE inferInstance where
  toFun := wagnerPrestonHom
  inj' := wagnerPrestonHom_injective
  map_rel_iff' := PaperLib.GroupTheory.InverseWreathCohom.wagnerPrestonHom_le_iff

/-- Evaluation of `wagnerPrestonOrderEmbedding`. -/
@[simp, grind =] lemma wagnerPrestonOrderEmbedding_apply {S : Type*} [_root_.InverseSemigroup S]
    (a : S) :
    wagnerPrestonOrderEmbedding S a = wagnerPrestonHom a := rfl

/-- **Wagner–Preston symmetric inverse embedding theorem**: `wagnerPrestonHom : S →ₙ* PartialPerm S`
is an injective star-homomorphism that order-embeds `NaturalLE`, preserves and reflects
`AreCompatible`, and maps compatible meets to graph intersection in `PartialPerm S`. -/
theorem wagnerPreston_symmetricInverse_embedding (S : Type*) [_root_.InverseSemigroup S] :
    Function.Injective (wagnerPrestonHom : S →ₙ* PartialPerm S) ∧
    (∀ a : S, wagnerPrestonHom (star a) = star (wagnerPrestonHom a)) ∧
    (∀ a b : S, NaturalLE a b ↔ wagnerPrestonHom a ≤ wagnerPrestonHom b) ∧
    (∀ a b : S, AreCompatible a b ↔
      AreCompatible (wagnerPrestonHom a) (wagnerPrestonHom b)) ∧
    (∀ a b : S, AreCompatible a b → ∀ x y : S,
      y ∈ (wagnerPrestonHom (compatInf a b)).toPEquiv x ↔
        y ∈ (wagnerPrestonHom a).toPEquiv x ∧ y ∈ (wagnerPrestonHom b).toPEquiv x) :=
  ⟨wagnerPrestonHom_injective,
    wagnerPrestonHom_star,
    fun _ _ ↦ PaperLib.GroupTheory.InverseWreathCohom.wagnerPrestonHom_le_iff.symm,
    fun _ _ ↦ PaperLib.GroupTheory.InverseWreathCohom.wagnerPrestonHom_areCompatible_iff.symm,
    fun _ _ h x y ↦ wagnerPrestonHom_compatInf_mem_iff h x y⟩

/-- For any group $G$, `wagnerPrestonHom 1` is the identity partial bijection
`1 : PartialPerm G`. -/
theorem wagnerPrestonHom_ofGroup_one (G : Type*) [Group G] :
    (@wagnerPrestonHom G (_root_.InverseSemigroup.ofGroup G) (1 : G) :
      PartialPerm G) = 1 := by
  let : _root_.InverseSemigroup G := _root_.InverseSemigroup.ofGroup G
  refine PartialPerm.ext_mem_iff fun x y ↦ ?_
  rw [toPEquiv_wagnerPrestonHom, mem_wagnerPrestonPEquiv_iff,
    PartialPerm.one_eq_partialId_univ, PartialPerm.mem_toPEquiv_partialId_iff]
  change (x * 1 * (1 : G)⁻¹ = x ∧ x * 1 = y) ↔ x ∈ Set.univ ∧ x = y
  simp only [mul_one, inv_one, Set.mem_univ, true_and]

/-- For any group $G$, `wagnerPrestonHom g` is the total right-translation bijection
$x \mapsto xg$. -/
theorem wagnerPrestonHom_ofGroup_mem_iff (G : Type*) [Group G] (g x y : G) :
    y ∈ (@wagnerPrestonHom G (_root_.InverseSemigroup.ofGroup G) g :
      PartialPerm G).toPEquiv x ↔ x * g = y := by
  let : _root_.InverseSemigroup G := _root_.InverseSemigroup.ofGroup G
  rw [toPEquiv_wagnerPrestonHom, mem_wagnerPrestonPEquiv_iff]
  change (x * g * g⁻¹ = x ∧ x * g = y) ↔ x * g = y
  simp only [mul_inv_cancel_right, true_and]

/-- On any group $G$, the Wagner–Preston representation lands in the unit group
`(PartialPerm G)ˣ`, yielding a group homomorphism `G →* (PartialPerm G)ˣ`. -/
@[expose] noncomputable def wagnerPrestonGroupUnitHom (G : Type*) [Group G] :
    G →* (PartialPerm G)ˣ :=
  let : _root_.InverseSemigroup G := _root_.InverseSemigroup.ofGroup G
  { toFun := fun g ↦
      ⟨@wagnerPrestonHom G (_root_.InverseSemigroup.ofGroup G) g,
        @wagnerPrestonHom G (_root_.InverseSemigroup.ofGroup G) g⁻¹,
        by rw [← map_mul, mul_inv_cancel, wagnerPrestonHom_ofGroup_one],
        by rw [← map_mul, inv_mul_cancel, wagnerPrestonHom_ofGroup_one]⟩
    map_one' := Units.ext (wagnerPrestonHom_ofGroup_one G)
    map_mul' := fun g h ↦
      Units.ext (map_mul (@wagnerPrestonHom G (_root_.InverseSemigroup.ofGroup G)) g h) }

/-- Underlying partial bijection of `wagnerPrestonGroupUnitHom G g`. -/
@[simp, grind =] lemma wagnerPrestonGroupUnitHom_coe (G : Type*) [Group G] (g : G) :
    ((wagnerPrestonGroupUnitHom G g : (PartialPerm G)ˣ) : PartialPerm G) =
      @wagnerPrestonHom G (_root_.InverseSemigroup.ofGroup G) g := rfl

/-- `wagnerPrestonGroupUnitHom G` is injective. -/
theorem wagnerPrestonGroupUnitHom_injective (G : Type*) [Group G] :
    Function.Injective (wagnerPrestonGroupUnitHom G) := by
  let : _root_.InverseSemigroup G := _root_.InverseSemigroup.ofGroup G
  intro g h hgh
  exact @wagnerPrestonHom_injective G (_root_.InverseSemigroup.ofGroup G) g h
    (congrArg Units.val hgh)

/-- On any group $G$, composing `wagnerPrestonGroupUnitHom G` with the canonical isomorphism
`(PartialPerm G)ˣ ≃* Equiv.Perm G` yields an injective Cayley homomorphism `G →* Equiv.Perm G`. -/
noncomputable def wagnerPrestonCayleyHom (G : Type*) [Group G] :
    G →* Equiv.Perm G :=
  (unitsMulEquivPerm G).toMonoidHom.comp (wagnerPrestonGroupUnitHom G)

/-- Definitional unfolding of `wagnerPrestonCayleyHom`. -/
theorem wagnerPrestonCayleyHom_def (G : Type*) [Group G] :
    wagnerPrestonCayleyHom G =
      (unitsMulEquivPerm G).toMonoidHom.comp (wagnerPrestonGroupUnitHom G) := by rfl

/-- Evaluation of `wagnerPrestonCayleyHom G g`. -/
@[simp, grind =] theorem wagnerPrestonCayleyHom_apply (G : Type*) [Group G] (g : G) :
    wagnerPrestonCayleyHom G g = unitsMulEquivPerm G (wagnerPrestonGroupUnitHom G g) := by rfl

/-- `wagnerPrestonCayleyHom G : G →* Equiv.Perm G` is injective. -/
theorem wagnerPrestonCayleyHom_injective (G : Type*) [Group G] :
    Function.Injective (wagnerPrestonCayleyHom G) :=
  (unitsMulEquivPerm G).injective.comp (wagnerPrestonGroupUnitHom_injective G)

/-- **Cayley specialization of Wagner–Preston**: for any group $G$, the Wagner–Preston
representation lands in `(PartialPerm G)ˣ` with graph $x \mapsto x g$ and composes with
`(PartialPerm G)ˣ ≃* Equiv.Perm G` to give an injective group homomorphism `G →* Equiv.Perm G`. -/
theorem wagnerPreston_group_cayley_embedding (G : Type*) [Group G] :
    ∃ φ : G →* Equiv.Perm G,
      Function.Injective φ ∧
      φ = (unitsMulEquivPerm G).toMonoidHom.comp (wagnerPrestonGroupUnitHom G) ∧
      ∀ g x y : G,
        y ∈ ((wagnerPrestonGroupUnitHom G g : (PartialPerm G)ˣ) :
          PartialPerm G).toPEquiv x ↔ x * g = y :=
  ⟨wagnerPrestonCayleyHom G, wagnerPrestonCayleyHom_injective G, rfl,
    wagnerPrestonHom_ofGroup_mem_iff G⟩

end WagnerPrestonAndCayley

/-! ### 4. Minimum Group Congruence $\sigma$, Functoriality, $E$-Unitary TFAE, and Munn Bridge -/

section MinGroupConEUnitaryAndMunn

/-- Five-way characterization of the minimum group congruence $\sigma$: right idempotent
multiplier, left idempotent multiplier, common `NaturalLE` lower bound, and equality in the
maximal group quotient `MaxGroupQuotient`. -/
theorem minGroupCon_characterizations {S : Type*} [_root_.InverseSemigroup S] (a b : S) :
    [minGroupCon S a b,
     ∃ e ∈ idempotents S, a * e = b * e,
     ∃ e ∈ idempotents S, e * a = e * b,
     ∃ u : S, NaturalLE u a ∧ NaturalLE u b,
     mkMaxGroupQuotient a = mkMaxGroupQuotient b].TFAE := by
  tfae_have 1 ↔ 2 := minGroupCon_iff
  tfae_have 1 ↔ 3 := minGroupCon_iff_exists_left
  tfae_have 1 ↔ 4 := minGroupCon_iff_exists_naturalLE
  tfae_have 2 ↔ 5 := mkMaxGroupQuotient_eq_iff.symm
  tfae_finish

/-- **Universal minimality of $\sigma$**: on a nonempty inverse semigroup $S$, `minGroupCon S` is
a group congruence, and a congruence `c : Con S` is a group congruence if and only if
`minGroupCon S ≤ c`, equivalently `c` identifies all pairs of idempotents. -/
theorem minGroupCon_universal_minimality (S : Type*) [_root_.InverseSemigroup S] [Nonempty S] :
    (minGroupCon S).IsGroupCongruence ∧
    (∀ c : Con S, c.IsGroupCongruence ↔ minGroupCon S ≤ c) ∧
    (∀ c : Con S, c.IsGroupCongruence ↔
      ∀ e ∈ idempotents S, ∀ f ∈ idempotents S, c e f) :=
  ⟨isGroupCongruence_iff_minGroupCon_le.mpr le_rfl,
    fun _ ↦ isGroupCongruence_iff_minGroupCon_le,
    fun _ ↦ isGroupCongruence_iff_forall_idempotent_rel⟩

/-- Any semigroup homomorphism between inverse semigroups preserves the minimum group
congruence $\sigma$. -/
theorem minGroupCon_map {S T : Type*} [_root_.InverseSemigroup S] [_root_.InverseSemigroup T]
    (f : S →ₙ* T) {a b : S} (h : minGroupCon S a b) :
    minGroupCon T (f a) (f b) := by
  obtain ⟨e, he, hab⟩ := minGroupCon_iff.mp h
  refine minGroupCon_iff.mpr ⟨f e, map_mem_idempotents f he, ?_⟩
  rw [← map_mul, ← map_mul, hab]

/-- Functorial induced group homomorphism `MaxGroupQuotient S →* MaxGroupQuotient T` associated
to any semigroup homomorphism `f : S →ₙ* T` between nonempty inverse semigroups. -/
noncomputable def maxGroupQuotientMap {S T : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [Nonempty S] [Nonempty T]
    (f : S →ₙ* T) :
    MaxGroupQuotient S →* MaxGroupQuotient T :=
  MaxGroupQuotient.lift (mkMaxGroupQuotient.comp f)

/-- Definitional unfolding of `maxGroupQuotientMap`. -/
theorem maxGroupQuotientMap_def {S T : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [Nonempty S] [Nonempty T]
    (f : S →ₙ* T) :
    maxGroupQuotientMap f = MaxGroupQuotient.lift (mkMaxGroupQuotient.comp f) := by rfl

/-- Action of `maxGroupQuotientMap f` on quotient classes `mkMaxGroupQuotient x`. -/
@[simp, grind =] theorem maxGroupQuotientMap_mk {S T : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [Nonempty S] [Nonempty T]
    (f : S →ₙ* T) (x : S) :
    maxGroupQuotientMap f (mkMaxGroupQuotient x) = mkMaxGroupQuotient (f x) :=
  MaxGroupQuotient.lift_mk (mkMaxGroupQuotient.comp f) x

/-- Functoriality on identities: `maxGroupQuotientMap (MulHom.id S) = MonoidHom.id _`. -/
@[simp] theorem maxGroupQuotientMap_id (S : Type*) [_root_.InverseSemigroup S] [Nonempty S] :
    maxGroupQuotientMap (MulHom.id S) = MonoidHom.id (MaxGroupQuotient S) :=
  MaxGroupQuotient.hom_ext fun x ↦ by
    simp only [maxGroupQuotientMap_mk, MulHom.id_apply, MonoidHom.id_apply]

/-- Functoriality on compositions:
`maxGroupQuotientMap (g.comp f) = (maxGroupQuotientMap g).comp (maxGroupQuotientMap f)`. -/
@[simp] theorem maxGroupQuotientMap_comp {S T U : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [_root_.InverseSemigroup U]
    [Nonempty S] [Nonempty T] [Nonempty U]
    (g : T →ₙ* U) (f : S →ₙ* T) :
    maxGroupQuotientMap (g.comp f) = (maxGroupQuotientMap g).comp (maxGroupQuotientMap f) :=
  MaxGroupQuotient.hom_ext fun x ↦ by
    simp only [maxGroupQuotientMap_mk, MulHom.comp_apply, MonoidHom.comp_apply]

/-- A multiplicative equivalence $S \simeq^* T$ of nonempty inverse semigroups induces a group
isomorphism between their maximal group quotients. -/
noncomputable def maxGroupQuotientCongr {S T : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [Nonempty S] [Nonempty T]
    (e : S ≃* T) :
    MaxGroupQuotient S ≃* MaxGroupQuotient T where
  toFun := maxGroupQuotientMap e.toMulHom
  invFun := maxGroupQuotientMap e.symm.toMulHom
  left_inv q := by
    obtain ⟨x, rfl⟩ := mkMaxGroupQuotient_surjective q
    rw [maxGroupQuotientMap_mk, maxGroupQuotientMap_mk]
    exact congrArg mkMaxGroupQuotient (e.symm_apply_apply x)
  right_inv q := by
    obtain ⟨y, rfl⟩ := mkMaxGroupQuotient_surjective q
    rw [maxGroupQuotientMap_mk, maxGroupQuotientMap_mk]
    exact congrArg mkMaxGroupQuotient (e.apply_symm_apply y)
  map_mul' := map_mul (maxGroupQuotientMap e.toMulHom)

/-- Application of `maxGroupQuotientCongr` reduces to `maxGroupQuotientMap`. -/
@[simp, grind =] theorem maxGroupQuotientCongr_apply {S T : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [Nonempty S] [Nonempty T]
    (e : S ≃* T) (q : MaxGroupQuotient S) :
    maxGroupQuotientCongr e q = maxGroupQuotientMap e.toMulHom q := by rfl

/-- Action of `maxGroupQuotientCongr e` on quotient classes `mkMaxGroupQuotient x`. -/
theorem maxGroupQuotientCongr_mk {S T : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [Nonempty S] [Nonempty T]
    (e : S ≃* T) (x : S) :
    maxGroupQuotientCongr e (mkMaxGroupQuotient x) = mkMaxGroupQuotient (e x) :=
  maxGroupQuotientMap_mk e.toMulHom x

/-- Application of `(maxGroupQuotientCongr e).symm` reduces to `maxGroupQuotientMap`. -/
@[simp, grind =] theorem maxGroupQuotientCongr_symm_apply {S T : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [Nonempty S] [Nonempty T]
    (e : S ≃* T) (q : MaxGroupQuotient T) :
    (maxGroupQuotientCongr e).symm q = maxGroupQuotientMap e.symm.toMulHom q := by rfl

/-- Action of `(maxGroupQuotientCongr e).symm` on quotient classes `mkMaxGroupQuotient y`. -/
theorem maxGroupQuotientCongr_symm_mk {S T : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [Nonempty S] [Nonempty T]
    (e : S ≃* T) (y : T) :
    (maxGroupQuotientCongr e).symm (mkMaxGroupQuotient y) = mkMaxGroupQuotient (e.symm y) :=
  maxGroupQuotientMap_mk e.symm.toMulHom y

/-- `maxGroupQuotientCongr` preserves the identity equivalence. -/
@[simp] theorem maxGroupQuotientCongr_refl (S : Type*) [_root_.InverseSemigroup S] [Nonempty S] :
    maxGroupQuotientCongr (MulEquiv.refl S) = MulEquiv.refl (MaxGroupQuotient S) := by
  ext q
  obtain ⟨x, rfl⟩ := mkMaxGroupQuotient_surjective q
  simp only [maxGroupQuotientCongr_apply, maxGroupQuotientMap_mk, MulEquiv.coe_toMulHom,
    MulEquiv.refl_apply]

/-- `maxGroupQuotientCongr` preserves composition of multiplicative equivalences. -/
@[simp] theorem maxGroupQuotientCongr_trans {S T U : Type*}
    [_root_.InverseSemigroup S] [_root_.InverseSemigroup T] [_root_.InverseSemigroup U]
    [Nonempty S] [Nonempty T] [Nonempty U]
    (e₁ : S ≃* T) (e₂ : T ≃* U) :
    maxGroupQuotientCongr (e₁.trans e₂) =
      (maxGroupQuotientCongr e₁).trans (maxGroupQuotientCongr e₂) := by
  ext q
  obtain ⟨x, rfl⟩ := mkMaxGroupQuotient_surjective q
  simp only [maxGroupQuotientCongr_apply, maxGroupQuotientMap_mk, MulEquiv.coe_toMulHom,
    MulEquiv.trans_apply]

private lemma minGroupCon_self_mul_star_of_idempotent_mul {S : Type*} [_root_.InverseSemigroup S]
    {e s : S} (he : IsIdempotentElem e) (hes : IsIdempotentElem (e * s)) :
    minGroupCon S s (s * star s) := by
  refine minGroupCon_iff_exists_left.mpr ⟨e, he, ?_⟩
  calc e * s = (e * s) * (e * s) := hes.eq.symm
    _ = (e * s) * star (e * s) := by rw [star_eq_self_of_mem_idempotents hes]
    _ = (e * s) * (star s * e) := by rw [star_mul, star_eq_self_of_mem_idempotents he]
    _ = e * ((s * star s) * e) := by simp only [mul_assoc]
    _ = e * (e * (s * star s)) := by
          rw [_root_.InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents s) he]
    _ = (e * e) * (s * star s) := (mul_assoc e e (s * star s)).symm
    _ = e * (s * star s) := by rw [he.eq]

/-- **Five-way characterization of $E$-unitary inverse semigroups**:
1. $S$ is $E$-unitary (`Semigroup.IsEUnitary S`);
2. $\sigma$ is idempotent-pure;
3. $\sigma$ coincides with compatibility `AreCompatible`;
4. $\sigma \cap \mathcal{R} = \Delta_S$;
5. $\sigma \cap \mathcal{L} = \Delta_S$. -/
theorem isEUnitary_tfae (S : Type*) [_root_.InverseSemigroup S] :
    [Semigroup.IsEUnitary S,
     (minGroupCon S).IsIdempotentPure,
     ∀ a b : S, minGroupCon S a b ↔ AreCompatible a b,
     ∀ a b : S, minGroupCon S a b → Semigroup.GreenR a b → a = b,
     ∀ a b : S, minGroupCon S a b → Semigroup.GreenL a b → a = b].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [Semigroup.isEUnitary_iff, isIdempotentPure_minGroupCon_iff]
  tfae_have 2 ↔ 3 := by
    rw [isIdempotentPure_iff_le_areCompatible]
    exact ⟨fun h a b ↦ ⟨fun hσ ↦ h hσ, areCompatible_imp_minGroupCon⟩,
      fun h a b hσ ↦ (h a b).mp hσ⟩
  tfae_have 3 → 4 := fun h a b hσ hR ↦ eq_of_greenR_of_areCompatible hR ((h a b).mp hσ)
  tfae_have 3 → 5 := fun h a b hσ hL ↦ eq_of_greenL_of_areCompatible hL ((h a b).mp hσ)
  tfae_have 4 → 1 := by
    intro h4
    rw [Semigroup.isEUnitary_iff]
    intro e s he hes
    have hσ : minGroupCon S s (s * star s) :=
      minGroupCon_self_mul_star_of_idempotent_mul he hes
    have hEq : s = s * star s := h4 s (s * star s) hσ (greenR_mul_star_self s)
    exact hEq ▸ mul_star_self_mem_idempotents s
  tfae_have 5 → 1 := by
    intro h5
    rw [Semigroup.isEUnitary_iff]
    intro e s he hes
    have hσ1 : minGroupCon S s (s * star s) :=
      minGroupCon_self_mul_star_of_idempotent_mul he hes
    have hσ2 : minGroupCon S (s * star s) (star s * s) :=
      minGroupCon_of_mem_idempotents (mul_star_self_mem_idempotents s)
        (star_mul_self_mem_idempotents s)
    have hEq : s = star s * s :=
      h5 s (star s * s) ((minGroupCon S).trans hσ1 hσ2) (greenL_star_mul_self s)
    exact hEq ▸ star_mul_self_mem_idempotents s
  tfae_finish

/-- Munn's congruence `munnCongr S` is the exact kernel of the Munn representation
`munnRepHom S`. -/
theorem munnCongr_eq_ker_munnRepHom (S : Type*) [_root_.InverseSemigroup S] :
    munnCongr S = Con.ker (munnRepHom S) :=
  Con.ext fun _ _ ↦ munnCongr_iff.trans munnRel_iff_munnRepHom_eq

/-- Munn's congruence is contained in Green's $\mathcal{H}$-relation: $a \mathrel{\mu} b$ implies
$a \mathrel{\mathcal{H}} b$. -/
theorem munnCongr_le_greenH {S : Type*} [_root_.InverseSemigroup S] {a b : S}
    (h : munnCongr S a b) :
    Semigroup.GreenH a b := by
  have hrep : munnRepHom S a = munnRepHom S b := munnRel_iff_munnRepHom_eq.mp (munnCongr_iff.mp h)
  have hdom : (munnRepHom S a).1.unop.dom = (munnRepHom S b).1.unop.dom := by rw [hrep]
  have hran : (munnRepHom S a).1.unop.ran = (munnRepHom S b).1.unop.ran := by rw [hrep]
  rw [munnRepHom_dom, munnRepHom_dom, Set.Iic_inj] at hdom
  rw [munnRepHom_ran, munnRepHom_ran, Set.Iic_inj] at hran
  exact Semigroup.greenH_iff.mpr
    ⟨greenL_iff_star_mul_eq.mpr (congrArg Semigroup.IdempotentPoset.val hdom),
     greenR_iff_mul_star_eq.mpr (congrArg Semigroup.IdempotentPoset.val hran)⟩

/-- The quotient of any inverse semigroup by Munn's congruence `munnCongr S` is fundamental. -/
theorem isFundamental_munnQuotient (S : Type*) [_root_.InverseSemigroup S] :
    IsFundamental (munnCongr S).Quotient := by
  rw [isFundamental_iff_centralizer_idempotents]
  intro q
  refine Con.induction_on q fun a hcomm ↦ ?_
  -- Step 1: verify `munnCongr S a (star a * a)` via idempotent separation of `μ`.
  have hrel : munnCongr S a (star a * a) := by
    rw [munnCongr_iff, munnRel_iff]
    intro e he
    have heq : ((a * e : S) : (munnCongr S).Quotient) = ((e * a : S) : (munnCongr S).Quotient) :=
      hcomm (e : (munnCongr S).Quotient)
        (Con.mem_idempotents_quotient_iff (munnCongr S) |>.mpr ⟨e, he, rfl⟩)
    have hμae : munnCongr S (a * e) (e * a) := (munnCongr S).eq.mp heq
    have hμ_idem : munnCongr S ((star a * a) * e) (star a * e * a) := by
      simpa only [mul_assoc] using (munnCongr S).mul ((munnCongr S).refl (star a)) hμae
    have hidem_eq : (star a * a) * e = star a * e * a :=
      munnRel_idempotent_separating
        (mul_mem_idempotents (star_mul_self_mem_idempotents a) he)
        (conj_mem_idempotents a he) (munnCongr_iff.mp hμ_idem)
    rw [star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents a), ← hidem_eq]
    calc (star a * a) * e
        = ((star a * a) * (star a * a)) * e := by
            rw [mem_idempotents_iff.mp (star_mul_self_mem_idempotents a)]
      _ = (star a * a) * ((star a * a) * e) := mul_assoc _ _ _
      _ = (star a * a) * (e * (star a * a)) := by
            rw [_root_.InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents a) he]
      _ = (star a * a) * e * (star a * a) := (mul_assoc _ _ _).symm
  -- Step 2: lift `[a] = [star a * a]` to idempotency in `(munnCongr S).Quotient`.
  have hq : (a : (munnCongr S).Quotient) = ((star a * a : S) : (munnCongr S).Quotient) :=
    (munnCongr S).eq.mpr hrel
  rw [hq]
  exact (Con.mem_idempotents_quotient_iff (munnCongr S)).mpr
    ⟨star a * a, star_mul_self_mem_idempotents a, rfl⟩

/-- **Munn congruence maximality and fundamental theorem bridge**: `munnCongr S` is the maximum
idempotent-separating congruence, equals `Con.ker (munnRepHom S)`, lies inside Green's
$\mathcal{H}$-relation, has fundamental quotient $S / \mu$, and characterizes `IsFundamental S`
via triviality of $\mu$, triviality of idempotent-separating congruences, and idempotency of the
centralizer of $E(S)$. -/
theorem munnCongr_maximality_and_fundamental (S : Type*) [_root_.InverseSemigroup S] :
    IsIdempotentSeparating (munnCongr S) ∧
    (∀ c : Con S, IsIdempotentSeparating c ↔ c ≤ munnCongr S) ∧
    munnCongr S = Con.ker (munnRepHom S) ∧
    (∀ a b : S, munnCongr S a b → Semigroup.GreenH a b) ∧
    IsFundamental (munnCongr S).Quotient ∧
    (IsFundamental S ↔ munnCongr S = ⊥) ∧
    (IsFundamental S ↔ ∀ c : Con S, IsIdempotentSeparating c → c = ⊥) ∧
    (IsFundamental S ↔
      ∀ s : S, (∀ e ∈ idempotents S, s * e = e * s) → s ∈ idempotents S) :=
  ⟨fun _ _ he hf h ↦ munnRel_idempotent_separating he hf (munnCongr_iff.mp h),
    fun c ↦ (le_munnCongr_iff_isIdempotentSeparating c).symm,
    munnCongr_eq_ker_munnRepHom S,
    fun _ _ h ↦ munnCongr_le_greenH h,
    isFundamental_munnQuotient S,
    isFundamental_iff_munnCongr_eq_bot S,
    isFundamental_iff_forall_idempotentSeparating_eq_bot S,
    isFundamental_iff_centralizer_idempotents S⟩

end MinGroupConEUnitaryAndMunn

/-! ### 5. Concrete Positive and Sharpness Examples -/

section Examples

private lemma no_group_of_distinct_idempotents {S : Type*} [instS : Semigroup S]
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hne : e ≠ f) :
    ¬ ∃ G : Group S, G.toSemigroup = instS := by
  rintro ⟨G, hG⟩
  cases hG
  let : Group S := G
  have he1 : e = 1 := mul_left_cancel (he.eq.trans (mul_one e).symm)
  have hf1 : f = 1 := mul_left_cancel (hf.eq.trans (mul_one f).symm)
  exact hne (he1.trans hf1.symm)

-- Positive and sharpness example on `PartialPerm (Fin 3)`: fundamental, non-commutative,
-- distinct idempotents (no extending `Group` structure), and not `E`-unitary.
example :
    IsFundamental (PartialPerm (Fin 3)) ∧
    (∃ f g : PartialPerm (Fin 3), f * g ≠ g * f) ∧
    (∃ e f : PartialPerm (Fin 3),
      e ∈ idempotents (PartialPerm (Fin 3)) ∧
      f ∈ idempotents (PartialPerm (Fin 3)) ∧ e ≠ f) ∧
    (¬ ∃ G : Group (PartialPerm (Fin 3)),
      G.toSemigroup = (inferInstance : Semigroup (PartialPerm (Fin 3)))) ∧
    ¬ Semigroup.IsEUnitary (PartialPerm (Fin 3)) := by
  let f01 : PartialPerm (Fin 3) := ⟨PEquiv.single 0 1⟩
  let f12 : PartialPerm (Fin 3) := ⟨PEquiv.single 1 2⟩
  let e0 : PartialPerm (Fin 3) := PartialPerm.partialId ({(0 : Fin 3)} : Set _)
  let e1 : PartialPerm (Fin 3) := PartialPerm.partialId ({(1 : Fin 3)} : Set _)
  have hnoncomm : f01 * f12 ≠ f12 * f01 := by
    intro heq
    have h2 : (2 : Fin 3) ∈ (f01 * f12).toPEquiv 0 := by
      rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
      exact ⟨1, by simp [f01], by simp [f12]⟩
    rw [heq, PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at h2
    rcases h2 with ⟨z, hz, _⟩
    have hnone : f12.toPEquiv 0 = none :=
      PEquiv.single_apply_of_ne (by decide : (1 : Fin 3) ≠ 0) (2 : Fin 3)
    rw [hnone] at hz
    exact Option.not_mem_none z hz
  have he0 : e0 ∈ idempotents (PartialPerm (Fin 3)) := PartialPerm.partialId_mem_idempotents _
  have he1 : e1 ∈ idempotents (PartialPerm (Fin 3)) := PartialPerm.partialId_mem_idempotents _
  have he01 : e0 ≠ e1 := by
    intro heq
    have hset : ({(0 : Fin 3)} : Set (Fin 3)) = {1} := PartialPerm.partialId_inj.mp heq
    have h01 : (0 : Fin 3) = 1 := Set.mem_singleton_iff.mp (hset ▸ Set.mem_singleton (0 : Fin 3))
    exact (by decide : (0 : Fin 3) ≠ 1) h01
  have hnotEU : ¬ Semigroup.IsEUnitary (PartialPerm (Fin 3)) := by
    intro hEU
    let e2 : PartialPerm (Fin 3) := PartialPerm.partialId ({(2 : Fin 3)} : Set _)
    have he2 : IsIdempotentElem e2 := PartialPerm.partialId_mem_idempotents _
    have he2f : IsIdempotentElem (e2 * f01) := by
      rw [← mem_idempotents_iff_isIdempotentElem, PartialPerm.mem_idempotents_iff_eq]
      intro x y hxy
      rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hxy
      rcases hxy with ⟨z, hz, hzf⟩
      obtain ⟨hx2, rfl⟩ := PartialPerm.mem_toPEquiv_partialId_iff.mp hz
      rw [Set.mem_singleton_iff] at hx2
      subst hx2
      have hnone : f01.toPEquiv 2 = none :=
        PEquiv.single_apply_of_ne (by decide : (0 : Fin 3) ≠ 2) (1 : Fin 3)
      rw [hnone] at hzf
      exact (Option.not_mem_none y hzf).elim
    have hf01_idem : f01 ∈ idempotents (PartialPerm (Fin 3)) := hEU he2 he2f
    have h10 : (1 : Fin 3) = 0 :=
      PartialPerm.mem_idempotents_iff_eq.mp hf01_idem 0 1 (by simp [f01])
    exact (by decide : (1 : Fin 3) ≠ 0) h10
  exact ⟨isFundamental_symmetricInverseMonoid (Fin 3),
    ⟨f01, f12, hnoncomm⟩,
    ⟨e0, e1, he0, he1, he01⟩,
    no_group_of_distinct_idempotents he0 he1 he01,
    hnotEU⟩

-- Positive example on `ExelMonoid (Multiplicative (ZMod 2))`: nontrivial, `F`-inverse, `E`-unitary,
-- distinct idempotents, no extending `Group` structure, and
-- `MaxGroupQuotient ≃* Multiplicative (ZMod 2)`.
example :
    Nontrivial (ExelMonoid (Multiplicative (ZMod 2))) ∧
    IsFInverse (ExelMonoid (Multiplicative (ZMod 2))) ∧
    Semigroup.IsEUnitary (ExelMonoid (Multiplicative (ZMod 2))) ∧
    (∃ e f : ExelMonoid (Multiplicative (ZMod 2)),
      e ∈ idempotents (ExelMonoid (Multiplicative (ZMod 2))) ∧
      f ∈ idempotents (ExelMonoid (Multiplicative (ZMod 2))) ∧ e ≠ f) ∧
    (¬ ∃ G : Group (ExelMonoid (Multiplicative (ZMod 2))),
      G.toSemigroup = (inferInstance : Semigroup (ExelMonoid (Multiplicative (ZMod 2))))) ∧
    Nonempty (MaxGroupQuotient (ExelMonoid (Multiplicative (ZMod 2))) ≃*
      Multiplicative (ZMod 2)) := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1 : g ≠ 1 := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact (by decide : (1 : ZMod 2) ≠ 0) h0
  let e1 : ExelMonoid (Multiplicative (ZMod 2)) := 1
  let e2 : ExelMonoid (Multiplicative (ZMod 2)) := ExelMonoid.of g * star (ExelMonoid.of g)
  have he1 : e1 ∈ idempotents (ExelMonoid (Multiplicative (ZMod 2))) := by
    rw [mem_idempotents_iff, mul_one]
  have he2 : e2 ∈ idempotents (ExelMonoid (Multiplicative (ZMod 2))) :=
    mul_star_self_mem_idempotents (ExelMonoid.of g)
  have he12 : e1 ≠ e2 := by
    intro heq
    have hmem : g ∈ e2.subset := by
      rw [ExelMonoid.mem_mul_subset_iff]
      exact Or.inl (ExelMonoid.mem_subset_of_iff.mpr (Or.inr rfl))
    rw [← heq, ExelMonoid.one_subset, Finset.mem_singleton] at hmem
    exact hg1 hmem
  have hF : IsFInverse (ExelMonoid (Multiplicative (ZMod 2))) :=
    ExelMonoid.isFInverse (Multiplicative (ZMod 2))
  exact ⟨inferInstance, hF, hF.isEUnitary,
    ⟨e1, e2, he1, he2, he12⟩,
    no_group_of_distinct_idempotents he1 he2 he12,
    ⟨ExelMonoid.maxGroupQuotientMulEquiv (Multiplicative (ZMod 2))⟩⟩

-- Sharpness example (`Semigroup.LeftZeroSemigroup (Fin 2)`): regular with non-commuting
-- idempotents, failing `Semigroup.HasUniqueInverses` and admitting no `InverseSemigroup` structure.
example :
    Semigroup.IsRegular (Semigroup.LeftZeroSemigroup (Fin 2)) ∧
    (∃ e f : Semigroup.LeftZeroSemigroup (Fin 2), e * e = e ∧ f * f = f ∧ e * f ≠ f * e) ∧
    ¬ Semigroup.HasUniqueInverses (Semigroup.LeftZeroSemigroup (Fin 2)) ∧
    ¬ ∃ I : _root_.InverseSemigroup (Semigroup.LeftZeroSemigroup (Fin 2)),
      I.toSemigroup = (inferInstance : Semigroup (Semigroup.LeftZeroSemigroup (Fin 2))) := by
  have hReg : Semigroup.IsRegular (Semigroup.LeftZeroSemigroup (Fin 2)) := fun a ↦ ⟨a, rfl⟩
  have hNonComm :
      ∃ e f : Semigroup.LeftZeroSemigroup (Fin 2), e * e = e ∧ f * f = f ∧ e * f ≠ f * e :=
    ⟨⟨0⟩, ⟨1⟩, rfl, rfl,
      fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (congrArg Semigroup.LeftZeroSemigroup.val h)⟩
  have hNotUniq : ¬ Semigroup.HasUniqueInverses (Semigroup.LeftZeroSemigroup (Fin 2)) :=
    fun hU ↦ by
      obtain ⟨_, hComm⟩ := idempotents_commute_semilattice.mp hU
      obtain ⟨e, f, he, hf, hne⟩ := hNonComm
      exact hne (hComm e f he hf)
  have hNoInv :
      ¬ ∃ I : _root_.InverseSemigroup (Semigroup.LeftZeroSemigroup (Fin 2)),
        I.toSemigroup = (inferInstance : Semigroup (Semigroup.LeftZeroSemigroup (Fin 2))) :=
    fun ⟨I, hI⟩ ↦ hNotUniq <|
      (hasUniqueInverses_iff_existsUnique_inverseSemigroup.mpr
        ⟨I, hI, fun J hJ ↦ inverseSemigroup_ext_of_toSemigroup_eq (hJ.trans hI.symm)⟩)
  exact ⟨hReg, hNonComm, hNotUniq, hNoInv⟩

-- Sharpness example (`Multiplicative ℕ`): not regular, failing `Semigroup.HasUniqueInverses`,
-- and admitting no extending `InverseSemigroup` structure.
example :
    ¬ Semigroup.IsRegular (Multiplicative ℕ) ∧
    ¬ Semigroup.HasUniqueInverses (Multiplicative ℕ) ∧
    ¬ ∃ I : _root_.InverseSemigroup (Multiplicative ℕ),
      I.toSemigroup = (inferInstance : Semigroup (Multiplicative ℕ)) := by
  have hNotReg : ¬ Semigroup.IsRegular (Multiplicative ℕ) := by
    intro hReg
    obtain ⟨y, hy⟩ := hReg (Multiplicative.ofAdd (1 : ℕ))
    have hnat : 1 + Multiplicative.toAdd y + 1 = 1 := congrArg Multiplicative.toAdd hy
    omega
  have hNotUniq : ¬ Semigroup.HasUniqueInverses (Multiplicative ℕ) := fun hU ↦
    hNotReg (idempotents_commute_semilattice.mp hU).1
  have hNoInv :
      ¬ ∃ I : _root_.InverseSemigroup (Multiplicative ℕ),
        I.toSemigroup = (inferInstance : Semigroup (Multiplicative ℕ)) :=
    fun ⟨I, hI⟩ ↦ hNotUniq <|
      (hasUniqueInverses_iff_existsUnique_inverseSemigroup.mpr
        ⟨I, hI, fun J hJ ↦ inverseSemigroup_ext_of_toSemigroup_eq (hJ.trans hI.symm)⟩)
  exact ⟨hNotReg, hNotUniq, hNoInv⟩

end Examples

end PaperLib.GroupTheory.InverseSemigroup
