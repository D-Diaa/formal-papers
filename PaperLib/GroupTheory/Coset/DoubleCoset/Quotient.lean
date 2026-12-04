module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Identity

/-!
# Double-Coset Quotient Equivalences, Functoriality, and Surjective Descent

This module develops structural equivalences and homomorphism functoriality for double-coset
quotients `DoubleCoset.Quotient (H : Set G) K` ($H \backslash G / K$), complementing the subgroup
inclusion maps, right-conjugation equivalence, and isomorphism transport in
`TauCeti.GroupTheory.DoubleCoset.Map`:

1. **Boundary equivalences and terminal instances**: constructive identifications
   $\{1\} \backslash G / K \simeq G / K$,
   $H \backslash G / \{1\} \simeq G \backslash_{\mathrm{r}} H$, and $H \backslash G / \{1\} \simeq
   G / H$ (via $g \mapsto g^{-1}$), together with `Unique` instances on $G \backslash G / K$ and
   $H \backslash G / G$.
2. **Normal subgroup collapse**: when $H \trianglelefteq G$, every double coset $H a K$ equals the
   left coset $a (H \sqcup K)$ and $H \backslash G / K \simeq G / (H \sqcup K)$; symmetrically,
   when $K \trianglelefteq G$, every double coset $H a K$ equals the right coset $(H \sqcup K) a$
   and $H \backslash G / K \simeq G / (H \sqcup K)$ via $a \mapsto a^{-1}$.
3. **Left and simultaneous conjugation**: constructive equivalences identifying
   $H \backslash G / K$ with $(g H g^{-1}) \backslash G / K$ via left translation by $g$ and with
   $(g H g^{-1}) \backslash G / (g K g^{-1})$ via inner automorphism by $g$.
4. **Homomorphism functoriality**: the natural map $H \backslash G / K \to H' \backslash G' / K'$
   induced by a group homomorphism $f : G \to G'$ satisfying $H \le f^{-1}(H')$ and
   $K \le f^{-1}(K')$, together with its identity, composition, and surjectivity laws.
5. **Kernel absorption and surjective quotient descent**: preimage characterizations of mapped
   double cosets $f(H) f(a) f(K)$ via $H \sqcup \ker f$ and $K \sqcup \ker f$, the exact
   injectivity criterion for `PaperLib.DoubleCoset.quotientMap`, and induced equivalences for
   surjective homomorphisms and quotient projections $G \to G / N$.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.DoubleCoset.quotientBotLeftEquiv`,
  `PaperLib.DoubleCoset.quotientBotRightEquivRightRel`,
  `PaperLib.DoubleCoset.quotientBotRightEquiv`: boundary equivalences for trivial left or right
  subgroups.
- `PaperLib.DoubleCoset.instUniqueQuotientTopLeft`,
  `PaperLib.DoubleCoset.instUniqueQuotientTopRight`: `Unique` instances when either flanking
  subgroup is `⊤` (scoped in `PaperLib.DoubleCoset`).
- `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalLeft`,
  `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalRight`: equivalences collapsing
  $H \backslash G / K$ to $G / (H \sqcup K)$ when $H$ or $K$ is normal.
- `PaperLib.DoubleCoset.quotientConjLeft`, `PaperLib.DoubleCoset.quotientConj`: left-conjugation
  and simultaneous two-sided conjugation equivalences on double-coset quotients.
- `PaperLib.DoubleCoset.quotientMap`: functorial map on double-coset quotients along a group
  homomorphism.
- `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupLeft`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupRight`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjective`,
  `PaperLib.DoubleCoset.quotientEquivQuotientGroup`: bijective descent equivalences along
  surjective group homomorphisms and quotient groups.

## Main results

- `PaperLib.DoubleCoset.quotientBotLeftEquiv_def`, `PaperLib.DoubleCoset.quotientBotLeftEquiv_mk`,
  `PaperLib.DoubleCoset.quotientBotLeftEquiv_symm_mk`,
  `PaperLib.DoubleCoset.quotientBotRightEquivRightRel_def`,
  `PaperLib.DoubleCoset.quotientBotRightEquivRightRel_mk`,
  `PaperLib.DoubleCoset.quotientBotRightEquivRightRel_symm_mk`,
  `PaperLib.DoubleCoset.quotientBotRightEquiv_def`, `PaperLib.DoubleCoset.quotientBotRightEquiv_mk`,
  `PaperLib.DoubleCoset.quotientBotRightEquiv_symm_mk`: structural and evaluation laws for the
  boundary equivalences.
- `PaperLib.DoubleCoset.doubleCoset_eq_leftCoset_sup_of_normal_left`,
  `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalLeft_def`,
  `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalLeft_mk`,
  `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalLeft_symm_mk`,
  `PaperLib.DoubleCoset.doubleCoset_eq_rightCoset_sup_of_normal_right`,
  `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalRight_def`,
  `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalRight_mk`,
  `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalRight_symm_mk`: normal-subgroup collapse
  identities and evaluation laws.
- `PaperLib.DoubleCoset.quotientConjLeft_def`, `PaperLib.DoubleCoset.quotientConjLeft_apply_mk`,
  `PaperLib.DoubleCoset.quotientConjLeft_symm_apply_mk`, `PaperLib.DoubleCoset.quotientConj_def`,
  `PaperLib.DoubleCoset.quotientConj_apply_mk`, `PaperLib.DoubleCoset.quotientConj_symm_apply_mk`:
  unfolding and representative laws for conjugation equivalences.
- `PaperLib.DoubleCoset.quotientMap_def`, `PaperLib.DoubleCoset.quotientMap_mk`,
  `PaperLib.DoubleCoset.quotientMap_id`, `PaperLib.DoubleCoset.quotientMap_comp`,
  `PaperLib.DoubleCoset.quotientMap_surjective`: evaluation, functoriality, and surjectivity of
  `PaperLib.DoubleCoset.quotientMap`.
- `PaperLib.DoubleCoset.apply_mem_doubleCoset_map_iff_left`,
  `PaperLib.DoubleCoset.apply_mem_doubleCoset_map_iff_right`,
  `PaperLib.DoubleCoset.quotientMap_injective_iff`: kernel-absorption characterizations and
  injectivity criterion for `PaperLib.DoubleCoset.quotientMap`.
- `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupLeft_def`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupLeft_apply_mk`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupLeft_symm_apply_mk`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupRight_def`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupRight_apply_mk`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupRight_symm_apply_mk`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjective_def`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjective_apply_mk`,
  `PaperLib.DoubleCoset.quotientEquivMapOfSurjective_symm_apply_mk`,
  `PaperLib.DoubleCoset.quotientEquivQuotientGroup_def`,
  `PaperLib.DoubleCoset.quotientEquivQuotientGroup_apply_mk`,
  `PaperLib.DoubleCoset.quotientEquivQuotientGroup_symm_apply_mk`: forward and inverse evaluation
  laws for surjective descent equivalences.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* J. J. Rotman, *An Introduction to the Theory of Groups* (1995), Springer New York, NY,
  doi:10.1007/978-1-4612-4176-8, ISBN 978-1-4612-8686-8.
* D. J. S. Robinson, *A Course in the Theory of Groups* (1996), Springer New York, NY,
  doi:10.1007/978-1-4419-8594-1, ISBN 978-1-4612-6443-9.

## Tags

double coset, quotient map, normal subgroup, conjugation, surjective descent
-/

public section

open DoubleCoset (Quotient bot_rel_eq_leftRel doubleCoset eq mem_doubleCoset mk
  rel_bot_eq_right_group_rel rel_iff)
open MulOpposite
open scoped Pointwise

namespace PaperLib.DoubleCoset

section Boundary

variable {G : Type*} [Group G]

/-- Constructive equivalence identifying the double-coset quotient `⊥ \ G / K` with the left-coset
space `G ⧸ K`, sending `mk ⊥ K g` to `(g : G ⧸ K)`. -/
def quotientBotLeftEquiv (K : Subgroup G) : Quotient (⊥ : Subgroup G) (K : Set G) ≃ G ⧸ K :=
  _root_.Quotient.congrRight fun a b ↦ iff_of_eq (congr_fun₂ (bot_rel_eq_leftRel K) a b)

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientBotLeftEquiv` via `Quotient.congrRight`
and `DoubleCoset.bot_rel_eq_leftRel`. -/
theorem quotientBotLeftEquiv_def (K : Subgroup G) :
    quotientBotLeftEquiv K =
      _root_.Quotient.congrRight fun a b ↦ iff_of_eq (congr_fun₂ (bot_rel_eq_leftRel K) a b) :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientBotLeftEquiv` sends the double coset `mk ⊥ K g` to
`(g : G ⧸ K)`. -/
@[simp, grind =]
theorem quotientBotLeftEquiv_mk (K : Subgroup G) (g : G) :
    @DFunLike.coe (Quotient {1} (K : Set G) ≃ G ⧸ K) (Quotient {1} (K : Set G))
      (fun _ ↦ G ⧸ K) EquivLike.toFunLike
      (quotientBotLeftEquiv K) (mk ⊥ K g) = (g : G ⧸ K) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientBotLeftEquiv` sends `(g : G ⧸ K)` to
`mk ⊥ K g`. -/
@[simp, grind =]
theorem quotientBotLeftEquiv_symm_mk (K : Subgroup G) (g : G) :
    @DFunLike.coe (G ⧸ K ≃ Quotient {1} (K : Set G)) (G ⧸ K)
      (fun _ ↦ Quotient {1} (K : Set G)) EquivLike.toFunLike
      (@Equiv.symm (Quotient {1} (K : Set G)) (G ⧸ K) (quotientBotLeftEquiv K))
      (g : G ⧸ K) = mk ⊥ K g :=
  (rfl)

/-- Constructive equivalence identifying the double-coset quotient `H \ G / ⊥` with the right-coset
quotient `_root_.Quotient (QuotientGroup.rightRel H)`, sending `mk H ⊥ g` to `Quotient.mk'' g`. -/
def quotientBotRightEquivRightRel (H : Subgroup G) :
    Quotient (H : Set G) (⊥ : Subgroup G) ≃ _root_.Quotient (QuotientGroup.rightRel H) :=
  _root_.Quotient.congrRight fun a b ↦ iff_of_eq (congr_fun₂ (rel_bot_eq_right_group_rel H) a b)

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientBotRightEquivRightRel` via
`Quotient.congrRight` and `DoubleCoset.rel_bot_eq_right_group_rel`. -/
theorem quotientBotRightEquivRightRel_def (H : Subgroup G) :
    quotientBotRightEquivRightRel H =
      _root_.Quotient.congrRight fun a b ↦
        iff_of_eq (congr_fun₂ (rel_bot_eq_right_group_rel H) a b) :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientBotRightEquivRightRel` sends `mk H ⊥ g` to `Quotient.mk'' g`. -/
@[simp, grind =]
theorem quotientBotRightEquivRightRel_mk (H : Subgroup G) (g : G) :
    @DFunLike.coe (Quotient (H : Set G) {1} ≃ _root_.Quotient (QuotientGroup.rightRel H))
      (Quotient (H : Set G) {1}) (fun _ ↦ _root_.Quotient (QuotientGroup.rightRel H))
      EquivLike.toFunLike (quotientBotRightEquivRightRel H) (mk H ⊥ g) = _root_.Quotient.mk'' g :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientBotRightEquivRightRel` sends `Quotient.mk'' g` to
`mk H ⊥ g`. -/
@[simp, grind =]
theorem quotientBotRightEquivRightRel_symm_mk (H : Subgroup G) (g : G) :
    @DFunLike.coe (_root_.Quotient (QuotientGroup.rightRel H) ≃ Quotient (H : Set G) {1})
      (_root_.Quotient (QuotientGroup.rightRel H)) (fun _ ↦ Quotient (H : Set G) {1})
      EquivLike.toFunLike
      (@Equiv.symm (Quotient (H : Set G) {1}) (_root_.Quotient (QuotientGroup.rightRel H))
        (quotientBotRightEquivRightRel H))
      (_root_.Quotient.mk'' g) = mk H ⊥ g :=
  (rfl)

/-- Constructive equivalence identifying the double-coset quotient `H \ G / ⊥` with the left-coset
space `G ⧸ H` via group inversion, sending `mk H ⊥ g` to `((g⁻¹ : G) : G ⧸ H)` and inversely
`((g : G) : G ⧸ H)` to `mk H ⊥ g⁻¹`. -/
def quotientBotRightEquiv (H : Subgroup G) : Quotient (H : Set G) (⊥ : Subgroup G) ≃ G ⧸ H :=
  _root_.Quotient.congr (Equiv.inv G) fun a b ↦ by
    rw [rel_iff, QuotientGroup.leftRel_apply]
    exact ⟨fun ⟨h, hh, k, hk, hab⟩ ↦ by
        rcases Subgroup.mem_bot.mp hk with rfl
        subst hab
        simpa [mul_assoc] using H.inv_mem hh,
      fun hab ↦ ⟨(a⁻¹⁻¹ * b⁻¹)⁻¹, H.inv_mem hab, 1, Subgroup.one_mem ⊥, by group⟩⟩

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientBotRightEquiv` via
`Quotient.congr (Equiv.inv G)`. -/
theorem quotientBotRightEquiv_def (H : Subgroup G) :
    quotientBotRightEquiv H =
      _root_.Quotient.congr (Equiv.inv G) fun a b ↦ by
        rw [rel_iff, QuotientGroup.leftRel_apply]
        exact ⟨fun ⟨h, hh, k, hk, hab⟩ ↦ by
            rcases Subgroup.mem_bot.mp hk with rfl
            subst hab
            simpa [mul_assoc] using H.inv_mem hh,
          fun hab ↦ ⟨(a⁻¹⁻¹ * b⁻¹)⁻¹, H.inv_mem hab, 1, Subgroup.one_mem ⊥, by group⟩⟩ :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientBotRightEquiv` sends `mk H ⊥ g` to `((g⁻¹ : G) : G ⧸ H)`. -/
@[simp, grind =]
theorem quotientBotRightEquiv_mk (H : Subgroup G) (g : G) :
    @DFunLike.coe (Quotient (H : Set G) {1} ≃ G ⧸ H) (Quotient (H : Set G) {1})
      (fun _ ↦ G ⧸ H) EquivLike.toFunLike
      (quotientBotRightEquiv H) (mk H ⊥ g) = ((g⁻¹ : G) : G ⧸ H) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientBotRightEquiv` sends `((g : G) : G ⧸ H)` to
`mk H ⊥ g⁻¹`. -/
@[simp, grind =]
theorem quotientBotRightEquiv_symm_mk (H : Subgroup G) (g : G) :
    @DFunLike.coe (G ⧸ H ≃ Quotient (H : Set G) {1}) (G ⧸ H)
      (fun _ ↦ Quotient (H : Set G) {1}) EquivLike.toFunLike
      (@Equiv.symm (Quotient (H : Set G) {1}) (G ⧸ H) (quotientBotRightEquiv H))
      ((g : G) : G ⧸ H) = mk H ⊥ g⁻¹ :=
  (rfl)

/-- When the left subgroup is `⊤`, the double-coset quotient `⊤ \ G / K` has `mk ⊤ K 1` as its
unique element (scoped in `PaperLib.DoubleCoset`). -/
scoped instance instUniqueQuotientTopLeft (K : Subgroup G) :
    Unique (Quotient (⊤ : Subgroup G) (K : Set G)) where
  default := mk ⊤ K 1
  uniq q := q.inductionOn' fun g ↦ eq.mpr ⟨g⁻¹, Subgroup.mem_top _, 1, K.one_mem, by simp⟩

/-- When the right subgroup is `⊤`, the double-coset quotient `H \ G / ⊤` has `mk H ⊤ 1` as its
unique element (scoped in `PaperLib.DoubleCoset`). -/
scoped instance instUniqueQuotientTopRight (H : Subgroup G) :
    Unique (Quotient (H : Set G) (⊤ : Subgroup G)) where
  default := mk H ⊤ 1
  uniq q := q.inductionOn' fun g ↦ eq.mpr ⟨1, H.one_mem, g⁻¹, Subgroup.mem_top _, by simp⟩

end Boundary

section NormalCollapse

variable {G : Type*} [Group G]

/-- When `H` is a normal subgroup of `G`, the double coset `H a K` coincides with the single left
coset `a • (H ⊔ K)`. -/
theorem doubleCoset_eq_leftCoset_sup_of_normal_left (H K : Subgroup G) [hH : H.Normal] (a : G) :
    doubleCoset a (H : Set G) K = a • ((H ⊔ K : Subgroup G) : Set G) := by
  ext x
  rw [mem_doubleCoset, mem_leftCoset_iff, Subgroup.normal_mul, Set.mem_mul]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨a⁻¹ * h * a, hH.conj_mem' h hh a, k, hk, ?_⟩
    group
  · rintro ⟨h, hh, k, hk, hx⟩
    refine ⟨a * h * a⁻¹, hH.conj_mem h hh a, k, hk, ?_⟩
    rw [eq_mul_of_inv_mul_eq hx.symm]
    group

/-- Constructive equivalence identifying `H \ G / K` with `G ⧸ (H ⊔ K)` when `H` is normal, sending
`mk H K a` to `(a : G ⧸ (H ⊔ K))`. -/
def quotientEquivQuotientSupOfNormalLeft (H K : Subgroup G) [H.Normal] :
    Quotient (H : Set G) K ≃ G ⧸ (H ⊔ K) :=
  _root_.Quotient.congrRight fun a b ↦ by
    rw [Setoid.ker_def, doubleCoset_eq_leftCoset_sup_of_normal_left,
      doubleCoset_eq_leftCoset_sup_of_normal_left, leftCoset_eq_iff,
      QuotientGroup.leftRel_apply]

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalLeft` via
`Quotient.congrRight` and
`PaperLib.DoubleCoset.doubleCoset_eq_leftCoset_sup_of_normal_left`. -/
theorem quotientEquivQuotientSupOfNormalLeft_def (H K : Subgroup G) [H.Normal] :
    quotientEquivQuotientSupOfNormalLeft H K =
      _root_.Quotient.congrRight fun a b ↦ by
        rw [Setoid.ker_def, doubleCoset_eq_leftCoset_sup_of_normal_left,
          doubleCoset_eq_leftCoset_sup_of_normal_left, leftCoset_eq_iff,
          QuotientGroup.leftRel_apply] :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalLeft` sends `mk H K a` to
`(a : G ⧸ (H ⊔ K))`. -/
@[simp, grind =]
theorem quotientEquivQuotientSupOfNormalLeft_mk (H K : Subgroup G) [H.Normal] (a : G) :
    quotientEquivQuotientSupOfNormalLeft H K (mk H K a) = (a : G ⧸ (H ⊔ K)) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalLeft` sends
`(a : G ⧸ (H ⊔ K))` to `mk H K a`. -/
@[simp, grind =]
theorem quotientEquivQuotientSupOfNormalLeft_symm_mk (H K : Subgroup G) [H.Normal] (a : G) :
    (quotientEquivQuotientSupOfNormalLeft H K).symm (a : G ⧸ (H ⊔ K)) = mk H K a :=
  (rfl)

/-- When `K` is a normal subgroup of `G`, the double coset `H a K` coincides with the single right
coset `MulOpposite.op a • (H ⊔ K)`. -/
theorem doubleCoset_eq_rightCoset_sup_of_normal_right (H K : Subgroup G) [hK : K.Normal] (a : G) :
    doubleCoset a (H : Set G) K = MulOpposite.op a • ((H ⊔ K : Subgroup G) : Set G) := by
  ext x
  rw [mem_doubleCoset, mem_rightCoset_iff, Subgroup.mul_normal, Set.mem_mul]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨h, hh, a * k * a⁻¹, hK.conj_mem k hk a, ?_⟩
    group
  · rintro ⟨h, hh, k, hk, hx⟩
    refine ⟨h, hh, a⁻¹ * k * a, hK.conj_mem' k hk a, ?_⟩
    rw [eq_mul_of_mul_inv_eq hx.symm]
    group

/-- Constructive equivalence identifying `H \ G / K` with `G ⧸ (H ⊔ K)` when `K` is normal, sending
`mk H K a` to `((a⁻¹ : G) : G ⧸ (H ⊔ K))` and inversely `((a : G) : G ⧸ (H ⊔ K))` to
`mk H K a⁻¹`. -/
def quotientEquivQuotientSupOfNormalRight (H K : Subgroup G) [K.Normal] :
    Quotient (H : Set G) K ≃ G ⧸ (H ⊔ K) :=
  _root_.Quotient.congr (Equiv.inv G) fun a b ↦ by
    rw [Setoid.ker_def, doubleCoset_eq_rightCoset_sup_of_normal_right,
      doubleCoset_eq_rightCoset_sup_of_normal_right, rightCoset_eq_iff,
      QuotientGroup.leftRel_apply]
    exact ⟨fun h ↦ by simpa [mul_inv_rev] using (H ⊔ K).inv_mem h,
      fun h ↦ by simpa [mul_inv_rev] using (H ⊔ K).inv_mem h⟩

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalRight` via
`Quotient.congr (Equiv.inv G)` and
`PaperLib.DoubleCoset.doubleCoset_eq_rightCoset_sup_of_normal_right`. -/
theorem quotientEquivQuotientSupOfNormalRight_def (H K : Subgroup G) [K.Normal] :
    quotientEquivQuotientSupOfNormalRight H K =
      _root_.Quotient.congr (Equiv.inv G) fun a b ↦ by
        rw [Setoid.ker_def, doubleCoset_eq_rightCoset_sup_of_normal_right,
          doubleCoset_eq_rightCoset_sup_of_normal_right, rightCoset_eq_iff,
          QuotientGroup.leftRel_apply]
        exact ⟨fun h ↦ by simpa [mul_inv_rev] using (H ⊔ K).inv_mem h,
          fun h ↦ by simpa [mul_inv_rev] using (H ⊔ K).inv_mem h⟩ :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalRight` sends `mk H K a` to
`((a⁻¹ : G) : G ⧸ (H ⊔ K))`. -/
@[simp, grind =]
theorem quotientEquivQuotientSupOfNormalRight_mk (H K : Subgroup G) [K.Normal] (a : G) :
    quotientEquivQuotientSupOfNormalRight H K (mk H K a) = ((a⁻¹ : G) : G ⧸ (H ⊔ K)) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientEquivQuotientSupOfNormalRight` sends
`((a : G) : G ⧸ (H ⊔ K))` to `mk H K a⁻¹`. -/
@[simp, grind =]
theorem quotientEquivQuotientSupOfNormalRight_symm_mk (H K : Subgroup G) [K.Normal] (a : G) :
    (quotientEquivQuotientSupOfNormalRight H K).symm ((a : G) : G ⧸ (H ⊔ K)) = mk H K a⁻¹ :=
  (rfl)

end NormalCollapse

section Conjugation

variable {G : Type*} [Group G]

/-- Left translation by `g` identifies the double-coset quotient `H \ G / K` with the double-coset
quotient `(g H g⁻¹) \ G / K`, complementing `DoubleCoset.quotientConjRight`. -/
def quotientConjLeft (H K : Subgroup G) (g : G) :
    Quotient (H : Set G) K ≃
      Quotient (↑(H.map (MulAut.conj g : G →* G)) : Set G) K :=
  _root_.Quotient.congr (Equiv.mulLeft g) fun x y ↦ by
    rw [rel_iff, rel_iff]
    exact ⟨fun ⟨a, ha, b, hb, hxy⟩ ↦ by
        subst hxy
        refine ⟨MulAut.conj g a, Subgroup.mem_map_of_mem _ ha, b, hb, ?_⟩
        simp only [Equiv.coe_mulLeft, MulAut.conj_apply]
        group,
      fun ⟨a, ha, b, hb, hxy⟩ ↦ by
        obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp ha
        refine ⟨c, hc, b, hb, ?_⟩
        simp only [Equiv.coe_mulLeft, MonoidHom.coe_ofClass, MulAut.conj_apply] at hxy
        rw [← mul_right_inj g, hxy]
        group⟩

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientConjLeft` via
`Quotient.congr (Equiv.mulLeft g)`. -/
theorem quotientConjLeft_def (H K : Subgroup G) (g : G) :
    quotientConjLeft H K g =
      _root_.Quotient.congr (Equiv.mulLeft g) fun x y ↦ by
        rw [rel_iff, rel_iff]
        exact ⟨fun ⟨a, ha, b, hb, hxy⟩ ↦ by
            subst hxy
            refine ⟨MulAut.conj g a, Subgroup.mem_map_of_mem _ ha, b, hb, ?_⟩
            simp only [Equiv.coe_mulLeft, MulAut.conj_apply]
            group,
          fun ⟨a, ha, b, hb, hxy⟩ ↦ by
            obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp ha
            refine ⟨c, hc, b, hb, ?_⟩
            simp only [Equiv.coe_mulLeft, MonoidHom.coe_ofClass, MulAut.conj_apply] at hxy
            rw [← mul_right_inj g, hxy]
            group⟩ :=
  (rfl)

/-- Left translation `PaperLib.DoubleCoset.quotientConjLeft` sends `mk H K x` to the class of
`g * x`.

Left untagged (matching `DoubleCoset.quotientConjRight_apply_mk`) because `simp` rewrites the
coerced mapped subgroup in the dependent quotient type to a set image. -/
theorem quotientConjLeft_apply_mk (H K : Subgroup G) (g x : G) :
    quotientConjLeft H K g (mk H K x) =
      mk (H.map (MulAut.conj g : G →* G)) K (g * x) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientConjLeft` sends the class of `y` to
`mk H K (g⁻¹ * y)`. -/
theorem quotientConjLeft_symm_apply_mk (H K : Subgroup G) (g y : G) :
    (quotientConjLeft H K g).symm (mk (H.map (MulAut.conj g : G →* G)) K y) =
      mk H K (g⁻¹ * y) :=
  (rfl)

/-- Simultaneous conjugation by `g` identifies `H \ G / K` with `(g H g⁻¹) \ G / (g K g⁻¹)`. -/
def quotientConj (H K : Subgroup G) (g : G) :
    Quotient (H : Set G) K ≃
      Quotient (↑(H.map (MulAut.conj g : G →* G)) : Set G)
        (↑(K.map (MulAut.conj g : G →* G)) : Set G) :=
  _root_.Quotient.congr (MulAut.conj g).toEquiv fun x y ↦ by
    rw [rel_iff, rel_iff]
    exact ⟨fun ⟨a, ha, b, hb, hxy⟩ ↦ by
        subst hxy
        exact ⟨MulAut.conj g a, Subgroup.mem_map_of_mem _ ha,
          MulAut.conj g b, Subgroup.mem_map_of_mem _ hb, by simp⟩,
      fun ⟨a, ha, b, hb, hxy⟩ ↦ by
        obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp ha
        obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hb
        exact ⟨c, hc, d, hd, (MulAut.conj g).injective (by simpa using hxy)⟩⟩

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientConj` via
`Quotient.congr (MulAut.conj g).toEquiv`. -/
theorem quotientConj_def (H K : Subgroup G) (g : G) :
    quotientConj H K g =
      _root_.Quotient.congr (MulAut.conj g).toEquiv fun x y ↦ by
        rw [rel_iff, rel_iff]
        exact ⟨fun ⟨a, ha, b, hb, hxy⟩ ↦ by
            subst hxy
            exact ⟨MulAut.conj g a, Subgroup.mem_map_of_mem _ ha,
              MulAut.conj g b, Subgroup.mem_map_of_mem _ hb, by simp⟩,
          fun ⟨a, ha, b, hb, hxy⟩ ↦ by
            obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp ha
            obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hb
            exact ⟨c, hc, d, hd, (MulAut.conj g).injective (by simpa using hxy)⟩⟩ :=
  (rfl)

/-- Simultaneous conjugation `PaperLib.DoubleCoset.quotientConj` sends `mk H K x` to the class of
`MulAut.conj g x`. -/
theorem quotientConj_apply_mk (H K : Subgroup G) (g x : G) :
    quotientConj H K g (mk H K x) =
      mk (H.map (MulAut.conj g : G →* G)) (K.map (MulAut.conj g : G →* G))
        (MulAut.conj g x) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientConj` sends the class of `y` to
`mk H K ((MulAut.conj g).symm y)`. -/
theorem quotientConj_symm_apply_mk (H K : Subgroup G) (g y : G) :
    (quotientConj H K g).symm
        (mk (H.map (MulAut.conj g : G →* G)) (K.map (MulAut.conj g : G →* G)) y) =
      mk H K ((MulAut.conj g).symm y) :=
  (rfl)

end Conjugation

section FunctorialMap

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- The natural map `H \ G / K → H' \ G' / K'` between double-coset quotients induced by a group
homomorphism `f : G →* G'` satisfying `H ≤ H'.comap f` and `K ≤ K'.comap f`. -/
def quotientMap (f : G →* G') {H K : Subgroup G} {H' K' : Subgroup G'}
    (hH : H ≤ H'.comap f) (hK : K ≤ K'.comap f) :
    Quotient (H : Set G) K → Quotient (H' : Set G') K' :=
  _root_.Quotient.map' f fun a b hab ↦ by
    rw [rel_iff] at hab ⊢
    obtain ⟨h, hh, k, hk, rfl⟩ := hab
    exact ⟨f h, hH hh, f k, hK hk, by simp⟩

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientMap` via `Quotient.map'`. -/
theorem quotientMap_def (f : G →* G') {H K : Subgroup G} {H' K' : Subgroup G'}
    (hH : H ≤ H'.comap f) (hK : K ≤ K'.comap f) :
    quotientMap f hH hK =
      _root_.Quotient.map' f fun a b hab ↦ by
        rw [rel_iff] at hab ⊢
        obtain ⟨h, hh, k, hk, rfl⟩ := hab
        exact ⟨f h, hH hh, f k, hK hk, by simp⟩ :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientMap` sends the double coset `mk H K g` to `mk H' K' (f g)`. -/
@[simp, grind =]
theorem quotientMap_mk (f : G →* G') {H K : Subgroup G} {H' K' : Subgroup G'}
    (hH : H ≤ H'.comap f) (hK : K ≤ K'.comap f) (g : G) :
    quotientMap f hH hK (mk H K g) = mk H' K' (f g) :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientMap` applied to `MonoidHom.id G` is the identity map. -/
@[simp]
theorem quotientMap_id {H K : Subgroup G}
    (hH : H ≤ H.comap (MonoidHom.id G)) (hK : K ≤ K.comap (MonoidHom.id G)) :
    quotientMap (MonoidHom.id G) hH hK = id :=
  funext fun q ↦ q.inductionOn' fun _ ↦ (rfl)

/-- Composition of group homomorphisms commutes with `PaperLib.DoubleCoset.quotientMap`. -/
theorem quotientMap_comp (g : G' →* G'') (f : G →* G')
    {H K : Subgroup G} {H' K' : Subgroup G'} {H'' K'' : Subgroup G''}
    (hH : H ≤ H'.comap f) (hK : K ≤ K'.comap f)
    (hH' : H' ≤ H''.comap g) (hK' : K' ≤ K''.comap g) :
    quotientMap (g.comp f)
        (hH.trans ((Subgroup.comap_mono hH').trans_eq (Subgroup.comap_comap H'' g f).symm))
        (hK.trans ((Subgroup.comap_mono hK').trans_eq (Subgroup.comap_comap K'' g f).symm)) =
      quotientMap g hH' hK' ∘ quotientMap f hH hK :=
  funext fun q ↦ q.inductionOn' fun _ ↦ (rfl)

/-- If `f : G →* G'` is surjective, then the induced map `PaperLib.DoubleCoset.quotientMap f hH hK`
on double-coset quotients is surjective. -/
theorem quotientMap_surjective {f : G →* G'} (hf : Function.Surjective f)
    {H K : Subgroup G} {H' K' : Subgroup G'}
    (hH : H ≤ H'.comap f) (hK : K ≤ K'.comap f) :
    Function.Surjective (quotientMap f hH hK) :=
  fun q ↦ q.inductionOn' fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨mk H K x, quotientMap_mk f hH hK x⟩

end FunctorialMap

section SurjectiveDescent

variable {G G' : Type*} [Group G] [Group G']

/-- For any group homomorphism `f : G →* G'`, an image element `f x` lies in the mapped double coset
`f(H) (f a) f(K)` if and only if `x` lies in the `(H ⊔ f.ker)`-`K` double coset of `a`. -/
theorem apply_mem_doubleCoset_map_iff_left (f : G →* G') (H K : Subgroup G) (a x : G) :
    f x ∈ doubleCoset (f a) (↑(H.map f) : Set G') (K.map f) ↔
      x ∈ doubleCoset a (↑(H ⊔ f.ker) : Set G) K := by
  rw [mem_doubleCoset, mem_doubleCoset]
  constructor
  · rintro ⟨h', hh', k', hk', hfx⟩
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hh'
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hk'
    have hker : x * (h * a * k)⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, hfx, mul_inv_cancel]
    have hmem : h * (h⁻¹ * (x * (h * a * k)⁻¹) * h) ∈ H ⊔ f.ker := by
      refine (H ⊔ f.ker).mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right ?_)
      exact Subgroup.Normal.conj_mem' inferInstance _ hker h
    refine ⟨h * (h⁻¹ * (x * (h * a * k)⁻¹) * h), hmem, k, hk, ?_⟩
    group
  · rintro ⟨u, hu, k, hk, rfl⟩
    rw [SetLike.mem_coe, ← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hu
    obtain ⟨h, hh, z, hz, rfl⟩ := hu
    refine ⟨f h, Subgroup.mem_map_of_mem f hh, f k, Subgroup.mem_map_of_mem f hk, ?_⟩
    simp [MonoidHom.mem_ker.mp hz]

/-- For any group homomorphism `f : G →* G'`, an image element `f x` lies in the mapped double coset
`f(H) (f a) f(K)` if and only if `x` lies in the `H`-`(K ⊔ f.ker)` double coset of `a`. -/
theorem apply_mem_doubleCoset_map_iff_right (f : G →* G') (H K : Subgroup G) (a x : G) :
    f x ∈ doubleCoset (f a) (↑(H.map f) : Set G') (K.map f) ↔
      x ∈ doubleCoset a (H : Set G) (↑(K ⊔ f.ker)) := by
  rw [mem_doubleCoset, mem_doubleCoset]
  constructor
  · rintro ⟨h', hh', k', hk', hfx⟩
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hh'
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hk'
    have hker : (h * a * k)⁻¹ * x ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, hfx, inv_mul_cancel]
    have hmem : k * ((h * a * k)⁻¹ * x) ∈ K ⊔ f.ker :=
      (K ⊔ f.ker).mul_mem (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right hker)
    refine ⟨h, hh, k * ((h * a * k)⁻¹ * x), hmem, ?_⟩
    group
  · rintro ⟨h, hh, v, hv, rfl⟩
    rw [SetLike.mem_coe, ← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hv
    obtain ⟨k, hk, z, hz, rfl⟩ := hv
    refine ⟨f h, Subgroup.mem_map_of_mem f hh, f k, Subgroup.mem_map_of_mem f hk, ?_⟩
    simp [MonoidHom.mem_ker.mp hz]

/-- The canonical map `H \ G / K → f(H) \ G' / f(K)` induced by `f : G →* G'` is injective if and
only if enlarging `H` to `H ⊔ f.ker` leaves every double coset `H a K` unchanged. -/
theorem quotientMap_injective_iff (f : G →* G') (H K : Subgroup G) :
    Function.Injective (quotientMap f (Subgroup.le_comap_map f H) (Subgroup.le_comap_map f K)) ↔
      ∀ a : G, doubleCoset a (↑(H ⊔ f.ker) : Set G) K = doubleCoset a (H : Set G) K := by
  constructor
  · intro hinj a
    refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ by
      obtain ⟨h, hh, k, hk, rfl⟩ := mem_doubleCoset.mp hx
      exact mem_doubleCoset.mpr ⟨h, Subgroup.mem_sup_left hh, k, hk, rfl⟩
    have hfx : f x ∈ doubleCoset (f a) (↑(H.map f) : Set G') (K.map f) :=
      (apply_mem_doubleCoset_map_iff_left f H K a x).mpr hx
    have hmk : mk (H.map f) (K.map f) (f x) = mk (H.map f) (K.map f) (f a) :=
      (TauCeti.doubleCosetMk_eq_mk_iff_mem (H.map f) (K.map f) (f a) (f x)).mpr hfx
    have hmk' : mk H K x = mk H K a := hinj hmk
    exact (TauCeti.doubleCosetMk_eq_mk_iff_mem H K a x).mp hmk'
  · intro hcollapse q₁ q₂
    refine q₁.inductionOn' fun x ↦ q₂.inductionOn' fun a hfa ↦ ?_
    have hfx : f x ∈ doubleCoset (f a) (↑(H.map f) : Set G') (K.map f) :=
      (TauCeti.doubleCosetMk_eq_mk_iff_mem (H.map f) (K.map f) (f a) (f x)).mp hfa
    have hx : x ∈ doubleCoset a (H : Set G) K := by
      rw [← hcollapse a]
      exact (apply_mem_doubleCoset_map_iff_left f H K a x).mp hfx
    exact (TauCeti.doubleCosetMk_eq_mk_iff_mem H K a x).mpr hx

/-- A surjective homomorphism `f : G →* G'` induces a bijection between `(H ⊔ f.ker) \ G / K` and
`f(H) \ G' / f(K)`. -/
noncomputable def quotientEquivMapOfSurjectiveSupLeft {f : G →* G'} (hf : Function.Surjective f)
    (H K : Subgroup G) :
    Quotient (↑(H ⊔ f.ker) : Set G) K ≃ Quotient (↑(H.map f) : Set G') (K.map f) :=
  Equiv.ofBijective
    (quotientMap f ((Subgroup.comap_map_eq f H).ge) (Subgroup.le_comap_map f K))
    ⟨fun q₁ q₂ ↦ q₁.inductionOn' fun x ↦ q₂.inductionOn' fun a hfa ↦ by
        have hfx : f x ∈ doubleCoset (f a) (↑(H.map f) : Set G') (K.map f) :=
          (TauCeti.doubleCosetMk_eq_mk_iff_mem (H.map f) (K.map f) (f a) (f x)).mp hfa
        exact (TauCeti.doubleCosetMk_eq_mk_iff_mem (H ⊔ f.ker) K a x).mpr
          ((apply_mem_doubleCoset_map_iff_left f H K a x).mp hfx),
      quotientMap_surjective hf ((Subgroup.comap_map_eq f H).ge) (Subgroup.le_comap_map f K)⟩

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupLeft` via
`Equiv.ofBijective` applied to `PaperLib.DoubleCoset.quotientMap`. -/
theorem quotientEquivMapOfSurjectiveSupLeft_def {f : G →* G'} (hf : Function.Surjective f)
    (H K : Subgroup G) :
    (quotientEquivMapOfSurjectiveSupLeft hf H K :
        Quotient (↑(H ⊔ f.ker) : Set G) K → Quotient (↑(H.map f) : Set G') (K.map f)) =
      quotientMap f ((Subgroup.comap_map_eq f H).ge) (Subgroup.le_comap_map f K) :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupLeft` sends `mk (H ⊔ f.ker) K g` to
`mk (H.map f) (K.map f) (f g)`. -/
theorem quotientEquivMapOfSurjectiveSupLeft_apply_mk {f : G →* G'} (hf : Function.Surjective f)
    (H K : Subgroup G) (g : G) :
    quotientEquivMapOfSurjectiveSupLeft hf H K (mk (H ⊔ f.ker) K g) =
      mk (H.map f) (K.map f) (f g) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupLeft` sends
`mk (H.map f) (K.map f) (f g)` to `mk (H ⊔ f.ker) K g`. -/
theorem quotientEquivMapOfSurjectiveSupLeft_symm_apply_mk {f : G →* G'}
    (hf : Function.Surjective f) (H K : Subgroup G) (g : G) :
    (quotientEquivMapOfSurjectiveSupLeft hf H K).symm (mk (H.map f) (K.map f) (f g)) =
      mk (H ⊔ f.ker) K g :=
  (Equiv.symm_apply_eq _).mpr (quotientEquivMapOfSurjectiveSupLeft_apply_mk hf H K g).symm

/-- A surjective homomorphism `f : G →* G'` induces a bijection between `H \ G / (K ⊔ f.ker)` and
`f(H) \ G' / f(K)`. -/
noncomputable def quotientEquivMapOfSurjectiveSupRight {f : G →* G'} (hf : Function.Surjective f)
    (H K : Subgroup G) :
    Quotient (H : Set G) (↑(K ⊔ f.ker)) ≃ Quotient (↑(H.map f) : Set G') (K.map f) :=
  Equiv.ofBijective
    (quotientMap f (Subgroup.le_comap_map f H) ((Subgroup.comap_map_eq f K).ge))
    ⟨fun q₁ q₂ ↦ q₁.inductionOn' fun x ↦ q₂.inductionOn' fun a hfa ↦ by
        have hfx : f x ∈ doubleCoset (f a) (↑(H.map f) : Set G') (K.map f) :=
          (TauCeti.doubleCosetMk_eq_mk_iff_mem (H.map f) (K.map f) (f a) (f x)).mp hfa
        exact (TauCeti.doubleCosetMk_eq_mk_iff_mem H (K ⊔ f.ker) a x).mpr
          ((apply_mem_doubleCoset_map_iff_right f H K a x).mp hfx),
      quotientMap_surjective hf (Subgroup.le_comap_map f H) ((Subgroup.comap_map_eq f K).ge)⟩

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupRight` via
`Equiv.ofBijective` applied to `PaperLib.DoubleCoset.quotientMap`. -/
theorem quotientEquivMapOfSurjectiveSupRight_def {f : G →* G'} (hf : Function.Surjective f)
    (H K : Subgroup G) :
    (quotientEquivMapOfSurjectiveSupRight hf H K :
        Quotient (H : Set G) (↑(K ⊔ f.ker)) → Quotient (↑(H.map f) : Set G') (K.map f)) =
      quotientMap f (Subgroup.le_comap_map f H) ((Subgroup.comap_map_eq f K).ge) :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupRight` sends `mk H (K ⊔ f.ker) g` to
`mk (H.map f) (K.map f) (f g)`. -/
theorem quotientEquivMapOfSurjectiveSupRight_apply_mk {f : G →* G'} (hf : Function.Surjective f)
    (H K : Subgroup G) (g : G) :
    quotientEquivMapOfSurjectiveSupRight hf H K (mk H (K ⊔ f.ker) g) =
      mk (H.map f) (K.map f) (f g) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientEquivMapOfSurjectiveSupRight` sends
`mk (H.map f) (K.map f) (f g)` to `mk H (K ⊔ f.ker) g`. -/
theorem quotientEquivMapOfSurjectiveSupRight_symm_apply_mk {f : G →* G'}
    (hf : Function.Surjective f) (H K : Subgroup G) (g : G) :
    (quotientEquivMapOfSurjectiveSupRight hf H K).symm (mk (H.map f) (K.map f) (f g)) =
      mk H (K ⊔ f.ker) g :=
  (Equiv.symm_apply_eq _).mpr (quotientEquivMapOfSurjectiveSupRight_apply_mk hf H K g).symm

/-- When `f : G →* G'` is surjective and its kernel is contained in either `H` or `K`, the induced
map identifies `H \ G / K` with `f(H) \ G' / f(K)`. -/
noncomputable def quotientEquivMapOfSurjective {f : G →* G'} (hf : Function.Surjective f)
    {H K : Subgroup G} (hker : f.ker ≤ H ∨ f.ker ≤ K) :
    Quotient (H : Set G) K ≃ Quotient (↑(H.map f) : Set G') (K.map f) :=
  Equiv.ofBijective
    (quotientMap f (Subgroup.le_comap_map f H) (Subgroup.le_comap_map f K))
    ⟨fun q₁ q₂ ↦ q₁.inductionOn' fun x ↦ q₂.inductionOn' fun a hfa ↦ by
        have hfx : f x ∈ doubleCoset (f a) (↑(H.map f) : Set G') (K.map f) :=
          (TauCeti.doubleCosetMk_eq_mk_iff_mem (H.map f) (K.map f) (f a) (f x)).mp hfa
        rcases hker with hH | hK
        · have hx := (apply_mem_doubleCoset_map_iff_left f H K a x).mp hfx
          rw [sup_eq_left.mpr hH] at hx
          exact (TauCeti.doubleCosetMk_eq_mk_iff_mem H K a x).mpr hx
        · have hx := (apply_mem_doubleCoset_map_iff_right f H K a x).mp hfx
          rw [sup_eq_left.mpr hK] at hx
          exact (TauCeti.doubleCosetMk_eq_mk_iff_mem H K a x).mpr hx,
      quotientMap_surjective hf (Subgroup.le_comap_map f H) (Subgroup.le_comap_map f K)⟩

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientEquivMapOfSurjective` as
`Equiv.ofBijective` applied to `PaperLib.DoubleCoset.quotientMap`. -/
theorem quotientEquivMapOfSurjective_def {f : G →* G'} (hf : Function.Surjective f)
    {H K : Subgroup G} (hker : f.ker ≤ H ∨ f.ker ≤ K) :
    (quotientEquivMapOfSurjective hf hker :
        Quotient (H : Set G) K → Quotient (↑(H.map f) : Set G') (K.map f)) =
      quotientMap f (Subgroup.le_comap_map f H) (Subgroup.le_comap_map f K) :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientEquivMapOfSurjective` sends `mk H K g` to
`mk (H.map f) (K.map f) (f g)`. -/
theorem quotientEquivMapOfSurjective_apply_mk {f : G →* G'} (hf : Function.Surjective f)
    {H K : Subgroup G} (hker : f.ker ≤ H ∨ f.ker ≤ K) (g : G) :
    quotientEquivMapOfSurjective hf hker (mk H K g) = mk (H.map f) (K.map f) (f g) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientEquivMapOfSurjective` sends
`mk (H.map f) (K.map f) (f g)` to `mk H K g`. -/
theorem quotientEquivMapOfSurjective_symm_apply_mk {f : G →* G'} (hf : Function.Surjective f)
    {H K : Subgroup G} (hker : f.ker ≤ H ∨ f.ker ≤ K) (g : G) :
    (quotientEquivMapOfSurjective hf hker).symm (mk (H.map f) (K.map f) (f g)) = mk H K g :=
  (Equiv.symm_apply_eq _).mpr (quotientEquivMapOfSurjective_apply_mk hf hker g).symm

/-- For a normal subgroup `N` of `G` contained in either `H` or `K`, projecting modulo `N`
identifies `H \ G / K` with `(H / N) \ (G ⧸ N) / (K / N)`. -/
noncomputable def quotientEquivQuotientGroup {H K N : Subgroup G} [N.Normal]
    (hN : N ≤ H ∨ N ≤ K) :
    Quotient (H : Set G) K ≃
      Quotient (↑(H.map (QuotientGroup.mk' N)) : Set (G ⧸ N))
        (K.map (QuotientGroup.mk' N)) :=
  quotientEquivMapOfSurjective (QuotientGroup.mk'_surjective N)
    (by rwa [QuotientGroup.ker_mk'])

/-- Structural unfolding of `PaperLib.DoubleCoset.quotientEquivQuotientGroup` via
`PaperLib.DoubleCoset.quotientEquivMapOfSurjective` applied to `QuotientGroup.mk' N`. -/
theorem quotientEquivQuotientGroup_def {H K N : Subgroup G} [N.Normal]
    (hN : N ≤ H ∨ N ≤ K) :
    quotientEquivQuotientGroup hN =
      quotientEquivMapOfSurjective (QuotientGroup.mk'_surjective N)
        (by rwa [QuotientGroup.ker_mk']) :=
  (rfl)

/-- `PaperLib.DoubleCoset.quotientEquivQuotientGroup` sends `mk H K g` to the class of
`(g : G ⧸ N)`. -/
theorem quotientEquivQuotientGroup_apply_mk {H K N : Subgroup G} [N.Normal]
    (hN : N ≤ H ∨ N ≤ K) (g : G) :
    quotientEquivQuotientGroup hN (mk H K g) =
      mk (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) (g : G ⧸ N) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.quotientEquivQuotientGroup` sends
`mk (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) (QuotientGroup.mk' N g)` to
`mk H K g`. -/
theorem quotientEquivQuotientGroup_symm_apply_mk {H K N : Subgroup G} [N.Normal]
    (hN : N ≤ H ∨ N ≤ K) (g : G) :
    (quotientEquivQuotientGroup hN).symm
        (mk (H.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N))
          (QuotientGroup.mk' N g)) = mk H K g :=
  (Equiv.symm_apply_eq _).mpr (quotientEquivQuotientGroup_apply_mk hN g).symm

end SurjectiveDescent

section Witness

private def mulIntEvenSubgroup : Subgroup (Multiplicative ℤ) where
  carrier := {x | ∃ k : ℤ, Multiplicative.toAdd x = 2 * k}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    exact ⟨k₁ + k₂, by rw [toAdd_mul, hk₁, hk₂, mul_add]⟩
  inv_mem' := by
    rintro _ ⟨k, hk⟩
    exact ⟨-k, by rw [toAdd_inv, hk, mul_neg]⟩

-- On the nontrivial group `Multiplicative ℤ`, projecting modulo the proper nontrivial subgroup
-- corresponding to `2ℤ` yields a surjective group homomorphism onto a nontrivial quotient group
-- whose induced map on double-coset quotients is bijective when `H = K = f.ker` (where `H \ G / K`
-- has two distinct classes), yet fails to be injective when `H = K = ⊥`.
example :
    Nontrivial (Multiplicative ℤ) ∧
    (∃ (G' : Type) (instG' : Group G')
        (f : @MonoidHom (Multiplicative ℤ) G' inferInstance instG'.toMulOne)
        (H K : Subgroup (Multiplicative ℤ)),
      Nontrivial G' ∧ Function.Surjective f ∧ f.ker ≠ ⊥ ∧ f.ker ≤ H ∧
      Nontrivial (Quotient (H : Set (Multiplicative ℤ)) K) ∧
      Function.Bijective
        (quotientMap f (Subgroup.le_comap_map f H) (Subgroup.le_comap_map f K)) ∧
      ¬ Function.Injective
        (quotientMap f (Subgroup.le_comap_map f (⊥ : Subgroup (Multiplicative ℤ)))
          (Subgroup.le_comap_map f (⊥ : Subgroup (Multiplicative ℤ))))) := by
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
      have h01 : (0 : ℤ) = 1 := Multiplicative.ofAdd.injective h
      omega⟩, ?_⟩
  let N := mulIntEvenSubgroup
  let f := QuotientGroup.mk' N
  have hN_ker : f.ker = N := QuotientGroup.ker_mk' N
  have h2_mem : Multiplicative.ofAdd (2 : ℤ) ∈ N := ⟨1, rfl⟩
  have h1_not_mem : Multiplicative.ofAdd (1 : ℤ) ∉ N := by
    rintro ⟨k, hk⟩
    change (1 : ℤ) = 2 * k at hk
    omega
  refine ⟨Multiplicative ℤ ⧸ N, inferInstance, f, N, N, ?_, QuotientGroup.mk'_surjective N,
    ?_, hN_ker.le, ?_,
    (quotientEquivMapOfSurjective (QuotientGroup.mk'_surjective N) (Or.inl hN_ker.le)).bijective,
    ?_⟩
  · refine ⟨(1 : Multiplicative ℤ ⧸ N),
      ((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) : Multiplicative ℤ ⧸ N), ?_⟩
    intro h
    exact h1_not_mem ((QuotientGroup.eq_one_iff _).mp h.symm)
  · rw [hN_ker]
    intro hbot
    have hmem : Multiplicative.ofAdd (2 : ℤ) = 1 := Subgroup.mem_bot.mp (hbot ▸ h2_mem)
    have h20 : (2 : ℤ) = 0 := Multiplicative.ofAdd.injective hmem
    omega
  · refine ⟨mk N N 1, mk N N (Multiplicative.ofAdd (1 : ℤ)), ?_⟩
    intro h
    exact h1_not_mem ((TauCeti.doubleCosetMk_eq_mk_one_iff_mem N _).mp h.symm)
  · intro hinj
    have hmap :
        quotientMap f (Subgroup.le_comap_map f (⊥ : Subgroup (Multiplicative ℤ)))
          (Subgroup.le_comap_map f (⊥ : Subgroup (Multiplicative ℤ)))
          (mk ⊥ ⊥ (Multiplicative.ofAdd (2 : ℤ))) =
        quotientMap f (Subgroup.le_comap_map f (⊥ : Subgroup (Multiplicative ℤ)))
          (Subgroup.le_comap_map f (⊥ : Subgroup (Multiplicative ℤ)))
          (mk ⊥ ⊥ 1) := by
      rw [quotientMap_mk, quotientMap_mk, map_one]
      have hf2 : f (Multiplicative.ofAdd (2 : ℤ)) = 1 :=
        MonoidHom.mem_ker.mp (hN_ker.symm ▸ h2_mem)
      rw [hf2]
    have hmk := hinj hmap
    rw [eq] at hmk
    obtain ⟨h, hh, k, hk, heq⟩ := hmk
    rcases Subgroup.mem_bot.mp hh with rfl
    rcases Subgroup.mem_bot.mp hk with rfl
    simp only [one_mul, mul_one] at heq
    have h02 : (0 : ℤ) = 2 := Multiplicative.ofAdd.injective heq
    omega

end Witness

end PaperLib.DoubleCoset
