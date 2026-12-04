/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Group

/-!
# Element-Conjugate, Generator-Conjugate, and Globally Conjugate Group Homomorphisms

Foundational theory of global conjugacy (`PaperLib.MonoidHom.IsConjugate`), pointwise
element-conjugacy (`PaperLib.MonoidHom.IsElementConjugate`), generating-set conjugacy
(`PaperLib.MonoidHom.IsGeneratorConjugate`), and Larsen acceptability
(`PaperLib.Group.IsAcceptable`) for group homomorphisms $\varphi, \psi : G \to H$:

1. **Core conjugacy hierarchy and setoid structures**: definitions, unfolding characterizations,
   reflexivity, symmetry, transitivity, `Setoid` bundles on `G →* H`, implication chain
   $\text{conjugate} \implies \text{element-conjugate} \implies \text{generator-conjugate}$, and
   invariance of kernels (`PaperLib.MonoidHom.IsElementConjugate.ker_eq`) and element orders
   (`PaperLib.MonoidHom.IsElementConjugate.orderOf_apply_eq`).
2. **Generating-set and centralizer reductions**: testing a candidate conjugator on a generating set
   `S` (`PaperLib.MonoidHom.conj_eq_forall_iff_forall_mem`,
   `PaperLib.MonoidHom.isConjugate_iff_exists_forall_mem`), cyclic and two-generator specializations
   (`PaperLib.MonoidHom.isConjugate_iff_isConj_of_zpowers_eq_top`,
   `PaperLib.MonoidHom.isConjugate_iff_exists_conj_pair`), single-generator alignment
   (`PaperLib.MonoidHom.exists_isConjugate_apply_eq`), and reduction of global conjugacy to the
   centralizer $C_H(\varphi(g_0))$ once $\varphi(g_0) = \psi(g_0)$
   (`PaperLib.MonoidHom.isConjugate_iff_exists_mem_centralizer`,
   `PaperLib.MonoidHom.isConjugate_iff_exists_mem_centralizer_of_closure_pair`).
3. **Product splitting and isomorphism transport**: binary (`MonoidHom.prod`) and arbitrary indexed
   (`MonoidHom.pi`) product splitting for `IsConjugate`, `IsElementConjugate`, and
   `IsGeneratorConjugate`, together with domain and codomain `MulEquiv` invariance.
4. **Acceptability and symmetric-group benchmarks**: `PaperLib.Group.IsAcceptable`,
   universe-polymorphic elimination via Noether's first isomorphism theorem
   (`PaperLib.Group.IsAcceptable.isConjugate_of_isElementConjugate`), subgroup characterization
   (`PaperLib.Group.isAcceptable_iff_forall_subgroup`), closure under products and isomorphisms,
   acceptability of commutative groups (`PaperLib.Group.IsAcceptable.of_commGroup`) and of $S_2$
   and $S_3$ (`PaperLib.Equiv.Perm.isAcceptable_fin_two`,
   `PaperLib.Equiv.Perm.isAcceptable_fin_three`), and non-acceptability of $S_6$
   (`PaperLib.Equiv.Perm.not_isAcceptable_fin_six`) via explicit Klein four-group embeddings
   (`PaperLib.Equiv.Perm.exists_isElementConjugate_not_isConjugate_fin_six`).

## Main declarations

- `PaperLib.MonoidHom.IsConjugate`, `PaperLib.MonoidHom.isConjugateSetoid`:
  global conjugacy $\exists h \in H,\ \forall g \in G,\ h \varphi(g) h^{-1} = \psi(g)$.
- `PaperLib.MonoidHom.IsElementConjugate`, `PaperLib.MonoidHom.isElementConjugateSetoid`:
  pointwise element-conjugacy $\forall g \in G,\ \mathrm{IsConj}(\varphi(g), \psi(g))$.
- `PaperLib.MonoidHom.IsGeneratorConjugate`:
  conjugacy on a generating subset $S \subseteq G$ with $\langle S \rangle = \top$.
- `PaperLib.MonoidHom.IsConjugate.isElementConjugate`,
  `PaperLib.MonoidHom.IsElementConjugate.isGeneratorConjugate`,
  `PaperLib.MonoidHom.IsElementConjugate.ker_eq`,
  `PaperLib.MonoidHom.IsElementConjugate.orderOf_apply_eq`:
  conjugacy hierarchy implications and kernel/order invariants.
- `PaperLib.MonoidHom.conj_eq_forall_iff_forall_mem`,
  `PaperLib.MonoidHom.isConjugate_iff_exists_forall_mem`,
  `PaperLib.MonoidHom.isConjugate_iff_exists_conj_pair`,
  `PaperLib.MonoidHom.exists_isConjugate_apply_eq`,
  `PaperLib.MonoidHom.isConjugate_iff_exists_mem_centralizer`,
  `PaperLib.MonoidHom.isConjugate_iff_exists_mem_centralizer_of_closure_pair`:
  generating-set criteria, single-generator alignment, and centralizer reductions.
- `PaperLib.MonoidHom.prod_isConjugate_prod_iff`,
  `PaperLib.MonoidHom.prod_isElementConjugate_prod_iff`,
  `PaperLib.MonoidHom.prod_isGeneratorConjugate_prod_iff`,
  `PaperLib.MonoidHom.pi_isConjugate_pi_iff`,
  `PaperLib.MonoidHom.pi_isElementConjugate_pi_iff`,
  `PaperLib.MonoidHom.comp_isConjugate_comp_iff`,
  `PaperLib.MonoidHom.comp_isElementConjugate_comp_iff`:
  product splitting and isomorphism transport.
- `PaperLib.Group.IsAcceptable`,
  `PaperLib.Group.IsAcceptable.isConjugate_of_isElementConjugate`,
  `PaperLib.Group.isAcceptable_iff_forall_subgroup`,
  `PaperLib.Group.IsAcceptable.of_commGroup`,
  `PaperLib.Equiv.Perm.exists_isGeneratorConjugate_not_isElementConjugate_fin_four`,
  `PaperLib.Equiv.Perm.isAcceptable_fin_three`, `PaperLib.Equiv.Perm.not_isAcceptable_fin_six`:
  Larsen acceptability, universe lifting, and concrete abelian and symmetric-group benchmarks.
-/

public section

universe u v w

namespace PaperLib.MonoidHom

section CorePredicates

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Two group homomorphisms `φ ψ : G →* H` are *globally conjugate* if a single element `h : H`
conjugates `φ g` to `ψ g` simultaneously for every `g : G`. -/
def IsConjugate (φ ψ : G →* H) : Prop :=
  ∃ h : H, ∀ g : G, h * φ g * h⁻¹ = ψ g

/-- Definitional unfolding of `PaperLib.MonoidHom.IsConjugate`. -/
theorem isConjugate_def (φ ψ : G →* H) :
    IsConjugate φ ψ ↔ ∃ h : H, ∀ g : G, h * φ g * h⁻¹ = ψ g :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.MonoidHom.IsConjugate`. -/
@[grind =]
theorem isConjugate_iff {φ ψ : G →* H} :
    IsConjugate φ ψ ↔ ∃ h : H, ∀ g : G, h * φ g * h⁻¹ = ψ g :=
  Iff.rfl

/-- Global conjugacy of `φ` and `ψ` is equivalent to composing `φ` on the left with an inner
automorphism `MulAut.conj h`. -/
theorem isConjugate_iff_exists_conj {φ ψ : G →* H} :
    IsConjugate φ ψ ↔ ∃ h : H, (MulAut.conj h).toMonoidHom.comp φ = ψ := by
  simp only [isConjugate_iff, DFunLike.ext_iff, _root_.MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Function.comp_apply, MulAut.conj_apply]

/-- Every group homomorphism is globally conjugate to itself. -/
@[refl, simp]
theorem IsConjugate.refl (φ : G →* H) : IsConjugate φ φ :=
  ⟨1, fun g ↦ by simp⟩

/-- Implicit-argument reflexivity of `PaperLib.MonoidHom.IsConjugate`. -/
theorem IsConjugate.rfl {φ : G →* H} : IsConjugate φ φ :=
  .refl φ

/-- Equal group homomorphisms are globally conjugate. -/
theorem IsConjugate.of_eq {φ ψ : G →* H} (h : φ = ψ) : IsConjugate φ ψ :=
  h ▸ .refl φ

/-- Global conjugacy of group homomorphisms is symmetric. -/
@[symm]
theorem IsConjugate.symm {φ ψ : G →* H} (h : IsConjugate φ ψ) : IsConjugate ψ φ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c⁻¹, fun g ↦ ?_⟩
  rw [← hc g]
  group

/-- Symmetry equivalence for `PaperLib.MonoidHom.IsConjugate`. -/
theorem isConjugate_comm {φ ψ : G →* H} : IsConjugate φ ψ ↔ IsConjugate ψ φ :=
  ⟨IsConjugate.symm, IsConjugate.symm⟩

/-- Global conjugacy of group homomorphisms is transitive. -/
@[trans]
theorem IsConjugate.trans {φ ψ χ : G →* H} (h₁ : IsConjugate φ ψ) (h₂ : IsConjugate ψ χ) :
    IsConjugate φ χ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨b * a, fun g ↦ ?_⟩
  calc (b * a) * φ g * (b * a)⁻¹
      = b * (a * φ g * a⁻¹) * b⁻¹ := by group
    _ = b * ψ g * b⁻¹ := by rw [ha g]
    _ = χ g := hb g

variable (G H) in
/-- Global conjugacy `PaperLib.MonoidHom.IsConjugate` is an equivalence relation on `G →* H`. -/
theorem equivalence_isConjugate :
    Equivalence (IsConjugate (G := G) (H := H)) :=
  ⟨IsConjugate.refl, IsConjugate.symm, IsConjugate.trans⟩

variable (G H) in
/-- The `Setoid` of group homomorphisms `G →* H` modulo global conjugacy. -/
@[expose]
def isConjugateSetoid : Setoid (G →* H) where
  r := IsConjugate
  iseqv := equivalence_isConjugate G H

/-- Two group homomorphisms `φ ψ : G →* H` are *element-conjugate* (or locally conjugate) if
`φ g` and `ψ g` are conjugate in `H` for every `g : G`. -/
def IsElementConjugate (φ ψ : G →* H) : Prop :=
  ∀ g : G, IsConj (φ g) (ψ g)

/-- Definitional unfolding of `PaperLib.MonoidHom.IsElementConjugate`. -/
theorem isElementConjugate_def (φ ψ : G →* H) :
    IsElementConjugate φ ψ ↔ ∀ g : G, IsConj (φ g) (ψ g) :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.MonoidHom.IsElementConjugate`. -/
@[grind =]
theorem isElementConjugate_iff {φ ψ : G →* H} :
    IsElementConjugate φ ψ ↔ ∀ g : G, IsConj (φ g) (ψ g) :=
  Iff.rfl

/-- Explicit conjugator characterization of `PaperLib.MonoidHom.IsElementConjugate`: each `g : G`
admits its own conjugating element `h : H`. -/
theorem isElementConjugate_iff_forall_exists {φ ψ : G →* H} :
    IsElementConjugate φ ψ ↔ ∀ g : G, ∃ h : H, h * φ g * h⁻¹ = ψ g :=
  forall_congr' fun _ ↦ isConj_iff

/-- Every group homomorphism is element-conjugate to itself. -/
@[refl, simp]
theorem IsElementConjugate.refl (φ : G →* H) : IsElementConjugate φ φ :=
  fun g ↦ IsConj.refl (φ g)

/-- Implicit-argument reflexivity of `PaperLib.MonoidHom.IsElementConjugate`. -/
theorem IsElementConjugate.rfl {φ : G →* H} : IsElementConjugate φ φ :=
  .refl φ

/-- Equal group homomorphisms are element-conjugate. -/
theorem IsElementConjugate.of_eq {φ ψ : G →* H} (h : φ = ψ) : IsElementConjugate φ ψ :=
  h ▸ .refl φ

/-- Element-conjugacy of group homomorphisms is symmetric. -/
@[symm]
theorem IsElementConjugate.symm {φ ψ : G →* H} (h : IsElementConjugate φ ψ) :
    IsElementConjugate ψ φ :=
  fun g ↦ (h g).symm

/-- Symmetry equivalence for `PaperLib.MonoidHom.IsElementConjugate`. -/
theorem isElementConjugate_comm {φ ψ : G →* H} :
    IsElementConjugate φ ψ ↔ IsElementConjugate ψ φ :=
  ⟨IsElementConjugate.symm, IsElementConjugate.symm⟩

/-- Element-conjugacy of group homomorphisms is transitive. -/
@[trans]
theorem IsElementConjugate.trans {φ ψ χ : G →* H}
    (h₁ : IsElementConjugate φ ψ) (h₂ : IsElementConjugate ψ χ) :
    IsElementConjugate φ χ :=
  fun g ↦ (h₁ g).trans (h₂ g)

variable (G H) in
/-- Element-conjugacy `PaperLib.MonoidHom.IsElementConjugate` is an equivalence relation on
`G →* H`. -/
theorem equivalence_isElementConjugate :
    Equivalence (IsElementConjugate (G := G) (H := H)) :=
  ⟨IsElementConjugate.refl, IsElementConjugate.symm, IsElementConjugate.trans⟩

variable (G H) in
/-- The `Setoid` of group homomorphisms `G →* H` modulo pointwise element-conjugacy. -/
@[expose]
def isElementConjugateSetoid : Setoid (G →* H) where
  r := IsElementConjugate
  iseqv := equivalence_isElementConjugate G H

/-- Two group homomorphisms `φ ψ : G →* H` are *generator-conjugate* with respect to `S : Set G`
if `S` generates `G` (`Subgroup.closure S = ⊤`) and `φ g` is conjugate to `ψ g` for every
`g ∈ S`. -/
def IsGeneratorConjugate (S : Set G) (φ ψ : G →* H) : Prop :=
  Subgroup.closure S = ⊤ ∧ ∀ g ∈ S, IsConj (φ g) (ψ g)

/-- Definitional unfolding of `PaperLib.MonoidHom.IsGeneratorConjugate`. -/
theorem isGeneratorConjugate_def (S : Set G) (φ ψ : G →* H) :
    IsGeneratorConjugate S φ ψ ↔ Subgroup.closure S = ⊤ ∧ ∀ g ∈ S, IsConj (φ g) (ψ g) :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.MonoidHom.IsGeneratorConjugate`. -/
@[grind =]
theorem isGeneratorConjugate_iff {S : Set G} {φ ψ : G →* H} :
    IsGeneratorConjugate S φ ψ ↔ Subgroup.closure S = ⊤ ∧ ∀ g ∈ S, IsConj (φ g) (ψ g) :=
  Iff.rfl

/-- Explicit conjugator characterization of `PaperLib.MonoidHom.IsGeneratorConjugate`. -/
theorem isGeneratorConjugate_iff_forall_exists {S : Set G} {φ ψ : G →* H} :
    IsGeneratorConjugate S φ ψ ↔
      Subgroup.closure S = ⊤ ∧ ∀ g ∈ S, ∃ h : H, h * φ g * h⁻¹ = ψ g := by
  simp only [isGeneratorConjugate_iff, isConj_iff]

/-- Generator-conjugacy implies that the distinguished subset `S` generates `G`. -/
theorem IsGeneratorConjugate.closure_eq_top {S : Set G} {φ ψ : G →* H}
    (h : IsGeneratorConjugate S φ ψ) : Subgroup.closure S = ⊤ :=
  h.1

/-- Generator-conjugacy yields conjugacy of `φ g` and `ψ g` on every generator `g ∈ S`. -/
theorem IsGeneratorConjugate.isConj {S : Set G} {φ ψ : G →* H}
    (h : IsGeneratorConjugate S φ ψ) {g : G} (hg : g ∈ S) : IsConj (φ g) (ψ g) :=
  h.2 g hg

/-- For a generating set `S` of `G`, every homomorphism `φ : G →* H` is generator-conjugate to
itself with respect to `S`. -/
theorem IsGeneratorConjugate.refl {S : Set G} (hS : Subgroup.closure S = ⊤) (φ : G →* H) :
    IsGeneratorConjugate S φ φ :=
  ⟨hS, fun g _ ↦ IsConj.refl (φ g)⟩

/-- Generator-conjugacy with respect to `S` is symmetric. -/
@[symm]
theorem IsGeneratorConjugate.symm {S : Set G} {φ ψ : G →* H}
    (h : IsGeneratorConjugate S φ ψ) : IsGeneratorConjugate S ψ φ :=
  ⟨h.1, fun g hg ↦ (h.2 g hg).symm⟩

/-- Symmetry equivalence for `PaperLib.MonoidHom.IsGeneratorConjugate`. -/
theorem isGeneratorConjugate_comm {S : Set G} {φ ψ : G →* H} :
    IsGeneratorConjugate S φ ψ ↔ IsGeneratorConjugate S ψ φ :=
  ⟨IsGeneratorConjugate.symm, IsGeneratorConjugate.symm⟩

/-- Generator-conjugacy with respect to `S` is transitive. -/
@[trans]
theorem IsGeneratorConjugate.trans {S : Set G} {φ ψ χ : G →* H}
    (h₁ : IsGeneratorConjugate S φ ψ) (h₂ : IsGeneratorConjugate S ψ χ) :
    IsGeneratorConjugate S φ χ :=
  ⟨h₁.1, fun g hg ↦ (h₁.2 g hg).trans (h₂.2 g hg)⟩

end CorePredicates

/-! ### Hierarchy Implications, Invariants, and Generating-Set / Centralizer Reductions -/

section Reductions

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Globally conjugate group homomorphisms are pointwise element-conjugate. -/
theorem IsConjugate.isElementConjugate {φ ψ : G →* H} (h : IsConjugate φ ψ) :
    IsElementConjugate φ ψ := by
  obtain ⟨c, hc⟩ := h
  exact fun g ↦ isConj_iff.mpr ⟨c, hc g⟩

/-- Element-conjugate group homomorphisms are generator-conjugate with respect to any generating
subset `S` of `G`. -/
theorem IsElementConjugate.isGeneratorConjugate {S : Set G} {φ ψ : G →* H}
    (hS : Subgroup.closure S = ⊤) (h : IsElementConjugate φ ψ) :
    IsGeneratorConjugate S φ ψ :=
  ⟨hS, fun g _ ↦ h g⟩

/-- Globally conjugate group homomorphisms are generator-conjugate with respect to any generating
subset `S` of `G`. -/
theorem IsConjugate.isGeneratorConjugate {S : Set G} {φ ψ : G →* H}
    (hS : Subgroup.closure S = ⊤) (h : IsConjugate φ ψ) :
    IsGeneratorConjugate S φ ψ :=
  h.isElementConjugate.isGeneratorConjugate hS

/-- Element-conjugate group homomorphisms have identical kernels. -/
theorem IsElementConjugate.ker_eq {φ ψ : G →* H} (h : IsElementConjugate φ ψ) :
    φ.ker = ψ.ker := by
  ext g
  simp only [_root_.MonoidHom.mem_ker]
  obtain ⟨c, hc⟩ := isConj_iff.mp (h g)
  constructor <;> intro hg
  · rw [← hc, hg, mul_one, mul_inv_cancel]
  · have h1 : c⁻¹ * (c * φ g * c⁻¹) * c = c⁻¹ * 1 * c := by rw [hc, hg]
    simpa [mul_assoc] using h1

/-- Globally conjugate group homomorphisms have identical kernels. -/
theorem IsConjugate.ker_eq {φ ψ : G →* H} (h : IsConjugate φ ψ) : φ.ker = ψ.ker :=
  h.isElementConjugate.ker_eq

/-- Element-conjugate group homomorphisms assign the same `orderOf` to every `g : G`. -/
theorem IsElementConjugate.orderOf_apply_eq {φ ψ : G →* H}
    (h : IsElementConjugate φ ψ) (g : G) :
    orderOf (φ g) = orderOf (ψ g) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (h g)
  rw [← hc]
  exact ((MulAut.conj c).orderOf_eq (φ g)).symm

/-- Element-conjugate group homomorphisms preserve finiteness of element orders at every `g : G`. -/
theorem IsElementConjugate.isOfFinOrder_iff {φ ψ : G →* H}
    (h : IsElementConjugate φ ψ) (g : G) :
    IsOfFinOrder (φ g) ↔ IsOfFinOrder (ψ g) := by
  rw [← orderOf_pos_iff, ← orderOf_pos_iff, h.orderOf_apply_eq]

/-- A single element `h : H` conjugates `φ` to `ψ` on all of `G` if and only if it conjugates
`φ g` to `ψ g` for every `g` in a generating subset `S` of `G`. -/
theorem conj_eq_forall_iff_forall_mem {S : Set G} (hS : Subgroup.closure S = ⊤)
    {φ ψ : G →* H} {h : H} :
    (∀ g : G, h * φ g * h⁻¹ = ψ g) ↔ ∀ g ∈ S, h * φ g * h⁻¹ = ψ g := by
  refine ⟨fun hall g _ ↦ hall g, fun hmem g ↦ ?_⟩
  let φ' : G →* H := (MulAut.conj h).toMonoidHom.comp φ
  have hsub : S ⊆ (φ'.eqLocus ψ : Set G) := fun x hx ↦ hmem x hx
  have htop : (⊤ : Subgroup G) ≤ φ'.eqLocus ψ := hS ▸ (Subgroup.closure_le _).mpr hsub
  exact htop (Subgroup.mem_top g)

/-- Global conjugacy of `φ` and `ψ` reduces to finding a single `h : H` conjugating `φ g` to `ψ g`
across a generating subset `S` of `G`. -/
theorem isConjugate_iff_exists_forall_mem {S : Set G} (hS : Subgroup.closure S = ⊤)
    {φ ψ : G →* H} :
    IsConjugate φ ψ ↔ ∃ h : H, ∀ g ∈ S, h * φ g * h⁻¹ = ψ g :=
  exists_congr fun _ ↦ conj_eq_forall_iff_forall_mem hS

/-- When `G` is generated by a singleton `{a}`, global conjugacy of `φ` and `ψ` is equivalent to
conjugacy of `φ a` and `ψ a` in `H`. -/
theorem isConjugate_iff_isConj_of_closure_singleton {a : G}
    (hS : Subgroup.closure ({a} : Set G) = ⊤) {φ ψ : G →* H} :
    IsConjugate φ ψ ↔ IsConj (φ a) (ψ a) := by
  rw [isConjugate_iff_exists_forall_mem hS, isConj_iff]
  simp

/-- When `G` is generated by the integer powers of `a`, global conjugacy of `φ` and `ψ` is
equivalent to conjugacy of `φ a` and `ψ a` in `H`. -/
theorem isConjugate_iff_isConj_of_zpowers_eq_top {a : G}
    (ha : Subgroup.zpowers a = ⊤) {φ ψ : G →* H} :
    IsConjugate φ ψ ↔ IsConj (φ a) (ψ a) :=
  isConjugate_iff_isConj_of_closure_singleton (by rwa [← Subgroup.zpowers_eq_closure])

/-- On a cyclic group generated by `a`, element-conjugate homomorphisms into any group `H` are
globally conjugate. -/
theorem IsElementConjugate.isConjugate_of_zpowers_eq_top {a : G}
    (ha : Subgroup.zpowers a = ⊤) {φ ψ : G →* H} (h : IsElementConjugate φ ψ) :
    IsConjugate φ ψ :=
  (isConjugate_iff_isConj_of_zpowers_eq_top ha).mpr (h a)

/-- Two-generator criterion: when `{a, b}` generates `G`, `φ` and `ψ` are globally conjugate if
and only if a single `h : H` conjugates both `φ a` to `ψ a` and `φ b` to `ψ b`. -/
theorem isConjugate_iff_exists_conj_pair {a b : G}
    (hS : Subgroup.closure ({a, b} : Set G) = ⊤) {φ ψ : G →* H} :
    IsConjugate φ ψ ↔ ∃ h : H, h * φ a * h⁻¹ = ψ a ∧ h * φ b * h⁻¹ = ψ b := by
  rw [isConjugate_iff_exists_forall_mem hS]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- Single-generator alignment: if `φ g₀` and `ψ g₀` are conjugate in `H`, then `ψ` is globally
conjugate to a homomorphism `ψ'` agreeing with `φ` at `g₀`. -/
theorem exists_isConjugate_apply_eq {φ ψ : G →* H} {g₀ : G}
    (hconj : IsConj (φ g₀) (ψ g₀)) :
    ∃ ψ' : G →* H, IsConjugate ψ ψ' ∧ φ g₀ = ψ' g₀ := by
  obtain ⟨h, hh⟩ := isConj_iff.mp hconj.symm
  refine ⟨(MulAut.conj h).toMonoidHom.comp ψ, ⟨h, fun g ↦ rfl⟩, ?_⟩
  exact hh.symm

/-- Centralizer reduction: once `φ` and `ψ` agree on an element `g₀ : G`, global conjugacy of `φ`
and `ψ` is equivalent to conjugacy by an element of the centralizer $C_H(\varphi(g_0))$. -/
theorem isConjugate_iff_exists_mem_centralizer {φ ψ : G →* H} {g₀ : G}
    (hg₀ : φ g₀ = ψ g₀) :
    IsConjugate φ ψ ↔
      ∃ h ∈ Subgroup.centralizer ({φ g₀} : Set H), ∀ g : G, h * φ g * h⁻¹ = ψ g := by
  rw [isConjugate_iff]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨h, ?_, hh⟩, fun ⟨h, _, hh⟩ ↦ ⟨h, hh⟩⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  have hfix : h * φ g₀ * h⁻¹ = φ g₀ := by rw [hh g₀, hg₀]
  calc h * φ g₀ = (h * φ g₀ * h⁻¹) * h := by group
    _ = φ g₀ * h := by rw [hfix]

/-- Two-generator centralizer reduction: when `{a, b}` generates `G` and `φ a = ψ a`, global
conjugacy of `φ` and `ψ` reduces to conjugating `φ b` to `ψ b` by an element of
$C_H(\varphi(a))$. -/
theorem isConjugate_iff_exists_mem_centralizer_of_closure_pair {a b : G}
    (hS : Subgroup.closure ({a, b} : Set G) = ⊤) {φ ψ : G →* H} (ha : φ a = ψ a) :
    IsConjugate φ ψ ↔
      ∃ h ∈ Subgroup.centralizer ({φ a} : Set H), h * φ b * h⁻¹ = ψ b := by
  rw [isConjugate_iff_exists_mem_centralizer ha]
  refine exists_congr fun h ↦ and_congr_right fun hh ↦ ?_
  rw [conj_eq_forall_iff_forall_mem hS]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  have hcomm : h * φ a = φ a * h := Subgroup.mem_centralizer_singleton_iff.mp hh
  have hconj_a : h * φ a * h⁻¹ = ψ a := by
    rw [← ha, hcomm]
    group
  exact ⟨fun hpair ↦ hpair.2, fun hb ↦ ⟨hconj_a, hb⟩⟩

end Reductions

/-! ### Product Splitting and Isomorphism Transport -/

section ProductsAndTransport

variable {G : Type u} {G' : Type w} [Group G] [Group G']

section BinaryProd

variable {H₁ : Type v} {H₂ : Type w} [Group H₁] [Group H₂]
  {φ₁ ψ₁ : G →* H₁} {φ₂ ψ₂ : G →* H₂}

/-- Global conjugacy into a binary product `H₁ × H₂` splits componentwise. -/
@[simp, grind =]
theorem prod_isConjugate_prod_iff :
    IsConjugate (φ₁.prod φ₂) (ψ₁.prod ψ₂) ↔ IsConjugate φ₁ ψ₁ ∧ IsConjugate φ₂ ψ₂ := by
  simp only [isConjugate_iff, Prod.exists, Prod.ext_iff, _root_.MonoidHom.prod_apply,
    Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, forall_and, exists_and_left,
    exists_and_right]

/-- Element-conjugacy into a binary product `H₁ × H₂` splits componentwise. -/
@[simp, grind =]
theorem prod_isElementConjugate_prod_iff :
    IsElementConjugate (φ₁.prod φ₂) (ψ₁.prod ψ₂) ↔
      IsElementConjugate φ₁ ψ₁ ∧ IsElementConjugate φ₂ ψ₂ := by
  simp only [isElementConjugate_iff_forall_exists, Prod.exists, Prod.ext_iff,
    _root_.MonoidHom.prod_apply, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv,
    exists_and_left, exists_and_right, forall_and]

/-- Generator-conjugacy into a binary product `H₁ × H₂` splits componentwise. -/
@[grind =]
theorem prod_isGeneratorConjugate_prod_iff {S : Set G} :
    IsGeneratorConjugate S (φ₁.prod φ₂) (ψ₁.prod ψ₂) ↔
      IsGeneratorConjugate S φ₁ ψ₁ ∧ IsGeneratorConjugate S φ₂ ψ₂ := by
  simp only [isGeneratorConjugate_iff_forall_exists, Prod.exists, Prod.ext_iff,
    _root_.MonoidHom.prod_apply, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv,
    exists_and_left, exists_and_right]
  exact ⟨fun ⟨hS, h⟩ ↦ ⟨⟨hS, fun g hg ↦ (h g hg).1⟩, ⟨hS, fun g hg ↦ (h g hg).2⟩⟩,
    fun ⟨⟨hS, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hS, fun g hg ↦ ⟨h₁ g hg, h₂ g hg⟩⟩⟩

end BinaryProd

section IndexedPi

variable {ι : Type w} {H : ι → Type v} [∀ i, Group (H i)] {φ ψ : ∀ i, G →* H i}

/-- Global conjugacy into an indexed product `∀ i, H i` splits coordinatewise. -/
@[grind =]
theorem pi_isConjugate_pi_iff :
    IsConjugate (_root_.MonoidHom.pi φ) (_root_.MonoidHom.pi ψ) ↔
      ∀ i, IsConjugate (φ i) (ψ i) := by
  simp only [isConjugate_iff, funext_iff, _root_.MonoidHom.pi_apply, Pi.mul_apply, Pi.inv_apply]
  exact ⟨fun ⟨h, hh⟩ i ↦ ⟨h i, fun g ↦ hh g i⟩, fun h ↦ by
    choose c hc using h
    exact ⟨c, fun g i ↦ hc i g⟩⟩

/-- Element-conjugacy into an indexed product `∀ i, H i` splits coordinatewise. -/
@[grind =]
theorem pi_isElementConjugate_pi_iff :
    IsElementConjugate (_root_.MonoidHom.pi φ) (_root_.MonoidHom.pi ψ) ↔
      ∀ i, IsElementConjugate (φ i) (ψ i) := by
  simp only [isElementConjugate_iff_forall_exists, funext_iff, _root_.MonoidHom.pi_apply,
    Pi.mul_apply, Pi.inv_apply]
  refine ⟨fun h i g ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h g
    exact ⟨c i, hc i⟩
  · choose c hc using fun i ↦ h i g
    exact ⟨c, fun i ↦ hc i⟩

/-- Over a nonempty index type `ι`, generator-conjugacy into `∀ i, H i` splits coordinatewise. -/
theorem pi_isGeneratorConjugate_pi_iff [Nonempty ι] {S : Set G} :
    IsGeneratorConjugate S (_root_.MonoidHom.pi φ) (_root_.MonoidHom.pi ψ) ↔
      ∀ i, IsGeneratorConjugate S (φ i) (ψ i) := by
  inhabit ι
  simp only [isGeneratorConjugate_iff_forall_exists, funext_iff, _root_.MonoidHom.pi_apply,
    Pi.mul_apply, Pi.inv_apply]
  refine ⟨fun ⟨hS, h⟩ i ↦ ⟨hS, fun g hg ↦ ?_⟩, fun h ↦ ⟨(h default).1, fun g hg ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := h g hg
    exact ⟨c i, hc i⟩
  · choose c hc using fun i ↦ (h i).2 g hg
    exact ⟨c, fun i ↦ hc i⟩

end IndexedPi

section MulEquivTransport

variable {H : Type v} {H' : Type w} [Group H] [Group H']

/-- Post-composition with a group isomorphism `e : H ≃* H'` preserves and reflects global
conjugacy. -/
@[simp, grind =]
theorem comp_isConjugate_comp_iff (e : H ≃* H') {φ ψ : G →* H} :
    IsConjugate ((e : H →* H').comp φ) ((e : H →* H').comp ψ) ↔ IsConjugate φ ψ := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  simp only [isConjugate_iff, _root_.MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply]
  refine ⟨fun ⟨h', hh'⟩ ↦ ⟨e.symm h', fun g ↦ ?_⟩, fun ⟨h, hh⟩ ↦ ⟨e h, fun g ↦ ?_⟩⟩
  · apply e.injective
    simp only [map_mul, map_inv, e.apply_symm_apply, hh' g]
  · simp only [← map_inv, ← map_mul, hh g]

/-- Post-composition with a group isomorphism `e : H ≃* H'` preserves and reflects
element-conjugacy. -/
@[simp, grind =]
theorem comp_isElementConjugate_comp_iff (e : H ≃* H') {φ ψ : G →* H} :
    IsElementConjugate ((e : H →* H').comp φ) ((e : H →* H').comp ψ) ↔
      IsElementConjugate φ ψ := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  simp only [isElementConjugate_iff_forall_exists, _root_.MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Function.comp_apply]
  refine forall_congr' fun g ↦ ⟨fun ⟨h', hh'⟩ ↦ ⟨e.symm h', ?_⟩, fun ⟨h, hh⟩ ↦ ⟨e h, ?_⟩⟩
  · apply e.injective
    simp only [map_mul, map_inv, e.apply_symm_apply, hh']
  · simp only [← map_inv, ← map_mul, hh]

/-- Post-composition with a group isomorphism `e : H ≃* H'` preserves and reflects
generator-conjugacy. -/
@[grind =]
theorem comp_isGeneratorConjugate_comp_iff (e : H ≃* H') {S : Set G} {φ ψ : G →* H} :
    IsGeneratorConjugate S ((e : H →* H').comp φ) ((e : H →* H').comp ψ) ↔
      IsGeneratorConjugate S φ ψ := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  simp only [isGeneratorConjugate_iff_forall_exists, _root_.MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Function.comp_apply]
  refine and_congr_right' (forall₂_congr fun g _ ↦
    ⟨fun ⟨h', hh'⟩ ↦ ⟨e.symm h', ?_⟩, fun ⟨h, hh⟩ ↦ ⟨e h, ?_⟩⟩)
  · apply e.injective
    simp only [map_mul, map_inv, e.apply_symm_apply, hh']
  · simp only [← map_inv, ← map_mul, hh]

/-- Pre-composition with a group isomorphism `e : G' ≃* G` preserves and reflects global
conjugacy. -/
@[simp, grind =]
theorem isConjugate_comp_mulEquiv_iff (e : G' ≃* G) {φ ψ : G →* H} :
    IsConjugate (φ.comp (e : G' →* G)) (ψ.comp (e : G' →* G)) ↔ IsConjugate φ ψ := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  simp only [isConjugate_iff, _root_.MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply]
  exact exists_congr fun h ↦
    ⟨fun hh g ↦ by simpa only [e.apply_symm_apply] using hh (e.symm g), fun hh g' ↦ hh (e g')⟩

/-- Pre-composition with a group isomorphism `e : G' ≃* G` preserves and reflects
element-conjugacy. -/
@[simp, grind =]
theorem isElementConjugate_comp_mulEquiv_iff (e : G' ≃* G) {φ ψ : G →* H} :
    IsElementConjugate (φ.comp (e : G' →* G)) (ψ.comp (e : G' →* G)) ↔
      IsElementConjugate φ ψ := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  simp only [isElementConjugate_iff, _root_.MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply]
  exact ⟨fun hh g ↦ by simpa only [e.apply_symm_apply] using hh (e.symm g),
    fun hh g' ↦ hh (e g')⟩

end MulEquivTransport

end ProductsAndTransport

end PaperLib.MonoidHom

/-! ### Larsen Acceptability of Groups -/

namespace PaperLib.Group

/-- A group `H` is *acceptable* (in the sense of Larsen) if any two element-conjugate group
homomorphisms into `H` are globally conjugate. Quantifying over source groups `G : Type u` in the
same universe as `H : Type u` suffices to imply the property across all universes via
`PaperLib.Group.IsAcceptable.isConjugate_of_isElementConjugate`. -/
def IsAcceptable (H : Type u) [Group H] : Prop :=
  ∀ (G : Type u) [Group G] (φ ψ : G →* H),
    PaperLib.MonoidHom.IsElementConjugate φ ψ → PaperLib.MonoidHom.IsConjugate φ ψ

/-- Definitional unfolding of `PaperLib.Group.IsAcceptable`. -/
theorem isAcceptable_def (H : Type u) [Group H] :
    IsAcceptable H ↔
      ∀ (G : Type u) [Group G] (φ ψ : G →* H),
        PaperLib.MonoidHom.IsElementConjugate φ ψ → PaperLib.MonoidHom.IsConjugate φ ψ :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Group.IsAcceptable`. -/
@[grind =]
theorem isAcceptable_iff {H : Type u} [Group H] :
    IsAcceptable H ↔
      ∀ (G : Type u) [Group G] (φ ψ : G →* H),
        PaperLib.MonoidHom.IsElementConjugate φ ψ → PaperLib.MonoidHom.IsConjugate φ ψ :=
  Iff.rfl

private lemma isConjugate_of_forall_subgroup {H : Type v} [Group H]
    (hsub : ∀ (M : Subgroup H) (θ : M →* H),
      PaperLib.MonoidHom.IsElementConjugate M.subtype θ →
        PaperLib.MonoidHom.IsConjugate M.subtype θ)
    {G : Type u} [Group G] {φ ψ : G →* H} (h : PaperLib.MonoidHom.IsElementConjugate φ ψ) :
    PaperLib.MonoidHom.IsConjugate φ ψ := by
  have hker : φ.ker = ψ.ker := h.ker_eq
  let ψ' : G ⧸ φ.ker →* H :=
    QuotientGroup.lift φ.ker ψ (fun g hg ↦ _root_.MonoidHom.mem_ker.mp (hker ▸ hg))
  let e : G ⧸ φ.ker ≃* φ.range := QuotientGroup.quotientKerEquivRange φ
  let θ : φ.range →* H := ψ'.comp e.symm.toMonoidHom
  have hθ_apply : ∀ g : G, θ (φ.rangeRestrict g) = ψ g := by
    intro g
    have he : e (QuotientGroup.mk g) = φ.rangeRestrict g := rfl
    change ψ' (e.symm (φ.rangeRestrict g)) = ψ g
    rw [← he, e.symm_apply_apply]
    rfl
  have hel : PaperLib.MonoidHom.IsElementConjugate φ.range.subtype θ := by
    rintro ⟨_, g, rfl⟩
    change IsConj (φ g) (θ (φ.rangeRestrict g))
    rw [hθ_apply g]
    exact h g
  obtain ⟨c, hc⟩ := hsub φ.range θ hel
  refine ⟨c, fun g ↦ ?_⟩
  have hcg := hc (φ.rangeRestrict g)
  rwa [hθ_apply g] at hcg

/-- Universe-polymorphic elimination for `PaperLib.Group.IsAcceptable`: if `H : Type v` is
acceptable, then element-conjugate homomorphisms `φ ψ : G →* H` from a group `G : Type u` in *any*
universe `u` are globally conjugate. -/
theorem IsAcceptable.isConjugate_of_isElementConjugate {H : Type v} [Group H]
    (hH : IsAcceptable H) {G : Type u} [Group G] {φ ψ : G →* H}
    (h : PaperLib.MonoidHom.IsElementConjugate φ ψ) : PaperLib.MonoidHom.IsConjugate φ ψ :=
  isConjugate_of_forall_subgroup (fun M θ hθ ↦ hH M M.subtype θ hθ) h

/-- Subgroup criterion for acceptability: `H` is acceptable if and only if for every subgroup
`M ≤ H`, every homomorphism `θ : M →* H` element-conjugate to `M.subtype` is globally conjugate
to `M.subtype` in `H`. -/
theorem isAcceptable_iff_forall_subgroup {H : Type u} [Group H] :
    IsAcceptable H ↔
      ∀ (M : Subgroup H) (θ : M →* H),
        PaperLib.MonoidHom.IsElementConjugate M.subtype θ →
          PaperLib.MonoidHom.IsConjugate M.subtype θ :=
  ⟨fun hH M θ hθ ↦ hH M M.subtype θ hθ,
    fun hsub _ _ _ _ h ↦ isConjugate_of_forall_subgroup hsub h⟩

/-- Acceptability transports across a group isomorphism `e : H ≃* H'` (across arbitrary
universes). -/
theorem IsAcceptable.of_mulEquiv {H : Type u} {H' : Type v} [Group H] [Group H']
    (e : H ≃* H') (hH : IsAcceptable H) : IsAcceptable H' := by
  intro G _ φ ψ h
  have hel : PaperLib.MonoidHom.IsElementConjugate
      (e.symm.toMonoidHom.comp φ) (e.symm.toMonoidHom.comp ψ) :=
    (PaperLib.MonoidHom.comp_isElementConjugate_comp_iff e.symm).mpr h
  have hconj := hH.isConjugate_of_isElementConjugate hel
  exact (PaperLib.MonoidHom.comp_isConjugate_comp_iff e.symm).mp hconj

/-- The direct product `H₁ × H₂` of two acceptable groups is acceptable. -/
theorem IsAcceptable.prod {H₁ : Type u} {H₂ : Type v} [Group H₁] [Group H₂]
    (h₁ : IsAcceptable H₁) (h₂ : IsAcceptable H₂) : IsAcceptable (H₁ × H₂) := by
  intro G _ φ ψ h
  let φ₁ := (_root_.MonoidHom.fst H₁ H₂).comp φ
  let φ₂ := (_root_.MonoidHom.snd H₁ H₂).comp φ
  let ψ₁ := (_root_.MonoidHom.fst H₁ H₂).comp ψ
  let ψ₂ := (_root_.MonoidHom.snd H₁ H₂).comp ψ
  have hφ : φ₁.prod φ₂ = φ := by ext <;> rfl
  have hψ : ψ₁.prod ψ₂ = ψ := by ext <;> rfl
  rw [← hφ, ← hψ] at h ⊢
  obtain ⟨hel₁, hel₂⟩ := PaperLib.MonoidHom.prod_isElementConjugate_prod_iff.mp h
  exact PaperLib.MonoidHom.prod_isConjugate_prod_iff.mpr
    ⟨h₁.isConjugate_of_isElementConjugate hel₁, h₂.isConjugate_of_isElementConjugate hel₂⟩

/-- A binary direct product `H₁ × H₂` is acceptable if and only if both factors `H₁` and `H₂` are
acceptable. -/
theorem isAcceptable_prod_iff {H₁ : Type u} {H₂ : Type v} [Group H₁] [Group H₂] :
    IsAcceptable (H₁ × H₂) ↔ IsAcceptable H₁ ∧ IsAcceptable H₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩
  · intro G _ φ ψ hel
    have hel' : PaperLib.MonoidHom.IsElementConjugate
        (φ.prod (1 : G →* H₂)) (ψ.prod (1 : G →* H₂)) :=
      PaperLib.MonoidHom.prod_isElementConjugate_prod_iff.mpr ⟨hel, .refl _⟩
    exact (PaperLib.MonoidHom.prod_isConjugate_prod_iff.mp
      (h.isConjugate_of_isElementConjugate hel')).1
  · intro G _ φ ψ hel
    have hel' : PaperLib.MonoidHom.IsElementConjugate
        ((1 : G →* H₁).prod φ) ((1 : G →* H₁).prod ψ) :=
      PaperLib.MonoidHom.prod_isElementConjugate_prod_iff.mpr ⟨.refl _, hel⟩
    exact (PaperLib.MonoidHom.prod_isConjugate_prod_iff.mp
      (h.isConjugate_of_isElementConjugate hel')).2

/-- Any indexed product `∀ i, H i` of acceptable groups is acceptable. -/
theorem IsAcceptable.pi {ι : Type w} {H : ι → Type u} [∀ i, Group (H i)]
    (h : ∀ i, IsAcceptable (H i)) : IsAcceptable (∀ i, H i) := by
  intro G _ φ ψ hel
  let φ' : ∀ i, G →* H i := fun i ↦ (Pi.evalMonoidHom H i).comp φ
  let ψ' : ∀ i, G →* H i := fun i ↦ (Pi.evalMonoidHom H i).comp ψ
  have hφ : _root_.MonoidHom.pi φ' = φ := by ext; rfl
  have hψ : _root_.MonoidHom.pi ψ' = ψ := by ext; rfl
  rw [← hφ, ← hψ] at hel ⊢
  have hel_i := PaperLib.MonoidHom.pi_isElementConjugate_pi_iff.mp hel
  exact PaperLib.MonoidHom.pi_isConjugate_pi_iff.mpr
    fun i ↦ (h i).isConjugate_of_isElementConjugate (hel_i i)

/-- Every subsingleton group is acceptable. -/
theorem IsAcceptable.of_subsingleton (H : Type u) [Group H] [Subsingleton H] :
    IsAcceptable H :=
  fun _ _ _ _ _ ↦ ⟨1, fun _ ↦ Subsingleton.elim _ _⟩

/-- Every commutative group is acceptable: conjugacy in `H` reduces to equality, so
element-conjugate homomorphisms into `H` are equal and hence globally conjugate. -/
theorem IsAcceptable.of_commGroup (H : Type u) [CommGroup H] : IsAcceptable H := by
  intro G _ φ ψ h
  refine ⟨1, fun g ↦ ?_⟩
  obtain ⟨c, hc⟩ := isConj_iff.mp (h g)
  rw [one_mul, inv_one, mul_one, ← hc, mul_right_comm, mul_inv_cancel, one_mul]

end PaperLib.Group

namespace PaperLib.MulEquiv

/-- Isomorphic groups have equivalent `PaperLib.Group.IsAcceptable` predicates. -/
theorem isAcceptable_iff {H : Type u} {H' : Type v} [Group H] [Group H'] (e : H ≃* H') :
    PaperLib.Group.IsAcceptable H ↔ PaperLib.Group.IsAcceptable H' :=
  ⟨PaperLib.Group.IsAcceptable.of_mulEquiv e, PaperLib.Group.IsAcceptable.of_mulEquiv e.symm⟩

end PaperLib.MulEquiv

/-! ### Symmetric-Group Benchmarks ($S_2$, $S_3$, and $S_6$) -/

namespace PaperLib.Equiv.Perm

private lemma conj_eq_self_fin_two (c x : _root_.Equiv.Perm (Fin 2)) : c * x * c⁻¹ = x := by
  revert c x; decide

/-- The symmetric group `Equiv.Perm (Fin 2)` of degree $2$ is acceptable. -/
theorem isAcceptable_fin_two : PaperLib.Group.IsAcceptable (_root_.Equiv.Perm (Fin 2)) := by
  intro G _ φ ψ h
  refine ⟨1, fun g ↦ ?_⟩
  obtain ⟨c, hc⟩ := isConj_iff.mp (h g)
  rw [one_mul, inv_one, mul_one, ← hc, conj_eq_self_fin_two]

private lemma conj_finRotate_three_eq (c x : _root_.Equiv.Perm (Fin 3))
    (hx : c * finRotate 3 * c⁻¹ = x) :
    x = finRotate 3 ∨ x = (finRotate 3)⁻¹ := by
  revert c x; decide

private lemma swap_conj_finRotate_three_inv :
    (_root_.Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹ *
      (_root_.Equiv.swap (0 : Fin 3) 1)⁻¹ = finRotate 3 := by
  decide

private lemma finRotate_three_inv_sq :
    ((finRotate 3)⁻¹ : _root_.Equiv.Perm (Fin 3)) ^ 2 = finRotate 3 := by
  decide

private lemma not_powers_of_conj_fin_three (w t : _root_.Equiv.Perm (Fin 3))
    (ht : t ≠ 1 ∧ t ≠ finRotate 3 ∧ t ≠ (finRotate 3)⁻¹) :
    w * t * w⁻¹ ≠ 1 ∧ w * t * w⁻¹ ≠ finRotate 3 ∧ w * t * w⁻¹ ≠ (finRotate 3)⁻¹ := by
  revert w t; decide

private lemma conj_swap_by_power_fin_three (t y : _root_.Equiv.Perm (Fin 3))
    (ht : t ≠ 1 ∧ t ≠ finRotate 3 ∧ t ≠ (finRotate 3)⁻¹)
    (hy : y ≠ 1 ∧ y ≠ finRotate 3 ∧ y ≠ (finRotate 3)⁻¹) :
    1 * y * 1⁻¹ = t ∨
      finRotate 3 * y * (finRotate 3)⁻¹ = t ∨
      (finRotate 3)⁻¹ * y * ((finRotate 3)⁻¹)⁻¹ = t := by
  revert t y; decide

private lemma exists_centralizer_conj_fin_three {t y : _root_.Equiv.Perm (Fin 3)}
    (ht : t ≠ 1 ∧ t ≠ finRotate 3 ∧ t ≠ (finRotate 3)⁻¹) (hy_conj : IsConj t y) :
    ∃ z : _root_.Equiv.Perm (Fin 3),
      z * finRotate 3 * z⁻¹ = finRotate 3 ∧ z * y * z⁻¹ = t := by
  obtain ⟨w, hw⟩ := isConj_iff.mp hy_conj
  have hy : y ≠ 1 ∧ y ≠ finRotate 3 ∧ y ≠ (finRotate 3)⁻¹ := by
    rw [← hw]
    exact not_powers_of_conj_fin_three w t ht
  rcases conj_swap_by_power_fin_three t y ht hy with h1 | hc | hci
  · exact ⟨1, by group, h1⟩
  · exact ⟨finRotate 3, by group, hc⟩
  · exact ⟨(finRotate 3)⁻¹, by group, hci⟩

private lemma decomp_of_not_powers_fin_three (t x : _root_.Equiv.Perm (Fin 3))
    (ht : t ≠ 1 ∧ t ≠ finRotate 3 ∧ t ≠ (finRotate 3)⁻¹) :
    x = 1 ∨ x = finRotate 3 ∨ x = (finRotate 3)⁻¹ ∨
      x = t ∨ x = finRotate 3 * t ∨ x = (finRotate 3)⁻¹ * t := by
  revert t x; decide

private lemma eq_of_no_three_cycle_fin_three (x y : _root_.Equiv.Perm (Fin 3))
    (hx : x ≠ 1 ∧ x ≠ finRotate 3 ∧ x ≠ (finRotate 3)⁻¹)
    (hy : y ≠ 1 ∧ y ≠ finRotate 3 ∧ y ≠ (finRotate 3)⁻¹)
    (hxy : x * y ≠ finRotate 3 ∧ x * y ≠ (finRotate 3)⁻¹) :
    x = y := by
  revert x y; decide

/-- The symmetric group `Equiv.Perm (Fin 3)` ($S_3$) is acceptable: every pair of
element-conjugate homomorphisms into $S_3$ is globally conjugate. -/
theorem isAcceptable_fin_three : PaperLib.Group.IsAcceptable (_root_.Equiv.Perm (Fin 3)) := by
  rw [PaperLib.Group.isAcceptable_iff_forall_subgroup]
  intro M θ hθ
  classical
  by_cases hc : finRotate 3 ∈ M
  · let mc : M := ⟨finRotate 3, hc⟩
    obtain ⟨c₀, hc₀⟩ := isConj_iff.mp (hθ mc)
    have hc_cases : θ mc = finRotate 3 ∨ θ mc = (finRotate 3)⁻¹ :=
      conj_finRotate_three_eq c₀ (θ mc) hc₀
    let h₁ : _root_.Equiv.Perm (Fin 3) := if θ mc = finRotate 3 then 1 else _root_.Equiv.swap 0 1
    let θ₁ : M →* _root_.Equiv.Perm (Fin 3) := (MulAut.conj h₁).toMonoidHom.comp θ
    have hθ₁_mc : θ₁ mc = finRotate 3 := by
      change h₁ * θ mc * h₁⁻¹ = finRotate 3
      rcases hc_cases with h_eq | h_inv
      · simp [h₁, h_eq]
      · have hne : (finRotate 3)⁻¹ ≠ finRotate 3 := by decide
        simp only [h₁, h_inv, hne, ↓reduceIte]
        exact swap_conj_finRotate_three_inv
    have hθ₁_conj : ∀ m : M, IsConj (m : _root_.Equiv.Perm (Fin 3)) (θ₁ m) :=
      fun m ↦ (hθ m).trans (isConj_iff.mpr ⟨h₁, rfl⟩)
    by_cases hall : ∀ m : M, (m : _root_.Equiv.Perm (Fin 3)) = 1 ∨
        (m : _root_.Equiv.Perm (Fin 3)) = finRotate 3 ∨
        (m : _root_.Equiv.Perm (Fin 3)) = (finRotate 3)⁻¹
    · refine ⟨h₁⁻¹, fun m ↦ ?_⟩
      suffices hfix : θ₁ m = (m : _root_.Equiv.Perm (Fin 3)) by
        change h₁⁻¹ * (m : _root_.Equiv.Perm (Fin 3)) * (h₁⁻¹)⁻¹ = θ m
        rw [← hfix]
        change h₁⁻¹ * (h₁ * θ m * h₁⁻¹) * (h₁⁻¹)⁻¹ = θ m
        group
      rcases hall m with hm1 | hmc | hmci
      · have hm : m = 1 := Subtype.ext hm1
        rw [hm, map_one]
        rfl
      · have hm : m = mc := Subtype.ext hmc
        rw [hm, hθ₁_mc]
      · have hm : m = mc⁻¹ := Subtype.ext hmci
        rw [hm, map_inv, hθ₁_mc]
        rfl
    · push Not at hall
      obtain ⟨mt, hmt⟩ := hall
      obtain ⟨z, hzc, hzt⟩ := exists_centralizer_conj_fin_three hmt (hθ₁_conj mt)
      let h₂ : _root_.Equiv.Perm (Fin 3) := z * h₁
      let θ₂ : M →* _root_.Equiv.Perm (Fin 3) := (MulAut.conj z).toMonoidHom.comp θ₁
      have hθ₂_mc : θ₂ mc = finRotate 3 := by
        change z * θ₁ mc * z⁻¹ = finRotate 3
        rw [hθ₁_mc, hzc]
      have hθ₂_mt : θ₂ mt = (mt : _root_.Equiv.Perm (Fin 3)) := hzt
      refine ⟨h₂⁻¹, fun m ↦ ?_⟩
      suffices hfix : θ₂ m = (m : _root_.Equiv.Perm (Fin 3)) by
        change h₂⁻¹ * (m : _root_.Equiv.Perm (Fin 3)) * (h₂⁻¹)⁻¹ = θ m
        rw [← hfix]
        change (z * h₁)⁻¹ * (z * (h₁ * θ m * h₁⁻¹) * z⁻¹) * ((z * h₁)⁻¹)⁻¹ = θ m
        group
      rcases decomp_of_not_powers_fin_three (mt : _root_.Equiv.Perm (Fin 3))
        (m : _root_.Equiv.Perm (Fin 3)) hmt with hm | hm | hm | hm | hm | hm
      · have hm' : m = 1 := Subtype.ext hm
        rw [hm', map_one]
        rfl
      · have hm' : m = mc := Subtype.ext hm
        rw [hm', hθ₂_mc]
      · have hm' : m = mc⁻¹ := Subtype.ext hm
        rw [hm', map_inv, hθ₂_mc]
        rfl
      · have hm' : m = mt := Subtype.ext hm
        rw [hm', hθ₂_mt]
      · have hm' : m = mc * mt := Subtype.ext hm
        rw [hm', map_mul, hθ₂_mc, hθ₂_mt]
        rfl
      · have hm' : m = mc⁻¹ * mt := Subtype.ext hm
        rw [hm', map_mul, map_inv, hθ₂_mc, hθ₂_mt]
        rfl
  · have hci : (finRotate 3)⁻¹ ∉ M := by
      intro hmem
      have hsq : ((finRotate 3)⁻¹ : _root_.Equiv.Perm (Fin 3)) ^ 2 ∈ M := M.pow_mem hmem 2
      rw [finRotate_three_inv_sq] at hsq
      exact hc hsq
    by_cases hall1 : ∀ m : M, (m : _root_.Equiv.Perm (Fin 3)) = 1
    · refine ⟨1, fun m ↦ ?_⟩
      have hm : m = 1 := Subtype.ext (hall1 m)
      simp [hm]
    · push Not at hall1
      obtain ⟨m₀, hm₀⟩ := hall1
      obtain ⟨h, hh⟩ := isConj_iff.mp (hθ m₀)
      refine ⟨h, fun m ↦ ?_⟩
      by_cases hm1 : (m : _root_.Equiv.Perm (Fin 3)) = 1
      · have hm : m = 1 := Subtype.ext hm1
        simp [hm]
      · have h_eq : (m : _root_.Equiv.Perm (Fin 3)) = (m₀ : _root_.Equiv.Perm (Fin 3)) :=
          eq_of_no_three_cycle_fin_three (m : _root_.Equiv.Perm (Fin 3))
            (m₀ : _root_.Equiv.Perm (Fin 3))
            ⟨hm1, fun h_eq ↦ hc (by rw [← h_eq]; exact m.2),
              fun h_eq ↦ hci (by rw [← h_eq]; exact m.2)⟩
            ⟨hm₀, fun h_eq ↦ hc (by rw [← h_eq]; exact m₀.2),
              fun h_eq ↦ hci (by rw [← h_eq]; exact m₀.2)⟩
            ⟨fun h_eq ↦ hc (by rw [← h_eq]; exact (m * m₀).2),
              fun h_eq ↦ hci (by rw [← h_eq]; exact (m * m₀).2)⟩
        have hm : m = m₀ := Subtype.ext h_eq
        rw [hm, hh]

private lemma pow_val_add_zmod_two {H : Type u} [Group H] {x : H} (hx : x ^ 2 = 1)
    (a b : ZMod 2) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  fin_cases a <;> fin_cases b
  · change x ^ 0 = x ^ 0 * x ^ 0
    simp
  · change x ^ 1 = x ^ 0 * x ^ 1
    simp
  · change x ^ 1 = x ^ 1 * x ^ 0
    simp
  · change x ^ 0 = x ^ 1 * x ^ 1
    rw [pow_zero, pow_one, ← sq, hx]

private def kleinHom {H : Type u} [Group H] (x y : H)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxy : Commute x y) :
    Multiplicative (ZMod 2 × ZMod 2) →* H where
  toFun u := x ^ u.toAdd.1.val * y ^ u.toAdd.2.val
  map_one' := by
    change x ^ 0 * y ^ 0 = 1
    simp
  map_mul' u v := by
    rw [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_val_add_zmod_two hx, pow_val_add_zmod_two hy]
    calc (x ^ u.toAdd.1.val * x ^ v.toAdd.1.val) * (y ^ u.toAdd.2.val * y ^ v.toAdd.2.val)
        = x ^ u.toAdd.1.val * (x ^ v.toAdd.1.val * y ^ u.toAdd.2.val) * y ^ v.toAdd.2.val := by
          group
      _ = x ^ u.toAdd.1.val * (y ^ u.toAdd.2.val * x ^ v.toAdd.1.val) * y ^ v.toAdd.2.val := by
          rw [(hxy.pow_pow v.toAdd.1.val u.toAdd.2.val).eq]
      _ = (x ^ u.toAdd.1.val * y ^ u.toAdd.2.val) * (x ^ v.toAdd.1.val * y ^ v.toAdd.2.val) := by
          group

@[simp]
private lemma kleinHom_apply {H : Type u} [Group H] (x y : H)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxy : Commute x y)
    (u : Multiplicative (ZMod 2 × ZMod 2)) :
    kleinHom x y hx hy hxy u = x ^ u.toAdd.1.val * y ^ u.toAdd.2.val :=
  rfl

/-- Explicit Klein four-group witness in `Equiv.Perm (Fin 4)`: `(a, b) ↦ (0 1)^(a + b)` and
`(a, b) ↦ (0 1)^a (2 3)^b` are generator-conjugate with respect to `{(1, 0), (0, 1)}`, yet have
different kernels and element orders at `(1, 1)` and are therefore not element-conjugate. -/
theorem exists_isGeneratorConjugate_not_isElementConjugate_fin_four :
    ∃ (S : Set (Multiplicative (ZMod 2 × ZMod 2)))
      (φ ψ : Multiplicative (ZMod 2 × ZMod 2) →* _root_.Equiv.Perm (Fin 4)),
      PaperLib.MonoidHom.IsGeneratorConjugate S φ ψ ∧ φ.ker ≠ ψ.ker ∧
        ¬ PaperLib.MonoidHom.IsElementConjugate φ ψ := by
  let u₁₀ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let u₀₁ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  let u₁₁ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 1)
  let a : _root_.Equiv.Perm (Fin 4) := _root_.Equiv.swap 0 1
  let b : _root_.Equiv.Perm (Fin 4) := _root_.Equiv.swap 2 3
  have ha : a ^ 2 = 1 := by ext i; fin_cases i <;> decide
  have hb : b ^ 2 = 1 := by ext i; fin_cases i <;> decide
  have hab : Commute a b := by
    change a * b = b * a
    ext i; fin_cases i <;> decide
  let φ := kleinHom a a ha ha (Commute.refl a)
  let ψ := kleinHom a b ha hb hab
  have hS : Subgroup.closure ({u₁₀, u₀₁} : Set (Multiplicative (ZMod 2 × ZMod 2))) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hmem : ∀ x y : ZMod 2, Multiplicative.ofAdd (x, y) ∈
        Subgroup.closure ({u₁₀, u₀₁} : Set (Multiplicative (ZMod 2 × ZMod 2))) := by
      intro x y
      fin_cases x <;> fin_cases y
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Or.inr rfl)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · change u₁₀ * u₀₁ ∈ _
        exact mul_mem (Subgroup.subset_closure (Or.inl rfl))
          (Subgroup.subset_closure (Or.inr rfl))
    exact hmem u.toAdd.1 u.toAdd.2
  have h1 : φ u₁₁ = 1 := by
    simp only [φ, u₁₁, kleinHom_apply, toAdd_ofAdd, ZMod.val_one, pow_one]
    ext i; fin_cases i <;> decide
  have hψ0 : ψ u₁₁ 0 = 1 := by
    simp only [ψ, u₁₁, kleinHom_apply, toAdd_ofAdd, ZMod.val_one, pow_one,
      _root_.Equiv.Perm.mul_apply, a, b]
    decide
  have h2 : ψ u₁₁ ≠ 1 := fun h ↦ by
    have h0 : ψ u₁₁ 0 = 0 := by simpa using DFunLike.congr_fun h 0
    rw [hψ0] at h0
    exact one_ne_zero h0
  have hnot_elem : ¬ PaperLib.MonoidHom.IsElementConjugate φ ψ := by
    intro hel
    obtain ⟨c, hc⟩ := isConj_iff.mp (hel u₁₁)
    rw [h1, mul_one, mul_inv_cancel] at hc
    exact h2 hc.symm
  have hker : φ.ker ≠ ψ.ker := fun h ↦
    h2 (_root_.MonoidHom.mem_ker.mp (h ▸ _root_.MonoidHom.mem_ker.mpr h1))
  refine ⟨{u₁₀, u₀₁}, φ, ψ, ⟨hS, fun g hg ↦ ?_⟩, hker, hnot_elem⟩
  rcases hg with rfl | rfl
  · refine isConj_iff.mpr ⟨1, ?_⟩
    simp [φ, ψ, u₁₀]
  · refine isConj_iff.mpr ⟨_root_.Equiv.swap 0 2 * _root_.Equiv.swap 1 3, ?_⟩
    simp only [ψ, φ, u₀₁, kleinHom_apply, toAdd_ofAdd, ZMod.val_zero, ZMod.val_one, pow_zero,
      pow_one, one_mul]
    ext i; fin_cases i <;> decide

/-- Explicit Klein four-group witness in `Equiv.Perm (Fin 6)`: the regular action on `{0, 1, 2, 3}`
fixing `{4, 5}` and the three-orbit pairwise-swap action on `{0, 1} ∪ {2, 3} ∪ {4, 5}` are
pointwise element-conjugate (every non-identity element is a double transposition) yet not globally
conjugate (one fixes two points globally while the other has no global fixed point). -/
theorem exists_isElementConjugate_not_isConjugate_fin_six :
    ∃ φ ψ : Multiplicative (ZMod 2 × ZMod 2) →* _root_.Equiv.Perm (Fin 6),
      PaperLib.MonoidHom.IsElementConjugate φ ψ ∧ ¬ PaperLib.MonoidHom.IsConjugate φ ψ := by
  let a : _root_.Equiv.Perm (Fin 6) := _root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3
  let b₁ : _root_.Equiv.Perm (Fin 6) := _root_.Equiv.swap 0 2 * _root_.Equiv.swap 1 3
  let b₂ : _root_.Equiv.Perm (Fin 6) := _root_.Equiv.swap 0 1 * _root_.Equiv.swap 4 5
  have ha : a ^ 2 = 1 := by ext i; fin_cases i <;> decide
  have hb₁ : b₁ ^ 2 = 1 := by ext i; fin_cases i <;> decide
  have hb₂ : b₂ ^ 2 = 1 := by ext i; fin_cases i <;> decide
  have hab₁ : Commute a b₁ := by
    change a * b₁ = b₁ * a
    ext i; fin_cases i <;> decide
  have hab₂ : Commute a b₂ := by
    change a * b₂ = b₂ * a
    ext i; fin_cases i <;> decide
  let φ := kleinHom a b₁ ha hb₁ hab₁
  let ψ := kleinHom a b₂ ha hb₂ hab₂
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro u
    simp only [φ, ψ, kleinHom_apply]
    generalize u.toAdd.1 = u₁
    generalize u.toAdd.2 = u₂
    fin_cases u₁ <;> fin_cases u₂
    · exact IsConj.refl _
    · refine isConj_iff.mpr
        ⟨_root_.Equiv.swap 1 4 * _root_.Equiv.swap 2 4 * _root_.Equiv.swap 3 5, ?_⟩
      ext i; fin_cases i <;> decide
    · exact IsConj.refl _
    · refine isConj_iff.mpr
        ⟨_root_.Equiv.swap 0 2 * _root_.Equiv.swap 1 4 * _root_.Equiv.swap 2 5, ?_⟩
      ext i; fin_cases i <;> decide
  · rintro ⟨h, hh⟩
    let u₁₀ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let u₀₁ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    have hφ₁₀ : (φ u₁₀) 4 = 4 := by
      simp only [φ, u₁₀, kleinHom_apply, toAdd_ofAdd, ZMod.val_one, ZMod.val_zero, pow_one,
        pow_zero, mul_one]
      decide
    have hφ₀₁ : (φ u₀₁) 4 = 4 := by
      simp only [φ, u₀₁, kleinHom_apply, toAdd_ofAdd, ZMod.val_zero, ZMod.val_one, pow_zero,
        pow_one, one_mul]
      decide
    have hψ₁₀ : (ψ u₁₀) (h 4) = h 4 := by
      rw [← hh u₁₀]
      simp [_root_.Equiv.Perm.mul_apply, hφ₁₀]
    have hψ₀₁ : (ψ u₀₁) (h 4) = h 4 := by
      rw [← hh u₀₁]
      simp [_root_.Equiv.Perm.mul_apply, hφ₀₁]
    have hk₁ : a (h 4) = h 4 := by
      simpa only [ψ, u₁₀, kleinHom_apply, toAdd_ofAdd, ZMod.val_one, ZMod.val_zero, pow_one,
        pow_zero, mul_one] using hψ₁₀
    have hk₂ : b₂ (h 4) = h 4 := by
      simpa only [ψ, u₀₁, kleinHom_apply, toAdd_ofAdd, ZMod.val_zero, ZMod.val_one, pow_zero,
        pow_one, one_mul] using hψ₀₁
    generalize h 4 = k at hk₁ hk₂
    fin_cases k <;> simp_all +decide [a, b₂]

/-- The symmetric group `Equiv.Perm (Fin 6)` ($S_6$) is not acceptable. -/
theorem not_isAcceptable_fin_six : ¬ PaperLib.Group.IsAcceptable (_root_.Equiv.Perm (Fin 6)) := by
  intro hAcc
  obtain ⟨φ, ψ, hel, hnot⟩ := exists_isElementConjugate_not_isConjugate_fin_six
  exact hnot (hAcc _ φ ψ hel)

end PaperLib.Equiv.Perm
