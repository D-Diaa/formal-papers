/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Idempotents.Lifting

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Idempotents.Basic
import TauCeti.CategoryTheory.Idempotents.Split
import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Split Idempotent Families and Biproduct Decompositions

This module develops the categorical splitting theory of indexed idempotent endomorphism families
on top of `Mathlib`, `TauCeti`, and `PaperLib.CategoryTheory.Idempotents.Lifting`. In a
preadditive category, we extend `TauCeti`'s endomorphism ring isomorphism
`CategoryTheory.Iso.endRingEquiv` with reflexivity, symmetry, transitivity, and
multiplicative-coercion simp lemmas, pull back orthogonal and complete orthogonal idempotent
families along ring isomorphisms `End E ≃+* R`, and form disjoint-union orthogonal idempotent
families in product semirings. For an arbitrary category `C`, we define `SplitIdempotentFamily`
together with summand retracts, the canonical Karoubi comparison isomorphism
`SplitIdempotentFamily.toKaroubiSummandIso`, and existence in idempotent-complete categories; in
preadditive categories, we identify summand endomorphism rings with Peirce corners via
`SplitIdempotentFamily.summandEndRingEquivCorner` (bridged directly to
`CategoryTheory.Idempotents.Karoubi.endRingEquivCorner` and matching
`IsIdempotentElem.endRingEquivCorner`), split pairwise sums via
`TauCeti.exists_split_add_of_comp_eq_zero`, and assemble finite complete orthogonal splittings into
bilimit bicones and canonical biproduct isomorphisms `E ≅ ⨁ S.summand`.

All results in this module rely solely on standard Lean axioms.

## Main definitions

- `OrthogonalIdempotents.prodFamily`: disjoint-union idempotent family $c_1 \boxplus c_2$ on
  $J_1 \oplus J_2 \to R_1 \times R_2$.
- `CategoryTheory.SplitIdempotentFamily`: categorical splitting $(S_i, \iota_i, \pi_i)_{i \in J}$
  of an endomorphism family $e : J \to \mathrm{End}_C(E)$.
- `CategoryTheory.SplitIdempotentFamily.retract`,
  `CategoryTheory.SplitIdempotentFamily.toKaroubiSummandIso`: summand retracts and canonical
  Karoubi envelope comparison isomorphisms $\iota_C(S_i) \cong (E, e_i)$.
- `CompleteOrthogonalIdempotents.pullbackEndFamily`: pullback of an indexed family along a ring
  isomorphism `End E ≃+* R`.
- `CategoryTheory.biproductProjector`, `CategoryTheory.SplitIdempotentFamily.ofBiproduct`:
  coordinate projectors of a biproduct and their canonical splitting.
- `CategoryTheory.SplitIdempotentFamily.summandEndRingEquivCorner`,
  `CategoryTheory.SplitIdempotentFamily.endRingEquivCorner`: Karoubi-bridged Peirce corner ring
  isomorphisms $\mathrm{End}_C(S_i) \simeq+* e_i\,\mathrm{End}_C(E)\,e_i$.
- `CategoryTheory.SplitIdempotentFamily.bicone`,
  `CategoryTheory.SplitIdempotentFamily.isBilimit`,
  `CategoryTheory.SplitIdempotentFamily.biproductIso`: associated bicone, bilimit certificate, and
  canonical biproduct isomorphism $E \cong \bigoplus S_i$.

## Main results

- `CategoryTheory.Iso.endRingEquiv_refl`, `CategoryTheory.Iso.endRingEquiv_symm`,
  `CategoryTheory.Iso.endRingEquiv_trans`, `CategoryTheory.Iso.endRingEquiv_toMulEquiv`:
  functoriality and multiplicative compatibility of `CategoryTheory.Iso.endRingEquiv`.
- `CompleteOrthogonalIdempotents.orthogonalIdempotents_pullbackEndFamily`,
  `CompleteOrthogonalIdempotents.completeOrthogonalIdempotents_pullbackEndFamily`,
  `OrthogonalIdempotents.isIdempotentElem_add`, `OrthogonalIdempotents.prod`,
  `CompleteOrthogonalIdempotents.prod`: preservation of orthogonal and complete orthogonal
  idempotent families under pullback, pairwise disjoint sums, and product semirings.
- `CategoryTheory.IsIdempotentComplete.exists_splitIdempotentFamily`: existence of a splitting for
  any family of idempotent endomorphisms in an idempotent-complete category.
- `CategoryTheory.SplitIdempotentFamily.exists_split_add`,
  `CategoryTheory.SplitIdempotentFamily.hasBiproduct`: canonical binary biproduct splittings of
  pairwise sums and existence of finite biproducts of summands.

## References

- F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Cambridge
  University Press, 1994, doi:10.1017/cbo9780511525858.
- F. Borceux and D. Dejean, *Cauchy completion in category theory*, Cahiers Topol. Géom. Différ.
  Catég. 27 (1986), 133–146.
- P. Balmer and M. Schlichting, *Idempotent completion of triangulated categories*, J. Algebra 236
  (2001), 819–834, doi:10.1006/jabr.2000.8529.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136.
-/

public section

section ProductIdempotentFamilies

namespace OrthogonalIdempotents

/-- Given families $c_1 : J_1 \to R_1$ and $c_2 : J_2 \to R_2$ in types with zero, their product
family $c_1 \boxplus c_2 : J_1 \oplus J_2 \to R_1 \times R_2$ sends $\mathrm{inl}(i)$ to
$(c_1(i), 0)$ and $\mathrm{inr}(j)$ to $(0, c_2(j))$. -/
@[expose]
def prodFamily {R₁ R₂ : Type*} [Zero R₁] [Zero R₂]
    {J₁ J₂ : Type*} (c₁ : J₁ → R₁) (c₂ : J₂ → R₂) :
    J₁ ⊕ J₂ → R₁ × R₂
  | Sum.inl i => (c₁ i, 0)
  | Sum.inr j => (0, c₂ j)

/-- Explicit `Sum.elim` formula for `OrthogonalIdempotents.prodFamily`. -/
lemma prodFamily_def {R₁ R₂ : Type*} [Zero R₁] [Zero R₂]
    {J₁ J₂ : Type*} (c₁ : J₁ → R₁) (c₂ : J₂ → R₂) :
    prodFamily c₁ c₂ =
      Sum.elim (fun i ↦ (c₁ i, 0)) (fun j ↦ (0, c₂ j)) :=
  funext fun x ↦ by cases x <;> rfl

/-- Left-summand evaluation of `OrthogonalIdempotents.prodFamily` at `Sum.inl i`. -/
@[simp, grind =]
lemma prodFamily_inl {R₁ R₂ : Type*} [Zero R₁] [Zero R₂]
    {J₁ J₂ : Type*} (c₁ : J₁ → R₁) (c₂ : J₂ → R₂) (i : J₁) :
    prodFamily c₁ c₂ (Sum.inl i) = (c₁ i, 0) :=
  rfl

/-- Right-summand evaluation of `OrthogonalIdempotents.prodFamily` at `Sum.inr j`. -/
@[simp, grind =]
lemma prodFamily_inr {R₁ R₂ : Type*} [Zero R₁] [Zero R₂]
    {J₁ J₂ : Type*} (c₁ : J₁ → R₁) (c₂ : J₂ → R₂) (j : J₂) :
    prodFamily c₁ c₂ (Sum.inr j) = (0, c₂ j) :=
  rfl

/-- For any distinct indices $i \neq j$ in an orthogonal idempotent family $c : J \to R$ in a
semiring $R$, the sum $c_i + c_j$ is an idempotent element of $R$. -/
theorem isIdempotentElem_add {R : Type*} [Semiring R] {J : Type*}
    {c : J → R} (hc : OrthogonalIdempotents c) {i j : J} (hij : i ≠ j) :
    IsIdempotentElem (c i + c j) := by
  rw [IsIdempotentElem, add_mul, mul_add, mul_add, (hc.idem i).eq, (hc.idem j).eq,
    hc.ortho hij, hc.ortho hij.symm, add_zero, zero_add]

/-- Combining two orthogonal idempotent families $c_1 : J_1 \to R_1$ and $c_2 : J_2 \to R_2$ in
semirings $R_1$ and $R_2$ via `OrthogonalIdempotents.prodFamily` yields an orthogonal idempotent
family in the product semiring $R_1 \times R_2$. -/
theorem prod {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {J₁ J₂ : Type*} {c₁ : J₁ → R₁} {c₂ : J₂ → R₂}
    (hc₁ : OrthogonalIdempotents c₁) (hc₂ : OrthogonalIdempotents c₂) :
    OrthogonalIdempotents (prodFamily c₁ c₂) where
  idem := by
    rintro (i | j)
    · rw [IsIdempotentElem]
      ext <;> simp [(hc₁.idem i).eq]
    · rw [IsIdempotentElem]
      ext <;> simp [(hc₂.idem j).eq]
  ortho := by
    rintro (i₁ | j₁) (i₂ | j₂) hne
    · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
      ext <;> simp [hc₁.ortho hi]
    · ext <;> simp
    · ext <;> simp
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
      ext <;> simp [hc₂.ortho hj]

end OrthogonalIdempotents

/-- Combining two complete orthogonal idempotent families $c_1 : J_1 \to R_1$ and
$c_2 : J_2 \to R_2$ in semirings $R_1$ and $R_2$ via `OrthogonalIdempotents.prodFamily` yields a
complete orthogonal idempotent family in $R_1 \times R_2$. -/
theorem CompleteOrthogonalIdempotents.prod {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → R₁} {c₂ : J₂ → R₂}
    (hc₁ : CompleteOrthogonalIdempotents c₁) (hc₂ : CompleteOrthogonalIdempotents c₂) :
    CompleteOrthogonalIdempotents (OrthogonalIdempotents.prodFamily c₁ c₂) where
  __ := hc₁.toOrthogonalIdempotents.prod hc₂.toOrthogonalIdempotents
  complete := by
    rw [Fintype.sum_sum_type]
    ext
    · simp [Prod.fst_sum, hc₁.complete]
    · simp [Prod.snd_sum, hc₂.complete]

end ProductIdempotentFamilies

section SplitIdempotentCore

universe v u

variable {C : Type u} [CategoryTheory.Category.{v} C]

namespace CategoryTheory

/-- A categorical splitting of a family of endomorphisms $e : J \to \mathrm{End}_C(E)$ on an object
$E \in C$, assigning to each $i \in J$ a summand object $S_i \in C$, a split monomorphism
$\iota_i : S_i \to E$, and a split epimorphism $\pi_i : E \to S_i$ satisfying
$\iota_i \gg \pi_i = \mathrm{id}_{S_i}$ and $\pi_i \gg \iota_i = e_i$. -/
@[ext]
structure SplitIdempotentFamily {J : Type*} {E : C} (e : J → End E) where
  /-- The $i$-th summand object $S_i \in C$ splitting the endomorphism $e_i$. -/
  summand : J → C
  /-- The inclusion morphism $\iota_i : S_i \to E$ for each $i \in J$. -/
  ι : ∀ i : J, summand i ⟶ E
  /-- The projection morphism $\pi_i : E \to S_i$ for each $i \in J$. -/
  π : ∀ i : J, E ⟶ summand i
  /-- The retraction identity $\iota_i \gg \pi_i = \mathrm{id}_{S_i}$ for every $i \in J$. -/
  ι_π_self : ∀ i : J, ι i ≫ π i = 𝟙 (summand i) := by cat_disch
  /-- The projector factorization $\pi_i \gg \iota_i = e_i$ for every $i \in J$. -/
  π_ι_eq : ∀ i : J, π i ≫ ι i = (e i).asHom := by cat_disch

namespace SplitIdempotentFamily

attribute [reassoc (attr := simp), grind =] ι_π_self
attribute [simp, grind =] π_ι_eq

variable {J : Type*} {E : C} {e : J → End E} (S : SplitIdempotentFamily e)

@[simp]
lemma mk_summand (summand : J → C) (ι : ∀ i, summand i ⟶ E) (π : ∀ i, E ⟶ summand i)
    (h₁ : ∀ i, ι i ≫ π i = 𝟙 (summand i)) (h₂ : ∀ i, π i ≫ ι i = (e i).asHom) :
    (SplitIdempotentFamily.mk summand ι π h₁ h₂).summand = summand :=
  rfl

@[simp]
lemma mk_ι (summand : J → C) (ι : ∀ i, summand i ⟶ E) (π : ∀ i, E ⟶ summand i)
    (h₁ : ∀ i, ι i ≫ π i = 𝟙 (summand i)) (h₂ : ∀ i, π i ≫ ι i = (e i).asHom) (i : J) :
    (SplitIdempotentFamily.mk summand ι π h₁ h₂).ι i = ι i :=
  rfl

@[simp]
lemma mk_π (summand : J → C) (ι : ∀ i, summand i ⟶ E) (π : ∀ i, E ⟶ summand i)
    (h₁ : ∀ i, ι i ≫ π i = 𝟙 (summand i)) (h₂ : ∀ i, π i ≫ ι i = (e i).asHom) (i : J) :
    (SplitIdempotentFamily.mk summand ι π h₁ h₂).π i = π i :=
  rfl

/-- Each summand $S_i$ in a `SplitIdempotentFamily` is canonically a retract of $E$ via $\iota_i$
and $\pi_i$. -/
@[expose, simps]
def retract (i : J) : Retract (S.summand i) E where
  i := S.ι i
  r := S.π i
  retract := S.ι_π_self i

/-- Explicit structure unfolding of `SplitIdempotentFamily.retract`. -/
lemma retract_def (i : J) :
    S.retract i = { i := S.ι i, r := S.π i, retract := S.ι_π_self i } :=
  rfl

include S in
/-- Every endomorphism $e_i$ admitting a splitting in `SplitIdempotentFamily` is idempotent in
$\mathrm{End}_C(E)$. -/
lemma isIdempotentElem (i : J) : IsIdempotentElem (e i) := by
  refine End.ext ?_
  calc
    (e i * e i).asHom
      = (S.π i ≫ S.ι i) ≫ S.π i ≫ S.ι i := by rw [End.mul_asHom, S.π_ι_eq]
    _ = S.π i ≫ (S.ι i ≫ S.π i) ≫ S.ι i := by simp only [Category.assoc]
    _ = (e i).asHom := by rw [S.ι_π_self, Category.id_comp, S.π_ι_eq]

/-- Canonical isomorphism $\iota_C(S_i) \cong (E, e_i)$ in the Karoubi envelope $\mathrm{Kar}(C)$
identifying the embedded $i$-th summand with the formal direct factor `Karoubi.ofEnd` via the
inclusion $\iota_i$ and projection $\pi_i$. -/
@[expose]
def toKaroubiSummandIso (i : J) :
    (Idempotents.toKaroubi C).obj (S.summand i) ≅
      Idempotents.Karoubi.ofEnd (S.isIdempotentElem i) where
  hom :=
    { f := S.ι i
      comm := by
        change 𝟙 (S.summand i) ≫ S.ι i ≫ (e i).asHom = S.ι i
        rw [Category.id_comp, ← S.π_ι_eq i, ← Category.assoc, S.ι_π_self i, Category.id_comp] }
  inv :=
    { f := S.π i
      comm := by
        change (e i).asHom ≫ S.π i ≫ 𝟙 (S.summand i) = S.π i
        rw [Category.comp_id, ← S.π_ι_eq i, Category.assoc, S.ι_π_self i, Category.comp_id] }
  hom_inv_id := by
    apply Idempotents.Karoubi.hom_ext
    simp
  inv_hom_id := by
    apply Idempotents.Karoubi.hom_ext
    simp

/-- Underlying morphism in $C$ of the forward map of `S.toKaroubiSummandIso i` is $\iota_i$. -/
@[simp, grind =]
lemma toKaroubiSummandIso_hom_f (i : J) : (S.toKaroubiSummandIso i).hom.f = S.ι i :=
  rfl

/-- Underlying morphism in $C$ of the inverse map of `S.toKaroubiSummandIso i` is $\pi_i$. -/
@[simp, grind =]
lemma toKaroubiSummandIso_inv_f (i : J) : (S.toKaroubiSummandIso i).inv.f = S.π i :=
  rfl

end SplitIdempotentFamily

/-- In an idempotent-complete category $C$, every family of idempotent endomorphisms
$e : J \to \mathrm{End}_C(E)$ admits a categorical splitting `SplitIdempotentFamily e`. -/
theorem IsIdempotentComplete.exists_splitIdempotentFamily [IsIdempotentComplete C]
    {J : Type*} {E : C} (e : J → End E) (he : ∀ i : J, IsIdempotentElem (e i)) :
    Nonempty (SplitIdempotentFamily e) := by
  have hsplit : ∀ i : J, ∃ (Y : C) (ι : Y ⟶ E) (π : E ⟶ Y),
      ι ≫ π = 𝟙 Y ∧ π ≫ ι = (e i).asHom := fun i ↦
    IsIdempotentComplete.idempotents_split E (e i).asHom
      (by simpa only [← End.mul_asHom] using congrArg End.asHom (he i).eq)
  choose summand ι π hιπ hπι using hsplit
  exact ⟨{ summand := summand, ι := ι, π := π, ι_π_self := hιπ, π_ι_eq := hπι }⟩

end CategoryTheory

end SplitIdempotentCore

section PreadditiveEndAndBiproduct

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace CategoryTheory.Iso

/-- Conjugation of endomorphisms by the identity isomorphism is the identity ring equivalence. -/
@[scoped simp]
theorem endRingEquiv_refl (X : C) :
    (Iso.refl X).endRingEquiv = RingEquiv.refl (End X) := by
  refine RingEquiv.ext fun f ↦ End.ext ?_
  simp

/-- The inverse of the endomorphism ring isomorphism induced by $\varphi : X \cong Y$ is the
endomorphism ring isomorphism induced by $\varphi^{-1} : Y \cong X$. -/
@[scoped simp]
theorem endRingEquiv_symm {X Y : C} (φ : X ≅ Y) :
    φ.endRingEquiv.symm = φ.symm.endRingEquiv := by
  refine RingEquiv.ext fun g ↦ φ.endRingEquiv.injective (End.ext ?_)
  simp

/-- The inverse of `φ.endRingEquiv` conjugates an endomorphism of $Y$ by $\varphi^{-1}$. -/
theorem endRingEquiv_symm_apply_asHom {X Y : C} (φ : X ≅ Y) (g : End Y) :
    (φ.endRingEquiv.symm g).asHom = φ.hom ≫ g.asHom ≫ φ.inv := by
  simp [endRingEquiv_symm]

/-- Endomorphism ring conjugation commutes with composition of isomorphisms. -/
@[scoped simp]
theorem endRingEquiv_trans {X Y Z : C} (φ : X ≅ Y) (ψ : Y ≅ Z) :
    (φ ≪≫ ψ).endRingEquiv = φ.endRingEquiv.trans ψ.endRingEquiv := by
  refine RingEquiv.ext fun f ↦ End.ext ?_
  simp

/-- Forgetting addition on `φ.endRingEquiv` recovers the multiplicative conjugation `φ.conj`. -/
@[scoped simp]
theorem endRingEquiv_toMulEquiv {X Y : C} (φ : X ≅ Y) :
    (φ.endRingEquiv : End X ≃* End Y) = φ.conj := by
  refine MulEquiv.ext fun f ↦ End.ext ?_
  simp

end CategoryTheory.Iso

/-- Pulling back an indexed family $c : J \to R$ along a ring isomorphism
$\Phi : \mathrm{End}_C(E) \simeq+* R$ produces the endomorphism family
$i \mapsto \Phi^{-1}(c_i) \in \mathrm{End}_C(E)$. -/
@[expose]
def CompleteOrthogonalIdempotents.pullbackEndFamily {R : Type*} [Semiring R] {J : Type*}
    (c : J → R) {E : C} (Φ : End E ≃+* R) (i : J) : End E :=
  Φ.symm (c i)

/-- Function-level formula for `CompleteOrthogonalIdempotents.pullbackEndFamily`. -/
lemma CompleteOrthogonalIdempotents.pullbackEndFamily_def {R : Type*} [Semiring R] {J : Type*}
    (c : J → R) {E : C} (Φ : End E ≃+* R) :
    CompleteOrthogonalIdempotents.pullbackEndFamily c Φ = fun i ↦ Φ.symm (c i) :=
  rfl

/-- Pointwise evaluation of `CompleteOrthogonalIdempotents.pullbackEndFamily` at `i`. -/
@[simp, grind =]
lemma CompleteOrthogonalIdempotents.pullbackEndFamily_apply {R : Type*} [Semiring R] {J : Type*}
    (c : J → R) {E : C} (Φ : End E ≃+* R) (i : J) :
    CompleteOrthogonalIdempotents.pullbackEndFamily c Φ i = Φ.symm (c i) :=
  rfl

/-- Underlying morphism of the $i$-th pulled-back endomorphism $\Phi^{-1}(c_i)$. -/
lemma CompleteOrthogonalIdempotents.pullbackEndFamily_asHom {R : Type*} [Semiring R] {J : Type*}
    (c : J → R) {E : C} (Φ : End E ≃+* R) (i : J) :
    (CompleteOrthogonalIdempotents.pullbackEndFamily c Φ i).asHom = (Φ.symm (c i)).asHom :=
  rfl

/-- Pulling back an orthogonal idempotent family $c : J \to R$ along a ring isomorphism
$\Phi : \mathrm{End}_C(E) \simeq+* R$ yields an orthogonal idempotent family in
$\mathrm{End}_C(E)$. -/
theorem CompleteOrthogonalIdempotents.orthogonalIdempotents_pullbackEndFamily
    {R : Type*} [Semiring R] {J : Type*} {c : J → R}
    (hc : OrthogonalIdempotents c) {E : C} (Φ : End E ≃+* R) :
    OrthogonalIdempotents (CompleteOrthogonalIdempotents.pullbackEndFamily c Φ) :=
  hc.map Φ.symm.toRingHom

/-- Pulling back a complete orthogonal idempotent family $c : J \to R$ along a ring isomorphism
$\Phi : \mathrm{End}_C(E) \simeq+* R$ yields a complete orthogonal idempotent family in
$\mathrm{End}_C(E)$. -/
theorem CompleteOrthogonalIdempotents.completeOrthogonalIdempotents_pullbackEndFamily
    {R : Type*} [Semiring R] {J : Type*} [Fintype J] {c : J → R}
    (hc : CompleteOrthogonalIdempotents c) {E : C} (Φ : End E ≃+* R) :
    CompleteOrthogonalIdempotents (CompleteOrthogonalIdempotents.pullbackEndFamily c Φ) :=
  hc.map Φ.symm.toRingHom

/-- Each pulled-back endomorphism $\Phi^{-1}(c_i)$ of an orthogonal idempotent family is idempotent
under categorical composition. -/
lemma CompleteOrthogonalIdempotents.pullbackEndFamily_idem
    {R : Type*} [Semiring R] {J : Type*} {c : J → R}
    (hc : OrthogonalIdempotents c) {E : C} (Φ : End E ≃+* R) (i : J) :
    (CompleteOrthogonalIdempotents.pullbackEndFamily c Φ i).asHom ≫
      (CompleteOrthogonalIdempotents.pullbackEndFamily c Φ i).asHom =
      (CompleteOrthogonalIdempotents.pullbackEndFamily c Φ i).asHom := by
  simpa only [← End.mul_asHom] using
    congrArg End.asHom
      ((CompleteOrthogonalIdempotents.orthogonalIdempotents_pullbackEndFamily hc Φ).idem i).eq

/-- Distinct pulled-back endomorphisms of an orthogonal idempotent family compose to $0$ in $C$. -/
lemma CompleteOrthogonalIdempotents.pullbackEndFamily_ortho
    {R : Type*} [Semiring R] {J : Type*} {c : J → R}
    (hc : OrthogonalIdempotents c) {E : C} (Φ : End E ≃+* R) {i j : J} (hij : i ≠ j) :
    (CompleteOrthogonalIdempotents.pullbackEndFamily c Φ i).asHom ≫
      (CompleteOrthogonalIdempotents.pullbackEndFamily c Φ j).asHom = 0 := by
  simpa only [← End.mul_asHom, End.zero_asHom] using
    congrArg End.asHom
      ((CompleteOrthogonalIdempotents.orthogonalIdempotents_pullbackEndFamily hc Φ).ortho
        hij.symm)

/-- For a finite index type $J$, the pulled-back endomorphisms of a complete orthogonal idempotent
family sum to $\mathrm{id}_E$ in $C$. -/
lemma CompleteOrthogonalIdempotents.sum_pullbackEndFamily_asHom
    {R : Type*} [Semiring R] {J : Type*} [Fintype J] {c : J → R}
    (hc : CompleteOrthogonalIdempotents c) {E : C} (Φ : End E ≃+* R) :
    ∑ i : J, (CompleteOrthogonalIdempotents.pullbackEndFamily c Φ i).asHom = 𝟙 E := by
  simpa only [End.sum_asHom, End.one_asHom] using
    congrArg End.asHom (hc.completeOrthogonalIdempotents_pullbackEndFamily Φ).complete

namespace CategoryTheory

/-- The $i$-th coordinate projector
$\mathrm{pr}_i \gg \mathrm{in}_i \in \mathrm{End}_C(\bigoplus F)$ of a biproduct
$\bigoplus_{i \in J} F(i)$ in a preadditive category $C$. -/
@[expose]
noncomputable def biproductProjector {J : Type*} (F : J → C) [HasBiproduct F] (i : J) :
    End (⨁ F) :=
  End.of (biproduct.π F i ≫ biproduct.ι F i)

/-- Definitional unfolding of `biproductProjector`. -/
lemma biproductProjector_def {J : Type*} (F : J → C) [HasBiproduct F] :
    biproductProjector F = fun i ↦ End.of (biproduct.π F i ≫ biproduct.ι F i) :=
  rfl

/-- Underlying morphism of the $i$-th coordinate projector `biproductProjector F i`. -/
@[simp, grind =]
lemma biproductProjector_asHom {J : Type*} (F : J → C) [HasBiproduct F] (i : J) :
    (biproductProjector F i).asHom = biproduct.π F i ≫ biproduct.ι F i :=
  rfl

/-- For an arbitrary index type $J$, the coordinate projectors of a biproduct
$\bigoplus_{i \in J} F(i)$ form a family of pairwise orthogonal idempotents in
$\mathrm{End}_C(\bigoplus F)$. -/
theorem orthogonalIdempotents_biproductProjector {J : Type*} (F : J → C) [HasBiproduct F] :
    OrthogonalIdempotents (biproductProjector F) where
  idem i := by
    rw [IsIdempotentElem]
    ext
    simp
  ortho i j hij := by
    ext
    simp [biproduct.ι_π_ne_assoc F hij.symm]

/-- For a finite index type $J$, the coordinate projectors of a biproduct
$\bigoplus_{i \in J} F(i)$ form a complete orthogonal idempotent family in
$\mathrm{End}_C(\bigoplus F)$. -/
theorem completeOrthogonalIdempotents_biproductProjector
    {J : Type*} [Fintype J] (F : J → C) [HasBiproduct F] :
    CompleteOrthogonalIdempotents (biproductProjector F) where
  __ := orthogonalIdempotents_biproductProjector F
  complete := by
    ext
    simp

namespace SplitIdempotentFamily

/-- Given any biproduct $\bigoplus_{i \in J} F(i)$ in a preadditive category $C$, the canonical
biproduct inclusions and projections form a `SplitIdempotentFamily` for `biproductProjector F`. -/
@[expose, simps]
noncomputable def ofBiproduct {J : Type*} (F : J → C) [HasBiproduct F] :
    SplitIdempotentFamily (biproductProjector F) where
  summand := F
  ι := biproduct.ι F
  π := biproduct.π F
  ι_π_self := biproduct.ι_π_self F
  π_ι_eq _ := rfl

/-- Explicit structure unfolding of `SplitIdempotentFamily.ofBiproduct`. -/
lemma ofBiproduct_def {J : Type*} (F : J → C) [HasBiproduct F] :
    ofBiproduct F =
      { summand := F
        ι := biproduct.ι F
        π := biproduct.π F
        ι_π_self := biproduct.ι_π_self F
        π_ι_eq := fun _ ↦ rfl } :=
  rfl

section GeneralPreadditive

variable {J : Type*} {E : C} {e : J → End E} (S : SplitIdempotentFamily e)

/-- Ring isomorphism identifying the endomorphism ring of the $i$-th summand $S_i$ with the Peirce
corner $e_i \mathrm{End}_C(E) e_i$, obtained by transporting
`CategoryTheory.Idempotents.Karoubi.endRingEquivCorner` along the Karoubi embedding
`Idempotents.toKaroubiEndRingEquiv` and the canonical isomorphism `S.toKaroubiSummandIso i`. -/
@[expose]
noncomputable def summandEndRingEquivCorner (i : J) :
    End (S.summand i) ≃+* (S.isIdempotentElem i).Corner :=
  ((Idempotents.toKaroubiEndRingEquiv (S.summand i)).trans
    (S.toKaroubiSummandIso i).endRingEquiv).trans
    (Idempotents.Karoubi.endRingEquivCorner
      (Idempotents.Karoubi.ofEnd (S.isIdempotentElem i)))

/-- Definitional factorization of `SplitIdempotentFamily.summandEndRingEquivCorner` through
`CategoryTheory.Idempotents.Karoubi.endRingEquivCorner`. -/
lemma summandEndRingEquivCorner_def (i : J) :
    S.summandEndRingEquivCorner i =
      ((Idempotents.toKaroubiEndRingEquiv (S.summand i)).trans
        (S.toKaroubiSummandIso i).endRingEquiv).trans
        (Idempotents.Karoubi.endRingEquivCorner
          (Idempotents.Karoubi.ofEnd (S.isIdempotentElem i))) :=
  rfl

/-- Applying `S.summandEndRingEquivCorner i` sends $g \in \mathrm{End}_C(S_i)$ to
$\pi_i \gg g \gg \iota_i$. -/
@[simp, grind =]
lemma summandEndRingEquivCorner_apply_val_asHom (i : J) (g : End (S.summand i)) :
    (S.summandEndRingEquivCorner i g).1.asHom = S.π i ≫ g.asHom ≫ S.ι i := by
  rw [summandEndRingEquivCorner_def, RingEquiv.trans_apply, RingEquiv.trans_apply,
    Idempotents.Karoubi.endRingEquivCorner_apply_val_asHom,
    Iso.endRingEquiv_apply_asHom, Idempotents.Karoubi.comp_f, Idempotents.Karoubi.comp_f,
    Idempotents.toKaroubiEndRingEquiv_apply_asHom, Idempotents.toKaroubi_map_f,
    S.toKaroubiSummandIso_inv_f, S.toKaroubiSummandIso_hom_f]

/-- The Karoubi-bridged equivalence `S.summandEndRingEquivCorner i` agrees with the direct
Peirce corner isomorphism `IsIdempotentElem.endRingEquivCorner` in $C$. -/
lemma summandEndRingEquivCorner_eq_isIdempotentElem (i : J) :
    S.summandEndRingEquivCorner i =
      (S.isIdempotentElem i).endRingEquivCorner (S.ι i) (S.π i) (S.ι_π_self i) (S.π_ι_eq i) := by
  refine RingEquiv.ext fun g ↦ Subtype.ext (End.ext ?_)
  rw [summandEndRingEquivCorner_apply_val_asHom,
    IsIdempotentElem.endRingEquivCorner_apply_val_asHom]

/-- Applying `(S.summandEndRingEquivCorner i).symm` sends a corner element $c$ to
$\iota_i \gg c \gg \pi_i$. -/
@[simp, grind =]
lemma summandEndRingEquivCorner_symm_apply_asHom (i : J) (c : (S.isIdempotentElem i).Corner) :
    ((S.summandEndRingEquivCorner i).symm c).asHom = S.ι i ≫ c.1.asHom ≫ S.π i := by
  rw [summandEndRingEquivCorner_eq_isIdempotentElem,
    IsIdempotentElem.endRingEquivCorner_symm_apply_asHom]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `SplitIdempotentFamily.summandEndRingEquivCorner`,
bridged to `CategoryTheory.Idempotents.Karoubi.endRingEquivCorner`. -/
noncomputable abbrev endRingEquivCorner (i : J) :
    End (S.summand i) ≃+* (S.isIdempotentElem i).Corner :=
  S.summandEndRingEquivCorner i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility characterization of `SplitIdempotentFamily.endRingEquivCorner` via
`IsIdempotentElem.endRingEquivCorner`. -/
lemma endRingEquivCorner_def (i : J) :
    S.endRingEquivCorner i =
      (S.isIdempotentElem i).endRingEquivCorner (S.ι i) (S.π i) (S.ι_π_self i) (S.π_ι_eq i) :=
  S.summandEndRingEquivCorner_eq_isIdempotentElem i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Applying `S.endRingEquivCorner i` sends $g \in \mathrm{End}_C(S_i)$ to
$\pi_i \gg g \gg \iota_i$. -/
lemma endRingEquivCorner_apply_val_asHom (i : J) (g : End (S.summand i)) :
    (S.endRingEquivCorner i g).1.asHom = S.π i ≫ g.asHom ≫ S.ι i :=
  S.summandEndRingEquivCorner_apply_val_asHom i g

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Applying `(S.endRingEquivCorner i).symm` sends a corner element $c$ to
$\iota_i \gg c \gg \pi_i$. -/
lemma endRingEquivCorner_symm_apply_asHom (i : J) (c : (S.isIdempotentElem i).Corner) :
    ((S.endRingEquivCorner i).symm c).asHom = S.ι i ≫ c.1.asHom ≫ S.π i :=
  S.summandEndRingEquivCorner_symm_apply_asHom i c

/-- When the endomorphism family $e : J \to \mathrm{End}_C(E)$ is pairwise orthogonal, the
inclusions and projections of `S` satisfy $\iota_i \gg \pi_j = 0$ for $i \neq j$. -/
lemma ι_π_ne (he : OrthogonalIdempotents e) {i j : J} (hij : i ≠ j) :
    S.ι i ≫ S.π j = 0 := by
  have hortho : (e i).asHom ≫ (e j).asHom = 0 := by
    simpa only [← End.mul_asHom, End.zero_asHom] using congrArg End.asHom (he.ortho hij.symm)
  calc
    S.ι i ≫ S.π j
      = (S.ι i ≫ S.π i) ≫ S.ι i ≫ (S.π j ≫ S.ι j) ≫ S.π j := by
        rw [S.ι_π_self i, Category.id_comp, Category.assoc (S.π j),
          S.ι_π_self j, Category.comp_id]
    _ = S.ι i ≫ ((e i).asHom ≫ (e j).asHom) ≫ S.π j := by
        simp only [Category.assoc]
        rw [← Category.assoc (S.π i), S.π_ι_eq i, ← Category.assoc (S.π j), S.π_ι_eq j]
    _ = 0 := by
        rw [hortho, zero_comp, comp_zero]

/-- For distinct indices $i \neq j$ of an orthogonal idempotent family
$e : J \to \mathrm{End}_C(E)$ admitting a splitting `S` in a preadditive category with binary
biproducts, the inclusion $u = \mathrm{desc}(\iota_i, \iota_j) : S_i \oplus S_j \to E$ and
projection $v = \mathrm{lift}(\pi_i, \pi_j) : E \to S_i \oplus S_j$ satisfy the retraction
identity $u \gg v = \mathrm{id}_{S_i \oplus S_j}$. -/
@[reassoc]
lemma desc_ι_lift_π [HasBinaryBiproducts C] (he : OrthogonalIdempotents e)
    {i j : J} (hij : i ≠ j) :
    biprod.desc (S.ι i) (S.ι j) ≫ biprod.lift (S.π i) (S.π j) =
      𝟙 (S.summand i ⊞ S.summand j) := by
  ext <;> simp [S.ι_π_ne he hij, S.ι_π_ne he hij.symm]

/-- In a preadditive category with binary biproducts, for any indices $i, j \in J$ of an
endomorphism family $e : J \to \mathrm{End}_C(E)$ admitting a splitting `S`, composing the
projection $\mathrm{lift}(\pi_i, \pi_j) : E \to S_i \oplus S_j$ with the inclusion
$\mathrm{desc}(\iota_i, \iota_j) : S_i \oplus S_j \to E$ yields $e_i + e_j$. -/
@[reassoc]
lemma lift_π_desc_ι [HasBinaryBiproducts C] (i j : J) :
    biprod.lift (S.π i) (S.π j) ≫ biprod.desc (S.ι i) (S.ι j) = (e i + e j).asHom := by
  simp

include S in
/-- In a preadditive category with binary biproducts, for any distinct indices $i \neq j$ in an
orthogonal idempotent family admitting a splitting `S`, the sum $e_i + e_j$ splits in $C$. -/
theorem exists_split_add [HasBinaryBiproducts C] (he : OrthogonalIdempotents e)
    {i j : J} (hij : i ≠ j) :
    ∃ (Y : C) (ι : Y ⟶ E) (π : E ⟶ Y),
      ι ≫ π = 𝟙 Y ∧ π ≫ ι = (e i + e j).asHom := by
  rw [End.add_asHom]
  refine TauCeti.exists_split_add_of_comp_eq_zero
    ⟨S.summand i, S.ι i, S.π i, S.ι_π_self i, S.π_ι_eq i⟩
    ⟨S.summand j, S.ι j, S.π j, S.ι_π_self j, S.π_ι_eq j⟩ ?_ ?_
  · simpa only [← End.mul_asHom, End.zero_asHom] using congrArg End.asHom (he.ortho hij.symm)
  · simpa only [← End.mul_asHom, End.zero_asHom] using congrArg End.asHom (he.ortho hij)

/-- The bicone with vertex $E$, projections $\pi_i$, and inclusions $\iota_i$ associated to a
splitting of an orthogonal idempotent family $e : J \to \mathrm{End}_C(E)$. -/
@[expose, simps]
noncomputable def bicone (he : OrthogonalIdempotents e) : Bicone S.summand where
  pt := E
  π := S.π
  ι := S.ι
  ι_π i j := by
    classical
    split_ifs with hij
    · subst hij
      simp only [S.ι_π_self, eqToHom_refl]
    · exact S.ι_π_ne he hij

/-- Explicit structure unfolding of `SplitIdempotentFamily.bicone`. -/
lemma bicone_def (he : OrthogonalIdempotents e) :
    S.bicone he =
      { pt := E
        π := S.π
        ι := S.ι
        ι_π := fun i j ↦ by
          classical
          split_ifs with hij
          · subst hij; simp only [S.ι_π_self, eqToHom_refl]
          · exact S.ι_π_ne he hij } :=
  rfl

end GeneralPreadditive

section FiniteBiproduct

variable {J : Type*} [Fintype J] {E : C} {e : J → End E} (S : SplitIdempotentFamily e)

/-- When $e : J \to \mathrm{End}_C(E)$ is a complete orthogonal idempotent family, the bicone
`S.bicone` satisfies the total biproduct identity
$\sum_{i \in J} \pi_i \gg \iota_i = \mathrm{id}_E$. -/
lemma bicone_total (he : CompleteOrthogonalIdempotents e) :
    ∑ i : J, (S.bicone he.toOrthogonalIdempotents).π i ≫
      (S.bicone he.toOrthogonalIdempotents).ι i =
      𝟙 (S.bicone he.toOrthogonalIdempotents).pt := by
  change ∑ i : J, S.π i ≫ S.ι i = 𝟙 E
  simpa only [S.π_ι_eq, End.sum_asHom, End.one_asHom] using
    congrArg End.asHom he.complete

/-- For a complete orthogonal idempotent family $e : J \to \mathrm{End}_C(E)$, the bicone
`S.bicone` is a bilimit bicone exhibiting $E$ simultaneously as the product and coproduct of the
summands $S_i$. -/
@[expose]
noncomputable def isBilimit (he : CompleteOrthogonalIdempotents e) :
    (S.bicone he.toOrthogonalIdempotents).IsBilimit :=
  isBilimitOfTotal (S.bicone he.toOrthogonalIdempotents) (S.bicone_total he)

/-- Definitional unfolding of `SplitIdempotentFamily.isBilimit`. -/
lemma isBilimit_def (he : CompleteOrthogonalIdempotents e) :
    S.isBilimit he =
      isBilimitOfTotal (S.bicone he.toOrthogonalIdempotents) (S.bicone_total he) :=
  rfl

/-- Any complete orthogonal idempotent family $e : J \to \mathrm{End}_C(E)$ admitting a splitting
`S` ensures that the summand family $S_i$ has a biproduct in $C$. -/
theorem hasBiproduct (he : CompleteOrthogonalIdempotents e) : HasBiproduct S.summand :=
  hasBiproduct_of_total (S.bicone he.toOrthogonalIdempotents) (S.bicone_total he)

/-- Every complete orthogonal idempotent family $e : J \to \mathrm{End}_C(E)$ admitting a splitting
`S` induces a canonical biproduct isomorphism $E \cong \bigoplus_{i \in J} S_i$ whenever a chosen
biproduct `⨁ S.summand` exists in $C$. -/
@[expose]
noncomputable def biproductIso [HasBiproduct S.summand] (he : CompleteOrthogonalIdempotents e) :
    E ≅ ⨁ S.summand :=
  IsLimit.conePointUniqueUpToIso (S.isBilimit he).isLimit (biproduct.isLimit S.summand)

/-- Definitional unfolding of `SplitIdempotentFamily.biproductIso`. -/
lemma biproductIso_def [HasBiproduct S.summand] (he : CompleteOrthogonalIdempotents e) :
    S.biproductIso he =
      IsLimit.conePointUniqueUpToIso (S.isBilimit he).isLimit (biproduct.isLimit S.summand) :=
  rfl

/-- Forward projection characterization for `SplitIdempotentFamily.biproductIso`: composing
$\psi_S : E \cong \bigoplus_{j \in J} S_j$ with $\mathrm{pr}_i$ yields $\pi_i$. -/
@[reassoc (attr := simp), grind =]
lemma biproductIso_hom_π [HasBiproduct S.summand] (he : CompleteOrthogonalIdempotents e) (i : J) :
    (S.biproductIso he).hom ≫ biproduct.π S.summand i = S.π i :=
  IsLimit.conePointUniqueUpToIso_hom_comp (S.isBilimit he).isLimit
    (biproduct.isLimit S.summand) ⟨i⟩

/-- Inverse projection characterization for `SplitIdempotentFamily.biproductIso`: composing
$\psi_S^{-1} : \bigoplus_{j \in J} S_j \cong E$ with $\pi_i$ yields $\mathrm{pr}_i$. -/
@[reassoc (attr := simp), grind =]
lemma biproductIso_inv_π [HasBiproduct S.summand] (he : CompleteOrthogonalIdempotents e) (i : J) :
    (S.biproductIso he).inv ≫ S.π i = biproduct.π S.summand i :=
  IsLimit.conePointUniqueUpToIso_inv_comp (S.isBilimit he).isLimit
    (biproduct.isLimit S.summand) ⟨i⟩

/-- Forward inclusion characterization for `SplitIdempotentFamily.biproductIso`: precomposing
$\psi_S : E \cong \bigoplus_{j \in J} S_j$ with $\iota_i$ yields $\mathrm{in}_i$. -/
@[reassoc (attr := simp), grind =]
lemma ι_biproductIso_hom [HasBiproduct S.summand] (he : CompleteOrthogonalIdempotents e) (i : J) :
    S.ι i ≫ (S.biproductIso he).hom = biproduct.ι S.summand i := by
  apply biproduct.hom_ext
  intro j
  rw [Category.assoc, S.biproductIso_hom_π he j]
  classical
  by_cases hij : i = j
  · subst hij
    rw [S.ι_π_self, biproduct.ι_π_self]
  · rw [S.ι_π_ne he.toOrthogonalIdempotents hij, biproduct.ι_π_ne _ hij]

/-- Inverse inclusion characterization for `SplitIdempotentFamily.biproductIso`: precomposing
$\psi_S^{-1} : \bigoplus_{j \in J} S_j \cong E$ with $\mathrm{in}_i$ yields $\iota_i$. -/
@[reassoc (attr := simp), grind =]
lemma ι_biproductIso_inv [HasBiproduct S.summand] (he : CompleteOrthogonalIdempotents e) (i : J) :
    biproduct.ι S.summand i ≫ (S.biproductIso he).inv = S.ι i := by
  rw [← S.ι_biproductIso_hom he i, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end FiniteBiproduct

end SplitIdempotentFamily

end CategoryTheory

end PreadditiveEndAndBiproduct

section ConcreteWitnesses

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

/-- Positive non-vacuity witness for `CompleteOrthogonalIdempotents` on
$\mathbb{Q} \times \mathbb{Q}$ indexed by `Fin 2`: the coordinate idempotents $(1, 0)$ and $(0, 1)$
form a complete orthogonal idempotent decomposition of $(1, 1)$. -/
theorem completeOrthogonalIdempotents_ratProd :
    CompleteOrthogonalIdempotents
      (fun i : Fin 2 ↦ if i = 0 then ((1 : ℚ), (0 : ℚ)) else ((0 : ℚ), (1 : ℚ))) where
  idem := Fin.forall_fin_two.2 ⟨by rw [IsIdempotentElem]; ext <;> simp,
    by rw [IsIdempotentElem]; ext <;> simp⟩
  ortho := Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h ↦ absurd rfl h, by simp⟩,
    Fin.forall_fin_two.2 ⟨by simp, fun h ↦ absurd rfl h⟩⟩
  complete := by
    rw [Fin.sum_univ_two]
    ext <;> simp

/-- Negative non-tautology witness for `CompleteOrthogonalIdempotents` on
$\mathbb{Q} \times \mathbb{Q}$: the constant zero family indexed by `Fin 2` is not complete. -/
theorem not_completeOrthogonalIdempotents_ratProd_zero :
    ¬ CompleteOrthogonalIdempotents (0 : Fin 2 → ℚ × ℚ) := by
  intro h
  have h1 := congrArg _root_.Prod.fst h.complete
  simp at h1

/-- Two-summand coordinate projector family indexed by `Fin 2` on the binary biproduct
$\mathbb{Q} \oplus \mathbb{Q}$ in `ModuleCat ℚ`. -/
@[expose]
noncomputable def moduleRatBiprodEndFamily (i : Fin 2) :
    End (ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ) :=
  End.of (if i = 0 then biprod.fst ≫ biprod.inl else biprod.snd ≫ biprod.inr)

/-- Definitional unfolding of `moduleRatBiprodEndFamily`. -/
lemma moduleRatBiprodEndFamily_def :
    moduleRatBiprodEndFamily =
      fun i : Fin 2 ↦
        End.of (if i = 0 then biprod.fst ≫ biprod.inl else biprod.snd ≫ biprod.inr) :=
  rfl

/-- Underlying morphism of `moduleRatBiprodEndFamily i`. -/
@[simp, grind =]
lemma moduleRatBiprodEndFamily_asHom (i : Fin 2) :
    (moduleRatBiprodEndFamily i).asHom =
      if i = 0 then biprod.fst ≫ biprod.inl else biprod.snd ≫ biprod.inr :=
  rfl

/-- Positive non-vacuity witness on `ModuleCat ℚ`: the coordinate projectors
`moduleRatBiprodEndFamily` form a complete orthogonal idempotent family in
$\mathrm{End}(\mathbb{Q} \oplus \mathbb{Q})$. -/
theorem completeOrthogonalIdempotents_moduleRatBiprodEndFamily :
    CompleteOrthogonalIdempotents moduleRatBiprodEndFamily where
  idem := Fin.forall_fin_two.2 ⟨by rw [IsIdempotentElem]; ext; simp,
    by rw [IsIdempotentElem]; ext; simp⟩
  ortho := Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun h ↦ absurd rfl h, by simp [End.ext_iff]⟩,
      Fin.forall_fin_two.2 ⟨by simp [End.ext_iff], fun h ↦ absurd rfl h⟩⟩
  complete := by
    ext
    rw [End.sum_asHom, Fin.sum_univ_two]
    simp

/-- Concrete two-summand `SplitIdempotentFamily` on $\mathbb{Q} \oplus \mathbb{Q}$ in
`ModuleCat ℚ` indexed by `Fin 2`. -/
@[expose, simps]
noncomputable def moduleRatSplitIdempotentFamily :
    SplitIdempotentFamily moduleRatBiprodEndFamily where
  summand _ := ModuleCat.of ℚ ℚ
  ι i := if i = 0 then biprod.inl else biprod.inr
  π i := if i = 0 then biprod.fst else biprod.snd
  ι_π_self := Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  π_ι_eq := Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- Positive non-vacuity witness exhibiting that `moduleRatBiprodEndFamily` admits a concrete
splitting in `ModuleCat ℚ`. -/
theorem nonempty_moduleRatSplitIdempotentFamily :
    Nonempty (SplitIdempotentFamily moduleRatBiprodEndFamily) :=
  ⟨moduleRatSplitIdempotentFamily⟩

/-- Negative non-tautology witness on `ModuleCat ℚ`: the constant zero endomorphism family on
$\mathbb{Q} \oplus \mathbb{Q}$ indexed by `Fin 2` is not a complete orthogonal idempotent
family. -/
theorem not_completeOrthogonalIdempotents_moduleRatZeroFamily :
    ¬ CompleteOrthogonalIdempotents
      (0 : Fin 2 → End (ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ)) := by
  intro h
  have h01 : (0 : (ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ) ⟶ _) = 𝟙 _ := by
    simpa using congrArg End.asHom h.complete
  have hqq : (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 𝟙 (ModuleCat.of ℚ ℚ) := by
    simpa using biprod.inl ≫= h01 =≫ biprod.fst
  have hval : (0 : ℚ) = 1 :=
    congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ↦ f.hom 1) hqq
  exact zero_ne_one hval

end CategoryTheory

end ConcreteWitnesses
