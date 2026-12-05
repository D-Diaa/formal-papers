module

public import PaperLib.CategoryTheory.Exact.HomotopyTorsion.HomotopyKernel
public import PaperLib.CategoryTheory.Exact.HomotopyTorsion.IdealKernel

/-!
# Homotopy Torsion Theories, Reflections, and Comparison with Ideal Torsion Theories

Given a category `B` equipped with a structure of nullhomotopies `Θ : NullhomotopyStructure.{w} B`,
this module develops `Θ`-exact composable pairs, weak `Θ`-torsion theories, `Θ`-torsion theories,
quasi-proper (weak) `Θ`-torsion theories, and their complete structural theory, all proved under
standard Lean axioms:

- essential uniqueness of `Θ`-exact `(T, F)`-presentations (with nullhomotopy compatibility);
- four-way `List.TFAE` characterizations of `F` and `T`, triviality criteria for torsion and
  torsion-free parts under strongness or closedness of `Θ.associatedIdeal`, retract stability of
  `T` and `F`, identification of `T ⊓ F` with `Θ.trivialObj`, and canonical identity-leg
  presentations;
- coreflectivity of `T.ι` and reflectivity of `F.ι` via explicit adjunctions;
- bridges to ideal kernels, ideal torsion theories, and pretorsion theories: discrete equivalence
  between `Θ`-kernels and `Θ.associatedIdeal`-kernels, general retract comparison (with a
  `[Nontrivial]` non-isomorphic separating witness in `Type`), discrete equivalence between
  `Θ`-torsion theories and `Θ.associatedIdeal`-torsion theories, characterization of pretorsion
  theories via discrete closed nullhomotopy structures, and passage from quasi-proper weak
  `Θ`-torsion theories to `Θ.associatedIdeal`-torsion theories.

## Main definitions

- `PaperLib.CategoryTheory.NullhomotopyStructure.IsHomotopyExact`,
  `IsWeakHomotopyTorsionTheory`, `IsHomotopyTorsionTheory`,
  `IsQuasiProperWeakHomotopyTorsionTheory`, `IsQuasiProperHomotopyTorsionTheory`.
- `PaperLib.CategoryTheory.NullhomotopyStructure.IsHomotopyTorsionTheory.torsionObj`,
  `torsionFreeObj`, `torsionHom`, `torsionFreeHom`, `presentationNullhomotopy`,
  `uniqueIsoLeft`, `uniqueIsoRight`, `reflectorFunctor`, `reflectorAdjunction`, `reflective`,
  `coreflectorFunctor`, `coreflectorAdjunction`, `coreflective`.

## Main results

- `PaperLib.CategoryTheory.NullhomotopyStructure.isHomotopyCokernel_op_iff`,
  `isHomotopyExact_op_iff`, `IsHomotopyExact.of_iso`, `IsHomotopyExact.of_iso_left`,
  `IsHomotopyExact.of_iso_right`, `IsHomotopyExact.id_of_isIso_left`,
  `IsHomotopyExact.id_of_isIso_right`.
- `PaperLib.CategoryTheory.NullhomotopyStructure.isHomotopyTorsionTheory_iff_isWeak_of_isDiscrete`,
  `IsWeakHomotopyTorsionTheory.isQuasiProper_of_isDiscrete`,
  `IsHomotopyTorsionTheory.isQuasiProper_of_isDiscrete`.
- `PaperLib.CategoryTheory.NullhomotopyStructure.IsHomotopyTorsionTheory.heq_whisker_uniqueIso_hom`,
  `right_tfae`, `left_tfae`, `right_iff_trivialObj_left_of_isStrong`,
  `right_iff_trivialObj_left_of_isClosedIdeal`, `left_iff_trivialObj_right_of_isStrong`,
  `left_iff_trivialObj_right_of_isClosedIdeal`, `isStableUnderRetracts_left`,
  `isStableUnderRetracts_right`, `trivialObj_tfae`, `inf_eq_trivialObj`,
  `exists_id_right_presentation`, `exists_id_left_presentation`.
- `PaperLib.CategoryTheory.NullhomotopyStructure.isHomotopyKernel_iff_isIdealKernel_of_isDiscrete`,
  `isHomotopyCokernel_iff_isIdealCokernel_of_isDiscrete`,
  `isHomotopyExact_iff_isIdealExact_of_isDiscrete`,
  `exists_retract_over_of_isHomotopyKernel_of_isIdealKernel`,
  `exists_retract_under_of_isHomotopyCokernel_of_isIdealCokernel`,
  `isHomotopyTorsionTheory_iff_isIdealTorsionTheory_of_isDiscrete`,
  `PaperLib.CategoryTheory.ObjectProperty.isPretorsionTheory_iff_exists_discrete_closed`,
  `IsQuasiProperWeakHomotopyTorsionTheory.isIdealTorsionTheory`.
- `PaperLib.CategoryTheory.exists_isHomotopyKernel_and_isIdealKernel_not_iso`,
  `PaperLib.CategoryTheory.exists_isHomotopyTorsionTheory_and_not_fin_four`.


## References

- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia Math. Appl. **50**, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858.
- Dominique Bourn and Marino Gran, *Torsion theories in homological categories*,
  J. Algebra **305** (2006), 18–47, doi:10.1016/j.jalgebra.2006.07.011.
- Spencer E. Dickson, *A Torsion Theory for Abelian Categories*,
  Trans. Amer. Math. Soc. **121** (1966), 223–235, doi:10.1090/s0002-9947-1966-0191935-0.
- Marco Grandis, *On the categorical foundations of homological and homotopical algebra*,
  Cah. Topol. Géom. Différ. Catég. **33** (1992), 135–175.
- George Janelidze and Walter Tholen, *Characterization of torsion theories in general
  categories*, Contemp. Math. **431** (2007), 249–256, doi:10.1090/conm/431/08276.
- Bo Stenström, *Rings of Quotients*, Grundlehren Math. Wiss. **217**, Springer-Verlag, 1975,
  doi:10.1007/978-3-642-66066-5.

## Tags

category theory, homotopy torsion theory, weak torsion theory, quasi-proper, pretorsion theory
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

/-! ## Homotopy-exact pairs -/

namespace NullhomotopyStructure

section HomotopyExact
universe w v u
variable {B : Type u} [Category.{v} B]

/-- Opposite-category duality between `IsHomotopyCokernel` on `Θ.op` and `IsHomotopyKernel`. -/
theorem isHomotopyCokernel_op_iff (Θ : NullhomotopyStructure.{w} B) {N X Y : B} (n : N ⟶ X)
    (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) :
    Θ.op.IsHomotopyCokernel g.op n.op ν ↔ Θ.IsHomotopyKernel n g ν := by
  refine ⟨fun h W f φ ↦ ?_, fun h W f φ ↦ ?_⟩
  · obtain ⟨u, ⟨hu, hφ⟩, huq⟩ := h f.op φ
    simp only [op_whiskerRight] at hφ
    exact ⟨u.unop, ⟨Quiver.Hom.op_inj hu, hφ⟩, fun v ⟨hv, hvφ⟩ ↦ Quiver.Hom.op_inj
      (huq v.op ⟨Quiver.Hom.unop_inj hv, by simp only [op_whiskerRight]; exact hvφ⟩)⟩
  · obtain ⟨u, ⟨hu, hφ⟩, huq⟩ := h f.unop φ
    exact ⟨u.op, ⟨Quiver.Hom.unop_inj hu, by simp only [op_whiskerRight]; exact hφ⟩,
      fun v ⟨hv, hvφ⟩ ↦ Quiver.Hom.unop_inj
        (huq v.unop ⟨Quiver.Hom.op_inj hv, by simpa only [op_whiskerRight] using hvφ⟩)⟩

/-- A composable pair `t : T_X ⟶ X`, `f : X ⟶ F_X` with `ξ : Θ.hom (t ≫ f)` is `Θ`-homotopy-exact
if `(T_X, t, ξ)` is a `Θ`-homotopy kernel of `f` and `(F_X, f, ξ)` is a `Θ`-homotopy cokernel of
`t`. -/
@[expose] def IsHomotopyExact (Θ : NullhomotopyStructure.{w} B) {T_X X F_X : B} (t : T_X ⟶ X)
    (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)) : Prop :=
  Θ.IsHomotopyKernel t f ξ ∧ Θ.IsHomotopyCokernel t f ξ

lemma isHomotopyExact_def (Θ : NullhomotopyStructure.{w} B) {T_X X F_X : B} (t : T_X ⟶ X)
    (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)) :
    Θ.IsHomotopyExact t f ξ = (Θ.IsHomotopyKernel t f ξ ∧ Θ.IsHomotopyCokernel t f ξ) := rfl

@[grind =] lemma isHomotopyExact_iff (Θ : NullhomotopyStructure.{w} B) {T_X X F_X : B}
    (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)) :
    Θ.IsHomotopyExact t f ξ ↔ Θ.IsHomotopyKernel t f ξ ∧ Θ.IsHomotopyCokernel t f ξ := Iff.rfl

/-- Opposite-category symmetry of `IsHomotopyExact`. -/
theorem isHomotopyExact_op_iff (Θ : NullhomotopyStructure.{w} B) {T_X X F_X : B} (t : T_X ⟶ X)
    (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)) :
    Θ.op.IsHomotopyExact f.op t.op ξ ↔ Θ.IsHomotopyExact t f ξ := by
  rw [isHomotopyExact_iff, isHomotopyExact_iff, isHomotopyKernel_op_iff, isHomotopyCokernel_op_iff,
    and_comm]

namespace IsHomotopyExact
variable {Θ Θ' : NullhomotopyStructure.{w} B} {T_X X F_X : B} {t : T_X ⟶ X} {f : X ⟶ F_X}
  {ξ : Θ.hom (t ≫ f)}

lemma isHomotopyKernel (h : Θ.IsHomotopyExact t f ξ) : Θ.IsHomotopyKernel t f ξ := h.1

lemma isHomotopyCokernel (h : Θ.IsHomotopyExact t f ξ) : Θ.IsHomotopyCokernel t f ξ := h.2

lemma mono_of_isDiscrete (h : Θ.IsHomotopyExact t f ξ) (hΘ : Θ.IsDiscrete) : Mono t :=
  h.1.mono_of_isDiscrete hΘ

lemma epi_of_isDiscrete (h : Θ.IsHomotopyExact t f ξ) (hΘ : Θ.IsDiscrete) : Epi f :=
  h.2.epi_of_isDiscrete hΘ

private lemma congr_eq {t₁ t₂ : T_X ⟶ X} {f₁ f₂ : X ⟶ F_X} {ξ₁ : Θ.hom (t₁ ≫ f₁)}
    (h : Θ.IsHomotopyExact t₁ f₁ ξ₁) (ht : t₁ = t₂) (hf : f₁ = f₂) {ξ₂ : Θ.hom (t₂ ≫ f₂)}
    (hξ : HEq ξ₁ ξ₂) : Θ.IsHomotopyExact t₂ f₂ ξ₂ := by
  subst ht hf; cases eq_of_heq hξ; exact h

private lemma heq_congr_aux {X' Y' : B} {g₁ g₂ : X' ⟶ Y'} (e : g₁ = g₂) (φ : Θ.hom g₁) :
    HEq (Θ.congr e φ) φ := (Θ.congr_eq_iff_heq e).1 rfl |>.symm

/-- Transport `IsHomotopyExact` along an isomorphism `Θ ≅ Θ'` of nullhomotopy structures. -/
theorem of_iso (e : Θ ≅ Θ') (h : Θ.IsHomotopyExact t f ξ) :
    Θ'.IsHomotopyExact t f (e.hom.app (t ≫ f) ξ) :=
  ⟨h.1.of_iso e, h.2.of_iso e⟩

/-- Precomposing the left leg with an isomorphism preserves `IsHomotopyExact`. -/
theorem of_iso_left {T' : B} (e : T' ≅ T_X) (h : Θ.IsHomotopyExact t f ξ) :
    Θ.IsHomotopyExact (e.hom ≫ t) f
      (Θ.congr (Category.assoc e.hom t f).symm (Θ.whiskerLeft e.hom ξ)) :=
  ⟨h.1.of_iso_left e, h.2.of_iso_left e⟩

/-- Postcomposing the right leg with an isomorphism preserves `IsHomotopyExact`. -/
theorem of_iso_right {F' : B} (e : F_X ≅ F') (h : Θ.IsHomotopyExact t f ξ) :
    Θ.IsHomotopyExact t (f ≫ e.hom)
      (Θ.congr (Category.assoc t f e.hom) (Θ.whiskerRight ξ e.hom)) :=
  ⟨h.1.of_iso_right e, h.2.of_iso_right e⟩

/-- Replace an isomorphic left leg `t : T_X ⟶ X` by `𝟙 X` in `IsHomotopyExact`. -/
theorem id_of_isIso_left [IsIso t] (h : Θ.IsHomotopyExact t f ξ) :
    Θ.IsHomotopyExact (𝟙 X) f (Θ.congr (by simp) (Θ.whiskerLeft (inv t) ξ)) :=
  (h.of_iso_left (asIso t).symm).congr_eq (IsIso.inv_hom_id t) rfl
    ((heq_congr_aux _ _).trans (heq_congr_aux _ _).symm)

/-- Replace an isomorphic right leg `f : X ⟶ F_X` by `𝟙 X` in `IsHomotopyExact`. -/
theorem id_of_isIso_right [IsIso f] (h : Θ.IsHomotopyExact t f ξ) :
    Θ.IsHomotopyExact t (𝟙 X) (Θ.congr (by simp) (Θ.whiskerRight ξ (inv f))) :=
  (h.of_iso_right (asIso f).symm).congr_eq rfl (IsIso.hom_inv_id f)
    ((heq_congr_aux _ _).trans (heq_congr_aux _ _).symm)
end IsHomotopyExact
end HomotopyExact

/-! ## Weak, genuine, and quasi-proper homotopy torsion theories -/

section Definitions
universe w v u
variable {B : Type u} [Category.{v} B]

/-- A pair `(T, F)` of object properties on `B` is a **weak `Θ`-homotopy torsion theory** if `T`
and `F` are closed under isomorphisms, every object `X : B` admits a `Θ`-exact
`(T, F)`-presentation, and every morphism `h : X ⟶ Y` with `T X` and `F Y` admits at least one
nullhomotopy in `Θ`. -/
@[expose] def IsWeakHomotopyTorsionTheory (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) : Prop :=
  T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
    (∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
      T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ) ∧
    (∀ ⦃X Y : B⦄ (h : X ⟶ Y), T X → F Y → Nonempty (Θ.hom h))

lemma isWeakHomotopyTorsionTheory_def (Θ : NullhomotopyStructure.{w} B) (T F : ObjectProperty B) :
    Θ.IsWeakHomotopyTorsionTheory T F =
      (T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
        (∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
          T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ) ∧
        (∀ ⦃X Y : B⦄ (h : X ⟶ Y), T X → F Y → Nonempty (Θ.hom h))) := rfl

@[grind =] lemma isWeakHomotopyTorsionTheory_iff (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.IsWeakHomotopyTorsionTheory T F ↔
      T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
        (∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
          T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ) ∧
        (∀ ⦃X Y : B⦄ (h : X ⟶ Y), T X → F Y → Nonempty (Θ.hom h)) := Iff.rfl

/-- A pair `(T, F)` of object properties on `B` is a **`Θ`-homotopy torsion theory** if `T` and `F`
are closed under isomorphisms, every object `X : B` admits a `Θ`-exact `(T, F)`-presentation, and
every `T X`, `F Y` satisfy `Θ.IsOrthogonal X Y` (every `h : X ⟶ Y` has a unique nullhomotopy). -/
@[expose] def IsHomotopyTorsionTheory (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) : Prop :=
  T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
    (∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
      T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ) ∧
    (∀ ⦃X Y : B⦄, T X → F Y → Θ.IsOrthogonal X Y)

lemma isHomotopyTorsionTheory_def (Θ : NullhomotopyStructure.{w} B) (T F : ObjectProperty B) :
    Θ.IsHomotopyTorsionTheory T F =
      (T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
        (∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
          T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ) ∧
        (∀ ⦃X Y : B⦄, T X → F Y → Θ.IsOrthogonal X Y)) := rfl

@[grind =] lemma isHomotopyTorsionTheory_iff (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.IsHomotopyTorsionTheory T F ↔
      T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
        (∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
          T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ) ∧
        (∀ ⦃X Y : B⦄, T X → F Y → Θ.IsOrthogonal X Y) := Iff.rfl

/-- A weak `Θ`-homotopy torsion theory `(T, F)` is **quasi-proper** if in every `Θ`-exact
`(T, F)`-presentation `(T_X, t, ξ, f, F_X)` of every object `X`, `t` is a monomorphism and `f` is an
epimorphism. -/
@[expose] def IsQuasiProperWeakHomotopyTorsionTheory (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) : Prop :=
  Θ.IsWeakHomotopyTorsionTheory T F ∧
    ∀ ⦃X T_X F_X : B⦄ (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
      T T_X → F F_X → Θ.IsHomotopyExact t f ξ → Mono t ∧ Epi f

lemma isQuasiProperWeakHomotopyTorsionTheory_def (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.IsQuasiProperWeakHomotopyTorsionTheory T F =
      (Θ.IsWeakHomotopyTorsionTheory T F ∧
        ∀ ⦃X T_X F_X : B⦄ (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
          T T_X → F F_X → Θ.IsHomotopyExact t f ξ → Mono t ∧ Epi f) := rfl

@[grind =] lemma isQuasiProperWeakHomotopyTorsionTheory_iff (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.IsQuasiProperWeakHomotopyTorsionTheory T F ↔
      Θ.IsWeakHomotopyTorsionTheory T F ∧
        ∀ ⦃X T_X F_X : B⦄ (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
          T T_X → F F_X → Θ.IsHomotopyExact t f ξ → Mono t ∧ Epi f := Iff.rfl

/-- A `Θ`-homotopy torsion theory `(T, F)` is **quasi-proper** if in every `Θ`-exact
`(T, F)`-presentation `(T_X, t, ξ, f, F_X)` of every object `X`, `t` is a monomorphism and `f` is an
epimorphism. -/
@[expose] def IsQuasiProperHomotopyTorsionTheory (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) : Prop :=
  Θ.IsHomotopyTorsionTheory T F ∧
    ∀ ⦃X T_X F_X : B⦄ (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
      T T_X → F F_X → Θ.IsHomotopyExact t f ξ → Mono t ∧ Epi f

lemma isQuasiProperHomotopyTorsionTheory_def (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.IsQuasiProperHomotopyTorsionTheory T F =
      (Θ.IsHomotopyTorsionTheory T F ∧
        ∀ ⦃X T_X F_X : B⦄ (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
          T T_X → F F_X → Θ.IsHomotopyExact t f ξ → Mono t ∧ Epi f) := rfl

@[grind =] lemma isQuasiProperHomotopyTorsionTheory_iff (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.IsQuasiProperHomotopyTorsionTheory T F ↔
      Θ.IsHomotopyTorsionTheory T F ∧
        ∀ ⦃X T_X F_X : B⦄ (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
          T T_X → F F_X → Θ.IsHomotopyExact t f ξ → Mono t ∧ Epi f := Iff.rfl

/-- Every `Θ`-homotopy torsion theory is a weak `Θ`-homotopy torsion theory. -/
lemma IsHomotopyTorsionTheory.toIsWeakHomotopyTorsionTheory {Θ : NullhomotopyStructure.{w} B}
    {T F : ObjectProperty B} (hTF : Θ.IsHomotopyTorsionTheory T F) :
    Θ.IsWeakHomotopyTorsionTheory T F :=
  ⟨hTF.1, hTF.2.1, hTF.2.2.1, fun _ _ h hX hY ↦ (hTF.2.2.2 hX hY).nonempty h⟩

/-- Every quasi-proper `Θ`-homotopy torsion theory is a quasi-proper weak `Θ`-torsion theory. -/
lemma IsQuasiProperHomotopyTorsionTheory.toIsQuasiProperWeakHomotopyTorsionTheory
    {Θ : NullhomotopyStructure.{w} B} {T F : ObjectProperty B}
    (hTF : Θ.IsQuasiProperHomotopyTorsionTheory T F) :
    Θ.IsQuasiProperWeakHomotopyTorsionTheory T F :=
  ⟨hTF.1.toIsWeakHomotopyTorsionTheory, hTF.2⟩

/-- For discrete `Θ`, weak `Θ`-homotopy torsion theories coincide with `Θ`-homotopy torsion
theories. -/
theorem isHomotopyTorsionTheory_iff_isWeak_of_isDiscrete {Θ : NullhomotopyStructure.{w} B}
    (hΘ : Θ.IsDiscrete) (T F : ObjectProperty B) :
    Θ.IsHomotopyTorsionTheory T F ↔ Θ.IsWeakHomotopyTorsionTheory T F :=
  ⟨IsHomotopyTorsionTheory.toIsWeakHomotopyTorsionTheory, fun hW ↦
    ⟨hW.1, hW.2.1, hW.2.2.1, fun _ _ hX hY h ↦ ⟨hW.2.2.2 h hX hY, hΘ h⟩⟩⟩

/-- When `Θ` is discrete, every weak `Θ`-homotopy torsion theory is automatically quasi-proper. -/
theorem IsWeakHomotopyTorsionTheory.isQuasiProper_of_isDiscrete {Θ : NullhomotopyStructure.{w} B}
    {T F : ObjectProperty B} (hW : Θ.IsWeakHomotopyTorsionTheory T F) (hΘ : Θ.IsDiscrete) :
    Θ.IsQuasiProperWeakHomotopyTorsionTheory T F :=
  ⟨hW, fun _ _ _ _ _ _ _ _ hex ↦ ⟨hex.mono_of_isDiscrete hΘ, hex.epi_of_isDiscrete hΘ⟩⟩

/-- When `Θ` is discrete, every `Θ`-homotopy torsion theory is automatically quasi-proper. -/
theorem IsHomotopyTorsionTheory.isQuasiProper_of_isDiscrete {Θ : NullhomotopyStructure.{w} B}
    {T F : ObjectProperty B} (hTF : Θ.IsHomotopyTorsionTheory T F) (hΘ : Θ.IsDiscrete) :
    Θ.IsQuasiProperHomotopyTorsionTheory T F :=
  ⟨hTF, fun _ _ _ _ _ _ _ _ hex ↦ ⟨hex.mono_of_isDiscrete hΘ, hex.epi_of_isDiscrete hΘ⟩⟩

private lemma exists_pres_op_iff (Θ : NullhomotopyStructure.{w} B) (T F : ObjectProperty B) :
    (∀ X : Bᵒᵖ, ∃ (F_X T_X : Bᵒᵖ) (f : F_X ⟶ X) (t : X ⟶ T_X) (ξ : Θ.op.hom (f ≫ t)),
        F.op F_X ∧ T.op T_X ∧ Θ.op.IsHomotopyExact f t ξ) ↔
      (∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
        T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ) :=
  ⟨fun h X ↦ let ⟨F_X, T_X, f, t, ξ, hFX, hTX, hex⟩ := h (Opposite.op X)
    ⟨T_X.unop, F_X.unop, t.unop, f.unop, ξ, hTX, hFX,
      (isHomotopyExact_op_iff Θ t.unop f.unop ξ).1 hex⟩,
   fun h X ↦ let ⟨T_X, F_X, t, f, ξ, hTX, hFX, hex⟩ := h X.unop
    ⟨Opposite.op F_X, Opposite.op T_X, f.op, t.op, ξ, hFX, hTX,
      (isHomotopyExact_op_iff Θ t f ξ).2 hex⟩⟩

/-- Opposite-category duality for `IsWeakHomotopyTorsionTheory`. -/
theorem isWeakHomotopyTorsionTheory_op_iff (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.op.IsWeakHomotopyTorsionTheory F.op T.op ↔ Θ.IsWeakHomotopyTorsionTheory T F :=
  ⟨fun ⟨_, _, hex, hh⟩ ↦ ⟨inferInstanceAs T.op.unop.IsClosedUnderIsomorphisms,
      inferInstanceAs F.op.unop.IsClosedUnderIsomorphisms, (exists_pres_op_iff Θ T F).1 hex,
      fun _ _ h hX hY ↦ hh h.op hY hX⟩,
   fun ⟨_, _, hex, hh⟩ ↦ ⟨inferInstance, inferInstance, (exists_pres_op_iff Θ T F).2 hex,
      fun _ _ h hX hY ↦ hh h.unop hY hX⟩⟩

/-- Opposite-category duality for `IsHomotopyTorsionTheory`. -/
theorem isHomotopyTorsionTheory_op_iff (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.op.IsHomotopyTorsionTheory F.op T.op ↔ Θ.IsHomotopyTorsionTheory T F :=
  ⟨fun ⟨_, _, hex, ho⟩ ↦ ⟨inferInstanceAs T.op.unop.IsClosedUnderIsomorphisms,
      inferInstanceAs F.op.unop.IsClosedUnderIsomorphisms, (exists_pres_op_iff Θ T F).1 hex,
      fun X Y hX hY ↦ (isOrthogonal_op_iff Θ (Opposite.op Y) (Opposite.op X)).1 (ho hY hX)⟩,
   fun ⟨_, _, hex, ho⟩ ↦ ⟨inferInstance, inferInstance, (exists_pres_op_iff Θ T F).2 hex,
      fun X Y hX hY ↦ (isOrthogonal_op_iff Θ X Y).2 (ho hY hX)⟩⟩

private lemma quasiProper_op_iff (Θ : NullhomotopyStructure.{w} B) (T F : ObjectProperty B) :
    (∀ ⦃X F_X T_X : Bᵒᵖ⦄ (f : F_X ⟶ X) (t : X ⟶ T_X) (ξ : Θ.op.hom (f ≫ t)),
        F.op F_X → T.op T_X → Θ.op.IsHomotopyExact f t ξ → Mono f ∧ Epi t) ↔
      (∀ ⦃X T_X F_X : B⦄ (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
        T T_X → F F_X → Θ.IsHomotopyExact t f ξ → Mono t ∧ Epi f) :=
  ⟨fun h _ _ _ t f ξ hT hF hex ↦
    have ⟨_, _⟩ := h f.op t.op ξ hF hT ((isHomotopyExact_op_iff Θ t f ξ).2 hex)
    ⟨unop_mono_of_epi t.op, unop_epi_of_mono f.op⟩,
   fun h _ _ _ f t ξ hF hT hex ↦
    have ⟨_, _⟩ := h t.unop f.unop ξ hT hF ((isHomotopyExact_op_iff Θ t.unop f.unop ξ).1 hex)
    ⟨op_mono_of_epi f.unop, op_epi_of_mono t.unop⟩⟩

/-- Opposite-category duality for `IsQuasiProperWeakHomotopyTorsionTheory`. -/
theorem isQuasiProperWeakHomotopyTorsionTheory_op_iff (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.op.IsQuasiProperWeakHomotopyTorsionTheory F.op T.op ↔
      Θ.IsQuasiProperWeakHomotopyTorsionTheory T F :=
  and_congr (isWeakHomotopyTorsionTheory_op_iff Θ T F) (quasiProper_op_iff Θ T F)

/-- Opposite-category duality for `IsQuasiProperHomotopyTorsionTheory`. -/
theorem isQuasiProperHomotopyTorsionTheory_op_iff (Θ : NullhomotopyStructure.{w} B)
    (T F : ObjectProperty B) :
    Θ.op.IsQuasiProperHomotopyTorsionTheory F.op T.op ↔
      Θ.IsQuasiProperHomotopyTorsionTheory T F :=
  and_congr (isHomotopyTorsionTheory_op_iff Θ T F) (quasiProper_op_iff Θ T F)

private lemma exists_pres_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ')
    (T F : ObjectProperty B) :
    (∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
        T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ) ↔
      (∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ'.hom (t ≫ f)),
        T T_X ∧ F F_X ∧ Θ'.IsHomotopyExact t f ξ) :=
  ⟨fun h X ↦ let ⟨T_X, F_X, t, f, ξ, hT, hF, hex⟩ := h X
    ⟨T_X, F_X, t, f, e.hom.app _ ξ, hT, hF, hex.of_iso e⟩,
   fun h X ↦ let ⟨T_X, F_X, t, f, ξ, hT, hF, hex⟩ := h X
    ⟨T_X, F_X, t, f, e.inv.app _ ξ, hT, hF, hex.of_iso e.symm⟩⟩

/-- `IsWeakHomotopyTorsionTheory` is invariant under isomorphism in `NullhomotopyStructure B`. -/
theorem isWeakHomotopyTorsionTheory_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ')
    (T F : ObjectProperty B) :
    Θ.IsWeakHomotopyTorsionTheory T F ↔ Θ'.IsWeakHomotopyTorsionTheory T F :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (exists_pres_iff_of_iso e T F)
    ⟨fun h _ _ g hX hY ↦ (h g hX hY).map (e.hom.app g),
     fun h _ _ g hX hY ↦ (h g hX hY).map (e.inv.app g)⟩

/-- `IsHomotopyTorsionTheory` is invariant under isomorphism in `NullhomotopyStructure B`. -/
theorem isHomotopyTorsionTheory_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ')
    (T F : ObjectProperty B) :
    Θ.IsHomotopyTorsionTheory T F ↔ Θ'.IsHomotopyTorsionTheory T F :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (exists_pres_iff_of_iso e T F)
    (forall₂_congr fun X Y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      isOrthogonal_iff_of_iso e X Y)

private lemma quasiProper_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ')
    (T F : ObjectProperty B) :
    (∀ ⦃X T_X F_X : B⦄ (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
        T T_X → F F_X → Θ.IsHomotopyExact t f ξ → Mono t ∧ Epi f) ↔
      (∀ ⦃X T_X F_X : B⦄ (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ'.hom (t ≫ f)),
        T T_X → F F_X → Θ'.IsHomotopyExact t f ξ → Mono t ∧ Epi f) :=
  ⟨fun h _ _ _ t f ξ hT hF hex ↦ h t f (e.inv.app _ ξ) hT hF (hex.of_iso e.symm),
   fun h _ _ _ t f ξ hT hF hex ↦ h t f (e.hom.app _ ξ) hT hF (hex.of_iso e)⟩

/-- `IsQuasiProperWeakHomotopyTorsionTheory` is invariant under `Θ ≅ Θ'`. -/
theorem isQuasiProperWeakHomotopyTorsionTheory_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B}
    (e : Θ ≅ Θ') (T F : ObjectProperty B) :
    Θ.IsQuasiProperWeakHomotopyTorsionTheory T F ↔
      Θ'.IsQuasiProperWeakHomotopyTorsionTheory T F :=
  and_congr (isWeakHomotopyTorsionTheory_iff_of_iso e T F) (quasiProper_iff_of_iso e T F)

/-- `IsQuasiProperHomotopyTorsionTheory` is invariant under `Θ ≅ Θ'`. -/
theorem isQuasiProperHomotopyTorsionTheory_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B}
    (e : Θ ≅ Θ') (T F : ObjectProperty B) :
    Θ.IsQuasiProperHomotopyTorsionTheory T F ↔ Θ'.IsQuasiProperHomotopyTorsionTheory T F :=
  and_congr (isHomotopyTorsionTheory_iff_of_iso e T F) (quasiProper_iff_of_iso e T F)

namespace IsWeakHomotopyTorsionTheory
variable {Θ : NullhomotopyStructure.{w} B} {T F : ObjectProperty B}
  (hW : Θ.IsWeakHomotopyTorsionTheory T F)
include hW

lemma isClosedUnderIsomorphisms_left : T.IsClosedUnderIsomorphisms := hW.1

lemma isClosedUnderIsomorphisms_right : F.IsClosedUnderIsomorphisms := hW.2.1

lemma exists_presentation (X : B) :
    ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
      T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ := hW.2.2.1 X

lemma nonempty_hom {X Y : B} (h : X ⟶ Y) (hX : T X) (hY : F Y) : Nonempty (Θ.hom h) :=
  hW.2.2.2 h hX hY

lemma op : Θ.op.IsWeakHomotopyTorsionTheory F.op T.op :=
  (isWeakHomotopyTorsionTheory_op_iff Θ T F).2 hW
end IsWeakHomotopyTorsionTheory
end Definitions

/-! ## Structural properties of homotopy torsion theories -/

namespace IsHomotopyTorsionTheory
section General
universe w v u
variable {B : Type u} [Category.{v} B] {Θ : NullhomotopyStructure.{w} B} {T F : ObjectProperty B}
  (hTF : Θ.IsHomotopyTorsionTheory T F)
include hTF

lemma isClosedUnderIsomorphisms_left : T.IsClosedUnderIsomorphisms := hTF.1

lemma isClosedUnderIsomorphisms_right : F.IsClosedUnderIsomorphisms := hTF.2.1

lemma exists_presentation (X : B) :
    ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
      T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ := hTF.2.2.1 X

lemma isOrthogonal {X Y : B} (hX : T X) (hY : F Y) : Θ.IsOrthogonal X Y := hTF.2.2.2 hX hY

lemma op : Θ.op.IsHomotopyTorsionTheory F.op T.op :=
  (isHomotopyTorsionTheory_op_iff Θ T F).2 hTF

/-- Chosen torsion object `T(X)` in a `Θ`-exact `(T, F)`-presentation of `X`. -/
@[expose] noncomputable def torsionObj (X : B) : B := (hTF.exists_presentation X).choose

/-- Chosen torsion-free object `F(X)` in a `Θ`-exact `(T, F)`-presentation of `X`. -/
@[expose] noncomputable def torsionFreeObj (X : B) : B :=
  (hTF.exists_presentation X).choose_spec.choose

/-- Chosen torsion leg `t_X : T(X) ⟶ X` in a `Θ`-exact `(T, F)`-presentation of `X`. -/
@[expose] noncomputable def torsionHom (X : B) : hTF.torsionObj X ⟶ X :=
  (hTF.exists_presentation X).choose_spec.choose_spec.choose

/-- Chosen torsion-free leg `f_X : X ⟶ F(X)` in a `Θ`-exact `(T, F)`-presentation of `X`. -/
@[expose] noncomputable def torsionFreeHom (X : B) : X ⟶ hTF.torsionFreeObj X :=
  (hTF.exists_presentation X).choose_spec.choose_spec.choose_spec.choose

/-- Chosen nullhomotopy `ξ_X : Θ.hom (t_X ≫ f_X)` in the chosen presentation of `X`. -/
@[expose] noncomputable def presentationNullhomotopy (X : B) :
    Θ.hom (hTF.torsionHom X ≫ hTF.torsionFreeHom X) :=
  (hTF.exists_presentation X).choose_spec.choose_spec.choose_spec.choose_spec.choose

lemma torsionObj_mem (X : B) : T (hTF.torsionObj X) :=
  (hTF.exists_presentation X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1

lemma torsionFreeObj_mem (X : B) : F (hTF.torsionFreeObj X) :=
  (hTF.exists_presentation X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1

lemma isHomotopyExact_presentation (X : B) :
    Θ.IsHomotopyExact (hTF.torsionHom X) (hTF.torsionFreeHom X)
      (hTF.presentationNullhomotopy X) :=
  (hTF.exists_presentation X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2

section PresentationUniqueness
variable {X T₁ F₁ T₂ F₂ : B} {t₁ : T₁ ⟶ X} {f₁ : X ⟶ F₁} {ξ₁ : Θ.hom (t₁ ≫ f₁)}
  {t₂ : T₂ ⟶ X} {f₂ : X ⟶ F₂} {ξ₂ : Θ.hom (t₂ ≫ f₂)}
  (hT₁ : T T₁) (hF₁ : F F₁) (hex₁ : Θ.IsHomotopyExact t₁ f₁ ξ₁)
  (hT₂ : T T₂) (hF₂ : F F₂) (hex₂ : Θ.IsHomotopyExact t₂ f₂ ξ₂)

/-- Essential uniqueness of the torsion part across any two `Θ`-exact `(T, F)`-presentations. -/
@[expose] noncomputable def uniqueIsoLeft : T₁ ≅ T₂ where
  hom := hex₂.1.lift t₁ ((hTF.isOrthogonal hT₁ hF₂).unique (t₁ ≫ f₂)).default
  inv := hex₁.1.lift t₂ ((hTF.isOrthogonal hT₂ hF₁).unique (t₂ ≫ f₁)).default
  hom_inv_id := hex₁.1.hom_ext_congr (by simp)
    ((hTF.isOrthogonal hT₁ hF₁).subsingleton _ |>.elim _ _)
  inv_hom_id := hex₂.1.hom_ext_congr (by simp)
    ((hTF.isOrthogonal hT₂ hF₂).subsingleton _ |>.elim _ _)

@[reassoc (attr := simp)] lemma uniqueIsoLeft_hom_comp :
    (hTF.uniqueIsoLeft hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).hom ≫ t₂ = t₁ :=
  hex₂.1.lift_comp t₁ _

@[reassoc (attr := simp)] lemma uniqueIsoLeft_inv_comp :
    (hTF.uniqueIsoLeft hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).inv ≫ t₁ = t₂ :=
  hex₁.1.lift_comp t₂ _

/-- Uniqueness of the comparison morphism between the torsion legs of two `Θ`-exact
`(T, F)`-presentations. -/
lemma eq_uniqueIsoLeft_hom {u : T₁ ⟶ T₂} (hu : u ≫ t₂ = t₁) :
    u = (hTF.uniqueIsoLeft hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).hom :=
  hex₂.1.eq_lift hu <|
    (Θ.congr_eq_iff_heq (by rw [← Category.assoc, hu])).1
      ((hTF.isOrthogonal hT₁ hF₂).subsingleton _ |>.elim _ _)

/-- Essential uniqueness of the torsion-free part across two `Θ`-exact `(T, F)`-presentations. -/
@[expose] noncomputable def uniqueIsoRight : F₁ ≅ F₂ where
  hom := hex₁.2.desc f₂ ((hTF.isOrthogonal hT₁ hF₂).unique (t₁ ≫ f₂)).default
  inv := hex₂.2.desc f₁ ((hTF.isOrthogonal hT₂ hF₁).unique (t₂ ≫ f₁)).default
  hom_inv_id := hex₁.2.hom_ext_congr (by simp)
    ((hTF.isOrthogonal hT₁ hF₁).subsingleton _ |>.elim _ _)
  inv_hom_id := hex₂.2.hom_ext_congr (by simp)
    ((hTF.isOrthogonal hT₂ hF₂).subsingleton _ |>.elim _ _)

@[reassoc (attr := simp)] lemma comp_uniqueIsoRight_hom :
    f₁ ≫ (hTF.uniqueIsoRight hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).hom = f₂ :=
  hex₁.2.comp_desc f₂ _

@[reassoc (attr := simp)] lemma comp_uniqueIsoRight_inv :
    f₂ ≫ (hTF.uniqueIsoRight hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).inv = f₁ :=
  hex₂.2.comp_desc f₁ _

/-- Uniqueness of the comparison morphism between the torsion-free legs of two `Θ`-exact
`(T, F)`-presentations. -/
lemma eq_uniqueIsoRight_hom {v : F₁ ⟶ F₂} (hv : f₁ ≫ v = f₂) :
    v = (hTF.uniqueIsoRight hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).hom :=
  hex₁.2.eq_desc hv <|
    (Θ.congr_eq_iff_heq (by rw [Category.assoc, hv])).1
      ((hTF.isOrthogonal hT₁ hF₂).subsingleton _ |>.elim _ _)

/-- Compatibility of the essential-uniqueness isomorphisms with the presentation nullhomotopies
(`b ∘ ξ₁ ∘ a⁻¹ = ξ₂` up to `HEq`). -/
lemma heq_whisker_uniqueIso_hom :
    HEq (Θ.whisker (hTF.uniqueIsoLeft hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).inv ξ₁
        (hTF.uniqueIsoRight hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).hom) ξ₂ :=
  (Θ.congr_eq_iff_heq (by simp)).1 ((hTF.isOrthogonal hT₂ hF₂).subsingleton _ |>.elim _ _)

/-- Compatibility of the essential-uniqueness isomorphisms in the reverse direction
(`b⁻¹ ∘ ξ₂ ∘ a = ξ₁` up to `HEq`). -/
lemma heq_whisker_uniqueIso_inv :
    HEq (Θ.whisker (hTF.uniqueIsoLeft hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).hom ξ₂
        (hTF.uniqueIsoRight hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).inv) ξ₁ :=
  (Θ.congr_eq_iff_heq (by simp)).1 ((hTF.isOrthogonal hT₁ hF₁).subsingleton _ |>.elim _ _)
end PresentationUniqueness

/-- For a genuine `Θ`-homotopy torsion theory, quasi-properness may be checked on a single
`Θ`-exact `(T, F)`-presentation per object. -/
theorem isQuasiProper_iff_exists :
    Θ.IsQuasiProperHomotopyTorsionTheory T F ↔
      ∀ X : B, ∃ (T_X F_X : B) (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)),
        T T_X ∧ F F_X ∧ Θ.IsHomotopyExact t f ξ ∧ Mono t ∧ Epi f := by
  refine ⟨fun hQP X ↦ ?_, fun hEx ↦ ⟨hTF, fun X T₁ F₁ t₁ f₁ ξ₁ hT₁ hF₁ hex₁ ↦ ?_⟩⟩
  · obtain ⟨T_X, F_X, t, f, ξ, hT, hF, hex⟩ := hTF.exists_presentation X
    exact ⟨T_X, F_X, t, f, ξ, hT, hF, hex, hQP.2 t f ξ hT hF hex⟩
  · obtain ⟨T₂, F₂, t₂, f₂, ξ₂, hT₂, hF₂, hex₂, hm, he⟩ := hEx X
    have ht : (hTF.uniqueIsoLeft hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).hom ≫ t₂ = t₁ :=
      hTF.uniqueIsoLeft_hom_comp hT₁ hF₁ hex₁ hT₂ hF₂ hex₂
    have hf : f₂ ≫ (hTF.uniqueIsoRight hT₁ hF₁ hex₁ hT₂ hF₂ hex₂).inv = f₁ :=
      hTF.comp_uniqueIsoRight_inv hT₁ hF₁ hex₁ hT₂ hF₂ hex₂
    exact ⟨ht ▸ mono_comp _ t₂, hf ▸ epi_comp f₂ _⟩

section PresentationChar
variable {X T_X F_X : B} {t : T_X ⟶ X} {f : X ⟶ F_X} {ξ : Θ.hom (t ≫ f)}
  (hT : T T_X) (hF : F F_X) (hex : Θ.IsHomotopyExact t f ξ)
include hT hF hex

/-- Four-way `List.TFAE` characterization of `F X` in a `Θ`-homotopy torsion theory for any
`Θ`-exact `(T, F)`-presentation `(T_X, t, ξ, f, F_X)` of `X`. -/
theorem right_tfae :
    List.TFAE [F X, IsIso f, Nonempty (Θ.hom t), ∀ ⦃W : B⦄, T W → Θ.IsOrthogonal W X] := by
  have := hTF.isClosedUnderIsomorphisms_right
  tfae_have 1 → 4 := fun hFX _ hTW ↦ hTF.isOrthogonal hTW hFX
  tfae_have 4 → 3 := fun hall ↦ (hall hT).nonempty t
  tfae_have 3 → 2 := hex.2.isIso_of_nonempty_hom_of_isOrthogonal (hTF.isOrthogonal hT hF)
  tfae_have 2 → 1 := fun _ ↦ F.prop_of_iso (asIso f).symm hF
  tfae_finish

/-- For any `Θ`-exact `(T, F)`-presentation `(T_X, t, ξ, f, F_X)` of `X`, `F X` iff `IsIso f`. -/
theorem right_iff_isIso : F X ↔ IsIso f := (hTF.right_tfae hT hF hex).out 1 2

/-- For any `Θ`-exact `(T, F)`-presentation `(T_X, t, ξ, f, F_X)` of `X`, `F X` iff
`Nonempty (Θ.hom t)`. -/
theorem right_iff_nonempty_hom : F X ↔ Nonempty (Θ.hom t) := (hTF.right_tfae hT hF hex).out 1 3

/-- Four-way `List.TFAE` characterization of `T X` in a `Θ`-homotopy torsion theory for any
`Θ`-exact `(T, F)`-presentation `(T_X, t, ξ, f, F_X)` of `X`. -/
theorem left_tfae :
    List.TFAE [T X, IsIso t, Nonempty (Θ.hom f), ∀ ⦃W : B⦄, F W → Θ.IsOrthogonal X W] := by
  have := hTF.isClosedUnderIsomorphisms_left
  tfae_have 1 → 4 := fun hTX _ hFW ↦ hTF.isOrthogonal hTX hFW
  tfae_have 4 → 3 := fun hall ↦ (hall hF).nonempty f
  tfae_have 3 → 2 := hex.1.isIso_of_nonempty_hom_of_isOrthogonal (hTF.isOrthogonal hT hF)
  tfae_have 2 → 1 := fun _ ↦ T.prop_of_iso (asIso t) hT
  tfae_finish

/-- For any `Θ`-exact `(T, F)`-presentation `(T_X, t, ξ, f, F_X)` of `X`, `T X` iff `IsIso t`. -/
theorem left_iff_isIso : T X ↔ IsIso t := (hTF.left_tfae hT hF hex).out 1 2

/-- For any `Θ`-exact `(T, F)`-presentation `(T_X, t, ξ, f, F_X)` of `X`, `T X` iff
`Nonempty (Θ.hom f)`. -/
theorem left_iff_nonempty_hom : T X ↔ Nonempty (Θ.hom f) := (hTF.left_tfae hT hF hex).out 1 3

/-- If the torsion part `T_X` of a `Θ`-exact `(T, F)`-presentation of `X` is `Θ`-trivial, then
`F X`. -/
theorem right_of_trivialObj_left (hTriv : Θ.trivialObj T_X) : F X :=
  let ⟨φ⟩ := hTriv
  (hTF.right_iff_nonempty_hom hT hF hex).2 ⟨Θ.congr (Category.id_comp t) (Θ.whiskerRight φ t)⟩

/-- If `(T_X, t, ξ)` is a strong `Θ`-homotopy kernel of `f`, then `F X` iff `Θ.trivialObj T_X`. -/
theorem right_iff_trivialObj_left_of_isStrong (hs : Θ.IsStrongHomotopyKernel t f ξ) :
    F X ↔ Θ.trivialObj T_X :=
  ⟨fun hFX ↦ have := (hTF.right_iff_isIso hT hF hex).1 hFX
      IsHomotopyKernel.trivialObj_of_isStrong_of_isIso hs,
   hTF.right_of_trivialObj_left hT hF hex⟩

/-- If `Θ.associatedIdeal` is a closed ideal, then `F X` iff `Θ.trivialObj T_X`. -/
theorem right_iff_trivialObj_left_of_isClosedIdeal
    [MorphismProperty.IsClosedIdeal Θ.associatedIdeal] :
    F X ↔ Θ.trivialObj T_X := by
  refine ⟨fun hFX ↦ ?_, hTF.right_of_trivialObj_left hT hF hex⟩
  have := (hTF.right_iff_isIso hT hF hex).1 hFX
  have ht : Θ.associatedIdeal t :=
    (Θ.associatedIdeal_iff t).2 ⟨Θ.congr (by simp) (Θ.whiskerRight ξ (inv f))⟩
  obtain ⟨Z, hZ, u, v, rfl⟩ := (CategoryTheory.ObjectProperty.factorsThrough_iff _ t).1
    ((Θ.associatedIdeal_iff_factorsThrough_trivialObj t).1 ht)
  have ⟨ζ⟩ := hZ
  let φ : Θ.hom (v ≫ f) := Θ.whiskerRight (Θ.congr (Category.id_comp v) (Θ.whiskerRight ζ v)) f
  let v' : Z ⟶ T_X := hex.1.lift v φ
  have huv : u ≫ v' = 𝟙 T_X :=
    hex.1.hom_ext_congr (by simp [v']) ((hTF.isOrthogonal hT hF).subsingleton _ |>.elim _ _)
  exact Θ.trivialObj.prop_of_retract ⟨u, v', huv⟩ hZ

/-- If the torsion-free part `F_X` of a `Θ`-exact `(T, F)`-presentation of `X` is `Θ`-trivial, then
`T X`. -/
theorem left_of_trivialObj_right (hTriv : Θ.trivialObj F_X) : T X :=
  hTF.op.right_of_trivialObj_left hF hT ((isHomotopyExact_op_iff Θ t f ξ).2 hex) hTriv

/-- If `(F_X, f, ξ)` is a strong `Θ`-homotopy cokernel of `t`, then `T X` iff
`Θ.trivialObj F_X`. -/
theorem left_iff_trivialObj_right_of_isStrong (hs : Θ.IsStrongHomotopyCokernel t f ξ) :
    T X ↔ Θ.trivialObj F_X :=
  hTF.op.right_iff_trivialObj_left_of_isStrong hF hT ((isHomotopyExact_op_iff Θ t f ξ).2 hex)
    ((isStrongHomotopyKernel_op_iff Θ t f ξ).2 hs)

/-- If `Θ.associatedIdeal` is a closed ideal, then `T X` iff `Θ.trivialObj F_X`. -/
theorem left_iff_trivialObj_right_of_isClosedIdeal
    [MorphismProperty.IsClosedIdeal Θ.associatedIdeal] :
    T X ↔ Θ.trivialObj F_X :=
  hTF.op.right_iff_trivialObj_left_of_isClosedIdeal hF hT ((isHomotopyExact_op_iff Θ t f ξ).2 hex)

/-- Canonical identity-right presentation `(T_X, t, f⁻¹ ∘ ξ, 𝟙 X, X)` for `X ∈ F` from any
`Θ`-exact `(T, F)`-presentation of `X`. -/
theorem exists_isHomotopyExact_id_right_of_mem (hFX : F X) :
    ∃ ξ' : Θ.hom (t ≫ 𝟙 X), Θ.IsHomotopyExact t (𝟙 X) ξ' :=
  have := (hTF.right_iff_isIso hT hF hex).1 hFX
  ⟨_, hex.id_of_isIso_right⟩

/-- Canonical identity-left presentation `(X, 𝟙 X, ξ ∘ t⁻¹, f, F_X)` for `X ∈ T` from any
`Θ`-exact `(T, F)`-presentation of `X`. -/
theorem exists_isHomotopyExact_id_left_of_mem (hTX : T X) :
    ∃ ξ' : Θ.hom (𝟙 X ≫ f), Θ.IsHomotopyExact (𝟙 X) f ξ' :=
  have := (hTF.left_iff_isIso hT hF hex).1 hTX
  ⟨_, hex.id_of_isIso_left⟩
end PresentationChar

/-- In a `Θ`-homotopy torsion theory, `F X` iff every `W ∈ T` is `Θ`-orthogonal to `X`. -/
theorem right_iff_forall_isOrthogonal (X : B) : F X ↔ ∀ ⦃W : B⦄, T W → Θ.IsOrthogonal W X :=
  (hTF.right_tfae (hTF.torsionObj_mem X) (hTF.torsionFreeObj_mem X)
    (hTF.isHomotopyExact_presentation X)).out 1 4

/-- In a `Θ`-homotopy torsion theory, `T X` iff `X` is `Θ`-orthogonal to every `W ∈ F`. -/
theorem left_iff_forall_isOrthogonal (X : B) : T X ↔ ∀ ⦃W : B⦄, F W → Θ.IsOrthogonal X W :=
  (hTF.left_tfae (hTF.torsionObj_mem X) (hTF.torsionFreeObj_mem X)
    (hTF.isHomotopyExact_presentation X)).out 1 4

/-- The torsion-free class `F` of a `Θ`-homotopy torsion theory is stable under retracts. -/
theorem isStableUnderRetracts_right : F.IsStableUnderRetracts where
  of_retract {X _} r hY :=
    let ⟨lam⟩ := (hTF.isOrthogonal (hTF.torsionObj_mem X) hY).nonempty (hTF.torsionHom X ≫ r.i)
    (hTF.right_iff_nonempty_hom (hTF.torsionObj_mem X) (hTF.torsionFreeObj_mem X)
      (hTF.isHomotopyExact_presentation X)).2
      ⟨Θ.congr (by simp [r.retract]) (Θ.whiskerRight lam r.r)⟩

/-- The torsion class `T` of a `Θ`-homotopy torsion theory is stable under retracts. -/
theorem isStableUnderRetracts_left : T.IsStableUnderRetracts where
  of_retract r hY := hTF.op.isStableUnderRetracts_right.of_retract r.op hY

/-- Three-way `List.TFAE` characterization of `T ⊓ F`: an object lies in `T ⊓ F` iff `Θ.hom (𝟙 X)`
is a singleton iff `X` is `Θ`-trivial. -/
theorem trivialObj_tfae (X : B) :
    List.TFAE [T X ∧ F X, Nonempty (Θ.hom (𝟙 X)) ∧ Subsingleton (Θ.hom (𝟙 X)), Θ.trivialObj X] := by
  tfae_have 1 → 2 := fun ⟨hTX, hFX⟩ ↦ hTF.isOrthogonal hTX hFX (𝟙 X)
  tfae_have 2 → 3 := fun h ↦ h.1
  tfae_have 3 → 1 := fun hX ↦ by
    have hO := hTF.isOrthogonal (hTF.torsionObj_mem X) (hTF.torsionFreeObj_mem X)
    have := ((hTF.isHomotopyExact_presentation X).1.isIso_and_trivialObj_of_trivialObj_dom hX hO).1
    have := ((hTF.isHomotopyExact_presentation X).2.isIso_and_trivialObj_of_trivialObj_cod hX hO).1
    exact ⟨(hTF.left_iff_isIso (hTF.torsionObj_mem X) (hTF.torsionFreeObj_mem X)
        (hTF.isHomotopyExact_presentation X)).2 inferInstance,
      (hTF.right_iff_isIso (hTF.torsionObj_mem X) (hTF.torsionFreeObj_mem X)
        (hTF.isHomotopyExact_presentation X)).2 inferInstance⟩
  tfae_finish

/-- An object `X` belongs to `T ⊓ F` iff `X` is `Θ`-trivial. -/
theorem mem_inf_iff (X : B) : (T X ∧ F X) ↔ Θ.trivialObj X := (hTF.trivialObj_tfae X).out 1 3

/-- In any `Θ`-homotopy torsion theory, `T ⊓ F = Θ.trivialObj`. -/
theorem inf_eq_trivialObj : T ⊓ F = Θ.trivialObj := by ext X; exact hTF.mem_inf_iff X

/-- Every `X ∈ F` admits a canonical `Θ`-exact presentation `(T_X, t, ξ, 𝟙 X, X)` with right leg
`𝟙 X`; in particular, `𝟙 X` admits a `Θ`-homotopy kernel in `T`. -/
theorem exists_id_right_presentation {X : B} (hFX : F X) :
    ∃ (T_X : B) (t : T_X ⟶ X) (ξ : Θ.hom (t ≫ 𝟙 X)), T T_X ∧ Θ.IsHomotopyExact t (𝟙 X) ξ :=
  let ⟨ξ', hex'⟩ := hTF.exists_isHomotopyExact_id_right_of_mem (hTF.torsionObj_mem X)
    (hTF.torsionFreeObj_mem X) (hTF.isHomotopyExact_presentation X) hFX
  ⟨hTF.torsionObj X, hTF.torsionHom X, ξ', hTF.torsionObj_mem X, hex'⟩

/-- Every `X ∈ T` admits a canonical `Θ`-exact presentation `(X, 𝟙 X, ξ, f, F_X)` with left leg
`𝟙 X`; in particular, `𝟙 X` admits a `Θ`-homotopy cokernel in `F`. -/
theorem exists_id_left_presentation {X : B} (hTX : T X) :
    ∃ (F_X : B) (f : X ⟶ F_X) (ξ : Θ.hom (𝟙 X ≫ f)), F F_X ∧ Θ.IsHomotopyExact (𝟙 X) f ξ :=
  let ⟨ξ', hex'⟩ := hTF.exists_isHomotopyExact_id_left_of_mem (hTF.torsionObj_mem X)
    (hTF.torsionFreeObj_mem X) (hTF.isHomotopyExact_presentation X) hTX
  ⟨hTF.torsionFreeObj X, hTF.torsionFreeHom X, ξ', hTF.torsionFreeObj_mem X, hex'⟩

/-! ### Coreflectivity of `T` and reflectivity of `F` -/

/-- Morphisms out of `F(X)` in `F.FullSubcategory` are determined by `torsionFreeHom X`. -/
lemma reflector_hom_ext {X : B} {Y : CategoryTheory.ObjectProperty.FullSubcategory F}
    {u v :
      (⟨hTF.torsionFreeObj X, hTF.torsionFreeObj_mem X⟩ :
        CategoryTheory.ObjectProperty.FullSubcategory F) ⟶ Y}
    (h : hTF.torsionFreeHom X ≫ u.hom = hTF.torsionFreeHom X ≫ v.hom) : u = v :=
  F.hom_ext <| (hTF.isHomotopyExact_presentation X).isHomotopyCokernel.hom_ext_congr h
    ((hTF.isOrthogonal (hTF.torsionObj_mem X) Y.property).subsingleton _ |>.elim _ _)

/-- The reflector functor `B ⥤ F.FullSubcategory` sending `X` to its chosen torsion-free part. -/
@[expose, implicit_reducible] noncomputable def reflectorFunctor :
    B ⥤ CategoryTheory.ObjectProperty.FullSubcategory F where
  obj X := ⟨hTF.torsionFreeObj X, hTF.torsionFreeObj_mem X⟩
  map {X Y} g := CategoryTheory.ObjectProperty.homMk <|
    (hTF.isHomotopyExact_presentation X).isHomotopyCokernel.desc (g ≫ hTF.torsionFreeHom Y)
      ((hTF.isOrthogonal (hTF.torsionObj_mem X) (hTF.torsionFreeObj_mem Y)).unique _).default
  map_id _ := hTF.reflector_hom_ext (by simp)
  map_comp _ _ := hTF.reflector_hom_ext (by simp)

@[reassoc (attr := simp)] lemma torsionFreeHom_comp_reflectorFunctor_map {X Y : B} (g : X ⟶ Y) :
    hTF.torsionFreeHom X ≫ (hTF.reflectorFunctor.map g).hom = g ≫ hTF.torsionFreeHom Y :=
  (hTF.isHomotopyExact_presentation X).isHomotopyCokernel.comp_desc _ _

/-- The reflection adjunction `hTF.reflectorFunctor ⊣ F.ι`. -/
@[expose] noncomputable def reflectorAdjunction : hTF.reflectorFunctor ⊣ F.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun u ↦ hTF.torsionFreeHom X ≫ u.hom
          invFun := fun h ↦ CategoryTheory.ObjectProperty.homMk <|
            (hTF.isHomotopyExact_presentation X).isHomotopyCokernel.desc h
              ((hTF.isOrthogonal (hTF.torsionObj_mem X) Y.property).unique _).default
          left_inv := fun _ ↦ hTF.reflector_hom_ext (by simp)
          right_inv := fun h ↦
            (hTF.isHomotopyExact_presentation X).isHomotopyCokernel.comp_desc h _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ hTF.reflector_hom_ext (by simp)
      homEquiv_naturality_right := fun _ _ ↦ (Category.assoc _ _ _).symm }

@[simp] lemma reflectorAdjunction_unit_app (X : B) :
    hTF.reflectorAdjunction.unit.app X = hTF.torsionFreeHom X := by
  simp [reflectorAdjunction, reflectorFunctor]

/-- In any `Θ`-homotopy torsion theory, the full subcategory `F` is reflective in `B`. -/
@[expose, instance_reducible] noncomputable def reflective : Reflective F.ι :=
  ⟨hTF.reflectorFunctor, hTF.reflectorAdjunction⟩

/-- Uniqueness of morphisms into `T(X)` in `T.FullSubcategory` determined on `torsionHom X`. -/
lemma coreflector_hom_ext {Y : CategoryTheory.ObjectProperty.FullSubcategory T} {X : B}
    {u v : Y ⟶
      (⟨hTF.torsionObj X, hTF.torsionObj_mem X⟩ :
        CategoryTheory.ObjectProperty.FullSubcategory T)}
    (h : u.hom ≫ hTF.torsionHom X = v.hom ≫ hTF.torsionHom X) : u = v :=
  T.hom_ext <| (hTF.isHomotopyExact_presentation X).isHomotopyKernel.hom_ext_congr h
    ((hTF.isOrthogonal Y.property (hTF.torsionFreeObj_mem X)).subsingleton _ |>.elim _ _)

/-- The coreflector functor `B ⥤ T.FullSubcategory` sending `X` to its chosen torsion part. -/
@[expose, implicit_reducible] noncomputable def coreflectorFunctor :
    B ⥤ CategoryTheory.ObjectProperty.FullSubcategory T where
  obj X := ⟨hTF.torsionObj X, hTF.torsionObj_mem X⟩
  map {X Y} g := CategoryTheory.ObjectProperty.homMk <|
    (hTF.isHomotopyExact_presentation Y).isHomotopyKernel.lift (hTF.torsionHom X ≫ g)
      ((hTF.isOrthogonal (hTF.torsionObj_mem X) (hTF.torsionFreeObj_mem Y)).unique _).default
  map_id _ := hTF.coreflector_hom_ext (by simp)
  map_comp _ _ := hTF.coreflector_hom_ext (by simp)

@[reassoc (attr := simp)] lemma coreflectorFunctor_map_comp_torsionHom {X Y : B} (g : X ⟶ Y) :
    (hTF.coreflectorFunctor.map g).hom ≫ hTF.torsionHom Y = hTF.torsionHom X ≫ g :=
  (hTF.isHomotopyExact_presentation Y).isHomotopyKernel.lift_comp _ _

/-- The coreflection adjunction `T.ι ⊣ hTF.coreflectorFunctor`. -/
@[expose] noncomputable def coreflectorAdjunction : T.ι ⊣ hTF.coreflectorFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X ↦
        { toFun := fun h ↦ CategoryTheory.ObjectProperty.homMk <|
            (hTF.isHomotopyExact_presentation X).isHomotopyKernel.lift h
              ((hTF.isOrthogonal Y.property (hTF.torsionFreeObj_mem X)).unique _).default
          invFun := fun v ↦ v.hom ≫ hTF.torsionHom X
          left_inv := fun h ↦
            (hTF.isHomotopyExact_presentation X).isHomotopyKernel.lift_comp h _
          right_inv := fun _ ↦ hTF.coreflector_hom_ext (by simp) }
      homEquiv_naturality_left_symm := fun _ _ ↦ Category.assoc _ _ _
      homEquiv_naturality_right := fun _ _ ↦ hTF.coreflector_hom_ext (by simp) }

@[simp] lemma coreflectorAdjunction_counit_app (X : B) :
    hTF.coreflectorAdjunction.counit.app X = hTF.torsionHom X := by
  simp [coreflectorAdjunction]

/-- In any `Θ`-homotopy torsion theory, the full subcategory `T` is coreflective in `B`. -/
@[expose, instance_reducible] noncomputable def coreflective : Coreflective T.ι :=
  ⟨hTF.coreflectorFunctor, hTF.coreflectorAdjunction⟩
end General
end IsHomotopyTorsionTheory

/-! ## Comparison with ideal kernels, ideal torsion theories, and pretorsion theories -/

section IdealComparison
universe w v u
variable {B : Type u} [Category.{v} B]

/-- For a discrete structure of nullhomotopies `Θ`, `Θ`-homotopy kernels coincide with
`Θ.associatedIdeal`-ideal kernels. -/
theorem isHomotopyKernel_iff_isIdealKernel_of_isDiscrete {Θ : NullhomotopyStructure.{w} B}
    (hΘ : Θ.IsDiscrete) {N X Y : B} (n : N ⟶ X) (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) :
    Θ.IsHomotopyKernel n g ν ↔ MorphismProperty.IsIdealKernel Θ.associatedIdeal n g := by
  refine ⟨fun hn ↦ ⟨(Θ.associatedIdeal_iff _).2 ⟨ν⟩, fun W f hf ↦ ?_⟩, fun hk W f φ ↦ ?_⟩
  · obtain ⟨φ⟩ := (Θ.associatedIdeal_iff _).1 hf
    refine ⟨hn.lift f φ, hn.lift_comp f φ, fun f' hf' ↦ hn.eq_lift hf' ?_⟩
    exact (Θ.congr_eq_iff_heq (by rw [← Category.assoc, hf'])).1 ((hΘ _).elim _ _)
  · have hf : Θ.associatedIdeal (f ≫ g) := (Θ.associatedIdeal_iff _).2 ⟨φ⟩
    refine ⟨hk.lift f hf, ⟨hk.lift_comp f hf, ?_⟩, fun f' ⟨hf', _⟩ ↦ hk.eq_lift hf hf'⟩
    exact (Θ.congr_eq_iff_heq (by rw [← Category.assoc, hk.lift_comp f hf])).1 ((hΘ _).elim _ _)

/-- Existential form of the discrete kernel equivalence: `n` underlies a `Θ`-homotopy kernel of `g`
iff `n` is a `Θ.associatedIdeal`-ideal kernel of `g`. -/
theorem exists_isHomotopyKernel_iff_isIdealKernel_of_isDiscrete {Θ : NullhomotopyStructure.{w} B}
    (hΘ : Θ.IsDiscrete) {N X Y : B} (n : N ⟶ X) (g : X ⟶ Y) :
    (∃ ν : Θ.hom (n ≫ g), Θ.IsHomotopyKernel n g ν) ↔
      MorphismProperty.IsIdealKernel Θ.associatedIdeal n g :=
  ⟨fun ⟨ν, hn⟩ ↦ (isHomotopyKernel_iff_isIdealKernel_of_isDiscrete hΘ n g ν).1 hn,
   fun hk ↦ let ⟨ν⟩ := (Θ.associatedIdeal_iff _).1 hk.comp_mem
     ⟨ν, (isHomotopyKernel_iff_isIdealKernel_of_isDiscrete hΘ n g ν).2 hk⟩⟩

/-- For a discrete structure of nullhomotopies `Θ`, `Θ`-homotopy cokernels coincide with
`Θ.associatedIdeal`-ideal cokernels. -/
theorem isHomotopyCokernel_iff_isIdealCokernel_of_isDiscrete {Θ : NullhomotopyStructure.{w} B}
    (hΘ : Θ.IsDiscrete) {X Y Q : B} (g : X ⟶ Y) (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)) :
    Θ.IsHomotopyCokernel g q θ ↔ MorphismProperty.IsIdealCokernel Θ.associatedIdeal g q := by
  rw [← isHomotopyKernel_op_iff, ← MorphismProperty.isIdealKernel_op_iff]
  exact isHomotopyKernel_iff_isIdealKernel_of_isDiscrete ((isDiscrete_op_iff Θ).2 hΘ) q.op g.op θ

/-- Existential form of the discrete cokernel equivalence: `q` underlies a `Θ`-homotopy cokernel of
`g` iff `q` is a `Θ.associatedIdeal`-ideal cokernel of `g`. -/
theorem exists_isHomotopyCokernel_iff_isIdealCokernel_of_isDiscrete
    {Θ : NullhomotopyStructure.{w} B} (hΘ : Θ.IsDiscrete) {X Y Q : B} (g : X ⟶ Y) (q : Y ⟶ Q) :
    (∃ θ : Θ.hom (g ≫ q), Θ.IsHomotopyCokernel g q θ) ↔
      MorphismProperty.IsIdealCokernel Θ.associatedIdeal g q :=
  ⟨fun ⟨θ, hq⟩ ↦ (isHomotopyCokernel_iff_isIdealCokernel_of_isDiscrete hΘ g q θ).1 hq,
   fun hc ↦ let ⟨θ⟩ := (Θ.associatedIdeal_iff _).1 hc.comp_mem
     ⟨θ, (isHomotopyCokernel_iff_isIdealCokernel_of_isDiscrete hΘ g q θ).2 hc⟩⟩

/-- For a discrete structure of nullhomotopies `Θ`, `Θ`-homotopy exactness coincides with
`Θ.associatedIdeal`-ideal exactness. -/
theorem isHomotopyExact_iff_isIdealExact_of_isDiscrete {Θ : NullhomotopyStructure.{w} B}
    (hΘ : Θ.IsDiscrete) {T_X X F_X : B} (t : T_X ⟶ X) (f : X ⟶ F_X) (ξ : Θ.hom (t ≫ f)) :
    Θ.IsHomotopyExact t f ξ ↔ MorphismProperty.IsIdealExact Θ.associatedIdeal t f := by
  rw [isHomotopyExact_iff, MorphismProperty.isIdealExact_iff,
    isHomotopyKernel_iff_isIdealKernel_of_isDiscrete hΘ t f ξ,
    isHomotopyCokernel_iff_isIdealCokernel_of_isDiscrete hΘ t f ξ]

/-- Existential form of the discrete exactness equivalence. -/
theorem exists_isHomotopyExact_iff_isIdealExact_of_isDiscrete {Θ : NullhomotopyStructure.{w} B}
    (hΘ : Θ.IsDiscrete) {T_X X F_X : B} (t : T_X ⟶ X) (f : X ⟶ F_X) :
    (∃ ξ : Θ.hom (t ≫ f), Θ.IsHomotopyExact t f ξ) ↔
      MorphismProperty.IsIdealExact Θ.associatedIdeal t f :=
  ⟨fun ⟨ξ, hex⟩ ↦ (isHomotopyExact_iff_isIdealExact_of_isDiscrete hΘ t f ξ).1 hex,
   fun hex ↦ let ⟨ξ⟩ := (Θ.associatedIdeal_iff _).1 hex.comp_mem
     ⟨ξ, (isHomotopyExact_iff_isIdealExact_of_isDiscrete hΘ t f ξ).2 hex⟩⟩

/-- For an arbitrary (not necessarily discrete) `Θ`, if `g : X ⟶ Y` admits both a `Θ`-homotopy
kernel `(N, n, ν)` and a `Θ.associatedIdeal`-ideal kernel `(K, k)`, then `K` is a retract of `N`
over `X`. -/
theorem exists_retract_over_of_isHomotopyKernel_of_isIdealKernel {Θ : NullhomotopyStructure.{w} B}
    {N K X Y : B} {n : N ⟶ X} {k : K ⟶ X} {g : X ⟶ Y} {ν : Θ.hom (n ≫ g)}
    (hn : Θ.IsHomotopyKernel n g ν)
    (hk : MorphismProperty.IsIdealKernel Θ.associatedIdeal k g) :
    ∃ (s : K ⟶ N) (r : N ⟶ K), s ≫ r = 𝟙 K ∧ s ≫ n = k ∧ r ≫ k = n := by
  obtain ⟨φ⟩ := (Θ.associatedIdeal_iff _).1 hk.comp_mem
  have hν : Θ.associatedIdeal (n ≫ g) := (Θ.associatedIdeal_iff _).2 ⟨ν⟩
  have := hk.mono
  refine ⟨hn.lift k φ, hk.lift n hν, (cancel_mono k).1 ?_, hn.lift_comp k φ, hk.lift_comp n hν⟩
  rw [Category.assoc, hk.lift_comp, hn.lift_comp, Category.id_comp]

/-- Dual retract comparison for cokernels: for an arbitrary `Θ`, if `g : X ⟶ Y` admits both a
`Θ`-homotopy cokernel `(Q, q, θ)` and a `Θ.associatedIdeal`-ideal cokernel `(C, c)`, then `C` is a
retract of `Q` under `Y`. -/
theorem exists_retract_under_of_isHomotopyCokernel_of_isIdealCokernel
    {Θ : NullhomotopyStructure.{w} B} {X Y Q C : B} {g : X ⟶ Y} {q : Y ⟶ Q} {c : Y ⟶ C}
    {θ : Θ.hom (g ≫ q)} (hq : Θ.IsHomotopyCokernel g q θ)
    (hc : MorphismProperty.IsIdealCokernel Θ.associatedIdeal g c) :
    ∃ (s : C ⟶ Q) (r : Q ⟶ C), s ≫ r = 𝟙 C ∧ c ≫ s = q ∧ q ≫ r = c := by
  obtain ⟨ψ⟩ := (Θ.associatedIdeal_iff _).1 hc.comp_mem
  have hθ : Θ.associatedIdeal (g ≫ q) := (Θ.associatedIdeal_iff _).2 ⟨θ⟩
  have := hc.epi
  refine ⟨hc.desc q hθ, hq.desc c ψ, (cancel_epi c).1 ?_, hc.comp_desc q hθ, hq.comp_desc c ψ⟩
  rw [← Category.assoc, hc.comp_desc, hq.comp_desc, Category.comp_id]

/-- For a discrete structure of nullhomotopies `Θ`, `Θ`-homotopy torsion theories coincide with
`Θ.associatedIdeal`-ideal torsion theories. -/
theorem isHomotopyTorsionTheory_iff_isIdealTorsionTheory_of_isDiscrete
    {Θ : NullhomotopyStructure.{w} B} (hΘ : Θ.IsDiscrete) (T F : ObjectProperty B) :
    Θ.IsHomotopyTorsionTheory T F ↔
      MorphismProperty.IsIdealTorsionTheory Θ.associatedIdeal T F := by
  rw [isHomotopyTorsionTheory_iff, MorphismProperty.isIdealTorsionTheory_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun X ↦ exists_congr fun T_X ↦ exists_congr fun F_X ↦
      exists_congr fun t ↦ exists_congr fun f ↦ ?_
    rw [← exists_isHomotopyExact_iff_isIdealExact_of_isDiscrete hΘ t f]
    exact ⟨fun ⟨ξ, hT, hF, hex⟩ ↦ ⟨hT, hF, ξ, hex⟩, fun ⟨hT, hF, ξ, hex⟩ ↦ ⟨ξ, hT, hF, hex⟩⟩
  · exact ⟨fun h _ _ k hX hY ↦ (Θ.associatedIdeal_iff k).2 ((h hX hY).nonempty k),
      fun h _ _ hX hY k ↦ ⟨(Θ.associatedIdeal_iff k).1 (h k hX hY), hΘ k⟩⟩

/-- For any two-sided ideal `Z`, `Z.toNullhomotopyStructure`-homotopy torsion theories coincide
with `Z`-ideal torsion theories. -/
theorem isHomotopyTorsionTheory_toNullhomotopyStructure_iff (Z : CategoryTheory.MorphismProperty B)
    [MorphismProperty.IsIdeal Z] (T F : ObjectProperty B) :
    (MorphismProperty.toNullhomotopyStructure.{w} Z).IsHomotopyTorsionTheory T F ↔
      MorphismProperty.IsIdealTorsionTheory Z T F := by
  rw [isHomotopyTorsionTheory_iff_isIdealTorsionTheory_of_isDiscrete
    (MorphismProperty.isDiscrete_toNullhomotopyStructure.{w} Z),
    MorphismProperty.associatedIdeal_toNullhomotopyStructure.{w} Z]

/-- Passage from quasi-proper weak `Θ`-homotopy torsion theories to `Θ.associatedIdeal`-ideal
torsion theories (forgetting the nullhomotopy witnesses). -/
theorem IsQuasiProperWeakHomotopyTorsionTheory.isIdealTorsionTheory
    {Θ : NullhomotopyStructure.{w} B} {T F : ObjectProperty B}
    (hQP : Θ.IsQuasiProperWeakHomotopyTorsionTheory T F) :
    MorphismProperty.IsIdealTorsionTheory Θ.associatedIdeal T F := by
  refine ⟨hQP.1.isClosedUnderIsomorphisms_left, hQP.1.isClosedUnderIsomorphisms_right, fun X ↦ ?_,
    fun _ _ h hX hY ↦ (Θ.associatedIdeal_iff h).2 (hQP.1.nonempty_hom h hX hY)⟩
  obtain ⟨T_X, F_X, t, f, ξ, hT, hF, hex⟩ := hQP.1.exists_presentation X
  have ⟨hm, he⟩ := hQP.2 t f ξ hT hF hex
  refine ⟨T_X, F_X, t, f, hT, hF, ?_, ?_⟩
  · refine ⟨(Θ.associatedIdeal_iff _).2 ⟨ξ⟩, fun W g hg ↦ ?_⟩
    obtain ⟨φ⟩ := (Θ.associatedIdeal_iff _).1 hg
    exact ⟨hex.1.lift g φ, hex.1.lift_comp g φ,
      fun g' hg' ↦ (cancel_mono t).1 (hg'.trans (hex.1.lift_comp g φ).symm)⟩
  · refine ⟨(Θ.associatedIdeal_iff _).2 ⟨ξ⟩, fun W h hh ↦ ?_⟩
    obtain ⟨ψ⟩ := (Θ.associatedIdeal_iff _).1 hh
    exact ⟨hex.2.desc h ψ, hex.2.comp_desc h ψ,
      fun h' hh' ↦ (cancel_epi f).1 (hh'.trans (hex.2.comp_desc h ψ).symm)⟩

/-- Every quasi-proper `Θ`-homotopy torsion theory is a `Θ.associatedIdeal`-ideal torsion theory. -/
theorem IsQuasiProperHomotopyTorsionTheory.isIdealTorsionTheory {Θ : NullhomotopyStructure.{w} B}
    {T F : ObjectProperty B} (hQP : Θ.IsQuasiProperHomotopyTorsionTheory T F) :
    MorphismProperty.IsIdealTorsionTheory Θ.associatedIdeal T F :=
  hQP.toIsQuasiProperWeakHomotopyTorsionTheory.isIdealTorsionTheory

/-- Every quasi-proper weak `Θ`-homotopy torsion theory whose associated ideal is closed is a
pretorsion theory. -/
theorem IsQuasiProperWeakHomotopyTorsionTheory.isPretorsionTheory {Θ : NullhomotopyStructure.{w} B}
    [MorphismProperty.IsClosedIdeal Θ.associatedIdeal] {T F : ObjectProperty B}
    (hQP : Θ.IsQuasiProperWeakHomotopyTorsionTheory T F) :
    ObjectProperty.IsPretorsionTheory T F :=
  hQP.isIdealTorsionTheory.isPretorsionTheory
end IdealComparison
end NullhomotopyStructure

section PretorsionEquivalence
universe v u

/-- Pretorsion theories in `B` are precisely the `Θ`-homotopy torsion theories with respect to
discrete structures of nullhomotopies `Θ` whose associated ideal is closed. -/
theorem ObjectProperty.isPretorsionTheory_iff_exists_discrete_closed {B : Type u} [Category.{v} B]
    (T F : CategoryTheory.ObjectProperty B) :
    ObjectProperty.IsPretorsionTheory T F ↔
      ∃ (Θ : NullhomotopyStructure.{v} B),
        Θ.IsDiscrete ∧ MorphismProperty.IsClosedIdeal Θ.associatedIdeal ∧
          Θ.IsHomotopyTorsionTheory T F := by
  rw [ObjectProperty.isPretorsionTheory_iff_exists_isClosedIdeal]
  refine ⟨fun ⟨Z, hC, hTF⟩ ↦ ?_, fun ⟨Θ, hD, hC, hTF⟩ ↦ ?_⟩
  · have := hC.toIsIdeal
    refine ⟨MorphismProperty.toNullhomotopyStructure.{v} Z,
      MorphismProperty.isDiscrete_toNullhomotopyStructure.{v} Z, ?_, ?_⟩
    · rwa [MorphismProperty.associatedIdeal_toNullhomotopyStructure.{v} Z]
    · exact (NullhomotopyStructure.isHomotopyTorsionTheory_toNullhomotopyStructure_iff Z T F).2 hTF
  · exact ⟨Θ.associatedIdeal, hC,
      (NullhomotopyStructure.isHomotopyTorsionTheory_iff_isIdealTorsionTheory_of_isDiscrete
        hD T F).1 hTF⟩
end PretorsionEquivalence

/-! ## Separating counterexample and `[Nontrivial]` non-vacuity witnesses -/

section Witnesses

private lemma isEmpty_bool_iso_prod : IsEmpty (Bool ≅ Bool × Bool) := by
  refine ⟨fun e ↦ ?_⟩
  let g : Bool × Bool → Bool := fun p ↦ e.inv p
  have hinj : Function.Injective g := fun p q hpq ↦ by
    have h1 := congrArg (fun u : Bool × Bool ⟶ Bool × Bool ↦ u p) e.inv_hom_id
    have h2 := congrArg (fun u : Bool × Bool ⟶ Bool × Bool ↦ u q) e.inv_hom_id
    change e.hom (g p) = p at h1; change e.hom (g q) = q at h2; rw [← h1, ← h2, hpq]
  have h1 : g (false, false) ≠ g (false, true) := fun h ↦ by cases hinj h
  have h2 : g (false, false) ≠ g (true, false) := fun h ↦ by cases hinj h
  have h3 : g (false, true) ≠ g (true, false) := fun h ↦ by cases hinj h
  cases ha : g (false, false) <;> cases hb : g (false, true) <;> cases hc : g (true, false) <;>
    simp_all

/-- Separating `[Nontrivial]` counterexample for non-discrete kernel comparison: on `Type` with the
non-discrete preradical nullhomotopy structure induced by `Prod.fst : X × Bool ⟶ X`, the identity
`𝟙 Bool` admits both a `Θ`-homotopy kernel `Bool × Bool` and a `Θ.associatedIdeal`-ideal kernel
`Bool`, which are non-isomorphic (`IsEmpty (Bool ≅ Bool × Bool)`). -/
theorem exists_isHomotopyKernel_and_isIdealKernel_not_iso :
    ∃ (Θ : NullhomotopyStructure.{0} Type) (N K X Y : Type) (n : N ⟶ X) (k : K ⟶ X) (g : X ⟶ Y)
      (ν : Θ.hom (n ≫ g)),
      Nontrivial N ∧ Nontrivial K ∧ ¬ Θ.IsDiscrete ∧
        Θ.IsHomotopyKernel n g ν ∧ MorphismProperty.IsIdealKernel Θ.associatedIdeal k g ∧
        IsEmpty (K ≅ N) := by
  let R : Type ⥤ Type :=
    { obj := fun X ↦ X × Bool, map := fun f ↦ TypeCat.ofHom (fun p ↦ (f p.1, p.2)) }
  let β : R ⟶ 𝟭 Type := { app := fun _ ↦ TypeCat.ofHom _root_.Prod.fst }
  let Θ : NullhomotopyStructure.{0} Type := NullhomotopyStructure.ofPreradical β
  refine ⟨Θ, Bool × Bool, Bool, Bool, Bool, β.app Bool, 𝟙 Bool, 𝟙 Bool,
    ⟨𝟙 (Bool × Bool), by simp⟩, inferInstance, inferInstance, ?_,
    NullhomotopyStructure.isHomotopyKernel_ofPreradical_id β Bool, ?_, isEmpty_bool_iso_prod⟩
  · intro hD
    have hEq := (hD (𝟙 Bool)).elim
      (⟨TypeCat.ofHom (fun b : Bool ↦ (b, false)), rfl⟩ : Θ.hom (𝟙 Bool))
      (⟨TypeCat.ofHom (fun b : Bool ↦ (b, true)), rfl⟩ : Θ.hom (𝟙 Bool))
    exact Bool.false_ne_true (congrArg (fun u : Θ.hom (𝟙 Bool) ↦ (u.1 false).2) hEq)
  · exact (MorphismProperty.isIdealKernel_id_left_iff (𝟙 Bool)).2 <|
      (Θ.associatedIdeal_iff (𝟙 Bool)).2 ⟨⟨TypeCat.ofHom (fun b : Bool ↦ (b, false)), rfl⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsHomotopyTorsionTheory`,
`IsWeakHomotopyTorsionTheory`, and `IsQuasiProperHomotopyTorsionTheory` on `Fin 4` equipped with
the discrete nullhomotopy structure of `(finFourTorsion ⊓ finFourTorsionFree).idealOf`. -/
theorem exists_isHomotopyTorsionTheory_and_not_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ (Θ : NullhomotopyStructure.{0} (Fin 4)),
        Θ.IsDiscrete ∧
          Θ.IsHomotopyTorsionTheory finFourTorsion finFourTorsionFree ∧
          Θ.IsQuasiProperHomotopyTorsionTheory finFourTorsion finFourTorsionFree ∧
          ∃ (T' F' : CategoryTheory.ObjectProperty (Fin 4)),
            T'.Nonempty ∧ F'.Nonempty ∧ T'.IsStableUnderRetracts ∧ F'.IsStableUnderRetracts ∧
              ¬ Θ.IsWeakHomotopyTorsionTheory T' F' := by
  let Z := ObjectProperty.idealOf (finFourTorsion ⊓ finFourTorsionFree)
  let Θ : NullhomotopyStructure.{0} (Fin 4) := MorphismProperty.toNullhomotopyStructure.{0} Z
  have hD : Θ.IsDiscrete := MorphismProperty.isDiscrete_toNullhomotopyStructure.{0} Z
  have hHTT : Θ.IsHomotopyTorsionTheory finFourTorsion finFourTorsionFree :=
    (NullhomotopyStructure.isHomotopyTorsionTheory_toNullhomotopyStructure_iff Z
      finFourTorsion finFourTorsionFree).2
      isPretorsionTheory_finFourTorsion_finFourTorsionFree
  refine ⟨inferInstance, Θ, hD, hHTT, hHTT.isQuasiProper_of_isDiscrete hD,
    fun x ↦ x ≤ 0, fun x ↦ 2 ≤ x, ⟨0, le_rfl⟩, ⟨2, le_rfl⟩,
    ⟨fun r hy ↦ le_antisymm (leOfHom r.r) (leOfHom r.i) ▸ hy⟩,
    ⟨fun r hy ↦ le_antisymm (leOfHom r.r) (leOfHom r.i) ▸ hy⟩, fun hW ↦ ?_⟩
  have hHTT' : Θ.IsHomotopyTorsionTheory (fun x ↦ x ≤ 0) (fun x ↦ 2 ≤ x) :=
    (NullhomotopyStructure.isHomotopyTorsionTheory_iff_isWeak_of_isDiscrete hD _ _).2 hW
  have hId : MorphismProperty.IsIdealTorsionTheory Z (fun x ↦ x ≤ 0) (fun x ↦ 2 ≤ x) :=
    (NullhomotopyStructure.isHomotopyTorsionTheory_toNullhomotopyStructure_iff Z _ _).1 hHTT'
  have h1 : MorphismProperty.trivialObj Z (1 : Fin 4) := ObjectProperty.le_trivialObj_idealOf _
    (1 : Fin 4) ⟨by simp [finFourTorsion_iff], by simp [finFourTorsionFree_iff]⟩
  have hmem : ((fun x : Fin 4 ↦ x ≤ 0) ⊓ (fun x : Fin 4 ↦ 2 ≤ x)) (1 : Fin 4) :=
    hId.inf_eq_trivialObj ▸ h1
  exact absurd hmem.1 (by decide)
end Witnesses

end PaperLib.CategoryTheory
