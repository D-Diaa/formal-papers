module

public import PaperLib.CategoryTheory.Functor.DeltaFunctor.Basic

/-!
# Effaceable Functors and Grothendieck's Universality Criterion

This module introduces Grothendieck's effaceability condition for functors and cohomological
`δ`-functors between abelian categories, characterizes effaceability in terms of vanishing on
injective objects when the domain has enough injectives, proves Grothendieck's universality
theorem (every effaceable `δ`-functor is universal), and constructs degree-shifted `δ`-functors
demonstrating the sharpness of the effaceability hypothesis on `ModuleCat.{0} ℤ`.

## Main declarations

- `PaperLib.CategoryTheory.Functor.IsEffaceable`,
  `PaperLib.CategoryTheory.Functor.isEffaceable_def`,
  `PaperLib.CategoryTheory.Functor.isEffaceable_iff`,
  `PaperLib.CategoryTheory.Functor.IsEffaceable.of_iso`,
  `PaperLib.CategoryTheory.Functor.isEffaceable_iff_of_iso`,
  `PaperLib.CategoryTheory.Functor.isEffaceable_zero`: effaceable functors into a category with
  zero morphisms, invariance under natural isomorphism, and effaceability of the zero functor.
- `PaperLib.CategoryTheory.Functor.IsEffaceable.isZero_of_injective`,
  `PaperLib.CategoryTheory.Functor.isEffaceable_of_forall_injective`,
  `PaperLib.CategoryTheory.Functor.isEffaceable_iff_forall_injective`: characterization of
  effaceable functors via vanishing on injective objects when the domain has enough injectives.
- `PaperLib.CategoryTheory.DeltaFunctor.IsEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.isEffaceable_def`,
  `PaperLib.CategoryTheory.DeltaFunctor.isEffaceable_iff`,
  `PaperLib.CategoryTheory.DeltaFunctor.isEffaceable_iff_succ`,
  `PaperLib.CategoryTheory.DeltaFunctor.IsEffaceable.of_iso`,
  `PaperLib.CategoryTheory.DeltaFunctor.isEffaceable_iff_of_iso`,
  `PaperLib.CategoryTheory.DeltaFunctor.IsEffaceable.isZero_of_injective`,
  `PaperLib.CategoryTheory.DeltaFunctor.isEffaceable_of_forall_injective`,
  `PaperLib.CategoryTheory.DeltaFunctor.isEffaceable_iff_forall_injective`,
  `PaperLib.CategoryTheory.DeltaFunctor.isEffaceable_ofExactFunctor`,
  `PaperLib.CategoryTheory.DeltaFunctor.isEffaceable_idModuleCatInt`: effaceable cohomological
  `δ`-functors and their injective characterization.
- `PaperLib.CategoryTheory.DeltaFunctor.isUniversal_of_isEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.extendOfIsEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.ext_of_isEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.isoOfIsEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.isoOfIsEffaceable_unique`: Grothendieck's universality
  criterion for effaceable `δ`-functors and uniqueness up to canonical isomorphism.
- `PaperLib.CategoryTheory.DeltaFunctor.shiftOne`,
  `PaperLib.CategoryTheory.DeltaFunctor.not_isEffaceable_shiftOne`,
  `PaperLib.CategoryTheory.DeltaFunctor.not_isUniversal_shiftOne`,
  `PaperLib.CategoryTheory.DeltaFunctor.shiftedIdModuleCatInt`,
  `PaperLib.CategoryTheory.DeltaFunctor.not_isEffaceable_shiftedIdModuleCatInt`,
  `PaperLib.CategoryTheory.DeltaFunctor.not_isUniversal_shiftedIdModuleCatInt`: degree-`1` shifted
  `δ`-functors showing that non-effaceable `δ`-functors need not be universal even on
  `ModuleCat.{0} ℤ`.

## References

- A. Grothendieck, *Sur quelques points d'algèbre homologique*, Tohoku Math. J. **9** (1957),
  119–221. DOI: `10.2748/tmj/1178244839`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994. DOI: `10.1017/cbo9781139644136`,
  ISBN `0-521-43500-5`.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  1977. ISBN `0-387-90244-9`.
-/

public section

universe u₁ v₁ u₂ v₂

open CategoryTheory
open Category Limits ZeroObject

namespace PaperLib.CategoryTheory

/-! ### 1. Effaceable functors -/

section Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- A functor `F : C ⥤ D` into a category with zero morphisms is *effaceable* if for every object
`A : C`, there exist an object `M : C` and a monomorphism `u : A ⟶ M` such that
`F.map u = 0`. -/
@[expose]
def Functor.IsEffaceable (F : C ⥤ D) : Prop :=
  ∀ A : C, ∃ (M : C) (u : A ⟶ M), Mono u ∧ F.map u = 0

/-- Definitional expansion of `Functor.IsEffaceable`. -/
lemma Functor.isEffaceable_def (F : C ⥤ D) :
    Functor.IsEffaceable F = ∀ A : C, ∃ (M : C) (u : A ⟶ M), Mono u ∧ F.map u = 0 := rfl

@[grind =]
lemma Functor.isEffaceable_iff (F : C ⥤ D) :
    Functor.IsEffaceable F ↔ ∀ A : C, ∃ (M : C) (u : A ⟶ M), Mono u ∧ F.map u = 0 := Iff.rfl

/-- Effaceability of functors is preserved under natural isomorphism. -/
theorem Functor.IsEffaceable.of_iso {F G : C ⥤ D} (hF : Functor.IsEffaceable F) (e : F ≅ G) :
    Functor.IsEffaceable G := by
  intro A
  obtain ⟨M, u, hmono, hu⟩ := hF A
  refine ⟨M, u, hmono, ?_⟩
  rw [← cancel_epi (e.hom.app A), ← e.hom.naturality u, hu, zero_comp, comp_zero]

/-- Naturally isomorphic functors are simultaneously effaceable. -/
theorem Functor.isEffaceable_iff_of_iso {F G : C ⥤ D} (e : F ≅ G) :
    Functor.IsEffaceable F ↔ Functor.IsEffaceable G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The zero functor `0 : C ⥤ D` is effaceable when `D` has a zero object. -/
theorem Functor.isEffaceable_zero [HasZeroObject D] : Functor.IsEffaceable (0 : C ⥤ D) :=
  fun A ↦ ⟨A, 𝟙 A, inferInstance, by simp⟩

/-- Any effaceable functor `F : C ⥤ D` sends every injective object `E : C` to a zero object. -/
theorem Functor.IsEffaceable.isZero_of_injective {F : C ⥤ D} (hF : Functor.IsEffaceable F)
    (E : C) [Injective E] : IsZero (F.obj E) := by
  obtain ⟨M, u, hmono, hu⟩ := hF E
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← Injective.comp_factorThru (𝟙 E) u,
    F.map_comp, hu, zero_comp]

/-- When `C` has enough injectives, a functor `F : C ⥤ D` vanishing on every injective object is
effaceable. -/
theorem Functor.isEffaceable_of_forall_injective [EnoughInjectives C] {F : C ⥤ D}
    (h : ∀ E : C, Injective E → IsZero (F.obj E)) : Functor.IsEffaceable F := by
  intro A
  refine ⟨Injective.under A, Injective.ι A, Injective.ι_mono A, ?_⟩
  exact (h (Injective.under A) inferInstance).eq_of_tgt _ _

/-- When `C` has enough injectives, a functor `F : C ⥤ D` is effaceable if and only if `F.obj E`
is a zero object for every injective object `E : C`. -/
theorem Functor.isEffaceable_iff_forall_injective [EnoughInjectives C] (F : C ⥤ D) :
    Functor.IsEffaceable F ↔ ∀ E : C, Injective E → IsZero (F.obj E) :=
  ⟨fun hF E _ ↦ hF.isZero_of_injective E, Functor.isEffaceable_of_forall_injective⟩

end Functor

/-! ### 2. Effaceable `δ`-functors -/

namespace DeltaFunctor

section Effaceable

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- A cohomological `δ`-functor `T : DeltaFunctor C D` is *effaceable* if `T.obj n` is effaceable
for every positive degree `n > 0`. -/
@[expose]
def IsEffaceable (T : DeltaFunctor C D) : Prop :=
  ∀ n : ℕ, 0 < n → Functor.IsEffaceable (T.obj n)

/-- Definitional expansion of `DeltaFunctor.IsEffaceable`. -/
lemma isEffaceable_def (T : DeltaFunctor C D) :
    T.IsEffaceable = ∀ n : ℕ, 0 < n → Functor.IsEffaceable (T.obj n) := rfl

@[grind =]
lemma isEffaceable_iff (T : DeltaFunctor C D) :
    T.IsEffaceable ↔ ∀ n : ℕ, 0 < n → Functor.IsEffaceable (T.obj n) := Iff.rfl

/-- A `δ`-functor `T` is effaceable if and only if `T.obj (k + 1)` is effaceable for every
`k : ℕ`. -/
lemma isEffaceable_iff_succ (T : DeltaFunctor C D) :
    T.IsEffaceable ↔ ∀ k : ℕ, Functor.IsEffaceable (T.obj (k + 1)) := by
  constructor
  · intro h k
    exact h (k + 1) (Nat.succ_pos k)
  · intro h n hn
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ k => exact h k

/-- Effaceability of `δ`-functors is preserved under isomorphism. -/
theorem IsEffaceable.of_iso {T U : DeltaFunctor C D} (hT : T.IsEffaceable) (e : T ≅ U) :
    U.IsEffaceable :=
  fun n hn ↦ (hT n hn).of_iso (isoApp e n)

/-- Isomorphic `δ`-functors are simultaneously effaceable. -/
theorem isEffaceable_iff_of_iso {T U : DeltaFunctor C D} (e : T ≅ U) :
    T.IsEffaceable ↔ U.IsEffaceable :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- An effaceable `δ`-functor vanishes in positive degrees on every injective object. -/
theorem IsEffaceable.isZero_of_injective {T : DeltaFunctor C D} (hT : T.IsEffaceable)
    {n : ℕ} (hn : 0 < n) (E : C) [Injective E] : IsZero ((T.obj n).obj E) :=
  (hT n hn).isZero_of_injective E

/-- When `C` has enough injectives, a `δ`-functor vanishing in positive degrees on all injective
objects is effaceable. -/
theorem isEffaceable_of_forall_injective [EnoughInjectives C] {T : DeltaFunctor C D}
    (h : ∀ n : ℕ, 0 < n → ∀ E : C, Injective E → IsZero ((T.obj n).obj E)) :
    T.IsEffaceable :=
  fun n hn ↦ Functor.isEffaceable_of_forall_injective (h n hn)

/-- When `C` has enough injectives, a `δ`-functor `T` is effaceable if and only if
`(T.obj n).obj E` is a zero object for every `n > 0` and every injective object `E : C`. -/
theorem isEffaceable_iff_forall_injective [EnoughInjectives C] (T : DeltaFunctor C D) :
    T.IsEffaceable ↔ ∀ n : ℕ, 0 < n → ∀ E : C, Injective E → IsZero ((T.obj n).obj E) :=
  ⟨fun hT _ hn E _ ↦ hT.isZero_of_injective hn E, isEffaceable_of_forall_injective⟩

/-- An exact additive functor concentrated in degree `0` is an effaceable `δ`-functor. -/
theorem isEffaceable_ofExactFunctor (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    (ofExactFunctor F).IsEffaceable := by
  rw [isEffaceable_iff_succ]
  intro k
  rw [ofExactFunctor_obj_succ]
  exact Functor.isEffaceable_zero

/-- The identity `δ`-functor on `ModuleCat.{0} ℤ` is effaceable. -/
theorem isEffaceable_idModuleCatInt : idModuleCatInt.IsEffaceable :=
  isEffaceable_ofExactFunctor (𝟭 (ModuleCat.{0} ℤ))

end Effaceable

/-! ### 3. Grothendieck's universality theorem -/

section Universality

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

private noncomputable abbrev cokernelSeq {A M : C} (u : A ⟶ M) : ShortComplex C :=
  ShortComplex.mk u (cokernel.π u) (cokernel.condition u)

private lemma cokernelSeq_shortExact {A M : C} (u : A ⟶ M) [Mono u] :
    (cokernelSeq u).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact u) inferInstance inferInstance

private lemma effacing_epi_δ {T : DeltaFunctor C D} {n : ℕ} {S : ShortComplex C}
    (hS : S.ShortExact) (hu : (T.obj (n + 1)).map S.f = 0) :
    Epi (T.δ hS n) :=
  (T.exact_δ_map_f hS n).epi_f hu

private noncomputable def effacingDesc {T U : DeltaFunctor C D} {n : ℕ}
    (θₙ : T.obj n ⟶ U.obj n) {S : ShortComplex C} (hS : S.ShortExact)
    (hu : (T.obj (n + 1)).map S.f = 0) :
    (T.obj (n + 1)).obj S.X₁ ⟶ (U.obj (n + 1)).obj S.X₁ :=
  have : Epi (T.δ hS n) := effacing_epi_δ hS hu
  (T.exact_map_g_δ hS n).desc (θₙ.app S.X₃ ≫ U.δ hS n) (by
    rw [θₙ.naturality_assoc, U.map_g_comp_δ, comp_zero])

private lemma δ_comp_effacingDesc {T U : DeltaFunctor C D} {n : ℕ}
    (θₙ : T.obj n ⟶ U.obj n) {S : ShortComplex C} (hS : S.ShortExact)
    (hu : (T.obj (n + 1)).map S.f = 0) :
    T.δ hS n ≫ effacingDesc θₙ hS hu = θₙ.app S.X₃ ≫ U.δ hS n := by
  have : Epi (T.δ hS n) := effacing_epi_δ hS hu
  exact (T.exact_map_g_δ hS n).g_desc _ _

private lemma effacingDesc_naturality_of_hom {T U : DeltaFunctor C D} {n : ℕ}
    (θₙ : T.obj n ⟶ U.obj n) {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact)
    (hS₂ : S₂.ShortExact) (hu₁ : (T.obj (n + 1)).map S₁.f = 0)
    (hu₂ : (T.obj (n + 1)).map S₂.f = 0) (α : S₁ ⟶ S₂) :
    effacingDesc θₙ hS₁ hu₁ ≫ (U.obj (n + 1)).map α.τ₁ =
      (T.obj (n + 1)).map α.τ₁ ≫ effacingDesc θₙ hS₂ hu₂ := by
  have : Epi (T.δ hS₁ n) := effacing_epi_δ hS₁ hu₁
  rw [← cancel_epi (T.δ hS₁ n)]
  calc
    T.δ hS₁ n ≫ effacingDesc θₙ hS₁ hu₁ ≫ (U.obj (n + 1)).map α.τ₁
        = (θₙ.app S₁.X₃ ≫ U.δ hS₁ n) ≫ (U.obj (n + 1)).map α.τ₁ := by
          rw [← assoc, δ_comp_effacingDesc]
    _ = θₙ.app S₁.X₃ ≫ (U.obj n).map α.τ₃ ≫ U.δ hS₂ n := by
          rw [assoc, U.δ_naturality]
    _ = (T.obj n).map α.τ₃ ≫ θₙ.app S₂.X₃ ≫ U.δ hS₂ n := by
          rw [← θₙ.naturality_assoc]
    _ = (T.obj n).map α.τ₃ ≫ T.δ hS₂ n ≫ effacingDesc θₙ hS₂ hu₂ := by
          rw [δ_comp_effacingDesc]
    _ = T.δ hS₁ n ≫ (T.obj (n + 1)).map α.τ₁ ≫ effacingDesc θₙ hS₂ hu₂ := by
          rw [← T.δ_naturality_assoc]

private lemma effacingDesc_eq_of_effacing {T U : DeltaFunctor C D} {n : ℕ}
    (θₙ : T.obj n ⟶ U.obj n) {S : ShortComplex C} (hS : S.ShortExact)
    (hu : (T.obj (n + 1)).map S.f = 0) {M : C} (u : S.X₁ ⟶ M) [Mono u]
    (hu' : (T.obj (n + 1)).map u = 0) :
    effacingDesc θₙ hS hu = effacingDesc θₙ (cokernelSeq_shortExact u) hu' := by
  let w : S.X₂ ⟶ pushout S.f u := pushout.inl S.f u
  let j : M ⟶ pushout S.f u := pushout.inr S.f u
  let v : S.X₁ ⟶ pushout S.f u := S.f ≫ w
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have : Mono w := inferInstance
  have : Mono v := mono_comp S.f w
  have hv : (T.obj (n + 1)).map v = 0 := by
    dsimp [v]
    rw [pushout.condition, CategoryTheory.Functor.map_comp, hu', zero_comp]
  have hSv : (cokernelSeq v).ShortExact := cokernelSeq_shortExact v
  have hw : S.f ≫ (w ≫ cokernel.π v) = 0 := by
    rw [← assoc]
    exact cokernel.condition v
  let α : S ⟶ cokernelSeq v :=
    { τ₁ := 𝟙 S.X₁
      τ₂ := w
      τ₃ := hS.exact.desc (w ≫ cokernel.π v) hw
      comm₁₂ := by simp [v]
      comm₂₃ := by simp }
  let β : cokernelSeq u ⟶ cokernelSeq v :=
    { τ₁ := 𝟙 S.X₁
      τ₂ := j
      τ₃ := cokernel.desc u (j ≫ cokernel.π v) (by
        rw [← assoc, ← pushout.condition]
        exact cokernel.condition v)
      comm₁₂ := by simp [v, j, w, pushout.condition]
      comm₂₃ := by simp }
  have hα := effacingDesc_naturality_of_hom θₙ hS hSv hu hv α
  have hβ := effacingDesc_naturality_of_hom θₙ (cokernelSeq_shortExact u) hSv hu' hv β
  dsimp [α] at hα
  dsimp [β] at hβ
  simp only [CategoryTheory.Functor.map_id, id_comp, comp_id] at hα hβ
  exact hα.trans hβ.symm

private lemma existsUnique_stepExtend {T U : DeltaFunctor C D} {n : ℕ}
    (heff : Functor.IsEffaceable (T.obj (n + 1))) (θₙ : T.obj n ⟶ U.obj n) :
    ∃! θ' : T.obj (n + 1) ⟶ U.obj (n + 1),
      ∀ {S : ShortComplex C} (hS : S.ShortExact),
        T.δ hS n ≫ θ'.app S.X₁ = θₙ.app S.X₃ ≫ U.δ hS n := by
  let M : C → C := fun A ↦ (heff A).choose
  let u : ∀ A : C, A ⟶ M A := fun A ↦ (heff A).choose_spec.choose
  have hmono : ∀ A : C, Mono (u A) := fun A ↦ (heff A).choose_spec.choose_spec.1
  have hu : ∀ A : C, (T.obj (n + 1)).map (u A) = 0 :=
    fun A ↦ (heff A).choose_spec.choose_spec.2
  let app : ∀ A : C, (T.obj (n + 1)).obj A ⟶ (U.obj (n + 1)).obj A := fun A ↦
    have := hmono A
    effacingDesc θₙ (cokernelSeq_shortExact (u A)) (hu A)
  have hnat : ∀ {A B : C} (f : A ⟶ B),
      (T.obj (n + 1)).map f ≫ app B = app A ≫ (U.obj (n + 1)).map f := by
    intro A B f
    have hA : Mono (u A) := hmono A
    have hB : Mono (u B) := hmono B
    let v : B ⟶ pushout (u A) (f ≫ u B) := u B ≫ pushout.inr (u A) (f ≫ u B)
    have : Mono v := mono_comp (u B) (pushout.inr _ _)
    have hv : (T.obj (n + 1)).map v = 0 := by
      dsimp [v]
      rw [CategoryTheory.Functor.map_comp, hu B, zero_comp]
    have hv0 : u B ≫ pushout.inr (u A) (f ≫ u B) ≫ cokernel.π v = 0 := by
      rw [← assoc]
      exact cokernel.condition v
    let α : cokernelSeq (u A) ⟶ cokernelSeq v :=
      { τ₁ := f
        τ₂ := pushout.inl (u A) (f ≫ u B)
        τ₃ := cokernel.desc (u A) (pushout.inl (u A) (f ≫ u B) ≫ cokernel.π v) (by
          rw [← assoc, pushout.condition, assoc, assoc, hv0, comp_zero])
        comm₁₂ := by
          dsimp [v]
          rw [pushout.condition, assoc]
        comm₂₃ := by simp }
    have hα := effacingDesc_naturality_of_hom θₙ (cokernelSeq_shortExact (u A))
      (cokernelSeq_shortExact v) (hu A) hv α
    have hcmp := effacingDesc_eq_of_effacing θₙ (cokernelSeq_shortExact v) hv (u B) (hu B)
    dsimp [α] at hα
    dsimp [app]
    rw [← hcmp, ← hα]
  let θ_succ : T.obj (n + 1) ⟶ U.obj (n + 1) :=
    { app := app
      naturality := fun _ _ f ↦ hnat f }
  refine ⟨θ_succ, ?_, ?_⟩
  · intro S hS
    have := hS.mono_f
    have := hS.epi_g
    have hX1 : Mono (u S.X₁) := hmono S.X₁
    let w : S.X₂ ⟶ pushout S.f (u S.X₁) := pushout.inl S.f (u S.X₁)
    let v : S.X₁ ⟶ pushout S.f (u S.X₁) := S.f ≫ w
    have : Mono v := mono_comp S.f w
    have hv : (T.obj (n + 1)).map v = 0 := by
      dsimp [v, w]
      rw [pushout.condition, CategoryTheory.Functor.map_comp, hu S.X₁, zero_comp]
    have hSv : (cokernelSeq v).ShortExact := cokernelSeq_shortExact v
    have hw : S.f ≫ (w ≫ cokernel.π v) = 0 := by
      rw [← assoc]
      exact cokernel.condition v
    let α : S ⟶ cokernelSeq v :=
      { τ₁ := 𝟙 S.X₁
        τ₂ := w
        τ₃ := hS.exact.desc (w ≫ cokernel.π v) hw
        comm₁₂ := by simp [v]
        comm₂₃ := by simp }
    have hcmp : effacingDesc θₙ hSv hv = θ_succ.app S.X₁ :=
      effacingDesc_eq_of_effacing θₙ hSv hv (u S.X₁) (hu S.X₁)
    have hδ_sv : T.δ hSv n ≫ θ_succ.app S.X₁ = θₙ.app (cokernelSeq v).X₃ ≫ U.δ hSv n := by
      rw [← hcmp, δ_comp_effacingDesc]
    calc
      T.δ hS n ≫ θ_succ.app S.X₁
          = T.δ hS n ≫ (T.obj (n + 1)).map α.τ₁ ≫ θ_succ.app S.X₁ := by
            dsimp [α]; rw [CategoryTheory.Functor.map_id, id_comp]
      _ = (T.obj n).map α.τ₃ ≫ T.δ hSv n ≫ θ_succ.app S.X₁ := by
            rw [T.δ_naturality_assoc α hS hSv n]
      _ = (T.obj n).map α.τ₃ ≫ θₙ.app (cokernelSeq v).X₃ ≫ U.δ hSv n := by
            rw [hδ_sv]
      _ = θₙ.app S.X₃ ≫ (U.obj n).map α.τ₃ ≫ U.δ hSv n := by
            rw [← θₙ.naturality_assoc]
      _ = θₙ.app S.X₃ ≫ U.δ hS n ≫ (U.obj (n + 1)).map α.τ₁ := by
            rw [U.δ_naturality α hS hSv n]
      _ = θₙ.app S.X₃ ≫ U.δ hS n := by
            dsimp [α]; rw [CategoryTheory.Functor.map_id, comp_id]
  · intro θ' hθ'
    ext A
    have hA : Mono (u A) := hmono A
    have hSu : (cokernelSeq (u A)).ShortExact := cokernelSeq_shortExact (u A)
    have : Epi (T.δ hSu n) := effacing_epi_δ hSu (hu A)
    rw [← cancel_epi (T.δ hSu n)]
    calc
      T.δ hSu n ≫ θ'.app A
          = θₙ.app (cokernelSeq (u A)).X₃ ≫ U.δ hSu n := hθ' hSu
      _ = T.δ hSu n ≫ θ_succ.app A := (δ_comp_effacingDesc θₙ hSu (hu A)).symm

private noncomputable def stepExtend {T U : DeltaFunctor C D} {n : ℕ}
    (heff : Functor.IsEffaceable (T.obj (n + 1))) (θₙ : T.obj n ⟶ U.obj n) :
    T.obj (n + 1) ⟶ U.obj (n + 1) :=
  (existsUnique_stepExtend heff θₙ).choose

private lemma stepExtend_comm {T U : DeltaFunctor C D} {n : ℕ}
    (heff : Functor.IsEffaceable (T.obj (n + 1))) (θₙ : T.obj n ⟶ U.obj n)
    {S : ShortComplex C} (hS : S.ShortExact) :
    T.δ hS n ≫ (stepExtend heff θₙ).app S.X₁ = θₙ.app S.X₃ ≫ U.δ hS n :=
  (existsUnique_stepExtend heff θₙ).choose_spec.1 hS

private lemma stepExtend_unique {T U : DeltaFunctor C D} {n : ℕ}
    (heff : Functor.IsEffaceable (T.obj (n + 1))) (θₙ : T.obj n ⟶ U.obj n)
    {θ' : T.obj (n + 1) ⟶ U.obj (n + 1)}
    (hθ' : ∀ {S : ShortComplex C} (hS : S.ShortExact),
      T.δ hS n ≫ θ'.app S.X₁ = θₙ.app S.X₃ ≫ U.δ hS n) :
    θ' = stepExtend heff θₙ :=
  (existsUnique_stepExtend heff θₙ).choose_spec.2 θ' hθ'

/-- **Grothendieck's Universality Criterion.** Every effaceable cohomological `δ`-functor
`T : DeltaFunctor C D` is universal. -/
theorem isUniversal_of_isEffaceable {T : DeltaFunctor C D} (hT : T.IsEffaceable) :
    T.IsUniversal := by
  intro U θ₀
  let app : ∀ n : ℕ, T.obj n ⟶ U.obj n :=
    Nat.rec θ₀ (fun k prev ↦ stepExtend (hT (k + 1) (Nat.succ_pos k)) prev)
  have hcomm : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
      T.δ hS n ≫ (app (n + 1)).app S.X₁ = (app n).app S.X₃ ≫ U.δ hS n :=
    fun hS n ↦ stepExtend_comm (hT (n + 1) (Nat.succ_pos n)) (app n) hS
  let θ : T ⟶ U :=
    { app := app
      comm_δ := hcomm }
  refine ⟨θ, rfl, fun η hη ↦ ?_⟩
  apply hom_ext
  intro n
  induction n with
  | zero => exact hη
  | succ k ih =>
    refine stepExtend_unique (hT (k + 1) (Nat.succ_pos k)) (app k) fun {S} hS ↦ ?_
    rw [η.comm_δ hS k, ih]

/-- Given an effaceable `δ`-functor `T`, another `δ`-functor `U`, and a natural transformation
`θ₀ : T.obj 0 ⟶ U.obj 0`, `extendOfIsEffaceable hT θ₀` is the unique morphism `T ⟶ U` whose
degree-`0` component is `θ₀`. -/
@[expose]
noncomputable def extendOfIsEffaceable {T U : DeltaFunctor C D} (hT : T.IsEffaceable)
    (θ₀ : T.obj 0 ⟶ U.obj 0) : T ⟶ U :=
  extendOfUniversal (isUniversal_of_isEffaceable hT) θ₀

@[simp]
lemma extendOfIsEffaceable_app_zero {T U : DeltaFunctor C D} (hT : T.IsEffaceable)
    (θ₀ : T.obj 0 ⟶ U.obj 0) :
    (extendOfIsEffaceable hT θ₀).app 0 = θ₀ :=
  extendOfUniversal_app_zero (isUniversal_of_isEffaceable hT) θ₀

/-- Two morphisms out of an effaceable `δ`-functor agree if their degree-`0` components agree. -/
theorem ext_of_isEffaceable {T U : DeltaFunctor C D} (hT : T.IsEffaceable)
    {θ₁ θ₂ : T ⟶ U} (h₀ : θ₁.app 0 = θ₂.app 0) : θ₁ = θ₂ :=
  ext_of_isUniversal (isUniversal_of_isEffaceable hT) h₀

/-- Given two effaceable `δ`-functors `T` and `U` and a degree-`0` isomorphism
`e₀ : T.obj 0 ≅ U.obj 0`, `isoOfIsEffaceable hT hU e₀` is the unique isomorphism `T ≅ U` whose
degree-`0` component is `e₀`. -/
@[expose]
noncomputable def isoOfIsEffaceable {T U : DeltaFunctor C D} (hT : T.IsEffaceable)
    (hU : U.IsEffaceable) (e₀ : T.obj 0 ≅ U.obj 0) : T ≅ U :=
  isoOfUniversal (isUniversal_of_isEffaceable hT) (isUniversal_of_isEffaceable hU) e₀

@[simp]
lemma isoOfIsEffaceable_hom_app_zero {T U : DeltaFunctor C D} (hT : T.IsEffaceable)
    (hU : U.IsEffaceable) (e₀ : T.obj 0 ≅ U.obj 0) :
    (isoOfIsEffaceable hT hU e₀).hom.app 0 = e₀.hom :=
  isoOfUniversal_hom_app_zero _ _ e₀

@[simp]
lemma isoOfIsEffaceable_inv_app_zero {T U : DeltaFunctor C D} (hT : T.IsEffaceable)
    (hU : U.IsEffaceable) (e₀ : T.obj 0 ≅ U.obj 0) :
    (isoOfIsEffaceable hT hU e₀).inv.app 0 = e₀.inv :=
  isoOfUniversal_inv_app_zero _ _ e₀

/-- Uniqueness of the isomorphism between two effaceable `δ`-functors extending a given
degree-`0` isomorphism `e₀ : T.obj 0 ≅ U.obj 0`. -/
theorem isoOfIsEffaceable_unique {T U : DeltaFunctor C D} (hT : T.IsEffaceable)
    (hU : U.IsEffaceable) (e₀ : T.obj 0 ≅ U.obj 0) (e : T ≅ U) (h₀ : e.hom.app 0 = e₀.hom) :
    e = isoOfIsEffaceable hT hU e₀ :=
  isoOfUniversal_unique (isUniversal_of_isEffaceable hT) (isUniversal_of_isEffaceable hU) e₀ e h₀

end Universality

/-! ### 4. Degree shift and sharpness of the effaceability hypothesis -/

section Sharpness

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Shift a cohomological `δ`-functor `T : DeltaFunctor C D` up by one degree, placing `0` in
degree `0` and `T.obj n` in degree `n + 1`, with zero connecting morphism in degree `0`. -/
@[expose]
noncomputable def shiftOne (T : DeltaFunctor C D) : DeltaFunctor C D where
  obj
    | 0 => 0
    | n + 1 => T.obj n
  additive
    | 0 => inferInstance
    | n + 1 => T.additive n
  δ {_} hS
    | 0 => 0
    | n + 1 => T.δ hS n
  mono_map_f_zero {_} _ := ⟨fun {R} g₁ g₂ _ ↦ ((isZero_zero (C ⥤ D)).obj _).eq_of_tgt g₁ g₂⟩
  map_f_comp_map_g {S} hS
    | 0 => by simp
    | n + 1 => T.map_f_comp_map_g hS n
  exact_map_f_map_g {S} hS
    | 0 => ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero (C ⥤ D)).obj _)
    | n + 1 => T.exact_map_f_map_g hS n
  map_g_comp_δ {_} _
    | 0 => comp_zero
    | n + 1 => T.map_g_comp_δ _ n
  exact_map_g_δ {S} hS
    | 0 => ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero (C ⥤ D)).obj _)
    | n + 1 => T.exact_map_g_δ hS n
  δ_comp_map_f {_} _
    | 0 => zero_comp
    | n + 1 => T.δ_comp_map_f _ n
  exact_δ_map_f {S} hS
    | 0 => (ShortComplex.exact_iff_mono _ rfl).2 (T.mono_map_f_zero hS)
    | n + 1 => T.exact_δ_map_f hS n
  δ_naturality φ hS₁ hS₂
    | 0 => by simp
    | n + 1 => T.δ_naturality φ hS₁ hS₂ n

@[simp]
lemma shiftOne_obj_zero (T : DeltaFunctor C D) :
    T.shiftOne.obj 0 = 0 := rfl

@[simp]
lemma shiftOne_obj_succ (T : DeltaFunctor C D) (n : ℕ) :
    T.shiftOne.obj (n + 1) = T.obj n := rfl

@[simp]
lemma shiftOne_δ_zero (T : DeltaFunctor C D) {S : ShortComplex C} (hS : S.ShortExact) :
    T.shiftOne.δ hS 0 = 0 := rfl

@[simp]
lemma shiftOne_δ_succ (T : DeltaFunctor C D) {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    T.shiftOne.δ hS (n + 1) = T.δ hS n := rfl

/-- If `(T.obj 0).obj X` is not a zero object for some `X : C`, then the shifted `δ`-functor
`T.shiftOne` is not effaceable. -/
theorem not_isEffaceable_shiftOne {T : DeltaFunctor C D} {X : C}
    (hX : ¬ IsZero ((T.obj 0).obj X)) : ¬ T.shiftOne.IsEffaceable := by
  intro heff
  obtain ⟨M, u, hmono, hu⟩ := heff 1 (Nat.succ_pos 0) X
  have hSu : (cokernelSeq u).ShortExact := cokernelSeq_shortExact u
  have hmono_T : Mono ((T.obj 0).map u) := T.mono_map_f_zero hSu
  rw [shiftOne_obj_succ] at hu
  apply hX
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((T.obj 0).map u), id_comp, zero_comp, hu]

/-- If `(T.obj 0).obj X` is not a zero object for some `X : C`, then the shifted `δ`-functor
`T.shiftOne` is not universal, since both `0` and `𝟙 T.shiftOne` extend `0 : T.shiftOne.obj 0 ⟶
T.shiftOne.obj 0`. -/
theorem not_isUniversal_shiftOne {T : DeltaFunctor C D} {X : C}
    (hX : ¬ IsZero ((T.obj 0).obj X)) : ¬ T.shiftOne.IsUniversal := by
  intro huniv
  let zeroHom : T.shiftOne ⟶ T.shiftOne :=
    { app := fun _ ↦ 0
      comm_δ := fun _ _ ↦ by simp only [NatTrans.app_zero, comp_zero, zero_comp] }
  have h₀ : zeroHom.app 0 = (𝟙 T.shiftOne : T.shiftOne ⟶ T.shiftOne).app 0 := by
    ext Y
    exact ((isZero_zero (C ⥤ D)).obj Y).eq_of_src _ _
  have heq : zeroHom = 𝟙 T.shiftOne := ext_of_isUniversal huniv h₀
  have h1 : (zeroHom.app 1).app X = ((𝟙 T.shiftOne : T.shiftOne ⟶ T.shiftOne).app 1).app X := by
    rw [heq]
  dsimp [zeroHom] at h1
  change (0 : (T.obj 0).obj X ⟶ (T.obj 0).obj X) = 𝟙 ((T.obj 0).obj X) at h1
  exact hX ((IsZero.iff_id_eq_zero _).2 h1.symm)

end Sharpness

section ConcreteSharpness

/-- The identity `δ`-functor on `ModuleCat.{0} ℤ` shifted into degree `1`, having `obj 0 = 0`,
`obj 1 = 𝟭 (ModuleCat.{0} ℤ)`, `obj (n + 2) = 0`, and `δ = 0`. -/
@[expose]
noncomputable def shiftedIdModuleCatInt :
    DeltaFunctor (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ) :=
  idModuleCatInt.shiftOne

/-- Definitional expansion of `shiftedIdModuleCatInt`. -/
lemma shiftedIdModuleCatInt_def :
    shiftedIdModuleCatInt = idModuleCatInt.shiftOne := rfl

@[simp]
lemma shiftedIdModuleCatInt_obj_zero :
    shiftedIdModuleCatInt.obj 0 = 0 := rfl

@[simp]
lemma shiftedIdModuleCatInt_obj_one :
    shiftedIdModuleCatInt.obj 1 = 𝟭 (ModuleCat.{0} ℤ) := rfl

@[simp]
lemma shiftedIdModuleCatInt_obj_add_two (n : ℕ) :
    shiftedIdModuleCatInt.obj (n + 2) = 0 := rfl

@[simp]
lemma shiftedIdModuleCatInt_δ {S : ShortComplex (ModuleCat.{0} ℤ)} (hS : S.ShortExact) (n : ℕ) :
    shiftedIdModuleCatInt.δ hS n = 0 := by
  cases n <;> rfl

private lemma not_isZero_moduleCatInt : ¬ IsZero (ModuleCat.of ℤ ℤ) := by
  intro hZ
  have hid : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0 :=
    (IsZero.iff_id_eq_zero _).1 hZ
  have h1 : ((𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (1 : ℤ)) =
      ((0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (1 : ℤ)) :=
    congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f (1 : ℤ)) hid
  simp at h1

/-- `shiftedIdModuleCatInt` is a concrete cohomological `δ`-functor on `ModuleCat.{0} ℤ` that is
not effaceable. -/
theorem not_isEffaceable_shiftedIdModuleCatInt : ¬ shiftedIdModuleCatInt.IsEffaceable :=
  not_isEffaceable_shiftOne not_isZero_moduleCatInt

/-- `shiftedIdModuleCatInt` is a concrete cohomological `δ`-functor on `ModuleCat.{0} ℤ` that is
not universal, showing sharpness of effaceability in Grothendieck's universality theorem. -/
theorem not_isUniversal_shiftedIdModuleCatInt : ¬ shiftedIdModuleCatInt.IsUniversal :=
  not_isUniversal_shiftOne not_isZero_moduleCatInt

end ConcreteSharpness

end DeltaFunctor

end PaperLib.CategoryTheory
