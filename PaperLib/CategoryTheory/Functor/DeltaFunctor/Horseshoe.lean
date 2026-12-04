module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Injective.Resolution

/-!
# The Injective Horseshoe Lemma and Comparison Lifts

Given a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` in an abelian category `C` together
with injective resolutions `I₁` of `S.X₁` and `I₃` of `S.X₃`, this module packages the data of an
injective horseshoe over `S`, constructs one without assuming `[EnoughInjectives C]`, shows that
every additive functor preserves short exactness of the resulting short exact sequence of cochain
complexes, and lifts any morphism between short exact sequences to a morphism between arbitrary
horseshoes.

## Main definitions

- `PaperLib.CategoryTheory.InjectiveResolution.Horseshoe`: an injective resolution of the middle
  term `S.X₂` fitting into a degreewise split short exact sequence of cochain complexes
  `0 ⟶ I₁.cocomplex ⟶ middle.cocomplex ⟶ I₃.cocomplex ⟶ 0` compatible with the coaugmentations.
- `PaperLib.CategoryTheory.InjectiveResolution.Horseshoe.shortComplex`,
  `PaperLib.CategoryTheory.InjectiveResolution.Horseshoe.splitMapAdditive`: the associated short
  complex of cochain complexes and its degreewise splitting after applying an additive functor.
- `PaperLib.CategoryTheory.InjectiveResolution.horseshoe`: the injective horseshoe construction
  iterating the one-step biproduct/snake-lemma extension along the syzygies of `I₁` and `I₃`.
- `PaperLib.CategoryTheory.InjectiveResolution.HorseshoeHom`,
  `PaperLib.CategoryTheory.InjectiveResolution.liftHorseshoeHom`: morphisms of horseshoes lying
  over a morphism of short exact sequences and their existence for any two horseshoes.

## Main results

- `PaperLib.CategoryTheory.InjectiveResolution.Horseshoe.comm_f_zero`,
  `PaperLib.CategoryTheory.InjectiveResolution.Horseshoe.comm_g_zero`,
  `PaperLib.CategoryTheory.InjectiveResolution.Horseshoe.shortExact_map_additive`: degree-zero
  compatibility and preservation of short exactness under arbitrary additive functors.

## References

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136,
  ISBN 0-521-43500-5.
- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956,
  MR0077480.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace PaperLib.CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

section Horseshoe

/-- An injective horseshoe over a short exact sequence `S` with prescribed injective resolutions
`I₁` of `S.X₁` and `I₃` of `S.X₃`. It consists of an injective resolution `middle` of `S.X₂`
together with cochain maps `f` and `g` forming a degreewise split short exact sequence of cochain
complexes compatible with the coaugmentations. -/
structure Horseshoe {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) where
  /-- The injective resolution of the middle term `S.X₂`. -/
  middle : InjectiveResolution S.X₂
  /-- The cochain map from `I₁.cocomplex` to `middle.cocomplex` lifting `S.f`. -/
  f : I₁.cocomplex ⟶ middle.cocomplex
  /-- The cochain map from `middle.cocomplex` to `I₃.cocomplex` lifting `S.g`. -/
  g : middle.cocomplex ⟶ I₃.cocomplex
  /-- The composition `f ≫ g` vanishes. -/
  f_comp_g : f ≫ g = 0
  /-- The sequence `0 ⟶ I₁.cocomplex ⟶ middle.cocomplex ⟶ I₃.cocomplex ⟶ 0` is short exact. -/
  shortExact : (ShortComplex.mk f g f_comp_g).ShortExact
  /-- The short complex splits in every cohomological degree. -/
  split : ∀ n, ShortComplex.Splitting
    ((ShortComplex.mk f g f_comp_g).map (HomologicalComplex.eval C (ComplexShape.up ℕ) n))
  /-- Compatibility of `f` with `S.f` and the coaugmentations. -/
  comm_f : (CochainComplex.single₀ C).map S.f ≫ middle.ι = I₁.ι ≫ f
  /-- Compatibility of `g` with `S.g` and the coaugmentations. -/
  comm_g : (CochainComplex.single₀ C).map S.g ≫ I₃.ι = middle.ι ≫ g

attribute [reassoc (attr := simp)] Horseshoe.f_comp_g
attribute [reassoc] Horseshoe.comm_f Horseshoe.comm_g

namespace Horseshoe

variable {S : ShortComplex C} {hS : S.ShortExact}
  {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}

/-- The short complex `I₁.cocomplex ⟶ H.middle.cocomplex ⟶ I₃.cocomplex` of cochain complexes
associated to an injective horseshoe `H`. -/
abbrev shortComplex (H : Horseshoe hS I₁ I₃) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk H.f H.g H.f_comp_g

lemma shortComplex_def (H : Horseshoe hS I₁ I₃) :
    H.shortComplex = ShortComplex.mk H.f H.g H.f_comp_g :=
  rfl

/-- The short complex `H.shortComplex` is short exact. -/
lemma shortComplex_shortExact (H : Horseshoe hS I₁ I₃) : H.shortComplex.ShortExact :=
  H.shortExact

@[reassoc (attr := simp)]
lemma f_f_comp_g_f (H : Horseshoe hS I₁ I₃) (n : ℕ) : H.f.f n ≫ H.g.f n = 0 :=
  congrArg (fun α ↦ α.f n) H.f_comp_g

/-- Degree-zero compatibility of `H.f` with `S.f` and the coaugmentations. -/
@[reassoc]
lemma comm_f_zero (H : Horseshoe hS I₁ I₃) :
    S.f ≫ H.middle.ι.f 0 = I₁.ι.f 0 ≫ H.f.f 0 := by
  simpa using congrArg (fun α ↦ α.f 0) H.comm_f

/-- Degree-zero compatibility of `H.g` with `S.g` and the coaugmentations. -/
@[reassoc]
lemma comm_g_zero (H : Horseshoe hS I₁ I₃) :
    S.g ≫ I₃.ι.f 0 = H.middle.ι.f 0 ≫ H.g.f 0 := by
  simpa using congrArg (fun α ↦ α.f 0) H.comm_g

/-- Applying an additive functor `F : C ⥤ D` to an injective horseshoe yields a split short
complex in every cohomological degree. -/
@[expose]
def splitMapAdditive {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (H : Horseshoe hS I₁ I₃) (n : ℕ) :
    ShortComplex.Splitting
      ((H.shortComplex.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).map
        (HomologicalComplex.eval D (ComplexShape.up ℕ) n)) :=
  ((H.split n).map F).ofIso
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp))

/-- Applying an additive functor `F : C ⥤ D` to the short complex of an injective horseshoe
preserves short exactness, because the horseshoe splits in every degree. -/
theorem shortExact_map_additive {D : Type u'} [Category.{v'} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] (H : Horseshoe hS I₁ I₃) :
    (H.shortComplex.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (H.splitMapAdditive F n).shortExact

end Horseshoe

end Horseshoe

section Construction

/-- The `n`-th syzygy (cocycle) object of an injective resolution `I`: `Z` in degree `0` and the
cycles `I.cocomplex.cycles (n + 1)` in positive degrees. -/
private noncomputable def syz {Z : C} (I : InjectiveResolution Z) : ℕ → C
  | 0 => Z
  | n + 1 => I.cocomplex.cycles (n + 1)

/-- The canonical monomorphism from the `n`-th syzygy of `I` into `I.cocomplex.X n`. -/
private noncomputable def syzIncl {Z : C} (I : InjectiveResolution Z) :
    ∀ n, syz I n ⟶ I.cocomplex.X n
  | 0 => I.ι.f 0
  | n + 1 => I.cocomplex.iCycles (n + 1)

/-- The canonical epimorphism from `I.cocomplex.X n` onto the `(n + 1)`-st syzygy of `I`. -/
private noncomputable def syzProj {Z : C} (I : InjectiveResolution Z) (n : ℕ) :
    I.cocomplex.X n ⟶ syz I (n + 1) :=
  I.cocomplex.toCycles n (n + 1)

private lemma syzIncl_comp_syzProj {Z : C} (I : InjectiveResolution Z) (n : ℕ) :
    syzIncl I n ≫ syzProj I n = 0 := by
  cases n with
  | zero => exact I.cocomplex.comp_toCycles_eq_zero 1 (I.ι.f 0) I.ι_f_zero_comp_complex_d
  | succ n => exact I.cocomplex.iCycles_toCycles (n + 1) (n + 2)

private lemma syzProj_comp_syzIncl {Z : C} (I : InjectiveResolution Z) (n : ℕ) :
    syzProj I n ≫ syzIncl I (n + 1) = I.cocomplex.d n (n + 1) :=
  I.cocomplex.toCycles_i n (n + 1)

private lemma syzShortExact {Z : C} (I : InjectiveResolution Z) (n : ℕ) :
    (ShortComplex.mk (syzIncl I n) (syzProj I n) (syzIncl_comp_syzProj I n)).ShortExact := by
  cases n with
  | zero =>
    exact I.cocomplex.shortExact_toCycles (I.ι.f 0) I.ι_f_zero_comp_complex_d
      I.exact₀ (by simp) (I.cocomplex_exactAt_succ 0)
  | succ n =>
    exact I.cocomplex.shortExact_mk_iCycles_toCycles (n + 1) (n + 2) (by simp)
      (I.cocomplex_exactAt_succ (n + 1))

/-- A short exact sequence of degree-`n` syzygies between `I₁` and `I₃`. -/
private structure SyzygyRow {X₁ X₃ : C}
    (I₁ : InjectiveResolution X₁) (I₃ : InjectiveResolution X₃) (n : ℕ) where
  Z : C
  a : syz I₁ n ⟶ Z
  b : Z ⟶ syz I₃ n
  zero : a ≫ b = 0
  shortExact : (ShortComplex.mk a b zero).ShortExact

/-- One step of the injective horseshoe construction from a degree-`n` syzygy row to degree
`n + 1`, with middle term `I₁.cocomplex.X n ⊞ I₃.cocomplex.X n`. -/
private structure SyzygyStep {X₁ X₃ : C}
    {I₁ : InjectiveResolution X₁} {I₃ : InjectiveResolution X₃} {n : ℕ}
    (R : SyzygyRow I₁ I₃ n) where
  i₂ : R.Z ⟶ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n
  mono_i₂ : Mono i₂
  next : SyzygyRow I₁ I₃ (n + 1)
  p₂ : I₁.cocomplex.X n ⊞ I₃.cocomplex.X n ⟶ next.Z
  epi_p₂ : Epi p₂
  i₂_comp_p₂ : i₂ ≫ p₂ = 0
  shortExact_middle : (ShortComplex.mk i₂ p₂ i₂_comp_p₂).ShortExact
  comm_top_left : R.a ≫ i₂ = syzIncl I₁ n ≫ biprod.inl
  comm_top_right : i₂ ≫ biprod.snd = R.b ≫ syzIncl I₃ n
  comm_bot_left : biprod.inl ≫ p₂ = syzProj I₁ n ≫ next.a
  comm_bot_right : p₂ ≫ next.b = biprod.snd ≫ syzProj I₃ n

/-- One-step injective horseshoe: given a short exact sequence of syzygies at degree `n`, embed the
middle syzygy into `I₁^n ⊞ I₃^n` and form the induced short exact sequence of cokernels at degree
`n + 1`. -/
private noncomputable def nextSyzygyStep {X₁ X₃ : C}
    {I₁ : InjectiveResolution X₁} {I₃ : InjectiveResolution X₃} {n : ℕ}
    (R : SyzygyRow I₁ I₃ n) : SyzygyStep R := by
  have hS := R.shortExact
  have h₁ := syzShortExact I₁ n
  have h₃ := syzShortExact I₃ n
  have := hS.mono_f
  have := hS.epi_g
  have := h₁.mono_f
  have := h₁.epi_g
  have := h₃.mono_f
  have := h₃.epi_g
  let S : ShortComplex C := ShortComplex.mk R.a R.b R.zero
  let E : ShortComplex C :=
    ShortComplex.mk (biprod.inl : I₁.cocomplex.X n ⟶ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n)
      (biprod.snd : I₁.cocomplex.X n ⊞ I₃.cocomplex.X n ⟶ I₃.cocomplex.X n) (by simp)
  have hE : E.ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact
  let r : R.Z ⟶ I₁.cocomplex.X n := Injective.factorThru (syzIncl I₁ n) R.a
  let i₂ : R.Z ⟶ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n := biprod.lift r (R.b ≫ syzIncl I₃ n)
  have htopL : R.a ≫ i₂ = syzIncl I₁ n ≫ biprod.inl := by
    apply biprod.hom_ext
    · simp [i₂, r]
    · simp [i₂, reassoc_of% R.zero]
  have htopR : i₂ ≫ biprod.snd = R.b ≫ syzIncl I₃ n := by
    simp [i₂]
  let v : S ⟶ E :=
    { τ₁ := syzIncl I₁ n
      τ₂ := i₂
      τ₃ := syzIncl I₃ n
      comm₁₂ := htopL.symm
      comm₂₃ := htopR }
  have hmono : Mono i₂ := ShortComplex.mono_τ₂_of_exact_of_mono v hS.exact
  let p₂ : I₁.cocomplex.X n ⊞ I₃.cocomplex.X n ⟶ cokernel i₂ := cokernel.π i₂
  let q₁ : syz I₁ (n + 1) ⟶ cokernel i₂ :=
    h₁.exact.desc (biprod.inl ≫ p₂) (by
      change syzIncl I₁ n ≫ biprod.inl ≫ p₂ = 0
      rw [← Category.assoc, ← htopL, Category.assoc, cokernel.condition, comp_zero])
  have hbotL : biprod.inl ≫ p₂ = syzProj I₁ n ≫ q₁ :=
    (h₁.exact.g_desc _ _).symm
  let q₃ : cokernel i₂ ⟶ syz I₃ (n + 1) :=
    cokernel.desc i₂ (biprod.snd ≫ syzProj I₃ n) (by
      rw [← Category.assoc, htopR, Category.assoc, syzIncl_comp_syzProj, comp_zero])
  have hbotR : p₂ ≫ q₃ = biprod.snd ≫ syzProj I₃ n :=
    cokernel.π_desc _ _ _
  have hq : q₁ ≫ q₃ = 0 := by
    rw [← cancel_epi (syzProj I₁ n), ← Category.assoc, ← hbotL, Category.assoc, hbotR,
      biprod.inl_snd_assoc, zero_comp, comp_zero]
  let Q : ShortComplex C := ShortComplex.mk q₁ q₃ hq
  let π : E ⟶ Q :=
    { τ₁ := syzProj I₁ n
      τ₂ := p₂
      τ₃ := syzProj I₃ n
      comm₁₂ := hbotL.symm
      comm₂₃ := hbotR }
  have hvπ : v ≫ π = 0 := by
    ext
    · exact syzIncl_comp_syzProj I₁ n
    · exact cokernel.condition i₂
    · exact syzIncl_comp_syzProj I₃ n
  have hπ : IsColimit (CokernelCofork.ofπ π hvπ) := by
    apply ShortComplex.isColimitOfIsColimitπ
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm h₁.gIsCokernel
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm (cokernelIsCokernel i₂)
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm h₃.gIsCokernel
  have hQ : Q.ShortExact :=
    ShortComplex.ShortExact.of_isColimit_cokernelCofork hE hS.exact v π hvπ hπ
  exact
    { i₂ := i₂
      mono_i₂ := hmono
      next := ⟨cokernel i₂, q₁, q₃, hq, hQ⟩
      p₂ := p₂
      epi_p₂ := inferInstance
      i₂_comp_p₂ := cokernel.condition i₂
      shortExact_middle := { exact := ShortComplex.exact_cokernel i₂ }
      comm_top_left := htopL
      comm_top_right := htopR
      comm_bot_left := hbotL
      comm_bot_right := hbotR }

/-- The inductively constructed short exact sequence of degree-`n` syzygies. -/
private noncomputable abbrev syzygyRow {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    (n : ℕ) → SyzygyRow I₁ I₃ n
  | 0 => ⟨S.X₂, S.f, S.g, S.zero, hS⟩
  | n + 1 => (nextSyzygyStep (syzygyRow hS I₁ I₃ n)).next

/-- The degree-`n` step data in the inductive horseshoe construction. -/
private noncomputable abbrev syzygyStep {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    SyzygyStep (syzygyRow hS I₁ I₃ n) :=
  nextSyzygyStep (syzygyRow hS I₁ I₃ n)

/-- The middle cochain complex of the injective horseshoe, with degree-`n` term
`I₁.cocomplex.X n ⊞ I₃.cocomplex.X n` and spliced differential `p₂_n ≫ i₂_{n+1}`. -/
private noncomputable abbrev horseshoeCocomplex {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) : CochainComplex C ℕ :=
  CochainComplex.of
    (fun n ↦ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n)
    (fun n ↦ (syzygyStep hS I₁ I₃ n).p₂ ≫ (syzygyStep hS I₁ I₃ (n + 1)).i₂)
    (fun n ↦ by
      rw [Category.assoc, ← Category.assoc (syzygyStep hS I₁ I₃ (n + 1)).i₂,
        (syzygyStep hS I₁ I₃ (n + 1)).i₂_comp_p₂, zero_comp, comp_zero])

private lemma horseshoeCocomplex_d {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    (horseshoeCocomplex hS I₁ I₃).d n (n + 1) =
      (syzygyStep hS I₁ I₃ n).p₂ ≫ (syzygyStep hS I₁ I₃ (n + 1)).i₂ :=
  CochainComplex.of_d (fun k ↦ I₁.cocomplex.X k ⊞ I₃.cocomplex.X k)
    (fun k ↦ (syzygyStep hS I₁ I₃ k).p₂ ≫ (syzygyStep hS I₁ I₃ (k + 1)).i₂) n

/-- The middle injective resolution of `S.X₂` constructed in the injective horseshoe lemma. -/
private noncomputable def horseshoeMiddle {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    InjectiveResolution S.X₂ where
  cocomplex := horseshoeCocomplex hS I₁ I₃
  injective n := by
    change Injective (I₁.cocomplex.X n ⊞ I₃.cocomplex.X n)
    infer_instance
  ι := (CochainComplex.fromSingle₀Equiv (horseshoeCocomplex hS I₁ I₃) S.X₂).symm
    ⟨(syzygyStep hS I₁ I₃ 0).i₂, by
      rw [horseshoeCocomplex_d]
      change (syzygyStep hS I₁ I₃ 0).i₂ ≫
        (syzygyStep hS I₁ I₃ 0).p₂ ≫ (syzygyStep hS I₁ I₃ 1).i₂ = 0
      rw [← Category.assoc, (syzygyStep hS I₁ I₃ 0).i₂_comp_p₂, zero_comp]⟩
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · have : Mono (syzygyStep hS I₁ I₃ 0).i₂ := (syzygyStep hS I₁ I₃ 0).mono_i₂
        have : Mono (syzygyStep hS I₁ I₃ 1).i₂ := (syzygyStep hS I₁ I₃ 1).mono_i₂
        let T : ShortComplex C :=
          ShortComplex.mk (syzygyStep hS I₁ I₃ 0).i₂
            ((syzygyStep hS I₁ I₃ 0).p₂ ≫ (syzygyStep hS I₁ I₃ 1).i₂)
            (by rw [← Category.assoc, (syzygyStep hS I₁ I₃ 0).i₂_comp_p₂, zero_comp])
        refine (ShortComplex.exact_and_mono_f_iff_of_iso (S₁ := T) ?_).1 ⟨?_, inferInstance⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by
              dsimp [T]
              rw [Category.comp_id]
              exact (Category.id_comp _).trans
                (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
                  (C := horseshoeCocomplex hS I₁ I₃) (syzygyStep hS I₁ I₃ 0).i₂ _))
            (by
              dsimp [T]
              rw [Category.id_comp, Category.comp_id]
              exact horseshoeCocomplex_d hS I₁ I₃ 0)
        · exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
            ({ τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := (syzygyStep hS I₁ I₃ 1).i₂ } :
              ShortComplex.mk (syzygyStep hS I₁ I₃ 0).i₂ (syzygyStep hS I₁ I₃ 0).p₂
                (syzygyStep hS I₁ I₃ 0).i₂_comp_p₂ ⟶ T)).1
            (syzygyStep hS I₁ I₃ 0).shortExact_middle.exact
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
      have : Epi (syzygyStep hS I₁ I₃ n).p₂ := (syzygyStep hS I₁ I₃ n).epi_p₂
      have : Mono (syzygyStep hS I₁ I₃ (n + 2)).i₂ := (syzygyStep hS I₁ I₃ (n + 2)).mono_i₂
      let T : ShortComplex C :=
        ShortComplex.mk
          ((syzygyStep hS I₁ I₃ n).p₂ ≫ (syzygyStep hS I₁ I₃ (n + 1)).i₂)
          ((syzygyStep hS I₁ I₃ (n + 1)).p₂ ≫ (syzygyStep hS I₁ I₃ (n + 2)).i₂)
          (by rw [Category.assoc, ← Category.assoc (syzygyStep hS I₁ I₃ (n + 1)).i₂,
                (syzygyStep hS I₁ I₃ (n + 1)).i₂_comp_p₂, zero_comp, comp_zero])
      refine (ShortComplex.exact_iff_of_iso (S₁ := T) ?_).1 ?_
      · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            dsimp [T]
            rw [Category.id_comp, Category.comp_id]
            exact horseshoeCocomplex_d hS I₁ I₃ n)
          (by
            dsimp [T]
            rw [Category.id_comp, Category.comp_id]
            exact horseshoeCocomplex_d hS I₁ I₃ (n + 1))
      · let Tmid : ShortComplex C :=
          ShortComplex.mk (syzygyStep hS I₁ I₃ (n + 1)).i₂
            ((syzygyStep hS I₁ I₃ (n + 1)).p₂ ≫ (syzygyStep hS I₁ I₃ (n + 2)).i₂)
            (by rw [← Category.assoc, (syzygyStep hS I₁ I₃ (n + 1)).i₂_comp_p₂, zero_comp])
        have hmid : Tmid.Exact :=
          (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
            ({ τ₁ := 𝟙 _
               τ₂ := 𝟙 _
               τ₃ := (syzygyStep hS I₁ I₃ (n + 2)).i₂ } :
              ShortComplex.mk (syzygyStep hS I₁ I₃ (n + 1)).i₂ (syzygyStep hS I₁ I₃ (n + 1)).p₂
                (syzygyStep hS I₁ I₃ (n + 1)).i₂_comp_p₂ ⟶ Tmid)).1
            (syzygyStep hS I₁ I₃ (n + 1)).shortExact_middle.exact
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
          ({ τ₁ := (syzygyStep hS I₁ I₃ n).p₂
             τ₂ := 𝟙 _
             τ₃ := 𝟙 _ } : T ⟶ Tmid)).2 hmid⟩

/-- The left cochain map `I₁.cocomplex ⟶ horseshoeMiddle.cocomplex`, given degreewise by
`biprod.inl`. -/
private noncomputable def horseshoeF {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    I₁.cocomplex ⟶ (horseshoeMiddle hS I₁ I₃).cocomplex :=
  CochainComplex.ofHom
    (fun n ↦ (biprod.inl : I₁.cocomplex.X n ⟶ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n))
    (fun n ↦ by
      change biprod.inl ≫ (horseshoeCocomplex hS I₁ I₃).d n (n + 1) =
        I₁.cocomplex.d n (n + 1) ≫ biprod.inl
      rw [horseshoeCocomplex_d, reassoc_of% (syzygyStep hS I₁ I₃ n).comm_bot_left,
        (syzygyStep hS I₁ I₃ (n + 1)).comm_top_left, ← Category.assoc, syzProj_comp_syzIncl])

/-- The right cochain map `horseshoeMiddle.cocomplex ⟶ I₃.cocomplex`, given degreewise by
`biprod.snd`. -/
private noncomputable def horseshoeG {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    (horseshoeMiddle hS I₁ I₃).cocomplex ⟶ I₃.cocomplex :=
  CochainComplex.ofHom
    (fun n ↦ (biprod.snd : I₁.cocomplex.X n ⊞ I₃.cocomplex.X n ⟶ I₃.cocomplex.X n))
    (fun n ↦ by
      change biprod.snd ≫ I₃.cocomplex.d n (n + 1) =
        (horseshoeCocomplex hS I₁ I₃).d n (n + 1) ≫ biprod.snd
      rw [horseshoeCocomplex_d, Category.assoc, (syzygyStep hS I₁ I₃ (n + 1)).comm_top_right,
        reassoc_of% (syzygyStep hS I₁ I₃ n).comm_bot_right, syzProj_comp_syzIncl])

/-- **The Injective Horseshoe Lemma.** Given a short exact sequence `S` in an abelian category and
injective resolutions `I₁` of `S.X₁` and `I₃` of `S.X₃`, there exists an injective resolution of
`S.X₂` with degree-`n` term `I₁.cocomplex.X n ⊞ I₃.cocomplex.X n` fitting into a degreewise split
short exact sequence of cochain complexes compatible with the coaugmentations. -/
noncomputable def horseshoe {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    Horseshoe hS I₁ I₃ where
  middle := horseshoeMiddle hS I₁ I₃
  f := horseshoeF hS I₁ I₃
  g := horseshoeG hS I₁ I₃
  f_comp_g := by
    ext n
    exact biprod.inl_snd
  shortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
    exact (ShortComplex.Splitting.ofHasBinaryBiproduct
      (I₁.cocomplex.X n) (I₃.cocomplex.X n)).shortExact
  split n := ShortComplex.Splitting.ofHasBinaryBiproduct (I₁.cocomplex.X n) (I₃.cocomplex.X n)
  comm_f := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    cases n with
    | zero =>
      dsimp [horseshoeMiddle, horseshoeF]
      rw [CochainComplex.single₀_map_f_zero,
        CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      exact (syzygyStep hS I₁ I₃ 0).comm_top_left
    | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _
  comm_g := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    cases n with
    | zero =>
      dsimp [horseshoeMiddle, horseshoeG]
      rw [CochainComplex.single₀_map_f_zero,
        CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      exact (syzygyStep hS I₁ I₃ 0).comm_top_right.symm
    | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _

/-- In degree `n`, the middle complex of `horseshoe hS I₁ I₃` is
`I₁.cocomplex.X n ⊞ I₃.cocomplex.X n`. -/
lemma horseshoe_middle_cocomplex_X {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    (horseshoe hS I₁ I₃).middle.cocomplex.X n = (I₁.cocomplex.X n ⊞ I₃.cocomplex.X n) := by
  rfl

/-- In degree `n`, the left map of `horseshoe hS I₁ I₃` is the first biproduct inclusion
`biprod.inl`. -/
lemma horseshoe_f_f {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    (horseshoe hS I₁ I₃).f.f n ≫ eqToHom (horseshoe_middle_cocomplex_X hS I₁ I₃ n) =
      (biprod.inl : I₁.cocomplex.X n ⟶ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n) := by
  exact Category.comp_id _

/-- In degree `n`, the right map of `horseshoe hS I₁ I₃` is the second biproduct projection
`biprod.snd`. -/
lemma horseshoe_g_f {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    eqToHom (horseshoe_middle_cocomplex_X hS I₁ I₃ n).symm ≫ (horseshoe hS I₁ I₃).g.f n =
      (biprod.snd : I₁.cocomplex.X n ⊞ I₃.cocomplex.X n ⟶ I₃.cocomplex.X n) := by
  exact Category.id_comp _

end Construction

section Lifting

/-- A morphism of injective horseshoes lying over a morphism `φ : S ⟶ S'` of short exact
sequences: a morphism `hom : H.shortComplex ⟶ H'.shortComplex` of short complexes of cochain
complexes whose three components lift `φ.τ₁`, `φ.τ₂`, and `φ.τ₃` respectively. -/
@[ext]
structure HorseshoeHom {S S' : ShortComplex C} (φ : S ⟶ S')
    {hS : S.ShortExact} {hS' : S'.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    {J₁ : InjectiveResolution S'.X₁} {J₃ : InjectiveResolution S'.X₃}
    (H : Horseshoe hS I₁ I₃) (H' : Horseshoe hS' J₁ J₃) where
  /-- The underlying morphism between the short complexes of cochain complexes. -/
  hom : H.shortComplex ⟶ H'.shortComplex
  /-- Compatibility of `hom.τ₁` with `φ.τ₁` and the coaugmentations of `I₁` and `J₁`. -/
  comm₁ : I₁.ι ≫ hom.τ₁ = (CochainComplex.single₀ C).map φ.τ₁ ≫ J₁.ι
  /-- Compatibility of `hom.τ₂` with `φ.τ₂` and the coaugmentations of the middle resolutions. -/
  comm₂ : H.middle.ι ≫ hom.τ₂ = (CochainComplex.single₀ C).map φ.τ₂ ≫ H'.middle.ι
  /-- Compatibility of `hom.τ₃` with `φ.τ₃` and the coaugmentations of `I₃` and `J₃`. -/
  comm₃ : I₃.ι ≫ hom.τ₃ = (CochainComplex.single₀ C).map φ.τ₃ ≫ J₃.ι

attribute [reassoc (attr := simp)] HorseshoeHom.comm₁ HorseshoeHom.comm₂ HorseshoeHom.comm₃

namespace HorseshoeHom

variable {S S' S'' : ShortComplex C} {φ : S ⟶ S'} {φ' : S' ⟶ S''}
  {hS : S.ShortExact} {hS' : S'.ShortExact} {hS'' : S''.ShortExact}
  {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
  {J₁ : InjectiveResolution S'.X₁} {J₃ : InjectiveResolution S'.X₃}
  {K₁ : InjectiveResolution S''.X₁} {K₃ : InjectiveResolution S''.X₃}
  {H : Horseshoe hS I₁ I₃} {H' : Horseshoe hS' J₁ J₃} {H'' : Horseshoe hS'' K₁ K₃}

@[reassoc (attr := simp)]
lemma comm₁_zero (ψ : HorseshoeHom φ H H') :
    I₁.ι.f 0 ≫ ψ.hom.τ₁.f 0 = φ.τ₁ ≫ J₁.ι.f 0 :=
  congrArg (fun α ↦ α.f 0) ψ.comm₁ |>.trans (by simp)

@[reassoc (attr := simp)]
lemma comm₂_zero (ψ : HorseshoeHom φ H H') :
    H.middle.ι.f 0 ≫ ψ.hom.τ₂.f 0 = φ.τ₂ ≫ H'.middle.ι.f 0 :=
  congrArg (fun α ↦ α.f 0) ψ.comm₂ |>.trans (by simp)

@[reassoc (attr := simp)]
lemma comm₃_zero (ψ : HorseshoeHom φ H H') :
    I₃.ι.f 0 ≫ ψ.hom.τ₃.f 0 = φ.τ₃ ≫ J₃.ι.f 0 :=
  congrArg (fun α ↦ α.f 0) ψ.comm₃ |>.trans (by simp)

@[reassoc (attr := simp)]
lemma comm₁₂ (ψ : HorseshoeHom φ H H') : ψ.hom.τ₁ ≫ H'.f = H.f ≫ ψ.hom.τ₂ :=
  ψ.hom.comm₁₂

@[reassoc (attr := simp)]
lemma comm₂₃ (ψ : HorseshoeHom φ H H') : ψ.hom.τ₂ ≫ H'.g = H.g ≫ ψ.hom.τ₃ :=
  ψ.hom.comm₂₃

/-- The identity morphism on an injective horseshoe `H`. -/
@[expose]
def id (H : Horseshoe hS I₁ I₃) : HorseshoeHom (𝟙 S) H H where
  hom := 𝟙 H.shortComplex
  comm₁ := by simp
  comm₂ := by simp
  comm₃ := by simp

@[simp]
lemma id_hom (H : Horseshoe hS I₁ I₃) : (id H).hom = 𝟙 H.shortComplex := by
  rfl

/-- Composition of morphisms of injective horseshoes. -/
@[expose]
def comp (ψ : HorseshoeHom φ H H') (ψ' : HorseshoeHom φ' H' H'') :
    HorseshoeHom (φ ≫ φ') H H'' where
  hom := ψ.hom ≫ ψ'.hom
  comm₁ := by
    rw [ShortComplex.comp_τ₁, ← Category.assoc, ψ.comm₁, Category.assoc, ψ'.comm₁,
      ← Category.assoc, ← Functor.map_comp, ShortComplex.comp_τ₁]
  comm₂ := by
    rw [ShortComplex.comp_τ₂, ← Category.assoc, ψ.comm₂, Category.assoc, ψ'.comm₂,
      ← Category.assoc, ← Functor.map_comp, ShortComplex.comp_τ₂]
  comm₃ := by
    rw [ShortComplex.comp_τ₃, ← Category.assoc, ψ.comm₃, Category.assoc, ψ'.comm₃,
      ← Category.assoc, ← Functor.map_comp, ShortComplex.comp_τ₃]

@[simp]
lemma comp_hom (ψ : HorseshoeHom φ H H') (ψ' : HorseshoeHom φ' H' H'') :
    (ψ.comp ψ').hom = ψ.hom ≫ ψ'.hom := by
  rfl

end HorseshoeHom

section LiftConstruction

variable {S S' : ShortComplex C} (φ : S ⟶ S')
  {hS : S.ShortExact} {hS' : S'.ShortExact}
  {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
  {J₁ : InjectiveResolution S'.X₁} {J₃ : InjectiveResolution S'.X₃}
  (H : Horseshoe hS I₁ I₃) (H' : Horseshoe hS' J₁ J₃)

/-- Retraction `H.middle^n ⟶ I₁^n` extracted from `H.split n` with simplified endpoints. -/
private noncomputable def splitR {T : ShortComplex C} {hT : T.ShortExact}
    {A₁ : InjectiveResolution T.X₁} {A₃ : InjectiveResolution T.X₃}
    (K : Horseshoe hT A₁ A₃) (n : ℕ) : K.middle.cocomplex.X n ⟶ A₁.cocomplex.X n :=
  (K.split n).r

/-- Section `I₃^n ⟶ H.middle^n` extracted from `H.split n` with simplified endpoints. -/
private noncomputable def splitS {T : ShortComplex C} {hT : T.ShortExact}
    {A₁ : InjectiveResolution T.X₁} {A₃ : InjectiveResolution T.X₃}
    (K : Horseshoe hT A₁ A₃) (n : ℕ) : A₃.cocomplex.X n ⟶ K.middle.cocomplex.X n :=
  (K.split n).s

private lemma f_comp_splitR {T : ShortComplex C} {hT : T.ShortExact}
    {A₁ : InjectiveResolution T.X₁} {A₃ : InjectiveResolution T.X₃}
    (K : Horseshoe hT A₁ A₃) (n : ℕ) : K.f.f n ≫ splitR K n = 𝟙 (A₁.cocomplex.X n) :=
  (K.split n).f_r

private lemma splitS_comp_g {T : ShortComplex C} {hT : T.ShortExact}
    {A₁ : InjectiveResolution T.X₁} {A₃ : InjectiveResolution T.X₃}
    (K : Horseshoe hT A₁ A₃) (n : ℕ) : splitS K n ≫ K.g.f n = 𝟙 (A₃.cocomplex.X n) :=
  (K.split n).s_g

private lemma split_id {T : ShortComplex C} {hT : T.ShortExact}
    {A₁ : InjectiveResolution T.X₁} {A₃ : InjectiveResolution T.X₃}
    (K : Horseshoe hT A₁ A₃) (n : ℕ) :
    splitR K n ≫ K.f.f n + K.g.f n ≫ splitS K n = 𝟙 (K.middle.cocomplex.X n) :=
  (K.split n).id

private lemma g_comp_splitS {T : ShortComplex C} {hT : T.ShortExact}
    {A₁ : InjectiveResolution T.X₁} {A₃ : InjectiveResolution T.X₃}
    (K : Horseshoe hT A₁ A₃) (n : ℕ) :
    K.g.f n ≫ splitS K n = 𝟙 (K.middle.cocomplex.X n) - splitR K n ≫ K.f.f n :=
  (K.split n).g_s

/-- Base degree-`n` map between the middle complexes before adding the off-diagonal correction
`H.g.f n ≫ h ≫ H'.f.f n`. -/
private noncomputable def liftBaseAt (n : ℕ) :
    H.middle.cocomplex.X n ⟶ H'.middle.cocomplex.X n :=
  splitR H n ≫ (CategoryTheory.InjectiveResolution.desc φ.τ₁ J₁ I₁).f n ≫ H'.f.f n +
    H.g.f n ≫ (CategoryTheory.InjectiveResolution.desc φ.τ₃ J₃ I₃).f n ≫ splitS H' n

/-- Degree-`n` middle map parameterized by an arbitrary correction `h : I₃^n ⟶ J₁^n`. -/
private noncomputable def liftMiddleAt (n : ℕ) (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n) :
    H.middle.cocomplex.X n ⟶ H'.middle.cocomplex.X n :=
  liftBaseAt φ H H' n + H.g.f n ≫ h ≫ H'.f.f n

private lemma f_comp_liftBaseAt (n : ℕ) :
    H.f.f n ≫ liftBaseAt φ H H' n =
      (CategoryTheory.InjectiveResolution.desc φ.τ₁ J₁ I₁).f n ≫ H'.f.f n := by
  dsimp only [liftBaseAt]
  rw [Preadditive.comp_add, ← Category.assoc, f_comp_splitR, Category.id_comp,
    ← Category.assoc, H.f_f_comp_g_f, zero_comp, add_zero]

private lemma liftBaseAt_comp_g (n : ℕ) :
    liftBaseAt φ H H' n ≫ H'.g.f n =
      H.g.f n ≫ (CategoryTheory.InjectiveResolution.desc φ.τ₃ J₃ I₃).f n := by
  dsimp only [liftBaseAt]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, H'.f_f_comp_g_f, comp_zero, comp_zero,
    zero_add, Category.assoc, Category.assoc, splitS_comp_g, Category.comp_id]

private lemma f_comp_liftMiddleAt (n : ℕ) (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n) :
    H.f.f n ≫ liftMiddleAt φ H H' n h =
      (CategoryTheory.InjectiveResolution.desc φ.τ₁ J₁ I₁).f n ≫ H'.f.f n := by
  dsimp only [liftMiddleAt]
  rw [Preadditive.comp_add, f_comp_liftBaseAt, ← Category.assoc, H.f_f_comp_g_f, zero_comp,
    add_zero]

private lemma liftMiddleAt_comp_g (n : ℕ) (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n) :
    liftMiddleAt φ H H' n h ≫ H'.g.f n =
      H.g.f n ≫ (CategoryTheory.InjectiveResolution.desc φ.τ₃ J₃ I₃).f n := by
  dsimp only [liftMiddleAt]
  rw [Preadditive.add_comp, liftBaseAt_comp_g, Category.assoc, Category.assoc, H'.f_f_comp_g_f,
    comp_zero, comp_zero, add_zero]

private lemma ι₀_eq_ι_f_zero {Z : C} (I : InjectiveResolution Z) :
    (I.ι₀ : ((CochainComplex.single₀ C).obj Z).X 0 ⟶ I.cocomplex.X 0) = I.ι.f 0 :=
  (congrArg Subtype.val I.fromSingle₀Equiv_ι).symm

private lemma comm_f_ι₀ {T : ShortComplex C} {hT : T.ShortExact}
    {A₁ : InjectiveResolution T.X₁} {A₃ : InjectiveResolution T.X₃}
    (K : Horseshoe hT A₁ A₃) : T.f ≫ K.middle.ι₀ = A₁.ι₀ ≫ K.f.f 0 := by
  rw [ι₀_eq_ι_f_zero, ι₀_eq_ι_f_zero]
  exact K.comm_f_zero

private lemma comm_g_ι₀ {T : ShortComplex C} {hT : T.ShortExact}
    {A₁ : InjectiveResolution T.X₁} {A₃ : InjectiveResolution T.X₃}
    (K : Horseshoe hT A₁ A₃) : T.g ≫ A₃.ι₀ = K.middle.ι₀ ≫ K.g.f 0 := by
  rw [ι₀_eq_ι_f_zero, ι₀_eq_ι_f_zero]
  exact K.comm_g_zero

private lemma desc_commutes_ι₀ {Y Z : C} (f : Z ⟶ Y)
    (I : InjectiveResolution Y) (J : InjectiveResolution Z) :
    J.ι₀ ≫ (CategoryTheory.InjectiveResolution.desc f I J).f 0 = f ≫ I.ι₀ := by
  rw [ι₀_eq_ι_f_zero, ι₀_eq_ι_f_zero]
  exact CategoryTheory.InjectiveResolution.desc_commutes_zero f I J

/-- The degree-`0` defect measuring the failure of `liftBaseAt 0` to commute with the
coaugmentations. -/
private noncomputable def liftDefectZero : S.X₂ ⟶ H'.middle.cocomplex.X 0 :=
  φ.τ₂ ≫ H'.middle.ι₀ - H.middle.ι₀ ≫ liftBaseAt φ H H' 0

private lemma liftDefectZero_comp_g : liftDefectZero φ H H' ≫ H'.g.f 0 = 0 := by
  dsimp only [liftDefectZero]
  rw [Preadditive.sub_comp, Category.assoc, ← comm_g_ι₀ H', ← Category.assoc, φ.comm₂₃,
    Category.assoc, Category.assoc, liftBaseAt_comp_g, ← Category.assoc H.middle.ι₀,
    ← comm_g_ι₀ H, Category.assoc, desc_commutes_ι₀, sub_self]

private lemma liftDefectZero_factor :
    (liftDefectZero φ H H' ≫ splitR H' 0) ≫ H'.f.f 0 = liftDefectZero φ H H' := by
  have hcomp := liftDefectZero φ H H' ≫= split_id H' 0
  rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc, ← Category.assoc,
    liftDefectZero_comp_g, zero_comp, add_zero] at hcomp
  exact hcomp

private lemma f_comp_liftDefectZero_r :
    S.f ≫ (liftDefectZero φ H H' ≫ splitR H' 0) = 0 := by
  have : Mono (H'.f.f 0) := (H'.split 0).mono_f
  rw [← cancel_mono (H'.f.f 0), zero_comp, Category.assoc, liftDefectZero_factor]
  dsimp only [liftDefectZero]
  rw [Preadditive.comp_sub, ← Category.assoc, ← φ.comm₁₂, Category.assoc, comm_f_ι₀ H',
    ← Category.assoc S.f, comm_f_ι₀ H, Category.assoc, f_comp_liftBaseAt,
    ← Category.assoc I₁.ι₀, desc_commutes_ι₀, Category.assoc, sub_self]

/-- The degree-`0` off-diagonal correction `I₃^0 ⟶ J₁^0`, built by descending the defect across
`S.g` and extending along the monomorphism `I₃.ι₀` into the injective object `J₁^0`. -/
private noncomputable def liftHZero : I₃.cocomplex.X 0 ⟶ J₁.cocomplex.X 0 := by
  have : Epi S.g := hS.epi_g
  exact Injective.factorThru
    (hS.exact.desc (liftDefectZero φ H H' ≫ splitR H' 0) (f_comp_liftDefectZero_r φ H H')) I₃.ι₀

private lemma liftMiddleAt_zero_comm :
    H.middle.ι₀ ≫ liftMiddleAt φ H H' 0 (liftHZero φ H H') = φ.τ₂ ≫ H'.middle.ι₀ := by
  have : Epi S.g := hS.epi_g
  dsimp only [liftMiddleAt, liftHZero]
  rw [Preadditive.comp_add, ← Category.assoc, ← comm_g_ι₀ H, Category.assoc,
    ← Category.assoc I₃.ι₀, Injective.comp_factorThru, ← Category.assoc, hS.exact.g_desc,
    liftDefectZero_factor]
  dsimp only [liftDefectZero]
  abel

/-- The defect at degree `n` measuring the failure of `liftMiddleAt n h` and `liftBaseAt (n + 1)`
to commute with the differentials from degree `n` to `n + 1`. -/
private noncomputable def liftDefect (n : ℕ) (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n) :
    H.middle.cocomplex.X n ⟶ H'.middle.cocomplex.X (n + 1) :=
  liftMiddleAt φ H H' n h ≫ H'.middle.cocomplex.d n (n + 1) -
    H.middle.cocomplex.d n (n + 1) ≫ liftBaseAt φ H H' (n + 1)

private lemma liftDefect_comp_g (n : ℕ) (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n) :
    liftDefect φ H H' n h ≫ H'.g.f (n + 1) = 0 := by
  dsimp only [liftDefect]
  rw [Preadditive.sub_comp, Category.assoc, ← H'.g.comm n (n + 1), ← Category.assoc,
    liftMiddleAt_comp_g, Category.assoc, Category.assoc, liftBaseAt_comp_g, ← Category.assoc,
    ← Category.assoc (H.middle.cocomplex.d n (n + 1)), ← H.g.comm n (n + 1), Category.assoc,
    (CategoryTheory.InjectiveResolution.desc φ.τ₃ J₃ I₃).comm n (n + 1), Category.assoc, sub_self]

private lemma liftDefect_factor (n : ℕ) (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n) :
    (liftDefect φ H H' n h ≫ splitR H' (n + 1)) ≫ H'.f.f (n + 1) = liftDefect φ H H' n h := by
  have hcomp := liftDefect φ H H' n h ≫= split_id H' (n + 1)
  rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc, ← Category.assoc,
    liftDefect_comp_g, zero_comp, add_zero] at hcomp
  exact hcomp

private lemma f_comp_liftDefect (n : ℕ) (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n) :
    H.f.f n ≫ liftDefect φ H H' n h = 0 := by
  dsimp only [liftDefect]
  rw [Preadditive.comp_sub, ← Category.assoc, f_comp_liftMiddleAt, Category.assoc,
    H'.f.comm n (n + 1), ← Category.assoc, ← Category.assoc (H.f.f n), H.f.comm n (n + 1),
    Category.assoc, Category.assoc, f_comp_liftBaseAt, ← Category.assoc,
    (CategoryTheory.InjectiveResolution.desc φ.τ₁ J₁ I₁).comm n (n + 1), Category.assoc, sub_self]

/-- The map `I₃^n ⟶ J₁^{n+1}` obtained by splitting the degree-`n` defect across `H.g.f n` and
`H'.f.f (n + 1)`. -/
private noncomputable def liftQuot (n : ℕ) (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n) :
    I₃.cocomplex.X n ⟶ J₁.cocomplex.X (n + 1) :=
  splitS H n ≫ liftDefect φ H H' n h ≫ splitR H' (n + 1)

private lemma g_comp_liftQuot_comp_f (n : ℕ) (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n) :
    H.g.f n ≫ liftQuot φ H H' n h ≫ H'.f.f (n + 1) = liftDefect φ H H' n h := by
  dsimp only [liftQuot]
  rw [Category.assoc, liftDefect_factor, ← Category.assoc, g_comp_splitS, Preadditive.sub_comp,
    Category.id_comp, Category.assoc, f_comp_liftDefect, comp_zero, sub_zero]

private lemma liftMiddleAt_comm_of_d_comp {n : ℕ}
    {h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n}
    {h' : I₃.cocomplex.X (n + 1) ⟶ J₁.cocomplex.X (n + 1)}
    (hd : I₃.cocomplex.d n (n + 1) ≫ h' = liftQuot φ H H' n h) :
    liftMiddleAt φ H H' n h ≫ H'.middle.cocomplex.d n (n + 1) =
      H.middle.cocomplex.d n (n + 1) ≫ liftMiddleAt φ H H' (n + 1) h' := by
  dsimp only [liftMiddleAt]
  rw [Preadditive.comp_add, ← Category.assoc (H.middle.cocomplex.d n (n + 1)),
    ← H.g.comm n (n + 1), Category.assoc, ← Category.assoc (I₃.cocomplex.d n (n + 1)), hd,
    g_comp_liftQuot_comp_f]
  dsimp only [liftDefect, liftMiddleAt]
  abel

/-- The degree-`1` off-diagonal correction `I₃^1 ⟶ J₁^1`. -/
private noncomputable def liftHOne : I₃.cocomplex.X 1 ⟶ J₁.cocomplex.X 1 :=
  I₃.exact_ι₀.descToInjective (liftQuot φ H H' 0 (liftHZero φ H H')) (by
    have : Epi S.g := hS.epi_g
    have : Mono (H'.f.f 1) := (H'.split 1).mono_f
    change I₃.ι₀ ≫ liftQuot φ H H' 0 (liftHZero φ H H') = 0
    rw [← cancel_epi S.g, ← cancel_mono (H'.f.f 1), comp_zero, zero_comp,
      Category.assoc, Category.assoc, ← Category.assoc S.g, comm_g_ι₀ H, Category.assoc,
      g_comp_liftQuot_comp_f]
    dsimp only [liftDefect]
    rw [Preadditive.comp_sub, ← Category.assoc, liftMiddleAt_zero_comm, Category.assoc,
      H'.middle.ι₀_comp_d, comp_zero, ← Category.assoc, H.middle.ι₀_comp_d, zero_comp, sub_self])

private lemma liftMiddleAt_one_comm :
    liftMiddleAt φ H H' 0 (liftHZero φ H H') ≫ H'.middle.cocomplex.d 0 1 =
      H.middle.cocomplex.d 0 1 ≫ liftMiddleAt φ H H' 1 (liftHOne φ H H') :=
  liftMiddleAt_comm_of_d_comp φ H H' (I₃.exact_ι₀.comp_descToInjective _ _)

/-- The degree-`(n + 2)` off-diagonal correction `I₃^{n+2} ⟶ J₁^{n+2}` constructed inductively
from the commutative square between degrees `n` and `n + 1`. -/
private noncomputable def liftHSucc (n : ℕ)
    (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n)
    (h' : I₃.cocomplex.X (n + 1) ⟶ J₁.cocomplex.X (n + 1))
    (w : liftMiddleAt φ H H' n h ≫ H'.middle.cocomplex.d n (n + 1) =
      H.middle.cocomplex.d n (n + 1) ≫ liftMiddleAt φ H H' (n + 1) h') :
    I₃.cocomplex.X (n + 2) ⟶ J₁.cocomplex.X (n + 2) :=
  (I₃.exact_succ n).descToInjective (liftQuot φ H H' (n + 1) h') (by
    have : Epi (H.g.f n) := (H.split n).epi_g
    have : Mono (H'.f.f (n + 2)) := (H'.split (n + 2)).mono_f
    rw [← cancel_epi (H.g.f n), ← cancel_mono (H'.f.f (n + 2)), comp_zero, zero_comp]
    change (H.g.f n ≫ I₃.cocomplex.d n (n + 1) ≫ liftQuot φ H H' (n + 1) h') ≫
      H'.f.f (n + 2) = 0
    rw [Category.assoc, Category.assoc, ← Category.assoc (H.g.f n), H.g.comm n (n + 1),
      Category.assoc, g_comp_liftQuot_comp_f]
    dsimp only [liftDefect]
    rw [Preadditive.comp_sub, ← Category.assoc, ← w, Category.assoc,
      H'.middle.cocomplex.d_comp_d, comp_zero, ← Category.assoc,
      H.middle.cocomplex.d_comp_d, zero_comp, sub_self])

private lemma liftMiddleAt_succ_comm (n : ℕ)
    (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n)
    (h' : I₃.cocomplex.X (n + 1) ⟶ J₁.cocomplex.X (n + 1))
    (w : liftMiddleAt φ H H' n h ≫ H'.middle.cocomplex.d n (n + 1) =
      H.middle.cocomplex.d n (n + 1) ≫ liftMiddleAt φ H H' (n + 1) h') :
    liftMiddleAt φ H H' (n + 1) h' ≫ H'.middle.cocomplex.d (n + 1) (n + 2) =
      H.middle.cocomplex.d (n + 1) (n + 2) ≫
        liftMiddleAt φ H H' (n + 2) (liftHSucc φ H H' n h h' w) :=
  liftMiddleAt_comm_of_d_comp φ H H' ((I₃.exact_succ n).comp_descToInjective _ _)

/-- Inductive family of consecutive off-diagonal corrections `h_n`, `h_{n+1}` together with the
cochain-map square between degrees `n` and `n + 1`. -/
private noncomputable def liftAux :
    (n : ℕ) →
      Σ' (h : I₃.cocomplex.X n ⟶ J₁.cocomplex.X n)
        (h' : I₃.cocomplex.X (n + 1) ⟶ J₁.cocomplex.X (n + 1)),
        liftMiddleAt φ H H' n h ≫ H'.middle.cocomplex.d n (n + 1) =
          H.middle.cocomplex.d n (n + 1) ≫ liftMiddleAt φ H H' (n + 1) h'
  | 0 => ⟨liftHZero φ H H', liftHOne φ H H', liftMiddleAt_one_comm φ H H'⟩
  | n + 1 =>
    let p := liftAux n
    ⟨p.2.1, liftHSucc φ H H' n p.1 p.2.1 p.2.2, liftMiddleAt_succ_comm φ H H' n p.1 p.2.1 p.2.2⟩

/-- The lifted cochain map `H.middle.cocomplex ⟶ H'.middle.cocomplex`. -/
private noncomputable def liftMiddle :
    H.middle.cocomplex ⟶ H'.middle.cocomplex :=
  CochainComplex.ofHom
    (fun n ↦ liftMiddleAt φ H H' n (liftAux φ H H' n).1)
    (fun n ↦ (liftAux φ H H' n).2.2)

/-- **Lifting morphisms of short exact sequences to horseshoes.** Any morphism `φ : S ⟶ S'`
between short exact sequences lifts to a morphism of injective horseshoes `HorseshoeHom φ H H'`
for arbitrary horseshoes `H` over `S` and `H'` over `S'`. -/
noncomputable def liftHorseshoeHom : HorseshoeHom φ H H' where
  hom :=
    { τ₁ := CategoryTheory.InjectiveResolution.desc φ.τ₁ J₁ I₁
      τ₂ := liftMiddle φ H H'
      τ₃ := CategoryTheory.InjectiveResolution.desc φ.τ₃ J₃ I₃
      comm₁₂ := by
        ext n
        exact (f_comp_liftMiddleAt φ H H' n (liftAux φ H H' n).1).symm
      comm₂₃ := by
        ext n
        exact liftMiddleAt_comp_g φ H H' n (liftAux φ H H' n).1 }
  comm₁ := CategoryTheory.InjectiveResolution.desc_commutes φ.τ₁ J₁ I₁
  comm₂ := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    cases n with
    | zero =>
      dsimp [liftMiddle, liftAux]
      rw [CochainComplex.single₀_map_f_zero, ← ι₀_eq_ι_f_zero, ← ι₀_eq_ι_f_zero]
      exact liftMiddleAt_zero_comm φ H H'
    | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _
  comm₃ := CategoryTheory.InjectiveResolution.desc_commutes φ.τ₃ J₃ I₃

@[simp]
lemma liftHorseshoeHom_hom_τ₁ :
    (liftHorseshoeHom φ H H').hom.τ₁ =
      CategoryTheory.InjectiveResolution.desc φ.τ₁ J₁ I₁ := by
  rfl

@[simp]
lemma liftHorseshoeHom_hom_τ₃ :
    (liftHorseshoeHom φ H H').hom.τ₃ =
      CategoryTheory.InjectiveResolution.desc φ.τ₃ J₃ I₃ := by
  rfl

end LiftConstruction

end Lifting

end PaperLib.CategoryTheory.InjectiveResolution
