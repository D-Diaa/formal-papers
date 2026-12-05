module

public import PaperLib.Algebra.KTheory.NerveSpanningStar
public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import PaperLib.AlgebraicTopology.ClassifyingSpace.MonoidFundamentalGroup
public import PaperLib.CategoryTheory.Exact.GrothendieckGroup.Devissage
public import PaperLib.CategoryTheory.Exact.QuillenExact.ObscureAxiom
public import Mathlib.RingTheory.ZMod
public import TauCeti.CategoryTheory.Exact.AdmissibleBaseChange
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
public import TauCeti.CategoryTheory.GrothendieckGroup.Resolving

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

/-!
# Quillen's $Q$-Construction, Higher Algebraic $K$-Groups, and $\pi_1(BQ\mathcal{E}, 0) \cong K_0$

Following D. Quillen (*Higher algebraic $K$-theory: I*, Lecture Notes in Mathematics, vol. 341,
Springer, 1973, pp. 85–147) and C. A. Weibel (*The $K$-Book: An Introduction to Algebraic
$K$-Theory*, Graduate Studies in Mathematics, vol. 145, American Mathematical Society, 2013,
Chapters II and IV, §6), this module constructs Quillen's $Q$-category $Q\mathcal{E}$ associated to
an exact structure $\mathcal{E}$ (`TauCeti.ExactStructure C`), defines higher algebraic $K$-groups
$K_n(\mathcal{E}) = \pi_{n+1}(|N(Q\mathcal{E})|, 0)$, establishes subobject factorization,
admissible-layer classification, and covariant opposite duality $Q(\mathcal{E}^{\mathrm{op}})
\simeq Q\mathcal{E}$ inducing $K_n(\mathcal{E}^{\mathrm{op}}) \cong K_n(\mathcal{E})$, proves
Quillen's fundamental group theorem $K_0(\mathcal{E}) \cong \pi_1(|N(Q\mathcal{E})|, 0)$ completely
under standard Lean axioms, and develops resolution, dévissage, and classical $K_0$ computations
over principal ideal domains and $\mathbb{Z}/p^r\mathbb{Z}$.

## Main declarations

- `CategoryTheory.QuillenExact.QuillenQ`, `CategoryTheory.QuillenExact.QuillenQ.Roof`,
  `CategoryTheory.QuillenExact.QuillenQ.instCategory`, `CategoryTheory.QuillenExact.QuillenQ.map`,
  `CategoryTheory.QuillenExact.quillenKGroup`: Quillen's $Q$-category, exact functoriality, and
  higher algebraic $K$-groups $K_n(\mathcal{E})$.
- `CategoryTheory.QuillenExact.QuillenQ.comp_assoc`,
  `CategoryTheory.QuillenExact.QuillenQ.inflHom`,
  `CategoryTheory.QuillenExact.QuillenQ.deflHom`,
  `CategoryTheory.QuillenExact.QuillenQ.hom_factorization`,
  `CategoryTheory.QuillenExact.QuillenQ.homEquivAdmissibleLayer`,
  `CategoryTheory.QuillenExact.QuillenQ.opEquiv`,
  `CategoryTheory.QuillenExact.quillenKGroupOpMulEquiv`: roof associativity, inflation/deflation
  embeddings, canonical factorization, admissible-layer bijection, and covariant opposite duality.
- `CategoryTheory.QuillenExact.grothendieckGroupEquivPi1Q`: Quillen's canonical additive
  isomorphism $K_0(\mathcal{E}) \simeq_+ \pi_1(|N(Q\mathcal{E})|, 0)$.
- `CategoryTheory.QuillenExact.k0ResolutionEquiv`,
  `CategoryTheory.QuillenExact.k0DevissageEquiv`,
  `CategoryTheory.QuillenExact.k0FGProjPIDEquivInt`,
  `CategoryTheory.QuillenExact.k0FiniteLengthZModPowEquiv`: algebraic resolution and dévissage on
  $K_0$ and non-degenerate classical computations over PIDs and $\mathbb{Z}/p^r\mathbb{Z}$.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.NerveSpanningStar Opposite Simplicial
  Convexity Topology
open scoped ZeroObject unitInterval Topology.Homotopy

namespace CategoryTheory.QuillenExact

/-! ### 1. Base Change of Inflations Along Deflations and Quillen's $Q$-Category -/

section RoofCategory

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Pulling back a conflation `S` (`Y₁ ↣ X₁ ↠ C₁`) along an admissible deflation `p₂ : Y₂ ↠ X₁`
along its inflation leg `S.f` produces a conflation `Q ↣ Y₂ ↠ C₁` with the same cokernel `S.X₃`. -/
theorem conflation_pullback_inflation_along_deflation (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) {Y₂ Q : C} {q₁ : Q ⟶ S.X₁} {q₂ : Q ⟶ Y₂}
    {p₂ : Y₂ ⟶ S.X₂} (hp₂ : E.IsDeflation p₂) (sq : IsPullback q₁ q₂ S.f p₂) :
    E.Conflation (ShortComplex.mk q₂ (p₂ ≫ S.g)
      (by rw [← Category.assoc, ← sq.w, Category.assoc, S.zero, comp_zero])) := by
  have hz : q₂ ≫ (p₂ ≫ S.g) = 0 := by
    rw [← Category.assoc, ← sq.w, Category.assoc, S.zero, comp_zero]
  have hdef : E.IsDeflation (p₂ ≫ S.g) := E.isDeflation_comp p₂ S.g hp₂ (E.isDeflation_g hS)
  have hkp := E.isKernelCokernelPair S hS
  refine E.conflation_of_isLimit_of_isDeflation
    (KernelFork.IsLimit.ofι q₂ hz
      (fun {T} u hu ↦ sq.lift (hkp.lift (u ≫ p₂) (by simp [hu])) u
        (hkp.lift_f (u ≫ p₂) (by simp [hu])))
      (fun {_} _ _ ↦ sq.lift_snd _ _ _)
      (fun {T} u hu m hm ↦ sq.hom_ext ?_ (hm.trans (sq.lift_snd _ _ _).symm))) hdef
  have : Mono S.f := (E.isInflation_f hS).mono
  rw [← cancel_mono S.f, sq.lift_fst, hkp.lift_f, Category.assoc, sq.w, ← Category.assoc, hm]

/-- Pulling back an inflation along a deflation yields an inflation. -/
theorem isInflation_snd_of_isPullback_of_isDeflation (E : TauCeti.ExactStructure C)
    {Q Y₁ Y₂ X₁ : C} {q₁ : Q ⟶ Y₁} {q₂ : Q ⟶ Y₂} {i₁ : Y₁ ⟶ X₁} {p₂ : Y₂ ⟶ X₁}
    (hi₁ : E.IsInflation i₁) (hp₂ : E.IsDeflation p₂) (sq : IsPullback q₁ q₂ i₁ p₂) :
    E.IsInflation q₂ := by
  obtain ⟨C₁, c₁, hz, hS⟩ := (E.isInflation_iff i₁).mp hi₁
  exact E.isInflation_f (conflation_pullback_inflation_along_deflation E hS hp₂ sq)

/-- Symmetry helper obtaining `HasPullback f g` when `g` is an admissible deflation. -/
theorem hasPullback_of_isDeflation_right (E : TauCeti.ExactStructure C)
    {X Y Z : C} (f : X ⟶ Z) {g : Y ⟶ Z} (hg : E.IsDeflation g) : HasPullback f g := by
  have : HasPullback g f := E.hasPullbacks_deflations.hasPullback f hg
  exact hasPullback_symmetry g f

/-- Objects of **Quillen's $Q$-category** $Q\mathcal{E}$ associated to an exact structure `E` on
`C` (Quillen, *LNM* 341, 1973, §2). -/
structure QuillenQ (E : TauCeti.ExactStructure C) : Type u where
  /-- The underlying object in the exact category `C`. -/
  obj : C

namespace QuillenQ

/-- Construct an object of `QuillenQ E` from an object of `C`. -/
abbrev of (E : TauCeti.ExactStructure C) (X : C) : QuillenQ E := ⟨X⟩

/-- A **$Q$-roof** from `X` to `Z` in `E` is a diagram `X ←p— Y —i→ Z` where `p` is an admissible
deflation and `i` is an admissible inflation. -/
structure Roof (E : TauCeti.ExactStructure C) (X Z : QuillenQ E) : Type (max u v) where
  /-- The middle object `Y` of the roof `X ←p— Y —i→ Z`. -/
  apex : C
  /-- The admissible deflation leg `p : Y ↠ X`. -/
  defl : apex ⟶ X.obj
  /-- The admissible inflation leg `i : Y ↣ Z`. -/
  infl : apex ⟶ Z.obj
  /-- Proof that `defl` is an admissible deflation in `E`. -/
  isDeflation_defl : E.IsDeflation defl
  /-- Proof that `infl` is an admissible inflation in `E`. -/
  isInflation_infl : E.IsInflation infl

/-- Equivalence of two $Q$-roofs via an apex isomorphism compatible with both legs. -/
def Roof.Equiv {E : TauCeti.ExactStructure C} {X Z : QuillenQ E}
    (R₁ R₂ : Roof E X Z) : Prop :=
  ∃ e : R₁.apex ≅ R₂.apex, e.hom ≫ R₂.defl = R₁.defl ∧ e.hom ≫ R₂.infl = R₁.infl

/-- Any isomorphism witnessing equivalence of two $Q$-roofs is unique. -/
theorem Roof.iso_unique {E : TauCeti.ExactStructure C} {X Z : QuillenQ E}
    {R₁ R₂ : Roof E X Z} {e₁ e₂ : R₁.apex ≅ R₂.apex}
    (h₁ : e₁.hom ≫ R₂.infl = R₁.infl) (h₂ : e₂.hom ≫ R₂.infl = R₁.infl) : e₁ = e₂ := by
  have : Mono R₂.infl := R₂.isInflation_infl.mono
  ext; rw [← cancel_mono R₂.infl, h₁, h₂]

/-- Reflexivity of `Roof.Equiv`. -/
theorem Roof.Equiv.refl {E : TauCeti.ExactStructure C} {X Z : QuillenQ E} (R : Roof E X Z) :
    Roof.Equiv R R := ⟨Iso.refl R.apex, Category.id_comp _, Category.id_comp _⟩

/-- Symmetry of `Roof.Equiv`. -/
theorem Roof.Equiv.symm {E : TauCeti.ExactStructure C} {X Z : QuillenQ E}
    {R₁ R₂ : Roof E X Z} : Roof.Equiv R₁ R₂ → Roof.Equiv R₂ R₁ := fun ⟨e, hd, hi⟩ ↦
  ⟨e.symm, by rw [Iso.symm_hom, e.inv_comp_eq, hd], by rw [Iso.symm_hom, e.inv_comp_eq, hi]⟩

/-- Transitivity of `Roof.Equiv`. -/
theorem Roof.Equiv.trans {E : TauCeti.ExactStructure C} {X Z : QuillenQ E}
    {R₁ R₂ R₃ : Roof E X Z} : Roof.Equiv R₁ R₂ → Roof.Equiv R₂ R₃ → Roof.Equiv R₁ R₃ :=
  fun ⟨e₁, hd₁, hi₁⟩ ⟨e₂, hd₂, hi₂⟩ ↦
    ⟨e₁ ≪≫ e₂, by rw [Iso.trans_hom, Category.assoc, hd₂, hd₁],
      by rw [Iso.trans_hom, Category.assoc, hi₂, hi₁]⟩

/-- The setoid of $Q$-roofs between `X` and `Z`. -/
def Roof.setoid (E : TauCeti.ExactStructure C) (X Z : QuillenQ E) : Setoid (Roof E X Z) where
  r := Roof.Equiv
  iseqv := ⟨Roof.Equiv.refl, Roof.Equiv.symm, Roof.Equiv.trans⟩

/-- Identity roof `X ←𝟙— X —𝟙→ X` on `X`. -/
def Roof.id (E : TauCeti.ExactStructure C) (X : QuillenQ E) : Roof E X X :=
  ⟨X.obj, 𝟙 X.obj, 𝟙 X.obj, E.isDeflation_id X.obj, E.isInflation_id X.obj⟩

/-- Composition of two roofs given any chosen pullback square `IsPullback q₁ q₂ R₁.infl R₂.defl`. -/
def Roof.compOfPullback {E : TauCeti.ExactStructure C} {X₀ X₁ X₂ : QuillenQ E}
    (R₁ : Roof E X₀ X₁) (R₂ : Roof E X₁ X₂) {P : C} {q₁ : P ⟶ R₁.apex} {q₂ : P ⟶ R₂.apex}
    (sq : IsPullback q₁ q₂ R₁.infl R₂.defl) : Roof E X₀ X₂ where
  apex := P
  defl := q₁ ≫ R₁.defl
  infl := q₂ ≫ R₂.infl
  isDeflation_defl :=
    E.isDeflation_comp _ _ (E.deflations.of_isPullback sq.flip R₂.isDeflation_defl)
      R₁.isDeflation_defl
  isInflation_infl :=
    E.isInflation_comp _ _
      (isInflation_snd_of_isPullback_of_isDeflation E R₁.isInflation_infl R₂.isDeflation_defl sq)
      R₂.isInflation_infl

/-- Canonical composition of two roofs using `Limits.pullback R₁.infl R₂.defl`. -/
def Roof.comp {E : TauCeti.ExactStructure C} {X₀ X₁ X₂ : QuillenQ E}
    (R₁ : Roof E X₀ X₁) (R₂ : Roof E X₁ X₂) : Roof E X₀ X₂ :=
  have : HasPullback R₁.infl R₂.defl :=
    hasPullback_of_isDeflation_right E R₁.infl R₂.isDeflation_defl
  Roof.compOfPullback R₁ R₂ (IsPullback.of_hasPullback R₁.infl R₂.defl)

private def isPullbackUniqueIso {D : Type*} [Category D] {P₁ P₂ A B Z : D}
    {p₁ : P₁ ⟶ A} {q₁ : P₁ ⟶ B} {p₂ : P₂ ⟶ A} {q₂ : P₂ ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (sq₁ : IsPullback p₁ q₁ f g) (sq₂ : IsPullback p₂ q₂ f g) : P₁ ≅ P₂ where
  hom := sq₂.lift p₁ q₁ sq₁.w
  inv := sq₁.lift p₂ q₂ sq₂.w
  hom_inv_id :=
    sq₁.hom_ext (by rw [Category.assoc, sq₁.lift_fst, sq₂.lift_fst, Category.id_comp])
      (by rw [Category.assoc, sq₁.lift_snd, sq₂.lift_snd, Category.id_comp])
  inv_hom_id :=
    sq₂.hom_ext (by rw [Category.assoc, sq₂.lift_fst, sq₁.lift_fst, Category.id_comp])
      (by rw [Category.assoc, sq₂.lift_snd, sq₁.lift_snd, Category.id_comp])

/-- Any pullback square computes the same roof equivalence class as `Roof.comp`. -/
theorem Roof.equiv_compOfPullback {E : TauCeti.ExactStructure C} {X₀ X₁ X₂ : QuillenQ E}
    (R₁ : Roof E X₀ X₁) (R₂ : Roof E X₁ X₂) {P : C} {q₁ : P ⟶ R₁.apex} {q₂ : P ⟶ R₂.apex}
    (sq : IsPullback q₁ q₂ R₁.infl R₂.defl) :
    Roof.Equiv (Roof.compOfPullback R₁ R₂ sq) (Roof.comp R₁ R₂) := by
  have : HasPullback R₁.infl R₂.defl :=
    hasPullback_of_isDeflation_right E R₁.infl R₂.isDeflation_defl
  have sq₀ := IsPullback.of_hasPullback R₁.infl R₂.defl
  exact ⟨isPullbackUniqueIso sq sq₀,
    by dsimp [Roof.comp, Roof.compOfPullback, isPullbackUniqueIso]
       rw [← Category.assoc, sq₀.lift_fst],
    by dsimp [Roof.comp, Roof.compOfPullback, isPullbackUniqueIso]
       rw [← Category.assoc, sq₀.lift_snd]⟩

/-- Roof composition respects roof equivalence on both arguments. -/
theorem Roof.comp_congr {E : TauCeti.ExactStructure C} {X₀ X₁ X₂ : QuillenQ E}
    {R₁ R₁' : Roof E X₀ X₁} {R₂ R₂' : Roof E X₁ X₂}
    (h₁ : Roof.Equiv R₁ R₁') (h₂ : Roof.Equiv R₂ R₂') :
    Roof.Equiv (Roof.comp R₁ R₂) (Roof.comp R₁' R₂') := by
  obtain ⟨e₁, hd₁, hi₁⟩ := h₁; obtain ⟨e₂, hd₂, hi₂⟩ := h₂
  have : HasPullback R₁.infl R₂.defl :=
    hasPullback_of_isDeflation_right E R₁.infl R₂.isDeflation_defl
  have : HasPullback R₁'.infl R₂'.defl :=
    hasPullback_of_isDeflation_right E R₁'.infl R₂'.isDeflation_defl
  have sq := IsPullback.of_hasPullback R₁.infl R₂.defl
  have sq' := IsPullback.of_hasPullback R₁'.infl R₂'.defl
  let φ : pullback R₁.infl R₂.defl ⟶ pullback R₁'.infl R₂'.defl :=
    sq'.lift (pullback.fst _ _ ≫ e₁.hom) (pullback.snd _ _ ≫ e₂.hom)
      (by rw [Category.assoc, hi₁, Category.assoc, hd₂, sq.w])
  let ψ : pullback R₁'.infl R₂'.defl ⟶ pullback R₁.infl R₂.defl :=
    sq.lift (pullback.fst _ _ ≫ e₁.inv) (pullback.snd _ _ ≫ e₂.inv)
      (by rw [Category.assoc, e₁.inv_comp_eq.mpr hi₁.symm, Category.assoc,
            e₂.inv_comp_eq.mpr hd₂.symm, sq'.w])
  have hφψ : φ ≫ ψ = 𝟙 _ :=
    sq.hom_ext (by rw [Category.assoc, sq.lift_fst, ← Category.assoc, sq'.lift_fst,
      Category.assoc, e₁.hom_inv_id, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, sq.lift_snd, ← Category.assoc, sq'.lift_snd,
        Category.assoc, e₂.hom_inv_id, Category.comp_id, Category.id_comp])
  have hψφ : ψ ≫ φ = 𝟙 _ :=
    sq'.hom_ext (by rw [Category.assoc, sq'.lift_fst, ← Category.assoc, sq.lift_fst,
      Category.assoc, e₁.inv_hom_id, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, sq'.lift_snd, ← Category.assoc, sq.lift_snd,
        Category.assoc, e₂.inv_hom_id, Category.comp_id, Category.id_comp])
  exact ⟨⟨φ, ψ, hφψ, hψφ⟩,
    by dsimp [Roof.comp, Roof.compOfPullback, φ]
       rw [← Category.assoc, sq'.lift_fst, Category.assoc, hd₁],
    by dsimp [Roof.comp, Roof.compOfPullback, φ]
       rw [← Category.assoc, sq'.lift_snd, Category.assoc, hi₂]⟩

/-- Left identity law for `Roof.comp` up to `Roof.Equiv`. -/
theorem Roof.id_comp_equiv {E : TauCeti.ExactStructure C} {X Z : QuillenQ E} (R : Roof E X Z) :
    Roof.Equiv (Roof.comp (Roof.id E X) R) R := by
  have sq : IsPullback R.defl (𝟙 R.apex) (𝟙 X.obj) R.defl := IsPullback.of_vert_isIso ⟨by simp⟩
  exact (Roof.equiv_compOfPullback (Roof.id E X) R sq).symm.trans
    ⟨Iso.refl R.apex, by simp [Roof.compOfPullback, Roof.id], by simp [Roof.compOfPullback]⟩

/-- Right identity law for `Roof.comp` up to `Roof.Equiv`. -/
theorem Roof.comp_id_equiv {E : TauCeti.ExactStructure C} {X Z : QuillenQ E} (R : Roof E X Z) :
    Roof.Equiv (Roof.comp R (Roof.id E Z)) R := by
  have sq : IsPullback (𝟙 R.apex) R.infl R.infl (𝟙 Z.obj) := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact (Roof.equiv_compOfPullback R (Roof.id E Z) sq).symm.trans
    ⟨Iso.refl R.apex, by simp [Roof.compOfPullback], by simp [Roof.compOfPullback, Roof.id]⟩

/-- Associativity of `Roof.comp` up to `Roof.Equiv` via pasting of pullback squares. -/
theorem Roof.comp_assoc_equiv {E : TauCeti.ExactStructure C} {X₀ X₁ X₂ X₃ : QuillenQ E}
    (R₁ : Roof E X₀ X₁) (R₂ : Roof E X₁ X₂) (R₃ : Roof E X₂ X₃) :
    Roof.Equiv (Roof.comp (Roof.comp R₁ R₂) R₃) (Roof.comp R₁ (Roof.comp R₂ R₃)) := by
  have : HasPullback R₁.infl R₂.defl :=
    hasPullback_of_isDeflation_right E R₁.infl R₂.isDeflation_defl
  have : HasPullback R₂.infl R₃.defl :=
    hasPullback_of_isDeflation_right E R₂.infl R₃.isDeflation_defl
  have sq₁₂ := IsPullback.of_hasPullback R₁.infl R₂.defl
  have sq₂₃ := IsPullback.of_hasPullback R₂.infl R₃.defl
  let fMid := pullback.snd R₁.infl R₂.defl
  let gMid := pullback.fst R₂.infl R₃.defl
  have : HasPullback fMid gMid :=
    hasPullback_of_isDeflation_right E fMid
      (E.deflations.of_isPullback sq₂₃.flip R₃.isDeflation_defl)
  have sqMid := IsPullback.of_hasPullback fMid gMid
  have sqL : IsPullback (pullback.fst fMid gMid)
      (pullback.snd fMid gMid ≫ pullback.snd R₂.infl R₃.defl)
      (Roof.comp R₁ R₂).infl R₃.defl := by
    dsimp [Roof.comp, Roof.compOfPullback, fMid]; exact sqMid.paste_vert sq₂₃
  have sqR : IsPullback (pullback.fst fMid gMid ≫ pullback.fst R₁.infl R₂.defl)
      (pullback.snd fMid gMid) R₁.infl (Roof.comp R₂ R₃).defl := by
    dsimp [Roof.comp, Roof.compOfPullback, gMid]; exact sqMid.paste_horiz sq₁₂
  refine (Roof.equiv_compOfPullback (Roof.comp R₁ R₂) R₃ sqL).symm.trans ?_
  refine Roof.Equiv.trans ?_ (Roof.equiv_compOfPullback R₁ (Roof.comp R₂ R₃) sqR)
  exact ⟨Iso.refl _, by simp [Roof.compOfPullback, Roof.comp],
    by simp [Roof.compOfPullback, Roof.comp]⟩

/-- Morphism set in Quillen's $Q$-category: equivalence classes of $Q$-roofs. -/
def Hom (E : TauCeti.ExactStructure C) (X Z : QuillenQ E) : Type (max u v) :=
  _root_.Quotient (Roof.setoid E X Z)

/-- Category instance on Quillen's $Q$-category $Q\mathcal{E}$. -/
instance instCategory (E : TauCeti.ExactStructure C) : Category.{max u v} (QuillenQ E) where
  Hom := Hom E
  id X := _root_.Quotient.mk (Roof.setoid E X X) (Roof.id E X)
  comp {X Y Z} := _root_.Quotient.map₂ (sa := Roof.setoid E X Y) (sb := Roof.setoid E Y Z)
    (sc := Roof.setoid E X Z) Roof.comp (fun _ _ h₁ _ _ h₂ ↦ Roof.comp_congr h₁ h₂)
  id_comp f := _root_.Quotient.inductionOn f fun R ↦ _root_.Quotient.sound (Roof.id_comp_equiv R)
  comp_id f := _root_.Quotient.inductionOn f fun R ↦ _root_.Quotient.sound (Roof.comp_id_equiv R)
  assoc f g h := _root_.Quotient.inductionOn₃ f g h fun R₁ R₂ R₃ ↦
    _root_.Quotient.sound (Roof.comp_assoc_equiv R₁ R₂ R₃)

/-- Quotient constructor `[R] : X ⟶ Z` in `QuillenQ E` from a $Q$-roof `R`. -/
def mkHom {E : TauCeti.ExactStructure C} {X Z : QuillenQ E} (R : Roof E X Z) : X ⟶ Z :=
  _root_.Quotient.mk (Roof.setoid E X Z) R

/-- Associativity of morphism composition in `QuillenQ E`. -/
theorem comp_assoc {E : TauCeti.ExactStructure C} {W X Y Z : QuillenQ E}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) : (f ≫ g) ≫ h = f ≫ (g ≫ h) :=
  Category.assoc f g h

/-- Computing the composite `[R₁] ≫ [R₂]` via any chosen pullback square `sq`. -/
theorem mkHom_comp_of_isPullback {E : TauCeti.ExactStructure C} {X₀ X₁ X₂ : QuillenQ E}
    (R₁ : Roof E X₀ X₁) (R₂ : Roof E X₁ X₂) {P : C} {q₁ : P ⟶ R₁.apex} {q₂ : P ⟶ R₂.apex}
    (sq : IsPullback q₁ q₂ R₁.infl R₂.defl) :
    mkHom R₁ ≫ mkHom R₂ = mkHom (Roof.compOfPullback R₁ R₂ sq) :=
  _root_.Quotient.sound (Roof.equiv_compOfPullback R₁ R₂ sq).symm

/-! ### 2. Exact Functoriality, Subobject Factorization, Admissible Layers, and Duality -/

/-- Covariant embedding `i_! = [𝟙 X, i] : X ⟶ Z` of an admissible inflation `i : X ↣ Z`. -/
def inflHom {E : TauCeti.ExactStructure C} {X Z : C} (i : X ⟶ Z) (hi : E.IsInflation i) :
    of E X ⟶ of E Z := mkHom ⟨X, 𝟙 X, i, E.isDeflation_id X, hi⟩

/-- Contravariant embedding `p^! = [p, 𝟙 Z] : X ⟶ Z` of an admissible deflation `p : Z ↠ X`. -/
def deflHom {E : TauCeti.ExactStructure C} {Z X : C} (p : Z ⟶ X) (hp : E.IsDeflation p) :
    of E X ⟶ of E Z := mkHom ⟨Z, p, 𝟙 Z, hp, E.isInflation_id Z⟩

@[simp]
theorem inflHom_id (E : TauCeti.ExactStructure C) (X : C) :
    inflHom (𝟙 X) (E.isInflation_id X) = 𝟙 (of E X) := rfl

@[simp]
theorem deflHom_id (E : TauCeti.ExactStructure C) (X : C) :
    deflHom (𝟙 X) (E.isDeflation_id X) = 𝟙 (of E X) := rfl

/-- Covariant functoriality `(i ≫ j)_! = i_! ≫ j_!` of `inflHom`. -/
theorem inflHom_comp {E : TauCeti.ExactStructure C} {X Y Z : C}
    (i : X ⟶ Y) (j : Y ⟶ Z) (hi : E.IsInflation i) (hj : E.IsInflation j) :
    inflHom (i ≫ j) (E.isInflation_comp i j hi hj) = inflHom i hi ≫ inflHom j hj := by
  have sq : IsPullback (𝟙 X) i i (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  rw [inflHom, inflHom, inflHom, mkHom_comp_of_isPullback _ _ sq]
  exact _root_.Quotient.sound ⟨Iso.refl X, by simp [Roof.compOfPullback],
    by simp [Roof.compOfPullback]⟩

/-- Contravariant functoriality `(q ≫ p)^! = p^! ≫ q^!` of `deflHom`. -/
theorem deflHom_comp {E : TauCeti.ExactStructure C} {Z Y X : C}
    (q : Z ⟶ Y) (p : Y ⟶ X) (hq : E.IsDeflation q) (hp : E.IsDeflation p) :
    deflHom (q ≫ p) (E.isDeflation_comp q p hq hp) = deflHom p hp ≫ deflHom q hq := by
  have sq : IsPullback q (𝟙 Z) (𝟙 Y) q := IsPullback.of_vert_isIso ⟨by simp⟩
  rw [deflHom, deflHom, deflHom, mkHom_comp_of_isPullback _ _ sq]
  exact _root_.Quotient.sound ⟨Iso.refl Z, by simp [Roof.compOfPullback],
    by simp [Roof.compOfPullback]⟩

/-- Canonical factorization `[p, i] = p^! ≫ i_!` of every morphism in `QuillenQ E`. -/
theorem hom_factorization {E : TauCeti.ExactStructure C} {X Z : QuillenQ E} (R : Roof E X Z) :
    (mkHom R : X ⟶ Z) =
      deflHom R.defl R.isDeflation_defl ≫ inflHom R.infl R.isInflation_infl := by
  have sq : IsPullback (𝟙 R.apex) (𝟙 R.apex) (𝟙 R.apex) (𝟙 R.apex) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  rw [deflHom, inflHom, mkHom_comp_of_isPullback _ _ sq]
  exact _root_.Quotient.sound ⟨Iso.refl R.apex, by simp [Roof.compOfPullback],
    by simp [Roof.compOfPullback]⟩

/-- An **admissible layer** of `Z` modeling `Y` in `E` consists of nested admissible subobjects
`Z₀ ↣ Z₁ ↣ Z` together with a conflation `Z₀ ↣ Z₁ ↠ Y`. -/
structure AdmissibleLayer (E : TauCeti.ExactStructure C) (Y Z : C) : Type (max u v) where
  /-- Inner subobject `Z₀`. -/
  sub₀ : C
  /-- Outer subobject `Z₁`. -/
  sub₁ : C
  /-- Admissible inflation `Z₀ ↣ Z₁`. -/
  incl₀ : sub₀ ⟶ sub₁
  /-- Admissible inflation `Z₁ ↣ Z`. -/
  incl₁ : sub₁ ⟶ Z
  /-- Quotient deflation `Z₁ ↠ Y`. -/
  quot : sub₁ ⟶ Y
  /-- Zero composition `incl₀ ≫ quot = 0`. -/
  zero : incl₀ ≫ quot = 0
  /-- Witness that `Z₀ ↣ Z₁ ↠ Y` is a conflation in `E`. -/
  conflation : E.Conflation (ShortComplex.mk incl₀ quot zero)
  /-- Witness that `Z₁ ↣ Z` is an admissible inflation in `E`. -/
  isInflation_incl₁ : E.IsInflation incl₁

/-- Equivalence of admissible layers via compatible isomorphisms on `Z₀` and `Z₁`. -/
def AdmissibleLayer.Equiv {E : TauCeti.ExactStructure C} {Y Z : C}
    (L₁ L₂ : AdmissibleLayer E Y Z) : Prop :=
  ∃ (e₀ : L₁.sub₀ ≅ L₂.sub₀) (e₁ : L₁.sub₁ ≅ L₂.sub₁),
    e₀.hom ≫ L₂.incl₀ = L₁.incl₀ ≫ e₁.hom ∧
    e₁.hom ≫ L₂.incl₁ = L₁.incl₁ ∧ e₁.hom ≫ L₂.quot = L₁.quot

/-- Setoid of admissible layers from `Y` to `Z`. -/
def AdmissibleLayer.setoid (E : TauCeti.ExactStructure C) (Y Z : C) :
    Setoid (AdmissibleLayer E Y Z) where
  r := AdmissibleLayer.Equiv
  iseqv :=
    { refl L := ⟨Iso.refl _, Iso.refl _, by simp, by simp, by simp⟩
      symm := fun ⟨e₀, e₁, hc, hi, hq⟩ ↦
        ⟨e₀.symm, e₁.symm,
          by rw [Iso.symm_hom, Iso.symm_hom, e₀.inv_comp_eq, ← Category.assoc, hc,
               Category.assoc, e₁.hom_inv_id, Category.comp_id],
          by rw [Iso.symm_hom, e₁.inv_comp_eq, hi], by rw [Iso.symm_hom, e₁.inv_comp_eq, hq]⟩
      trans := fun ⟨e₀, e₁, hc, hi, hq⟩ ⟨f₀, f₁, hc', hi', hq'⟩ ↦
        ⟨e₀ ≪≫ f₀, e₁ ≪≫ f₁,
          by rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, hc', ← Category.assoc, hc,
               Category.assoc],
          by rw [Iso.trans_hom, Category.assoc, hi', hi],
          by rw [Iso.trans_hom, Category.assoc, hq', hq]⟩ }

/-- Canonical bijection between morphisms `Y ⟶ Z` in `QuillenQ E` and equivalence classes of
admissible layers `Z₀ ↣ Z₁ ↣ Z` with `Z₁ / Z₀ ≅ Y` (Quillen, *LNM* 341, 1973, §2). -/
def homEquivAdmissibleLayer (E : TauCeti.ExactStructure C) (Y Z : C) :
    (of E Y ⟶ of E Z) ≃ _root_.Quotient (AdmissibleLayer.setoid E Y Z) where
  toFun := _root_.Quotient.lift (s := Roof.setoid E (of E Y) (of E Z))
    (fun R ↦
      let h := (E.isDeflation_iff R.defl).mp R.isDeflation_defl
      _root_.Quotient.mk (AdmissibleLayer.setoid E Y Z)
        ⟨h.choose, R.apex, h.choose_spec.choose, R.infl, R.defl,
          h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec,
          R.isInflation_infl⟩)
    (fun R₁ R₂ ⟨e, hd, hi⟩ ↦ _root_.Quotient.sound (s := AdmissibleLayer.setoid E Y Z) <| by
      set h₁ := (E.isDeflation_iff R₁.defl).mp R₁.isDeflation_defl
      set h₂ := (E.isDeflation_iff R₂.defl).mp R₂.isDeflation_defl
      have hk₁ := E.isKernelCokernelPair _ h₁.choose_spec.choose_spec.choose_spec
      have hk₂ := E.isKernelCokernelPair _ h₂.choose_spec.choose_spec.choose_spec
      let u : h₁.choose ⟶ h₂.choose := hk₂.lift (h₁.choose_spec.choose ≫ e.hom)
        (by dsimp; rw [Category.assoc, hd, h₁.choose_spec.choose_spec.choose])
      let v : h₂.choose ⟶ h₁.choose := hk₁.lift (h₂.choose_spec.choose ≫ e.inv)
        (by dsimp
            rw [Category.assoc, e.inv_comp_eq.mpr hd.symm, h₂.choose_spec.choose_spec.choose])
      have : Mono h₁.choose_spec.choose :=
        (E.isInflation_f h₁.choose_spec.choose_spec.choose_spec).mono
      have : Mono h₂.choose_spec.choose :=
        (E.isInflation_f h₂.choose_spec.choose_spec.choose_spec).mono
      refine ⟨⟨u, v, ?_, ?_⟩, e, hk₂.lift_f _ _, hi, hd⟩
      · rw [← cancel_mono h₁.choose_spec.choose, Category.assoc,
          show v ≫ h₁.choose_spec.choose = h₂.choose_spec.choose ≫ e.inv from hk₁.lift_f _ _,
          ← Category.assoc,
          show u ≫ h₂.choose_spec.choose = h₁.choose_spec.choose ≫ e.hom from hk₂.lift_f _ _,
          Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
      · rw [← cancel_mono h₂.choose_spec.choose, Category.assoc,
          show u ≫ h₂.choose_spec.choose = h₁.choose_spec.choose ≫ e.hom from hk₂.lift_f _ _,
          ← Category.assoc,
          show v ≫ h₁.choose_spec.choose = h₂.choose_spec.choose ≫ e.inv from hk₁.lift_f _ _,
          Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp])
  invFun := _root_.Quotient.lift (s := AdmissibleLayer.setoid E Y Z)
    (fun L ↦ (mkHom ⟨L.sub₁, L.quot, L.incl₁, E.isDeflation_g L.conflation,
      L.isInflation_incl₁⟩ : of E Y ⟶ of E Z))
    (fun _ _ ⟨_, e₁, _, hi, hq⟩ ↦
      _root_.Quotient.sound (s := Roof.setoid E (of E Y) (of E Z)) ⟨e₁, hq, hi⟩)
  left_inv f := _root_.Quotient.inductionOn f fun R ↦
    _root_.Quotient.sound (s := Roof.setoid E (of E Y) (of E Z)) (Roof.Equiv.refl R)
  right_inv q := _root_.Quotient.inductionOn q fun L ↦
    _root_.Quotient.sound (s := AdmissibleLayer.setoid E Y Z) <| by
      set h := (E.isDeflation_iff L.quot).mp (E.isDeflation_g L.conflation)
      have hk₁ := E.isKernelCokernelPair _ h.choose_spec.choose_spec.choose_spec
      have hk₂ := E.isKernelCokernelPair _ L.conflation
      let u : h.choose ⟶ L.sub₀ := hk₂.lift h.choose_spec.choose h.choose_spec.choose_spec.choose
      let v : L.sub₀ ⟶ h.choose := hk₁.lift L.incl₀ L.zero
      have : Mono h.choose_spec.choose :=
        (E.isInflation_f h.choose_spec.choose_spec.choose_spec).mono
      have : Mono L.incl₀ := (E.isInflation_f L.conflation).mono
      refine ⟨⟨u, v, ?_, ?_⟩, Iso.refl L.sub₁,
        by dsimp; rw [Category.comp_id]; exact hk₂.lift_f _ _,
        Category.id_comp _, Category.id_comp _⟩
      · rw [← cancel_mono h.choose_spec.choose, Category.assoc,
          show v ≫ h.choose_spec.choose = L.incl₀ from hk₁.lift_f _ _,
          show u ≫ L.incl₀ = h.choose_spec.choose from hk₂.lift_f _ _, Category.id_comp]
      · rw [← cancel_mono L.incl₀, Category.assoc,
          show u ≫ L.incl₀ = h.choose_spec.choose from hk₂.lift_f _ _,
          show v ≫ h.choose_spec.choose = L.incl₀ from hk₁.lift_f _ _, Category.id_comp]

section Functoriality

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

/-- Action of a conflation-exact additive functor `F : C ⥤ D` on $Q$-roofs. -/
def Roof.map {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    (F : C ⥤ D) [F.Additive] (hF : E.IsConflationExact E' F)
    {X Z : QuillenQ E} (R : Roof E X Z) : Roof E' (of E' (F.obj X.obj)) (of E' (F.obj Z.obj)) :=
  ⟨F.obj R.apex, F.map R.defl, F.map R.infl,
    hF.map_isDeflation R.isDeflation_defl, hF.map_isInflation R.isInflation_infl⟩

/-- Induced functor `QF : QuillenQ E ⥤ QuillenQ E'` of a conflation-exact additive functor `F`. -/
def map {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    (F : C ⥤ D) [F.Additive] (hF : E.IsConflationExact E' F) : QuillenQ E ⥤ QuillenQ E' where
  obj X := of E' (F.obj X.obj)
  map {X Z} := _root_.Quotient.map (sa := Roof.setoid E X Z)
    (sb := Roof.setoid E' (of E' (F.obj X.obj)) (of E' (F.obj Z.obj)))
    (Roof.map F hF) fun _ _ ⟨e, hd, hi⟩ ↦
      ⟨F.mapIso e, by dsimp [Roof.map]; rw [← F.map_comp, hd],
        by dsimp [Roof.map]; rw [← F.map_comp, hi]⟩
  map_id _ := _root_.Quotient.sound ⟨Iso.refl _, by simp [Roof.map, Roof.id],
    by simp [Roof.map, Roof.id]⟩
  map_comp f g := _root_.Quotient.inductionOn₂ f g fun R₁ R₂ ↦ by
    have : HasPullback R₁.infl R₂.defl :=
      hasPullback_of_isDeflation_right E R₁.infl R₂.isDeflation_defl
    have sq := IsPullback.of_hasPullback R₁.infl R₂.defl
    have sqF := (hF.map_isPullback R₂.isDeflation_defl sq.flip).flip
    change (mkHom (Roof.map F hF (Roof.comp R₁ R₂)) : of E' _ ⟶ of E' _) =
      (mkHom (Roof.map F hF R₁) : of E' _ ⟶ of E' _) ≫ mkHom (Roof.map F hF R₂)
    rw [mkHom_comp_of_isPullback _ _ sqF]
    exact _root_.Quotient.sound ⟨Iso.refl _, by simp [Roof.map, Roof.comp, Roof.compOfPullback],
      by simp [Roof.map, Roof.comp, Roof.compOfPullback]⟩

private lemma inflHom_congr_hom {E : TauCeti.ExactStructure C} {X Z : C} {i j : X ⟶ Z}
    (h : i = j) (hi : E.IsInflation i) (hj : E.IsInflation j) :
    inflHom i hi = inflHom j hj := by
  subst h; rfl

/-- Natural isomorphism `QF ≅ QG` induced by a natural isomorphism `α : F ≅ G` of exact functors. -/
def mapNatIso {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (α : F ≅ G) :
    map F hF ≅ map G hG :=
  NatIso.ofComponents
    (fun (X : QuillenQ E) ↦
      { hom := (inflHom (α.hom.app X.obj) (E'.inflations.of_isIso (α.hom.app X.obj)) :
          (map F hF).obj X ⟶ (map G hG).obj X)
        inv := (inflHom (α.inv.app X.obj) (E'.inflations.of_isIso (α.inv.app X.obj)) :
          (map G hG).obj X ⟶ (map F hF).obj X)
        hom_inv_id := by
          change inflHom (α.hom.app X.obj) _ ≫ inflHom (α.inv.app X.obj) _ = 𝟙 (of E' (F.obj X.obj))
          rw [← inflHom_comp, inflHom_congr_hom (α.hom_inv_id_app X.obj) _ (E'.isInflation_id _),
            inflHom_id]
        inv_hom_id := by
          change inflHom (α.inv.app X.obj) _ ≫ inflHom (α.hom.app X.obj) _ = 𝟙 (of E' (G.obj X.obj))
          rw [← inflHom_comp, inflHom_congr_hom (α.inv_hom_id_app X.obj) _ (E'.isInflation_id _),
            inflHom_id] })
    (fun {X Z} f ↦ _root_.Quotient.inductionOn f fun R ↦ by
      have sqL : IsPullback (𝟙 (F.obj R.apex)) (F.map R.infl) (F.map R.infl) (𝟙 (F.obj Z.obj)) :=
        IsPullback.of_horiz_isIso ⟨by simp⟩
      have sqR : IsPullback (F.map R.defl) (α.hom.app R.apex) (α.hom.app X.obj) (G.map R.defl) :=
        IsPullback.of_vert_isIso ⟨α.hom.naturality R.defl⟩
      change mkHom (Roof.map F hF R) ≫ inflHom (α.hom.app Z.obj) _ =
        inflHom (α.hom.app X.obj) _ ≫ mkHom (Roof.map G hG R)
      rw [inflHom, inflHom, mkHom_comp_of_isPullback _ _ sqL, mkHom_comp_of_isPullback _ _ sqR]
      exact _root_.Quotient.sound ⟨Iso.refl _, by simp [Roof.compOfPullback, Roof.map],
        by simp [Roof.compOfPullback, Roof.map, α.hom.naturality R.infl]⟩)

end Functoriality

section OppositeDuality

/-- Bicartesian dualization of a roof `R` in `E.op` to a covariant roof in `E` via any pullback
square `IsPullback p i R.defl.unop R.infl.unop` in `C`. -/
def Roof.fromOpOfPullback {E : TauCeti.ExactStructure C} {X Z : QuillenQ E.op}
    (R : Roof E.op X Z) {Y : C} {p : Y ⟶ X.obj.unop} {i : Y ⟶ Z.obj.unop}
    (sq : IsPullback p i R.defl.unop R.infl.unop) :
    Roof E (of E X.obj.unop) (of E Z.obj.unop) where
  apex := Y
  defl := p
  infl := i
  isDeflation_defl :=
    E.deflations.of_isPullback sq.flip ((E.op_isInflation_iff R.infl).mp R.isInflation_infl)
  isInflation_infl :=
    isInflation_snd_of_isPullback_of_isDeflation E
      ((E.op_isDeflation_iff R.defl).mp R.isDeflation_defl)
      ((E.op_isInflation_iff R.infl).mp R.isInflation_infl) sq

/-- Canonical dualization of a roof `R` in `E.op` to `E`. -/
def Roof.fromOp {E : TauCeti.ExactStructure C} {X Z : QuillenQ E.op}
    (R : Roof E.op X Z) : Roof E (of E X.obj.unop) (of E Z.obj.unop) :=
  have : HasPullback R.defl.unop R.infl.unop :=
    hasPullback_of_isDeflation_right E R.defl.unop
      ((E.op_isInflation_iff R.infl).mp R.isInflation_infl)
  Roof.fromOpOfPullback R (IsPullback.of_hasPullback R.defl.unop R.infl.unop)

/-- Bicartesian dualization of a roof `R` in `E` to a covariant roof in `E.op` via any pullback
square `IsPullback p i R.defl.op R.infl.op` in `Cᵒᵖ`. -/
def Roof.toOpOfPullback {E : TauCeti.ExactStructure C} {X Z : QuillenQ E}
    (R : Roof E X Z) {Y : Cᵒᵖ} {p : Y ⟶ op X.obj} {i : Y ⟶ op Z.obj}
    (sq : IsPullback p i R.defl.op R.infl.op) :
    Roof E.op (of E.op (op X.obj)) (of E.op (op Z.obj)) where
  apex := Y
  defl := p
  infl := i
  isDeflation_defl :=
    E.op.deflations.of_isPullback sq.flip ((E.op_isDeflation_iff R.infl.op).mpr R.isInflation_infl)
  isInflation_infl :=
    isInflation_snd_of_isPullback_of_isDeflation E.op
      ((E.op_isInflation_iff R.defl.op).mpr R.isDeflation_defl)
      ((E.op_isDeflation_iff R.infl.op).mpr R.isInflation_infl) sq

/-- Canonical dualization of a roof `R` in `E` to `E.op`. -/
def Roof.toOp {E : TauCeti.ExactStructure C} {X Z : QuillenQ E}
    (R : Roof E X Z) : Roof E.op (of E.op (op X.obj)) (of E.op (op Z.obj)) :=
  have : HasPullback R.defl.op R.infl.op :=
    hasPullback_of_isDeflation_right E.op R.defl.op
      ((E.op_isDeflation_iff R.infl.op).mpr R.isInflation_infl)
  Roof.toOpOfPullback R (IsPullback.of_hasPullback R.defl.op R.infl.op)

private lemma Roof.equiv_fromOpOfPullback {E : TauCeti.ExactStructure C} {X Z : QuillenQ E.op}
    (R : Roof E.op X Z) {Y : C} {p : Y ⟶ X.obj.unop} {i : Y ⟶ Z.obj.unop}
    (sq : IsPullback p i R.defl.unop R.infl.unop) :
    Roof.Equiv (Roof.fromOpOfPullback R sq) (Roof.fromOp R) := by
  have : HasPullback R.defl.unop R.infl.unop :=
    hasPullback_of_isDeflation_right E R.defl.unop
      ((E.op_isInflation_iff R.infl).mp R.isInflation_infl)
  have sq₀ := IsPullback.of_hasPullback R.defl.unop R.infl.unop
  exact ⟨isPullbackUniqueIso sq sq₀, sq₀.lift_fst _ _ _, sq₀.lift_snd _ _ _⟩

private lemma Roof.equiv_toOpOfPullback {E : TauCeti.ExactStructure C} {X Z : QuillenQ E}
    (R : Roof E X Z) {Y : Cᵒᵖ} {p : Y ⟶ op X.obj} {i : Y ⟶ op Z.obj}
    (sq : IsPullback p i R.defl.op R.infl.op) :
    Roof.Equiv (Roof.toOpOfPullback R sq) (Roof.toOp R) := by
  have : HasPullback R.defl.op R.infl.op :=
    hasPullback_of_isDeflation_right E.op R.defl.op
      ((E.op_isDeflation_iff R.infl.op).mpr R.isInflation_infl)
  have sq₀ := IsPullback.of_hasPullback R.defl.op R.infl.op
  exact ⟨isPullbackUniqueIso sq sq₀, sq₀.lift_fst _ _ _, sq₀.lift_snd _ _ _⟩

private lemma isPullback_of_comp_iso {D : Type*} [Category D] {P A B Z₁ Z₂ : D}
    {p : P ⟶ A} {i : P ⟶ B} {f₁ : A ⟶ Z₁} {g₁ : B ⟶ Z₁} {f₂ : A ⟶ Z₂} {g₂ : B ⟶ Z₂}
    (e : Z₂ ≅ Z₁) (hf : f₂ ≫ e.hom = f₁) (hg : g₂ ≫ e.hom = g₁) (sq : IsPullback p i f₁ g₁) :
    IsPullback p i f₂ g₂ :=
  IsPullback.of_isLimit <| PullbackCone.IsLimit.mk
    (by rw [← cancel_mono e.hom, Category.assoc, hf, Category.assoc, hg, sq.w])
    (fun s ↦ sq.lift s.fst s.snd
      (by rw [← hf, ← hg, ← Category.assoc, s.condition, Category.assoc]))
    (fun _ ↦ sq.lift_fst _ _ _)
    (fun _ ↦ sq.lift_snd _ _ _)
    (fun _ _ hm₁ hm₂ ↦ sq.hom_ext (hm₁.trans (sq.lift_fst _ _ _).symm)
      (hm₂.trans (sq.lift_snd _ _ _).symm))

/-- Covariant functor `QuillenQ E.op ⥤ QuillenQ E` (Quillen, *LNM* 341, 1973, §2, (4)). -/
def opToQuillenQ (E : TauCeti.ExactStructure C) : QuillenQ E.op ⥤ QuillenQ E where
  obj X := of E X.obj.unop
  map {X Z} := _root_.Quotient.map (sa := Roof.setoid E.op X Z)
    (sb := Roof.setoid E (of E X.obj.unop) (of E Z.obj.unop)) Roof.fromOp
    fun R₁ R₂ ⟨e, hd, hi⟩ ↦ by
      have : HasPullback R₁.defl.unop R₁.infl.unop :=
        hasPullback_of_isDeflation_right E R₁.defl.unop
          ((E.op_isInflation_iff R₁.infl).mp R₁.isInflation_infl)
      have sq₁ := IsPullback.of_hasPullback R₁.defl.unop R₁.infl.unop
      exact Roof.equiv_fromOpOfPullback R₂ (isPullback_of_comp_iso e.unop
        (congrArg Quiver.Hom.unop hd) (congrArg Quiver.Hom.unop hi) sq₁)
  map_id X := by
    have sq : IsPullback (𝟙 X.obj.unop) (𝟙 X.obj.unop) (𝟙 X.obj).unop (𝟙 X.obj).unop :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    exact _root_.Quotient.sound (Roof.equiv_fromOpOfPullback (Roof.id E.op X) sq).symm
  map_comp f g := _root_.Quotient.inductionOn₂ f g fun R₁ R₂ ↦ by
    have : HasPullback R₁.infl R₂.defl :=
      hasPullback_of_isDeflation_right E.op R₁.infl R₂.isDeflation_defl
    have sq₀ := IsPullback.of_hasPullback R₁.infl R₂.defl
    have sq_mid : IsPullback R₂.defl.unop R₁.infl.unop
        (pullback.snd R₁.infl R₂.defl).unop (pullback.fst R₁.infl R₂.defl).unop :=
      E.isPullback_of_isPushout_of_isInflation
        ((E.op_isDeflation_iff R₂.defl).mp R₂.isDeflation_defl) sq₀.unop
    have : HasPullback R₁.defl.unop R₁.infl.unop :=
      hasPullback_of_isDeflation_right E R₁.defl.unop
        ((E.op_isInflation_iff R₁.infl).mp R₁.isInflation_infl)
    have : HasPullback R₂.defl.unop R₂.infl.unop :=
      hasPullback_of_isDeflation_right E R₂.defl.unop
        ((E.op_isInflation_iff R₂.infl).mp R₂.isInflation_infl)
    have sq₁ := IsPullback.of_hasPullback R₁.defl.unop R₁.infl.unop
    have sq₂ := IsPullback.of_hasPullback R₂.defl.unop R₂.infl.unop
    have : HasPullback (Roof.fromOp R₁).infl (Roof.fromOp R₂).defl :=
      hasPullback_of_isDeflation_right E (Roof.fromOp R₁).infl
        (Roof.fromOp R₂).isDeflation_defl
    have sq₁₂ := IsPullback.of_hasPullback (Roof.fromOp R₁).infl (Roof.fromOp R₂).defl
    have sqA := sq₁₂.paste_vert sq₂
    have sqB := sq₁.paste_vert sq_mid.flip
    have sqTot : IsPullback
        (pullback.fst (Roof.fromOp R₁).infl (Roof.fromOp R₂).defl ≫
          pullback.fst R₁.defl.unop R₁.infl.unop)
        (pullback.snd (Roof.fromOp R₁).infl (Roof.fromOp R₂).defl ≫
          pullback.snd R₂.defl.unop R₂.infl.unop)
        (Roof.comp R₁ R₂).defl.unop (Roof.comp R₁ R₂).infl.unop :=
      (sqA.flip.paste_vert sqB.flip).flip
    exact _root_.Quotient.sound (Roof.equiv_fromOpOfPullback (Roof.comp R₁ R₂) sqTot).symm

/-- Inverse covariant functor `QuillenQ E ⥤ QuillenQ E.op`. -/
def quillenQToOp (E : TauCeti.ExactStructure C) : QuillenQ E ⥤ QuillenQ E.op where
  obj X := of E.op (op X.obj)
  map {X Z} := _root_.Quotient.map (sa := Roof.setoid E X Z)
    (sb := Roof.setoid E.op (of E.op (op X.obj)) (of E.op (op Z.obj))) Roof.toOp
    fun R₁ R₂ ⟨e, hd, hi⟩ ↦ by
      have : HasPullback R₁.defl.op R₁.infl.op :=
        hasPullback_of_isDeflation_right E.op R₁.defl.op
          ((E.op_isDeflation_iff R₁.infl.op).mpr R₁.isInflation_infl)
      have sq₁ := IsPullback.of_hasPullback R₁.defl.op R₁.infl.op
      exact Roof.equiv_toOpOfPullback R₂ (isPullback_of_comp_iso e.op
        (congrArg Quiver.Hom.op hd) (congrArg Quiver.Hom.op hi) sq₁)
  map_id X := by
    have sq : IsPullback (𝟙 (op X.obj)) (𝟙 (op X.obj)) (𝟙 X.obj).op (𝟙 X.obj).op :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    exact _root_.Quotient.sound (Roof.equiv_toOpOfPullback (Roof.id E X) sq).symm
  map_comp f g := _root_.Quotient.inductionOn₂ f g fun R₁ R₂ ↦ by
    have : HasPullback R₁.infl R₂.defl :=
      hasPullback_of_isDeflation_right E R₁.infl R₂.isDeflation_defl
    have sq₀ := IsPullback.of_hasPullback R₁.infl R₂.defl
    have sq_mid : IsPullback R₂.defl.op R₁.infl.op
        (pullback.snd R₁.infl R₂.defl).op (pullback.fst R₁.infl R₂.defl).op :=
      (E.isPushout_of_isPullback_of_isDeflation R₂.isDeflation_defl sq₀.flip).op.flip
    have : HasPullback R₁.defl.op R₁.infl.op :=
      hasPullback_of_isDeflation_right E.op R₁.defl.op
        ((E.op_isDeflation_iff R₁.infl.op).mpr R₁.isInflation_infl)
    have : HasPullback R₂.defl.op R₂.infl.op :=
      hasPullback_of_isDeflation_right E.op R₂.defl.op
        ((E.op_isDeflation_iff R₂.infl.op).mpr R₂.isInflation_infl)
    have sq₁ := IsPullback.of_hasPullback R₁.defl.op R₁.infl.op
    have sq₂ := IsPullback.of_hasPullback R₂.defl.op R₂.infl.op
    have : HasPullback (Roof.toOp R₁).infl (Roof.toOp R₂).defl :=
      hasPullback_of_isDeflation_right E.op (Roof.toOp R₁).infl
        (Roof.toOp R₂).isDeflation_defl
    have sq₁₂ := IsPullback.of_hasPullback (Roof.toOp R₁).infl (Roof.toOp R₂).defl
    have sqA := sq₁₂.paste_vert sq₂
    have sqB := sq₁.paste_vert sq_mid.flip
    have sqTot : IsPullback
        (pullback.fst (Roof.toOp R₁).infl (Roof.toOp R₂).defl ≫
          pullback.fst R₁.defl.op R₁.infl.op)
        (pullback.snd (Roof.toOp R₁).infl (Roof.toOp R₂).defl ≫
          pullback.snd R₂.defl.op R₂.infl.op)
        (Roof.comp R₁ R₂).defl.op (Roof.comp R₁ R₂).infl.op :=
      (sqA.flip.paste_vert sqB.flip).flip
    exact _root_.Quotient.sound (Roof.equiv_toOpOfPullback (Roof.comp R₁ R₂) sqTot).symm

/-- Round-trip `[toOp (fromOp R)] = [R]` in `QuillenQ E.op`. -/
private lemma mkHom_toOp_fromOp {E : TauCeti.ExactStructure C} {X Z : QuillenQ E.op}
    (R : Roof E.op X Z) :
    mkHom (Roof.toOp (Roof.fromOp R)) = mkHom R := by
  have : HasPullback R.defl.unop R.infl.unop :=
    hasPullback_of_isDeflation_right E R.defl.unop
      ((E.op_isInflation_iff R.infl).mp R.isInflation_infl)
  have sq := IsPullback.of_hasPullback R.defl.unop R.infl.unop
  have hpush := E.isPushout_of_isPullback_of_isDeflation
    ((E.op_isInflation_iff R.infl).mp R.isInflation_infl) sq.flip
  have sqOp : IsPullback R.defl R.infl (Roof.fromOp R).defl.op (Roof.fromOp R).infl.op :=
    hpush.op
  exact _root_.Quotient.sound ((Roof.equiv_toOpOfPullback (Roof.fromOp R) sqOp).symm.trans
    ⟨Iso.refl _, Category.id_comp _, Category.id_comp _⟩)

/-- Round-trip `[fromOp (toOp R)] = [R]` in `QuillenQ E`. -/
private lemma mkHom_fromOp_toOp {E : TauCeti.ExactStructure C} {X Z : QuillenQ E}
    (R : Roof E X Z) :
    mkHom (Roof.fromOp (Roof.toOp R)) = mkHom R := by
  have : HasPullback R.defl.op R.infl.op :=
    hasPullback_of_isDeflation_right E.op R.defl.op
      ((E.op_isDeflation_iff R.infl.op).mpr R.isInflation_infl)
  have sq := IsPullback.of_hasPullback R.defl.op R.infl.op
  have sqE : IsPullback R.defl R.infl (Roof.toOp R).defl.unop (Roof.toOp R).infl.unop :=
    (E.isPullback_of_isPushout_of_isInflation R.isInflation_infl sq.unop).flip
  exact _root_.Quotient.sound ((Roof.equiv_fromOpOfPullback (Roof.toOp R) sqE).symm.trans
    ⟨Iso.refl _, Category.id_comp _, Category.id_comp _⟩)

/-- Canonical covariant equivalence of categories $Q(\mathcal{E}^{\mathrm{op}}) \simeq
Q\mathcal{E}$ (Quillen, *LNM* 341, 1973, §2, Equation (4)). -/
def opEquiv (E : TauCeti.ExactStructure C) : QuillenQ E.op ≌ QuillenQ E where
  functor := opToQuillenQ E
  inverse := quillenQToOp E
  unitIso := NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun f ↦
    _root_.Quotient.inductionOn f fun R ↦ by
      change mkHom R ≫ eqToHom rfl = eqToHom rfl ≫ mkHom (Roof.toOp (Roof.fromOp R))
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
      exact (mkHom_toOp_fromOp R).symm
  counitIso := NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun f ↦
    _root_.Quotient.inductionOn f fun R ↦ by
      change mkHom (Roof.fromOp (Roof.toOp R)) ≫ eqToHom rfl = eqToHom rfl ≫ mkHom R
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
      exact mkHom_fromOp_toOp R
  functor_unitIso_comp X := by
    change (opToQuillenQ E).map (eqToHom rfl) ≫ eqToHom rfl = 𝟙 ((opToQuillenQ E).obj X)
    rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]

end OppositeDuality

end QuillenQ

end RoofCategory

/-! ### 3. Quillen's Higher Algebraic $K$-Groups and Opposite Duality -/

section HigherKGroupsAndDuality

universe u

variable {C : Type u} [SmallCategory C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Distinguished zero object `0` in `QuillenQ E`. -/
abbrev QuillenQ.zeroObj (E : TauCeti.ExactStructure C) : QuillenQ E := QuillenQ.of E (0 : C)

/-- Distinguished basepoint `0` of the classifying space `|nerve (QuillenQ E)|`. -/
abbrev QuillenQ.zeroBasepoint (E : TauCeti.ExactStructure C) : |nerve (QuillenQ E)| :=
  nerveVertexPt (QuillenQ.zeroObj E)

/-- **Quillen's $n$-th algebraic $K$-group** $K_n(\mathcal{E}) = \pi_{n+1}(|N(Q\mathcal{E})|, 0)$
for $n \ge 0$ (Quillen, *LNM* 341, 1973, §2; Weibel, *The $K$-Book*, 2013, Definition IV.6.1). -/
def quillenKGroup (E : TauCeti.ExactStructure C) (n : ℕ) : Type u :=
  HomotopyGroup (Fin (n + 1)) |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E)

/-- Definitional expansion of `quillenKGroup`. -/
theorem quillenKGroup_def (E : TauCeti.ExactStructure C) (n : ℕ) :
    quillenKGroup E n =
      HomotopyGroup (Fin (n + 1)) |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E) := rfl

/-- Group structure on `quillenKGroup E n`. -/
instance instGroupQuillenKGroup (E : TauCeti.ExactStructure C) (n : ℕ) :
    Group (quillenKGroup E n) :=
  inferInstanceAs
    (Group (HomotopyGroup (Fin (n + 1)) |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E)))

/-- Opposite-category duality isomorphism $K_n(\mathcal{E}^{\mathrm{op}}) \simeq^* K_n(\mathcal{E})$
for all $n \ge 0$ (Quillen, *LNM* 341, 1973, §2, Corollary to (4)). -/
def quillenKGroupOpMulEquiv (E : TauCeti.ExactStructure C) (n : ℕ) :
    quillenKGroup E.op n ≃* quillenKGroup E n := by
  let hIsoSSet : nerve (QuillenQ E.op) ≅ nerve (QuillenQ E) :=
    { hom := nerveMap (QuillenQ.opToQuillenQ E)
      inv := nerveMap (QuillenQ.quillenQToOp E)
      hom_inv_id := by
        have hfg : QuillenQ.opToQuillenQ E ⋙ QuillenQ.quillenQToOp E = 𝟭 (QuillenQ E.op) :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
            _root_.Quotient.inductionOn f fun R ↦ by
              change QuillenQ.mkHom (QuillenQ.Roof.toOp (QuillenQ.Roof.fromOp R)) =
                eqToHom rfl ≫ QuillenQ.mkHom R ≫ eqToHom rfl
              rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
              exact QuillenQ.mkHom_toOp_fromOp R
        ext ⟨k⟩ x
        exact congrArg (fun G : QuillenQ E.op ⥤ QuillenQ E.op ↦ (G.mapComposableArrows k.len).obj x)
          hfg
      inv_hom_id := by
        have hgf : QuillenQ.quillenQToOp E ⋙ QuillenQ.opToQuillenQ E = 𝟭 (QuillenQ E) :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
            _root_.Quotient.inductionOn f fun R ↦ by
              change QuillenQ.mkHom (QuillenQ.Roof.fromOp (QuillenQ.Roof.toOp R)) =
                eqToHom rfl ≫ QuillenQ.mkHom R ≫ eqToHom rfl
              rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
              exact QuillenQ.mkHom_fromOp_toOp R
        ext ⟨k⟩ x
        exact congrArg (fun G : QuillenQ E ⥤ QuillenQ E ↦ (G.mapComposableArrows k.len).obj x)
          hgf }
  let hHomeo : |nerve (QuillenQ E.op)| ≃ₜ |nerve (QuillenQ E)| :=
    TopCat.homeoOfIso (SSet.toTop.mapIso hIsoSSet)
  let zIso : (0 : Cᵒᵖ).unop ≅ (0 : C) := (Limits.isZero_zero Cᵒᵖ).unop.isoZero
  let zQHom : QuillenQ.of E (0 : Cᵒᵖ).unop ⟶ QuillenQ.zeroObj E :=
    QuillenQ.inflHom zIso.hom (E.inflations.of_isIso zIso.hom)
  have hsrc : hHomeo (QuillenQ.zeroBasepoint E.op) =
      nerveVertexPt (QuillenQ.of E (0 : Cᵒᵖ).unop) :=
    toTop_nerveMap_nerveVertexPt (QuillenQ.opToQuillenQ E) (QuillenQ.zeroObj E.op)
  let pZ : Path (hHomeo (QuillenQ.zeroBasepoint E.op)) (QuillenQ.zeroBasepoint E) :=
    (nerveEdgePath zQHom).cast hsrc rfl
  exact (HomotopyGroup.homeomorphMulEquiv (N := Fin (n + 1)) hHomeo
    (QuillenQ.zeroBasepoint E.op)).trans
      (TauCeti.homotopyGroupMulEquivOfPath (N := Fin (n + 1)) pZ)

end HigherKGroupsAndDuality

/-! ### 4. Quillen's Fundamental Group Theorem $K_0(\mathcal{E}) \cong \pi_1(BQ\mathcal{E}, 0)$ -/

section FundamentalGroupTheorem

universe u

variable {C : Type u} [SmallCategory C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Spanning-star deflation `0_X^! = [X ↠ 0, 𝟙 X] : 0 ⟶ X` in `QuillenQ E`. -/
def zeroDefl (E : TauCeti.ExactStructure C) (X : QuillenQ E) :
    QuillenQ.zeroObj E ⟶ X :=
  QuillenQ.deflHom (0 : X.obj ⟶ (0 : C)) (E.isDeflation_g (E.conflation_id_zero X.obj))

/-- Zero inflation `(0_X)_! = [𝟙 0, 0 ↣ X] : 0 ⟶ X` in `QuillenQ E`. -/
def zeroInfl (E : TauCeti.ExactStructure C) (X : C) :
    QuillenQ.zeroObj E ⟶ QuillenQ.of E X :=
  QuillenQ.inflHom (0 : (0 : C) ⟶ X) (E.isInflation_f (E.conflation_zero_id X))

private lemma deflHom_congr_hom {E : TauCeti.ExactStructure C} {Z X : C} {p q : Z ⟶ X}
    (h : p = q) (hp : E.IsDeflation p) (hq : E.IsDeflation q) :
    QuillenQ.deflHom p hp = QuillenQ.deflHom q hq := by
  subst h; rfl

/-- The spanning-star morphism `zeroDefl E` at `0` is the identity `𝟙 0`. -/
theorem zeroDefl_zeroObj (E : TauCeti.ExactStructure C) :
    zeroDefl E (QuillenQ.zeroObj E) = 𝟙 (QuillenQ.zeroObj E) :=
  (deflHom_congr_hom ((Limits.isZero_zero C).eq_of_src _ _) _
    (E.isDeflation_id (0 : C))).trans (QuillenQ.deflHom_id E (0 : C))

private lemma starEdgeLoop_deflHom (E : TauCeti.ExactStructure C) {Z X : C}
    (p : Z ⟶ X) (hp : E.IsDeflation p) :
    starEdgeLoop (zeroDefl E) (QuillenQ.deflHom p hp) = 1 := by
  have hcomp : zeroDefl E (QuillenQ.of E X) ≫ QuillenQ.deflHom p hp =
      zeroDefl E (QuillenQ.of E Z) := by
    dsimp [zeroDefl]; rw [← QuillenQ.deflHom_comp]; congr 1; exact comp_zero
  refine CategoryTheory.End.ext ?_
  rw [starEdgeLoop_def]; dsimp only
  rw [← Category.assoc, fromPath_nerveEdgePath_comp, hcomp, CategoryTheory.Groupoid.comp_inv]
  rfl

/-- Quillen's canonical loop class $\ell_X = (0_X^!)^{-1} \cdot (0_X)_!$ in
$\pi_1(|N(Q\mathcal{E})|, 0)$ associated to an object $X \in C$. -/
def objLoopClass (E : TauCeti.ExactStructure C) (X : C) :
    FundamentalGroup |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E) :=
  starEdgeLoop (zeroDefl E) (zeroInfl E X)

private lemma starEdgeLoop_inflHom_of_conflation (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) :
    starEdgeLoop (zeroDefl E) (QuillenQ.inflHom S.f (E.isInflation_f hS)) =
      objLoopClass E S.X₃ := by
  have hkp := E.isKernelCokernelPair S hS
  have sq : IsPullback (0 : S.X₁ ⟶ (0 : C)) S.f (0 : (0 : C) ⟶ S.X₃) S.g :=
    IsPullback.of_isLimit <| PullbackCone.IsLimit.mk (by simp [S.zero])
      (fun s ↦ hkp.lift s.snd (by rw [← s.condition, comp_zero]))
      (fun s ↦ (Limits.isZero_zero C).eq_of_tgt _ _)
      (fun s ↦ hkp.lift_f s.snd _)
      (fun s m _ hm₂ ↦ by
        have : Mono S.f := (E.isInflation_f hS).mono
        rw [← cancel_mono S.f, hkp.lift_f, hm₂])
  have hcomp : zeroInfl E S.X₃ ≫ QuillenQ.deflHom S.g (E.isDeflation_g hS) =
      zeroDefl E (QuillenQ.of E S.X₁) ≫ QuillenQ.inflHom S.f (E.isInflation_f hS) := by
    rw [zeroInfl, QuillenQ.inflHom, QuillenQ.deflHom, QuillenQ.mkHom_comp_of_isPullback _ _ sq]
    have hR : (QuillenQ.mkHom ⟨S.X₁, 0, S.f,
        E.isDeflation_g (E.conflation_id_zero S.X₁), E.isInflation_f hS⟩ :
          QuillenQ.zeroObj E ⟶ QuillenQ.of E S.X₂) =
        zeroDefl E (QuillenQ.of E S.X₁) ≫ QuillenQ.inflHom S.f (E.isInflation_f hS) :=
      QuillenQ.hom_factorization _
    rw [← hR]
    exact _root_.Quotient.sound ⟨Iso.refl S.X₁, by simp [QuillenQ.Roof.compOfPullback],
      by simp [QuillenQ.Roof.compOfPullback]⟩
  have hL := starEdgeLoop_mul (zeroDefl E) (zeroInfl E S.X₃)
    (QuillenQ.deflHom S.g (E.isDeflation_g hS))
  have hR := starEdgeLoop_mul (zeroDefl E) (zeroDefl E (QuillenQ.of E S.X₁))
    (QuillenQ.inflHom S.f (E.isInflation_f hS))
  have hdefX₁ : starEdgeLoop (zeroDefl E) (zeroDefl E (QuillenQ.of E S.X₁)) = 1 :=
    starEdgeLoop_deflHom E _ _
  rw [hcomp, hR, starEdgeLoop_deflHom, hdefX₁, one_mul, mul_one] at hL
  rw [objLoopClass]; exact hL

private lemma objLoopClass_conflation_mul (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) :
    objLoopClass E S.X₃ * objLoopClass E S.X₁ = objLoopClass E S.X₂ := by
  have hcomp : zeroInfl E S.X₁ ≫ QuillenQ.inflHom S.f (E.isInflation_f hS) = zeroInfl E S.X₂ := by
    dsimp [zeroInfl]; rw [← QuillenQ.inflHom_comp]; congr 1; exact zero_comp
  rw [← starEdgeLoop_inflHom_of_conflation E hS, objLoopClass, ← starEdgeLoop_mul, hcomp]; rfl

private lemma objLoopClass_congr (E : TauCeti.ExactStructure C) {X Y : C} (e : X ≅ Y) :
    objLoopClass E X = objLoopClass E Y := by
  have hcomp : zeroInfl E X ≫ QuillenQ.inflHom e.hom (E.inflations.of_isIso e.hom) =
      zeroInfl E Y := by
    dsimp [zeroInfl]; rw [← QuillenQ.inflHom_comp]; congr 1; exact zero_comp
  have hiso : QuillenQ.inflHom e.hom (E.inflations.of_isIso e.hom) =
      QuillenQ.deflHom e.inv (E.deflations.of_isIso e.inv) :=
    _root_.Quotient.sound ⟨e, by simp, by simp⟩
  have h1 := starEdgeLoop_mul (zeroDefl E) (zeroInfl E X)
    (QuillenQ.inflHom e.hom (E.inflations.of_isIso e.hom))
  rw [hcomp, hiso, starEdgeLoop_deflHom, one_mul] at h1
  exact h1.symm

/-- Commutativity of Quillen's object loop classes via split biproduct conflations. -/
theorem objLoopClass_comm (E : TauCeti.ExactStructure C) (X Z : C) :
    objLoopClass E X * objLoopClass E Z = objLoopClass E Z * objLoopClass E X := by
  have h1 := objLoopClass_conflation_mul E (E.conflation_biprodShortComplex Z X)
  have h2 := objLoopClass_conflation_mul E (E.conflation_biprodShortComplex X Z)
  dsimp [TauCeti.biprodShortComplex] at h1 h2
  rw [h1, h2]; exact objLoopClass_congr E (biprod.braiding Z X)

/-- Every spanning-star edge loop in `QuillenQ E` equals `objLoopClass E Q` for some `Q : C`. -/
theorem starEdgeLoop_exists_objLoopClass (E : TauCeti.ExactStructure C)
    {X Z : QuillenQ E} (u : X ⟶ Z) :
    ∃ Q : C, starEdgeLoop (zeroDefl E) u = objLoopClass E Q := by
  refine _root_.Quotient.inductionOn u fun R ↦ ?_
  obtain ⟨Q, c, hz, hS⟩ := (E.isInflation_iff R.infl).mp R.isInflation_infl
  refine ⟨Q, ?_⟩
  change starEdgeLoop (zeroDefl E) (QuillenQ.mkHom R) = _
  rw [QuillenQ.hom_factorization R, starEdgeLoop_mul, starEdgeLoop_deflHom, mul_one]
  exact starEdgeLoop_inflHom_of_conflation E hS

/-- The fundamental group $\pi_1(|N(Q\mathcal{E})|, 0)$ is commutative. -/
instance instCommGroupFundamentalGroupQuillenQ (E : TauCeti.ExactStructure C) :
    CommGroup (FundamentalGroup |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E)) := by
  refine { (inferInstance : Group (FundamentalGroup |nerve (QuillenQ E)| _)) with
    mul_comm := fun a b ↦ ?_ }
  let S : Set (FundamentalGroup |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E)) :=
    Set.range fun p : Σ X Y : QuillenQ E, (X ⟶ Y) ↦ starEdgeLoop (zeroDefl E) p.2.2
  have htop : Subgroup.closure S = ⊤ :=
    starEdgeSubgroup_eq_top (zeroDefl E) (zeroDefl_zeroObj E)
  have hS_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨⟨X₁, Y₁, u₁⟩, rfl⟩ _ ⟨⟨X₂, Y₂, u₂⟩, rfl⟩
    dsimp only
    obtain ⟨Q₁, hQ₁⟩ := starEdgeLoop_exists_objLoopClass E u₁
    obtain ⟨Q₂, hQ₂⟩ := starEdgeLoop_exists_objLoopClass E u₂
    rw [hQ₁, hQ₂]; exact objLoopClass_comm E Q₁ Q₂
  have ha : a ∈ Subgroup.closure S := by rw [htop]; trivial
  have hb : b ∈ Subgroup.closure S := by rw [htop]; trivial
  refine Subgroup.closure_induction (p := fun x _ ↦ ∀ y ∈ Subgroup.closure S, x * y = y * x)
    (fun x hx y hy ↦ Subgroup.closure_induction (p := fun y _ ↦ x * y = y * x)
      (fun y hyS ↦ hS_comm x hx y hyS) (by simp)
      (fun y₁ y₂ _ _ h1 h2 ↦ by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc])
      (fun y _ hy_eq ↦ mul_left_cancel (a := y) (by
        rw [← mul_assoc, ← hy_eq, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc,
          mul_inv_cancel, one_mul])) hy)
    (fun _ _ ↦ by simp)
    (fun x₁ x₂ _ _ h1 h2 y hy ↦ by rw [mul_assoc, h2 y hy, ← mul_assoc, h1 y hy, mul_assoc])
    (fun x _ hx_eq y hy ↦ mul_left_cancel (a := x) (by
      rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, hx_eq y hy, mul_assoc,
        mul_inv_cancel, mul_one])) ha b hb

/-- Forward homomorphism $\Phi_{\mathcal{E}} : K_0(\mathcal{E}) \to_+ \pi_1(|N(Q\mathcal{E})|, 0)$
sending $[X]$ to $\ell_X = \mathrm{objLoopClass}\,E\,X$. -/
def k0ToPi1Q (E : TauCeti.ExactStructure C) :
    TauCeti.ExactK0.{u} E →+
      Additive (FundamentalGroup |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E)) :=
  TauCeti.ExactK0.lift
    { obj := fun X ↦ Additive.ofMul (objLoopClass E X)
      map_conflation := fun {S} hS ↦ by
        change Additive.ofMul (objLoopClass E S.X₂) =
          Additive.ofMul (objLoopClass E S.X₁ * objLoopClass E S.X₃)
        congr 1; rw [mul_comm]; exact (objLoopClass_conflation_mul E hS).symm }

@[simp]
theorem k0ToPi1Q_of (E : TauCeti.ExactStructure C) (X : C) :
    k0ToPi1Q E (TauCeti.ExactK0.of X) = Additive.ofMul (objLoopClass E X) :=
  TauCeti.ExactK0.lift_of _ X

/-- Cokernel-index functor `QuillenQ E ⥤ SingleObj (Multiplicative (ExactK0 E))` sending a roof
`[p, i] : X ⟶ Z` with apex `Y` to `[Z] - [Y]`. -/
def quillenQToSingleObjK0 (E : TauCeti.ExactStructure C) :
    QuillenQ E ⥤ SingleObj (Multiplicative (TauCeti.ExactK0.{u} E)) where
  obj _ := SingleObj.star (Multiplicative (TauCeti.ExactK0.{u} E))
  map {X Z} := _root_.Quotient.lift (s := QuillenQ.Roof.setoid E X Z)
    (fun R ↦ Multiplicative.ofAdd
      (TauCeti.ExactK0.of (E := E) Z.obj - TauCeti.ExactK0.of (E := E) R.apex))
    (fun _ _ ⟨e, _, _⟩ ↦ congrArg Multiplicative.ofAdd <| by
      rw [TauCeti.ExactK0.of_congr (E := E) e])
  map_id X := by
    change Multiplicative.ofAdd (TauCeti.ExactK0.of X.obj - TauCeti.ExactK0.of X.obj) = 1
    rw [sub_self, ofAdd_zero]
  map_comp {X₀ X₁ X₂} f g := _root_.Quotient.inductionOn₂ f g fun R₁ R₂ ↦ by
    have : HasPullback R₁.infl R₂.defl :=
      hasPullback_of_isDeflation_right E R₁.infl R₂.isDeflation_defl
    have sq := IsPullback.of_hasPullback R₁.infl R₂.defl
    obtain ⟨C₁, c₁, hz, hS⟩ := (E.isInflation_iff R₁.infl).mp R₁.isInflation_infl
    have hS' := conflation_pullback_inflation_along_deflation E hS R₂.isDeflation_defl sq
    have hc1 := TauCeti.ExactK0.of_conflation (E := E) hS
    have hc2 := TauCeti.ExactK0.of_conflation (E := E) hS'
    dsimp at hc1 hc2
    change Multiplicative.ofAdd (TauCeti.ExactK0.of X₂.obj -
        TauCeti.ExactK0.of (pullback R₁.infl R₂.defl)) =
      Multiplicative.ofAdd (TauCeti.ExactK0.of X₂.obj - TauCeti.ExactK0.of R₂.apex) *
        Multiplicative.ofAdd (TauCeti.ExactK0.of X₁.obj - TauCeti.ExactK0.of R₁.apex)
    rw [← ofAdd_add]; congr 1; rw [hc1, hc2]; abel

/-- Bijectivity of Quillen's forward homomorphism `k0ToPi1Q E`. -/
theorem k0ToPi1Q_bijective (E : TauCeti.ExactStructure C) :
    Function.Bijective (k0ToPi1Q E) := by
  let M := Multiplicative (TauCeti.ExactK0.{u} E)
  let F := quillenQToSingleObjK0 E
  let nF : nerve (QuillenQ E) ⟶ nerve (SingleObj M) := nerveSingleObjMap F
  let fTop : C(|nerve (QuillenQ E)|, |nerve (SingleObj M)|) := (SSet.toTop.map nF).hom
  have hf_base : fTop (QuillenQ.zeroBasepoint E) = monoidClassifyingSpaceBasepoint M := by
    change SSet.toTop.map nF (SSet.toTopObjMk (nerveVertexSimplex (QuillenQ.zeroObj E)) default) =
      SSet.toTopObjMk (nerveEquiv.symm (SingleObj.star M)) default
    rw [SSet.toTop_map_toTopObjMk]
    exact congrArg (fun v ↦ SSet.toTopObjMk v default) (nerveEquiv.injective rfl)
  let counitM : Semigroup.EnvelopingGroup M →* M := Semigroup.EnvelopingGroup.lift (MonoidHom.id M)
  let ψMul : FundamentalGroup |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E) →* M :=
    counitM.comp ((monoidClassifyingSpaceFundamentalGroupMulEquiv M).toMonoidHom.comp
      (FundamentalGroup.mapOfEq fTop hf_base))
  let ψAdd : Additive (FundamentalGroup |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E)) →+
      TauCeti.ExactK0.{u} E :=
    { toFun := fun g ↦ Multiplicative.toAdd (ψMul (Additive.toMul g))
      map_zero' := by change Multiplicative.toAdd (ψMul 1) = 0; rw [map_one]; rfl
      map_add' := fun a b ↦ by
        change Multiplicative.toAdd (ψMul (Additive.toMul a * Additive.toMul b)) = _
        rw [map_mul]; rfl }
  have hmap_edge {X₁ X₂ : QuillenQ E} (u : X₁ ⟶ X₂) (m : M)
      (hm_eq : F.map u = (m : SingleObj.star M ⟶ SingleObj.star M)) (r : I) :
      fTop (nerveEdgePath u r) = monoidClassifyingSpaceLoop m r := by
    change SSet.toTop.map nF (SSet.toTopObjMk (nerveEdgeSimplex u) _) =
      SSet.toTopObjMk (monoidNerveEdge m) _
    rw [SSet.toTop_map_toTopObjMk]
    have hm : ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ u) :
        ComposableArrows (SingleObj M) 1) = ComposableArrows.mk₁ m :=
      ComposableArrows.ext₁ rfl rfl (by simp [hm_eq])
    exact congrArg (fun e : (nerve (SingleObj M)) _⦋1⦌ ↦ SSet.toTopObjMk e _) hm
  have hleft_of (X : C) : ψAdd (k0ToPi1Q E (TauCeti.ExactK0.of X)) = TauCeti.ExactK0.of X := by
    rw [k0ToPi1Q_of]
    change Multiplicative.toAdd (ψMul (objLoopClass E X)) = TauCeti.ExactK0.of X
    have hloop_eq : objLoopClass E X = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((nerveEdgePath (zeroInfl E X)).trans
          (nerveEdgePath (zeroDefl E (QuillenQ.of E X))).symm)) := by
      refine CategoryTheory.End.ext ?_; dsimp only [objLoopClass]
      rw [starEdgeLoop_def]; dsimp only; rw [zeroDefl_zeroObj E, nerveEdgePath_id]
      have hid : FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (Path.refl (QuillenQ.zeroBasepoint E))) = 𝟙 _ := rfl
      rw [hid, Category.id_comp, FundamentalGroupoid.comp_eq]; rfl
    have hmap_infl (r : I) := hmap_edge (zeroInfl E X)
      (Multiplicative.ofAdd (TauCeti.ExactK0.of (E := E) X)) (by
        change Multiplicative.ofAdd (_ - TauCeti.ExactK0.of (E := E) (0 : C)) = _
        rw [TauCeti.ExactK0.of_zero, sub_zero]) r
    have hmap_defl (r : I) := hmap_edge (zeroDefl E (QuillenQ.of E X)) (1 : M) (by
      change Multiplicative.ofAdd (TauCeti.ExactK0.of (E := E) X - _) = _; rw [sub_self]; rfl) r
    have hmap_both : FundamentalGroup.mapOfEq fTop hf_base (objLoopClass E X) =
        (monoidClassifyingSpaceLoopClass (1 : M))⁻¹ *
          monoidClassifyingSpaceLoopClass
            (Multiplicative.ofAdd (TauCeti.ExactK0.of (E := E) X)) := by
      rw [hloop_eq]
      have htr : FundamentalGroup.mapOfEq fTop hf_base
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            ((nerveEdgePath (zeroInfl E X)).trans
              (nerveEdgePath (zeroDefl E (QuillenQ.of E X))).symm))) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            ((monoidClassifyingSpaceLoop
                (Multiplicative.ofAdd (TauCeti.ExactK0.of (E := E) X))).trans
              (monoidClassifyingSpaceLoop (1 : M)).symm)) := by
        refine CategoryTheory.End.ext ?_; rw [FundamentalGroup.mapOfEq_apply]
        change ((Path.Homotopic.Quotient.mk _).map fTop).cast _ _ = _
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        refine congrArg Path.Homotopic.Quotient.mk ?_
        ext r; rw [Path.cast_coe, Path.map_coe, Function.comp_apply]
        by_cases hr : (r : ℝ) ≤ 1 / 2
        · let r' : I := ⟨2 * r.1, by linarith [r.2.1], by linarith⟩
          rw [Path.trans_apply_of_eq_two_mul _ _ r' rfl,
            Path.trans_apply_of_eq_two_mul _ _ r' rfl]; exact hmap_infl r'
        · push Not at hr
          let r' : I := ⟨2 * r.1 - 1, by linarith, by linarith [r.2.2]⟩
          rw [Path.trans_apply_of_eq_two_mul_sub_one _ _ r' rfl,
            Path.trans_apply_of_eq_two_mul_sub_one _ _ r' rfl, Path.symm_apply, Path.symm_apply]
          exact hmap_defl _
      rw [htr]
      have hinv1 : ((monoidClassifyingSpaceLoopClass (1 : M))⁻¹).asHom =
          CategoryTheory.Groupoid.inv (monoidClassifyingSpaceLoopClass (1 : M)).asHom := by
        have hm : ((monoidClassifyingSpaceLoopClass (1 : M))⁻¹ *
            monoidClassifyingSpaceLoopClass (1 : M)).asHom = 𝟙 _ := by rw [inv_mul_cancel]; rfl
        rw [CategoryTheory.End.mul_asHom] at hm
        exact (IsIso.eq_inv_of_hom_inv_id hm).trans (CategoryTheory.Groupoid.inv_eq_inv _).symm
      refine CategoryTheory.End.ext ?_; rw [CategoryTheory.End.mul_asHom, hinv1]
      exact (FundamentalGroupoid.comp_eq _ _ _
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (monoidClassifyingSpaceLoop _)))
        (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (monoidClassifyingSpaceLoop (1 : M)).symm))).symm
    dsimp [ψMul, counitM]
    rw [hmap_both, map_mul, map_inv, monoidClassifyingSpaceFundamentalGroupMulEquiv_loopClass,
      monoidClassifyingSpaceFundamentalGroupMulEquiv_loopClass, map_mul, map_inv,
      Semigroup.EnvelopingGroup.lift_of, Semigroup.EnvelopingGroup.lift_of]
    change Multiplicative.toAdd ((1 : M)⁻¹ * Multiplicative.ofAdd _) = _
    rw [inv_one, one_mul]; rfl
  have hleft : ψAdd.comp (k0ToPi1Q E) = AddMonoidHom.id _ :=
    TauCeti.ExactK0.hom_ext hleft_of
  refine ⟨Function.HasLeftInverse.injective ⟨ψAdd, fun x ↦ DFunLike.congr_fun hleft x⟩,
    fun y ↦ ?_⟩
  let g : FundamentalGroup |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E) := Additive.toMul y
  have hg : g ∈ starEdgeSubgroup (zeroDefl E) := by
    rw [starEdgeSubgroup_eq_top (zeroDefl E) (zeroDefl_zeroObj E)]; trivial
  refine Subgroup.closure_induction (p := fun z _ ↦ Additive.ofMul z ∈ (k0ToPi1Q E).range)
    (fun z hz ↦ ?_) ⟨0, map_zero _⟩
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [ofMul_mul]; exact AddSubgroup.add_mem _ h₁ h₂)
    (fun z _ hz_mem ↦ by rw [ofMul_inv]; exact AddSubgroup.neg_mem _ hz_mem) hg
  obtain ⟨⟨X, Z, u⟩, rfl⟩ := hz
  dsimp only
  obtain ⟨Q, hQ⟩ := starEdgeLoop_exists_objLoopClass E u
  rw [hQ]; exact ⟨TauCeti.ExactK0.of Q, k0ToPi1Q_of E Q⟩

/-- **Quillen's Fundamental Group Theorem** (Quillen, *LNM* 341, 1973, §2, Theorem 1; Weibel,
*The $K$-Book*, 2013, Theorem IV.6.2): canonical additive group isomorphism
$K_0(\mathcal{E}) \simeq_+ \pi_1(|N(Q\mathcal{E})|, 0)$ under standard Lean axioms. -/
def grothendieckGroupEquivPi1Q (E : TauCeti.ExactStructure C) :
    TauCeti.ExactK0.{u} E ≃+
      Additive (FundamentalGroup |nerve (QuillenQ E)| (QuillenQ.zeroBasepoint E)) :=
  AddEquiv.ofBijective (k0ToPi1Q E) (k0ToPi1Q_bijective E)

@[simp]
theorem grothendieckGroupEquivPi1Q_of (E : TauCeti.ExactStructure C) (X : C) :
    grothendieckGroupEquivPi1Q E (TauCeti.ExactK0.of X) = Additive.ofMul (objLoopClass E X) :=
  (AddEquiv.ofBijective_apply _ _ _).trans (k0ToPi1Q_of E X)

end FundamentalGroupTheorem

/-! ### 5. Algebraic Resolution, Dévissage, and Classical $K_0$ Computations -/

section ResolutionDevissageAndWitnesses
open scoped PaperLib.CategoryTheory.ObjectProperty

universe u

/-- **Quillen's Algebraic Resolution Theorem on $K_0$** (Quillen, *LNM* 341, 1973, §4, Corollary 1):
if `P` is a resolving subcategory of an exact category `(C, E)`, the inclusion induces a canonical
additive isomorphism $K_0(\mathcal{P}) \simeq_+ K_0(\mathcal{E})$. -/
def k0ResolutionEquiv {C : Type u} [SmallCategory C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (E : TauCeti.ExactStructure C) (P : ObjectProperty C)
    [E.IsResolving P] :
    TauCeti.ExactK0.{u} (E.resolvingSubcategory P) ≃+ TauCeti.ExactK0.{u} E :=
  TauCeti.ExactStructure.IsResolving.resolutionEquiv E P

@[simp]
theorem k0ResolutionEquiv_of {C : Type u} [SmallCategory C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (E : TauCeti.ExactStructure C) (P : ObjectProperty C)
    [E.IsResolving P] (X : P.FullSubcategory) :
    k0ResolutionEquiv E P (TauCeti.ExactK0.of X) = TauCeti.ExactK0.of X.obj :=
  TauCeti.ExactStructure.IsResolving.resolutionEquiv_of E P X

/-- **Quillen's Algebraic Dévissage Theorem on $K_0$** (Quillen, *LNM* 341, 1973, §5, Theorem 4):
if `P` is an exact abelian subcategory of `A` closed under subobjects, quotients, and finite
products such that every object of `A` admits a finite `P`-filtration, the inclusion induces
$K_0(\mathcal{P}) \simeq_+ K_0(\mathcal{A})$. -/
def k0DevissageEquiv {A : Type*} [Category* A] [Abelian A] [EssentiallySmall.{u} A]
    (P : ObjectProperty A) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderBinaryProducts]
    (hfilt : ∀ X : A, PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration P X) :
    TauCeti.AbelianK0.{u} P.FullSubcategory ≃+ TauCeti.AbelianK0.{u} A :=
  PaperLib.AbelianK0.devissageEquiv P hfilt

/-- **Rank Isomorphism $K_0(\mathrm{FGProj}(R)) \simeq_+ \mathbb{Z}$ over a PID**: for every
principal ideal domain `R`, rank induces a canonical additive isomorphism on $K_0$. -/
def k0FGProjPIDEquivInt (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) ≃+ ℤ :=
  TauCeti.projectiveFinrankEquiv R

@[simp]
theorem k0FGProjPIDEquivInt_of (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    k0FGProjPIDEquivInt R (TauCeti.ExactK0.of.{u, u, u + 1} P) =
      (Module.finrank R P.obj : ℤ) :=
  TauCeti.projectiveFinrankEquiv_of R P

section ZModPrimePowWitness

private def pTorsionProp (p r : ℕ) : ObjectProperty (FGModuleCat.{0} (ZMod (p ^ r))) :=
  fun M ↦ ∀ m : M, (p : ZMod (p ^ r)) • m = 0

private instance instContainsZeroPTorsionProp (p r : ℕ) :
    (pTorsionProp p r).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun _ ↦ by
    have : Subsingleton ((0 : FGModuleCat.{0} (ZMod (p ^ r))) : Type) :=
      ModuleCat.subsingleton_of_isZero (Functor.map_isZero
        (forget₂ (FGModuleCat.{0} (ZMod (p ^ r))) (ModuleCat.{0} (ZMod (p ^ r)))) (isZero_zero _))
    exact Subsingleton.elim _ _⟩

private instance instClosedSubPTorsionProp (p r : ℕ) [NeZero (p ^ r)] :
    (pTorsionProp p r).IsClosedUnderSubobjects where
  prop_of_mono {_ _} f _ hY x := by
    let F := forget₂ (FGModuleCat.{0} (ZMod (p ^ r))) (ModuleCat.{0} (ZMod (p ^ r)))
    refine ((ModuleCat.mono_iff_injective (F.map f)).mp inferInstance) ?_
    rw [map_smul, map_zero]; exact hY (f.hom.hom x)

private instance instClosedQuotPTorsionProp (p r : ℕ) [NeZero (p ^ r)] :
    (pTorsionProp p r).IsClosedUnderQuotients where
  prop_of_epi {_ _} f _ hX y := by
    let F := forget₂ (FGModuleCat.{0} (ZMod (p ^ r))) (ModuleCat.{0} (ZMod (p ^ r)))
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (F.map f)).mp inferInstance y
    rw [← map_smul, hX x, map_zero]

private instance instClosedProdPTorsionProp (p r : ℕ) [NeZero (p ^ r)] :
    (pTorsionProp p r).IsClosedUnderBinaryProducts :=
  (pTorsionProp p r).isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY m ↦ by
    let e := FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd X Y)
    exact e.injective (by rw [map_smul, map_zero]; exact Prod.ext (hX (e m).1) (hY (e m).2))

private lemma hasFiniteFiltration_of_pow_smul_zero (p r : ℕ) [NeZero (p ^ r)] :
    ∀ (k : ℕ) (M : FGModuleCat.{0} (ZMod (p ^ r))),
      (∀ m : M, ((p : ZMod (p ^ r)) ^ k) • m = 0) →
        PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration (pTorsionProp p r) M := by
  intro k; induction k with
  | zero =>
    intro M h0
    exact (PaperLib.CategoryTheory.ObjectProperty.mem_hasFiniteFiltration_iff _ _).mpr ⟨.single
      fun m ↦ by
        simpa [pow_zero, one_smul] using congrArg ((p : ZMod (p ^ r)) • ·) (h0 m)⟩
  | succ k ih =>
    intro M hk
    let F := forget₂ (FGModuleCat.{0} (ZMod (p ^ r))) (ModuleCat.{0} (ZMod (p ^ r)))
    let f : M ⟶ M := (p : ZMod (p ^ r)) • 𝟙 M
    let imgM : FGModuleCat.{0} (ZMod (p ^ r)) := Abelian.image f
    let Ck : FGModuleCat.{0} (ZMod (p ^ r)) := cokernel (Abelian.image.ι f)
    have hS : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π (Abelian.image.ι f))
        (cokernel.condition _)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    have hI : ∀ x : imgM, ((p : ZMod (p ^ r)) ^ k) • x = 0 := fun x ↦ by
      have hsurj : Function.Surjective (Abelian.factorThruImage f).hom.hom :=
        (ModuleCat.epi_iff_surjective (F.map (Abelian.factorThruImage f))).mp inferInstance
      have hinj : Function.Injective (Abelian.image.ι f).hom.hom :=
        (ModuleCat.mono_iff_injective (F.map (Abelian.image.ι f))).mp inferInstance
      obtain ⟨m, rfl⟩ := hsurj x
      refine hinj ?_; rw [map_smul, map_zero]
      have hfac := congrArg (fun (g : M ⟶ M) ↦ g.hom.hom m) (Abelian.image.fac f)
      dsimp [f] at hfac
      rw [hfac, FGModuleCat.hom_hom_smul, FGModuleCat.hom_hom_id, LinearMap.smul_apply,
        LinearMap.id_apply, ← mul_smul, ← pow_succ, hk m]
    have hC : pTorsionProp p r Ck := fun y ↦ by
      have hsurj : Function.Surjective (cokernel.π (Abelian.image.ι f)).hom.hom :=
        (ModuleCat.epi_iff_surjective (F.map (cokernel.π (Abelian.image.ι f)))).mp inferInstance
      obtain ⟨m, rfl⟩ := hsurj y
      rw [← map_smul]
      have hzero : f ≫ cokernel.π (Abelian.image.ι f) = 0 := by
        calc f ≫ cokernel.π (Abelian.image.ι f)
          _ = (Abelian.factorThruImage f ≫ Abelian.image.ι f) ≫ cokernel.π _ := by
              rw [Abelian.image.fac f]
          _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
      simpa [f] using congrArg (fun (g : M ⟶ Ck) ↦ g.hom.hom m) hzero
    obtain ⟨filtI⟩ :=
      (PaperLib.CategoryTheory.ObjectProperty.mem_hasFiniteFiltration_iff _ _).mp (ih imgM hI)
    exact (PaperLib.CategoryTheory.ObjectProperty.mem_hasFiniteFiltration_iff _ _).mpr
      ⟨.snoc hS filtI hC⟩

private lemma forall_hasFiniteFiltration_pTorsionProp (p r : ℕ) [NeZero (p ^ r)] :
    ∀ M : FGModuleCat.{0} (ZMod (p ^ r)),
      PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration (pTorsionProp p r) M :=
  fun M ↦ hasFiniteFiltration_of_pow_smul_zero p r r M fun m ↦ by
    rw [← Nat.cast_pow, ZMod.natCast_self, zero_smul]

/-- $p$-adic cardinality valuation as a short-exact additive invariant on
`FGModuleCat.{0} (ZMod (p ^ r))`. -/
def cardPValInvariant (p r : ℕ) [Fact p.Prime] [NeZero (p ^ r)] :
    TauCeti.AbelianK0.AdditiveInvariant (FGModuleCat.{0} (ZMod (p ^ r))) ℤ where
  obj M := (multiplicity p (Nat.card M) : ℤ)
  map_shortExact {S} hS := by
    have : Finite S.X₁ := Module.finite_of_finite (ZMod (p ^ r))
    have : Finite S.X₂ := Module.finite_of_finite (ZMod (p ^ r))
    have : Finite S.X₃ := Module.finite_of_finite (ZMod (p ^ r))
    let F := forget₂ (FGModuleCat.{0} (ZMod (p ^ r))) (ModuleCat.{0} (ZMod (p ^ r)))
    have hSF : (S.map F).ShortExact := hS.map_of_exact F
    have hinj : Function.Injective S.f.hom.hom :=
      (ModuleCat.mono_iff_injective (S.map F).f).mp hSF.mono_f
    have hsurj : Function.Surjective S.g.hom.hom :=
      (ModuleCat.epi_iff_surjective (S.map F).g).mp hSF.epi_g
    have hex_pt :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mp hSF.exact
    have hex : LinearMap.range S.f.hom.hom = LinearMap.ker S.g.hom.hom :=
      Submodule.ext fun y ↦ (hex_pt y).symm
    have hcard1 : Nat.card (LinearMap.range S.f.hom.hom) = Nat.card S.X₁ :=
      Nat.card_congr (LinearEquiv.ofInjective S.f.hom.hom hinj).symm.toEquiv
    have hcard3 : Nat.card (S.X₂ ⧸ LinearMap.ker S.g.hom.hom) = Nat.card S.X₃ :=
      Nat.card_congr (S.g.hom.hom.quotKerEquivOfSurjective hsurj).toEquiv
    have hprod : Nat.card S.X₂ =
        Nat.card (LinearMap.ker S.g.hom.hom) * Nat.card (S.X₂ ⧸ LinearMap.ker S.g.hom.hom) :=
      Submodule.card_eq_card_quotient_mul_card (LinearMap.ker S.g.hom.hom)
    rw [hcard3, ← hex, hcard1] at hprod
    rw [hprod, Nat.multiplicity_mul Nat.card_pos.ne' Nat.card_pos.ne']; omega

/-- Wrapper equipping `ZMod p` with its `ZMod (p ^ r)`-module structure via `ZMod.castHom`. -/
@[ext]
structure SimpleFpMod (p r : ℕ) : Type where
  /-- Underlying residue class in `ZMod p`. -/
  val : ZMod p

instance instZeroSimpleFpMod (p r : ℕ) : Zero (SimpleFpMod p r) := ⟨⟨0⟩⟩

instance instAddSimpleFpMod (p r : ℕ) : Add (SimpleFpMod p r) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

instance instNegSimpleFpMod (p r : ℕ) : Neg (SimpleFpMod p r) := ⟨fun a ↦ ⟨-a.val⟩⟩

instance instSubSimpleFpMod (p r : ℕ) : Sub (SimpleFpMod p r) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

instance instSMulNatSimpleFpMod (p r : ℕ) : SMul ℕ (SimpleFpMod p r) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

instance instSMulIntSimpleFpMod (p r : ℕ) : SMul ℤ (SimpleFpMod p r) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

instance instAddCommGroupSimpleFpMod (p r : ℕ) : AddCommGroup (SimpleFpMod p r) :=
  Function.Injective.addCommGroup SimpleFpMod.val (fun _ _ ↦ SimpleFpMod.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instFintypeSimpleFpMod (p r : ℕ) [NeZero p] : Fintype (SimpleFpMod p r) :=
  Fintype.ofEquiv (ZMod p) ⟨SimpleFpMod.mk, SimpleFpMod.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

instance instSMulZModSimpleFpMod (p r : ℕ) [Fact (p ∣ p ^ r)] :
    SMul (ZMod (p ^ r)) (SimpleFpMod p r) :=
  ⟨fun c a ↦ ⟨ZMod.castHom Fact.out (ZMod p) c * a.val⟩⟩

instance instModuleSimpleFpMod (p r : ℕ) [Fact (p ∣ p ^ r)] :
    Module (ZMod (p ^ r)) (SimpleFpMod p r) where
  one_smul a := SimpleFpMod.ext (by change ZMod.castHom _ _ 1 * _ = _; rw [map_one, one_mul])
  mul_smul c₁ c₂ a := SimpleFpMod.ext
    (by change ZMod.castHom _ _ (c₁ * c₂) * _ = _; rw [map_mul, mul_assoc]; rfl)
  smul_zero _ := SimpleFpMod.ext (by change _ * (0 : ZMod p) = 0; exact mul_zero _)
  smul_add _ _ _ := SimpleFpMod.ext (mul_add _ _ _)
  add_smul _ _ _ := SimpleFpMod.ext
    (by change ZMod.castHom _ _ (_ + _) * _ = _; rw [map_add, add_mul]; rfl)
  zero_smul _ := SimpleFpMod.ext (by change ZMod.castHom _ _ 0 * _ = 0; rw [map_zero, zero_mul])

/-- Bijectivity of Jordan–Hölder length (`multiplicity p` of cardinality) on
`AbelianK0 (FGModuleCat.{0} (ZMod (p ^ r)))`. -/
theorem cardPVal_lift_bijective (p r : ℕ) [Fact p.Prime]
    [NeZero p] [NeZero (p ^ r)] [Fact (p ∣ p ^ r)] :
    Function.Bijective (TauCeti.AbelianK0.lift (cardPValInvariant p r)) := by
  have hp : p.Prime := Fact.out
  have hdvd : p ∣ p ^ r := Fact.out
  let φ := TauCeti.AbelianK0.lift (cardPValInvariant p r)
  let S₀ : FGModuleCat.{0} (ZMod (p ^ r)) := FGModuleCat.of (ZMod (p ^ r)) (SimpleFpMod p r)
  let ψ : ℤ →+ TauCeti.AbelianK0.{0} (FGModuleCat.{0} (ZMod (p ^ r))) :=
    zmultiplesHom _ (TauCeti.AbelianK0.of S₀)
  have hcardS₀ : Nat.card (SimpleFpMod p r) = p := by
    rw [Nat.card_congr ⟨SimpleFpMod.val, SimpleFpMod.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩, Nat.card_zmod]
  have hφS₀ : φ (TauCeti.AbelianK0.of S₀) = 1 := by
    dsimp [φ]; rw [TauCeti.AbelianK0.lift_of]
    change (multiplicity p (Nat.card (SimpleFpMod p r)) : ℤ) = 1
    rw [hcardS₀, Nat.multiplicity_self hp.one_lt]; rfl
  have hφψ : ∀ n : ℤ, φ (ψ n) = n := fun n ↦ by
    dsimp [ψ]; rw [map_zsmul, hφS₀, smul_eq_mul, mul_one]
  let devEquiv :=
    k0DevissageEquiv.{0} (pTorsionProp p r) (forall_hasFiniteFiltration_pTorsionProp p r)
  have hpow_k0 : ∀ k : ℕ,
      have : Module.Finite (ZMod (p ^ r)) (Fin k → SimpleFpMod p r) := Module.Finite.pi
      TauCeti.AbelianK0.of (FGModuleCat.of (ZMod (p ^ r)) (Fin k → SimpleFpMod p r)) =
        (k : ℤ) • TauCeti.AbelianK0.of S₀ := by
    intro k; induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_smul]
      refine TauCeti.AbelianK0.of_eq_zero_of_isZero ((Limits.IsZero.iff_id_eq_zero _).mpr ?_)
      exact FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ funext fun i ↦ i.elim0)
    | succ k ihk =>
      intro _
      have : Module.Finite (ZMod (p ^ r)) (Fin k → SimpleFpMod p r) := Module.Finite.pi
      let A := FGModuleCat.of (ZMod (p ^ r)) (Fin (k + 1) → SimpleFpMod p r)
      let B := FGModuleCat.of (ZMod (p ^ r)) (Fin k → SimpleFpMod p r)
      let eSplit : (Fin (k + 1) → SimpleFpMod p r) ≃ₗ[ZMod (p ^ r)]
          SimpleFpMod p r × (Fin k → SimpleFpMod p r) :=
        (Fin.consLinearEquiv (ZMod (p ^ r)) fun _ : Fin (k + 1) ↦ SimpleFpMod p r).symm
      let isoAB : A ≅ S₀ ⊞ B :=
        (LinearEquiv.toFGModuleCatIso eSplit) ≪≫ (FGModuleCat.biprodIsoProd S₀ B).symm
      rw [TauCeti.AbelianK0.of_congr isoAB, TauCeti.AbelianK0.of_biprod, ihk,
        Nat.cast_succ, add_comm (k : ℤ) 1, add_smul, one_smul]
  have h_ptors (N : (pTorsionProp p r).FullSubcategory) :
      ψ (φ (TauCeti.AbelianK0.of N.obj)) = TauCeti.AbelianK0.of N.obj := by
    have hpt : ∀ m : N.obj, p • m = 0 := fun m ↦ by
      simpa [Nat.cast_smul_eq_nsmul] using N.property m
    let modFp : Module (ZMod p) N.obj := AddCommGroup.zmodModule hpt
    have : Finite N.obj := Module.finite_of_finite (ZMod (p ^ r))
    have hFree : @Module.Free (ZMod p) N.obj _ _ modFp :=
      @Module.Free.of_divisionRing (ZMod p) N.obj inferInstance _ modFp
    have hFin : @Module.Finite (ZMod p) N.obj _ _ modFp :=
      @Module.Finite.of_finite (ZMod p) N.obj _ _ modFp _
    let d := @Module.finrank (ZMod p) N.obj _ _ modFp
    let b : @Module.Basis (Fin d) (ZMod p) N.obj _ _ modFp :=
      @Module.finBasis (ZMod p) N.obj _ _ modFp hFree inferInstance hFin
    have hsmul_eq (c : ZMod (p ^ r)) (m : N.obj) :
        c • m = @SMul.smul (ZMod p) N.obj modFp.toSMul (ZMod.castHom hdvd (ZMod p) c) m := by
      have hc : c = (c.val : ZMod (p ^ r)) := (ZMod.natCast_zmod_val c).symm
      have hcast : ZMod.castHom hdvd (ZMod p) c = (c.val : ZMod p) := by
        conv_lhs => rw [hc]; rw [map_natCast]
      conv_lhs => rw [hc, Nat.cast_smul_eq_nsmul]
      rw [hcast]
      exact (@Nat.cast_smul_eq_nsmul (ZMod p) N.obj _ _ modFp c.val m).symm
    let eLin : N.obj ≃ₗ[ZMod (p ^ r)] (Fin d → SimpleFpMod p r) :=
      { toFun := fun m i ↦ ⟨b.repr.toFun m i⟩
        invFun := fun v ↦ b.repr.invFun (Finsupp.equivFunOnFinite.symm fun i ↦ (v i).val)
        map_add' := fun x y ↦ funext fun i ↦ SimpleFpMod.ext <| by
          change b.repr.toFun (x + y) i = b.repr.toFun x i + b.repr.toFun y i
          rw [b.repr.map_add']; rfl
        map_smul' := fun c x ↦ funext fun i ↦ SimpleFpMod.ext <| by
          change b.repr.toFun (c • x) i = ZMod.castHom hdvd (ZMod p) c * b.repr.toFun x i
          rw [hsmul_eq c x]
          exact congrArg (fun f : Fin d →₀ ZMod p ↦ f i)
            (b.repr.map_smul' (ZMod.castHom hdvd (ZMod p) c) x)
        left_inv := fun m ↦ by
          dsimp only
          have hf : (Finsupp.equivFunOnFinite.symm fun i ↦ b.repr.toFun m i) = b.repr.toFun m := by
            ext i; rfl
          rw [hf]; exact b.repr.left_inv m
        right_inv := fun v ↦ funext fun i ↦ SimpleFpMod.ext <| by
          dsimp only; rw [b.repr.right_inv]; rfl }
    have : Module.Finite (ZMod (p ^ r)) (Fin d → SimpleFpMod p r) := Module.Finite.pi
    have hN_eq : TauCeti.AbelianK0.of N.obj = (d : ℤ) • TauCeti.AbelianK0.of S₀ := by
      rw [TauCeti.AbelianK0.of_congr (LinearEquiv.toFGModuleCatIso eLin)]
      exact hpow_k0 d
    rw [hN_eq, map_zsmul, hφS₀, smul_eq_mul, mul_one]; rfl
  have hψφ_comp : (ψ.comp φ).comp devEquiv.toAddMonoidHom = devEquiv.toAddMonoidHom := by
    refine TauCeti.AbelianK0.hom_ext fun N ↦ ?_
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
    dsimp [devEquiv, k0DevissageEquiv]
    rw [PaperLib.AbelianK0.devissageEquiv_of, h_ptors N]
  have hψφ : ∀ x, ψ (φ x) = x := fun x ↦ by
    obtain ⟨y, rfl⟩ := devEquiv.surjective x
    exact DFunLike.congr_fun hψφ_comp y
  exact ⟨Function.LeftInverse.injective hψφ, fun n ↦ ⟨ψ n, hφψ n⟩⟩

/-- **Dévissage Computation $K_0(\mathrm{Mod}_{\mathrm{fl}}(\mathbb{Z}/p^r\mathbb{Z})) \simeq_+
\mathbb{Z}$**: for every prime $p$ and integer $r \ge 1$, Jordan–Hölder length (`multiplicity p`
of cardinality) induces an isomorphism $K_0(\mathrm{FGModuleCat}(\mathbb{Z}/p^r\mathbb{Z}))
\simeq_+ \mathbb{Z}$ via dévissage along $p$-torsion $\mathbb{F}_p$-modules. -/
def k0FiniteLengthZModPowEquiv (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    TauCeti.AbelianK0.{0} (FGModuleCat.{0} (ZMod (p ^ r))) ≃+ ℤ :=
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  have : Fact (p ∣ p ^ r) := ⟨by simpa [pow_one] using pow_dvd_pow p hr⟩
  AddEquiv.ofBijective (TauCeti.AbelianK0.lift (cardPValInvariant p r))
    (cardPVal_lift_bijective p r)

end ZModPrimePowWitness

end ResolutionDevissageAndWitnesses

end CategoryTheory.QuillenExact
