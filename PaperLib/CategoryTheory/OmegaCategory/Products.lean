module

public import PaperLib.CategoryTheory.OmegaCategory.OmegaPlusCat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Finite Products and Cartesian Monoidal Structure on Single-Sorted Higher Categories

This module develops componentwise binary products on unbundled single-sorted higher categories and
chosen finite products on their bundled categories, equipping all three bundled hierarchies with
cartesian monoidal and symmetric braided structures:
1. **Unbundled Componentwise Products**:
   Componentwise binary products `CategoryTheory.StreetOneCat.prod` and
   `CategoryTheory.StreetOmegaPlusCat.prod`, preservation of pairwise strict $2$-category
   compatibility (`CategoryTheory.IsStreetTwoCat.prod`), characterizations of product $0$-cells,
   $n$-cells, and finite-dimensional cells (`isZeroCell_prod_iff`, `isNCell_prod_iff`,
   `isCell_prod_iff`), closure of `CategoryTheory.IsOmegaCat` and `CategoryTheory.IsStrictNCat`
   under binary products, and $\omega^+$-functoriality of coordinate projections and pairing
   (`isOmegaPlusFunctor_fst`, `isOmegaPlusFunctor_snd`, `isOmegaPlusFunctor_prodMk`).
2. **Chosen Finite Products and Cartesian Monoidal Structures**:
   Explicit discrete terminal objects (`chosenTerminal`, `chosenTerminalIsTerminal`) and
   componentwise binary product cones (`prodObj`, `prodCone`, `isLimitProdCone`) on
   `CategoryTheory.OmegaPlusCat`, `CategoryTheory.OmegaCat`, and `CategoryTheory.StrictNCat n`,
   compatibility with the forgetful inclusions, and induced `CartesianMonoidalCategory` and
   `BraidedCategory` instances.

## Main declarations

- `CategoryTheory.StreetOneCat.prod`, `CategoryTheory.StreetOneCat.isZeroCell_prod_iff`,
  `CategoryTheory.IsStreetTwoCat.prod`
- `CategoryTheory.StreetOmegaPlusCat.prod`, `CategoryTheory.StreetOmegaPlusCat.isNCell_prod_iff`,
  `CategoryTheory.StreetOmegaPlusCat.isCell_prod_iff`, `CategoryTheory.IsOmegaCat.prod`,
  `CategoryTheory.instIsOmegaCatProd`, `CategoryTheory.IsStrictNCat.prod`,
  `CategoryTheory.instIsStrictNCatProd`, `CategoryTheory.isOmegaPlusFunctor_fst`,
  `CategoryTheory.isOmegaPlusFunctor_snd`, `CategoryTheory.isOmegaPlusFunctor_prodMk`
- `CategoryTheory.OmegaPlusCat.chosenTerminal`,
  `CategoryTheory.OmegaPlusCat.chosenTerminalIsTerminal`, `CategoryTheory.OmegaPlusCat.prodObj`,
  `CategoryTheory.OmegaPlusCat.prodFst`, `CategoryTheory.OmegaPlusCat.prodSnd`,
  `CategoryTheory.OmegaPlusCat.prodLift`, `CategoryTheory.OmegaPlusCat.prodCone`,
  `CategoryTheory.OmegaPlusCat.isLimitProdCone`,
  `CategoryTheory.OmegaPlusCat.instCartesianMonoidalCategory`,
  `CategoryTheory.OmegaPlusCat.instBraidedCategory`
- `CategoryTheory.OmegaCat.chosenTerminal`, `CategoryTheory.OmegaCat.chosenTerminalIsTerminal`,
  `CategoryTheory.OmegaCat.prodObj`, `CategoryTheory.OmegaCat.prodCone`,
  `CategoryTheory.OmegaCat.isLimitProdCone`,
  `CategoryTheory.OmegaCat.instCartesianMonoidalCategory`,
  `CategoryTheory.OmegaCat.instBraidedCategory`
- `CategoryTheory.StrictNCat.chosenTerminal`, `CategoryTheory.StrictNCat.chosenTerminalIsTerminal`,
  `CategoryTheory.StrictNCat.prodObj`, `CategoryTheory.StrictNCat.prodCone`,
  `CategoryTheory.StrictNCat.isLimitProdCone`,
  `CategoryTheory.StrictNCat.instCartesianMonoidalCategory`,
  `CategoryTheory.StrictNCat.instBraidedCategory`
-/

@[expose] public section

section UnbundledProducts

namespace CategoryTheory

/-- Componentwise binary product of two single-sorted $1$-category structures `L₁ : StreetOneCat C₁`
and `L₂ : StreetOneCat C₂` on `C₁ × C₂`. -/
def StreetOneCat.prod {C₁ C₂ : Type*} (L₁ : StreetOneCat C₁)
    (L₂ : StreetOneCat C₂) : StreetOneCat (C₁ × C₂) where
  src x := (L₁.src x.1, L₂.src x.2)
  tgt x := (L₁.tgt x.1, L₂.tgt x.2)
  comp a b h :=
    (L₁.comp a.1 b.1 (congrArg _root_.Prod.fst h),
     L₂.comp a.2 b.2 (congrArg _root_.Prod.snd h))
  src_src a := Prod.ext (L₁.src_src a.1) (L₂.src_src a.2)
  tgt_src a := Prod.ext (L₁.tgt_src a.1) (L₂.tgt_src a.2)
  tgt_tgt a := Prod.ext (L₁.tgt_tgt a.1) (L₂.tgt_tgt a.2)
  src_tgt a := Prod.ext (L₁.src_tgt a.1) (L₂.src_tgt a.2)
  src_comp h := Prod.ext (L₁.src_comp (congrArg _root_.Prod.fst h))
    (L₂.src_comp (congrArg _root_.Prod.snd h))
  tgt_comp_eq h := Prod.ext (L₁.tgt_comp_eq (congrArg _root_.Prod.fst h))
    (L₂.tgt_comp_eq (congrArg _root_.Prod.snd h))
  comp_right_id hv h := Prod.ext
    (L₁.comp_right_id (congrArg _root_.Prod.fst hv) (congrArg _root_.Prod.fst h))
    (L₂.comp_right_id (congrArg _root_.Prod.snd hv) (congrArg _root_.Prod.snd h))
  comp_left_id hu h := Prod.ext
    (L₁.comp_left_id (congrArg _root_.Prod.fst hu) (congrArg _root_.Prod.fst h))
    (L₂.comp_left_id (congrArg _root_.Prod.snd hu) (congrArg _root_.Prod.snd h))
  comp_assoc' hab hbc ha_bc hab_c := Prod.ext
    (L₁.comp_assoc' (congrArg _root_.Prod.fst hab) (congrArg _root_.Prod.fst hbc)
      (congrArg _root_.Prod.fst ha_bc) (congrArg _root_.Prod.fst hab_c))
    (L₂.comp_assoc' (congrArg _root_.Prod.snd hab) (congrArg _root_.Prod.snd hbc)
      (congrArg _root_.Prod.snd ha_bc) (congrArg _root_.Prod.snd hab_c))

/-- Unfolding equation for `StreetOneCat.prod`. -/
lemma StreetOneCat.prod_def {C₁ C₂ : Type*} (L₁ : StreetOneCat C₁) (L₂ : StreetOneCat C₂) :
    L₁.prod L₂ =
      { src := fun x ↦ (L₁.src x.1, L₂.src x.2), tgt := fun x ↦ (L₁.tgt x.1, L₂.tgt x.2),
        comp := fun a b h ↦
          (L₁.comp a.1 b.1 (congrArg _root_.Prod.fst h),
           L₂.comp a.2 b.2 (congrArg _root_.Prod.snd h)),
        src_src := (L₁.prod L₂).src_src, tgt_src := (L₁.prod L₂).tgt_src,
        tgt_tgt := (L₁.prod L₂).tgt_tgt, src_tgt := (L₁.prod L₂).src_tgt,
        src_comp := (L₁.prod L₂).src_comp, tgt_comp_eq := (L₁.prod L₂).tgt_comp_eq,
        comp_right_id := (L₁.prod L₂).comp_right_id, comp_left_id := (L₁.prod L₂).comp_left_id,
        comp_assoc' := (L₁.prod L₂).comp_assoc' } := rfl

/-- Source map in the product single-sorted $1$-category `L₁.prod L₂`. -/
@[simp, grind =] lemma StreetOneCat.prod_src {C₁ C₂ : Type*} (L₁ : StreetOneCat C₁)
    (L₂ : StreetOneCat C₂) (x : C₁ × C₂) : (L₁.prod L₂).src x = (L₁.src x.1, L₂.src x.2) := rfl

/-- Target map in the product single-sorted $1$-category `L₁.prod L₂`. -/
@[simp, grind =] lemma StreetOneCat.prod_tgt {C₁ C₂ : Type*} (L₁ : StreetOneCat C₁)
    (L₂ : StreetOneCat C₂) (x : C₁ × C₂) : (L₁.prod L₂).tgt x = (L₁.tgt x.1, L₂.tgt x.2) := rfl

/-- Partial composition in the product single-sorted $1$-category `L₁.prod L₂`. -/
@[simp, grind =] lemma StreetOneCat.prod_comp {C₁ C₂ : Type*} (L₁ : StreetOneCat C₁)
    (L₂ : StreetOneCat C₂) (a b : C₁ × C₂) (h : (L₁.prod L₂).src a = (L₁.prod L₂).tgt b) :
    (L₁.prod L₂).comp a b h =
      (L₁.comp a.1 b.1 (congrArg _root_.Prod.fst h),
       L₂.comp a.2 b.2 (congrArg _root_.Prod.snd h)) := rfl

/-- A pair `x : C₁ × C₂` is a $0$-cell of `L₁.prod L₂` if and only if `x.1` is a $0$-cell of `L₁`
and `x.2` is a $0$-cell of `L₂`. -/
@[grind =]
lemma StreetOneCat.isZeroCell_prod_iff {C₁ C₂ : Type*} (L₁ : StreetOneCat C₁)
    (L₂ : StreetOneCat C₂) (x : C₁ × C₂) :
    (L₁.prod L₂).IsZeroCell x ↔ L₁.IsZeroCell x.1 ∧ L₂.IsZeroCell x.2 := by
  simp only [StreetOneCat.isZeroCell_iff, StreetOneCat.prod_src, Prod.ext_iff]

/-- Componentwise binary product of two single-sorted strict $2$-categories is a single-sorted
strict $2$-category. -/
lemma IsStreetTwoCat.prod {C₁ C₂ : Type*} {L₁ H₁ : StreetOneCat C₁}
    {L₂ H₂ : StreetOneCat C₂} (h₁ : IsStreetTwoCat L₁ H₁) (h₂ : IsStreetTwoCat L₂ H₂) :
    IsStreetTwoCat (L₁.prod L₂) (H₁.prod H₂) := by
  rw [isStreetTwoCat_iff]
  refine ⟨fun x hx ↦ ?_,
    fun a ↦ Prod.ext (h₁.src_low_src_high a.1) (h₂.src_low_src_high a.2),
    fun a ↦ Prod.ext (h₁.src_high_src_low a.1) (h₂.src_high_src_low a.2),
    fun a ↦ Prod.ext (h₁.tgt_low_tgt_high a.1) (h₂.tgt_low_tgt_high a.2),
    fun a ↦ Prod.ext (h₁.tgt_high_tgt_low a.1) (h₂.tgt_high_tgt_low a.2),
    fun a ↦ Prod.ext (h₁.src_low_tgt_high a.1) (h₂.src_low_tgt_high a.2),
    fun a ↦ Prod.ext (h₁.tgt_high_src_low a.1) (h₂.tgt_high_src_low a.2),
    fun a ↦ Prod.ext (h₁.tgt_low_src_high a.1) (h₂.tgt_low_src_high a.2),
    fun a ↦ Prod.ext (h₁.src_high_tgt_low a.1) (h₂.src_high_tgt_low a.2),
    fun a b h ↦ ?_, fun a b h ↦ ?_, fun a b c d hab hcd hac hbd ↦ ?_⟩
  · rw [StreetOneCat.isZeroCell_prod_iff] at hx ⊢
    exact ⟨h₁.isZeroCell_high_of_low hx.1, h₂.isZeroCell_high_of_low hx.2⟩
  · obtain ⟨hc₁, he₁⟩ := h₁.exists_src_high_comp_low (congrArg _root_.Prod.fst h)
    obtain ⟨hc₂, he₂⟩ := h₂.exists_src_high_comp_low (congrArg _root_.Prod.snd h)
    exact ⟨Prod.ext hc₁ hc₂, Prod.ext he₁ he₂⟩
  · obtain ⟨hc₁, he₁⟩ := h₁.exists_tgt_high_comp_low (congrArg _root_.Prod.fst h)
    obtain ⟨hc₂, he₂⟩ := h₂.exists_tgt_high_comp_low (congrArg _root_.Prod.snd h)
    exact ⟨Prod.ext hc₁ hc₂, Prod.ext he₁ he₂⟩
  · obtain ⟨ho₀₁, ho₁₁, hi₁⟩ := h₁.exists_interchange
      (congrArg _root_.Prod.fst hab) (congrArg _root_.Prod.fst hcd)
      (congrArg _root_.Prod.fst hac) (congrArg _root_.Prod.fst hbd)
    obtain ⟨ho₀₂, ho₁₂, hi₂⟩ := h₂.exists_interchange
      (congrArg _root_.Prod.snd hab) (congrArg _root_.Prod.snd hcd)
      (congrArg _root_.Prod.snd hac) (congrArg _root_.Prod.snd hbd)
    exact ⟨Prod.ext ho₀₁ ho₀₂, Prod.ext ho₁₁ ho₁₂, Prod.ext hi₁ hi₂⟩

/-- Componentwise binary product of two single-sorted $\omega^+$-categories `D₁` and `D₂` on
`C₁ × C₂`. -/
def StreetOmegaPlusCat.prod {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) : StreetOmegaPlusCat (C₁ × C₂) where
  level n := (D₁.level n).prod (D₂.level n)
  twoCat {_ _} hmn := (D₁.twoCat hmn).prod (D₂.twoCat hmn)

/-- Unfolding equation for `StreetOmegaPlusCat.prod`. -/
lemma StreetOmegaPlusCat.prod_def {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) :
    D₁.prod D₂ =
      { level := fun n ↦ (D₁.level n).prod (D₂.level n)
        twoCat := fun {_ _} hmn ↦ (D₁.twoCat hmn).prod (D₂.twoCat hmn) } := rfl

/-- Level-`n` single-sorted $1$-category of `D₁.prod D₂`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.prod_level {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) (n : ℕ) :
    (D₁.prod D₂).level n = (D₁.level n).prod (D₂.level n) := rfl

/-- Level-`n` source map in `D₁.prod D₂`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.prod_src {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) (n : ℕ) (x : C₁ × C₂) :
    (D₁.prod D₂).src n x = (D₁.src n x.1, D₂.src n x.2) := rfl

/-- Level-`n` target map in `D₁.prod D₂`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.prod_tgt {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) (n : ℕ) (x : C₁ × C₂) :
    (D₁.prod D₂).tgt n x = (D₁.tgt n x.1, D₂.tgt n x.2) := rfl

/-- Level-`n` partial composition in `D₁.prod D₂`. -/
@[simp, grind =] lemma StreetOmegaPlusCat.prod_comp {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) (n : ℕ) (a b : C₁ × C₂)
    (h : (D₁.prod D₂).src n a = (D₁.prod D₂).tgt n b) :
    (D₁.prod D₂).comp n a b h =
      (D₁.comp n a.1 b.1 (congrArg _root_.Prod.fst h),
       D₂.comp n a.2 b.2 (congrArg _root_.Prod.snd h)) := rfl

/-- A pair `x : C₁ × C₂` is an $n$-cell of `D₁.prod D₂` if and only if `x.1` is an $n$-cell of
`D₁` and `x.2` is an $n$-cell of `D₂`. -/
@[grind =]
lemma StreetOmegaPlusCat.isNCell_prod_iff {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) (n : ℕ) (x : C₁ × C₂) :
    (D₁.prod D₂).IsNCell n x ↔ D₁.IsNCell n x.1 ∧ D₂.IsNCell n x.2 := by
  simp only [StreetOmegaPlusCat.isNCell_iff, StreetOmegaPlusCat.prod_src, Prod.ext_iff]

/-- A pair `x : C₁ × C₂` is a finite-dimensional cell of `D₁.prod D₂` if and only if `x.1` is a
finite-dimensional cell of `D₁` and `x.2` is a finite-dimensional cell of `D₂`. -/
@[grind =]
lemma StreetOmegaPlusCat.isCell_prod_iff {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) (x : C₁ × C₂) :
    (D₁.prod D₂).IsCell x ↔ D₁.IsCell x.1 ∧ D₂.IsCell x.2 := by
  rw [StreetOmegaPlusCat.isCell_iff, StreetOmegaPlusCat.isCell_iff,
    StreetOmegaPlusCat.isCell_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [StreetOmegaPlusCat.isNCell_prod_iff] at hn
    exact ⟨⟨n, hn.1⟩, ⟨n, hn.2⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨max m n, ?_⟩
    rw [StreetOmegaPlusCat.isNCell_prod_iff]
    exact ⟨D₁.isNCell_mono (le_max_left m n) hm, D₂.isNCell_mono (le_max_right m n) hn⟩

/-- Componentwise binary product of two single-sorted strict $\omega$-categories is a
single-sorted strict $\omega$-category. -/
lemma IsOmegaCat.prod {C₁ C₂ : Type*} {D₁ : StreetOmegaPlusCat C₁}
    {D₂ : StreetOmegaPlusCat C₂} (h₁ : IsOmegaCat D₁) (h₂ : IsOmegaCat D₂) :
    IsOmegaCat (D₁.prod D₂) :=
  ⟨fun x ↦ (StreetOmegaPlusCat.isCell_prod_iff D₁ D₂ x).mpr ⟨h₁.isCell x.1, h₂.isCell x.2⟩⟩

/-- Componentwise binary product of two strict $\omega$-categories is a strict
$\omega$-category. -/
instance instIsOmegaCatProd {C₁ C₂ : Type*} {D₁ : StreetOmegaPlusCat C₁}
    {D₂ : StreetOmegaPlusCat C₂} [h₁ : IsOmegaCat D₁] [h₂ : IsOmegaCat D₂] :
    IsOmegaCat (D₁.prod D₂) :=
  h₁.prod h₂

/-- Componentwise binary product of two single-sorted strict $n$-categories is a
single-sorted strict $n$-category. -/
lemma IsStrictNCat.prod {n : ℕ} {C₁ C₂ : Type*} {D₁ : StreetOmegaPlusCat C₁}
    {D₂ : StreetOmegaPlusCat C₂} (h₁ : IsStrictNCat n D₁) (h₂ : IsStrictNCat n D₂) :
    IsStrictNCat n (D₁.prod D₂) :=
  ⟨fun x ↦ (StreetOmegaPlusCat.isNCell_prod_iff D₁ D₂ n x).mpr ⟨h₁.isNCell x.1, h₂.isNCell x.2⟩⟩

/-- Componentwise binary product of two strict $n$-categories is a strict $n$-category. -/
instance instIsStrictNCatProd {n : ℕ} {C₁ C₂ : Type*} {D₁ : StreetOmegaPlusCat C₁}
    {D₂ : StreetOmegaPlusCat C₂} [h₁ : IsStrictNCat n D₁] [h₂ : IsStrictNCat n D₂] :
    IsStrictNCat n (D₁.prod D₂) :=
  h₁.prod h₂

/-- First coordinate projection `Prod.fst : C₁ × C₂ → C₁` is an $\omega^+$-functor from
`D₁.prod D₂` to `D₁`. -/
lemma isOmegaPlusFunctor_fst {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) :
    IsOmegaPlusFunctor (D₁.prod D₂) D₁ _root_.Prod.fst := by
  rw [isOmegaPlusFunctor_iff]
  intro n
  rw [isStreetOneFunctor_iff]
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ ⟨congrArg _root_.Prod.fst h, rfl⟩⟩

/-- Second coordinate projection `Prod.snd : C₁ × C₂ → C₂` is an $\omega^+$-functor from
`D₁.prod D₂` to `D₂`. -/
lemma isOmegaPlusFunctor_snd {C₁ C₂ : Type*} (D₁ : StreetOmegaPlusCat C₁)
    (D₂ : StreetOmegaPlusCat C₂) :
    IsOmegaPlusFunctor (D₁.prod D₂) D₂ _root_.Prod.snd := by
  rw [isOmegaPlusFunctor_iff]
  intro n
  rw [isStreetOneFunctor_iff]
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ ⟨congrArg _root_.Prod.snd h, rfl⟩⟩

/-- Pairing `x ↦ (f x, g x)` of two $\omega^+$-functors `f : E → C₁` and `g : E → C₂` is an
$\omega^+$-functor into `D₁.prod D₂`. -/
lemma isOmegaPlusFunctor_prodMk {E C₁ C₂ : Type*} {D : StreetOmegaPlusCat E}
    {D₁ : StreetOmegaPlusCat C₁} {D₂ : StreetOmegaPlusCat C₂} {f : E → C₁} {g : E → C₂}
    (hf : IsOmegaPlusFunctor D D₁ f) (hg : IsOmegaPlusFunctor D D₂ g) :
    IsOmegaPlusFunctor D (D₁.prod D₂) (fun x ↦ (f x, g x)) := by
  rw [isOmegaPlusFunctor_iff]
  intro n
  rw [isStreetOneFunctor_iff]
  refine ⟨fun x ↦ Prod.ext (hf.map_src n x) (hg.map_src n x),
    fun x ↦ Prod.ext (hf.map_tgt n x) (hg.map_tgt n x), fun a b h ↦ ?_⟩
  obtain ⟨h₁, he₁⟩ := hf.exists_map_comp n h
  obtain ⟨h₂, he₂⟩ := hg.exists_map_comp n h
  exact ⟨Prod.ext h₁ h₂, Prod.ext he₁ he₂⟩

end CategoryTheory

end UnbundledProducts

section BundledFiniteProducts

namespace CategoryTheory

open Limits MonoidalCategory

universe u

namespace OmegaPlusCat

/-- Chosen terminal object in `OmegaPlusCat.{u}` on `PUnit.{u + 1}` equipped with discrete
operations. -/
def chosenTerminal : OmegaPlusCat.{u} :=
  OmegaPlusCat.of PUnit.{u + 1} (StreetOmegaPlusCat.discrete PUnit.{u + 1})

/-- Unfolding equation for `OmegaPlusCat.chosenTerminal`. -/
lemma chosenTerminal_def :
    chosenTerminal.{u} =
      OmegaPlusCat.of PUnit.{u + 1} (StreetOmegaPlusCat.discrete PUnit.{u + 1}) := rfl

/-- Underlying carrier type of `OmegaPlusCat.chosenTerminal`. -/
@[simp, grind =] lemma chosenTerminal_carrier : chosenTerminal.{u}.Carrier = PUnit.{u + 1} := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `OmegaPlusCat.chosenTerminal`. -/
@[simp, grind =] lemma chosenTerminal_str :
    chosenTerminal.{u}.str = StreetOmegaPlusCat.discrete PUnit.{u + 1} := rfl

/-- `OmegaPlusCat.chosenTerminal` is terminal in `OmegaPlusCat.{u}`. -/
def chosenTerminalIsTerminal : IsTerminal chosenTerminal.{u} :=
  IsTerminal.ofUniqueHom
    (fun X ↦ Hom.mk' (fun _ ↦ PUnit.unit)
      ((isOmegaPlusFunctor_iff X.str chosenTerminal.str _).mpr fun _ ↦
        (isStreetOneFunctor_iff _ _ _).mpr
          ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩))
    (fun _ _ ↦ Hom.ext_fn (funext fun _ ↦ rfl))

/-- Unfolding equation for `OmegaPlusCat.chosenTerminalIsTerminal`. -/
lemma chosenTerminalIsTerminal_def :
    chosenTerminalIsTerminal.{u} =
      IsTerminal.ofUniqueHom
        (fun X ↦ Hom.mk' (fun _ ↦ PUnit.unit)
          ((isOmegaPlusFunctor_iff X.str chosenTerminal.str _).mpr fun _ ↦
            (isStreetOneFunctor_iff _ _ _).mpr
              ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩))
        (fun _ _ ↦ Hom.ext_fn (funext fun _ ↦ rfl)) := rfl

/-- Underlying function of the unique morphism to `OmegaPlusCat.chosenTerminal`. -/
@[simp, grind =] lemma chosenTerminalIsTerminal_from_fn (X : OmegaPlusCat.{u}) (x : X) :
    (chosenTerminalIsTerminal.from X).fn x = PUnit.unit := rfl

/-- Chosen binary product object `X × Y` in `OmegaPlusCat.{u}`. -/
def prodObj (X Y : OmegaPlusCat.{u}) : OmegaPlusCat.{u} :=
  OmegaPlusCat.of (X × Y) (X.str.prod Y.str)

/-- Unfolding equation for `OmegaPlusCat.prodObj`. -/
lemma prodObj_def (X Y : OmegaPlusCat.{u}) :
    prodObj X Y = OmegaPlusCat.of (X × Y) (X.str.prod Y.str) := rfl

/-- Underlying carrier type of `OmegaPlusCat.prodObj X Y`. -/
@[simp] lemma prodObj_carrier (X Y : OmegaPlusCat.{u}) : (prodObj X Y).Carrier = (X × Y) := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `OmegaPlusCat.prodObj X Y`. -/
@[simp, grind =] lemma prodObj_str (X Y : OmegaPlusCat.{u}) :
    (prodObj X Y).str = X.str.prod Y.str := rfl

/-- First coordinate projection `prodObj X Y ⟶ X` in `OmegaPlusCat.{u}`. -/
def prodFst (X Y : OmegaPlusCat.{u}) : prodObj X Y ⟶ X :=
  Hom.mk' _root_.Prod.fst (isOmegaPlusFunctor_fst X.str Y.str)

/-- Unfolding equation for `OmegaPlusCat.prodFst`. -/
lemma prodFst_def (X Y : OmegaPlusCat.{u}) :
    prodFst X Y = Hom.mk' (X := prodObj X Y) (Y := X) _root_.Prod.fst
      (isOmegaPlusFunctor_fst X.str Y.str) := rfl

/-- Second coordinate projection `prodObj X Y ⟶ Y` in `OmegaPlusCat.{u}`. -/
def prodSnd (X Y : OmegaPlusCat.{u}) : prodObj X Y ⟶ Y :=
  Hom.mk' _root_.Prod.snd (isOmegaPlusFunctor_snd X.str Y.str)

/-- Unfolding equation for `OmegaPlusCat.prodSnd`. -/
lemma prodSnd_def (X Y : OmegaPlusCat.{u}) :
    prodSnd X Y = Hom.mk' (X := prodObj X Y) (Y := Y) _root_.Prod.snd
      (isOmegaPlusFunctor_snd X.str Y.str) := rfl

/-- Pairing morphism `Z ⟶ prodObj X Y` of two $\omega^+$-functors `F : Z ⟶ X` and `G : Z ⟶ Y`. -/
def prodLift {Z X Y : OmegaPlusCat.{u}} (F : Z ⟶ X) (G : Z ⟶ Y) : Z ⟶ prodObj X Y :=
  Hom.mk' (fun z ↦ (F.fn z, G.fn z)) (isOmegaPlusFunctor_prodMk F.isFunctor G.isFunctor)

/-- Unfolding equation for `OmegaPlusCat.prodLift`. -/
lemma prodLift_def {Z X Y : OmegaPlusCat.{u}} (F : Z ⟶ X) (G : Z ⟶ Y) :
    prodLift F G = Hom.mk' (X := Z) (Y := prodObj X Y) (fun z ↦ (F.fn z, G.fn z))
      (isOmegaPlusFunctor_prodMk F.isFunctor G.isFunctor) := rfl

/-- Underlying function of `OmegaPlusCat.prodFst`. -/
@[simp, grind =] lemma prodFst_fn (X Y : OmegaPlusCat.{u}) :
    (prodFst X Y).fn = _root_.Prod.fst := rfl

/-- Underlying function of `OmegaPlusCat.prodSnd`. -/
@[simp, grind =] lemma prodSnd_fn (X Y : OmegaPlusCat.{u}) :
    (prodSnd X Y).fn = _root_.Prod.snd := rfl

/-- Underlying function of `OmegaPlusCat.prodLift`. -/
@[simp, grind =] lemma prodLift_fn {Z X Y : OmegaPlusCat.{u}} (F : Z ⟶ X) (G : Z ⟶ Y) (z : Z) :
    (prodLift F G).fn z = (F.fn z, G.fn z) := rfl

/-- Chosen binary product cone for `X, Y : OmegaPlusCat.{u}`. -/
def prodCone (X Y : OmegaPlusCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := prodObj X Y) (prodFst X Y) (prodSnd X Y)

/-- Unfolding equation for `OmegaPlusCat.prodCone`. -/
lemma prodCone_def (X Y : OmegaPlusCat.{u}) :
    prodCone X Y = BinaryFan.mk (P := prodObj X Y) (prodFst X Y) (prodSnd X Y) := rfl

/-- Cone point of `OmegaPlusCat.prodCone X Y`. -/
@[simp, grind =] lemma prodCone_pt (X Y : OmegaPlusCat.{u}) : (prodCone X Y).pt = prodObj X Y := rfl

/-- First projection of `OmegaPlusCat.prodCone X Y`. -/
@[simp, grind =] lemma prodCone_fst (X Y : OmegaPlusCat.{u}) :
    (prodCone X Y).fst = prodFst X Y := rfl

/-- Second projection of `OmegaPlusCat.prodCone X Y`. -/
@[simp, grind =] lemma prodCone_snd (X Y : OmegaPlusCat.{u}) :
    (prodCone X Y).snd = prodSnd X Y := rfl

/-- `prodCone X Y` is a limit cone in `OmegaPlusCat.{u}`. -/
def isLimitProdCone (X Y : OmegaPlusCat.{u}) : IsLimit (prodCone X Y) :=
  BinaryFan.isLimitMk
    (fun S ↦ prodLift S.fst S.snd)
    (fun _ ↦ Hom.ext_fn rfl)
    (fun _ ↦ Hom.ext_fn rfl)
    (fun _ _ h₁ h₂ ↦ Hom.ext_fn (funext fun z ↦
      Prod.ext (congrFun (congrArg Hom.fn h₁) z) (congrFun (congrArg Hom.fn h₂) z)))

/-- Unfolding equation for `OmegaPlusCat.isLimitProdCone`. -/
lemma isLimitProdCone_def (X Y : OmegaPlusCat.{u}) :
    isLimitProdCone X Y =
      (BinaryFan.isLimitMk
        (fun S ↦ prodLift S.fst S.snd)
        (fun _ ↦ Hom.ext_fn rfl)
        (fun _ ↦ Hom.ext_fn rfl)
        (fun _ _ h₁ h₂ ↦ Hom.ext_fn (funext fun z ↦
          Prod.ext (congrFun (congrArg Hom.fn h₁) z) (congrFun (congrArg Hom.fn h₂) z))) :
        IsLimit (prodCone X Y)) := rfl

/-- Lift morphism of `OmegaPlusCat.isLimitProdCone`. -/
@[simp, grind =] lemma isLimitProdCone_lift (X Y : OmegaPlusCat.{u}) (S : BinaryFan X Y) :
    (isLimitProdCone X Y).lift S = prodLift S.fst S.snd := rfl

/-- Cartesian monoidal structure on `OmegaPlusCat.{u}` induced by chosen finite products. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory OmegaPlusCat.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨_, chosenTerminalIsTerminal⟩
    (fun X Y ↦ { cone := prodCone X Y, isLimit := isLimitProdCone X Y })

/-- Symmetric braiding on `OmegaPlusCat.{u}` induced by its cartesian monoidal structure. -/
instance instBraidedCategory : BraidedCategory OmegaPlusCat.{u} :=
  .ofCartesianMonoidalCategory

/-- The monoidal tensor product `X ⊗ Y` in `OmegaPlusCat.{u}` coincides with `prodObj X Y`. -/
lemma tensorObj_def (X Y : OmegaPlusCat.{u}) : (X ⊗ Y) = prodObj X Y := rfl

/-- Underlying function of the tensor product `f ⊗ₘ g` in `OmegaPlusCat.{u}`. -/
@[simp, grind =] lemma tensorHom_fn {X₁ Y₁ X₂ Y₂ : OmegaPlusCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : X₁ × X₂) : (f ⊗ₘ g).fn p = (f.fn p.1, g.fn p.2) := rfl

/-- Underlying function of left whiskering `X ◁ g` in `OmegaPlusCat.{u}`. -/
@[simp, grind =] lemma whiskerLeft_fn (X : OmegaPlusCat.{u}) {Y₁ Y₂ : OmegaPlusCat.{u}}
    (g : Y₁ ⟶ Y₂) (p : X × Y₁) : (X ◁ g).fn p = (p.1, g.fn p.2) := rfl

/-- Underlying function of right whiskering `f ▷ Y` in `OmegaPlusCat.{u}`. -/
@[simp, grind =] lemma whiskerRight_fn {X₁ X₂ : OmegaPlusCat.{u}} (f : X₁ ⟶ X₂)
    (Y : OmegaPlusCat.{u}) (p : X₁ × Y) : (f ▷ Y).fn p = (f.fn p.1, p.2) := rfl

end OmegaPlusCat

namespace OmegaCat

/-- Chosen terminal object in `OmegaCat.{u}` on `PUnit.{u + 1}` equipped with discrete
operations. -/
def chosenTerminal : OmegaCat.{u} :=
  OmegaCat.of PUnit.{u + 1} (StreetOmegaPlusCat.discrete PUnit.{u + 1})

/-- Unfolding equation for `OmegaCat.chosenTerminal`. -/
lemma chosenTerminal_def :
    chosenTerminal.{u} =
      OmegaCat.of PUnit.{u + 1} (StreetOmegaPlusCat.discrete PUnit.{u + 1}) := rfl

/-- Underlying carrier type of `OmegaCat.chosenTerminal`. -/
@[simp, grind =] lemma chosenTerminal_carrier : chosenTerminal.{u}.Carrier = PUnit.{u + 1} := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `OmegaCat.chosenTerminal`. -/
@[simp, grind =] lemma chosenTerminal_str :
    chosenTerminal.{u}.str = StreetOmegaPlusCat.discrete PUnit.{u + 1} := rfl

/-- `OmegaCat.chosenTerminal` maps to `OmegaPlusCat.chosenTerminal` under `toOmegaPlusCat`. -/
@[simp, grind =] lemma chosenTerminal_toOmegaPlusCat :
    chosenTerminal.{u}.toOmegaPlusCat = OmegaPlusCat.chosenTerminal.{u} := rfl

/-- `OmegaCat.chosenTerminal` is terminal in `OmegaCat.{u}`. -/
def chosenTerminalIsTerminal : IsTerminal chosenTerminal.{u} :=
  IsTerminal.ofUniqueHom
    (fun X ↦ OmegaPlusCat.chosenTerminalIsTerminal.from X.toOmegaPlusCat)
    (fun _ _ ↦ OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ rfl))

/-- Unfolding equation for `OmegaCat.chosenTerminalIsTerminal`. -/
lemma chosenTerminalIsTerminal_def :
    chosenTerminalIsTerminal.{u} =
      IsTerminal.ofUniqueHom
        (fun X ↦ OmegaPlusCat.chosenTerminalIsTerminal.from X.toOmegaPlusCat)
        (fun _ _ ↦ OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ rfl)) := rfl

/-- Underlying function of the unique morphism to `OmegaCat.chosenTerminal`. -/
@[simp, grind =] lemma chosenTerminalIsTerminal_from_fn (X : OmegaCat.{u}) (x : X) :
    (chosenTerminalIsTerminal.from X).fn x = PUnit.unit := rfl

/-- Chosen binary product object `X × Y` in `OmegaCat.{u}`. -/
def prodObj (X Y : OmegaCat.{u}) : OmegaCat.{u} :=
  OmegaCat.of (X × Y) (X.str.prod Y.str)

/-- Unfolding equation for `OmegaCat.prodObj`. -/
lemma prodObj_def (X Y : OmegaCat.{u}) :
    prodObj X Y = OmegaCat.of (X × Y) (X.str.prod Y.str) := rfl

/-- Underlying carrier type of `OmegaCat.prodObj X Y`. -/
@[simp] lemma prodObj_carrier (X Y : OmegaCat.{u}) : (prodObj X Y).Carrier = (X × Y) := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `OmegaCat.prodObj X Y`. -/
@[simp, grind =] lemma prodObj_str (X Y : OmegaCat.{u}) :
    (prodObj X Y).str = X.str.prod Y.str := rfl

/-- `OmegaCat.prodObj X Y` maps to `OmegaPlusCat.prodObj` under `toOmegaPlusCat`. -/
@[simp, grind =] lemma prodObj_toOmegaPlusCat (X Y : OmegaCat.{u}) :
    (prodObj X Y).toOmegaPlusCat = OmegaPlusCat.prodObj X.toOmegaPlusCat Y.toOmegaPlusCat := rfl

/-- Chosen binary product cone for `X, Y : OmegaCat.{u}`. -/
def prodCone (X Y : OmegaCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := prodObj X Y)
    (OmegaPlusCat.prodFst X.toOmegaPlusCat Y.toOmegaPlusCat)
    (OmegaPlusCat.prodSnd X.toOmegaPlusCat Y.toOmegaPlusCat)

/-- Unfolding equation for `OmegaCat.prodCone`. -/
lemma prodCone_def (X Y : OmegaCat.{u}) :
    prodCone X Y =
      BinaryFan.mk (P := prodObj X Y)
        (OmegaPlusCat.prodFst X.toOmegaPlusCat Y.toOmegaPlusCat)
        (OmegaPlusCat.prodSnd X.toOmegaPlusCat Y.toOmegaPlusCat) := rfl

/-- Cone point of `OmegaCat.prodCone X Y`. -/
@[simp, grind =] lemma prodCone_pt (X Y : OmegaCat.{u}) : (prodCone X Y).pt = prodObj X Y := rfl

/-- First projection of `OmegaCat.prodCone X Y`. -/
@[simp, grind =] lemma prodCone_fst (X Y : OmegaCat.{u}) :
    (prodCone X Y).fst = OmegaPlusCat.prodFst X.toOmegaPlusCat Y.toOmegaPlusCat := rfl

/-- Second projection of `OmegaCat.prodCone X Y`. -/
@[simp, grind =] lemma prodCone_snd (X Y : OmegaCat.{u}) :
    (prodCone X Y).snd = OmegaPlusCat.prodSnd X.toOmegaPlusCat Y.toOmegaPlusCat := rfl

/-- `prodCone X Y` is a limit cone in `OmegaCat.{u}`. -/
def isLimitProdCone (X Y : OmegaCat.{u}) : IsLimit (prodCone X Y) :=
  BinaryFan.isLimitMk
    (fun S ↦ OmegaPlusCat.prodLift S.fst S.snd)
    (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
    (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
    (fun _ _ h₁ h₂ ↦ OmegaPlusCat.Hom.ext_fn (funext fun z ↦
      Prod.ext (congrFun (congrArg OmegaPlusCat.Hom.fn h₁) z)
        (congrFun (congrArg OmegaPlusCat.Hom.fn h₂) z)))

/-- Unfolding equation for `OmegaCat.isLimitProdCone`. -/
lemma isLimitProdCone_def (X Y : OmegaCat.{u}) :
    isLimitProdCone X Y =
      (BinaryFan.isLimitMk
        (fun S ↦ OmegaPlusCat.prodLift S.fst S.snd)
        (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
        (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
        (fun _ _ h₁ h₂ ↦ OmegaPlusCat.Hom.ext_fn (funext fun z ↦
          Prod.ext (congrFun (congrArg OmegaPlusCat.Hom.fn h₁) z)
            (congrFun (congrArg OmegaPlusCat.Hom.fn h₂) z))) :
        IsLimit (prodCone X Y)) := rfl

/-- Lift morphism of `OmegaCat.isLimitProdCone`. -/
@[simp, grind =] lemma isLimitProdCone_lift (X Y : OmegaCat.{u}) (S : BinaryFan X Y) :
    (isLimitProdCone X Y).lift S = OmegaPlusCat.prodLift S.fst S.snd := rfl

/-- Cartesian monoidal structure on `OmegaCat.{u}` induced by chosen finite products. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory OmegaCat.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨_, chosenTerminalIsTerminal⟩
    (fun X Y ↦ { cone := prodCone X Y, isLimit := isLimitProdCone X Y })

/-- Symmetric braiding on `OmegaCat.{u}` induced by its cartesian monoidal structure. -/
instance instBraidedCategory : BraidedCategory OmegaCat.{u} :=
  .ofCartesianMonoidalCategory

end OmegaCat

namespace StrictNCat

/-- Chosen terminal object in `StrictNCat.{u} n` on `PUnit.{u + 1}` equipped with discrete
operations. -/
def chosenTerminal (n : ℕ) : StrictNCat.{u} n :=
  @StrictNCat.of.{u} n PUnit.{u + 1} (StreetOmegaPlusCat.discrete PUnit.{u + 1})
    (IsStrictNCat.mono (Nat.zero_le n) inferInstance)

/-- Unfolding equation for `StrictNCat.chosenTerminal`. -/
lemma chosenTerminal_def (n : ℕ) :
    chosenTerminal.{u} n =
      @StrictNCat.of.{u} n PUnit.{u + 1} (StreetOmegaPlusCat.discrete PUnit.{u + 1})
        (IsStrictNCat.mono (Nat.zero_le n) inferInstance) := rfl

/-- Underlying carrier type of `StrictNCat.chosenTerminal n`. -/
@[simp, grind =] lemma chosenTerminal_carrier (n : ℕ) :
    (chosenTerminal.{u} n).Carrier = PUnit.{u + 1} := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `StrictNCat.chosenTerminal n`. -/
@[simp, grind =] lemma chosenTerminal_str (n : ℕ) :
    (chosenTerminal.{u} n).str = StreetOmegaPlusCat.discrete PUnit.{u + 1} := rfl

/-- `StrictNCat.chosenTerminal n` maps to `OmegaCat.chosenTerminal` under `toOmegaCat`. -/
@[simp, grind =] lemma chosenTerminal_toOmegaCat (n : ℕ) :
    (chosenTerminal.{u} n).toOmegaCat = OmegaCat.chosenTerminal.{u} := rfl

/-- `StrictNCat.chosenTerminal n` maps to `OmegaPlusCat.chosenTerminal` under `toOmegaPlusCat`. -/
@[simp, grind =] lemma chosenTerminal_toOmegaPlusCat (n : ℕ) :
    (chosenTerminal.{u} n).toOmegaPlusCat = OmegaPlusCat.chosenTerminal.{u} := rfl

/-- `StrictNCat.chosenTerminal n` is terminal in `StrictNCat.{u} n`. -/
def chosenTerminalIsTerminal (n : ℕ) : IsTerminal (chosenTerminal.{u} n) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ OmegaPlusCat.chosenTerminalIsTerminal.from X.toOmegaPlusCat)
    (fun _ _ ↦ OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ rfl))

/-- Unfolding equation for `StrictNCat.chosenTerminalIsTerminal`. -/
lemma chosenTerminalIsTerminal_def (n : ℕ) :
    chosenTerminalIsTerminal.{u} n =
      IsTerminal.ofUniqueHom
        (fun X ↦ OmegaPlusCat.chosenTerminalIsTerminal.from X.toOmegaPlusCat)
        (fun _ _ ↦ OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ rfl)) := rfl

/-- Underlying function of the unique morphism to `StrictNCat.chosenTerminal n`. -/
@[simp, grind =] lemma chosenTerminalIsTerminal_from_fn (n : ℕ) (X : StrictNCat.{u} n) (x : X) :
    ((chosenTerminalIsTerminal n).from X).fn x = PUnit.unit := rfl

/-- Chosen binary product object `X × Y` in `StrictNCat.{u} n`. -/
def prodObj {n : ℕ} (X Y : StrictNCat.{u} n) : StrictNCat.{u} n :=
  StrictNCat.of n (X × Y) (X.str.prod Y.str)

/-- Unfolding equation for `StrictNCat.prodObj`. -/
lemma prodObj_def {n : ℕ} (X Y : StrictNCat.{u} n) :
    prodObj X Y = StrictNCat.of n (X × Y) (X.str.prod Y.str) := rfl

/-- Underlying carrier type of `StrictNCat.prodObj X Y`. -/
@[simp] lemma prodObj_carrier {n : ℕ} (X Y : StrictNCat.{u} n) :
    (prodObj X Y).Carrier = (X × Y) := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `StrictNCat.prodObj X Y`. -/
@[simp, grind =] lemma prodObj_str {n : ℕ} (X Y : StrictNCat.{u} n) :
    (prodObj X Y).str = X.str.prod Y.str := rfl

/-- `StrictNCat.prodObj X Y` maps to `OmegaCat.prodObj` under `toOmegaCat`. -/
@[simp, grind =] lemma prodObj_toOmegaCat {n : ℕ} (X Y : StrictNCat.{u} n) :
    (prodObj X Y).toOmegaCat = OmegaCat.prodObj X.toOmegaCat Y.toOmegaCat := rfl

/-- `StrictNCat.prodObj X Y` maps to `OmegaPlusCat.prodObj` under `toOmegaPlusCat`. -/
@[simp, grind =] lemma prodObj_toOmegaPlusCat {n : ℕ} (X Y : StrictNCat.{u} n) :
    (prodObj X Y).toOmegaPlusCat = OmegaPlusCat.prodObj X.toOmegaPlusCat Y.toOmegaPlusCat := rfl

/-- Chosen binary product cone for `X, Y : StrictNCat.{u} n`. -/
def prodCone {n : ℕ} (X Y : StrictNCat.{u} n) : BinaryFan X Y :=
  BinaryFan.mk (P := prodObj X Y)
    (OmegaPlusCat.prodFst X.toOmegaPlusCat Y.toOmegaPlusCat)
    (OmegaPlusCat.prodSnd X.toOmegaPlusCat Y.toOmegaPlusCat)

/-- Unfolding equation for `StrictNCat.prodCone`. -/
lemma prodCone_def {n : ℕ} (X Y : StrictNCat.{u} n) :
    prodCone X Y =
      BinaryFan.mk (P := prodObj X Y)
        (OmegaPlusCat.prodFst X.toOmegaPlusCat Y.toOmegaPlusCat)
        (OmegaPlusCat.prodSnd X.toOmegaPlusCat Y.toOmegaPlusCat) := rfl

/-- Cone point of `StrictNCat.prodCone X Y`. -/
@[simp, grind =] lemma prodCone_pt {n : ℕ} (X Y : StrictNCat.{u} n) :
    (prodCone X Y).pt = prodObj X Y := rfl

/-- First projection of `StrictNCat.prodCone X Y`. -/
@[simp, grind =] lemma prodCone_fst {n : ℕ} (X Y : StrictNCat.{u} n) :
    (prodCone X Y).fst = OmegaPlusCat.prodFst X.toOmegaPlusCat Y.toOmegaPlusCat := rfl

/-- Second projection of `StrictNCat.prodCone X Y`. -/
@[simp, grind =] lemma prodCone_snd {n : ℕ} (X Y : StrictNCat.{u} n) :
    (prodCone X Y).snd = OmegaPlusCat.prodSnd X.toOmegaPlusCat Y.toOmegaPlusCat := rfl

/-- `prodCone X Y` is a limit cone in `StrictNCat.{u} n`. -/
def isLimitProdCone {n : ℕ} (X Y : StrictNCat.{u} n) : IsLimit (prodCone X Y) :=
  BinaryFan.isLimitMk
    (fun S ↦ OmegaPlusCat.prodLift S.fst S.snd)
    (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
    (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
    (fun _ _ h₁ h₂ ↦ OmegaPlusCat.Hom.ext_fn (funext fun z ↦
      Prod.ext (congrFun (congrArg OmegaPlusCat.Hom.fn h₁) z)
        (congrFun (congrArg OmegaPlusCat.Hom.fn h₂) z)))

/-- Unfolding equation for `StrictNCat.isLimitProdCone`. -/
lemma isLimitProdCone_def {n : ℕ} (X Y : StrictNCat.{u} n) :
    isLimitProdCone X Y =
      (BinaryFan.isLimitMk
        (fun S ↦ OmegaPlusCat.prodLift S.fst S.snd)
        (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
        (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
        (fun _ _ h₁ h₂ ↦ OmegaPlusCat.Hom.ext_fn (funext fun z ↦
          Prod.ext (congrFun (congrArg OmegaPlusCat.Hom.fn h₁) z)
            (congrFun (congrArg OmegaPlusCat.Hom.fn h₂) z))) :
        IsLimit (prodCone X Y)) := rfl

/-- Lift morphism of `StrictNCat.isLimitProdCone`. -/
@[simp, grind =] lemma isLimitProdCone_lift {n : ℕ} (X Y : StrictNCat.{u} n) (S : BinaryFan X Y) :
    (isLimitProdCone X Y).lift S = OmegaPlusCat.prodLift S.fst S.snd := rfl

/-- Cartesian monoidal structure on `StrictNCat.{u} n` induced by chosen finite products. -/
instance instCartesianMonoidalCategory (n : ℕ) : CartesianMonoidalCategory (StrictNCat.{u} n) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨_, chosenTerminalIsTerminal n⟩
    (fun X Y ↦ { cone := prodCone X Y, isLimit := isLimitProdCone X Y })

/-- Symmetric braiding on `StrictNCat.{u} n` induced by its cartesian monoidal structure. -/
instance instBraidedCategory (n : ℕ) : BraidedCategory (StrictNCat.{u} n) :=
  .ofCartesianMonoidalCategory

end StrictNCat

end CategoryTheory

end BundledFiniteProducts
