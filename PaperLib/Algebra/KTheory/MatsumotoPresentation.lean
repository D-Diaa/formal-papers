module

public import PaperLib.Algebra.KTheory.SteinbergSymbol
public import PaperLib.Algebra.KTheory.MilnorSymbol
public import PaperLib.Algebra.KTheory.BruhatCocycle

/-!
# Matsumoto's Presentation of `K₂` of a Field, Central Extensions, and Vanishing over Finite Fields

Over an arbitrary field `F`, **Matsumoto's presentation theorem** (H. Matsumoto, *Ann. Sci. Éc.
Norm. Supér.* (4) 2 (1969), 1–62; J. Milnor, *Introduction to Algebraic K-Theory*, Annals of
Mathematics Studies 72, Princeton University Press, 1971, Theorems 11.1 and 12.1) identifies
Milnor's algebraic `K₂` group `PaperLib.Algebra.KTheory.AlgebraicK2 F = ker(St(F) → GL(F))`
canonically with the
universal Steinberg symbol group `Algebra.KTheory.SteinbergSymbolGroup F`, i.e., with the quotient
of the free abelian group `ℤ[Fˣ × Fˣ]` by bimultiplicativity and the Steinberg relation
`[u, 1 - u]` for `u ∈ Fˣ \ {1}`.

Building on `SteinbergSymbol`, `MilnorSymbol`, and `BruhatCocycle`, this module establishes:

1. **Matsumoto's Presentation Theorem & Universal Property of `K₂(F)`**: `milnorSym` is a Steinberg
   symbol (`isSteinbergSymbol_milnorSym`), inducing the surjective comparison homomorphism
   `matsumotoHom F : SteinbergSymbolGroup F →* AlgebraicK2 F` with inverse `matsumotoInv F` from
   Bruhat cocycle descent, packaged as `matsumotoEquiv F : SteinbergSymbolGroup F ≃* AlgebraicK2 F`.
   We derive the universal property `k2SymbolLiftEquiv` classifying `A`-valued Steinberg symbols by
   homomorphisms `AlgebraicK2 F →* A` and prove the classical generator-and-relation kernel theorem
   `ker_freeAbelianLift_milnorSym_eq_steinbergRelSubgroup`.
2. **Functoriality, Field Automorphisms, & Steinberg's Finite-Field Theorem**: naturality of
   `matsumotoHom` and `matsumotoInv` under field homomorphisms, the automorphism isomorphism
   `algebraicK2EquivOfRingEquiv`, vanishing of `K₂(F)` for every finite field `F`
   (`subsingleton_algebraicK2_of_finite`), triviality of `ker(toStableGL F)` and `Z(St(F))`, and
   injectivity of `SteinbergGroup.toStableGL F` over finite fields
   (`injective_toStableGL_of_finite`, Milnor Corollary 9.9).
3. **Perfectness & Central Extension Theory of `SteinbergGroup R` (Milnor §5)**: perfection of
   `SteinbergGroup R` (`commutator_steinbergGroup_eq_top`) and `StableElementarySubgroup R`
   (`commutator_stableElementarySubgroup_eq_top`), the central extension predicate
   `IsCentralGroupExtension` witnessed by `(SteinbergGroup.toStableGL R).rangeRestrict`,
   uniqueness of morphisms from `SteinbergGroup R` into central extensions
   (`steinbergGroup_hom_ext_of_central`), and the finite-field isomorphism
   `steinbergGroupEquivStableElementaryOfFinite : SteinbergGroup F ≃* StableElementarySubgroup F`.
4. **Archimedean Order-2 Elements in `K₂(ℝ)` and `K₂(ℚ)`, & Sharpness Obstructions**: the real
   Hilbert and rational archimedean homomorphisms `realHilbertK2Hom : AlgebraicK2 ℝ →* ℤˣ` and
   `ratArchimedeanK2Hom : AlgebraicK2 ℚ →* ℤˣ`, exact order `2` of `{-1, -1}` in `K₂(ℝ)` and
   `K₂(ℚ)` (`orderOf_milnorSym_neg_one_real`, `orderOf_milnorSym_neg_one_rat`), non-descent of the
   symmetric bimultiplicative `dyadicParityPairing` to `K₂(ℚ)`
   (`not_exists_k2_lift_dyadicParityPairing`), and non-triviality of `ker(toStableGL ℚ)`
   (`ker_toStableGL_rat_ne_bot`).

## Main declarations

* `Algebra.KTheory.isSteinbergSymbol_milnorSym`, `Algebra.KTheory.matsumotoHom`,
  `Algebra.KTheory.matsumotoHom_steinbergSym`, `Algebra.KTheory.matsumotoInv`,
  `Algebra.KTheory.matsumotoInv_milnorSym`, `Algebra.KTheory.matsumotoEquiv`,
  `Algebra.KTheory.AlgebraicK2.hom_ext`, `Algebra.KTheory.k2SymbolLift`,
  `Algebra.KTheory.k2SymbolLift_milnorSym`, `Algebra.KTheory.k2SymbolLiftEquiv`,
  `Algebra.KTheory.ker_freeAbelianLift_milnorSym_eq_steinbergRelSubgroup`.
* `Algebra.KTheory.matsumotoHom_naturality`, `Algebra.KTheory.matsumotoInv_naturality`,
  `Algebra.KTheory.algebraicK2EquivOfRingEquiv`, `Algebra.KTheory.milnorSym_eq_one_of_finite`,
  `Algebra.KTheory.subsingleton_algebraicK2_of_finite`,
  `Algebra.KTheory.ker_toStableGL_eq_bot_of_finite`,
  `Algebra.KTheory.injective_toStableGL_of_finite`.
* `Algebra.KTheory.commutator_steinbergGroup_eq_top`, `Algebra.KTheory.StableElementarySubgroup`,
  `Algebra.KTheory.commutator_stableElementarySubgroup_eq_top`,
  `Algebra.KTheory.IsCentralGroupExtension`,
  `Algebra.KTheory.isCentralGroupExtension_rangeRestrict_toStableGL`,
  `Algebra.KTheory.steinbergGroup_hom_ext_of_central`,
  `Algebra.KTheory.steinbergGroupEquivStableElementaryOfFinite`.
* `Algebra.KTheory.realHilbertK2Hom`, `Algebra.KTheory.ratArchimedeanK2Hom`,
  `Algebra.KTheory.milnorSym_neg_one_real_ne_one`,
  `Algebra.KTheory.orderOf_milnorSym_neg_one_real`,
  `Algebra.KTheory.milnorSym_neg_one_rat_ne_one`,
  `Algebra.KTheory.orderOf_milnorSym_neg_one_rat`,
  `Algebra.KTheory.not_exists_k2_lift_dyadicParityPairing`,
  `Algebra.KTheory.ker_toStableGL_rat_ne_bot`.
-/

public section

noncomputable section

open TauCeti
open PaperLib.Algebra.KTheory.IndexedSteinbergGroup (gen)
open scoped commutatorElement

namespace PaperLib.Algebra.KTheory

/-! ### 1. Matsumoto's Presentation Theorem and Universal Property of `K₂(F)` -/

section MatsumotoPresentation

/-- Over any field `F`, the Milnor symbol `milnorSym : Fˣ → Fˣ → AlgebraicK2 F` is a Steinberg
symbol. -/
theorem isSteinbergSymbol_milnorSym {F : Type*} [Field F] :
    IsSteinbergSymbol (milnorSym (R := F)) where
  map_mul_left := milnorSym_mul_left
  map_mul_right := milnorSym_mul_right
  steinberg := milnorSym_one_sub

/-- Division in the first argument of the Milnor symbol over a field:
`{u₁ / u₂, v} = {u₁, v} / {u₂, v}`. -/
@[simp]
theorem milnorSym_div_left {F : Type*} [Field F] (u₁ u₂ v : Fˣ) :
    milnorSym (u₁ / u₂) v = milnorSym u₁ v / milnorSym u₂ v :=
  isSteinbergSymbol_milnorSym.map_div_left u₁ u₂ v

/-- Division in the second argument of the Milnor symbol over a field:
`{u, v₁ / v₂} = {u, v₁} / {u, v₂}`. -/
@[simp]
theorem milnorSym_div_right {F : Type*} [Field F] (u v₁ v₂ : Fˣ) :
    milnorSym u (v₁ / v₂) = milnorSym u v₁ / milnorSym u v₂ :=
  isSteinbergSymbol_milnorSym.map_div_right u v₁ v₂

/-- Natural power law in the first argument of the Milnor symbol over a field:
`{u ^ n, v} = {u, v} ^ n`. -/
@[simp]
theorem milnorSym_pow_left {F : Type*} [Field F] (u v : Fˣ) (n : ℕ) :
    milnorSym (u ^ n) v = milnorSym u v ^ n :=
  isSteinbergSymbol_milnorSym.map_pow_left u v n

/-- Natural power law in the second argument of the Milnor symbol over a field:
`{u, v ^ n} = {u, v} ^ n`. -/
@[simp]
theorem milnorSym_pow_right {F : Type*} [Field F] (u v : Fˣ) (n : ℕ) :
    milnorSym u (v ^ n) = milnorSym u v ^ n :=
  isSteinbergSymbol_milnorSym.map_pow_right u v n

/-- Integer power law in the first argument of the Milnor symbol over a field:
`{u ^ n, v} = {u, v} ^ n`. -/
@[simp]
theorem milnorSym_zpow_left {F : Type*} [Field F] (u v : Fˣ) (n : ℤ) :
    milnorSym (u ^ n) v = milnorSym u v ^ n :=
  isSteinbergSymbol_milnorSym.map_zpow_left u v n

/-- Integer power law in the second argument of the Milnor symbol over a field:
`{u, v ^ n} = {u, v} ^ n`. -/
@[simp]
theorem milnorSym_zpow_right {F : Type*} [Field F] (u v : Fˣ) (n : ℤ) :
    milnorSym u (v ^ n) = milnorSym u v ^ n :=
  isSteinbergSymbol_milnorSym.map_zpow_right u v n

/-- Multiplicative-sum identity in `AlgebraicK2 F`: if `(u : F) + v = u * v` for `u, v : Fˣ`,
then `milnorSym u v = 1`. -/
theorem milnorSym_of_add_eq_mul {F : Type*} [Field F] {u v : Fˣ} (h : (u : F) + v = u * v) :
    milnorSym u v = 1 :=
  isSteinbergSymbol_milnorSym.of_add_eq_mul h

/-- Skew-symmetry in product form `{u, v} * {v, u} = 1` in `AlgebraicK2 F`. -/
theorem milnorSym_mul_symm {F : Type*} [Field F] (u v : Fˣ) :
    milnorSym u v * milnorSym v u = 1 :=
  isSteinbergSymbol_milnorSym.mul_symm u v

/-- **Matsumoto's comparison homomorphism** `Sym(F) →* K₂(F)` descending the Milnor symbol from
`SteinbergSymbolGroup F` to `AlgebraicK2 F`. -/
def matsumotoHom (F : Type*) [Field F] : SteinbergSymbolGroup F →* AlgebraicK2 F :=
  SteinbergSymbolGroup.lift isSteinbergSymbol_milnorSym

/-- `matsumotoHom F` sends the universal Steinberg symbol `steinbergSym u v` to `milnorSym u v`. -/
@[simp]
theorem matsumotoHom_steinbergSym {F : Type*} [Field F] (u v : Fˣ) :
    matsumotoHom F (steinbergSym u v) = milnorSym u v :=
  SteinbergSymbolGroup.lift_steinbergSym isSteinbergSymbol_milnorSym u v

/-- `matsumotoHom F` is surjective because Milnor symbols generate `AlgebraicK2 F`. -/
theorem matsumotoHom_surjective (F : Type*) [Field F] :
    Function.Surjective (matsumotoHom F) := by
  have hle : Subgroup.closure {z : AlgebraicK2 F | ∃ u v : Fˣ, milnorSym u v = z} ≤
      (matsumotoHom F).range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩
    exact ⟨steinbergSym u v, matsumotoHom_steinbergSym u v⟩
  rw [closure_range_milnorSym F, top_le_iff] at hle
  intro z
  have hz : z ∈ (matsumotoHom F).range := hle ▸ Subgroup.mem_top z
  exact hz

/-- Two monoid homomorphisms out of `AlgebraicK2 F` over a field `F` are equal if they agree on
every Milnor symbol `milnorSym u v`. -/
theorem AlgebraicK2.hom_ext {F M : Type*} [Field F] [Monoid M]
    {f g : AlgebraicK2 F →* M}
    (h : ∀ u v : Fˣ, f (milnorSym u v) = g (milnorSym u v)) : f = g := by
  ext z
  suffices hu : f.toHomUnits z = g.toHomUnits z from congrArg Units.val hu
  have hz : z ∈ Subgroup.closure {w : AlgebraicK2 F | ∃ u v : Fˣ, milnorSym u v = w} := by
    rw [closure_range_milnorSym F]
    exact Subgroup.mem_top z
  refine Subgroup.closure_induction (fun _ hw ↦ ?_) ?_ (fun _ _ _ _ hx hy ↦ ?_)
    (fun _ _ hx ↦ ?_) hz
  · rcases hw with ⟨u, v, rfl⟩
    exact Units.ext (h u v)
  · simp
  · rw [map_mul, map_mul, hx, hy]
  · rw [map_inv, map_inv, hx]

/-- **Matsumoto's inverse homomorphism** `K₂(F) →* Sym(F)` obtained by Bruhat cocycle descent
applied to the universal Steinberg symbol `steinbergSym`. -/
def matsumotoInv (F : Type*) [Field F] : AlgebraicK2 F →* SteinbergSymbolGroup F :=
  bruhatK2Lift isSteinbergSymbol_steinbergSym

/-- `matsumotoInv F` sends the Milnor symbol `milnorSym u v` to `steinbergSym u v`. -/
@[simp]
theorem matsumotoInv_milnorSym {F : Type*} [Field F] (u v : Fˣ) :
    matsumotoInv F (milnorSym u v) = steinbergSym u v :=
  bruhatK2Lift_milnorSym isSteinbergSymbol_steinbergSym u v

/-- `(matsumotoInv F).comp (matsumotoHom F)` is the identity on `SteinbergSymbolGroup F`. -/
@[simp]
theorem matsumotoInv_comp_matsumotoHom (F : Type*) [Field F] :
    (matsumotoInv F).comp (matsumotoHom F) = MonoidHom.id (SteinbergSymbolGroup F) := by
  apply SteinbergSymbolGroup.hom_ext
  intro u v
  simp

/-- `(matsumotoHom F).comp (matsumotoInv F)` is the identity on `AlgebraicK2 F`. -/
@[simp]
theorem matsumotoHom_comp_matsumotoInv (F : Type*) [Field F] :
    (matsumotoHom F).comp (matsumotoInv F) = MonoidHom.id (AlgebraicK2 F) := by
  apply AlgebraicK2.hom_ext
  intro u v
  simp

/-- Pointwise left-inverse identity `matsumotoInv F (matsumotoHom F x) = x`. -/
@[simp]
theorem matsumotoInv_matsumotoHom {F : Type*} [Field F] (x : SteinbergSymbolGroup F) :
    matsumotoInv F (matsumotoHom F x) = x :=
  DFunLike.congr_fun (matsumotoInv_comp_matsumotoHom F) x

/-- Pointwise right-inverse identity `matsumotoHom F (matsumotoInv F z) = z`. -/
@[simp]
theorem matsumotoHom_matsumotoInv {F : Type*} [Field F] (z : AlgebraicK2 F) :
    matsumotoHom F (matsumotoInv F z) = z :=
  DFunLike.congr_fun (matsumotoHom_comp_matsumotoInv F) z

/-- `matsumotoHom F` is injective over every field `F`. -/
theorem matsumotoHom_injective (F : Type*) [Field F] :
    Function.Injective (matsumotoHom F) :=
  Function.LeftInverse.injective matsumotoInv_matsumotoHom

/-- `matsumotoHom F` is bijective over every field `F`. -/
theorem matsumotoHom_bijective (F : Type*) [Field F] :
    Function.Bijective (matsumotoHom F) :=
  ⟨matsumotoHom_injective F, matsumotoHom_surjective F⟩

/-- `matsumotoInv F` is bijective over every field `F`. -/
theorem matsumotoInv_bijective (F : Type*) [Field F] :
    Function.Bijective (matsumotoInv F) :=
  ⟨Function.LeftInverse.injective matsumotoHom_matsumotoInv,
    fun x ↦ ⟨matsumotoHom F x, matsumotoInv_matsumotoHom x⟩⟩

/-- **Matsumoto's Presentation Theorem** (Matsumoto 1969; Milnor 1971, Theorems 11.1 and 12.1):
canonical multiplicative group isomorphism `SteinbergSymbolGroup F ≃* AlgebraicK2 F` for any
field `F`. -/
def matsumotoEquiv (F : Type*) [Field F] : SteinbergSymbolGroup F ≃* AlgebraicK2 F :=
  MonoidHom.toMulEquiv (matsumotoHom F) (matsumotoInv F)
    (matsumotoInv_comp_matsumotoHom F) (matsumotoHom_comp_matsumotoInv F)

/-- Evaluation of `matsumotoEquiv F` agrees definitionally with `matsumotoHom F`. -/
@[simp]
theorem matsumotoEquiv_apply {F : Type*} [Field F] (x : SteinbergSymbolGroup F) :
    matsumotoEquiv F x = matsumotoHom F x := by
      rfl

/-- Evaluation of `(matsumotoEquiv F).symm` agrees definitionally with `matsumotoInv F`. -/
@[simp]
theorem matsumotoEquiv_symm_apply {F : Type*} [Field F] (z : AlgebraicK2 F) :
    (matsumotoEquiv F).symm z = matsumotoInv F z := by
      rfl

/-- `matsumotoEquiv F` sends `steinbergSym u v` to `milnorSym u v`. -/
@[simp high]
theorem matsumotoEquiv_steinbergSym {F : Type*} [Field F] (u v : Fˣ) :
    matsumotoEquiv F (steinbergSym u v) = milnorSym u v :=
  matsumotoHom_steinbergSym u v

/-- `(matsumotoEquiv F).symm` sends `milnorSym u v` to `steinbergSym u v`. -/
@[simp high]
theorem matsumotoEquiv_symm_milnorSym {F : Type*} [Field F] (u v : Fˣ) :
    (matsumotoEquiv F).symm (milnorSym u v) = steinbergSym u v :=
  matsumotoInv_milnorSym u v

/-- **Universal property of `AlgebraicK2 F` for Steinberg symbols**: every Steinberg symbol
`s : Fˣ → Fˣ → A` into a multiplicative commutative group `A` descends to a group homomorphism
`AlgebraicK2 F →* A`. -/
def k2SymbolLift {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) : AlgebraicK2 F →* A :=
  (SteinbergSymbolGroup.lift hs).comp (matsumotoInv F)

/-- `k2SymbolLift hs` evaluates to `s u v` on every Milnor symbol `milnorSym u v`. -/
@[simp]
theorem k2SymbolLift_milnorSym {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) (u v : Fˣ) :
    k2SymbolLift hs (milnorSym u v) = s u v := by
  change SteinbergSymbolGroup.lift hs (matsumotoInv F (milnorSym u v)) = s u v
  rw [matsumotoInv_milnorSym, SteinbergSymbolGroup.lift_steinbergSym]

/-- Uniqueness in the universal property of `AlgebraicK2 F`: any group homomorphism
`φ : AlgebraicK2 F →* A` satisfying `φ (milnorSym u v) = s u v` equals `k2SymbolLift hs`. -/
theorem k2SymbolLift_unique {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) (φ : AlgebraicK2 F →* A)
    (hφ : ∀ u v : Fˣ, φ (milnorSym u v) = s u v) :
    φ = k2SymbolLift hs :=
  AlgebraicK2.hom_ext fun u v ↦ (hφ u v).trans (k2SymbolLift_milnorSym hs u v).symm

/-- Explicit factorization of `k2SymbolLift hs` through `matsumotoInv F`. -/
theorem k2SymbolLift_eq_lift_comp_matsumotoInv {F A : Type*} [Field F] [CommGroup A]
    {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) :
    k2SymbolLift hs = (SteinbergSymbolGroup.lift hs).comp (matsumotoInv F) := by
      rfl

/-- Precomposing `k2SymbolLift hs` with `matsumotoHom F` recovers `SteinbergSymbolGroup.lift hs`. -/
@[simp]
theorem k2SymbolLift_comp_matsumotoHom {F A : Type*} [Field F] [CommGroup A]
    {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) :
    (k2SymbolLift hs).comp (matsumotoHom F) = SteinbergSymbolGroup.lift hs := by
  apply SteinbergSymbolGroup.hom_ext
  intro u v
  simp

/-- Canonical equivalence between `A`-valued Steinberg symbols on `F` and group homomorphisms
`AlgebraicK2 F →* A` (Matsumoto's universal characterization of `K₂(F)`). -/
def k2SymbolLiftEquiv {F A : Type*} [Field F] [CommGroup A] :
    {s : Fˣ → Fˣ → A // IsSteinbergSymbol s} ≃ (AlgebraicK2 F →* A) where
  toFun s := k2SymbolLift s.2
  invFun φ := ⟨fun u v ↦ φ (milnorSym u v), isSteinbergSymbol_milnorSym.comp_hom φ⟩
  left_inv s := by
    ext u v
    exact k2SymbolLift_milnorSym s.2 u v
  right_inv φ := by
    apply AlgebraicK2.hom_ext
    intro u v
    exact k2SymbolLift_milnorSym _ u v

/-- Evaluation of `k2SymbolLiftEquiv` on a bundled Steinberg symbol. -/
@[simp]
theorem k2SymbolLiftEquiv_apply {F A : Type*} [Field F] [CommGroup A]
    (s : {s : Fˣ → Fˣ → A // IsSteinbergSymbol s}) :
    k2SymbolLiftEquiv s = k2SymbolLift s.2 := by
      rfl

/-- Evaluation of `k2SymbolLiftEquiv.symm` on `φ : AlgebraicK2 F →* A` and `u, v : Fˣ`. -/
@[simp]
theorem k2SymbolLiftEquiv_symm_apply {F A : Type*} [Field F] [CommGroup A]
    (φ : AlgebraicK2 F →* A) (u v : Fˣ) :
    (k2SymbolLiftEquiv.symm φ).1 u v = φ (milnorSym u v) := by
      rfl

/-- **Classical generator-and-relation statement of Matsumoto's Theorem**: the kernel of the
canonical additive homomorphism `FreeAbelianGroup (Fˣ × Fˣ) →+ Additive (AlgebraicK2 F)` sending
`(u, v)` to `milnorSym u v` equals `steinbergRelSubgroup F`, i.e., all relations among Milnor
symbols in `K₂(F)` are generated by bimultiplicativity and `[u, 1 - u]`. -/
theorem ker_freeAbelianLift_milnorSym_eq_steinbergRelSubgroup (F : Type*) [Field F] :
    (FreeAbelianGroup.lift (fun p : Fˣ × Fˣ ↦ Additive.ofMul (milnorSym p.1 p.2))).ker =
      steinbergRelSubgroup F := by
  set L : FreeAbelianGroup (Fˣ × Fˣ) →+ Additive (AlgebraicK2 F) :=
    FreeAbelianGroup.lift (fun p : Fˣ × Fˣ ↦ Additive.ofMul (milnorSym p.1 p.2))
  let π : FreeAbelianGroup (Fˣ × Fˣ) →+ Additive (SteinbergSymbolGroup F) :=
    { toFun := fun w ↦
        Additive.ofMul (Multiplicative.ofAdd (QuotientAddGroup.mk (s := steinbergRelSubgroup F) w))
      map_zero' := by
        rw [QuotientAddGroup.mk_zero]
        rfl
      map_add' := fun w₁ w₂ ↦ by
        rw [QuotientAddGroup.mk_add]
        rfl }
  let M : Additive (SteinbergSymbolGroup F) →+ Additive (AlgebraicK2 F) :=
    { toFun := fun y ↦ Additive.ofMul (matsumotoHom F (Additive.toMul y))
      map_zero' := by
        change Additive.ofMul (matsumotoHom F 1) = 0
        rw [map_one]
        rfl
      map_add' := fun y₁ y₂ ↦ by
        change Additive.ofMul (matsumotoHom F (Additive.toMul y₁ * Additive.toMul y₂)) = _
        rw [map_mul]
        rfl }
  have hcomp : L = M.comp π := by
    refine AddMonoidHom.ext fun w ↦
      FreeAbelianGroup.induction_on w (by simp) (fun ⟨u, v⟩ ↦ ?_)
        (fun ⟨u, v⟩ ih ↦ by rw [map_neg, map_neg, ih])
        (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])
    change L (FreeAbelianGroup.of (u, v)) = M (Additive.ofMul (steinbergSym u v))
    rw [FreeAbelianGroup.lift_apply_of]
    change Additive.ofMul (milnorSym u v) = Additive.ofMul (matsumotoHom F (steinbergSym u v))
    rw [matsumotoHom_steinbergSym]
  have hMinj : Function.Injective M := fun y₁ y₂ hy ↦ by
    apply Additive.toMul.injective
    exact matsumotoHom_injective F (Additive.ofMul.injective hy)
  ext w
  rw [AddMonoidHom.mem_ker, hcomp, AddMonoidHom.comp_apply,
    (map_eq_zero_iff M hMinj), ← QuotientAddGroup.eq_zero_iff]
  rfl

/-- A formal `ℤ`-linear combination `w : FreeAbelianGroup (Fˣ × Fˣ)` maps to `0` in
`Additive (AlgebraicK2 F)` if and only if `w ∈ steinbergRelSubgroup F`. -/
theorem freeAbelianLift_milnorSym_eq_zero_iff {F : Type*} [Field F]
    (w : FreeAbelianGroup (Fˣ × Fˣ)) :
    FreeAbelianGroup.lift (fun p : Fˣ × Fˣ ↦ Additive.ofMul (milnorSym p.1 p.2)) w = 0 ↔
      w ∈ steinbergRelSubgroup F := by
  rw [← AddMonoidHom.mem_ker, ker_freeAbelianLift_milnorSym_eq_steinbergRelSubgroup]

end MatsumotoPresentation

/-! ### 2. Functoriality, Field Automorphisms, and Steinberg's Finite-Field Theorem -/

section FunctorialityAndFiniteFields

/-- Naturality of `matsumotoHom` with respect to a field homomorphism `f : F →+* E`. -/
theorem matsumotoHom_naturality {F E : Type*} [Field F] [Field E] (f : F →+* E) :
    (AlgebraicK2.map f).comp (matsumotoHom F) =
      (matsumotoHom E).comp (SteinbergSymbolGroup.map f) := by
  apply SteinbergSymbolGroup.hom_ext
  intro u v
  simp

/-- Pointwise naturality of `matsumotoHom` along a field homomorphism `f : F →+* E`. -/
theorem matsumotoHom_map {F E : Type*} [Field F] [Field E] (f : F →+* E)
    (x : SteinbergSymbolGroup F) :
    matsumotoHom E (SteinbergSymbolGroup.map f x) = AlgebraicK2.map f (matsumotoHom F x) :=
  (DFunLike.congr_fun (matsumotoHom_naturality f) x).symm

/-- Naturality of `matsumotoInv` with respect to a field homomorphism `f : F →+* E`. -/
theorem matsumotoInv_naturality {F E : Type*} [Field F] [Field E] (f : F →+* E) :
    (matsumotoInv E).comp (AlgebraicK2.map f) =
      (SteinbergSymbolGroup.map f).comp (matsumotoInv F) := by
  apply AlgebraicK2.hom_ext
  intro u v
  simp

/-- Pointwise naturality of `matsumotoInv` along a field homomorphism `f : F →+* E`. -/
theorem matsumotoInv_map {F E : Type*} [Field F] [Field E] (f : F →+* E)
    (z : AlgebraicK2 F) :
    matsumotoInv E (AlgebraicK2.map f z) = SteinbergSymbolGroup.map f (matsumotoInv F z) :=
  DFunLike.congr_fun (matsumotoInv_naturality f) z

/-- Compatibility of `k2SymbolLift` with pullback along a field homomorphism `f : E →+* F`. -/
theorem k2SymbolLift_comp_map {E F A : Type*} [Field E] [Field F] [CommGroup A]
    {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (f : E →+* F) :
    (k2SymbolLift hs).comp (AlgebraicK2.map f) = k2SymbolLift (hs.pullback f) := by
  apply AlgebraicK2.hom_ext
  intro u v
  simp

/-- Canonical multiplicative group isomorphism `AlgebraicK2 F ≃* AlgebraicK2 E` induced by a ring
isomorphism `e : F ≃+* E`. -/
def algebraicK2EquivOfRingEquiv {F E : Type*} [CommRing F] [CommRing E] (e : F ≃+* E) :
    AlgebraicK2 F ≃* AlgebraicK2 E :=
  MonoidHom.toMulEquiv (AlgebraicK2.map e.toRingHom) (AlgebraicK2.map e.symm.toRingHom)
    (by
      rw [← AlgebraicK2.map_comp]
      have hleft : e.symm.toRingHom.comp e.toRingHom = RingHom.id F :=
        RingHom.ext fun x ↦ e.symm_apply_apply x
      rw [hleft, AlgebraicK2.map_id])
    (by
      rw [← AlgebraicK2.map_comp]
      have hright : e.toRingHom.comp e.symm.toRingHom = RingHom.id E :=
        RingHom.ext fun x ↦ e.apply_symm_apply x
      rw [hright, AlgebraicK2.map_id])

/-- Evaluation of `algebraicK2EquivOfRingEquiv e` as `AlgebraicK2.map e.toRingHom`. -/
theorem algebraicK2EquivOfRingEquiv_apply {F E : Type*} [CommRing F] [CommRing E]
    (e : F ≃+* E) (z : AlgebraicK2 F) :
    algebraicK2EquivOfRingEquiv e z = AlgebraicK2.map e.toRingHom z := by
      rfl

/-- The inverse of `algebraicK2EquivOfRingEquiv e` is `algebraicK2EquivOfRingEquiv e.symm`. -/
@[simp]
theorem algebraicK2EquivOfRingEquiv_symm {F E : Type*} [CommRing F] [CommRing E]
    (e : F ≃+* E) :
    (algebraicK2EquivOfRingEquiv e).symm = algebraicK2EquivOfRingEquiv e.symm := by
      rfl

/-- `algebraicK2EquivOfRingEquiv e` maps `milnorSym u v` to the transported Milnor symbol. -/
@[simp]
theorem algebraicK2EquivOfRingEquiv_milnorSym {F E : Type*} [CommRing F] [CommRing E]
    (e : F ≃+* E) (u v : Fˣ) :
    algebraicK2EquivOfRingEquiv e (milnorSym u v) =
      milnorSym (Units.map e.toRingHom.toMonoidHom u) (Units.map e.toRingHom.toMonoidHom v) :=
  milnorSym_map e.toRingHom u v

/-- `algebraicK2EquivOfRingEquiv` sends `RingEquiv.refl` to `MulEquiv.refl`. -/
@[simp]
theorem algebraicK2EquivOfRingEquiv_refl (F : Type*) [CommRing F] :
    algebraicK2EquivOfRingEquiv (RingEquiv.refl F) = MulEquiv.refl (AlgebraicK2 F) :=
  MulEquiv.ext fun z ↦ DFunLike.congr_fun AlgebraicK2.map_id z

/-- `algebraicK2EquivOfRingEquiv` respects composition of ring isomorphisms. -/
theorem algebraicK2EquivOfRingEquiv_trans {F E K : Type*} [CommRing F] [CommRing E] [CommRing K]
    (e₁ : F ≃+* E) (e₂ : E ≃+* K) :
    algebraicK2EquivOfRingEquiv (e₁.trans e₂) =
      (algebraicK2EquivOfRingEquiv e₁).trans (algebraicK2EquivOfRingEquiv e₂) :=
  MulEquiv.ext fun z ↦ (AlgebraicK2.map_map e₁.toRingHom e₂.toRingHom z).symm

/-- Naturality of `matsumotoEquiv` with respect to a field isomorphism `e : F ≃+* E`. -/
theorem matsumotoEquiv_naturality_ringEquiv {F E : Type*} [Field F] [Field E] (e : F ≃+* E) :
    (SteinbergSymbolGroup.equivOfRingEquiv e).trans (matsumotoEquiv E) =
      (matsumotoEquiv F).trans (algebraicK2EquivOfRingEquiv e) := by
  apply MulEquiv.toMonoidHom_injective
  apply SteinbergSymbolGroup.hom_ext
  intro u v
  simp [algebraicK2EquivOfRingEquiv_apply]

/-- **Milnor, Corollary 9.9**: over any finite field `F`, every Milnor symbol `milnorSym u v` in
`AlgebraicK2 F` equals `1`. -/
@[simp]
theorem milnorSym_eq_one_of_finite {F : Type*} [Field F] [Finite F] (u v : Fˣ) :
    milnorSym u v = 1 :=
  isSteinbergSymbol_milnorSym.eq_one_of_finite u v

/-- **Steinberg's Finite-Field `K₂` Vanishing Theorem** (Steinberg 1962; Milnor 1971, Corollary
9.9): for every finite field `F`, `AlgebraicK2 F` is the trivial group. -/
theorem subsingleton_algebraicK2_of_finite (F : Type*) [Field F] [Finite F] :
    Subsingleton (AlgebraicK2 F) := by
  refine ⟨fun x y ↦ ?_⟩
  have hbot : (⊤ : Subgroup (AlgebraicK2 F)) = ⊥ := by
    rw [← closure_range_milnorSym F, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨u, v, rfl⟩
    exact milnorSym_eq_one_of_finite u v
  have hx : x ∈ (⊥ : Subgroup (AlgebraicK2 F)) := hbot ▸ Subgroup.mem_top x
  have hy : y ∈ (⊥ : Subgroup (AlgebraicK2 F)) := hbot ▸ Subgroup.mem_top y
  rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]

/-- Every element of `AlgebraicK2 F` over a finite field `F` equals `1`. -/
theorem algebraicK2_eq_one_of_finite {F : Type*} [Field F] [Finite F] (z : AlgebraicK2 F) :
    z = 1 :=
  (subsingleton_algebraicK2_of_finite F).elim z 1

/-- Over any finite field `F`, the kernel of `SteinbergGroup.toStableGL F` is trivial. -/
theorem ker_toStableGL_eq_bot_of_finite (F : Type*) [Field F] [Finite F] :
    (SteinbergGroup.toStableGL F).ker = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hz : (⟨x, hx⟩ : AlgebraicK2 F) = 1 := algebraicK2_eq_one_of_finite ⟨x, hx⟩
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hz)

/-- Over any finite field `F`, the center of `SteinbergGroup F` is trivial. -/
theorem center_steinbergGroup_eq_bot_of_finite (F : Type*) [Field F] [Finite F] :
    Subgroup.center (SteinbergGroup F) = ⊥ := by
  rw [← SteinbergGroup.ker_toStableGL_eq_center F]
  exact ker_toStableGL_eq_bot_of_finite F

/-- Over any finite field `F`, the canonical map `SteinbergGroup.toStableGL F` embeds `St(F)`
injectively into `StableGeneralLinearGroup F`. -/
theorem injective_toStableGL_of_finite (F : Type*) [Field F] [Finite F] :
    Function.Injective (SteinbergGroup.toStableGL F) :=
  (SteinbergGroup.toStableGL F).ker_eq_bot_iff.mp (ker_toStableGL_eq_bot_of_finite F)

end FunctorialityAndFiniteFields

/-! ### 3. Perfectness and Central Extension Theory of `SteinbergGroup R` (Milnor §5) -/

section CentralExtensionTheory

/-- **Milnor, Theorem 5.2 (Perfection of `St(R)`)**: for every associative unital ring `R`, the
stable Steinberg group `SteinbergGroup R` equals its own commutator subgroup, since every
elementary generator `x_{ik}(r)` equals `⁅x_{ij}(r), x_{jk}(1)⁆` for `j = i + k + 1`. -/
theorem commutator_steinbergGroup_eq_top (R : Type*) [Ring R] :
    commutator (SteinbergGroup R) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← IndexedSteinbergGroup.closure_range_gen, Subgroup.closure_le]
  rintro _ ⟨i, k, hik, r, rfl⟩
  let j : ℕ := i + k + 1
  have hij : i ≠ j := by omega
  have hjk : j ≠ k := by omega
  rw [← mul_one r, ← IndexedSteinbergGroup.commutatorElement_gen hij hjk hik r 1]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Every group homomorphism from `SteinbergGroup R` into a commutative group `A` is trivial
(`H₁(St(R), ℤ) = 0`, Milnor §5). -/
theorem steinbergGroup_hom_commGroup_eq_one {R A : Type*} [Ring R] [CommGroup A]
    (φ : SteinbergGroup R →* A) : φ = 1 := by
  ext i k hik r
  let j : ℕ := i + k + 1
  have hij : i ≠ j := by omega
  have hjk : j ≠ k := by omega
  rw [MonoidHom.one_apply, ← mul_one r,
    ← IndexedSteinbergGroup.commutatorElement_gen hij hjk hik r 1, map_commutatorElement,
    commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

/-- The **stable elementary subgroup** `E(R) ≤ GL(R)` defined as the image of
`SteinbergGroup.toStableGL R`. -/
def StableElementarySubgroup (R : Type*) [Ring R] : Subgroup (StableGeneralLinearGroup R) :=
  (SteinbergGroup.toStableGL R).range

/-- Membership in `StableElementarySubgroup R` is equivalent to lying in the range of
`SteinbergGroup.toStableGL R`. -/
theorem mem_stableElementarySubgroup_iff {R : Type*} [Ring R] {g : StableGeneralLinearGroup R} :
    g ∈ StableElementarySubgroup R ↔
      ∃ x : SteinbergGroup R, SteinbergGroup.toStableGL R x = g := by
        exact Iff.rfl

/-- `StableElementarySubgroup R` coincides with `StableGeneralLinearGroup.elementarySubgroup R`. -/
theorem stableElementarySubgroup_eq_elementarySubgroup (R : Type*) [Ring R] :
    StableElementarySubgroup R = StableGeneralLinearGroup.elementarySubgroup R :=
  SteinbergGroup.range_toStableGL R

/-- **Perfection of `E(R)` (Milnor, Lemma 5.1)**: for every associative unital ring `R`, the
stable elementary subgroup `StableElementarySubgroup R` equals its own commutator subgroup. -/
theorem commutator_stableElementarySubgroup_eq_top (R : Type*) [Ring R] :
    commutator (StableElementarySubgroup R) = ⊤ := by
  let π : SteinbergGroup R →* StableElementarySubgroup R :=
    (SteinbergGroup.toStableGL R).rangeRestrict
  have htop : (⊤ : Subgroup (SteinbergGroup R)).map π = ⊤ :=
    Subgroup.map_top_of_surjective π (SteinbergGroup.toStableGL R).rangeRestrict_surjective
  calc
    commutator (StableElementarySubgroup R) =
        ⁅(⊤ : Subgroup (SteinbergGroup R)).map π, (⊤ : Subgroup (SteinbergGroup R)).map π⁆ := by
      rw [htop]
      rfl
    _ = (commutator (SteinbergGroup R)).map π := (Subgroup.map_commutator ⊤ ⊤ π).symm
    _ = ⊤ := by rw [commutator_steinbergGroup_eq_top R, htop]

/-- A group homomorphism `p : G →* E` is a **central group extension** (Milnor §5) if `p` is
surjective and `ker p` is contained in `Subgroup.center G`. -/
def IsCentralGroupExtension {G E : Type*} [Group G] [Group E] (p : G →* E) : Prop :=
  Function.Surjective p ∧ p.ker ≤ Subgroup.center G

/-- Unfolding characterization of `IsCentralGroupExtension`. -/
@[simp]
theorem isCentralGroupExtension_iff {G E : Type*} [Group G] [Group E] {p : G →* E} :
    IsCentralGroupExtension p ↔ Function.Surjective p ∧ p.ker ≤ Subgroup.center G := by
      exact Iff.rfl

/-- **Milnor's Central Extension Theorem (Milnor, Theorem 5.1)**: for every associative unital
ring `R`, `(SteinbergGroup.toStableGL R).rangeRestrict : St(R) →* E(R)` is a central group
extension with kernel `K₂(R) = Z(St(R))`. -/
theorem isCentralGroupExtension_rangeRestrict_toStableGL (R : Type*) [Ring R] :
    IsCentralGroupExtension (SteinbergGroup.toStableGL R).rangeRestrict := by
  refine ⟨(SteinbergGroup.toStableGL R).rangeRestrict_surjective, ?_⟩
  rw [AlgebraicK2.ker_rangeRestrict_eq_range_subtype, AlgebraicK2.range_subtype_eq_center]

/-- **Uniqueness of Central-Extension Morphisms from `SteinbergGroup R` (Milnor, Lemma 5.2 /
Theorem 5.10)**: if `p : E →* H` has central kernel `p.ker ≤ Subgroup.center E`, then any two
group homomorphisms `φ ψ : SteinbergGroup R →* E` with `p.comp φ = p.comp ψ` satisfy `φ = ψ`. -/
theorem steinbergGroup_hom_ext_of_central {R E H : Type*} [Ring R] [Group E] [Group H]
    {p : E →* H} (hp : p.ker ≤ Subgroup.center E)
    {φ ψ : SteinbergGroup R →* E} (hcomp : p.comp φ = p.comp ψ) :
    φ = ψ := by
  have hcent : ∀ x : SteinbergGroup R, (ψ x)⁻¹ * φ x ∈ Subgroup.center E := by
    intro x
    apply hp
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have hx : p (φ x) = p (ψ x) := DFunLike.congr_fun hcomp x
    rw [hx, inv_mul_cancel]
  have hcomm_eq : ∀ x y : SteinbergGroup R, ⁅φ x, φ y⁆ = ⁅ψ x, ψ y⁆ := by
    intro x y
    let cx : E := (ψ x)⁻¹ * φ x
    let cy : E := (ψ y)⁻¹ * φ y
    have hcx : cx ∈ Subgroup.center E := hcent x
    have hcy : cy ∈ Subgroup.center E := hcent y
    have hφx : φ x = ψ x * cx := by
      dsimp only [cx]
      group
    have hφy : φ y = ψ y * cy := by
      dsimp only [cy]
      group
    have h1 : cx * (ψ y * cy) * cx⁻¹ = ψ y * cy := by
      rw [← Subgroup.mem_center_iff.mp hcx (ψ y * cy), mul_inv_cancel_right]
    have h2 : cy * (ψ x)⁻¹ * cy⁻¹ = (ψ x)⁻¹ := by
      rw [← Subgroup.mem_center_iff.mp hcy (ψ x)⁻¹, mul_inv_cancel_right]
    rw [hφx, hφy, commutatorElement_def, commutatorElement_def]
    calc
      (ψ x * cx) * (ψ y * cy) * (ψ x * cx)⁻¹ * (ψ y * cy)⁻¹ =
          ψ x * (cx * (ψ y * cy) * cx⁻¹) * ((ψ x)⁻¹ * cy⁻¹) * (ψ y)⁻¹ := by
        group
      _ = ψ x * ψ y * (cy * (ψ x)⁻¹ * cy⁻¹) * (ψ y)⁻¹ := by
        rw [h1]
        group
      _ = ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹ := by
        rw [h2]
  ext i k hik r
  let j : ℕ := i + k + 1
  have hij : i ≠ j := by omega
  have hjk : j ≠ k := by omega
  rw [← mul_one r, ← IndexedSteinbergGroup.commutatorElement_gen hij hjk hik r 1,
    map_commutatorElement, map_commutatorElement]
  exact hcomm_eq (gen hij r) (gen hjk 1)

/-- Over any finite field `F`, `SteinbergGroup.toStableGL F` restricts to a canonical group
isomorphism `SteinbergGroup F ≃* StableElementarySubgroup F`. -/
def steinbergGroupEquivStableElementaryOfFinite (F : Type*) [Field F] [Finite F] :
    SteinbergGroup F ≃* StableElementarySubgroup F :=
  MulEquiv.ofBijective (SteinbergGroup.toStableGL F).rangeRestrict
    ⟨fun _ _ hxy ↦ injective_toStableGL_of_finite F (congrArg Subtype.val hxy),
      (SteinbergGroup.toStableGL F).rangeRestrict_surjective⟩

/-- Coercing `steinbergGroupEquivStableElementaryOfFinite F x` to `StableGeneralLinearGroup F`
recovers `SteinbergGroup.toStableGL F x`. -/
@[simp]
theorem coe_steinbergGroupEquivStableElementaryOfFinite_apply {F : Type*} [Field F] [Finite F]
    (x : SteinbergGroup F) :
    (steinbergGroupEquivStableElementaryOfFinite F x : StableGeneralLinearGroup F) =
      SteinbergGroup.toStableGL F x := by
        rfl

end CentralExtensionTheory

/-! ### 4. Archimedean Order-2 Elements in `K₂(ℝ)` and `K₂(ℚ)`, and Sharpness Obstructions -/

section ArchimedeanAndSharpness

/-- Canonical archimedean Hilbert homomorphism `AlgebraicK2 ℝ →* ℤˣ` obtained by descending the
real Hilbert symbol `TauCeti.hilbertSymbol (K := ℝ)` via `k2SymbolLift`. -/
def realHilbertK2Hom : AlgebraicK2 ℝ →* ℤˣ :=
  k2SymbolLift isSteinbergSymbol_hilbertSymbol_real

/-- `realHilbertK2Hom` evaluates to `TauCeti.hilbertSymbol u v` on `milnorSym u v`. -/
@[simp]
theorem realHilbertK2Hom_milnorSym (u v : ℝˣ) :
    realHilbertK2Hom (milnorSym u v) = TauCeti.hilbertSymbol u v :=
  k2SymbolLift_milnorSym isSteinbergSymbol_hilbertSymbol_real u v

/-- Evaluation `realHilbertK2Hom (milnorSym (-1) (-1)) = -1`. -/
theorem realHilbertK2Hom_neg_one :
    realHilbertK2Hom (milnorSym (-1 : ℝˣ) (-1 : ℝˣ)) = -1 := by
  rw [realHilbertK2Hom_milnorSym, TauCeti.hilbertSymbol_real]
  have hneg : ((-1 : ℝˣ) : ℝ) < 0 := by norm_num
  simp only [hneg, and_self, ↓reduceIte]

/-- `realHilbertK2Hom : AlgebraicK2 ℝ →* ℤˣ` is surjective onto `{±1}`. -/
theorem realHilbertK2Hom_surjective : Function.Surjective realHilbertK2Hom := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one realHilbertK2Hom⟩
  · exact ⟨milnorSym (-1 : ℝˣ) (-1 : ℝˣ), realHilbertK2Hom_neg_one⟩

/-- Canonical rational archimedean sign homomorphism `AlgebraicK2 ℚ →* ℤˣ` obtained by descending
the pullback of the real Hilbert symbol along `algebraMap ℚ ℝ`. -/
def ratArchimedeanK2Hom : AlgebraicK2 ℚ →* ℤˣ :=
  k2SymbolLift isSteinbergSymbol_archimedeanSignSymbol_rat

/-- `ratArchimedeanK2Hom` evaluates on `milnorSym u v` to the real Hilbert symbol of the
embedded rational units. -/
@[simp]
theorem ratArchimedeanK2Hom_milnorSym (u v : ℚˣ) :
    ratArchimedeanK2Hom (milnorSym u v) =
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℝ).toMonoidHom u)
        (Units.map (algebraMap ℚ ℝ).toMonoidHom v) :=
  k2SymbolLift_milnorSym isSteinbergSymbol_archimedeanSignSymbol_rat u v

/-- `ratArchimedeanK2Hom` equals `realHilbertK2Hom` precomposed with
`AlgebraicK2.map (algebraMap ℚ ℝ)`. -/
theorem ratArchimedeanK2Hom_eq_comp_map :
    ratArchimedeanK2Hom = realHilbertK2Hom.comp (AlgebraicK2.map (algebraMap ℚ ℝ)) :=
  (k2SymbolLift_comp_map isSteinbergSymbol_hilbertSymbol_real (algebraMap ℚ ℝ)).symm

/-- Evaluation `ratArchimedeanK2Hom (milnorSym (-1) (-1)) = -1`. -/
theorem ratArchimedeanK2Hom_neg_one :
    ratArchimedeanK2Hom (milnorSym (-1 : ℚˣ) (-1 : ℚˣ)) = -1 := by
  rw [ratArchimedeanK2Hom_eq_comp_map, MonoidHom.comp_apply, milnorSym_map]
  have hneg : Units.map (algebraMap ℚ ℝ).toMonoidHom (-1 : ℚˣ) = (-1 : ℝˣ) := by
    ext
    simp
  rw [hneg, realHilbertK2Hom_neg_one]

/-- `ratArchimedeanK2Hom : AlgebraicK2 ℚ →* ℤˣ` is surjective onto `{±1}`. -/
theorem ratArchimedeanK2Hom_surjective : Function.Surjective ratArchimedeanK2Hom := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one ratArchimedeanK2Hom⟩
  · exact ⟨milnorSym (-1 : ℚˣ) (-1 : ℚˣ), ratArchimedeanK2Hom_neg_one⟩

/-- In `AlgebraicK2 ℝ`, the Milnor symbol `{-1, -1}` is nontrivial (`{-1, -1} ≠ 1`). -/
theorem milnorSym_neg_one_real_ne_one :
    milnorSym (-1 : ℝˣ) (-1 : ℝˣ) ≠ 1 := by
  intro h
  have hmap := congrArg realHilbertK2Hom h
  rw [realHilbertK2Hom_neg_one, map_one] at hmap
  revert hmap
  decide

/-- In `AlgebraicK2 ℝ`, the Milnor symbol `{-1, -1}` has exact multiplicative order `2`
(Milnor 1971, Theorem 10.2 / §11). -/
theorem orderOf_milnorSym_neg_one_real :
    orderOf (milnorSym (-1 : ℝˣ) (-1 : ℝˣ)) = 2 :=
  orderOf_eq_prime (milnorSym_self_pow_two (-1 : ℝˣ)) milnorSym_neg_one_real_ne_one

/-- In `AlgebraicK2 ℚ`, the Milnor symbol `{-1, -1}` is nontrivial (`{-1, -1} ≠ 1`). -/
theorem milnorSym_neg_one_rat_ne_one :
    milnorSym (-1 : ℚˣ) (-1 : ℚˣ) ≠ 1 := by
  intro h
  have hmap := congrArg ratArchimedeanK2Hom h
  rw [ratArchimedeanK2Hom_neg_one, map_one] at hmap
  revert hmap
  decide

/-- In `AlgebraicK2 ℚ`, the Milnor symbol `{-1, -1}` has exact multiplicative order `2`
(Milnor 1971, Theorem 11.6). -/
theorem orderOf_milnorSym_neg_one_rat :
    orderOf (milnorSym (-1 : ℚˣ) (-1 : ℚˣ)) = 2 :=
  orderOf_eq_prime (milnorSym_self_pow_two (-1 : ℚˣ)) milnorSym_neg_one_rat_ne_one

/-- **Sharpness of the Steinberg relation in `k2SymbolLift`**: the symmetric bimultiplicative
`dyadicParityPairing : ℚˣ → ℚˣ → ℤˣ` does not factor through `AlgebraicK2 ℚ` along `milnorSym`,
because `{1/2, 1/2} = 1` in `K₂(ℚ)` whereas `dyadicParityPairing (1/2) (1/2) = -1`. -/
theorem not_exists_k2_lift_dyadicParityPairing :
    ¬ ∃ φ : AlgebraicK2 ℚ →* ℤˣ, ∀ x y : ℚˣ, φ (milnorSym x y) = dyadicParityPairing x y := by
  rintro ⟨φ, hφ⟩
  have heq : dyadicParityPairing = fun x y : ℚˣ ↦ φ (milnorSym x y) := by
    funext x y
    exact (hφ x y).symm
  have hs : IsSteinbergSymbol dyadicParityPairing := by
    rw [heq]
    exact isSteinbergSymbol_milnorSym.comp_hom φ
  exact not_isSteinbergSymbol_dyadicParityPairing hs

/-- Non-triviality of `ker(toStableGL ℝ)`: the central extension `St(ℝ) → E(ℝ)` has non-trivial
kernel. -/
theorem ker_toStableGL_real_ne_bot : (SteinbergGroup.toStableGL ℝ).ker ≠ ⊥ := by
  intro hbot
  have hmem : (milnorSym (-1 : ℝˣ) (-1 : ℝˣ)).1 ∈ (⊥ : Subgroup (SteinbergGroup ℝ)) :=
    hbot ▸ (milnorSym (-1 : ℝˣ) (-1 : ℝˣ)).2
  exact milnorSym_neg_one_real_ne_one (Subtype.ext (Subgroup.mem_bot.mp hmem))

/-- **Sharpness of `[Finite F]` in `ker_toStableGL_eq_bot_of_finite`**: over the infinite field
`ℚ`, `(SteinbergGroup.toStableGL ℚ).ker` is non-trivial. -/
theorem ker_toStableGL_rat_ne_bot : (SteinbergGroup.toStableGL ℚ).ker ≠ ⊥ := by
  intro hbot
  have hmem : (milnorSym (-1 : ℚˣ) (-1 : ℚˣ)).1 ∈ (⊥ : Subgroup (SteinbergGroup ℚ)) :=
    hbot ▸ (milnorSym (-1 : ℚˣ) (-1 : ℚˣ)).2
  exact milnorSym_neg_one_rat_ne_one (Subtype.ext (Subgroup.mem_bot.mp hmem))

/-- Over `ℚ`, `SteinbergGroup.toStableGL ℚ` is not injective, witnessing sharpness of
`[Finite F]` in `injective_toStableGL_of_finite`. -/
theorem not_injective_toStableGL_rat :
    ¬ Function.Injective (SteinbergGroup.toStableGL ℚ) := by
  intro hinj
  exact ker_toStableGL_rat_ne_bot ((SteinbergGroup.toStableGL ℚ).ker_eq_bot_iff.mpr hinj)

end ArchimedeanAndSharpness

end PaperLib.Algebra.KTheory
