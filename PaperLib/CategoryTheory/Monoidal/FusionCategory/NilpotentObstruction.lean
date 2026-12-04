module

public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CyclicModGalois
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CoprimeSplitting
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.TransparentBosons
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CenterDivisibility

/-!
# Coprime Subcategory Uniqueness and the Prime-Exponent Obstruction

This module establishes two key structural results for braided nilpotent complex fusion
categories used in the proof of the Drinfeld–Gelaki–Nikshych–Ostrik prime-power factorization
theorem (`[DGNO10, Theorem 1.1]`):

1. **Coprime subcategory uniqueness** (`coprime_subcat_unique`): if a weakly integral complex
   braided fusion category `C` (with canonical positive pivotal structure) admits coprime fusion
   subcategories `A, B` with `FPdim(A) = d₁`, `FPdim(B) = d₂`, `Nat.Coprime d₁ d₂`, and
   `FPdim(C) = d₁ * d₂`, then every fusion subcategory `F` of `C` with `FPdim(F) = d₂` equals `B`.
   In particular, in a cyclic de-equivariantization `Mod C d.algebra`, any coprime factor is
   automatically Galois-invariant under `comapSubcat`.
2. **Prime-exponent obstruction** (`braidedNilpotent_not_prime_adjoint_split`): a braided
   nilpotent complex fusion category `C` of Frobenius–Perron dimension `q * N` (`q` prime,
   `Nat.Coprime q N`) with `Nat.Coprime q |U(C)|` cannot have its adjoint subcategory `C_ad`
   split as `A ⊠ D` with `FPdim(A) = q` and `FPdim(D) = N / |U(C)|`.

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10], §§4.2, 6.2 (DOI `10.1007/s00029-010-0017-z`).
* [S. Gelaki, D. Nikshych, *Nilpotent fusion categories*, Adv. Math. 217 (2008),
  1053–1071][GN08] (DOI `10.1016/j.aim.2007.08.001`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.MonObj TauCeti

universe w' v u

namespace PaperLib.CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### 1. Elementary Helpers for Tensor Powers, Adjunction, and Subsemigroup Descent -/

section Helpers

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)]

/-- For any invertible simple class `g` and `k : ℕ`, `gPow g.1.repr k ≅ (g ^ k).1.repr`. -/
theorem gPow_nonempty_iso_pow_repr [EssentiallySmall.{w'} C] [Finite (SimpleClasses C)]
    (g : InvertibleSimpleClasses.{w'} ℂ C) :
    ∀ k : ℕ, Nonempty (gPow g.1.repr k ≅ (g ^ k).1.repr)
  | 0 => by
    have h1 : (g ^ 0 : InvertibleSimpleClasses.{w'} ℂ C).1 = SimpleClasses.classOf (𝟙_ C) := rfl
    exact ⟨(SimpleClasses.classOfReprIso (𝟙_ C)).symm ≪≫
      eqToIso (congrArg SimpleClasses.repr h1.symm)⟩
  | k + 1 => by
    obtain ⟨e⟩ := gPow_nonempty_iso_pow_repr g k
    have hmul := invertibleSimpleClassesMulReprIso ℂ (g ^ k) g
    have hpow : (g ^ (k + 1) : InvertibleSimpleClasses.{w'} ℂ C) = g ^ k * g := pow_succ g k
    exact ⟨tensorIso e (Iso.refl g.1.repr) ≪≫ hmul.symm ≪≫
      eqToIso (congrArg (fun x : InvertibleSimpleClasses.{w'} ℂ C ↦ x.1.repr) hpow.symm)⟩

/-- If `g` has order `q`, then `gPow g.1.repr k` is not isomorphic to `𝟙_ C` for `0 < k < q`. -/
theorem gPow_isEmpty_iso_unit_of_orderOf [EssentiallySmall.{w'} C] [Finite (SimpleClasses C)]
    (g : InvertibleSimpleClasses.{w'} ℂ C) {q : ℕ} (hord : orderOf g = q) :
    ∀ k : Fin q, k.1 ≠ 0 → IsEmpty (gPow g.1.repr k.1 ≅ 𝟙_ C) := by
  intro k hk
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨ek⟩ := gPow_nonempty_iso_pow_repr g k.1
  have h1 : g ^ k.1 = 1 := Subtype.ext <| (SimpleClasses.eq_iff_nonempty_iso _ _).mpr <|
    ⟨ek.symm ≪≫ e ≪≫ (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩
  have hdvd : orderOf g ∣ k.1 := orderOf_dvd_of_pow_eq_one h1
  rw [hord] at hdvd
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd) (not_le.mpr k.2)

/-- Package a transparent bosonic invertible simple class of prime order `q` as a
`CyclicBosonAlgebra C`. -/
def cyclicBosonDataOfInvertible [BraidedCategory C] [EssentiallySmall.{w'} C]
    [Finite (SimpleClasses C)]
    (g : InvertibleSimpleClasses.{w'} ℂ C) {q : ℕ} (hq : Nat.Prime q) (hord : orderOf g = q)
    (htrans : ∀ Y : C, (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = 𝟙 (g.1.repr ⊗ Y))
    (hboson : (β_ g.1.repr g.1.repr).hom = 𝟙 (g.1.repr ⊗ g.1.repr)) :
    CyclicBosonAlgebra C where
  g := g.1.repr
  q := q
  hq := hq.pos
  hg_boson := hboson
  hg_trans := htrans
  φ := Classical.choice <| by
    obtain ⟨eq_⟩ := gPow_nonempty_iso_pow_repr g q
    have hq1 : g ^ q = 1 := hord ▸ pow_orderOf_eq_one g
    exact ⟨eq_ ≪≫ eqToIso (congrArg (fun x : InvertibleSimpleClasses.{w'} ℂ C ↦ x.1.repr) hq1) ≪≫
      SimpleClasses.classOfReprIso (𝟙_ C)⟩

/-- Any fusion subcategory `A` of prime Frobenius–Perron dimension `q` in a braided fusion
category with canonical positive pivotal structure contains an invertible simple object of order
`q`. -/
theorem exists_prime_order_invertible_of_fpDim_prime [BraidedCategory C] [PivotalCategory C]
    [EssentiallySmall.{w'} C] [Finite (SimpleClasses C)]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (A : ObjectProperty C) [IsFusionSubcategory A] {q : ℕ} (hq : Nat.Prime q)
    (hdimA : let _ := fullSubcategoryRigidCategory A
      let _ : Fintype (SimpleClasses A.FullSubcategory) := Fintype.ofFinite _
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ A.FullSubcategory = (q : ℝ)) :
    ∃ g : InvertibleSimpleClasses.{w'} ℂ C, A g.1.repr ∧ orderOf g = q := by
  classical
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  let _ := fullSubcategoryRigidCategory A
  let _ := fullSubcategoryPivotalCategory A
  let _ : Fintype (SimpleClasses A.FullSubcategory) := Fintype.ofFinite _
  let _ : Fintype (InvertibleSimpleClasses.{w'} ℂ A.FullSubcategory) := Fintype.ofFinite _
  have hposA : ∀ X : A.FullSubcategory,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ A.FullSubcategory) :=
    fun X ↦ by
      apply ObjectProperty.hom_ext
      rw [leftDim_fullSubcategory A X, hpos X.obj, frobeniusPerronDim_fullSubcategory_eq A ℂ X]; rfl
  have hdimA' : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ A.FullSubcategory = ((q ^ 1 : ℕ) : ℝ) := by
    simpa using hdimA
  have hdvd : q ∣ Nat.card (InvertibleSimpleClasses.{w'} ℂ A.FullSubcategory) :=
    prime_dvd_card_invertible_of_fpDim_prime_pow hposA hq le_rfl hdimA'
  rw [Nat.card_eq_fintype_card] at hdvd
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨g₀, hg₀⟩ := exists_prime_orderOf_dvd_card q hdvd
  let ιInv : InvertibleSimpleClasses.{w'} ℂ A.FullSubcategory →*
      InvertibleSimpleClasses.{w'} ℂ C :=
    { toFun := fun x ↦ ⟨(simpleClassesFullSubcategoryEquiv A x.1).1, by
        rw [isInvertibleSimpleClass_iff,
          frobeniusPerronDim_eq_of_iso ℂ (simpleClassesFullSubcategoryEquivReprIso A x.1),
          ← frobeniusPerronDim_fullSubcategory_eq A ℂ x.1.repr]; exact x.2⟩
      map_one' := Subtype.ext <| by
        change (simpleClassesFullSubcategoryEquiv A
          (SimpleClasses.classOf (𝟙_ A.FullSubcategory))).1 = SimpleClasses.classOf (𝟙_ C)
        rw [simpleClassesFullSubcategoryEquiv_classOf]; rfl
      map_mul' := fun x y ↦ Subtype.ext <| (SimpleClasses.eq_iff_nonempty_iso _ _).mpr <| by
        let ex := simpleClassesFullSubcategoryEquivReprIso A x.1
        let ey := simpleClassesFullSubcategoryEquivReprIso A y.1
        let exy := simpleClassesFullSubcategoryEquivReprIso A (x * y).1
        let emul_sub := A.ι.mapIso (invertibleSimpleClassesMulReprIso ℂ x y)
        let emul_amb := invertibleSimpleClassesMulReprIso ℂ
          ⟨(simpleClassesFullSubcategoryEquiv A x.1).1, by
            rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_eq_of_iso ℂ ex,
              ← frobeniusPerronDim_fullSubcategory_eq A ℂ x.1.repr]; exact x.2⟩
          ⟨(simpleClassesFullSubcategoryEquiv A y.1).1, by
            rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_eq_of_iso ℂ ey,
              ← frobeniusPerronDim_fullSubcategory_eq A ℂ y.1.repr]; exact y.2⟩
        exact ⟨exy ≪≫ emul_sub ≪≫ tensorIso ex.symm ey.symm ≪≫ emul_amb.symm⟩ }
  have hι_inj : Function.Injective ιInv := fun x y hxy ↦
    Subtype.ext ((simpleClassesFullSubcategoryEquiv A).injective
      (Subtype.ext (congrArg (fun z : InvertibleSimpleClasses.{w'} ℂ C ↦ z.1) hxy)))
  refine ⟨ιInv g₀, ?_, ?_⟩
  · exact A.prop_of_iso (simpleClassesFullSubcategoryEquivReprIso A g₀.1).symm g₀.1.repr.property
  · rw [orderOf_injective ιInv hι_inj g₀, hg₀]

omit [Linear ℂ C] [MonoidalLinear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] in
/-- Frobenius reciprocity for nonzero morphisms `X ⟶ Y ⊗ Zᘁ` vs `Y ⟶ X ⊗ Z`. -/
lemma exists_nonzero_hom_tensor_rightDual_iff (X Y Z : C) [Simple Y] :
    (∃ f : X ⟶ Y ⊗ Zᘁ, f ≠ 0) ↔ (∃ f : Y ⟶ X ⊗ Z, f ≠ 0) := by
  let e := tensorRightHomEquiv X Z (Zᘁ) Y
  have he0 : e 0 = 0 := by
    change (ρ_ X).inv ≫ X ◁ η_ Z (Zᘁ) ≫ (α_ X Z (Zᘁ)).inv ≫ (0 : X ⊗ Z ⟶ Y) ▷ Zᘁ = 0
    simp
  have h1 : (∃ f : X ⟶ Y ⊗ Zᘁ, f ≠ 0) ↔ (∃ g : X ⊗ Z ⟶ Y, g ≠ 0) := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨e.symm f, fun h0 ↦ hf ?_⟩
      rw [← e.apply_symm_apply f, h0, he0]
    · rintro ⟨g, hg⟩
      refine ⟨e g, fun h0 ↦ hg ?_⟩
      exact e.injective (h0.trans he0.symm)
  exact h1.trans exists_nonzero_from_simple_iff_exists_nonzero_to_simple.symm

/-- Iterated power of a subsemigroup element inside `ZMod q × G`: if `P` is closed under
multiplication and `(a, v) ∈ P` with `a ≠ 0` and `Nat.Coprime q |G|`, then there exists
`a' ≠ 0` with `(a', 1) ∈ P`. -/
lemma subsemigroup_pow_snd_eq_one {q : ℕ} {G : Type*} [Group G] [Finite G]
    (P : ZMod q → G → Prop)
    (hmul : ∀ a₁ a₂ v₁ v₂, P a₁ v₁ → P a₂ v₂ → P (a₁ + a₂) (v₁ * v₂))
    {a : ZMod q} {v : G} (hP : P a v) (ha : a ≠ 0)
    (hcop : Nat.Coprime q (Nat.card G)) :
    ∃ a' : ZMod q, a' ≠ 0 ∧ P a' 1 := by
  let m := Nat.card G
  have hm_pos : 0 < m := Nat.card_pos
  have hpow : ∀ n : ℕ, 0 < n → P ((n : ZMod q) * a) (v ^ n) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    induction k with
    | zero => simpa using hP
    | succ k ih =>
      have hk := ih (Nat.succ_pos k)
      have h := hmul ((k + 1 : ℕ) * a) a (v ^ (k + 1)) v hk hP
      simpa [pow_succ, Nat.cast_add, add_mul, one_mul] using h
  refine ⟨(m : ZMod q) * a, ?_, ?_⟩
  · intro h0
    have hunit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcop.symm
    exact ha (hunit.mul_right_eq_zero.mp h0)
  · have hvm : v ^ m = 1 := by
      let _ : Fintype G := Fintype.ofFinite G
      simp [m, Nat.card_eq_fintype_card]
    simpa [hvm] using hpow m hm_pos

/-- For an invertible `g` of prime order `q`: if `g^{a} ⊗ Z ≅ Z` for some `0 < a < q`, then
`g ⊗ Z ≅ Z`. -/
lemma iso_tensor_of_pow_iso_tensor [EssentiallySmall.{w'} C] [Finite (SimpleClasses C)]
    (g : InvertibleSimpleClasses.{w'} ℂ C) {q : ℕ} (hq : Nat.Prime q) (hord : orderOf g = q)
    (Z : C) {a : ℕ} (ha0 : a ≠ 0) (haq : a < q) (hiso : Nonempty (gPow g.1.repr a ⊗ Z ≅ Z)) :
    Nonempty (g.1.repr ⊗ Z ≅ Z) := by
  have hcop : Nat.Coprime a q := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Nat.pos_of_ne_zero ha0) haq)).symm
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : Fact (1 < q) := ⟨hq.one_lt⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr hcop
  let k : ℕ := (u⁻¹ : (ZMod q)ˣ).1.val
  have hk_zmod : ((k * a : ℕ) : ZMod q) = (1 : ZMod q) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu]; exact Units.inv_mul u
  have hk : (k * a) % q = 1 := by
    have hval := congrArg ZMod.val hk_zmod
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  have hiter : ∀ n : ℕ, Nonempty (gPow g.1.repr (n * a) ⊗ Z ≅ Z) := by
    intro n
    induction n with
    | zero => simpa using ⟨λ_ Z⟩
    | succ n ih =>
      obtain ⟨e1⟩ := ih
      obtain ⟨e2⟩ := hiso
      have hadd : gPow g.1.repr ((n + 1) * a) ≅ gPow g.1.repr (n * a) ⊗ gPow g.1.repr a :=
        eqToIso (congrArg (gPow g.1.repr) (by ring)) ≪≫ (gPowAddIso g.1.repr (n * a) a).symm
      exact ⟨tensorIso hadd (Iso.refl Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (gPow g.1.repr (n * a)) e2 ≪≫ e1⟩
  obtain ⟨eka⟩ := hiter k
  obtain ⟨ep1⟩ := gPow_nonempty_iso_pow_repr g (k * a)
  obtain ⟨ep2⟩ := gPow_nonempty_iso_pow_repr g 1
  have hpow_eq : g ^ (k * a) = g ^ 1 := by
    rw [← pow_mod_orderOf, hord, hk]
  have hg1 : gPow g.1.repr 1 ≅ g.1.repr := λ_ g.1.repr
  exact ⟨tensorIso (hg1.symm ≪≫ ep2 ≪≫
      eqToIso (congrArg (fun x : InvertibleSimpleClasses.{w'} ℂ C ↦ x.1.repr) hpow_eq.symm) ≪≫
      ep1.symm) (Iso.refl Z) ≪≫ eka⟩

omit [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- For any nonzero object `X : C`, there exists a simple class `S` with a nonzero morphism
`S.repr ⟶ X`. -/
lemma exists_simple_to_of_ne_zero {X : C} (hX : ¬ IsZero X) :
    ∃ S : SimpleClasses C, ∃ f : S.repr ⟶ X, f ≠ 0 := by
  obtain ⟨S, _, f, hf⟩ := exists_simple_hom_ne_zero hX
  let c := SimpleClasses.classOf S
  refine ⟨c, (SimpleClasses.classOfReprIso S).hom ≫ f, fun h0 ↦ hf ?_⟩
  simpa [Category.assoc] using congrArg ((SimpleClasses.classOfReprIso S).inv ≫ ·) h0

omit [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- For any simple `T`, the coevaluation `η_ T (Tᘁ)` is nonzero. -/
lemma coevaluation_rightDual_ne_zero (T : C) [Simple T] : η_ T (Tᘁ) ≠ 0 := by
  intro hη0
  have hz := ExactPairing.evaluation_coevaluation (X := T) (Y := Tᘁ)
  rw [hη0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
  have h1 : (𝟙 (𝟙_ C ⊗ T) : 𝟙_ C ⊗ T ⟶ 𝟙_ C ⊗ T) = 0 := by
    simpa [Category.assoc] using congrArg (· ≫ (ρ_ T).hom ≫ (λ_ T).inv) hz.symm
  exact Simple.not_isZero T (((Limits.IsZero.iff_id_eq_zero _).mpr h1).of_iso (λ_ T).symm)

omit [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- For any simple `S`, the coevaluation `η_ (ᘁS) S` is nonzero. -/
private lemma coevaluation_leftDual_ne_zero (S : C) [Simple S] : η_ (ᘁS : C) S ≠ 0 := by
  intro hη0
  have hz := ExactPairing.coevaluation_evaluation (X := (ᘁS : C)) (Y := S)
  rw [hη0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at hz
  have h1 : (𝟙 (S ⊗ 𝟙_ C) : S ⊗ 𝟙_ C ⟶ S ⊗ 𝟙_ C) = 0 := by
    simpa [Category.assoc] using congrArg (· ≫ (λ_ S).hom ≫ (ρ_ S).inv) hz.symm
  exact Simple.not_isZero S (((Limits.IsZero.iff_id_eq_zero _).mpr h1).of_iso (ρ_ S).symm)

omit [Linear ℂ C] [MonoidalLinear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The tensor product of two nonzero objects in a fusion category is nonzero. -/
lemma not_isZero_tensor_of_not_isZero {X Y : C} (hX : ¬ IsZero X) (hY : ¬ IsZero Y) :
    ¬ IsZero (X ⊗ Y) := by
  intro h0
  obtain ⟨S, f, hf⟩ := exists_simple_to_of_ne_zero hX
  obtain ⟨T, g, hg⟩ := exists_simple_to_of_ne_zero hY
  have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
  have _ : IsSplitMono g := isSplitMono_of_nonzero_from_simple hg
  have hfg : (f ⊗ₘ g) ≫ (retraction f ⊗ₘ retraction g) = 𝟙 (S.repr ⊗ T.repr) := by
    rw [tensorHom_comp_tensorHom, IsSplitMono.id, IsSplitMono.id, tensorHom_id, id_whiskerRight]
  have hfg0 : f ⊗ₘ g = 0 := h0.eq_of_tgt _ _
  rw [hfg0, zero_comp] at hfg
  have hST : IsZero (S.repr ⊗ T.repr) := (Limits.IsZero.iff_id_eq_zero _).mpr hfg.symm
  have hS0 : IsZero ((S.repr ⊗ T.repr) ⊗ T.reprᘁ) := by
    rw [Limits.IsZero.iff_id_eq_zero, ← id_whiskerRight,
      (Limits.IsZero.iff_id_eq_zero _).mp hST, MonoidalPreadditive.zero_whiskerRight]
  have _ : IsSplitMono (η_ T.repr T.reprᘁ) :=
    isSplitMono_of_nonzero_from_simple (coevaluation_rightDual_ne_zero T.repr)
  have h1 : (S.repr ◁ η_ T.repr T.reprᘁ) ≫ (S.repr ◁ retraction (η_ T.repr T.reprᘁ)) =
      𝟙 (S.repr ⊗ 𝟙_ C) := by
    rw [← whiskerLeft_comp, IsSplitMono.id, whiskerLeft_id]
  have hST' : IsZero (S.repr ⊗ (T.repr ⊗ T.reprᘁ)) := hS0.of_iso (α_ S.repr T.repr T.reprᘁ).symm
  have h0' : S.repr ◁ η_ T.repr T.reprᘁ = 0 := hST'.eq_of_tgt _ _
  rw [h0', zero_comp] at h1
  exact Simple.not_isZero S.repr
    (((Limits.IsZero.iff_id_eq_zero _).mpr h1.symm).of_iso (ρ_ S.repr).symm)

omit [Linear ℂ C] [MonoidalLinear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
/-- Tensor powers `gPow X n` of a nonzero object are nonzero. -/
private lemma not_isZero_gPow {X : C} (hX : ¬ IsZero X) : ∀ n : ℕ, ¬ IsZero (gPow X n)
  | 0 => Simple.not_isZero (𝟙_ C)
  | n + 1 => not_isZero_tensor_of_not_isZero (not_isZero_gPow hX n) hX

/-- In a braided category, `(X ⊗ Y) ⊗ (Z ⊗ W) ≅ (X ⊗ Z) ⊗ (Y ⊗ W)`. -/
private def tensorFourSwapIso [BraidedCategory C] (X Y Z W : C) :
    (X ⊗ Y) ⊗ (Z ⊗ W) ≅ (X ⊗ Z) ⊗ (Y ⊗ W) :=
  α_ X Y (Z ⊗ W) ≪≫
    whiskerLeftIso X ((α_ Y Z W).symm ≪≫ whiskerRightIso (β_ Y Z) W ≪≫ α_ Z Y W) ≪≫
    (α_ X Z (Y ⊗ W)).symm

/-- In a braided category, `gPow (X ⊗ Y) n ≅ gPow X n ⊗ gPow Y n`. -/
private def gPowTensorIso [BraidedCategory C] (X Y : C) :
    ∀ n : ℕ, gPow (X ⊗ Y) n ≅ gPow X n ⊗ gPow Y n
  | 0 => (λ_ (𝟙_ C)).symm
  | n + 1 => tensorIso (gPowTensorIso X Y n) (Iso.refl (X ⊗ Y)) ≪≫
      tensorFourSwapIso (gPow X n) (gPow Y n) X Y

/-- `gPow (gPow X m) n ≅ gPow X (n * m)`. -/
private def gPowMulIso (X : C) (m : ℕ) : ∀ n : ℕ, gPow (gPow X m) n ≅ gPow X (n * m)
  | 0 => by simpa using Iso.refl (𝟙_ C)
  | n + 1 => tensorIso (gPowMulIso X m n) (Iso.refl (gPow X m)) ≪≫
      gPowAddIso X (n * m) m ≪≫ eqToIso (congrArg (gPow X) (by ring))

/-- For any object `X` in a fusion subcategory `P`, `(gPow X n).obj ≅ gPow X.obj n`. -/
private def fullSubcategoryGPowIso {P : ObjectProperty C} [IsFusionSubcategory P]
    {X : P.FullSubcategory} {Y : C} (e : X.obj ≅ Y) :
    ∀ n : ℕ, (gPow X n).obj ≅ gPow Y n
  | 0 => Iso.refl (𝟙_ C)
  | n + 1 => tensorIso (fullSubcategoryGPowIso e n) e

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- Any fusion subcategory `P` contains `gPow X n` whenever `P X`. -/
lemma prop_gPow {P : ObjectProperty C} [IsFusionSubcategory P] {X : C} (hX : P X) :
    ∀ n : ℕ, P (gPow X n)
  | 0 => P.prop_unit
  | n + 1 => P.prop_tensor (prop_gPow hX n) hX

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- If `P` is a fusion subcategory, `P Y`, and `f : X ⟶ Y` is a split monomorphism, then `P X`. -/
lemma prop_of_isSplitMono {P : ObjectProperty C} [IsFusionSubcategory P]
    {X Y : C} (f : X ⟶ Y) [IsSplitMono f] (hY : P Y) : P X := by
  have hP := IsFusionSubcategory.eq_simpleSetObjProp P
  rw [hP] at hY ⊢
  intro S hSX
  apply hY S
  rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff] at hSX ⊢
  obtain ⟨g, hg⟩ := hSX
  exact ⟨g ≫ f, fun h0 ↦ hg <| by
    have := congrArg (· ≫ retraction f) h0
    simpa [Category.assoc] using this⟩

omit [Linear ℂ C] [MonoidalLinear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
/-- If `P` is a fusion subcategory, `P (S ⊗ Y)` and `P S` with `Simple S`, then `P Y`. -/
private lemma prop_right_of_tensor {P : ObjectProperty C} [IsFusionSubcategory P]
    {S Y : C} [Simple S] (hS : P S) (hSY : P (S ⊗ Y)) : P Y := by
  have _ : IsSplitMono (η_ (ᘁS : C) S) :=
    isSplitMono_of_nonzero_from_simple (coevaluation_leftDual_ne_zero S)
  let m : Y ⟶ (ᘁS : C) ⊗ (S ⊗ Y) :=
    (λ_ Y).inv ≫ (η_ (ᘁS : C) S) ▷ Y ≫ (α_ (ᘁS : C) S Y).hom
  let r : (ᘁS : C) ⊗ (S ⊗ Y) ⟶ Y :=
    (α_ (ᘁS : C) S Y).inv ≫ (retraction (η_ (ᘁS : C) S)) ▷ Y ≫ (λ_ Y).hom
  have hmr : m ≫ r = 𝟙 Y := by
    dsimp [m, r]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, IsSplitMono.id, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id]
  have _ : IsSplitMono m := IsSplitMono.mk' ⟨r, hmr⟩
  exact prop_of_isSplitMono m (P.prop_tensor (IsFusionSubcategory.leftDual hS) hSY)

omit [Linear ℂ C] [MonoidalLinear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
/-- If `P` is a fusion subcategory, `P (X ⊗ T)` and `P T` with `Simple T`, then `P X`. -/
private lemma prop_left_of_tensor {P : ObjectProperty C} [IsFusionSubcategory P]
    {X T : C} [Simple T] (hT : P T) (hXT : P (X ⊗ T)) : P X := by
  have _ : IsSplitMono (η_ T (Tᘁ)) :=
    isSplitMono_of_nonzero_from_simple (coevaluation_rightDual_ne_zero T)
  let m : X ⟶ (X ⊗ T) ⊗ Tᘁ :=
    (ρ_ X).inv ≫ X ◁ (η_ T (Tᘁ)) ≫ (α_ X T (Tᘁ)).inv
  let r : (X ⊗ T) ⊗ Tᘁ ⟶ X :=
    (α_ X T (Tᘁ)).hom ≫ X ◁ (retraction (η_ T (Tᘁ))) ≫ (ρ_ X).hom
  have hmr : m ≫ r = 𝟙 X := by
    dsimp [m, r]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, IsSplitMono.id, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  have _ : IsSplitMono m := IsSplitMono.mk' ⟨r, hmr⟩
  exact prop_of_isSplitMono m (P.prop_tensor hXT (IsFusionSubcategory.rightDual hT))

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- If `S, T : C` are simple objects and `P` is a fusion subcategory containing `X ⊗ Y` where
`S ↪ X` and `T ↪ Y` via nonzero morphisms, then `P (S ⊗ T)`. -/
lemma prop_tensor_of_nonzero_homs {P : ObjectProperty C} [IsFusionSubcategory P]
    {S T X Y : C} [Simple S] [Simple T] (f : S ⟶ X) (hf : f ≠ 0) (g : T ⟶ Y) (hg : g ≠ 0)
    (hXY : P (X ⊗ Y)) : P (S ⊗ T) := by
  have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
  have _ : IsSplitMono g := isSplitMono_of_nonzero_from_simple hg
  have hret : (f ⊗ₘ g) ≫ (retraction f ⊗ₘ retraction g) = 𝟙 (S ⊗ T) := by
    rw [tensorHom_comp_tensorHom, IsSplitMono.id, IsSplitMono.id, tensorHom_id, id_whiskerRight]
  have _ : IsSplitMono (f ⊗ₘ g) := IsSplitMono.mk' ⟨retraction f ⊗ₘ retraction g, hret⟩
  exact prop_of_isSplitMono (f ⊗ₘ g) hXY

omit [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] in
/-- Equivalence preserves `Simple`. -/
lemma simple_of_equiv {D : Type*} [Category D] [HasZeroMorphisms D]
    [HasZeroMorphisms C] (e : C ≌ D) (X : C) [Simple X] : Simple (e.functor.obj X) := by
  have hnz : ¬ IsZero (e.functor.obj X) := fun h0 ↦
    Simple.not_isZero X <| (Limits.IsZero.iff_id_eq_zero X).mpr <| by
      have h1 : e.inverse.map (𝟙 (e.functor.obj X)) = 0 := by
        rw [(Limits.IsZero.iff_id_eq_zero _).mp h0, e.inverse.map_zero]
      rw [e.inverse.map_id] at h1
      simpa [Category.assoc] using congrArg (fun u ↦ (e.unitIso.app X).hom ≫ u ≫
        (e.unitIso.app X).inv) h1
  refine ⟨fun {Z} f _ ↦ ⟨fun _ h0 ↦ hnz <| (Limits.IsZero.iff_id_eq_zero _).mpr ?_, fun hf ↦ ?_⟩⟩
  · have h1 := congrArg (inv f ≫ ·) h0
    simp only [IsIso.inv_hom_id, comp_zero] at h1
    exact h1
  · have hfi : e.inverse.map f ≠ 0 := fun h0 ↦ hf <| by
      have h1 := congrArg (fun u ↦ (e.counitIso.app Z).inv ≫ e.functor.map u ≫
        (e.counitIso.app (e.functor.obj X)).hom) h0
      simp only [Functor.map_zero, comp_zero, zero_comp] at h1
      simpa [← e.counitIso.inv.naturality_assoc] using h1
    have _ : Mono (e.inverse.map f) := inferInstance
    let _ : Simple ((𝟭 C).obj X) := ‹Simple X›
    have _ : IsIso (e.inverse.map f ≫ (e.unitIso.app X).inv) :=
      (Simple.mono_isIso_iff_nonzero _).mpr fun h0 ↦ hfi <| by
        simpa using congrArg (· ≫ (e.unitIso.app X).hom) h0
    have _ : IsIso (e.inverse.map f) := IsIso.of_isIso_comp_right _ (e.unitIso.app X).inv
    exact isIso_of_reflects_iso f e.inverse

end Helpers

/-! ### 2. Coprime Subcategory Uniqueness -/

section CoprimeUnique

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]

/-- Every fusion subcategory `P` of `C` inherits `hpos`, `Fintype (SimpleClasses _)`, and
`Nat.card (universalGradingGroup _) ∣ n ^ 2` where `n = FPdim(C)`. -/
lemma card_universalGradingGroup_dvd_fpDim_sq
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    {n : ℕ} (hn : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C = (n : ℝ))
    (P : ObjectProperty C) [IsFusionSubcategory P] :
    let _ := fullSubcategoryRigidCategory P
    Nat.card (universalGradingGroup P.FullSubcategory) ∣ n ^ 2 := by
  let _ := fullSubcategoryRigidCategory P
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp P.FullSubcategory)
  have hWI_C : IsWeaklyIntegral.{w'} ℂ C := ⟨n, hn⟩
  have hWI_P : IsWeaklyIntegral.{w'} ℂ P.FullSubcategory :=
    isWeaklyIntegral_fullSubcategory hWI_C P
  obtain ⟨d, hd⟩ := hWI_P
  have hd_dvd : d ∣ n ^ 2 := frobeniusPerronGlobalDim_subcat_dvd_sq hpos hn P hd
  have hWI_Pad : IsWeaklyIntegral.{w'} ℂ (adjointSubcatProp P.FullSubcategory).FullSubcategory :=
    isWeaklyIntegral_fullSubcategory ⟨d, hd⟩ (adjointSubcatProp P.FullSubcategory)
  obtain ⟨m, hm⟩ := hWI_Pad
  have hprod : (d : ℝ) = (Nat.card (universalGradingGroup P.FullSubcategory) : ℝ) * (m : ℝ) := by
    rw [← hd, frobeniusPerronGlobalDim_eq_card_universalGradingGroup_mul_adjoint.{w'} ℂ, hm]
  have hprod_nat : d = Nat.card (universalGradingGroup P.FullSubcategory) * m := by
    exact_mod_cast hprod
  exact dvd_trans ⟨m, hprod_nat⟩ hd_dvd

omit [Linear ℂ C] [MonoidalLinear ℂ C] [PivotalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
/-- For a fusion subcategory `F` of `C = A ⊠ B` (with coprime dimensions), the left projection
`π₁ = { S ∈ A | ∃ T ∈ B, F (S ⊗ T) }` is a fusion subcategory of `A.FullSubcategory` whose
adjoint simple classes all satisfy `F`. -/
private lemma coprime_proj_subcat
    (A B F : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B]
    [IsFusionSubcategory F] :
    let _ := fullSubcategoryRigidCategory A
    let _ := fullSubcategoryRigidCategory B
    let J₁ : Set (SimpleClasses A.FullSubcategory) :=
      { S | ∃ T : SimpleClasses B.FullSubcategory, F (S.repr.obj ⊗ T.repr.obj) }
    IsFusionSubcategory (simpleSetObjProp J₁) ∧
      ∀ U : SimpleClasses A.FullSubcategory, U ∈ adjointSimpleClosure J₁ → F U.repr.obj := by
  let _ := fullSubcategoryRigidCategory A
  let _ := fullSubcategoryRigidCategory B
  let J₁ : Set (SimpleClasses A.FullSubcategory) :=
    { S | ∃ T : SimpleClasses B.FullSubcategory, F (S.repr.obj ⊗ T.repr.obj) }
  have hFus : IsFusionSubcategory (simpleSetObjProp J₁) := by
    rw [isFusionSubcategory_simpleSetObjProp_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨SimpleClasses.classOf (𝟙_ B.FullSubcategory), ?_⟩
      let e1 : (SimpleClasses.classOf (𝟙_ A.FullSubcategory)).repr.obj ≅ 𝟙_ C :=
        A.ι.mapIso (SimpleClasses.classOfReprIso (𝟙_ A.FullSubcategory))
      let e2 : (SimpleClasses.classOf (𝟙_ B.FullSubcategory)).repr.obj ≅ 𝟙_ C :=
        B.ι.mapIso (SimpleClasses.classOfReprIso (𝟙_ B.FullSubcategory))
      exact F.prop_of_iso (tensorIso e1 e2 ≪≫ λ_ (𝟙_ C)).symm F.prop_unit
    · intro S₁ ⟨T₁, h1⟩ S₂ ⟨T₂, h2⟩ S₃ hS₃
      rw [← SimpleClasses.classOf_repr S₃, simpleMultiplicities_apply_classOf_ne_zero_iff] at hS₃
      obtain ⟨f, hf⟩ := hS₃
      have hnzT : ¬ IsZero (T₁.repr ⊗ T₂.repr) :=
        not_isZero_tensor_of_not_isZero (Simple.not_isZero T₁.repr) (Simple.not_isZero T₂.repr)
      obtain ⟨T₃, g, hg⟩ := exists_simple_to_of_ne_zero hnzT
      refine ⟨T₃, ?_⟩
      have _ : Simple S₃.repr.obj := (simple_iff_simple_obj S₃.repr).1 S₃.2
      have _ : Simple T₃.repr.obj := (simple_iff_simple_obj T₃.repr).1 T₃.2
      have _ : Simple (A.ι.obj S₃.repr) := (simple_iff_simple_obj S₃.repr).1 S₃.2
      have _ : Simple (B.ι.obj T₃.repr) := (simple_iff_simple_obj T₃.repr).1 T₃.2
      have hf' : (A.ι.map f : S₃.repr.obj ⟶ S₁.repr.obj ⊗ S₂.repr.obj) ≠ 0 :=
        fun h0 ↦ hf (ObjectProperty.hom_ext _ h0)
      have hg' : (B.ι.map g : T₃.repr.obj ⟶ T₁.repr.obj ⊗ T₂.repr.obj) ≠ 0 :=
        fun h0 ↦ hg (ObjectProperty.hom_ext _ h0)
      have hprodF : F ((S₁.repr.obj ⊗ S₂.repr.obj) ⊗ (T₁.repr.obj ⊗ T₂.repr.obj)) :=
        F.prop_of_iso (tensorFourSwapIso S₁.repr.obj T₁.repr.obj S₂.repr.obj T₂.repr.obj)
          (F.prop_tensor h1 h2)
      exact prop_tensor_of_nonzero_homs (S := S₃.repr.obj) (T := T₃.repr.obj)
        (A.ι.map f) hf' (B.ι.map g) hg' hprodF
    · intro S ⟨T, hST⟩
      refine ⟨T.dual, ?_⟩
      let eS : S.dual.repr.obj ≅ S.repr.objᘁ := A.ι.mapIso (SimpleClasses.dualReprIso S)
      let eT : T.dual.repr.obj ≅ T.repr.objᘁ := B.ι.mapIso (SimpleClasses.dualReprIso T)
      let eAll : S.dual.repr.obj ⊗ T.dual.repr.obj ≅ (S.repr.obj ⊗ T.repr.obj)ᘁ :=
        tensorIso eS eT ≪≫ β_ S.repr.objᘁ T.repr.objᘁ ≪≫
          (rightDualTensorIso S.repr.obj T.repr.obj).symm
      exact F.prop_of_iso eAll.symm (IsFusionSubcategory.rightDual hST)
  refine ⟨hFus, fun U hU ↦ ?_⟩
  induction hU with
  | of_tensor_rightDual X U hX f hf =>
    obtain ⟨T, hXT⟩ := hX
    have _ : Simple U.repr.obj := (simple_iff_simple_obj U.repr).1 U.2
    have _ : Simple (A.ι.obj U.repr) := (simple_iff_simple_obj U.repr).1 U.2
    have _ : Simple T.repr.obj := (simple_iff_simple_obj T.repr).1 T.2
    have hf' : (A.ι.map f : U.repr.obj ⟶ X.repr.obj ⊗ X.repr.objᘁ) ≠ 0 :=
      fun h0 ↦ hf (ObjectProperty.hom_ext _ h0)
    have hη' : η_ T.repr.obj T.repr.objᘁ ≠ 0 := coevaluation_rightDual_ne_zero T.repr.obj
    have hXT_dual : F ((X.repr.obj ⊗ X.repr.objᘁ) ⊗ (T.repr.obj ⊗ T.repr.objᘁ)) := by
      let eDual : (X.repr.obj ⊗ T.repr.obj)ᘁ ≅ X.repr.objᘁ ⊗ T.repr.objᘁ :=
        rightDualTensorIso X.repr.obj T.repr.obj ≪≫ β_ T.repr.objᘁ X.repr.objᘁ
      let eTot : (X.repr.obj ⊗ T.repr.obj) ⊗ (X.repr.obj ⊗ T.repr.obj)ᘁ ≅
          (X.repr.obj ⊗ X.repr.objᘁ) ⊗ (T.repr.obj ⊗ T.repr.objᘁ) :=
        whiskerLeftIso _ eDual ≪≫ tensorFourSwapIso X.repr.obj T.repr.obj X.repr.objᘁ T.repr.objᘁ
      exact F.prop_of_iso eTot (F.prop_tensor hXT (IsFusionSubcategory.rightDual hXT))
    have hU1 : F (U.repr.obj ⊗ 𝟙_ C) :=
      prop_tensor_of_nonzero_homs (S := U.repr.obj) (T := 𝟙_ C)
        (A.ι.map f) hf' (η_ T.repr.obj T.repr.objᘁ) hη' hXT_dual
    exact F.prop_of_iso (ρ_ U.repr.obj) hU1
  | of_tensor S₁ S₂ U f _ _ hf h1 h2 =>
    have _ : Simple (A.ι.obj U.repr) := (simple_iff_simple_obj U.repr).1 U.2
    have hf' : A.ι.map f ≠ 0 := fun h0 ↦ hf (ObjectProperty.hom_ext _ h0)
    have _ : IsSplitMono (A.ι.map f) := isSplitMono_of_nonzero_from_simple hf'
    exact prop_of_isSplitMono (A.ι.map f) (F.prop_tensor h1 h2)

/-- Every simple constituent of `gPow S n` in a fusion category `D` has universal grading degree
`(degree S)^n`. -/
private lemma degree_of_nonzero_to_gPow {D : Type*} [Category D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
    [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ D)]
    (S : SimpleClasses D) :
    ∀ (n : ℕ) (U : SimpleClasses D) (f : U.repr ⟶ gPow S.repr n), f ≠ 0 →
      universalGradingGroup.degree U = (universalGradingGroup.degree S) ^ n
  | 0, U, f, hf => by
    have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
    have _ : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr hf
    have heq : U = SimpleClasses.classOf (𝟙_ D) :=
      (SimpleClasses.eq_iff_nonempty_iso U (SimpleClasses.classOf (𝟙_ D))).mpr
        ⟨asIso f ≪≫ (SimpleClasses.classOfReprIso (𝟙_ D)).symm⟩
    rw [heq, universalGradingGroup.degree_unit, pow_zero]
  | n + 1, U, f, hf => by
    obtain ⟨V, _, h, g, hh, hg⟩ := exists_simple_of_nonzero_to_tensor_left hf
    let cV := SimpleClasses.classOf V
    let eV := SimpleClasses.classOfReprIso V
    have hg' : eV.hom ≫ g ≠ 0 := fun h0 ↦ hg <| by
      simpa [Category.assoc] using congrArg (eV.inv ≫ ·) h0
    have hh' : h ≫ (eV.inv ▷ S.repr) ≠ 0 := fun h0 ↦ hh <| by
      have h1 := congrArg (· ≫ (eV.hom ▷ S.repr)) h0
      simpa [Category.assoc, ← comp_whiskerRight] using h1
    have hV : universalGradingGroup.degree cV = (universalGradingGroup.degree S) ^ n :=
      degree_of_nonzero_to_gPow S n cV (eV.hom ≫ g) hg'
    rw [universalGradingGroup.degree_mul cV S U (h ≫ (eV.inv ▷ S.repr)) hh', hV, pow_succ]

/-- **Coprime Subcategory Uniqueness**: if a weakly integral complex braided fusion category `C`
(with canonical positive pivotal structure) admits fusion subcategories `A, B` with coprime
integer dimensions `d₁, d₂` and `d₁ * d₂ = FPdim(C)`, then any fusion subcategory `F` of `C` with
`FPdim(F) = d₂` equals `B`. -/
theorem coprime_subcat_unique
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (A B F : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B]
    [IsFusionSubcategory F] {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂)
    (hd₁ : let _ := fullSubcategoryRigidCategory A
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ A.FullSubcategory = (d₁ : ℝ))
    (hd₂ : let _ := fullSubcategoryRigidCategory B
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ B.FullSubcategory = (d₂ : ℝ))
    (hprod : ((d₁ * d₂ : ℕ) : ℝ) = TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C)
    (hF : let _ := fullSubcategoryRigidCategory F
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ F.FullSubcategory = (d₂ : ℝ)) :
    F = B := by
  classical
  let _ := fullSubcategoryRigidCategory A
  let _ := fullSubcategoryRigidCategory B
  let _ := fullSubcategoryRigidCategory F
  let _ := fullSubcategoryPivotalCategory A
  let _ := fullSubcategoryPivotalCategory B
  have hposA : ∀ X : A.FullSubcategory,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ A.FullSubcategory) :=
    fun X ↦ ObjectProperty.hom_ext _ <| by
      rw [leftDim_fullSubcategory A X, hpos X.obj, frobeniusPerronDim_fullSubcategory_eq A ℂ X]; rfl
  have hposB : ∀ X : B.FullSubcategory,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ B.FullSubcategory) :=
    fun X ↦ ObjectProperty.hom_ext _ <| by
      rw [leftDim_fullSubcategory B X, hpos X.obj, frobeniusPerronDim_fullSubcategory_eq B ℂ X]; rfl
  -- Step 1: Deligne decomposition of simple objects of `C`
  obtain ⟨e, he, _, _, _, _⟩ := coprimeDeligneEquiv hpos A B hcop hd₁ hd₂ hprod
  have hbox_iso (S : SimpleClasses A.FullSubcategory) (T : SimpleClasses B.FullSubcategory) :
      e.functor.obj (deligneBox ℂ S.repr T.repr) ≅ S.repr.obj ⊗ T.repr.obj :=
    eqToIso (congrArg (fun G ↦ G.obj (deligneBox ℂ S.repr T.repr)) he) ≪≫
      deligneTensorFunctorObjBoxIso (k := ℂ) A.ι B.ι S.repr T.repr
  have hdecomp : ∀ Z : SimpleClasses C,
      ∃ (S : SimpleClasses A.FullSubcategory) (T : SimpleClasses B.FullSubcategory),
        Nonempty (Z.repr ≅ S.repr.obj ⊗ T.repr.obj) := by
    intro Z
    have _ : Simple (e.inverse.obj Z.repr) := simple_of_equiv e.symm Z.repr
    obtain ⟨⟨S, T⟩, ⟨eST⟩, _⟩ := existsUnique_nonempty_iso_deligneBox ℂ (e.inverse.obj Z.repr)
    exact ⟨S, T, ⟨(e.counitIso.app Z.repr).symm ≪≫ e.functor.mapIso eST ≪≫ hbox_iso S T⟩⟩
  -- Step 2: Left and right projection fusion subcategories `π₁ ⊆ A`, `π₂ ⊆ B`
  let J₁ : Set (SimpleClasses A.FullSubcategory) :=
    { S | ∃ T : SimpleClasses B.FullSubcategory, F (S.repr.obj ⊗ T.repr.obj) }
  let J₂ : Set (SimpleClasses B.FullSubcategory) :=
    { T | ∃ S : SimpleClasses A.FullSubcategory, F (S.repr.obj ⊗ T.repr.obj) }
  obtain ⟨hFus₁, hadj₁⟩ := coprime_proj_subcat A B F
  let _ : IsFusionSubcategory (simpleSetObjProp J₁) := hFus₁
  have hJ₂_eq : J₂ = { T | ∃ S : SimpleClasses A.FullSubcategory, F (T.repr.obj ⊗ S.repr.obj) } :=
    Set.ext fun T ↦ ⟨fun ⟨S, h⟩ ↦ ⟨S, F.prop_of_iso (β_ S.repr.obj T.repr.obj) h⟩,
      fun ⟨S, h⟩ ↦ ⟨S, F.prop_of_iso (β_ T.repr.obj S.repr.obj) h⟩⟩
  obtain ⟨hFus₂', hadj₂'⟩ := coprime_proj_subcat B A F
  have hFus₂ : IsFusionSubcategory (simpleSetObjProp J₂) := by rw [hJ₂_eq]; exact hFus₂'
  let _ : IsFusionSubcategory (simpleSetObjProp J₂) := hFus₂
  have hadj₂ : ∀ U : SimpleClasses B.FullSubcategory, U ∈ adjointSimpleClosure J₂ → F U.repr.obj :=
    fun U hU ↦ hadj₂' U (hJ₂_eq ▸ hU)
  let π₁ := simpleSetObjProp J₁
  let π₂ := simpleSetObjProp J₂
  let _ := fullSubcategoryRigidCategory π₁
  let _ := fullSubcategoryRigidCategory π₂
  let m := Nat.card (universalGradingGroup π₁.FullSubcategory)
  let k := Nat.card (universalGradingGroup π₂.FullSubcategory)
  have hm_dvd : m ∣ d₁ ^ 2 := card_universalGradingGroup_dvd_fpDim_sq hposA hd₁ π₁
  have hk_dvd : k ∣ d₂ ^ 2 := card_universalGradingGroup_dvd_fpDim_sq hposB hd₂ π₂
  have hcop_mk : Nat.Coprime m k :=
    (hcop.pow 2 2).coprime_dvd_left hm_dvd |>.coprime_dvd_right hk_dvd
  -- Step 3: For every simple `S ∈ A, T ∈ B` with `F (S ⊗ T)`, both `F S` and `F T` hold.
  have hsplit_F : ∀ (S : SimpleClasses A.FullSubcategory) (T : SimpleClasses B.FullSubcategory),
      F (S.repr.obj ⊗ T.repr.obj) → F S.repr.obj ∧ F T.repr.obj := by
    intro S T hST
    have hS_J₁ : S ∈ J₁ := ⟨T, hST⟩
    have hT_J₂ : T ∈ J₂ := ⟨S, hST⟩
    have hpow_Sm_F : F (gPow S.repr.obj m) := by
      have hsub : π₁ (gPow S.repr m) := prop_gPow ((simpleSetObjProp_repr_iff J₁ S).mpr hS_J₁) m
      let Sπ : SimpleClasses π₁.FullSubcategory :=
        (simpleClassesFullSubcategoryEquiv π₁).symm ⟨S, (simpleSetObjProp_repr_iff J₁ S).mpr hS_J₁⟩
      have hF_of_nz : ∀ U : SimpleClasses A.FullSubcategory,
          (∃ f : U.repr ⟶ gPow S.repr m, f ≠ 0) → F U.repr.obj := by
        intro U ⟨f, hf⟩
        have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
        have hUπ : π₁ U.repr := prop_of_isSplitMono f hsub
        let Uπ : SimpleClasses π₁.FullSubcategory :=
          (simpleClassesFullSubcategoryEquiv π₁).symm ⟨U, hUπ⟩
        let eS := simpleClassesFullSubcategoryEquivSymmReprIso π₁
          ⟨S, (simpleSetObjProp_repr_iff J₁ S).mpr hS_J₁⟩
        let eU := simpleClassesFullSubcategoryEquivSymmReprIso π₁ ⟨U, hUπ⟩
        let egPow := fullSubcategoryGPowIso eS m
        let fπ : Uπ.repr ⟶ gPow Sπ.repr m :=
          π₁.homMk (eU.hom ≫ f ≫ egPow.inv)
        have hfπ : fπ ≠ 0 := fun h0 ↦ hf <| by
          have h1 : eU.hom ≫ f ≫ egPow.inv = 0 := congrArg InducedCategory.Hom.hom h0
          have h2 := congrArg (fun u ↦ eU.inv ≫ u ≫ egPow.hom) h1
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
            comp_zero, zero_comp] at h2
          exact h2
        have hdeg : universalGradingGroup.degree Uπ = 1 := by
          rw [degree_of_nonzero_to_gPow Sπ m Uπ fπ hfπ]
          let _ : Fintype (universalGradingGroup π₁.FullSubcategory) := Fintype.ofFinite _
          simp [m, Nat.card_eq_fintype_card]
        have hUπ_adj : Uπ.IsAdjoint := (universalGradingGroup.degree_eq_one_iff Uπ).mp hdeg
        have hU_adj := (isAdjoint_fullSubcategory_iff π₁ Uπ).mp hUπ_adj
        rw [Equiv.apply_symm_apply] at hU_adj
        have hJP : { X : SimpleClasses A.FullSubcategory | π₁ X.repr } = J₁ :=
          Set.ext fun X ↦ simpleSetObjProp_repr_iff J₁ X
        rw [hJP] at hU_adj
        exact hadj₁ U hU_adj
      have hA_gpow : A (gPow S.repr.obj m) := prop_gPow S.repr.property m
      let egC := fullSubcategoryGPowIso (Iso.refl S.repr.obj) m
      rw [IsFusionSubcategory.eq_simpleSetObjProp F]
      intro W hW
      rw [← SimpleClasses.classOf_repr W, simpleMultiplicities_apply_classOf_ne_zero_iff] at hW
      obtain ⟨f, hf⟩ := hW
      have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
      have hWA : A W.repr := prop_of_isSplitMono f hA_gpow
      let U := (simpleClassesFullSubcategoryEquiv A).symm ⟨W, hWA⟩
      let eU := simpleClassesFullSubcategoryEquivSymmReprIso A ⟨W, hWA⟩
      let fA : U.repr ⟶ gPow S.repr m := A.homMk (eU.hom ≫ f ≫ egC.inv)
      have hfA : fA ≠ 0 := fun h0 ↦ hf <| by
        have h1 : eU.hom ≫ f ≫ egC.inv = 0 := congrArg InducedCategory.Hom.hom h0
        have h2 := congrArg (fun u ↦ eU.inv ≫ u ≫ egC.hom) h1
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
          comp_zero, zero_comp] at h2
        exact h2
      exact F.prop_of_iso eU (hF_of_nz U ⟨fA, hfA⟩)
    have hpow_Tk_F : F (gPow T.repr.obj k) := by
      have hsub : π₂ (gPow T.repr k) := prop_gPow ((simpleSetObjProp_repr_iff J₂ T).mpr hT_J₂) k
      let Tπ : SimpleClasses π₂.FullSubcategory :=
        (simpleClassesFullSubcategoryEquiv π₂).symm ⟨T, (simpleSetObjProp_repr_iff J₂ T).mpr hT_J₂⟩
      have hF_of_nz : ∀ U : SimpleClasses B.FullSubcategory,
          (∃ f : U.repr ⟶ gPow T.repr k, f ≠ 0) → F U.repr.obj := by
        intro U ⟨f, hf⟩
        have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
        have hUπ : π₂ U.repr := prop_of_isSplitMono f hsub
        let Uπ : SimpleClasses π₂.FullSubcategory :=
          (simpleClassesFullSubcategoryEquiv π₂).symm ⟨U, hUπ⟩
        let eT := simpleClassesFullSubcategoryEquivSymmReprIso π₂
          ⟨T, (simpleSetObjProp_repr_iff J₂ T).mpr hT_J₂⟩
        let eU := simpleClassesFullSubcategoryEquivSymmReprIso π₂ ⟨U, hUπ⟩
        let egPow := fullSubcategoryGPowIso eT k
        let fπ : Uπ.repr ⟶ gPow Tπ.repr k :=
          π₂.homMk (eU.hom ≫ f ≫ egPow.inv)
        have hfπ : fπ ≠ 0 := fun h0 ↦ hf <| by
          have h1 : eU.hom ≫ f ≫ egPow.inv = 0 := congrArg InducedCategory.Hom.hom h0
          have h2 := congrArg (fun u ↦ eU.inv ≫ u ≫ egPow.hom) h1
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
            comp_zero, zero_comp] at h2
          exact h2
        have hdeg : universalGradingGroup.degree Uπ = 1 := by
          rw [degree_of_nonzero_to_gPow Tπ k Uπ fπ hfπ]
          let _ : Fintype (universalGradingGroup π₂.FullSubcategory) := Fintype.ofFinite _
          simp [k, Nat.card_eq_fintype_card]
        have hUπ_adj : Uπ.IsAdjoint := (universalGradingGroup.degree_eq_one_iff Uπ).mp hdeg
        have hU_adj := (isAdjoint_fullSubcategory_iff π₂ Uπ).mp hUπ_adj
        rw [Equiv.apply_symm_apply] at hU_adj
        have hJP : { X : SimpleClasses B.FullSubcategory | π₂ X.repr } = J₂ :=
          Set.ext fun X ↦ simpleSetObjProp_repr_iff J₂ X
        rw [hJP] at hU_adj
        exact hadj₂ U hU_adj
      have hB_gpow : B (gPow T.repr.obj k) := prop_gPow T.repr.property k
      let egC := fullSubcategoryGPowIso (Iso.refl T.repr.obj) k
      rw [IsFusionSubcategory.eq_simpleSetObjProp F]
      intro W hW
      rw [← SimpleClasses.classOf_repr W, simpleMultiplicities_apply_classOf_ne_zero_iff] at hW
      obtain ⟨f, hf⟩ := hW
      have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
      have hWB : B W.repr := prop_of_isSplitMono f hB_gpow
      let U := (simpleClassesFullSubcategoryEquiv B).symm ⟨W, hWB⟩
      let eU := simpleClassesFullSubcategoryEquivSymmReprIso B ⟨W, hWB⟩
      let fB : U.repr ⟶ gPow T.repr k := B.homMk (eU.hom ≫ f ≫ egC.inv)
      have hfB : fB ≠ 0 := fun h0 ↦ hf <| by
        have h1 : eU.hom ≫ f ≫ egC.inv = 0 := congrArg InducedCategory.Hom.hom h0
        have h2 := congrArg (fun u ↦ eU.inv ≫ u ≫ egC.hom) h1
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
          comp_zero, zero_comp] at h2
        exact h2
      exact F.prop_of_iso eU (hF_of_nz U ⟨fB, hfB⟩)
    have hpow_Tm_F : F (gPow T.repr.obj m) := by
      have hSTm : F (gPow S.repr.obj m ⊗ gPow T.repr.obj m) :=
        F.prop_of_iso (gPowTensorIso S.repr.obj T.repr.obj m) (prop_gPow hST m)
      have _ : Simple S.repr.obj := (simple_iff_simple_obj S.repr).1 S.2
      obtain ⟨S₀, f₀, hf₀⟩ := exists_simple_to_of_ne_zero
        (not_isZero_gPow (Simple.not_isZero S.repr.obj) m)
      have _ : IsSplitMono f₀ := isSplitMono_of_nonzero_from_simple hf₀
      have hS₀_F : F S₀.repr := prop_of_isSplitMono f₀ hpow_Sm_F
      have _ : IsSplitMono (f₀ ▷ gPow T.repr.obj m) :=
        IsSplitMono.mk' ⟨(retraction f₀) ▷ gPow T.repr.obj m, by
          rw [← comp_whiskerRight, IsSplitMono.id, id_whiskerRight]⟩
      have hS₀Tm : F (S₀.repr ⊗ gPow T.repr.obj m) :=
        prop_of_isSplitMono (f₀ ▷ gPow T.repr.obj m) hSTm
      exact prop_right_of_tensor hS₀_F hS₀Tm
    have hTF : F T.repr.obj := by
      have hk_pos : 0 < k := Nat.card_pos
      by_cases hk1 : k = 1
      · rw [hk1] at hpow_Tk_F
        exact F.prop_of_iso (λ_ T.repr.obj) hpow_Tk_F
      · have hk_gt : 1 < k := lt_of_le_of_ne hk_pos (Ne.symm hk1)
        let _ : NeZero k := ⟨hk_pos.ne'⟩
        let _ : Fact (1 < k) := ⟨hk_gt⟩
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime m k).mpr hcop_mk
        let a : ℕ := (u⁻¹ : (ZMod k)ˣ).1.val
        have ha_mod : (a * m) % k = 1 := by
          have hz : ((a * m : ℕ) : ZMod k) = 1 := by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu]; exact Units.inv_mul u
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_one] at hval
          exact hval
        let b : ℕ := (a * m) / k
        have hab : a * m = b * k + 1 := by
          have hdiv := Nat.div_add_mod (a * m) k
          rw [ha_mod, mul_comm k b] at hdiv; exact hdiv.symm
        have ham_F : F (gPow T.repr.obj (a * m)) :=
          F.prop_of_iso (gPowMulIso T.repr.obj m a) (prop_gPow hpow_Tm_F a)
        have hbk_F : F (gPow T.repr.obj (b * k)) :=
          F.prop_of_iso (gPowMulIso T.repr.obj k b) (prop_gPow hpow_Tk_F b)
        have hbkT_F : F (gPow T.repr.obj (b * k) ⊗ T.repr.obj) :=
          F.prop_of_iso (eqToIso (congrArg (gPow T.repr.obj) hab)) ham_F
        have _ : Simple T.repr.obj := (simple_iff_simple_obj T.repr).1 T.2
        obtain ⟨T₀, g₀, hg₀⟩ := exists_simple_to_of_ne_zero
          (not_isZero_gPow (Simple.not_isZero T.repr.obj) (b * k))
        have _ : IsSplitMono g₀ := isSplitMono_of_nonzero_from_simple hg₀
        have hT₀_F : F T₀.repr := prop_of_isSplitMono g₀ hbk_F
        have _ : IsSplitMono (g₀ ▷ T.repr.obj) :=
          IsSplitMono.mk' ⟨(retraction g₀) ▷ T.repr.obj, by
            rw [← comp_whiskerRight, IsSplitMono.id, id_whiskerRight]⟩
        exact prop_right_of_tensor hT₀_F (prop_of_isSplitMono (g₀ ▷ T.repr.obj) hbkT_F)
    have _ : Simple T.repr.obj := (simple_iff_simple_obj T.repr).1 T.2
    exact ⟨prop_left_of_tensor hTF hST, hTF⟩
  -- Step 4: `F ∩ A` and `F ∩ B` split `F`, so `FPdim(F ∩ A) ∣ gcd(d₁^2, d₂) = 1`, hence `F ≤ B`
  let FA : ObjectProperty A.FullSubcategory :=
    simpleSetObjProp { S : SimpleClasses A.FullSubcategory | F S.repr.obj }
  have hFA_fus : IsFusionSubcategory FA := by
    rw [isFusionSubcategory_simpleSetObjProp_iff]
    refine ⟨F.prop_of_iso (A.ι.mapIso (SimpleClasses.classOfReprIso (𝟙_ A.FullSubcategory))).symm
        F.prop_unit,
      fun S₁ h₁ S₂ h₂ U hU ↦ ?_,
      fun S hS ↦ F.prop_of_iso (A.ι.mapIso (SimpleClasses.dualReprIso S)).symm
        (IsFusionSubcategory.rightDual hS)⟩
    rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
    obtain ⟨f, hf⟩ := hU
    have _ : Simple (A.ι.obj U.repr) := (simple_iff_simple_obj U.repr).1 U.2
    have hf' : A.ι.map f ≠ 0 := fun h0 ↦ hf (ObjectProperty.hom_ext _ h0)
    have _ : IsSplitMono (A.ι.map f) := isSplitMono_of_nonzero_from_simple hf'
    exact show F U.repr.obj from prop_of_isSplitMono (A.ι.map f) (F.prop_tensor h₁ h₂)
  let _ : IsFusionSubcategory FA := hFA_fus
  let _ := fullSubcategoryRigidCategory FA
  let FB : ObjectProperty B.FullSubcategory :=
    simpleSetObjProp { T : SimpleClasses B.FullSubcategory | F T.repr.obj }
  have hFB_fus : IsFusionSubcategory FB := by
    rw [isFusionSubcategory_simpleSetObjProp_iff]
    refine ⟨F.prop_of_iso (B.ι.mapIso (SimpleClasses.classOfReprIso (𝟙_ B.FullSubcategory))).symm
        F.prop_unit,
      fun S₁ h₁ S₂ h₂ U hU ↦ ?_,
      fun S hS ↦ F.prop_of_iso (B.ι.mapIso (SimpleClasses.dualReprIso S)).symm
        (IsFusionSubcategory.rightDual hS)⟩
    rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
    obtain ⟨f, hf⟩ := hU
    have _ : Simple (B.ι.obj U.repr) := (simple_iff_simple_obj U.repr).1 U.2
    have hf' : B.ι.map f ≠ 0 := fun h0 ↦ hf (ObjectProperty.hom_ext _ h0)
    have _ : IsSplitMono (B.ι.map f) := isSplitMono_of_nonzero_from_simple hf'
    exact show F U.repr.obj from prop_of_isSplitMono (B.ι.map f) (F.prop_tensor h₁ h₂)
  let _ : IsFusionSubcategory FB := hFB_fus
  let _ := fullSubcategoryRigidCategory FB
  obtain ⟨rA, hrA⟩ := isWeaklyIntegral_fullSubcategory (⟨d₁, hd₁⟩ : IsWeaklyIntegral.{w'} ℂ _) FA
  obtain ⟨rB, hrB⟩ := isWeaklyIntegral_fullSubcategory (⟨d₂, hd₂⟩ : IsWeaklyIntegral.{w'} ℂ _) FB
  -- Every simple of `F` corresponds uniquely to `(S, T) ∈ FA × FB`
  have hbox_simple (S : SimpleClasses A.FullSubcategory) (T : SimpleClasses B.FullSubcategory) :
      Simple (S.repr.obj ⊗ T.repr.obj) := by
    let _ := simple_of_equiv e (deligneBox ℂ S.repr T.repr)
    exact Simple.of_iso (hbox_iso S T).symm
  let φ : SimpleClasses FA.FullSubcategory × SimpleClasses FB.FullSubcategory →
      SimpleClasses F.FullSubcategory := fun p ↦
    let S := (simpleClassesFullSubcategoryEquiv FA p.1).1
    let T := (simpleClassesFullSubcategoryEquiv FB p.2).1
    have hS : F S.repr.obj :=
      (simpleSetObjProp_repr_iff _ S).mp (simpleClassesFullSubcategoryEquiv FA p.1).2
    have hT : F T.repr.obj :=
      (simpleSetObjProp_repr_iff _ T).mp (simpleClassesFullSubcategoryEquiv FB p.2).2
    let _ := hbox_simple S T
    (simpleClassesFullSubcategoryEquiv F).symm
      ⟨SimpleClasses.classOf (S.repr.obj ⊗ T.repr.obj),
        F.prop_of_iso (SimpleClasses.classOfReprIso _).symm (F.prop_tensor hS hT)⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro p₁ p₂ hp
      have h1 := congrArg (fun x ↦ (simpleClassesFullSubcategoryEquiv F x).1) hp
      simp only [φ, Equiv.apply_symm_apply] at h1
      let S₁ := (simpleClassesFullSubcategoryEquiv FA p₁.1).1
      let T₁ := (simpleClassesFullSubcategoryEquiv FB p₁.2).1
      let S₂ := (simpleClassesFullSubcategoryEquiv FA p₂.1).1
      let T₂ := (simpleClassesFullSubcategoryEquiv FB p₂.2).1
      let _ := hbox_simple S₁ T₁
      let _ := hbox_simple S₂ T₂
      obtain ⟨e12⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp h1
      have hbox_eq : deligneSimpleClassesEquiv ℂ (S₁, T₁) = deligneSimpleClassesEquiv ℂ (S₂, T₂) :=
        (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr <|
          ⟨e.unitIso.app (deligneBox ℂ S₁.repr T₁.repr) ≪≫
            e.inverse.mapIso (hbox_iso S₁ T₁ ≪≫ e12 ≪≫ (hbox_iso S₂ T₂).symm) ≪≫
            (e.unitIso.app (deligneBox ℂ S₂.repr T₂.repr)).symm⟩
      have hpair := (deligneSimpleClassesEquiv ℂ).injective hbox_eq
      exact Prod.ext
        ((simpleClassesFullSubcategoryEquiv FA).injective (Subtype.ext (congrArg Prod.fst hpair)))
        ((simpleClassesFullSubcategoryEquiv FB).injective (Subtype.ext (congrArg Prod.snd hpair)))
    · intro W
      let Z := (simpleClassesFullSubcategoryEquiv F W).1
      have hZF : F Z.repr := (simpleClassesFullSubcategoryEquiv F W).2
      obtain ⟨S, T, ⟨eZ⟩⟩ := hdecomp Z
      obtain ⟨hSF, hTF⟩ := hsplit_F S T (F.prop_of_iso eZ hZF)
      refine ⟨((simpleClassesFullSubcategoryEquiv FA).symm
          ⟨S, (simpleSetObjProp_repr_iff _ S).mpr hSF⟩,
        (simpleClassesFullSubcategoryEquiv FB).symm
          ⟨T, (simpleSetObjProp_repr_iff _ T).mpr hTF⟩), ?_⟩
      apply (simpleClassesFullSubcategoryEquiv F).injective
      apply Subtype.ext
      simp only [φ, Equiv.apply_symm_apply]
      let _ := hbox_simple S T
      exact (SimpleClasses.eq_iff_nonempty_iso _ Z).mpr
        ⟨SimpleClasses.classOfReprIso (S.repr.obj ⊗ T.repr.obj) ≪≫ eZ.symm⟩
  have hdim_F_prod : (d₂ : ℝ) = (rA : ℝ) * (rB : ℝ) := by
    rw [← hF, ← hrA, ← hrB, frobeniusPerronGlobalDim_def, frobeniusPerronGlobalDim_def,
      frobeniusPerronGlobalDim_def, Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Fintype.sum_bijective φ hφ_bij _ _ fun p ↦ ?_).symm
    let S := (simpleClassesFullSubcategoryEquiv FA p.1).1
    let T := (simpleClassesFullSubcategoryEquiv FB p.2).1
    let _ := hbox_simple S T
    have hdimφ : TauCeti.frobeniusPerronDim.{w'} ℂ (φ p).repr =
        TauCeti.frobeniusPerronDim.{w'} ℂ p.1.repr *
          TauCeti.frobeniusPerronDim.{w'} ℂ p.2.repr := by
      rw [frobeniusPerronDim_fullSubcategory_eq F ℂ (φ p).repr,
        frobeniusPerronDim_eq_of_iso ℂ (simpleClassesFullSubcategoryEquivSymmReprIso F _),
        frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso (S.repr.obj ⊗ T.repr.obj)),
        frobeniusPerronDim_tensorObj,
        ← frobeniusPerronDim_fullSubcategory_eq A ℂ S.repr,
        ← frobeniusPerronDim_fullSubcategory_eq B ℂ T.repr,
        frobeniusPerronDim_eq_of_iso ℂ (simpleClassesFullSubcategoryEquivReprIso FA p.1),
        frobeniusPerronDim_eq_of_iso ℂ (simpleClassesFullSubcategoryEquivReprIso FB p.2),
        ← frobeniusPerronDim_fullSubcategory_eq FA ℂ p.1.repr,
        ← frobeniusPerronDim_fullSubcategory_eq FB ℂ p.2.repr]
    rw [hdimφ, mul_pow]
  have hrA_dvd_d2 : rA ∣ d₂ := ⟨rB, by exact_mod_cast hdim_F_prod⟩
  have hrA_dvd_d1sq : rA ∣ d₁ ^ 2 := frobeniusPerronGlobalDim_subcat_dvd_sq hposA hd₁ FA hrA
  have hrA_eq_one : rA = 1 :=
    Nat.eq_one_of_dvd_coprimes (hcop.pow_left 2) hrA_dvd_d1sq hrA_dvd_d2
  -- Every simple `S ∈ FA` is iso to `𝟙_ C`
  have hFA_unit : ∀ S : SimpleClasses A.FullSubcategory, F S.repr.obj →
      Nonempty (S.repr.obj ≅ 𝟙_ C) := by
    intro S hSF
    by_contra hne
    have hneA : S ≠ SimpleClasses.classOf (𝟙_ A.FullSubcategory) := fun heq ↦ hne <| by
      rw [heq]; exact ⟨A.ι.mapIso (SimpleClasses.classOfReprIso (𝟙_ A.FullSubcategory))⟩
    let S' : SimpleClasses FA.FullSubcategory :=
      (simpleClassesFullSubcategoryEquiv FA).symm ⟨S, (simpleSetObjProp_repr_iff _ S).mpr hSF⟩
    let U' : SimpleClasses FA.FullSubcategory := SimpleClasses.classOf (𝟙_ FA.FullSubcategory)
    have hSU : S' ≠ U' := fun heq ↦ hneA <| by
      have h1 := congrArg (fun x ↦ (simpleClassesFullSubcategoryEquiv FA x).1) heq
      rw [Equiv.apply_symm_apply, simpleClassesFullSubcategoryEquiv_classOf] at h1
      let _ : Simple (𝟙_ FA.FullSubcategory).obj :=
        (simple_iff_simple_obj (𝟙_ FA.FullSubcategory)).1 inferInstance
      exact h1.trans ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨Iso.refl _⟩)
    have hsum_ge :
        TauCeti.frobeniusPerronDim.{w'} ℂ U'.repr ^ 2 +
          TauCeti.frobeniusPerronDim.{w'} ℂ S'.repr ^ 2 ≤
          TauCeti.frobeniusPerronGlobalDim.{w'} ℂ FA.FullSubcategory := by
      rw [frobeniusPerronGlobalDim_def]
      have hsub : ({U', S'} : Finset (SimpleClasses FA.FullSubcategory)) ⊆ Finset.univ :=
        Finset.subset_univ _
      calc TauCeti.frobeniusPerronDim.{w'} ℂ U'.repr ^ 2 +
            TauCeti.frobeniusPerronDim.{w'} ℂ S'.repr ^ 2
          = ∑ x ∈ ({U', S'} : Finset (SimpleClasses FA.FullSubcategory)),
              TauCeti.frobeniusPerronDim.{w'} ℂ x.repr ^ 2 := by
              rw [Finset.sum_pair hSU.symm]
        _ ≤ ∑ x : SimpleClasses FA.FullSubcategory,
              TauCeti.frobeniusPerronDim.{w'} ℂ x.repr ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hU1 : TauCeti.frobeniusPerronDim.{w'} ℂ U'.repr = 1 := by
      rw [frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso _),
        frobeniusPerronDim_tensorUnit]
    have hSpos : 0 < TauCeti.frobeniusPerronDim.{w'} ℂ S'.repr ^ 2 :=
      sq_pos_of_pos (frobeniusPerronDim_pos_of_simple ℂ S'.repr)
    rw [hrA, hrA_eq_one, Nat.cast_one, hU1, one_pow] at hsum_ge
    linarith
  -- Hence `F ≤ B`, and equality of `FPdim` forces `F = B`
  have hF_le_B : ∀ Z : SimpleClasses C, F Z.repr → B Z.repr := by
    intro Z hZF
    obtain ⟨S, T, ⟨eZ⟩⟩ := hdecomp Z
    obtain ⟨hSF, _⟩ := hsplit_F S T (F.prop_of_iso eZ hZF)
    obtain ⟨eS⟩ := hFA_unit S hSF
    exact B.prop_of_iso (eZ ≪≫ whiskerRightIso eS T.repr.obj ≪≫ λ_ T.repr.obj).symm T.repr.property
  have hB_le_F : ∀ Z : SimpleClasses C, B Z.repr → F Z.repr := by
    intro Z hZB
    by_contra hZF
    have hsub : Finset.univ.filter (fun W : SimpleClasses C ↦ F W.repr) ⊆
        Finset.univ.filter (fun W : SimpleClasses C ↦ B W.repr) := fun W hW ↦ by
      rw [Finset.mem_filter] at hW ⊢; exact ⟨Finset.mem_univ _, hF_le_B W hW.2⟩
    have hlt := Finset.sum_lt_sum_of_subset (f := fun W : SimpleClasses C ↦
        TauCeti.frobeniusPerronDim.{w'} ℂ W.repr ^ 2) hsub
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZB⟩)
      (fun h ↦ hZF (Finset.mem_filter.mp h).2)
      (sq_pos_of_pos (frobeniusPerronDim_pos_of_simple ℂ Z.repr))
      (fun _ _ _ ↦ sq_nonneg _)
    rw [← frobeniusPerronGlobalDim_fullSubcategory F ℂ,
      ← frobeniusPerronGlobalDim_fullSubcategory B ℂ, hF, hd₂] at hlt
    exact lt_irrefl _ hlt
  rw [IsFusionSubcategory.eq_simpleSetObjProp F, IsFusionSubcategory.eq_simpleSetObjProp B]
  congr 1
  exact Set.ext fun Z ↦ ⟨hF_le_B Z, hB_le_F Z⟩

end CoprimeUnique

end PaperLib.CategoryTheory
