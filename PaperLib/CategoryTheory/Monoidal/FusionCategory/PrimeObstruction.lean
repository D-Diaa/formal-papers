module

public import PaperLib.CategoryTheory.Monoidal.FusionCategory.PrimeFixedSimple

/-!
# Prime-Dimension Adjoint Obstruction for Braided Nilpotent Fusion Categories

This module proves the prime-dimension adjoint-splitting obstruction needed for the
Drinfeld–Gelaki–Nikshych–Ostrik prime-power factorization theorem (`[DGNO10, Theorem 1.1]`):

A braided nilpotent complex fusion category `C` of Frobenius–Perron dimension `q * N`
(`q` prime, `Nat.Coprime q N`, `Nat.Coprime q |U(C)|`) cannot have its adjoint subcategory
`C_ad` decompose as `A ⊠ D` with `FPdim(A) = q` and `FPdim(D) = dD` coprime to `q`.

## References
- `[DGNO10]` V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik,
  *On braided fusion categories, I*, Selecta Math. (N.S.) 16 (2010), 1–119, Theorem 1.1.
  DOI: `10.1007/s00029-010-0017-z`.
- `[GN08]` S. Gelaki, D. Nikshych,
  *Nilpotent fusion categories*, Adv. Math. 217 (2008), 1053–1071.
  DOI: `10.1016/j.aim.2007.08.001`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory TauCeti
open scoped MonObj

namespace PaperLib.CategoryTheory

noncomputable section

universe v u

section PrimeObstruction

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{0} C] [Fintype (SimpleClasses C)]

/-- Bosonic contradiction: if `C` is braided nilpotent of dimension `q * N` (`Nat.Coprime q N`)
with `C_ad` splitting as `A ⊠ D` (`FPdim(A) = q`), and `g ∈ A` is a transparent prime-order boson
fixing some simple `Z : C`, then we derive `False` via cyclic de-equivariantization
`E := Mod C d.algebra`. -/
theorem not_fixed_simple_of_cyclicBoson_adjoint_split
    (hNil : IsNilpotentFusion C)
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    {q N dD : ℕ} (hq : Nat.Prime q) (hcopN : Nat.Coprime q N) (hcopD : Nat.Coprime q dD)
    (hdim : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = ((q * N : ℕ) : ℝ))
    (A D : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory D]
    (hA_ad : A ≤ adjointSubcatProp C) (hD_ad : D ≤ adjointSubcatProp C)
    (hA_dim : let _ := fullSubcategoryRigidCategory A
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ A.FullSubcategory = (q : ℝ))
    (hD_dim : let _ := fullSubcategoryRigidCategory D
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ D.FullSubcategory = (dD : ℝ))
    (hCad_dim : let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ (adjointSubcatProp C).FullSubcategory =
        ((q * dD : ℕ) : ℝ))
    (g : InvertibleSimpleClasses.{0} ℂ C) (hord : orderOf g = q) (hgA : A g.1.repr)
    (hg_trans : ∀ Y : C, (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = 𝟙 (g.1.repr ⊗ Y))
    (hg_bos : (β_ g.1.repr g.1.repr).hom = 𝟙 (g.1.repr ⊗ g.1.repr))
    (Z : C) [Simple Z] (hfix : Nonempty (g.1.repr ⊗ Z ≅ Z)) : False := by
  classical
  let _ := fullSubcategoryRigidCategory A
  let _ := fullSubcategoryRigidCategory D
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : Fact (1 < q) := ⟨hq.one_lt⟩
  have hpow_q : g ^ q = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hφ_ne : Nonempty (gPow g.1.repr q ≅ 𝟙_ C) := by
    obtain ⟨ep⟩ := gPow_nonempty_iso_pow_repr g q
    exact ⟨ep ≪≫ eqToIso (congrArg (fun x : InvertibleSimpleClasses.{0} ℂ C ↦ x.1.repr) hpow_q) ≪≫
      SimpleClasses.classOfReprIso (𝟙_ C)⟩
  let d : CyclicBosonAlgebra C :=
    { g := g.1.repr
      q := q
      hq := hq.pos
      hg_boson := hg_bos
      hg_trans := hg_trans
      φ := Classical.choice hφ_ne }
  have hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C) :=
    gPow_isEmpty_iso_unit_of_orderOf g hord
  let _ := d.monObj
  let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := preservesColimits_tensorLeft
  let _ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) :=
    preservesColimits_tensorRight
  let E := CategoryTheory.Mod C d.algebra
  let _ : Abelian E := modAbelian (C := C) (A := d.algebra)
  let _ : Linear ℂ E := modLinear (C := C) (A := d.algebra)
  let _ : MonoidalPreadditive E := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ : MonoidalLinear ℂ E := modMonoidalLinear (C := C) (A := d.algebra)
  let _ : ∀ M N : E, FiniteDimensional ℂ (M ⟶ N) := modFiniteDimensional
  let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory E := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses E) := d.modFiniteSimpleClasses ℂ
  let _ : Fintype (SimpleClasses E) := Fintype.ofFinite _
  let _ : Simple (𝟙_ E) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} E := d.modEssentiallySmall ℂ
  let _ : BraidedCategory E := modBraidedCategory (C := C) (A := d.algebra) d.transparent
  let _ : RigidCategory E := d.modRigidCategory ℂ
  let _ : PivotalCategory E := d.modPivotalCategory hpos
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have hposE : ∀ M : E,
      TauCeti.leftDim M = (TauCeti.frobeniusPerronDim.{0} ℂ M : ℂ) • 𝟙 (𝟙_ E) :=
    d.mod_leftDim_eq_frobeniusPerronDim hpos hg_ord
  have hNilE : IsNilpotentFusion E := d.isNilpotentFusion_mod hpos hg_ord hNil
  have hdimE : TauCeti.frobeniusPerronGlobalDim.{0} ℂ E = (N : ℝ) := by
    rw [d.mod_frobeniusPerronGlobalDim hpos hg_ord, hdim]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    change ((q * N : ℕ) : ℝ) / (q : ℝ) = (N : ℝ)
    push_cast
    exact mul_div_cancel_left₀ _ hq_ne
  -- Define Galois twists `τ j M`
  let τ : ℕ → E → E := fun j M ↦
    let _ := d.isMonHom_cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)
    (Mod.comap (d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).hom).obj M
  let τFun : ℕ → E ⥤ E := fun j ↦
    let _ := d.isMonHom_cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)
    Mod.comap (d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).hom
  have hτ_simple : ∀ (j : ℕ) (M : E) [Simple M], Simple (τ j M) := fun j M _ ↦ by
    let _ := d.isMonHom_cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)
    let _ := d.isMonHom_cyclicAut_inv (d.primRoot ^ j) (d.primRoot_pow_q j)
    let eTw : E ≌ E :=
      { functor := τFun j
        inverse := Mod.comap (d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).inv
        unitIso := NatIso.ofComponents (fun X ↦
          { hom := Mod.Hom.mk' (A := d.algebra) (𝟙 X.X) (by
              change X.mod.smul ≫ 𝟙 X.X =
                d.algebra ◁ 𝟙 X.X ≫
                  (d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).inv ▷ X.X ≫
                  (d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).hom ▷ X.X ≫ X.mod.smul
              rw [Category.comp_id, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
                Iso.inv_hom_id, id_whiskerRight, Category.id_comp])
            inv := Mod.Hom.mk' (A := d.algebra) (𝟙 X.X) (by
              change ((d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).inv ▷ X.X ≫
                  (d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).hom ▷ X.X ≫ X.mod.smul) ≫
                  𝟙 X.X = d.algebra ◁ 𝟙 X.X ≫ X.mod.smul
              rw [Category.comp_id, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
                Iso.inv_hom_id, id_whiskerRight, Category.id_comp])
            hom_inv_id := by apply Mod.Hom.ext; exact Category.id_comp _
            inv_hom_id := by apply Mod.Hom.ext; exact Category.id_comp _ })
          (fun f ↦ by
            apply Mod.Hom.ext
            exact (Category.comp_id _).trans (Category.id_comp _).symm)
        counitIso := NatIso.ofComponents (fun X ↦
          { hom := Mod.Hom.mk' (A := d.algebra) (𝟙 X.X) (by
              change ((d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).hom ▷ X.X ≫
                  (d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).inv ▷ X.X ≫ X.mod.smul) ≫
                  𝟙 X.X = d.algebra ◁ 𝟙 X.X ≫ X.mod.smul
              rw [Category.comp_id, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
                Iso.hom_inv_id, id_whiskerRight, Category.id_comp])
            inv := Mod.Hom.mk' (A := d.algebra) (𝟙 X.X) (by
              change X.mod.smul ≫ 𝟙 X.X =
                d.algebra ◁ 𝟙 X.X ≫
                  (d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).hom ▷ X.X ≫
                  (d.cyclicAut (d.primRoot ^ j) (d.primRoot_pow_q j)).inv ▷ X.X ≫ X.mod.smul
              rw [Category.comp_id, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
                Iso.hom_inv_id, id_whiskerRight, Category.id_comp])
            hom_inv_id := by apply Mod.Hom.ext; exact Category.id_comp _
            inv_hom_id := by apply Mod.Hom.ext; exact Category.id_comp _ })
          (fun f ↦ by
            apply Mod.Hom.ext
            exact (Category.comp_id _).trans (Category.id_comp _).symm)
        functor_unitIso_comp X := by apply Mod.Hom.ext; exact Category.id_comp _ }
    exact simple_of_equiv eTw M
  have hτ_comp : ∀ (j₁ j₂ : ℕ) (M : E), Nonempty (τ j₁ (τ j₂ M) ≅ τ ((j₁ + j₂) % d.q) M) := by
    intro j₁ j₂ M
    have hpow : d.primRoot ^ j₁ * d.primRoot ^ j₂ = d.primRoot ^ ((j₁ + j₂) % d.q) := by
      rw [← pow_add]
      have hdiv : j₁ + j₂ = d.q * ((j₁ + j₂) / d.q) + (j₁ + j₂) % d.q :=
        (Nat.div_add_mod (j₁ + j₂) d.q).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, d.primRoot_pow, one_pow, one_mul]
    have e1 := comapCompIso d (d.primRoot ^ j₁) (d.primRoot ^ j₂)
      (d.primRoot_pow_q j₁) (d.primRoot_pow_q j₂) M
    refine ⟨e1 ≪≫ ?_⟩
    let _ := d.isMonHom_cyclicAut (d.primRoot ^ j₁ * d.primRoot ^ j₂)
      (by rw [mul_pow, d.primRoot_pow_q, d.primRoot_pow_q, mul_one])
    let _ := d.isMonHom_cyclicAut (d.primRoot ^ ((j₁ + j₂) % d.q)) (d.primRoot_pow_q _)
    exact
      { hom := Mod.Hom.mk' (A := d.algebra) (𝟙 M.X) (by
          change ((d.cyclicAut (d.primRoot ^ j₁ * d.primRoot ^ j₂) _).hom ▷ M.X ≫ M.mod.smul) ≫
              𝟙 M.X =
            d.algebra ◁ 𝟙 M.X ≫
              (d.cyclicAut (d.primRoot ^ ((j₁ + j₂) % d.q)) _).hom ▷ M.X ≫ M.mod.smul
          simp only [Category.comp_id, whiskerLeft_id, Category.id_comp, hpow])
        inv := Mod.Hom.mk' (A := d.algebra) (𝟙 M.X) (by
          change ((d.cyclicAut (d.primRoot ^ ((j₁ + j₂) % d.q)) _).hom ▷ M.X ≫ M.mod.smul) ≫
              𝟙 M.X =
            d.algebra ◁ 𝟙 M.X ≫
              (d.cyclicAut (d.primRoot ^ j₁ * d.primRoot ^ j₂) _).hom ▷ M.X ≫ M.mod.smul
          simp only [Category.comp_id, whiskerLeft_id, Category.id_comp, hpow])
        hom_inv_id := by apply Mod.Hom.ext; exact Category.id_comp _
        inv_hom_id := by apply Mod.Hom.ext; exact Category.id_comp _ }
  -- Step 1: Construct `M₀ : E` over `Z` with `Simple M₀` and `τ_j M₀ ≇ M₀` for `0 < j < q`
  obtain ⟨M₀, hM₀_X, hM₀_simple, hM₀_not_fixed⟩ := exists_simple_mod_not_galois_fixed d Z hfix
  let _ := hM₀_simple
  -- Step 2: Every simple `Y ∈ D` has `Simple (freeMod Y)`
  have hfreeD_simple : ∀ Y : SimpleClasses D.FullSubcategory,
      Simple ((TauCeti.freeMod d.algebra).obj Y.repr.obj) := fun Y ↦ by
    have _ : Simple Y.repr.obj := (simple_iff_simple_obj Y.repr).1 Y.2
    apply simple_freeMod_of_no_fixed d Y.repr.obj
    intro k hk0
    refine ⟨fun ek ↦ ?_⟩
    have _ : Simple (gPow d.g k.1) := d.gPow_simple k
    have hgk_D : D (gPow d.g k.1) := by
      have h1 : ∃ f : gPow d.g k.1 ⟶ Y.repr.obj ⊗ Y.repr.objᘁ, f ≠ 0 :=
        (exists_nonzero_hom_tensor_rightDual_iff (gPow d.g k.1) Y.repr.obj Y.repr.obj).mpr
          ⟨ek.inv, fun h0 ↦ by
            have := congrArg (· ≫ ek.hom) h0
            rw [ek.inv_hom_id, zero_comp] at this
            exact Simple.not_isZero Y.repr.obj ((Limits.IsZero.iff_id_eq_zero _).mpr this)⟩
      obtain ⟨f, hf⟩ := h1
      have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
      exact prop_of_isSplitMono f (D.prop_tensor Y.repr.property
        (IsFusionSubcategory.rightDual Y.repr.property))
    have hgk_A : A (gPow d.g k.1) := prop_gPow hgA k.1
    obtain ⟨e1⟩ := coprime_inter_nonempty_iso_unit hpos A D hcopD hA_dim hD_dim hgk_A hgk_D
    exact (hg_ord k hk0).false e1
  -- Step 3: Define the Galois-fixed fusion subcategory `F := freeMod(D) ⊆ E`
  let J_F : Set (SimpleClasses E) :=
    { L : SimpleClasses E |
      ∃ Y : SimpleClasses D.FullSubcategory,
        Nonempty (L.repr ≅ (TauCeti.freeMod d.algebra).obj Y.repr.obj) }
  let F : ObjectProperty E := simpleSetObjProp J_F
  have hmem_JF_of_freeMod : ∀ (L : SimpleClasses E) (X : C), D X →
      (∃ f : L.repr ⟶ (TauCeti.freeMod d.algebra).obj X, f ≠ 0) → L ∈ J_F := by
    intro L X hDX ⟨f, hf⟩
    obtain ⟨ι, hι, s, hs, hbf, ⟨eX⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let _ := hι; let _ := hs; let _ := hbf
    let _ : Fintype ι := Fintype.ofFinite ι
    have hsum : ∑ i : ι, (eX.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ eX.inv) = 𝟙 X := by
      have hb : ∑ i : ι, biproduct.π s i ≫ biproduct.ι s i = 𝟙 (⨁ s) := biproduct.total
      calc ∑ i : ι, (eX.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ eX.inv)
          = eX.hom ≫ ∑ i : ι, ((biproduct.π s i ≫ biproduct.ι s i) ≫ eX.inv) := by
              rw [Preadditive.comp_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Category.assoc]
        _ = eX.hom ≫ (∑ i : ι, biproduct.π s i ≫ biproduct.ι s i) ≫ eX.inv := by
              rw [Preadditive.sum_comp]
        _ = eX.hom ≫ 𝟙 (⨁ s) ≫ eX.inv := by rw [hb]
        _ = 𝟙 X := by simp
    have hex : ∃ i : ι, f ≫ (TauCeti.freeMod d.algebra).map (eX.hom ≫ biproduct.π s i) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hf
      apply Mod.Hom.ext
      rw [modPreadditive_zero_hom]
      have hcomp : f.hom = f.hom ≫ d.algebra ◁ (𝟙 X) := by
        rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rw [hcomp, ← hsum, whiskerLeft_sum, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congrArg Mod.Hom.hom (hall i)
      rw [Mod.comp_hom', modPreadditive_zero_hom] at hi
      change f.hom ≫ d.algebra ◁ (eX.hom ≫ biproduct.π s i) = 0 at hi
      have hsplit : d.algebra ◁ (eX.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ eX.inv) =
          d.algebra ◁ (eX.hom ≫ biproduct.π s i) ≫ d.algebra ◁ (biproduct.ι s i ≫ eX.inv) := by
        rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [hsplit, ← Category.assoc, hi, zero_comp]
    obtain ⟨i, hi⟩ := hex
    have hsi_D : D (s i) := by
      have hsec : (biproduct.ι s i ≫ eX.inv) ≫ (eX.hom ≫ biproduct.π s i) = 𝟙 (s i) := by
        simp
      have _ : IsSplitMono (biproduct.ι s i ≫ eX.inv) :=
        IsSplitMono.mk' ⟨eX.hom ≫ biproduct.π s i, hsec⟩
      exact prop_of_isSplitMono (biproduct.ι s i ≫ eX.inv) hDX
    let siD : D.FullSubcategory := ⟨s i, hsi_D⟩
    have _ : Simple siD := (simple_iff_simple_obj siD).2 (hs i)
    let Y := SimpleClasses.classOf siD
    let eY : s i ≅ Y.repr.obj := (D.ι.mapIso (SimpleClasses.classOfReprIso siD)).symm
    let gL : L.repr ⟶ (TauCeti.freeMod d.algebra).obj Y.repr.obj :=
      f ≫ (TauCeti.freeMod d.algebra).map (eX.hom ≫ biproduct.π s i ≫ eY.hom)
    have hgL : gL ≠ 0 := fun h0 ↦ hi <| by
      have h1 : f ≫ (TauCeti.freeMod d.algebra).map (eX.hom ≫ biproduct.π s i) =
          gL ≫ (TauCeti.freeMod d.algebra).map eY.inv := by
        apply Mod.Hom.ext
        dsimp only [gL]
        change f.hom ≫ d.algebra ◁ (eX.hom ≫ biproduct.π s i) =
          (f.hom ≫ d.algebra ◁ (eX.hom ≫ biproduct.π s i ≫ eY.hom)) ≫ d.algebra ◁ eY.inv
        rw [Category.assoc, ← whiskerLeft_comp, Category.assoc, Category.assoc,
          eY.hom_inv_id, Category.comp_id]
      rw [h1, h0, zero_comp]
    have _ : Simple ((TauCeti.freeMod d.algebra).obj Y.repr.obj) := hfreeD_simple Y
    have _ : IsSplitMono gL := isSplitMono_of_nonzero_from_simple hgL
    have _ : IsIso gL := (Simple.mono_isIso_iff_nonzero gL).mpr hgL
    exact ⟨Y, ⟨asIso gL⟩⟩
  have hF_fus : IsFusionSubcategory F := by
    rw [isFusionSubcategory_simpleSetObjProp_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨SimpleClasses.classOf (𝟙_ D.FullSubcategory), ⟨?_⟩⟩
      exact SimpleClasses.classOfReprIso (𝟙_ E) ≪≫
        (freeModGPowIsoUnit d hpos hg_ord ⟨0, d.hq⟩).symm ≪≫
        (TauCeti.freeMod d.algebra).mapIso
          (D.ι.mapIso (SimpleClasses.classOfReprIso (𝟙_ D.FullSubcategory))).symm
    · rintro L₁ ⟨Y₁, ⟨e₁⟩⟩ L₂ ⟨Y₂, ⟨e₂⟩⟩ U hU
      rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
      obtain ⟨fU, hfU⟩ := hU
      let e12 : L₁.repr ⊗ L₂.repr ≅ (TauCeti.freeMod d.algebra).obj (Y₁.repr.obj ⊗ Y₂.repr.obj) :=
        tensorIso e₁ e₂ ≪≫ d.freeModTensorIso hpos hg_ord Y₁.repr.obj Y₂.repr.obj
      exact hmem_JF_of_freeMod U (Y₁.repr.obj ⊗ Y₂.repr.obj)
        (D.prop_tensor Y₁.repr.property Y₂.repr.property)
        ⟨fU ≫ e12.hom, fun h0 ↦ hfU <| by
          simpa [Category.assoc] using congrArg (· ≫ e12.inv) h0⟩
    · rintro L ⟨Y, ⟨eL⟩⟩
      have hne : (TauCeti.freeModHomEquiv d.algebra Y.repr.obj L.repr eL.inv :
          Y.repr.obj ⟶ L.repr.X) ≠ 0 := fun h0 ↦ by
        have hzero : TauCeti.freeModHomEquiv d.algebra Y.repr.obj L.repr
            (0 : (TauCeti.freeMod d.algebra).obj Y.repr.obj ⟶ L.repr) = 0 := by
          simp [TauCeti.freeModHomEquiv_apply, modPreadditive_zero_hom]
        have he0 : eL.inv = 0 :=
          (TauCeti.freeModHomEquiv d.algebra Y.repr.obj L.repr).injective (h0.trans hzero.symm)
        have h1 : eL.hom ≫ eL.inv = 𝟙 L.repr := eL.hom_inv_id
        rw [he0, comp_zero] at h1
        exact Simple.not_isZero L.repr ((Limits.IsZero.iff_id_eq_zero _).mpr h1.symm)
      have hmate : (TauCeti.freeModHomEquiv d.algebra Y.repr.obj L.repr eL.inv)ᘁ ≠ 0 := fun h0 ↦
        hne (rightAdjointMate_injective (h0.trans rightAdjointMate_zero.symm))
      have _ : Simple Y.repr.obj := (simple_iff_simple_obj Y.repr).1 Y.2
      have _ : Simple Y.repr.objᘁ := inferInstance
      obtain ⟨k, hk⟩ := exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mpr ⟨_, hmate⟩
      let k' : (TauCeti.freeMod d.algebra).obj Y.repr.objᘁ ⟶ L.reprᘁ :=
        (TauCeti.freeModHomEquiv d.algebra Y.repr.objᘁ L.reprᘁ).symm k
      have hk' : k' ≠ 0 := fun h0 ↦ hk <| by
        have h1 : k = TauCeti.freeModHomEquiv d.algebra Y.repr.objᘁ L.reprᘁ
            (0 : (TauCeti.freeMod d.algebra).obj Y.repr.objᘁ ⟶ L.reprᘁ) := by
          rw [← h0]
          exact ((TauCeti.freeModHomEquiv d.algebra Y.repr.objᘁ L.reprᘁ).apply_symm_apply k).symm
        exact h1.trans (by
          rw [TauCeti.freeModHomEquiv_apply, modPreadditive_zero_hom, comp_zero]; rfl)
      have _ : Simple L.reprᘁ := inferInstance
      obtain ⟨m, hm⟩ := exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mpr ⟨k', hk'⟩
      exact hmem_JF_of_freeMod L.dual Y.repr.objᘁ (IsFusionSubcategory.rightDual Y.repr.property)
        ⟨(SimpleClasses.dualReprIso L).hom ≫ m, fun h0 ↦ hm <| by
          simpa [Category.assoc] using congrArg ((SimpleClasses.dualReprIso L).inv ≫ ·) h0⟩
  let _ := hF_fus
  let _ := fullSubcategoryRigidCategory F
  -- Step 4: Every simple `L ∈ F` is Galois-fixed (`τ j L ≅ L`)
  have hF_galois_fixed : ∀ (L : SimpleClasses F.FullSubcategory) (j : ℕ),
      Nonempty (τ j L.repr.obj ≅ L.repr.obj) := by
    intro L j
    let L_E := (simpleClassesFullSubcategoryEquiv F L).1
    have hL_mem : L_E ∈ J_F :=
      (simpleSetObjProp_repr_iff J_F L_E).mp (simpleClassesFullSubcategoryEquiv F L).2
    obtain ⟨Y, ⟨eY⟩⟩ := hL_mem
    let eL : L.repr.obj ≅ (TauCeti.freeMod d.algebra).obj Y.repr.obj :=
      (simpleClassesFullSubcategoryEquivReprIso F L).symm ≪≫ eY
    let eTw := comapFreeModIso d (d.primRoot ^ j) (d.primRoot_pow_q j) Y.repr.obj
    exact ⟨(τFun j).mapIso eL ≪≫ eTw ≪≫ eL.symm⟩
  -- Step 5: Show `F (M₀ ⊗ (τ 1 M₀)ᘁ)`
  have hM₀_tensor_in_F : F (M₀ ⊗ (τ 1 M₀)ᘁ) := by
    intro L hL
    rw [← SimpleClasses.classOf_repr L, simpleMultiplicities_apply_classOf_ne_zero_iff] at hL
    obtain ⟨fL, hfL⟩ := hL
    let s1 : M₀ ⟶ (TauCeti.freeMod d.algebra).obj M₀.X := (d.maschkeSection ℂ).app M₀
    let r1 : (TauCeti.freeMod d.algebra).obj M₀.X ⟶ M₀ :=
      (TauCeti.freeModAdjunction d.algebra).counit.app M₀
    have hs1 : s1 ≫ r1 = 𝟙 M₀ := d.maschkeSection_comp_counit ℂ M₀
    let M₁ : Mod C d.algebra := (τ 1 M₀)ᘁ
    let s2 : M₁ ⟶ (TauCeti.freeMod d.algebra).obj M₁.X := (d.maschkeSection ℂ).app M₁
    let r2 : (TauCeti.freeMod d.algebra).obj M₁.X ⟶ M₁ :=
      (TauCeti.freeModAdjunction d.algebra).counit.app M₁
    have hs2 : s2 ≫ r2 = 𝟙 M₁ := d.maschkeSection_comp_counit ℂ M₁
    have hX2 : M₁.X = Zᘁ := congrArg (fun (X : C) ↦ Xᘁ) hM₀_X
    let eZZ : (TauCeti.freeMod d.algebra).obj M₀.X ⊗
        (TauCeti.freeMod d.algebra).obj M₁.X ≅
        (TauCeti.freeMod d.algebra).obj (Z ⊗ Zᘁ) :=
      d.freeModTensorIso hpos hg_ord M₀.X M₁.X ≪≫
        (TauCeti.freeMod d.algebra).mapIso (tensorIso (eqToIso hM₀_X) (eqToIso hX2))
    let fZ : L.repr ⟶ (TauCeti.freeMod d.algebra).obj (Z ⊗ Zᘁ) :=
      fL ≫ (s1 ⊗ₘ s2) ≫ eZZ.hom
    have hfZ : fZ ≠ 0 := fun h0 ↦ hfL <| by
      have h1 := congrArg (· ≫ eZZ.inv ≫ (r1 ⊗ₘ r2)) h0
      simp only [fZ, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, hs1, hs2,
        zero_comp] at h1
      have hid : (𝟙 M₀ ⊗ₘ 𝟙 M₁ : M₀ ⊗ M₁ ⟶ M₀ ⊗ M₁) = 𝟙 (M₀ ⊗ M₁) := by
        rw [tensorHom_id, id_whiskerRight]
      rwa [hid, Category.comp_id] at h1
    obtain ⟨ι, hι, s, hs, hbf, ⟨eZ⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples (Z ⊗ Zᘁ)
    let _ := hι; let _ := hs; let _ := hbf
    let _ : Fintype ι := Fintype.ofFinite ι
    have hsum : ∑ i : ι, (eZ.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ eZ.inv) = 𝟙 (Z ⊗ Zᘁ) := by
      have hb : ∑ i : ι, biproduct.π s i ≫ biproduct.ι s i = 𝟙 (⨁ s) := biproduct.total
      calc ∑ i : ι, (eZ.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ eZ.inv)
          = eZ.hom ≫ ∑ i : ι, ((biproduct.π s i ≫ biproduct.ι s i) ≫ eZ.inv) := by
              rw [Preadditive.comp_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Category.assoc]
        _ = eZ.hom ≫ (∑ i : ι, biproduct.π s i ≫ biproduct.ι s i) ≫ eZ.inv := by
              rw [Preadditive.sum_comp]
        _ = eZ.hom ≫ 𝟙 (⨁ s) ≫ eZ.inv := by rw [hb]
        _ = 𝟙 (Z ⊗ Zᘁ) := by simp
    have hex : ∃ i : ι, fZ ≫ (TauCeti.freeMod d.algebra).map (eZ.hom ≫ biproduct.π s i) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hfZ
      apply Mod.Hom.ext
      rw [modPreadditive_zero_hom]
      have hcomp : fZ.hom = fZ.hom ≫ d.algebra ◁ (𝟙 (Z ⊗ Zᘁ)) := by
        rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rw [hcomp, ← hsum, whiskerLeft_sum, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congrArg Mod.Hom.hom (hall i)
      rw [Mod.comp_hom', modPreadditive_zero_hom] at hi
      change fZ.hom ≫ d.algebra ◁ (eZ.hom ≫ biproduct.π s i) = 0 at hi
      have hsplit : d.algebra ◁ (eZ.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ eZ.inv) =
          d.algebra ◁ (eZ.hom ≫ biproduct.π s i) ≫ d.algebra ◁ (biproduct.ι s i ≫ eZ.inv) := by
        rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [hsplit, ← Category.assoc, hi, zero_comp]
    obtain ⟨i, hi⟩ := hex
    let Si : SimpleClasses C := SimpleClasses.classOf (s i)
    have hSi_ad : adjointSubcatProp C (s i) := by
      have h1 : adjointSubcatProp C Si.repr := by
        rw [adjointSubcatProp_def, simpleSetObjProp_repr_iff]
        let Zc := SimpleClasses.classOf Z
        let eZc := SimpleClasses.classOfReprIso Z
        have hne : (SimpleClasses.classOfReprIso (s i)).hom ≫ biproduct.ι s i ≫ eZ.inv ≫
            (tensorIso eZc.symm eZc.rightAdjointMate).hom ≠ 0 := fun h0 ↦ by
          have h2 := congrArg (fun u ↦ (SimpleClasses.classOfReprIso (s i)).inv ≫ u ≫
            (tensorIso eZc.symm eZc.rightAdjointMate).inv ≫ eZ.hom ≫ biproduct.π s i) h0
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
            biproduct.ι_π_self, Limits.zero_comp, Limits.comp_zero] at h2
          exact Simple.not_isZero (s i) ((Limits.IsZero.iff_id_eq_zero _).mpr h2)
        exact .of_tensor_rightDual Zc Si _ hne
      exact (adjointSubcatProp C).prop_of_iso (SimpleClasses.classOfReprIso (s i)) h1
    obtain ⟨k, Y, ⟨esi⟩⟩ := exists_gPow_tensor_iso_of_adjoint_split hpos A D hA_ad hD_ad
      hq hcopD hA_dim hD_dim hCad_dim g hord hgA (s i) hSi_ad
    let e_free : (TauCeti.freeMod d.algebra).obj (s i) ≅
        (TauCeti.freeMod d.algebra).obj Y.repr.obj :=
      (TauCeti.freeMod d.algebra).mapIso esi ≪≫
        (d.freeModTensorIso hpos hg_ord (gPow d.g k.1) Y.repr.obj).symm ≪≫
        whiskerRightIso (freeModGPowIsoUnit d hpos hg_ord k) _ ≪≫
        λ_ ((TauCeti.freeMod d.algebra).obj Y.repr.obj)
    exact hmem_JF_of_freeMod L Y.repr.obj Y.repr.property
      ⟨fZ ≫ (TauCeti.freeMod d.algebra).map (eZ.hom ≫ biproduct.π s i) ≫ e_free.hom,
        fun h0 ↦ hi <| by
          simpa [Category.assoc] using congrArg (· ≫ e_free.inv) h0⟩
  -- Step 6: Subsemigroup descent `T_r` along the upper central series `F_r` of `F` in `E`
  let F_sub (r : ℕ) : ObjectProperty F.FullSubcategory :=
    simpleSetObjProp (upperCentralSeriesSimpleSet F.FullSubcategory r)
  have hF_sub_fus (r : ℕ) : IsFusionSubcategory (F_sub r) :=
    instIsFusionSubcategoryUpperCentralSeries r
  have hdescE : ∀ r : ℕ,
      let _ := hF_sub_fus r
      let _ := fullSubcategoryRigidCategory (F_sub r)
      ∃ j : ZMod q, j ≠ 0 ∧
        ∃ L : SimpleClasses (F_sub r).FullSubcategory,
          ∃ f : L.repr.obj.obj ⊗ τ j.val M₀ ⟶ M₀, f ≠ 0 := by
    intro r
    induction r with
    | zero =>
      dsimp only
      let _ := hF_sub_fus 0
      let _ := fullSubcategoryRigidCategory (F_sub 0)
      have hnz : ¬ IsZero (M₀ ⊗ (τ 1 M₀)ᘁ) := by
        have _ : Simple (τ 1 M₀) := hτ_simple 1 M₀
        have _ : Simple (τ 1 M₀)ᘁ := inferInstance
        exact not_isZero_tensor_of_not_isZero (Simple.not_isZero M₀) (Simple.not_isZero _)
      obtain ⟨L_E, fL, hfL⟩ := exists_simple_to_of_ne_zero hnz
      have _ : IsSplitMono fL := isSplitMono_of_nonzero_from_simple hfL
      have hL_F : F L_E.repr := prop_of_isSplitMono fL hM₀_tensor_in_F
      let L_F : F.FullSubcategory := ⟨L_E.repr, hL_F⟩
      have _ : Simple L_F := (simple_iff_simple_obj L_F).2 L_E.2
      have hL_F0 : F_sub 0 L_F := by
        dsimp only [F_sub]; rw [upperCentralSeriesSimpleSet_zero]; intro _ _; trivial
      let L_F0 : (F_sub 0).FullSubcategory := ⟨L_F, hL_F0⟩
      have _ : Simple L_F0 := (simple_iff_simple_obj L_F0).2 inferInstance
      let L := SimpleClasses.classOf L_F0
      let eL : L.repr.obj.obj ≅ L_E.repr :=
        F.ι.mapIso ((F_sub 0).ι.mapIso (SimpleClasses.classOfReprIso L_F0))
      have _ : Simple (τ 1 M₀) := hτ_simple 1 M₀
      obtain ⟨f₀, hf₀⟩ := (exists_nonzero_hom_tensor_rightDual_iff L.repr.obj.obj M₀ (τ 1 M₀)).mp
        ⟨eL.hom ≫ fL, fun h0 ↦ hfL <| by
          simpa [Category.assoc] using congrArg (eL.inv ≫ ·) h0⟩
      obtain ⟨f', hf'⟩ := exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mp ⟨f₀, hf₀⟩
      have h1_val : (1 : ZMod q).val = 1 := ZMod.val_one q
      refine ⟨1, one_ne_zero, L,
        (L.repr.obj.obj ◁ eqToHom (congrArg (fun n ↦ τ n M₀) h1_val)) ≫ f', fun h0 ↦ hf' ?_⟩
      have h2 := congrArg
        ((L.repr.obj.obj ◁ eqToHom (congrArg (fun n ↦ τ n M₀) h1_val.symm)) ≫ ·) h0
      simpa [← whiskerLeft_comp_assoc] using h2
    | succ r ih =>
      dsimp only
      let _ := hF_sub_fus r
      let _ := hF_sub_fus (r + 1)
      let _ := fullSubcategoryRigidCategory (F_sub r)
      let _ := fullSubcategoryRigidCategory (F_sub (r + 1))
      obtain ⟨j, hj, L, fL, hfL⟩ := ih
      let T : ZMod q → universalGradingGroup (F_sub r).FullSubcategory → Prop := fun b v ↦
        ∃ W : SimpleClasses (F_sub r).FullSubcategory,
          universalGradingGroup.degree W = v ∧
          ∃ f : W.repr.obj.obj ⊗ τ b.val M₀ ⟶ M₀, f ≠ 0
      have hT_mul : ∀ b₁ b₂ v₁ v₂, T b₁ v₁ → T b₂ v₂ → T (b₁ + b₂) (v₁ * v₂) := by
        rintro b₁ b₂ v₁ v₂ ⟨W₁, hv₁, f₁, hf₁⟩ ⟨W₂, hv₂, f₂, hf₂⟩
        let f₂_tw : τ b₁.val (W₂.repr.obj.obj ⊗ τ b₂.val M₀) ⟶ τ b₁.val M₀ :=
          (τFun b₁.val).map f₂
        have hf₂_tw : f₂_tw ≠ 0 := fun h0 ↦ hf₂ <| Mod.Hom.ext <| by
          have h1 := congrArg Mod.Hom.hom h0
          rw [modPreadditive_zero_hom] at h1 ⊢
          exact h1
        let W₂_F : SimpleClasses F.FullSubcategory :=
          (simpleClassesFullSubcategoryEquiv (F_sub r) W₂).1
        obtain ⟨eW₂_tw⟩ := hF_galois_fixed W₂_F b₁.val
        let eW₂_repr : W₂.repr.obj.obj ≅ W₂_F.repr.obj :=
          F.ι.mapIso (simpleClassesFullSubcategoryEquivReprIso (F_sub r) W₂).symm
        let eW₂ : W₂.repr.obj.obj ≅ τ b₁.val W₂.repr.obj.obj :=
          eW₂_repr ≪≫ eW₂_tw.symm ≪≫ (τFun b₁.val).mapIso eW₂_repr.symm
        obtain ⟨eτ_add⟩ := hτ_comp b₁.val b₂.val M₀
        have hmod_val : (b₁.val + b₂.val) % d.q = (b₁ + b₂).val := (ZMod.val_add b₁ b₂).symm
        let eτ_sum : τ (b₁ + b₂).val M₀ ≅ τ b₁.val (τ b₂.val M₀) :=
          eqToIso (congrArg (fun n ↦ τ n M₀) hmod_val.symm) ≪≫ eτ_add.symm
        let eTen := d.comapTensorIso (d.primRoot ^ b₁.val) (d.primRoot_pow_q b₁.val)
          W₂.repr.obj.obj (τ b₂.val M₀)
        let f₂' : W₂.repr.obj.obj ⊗ τ (b₁ + b₂).val M₀ ⟶ τ b₁.val M₀ :=
          (tensorIso eW₂ eτ_sum).hom ≫ eTen.hom ≫ f₂_tw
        have hf₂' : f₂' ≠ 0 := fun h0 ↦ hf₂_tw <| by
          have h1 := congrArg (fun u ↦ eTen.inv ≫ (tensorIso eW₂ eτ_sum).inv ≫ u) h0
          simpa [f₂'] using h1
        have _ : Simple (τ b₁.val M₀) := hτ_simple b₁.val M₀
        have _ : IsSplitEpi f₂' := isSplitEpi_of_nonzero_to_simple hf₂'
        let f_tot : (W₁.repr.obj.obj ⊗ W₂.repr.obj.obj) ⊗ τ (b₁ + b₂).val M₀ ⟶ M₀ :=
          (α_ W₁.repr.obj.obj W₂.repr.obj.obj (τ (b₁ + b₂).val M₀)).hom ≫
            (W₁.repr.obj.obj ◁ f₂') ≫ f₁
        have hf_tot : f_tot ≠ 0 := fun h0 ↦ hf₁ <| by
          have h1 := congrArg (fun u ↦ (W₁.repr.obj.obj ◁ section_ f₂') ≫
            (α_ W₁.repr.obj.obj W₂.repr.obj.obj (τ (b₁ + b₂).val M₀)).inv ≫ u) h0
          simp only [f_tot, comp_zero, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
            IsSplitEpi.id, whiskerLeft_id, Category.id_comp] at h1
          exact h1
        let f_mid : (𝟙_ E ⊗ (W₁.repr.obj.obj ⊗ W₂.repr.obj.obj)) ⊗ τ (b₁ + b₂).val M₀ ⟶ M₀ :=
          ((λ_ (W₁.repr.obj.obj ⊗ W₂.repr.obj.obj)).hom ▷ τ (b₁ + b₂).val M₀) ≫ f_tot
        have hf_mid : f_mid ≠ 0 := fun h0 ↦ hf_tot <| by
          simpa [f_mid, ← comp_whiskerRight_assoc] using
            congrArg (((λ_ (W₁.repr.obj.obj ⊗ W₂.repr.obj.obj)).inv ▷ τ (b₁ + b₂).val M₀) ≫ ·) h0
        obtain ⟨W₃_E, h3, hh3, hcomp3⟩ := exists_simple_to_tensor_middle_of_nonzero f_mid hf_mid
        have _ : IsSplitMono h3 := isSplitMono_of_nonzero_from_simple hh3
        have hW₃_F : F W₃_E.repr := prop_of_isSplitMono h3
          (F.prop_tensor W₁.repr.obj.property W₂.repr.obj.property)
        let W₃_F : F.FullSubcategory := ⟨W₃_E.repr, hW₃_F⟩
        have _ : Simple W₃_F := (simple_iff_simple_obj W₃_F).2 W₃_E.2
        have hW₃_Fr : F_sub r W₃_F := by
          have _ : IsSplitMono (F.homMk h3 : W₃_F ⟶ W₁.repr.obj ⊗ W₂.repr.obj) :=
            IsSplitMono.mk' ⟨F.homMk (retraction h3), ObjectProperty.hom_ext _ (IsSplitMono.id h3)⟩
          exact prop_of_isSplitMono (P := F_sub r) (F.homMk h3)
            ((F_sub r).prop_tensor W₁.repr.property W₂.repr.property)
        let W₃_Fr : (F_sub r).FullSubcategory := ⟨W₃_F, hW₃_Fr⟩
        have _ : Simple W₃_Fr := (simple_iff_simple_obj W₃_Fr).2 inferInstance
        let W₃ := SimpleClasses.classOf W₃_Fr
        let eW₃ : W₃.repr.obj.obj ≅ W₃_E.repr :=
          F.ι.mapIso ((F_sub r).ι.mapIso (SimpleClasses.classOfReprIso W₃_Fr))
        let h3_Fr : W₃.repr ⟶ W₁.repr ⊗ W₂.repr :=
          (F_sub r).homMk (F.homMk (eW₃.hom ≫ h3))
        have hh3_Fr : h3_Fr ≠ 0 := fun h0 ↦ hh3 <| by
          have h1 : eW₃.hom ≫ h3 = 0 := congrArg (fun u ↦ u.hom.hom) h0
          simpa [Category.assoc] using congrArg (eW₃.inv ≫ ·) h1
        have hdeg3 : universalGradingGroup.degree W₃ = v₁ * v₂ := by
          rw [← hv₁, ← hv₂]
          exact universalGradingGroup.degree_mul W₁ W₂ W₃ h3_Fr hh3_Fr
        refine ⟨W₃, hdeg3, ((eW₃.hom ≫ h3) ▷ τ (b₁ + b₂).val M₀) ≫ f_tot, fun h0 ↦ hcomp3 ?_⟩
        have h1 : ((𝟙_ E ◁ h3) ▷ τ (b₁ + b₂).val M₀) ≫ f_mid =
            ((λ_ W₃_E.repr).hom ▷ τ (b₁ + b₂).val M₀) ≫ (eW₃.inv ▷ τ (b₁ + b₂).val M₀) ≫
              (((eW₃.hom ≫ h3) ▷ τ (b₁ + b₂).val M₀) ≫ f_tot) := by
          dsimp only [f_mid]
          simp only [← comp_whiskerRight_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]
        rw [h1, h0, comp_zero, comp_zero]
      have hWI_F : IsWeaklyIntegral.{0} ℂ F.FullSubcategory :=
        isWeaklyIntegral_fullSubcategory ⟨N, hdimE⟩ F
      obtain ⟨dF, hdF⟩ := hWI_F
      have hdF_dvd : dF ∣ N ^ 2 := frobeniusPerronGlobalDim_subcat_dvd_sq hposE hdimE F hdF
      let _ := fullSubcategoryPivotalCategory F
      have hposF : ∀ X : F.FullSubcategory,
          TauCeti.leftDim X =
            (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ F.FullSubcategory) := fun X ↦ by
        apply ObjectProperty.hom_ext
        rw [leftDim_fullSubcategory, hposE X.obj, frobeniusPerronDim_fullSubcategory_eq]
        rfl
      have hcard_dvd_dF : Nat.card (universalGradingGroup (F_sub r).FullSubcategory) ∣ dF ^ 2 :=
        card_universalGradingGroup_dvd_fpDim_sq hposF hdF (F_sub r)
      have hcard_dvd_N : Nat.card (universalGradingGroup (F_sub r).FullSubcategory) ∣ N ^ 4 :=
        dvd_trans hcard_dvd_dF (by simpa [← pow_mul] using pow_dvd_pow_of_dvd hdF_dvd 2)
      have hcop_U : Nat.Coprime q (Nat.card (universalGradingGroup (F_sub r).FullSubcategory)) :=
        (hcopN.pow_right 4).coprime_dvd_right hcard_dvd_N
      obtain ⟨j', hj', W, hW_deg, fW, hfW⟩ :=
        subsemigroup_pow_snd_eq_one T hT_mul ⟨L, rfl, fL, hfL⟩ hj hcop_U
      have hW_adj : W.IsAdjoint := (universalGradingGroup.degree_eq_one_iff W).mp hW_deg
      have hW_mem : (simpleClassesFullSubcategoryEquiv (F_sub r) W).1 ∈
          upperCentralSeriesSimpleSet F.FullSubcategory (r + 1) := by
        rw [upperCentralSeriesSimpleSet_succ]
        have h1 := (isAdjoint_fullSubcategory_iff (F_sub r) W).mp hW_adj
        have hset : { T : SimpleClasses F.FullSubcategory | F_sub r T.repr } =
            upperCentralSeriesSimpleSet F.FullSubcategory r :=
          Set.ext fun T ↦ simpleSetObjProp_repr_iff _ T
        rwa [hset] at h1
      have hW_Fr1 : F_sub (r + 1) W.repr.obj := by
        have h1 := (simpleSetObjProp_repr_iff
          (upperCentralSeriesSimpleSet F.FullSubcategory (r + 1)) _).mpr hW_mem
        exact (F_sub (r + 1)).prop_of_iso
          (simpleClassesFullSubcategoryEquivReprIso (F_sub r) W) h1
      let W' : (F_sub (r + 1)).FullSubcategory := ⟨W.repr.obj, hW_Fr1⟩
      have _ : Simple W' := (simple_iff_simple_obj W').2 ((simple_iff_simple_obj W.repr).1 W.2)
      let W'c := SimpleClasses.classOf W'
      let eW' : W'c.repr.obj.obj ≅ W.repr.obj.obj :=
        F.ι.mapIso ((F_sub (r + 1)).ι.mapIso (SimpleClasses.classOfReprIso W'))
      refine ⟨j', hj', W'c, (eW'.hom ▷ τ j'.val M₀) ≫ fW, fun h0 ↦ hfW ?_⟩
      simpa [← comp_whiskerRight_assoc] using congrArg ((eW'.inv ▷ τ j'.val M₀) ≫ ·) h0
  -- Step 7: Evaluate at `m` where `F_m = Vec`, obtaining `τ j M₀ ≅ M₀` (`0 < j < q`), contradiction
  obtain ⟨m, hm⟩ := isNilpotentFusion_fullSubcategory F hNilE
  let _ := hF_sub_fus m
  let _ := fullSubcategoryRigidCategory (F_sub m)
  obtain ⟨j, hj, L, fL, hfL⟩ := hdescE m
  have hL_unit : Nonempty (L.repr.obj.obj ≅ 𝟙_ E) := by
    have hL_mem : (simpleClassesFullSubcategoryEquiv (F_sub m) L).1 ∈
        upperCentralSeriesSimpleSet F.FullSubcategory m :=
      (simpleSetObjProp_repr_iff _ _).mp (simpleClassesFullSubcategoryEquiv (F_sub m) L).2
    have hL_eq : (simpleClassesFullSubcategoryEquiv (F_sub m) L).1 =
        SimpleClasses.classOf (𝟙_ F.FullSubcategory) :=
      Set.mem_singleton_iff.mp (hm ▸ hL_mem)
    have e1 := simpleClassesFullSubcategoryEquivReprIso (F_sub m) L
    have e2 : (simpleClassesFullSubcategoryEquiv (F_sub m) L).1.repr ≅ 𝟙_ F.FullSubcategory :=
      eqToIso (congrArg SimpleClasses.repr hL_eq) ≪≫
        SimpleClasses.classOfReprIso (𝟙_ F.FullSubcategory)
    exact ⟨F.ι.mapIso (e1.symm ≪≫ e2)⟩
  obtain ⟨eL1⟩ := hL_unit
  let fM : τ j.val M₀ ⟶ M₀ := (λ_ (τ j.val M₀)).inv ≫ (eL1.inv ▷ τ j.val M₀) ≫ fL
  have hfM : fM ≠ 0 := fun h0 ↦ hfL <| by
    have h1 := congrArg ((eL1.hom ▷ τ j.val M₀) ≫ (λ_ (τ j.val M₀)).hom ≫ ·) h0
    simpa [fM, ← comp_whiskerRight_assoc] using h1
  have _ : Simple (τ j.val M₀) := hτ_simple j.val M₀
  have _ : IsSplitMono fM := isSplitMono_of_nonzero_from_simple hfM
  have _ : IsIso fM := (Simple.mono_isIso_iff_nonzero fM).mpr hfM
  have hj0 : j.val ≠ 0 := fun h0 ↦ hj (by rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero])
  exact hM₀_not_fixed ⟨j.val, j.val_lt⟩ hj0 ⟨asIso fM⟩

/-- **Prime-dimension adjoint obstruction** (`[DGNO10, Theorem 1.1]`): a braided nilpotent complex
fusion category `C` of dimension `q * N` (`q` prime, `Nat.Coprime q N`, `Nat.Coprime q |U(C)|`)
cannot have its adjoint subcategory `C_ad` split as `A ⊠ D` with `FPdim(A) = q` and
`FPdim(D) = dD` coprime to `q`. -/
theorem braidedNilpotent_not_prime_adjoint_split
    (hNil : IsNilpotentFusion C)
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    {q N dD : ℕ} (hq : Nat.Prime q) (hcopN : Nat.Coprime q N) (hcopD : Nat.Coprime q dD)
    (hcopU : Nat.Coprime q (Nat.card (universalGradingGroup C)))
    (hdim : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = ((q * N : ℕ) : ℝ))
    (A D : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory D]
    (hA_ad : A ≤ adjointSubcatProp C) (hD_ad : D ≤ adjointSubcatProp C)
    (hA_dim : let _ := fullSubcategoryRigidCategory A
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ A.FullSubcategory = (q : ℝ))
    (hD_dim : let _ := fullSubcategoryRigidCategory D
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ D.FullSubcategory = (dD : ℝ))
    (hCad_dim : let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ (adjointSubcatProp C).FullSubcategory =
        ((q * dD : ℕ) : ℝ)) : False := by
  have hA_dim' : let _ := fullSubcategoryRigidCategory A
      let _ : Fintype (SimpleClasses A.FullSubcategory) := Fintype.ofFinite _
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ A.FullSubcategory = (q : ℝ) := by
    dsimp only at hA_dim ⊢
    convert hA_dim
  obtain ⟨g, hgA, hord⟩ := exists_prime_order_invertible_of_fpDim_prime hpos A hq hA_dim'
  have hg_pow : g ^ q = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hg_trans : ∀ Y : C, (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = 𝟙 (g.1.repr ⊗ Y) :=
    braiding_comp_braiding_eq_id_of_coprime_order_grading g hg_pow hcopU
  obtain ⟨Z, hfix⟩ := exists_fixed_simple_of_adjoint_split hNil hpos A D hA_ad hD_ad
    hq hcopD hA_dim hD_dim hCad_dim g hord hgA
  have _ : Simple (g.1.repr ⊗ g.1.repr) := simple_tensor_invertible_left g g.1.repr
  rcases selfBraiding_eq_one_or_neg_one_of_transparent (hg_trans g.1.repr) with hbos | hferm
  · exact not_fixed_simple_of_cyclicBoson_adjoint_split hNil hpos hq hcopN hcopD hdim A D
      hA_ad hD_ad hA_dim hD_dim hCad_dim g hord hgA hg_trans hbos Z.repr hfix
  · exact not_nonempty_iso_tensor_of_fermion hpos g.1.repr g.2 hg_trans hferm Z.repr hfix

end PrimeObstruction

end

end PaperLib.CategoryTheory
