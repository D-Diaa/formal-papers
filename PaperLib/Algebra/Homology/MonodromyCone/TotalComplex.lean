module

public import PaperLib.Algebra.Homology.MonodromyCone.SnakeLemma
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.Algebra.Homology.ModuleCat.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Monodromy Mapping Cone Totalization

Monodromy mapping-cone totalizations `CochainComplex.monodromyTot C D` of `ℤ`-indexed cochain
complexes in `ModuleCat.{u} R` equipped with a cochain endomorphism `D : C ⟶ C`:

- **Total complex and functoriality**: `CochainComplex.monodromyTot C D` (`Tot_D(C) = Cone(D)[-1]`)
  with degree-`k` module `C.X k × C.X (k - 1)` and differential `(x, y) ↦ (d x, D x - d y)`,
  functoriality `CochainComplex.monodromyTotMap` on commuting cochain maps, natural projection
  `CochainComplex.monodromyTotFst`, and short-exactness preservation
  `CochainComplex.monodromyTotShortComplex_shortExact`.
- **Degree-`k` cohomology short exact sequence and single-degree identifications**:
  `CochainComplex.cokerToMonodromyTot` and `CochainComplex.monodromyTotToKer` forming the canonical
  short exact sequence `0 → coker H^{k-1}(D) → H^k(Tot_D(C)) → ker H^k(D) → 0`, with isomorphisms
  `CochainComplex.monodromyTotHomologyEquivKer` (when `IsZero (C.homology (k - 1))`) and
  `CochainComplex.monodromyTotHomologyEquivCoker` (when `IsZero (C.homology k)`), specialized to
  single-degree complexes in `CochainComplex.monodromyTotSingleHomologyZeroEquiv` and
  `CochainComplex.monodromyTotSingleHomologyOneEquiv`.

## Main declarations

* `CochainComplex.monodromyTot`, `CochainComplex.monodromyTotMap`, `CochainComplex.monodromyTotFst`,
  `CochainComplex.monodromyTotShortComplex`, `CochainComplex.monodromyTotShortComplex_shortExact`,
  `CochainComplex.monodromyTotToKer`, `CochainComplex.cokerToMonodromyTot`,
  `CochainComplex.exact_cokerToMonodromyTot_toKer`, `CochainComplex.monodromyTotHomologyEquivKer`,
  `CochainComplex.monodromyTotHomologyEquivCoker`,
  `CochainComplex.monodromyTotSingleHomologyZeroEquiv`,
  `CochainComplex.monodromyTotSingleHomologyOneEquiv`.
-/

@[expose] public section

open CategoryTheory Limits

namespace CochainComplex

section MonodromyTot

universe u v

variable {R : Type v} [Ring R]

private lemma up_next_int (k : ℤ) : (ComplexShape.up ℤ).next k = k + 1 :=
  (ComplexShape.up ℤ).next_eq' rfl

private lemma up_prev_int (k : ℤ) : (ComplexShape.up ℤ).prev k = k - 1 :=
  (ComplexShape.up ℤ).prev_eq' (sub_add_cancel k 1)

/-- Differential of `monodromyTot C D` from degree `i` to degree `j`. -/
noncomputable def monodromyTotDiff (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (i j : ℤ) :
    ModuleCat.of R ((C.X i) × (C.X (i - 1))) ⟶ ModuleCat.of R ((C.X j) × (C.X (j - 1))) :=
  if h : i + 1 = j then
    ModuleCat.ofHom
      { toFun := fun xy ↦
          ((C.d i j).hom xy.1,
            (C.XIsoOfEq (by omega : i = j - 1)).hom.hom
              ((D.f i).hom xy.1 - (C.d (i - 1) i).hom xy.2))
        map_add' := fun xy₁ xy₂ ↦ by simp [map_add, sub_add_sub_comm]
        map_smul' := fun r xy ↦ by simp [map_smul, smul_sub] }
  else 0

/-- Monodromy mapping cone totalization `Tot_D(C) = Cone(D)[-1]` with degree-`k` term
`(C.X k) × (C.X (k - 1))` and differential `(x, y) ↦ (d x, D x - d y)`. -/
noncomputable def monodromyTot (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X k := ModuleCat.of R ((C.X k) × (C.X (k - 1)))
  d i j := monodromyTotDiff C D i j
  shape i j hij := by
    have hne : i + 1 ≠ j := by simpa [ComplexShape.up_Rel] using hij
    simp [monodromyTotDiff, hne]
  d_comp_d' i j l hij hjl := by
    rw [ComplexShape.up_Rel] at hij hjl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    dsimp only [monodromyTotDiff]
    simp only [hij, hjl, ↓reduceDIte, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    apply Prod.ext
    · exact C.d_comp_d_apply i j l x
    · change (C.XIsoOfEq (by omega : j = l - 1)).hom.hom
        ((D.f j).hom ((C.d i j).hom x) -
          (C.d (j - 1) j).hom
            ((C.XIsoOfEq (by omega : i = j - 1)).hom.hom
              ((D.f i).hom x - (C.d (i - 1) i).hom y))) = 0
      have h_iso_d : (C.d (j - 1) j).hom
          ((C.XIsoOfEq (by omega : i = j - 1)).hom.hom
            ((D.f i).hom x - (C.d (i - 1) i).hom y)) =
          (C.d i j).hom ((D.f i).hom x - (C.d (i - 1) i).hom y) := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          HomologicalComplex.XIsoOfEq_hom_comp_d]
      rw [h_iso_d]
      have hdd : (C.d i j).hom ((C.d (i - 1) i).hom y) = 0 := C.d_comp_d_apply (i - 1) i j y
      rw [map_sub (C.d i j).hom, hdd, sub_zero, HomologicalComplex.Hom.comm_apply D i j x,
        sub_self, map_zero]

theorem monodromyTot_X (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C) (k : ℤ) :
    ((monodromyTot C D).X k : Type u) = ((C.X k) × (C.X (k - 1))) := rfl

/-- Explicit pair constructor into `(monodromyTot C D).X k`. -/
abbrev monodromyTotMk {C : CochainComplex (ModuleCat.{u} R) ℤ} {D : C ⟶ C} {k : ℤ}
    (x : C.X k) (y : C.X (k - 1)) : (monodromyTot C D).X k :=
  (x, y)

/-- First projection out of `(monodromyTot C D).X k`. -/
abbrev monodromyTotFstProj {C : CochainComplex (ModuleCat.{u} R) ℤ} {D : C ⟶ C} {k : ℤ}
    (xy : (monodromyTot C D).X k) : C.X k :=
  xy.1

/-- Second projection out of `(monodromyTot C D).X k`. -/
abbrev monodromyTotSndProj {C : CochainComplex (ModuleCat.{u} R) ℤ} {D : C ⟶ C} {k : ℤ}
    (xy : (monodromyTot C D).X k) : C.X (k - 1) :=
  xy.2

@[simp]
theorem monodromyTot_d_fst (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C) (i j : ℤ)
    (x : C.X i) (y : C.X (i - 1)) :
    monodromyTotFstProj (((monodromyTot C D).d i j).hom (monodromyTotMk x y)) =
      (C.d i j).hom x := by
  by_cases hij : i + 1 = j
  · change (((monodromyTotDiff C D i j).hom (x, y)).1) = (C.d i j).hom x
    simp [monodromyTotDiff, hij]
  · have hshape : C.d i j = 0 := C.shape i j (by simpa [ComplexShape.up_Rel] using hij)
    rw [hshape]
    change (((monodromyTotDiff C D i j).hom (x, y)).1) = (0 : C.X i ⟶ C.X j).hom x
    simp [monodromyTotDiff, hij]

theorem monodromyTot_d_snd_of_eq (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    {i j : ℤ} (hij : i + 1 = j) (x : C.X i) (y : C.X (i - 1)) :
    (C.XIsoOfEq (by omega : j - 1 = i)).hom.hom
        (monodromyTotSndProj (((monodromyTot C D).d i j).hom (monodromyTotMk x y))) =
      (D.f i).hom x - (C.d (i - 1) i).hom y := by
  change (C.XIsoOfEq (by omega : j - 1 = i)).hom.hom (((monodromyTotDiff C D i j).hom (x, y)).2) =
    (D.f i).hom x - (C.d (i - 1) i).hom y
  dsimp only [monodromyTotDiff]
  simp only [hij, ↓reduceDIte, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom, HomologicalComplex.XIsoOfEq_rfl]
  rfl

@[simp]
theorem monodromyTot_d_sub_one_apply (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (k : ℤ) (x : C.X (k - 1)) (y : C.X (k - 1 - 1)) :
    ((monodromyTot C D).d (k - 1) k).hom (monodromyTotMk x y) =
      monodromyTotMk ((C.d (k - 1) k).hom x)
        ((D.f (k - 1)).hom x - (C.d (k - 1 - 1) (k - 1)).hom y) := by
  refine Prod.ext (monodromyTot_d_fst C D (k - 1) k x y) ?_
  simpa [HomologicalComplex.XIsoOfEq_rfl] using
    monodromyTot_d_snd_of_eq C D (i := k - 1) (j := k) (sub_add_cancel k 1) x y

theorem monodromyTot_d_apply_eq_zero_iff (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (k : ℤ) (x : C.X k) (y : C.X (k - 1)) :
    ((monodromyTot C D).d k (k + 1)).hom (monodromyTotMk x y) = 0 ↔
      (C.d k (k + 1)).hom x = 0 ∧ (D.f k).hom x = (C.d (k - 1) k).hom y := by
  have hiff : ((monodromyTot C D).d k (k + 1)).hom (monodromyTotMk x y) = 0 ↔
      monodromyTotFstProj (((monodromyTot C D).d k (k + 1)).hom (monodromyTotMk x y)) = 0 ∧
      monodromyTotSndProj (((monodromyTot C D).d k (k + 1)).hom (monodromyTotMk x y)) = 0 :=
    Prod.ext_iff
  rw [hiff, monodromyTot_d_fst]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨hx, sub_eq_zero.mp ?_⟩
    rw [← monodromyTot_d_snd_of_eq C D rfl x y, hy, map_zero]
  · rintro ⟨hx, hy⟩
    refine ⟨hx, ?_⟩
    apply (ModuleCat.mono_iff_injective (C.XIsoOfEq (by omega : (k + 1) - 1 = k)).hom).mp
      inferInstance
    rw [monodromyTot_d_snd_of_eq C D rfl x y, hy, sub_self, map_zero]

/-- Functoriality of `monodromyTot` for cochain maps commuting with endomorphisms. -/
noncomputable def monodromyTotMap {C₁ C₂ : CochainComplex (ModuleCat.{u} R) ℤ}
    {D₁ : C₁ ⟶ C₁} {D₂ : C₂ ⟶ C₂} (φ : C₁ ⟶ C₂) (hφ : φ ≫ D₂ = D₁ ≫ φ) :
    monodromyTot C₁ D₁ ⟶ monodromyTot C₂ D₂ where
  f k := ModuleCat.ofHom ((φ.f k).hom.prodMap (φ.f (k - 1)).hom)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply Prod.ext
    · change monodromyTotFstProj
          (((monodromyTot C₂ D₂).d i j).hom
            (monodromyTotMk ((φ.f i).hom x) ((φ.f (i - 1)).hom y))) =
        (φ.f j).hom (monodromyTotFstProj (((monodromyTot C₁ D₁).d i j).hom (monodromyTotMk x y)))
      rw [monodromyTot_d_fst, monodromyTot_d_fst, HomologicalComplex.Hom.comm_apply]
    · change monodromyTotSndProj
          (((monodromyTot C₂ D₂).d i j).hom
            (monodromyTotMk ((φ.f i).hom x) ((φ.f (i - 1)).hom y))) =
        (φ.f (j - 1)).hom
          (monodromyTotSndProj (((monodromyTot C₁ D₁).d i j).hom (monodromyTotMk x y)))
      apply (ModuleCat.mono_iff_injective (C₂.XIsoOfEq (by omega : j - 1 = i)).hom).mp inferInstance
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        HomologicalComplex.XIsoOfEq_hom_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
        monodromyTot_d_snd_of_eq C₁ D₁ hij, monodromyTot_d_snd_of_eq C₂ D₂ hij, map_sub]
      have hD : (φ.f i).hom ((D₁.f i).hom x) = (D₂.f i).hom ((φ.f i).hom x) := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← hφ]; rfl
      rw [hD, HomologicalComplex.Hom.comm_apply]

@[simp]
theorem monodromyTotMap_f_apply {C₁ C₂ : CochainComplex (ModuleCat.{u} R) ℤ}
    {D₁ : C₁ ⟶ C₁} {D₂ : C₂ ⟶ C₂} (φ : C₁ ⟶ C₂) (hφ : φ ≫ D₂ = D₁ ≫ φ) (k : ℤ)
    (x : C₁.X k) (y : C₁.X (k - 1)) :
    ((monodromyTotMap φ hφ).f k).hom (monodromyTotMk x y) =
      monodromyTotMk ((φ.f k).hom x) ((φ.f (k - 1)).hom y) := rfl

@[simp]
theorem monodromyTotMap_id (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C) :
    monodromyTotMap (𝟙 C) (by simp) = 𝟙 (monodromyTot C D) := by
  ext k ⟨x, y⟩; rfl

theorem monodromyTotMap_comp {C₁ C₂ C₃ : CochainComplex (ModuleCat.{u} R) ℤ}
    {D₁ : C₁ ⟶ C₁} {D₂ : C₂ ⟶ C₂} {D₃ : C₃ ⟶ C₃}
    (φ : C₁ ⟶ C₂) (hφ : φ ≫ D₂ = D₁ ≫ φ) (ψ : C₂ ⟶ C₃) (hψ : ψ ≫ D₃ = D₂ ≫ ψ) :
    monodromyTotMap (φ ≫ ψ) (by rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc]) =
      monodromyTotMap φ hφ ≫ monodromyTotMap ψ hψ := by
  ext k ⟨x, y⟩; rfl

/-- Natural projection `monodromyTot C D ⟶ C` onto the first coordinate. -/
noncomputable def monodromyTotFst (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C) :
    monodromyTot C D ⟶ C where
  f k := ModuleCat.ofHom (LinearMap.fst R (C.X k) (C.X (k - 1)))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change (C.d i j).hom x =
      monodromyTotFstProj (((monodromyTot C D).d i j).hom (monodromyTotMk x y))
    exact (monodromyTot_d_fst C D i j x y).symm

@[simp]
theorem monodromyTotFst_f_apply (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C) (k : ℤ)
    (x : C.X k) (y : C.X (k - 1)) :
    ((monodromyTotFst C D).f k).hom (monodromyTotMk x y) = x := rfl

/-- Short complex of monodromy cone totalizations induced by an equivariant short complex. -/
noncomputable def monodromyTotShortComplex (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ))
    (D₁ : S.X₁ ⟶ S.X₁) (D₂ : S.X₂ ⟶ S.X₂) (D₃ : S.X₃ ⟶ S.X₃)
    (h₁ : S.f ≫ D₂ = D₁ ≫ S.f) (h₂ : S.g ≫ D₃ = D₂ ≫ S.g) :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (monodromyTotMap S.f h₁) (monodromyTotMap S.g h₂) (by
    ext k ⟨x, y⟩
    apply Prod.ext
    · change (S.g.f k).hom ((S.f.f k).hom x) = 0
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, S.zero]; rfl
    · change (S.g.f (k - 1)).hom ((S.f.f (k - 1)).hom y) = 0
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, S.zero]; rfl)

/-- If `S` is a short exact sequence of cochain complexes, then its monodromy mapping-cone
totalization `monodromyTotShortComplex S D₁ D₂ D₃ h₁ h₂` is short exact. -/
theorem monodromyTotShortComplex_shortExact {S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ)}
    (hS : S.ShortExact) (D₁ : S.X₁ ⟶ S.X₁) (D₂ : S.X₂ ⟶ S.X₂) (D₃ : S.X₃ ⟶ S.X₃)
    (h₁ : S.f ≫ D₂ = D₁ ≫ S.f) (h₂ : S.g ≫ D₃ = D₂ ≫ S.g) :
    (monodromyTotShortComplex S D₁ D₂ D₃ h₁ h₂).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro k
  have hk := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS k
  have hk' := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS (k - 1)
  have hf : Function.Injective ((monodromyTotShortComplex S D₁ D₂ D₃ h₁ h₂).f.f k).hom :=
    fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ Prod.ext (hk.injective_f (congrArg Prod.fst h))
      (hk'.injective_f (congrArg Prod.snd h))
  have hg : Function.Surjective ((monodromyTotShortComplex S D₁ D₂ D₃ h₁ h₂).g.f k).hom :=
    fun ⟨x, y⟩ ↦ let ⟨x', hx'⟩ := hk.surjective_g x; let ⟨y', hy'⟩ := hk'.surjective_g y
      ⟨(x', y'), Prod.ext hx' hy'⟩
  have hex : Function.Exact ((monodromyTotShortComplex S D₁ D₂ D₃ h₁ h₂).f.f k).hom
      ((monodromyTotShortComplex S D₁ D₂ D₃ h₁ h₂).g.f k).hom := by
    intro ⟨x, y⟩
    have hx := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hk.exact x
    have hy := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hk'.exact y
    constructor
    · intro hxy
      obtain ⟨x', hx'⟩ := hx.mp (congrArg Prod.fst hxy)
      obtain ⟨y', hy'⟩ := hy.mp (congrArg Prod.snd hxy)
      exact ⟨(x', y'), Prod.ext hx' hy'⟩
    · rintro ⟨⟨x', y'⟩, hxy⟩
      exact Prod.ext (hx.mpr ⟨x', congrArg Prod.fst hxy⟩) (hy.mpr ⟨y', congrArg Prod.snd hxy⟩)
  exact ModuleCat.shortComplex_shortExact _ hex hf hg

/-- Canonical projection `H^k(Tot_D(C)) →ₗ[R] ker H^k(D)`. -/
noncomputable def monodromyTotToKer (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C) (k : ℤ) :
    (monodromyTot C D).homology k →ₗ[R]
      LinearMap.ker (HomologicalComplex.homologyMap D k).hom :=
  (HomologicalComplex.homologyMap (monodromyTotFst C D) k).hom.codRestrict _ fun α ↦ by
    obtain ⟨z, rfl⟩ := (monodromyTot C D).moduleCat_homologyπ_surjective k α
    let xy : (monodromyTot C D).X k := ((monodromyTot C D).iCycles k).hom z
    have hd : ((monodromyTot C D).d k (k + 1)).hom xy = 0 :=
      (monodromyTot C D).moduleCat_d_iCycles_apply k (k + 1) z
    obtain ⟨hdx, hdy⟩ :=
      (monodromyTot_d_apply_eq_zero_iff C D k
        (monodromyTotFstProj xy) (monodromyTotSndProj xy)).mp hd
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← HomologicalComplex.homologyMap_comp]
    have hfst : ((monodromyTot C D).homologyπ k).hom z =
        ((monodromyTot C D).homologyπ k).hom
          ((monodromyTot C D).moduleCatCyclesMk xy (k + 1) (up_next_int k) hd) :=
      congrArg _ ((monodromyTot C D).moduleCat_iCycles_injective k (by
        rw [HomologicalComplex.iCycles_moduleCatCyclesMk]))
    rw [hfst, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
    exact (C.moduleCat_homologyπ_eq_zero_iff (m := k - 1) (up_prev_int k) _).mpr
      ⟨monodromyTotSndProj xy, by
        apply C.moduleCat_iCycles_injective k
        rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
          HomologicalComplex.iCycles_moduleCatCyclesMk]
        exact hdy.symm⟩

@[simp]
theorem monodromyTotToKer_homologyπ_mk (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (k : ℤ) (z : C.X k) (w : C.X (k - 1))
    (hdzw : ((monodromyTot C D).d k (k + 1)).hom (monodromyTotMk z w) = 0)
    (hdz : (C.d k (k + 1)).hom z = 0) :
    (monodromyTotToKer C D k (((monodromyTot C D).homologyπ k).hom
        ((monodromyTot C D).moduleCatCyclesMk (monodromyTotMk z w) (k + 1)
          ((ComplexShape.up ℤ).next_eq' rfl) hdzw)) :
          C.homology k) =
      (C.homologyπ k).hom
        (C.moduleCatCyclesMk z (k + 1) ((ComplexShape.up ℤ).next_eq' rfl) hdz) := by
  dsimp only [monodromyTotToKer, LinearMap.codRestrict_apply]
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  congr 1

/-- Lift of `(k - 1)`-cycles of `C` to `H^k(Tot_D(C))` via `w ↦ [(0, w)]`. -/
noncomputable def cyclesToMonodromyTot (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ C) (k : ℤ) :
    C.cycles (k - 1) →ₗ[R] (monodromyTot C D).homology k where
  toFun z := ((monodromyTot C D).homologyπ k).hom
    ((monodromyTot C D).moduleCatCyclesMk
      (monodromyTotMk 0 ((C.iCycles (k - 1)).hom z)) (k + 1) ((ComplexShape.up ℤ).next_eq' rfl)
      ((monodromyTot_d_apply_eq_zero_iff C D k _ _).mpr
        ⟨map_zero _, by rw [map_zero, C.moduleCat_d_iCycles_apply]⟩))
  map_add' z₁ z₂ := by
    rw [← map_add]; congr 1
    apply (monodromyTot C D).moduleCat_iCycles_injective k
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      map_add (((monodromyTot C D).iCycles k).hom),
      HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact Prod.ext (zero_add 0).symm (map_add ((C.iCycles (k - 1)).hom) z₁ z₂)
  map_smul' r z := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    apply (monodromyTot C D).moduleCat_iCycles_injective k
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      map_smul (((monodromyTot C D).iCycles k).hom),
      HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact Prod.ext (smul_zero r).symm (map_smul ((C.iCycles (k - 1)).hom) r z)

/-- `toCycles` vanishes after composing with `cyclesToMonodromyTot`. -/
lemma toCycles_comp_cyclesToMonodromyTot (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ C) (k : ℤ) :
    C.toCycles (k - 1 - 1) (k - 1) ≫ ModuleCat.ofHom (cyclesToMonodromyTot C D k) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  change cyclesToMonodromyTot C D k ((C.toCycles (k - 1 - 1) (k - 1)).hom u) = 0
  dsimp only [cyclesToMonodromyTot, LinearMap.coe_mk, AddHom.coe_mk]
  refine ((monodromyTot C D).moduleCat_homologyπ_eq_zero_iff (m := k - 1)
    (up_prev_int k) _).mpr
    ⟨monodromyTotMk 0 (-u), (monodromyTot C D).moduleCat_iCycles_injective k ?_⟩
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, monodromyTot_d_sub_one_apply,
    HomologicalComplex.moduleCat_iCycles_toCycles_apply]
  exact Prod.ext (by simp) (by simp)

/-- Induced map `H^{k-1}(C) →ₗ[R] H^k(Tot_D(C))` sending `[w] ↦ [(0, w)]`. -/
noncomputable def homologyToMonodromyTot (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ C) (k : ℤ) :
    C.homology (k - 1) →ₗ[R] (monodromyTot C D).homology k :=
  (CokernelCofork.IsColimit.desc'
    (C.homologyIsCokernel (k - 1 - 1) (k - 1) ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel _ 1)))
    (ModuleCat.ofHom (cyclesToMonodromyTot C D k))
    (toCycles_comp_cyclesToMonodromyTot C D k)).1.hom

lemma homologyToMonodromyTot_homologyπ (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ C) (k : ℤ) (w : C.cycles (k - 1)) :
    homologyToMonodromyTot C D k ((C.homologyπ (k - 1)).hom w) =
      ((monodromyTot C D).homologyπ k).hom
        ((monodromyTot C D).moduleCatCyclesMk
          (monodromyTotMk 0 ((C.iCycles (k - 1)).hom w)) (k + 1)
          ((ComplexShape.up ℤ).next_eq' rfl)
          ((monodromyTot_d_apply_eq_zero_iff C D k _ _).mpr
            ⟨map_zero _, by rw [map_zero, C.moduleCat_d_iCycles_apply]⟩)) := by
  have hc := (CokernelCofork.IsColimit.desc'
    (C.homologyIsCokernel (k - 1 - 1) (k - 1) (up_prev_int (k - 1)))
    (ModuleCat.ofHom (cyclesToMonodromyTot C D k))
    (toCycles_comp_cyclesToMonodromyTot C D k)).2
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) w

/-- Canonical inclusion `coker H^{k-1}(D) →ₗ[R] H^k(Tot_D(C))`. -/
noncomputable def cokerToMonodromyTot (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (k : ℤ) :
    (C.homology (k - 1) ⧸ LinearMap.range (HomologicalComplex.homologyMap D (k - 1)).hom) →ₗ[R]
      (monodromyTot C D).homology k :=
  (LinearMap.range (HomologicalComplex.homologyMap D (k - 1)).hom).liftQ
    (homologyToMonodromyTot C D k) (LinearMap.range_le_ker_iff.mpr <| by
      ext x
      obtain ⟨w, rfl⟩ := C.moduleCat_homologyπ_surjective (k - 1) x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply,
        HomologicalComplex.moduleCat_homologyMap_homologyπ, homologyToMonodromyTot_homologyπ]
      refine ((monodromyTot C D).moduleCat_homologyπ_eq_zero_iff (m := k - 1)
        (up_prev_int k) _).mpr
        ⟨monodromyTotMk ((C.iCycles (k - 1)).hom w) 0,
          (monodromyTot C D).moduleCat_iCycles_injective k ?_⟩
      rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
        HomologicalComplex.iCycles_moduleCatCyclesMk, monodromyTot_d_sub_one_apply,
        HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
      exact Prod.ext (C.moduleCat_d_iCycles_apply (k - 1) k w) (by simp))

@[simp]
theorem cokerToMonodromyTot_mk (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (k : ℤ) (w : C.X (k - 1)) (hw : (C.d (k - 1) k).hom w = 0) :
    cokerToMonodromyTot C D k
        (Submodule.Quotient.mk ((C.homologyπ (k - 1)).hom
          (C.moduleCatCyclesMk w k ((ComplexShape.up ℤ).next_eq' (sub_add_cancel k 1)) hw))) =
      ((monodromyTot C D).homologyπ k).hom
        ((monodromyTot C D).moduleCatCyclesMk (monodromyTotMk 0 w) (k + 1)
          ((ComplexShape.up ℤ).next_eq' rfl)
          ((monodromyTot_d_apply_eq_zero_iff C D k _ _).mpr
            ⟨map_zero _, by rw [map_zero, hw]⟩)) := by
  dsimp [cokerToMonodromyTot]
  rw [homologyToMonodromyTot_homologyπ]
  congr 1; apply (monodromyTot C D).moduleCat_iCycles_injective; simp

theorem cokerToMonodromyTot_injective (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (k : ℤ) : Function.Injective (cokerToMonodromyTot C D k) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  obtain ⟨w, rfl⟩ := C.moduleCat_homologyπ_surjective (k - 1) x
  have hq' := ((monodromyTot C D).moduleCat_homologyπ_eq_zero_iff (m := k - 1)
    (up_prev_int k) _).mp
    (by simpa [cokerToMonodromyTot, homologyToMonodromyTot_homologyπ] using hq)
  obtain ⟨uv, huv⟩ := hq'
  let u : C.X (k - 1) := monodromyTotFstProj uv
  let v : C.X (k - 1 - 1) := monodromyTotSndProj uv
  have huv_coe := congrArg (fun z ↦ ((monodromyTot C D).iCycles k) z) huv
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at huv_coe
  have huv_eq : (monodromyTotMk (D := D) ((C.d (k - 1) k).hom u)
      ((D.f (k - 1)).hom u - (C.d (k - 1 - 1) (k - 1)).hom v) :
        (monodromyTot C D).X k) =
      monodromyTotMk 0 ((C.iCycles (k - 1)).hom w) := by
    rw [← monodromyTot_d_sub_one_apply C D k u v]
    exact huv_coe
  have hdu : (C.d (k - 1) k).hom u = 0 := congrArg Prod.fst huv_eq
  have hdv : (D.f (k - 1)).hom u - (C.d (k - 1 - 1) (k - 1)).hom v = (C.iCycles (k - 1)).hom w :=
    congrArg Prod.snd huv_eq
  let u_cyc := C.moduleCatCyclesMk u k (by rw [up_next_int]; omega) hdu
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(C.homologyπ (k - 1)).hom u_cyc, ?_⟩
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  refine (C.moduleCat_homologyπ_eq_iff (m := k - 1 - 1) (up_prev_int (k - 1)) _ _).mpr ⟨v, ?_⟩
  simp only [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, u_cyc]
  rw [← hdv, sub_sub_cancel]

theorem monodromyTotToKer_surjective (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (k : ℤ) : Function.Surjective (monodromyTotToKer C D k) := by
  rintro ⟨α, hα⟩
  obtain ⟨z_cyc, rfl⟩ := C.moduleCat_homologyπ_surjective k α
  have hD : (C.homologyπ k).hom (HomologicalComplex.cyclesMap D k z_cyc) = 0 := by
    rw [← HomologicalComplex.moduleCat_homologyMap_homologyπ]; exact hα
  obtain ⟨w, hw⟩ := (C.moduleCat_homologyπ_eq_zero_iff (m := k - 1) (up_prev_int k) _).mp hD
  have hw_coe := congrArg (fun z ↦ (C.iCycles k).hom z) hw
  simp only [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hw_coe
  have hz_d : (C.d k (k + 1)).hom ((C.iCycles k).hom z_cyc) = 0 :=
    C.moduleCat_d_iCycles_apply k (k + 1) z_cyc
  have htot_d :
      ((monodromyTot C D).d k (k + 1)).hom (monodromyTotMk ((C.iCycles k).hom z_cyc) w) = 0 :=
    (monodromyTot_d_apply_eq_zero_iff C D k _ _).mpr ⟨hz_d, hw_coe.symm⟩
  refine ⟨((monodromyTot C D).homologyπ k).hom
    ((monodromyTot C D).moduleCatCyclesMk (monodromyTotMk ((C.iCycles k).hom z_cyc) w)
      (k + 1) (up_next_int k) htot_d), ?_⟩
  apply Subtype.ext
  rw [monodromyTotToKer_homologyπ_mk C D k _ _ htot_d hz_d]
  congr 1; apply C.moduleCat_iCycles_injective; simp

theorem range_cokerToMonodromyTot (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (k : ℤ) :
    LinearMap.range (cokerToMonodromyTot C D k) = LinearMap.ker (monodromyTotToKer C D k) := by
  ext α
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Submodule.Quotient.induction_on with | H x => ?_
    obtain ⟨w, rfl⟩ := C.moduleCat_homologyπ_surjective (k - 1) x
    have hw : (C.d (k - 1) k).hom ((C.iCycles (k - 1)).hom w) = 0 :=
      C.moduleCat_d_iCycles_apply (k - 1) k w
    have hw_eq : (C.homologyπ (k - 1)).hom w =
        (C.homologyπ (k - 1)).hom (C.moduleCatCyclesMk ((C.iCycles (k - 1)).hom w) k
          (by rw [up_next_int]; omega) hw) :=
      congrArg _ (C.moduleCat_iCycles_injective _ (by simp))
    rw [hw_eq, cokerToMonodromyTot_mk]
    refine Subtype.ext ?_
    rw [monodromyTotToKer_homologyπ_mk C D k 0 _ _ (map_zero _)]
    have hz0 : C.moduleCatCyclesMk 0 (k + 1) (up_next_int k) (map_zero _) = 0 :=
      C.moduleCat_iCycles_injective k (by simp)
    rw [hz0, map_zero]; rfl
  · intro hα
    obtain ⟨z_tot, rfl⟩ := (monodromyTot C D).moduleCat_homologyπ_surjective k α
    let zw : (monodromyTot C D).X k := ((monodromyTot C D).iCycles k).hom z_tot
    have hdzw : ((monodromyTot C D).d k (k + 1)).hom
        (monodromyTotMk (monodromyTotFstProj zw) (monodromyTotSndProj zw)) = 0 :=
      (monodromyTot C D).moduleCat_d_iCycles_apply k (k + 1) z_tot
    obtain ⟨hdz, hdw⟩ :=
      (monodromyTot_d_apply_eq_zero_iff C D k
        (monodromyTotFstProj zw) (monodromyTotSndProj zw)).mp hdzw
    have hz_tot_eq : z_tot =
        (monodromyTot C D).moduleCatCyclesMk
          (monodromyTotMk (monodromyTotFstProj zw) (monodromyTotSndProj zw))
          (k + 1) (up_next_int k) hdzw :=
      (monodromyTot C D).moduleCat_iCycles_injective k (by
        rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; rfl)
    rw [LinearMap.mem_ker, hz_tot_eq] at hα
    have hα' := congrArg Subtype.val hα
    rw [monodromyTotToKer_homologyπ_mk C D k (monodromyTotFstProj zw) (monodromyTotSndProj zw)
      hdzw hdz] at hα'
    obtain ⟨b, hb⟩ := (C.moduleCat_homologyπ_eq_zero_iff (m := k - 1) (up_prev_int k) _).mp hα'
    have hb_coe := congrArg (fun z ↦ (C.iCycles k).hom z) hb
    simp only [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk] at hb_coe
    have hdw_b : (C.d (k - 1) k).hom (monodromyTotSndProj zw - (D.f (k - 1)).hom b) = 0 := by
      rw [map_sub, ← hdw, HomologicalComplex.Hom.comm_apply, hb_coe, sub_self]
    refine ⟨Submodule.Quotient.mk ((C.homologyπ (k - 1)).hom
      (C.moduleCatCyclesMk (monodromyTotSndProj zw - (D.f (k - 1)).hom b) k
        (by rw [up_next_int]; omega) hdw_b)), ?_⟩
    rw [cokerToMonodromyTot_mk, hz_tot_eq]
    symm
    refine ((monodromyTot C D).moduleCat_homologyπ_eq_iff (m := k - 1)
      (up_prev_int k) _ _).mpr ⟨monodromyTotMk b 0, ?_⟩
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.iCycles_moduleCatCyclesMk, monodromyTot_d_sub_one_apply]
    refine Prod.ext ?_ ?_
    · change (C.d (k - 1) k).hom b = monodromyTotFstProj zw - 0
      rw [hb_coe, sub_zero]
    · change (D.f (k - 1)).hom b - (C.d (k - 1 - 1) (k - 1)).hom 0 =
        monodromyTotSndProj zw - (monodromyTotSndProj zw - (D.f (k - 1)).hom b)
      rw [map_zero, sub_zero, sub_sub_cancel]

/-- Short exactness `Function.Exact (cokerToMonodromyTot ...) (monodromyTotToKer ...)` of the
cohomology sequence of `monodromyTot C D`. -/
theorem exact_cokerToMonodromyTot_toKer (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : C ⟶ C)
    (k : ℤ) : Function.Exact (cokerToMonodromyTot C D k) (monodromyTotToKer C D k) :=
  LinearMap.exact_iff.mpr (range_cokerToMonodromyTot C D k).symm

/-- When `H^{k-1}(C) = 0`, `monodromyTotToKer` is an isomorphism
`H^k(Tot_D(C)) ≃ₗ[R] ker H^k(D)`. -/
noncomputable def monodromyTotHomologyEquivKer (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ C) (k : ℤ) (hC : IsZero (C.homology (k - 1))) :
    (monodromyTot C D).homology k ≃ₗ[R]
      LinearMap.ker (HomologicalComplex.homologyMap D k).hom :=
  LinearEquiv.ofBijective (monodromyTotToKer C D k) ⟨by
    refine (injective_iff_map_eq_zero _).mpr fun α hα ↦ ?_
    have hmem : α ∈ LinearMap.range (cokerToMonodromyTot C D k) := by
      rw [range_cokerToMonodromyTot]; exact LinearMap.mem_ker.mpr hα
    obtain ⟨q, rfl⟩ := hmem
    have _ : Subsingleton (C.homology (k - 1)) := ModuleCat.isZero_iff_subsingleton.mp hC
    rw [Subsingleton.elim q 0, map_zero], monodromyTotToKer_surjective C D k⟩

@[simp]
theorem monodromyTotHomologyEquivKer_apply (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ C) (k : ℤ) (hC : IsZero (C.homology (k - 1)))
    (α : (monodromyTot C D).homology k) :
    monodromyTotHomologyEquivKer C D k hC α = monodromyTotToKer C D k α := rfl

/-- When `H^k(C) = 0`, `cokerToMonodromyTot` gives a canonical equivalence
`H^k(Tot_D(C)) ≃ₗ[R] coker H^{k-1}(D)`. -/
noncomputable def monodromyTotHomologyEquivCoker (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ C) (k : ℤ) (hC : IsZero (C.homology k)) :
    (monodromyTot C D).homology k ≃ₗ[R]
      (C.homology (k - 1) ⧸ LinearMap.range (HomologicalComplex.homologyMap D (k - 1)).hom) :=
  LinearEquiv.symm <| LinearEquiv.ofBijective (cokerToMonodromyTot C D k)
    ⟨cokerToMonodromyTot_injective C D k, fun α ↦ by
      have _ : Subsingleton (C.homology k) := ModuleCat.isZero_iff_subsingleton.mp hC
      have hα : α ∈ LinearMap.ker (monodromyTotToKer C D k) :=
        LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
      rw [← range_cokerToMonodromyTot] at hα
      exact hα⟩

@[simp]
theorem monodromyTotHomologyEquivCoker_symm_apply (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ C) (k : ℤ) (hC : IsZero (C.homology k))
    (q : C.homology (k - 1) ⧸ LinearMap.range (HomologicalComplex.homologyMap D (k - 1)).hom) :
    (monodromyTotHomologyEquivCoker C D k hC).symm q = cokerToMonodromyTot C D k q := rfl

/-- Explicit cocycle formula for `monodromyTotHomologyEquivCoker`: `[(z, w)] ↦ [[w - D b]]`
whenever `d b = z`. -/
theorem monodromyTotHomologyEquivCoker_apply_mk (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ C) (k : ℤ) (hC : IsZero (C.homology k)) (z : C.X k) (w : C.X (k - 1))
    (hdzw : ((monodromyTot C D).d k (k + 1)).hom (monodromyTotMk z w) = 0)
    {b : C.X (k - 1)} (hb : (C.d (k - 1) k).hom b = z) :
    monodromyTotHomologyEquivCoker C D k hC
        (((monodromyTot C D).homologyπ k).hom
          ((monodromyTot C D).moduleCatCyclesMk (monodromyTotMk z w) (k + 1)
            ((ComplexShape.up ℤ).next_eq' rfl) hdzw)) =
      Submodule.Quotient.mk ((C.homologyπ (k - 1)).hom
        (C.moduleCatCyclesMk (w - (D.f (k - 1)).hom b) k
          ((ComplexShape.up ℤ).next_eq' (sub_add_cancel k 1)) (by
          have hdw := ((monodromyTot_d_apply_eq_zero_iff C D k z w).mp hdzw).2
          rw [map_sub, ← hdw, HomologicalComplex.Hom.comm_apply, hb, sub_self]))) := by
  symm
  rw [← LinearEquiv.symm_apply_eq, monodromyTotHomologyEquivCoker_symm_apply,
    cokerToMonodromyTot_mk]
  symm
  refine ((monodromyTot C D).moduleCat_homologyπ_eq_iff (m := k - 1)
    (up_prev_int k) _ _).mpr ⟨monodromyTotMk b 0, ?_⟩
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk, monodromyTot_d_sub_one_apply]
  exact Prod.ext (by change (C.d (k - 1) k).hom b = z - 0; rw [hb, sub_zero])
    (by change (D.f (k - 1)).hom b - (C.d (k - 1 - 1) (k - 1)).hom 0 =
      w - (w - (D.f (k - 1)).hom b); rw [map_zero, sub_zero, sub_sub_cancel])

/-- For a single-degree module `L` in degree `0` with `DL : L ⟶ L`,
`H^0(Tot_D(L[0])) ≃ₗ[R] ker DL`. -/
noncomputable def monodromyTotSingleHomologyZeroEquiv (L : ModuleCat.{u} R) (DL : L ⟶ L) :
    (monodromyTot ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj L)
        ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map DL)).homology 0
      ≃ₗ[R] LinearMap.ker DL.hom :=
  let S₀ := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj L
  let DS := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map DL
  let eIso := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 L
  (monodromyTotHomologyEquivKer S₀ DS 0
    (HomologicalComplex.isZero_single_obj_homology _ 0 L (-1) (by decide))).trans
    { toFun := fun ⟨x, hx⟩ ↦ ⟨eIso.hom.hom x, by
        have h := congrArg eIso.hom.hom hx
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          HomologicalComplex.singleObjHomologySelfIso_hom_naturality] at h
        simpa [DS] using h⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul _ r _)
      invFun := fun ⟨y, hy⟩ ↦ ⟨eIso.inv.hom y, by
        have hnat := HomologicalComplex.singleObjHomologySelfIso_inv_naturality
          (ComplexShape.up ℤ) 0 DL
        change (HomologicalComplex.homologyMap DS 0).hom (eIso.inv.hom y) = 0
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hnat, ModuleCat.hom_comp,
          LinearMap.comp_apply, LinearMap.mem_ker.mp hy, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (eIso.hom_inv_id_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eIso.inv_hom_id_apply y.1) }

/-- For a single-degree module `L` in degree `0` with `DL : L ⟶ L`,
`H^1(Tot_D(L[0])) ≃ₗ[R] L ⧸ range DL`. -/
noncomputable def monodromyTotSingleHomologyOneEquiv (L : ModuleCat.{u} R) (DL : L ⟶ L) :
    (monodromyTot ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj L)
        ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map DL)).homology 1
      ≃ₗ[R] (L ⧸ LinearMap.range DL.hom) :=
  let S₀ := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj L
  let DS := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map DL
  let eIso := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 L
  let eLin : S₀.homology (1 - 1) ≃ₗ[R] L := eIso.toLinearEquiv
  have hmap :
      (LinearMap.range (HomologicalComplex.homologyMap DS (1 - 1)).hom).map (eLin : _ →ₗ[R] L) =
        LinearMap.range DL.hom := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨eIso.hom.hom a, ?_⟩
      change DL.hom (eIso.hom.hom a) = eIso.hom.hom ((HomologicalComplex.homologyMap DS 0).hom a)
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← HomologicalComplex.singleObjHomologySelfIso_hom_naturality]
      rfl
    · rintro ⟨x, rfl⟩
      refine ⟨(HomologicalComplex.homologyMap DS (1 - 1)).hom (eIso.inv.hom x),
        ⟨eIso.inv.hom x, rfl⟩, ?_⟩
      change eIso.hom.hom ((HomologicalComplex.homologyMap DS 0).hom (eIso.inv.hom x)) = DL.hom x
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        HomologicalComplex.singleObjHomologySelfIso_hom_naturality, ModuleCat.hom_comp,
        LinearMap.comp_apply, eIso.inv_hom_id_apply]
  (monodromyTotHomologyEquivCoker S₀ DS 1
    (HomologicalComplex.isZero_single_obj_homology _ 0 L 1 (by decide))).trans
    (Submodule.Quotient.equiv _ _ eLin hmap)

@[simp]
theorem monodromyTotSingleHomologyZeroEquiv_coe (L : ModuleCat.{u} R) (DL : L ⟶ L)
    (α : (monodromyTot ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj L)
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map DL)).homology 0) :
    (monodromyTotSingleHomologyZeroEquiv L DL α : L) =
      ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 L).hom).hom
        (monodromyTotToKer _ _ 0 α).1 := rfl

@[simp]
theorem monodromyTotSingleHomologyOneEquiv_symm_mk (L : ModuleCat.{u} R) (DL : L ⟶ L) (x : L) :
    (monodromyTotSingleHomologyOneEquiv L DL).symm (Submodule.Quotient.mk x) =
      cokerToMonodromyTot _ _ 1 (Submodule.Quotient.mk
        (((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 L).inv).hom x)) := by
  dsimp [monodromyTotSingleHomologyOneEquiv]
  rfl

end MonodromyTot

end CochainComplex
