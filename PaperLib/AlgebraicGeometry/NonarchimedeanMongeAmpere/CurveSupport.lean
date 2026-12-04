module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelLattice
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Evaluation
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.IdealGluing
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Localization

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Evaluation
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Localization
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelDomination.GenericFiber
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.NagataModel

/-!
# Blowup Support Control for Truncated Model Functions

For any `ℤ`-model function `ψ ∈ zModelFunctions K X`, realizes `ψ ⊔ 0` by an algebraic model
on the blowup `ℐ.blowup` of `(g_i, ϖ^N)` (from
`ModelLattice.sup_zero_mem_modelFunctions_of_zModel`) together with a global section `s_ϖ` of
`ℒ₁` whose nonvanishing locus contains `closure {red(q)}` for every Berkovich point `q` with
`ψ q < 0`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

open ModelMetric

section CurveSupport

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private noncomputable def invIsoMkSupport {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (e : L₁.obj ≅ L₂.obj) : L₁ ≅ L₂ :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X) e

private lemma sheafι_app_smul {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens)
    (r : Γ(X, U)) (x : Γ(I.sheaf, U)) :
    (I.sheafι.app U (r • x) : Γ(X, U)) =
      r * ((id : Γ(X, U) → Γ(X, U)) (I.sheafι.app U x)) :=
  Scheme.Modules.Hom.app_smul I.sheafι r x

private lemma sheafι_app_smul_add_smul {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens)
    (c₁ c₂ : Γ(X, U)) (x₁ x₂ : Γ(I.sheaf, U)) :
    (I.sheafι.app U (c₁ • x₁ + c₂ • x₂) : Γ(X, U)) =
      c₁ * ((id : Γ(X, U) → Γ(X, U)) (I.sheafι.app U x₁)) +
        c₂ * ((id : Γ(X, U) → Γ(X, U)) (I.sheafι.app U x₂)) :=
  (map_add (I.sheafι.app U).hom (c₁ • x₁) (c₂ • x₂)).trans
    (congrArg₂ (· + ·) (Scheme.Modules.Hom.app_smul I.sheafι c₁ x₁)
      (Scheme.Modules.Hom.app_smul I.sheafι c₂ x₂))

private lemma ofIdealTop_le_mem_sections {X : Scheme.{u}} {b : Γ(X, ⊤)}
    {I : X.IdealSheafData}
    (hle : Scheme.IdealSheafData.ofIdealTop (Ideal.span {b}) ≤ I) :
    b ∈ I.sections ⊤ := by
  refine I.mem_sections_of_forall_exists fun x _ ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨U, homOfLE le_top, hxU, ?_⟩
  rw [Scheme.IdealSheafData.sections_eq_ideal (I := I) (U := ⟨U, hU⟩)]
  have hUle := hle ⟨U, hU⟩
  rw [Scheme.IdealSheafData.ofIdealTop_ideal] at hUle
  exact hUle (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton b)))

private lemma ideal_comap_le_mem_sections {X Y : Scheme.{u}} (π : Y ⟶ X)
    (I : X.IdealSheafData) (U : X.Opens) (g : Γ(X, U))
    (hg : g ∈ I.sections U) :
    π.app U g ∈ (I.comap π).sections (π ⁻¹ᵁ U) := by
  refine (I.comap π).mem_sections_of_forall_exists fun y hy ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy (π ⁻¹ᵁ U).isOpen
  obtain ⟨_, ⟨V, hV, rfl⟩, hπyV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (hWU hyW) U.isOpen
  let WV : Y.Opens := W ⊓ π ⁻¹ᵁ V
  obtain ⟨W₀, hW₀, hyW₀, hW₀le⟩ :=
    exists_isAffineOpen_mem_and_subset (show y ∈ WV from ⟨hyW, hπyV⟩)
  have hW₀U : W₀ ≤ π ⁻¹ᵁ U := hW₀le.trans (inf_le_left.trans hWU)
  have hW₀V : W₀ ≤ π ⁻¹ᵁ V := hW₀le.trans inf_le_right
  refine ⟨W₀, homOfLE hW₀U, hyW₀, ?_⟩
  rw [Scheme.IdealSheafData.sections_eq_ideal (I := I.comap π) (U := ⟨W₀, hW₀⟩)]
  rw [Scheme.IdealSheafData.ideal_comap_of_le I π ⟨V, hV⟩ ⟨W₀, hW₀⟩ hW₀V]
  have hres : Y.presheaf.map (homOfLE hW₀U).op (π.app U g) =
      π.appLE V W₀ hW₀V (X.presheaf.map (homOfLE (show V ≤ U from hVU)).op g) := by
    change ((π.app U ≫ Y.presheaf.map (homOfLE hW₀U).op)) g =
      (X.presheaf.map (homOfLE (show V ≤ U from hVU)).op ≫ π.app V ≫
        Y.presheaf.map (homOfLE hW₀V).op) g
    rw [← Category.assoc, π.naturality (homOfLE (show V ≤ U from hVU)).op, Category.assoc,
      ← Y.presheaf.map_comp, ← op_comp]
    rfl
  rw [hres]
  apply Ideal.mem_map_of_mem
  rw [← Scheme.IdealSheafData.sections_eq_ideal (I := I) (U := ⟨V, hV⟩)]
  exact I.map_mem_sections (homOfLE hVU) hg

private lemma pullbackSections_top_congr {X Y : Scheme.{u}} (j : X ⟶ Y) (M : Y.Modules)
    {U : Y.Opens} (hU : U = ⊤) (s : Γ(M, U)) (s₀ : Γ(M, ⊤)) (hs : HEq s s₀)
    (hV : ⊤ ≤ j ⁻¹ᵁ U) :
    j.pullbackSections M ⊤ s₀ =
      ((Scheme.Modules.pullback j).obj M).presheaf.map (homOfLE hV).op
        (j.pullbackSections M U s) := by
  subst hU; cases hs
  rw [← Scheme.Hom.pullbackSectionsLE_apply]
  exact (Scheme.Hom.pullbackSectionsLE_self j M ⊤ s₀).symm

private lemma trivialObjIsoUnit_hom_res_top_eq_one {X : Scheme.{u}} {U : X.Opens} (hU : ⊤ ≤ U)
    (a b : Γ(X, U)) (x : Γ((InvertibleSheaf.trivial X).obj, U))
    (y : Γ((InvertibleSheaf.trivial X).obj, ⊤))
    (hy : y = (InvertibleSheaf.trivial X).obj.presheaf.map (homOfLE hU).op (a • x))
    (hx : (InvertibleSheaf.trivialObjIsoUnit X).hom.app U x =
      (show Γ(𝟙_ X.Modules, U) from b)) (hab : a * b = 1) :
    (show Γ(X, ⊤) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app ⊤ y) = 1 := by
  let f := (InvertibleSheaf.trivialObjIsoUnit X).hom
  have h1 : (show Γ(X, U) from f.app U (a • x)) = a * b := by
    change f.app U (a • x) = a • (show Γ(𝟙_ X.Modules, U) from b)
    rw [Scheme.Modules.Hom.app_smul, hx]
  have hnat : (show Γ(X, ⊤) from f.app ⊤
      ((InvertibleSheaf.trivial X).obj.presheaf.map (homOfLE hU).op (a • x))) =
      X.presheaf.map (homOfLE hU).op (f.app U (a • x)) :=
    PresheafOfModules.naturality_apply f.val (homOfLE hU).op (a • x)
  have h2 : (show Γ(X, ⊤) from f.app ⊤ y) =
      X.presheaf.map (homOfLE hU).op (f.app U (a • x)) := by
    rw [hy]
    exact hnat
  calc (show Γ(X, ⊤) from f.app ⊤ y)
      = X.presheaf.map (homOfLE hU).op (f.app U (a • x)) := h2
    _ = X.presheaf.map (homOfLE hU).op (a * b) := congrArg _ h1
    _ = X.presheaf.map (homOfLE hU).op 1 := by rw [hab]
    _ = 1 := map_one _

/-- **Blowup Support Realization (with unit trivialization)**: strengthens
`exists_integral_model_sup_zero_support` by exposing that `s_ϖ` restricts on the generic fiber
to the unit section `1 : Γ(X, ⊤)` under `e₁` and `trivialObjIsoUnit X`. -/
theorem exists_integral_model_sup_zero_support_with_norm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {ψ : C(X.BerkovichAnalytification K, ℝ)} (hψ : ψ ∈ zModelFunctions K X) :
    ∃ (𝒳₁ : Scheme.{u}) (_ : 𝒳₁.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳₁) (j₁ : X ⟶ 𝒳₁)
      (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
      (ℒ₁ : InvertibleSheaf 𝒳₁)
      (e₁ : (InvertibleSheaf.pullback j₁).obj ℒ₁ ≅ InvertibleSheaf.trivial X)
      (m₁ : ContinuousMetric K (InvertibleSheaf.trivial X))
      (s_ϖ : Γ(ℒ₁.obj, ⊤)),
      IsInducedByModel h𝒳₁ ℒ₁ e₁ m₁ ∧
      m₁ = (ContinuousMetric.trivialMetric K X).twist (ψ ⊔ 0) ∧
      (show Γ(X, ⊤) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app ⊤
        (e₁.hom.hom.app ⊤ (j₁.pullbackSections ℒ₁.obj ⊤ s_ϖ))) = 1 ∧
      ∀ q : X.BerkovichAnalytification K, ψ q < 0 →
        ∀ z : 𝒳₁, z ∈ closure ({reductionCenter h𝒳₁ q} : Set 𝒳₁) →
          z ∈ ℒ₁.obj.nonvanishingLocus s_ϖ := by
  classical
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hm⟩ :=
    (isAlgebraicModelMetric_iff K _).mp ((mem_zModelFunctions_iff K).mp hψ)
  obtain ⟨ϖ, hϖ0, _, _⟩ := exists_pseudoUniformizer K
  have _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  have _ : IsSeparated (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) :=
    h𝒳.isProper_model.toIsSeparated
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
  have hinf : ∀ U V : 𝒳.affineOpens, IsAffineOpen (U.1 ⊓ V.1) := fun U V ↦
    (isAffineOpen_inter_and_exists_sum_mul
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) U.2 V.2).1
  have hloc : ∀ y : 𝒳, ∃ (𝒰 : 𝒳.Opens) (s : Γ(ℒ.obj, 𝒰)),
      IsAffineOpen 𝒰 ∧ y ∈ 𝒰 ∧ 𝒰 ≤ ℒ.obj.nonvanishingLocus s := fun y ↦ by
    obtain ⟨W, t, hyW⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj y
    obtain ⟨𝒰, h𝒰, hy𝒰, h𝒰W⟩ := exists_isAffineOpen_mem_and_subset hyW
    have h𝒰W' : 𝒰 ≤ W := h𝒰W
    refine ⟨𝒰, ℒ.obj.presheaf.map (homOfLE h𝒰W').op
      (Scheme.Modules.trivializationGenerator ℒ.obj t), h𝒰, hy𝒰, ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl h𝒰W'
  choose 𝒰₀ s₀ h𝒰₀_aff hy𝒰₀ h𝒰₀_nv using hloc
  obtain ⟨finCov, hfinCov⟩ := isCompact_univ.elim_finite_subcover
    (fun y : 𝒳 ↦ (𝒰₀ y : Set 𝒳)) (fun y ↦ (𝒰₀ y).isOpen)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hy𝒰₀ y⟩)
  let ι := {y : 𝒳 // y ∈ finCov}
  have _ : Finite ι := inferInstance
  let 𝒰 : ι → 𝒳.affineOpens := fun i ↦ ⟨𝒰₀ i.1, h𝒰₀_aff i.1⟩
  let s : ∀ i : ι, Γ(ℒ.obj, (𝒰 i).1) := fun i ↦ s₀ i.1
  have hs_nv : ∀ i : ι, (𝒰 i).1 ≤ ℒ.obj.nonvanishingLocus (s i) :=
    fun i ↦ h𝒰₀_nv i.1
  have hcov : ⨆ i : ι, (𝒰 i).1 = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.mp (hfinCov (Set.mem_univ y))
    exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hyz⟩
  let f : ∀ i : ι, Γ(X, j ⁻¹ᵁ (𝒰 i).1) := fun i ↦
    (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ (𝒰 i).1)
      (e.hom.hom.app (j ⁻¹ᵁ (𝒰 i).1) (j.pullbackSections ℒ.obj (𝒰 i).1 (s i)))
  have hclear : ∀ i : ι, ∃ (n : ℕ) (g : Γ(𝒳, (𝒰 i).1)),
      j.app (𝒰 i).1 g = j.app (𝒰 i).1 (modelUniformizer 𝒳 ϖ (𝒰 i).1) ^ n * f i :=
    fun i ↦ exists_mul_pow_eq_model_app h𝒳 ϖ (𝒰 i) (f i)
  choose n₀ g₀ hg₀ using hclear
  let _ : Fintype ι := Fintype.ofFinite ι
  let N : ℕ := Finset.univ.sup n₀
  let g : ∀ i : ι, Γ(𝒳, (𝒰 i).1) := fun i ↦
    modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ (N - n₀ i) * g₀ i
  have hg : ∀ i : ι, j.app (𝒰 i).1 (g i) =
      j.app (𝒰 i).1 (modelUniformizer 𝒳 ϖ (𝒰 i).1) ^ N * f i := by
    intro i
    dsimp only [g]
    rw [map_mul, map_pow, hg₀ i, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
  let I : ∀ i : ι, Ideal Γ(𝒳, (𝒰 i).1) := fun i ↦
    Ideal.span {g i, modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N}
  have hcompat : ∀ (i k : ι) (W : 𝒳.affineOpens)
      (hWi : W.1 ≤ (𝒰 i).1) (hWk : W.1 ≤ (𝒰 k).1),
      (I i).map (𝒳.presheaf.map (homOfLE hWi).op).hom =
        (I k).map (𝒳.presheaf.map (homOfLE hWk).op).hom := by
    intro i k W hWi hWk
    have hsi_W :
        W.1 ≤ ℒ.obj.nonvanishingLocus (ℒ.obj.presheaf.map (homOfLE hWi).op (s i)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (hWi.trans (hs_nv i))
    have hsk_W :
        W.1 ≤ ℒ.obj.nonvanishingLocus (ℒ.obj.presheaf.map (homOfLE hWk).op (s k)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (hWk.trans (hs_nv k))
    obtain ⟨u, hu⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hsk_W
      (ℒ.obj.presheaf.map (homOfLE hWi).op (s i))
    obtain ⟨v, hv⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hsi_W
      (ℒ.obj.presheaf.map (homOfLE hWk).op (s k))
    have hpull_eq : ∀ (a b : ι) (ha : W.1 ≤ (𝒰 a).1) (hb : W.1 ≤ (𝒰 b).1)
        (c : Γ(𝒳, W.1)),
        c • ℒ.obj.presheaf.map (homOfLE hb).op (s b) =
          ℒ.obj.presheaf.map (homOfLE ha).op (s a) →
        c * 𝒳.presheaf.map (homOfLE hb).op (g b) = 𝒳.presheaf.map (homOfLE ha).op (g a) := by
      intro a b ha hb c hc
      apply injective_model_app h𝒳 W
      rw [map_mul]
      have hnat_a : j.app W.1 (𝒳.presheaf.map (homOfLE ha).op (g a)) =
          X.presheaf.map (homOfLE (Set.preimage_mono ha)).op (j.app (𝒰 a).1 (g a)) :=
        ConcreteCategory.congr_hom (j.naturality (homOfLE ha).op) (g a)
      have hnat_b : j.app W.1 (𝒳.presheaf.map (homOfLE hb).op (g b)) =
          X.presheaf.map (homOfLE (Set.preimage_mono hb)).op (j.app (𝒰 b).1 (g b)) :=
        ConcreteCategory.congr_hom (j.naturality (homOfLE hb).op) (g b)
      have hϖ_a : X.presheaf.map (homOfLE (Set.preimage_mono ha)).op
          (j.app (𝒰 a).1 (modelUniformizer 𝒳 ϖ (𝒰 a).1)) =
          j.app W.1 (modelUniformizer 𝒳 ϖ W.1) := by
        have h : j.app W.1
            (𝒳.presheaf.map (homOfLE ha).op (modelUniformizer 𝒳 ϖ (𝒰 a).1)) =
            X.presheaf.map (homOfLE (Set.preimage_mono ha)).op
              (j.app (𝒰 a).1 (modelUniformizer 𝒳 ϖ (𝒰 a).1)) :=
          ConcreteCategory.congr_hom (j.naturality (homOfLE ha).op) _
        rw [← h, modelUniformizer_res]
      have hϖ_b : X.presheaf.map (homOfLE (Set.preimage_mono hb)).op
          (j.app (𝒰 b).1 (modelUniformizer 𝒳 ϖ (𝒰 b).1)) =
          j.app W.1 (modelUniformizer 𝒳 ϖ W.1) := by
        have h : j.app W.1
            (𝒳.presheaf.map (homOfLE hb).op (modelUniformizer 𝒳 ϖ (𝒰 b).1)) =
            X.presheaf.map (homOfLE (Set.preimage_mono hb)).op
              (j.app (𝒰 b).1 (modelUniformizer 𝒳 ϖ (𝒰 b).1)) :=
          ConcreteCategory.congr_hom (j.naturality (homOfLE hb).op) _
        rw [← h, modelUniformizer_res]
      have hsec_eq : j.app W.1 c *
          X.presheaf.map (homOfLE (Set.preimage_mono hb)).op (f b) =
          X.presheaf.map (homOfLE (Set.preimage_mono ha)).op (f a) := by
        have hres (d : ι) (hd : W.1 ≤ (𝒰 d).1) :
            (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
              (e.hom.hom.app (j ⁻¹ᵁ W.1)
                (j.pullbackSections ℒ.obj W.1 (ℒ.obj.presheaf.map (homOfLE hd).op (s d)))) =
            X.presheaf.map (homOfLE (Set.preimage_mono hd)).op (f d) := by
          let yd : Γ(((InvertibleSheaf.pullback j).obj ℒ).obj, j ⁻¹ᵁ (𝒰 d).1) :=
            j.pullbackSections ℒ.obj (𝒰 d).1 (s d)
          have h1 : e.hom.hom.app (j ⁻¹ᵁ W.1)
              (j.pullbackSections ℒ.obj W.1 (ℒ.obj.presheaf.map (homOfLE hd).op (s d))) =
              e.hom.hom.app (j ⁻¹ᵁ W.1)
                (((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map
                  ((Opens.map j.base).map (homOfLE hd)).op yd) :=
            congrArg (e.hom.hom.app (j ⁻¹ᵁ W.1))
              (Scheme.Hom.pullbackSections_restrict j ℒ.obj (𝒰 d).1 (homOfLE hd) (s d)).symm
          have h2 : e.hom.hom.app (j ⁻¹ᵁ W.1)
              (((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map
                ((Opens.map j.base).map (homOfLE hd)).op yd) =
              (InvertibleSheaf.trivial X).obj.presheaf.map
                ((Opens.map j.base).map (homOfLE hd)).op
                (e.hom.hom.app (j ⁻¹ᵁ (𝒰 d).1) yd) :=
            e.hom.hom.mapPresheaf.naturality_apply ((Opens.map j.base).map (homOfLE hd)).op yd
          have h3 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
              ((InvertibleSheaf.trivial X).obj.presheaf.map
                ((Opens.map j.base).map (homOfLE hd)).op
                (e.hom.hom.app (j ⁻¹ᵁ (𝒰 d).1) yd)) =
              X.presheaf.map (homOfLE (Set.preimage_mono hd)).op (f d) :=
            (InvertibleSheaf.trivialObjIsoUnit X).hom.mapPresheaf.naturality_apply
              ((Opens.map j.base).map (homOfLE hd)).op (e.hom.hom.app (j ⁻¹ᵁ (𝒰 d).1) yd)
          rw [h1, h2, h3]
        have hmap_smul (r : Γ(𝒳, W.1)) (t : Γ(ℒ.obj, W.1)) :
            (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
              (e.hom.hom.app (j ⁻¹ᵁ W.1) (j.pullbackSections ℒ.obj W.1 (r • t))) =
            j.app W.1 r • (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
              (e.hom.hom.app (j ⁻¹ᵁ W.1) (j.pullbackSections ℒ.obj W.1 t)) := by
          let x : Γ(((InvertibleSheaf.pullback j).obj ℒ).obj, j ⁻¹ᵁ W.1) :=
            j.pullbackSections ℒ.obj W.1 t
          have h1 : e.hom.hom.app (j ⁻¹ᵁ W.1) (j.pullbackSections ℒ.obj W.1 (r • t)) =
              e.hom.hom.app (j ⁻¹ᵁ W.1) (j.app W.1 r • x) :=
            congrArg (e.hom.hom.app (j ⁻¹ᵁ W.1))
              (map_smulₛₗ (j.pullbackSections ℒ.obj W.1) r t)
          rw [h1, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
        have h1 := congrArg (fun t ↦
            (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
              (e.hom.hom.app (j ⁻¹ᵁ W.1) (j.pullbackSections ℒ.obj W.1 t))) hc
        rw [hmap_smul, hres b hb, hres a ha] at h1
        exact h1
      rw [hnat_a, hnat_b, hg a, hg b, map_mul, map_mul, map_pow, map_pow, hϖ_a, hϖ_b,
        mul_left_comm, hsec_eq]
    have hgu : u * 𝒳.presheaf.map (homOfLE hWk).op (g k) =
        𝒳.presheaf.map (homOfLE hWi).op (g i) := hpull_eq i k hWi hWk u hu
    have hgv : v * 𝒳.presheaf.map (homOfLE hWi).op (g i) =
        𝒳.presheaf.map (homOfLE hWk).op (g k) := hpull_eq k i hWk hWi v hv
    dsimp only [I]
    simp only [Ideal.map_span, Set.image_pair, map_pow, modelUniformizer_res]
    apply le_antisymm
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      rw [← hgu]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      rw [← hgv]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  obtain ⟨ℐ, hℐ⟩ := idealSheaf_glue_of_finite_affineCover hinf 𝒰 I hcompat
  have hℐ_fg : ∀ W : 𝒳.affineOpens, (ℐ.ideal W).FG :=
    idealSheaf_fg_of_affineCover ℐ 𝒰 hcov fun i ↦ by
      rw [hℐ i]; exact ⟨{g i, modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N}, by simp [I]⟩
  have hϖ_top_le : Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N}) ≤ ℐ := by
    refine Scheme.IdealSheafData.le_of_iSup_eq_top 𝒰 hcov fun i ↦ ?_
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      map_pow, map_modelUniformizerTop, hℐ i]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hℐ_gen : ℐ.comap j = ⊤ := by
    rw [eq_top_iff]
    refine le_trans ?_ (Scheme.IdealSheafData.comap_mono j hϖ_top_le)
    dsimp only
    rw [Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span, Set.image_singleton, map_pow]
    have hunit : IsUnit (j.appTop (modelUniformizerTop 𝒳 ϖ)) := by
      have h1 : j.appTop (modelUniformizerTop 𝒳 ϖ) =
          (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (ϖ : K)) := by
        have h := app_modelUniformizer h𝒳 ϖ ⊤
        rw [modelUniformizer_top] at h
        exact h.trans (by
          change (X.presheaf.map (𝟙 (op (⊤ : X.Opens)))) _ = _
          rw [X.presheaf.map_id]; rfl)
      rw [h1]
      exact ((IsUnit.mk0 (ϖ : K) hϖ0).map (Scheme.ΓSpecIso (.of K)).inv.hom).map
        (X ↘ Spec (.of K)).appTop.hom
    rw [Ideal.span_singleton_eq_top.mpr (hunit.pow N)]
    exact le_of_eq (by ext U : 2; simp [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top])
  let _ : ℐ.blowup.Over (Spec (.of (NormedField.valuationSubring K))) :=
    ⟨ℐ.blowupToBase ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))⟩
  obtain ⟨j_bl, hj_bl_π, h𝒳_bl⟩ := isProperFlatModelOver_blowup h𝒳 ℐ hℐ_fg hℐ_gen
  let ℰ : ℐ.blowup.IdealSheafData := ℐ.comap ℐ.blowupToBase
  have hℰ : ℰ.IsEffectiveCartier := ℐ.isEffectiveCartier_comap_blowupToBase
  have hℰ_gen : ℰ.comap j_bl = ⊤ := by
    dsimp only [ℰ]; rw [← Scheme.IdealSheafData.comap_comp, hj_bl_π, hℐ_gen]
  have hℰ_gen_ec : (ℰ.comap j_bl).IsEffectiveCartier := by
    rw [hℰ_gen]; exact Scheme.IdealSheafData.isEffectiveCartier_top X
  have : IsIso (ℰ.pullbackSheafHom j_bl) := ℰ.isIso_pullbackSheafHom j_bl hℰ hℰ_gen_ec
  have : IsIso (ℰ.comap j_bl).sheafι := by
    rw [hℰ_gen]; infer_instance
  have hcomp_iso : IsIso ((Scheme.Modules.pullback j_bl).map ℰ.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso j_bl).hom) := by
    rw [← ℰ.pullbackSheafHom_sheafι j_bl]
    infer_instance
  let eObj : hℰ.toInvertibleSheaf.obj ≅ ℰ.sheaf := eqToIso hℰ.toInvertibleSheaf_obj
  let e_bl : (InvertibleSheaf.pullback j_bl).obj hℰ.toInvertibleSheaf ≅
      InvertibleSheaf.trivial X :=
    invIsoMkSupport ((Scheme.Modules.pullback j_bl).mapIso eObj ≪≫
      asIso ((Scheme.Modules.pullback j_bl).map ℰ.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso j_bl).hom) ≪≫
      (InvertibleSheaf.trivialObjIsoUnit X).symm)
  obtain ⟨m_bl, hm_bl⟩ :=
    exists_continuousMetric_isInducedByModel h𝒳_bl hℰ.toInvertibleSheaf e_bl
  let ψ_bl : C(X.BerkovichAnalytification K, ℝ) :=
    (ContinuousMetric.trivialMetric K X).relPotential m_bl
  have hm_bl_eq : (ContinuousMetric.trivialMetric K X).twist ψ_bl = m_bl :=
    ContinuousMetric.twist_relPotential _ m_bl
  -- Evaluate `ψ_bl` via `exists_modelFunction_of_idealSheaf`-style formula, or directly here:
  have hℰ_to_bl : ∀ (W : ℐ.blowup.Opens) (t : Γ(ℰ.sheaf, W)),
      (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j_bl ⁻¹ᵁ W)
        (e_bl.hom.hom.app (j_bl ⁻¹ᵁ W)
          (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj W (eObj.inv.app W t))) =
        j_bl.app W (ℰ.sheafι.app W t) := by
    intro W t
    change ((InvertibleSheaf.trivialObjIsoUnit X).inv ≫
      (InvertibleSheaf.trivialObjIsoUnit X).hom).app (j_bl ⁻¹ᵁ W)
      (((Scheme.Modules.pullback j_bl).map ℰ.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso j_bl).hom).app (j_bl ⁻¹ᵁ W)
        (((Scheme.Modules.pullback j_bl).map eObj.hom).app (j_bl ⁻¹ᵁ W)
          (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj W (eObj.inv.app W t)))) = _
    rw [Iso.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply,
      Scheme.Hom.pullbackSections_naturality]
    have hcancel : eObj.hom.app W (eObj.inv.app W t) = t := by
      change (eObj.inv ≫ eObj.hom).app W t = t
      rw [Iso.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
    rw [hcancel, Scheme.Hom.pullbackSections_apply, ← ℰ.pullbackSheafHom_sheafι j_bl]
    have hcomp : (ℰ.pullbackSheafHom j_bl ≫ (ℰ.comap j_bl).sheafι).app (j_bl ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction j_bl).unit.app ℰ.sheaf).app W t) =
        (ℰ.comap j_bl).sheafι.app (j_bl ⁻¹ᵁ W)
          ((ℰ.pullbackSheafHom j_bl).app (j_bl ⁻¹ᵁ W)
            (((Scheme.Modules.pullbackPushforwardAdjunction j_bl).unit.app ℰ.sheaf).app W t)) :=
      rfl
    rw [hcomp, ℰ.pullbackSheafHom_app_unit_app j_bl W t,
      Scheme.IdealSheafData.sheafι_app_sectionMk]
  -- Global section `s_ϖ_bl` of `hℰ.toInvertibleSheaf` from `ϖ^N`:
  let b_top : Γ(ℐ.blowup, ⊤) := ℐ.blowupToBase.appTop (modelUniformizerTop 𝒳 ϖ ^ N)
  have hb_top_mem : b_top ∈ ℰ.sections ⊤ := by
    refine ofIdealTop_le_mem_sections ?_
    calc Scheme.IdealSheafData.ofIdealTop (Ideal.span {b_top})
        = (Scheme.IdealSheafData.ofIdealTop
            (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})).comap ℐ.blowupToBase := by
          dsimp only [b_top]
          rw [Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
      _ ≤ ℐ.comap ℐ.blowupToBase := Scheme.IdealSheafData.comap_mono _ hϖ_top_le
  let t_ϖ_bl : Γ(ℰ.sheaf, ⊤) := ℰ.sectionMk b_top hb_top_mem
  let s_ϖ_bl : Γ(hℰ.toInvertibleSheaf.obj, ⊤) := eObj.inv.app ⊤ t_ϖ_bl
  -- Check that `closure {red_{bl}(q)} ⊆ nonvanishingLocus s_ϖ_bl` whenever `ψ q < 0`:
  have hnv_bl : ∀ q : X.BerkovichAnalytification K, ψ q < 0 →
      ∀ z : ℐ.blowup, z ∈ closure ({reductionCenter h𝒳_bl q} : Set ℐ.blowup) →
        z ∈ hℰ.toInvertibleSheaf.obj.nonvanishingLocus s_ϖ_bl := by
    intro q hq_neg z hz_clos
    have : SheafOfModules.isInvertible ℐ.blowup ℰ.sheaf := hℰ.isInvertible_sheaf
    change z ∈ hℰ.toInvertibleSheaf.obj.nonvanishingLocus (eObj.symm.hom.app ⊤ t_ϖ_bl)
    rw [Scheme.Modules.nonvanishingLocus_hom_app eObj.symm t_ϖ_bl]
    by_contra hz_not_nv
    have hi_ex : ∃ i : ι, ℐ.blowupToBase z ∈ (𝒰 i).1 := by
      have hmem := hcov.ge (Set.mem_univ (ℐ.blowupToBase z))
      exact Opens.mem_iSup.mp hmem
    obtain ⟨i, hzi⟩ := hi_ex
    obtain ⟨U_tr, e_tr, hzU_tr⟩ := Scheme.Modules.exists_mem_trivialization ℰ.sheaf z
    let V_i : ℐ.blowup.Opens := ℐ.blowupToBase ⁻¹ᵁ (𝒰 i).1
    have hzV_i : z ∈ V_i := hzi
    obtain ⟨W, hW_aff, hzW, hW_sub⟩ :=
      exists_isAffineOpen_mem_and_subset (show z ∈ U_tr ⊓ V_i from ⟨hzU_tr, hzV_i⟩)
    have hW_Utr : W ≤ U_tr := hW_sub.trans inf_le_left
    have hW_Vi : W ≤ V_i := hW_sub.trans inf_le_right
    let e_W : Γ(ℰ.sheaf, W) := ℰ.sheaf.presheaf.map (homOfLE hW_Utr).op
      (Scheme.Modules.trivializationGenerator ℰ.sheaf e_tr)
    have he_W_nv : W ≤ ℰ.sheaf.nonvanishingLocus e_W := by
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact le_inf le_rfl hW_Utr
    let g_i_Vi : Γ(ℐ.blowup, V_i) := ℐ.blowupToBase.app (𝒰 i).1 (g i)
    have hg_i_mem : g_i_Vi ∈ ℰ.sections V_i := by
      refine ideal_comap_le_mem_sections ℐ.blowupToBase ℐ (𝒰 i).1 (g i) ?_
      rw [Scheme.IdealSheafData.sections_eq_ideal (I := ℐ) (U := 𝒰 i), hℐ i]
      exact Ideal.subset_span (Set.mem_insert _ _)
    let t_g : Γ(ℰ.sheaf, V_i) := ℰ.sectionMk g_i_Vi hg_i_mem
    let t_ϖ_W : Γ(ℰ.sheaf, W) :=
      ℰ.sheaf.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t_ϖ_bl
    let t_g_W : Γ(ℰ.sheaf, W) := ℰ.sheaf.presheaf.map (homOfLE hW_Vi).op t_g
    obtain ⟨r₁, hr₁⟩ :=
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he_W_nv t_ϖ_W
    obtain ⟨r₂, hr₂⟩ :=
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he_W_nv t_g_W
    have he_W_mem : ℰ.sheafι.app W e_W ∈ ℰ.ideal ⟨W, hW_aff⟩ := by
      rw [← Scheme.IdealSheafData.sections_eq_ideal (I := ℰ) (U := ⟨W, hW_aff⟩)]
      exact ℰ.sheafι_app_mem W e_W
    rw [Scheme.IdealSheafData.ideal_comap_of_le ℐ ℐ.blowupToBase (𝒰 i) ⟨W, hW_aff⟩ hW_Vi,
      hℐ i, Ideal.map_span, Set.image_pair] at he_W_mem
    have hπg : (ℰ.sheafι.app W t_g_W : Γ(ℐ.blowup, W)) =
        ℐ.blowupToBase.appLE (𝒰 i).1 W hW_Vi (g i) := by
      have hnat := PresheafOfModules.naturality_apply ℰ.sheafι.val (homOfLE hW_Vi).op t_g
      change (ℰ.sheafι.app W t_g_W : Γ(ℐ.blowup, W)) =
        ℐ.blowup.presheaf.map (homOfLE hW_Vi).op (ℰ.sheafι.app V_i t_g) at hnat
      rw [hnat, Scheme.IdealSheafData.sheafι_app_sectionMk]
      rfl
    have hπϖ : (ℰ.sheafι.app W t_ϖ_W : Γ(ℐ.blowup, W)) =
        ℐ.blowupToBase.appLE (𝒰 i).1 W hW_Vi (modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N) := by
      have hnat := PresheafOfModules.naturality_apply ℰ.sheafι.val
        (homOfLE (le_top : W ≤ ⊤)).op t_ϖ_bl
      change (ℰ.sheafι.app W t_ϖ_W : Γ(ℐ.blowup, W)) =
        ℐ.blowup.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
          (ℰ.sheafι.app ⊤ t_ϖ_bl) at hnat
      rw [hnat, Scheme.IdealSheafData.sheafι_app_sectionMk]
      dsimp only [b_top]
      have hres : modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N =
          𝒳.presheaf.map (homOfLE (le_top : (𝒰 i).1 ≤ ⊤)).op
            (modelUniformizerTop 𝒳 ϖ ^ N) := by
        rw [map_pow, ← modelUniformizer_top (𝒳 := 𝒳) ϖ, modelUniformizer_res]
      rw [hres, Scheme.Hom.appLE, ConcreteCategory.comp_apply]
      have hnat2 := ConcreteCategory.congr_hom
        (ℐ.blowupToBase.naturality (homOfLE (le_top : (𝒰 i).1 ≤ ⊤)).op)
        (modelUniformizerTop 𝒳 ϖ ^ N)
      rw [← ConcreteCategory.comp_apply (𝒳.presheaf.map _) (ℐ.blowupToBase.app _), hnat2]
      simp only [ConcreteCategory.comp_apply, ← Functor.map_comp_apply]
      rfl
    have he_W_mem' : (ℰ.sheafι.app W e_W : Γ(ℐ.blowup, W)) ∈ Ideal.span
        {ℐ.blowupToBase.appLE (𝒰 i).1 W hW_Vi (g i),
          ℐ.blowupToBase.appLE (𝒰 i).1 W hW_Vi
            (modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N)} := he_W_mem
    obtain ⟨c₁, c₂, heq_span⟩ :=
      (Ideal.mem_span_pair (α := Γ(ℐ.blowup, W))).mp he_W_mem'
    have hsmul_eq : (1 : Γ(ℐ.blowup, W)) • e_W = (c₁ * r₂ + c₂ * r₁) • e_W := by
      have hrhs_mod : (c₁ * r₂ + c₂ * r₁) • e_W = c₁ • t_g_W + c₂ • t_ϖ_W := by
        dsimp only at hr₁ hr₂
        rw [add_smul, mul_smul, mul_smul, hr₂, hr₁]
      rw [one_smul, hrhs_mod]
      apply ℰ.sheafι_app_injective W
      have h0 : (ℰ.sheafι.app W e_W : Γ(ℐ.blowup, W)) =
          (ℰ.sheafι.app W (c₁ • t_g_W + c₂ • t_ϖ_W) : Γ(ℐ.blowup, W)) := by
        rw [sheafι_app_smul_add_smul]
        dsimp only [id]
        rw [hπg, hπϖ]
        exact heq_span.symm
      exact h0
    have hlin : (1 : Γ(ℐ.blowup, W)) = c₁ * r₂ + c₂ * r₁ :=
      Scheme.Modules.injective_smul_of_le_nonvanishingLocus he_W_nv hsmul_eq
    have hr₁_nu : ¬ IsUnit (ℐ.blowup.presheaf.germ W z hzW r₁) := by
      intro hu
      have hz_b : z ∈ ℐ.blowup.basicOpen r₁ := (ℐ.blowup.mem_basicOpen r₁ z hzW).mpr hu
      have hz_nvW : z ∈ ℰ.sheaf.nonvanishingLocus t_ϖ_W := by
        rw [← hr₁, Scheme.Modules.nonvanishingLocus_smul]
        exact ⟨hz_b, he_W_nv hzW⟩
      rw [Scheme.Modules.nonvanishingLocus_map] at hz_nvW
      exact hz_not_nv hz_nvW.2
    have hr₂_u : IsUnit (ℐ.blowup.presheaf.germ W z hzW r₂) := by
      have hm₁ : ℐ.blowup.presheaf.germ W z hzW r₁ ∈
          IsLocalRing.maximalIdeal (ℐ.blowup.presheaf.stalk z) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hr₁_nu
      have hm_prod : ℐ.blowup.presheaf.germ W z hzW (c₂ * r₁) ∈
          IsLocalRing.maximalIdeal (ℐ.blowup.presheaf.stalk z) := by
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ hm₁
      have hu_prod : IsUnit (ℐ.blowup.presheaf.germ W z hzW (c₁ * r₂)) := by
        by_contra hnu
        have hm12 := (IsLocalRing.mem_maximalIdeal _).mpr hnu
        have hsum := Ideal.add_mem _ hm12 hm_prod
        rw [← map_add, ← hlin, map_one] at hsum
        exact (IsLocalRing.mem_maximalIdeal _).mp hsum isUnit_one
      rw [map_mul] at hu_prod
      exact isUnit_of_mul_isUnit_right hu_prod
    have hz_b₂ : z ∈ ℐ.blowup.basicOpen r₂ :=
      (ℐ.blowup.mem_basicOpen r₂ z hzW).mpr hr₂_u
    have hred_b₂ : reductionCenter h𝒳_bl q ∈ ℐ.blowup.basicOpen r₂ :=
      (specializes_iff_mem_closure.mpr hz_clos).mem_open (ℐ.blowup.basicOpen r₂).isOpen hz_b₂
    have hredW : reductionCenter h𝒳_bl q ∈ W :=
      (specializes_iff_mem_closure.mpr hz_clos).mem_open W.isOpen hzW
    let D : ℐ.blowup.Opens := ℐ.blowup.basicOpen r₂
    have hDW : D ≤ W := ℐ.blowup.basicOpen_le r₂
    have hu₂ : IsUnit (ℐ.blowup.presheaf.map (homOfLE hDW).op r₂) :=
      ℐ.blowup.toRingedSpace.isUnit_res_basicOpen r₂
    let c : Γ(ℐ.blowup, D) :=
      ℐ.blowup.presheaf.map (homOfLE hDW).op r₁ * (↑hu₂.unit⁻¹ : Γ(ℐ.blowup, D))
    have hc_eq : c * ℐ.blowup.presheaf.map (homOfLE hDW).op r₂ =
        ℐ.blowup.presheaf.map (homOfLE hDW).op r₁ := by
      dsimp only [c]
      rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
    let lhsD : Γ(ℐ.blowup, D) :=
      ℰ.sheafι.app D (ℰ.sheaf.presheaf.map (homOfLE hDW).op t_ϖ_W)
    let rhsD : Γ(ℐ.blowup, D) :=
      ℰ.sheafι.app D (ℰ.sheaf.presheaf.map (homOfLE hDW).op t_g_W)
    have hsec_D : lhsD = c * rhsD := by
      have hL : ℰ.sheaf.presheaf.map (homOfLE hDW).op t_ϖ_W =
          ℐ.blowup.presheaf.map (homOfLE hDW).op r₁ •
            ℰ.sheaf.presheaf.map (homOfLE hDW).op e_W := by
        rw [← hr₁, ℰ.sheaf.map_smul]
      have hR : ℰ.sheaf.presheaf.map (homOfLE hDW).op t_g_W =
          ℐ.blowup.presheaf.map (homOfLE hDW).op r₂ •
            ℰ.sheaf.presheaf.map (homOfLE hDW).op e_W := by
        rw [← hr₂, ℰ.sheaf.map_smul]
      have hmod : ℰ.sheaf.presheaf.map (homOfLE hDW).op t_ϖ_W =
          c • ℰ.sheaf.presheaf.map (homOfLE hDW).op t_g_W := by
        rw [hL, hR, smul_smul, hc_eq]
      dsimp only [lhsD, rhsD]
      rw [hmod, sheafι_app_smul]
      rfl
    have hD_le_Vi : D ≤ V_i := hDW.trans hW_Vi
    have hD_le_top : D ≤ ⊤ := le_top
    have h1_eq : lhsD =
        ℐ.blowupToBase.appLE ⊤ D hD_le_top (modelUniformizerTop 𝒳 ϖ ^ N) := by
      dsimp only [lhsD]
      have hnat := PresheafOfModules.naturality_apply ℰ.sheafι.val (homOfLE hDW).op t_ϖ_W
      change (ℰ.sheafι.app D (ℰ.sheaf.presheaf.map (homOfLE hDW).op t_ϖ_W) :
            Γ(ℐ.blowup, D)) =
          ℐ.blowup.presheaf.map (homOfLE hDW).op (ℰ.sheafι.app W t_ϖ_W) at hnat
      rw [hnat, hπϖ]
      have hres : modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N =
          𝒳.presheaf.map (homOfLE (le_top : (𝒰 i).1 ≤ ⊤)).op
            (modelUniformizerTop 𝒳 ϖ ^ N) := by
        rw [map_pow, ← modelUniformizer_top (𝒳 := 𝒳) ϖ, modelUniformizer_res]
      rw [hres, Scheme.Hom.appLE, ConcreteCategory.comp_apply]
      have hnat2 := ConcreteCategory.congr_hom
        (ℐ.blowupToBase.naturality (homOfLE (le_top : (𝒰 i).1 ≤ ⊤)).op)
        (modelUniformizerTop 𝒳 ϖ ^ N)
      rw [← ConcreteCategory.comp_apply (𝒳.presheaf.map _) (ℐ.blowupToBase.app _), hnat2]
      simp only [ConcreteCategory.comp_apply, ← Functor.map_comp_apply]
      rfl
    have h2_eq : rhsD = ℐ.blowupToBase.appLE (𝒰 i).1 D hD_le_Vi (g i) := by
      dsimp only [rhsD]
      have hnat := PresheafOfModules.naturality_apply ℰ.sheafι.val (homOfLE hDW).op t_g_W
      change (ℰ.sheafι.app D (ℰ.sheaf.presheaf.map (homOfLE hDW).op t_g_W) :
            Γ(ℐ.blowup, D)) =
          ℐ.blowup.presheaf.map (homOfLE hDW).op (ℰ.sheafι.app W t_g_W) at hnat
      rw [hnat, hπg]
      simp only [Scheme.Hom.appLE, ConcreteCategory.comp_apply, ← Functor.map_comp_apply]
      rfl
    rw [h1_eq, h2_eq] at hsec_D
    have hj_sec := congrArg (j_bl.app D) hsec_D
    rw [map_mul] at hj_sec
    have hle_j : j_bl ⁻¹ᵁ D ≤ j ⁻¹ᵁ (𝒰 i).1 := by
      rw [← hj_bl_π, Scheme.Hom.comp_preimage]
      exact Set.preimage_mono hD_le_Vi
    have hpull_g : j_bl.app D (ℐ.blowupToBase.appLE (𝒰 i).1 D hD_le_Vi (g i)) =
        X.presheaf.map (homOfLE hle_j).op (j.app (𝒰 i).1 (g i)) := by
      have h1 : ℐ.blowupToBase.appLE (𝒰 i).1 D hD_le_Vi ≫ j_bl.app D =
          (j_bl ≫ ℐ.blowupToBase).appLE (𝒰 i).1 (j_bl ⁻¹ᵁ D)
            (by rw [Scheme.Hom.comp_preimage]; exact Set.preimage_mono hD_le_Vi) := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      have h2 : (j_bl ≫ ℐ.blowupToBase).appLE (𝒰 i).1 (j_bl ⁻¹ᵁ D)
            (by rw [Scheme.Hom.comp_preimage]; exact Set.preimage_mono hD_le_Vi) =
          j.appLE (𝒰 i).1 (j_bl ⁻¹ᵁ D) hle_j := by
        subst hj_bl_π; rfl
      exact ConcreteCategory.congr_hom (h1.trans h2) (g i)
    have hpull_ϖ : j_bl.app D (ℐ.blowupToBase.appLE ⊤ D hD_le_top
          (modelUniformizerTop 𝒳 ϖ ^ N)) =
        j_bl.app D (modelUniformizer ℐ.blowup ϖ D ^ N) := by
      have hcomm : ℐ.blowupToBase.appLE ⊤ D hD_le_top (modelUniformizerTop 𝒳 ϖ) =
          modelUniformizer ℐ.blowup ϖ D := by
        have h0 : ℐ.blowupToBase.appTop (modelUniformizerTop 𝒳 ϖ) =
            modelUniformizerTop ℐ.blowup ϖ := by
          change ℐ.blowupToBase.appTop
              ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).appTop
                ((Scheme.ΓSpecIso (.of _)).inv ϖ)) =
            (ℐ.blowup ↘ Spec (.of (NormedField.valuationSubring K))).appTop
              ((Scheme.ΓSpecIso (.of _)).inv ϖ)
          rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
          rfl
        change ℐ.blowup.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op
          (ℐ.blowupToBase.appTop (modelUniformizerTop 𝒳 ϖ)) = _
        rw [h0, map_modelUniformizerTop]
      rw [map_pow, hcomm]
    rw [hpull_ϖ, hpull_g] at hj_sec
    have hqD : q.point ∈ j_bl ⁻¹ᵁ D := mem_of_reductionCenter_mem h𝒳_bl hred_b₂
    have hqUi : reductionCenter h𝒳 q ∈ (𝒰 i).1 := by
      have hred_eq := reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳) (h𝒳' := h𝒳_bl)
        ℐ.blowupToBase rfl hj_bl_π q
      rw [← hred_eq]
      exact hD_le_Vi hred_b₂
    have hq_jUi : q.point ∈ j ⁻¹ᵁ (𝒰 i).1 := mem_of_reductionCenter_mem h𝒳 hqUi
    have hnorm_eq := congrArg (fun f ↦ X.evalNorm K (j_bl ⁻¹ᵁ D) f q) hj_sec
    rw [X.evalNorm_mul, map_pow, evalNorm_pow _ _ _ hqD,
      evalNorm_modelUniformizer h𝒳_bl ϖ D hqD,
      X.evalNorm_res hle_j _ hqD] at hnorm_eq
    have hc_le : X.evalNorm K (j_bl ⁻¹ᵁ D) (j_bl.app D c) q ≤ 1 :=
      evalNorm_pullback_le_one_of_mem_reductionCenter h𝒳_bl q c hred_b₂
    have hg_norm : X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 (g i)) q =
        ‖(ϖ : K)‖ ^ N * Real.exp (ψ q) := by
      have hf_norm : X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (f i) q = Real.exp (ψ q) := by
        have h1 := (isInducedByModel_iff h𝒳 ℒ e _).mp hm q (𝒰 i).1 (s i) (hs_nv i hqUi)
        rw [ContinuousMetric.twist_norm] at h1
        change Real.exp (-ψ q) * X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (f i) q = 1 at h1
        rw [Real.exp_neg] at h1
        simpa only [inv_inv] using eq_inv_of_mul_eq_one_right h1
      rw [hg i, X.evalNorm_mul, evalNorm_pow _ _ _ hq_jUi,
        evalNorm_modelUniformizer h𝒳 ϖ (𝒰 i).1 hq_jUi, hf_norm]
    rw [hg_norm] at hnorm_eq
    have hϖ_pos : 0 < ‖(ϖ : K)‖ := norm_pos_iff.mpr hϖ0
    have hpow_pos : 0 < ‖(ϖ : K)‖ ^ N := pow_pos hϖ_pos N
    have hle_mul : ‖(ϖ : K)‖ ^ N ≤ 1 * (‖(ϖ : K)‖ ^ N * Real.exp (ψ q)) := by
      conv_lhs => rw [hnorm_eq]
      exact mul_le_mul_of_nonneg_right hc_le (mul_nonneg hpow_pos.le (Real.exp_pos _).le)
    rw [one_mul, le_mul_iff_one_le_right hpow_pos, Real.one_le_exp_iff] at hle_mul
    linarith
  -- Now twist by `aϖ ^ (-(N : ℤ))` so that `m_bl.twist` corresponds to `ψ ⊔ 0`!
  -- First check `ψ ⊔ 0 = ψ_bl + (-(N : ℤ) : ℤ) * log ‖ϖ‖` as in `ModelLattice`:
  let aϖ : Kˣ := Units.mk0 (ϖ : K) hϖ0
  have hψ_bl_eq : ψ_bl =
      ψ ⊔ 0 + ContinuousMap.const _ ((N : ℝ) * Real.log ‖(aϖ : K)‖) := by
    ext q
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ (reductionCenter h𝒳 q)))
    let S : Finset Γ(𝒳, (𝒰 i).1) := {g i, modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N}
    have hS : S.Nonempty := ⟨g i, Finset.mem_insert_self _ _⟩
    have hSpan : Ideal.span (S : Set Γ(𝒳, (𝒰 i).1)) = ℐ.ideal (𝒰 i) := by
      rw [hℐ i]; simp [S, I]
    -- Re-run the exact local chart norm computation at `q`:
    have hq𝒰 : q.point ∈ j ⁻¹ᵁ (𝒰 i).1 := mem_of_reductionCenter_mem h𝒳 hi
    have hϖ_norm : X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1)
        (j.app (𝒰 i).1 (modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N)) q = ‖(ϖ : K)‖ ^ N := by
      rw [map_pow, evalNorm_pow _ _ _ hq𝒰, evalNorm_modelUniformizer h𝒳 ϖ (𝒰 i).1 hq𝒰]
    have hf_norm : X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (f i) q = Real.exp (ψ q) := by
      have h1 := (isInducedByModel_iff h𝒳 ℒ e _).mp hm q (𝒰 i).1 (s i) (hs_nv i hi)
      rw [ContinuousMetric.twist_norm] at h1
      change Real.exp (-ψ q) * X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (f i) q = 1 at h1
      rw [Real.exp_neg] at h1
      simpa only [inv_inv] using eq_inv_of_mul_eq_one_right h1
    have hg_norm : X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 (g i)) q =
        ‖(ϖ : K)‖ ^ N * Real.exp (ψ q) := by
      rw [hg i, X.evalNorm_mul, evalNorm_pow _ _ _ hq𝒰,
        evalNorm_modelUniformizer h𝒳 ϖ (𝒰 i).1 hq𝒰, hf_norm]
    have hϖ_pos : 0 < ‖(ϖ : K)‖ := norm_pos_iff.mpr hϖ0
    have hpow_pos : 0 < ‖(ϖ : K)‖ ^ N := pow_pos hϖ_pos N
    obtain ⟨a, haS, ha_max⟩ := Finset.exists_max_image S
      (fun u ↦ X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 u) q) hS
    have hsup_eq : S.sup' hS (fun u ↦
          X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 u) q) =
        X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 a) q := by
      apply le_antisymm
      · exact Finset.sup'_le hS _ fun u hu ↦ ha_max u hu
      · exact Finset.le_sup'
          (fun u ↦ X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 u) q) haS
    have ha_pos : 0 < X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 a) q := by
      rcases Finset.mem_insert.mp haS with rfl | ha2
      · rw [hg_norm]; exact mul_pos hpow_pos (Real.exp_pos _)
      · rw [Finset.mem_singleton.mp ha2, hϖ_norm]; exact hpow_pos
    obtain ⟨W, hW_aff, hW_le, hredW, hℰ_W, haW_reg⟩ :=
      exists_reductionLift_blowup_chart h𝒳 ℐ hℐ_gen rfl hj_bl_π h𝒳_bl q (𝒰 i) hi S
        hSpan haS ha_max ha_pos
    let aW : Γ(ℐ.blowup, W) := ℐ.blowupToBase.appLE (𝒰 i).1 W hW_le a
    have : SheafOfModules.isInvertible ℐ.blowup ℰ.sheaf := hℰ.isInvertible_sheaf
    let t : Γ(ℰ.sheaf, W) :=
      ℰ.sectionMk aW (ℰ.mem_sections_of_ideal_eq_span (U := ⟨W, hW_aff⟩) hℰ_W)
    have ht_nv : reductionCenter h𝒳_bl q ∈ ℰ.sheaf.nonvanishingLocus t := by
      have hle : W ≤ ℰ.sheaf.nonvanishingLocus t :=
        (Scheme.Modules.le_nonvanishingLocus_iff t (𝟙 W)).mpr fun W' k ↦
          ℰ.bijective_smul_map_sectionMk (U := ⟨W, hW_aff⟩) haW_reg hℰ_W k.le
      exact hle hredW
    have ht_inv_nv : reductionCenter h𝒳_bl q ∈
        hℰ.toInvertibleSheaf.obj.nonvanishingLocus (eObj.inv.app W t) := by
      change reductionCenter h𝒳_bl q ∈
        hℰ.toInvertibleSheaf.obj.nonvanishingLocus (eObj.symm.hom.app W t)
      rwa [Scheme.Modules.nonvanishingLocus_hom_app eObj.symm t]
    have hnorm1 : m_bl.norm (j_bl ⁻¹ᵁ W)
        (e_bl.hom.hom.app (j_bl ⁻¹ᵁ W)
          (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj W (eObj.inv.app W t))) q = 1 :=
      (isInducedByModel_iff h𝒳_bl hℰ.toInvertibleSheaf e_bl m_bl).mp hm_bl q W
        (eObj.inv.app W t) ht_inv_nv
    rw [← hm_bl_eq, ContinuousMetric.twist_norm] at hnorm1
    change Real.exp (-ψ_bl q) * X.evalNorm K (j_bl ⁻¹ᵁ W)
      ((InvertibleSheaf.trivialObjIsoUnit X).hom.app (j_bl ⁻¹ᵁ W)
        (e_bl.hom.hom.app (j_bl ⁻¹ᵁ W)
          (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj W (eObj.inv.app W t)))) q = 1 at hnorm1
    rw [hℰ_to_bl W t, Scheme.IdealSheafData.sheafι_app_sectionMk] at hnorm1
    have hle_j : j_bl ⁻¹ᵁ W ≤ j ⁻¹ᵁ (𝒰 i).1 := by
      rw [← hj_bl_π, Scheme.Hom.comp_preimage]
      exact Set.preimage_mono hW_le
    have hj'aW : j_bl.app W aW =
        X.presheaf.map (homOfLE hle_j).op (j.app (𝒰 i).1 a) := by
      dsimp only [aW]
      have h1 : ℐ.blowupToBase.appLE (𝒰 i).1 W hW_le ≫ j_bl.app W =
          (j_bl ≫ ℐ.blowupToBase).appLE (𝒰 i).1 (j_bl ⁻¹ᵁ W)
            (by rw [Scheme.Hom.comp_preimage]; exact Set.preimage_mono hW_le) := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      have h2 : (j_bl ≫ ℐ.blowupToBase).appLE (𝒰 i).1 (j_bl ⁻¹ᵁ W)
            (by rw [Scheme.Hom.comp_preimage]; exact Set.preimage_mono hW_le) =
          j.appLE (𝒰 i).1 (j_bl ⁻¹ᵁ W) hle_j := by
        subst hj_bl_π; rfl
      exact ConcreteCategory.congr_hom (h1.trans h2) a
    have hqW : q.point ∈ j_bl ⁻¹ᵁ W := mem_of_reductionCenter_mem h𝒳_bl hredW
    rw [hj'aW, X.evalNorm_res hle_j _ hqW] at hnorm1
    have hexp : Real.exp (ψ_bl q) =
        X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 a) q := by
      rw [Real.exp_neg] at hnorm1
      exact inv_injective (eq_inv_of_mul_eq_one_left hnorm1)
    have hψ_log : ψ_bl q = Real.log (S.sup' hS fun u ↦
        X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 u) q) := by
      rw [hsup_eq, ← hexp, Real.log_exp]
    have hsupS : S.sup' hS (fun u ↦ X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 u) q) =
        max (‖(ϖ : K)‖ ^ N * Real.exp (ψ q)) (‖(ϖ : K)‖ ^ N) := by
      dsimp only [S]
      rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton,
        hg_norm, hϖ_norm]
    have hmax_pos : 0 < max (Real.exp (ψ q)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hfac : max (‖(ϖ : K)‖ ^ N * Real.exp (ψ q)) (‖(ϖ : K)‖ ^ N) =
        ‖(ϖ : K)‖ ^ N * max (Real.exp (ψ q)) 1 := by
      rw [mul_max_of_nonneg _ _ hpow_pos.le, mul_one]
    rw [hsupS, hfac, Real.log_mul hpow_pos.ne' hmax_pos.ne', Real.log_pow] at hψ_log
    have hlog_max : Real.log (max (Real.exp (ψ q)) 1) = max (ψ q) 0 := by
      rcases le_total (ψ q) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_right (Real.exp_le_one_iff.mpr hle), Real.log_one]
      · rw [max_eq_left hge, max_eq_left (Real.one_le_exp hge), Real.log_exp]
    rw [hlog_max] at hψ_log
    simp only [ContinuousMap.add_apply, ContinuousMap.sup_apply, ContinuousMap.zero_apply,
      ContinuousMap.const_apply, aϖ, Units.val_mk0]
    linarith
  -- Twist `e_bl` by `aϖ ^ (-(N : ℤ))` so `m_bl.twist` corresponds to `ψ ⊔ 0`.
  let c₀ : Kˣ := aϖ ^ (-(N : ℤ))
  have hc₀ : ψ_bl + ContinuousMap.const _ (Real.log ‖(c₀ : K)‖) = ψ ⊔ 0 := by
    ext q
    have hnorm : ‖(c₀ : K)‖ = ‖(aϖ : K)‖ ^ (-(N : ℤ)) := by
      dsimp only [c₀]; rw [Units.val_zpow_eq_zpow_val, norm_zpow]
    rw [ContinuousMap.add_apply, ContinuousMap.const_apply, hnorm, Real.log_zpow, hψ_bl_eq]
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, Int.cast_neg, Int.cast_natCast]
    ring
  let e_tw : (InvertibleSheaf.pullback j_bl).obj hℰ.toInvertibleSheaf ≅
      InvertibleSheaf.trivial X :=
    e_bl ≪≫ scalarIso c₀ (InvertibleSheaf.trivial X)
  have hm_tw : IsInducedByModel h𝒳_bl hℰ.toInvertibleSheaf e_tw
      (m_bl.twist (ContinuousMap.const _ (Real.log ‖(c₀ : K)‖))) := by
    intro p 𝒰 s hs
    rw [ContinuousMetric.twist_norm, ContinuousMap.const_apply]
    change Real.exp (-Real.log ‖(c₀ : K)‖) *
      m_bl.norm (j_bl ⁻¹ᵁ 𝒰) ((scalarIso c₀ (InvertibleSheaf.trivial X)).hom.hom.app
        (j_bl ⁻¹ᵁ 𝒰) (e_bl.hom.hom.app (j_bl ⁻¹ᵁ 𝒰)
          (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj 𝒰 s))) p = 1
    rw [scalarIso_norm, hm_bl p 𝒰 s hs, mul_one, Real.exp_neg,
      Real.exp_log (norm_pos_iff.mpr c₀.ne_zero),
      inv_mul_cancel₀ (norm_pos_iff.mpr c₀.ne_zero).ne']
  have hm_tw_eq : m_bl.twist (ContinuousMap.const _ (Real.log ‖(c₀ : K)‖)) =
      (ContinuousMetric.trivialMetric K X).twist (ψ ⊔ 0) := by
    rw [← hm_bl_eq, ContinuousMetric.twist_twist, hc₀]
  -- Dominate `ℐ.blowup` by an integral proper flat model `𝒳₁` via
  -- `exists_common_integral_model`.
  obtain ⟨𝒳₁, hOv₁, hInt₁, j₁, h𝒳₁, πs, hprop, hover, hjcomp⟩ :=
    exists_common_integral_model K (fun _ : Unit ↦ ℐ.blowup) (fun _ ↦ inferInstance)
      (fun _ ↦ j_bl) (fun _ ↦ h𝒳_bl)
  let π := πs ()
  let ℒ₁ : InvertibleSheaf 𝒳₁ := (InvertibleSheaf.pullback π).obj hℰ.toInvertibleSheaf
  let eMod0 : ((InvertibleSheaf.pullback j_bl).obj hℰ.toInvertibleSheaf).obj ≅
      (InvertibleSheaf.trivial X).obj :=
    Iso.mk e_tw.hom.hom e_tw.inv.hom (congrArg (fun f ↦ f.hom) e_tw.hom_inv_id)
      (congrArg (fun f ↦ f.hom) e_tw.inv_hom_id)
  let eMod : ((InvertibleSheaf.pullback j₁).obj ℒ₁).obj ≅ (InvertibleSheaf.trivial X).obj :=
    ((Scheme.Modules.pullbackComp j₁ π).app hℰ.toInvertibleSheaf.obj) ≪≫
    ((Scheme.Modules.pullbackCongr (hjcomp ())).app hℰ.toInvertibleSheaf.obj) ≪≫ eMod0
  let e₁ : (InvertibleSheaf.pullback j₁).obj ℒ₁ ≅ InvertibleSheaf.trivial X :=
    invIsoMkSupport eMod
  have hm₁ : IsInducedByModel h𝒳₁ ℒ₁ e₁
      ((ContinuousMetric.trivialMetric K X).twist (ψ ⊔ 0)) := by
    rw [← hm_tw_eq]
    refine isInducedByModel_of_exists h𝒳₁ ℒ₁ e₁ _ fun p ↦ ?_
    obtain ⟨𝒰, t, hx𝒰⟩ := Scheme.Modules.exists_mem_trivialization
      hℰ.toInvertibleSheaf.obj (reductionCenter h𝒳_bl p)
    let s : Γ(hℰ.toInvertibleSheaf.obj, 𝒰) :=
      Scheme.Modules.trivializationGenerator hℰ.toInvertibleSheaf.obj t
    have hs_nv : 𝒰 ≤ hℰ.toInvertibleSheaf.obj.nonvanishingLocus s := by
      rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    have hp_red : π (reductionCenter h𝒳₁ p) = reductionCenter h𝒳_bl p :=
      reductionCenter_comp_of_modelHom_self h𝒳_bl h𝒳₁ π (hover ()) (hjcomp ()) p
    have hp_mem : reductionCenter h𝒳₁ p ∈ π ⁻¹ᵁ 𝒰 := by
      change π (reductionCenter h𝒳₁ p) ∈ 𝒰
      rw [hp_red]; exact hx𝒰
    let sπ : Γ(ℒ₁.obj, π ⁻¹ᵁ 𝒰) :=
      π.pullbackSections hℰ.toInvertibleSheaf.obj 𝒰 s
    have hsπ_nv : reductionCenter h𝒳₁ p ∈ ℒ₁.obj.nonvanishingLocus sπ := by
      change reductionCenter h𝒳₁ p ∈ ℒ₁.obj.nonvanishingLocus
        (π.pullbackSections hℰ.toInvertibleSheaf.obj 𝒰 s)
      rw [InvertibleSheaf.nonvanishingLocus_pullbackSections]
      exact hs_nv (hp_red ▸ hx𝒰)
    refine ⟨π ⁻¹ᵁ 𝒰, sπ, hsπ_nv, ?_⟩
    let W : X.Opens := j₁ ⁻¹ᵁ (π ⁻¹ᵁ 𝒰)
    have hW_le : W ≤ j_bl ⁻¹ᵁ 𝒰 := by
      intro x hx
      change j_bl x ∈ 𝒰
      have h1 : (j₁ ≫ π) x = j_bl x := congrArg (fun g : X ⟶ ℐ.blowup ↦ g x) (hjcomp ())
      exact h1 ▸ hx
    have hsec : e₁.hom.hom.app W (j₁.pullbackSections ℒ₁.obj (π ⁻¹ᵁ 𝒰) sπ) =
        (InvertibleSheaf.trivial X).obj.presheaf.map (homOfLE hW_le).op
          (e_tw.hom.hom.app (j_bl ⁻¹ᵁ 𝒰)
            (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj 𝒰 s)) := by
      have h1 : j₁.pullbackSections ((Scheme.Modules.pullback π).obj hℰ.toInvertibleSheaf.obj)
            (π ⁻¹ᵁ 𝒰) (π.pullbackSections hℰ.toInvertibleSheaf.obj 𝒰 s) =
          j₁.pullbackSectionsLE ((Scheme.Modules.pullback π).obj hℰ.toInvertibleSheaf.obj)
            (π ⁻¹ᵁ 𝒰) W le_rfl (π.pullbackSectionsLE hℰ.toInvertibleSheaf.obj 𝒰
              (π ⁻¹ᵁ 𝒰) le_rfl s) := by
        rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self]
      change e_tw.hom.hom.app W
        ((((Scheme.Modules.pullbackCongr (hjcomp ())).hom.app hℰ.toInvertibleSheaf.obj).app W)
          ((((Scheme.Modules.pullbackComp j₁ π).hom.app hℰ.toInvertibleSheaf.obj).app W)
            (j₁.pullbackSections ((Scheme.Modules.pullback π).obj hℰ.toInvertibleSheaf.obj)
              (π ⁻¹ᵁ 𝒰) (π.pullbackSections hℰ.toInvertibleSheaf.obj 𝒰 s)))) = _
      rw [h1, Scheme.Hom.pullbackSectionsLE_comp_hom π hℰ.toInvertibleSheaf.obj 𝒰 j₁
          (π ⁻¹ᵁ 𝒰) le_rfl le_rfl s,
        Scheme.Hom.pullbackSectionsLE_congr (j₁ ≫ π) hℰ.toInvertibleSheaf.obj 𝒰 W le_rfl
          (hjcomp ()) s,
        Scheme.Hom.pullbackSectionsLE_apply]
      exact PresheafOfModules.naturality_apply e_tw.hom.hom.val (homOfLE hW_le).op
        (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj 𝒰 s)
    have hpW : p.point ∈ W := mem_of_reductionCenter_mem h𝒳₁ hp_mem
    rw [hsec, ContinuousMetric.norm_res _ hW_le _ p hpW]
    exact hm_tw p 𝒰 s (hs_nv hx𝒰)
  let s_ϖ : Γ(ℒ₁.obj, ⊤) := π.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl
  have hunit_s : (show Γ(X, ⊤) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app ⊤
      (e₁.hom.hom.app ⊤ (j₁.pullbackSections ℒ₁.obj ⊤ s_ϖ))) = 1 := by
    let W : X.Opens := j₁ ⁻¹ᵁ (π ⁻¹ᵁ ⊤)
    have hW_top : W = ⊤ := Opens.ext Set.preimage_univ
    have hW₀_top : j_bl ⁻¹ᵁ ⊤ = ⊤ := Opens.ext Set.preimage_univ
    have hV₁ : (⊤ : X.Opens) ≤ j₁ ⁻¹ᵁ (π ⁻¹ᵁ ⊤) := hW_top.symm.le
    have hV₀ : (⊤ : X.Opens) ≤ j_bl ⁻¹ᵁ ⊤ := hW₀_top.symm.le
    let Mπ := (Scheme.Modules.pullback π).obj hℰ.toInvertibleSheaf.obj
    have hpb_top : e₁.hom.hom.app ⊤ (j₁.pullbackSections ℒ₁.obj ⊤ s_ϖ) =
        (InvertibleSheaf.trivial X).obj.presheaf.map (homOfLE hV₀).op
          (e_tw.hom.hom.app (j_bl ⁻¹ᵁ ⊤)
            (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl)) := by
      have hnat₁ := PresheafOfModules.naturality_apply e₁.hom.hom.val (homOfLE hV₁).op
        (j₁.pullbackSections Mπ (π ⁻¹ᵁ ⊤)
          (π.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl))
      have hsecW := Scheme.Hom.pullbackSectionsLE_comp_hom π hℰ.toInvertibleSheaf.obj ⊤ j₁
        (π ⁻¹ᵁ ⊤) le_rfl le_rfl s_ϖ_bl
      have hcongr := Scheme.Hom.pullbackSectionsLE_congr
        (j₁ ≫ π) hℰ.toInvertibleSheaf.obj ⊤ W le_rfl (hjcomp ()) s_ϖ_bl
      have hle_j : W ≤ j_bl ⁻¹ᵁ ⊤ := le_top.trans hW₀_top.symm.le
      have hnat_tw := PresheafOfModules.naturality_apply e_tw.hom.hom.val (homOfLE hle_j).op
        (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl)
      have hpb_W : e₁.hom.hom.app W
          (j₁.pullbackSections Mπ (π ⁻¹ᵁ ⊤)
            (π.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl)) =
          (InvertibleSheaf.trivial X).obj.presheaf.map (homOfLE hle_j).op
            (e_tw.hom.hom.app (j_bl ⁻¹ᵁ ⊤)
              (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl)) := by
        change e_tw.hom.hom.app W
          ((((Scheme.Modules.pullbackCongr (hjcomp ())).hom.app hℰ.toInvertibleSheaf.obj).app W)
            ((((Scheme.Modules.pullbackComp j₁ π).hom.app hℰ.toInvertibleSheaf.obj).app W)
              (j₁.pullbackSections Mπ (π ⁻¹ᵁ ⊤)
                (π.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl)))) = _
        rw [← Scheme.Hom.pullbackSectionsLE_self j₁ Mπ (π ⁻¹ᵁ ⊤),
          ← Scheme.Hom.pullbackSectionsLE_self π hℰ.toInvertibleSheaf.obj ⊤]
        rw [hsecW, hcongr, Scheme.Hom.pullbackSectionsLE_apply]
        exact hnat_tw
      have hleft : e₁.hom.hom.app ⊤ (j₁.pullbackSections ℒ₁.obj ⊤ s_ϖ) =
          (InvertibleSheaf.trivial X).obj.presheaf.map (homOfLE hV₁).op
            (e₁.hom.hom.app W
              (j₁.pullbackSections Mπ (π ⁻¹ᵁ ⊤)
                (π.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl))) := by
        have hmap_pb : j₁.pullbackSections ℒ₁.obj ⊤ s_ϖ =
            (((InvertibleSheaf.pullback j₁).obj ℒ₁).obj).presheaf.map (homOfLE hV₁).op
              (j₁.pullbackSections Mπ (π ⁻¹ᵁ ⊤)
                (π.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl)) :=
          pullbackSections_top_congr j₁ Mπ (Opens.ext (Set.preimage_univ (f := π.base)))
            _ s_ϖ HEq.rfl hV₁
        rw [hmap_pb]
        exact hnat₁
      rw [hleft, hpb_W, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    let sc0 : Γ(X, j_bl ⁻¹ᵁ ⊤) :=
      X.presheaf.map (homOfLE le_top : j_bl ⁻¹ᵁ ⊤ ⟶ ⊤).op
        ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (c₀ : K)))
    have hpb_top' : e₁.hom.hom.app ⊤ (j₁.pullbackSections ℒ₁.obj ⊤ s_ϖ) =
        (InvertibleSheaf.trivial X).obj.presheaf.map (homOfLE hV₀).op
          (sc0 • e_bl.hom.hom.app (j_bl ⁻¹ᵁ ⊤)
            (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl)) :=
      hpb_top
    have hj_btop : j_bl.app ⊤ b_top =
        X.presheaf.map (homOfLE le_top : j_bl ⁻¹ᵁ ⊤ ⟶ ⊤).op
          ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv ((ϖ : K) ^ N))) := by
      have h0 : ℐ.blowupToBase.appTop (modelUniformizerTop 𝒳 ϖ) =
          modelUniformizerTop ℐ.blowup ϖ := by
        change ℐ.blowupToBase.appTop
            ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).appTop
              ((Scheme.ΓSpecIso (.of _)).inv ϖ)) =
          (ℐ.blowup ↘ Spec (.of (NormedField.valuationSubring K))).appTop
            ((Scheme.ΓSpecIso (.of _)).inv ϖ)
        rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
        rfl
      have h1 : b_top = modelUniformizer ℐ.blowup ϖ ⊤ ^ N := by
        dsimp only [b_top]
        rw [map_pow, h0, modelUniformizer_top (𝒳 := ℐ.blowup) ϖ]
      rw [h1, map_pow, app_modelUniformizer h𝒳_bl ϖ ⊤, ← map_pow, ← map_pow, ← map_pow]
    have hx_eq : (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j_bl ⁻¹ᵁ ⊤)
        (e_bl.hom.hom.app (j_bl ⁻¹ᵁ ⊤)
          (j_bl.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl)) =
        (show Γ(𝟙_ X.Modules, j_bl ⁻¹ᵁ ⊤) from j_bl.app ⊤ b_top) := by
      rw [hℰ_to_bl ⊤ t_ϖ_bl, Scheme.IdealSheafData.sheafι_app_sectionMk]
    have hab_eq : sc0 * j_bl.app ⊤ b_top = 1 := by
      have hsc0_top : sc0 = X.presheaf.map (homOfLE le_top : j_bl ⁻¹ᵁ ⊤ ⟶ ⊤).op
          ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (c₀ : K))) := rfl
      rw [hsc0_top, hj_btop, ← map_mul, ← map_mul, ← map_mul]
      have hmul1 : (c₀ : K) * (ϖ : K) ^ N = 1 := by
        dsimp only [c₀, aϖ]
        rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_neg, zpow_natCast,
          inv_mul_cancel₀ (pow_ne_zero N hϖ0)]
      rw [hmul1, map_one, map_one, map_one]
    exact trivialObjIsoUnit_hom_res_top_eq_one hV₀ sc0 (j_bl.app ⊤ b_top) _ _
      hpb_top' hx_eq hab_eq
  refine ⟨𝒳₁, hOv₁, hInt₁, j₁, h𝒳₁, ℒ₁, e₁,
    (ContinuousMetric.trivialMetric K X).twist (ψ ⊔ 0), s_ϖ, hm₁, rfl, hunit_s,
    fun q hq_neg z hz ↦ ?_⟩
  have hπz : π z ∈ closure ({reductionCenter h𝒳_bl q} : Set ℐ.blowup) := by
    have h1 := image_closure_subset_closure_image π.continuous (Set.mem_image_of_mem π hz)
    rwa [Set.image_singleton, reductionCenter_comp_of_modelHom_self
      (h𝒳 := h𝒳_bl) (h𝒳' := h𝒳₁) π (hover ()) (hjcomp ()) q] at h1
  have hmem := hnv_bl q hq_neg (π z) hπz
  change z ∈ (((InvertibleSheaf.pullback π).obj hℰ.toInvertibleSheaf).obj).nonvanishingLocus
    (π.pullbackSections hℰ.toInvertibleSheaf.obj ⊤ s_ϖ_bl)
  rw [InvertibleSheaf.nonvanishingLocus_pullbackSections]
  exact hmem

/-- **Blowup Support Realization**: for any `ℤ`-model function `ψ ∈ zModelFunctions K X`,
there exists an integral proper flat model `(𝒳₁, j₁)`, an invertible sheaf `ℒ₁` with
`e₁ : j₁^* ℒ₁ ≅ 𝒪_X` inducing `(trivialMetric K X).twist (ψ ⊔ 0)`, and a global
section `s_ϖ : Γ(ℒ₁.obj, ⊤)` such that
`closure {reductionCenter h𝒳₁ q} ⊆ ℒ₁.obj.nonvanishingLocus s_ϖ` whenever `ψ q < 0`. -/
theorem exists_integral_model_sup_zero_support {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {ψ : C(X.BerkovichAnalytification K, ℝ)} (hψ : ψ ∈ zModelFunctions K X) :
    ∃ (𝒳₁ : Scheme.{u})
      (_ : 𝒳₁.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳₁) (j₁ : X ⟶ 𝒳₁)
      (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
      (ℒ₁ : InvertibleSheaf 𝒳₁)
      (e₁ : (InvertibleSheaf.pullback j₁).obj ℒ₁ ≅ InvertibleSheaf.trivial X)
      (m₁ : ContinuousMetric K (InvertibleSheaf.trivial X))
      (s_ϖ : Γ(ℒ₁.obj, ⊤)),
      IsInducedByModel h𝒳₁ ℒ₁ e₁ m₁ ∧
      m₁ = (ContinuousMetric.trivialMetric K X).twist (ψ ⊔ 0) ∧
      ∀ q : X.BerkovichAnalytification K, ψ q < 0 →
        ∀ z : 𝒳₁, z ∈ closure ({reductionCenter h𝒳₁ q} : Set 𝒳₁) →
          z ∈ ℒ₁.obj.nonvanishingLocus s_ϖ := by
  obtain ⟨𝒳₁, hOv₁, hInt₁, j₁, h𝒳₁, ℒ₁, e₁, m₁, s_ϖ,
      hm₁, hm_eq, _, hnv⟩ :=
    exists_integral_model_sup_zero_support_with_norm hψ
  exact ⟨𝒳₁, hOv₁, hInt₁, j₁, h𝒳₁, ℒ₁, e₁, m₁, s_ϖ, hm₁, hm_eq, hnv⟩

end CurveSupport

end AlgebraicGeometry
