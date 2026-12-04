module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution

/-!
# Low-Degree Exactness of Injective Cochain Complexes and Exact-Functor `extMk`

This module establishes two general homological lemmas in abelian categories:

1. **Low-degree exactness (`exactAt_low_*`)**:
   If `K : CochainComplex C ℕ` has injective terms and is exact in degrees `r < c`, then
   - `K.opcycles r` is injective for all `r ≤ c` (`exactAt_low_injective_opcycles`),
   - every additive functor `F : C ⥤ D` preserves opcycles up to degree `c`
     (`exactAtLowMapOpcyclesIso`) and exactness in degrees `< c` (`exactAt_low_map_exactAt`),
   - every additive finite-limit-preserving functor `F : C ⥤ D` satisfies
     `F(K.homology c) ≅ (F(K)).homology c`, naturally in `F` (`exactAtLowMapHomologyIso`).

2. **Exact-functor compatibility with `CochainComplex.extMk` (`extMk_mapExactFunctor`)**:
   An exact functor `F : C ⥤ D` commutes with `CochainComplex.extMk` on resolutions.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits

universe w w' v v' u u'

namespace AlgebraicGeometry.SerreDualityProof

section LowDegreeExact

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

private lemma injective_X₃_of_splitting {S : ShortComplex C} (s : S.Splitting)
    [Injective S.X₂] : Injective S.X₃ where
  factors g f _ := ⟨Injective.factorThru (g ≫ s.s) f ≫ S.g, by
    rw [Injective.comp_factorThru_assoc, Category.assoc, s.s_g, Category.comp_id]⟩

private lemma opcyclesShortComplex_zero (K : CochainComplex C ℕ) (r : ℕ) :
    K.fromOpcycles r (r + 1) ≫ K.pOpcycles (r + 1) = 0 := by
  rw [← cancel_epi (K.pOpcycles r), K.p_fromOpcycles_assoc, K.d_pOpcycles, comp_zero]

/-- The short complex `K.opcycles r ⟶ K.X (r + 1) ⟶ K.opcycles (r + 1)`. -/
private abbrev opcyclesShortComplex (K : CochainComplex C ℕ) (r : ℕ) : ShortComplex C :=
  ShortComplex.mk (K.fromOpcycles r (r + 1)) (K.pOpcycles (r + 1))
    (opcyclesShortComplex_zero K r)

private lemma mono_fromOpcycles_of_exactAt (K : CochainComplex C ℕ) (r : ℕ)
    (hK : K.ExactAt r) : Mono (K.fromOpcycles r (r + 1)) := by
  have hzero : IsZero (K.homology r) := hK.isZero_homology
  have hker := K.homologyIsKernel r (r + 1) (by simp)
  refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg ↦ ?_
  have hfac := KernelFork.IsLimit.lift' hker g hg
  rw [← hfac.2, hzero.eq_of_tgt hfac.1 0, zero_comp]

private lemma opcyclesShortComplex_shortExact (K : CochainComplex C ℕ) (r : ℕ)
    (hK : K.ExactAt r) : (opcyclesShortComplex K r).ShortExact := by
  have hmono : Mono (K.fromOpcycles r (r + 1)) := mono_fromOpcycles_of_exactAt K r hK
  have hcok : IsColimit (CokernelCofork.ofπ (K.pOpcycles (r + 1))
      (opcyclesShortComplex_zero K r)) := by
    have hcok0 := K.opcyclesIsCokernel r (r + 1) (by simp)
    refine CokernelCofork.IsColimit.ofπ _ _ (fun s hs ↦
      (CokernelCofork.IsColimit.desc' hcok0 s (by rw [← K.p_fromOpcycles, Category.assoc, hs,
        comp_zero])).1)
      (fun s hs ↦ (CokernelCofork.IsColimit.desc' hcok0 s _).2)
      (fun s hs m hm ↦ ?_)
    rw [← cancel_epi (K.pOpcycles (r + 1)), hm]
    exact ((CokernelCofork.IsColimit.desc' hcok0 s _).2).symm
  exact
    { exact := ShortComplex.exact_of_g_is_cokernel _ hcok
      mono_f := hmono
      epi_g := inferInstance }

/-- If a cochain complex of injectives `K` is exact in degrees `< c`, then `K.opcycles r` is
injective for every `r ≤ c`. -/
theorem exactAt_low_injective_opcycles (K : CochainComplex C ℕ)
    (hI : ∀ n, Injective (K.X n)) {c : ℕ} (hK : ∀ r < c, K.ExactAt r) :
    ∀ r ≤ c, Injective (K.opcycles r) := by
  intro r
  induction r with
  | zero =>
    intro _
    have _ : Injective (K.X 0) := hI 0
    exact Injective.of_iso K.opcycles₀Iso inferInstance
  | succ r ih =>
    intro hr
    have _ : Injective (K.opcycles r) := ih (Nat.le_of_succ_le hr)
    have _ : Injective (K.X (r + 1)) := hI (r + 1)
    have hse : (opcyclesShortComplex K r).ShortExact :=
      opcyclesShortComplex_shortExact K r (hK r hr)
    exact injective_X₃_of_splitting hse.splittingOfInjective

/-- Splitting of `0 ⟶ K.opcycles r ⟶ K.X (r + 1) ⟶ K.opcycles (r + 1) ⟶ 0` for `r < c`. -/
private def exactAt_low_splitting (K : CochainComplex C ℕ)
    (hI : ∀ n, Injective (K.X n)) {c : ℕ} (hK : ∀ r < c, K.ExactAt r)
    {r : ℕ} (hr : r < c) : (opcyclesShortComplex K r).Splitting :=
  have _ : Injective (K.opcycles r) := exactAt_low_injective_opcycles K hI hK r (Nat.le_of_lt hr)
  (opcyclesShortComplex_shortExact K r (hK r hr)).splittingOfInjective

private def exactAtLowMapOpcyclesIso_data (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n))
    {c : ℕ} (hK : ∀ r < c, K.ExactAt r) :
    ∀ (r : ℕ) (_ : r ≤ c),
      { e : F.obj (K.opcycles r) ≅ ((F.mapHomologicalComplex _).obj K).opcycles r //
        F.map (K.pOpcycles r) ≫ e.hom = ((F.mapHomologicalComplex _).obj K).pOpcycles r }
  | 0, _ => by
    let FK : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K
    refine ⟨F.mapIso K.opcycles₀Iso.symm ≪≫ FK.opcycles₀Iso, ?_⟩
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc, ← F.map_comp]
    have h1 : K.pOpcycles 0 ≫ K.opcycles₀Iso.inv = 𝟙 (K.X 0) := by
      rw [Iso.comp_inv_eq, Category.id_comp]
      rfl
    rw [h1, F.map_id, Category.id_comp]
    rfl
  | r + 1, hr => by
    let FK : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K
    have ⟨er, her⟩ := exactAtLowMapOpcyclesIso_data F K hI hK r (Nat.le_of_succ_le hr)
    have hEpiP : Epi (F.map (K.pOpcycles r)) := by
      have h : F.map (K.pOpcycles r) = FK.pOpcycles r ≫ er.inv := by
        rw [← her, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h]
      exact epi_comp _ _
    have hsF : ((opcyclesShortComplex K r).map F).Splitting :=
      (exactAt_low_splitting K hI hK hr).map F
    have hcokF : IsColimit (CokernelCofork.ofπ (F.map (K.pOpcycles (r + 1)))
        (by
          change F.map (K.d r (r + 1)) ≫ F.map (K.pOpcycles (r + 1)) = 0
          rw [← F.map_comp, K.d_pOpcycles, F.map_zero] :
          FK.d r (r + 1) ≫ F.map (K.pOpcycles (r + 1)) = 0)) := by
      have hcokS := hsF.shortExact.gIsCokernel
      refine CokernelCofork.IsColimit.ofπ _ _ (fun s hs ↦
        (CokernelCofork.IsColimit.desc' hcokS s (by
          rw [← cancel_epi (F.map (K.pOpcycles r)), comp_zero, ← Category.assoc]
          change (F.map (K.pOpcycles r) ≫ F.map (K.fromOpcycles r (r + 1))) ≫ s = 0
          rw [← F.map_comp, K.p_fromOpcycles]
          exact hs)).1)
        (fun s hs ↦ (CokernelCofork.IsColimit.desc' hcokS s _).2)
        (fun s hs m hm ↦ ?_)
      have _ : Epi (F.map (K.pOpcycles (r + 1))) := hsF.epi_g
      rw [← cancel_epi (F.map (K.pOpcycles (r + 1))), hm]
      exact ((CokernelCofork.IsColimit.desc' hcokS s _).2).symm
    have hcokFK := FK.opcyclesIsCokernel r (r + 1) (by simp)
    refine ⟨IsColimit.coconePointUniqueUpToIso hcokF hcokFK, ?_⟩
    exact IsColimit.comp_coconePointUniqueUpToIso_hom hcokF hcokFK WalkingParallelPair.one

/-- Any additive functor preserves low-degree opcycles of an injective complex exact below `c`. -/
def exactAtLowMapOpcyclesIso (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n))
    {c : ℕ} (hK : ∀ r < c, K.ExactAt r) (r : ℕ) (hr : r ≤ c) :
    F.obj (K.opcycles r) ≅ ((F.mapHomologicalComplex _).obj K).opcycles r :=
  (exactAtLowMapOpcyclesIso_data F K hI hK r hr).1

@[simp]
lemma exactAtLowMapOpcyclesIso_pOpcycles (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n))
    {c : ℕ} (hK : ∀ r < c, K.ExactAt r) (r : ℕ) (hr : r ≤ c) :
    F.map (K.pOpcycles r) ≫ (exactAtLowMapOpcyclesIso F K hI hK r hr).hom =
      ((F.mapHomologicalComplex _).obj K).pOpcycles r :=
  (exactAtLowMapOpcyclesIso_data F K hI hK r hr).2

lemma exactAtLowMapOpcyclesIso_fromOpcycles (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n))
    {c : ℕ} (hK : ∀ r < c, K.ExactAt r) (r : ℕ) (hr : r ≤ c) :
    (exactAtLowMapOpcyclesIso F K hI hK r hr).hom ≫
        ((F.mapHomologicalComplex _).obj K).fromOpcycles r (r + 1) =
      F.map (K.fromOpcycles r (r + 1)) := by
  let FK := (F.mapHomologicalComplex _).obj K
  have hEpiP : Epi (F.map (K.pOpcycles r)) := by
    have h : F.map (K.pOpcycles r) =
        FK.pOpcycles r ≫ (exactAtLowMapOpcyclesIso F K hI hK r hr).inv := by
      rw [← exactAtLowMapOpcyclesIso_pOpcycles F K hI hK r hr, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [h]
    exact epi_comp _ _
  rw [← cancel_epi (F.map (K.pOpcycles r)), ← Category.assoc,
    exactAtLowMapOpcyclesIso_pOpcycles, HomologicalComplex.p_fromOpcycles,
    ← F.map_comp, HomologicalComplex.p_fromOpcycles]
  rfl

/-- Any additive functor preserves exactness below `c` of a cochain complex of injectives. -/
theorem exactAt_low_map_exactAt (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n))
    {c : ℕ} (hK : ∀ r < c, K.ExactAt r) (r : ℕ) (hr : r < c) :
    ((F.mapHomologicalComplex _).obj K).ExactAt r := by
  let FK := (F.mapHomologicalComplex _).obj K
  have hsF : ((opcyclesShortComplex K r).map F).Splitting :=
    (exactAt_low_splitting K hI hK hr).map F
  have hmonoF : Mono (F.map (K.fromOpcycles r (r + 1))) := hsF.mono_f
  have hmonoFK : Mono (FK.fromOpcycles r (r + 1)) := by
    have heq : FK.fromOpcycles r (r + 1) =
        (exactAtLowMapOpcyclesIso F K hI hK r (Nat.le_of_lt hr)).inv ≫
          F.map (K.fromOpcycles r (r + 1)) := by
      rw [← exactAtLowMapOpcyclesIso_fromOpcycles F K hI hK r (Nat.le_of_lt hr),
        Iso.inv_hom_id_assoc]
    rw [heq]
    exact mono_comp _ _
  have hzero : IsZero (FK.homology r) := by
    rw [IsZero.iff_id_eq_zero]
    rw [← cancel_mono (FK.homologyι r), Category.id_comp, Limits.zero_comp]
    rw [← cancel_mono (FK.fromOpcycles r (r + 1)),
      HomologicalComplex.homologyι_comp_fromOpcycles, Limits.zero_comp]
  exact (HomologicalComplex.exactAt_iff_isZero_homology FK r).mpr hzero

private def exactAtLowMapHomologyIso_data (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n))
    {c : ℕ} (hK : ∀ r < c, K.ExactAt r) :
    { e : F.obj (K.homology c) ≅ ((F.mapHomologicalComplex _).obj K).homology c //
      e.hom ≫ ((F.mapHomologicalComplex _).obj K).homologyι c =
        F.map (K.homologyι c) ≫ (exactAtLowMapOpcyclesIso F K hI hK c le_rfl).hom } := by
  let FK := (F.mapHomologicalComplex _).obj K
  let ec := exactAtLowMapOpcyclesIso F K hI hK c le_rfl
  have hkerC := K.homologyIsKernel c (c + 1) (by simp)
  have hkerF' : IsLimit (KernelFork.ofι (F.map (K.homologyι c))
      (by rw [← F.map_comp, K.homologyι_comp_fromOpcycles, F.map_zero] :
        F.map (K.homologyι c) ≫ F.map (K.fromOpcycles c (c + 1)) = 0)) :=
    KernelFork.mapIsLimit _ hkerC F
  have hkerF : IsLimit (KernelFork.ofι (F.map (K.homologyι c) ≫ ec.hom)
      (by rw [Category.assoc, exactAtLowMapOpcyclesIso_fromOpcycles, ← F.map_comp,
        K.homologyι_comp_fromOpcycles, F.map_zero] :
        (F.map (K.homologyι c) ≫ ec.hom) ≫ FK.fromOpcycles c (c + 1) = 0)) := by
    refine KernelFork.IsLimit.ofι _ _ (fun s hs ↦
      (KernelFork.IsLimit.lift' hkerF' (s ≫ ec.inv) (by
        rw [Category.assoc, ← exactAtLowMapOpcyclesIso_fromOpcycles F K hI hK c le_rfl,
          Iso.inv_hom_id_assoc, hs])).1)
      (fun s hs ↦ by
        have h := (KernelFork.IsLimit.lift' hkerF' (s ≫ ec.inv) (by
          rw [Category.assoc, ← exactAtLowMapOpcyclesIso_fromOpcycles F K hI hK c le_rfl,
            Iso.inv_hom_id_assoc, hs])).2
        change _ ≫ F.map (K.homologyι c) = s ≫ ec.inv at h
        rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun s hs m hm ↦ ?_)
    have _ : Mono (F.map (K.homologyι c)) := Functor.map_mono F (K.homologyι c)
    have h := (KernelFork.IsLimit.lift' hkerF' (s ≫ ec.inv) (by
      rw [Category.assoc, ← exactAtLowMapOpcyclesIso_fromOpcycles F K hI hK c le_rfl,
        Iso.inv_hom_id_assoc, hs])).2
    change _ ≫ F.map (K.homologyι c) = s ≫ ec.inv at h
    rw [← cancel_mono (F.map (K.homologyι c)), h, ← cancel_mono ec.hom, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, hm]
  have hkerFK := FK.homologyIsKernel c (c + 1) (by simp)
  exact ⟨IsLimit.conePointUniqueUpToIso hkerF hkerFK,
    IsLimit.conePointUniqueUpToIso_hom_comp hkerF hkerFK WalkingParallelPair.zero⟩

/-- Any additive finite-limit-preserving functor computes `F(K.homology c) ≅ (F(K)).homology c`
for an injective cochain complex `K` exact below `c`. -/
def exactAtLowMapHomologyIso (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n))
    {c : ℕ} (hK : ∀ r < c, K.ExactAt r) :
    F.obj (K.homology c) ≅ ((F.mapHomologicalComplex _).obj K).homology c :=
  (exactAtLowMapHomologyIso_data F K hI hK).1

@[simp, reassoc]
lemma exactAtLowMapHomologyIso_homologyι (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n))
    {c : ℕ} (hK : ∀ r < c, K.ExactAt r) :
    (exactAtLowMapHomologyIso F K hI hK).hom ≫
        ((F.mapHomologicalComplex _).obj K).homologyι c =
      F.map (K.homologyι c) ≫ (exactAtLowMapOpcyclesIso F K hI hK c le_rfl).hom :=
  (exactAtLowMapHomologyIso_data F K hI hK).2

/-- Naturality of `exactAtLowMapHomologyIso` in a natural transformation `τ : F ⟶ F'`. -/
lemma exactAtLowMapHomologyIso_naturality {F F' : C ⥤ D} [F.Additive] [F'.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits F'] (τ : F ⟶ F')
    (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n))
    {c : ℕ} (hK : ∀ r < c, K.ExactAt r) :
    τ.app (K.homology c) ≫ (exactAtLowMapHomologyIso F' K hI hK).hom =
      (exactAtLowMapHomologyIso F K hI hK).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app K) c := by
  let φ := (NatTrans.mapHomologicalComplex τ _).app K
  have hop : τ.app (K.opcycles c) ≫ (exactAtLowMapOpcyclesIso F' K hI hK c le_rfl).hom =
      (exactAtLowMapOpcyclesIso F K hI hK c le_rfl).hom ≫
        HomologicalComplex.opcyclesMap φ c := by
    have hEpiP : Epi (F.map (K.pOpcycles c)) := by
      have h : F.map (K.pOpcycles c) =
          ((F.mapHomologicalComplex _).obj K).pOpcycles c ≫
            (exactAtLowMapOpcyclesIso F K hI hK c le_rfl).inv := by
        rw [← exactAtLowMapOpcyclesIso_pOpcycles F K hI hK c le_rfl, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [h]
      exact epi_comp _ _
    rw [← cancel_epi (F.map (K.pOpcycles c)), ← Category.assoc, τ.naturality, Category.assoc,
      exactAtLowMapOpcyclesIso_pOpcycles, ← Category.assoc,
      exactAtLowMapOpcyclesIso_pOpcycles, HomologicalComplex.p_opcyclesMap]
    rfl
  rw [← cancel_mono (((F'.mapHomologicalComplex _).obj K).homologyι c), Category.assoc,
    Category.assoc, exactAtLowMapHomologyIso_homologyι, ← Category.assoc, ← τ.naturality,
    Category.assoc, hop, ← Category.assoc, ← exactAtLowMapHomologyIso_homologyι,
    Category.assoc, HomologicalComplex.homologyι_naturality]

private def mapExactCyclesIso_data (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex C ℕ) (n : ℕ) :
    let FK : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K
    { e : F.obj (K.cycles n) ≅ FK.cycles n //
      e.hom ≫ FK.iCycles n = F.map (K.iCycles n) } := by
  let FK : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K
  have hkerC := K.cyclesIsKernel n (n + 1) (by simp)
  have hkerF : IsLimit (KernelFork.ofι (F.map (K.iCycles n))
      (by
        change F.map (K.iCycles n) ≫ F.map (K.d n (n + 1)) = 0
        rw [← F.map_comp, K.iCycles_d, F.map_zero] :
        F.map (K.iCycles n) ≫ FK.d n (n + 1) = 0)) :=
    KernelFork.mapIsLimit _ hkerC F
  have hkerFK := FK.cyclesIsKernel n (n + 1) (by simp)
  exact ⟨IsLimit.conePointUniqueUpToIso hkerF hkerFK,
    IsLimit.conePointUniqueUpToIso_hom_comp hkerF hkerFK WalkingParallelPair.zero⟩

/-- An additive finite-limit-preserving functor preserves cycles of a cochain complex. -/
def mapExactCyclesIso (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex C ℕ) (n : ℕ) :
    F.obj (K.cycles n) ≅ ((F.mapHomologicalComplex _).obj K).cycles n :=
  (mapExactCyclesIso_data F K n).1

@[simp, reassoc]
lemma mapExactCyclesIso_hom_iCycles (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex C ℕ) (n : ℕ) :
    (mapExactCyclesIso F K n).hom ≫ ((F.mapHomologicalComplex _).obj K).iCycles n =
      F.map (K.iCycles n) :=
  (mapExactCyclesIso_data F K n).2

/-- An exact functor preserves `HomologicalComplex.ExactAt`. -/
lemma map_exactAt (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (K : CochainComplex C ℕ) {n : ℕ} (h : K.ExactAt n) :
    ((F.mapHomologicalComplex _).obj K).ExactAt n := by
  let FK : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K
  have hmap : ((K.sc n).map F).Exact := h.map F
  let e : (K.sc n).map F ≅ FK.sc n :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change 𝟙 _ ≫ F.map (K.d ((ComplexShape.up ℕ).prev n) n) =
          F.map (K.d ((ComplexShape.up ℕ).prev n) n) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
      (by
        change 𝟙 _ ≫ F.map (K.d n ((ComplexShape.up ℕ).next n)) =
          F.map (K.d n ((ComplexShape.up ℕ).next n)) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  exact (ShortComplex.exact_iff_of_iso e).mp hmap

/-- Exact functors preserve `CochainComplex.resolutionExtClass`. -/
lemma resolutionExtClass_mapExactFunctor [HasExt.{w} C] [HasExt.{w'} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {F₀ : C} (K : CochainComplex C ℕ) (ι : F₀ ⟶ K.X 0) [Mono ι] (hι : ι ≫ K.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact) (hK : ∀ j, K.ExactAt (j + 1)) (n : ℕ) :
    let FK : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K
    let Fι : F.obj F₀ ⟶ FK.X 0 := F.map ι
    have _ : Mono Fι := Functor.map_mono F ι
    have hFι : Fι ≫ FK.d 0 1 = 0 := by
      change F.map ι ≫ F.map (K.d 0 1) = 0
      rw [← F.map_comp, hι, F.map_zero]
    have hFι' : (ShortComplex.mk Fι (FK.d 0 1) hFι).Exact := hι'.map F
    have hFK : ∀ j, FK.ExactAt (j + 1) := fun j ↦ map_exactAt F K (hK j)
    (K.resolutionExtClass ι hι hι' hK n).mapExactFunctor F =
      (Ext.mk₀ (mapExactCyclesIso F K (n + 1)).hom).comp
        (FK.resolutionExtClass Fι hFι hFι' hFK n) (zero_add (n + 1)) := by
  dsimp only
  let FK : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K
  let Fι : F.obj F₀ ⟶ FK.X 0 := F.map ι
  have _ : Mono Fι := Functor.map_mono F ι
  have hFι : Fι ≫ FK.d 0 1 = 0 := by
    change F.map ι ≫ F.map (K.d 0 1) = 0
    rw [← F.map_comp, hι, F.map_zero]
  have hFι' : (ShortComplex.mk Fι (FK.d 0 1) hFι).Exact := hι'.map F
  have hFK : ∀ j, FK.ExactAt (j + 1) := fun j ↦ map_exactAt F K (hK j)
  change (K.resolutionExtClass ι hι hι' hK n).mapExactFunctor F =
    (Ext.mk₀ (mapExactCyclesIso F K (n + 1)).hom).comp
      (FK.resolutionExtClass Fι hFι hFι' hFK n) (zero_add (n + 1))
  induction n with
  | zero =>
    rw [CochainComplex.resolutionExtClass_zero, CochainComplex.resolutionExtClass_zero,
      Ext.mapExactFunctor_extClass]
    have hnat := ((K.shortExact_resolution_zero ι hι hι' hK).map_of_exact F).extClass_naturality
      (FK.shortExact_resolution_zero Fι hFι hFι' hFK)
      { τ₁ := 𝟙 (F.obj F₀)
        τ₂ := 𝟙 (F.obj (K.X 0))
        τ₃ := (mapExactCyclesIso F K 1).hom
        comm₁₂ := by simp [Fι]
        comm₂₃ := by
          dsimp only [ShortComplex.map, ShortComplex.mk]
          rw [Category.id_comp, ← cancel_mono (FK.iCycles 1), Category.assoc,
            mapExactCyclesIso_hom_iCycles, ← F.map_comp, HomologicalComplex.toCycles_i,
            HomologicalComplex.toCycles_i]
          rfl }
    simpa [Ext.comp_mk₀_id] using hnat
  | succ n ih =>
    rw [CochainComplex.resolutionExtClass_succ, CochainComplex.resolutionExtClass_succ,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, ih,
      ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add (n + 1)) (by omega)]
    have hnat := ((K.shortExact_resolution_succ hK n).map_of_exact F).extClass_naturality
      (FK.shortExact_resolution_succ hFK n)
      { τ₁ := (mapExactCyclesIso F K (n + 1)).hom
        τ₂ := 𝟙 (F.obj (K.X (n + 1)))
        τ₃ := (mapExactCyclesIso F K (n + 2)).hom
        comm₁₂ := by
          dsimp only [ShortComplex.map, ShortComplex.mk]
          rw [Category.comp_id]
          exact mapExactCyclesIso_hom_iCycles F K (n + 1)
        comm₂₃ := by
          dsimp only [ShortComplex.map, ShortComplex.mk]
          rw [Category.id_comp, ← cancel_mono (FK.iCycles (n + 2)), Category.assoc,
            mapExactCyclesIso_hom_iCycles, ← F.map_comp, HomologicalComplex.toCycles_i,
            HomologicalComplex.toCycles_i]
          rfl }
    rw [hnat, Ext.comp_assoc _ _ _ (zero_add 1) (by omega : 1 + (n + 1) = n + 2)
      (by omega : 0 + 1 + (n + 1) = n + 2)]

/-- Exact functors commute with `CochainComplex.extMk`. -/
theorem extMk_mapExactFunctor [HasExt.{w} C] [HasExt.{w'} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {F₀ P : C} (K : CochainComplex C ℕ) (ι : F₀ ⟶ K.X 0) [Mono ι]
    (hι : ι ≫ K.d 0 1 = 0) (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact)
    (hK : ∀ j, K.ExactAt (j + 1)) {n : ℕ} (f : P ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    let FK : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K
    let Fι : F.obj F₀ ⟶ FK.X 0 := F.map ι
    have _ : Mono Fι := Functor.map_mono F ι
    have hFι : Fι ≫ FK.d 0 1 = 0 := by
      change F.map ι ≫ F.map (K.d 0 1) = 0
      rw [← F.map_comp, hι, F.map_zero]
    have hFι' : (ShortComplex.mk Fι (FK.d 0 1) hFι).Exact := hι'.map F
    have hFK : ∀ j, FK.ExactAt (j + 1) := fun j ↦ map_exactAt F K (hK j)
    (K.extMk ι hι hι' hK f hf).mapExactFunctor F =
      FK.extMk Fι hFι hFι' hFK (F.map f)
        (by change F.map f ≫ F.map (K.d n (n + 1)) = 0; rw [← F.map_comp, hf, F.map_zero]) := by
  dsimp only
  let FK : CochainComplex D ℕ := (F.mapHomologicalComplex _).obj K
  let Fι : F.obj F₀ ⟶ FK.X 0 := F.map ι
  have _ : Mono Fι := Functor.map_mono F ι
  have hFι : Fι ≫ FK.d 0 1 = 0 := by
    change F.map ι ≫ F.map (K.d 0 1) = 0
    rw [← F.map_comp, hι, F.map_zero]
  have hFι' : (ShortComplex.mk Fι (FK.d 0 1) hFι).Exact := hι'.map F
  have hFK : ∀ j, FK.ExactAt (j + 1) := fun j ↦ map_exactAt F K (hK j)
  change (K.extMk ι hι hι' hK f hf).mapExactFunctor F =
    FK.extMk Fι hFι hFι' hFK (F.map f) _
  cases n with
  | zero =>
    rw [CochainComplex.extMk_of_deg_zero, CochainComplex.extMk_of_deg_zero,
      Ext.mapExactFunctor_mk₀]
    congr 1
    rw [← cancel_mono Fι, hFι'.lift_f, ← F.map_comp, hι'.lift_f]
  | succ n =>
    rw [CochainComplex.extMk_of_deg_succ, CochainComplex.extMk_of_deg_succ,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      resolutionExtClass_mapExactFunctor F K ι hι hι' hK n,
      ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add (n + 1)) (zero_add (n + 1)),
      Ext.mk₀_comp_mk₀]
    congr 2
    rw [← cancel_mono (FK.iCycles (n + 1)), Category.assoc, mapExactCyclesIso_hom_iCycles,
      ← F.map_comp, HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]

end LowDegreeExact

end AlgebraicGeometry.SerreDualityProof

end
