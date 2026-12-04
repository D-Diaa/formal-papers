module

public import PaperLib.Geometry.Diffeology.DifferentialSpace

import PaperLib.Analysis.Calculus.BomanSmoothness

/-!
# Frölicher Spaces, Equivalence with Reflexive Spaces, and Wire Diffeology Invariance

This module completes the equivalence between Frölicher spaces and reflexive diffeological and
Sikorski differential spaces using Boman's theorem (`ContDiff.contDiff_iff_comp_contDiff_curve`),
and establishes the topological, differential, and non-reflexivity properties of the wire diffeology
on Euclidean spaces using the curve-determined `D`-topology characterization
(`ContDiff.isOpen_dTopology_iff_forall_onePlot`):

1. **Frölicher structures from reflexive differential spaces**:
   `FrolicherSpace.ofDifferentialSpace` equips any reflexive differential space with a canonical
   Frölicher space structure whose smooth curves are maps `c : ℝ → X` with `f ∘ c` smooth for all
   structure functions `f`, giving the curve-only characterization
   `isReflexiveDifferentialSpace_iff_forall_curve`, the Frölicher plot characterization
   `isPlot_frolicherToDiffeologicalSpace_iff`, and the Frölicher reflection
   `FrolicherSpace.ofDiffeologicalSpace` of any diffeological space.
2. **Categorical equivalences and reflective/coreflective adjunctions**:
   `dfrnReflToFrol : DfrnRefl ⥤ Frol` provides the explicit quasi-inverse to `frolToDfrnRefl`,
   yielding full categorical equivalences `frolEquivDfrnRefl : Frol ≌ DfrnRefl` and
   `frolEquivDflgRefl : Frol ≌ DflgRefl`, together with the reflective adjunction
   `dflgFrolAdjunction : dflgToFrol ⊣ frolToDflg` and the coreflective adjunction
   `frolDfrnAdjunction : frolToDfrn ⊣ dfrnToFrol`.
3. **Wire diffeology invariance and non-reflexivity**:
   the `1`-plots of `wireDiffeology n` coincide with the smooth curves `𝔼¹ → 𝔼ⁿ`
   (`isPlot_wireDiffeology_one_iff`), so `wireDiffeology n` induces the standard Euclidean topology
   as both its `D`-topology (`dTopology_wireDiffeology_eq`) and its `I`-topology
   (`dflgITopology_wireDiffeology_eq`), and has the exact same associated Sikorski differential
   space (`toDifferentialSpace_wireDiffeology_eq`) and Frölicher reflection
   (`ofDiffeologicalSpace_wireDiffeology_eq`) as `𝔼ⁿ`. Consequently, `wireDiffeology n` fails to
   be reflexive for every `2 ≤ n` (`not_isReflexiveDiffeology_wireDiffeology`), sharply contrasting
   with `n ≤ 1` (`isReflexiveDiffeology_wireDiffeology_of_le_one`).

## Main declarations

* `Diffeology.FrolicherSpace.ofDifferentialSpace`,
  `Diffeology.isFrolFunc_ofDifferentialSpace_iff`,
  `Diffeology.isFrolCurve_ofDifferentialSpace_iff`,
  `Diffeology.toDifferentialSpace_ofDifferentialSpace`,
  `Diffeology.ofDifferentialSpace_toDifferentialSpace`,
  `Diffeology.isReflexiveDifferentialSpace_iff_forall_curve`,
  `Diffeology.FrolicherSpace.toDiffeologicalSpace`,
  `Diffeology.isPlot_frolicherToDiffeologicalSpace_iff`,
  `Diffeology.FrolicherSpace.ofDiffeologicalSpace`.
* `Diffeology.dfrnReflToFrol`, `Diffeology.frolEquivDfrnRefl`,
  `Diffeology.frolEquivDflgRefl`, `Diffeology.frolToDfrnRefl_isEquivalence`,
  `Diffeology.frolToDflg`, `Diffeology.dflgToFrol`, `Diffeology.dflgFrolAdjunction`,
  `Diffeology.frolToDfrn`, `Diffeology.dfrnToFrol`, `Diffeology.frolDfrnAdjunction`.
* `Diffeology.isPlot_wireDiffeology_one_iff`, `Diffeology.dTopology_wireDiffeology_eq`,
  `Diffeology.dSmooth_wireDiffeology_real_iff`, `Diffeology.toDifferentialSpace_wireDiffeology_eq`,
  `Diffeology.dflgITopology_wireDiffeology_eq`,
  `Diffeology.toDiffeologicalSpace_toDifferentialSpace_wireDiffeology_eq`,
  `Diffeology.not_isReflexiveDiffeology_wireDiffeology`,
  `Diffeology.isReflexiveDiffeology_wireDiffeology_of_le_one`,
  `Diffeology.not_isReflexiveDiffeology_wireDiffeology_two`,
  `Diffeology.ofDiffeologicalSpace_wireDiffeology_eq`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function Set TauCeti.Diffeology
open scoped ContDiff Topology Manifold

namespace Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

universe u

/-! ### 1. Frölicher spaces from reflexive differential spaces via Boman's theorem -/

section FrolicherFromDifferentialSpace

/-- The canonical Frölicher space structure on a reflexive Sikorski differential space `X`: its
smooth functions are the structure functions of `X`, and its smooth curves are the maps `c : ℝ → X`
whose composites with all structure functions are `C^∞`. Completeness of the structure functions
under testing against smooth curves follows from Boman's theorem. -/
@[instance_reducible]
def FrolicherSpace.ofDifferentialSpace (X : Type*) [F : DifferentialSpace X]
    [IsReflexiveDifferentialSpace X] : FrolicherSpace X where
  curves := { c : ℝ → X | ∀ f : X → ℝ, IsDFunc f → ContDiff ℝ ∞ (f ∘ c) }
  funcs := F.funcs
  mem_curves_iff := Iff.rfl
  mem_funcs_iff {g} := by
    refine ⟨fun hg c hc ↦ hc g hg, fun hg ↦ ?_⟩
    refine isReflexiveDifferentialSpace_iff_forall_isDFunc.mp inferInstance g fun n p hp ↦ ?_
    rw [ContDiff.contDiff_iff_comp_contDiff_curve]
    intro γ hγ
    have hpc : ∀ f : X → ℝ, IsDFunc f → ContDiff ℝ ∞ (f ∘ (p ∘ γ)) := fun f hf ↦
      (hp f hf).comp hγ
    simpa only [Function.comp_assoc] using hg (p ∘ γ) hpc

/-- The smooth functions of `FrolicherSpace.ofDifferentialSpace X` are precisely the structure
functions of `X`. -/
@[simp] theorem isFrolFunc_ofDifferentialSpace_iff {X : Type*} [DifferentialSpace X]
    [IsReflexiveDifferentialSpace X] {f : X → ℝ} :
    @IsFrolFunc X (FrolicherSpace.ofDifferentialSpace X) f ↔ IsDFunc f := Iff.rfl

/-- The smooth curves of `FrolicherSpace.ofDifferentialSpace X` are precisely the maps `c : ℝ → X`
whose composites with all structure functions are `C^∞`. -/
@[simp] theorem isFrolCurve_ofDifferentialSpace_iff {X : Type*} [DifferentialSpace X]
    [IsReflexiveDifferentialSpace X] {c : ℝ → X} :
    @IsFrolCurve X (FrolicherSpace.ofDifferentialSpace X) c ↔
      ∀ f : X → ℝ, IsDFunc f → ContDiff ℝ ∞ (f ∘ c) := Iff.rfl

/-- Passing from a reflexive differential space to a Frölicher space and back recovers the original
differential space structure identically. -/
theorem toDifferentialSpace_ofDifferentialSpace (X : Type*) [F : DifferentialSpace X]
    [IsReflexiveDifferentialSpace X] :
    @FrolicherSpace.toDifferentialSpace X (FrolicherSpace.ofDifferentialSpace X) = F :=
  DifferentialSpace.ext rfl

/-- Passing from a Frölicher space to a reflexive differential space and back recovers the original
Frölicher space structure identically. -/
theorem ofDifferentialSpace_toDifferentialSpace (X : Type*) [F : FrolicherSpace X] :
    @FrolicherSpace.ofDifferentialSpace X (FrolicherSpace.toDifferentialSpace X)
      (isReflexiveDifferentialSpace_of_frolicher X) = F :=
  FrolicherSpace.ext_funcs rfl

/-- Curve characterization of reflexivity for a Sikorski differential space: `X` is reflexive if and
only if its structure functions are completely determined by smoothness along curves `ℝ → X`. -/
theorem isReflexiveDifferentialSpace_iff_forall_curve {X : Type*} [DifferentialSpace X] :
    IsReflexiveDifferentialSpace X ↔
      ∀ g : X → ℝ,
        (∀ c : ℝ → X, (∀ f : X → ℝ, IsDFunc f → ContDiff ℝ ∞ (f ∘ c)) → ContDiff ℝ ∞ (g ∘ c)) →
        IsDFunc g := by
  refine ⟨fun h g hg ↦ ?_,
    fun h ↦ isReflexiveDifferentialSpace_iff_forall_isDFunc.mpr fun g hg ↦ ?_⟩
  · exact (@FrolicherSpace.ofDifferentialSpace X _ h).mem_funcs_iff.mpr hg
  · refine h g fun c hc ↦ ?_
    let p : 𝔼¹ → X := c ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hp : ContDiff ℝ ∞ (g ∘ p) := hg 1 p fun f hf ↦
      (hc f hf).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    let s : ℝ → 𝔼¹ := fun t ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    exact (funext fun t ↦ by simp [p, s] : (g ∘ p) ∘ s = g ∘ c) ▸
      hp.comp (contDiff_id.smul contDiff_const)

/-- The canonical reflexive diffeological space structure on a Frölicher space `X`, given by
applying `Π` to its underlying Sikorski differential space. -/
@[instance_reducible]
def FrolicherSpace.toDiffeologicalSpace (X : Type*) [FrolicherSpace X] : DiffeologicalSpace X :=
  @Diffeology.toDiffeologicalSpace X (FrolicherSpace.toDifferentialSpace X)

/-- Plot characterization of the diffeology of a Frölicher space `X`: a parametrization `p : 𝔼ⁿ → X`
is a plot if and only if `p ∘ γ` is a smooth Frölicher curve for every `C^∞` curve `γ : ℝ → 𝔼ⁿ`. -/
theorem isPlot_frolicherToDiffeologicalSpace_iff {X : Type*} [F : FrolicherSpace X] {n : ℕ}
    {p : 𝔼ⁿ → X} :
    @IsPlot X (FrolicherSpace.toDiffeologicalSpace X) n p ↔
      ∀ γ : ℝ → 𝔼ⁿ, ContDiff ℝ ∞ γ → IsFrolCurve (p ∘ γ) := by
  change (∀ f : X → ℝ, IsFrolFunc f → ContDiff ℝ ∞ (f ∘ p)) ↔ _
  refine ⟨fun hp γ hγ ↦ F.mem_curves_iff.mpr fun f hf ↦ (hp f hf).comp hγ, fun hp f hf ↦ ?_⟩
  rw [ContDiff.contDiff_iff_comp_contDiff_curve]
  intro γ hγ
  simpa only [Function.comp_assoc] using F.mem_curves_iff.mp (hp γ hγ) f hf

/-- The canonical Frölicher space reflection of any diffeological space `X`, obtained by applying
`FrolicherSpace.ofDifferentialSpace` to the reflexive differential space `Φ(X)`. -/
@[instance_reducible]
def FrolicherSpace.ofDiffeologicalSpace (X : Type*) [DiffeologicalSpace X] : FrolicherSpace X :=
  @FrolicherSpace.ofDifferentialSpace X (Diffeology.toDifferentialSpace X)
    (isReflexiveDifferentialSpace_toDifferentialSpace X)

/-- The smooth functions of `FrolicherSpace.ofDiffeologicalSpace X` are precisely the
diffeologically smooth functions `X → ℝ`. -/
@[grind =] theorem isFrolFunc_ofDiffeologicalSpace_iff {X : Type*} [DiffeologicalSpace X]
    {f : X → ℝ} :
    @IsFrolFunc X (FrolicherSpace.ofDiffeologicalSpace X) f ↔ DSmooth f := Iff.rfl

/-- The smooth curves of `FrolicherSpace.ofDiffeologicalSpace X` are precisely the maps `c : ℝ → X`
whose composites with all diffeologically smooth functions `X → ℝ` are `C^∞`. -/
@[grind =] theorem isFrolCurve_ofDiffeologicalSpace_iff {X : Type*} [DiffeologicalSpace X]
    {c : ℝ → X} :
    @IsFrolCurve X (FrolicherSpace.ofDiffeologicalSpace X) c ↔
      ∀ f : X → ℝ, DSmooth f → ContDiff ℝ ∞ (f ∘ c) := Iff.rfl

end FrolicherFromDifferentialSpace

/-! ### 2. Categorical equivalences `Frol ≌ DfrnRefl ≌ DflgRefl` and adjunctions -/

section CategoricalEquivalences

/-- The functor `DfrnRefl.{u} ⥤ Frol.{u}` sending each reflexive Sikorski differential space to its
associated Frölicher space. -/
def dfrnReflToFrol : DfrnRefl.{u} ⥤ Frol.{u} where
  obj X := @Frol.of X.obj (@FrolicherSpace.ofDifferentialSpace X.obj X.obj.str X.property)
  map {X Y} f :=
    @Frol.ofHom X.obj Y.obj (@FrolicherSpace.ofDifferentialSpace X.obj X.obj.str X.property)
      (@FrolicherSpace.ofDifferentialSpace Y.obj Y.obj.str Y.property)
      (@FrolSmoothMap.mk X.obj Y.obj
        (@FrolicherSpace.ofDifferentialSpace X.obj X.obj.str X.property)
        (@FrolicherSpace.ofDifferentialSpace Y.obj Y.obj.str Y.property)
        f.hom.hom.toFun f.hom.hom.diffSmooth_toFun)
  map_id _ := Frol.ext fun _ ↦ rfl
  map_comp _ _ := Frol.ext fun _ ↦ rfl

/-- Categorical equivalence `Frol.{u} ≌ DfrnRefl.{u}` identifying Frölicher spaces with reflexive
Sikorski differential spaces. -/
def frolEquivDfrnRefl : Frol.{u} ≌ DfrnRefl.{u} where
  functor := frolToDfrnRefl.{u}
  inverse := dfrnReflToFrol.{u}
  unitIso := NatIso.ofComponents
    (fun X ↦
      let str' : FrolicherSpace X :=
        @FrolicherSpace.ofDifferentialSpace X (@FrolicherSpace.toDifferentialSpace X X.str)
          (isReflexiveDifferentialSpace_of_frolicher X)
      { hom := @Frol.ofHom X X X.str str' (@FrolSmoothMap.mk X X X.str str' _root_.id fun _ h ↦ h)
        inv := @Frol.ofHom X X str' X.str (@FrolSmoothMap.mk X X str' X.str _root_.id fun _ h ↦ h)
        hom_inv_id := Frol.ext fun _ ↦ rfl
        inv_hom_id := Frol.ext fun _ ↦ rfl })
    (fun _ ↦ Frol.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun Y ↦ ObjectProperty.isoMk _
      (let str' : DifferentialSpace Y.obj :=
        @FrolicherSpace.toDifferentialSpace Y.obj
          (@FrolicherSpace.ofDifferentialSpace Y.obj Y.obj.str Y.property)
      { hom := @Dfrn.ofHom Y.obj Y.obj str' Y.obj.str
          (@DiffSmoothMap.mk Y.obj Y.obj str' Y.obj.str _root_.id fun _ h ↦ h)
        inv := @Dfrn.ofHom Y.obj Y.obj Y.obj.str str'
          (@DiffSmoothMap.mk Y.obj Y.obj Y.obj.str str' _root_.id fun _ h ↦ h)
        hom_inv_id := Dfrn.ext fun _ ↦ rfl
        inv_hom_id := Dfrn.ext fun _ ↦ rfl }))
    (fun _ ↦ ObjectProperty.hom_ext _ (Dfrn.ext fun _ ↦ rfl))
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (Dfrn.ext fun _ ↦ rfl)

/-- The canonical functor `frolToDfrnRefl : Frol.{u} ⥤ DfrnRefl.{u}` is an equivalence of
categories. -/
instance frolToDfrnRefl_isEquivalence : frolToDfrnRefl.{u}.IsEquivalence :=
  frolEquivDfrnRefl.isEquivalence_functor

/-- Categorical equivalence `Frol.{u} ≌ DflgRefl.{u}` identifying Frölicher spaces with reflexive
diffeological spaces. -/
def frolEquivDflgRefl : Frol.{u} ≌ DflgRefl.{u} :=
  frolEquivDfrnRefl.{u}.trans dflgReflEquivDfrnRefl.{u}.symm

/-- The canonical full embedding `Frol.{u} ⥤ Dflg.{u}` equipping each Frölicher space with its
associated reflexive diffeology. -/
def frolToDflg : Frol.{u} ⥤ Dflg.{u} where
  obj X := @Dflg.of X (@FrolicherSpace.toDiffeologicalSpace X X.str)
  map {X Y} f :=
    @Dflg.ofHom X Y (@FrolicherSpace.toDiffeologicalSpace X X.str)
      (@FrolicherSpace.toDiffeologicalSpace Y Y.str)
      (@DSmoothMap.mk X Y (@FrolicherSpace.toDiffeologicalSpace X X.str)
        (@FrolicherSpace.toDiffeologicalSpace Y Y.str) f.hom.toFun
        (fun _ _ hp g hg ↦ hp (g ∘ f.hom.toFun) (f.hom.frolSmooth_toFun g hg)))
  map_id _ := Dflg.ext fun _ ↦ rfl
  map_comp _ _ := Dflg.ext fun _ ↦ rfl

/-- The Frölicher reflection functor `Dflg.{u} ⥤ Frol.{u}` sending each diffeological space to its
associated Frölicher space `FrolicherSpace.ofDiffeologicalSpace`. -/
def dflgToFrol : Dflg.{u} ⥤ Frol.{u} where
  obj X := @Frol.of X (@FrolicherSpace.ofDiffeologicalSpace X X.str)
  map {X Y} f :=
    @Frol.ofHom X Y (@FrolicherSpace.ofDiffeologicalSpace X X.str)
      (@FrolicherSpace.ofDiffeologicalSpace Y Y.str)
      (@FrolSmoothMap.mk X Y (@FrolicherSpace.ofDiffeologicalSpace X X.str)
        (@FrolicherSpace.ofDiffeologicalSpace Y Y.str) f.hom.toFun
        (fun _ hg ↦ hg.comp f.hom.dSmooth))
  map_id _ := Frol.ext fun _ ↦ rfl
  map_comp _ _ := Frol.ext fun _ ↦ rfl

/-- Reflective adjunction `dflgToFrol ⊣ frolToDflg` between diffeological spaces and Frölicher
spaces. -/
def dflgFrolAdjunction : dflgToFrol.{u} ⊣ frolToDflg.{u} where
  unit :=
    { app X :=
        let str' : DiffeologicalSpace X :=
          @FrolicherSpace.toDiffeologicalSpace X (@FrolicherSpace.ofDiffeologicalSpace X X.str)
        @Dflg.ofHom X X X.str str'
          (@DSmoothMap.mk X X X.str str' _root_.id fun _ _ hp _ hf ↦ (hf _ _ hp).contDiff)
      naturality _ _ _ := Dflg.ext fun _ ↦ rfl }
  counit :=
    { app Y :=
        let str' : FrolicherSpace Y :=
          @FrolicherSpace.ofDiffeologicalSpace Y (@FrolicherSpace.toDiffeologicalSpace Y Y.str)
        @Frol.ofHom Y Y str' Y.str
          (@FrolSmoothMap.mk Y Y str' Y.str _root_.id fun f hf _ _ hp ↦ (hp f hf).isPlot)
      naturality _ _ _ := Frol.ext fun _ ↦ rfl }
  left_triangle_components _ := Frol.ext fun _ ↦ rfl
  right_triangle_components _ := Dflg.ext fun _ ↦ rfl

/-- The canonical full embedding `Frol.{u} ⥤ Dfrn.{u}` viewing each Frölicher space as a Sikorski
differential space. -/
def frolToDfrn : Frol.{u} ⥤ Dfrn.{u} where
  obj X := @Dfrn.of X (@FrolicherSpace.toDifferentialSpace X X.str)
  map {X Y} f :=
    @Dfrn.ofHom X Y (@FrolicherSpace.toDifferentialSpace X X.str)
      (@FrolicherSpace.toDifferentialSpace Y Y.str)
      (@DiffSmoothMap.mk X Y (@FrolicherSpace.toDifferentialSpace X X.str)
        (@FrolicherSpace.toDifferentialSpace Y Y.str) f.hom.toFun f.hom.frolSmooth_toFun)
  map_id _ := Dfrn.ext fun _ ↦ rfl
  map_comp _ _ := Dfrn.ext fun _ ↦ rfl

/-- The Frölicher coreflection functor `Dfrn.{u} ⥤ Frol.{u}` sending each Sikorski differential
space `Y` to `FrolicherSpace.ofDiffeologicalSpace (Π(Y))`. -/
def dfrnToFrol : Dfrn.{u} ⥤ Frol.{u} :=
  dfrnToDflg.{u} ⋙ dflgToFrol.{u}

/-- Coreflective adjunction `frolToDfrn ⊣ dfrnToFrol` between Frölicher spaces and Sikorski
differential spaces. -/
def frolDfrnAdjunction : frolToDfrn.{u} ⊣ dfrnToFrol.{u} where
  unit :=
    { app X :=
        let str' : FrolicherSpace X :=
          @FrolicherSpace.ofDiffeologicalSpace X (@FrolicherSpace.toDiffeologicalSpace X X.str)
        @Frol.ofHom X X X.str str'
          (@FrolSmoothMap.mk X X X.str str' _root_.id fun g hg ↦
            (@isReflexiveDifferentialSpace_iff_forall_isDFunc X
              (@FrolicherSpace.toDifferentialSpace X X.str)).mp
              (@isReflexiveDifferentialSpace_of_frolicher X X.str) g fun n p hp ↦
                (hg n p hp).contDiff)
      naturality _ _ _ := Frol.ext fun _ ↦ rfl }
  counit :=
    { app Y :=
        let str' : DifferentialSpace Y :=
          @FrolicherSpace.toDifferentialSpace Y
            (@FrolicherSpace.ofDiffeologicalSpace Y (@toDiffeologicalSpace Y Y.str))
        @Dfrn.ofHom Y Y str' Y.str
          (@DiffSmoothMap.mk Y Y str' Y.str _root_.id fun f hf _ _ hp ↦ (hp f hf).isPlot)
      naturality _ _ _ := Dfrn.ext fun _ ↦ rfl }
  left_triangle_components _ := Dfrn.ext fun _ ↦ rfl
  right_triangle_components _ := Frol.ext fun _ ↦ rfl

end CategoricalEquivalences

/-! ### 3. Wire diffeology topology, differential invariance, and non-reflexivity -/

section WireDiffeologyInvariance

/-- The `1`-plots of `wireDiffeology n` are precisely the smooth (`C^∞`) maps `𝔼¹ → 𝔼ⁿ`. -/
theorem isPlot_wireDiffeology_one_iff (n : ℕ) {p : 𝔼¹ → 𝔼ⁿ} :
    @IsPlot 𝔼ⁿ (wireDiffeology n) 1 p ↔ ContDiff ℝ ∞ p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · exact (DiffeologicalSpace.le_iff'.mp (wireDiffeology_le n) 1 p hp).contDiff
  · exact DiffeologicalSpace.isPlot_generatedFrom_of_mem ⟨p, hp, rfl⟩

/-- The `D`-topology of the wire diffeology on `𝔼ⁿ` coincides with the standard Euclidean topology,
because the `D`-topology is determined by `1`-plots and `wireDiffeology n` has the exact same
`1`-plots as the standard diffeology on `𝔼ⁿ`. -/
theorem dTopology_wireDiffeology_eq (n : ℕ) :
    @dTopology 𝔼ⁿ (wireDiffeology n) = (inferInstance : TopologicalSpace 𝔼ⁿ) := by
  ext U
  rw [@ContDiff.isOpen_dTopology_iff_forall_onePlot 𝔼ⁿ (wireDiffeology n) U]
  simp_rw [isPlot_wireDiffeology_one_iff n, ← isPlot_iff_contDiff]
  rw [← ContDiff.isOpen_dTopology_iff_forall_onePlot, IsDTopologyCompatible.dTop_eq 𝔼ⁿ]

/-- A real-valued function `f : 𝔼ⁿ → ℝ` is smooth for `wireDiffeology n` if and only if `f` is
`C^∞` in the standard sense (by Boman's theorem). -/
theorem dSmooth_wireDiffeology_real_iff (n : ℕ) {f : 𝔼ⁿ → ℝ} :
    @DSmooth 𝔼ⁿ ℝ (wireDiffeology n) _ f ↔ ContDiff ℝ ∞ f := by
  refine ⟨fun hf ↦ ContDiff.contDiff_iff_comp_contDiff_curve.mpr fun γ hγ ↦ ?_,
    fun hf m p hp ↦
      (hf.comp (DiffeologicalSpace.le_iff'.mp (wireDiffeology_le n) m p hp).contDiff).isPlot⟩
  let p : 𝔼¹ → 𝔼ⁿ := γ ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp : @IsPlot 𝔼ⁿ (wireDiffeology n) 1 p :=
    (isPlot_wireDiffeology_one_iff n).mpr
      (hγ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
  have hfp : ContDiff ℝ ∞ (f ∘ p) := (hf 1 p hp).contDiff
  let s : ℝ → 𝔼¹ := fun t ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  exact (funext fun t ↦ by simp [p, s] : (f ∘ p) ∘ s = f ∘ γ) ▸
    hfp.comp (contDiff_id.smul contDiff_const)

/-- The Sikorski differential space associated to `wireDiffeology n` coincides with the standard
Sikorski differential space of `𝔼ⁿ`. -/
theorem toDifferentialSpace_wireDiffeology_eq (n : ℕ) :
    @toDifferentialSpace 𝔼ⁿ (wireDiffeology n) = toDifferentialSpace 𝔼ⁿ := by
  ext f
  change @DSmooth 𝔼ⁿ ℝ (wireDiffeology n) _ f ↔ DSmooth f
  rw [dSmooth_wireDiffeology_real_iff n, dSmooth_iff_contDiff]

/-- The `I`-topology of `wireDiffeology n` coincides with the standard Euclidean topology on
`𝔼ⁿ`. -/
theorem dflgITopology_wireDiffeology_eq (n : ℕ) :
    @dflgITopology 𝔼ⁿ (wireDiffeology n) = (inferInstance : TopologicalSpace 𝔼ⁿ) := by
  rw [dflgITopology_def, toDifferentialSpace_wireDiffeology_eq n]
  have heq : toDifferentialSpace 𝔼ⁿ = manifoldDifferentialSpace 𝔼ⁿ 𝔼ⁿ := by
    ext f
    change DSmooth f ↔ ContMDiff 𝓘(ℝ, 𝔼ⁿ) 𝓘(ℝ) ∞ f
    rw [dSmooth_iff_contDiff, contMDiff_iff_contDiff]
  rw [heq]
  exact iTopology_manifoldDifferentialSpace 𝔼ⁿ 𝔼ⁿ

/-- Applying `Π ∘ Φ` to `wireDiffeology n` recovers the standard smooth diffeology on `𝔼ⁿ`. -/
theorem toDiffeologicalSpace_toDifferentialSpace_wireDiffeology_eq (n : ℕ) :
    @toDiffeologicalSpace 𝔼ⁿ (@toDifferentialSpace 𝔼ⁿ (wireDiffeology n)) =
      NormedSpace.toDiffeology 𝔼ⁿ := by
  rw [toDifferentialSpace_wireDiffeology_eq n]
  exact (instIsReflexiveDiffeologyEuclideanSpace n).eq_piPhi.symm

/-- For every `2 ≤ n`, the wire diffeology on `𝔼ⁿ` is not reflexive: its `Π ∘ Φ`-reflexivization
is the strictly coarser standard smooth diffeology on `𝔼ⁿ`. -/
theorem not_isReflexiveDiffeology_wireDiffeology {n : ℕ} (hn : 2 ≤ n) :
    ¬ @IsReflexiveDiffeology 𝔼ⁿ (wireDiffeology n) := fun h ↦ by
  have heq : wireDiffeology n = NormedSpace.toDiffeology 𝔼ⁿ :=
    h.eq_piPhi.trans (toDiffeologicalSpace_toDifferentialSpace_wireDiffeology_eq n)
  exact (wireDiffeology_lt_standard hn).ne heq

/-- Sharpness of `2 ≤ n`: for `n ≤ 1`, the wire diffeology on `𝔼ⁿ` is reflexive. -/
theorem isReflexiveDiffeology_wireDiffeology_of_le_one {n : ℕ} (hn : n ≤ 1) :
    @IsReflexiveDiffeology 𝔼ⁿ (wireDiffeology n) := by
  rw [wireDiffeology_eq_standard_of_le_one hn]
  exact instIsReflexiveDiffeologyEuclideanSpace n

end WireDiffeologyInvariance

/-! ### 4. Concrete Euclidean Frölicher and wire-diffeology witnesses -/

section Witnesses

/-- Concrete nontrivial witness: `wireDiffeology 2` on `𝔼²` is not reflexive despite having the
standard Euclidean `D`-topology and `I`-topology. -/
theorem not_isReflexiveDiffeology_wireDiffeology_two :
    ¬ @IsReflexiveDiffeology 𝔼² (wireDiffeology 2) :=
  not_isReflexiveDiffeology_wireDiffeology (le_refl 2)

/-- The smooth functions of the Frölicher space `FrolicherSpace.ofDiffeologicalSpace 𝔼ⁿ` are
precisely the `C^∞` functions `𝔼ⁿ → ℝ`. -/
theorem isFrolFunc_ofDiffeologicalSpace_euclidean_iff (n : ℕ) {f : 𝔼ⁿ → ℝ} :
    @IsFrolFunc 𝔼ⁿ (FrolicherSpace.ofDiffeologicalSpace 𝔼ⁿ) f ↔ ContDiff ℝ ∞ f := by
  rw [isFrolFunc_ofDiffeologicalSpace_iff, dSmooth_iff_contDiff]

/-- The smooth curves of the Frölicher space `FrolicherSpace.ofDiffeologicalSpace 𝔼ⁿ` are
precisely the `C^∞` curves `ℝ → 𝔼ⁿ`. -/
theorem isFrolCurve_ofDiffeologicalSpace_euclidean_iff (n : ℕ) {c : ℝ → 𝔼ⁿ} :
    @IsFrolCurve 𝔼ⁿ (FrolicherSpace.ofDiffeologicalSpace 𝔼ⁿ) c ↔ ContDiff ℝ ∞ c := by
  rw [isFrolCurve_ofDiffeologicalSpace_iff]
  refine ⟨fun hc ↦ ?_, fun hc f hf ↦ (dSmooth_iff_contDiff.mp hf).comp hc⟩
  have hpi : ContDiff ℝ ∞ (fun t (i : Fin n) ↦ c t i) :=
    contDiff_pi.mpr fun i ↦
      hc (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.dSmooth
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp hpi

/-- The Frölicher reflection of `wireDiffeology n` coincides identically with the standard
Frölicher space structure on `𝔼ⁿ`. -/
theorem ofDiffeologicalSpace_wireDiffeology_eq (n : ℕ) :
    @FrolicherSpace.ofDiffeologicalSpace 𝔼ⁿ (wireDiffeology n) =
      FrolicherSpace.ofDiffeologicalSpace 𝔼ⁿ :=
  FrolicherSpace.ext_funcs <| Set.ext fun f ↦ by
    change @DSmooth 𝔼ⁿ ℝ (wireDiffeology n) _ f ↔ DSmooth f
    rw [dSmooth_wireDiffeology_real_iff n, dSmooth_iff_contDiff]

end Witnesses

end Diffeology
