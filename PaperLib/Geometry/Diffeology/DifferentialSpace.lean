module

public import PaperLib.Geometry.Diffeology.Algebra
public import PaperLib.Geometry.Diffeology.Category

import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Sikorski Differential Spaces, the `Φ ⊣ Π` Adjunction, Reflexivity, and Frölicher Spaces

This module develops Sikorski differential spaces, their complete and cocomplete category `Dfrn`,
the adjoint pair `Φ ⊣ Π` between diffeological spaces (`Dflg`) and differential spaces (`Dfrn`),
the initial `I`-topology of a diffeological space, reflexivity, Frölicher spaces (`Frol`), and
permanence of reflexivity under manifolds, subspaces, products, limits in `Dflg`, and colimits in
`Dfrn`:

1. **Sikorski differential spaces (`DifferentialSpace`)**: real-valued smooth structure functions
   closed under composition with `C^∞` maps `(Fin k → ℝ) → ℝ` and locality in the induced initial
   `I`-topology (`iTopology`), `ℝ`-subalgebra `funcsSubalgebra`, complete lattice structure,
   generating/induced/coinduced structures, smooth regularity of `iTopology`, `DiffSmoothMap`, and
   `DiffEquiv`.
2. **Smooth manifolds (`manifoldDifferentialSpace`)**: agreement of `iTopology` with the manifold
   topology on finite-dimensional Hausdorff smooth manifolds and full faithfulness
   `DiffSmooth f ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f` via smooth bump functions.
3. **Category `Dfrn`**: `Category`, `ConcreteCategory`, completeness (`HasLimits`), cocompleteness
   (`HasColimits`), and preservation of limits and colimits by `forget Dfrn`.
4. **Adjunction `Φ ⊣ Π` and `I`-topology**: `toDifferentialSpace` (`Φ`), `toDiffeologicalSpace`
   (`Π`), `dflgToDfrn ⊣ dfrnToDflg`, `dflgITopology`, `dTopology_le_dflgITopology`, and smooth
   regularity of `dflgITopology`.
5. **Reflexivity and Frölicher spaces**: `IsReflexiveDiffeology`, `IsReflexiveDifferentialSpace`,
   idempotence (`ΠΦΠ = Π`, `ΦΠΦ = Φ`), full subcategories `DflgRefl ≌ DfrnRefl`, `FrolicherSpace`,
   `Frol`, and the fully faithful embedding `frolToDfrnRefl : Frol ⥤ DfrnRefl`.
6. **Permanence and separation witnesses**: reflexivity of finite-dimensional Hausdorff smooth
   manifolds, finite-dimensional normed spaces (`ℝ`, `𝔼ⁿ`), induced families, subspaces, products,
   and limits in `Dflg`; reflexivity of coinduced families and colimits in `Dfrn`; non-reflexivity
   of irrational diffeological tori `DiffeologicalTorus α` and `continuousDifferentialSpace` on `ℝ`.

## Main declarations

* `Diffeology.DifferentialSpace`, `Diffeology.IsDFunc`, `Diffeology.iTopology`,
  `Diffeology.DifferentialSpace.funcsSubalgebra`,
  `Diffeology.exists_isDFunc_bump_of_isOpen_iTopology`, `Diffeology.DifferentialSpace.generateFrom`,
  `Diffeology.inducedDifferentialSpace`, `Diffeology.coinducedDifferentialSpace`,
  `Diffeology.DiffSmooth`, `Diffeology.DiffSmoothMap`, `Diffeology.DiffEquiv`.
* `Diffeology.manifoldDifferentialSpace`, `Diffeology.iTopology_manifoldDifferentialSpace`,
  `Diffeology.diffSmooth_manifoldDifferentialSpace_iff`.
* `Diffeology.Dfrn`, `Diffeology.Dfrn.instHasLimits`, `Diffeology.Dfrn.instHasColimits`.
* `Diffeology.toDifferentialSpace`, `Diffeology.toDiffeologicalSpace`, `Diffeology.dflgToDfrn`,
  `Diffeology.dfrnToDflg`, `Diffeology.dflgDfrnAdjunction`, `Diffeology.dflgITopology`,
  `Diffeology.dTopology_le_dflgITopology`, `Diffeology.exists_dSmooth_bump_of_isOpen_dflgITopology`.
* `Diffeology.IsReflexiveDiffeology`, `Diffeology.IsReflexiveDifferentialSpace`,
  `Diffeology.isReflexiveDiffeology_toDiffeologicalSpace`,
  `Diffeology.isReflexiveDifferentialSpace_toDifferentialSpace`, `Diffeology.DflgRefl`,
  `Diffeology.DfrnRefl`, `Diffeology.dflgReflEquivDfrnRefl`, `Diffeology.FrolicherSpace`,
  `Diffeology.Frol`, `Diffeology.frolToDfrnRefl`.
* `Diffeology.isReflexiveDiffeology_manifold`, `Diffeology.isReflexiveDiffeology_normedSpace`,
  `Diffeology.isReflexiveDiffeology_subtype`, `Diffeology.isReflexiveDiffeology_pi`,
  `Diffeology.isReflexiveDiffeology_prod`, `Diffeology.isReflexiveDiffeology_limit`,
  `Diffeology.isReflexiveDifferentialSpace_colimit`,
  `Diffeology.not_isReflexiveDiffeology_diffeologicalTorus`,
  `Diffeology.not_isReflexiveDifferentialSpace_continuousDifferentialSpace`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set TauCeti.Diffeology
open scoped ContDiff Topology Manifold

namespace Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

private lemma continuous_iInf_induced {X Y : Type*} [TopologicalSpace X] {S : Set (Y → ℝ)}
    {f : X → Y} (hf : ∀ g ∈ S, Continuous (g ∘ f)) :
    Continuous[inferInstance, ⨅ g ∈ S, TopologicalSpace.induced g inferInstance] f := by
  rw [continuous_iff_le_induced, induced_iInf]; refine le_iInf fun g ↦ ?_
  rw [induced_iInf]; refine le_iInf fun hg ↦ ?_; rw [induced_compose]
  exact continuous_iff_le_induced.mp (hf g hg)

/-! ### 1. Sikorski differential spaces -/

/-- A Sikorski differential space structure on `X`: a family `funcs` of real-valued structure
functions closed under composition with `C^∞` maps `(Fin k → ℝ) → ℝ` (for all `k : ℕ`, including
constants at `k = 0`) and under locality in the initial (`I`-) topology induced by `funcs`. -/
class DifferentialSpace (X : Type*) where
  /-- The set of real-valued smooth structure functions `X → ℝ`. -/
  funcs : Set (X → ℝ)
  /-- Smooth compatibility with `C^∞` functions `(Fin k → ℝ) → ℝ`. -/
  comp_contDiff {k : ℕ} {f : Fin k → X → ℝ} {F : (Fin k → ℝ) → ℝ} (hf : ∀ i, f i ∈ funcs)
    (hF : ContDiff ℝ ∞ F) : (fun x ↦ F (fun i ↦ f i x)) ∈ funcs
  /-- Locality in the initial topology induced by `funcs`. -/
  locality {f : X → ℝ}
    (hf : ∀ x : X, ∃ U : Set X,
      IsOpen[⨅ g ∈ funcs, TopologicalSpace.induced g inferInstance] U ∧
        x ∈ U ∧ ∃ g ∈ funcs, EqOn f g U) : f ∈ funcs

/-- Two differential space structures on `X` are equal if they have the same structure functions. -/
@[ext] theorem DifferentialSpace.ext {X : Type*} {F₁ F₂ : DifferentialSpace X}
    (h : F₁.funcs = F₂.funcs) : F₁ = F₂ := by cases F₁; cases F₂; cases h; rfl

/-- Predicate asserting that `f : X → ℝ` is a smooth structure function of `X`. -/
def IsDFunc {X : Type*} [F : DifferentialSpace X] (f : X → ℝ) : Prop := f ∈ F.funcs

theorem isDFunc_def {X : Type*} [F : DifferentialSpace X] (f : X → ℝ) :
    IsDFunc f ↔ f ∈ F.funcs := Iff.rfl

/-- The initial (`I`-) topology on a differential space `X`, the coarsest topology making all
structure functions `f ∈ F.funcs` continuous. -/
@[instance_reducible]
def iTopology (X : Type*) [F : DifferentialSpace X] : TopologicalSpace X :=
  ⨅ f ∈ F.funcs, TopologicalSpace.induced f inferInstance

theorem iTopology_def (X : Type*) [F : DifferentialSpace X] :
    iTopology X = ⨅ f ∈ F.funcs, TopologicalSpace.induced f inferInstance := rfl

section DifferentialSpaceBasic
variable {X : Type*} [F : DifferentialSpace X]

/-- Every structure function of `X` is continuous for `iTopology X`. -/
theorem IsDFunc.continuous_iTopology {f : X → ℝ} (hf : IsDFunc f) :
    Continuous[iTopology X, inferInstance] f :=
  continuous_iff_le_induced.mpr
    (biInf_le (fun g : X → ℝ ↦ TopologicalSpace.induced g inferInstance) hf)

/-- Universal property of `iTopology X`: `t ≤ iTopology X` iff every structure function is
continuous for `t`. -/
theorem le_iTopology_iff_forall_isDFunc_continuous {t : TopologicalSpace X} :
    t ≤ iTopology X ↔ ∀ f : X → ℝ, IsDFunc f → Continuous[t, inferInstance] f := by
  simp only [iTopology_def, le_iInf_iff, continuous_iff_le_induced, isDFunc_def]

/-- Smooth compatibility for `IsDFunc` with `C^∞` functions on `Fin k → ℝ`. -/
theorem IsDFunc.comp_contDiff {k : ℕ} {f : Fin k → X → ℝ} (hf : ∀ i, IsDFunc (f i))
    {G : (Fin k → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) : IsDFunc (fun x ↦ G (fun i ↦ f i x)) :=
  F.comp_contDiff hf hG

/-- Smooth compatibility for `IsDFunc` with `C^∞` functions on Euclidean space `𝔼ᵏ`. -/
theorem IsDFunc.comp_contDiff_euclidean {k : ℕ} {f : Fin k → X → ℝ} (hf : ∀ i, IsDFunc (f i))
    {G : 𝔼ᵏ → ℝ} (hG : ContDiff ℝ ∞ G) : IsDFunc (fun x ↦ G (WithLp.toLp 2 (fun i ↦ f i x))) :=
  IsDFunc.comp_contDiff hf (hG.comp (EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff)

/-- Locality for `IsDFunc` in terms of `iTopology X`. -/
theorem IsDFunc.of_locally {f : X → ℝ}
    (hf : ∀ x : X, ∃ U : Set X, IsOpen[iTopology X] U ∧ x ∈ U ∧ ∃ g, IsDFunc g ∧ EqOn f g U) :
    IsDFunc f := F.locality hf

/-- Every constant function `X → ℝ` is a structure function. -/
theorem isDFunc_const (c : ℝ) : IsDFunc (fun _ : X ↦ c) :=
  IsDFunc.comp_contDiff (k := 0) (f := Fin.elim0) (fun i ↦ i.elim0) (G := fun _ ↦ c) contDiff_const

/-- Pointwise sum of structure functions is a structure function. -/
theorem IsDFunc.add {f g : X → ℝ} (hf : IsDFunc f) (hg : IsDFunc g) :
    IsDFunc (fun x ↦ f x + g x) := by
  simpa using IsDFunc.comp_contDiff (k := 2) (f := ![f, g]) (fun i ↦ by fin_cases i <;> assumption)
    (G := fun v : Fin 2 → ℝ ↦ v 0 + v 1)
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))

/-- Pointwise negation of a structure function is a structure function. -/
theorem IsDFunc.neg {f : X → ℝ} (hf : IsDFunc f) : IsDFunc (fun x ↦ -f x) := by
  simpa using IsDFunc.comp_contDiff (k := 1) (f := fun _ ↦ f) (fun _ ↦ hf)
    (G := fun v : Fin 1 → ℝ ↦ -v 0) (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).neg

/-- Pointwise difference of structure functions is a structure function. -/
theorem IsDFunc.sub {f g : X → ℝ} (hf : IsDFunc f) (hg : IsDFunc g) :
    IsDFunc (fun x ↦ f x - g x) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise product of structure functions is a structure function. -/
theorem IsDFunc.mul {f g : X → ℝ} (hf : IsDFunc f) (hg : IsDFunc g) :
    IsDFunc (fun x ↦ f x * g x) := by
  simpa using IsDFunc.comp_contDiff (k := 2) (f := ![f, g]) (fun i ↦ by fin_cases i <;> assumption)
    (G := fun v : Fin 2 → ℝ ↦ v 0 * v 1)
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))

/-- Scalar multiplication of a structure function by a constant is a structure function. -/
theorem IsDFunc.const_smul (c : ℝ) {f : X → ℝ} (hf : IsDFunc f) :
    IsDFunc (fun x ↦ c * f x) := (isDFunc_const c).mul hf

variable (X) in
/-- The `ℝ`-subalgebra of `X → ℝ` consisting of all smooth structure functions of `X`. -/
def DifferentialSpace.funcsSubalgebra : Subalgebra ℝ (X → ℝ) where
  carrier := F.funcs
  mul_mem' hf hg := IsDFunc.mul hf hg
  one_mem' := isDFunc_const 1
  add_mem' hf hg := IsDFunc.add hf hg
  zero_mem' := isDFunc_const 0
  algebraMap_mem' r := isDFunc_const r

@[simp, grind =] theorem mem_funcsSubalgebra_iff {f : X → ℝ} :
    f ∈ DifferentialSpace.funcsSubalgebra X ↔ IsDFunc f := Iff.rfl

/-- Every differential space is strongly smoothly regular for its `I`-topology: around any point
`x` in an `I`-open set `U`, there exist an `I`-open neighborhood `V` of `x` and a structure
function `φ : X → ℝ` equal to `1` on `V` and to `0` outside `U`. -/
theorem exists_isDFunc_bump_of_isOpen_iTopology {x : X} {U : Set X}
    (hU : IsOpen[iTopology X] U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen[iTopology X] V ∧ x ∈ V ∧ ∃ φ : X → ℝ, IsDFunc φ ∧
      (∀ y ∈ V, φ y = 1) ∧ (∀ y ∉ U, φ y = 0) := by
  classical
  let : TopologicalSpace X := iTopology X
  have htop : iTopology X = ⨅ f : F.funcs, TopologicalSpace.induced f.1 inferInstance := by
    rw [iTopology_def, iInf_subtype']
  have hnhds : U ∈ 𝓝 x := hU.mem_nhds hxU
  rw [show (𝓝 x : Filter X) = ⨅ f : F.funcs, Filter.comap f.1 (𝓝 (f.1 x)) by
    change @nhds X (iTopology X) x = _; rw [htop, nhds_iInf]; simp_rw [nhds_induced],
    Filter.mem_iInf] at hnhds
  obtain ⟨I, hIfin, s, hs, hsU⟩ := hnhds
  have hsub : ∀ f : I, ∃ W : Set ℝ, IsOpen W ∧ f.1.1 x ∈ W ∧ f.1.1 ⁻¹' W ⊆ s f := fun f ↦ by
    obtain ⟨A, hA, hAs⟩ := Filter.mem_comap.mp (hs f)
    obtain ⟨W, hWA, hWopen, hfxW⟩ := mem_nhds_iff.mp hA
    exact ⟨W, hWopen, hfxW, (preimage_mono hWA).trans hAs⟩
  choose W hWopen hfxW hWs using hsub
  let e : Fin hIfin.toFinset.card ≃ hIfin.toFinset := Fintype.equivOfCardEq (by simp)
  let idx : Fin hIfin.toFinset.card → I := fun i ↦ ⟨(e i).1, hIfin.mem_toFinset.mp (e i).2⟩
  let g : Fin hIfin.toFinset.card → X → ℝ := fun i ↦ (idx i).1.1
  have hg_dfunc : ∀ i, IsDFunc (g i) := fun i ↦ (idx i).1.2
  let O : Set (Fin hIfin.toFinset.card → ℝ) := univ.pi fun i ↦ W (idx i)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_set_pi finite_univ fun i _ ↦ hWopen (idx i)) _ (fun i _ ↦ hfxW (idx i))
  let b : ContDiffBump (fun i ↦ g i x) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨(fun y i ↦ g i y) ⁻¹' Metric.ball (fun i ↦ g i x) (ε / 2),
    Metric.isOpen_ball.preimage (continuous_pi fun i ↦ (hg_dfunc i).continuous_iTopology),
    Metric.mem_ball_self (half_pos hε), fun y ↦ b (fun i ↦ g i y),
    IsDFunc.comp_contDiff hg_dfunc b.contDiff,
    fun y hy ↦ b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), fun y hyU ↦ ?_⟩
  by_contra hne
  have hmem_O : (fun i ↦ g i y) ∈ O := hball (b.support_eq ▸ mem_support.mpr hne)
  refine hyU (hsU.symm ▸ mem_iInter.mpr fun f ↦ hWs f ?_)
  have hmem := hmem_O (e.symm ⟨f.1, hIfin.mem_toFinset.mpr f.2⟩) (mem_univ _)
  simpa [g, idx] using hmem
end DifferentialSpaceBasic

/-! ### Lattice, generation, smooth maps, and induced/coinduced differential structures -/

section LatticeAndMaps

/-- Partial order on `DifferentialSpace X`: `F₁ ≤ F₂` iff `F₂.funcs ⊆ F₁.funcs` (finer ≤ coarser,
matching `TopologicalSpace` and `DiffeologicalSpace`). -/
instance instPartialOrderDifferentialSpace {X : Type*} : PartialOrder (DifferentialSpace X) where
  le F₁ F₂ := F₂.funcs ⊆ F₁.funcs
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂
  le_antisymm _ _ h₁₂ h₂₁ := DifferentialSpace.ext (Subset.antisymm h₂₁ h₁₂)

theorem DifferentialSpace.le_def {X : Type*} {F₁ F₂ : DifferentialSpace X} :
    F₁ ≤ F₂ ↔ F₂.funcs ⊆ F₁.funcs := Iff.rfl

/-- Monotonicity of `iTopology`: finer differential structures induce finer `I`-topologies. -/
theorem iTopology_mono {X : Type*} {F₁ F₂ : DifferentialSpace X} (h : F₁ ≤ F₂) :
    @iTopology X F₁ ≤ @iTopology X F₂ :=
  le_iInf fun _ ↦ le_iInf fun hf ↦
    biInf_le (fun g : X → ℝ ↦ TopologicalSpace.induced g inferInstance) (h hf)

/-- Supremum operation on `DifferentialSpace X`, intersecting structure function sets. -/
instance instSupSetDifferentialSpace {X : Type*} : SupSet (DifferentialSpace X) where
  sSup S :=
    { funcs := ⋂ F ∈ S, F.funcs
      comp_contDiff := fun hf hG ↦ mem_iInter₂.mpr fun F hFS ↦
        F.comp_contDiff (fun i ↦ mem_iInter₂.mp (hf i) F hFS) hG
      locality := fun hf ↦ mem_iInter₂.mpr fun F hFS ↦ F.locality fun x ↦ by
        obtain ⟨U, hU, hxU, g, hg, hfg⟩ := hf x
        have hle : @iTopology X F ≤
            ⨅ h ∈ ⋂ G ∈ S, G.funcs, TopologicalSpace.induced h inferInstance :=
          le_iInf fun _ ↦ le_iInf fun hh ↦
            biInf_le (fun k : X → ℝ ↦ TopologicalSpace.induced k inferInstance)
              (mem_iInter₂.mp hh F hFS)
        exact ⟨U, hle U hU, hxU, g, mem_iInter₂.mp hg F hFS, hfg⟩ }

/-- Complete lattice structure on `DifferentialSpace X`. -/
instance instCompleteLatticeDifferentialSpace {X : Type*} :
    CompleteLattice (DifferentialSpace X) :=
  completeLatticeOfSup (DifferentialSpace X) fun _ ↦
    ⟨fun _ hFS _ hg ↦ mem_iInter₂.mp hg _ hFS,
     fun _ hG _ hg ↦ mem_iInter₂.mpr fun _ hFS ↦ hG hFS hg⟩

@[simp] theorem isDFunc_sSup_iff {X : Type*} {S : Set (DifferentialSpace X)} {f : X → ℝ} :
    @IsDFunc X (sSup S) f ↔ ∀ F ∈ S, @IsDFunc X F f := mem_iInter₂

@[simp] theorem isDFunc_iSup_iff {X ι : Type*} {F : ι → DifferentialSpace X} {f : X → ℝ} :
    @IsDFunc X (⨆ i, F i) f ↔ ∀ i, @IsDFunc X (F i) f := by
  rw [iSup, isDFunc_sSup_iff]
  exact ⟨fun h i ↦ h (F i) ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- The coarsest differential structure on `X` containing a generating set `S : Set (X → ℝ)`. -/
@[instance_reducible]
def DifferentialSpace.generateFrom {X : Type*} (S : Set (X → ℝ)) : DifferentialSpace X :=
  sSup { F : DifferentialSpace X | S ⊆ F.funcs }

/-- Universal property of `DifferentialSpace.generateFrom S`. -/
theorem DifferentialSpace.le_generateFrom_iff {X : Type*} {S : Set (X → ℝ)}
    {F : DifferentialSpace X} : F ≤ generateFrom S ↔ S ⊆ F.funcs :=
  ⟨fun h _ hf ↦ h (isDFunc_sSup_iff.mpr fun _ hG ↦ hG hf), fun h ↦ le_sSup h⟩

theorem DifferentialSpace.subset_generateFrom {X : Type*} (S : Set (X → ℝ)) :
    S ⊆ (generateFrom S).funcs := (le_generateFrom_iff (F := generateFrom S)).mp le_rfl

/-- A map `f : X → Y` between differential spaces is smooth if pullback preserves structure
functions. -/
def DiffSmooth {X Y : Type*} [DifferentialSpace X] [DifferentialSpace Y] (f : X → Y) : Prop :=
  ∀ g : Y → ℝ, IsDFunc g → IsDFunc (g ∘ f)

theorem diffSmooth_def {X Y : Type*} [DifferentialSpace X] [DifferentialSpace Y] (f : X → Y) :
    DiffSmooth f ↔ ∀ g : Y → ℝ, IsDFunc g → IsDFunc (g ∘ f) := Iff.rfl

/-- The identity map on any differential space is smooth. -/
theorem diffSmooth_id {X : Type*} [DifferentialSpace X] : DiffSmooth (id : X → X) := fun _ hg ↦ hg

/-- Composition of smooth maps between differential spaces is smooth. -/
theorem DiffSmooth.comp {X Y Z : Type*} [DifferentialSpace X] [DifferentialSpace Y]
    [DifferentialSpace Z] {g : Y → Z} {f : X → Y} (hg : DiffSmooth g) (hf : DiffSmooth f) :
    DiffSmooth (g ∘ f) := fun h hh ↦ hf (h ∘ g) (hg h hh)

/-- Every constant map between differential spaces is smooth. -/
theorem diffSmooth_const {X Y : Type*} [DifferentialSpace X] [DifferentialSpace Y] (y : Y) :
    DiffSmooth (fun _ : X ↦ y) := fun g _ ↦ isDFunc_const (g y)

/-- Every smooth map between differential spaces is continuous for their `I`-topologies. -/
theorem DiffSmooth.continuous_iTopology {X Y : Type*} [DifferentialSpace X] [DifferentialSpace Y]
    {f : X → Y} (hf : DiffSmooth f) : Continuous[iTopology X, iTopology Y] f :=
  @continuous_iInf_induced X Y (iTopology X) _ f fun g hg ↦ (hf g hg).continuous_iTopology

/-- The coinduced (final) differential structure on `Y` along `f : X → Y`. -/
@[instance_reducible]
def coinducedDifferentialSpace {X Y : Type*} [DifferentialSpace X] (f : X → Y) :
    DifferentialSpace Y where
  funcs := { g : Y → ℝ | IsDFunc (g ∘ f) }
  comp_contDiff hf hG := IsDFunc.comp_contDiff hf hG
  locality {g} hg := IsDFunc.of_locally fun x ↦ by
    let tI : TopologicalSpace Y :=
      ⨅ k ∈ { u : Y → ℝ | IsDFunc (u ∘ f) }, TopologicalSpace.induced k inferInstance
    have hcont : Continuous[iTopology X, tI] f :=
      @continuous_iInf_induced X Y (iTopology X) _ f fun _ hk ↦ hk.continuous_iTopology
    obtain ⟨U, hU, hfxU, h, hh, hgh⟩ := hg (f x)
    exact ⟨f ⁻¹' U, @IsOpen.preimage X Y (iTopology X) tI f hcont U hU, hfxU, h ∘ f, hh,
      fun _ hz ↦ hgh hz⟩

@[simp] theorem isDFunc_coinducedDifferentialSpace_iff {X Y : Type*} [DifferentialSpace X]
    (f : X → Y) {g : Y → ℝ} :
    @IsDFunc Y (coinducedDifferentialSpace f) g ↔ IsDFunc (g ∘ f) := Iff.rfl

/-- Universal property of `coinducedDifferentialSpace f`. -/
theorem coinducedDifferentialSpace_le_iff {X Y : Type*} [DifferentialSpace X] (f : X → Y)
    {F : DifferentialSpace Y} : coinducedDifferentialSpace f ≤ F ↔ @DiffSmooth X Y _ F f := Iff.rfl

/-- The induced (initial) differential structure on `X` along `f : X → Y`. -/
@[instance_reducible]
def inducedDifferentialSpace {X Y : Type*} [DifferentialSpace Y] (f : X → Y) :
    DifferentialSpace X :=
  DifferentialSpace.generateFrom { u : X → ℝ | ∃ g, IsDFunc g ∧ u = g ∘ f }

/-- Universal property of `inducedDifferentialSpace f`. -/
theorem le_inducedDifferentialSpace_iff {X Y : Type*} [DifferentialSpace Y] (f : X → Y)
    {F : DifferentialSpace X} : F ≤ inducedDifferentialSpace f ↔ @DiffSmooth X Y F _ f := by
  rw [inducedDifferentialSpace, DifferentialSpace.le_generateFrom_iff]
  exact ⟨fun h g hg ↦ h ⟨g, hg, rfl⟩, fun h _ ⟨g, hg, hu⟩ ↦ hu ▸ h g hg⟩

/-- `f` is smooth from `inducedDifferentialSpace f` to `Y`. -/
theorem diffSmooth_inducedDifferentialSpace_dom {X Y : Type*} [DifferentialSpace Y] (f : X → Y) :
    @DiffSmooth X Y (inducedDifferentialSpace f) _ f :=
  (le_inducedDifferentialSpace_iff f).mp le_rfl

@[simp] theorem diffSmooth_inducedDifferentialSpace_rng {X Y Z : Type*} [DifferentialSpace Y]
    [DifferentialSpace Z] (f : X → Y) (h : Z → X) :
    @DiffSmooth Z X _ (inducedDifferentialSpace f) h ↔ DiffSmooth (f ∘ h) := by
  rw [← coinducedDifferentialSpace_le_iff h, le_inducedDifferentialSpace_iff f]; exact Iff.rfl

/-- Bundled smooth maps between Sikorski differential spaces `X` and `Y`. -/
structure DiffSmoothMap (X Y : Type*) [DifferentialSpace X] [DifferentialSpace Y] where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Smoothness of the underlying function. -/
  diffSmooth_toFun : DiffSmooth toFun
namespace DiffSmoothMap
variable {X Y Z : Type*} [DifferentialSpace X] [DifferentialSpace Y] [DifferentialSpace Z]
/-- Coercion of a `DiffSmoothMap` to its underlying function. -/
instance instFunLike : FunLike (DiffSmoothMap X Y) X Y where
  coe f := f.toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[ext] theorem ext {f g : DiffSmoothMap X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem coe_mk (f : X → Y) (hf : DiffSmooth f) :
    ⇑(⟨f, hf⟩ : DiffSmoothMap X Y) = f := rfl

protected theorem diffSmooth (f : DiffSmoothMap X Y) : DiffSmooth f := f.diffSmooth_toFun

variable (X) in
/-- Identity bundled smooth map on `X`. -/
protected def id : DiffSmoothMap X X := ⟨_root_.id, diffSmooth_id⟩

theorem id_def : ⇑(DiffSmoothMap.id X) = _root_.id := rfl

@[simp, grind =] theorem id_apply (x : X) : DiffSmoothMap.id X x = x := rfl

/-- Composition of bundled smooth maps. -/
def comp (g : DiffSmoothMap Y Z) (f : DiffSmoothMap X Y) : DiffSmoothMap X Z :=
  ⟨g ∘ f, g.diffSmooth.comp f.diffSmooth⟩

theorem comp_def (g : DiffSmoothMap Y Z) (f : DiffSmoothMap X Y) : ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] theorem comp_apply (g : DiffSmoothMap Y Z) (f : DiffSmoothMap X Y) (x : X) :
    g.comp f x = g (f x) := rfl

@[simp, grind =] theorem comp_id (f : DiffSmoothMap X Y) : f.comp (DiffSmoothMap.id X) = f :=
  ext fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : DiffSmoothMap X Y) : (DiffSmoothMap.id Y).comp f = f :=
  ext fun _ ↦ rfl

variable (X) in
/-- Constant bundled smooth map on `X`. -/
def const (y : Y) : DiffSmoothMap X Y := ⟨fun _ ↦ y, diffSmooth_const y⟩

theorem const_def (y : Y) : ⇑(const X y) = fun _ ↦ y := rfl

@[simp, grind =] theorem const_apply (y : Y) (x : X) : const X y x = y := rfl
end DiffSmoothMap

/-- A diffeomorphism between Sikorski differential spaces `X` and `Y`. -/
structure DiffEquiv (X Y : Type*) [DifferentialSpace X] [DifferentialSpace Y] extends X ≃ Y where
  /-- Smoothness of the forward map. -/
  diffSmooth_toFun : DiffSmooth toFun
  /-- Smoothness of the inverse map. -/
  diffSmooth_invFun : DiffSmooth invFun
namespace DiffEquiv
variable {X Y Z : Type*} [DifferentialSpace X] [DifferentialSpace Y] [DifferentialSpace Z]
/-- Coercion of a `DiffEquiv` to its underlying equivalence. -/
instance instEquivLike : EquivLike (DiffEquiv X Y) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h _ ↦ by cases DFunLike.coe_injective h; rfl

@[ext] theorem ext {e₁ e₂ : DiffEquiv X Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

variable (X) in
/-- Identity diffeomorphism on `X`. -/
protected def refl : DiffEquiv X X :=
  ⟨Equiv.refl X, diffSmooth_id, diffSmooth_id⟩

/-- Inverse of a differential-space diffeomorphism. -/
def symm (e : DiffEquiv X Y) : DiffEquiv Y X :=
  ⟨e.toEquiv.symm, e.diffSmooth_invFun, e.diffSmooth_toFun⟩

/-- Composition of differential-space diffeomorphisms. -/
def trans (e₁ : DiffEquiv X Y) (e₂ : DiffEquiv Y Z) : DiffEquiv X Z :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.diffSmooth_toFun.comp e₁.diffSmooth_toFun,
    e₁.diffSmooth_invFun.comp e₂.diffSmooth_invFun⟩

/-- View a `DiffEquiv` as a bundled `DiffSmoothMap`. -/
def toDiffSmoothMap (e : DiffEquiv X Y) : DiffSmoothMap X Y := ⟨e, e.diffSmooth_toFun⟩

@[simp, grind =] theorem refl_apply (x : X) : DiffEquiv.refl X x = x := rfl

@[simp, grind =] theorem symm_apply_apply (e : DiffEquiv X Y) (x : X) : e.symm (e x) = x :=
  e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : DiffEquiv X Y) (y : Y) : e (e.symm y) = y :=
  e.right_inv y

@[simp, grind =] theorem trans_apply (e₁ : DiffEquiv X Y) (e₂ : DiffEquiv Y Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =] theorem toDiffSmoothMap_apply (e : DiffEquiv X Y) (x : X) :
    e.toDiffSmoothMap x = e x := rfl
end DiffEquiv
end LatticeAndMaps

/-! ### 2. Smooth manifolds as differential spaces -/

section ManifoldDifferentialSpace

/-- The standard Sikorski differential space on a manifold `M` modelled on a real normed space `E`:
its structure functions are the globally `C^∞` maps `M → ℝ`. -/
@[instance_reducible]
def manifoldDifferentialSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [tM : TopologicalSpace M] [ChartedSpace E M] : DifferentialSpace M where
  funcs := { f : M → ℝ | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f }
  comp_contDiff hf hG := hG.contMDiff.comp (contMDiff_pi_module_iff.mpr hf)
  locality {f} hf x := by
    have hle : tM ≤ ⨅ g ∈ { u : M → ℝ | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u },
        TopologicalSpace.induced g inferInstance :=
      le_iInf fun _ ↦ le_iInf fun hg ↦ continuous_iff_le_induced.mp hg.continuous
    obtain ⟨U, hU, hxU, g, hg, hfg⟩ := hf x
    exact (hg x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem ((hle U hU).mem_nhds hxU) hfg)

@[simp] theorem isDFunc_manifoldDifferentialSpace_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} :
    @IsDFunc M (manifoldDifferentialSpace E M) f ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := Iff.rfl

/-- On any finite-dimensional Hausdorff smooth manifold `M`, the `I`-topology of
`manifoldDifferentialSpace E M` equals the manifold topology. -/
theorem iTopology_manifoldDifferentialSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type*) [tM : TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] :
    @iTopology M (manifoldDifferentialSpace E M) = tM := by
  refine le_antisymm ?_
    ((@le_iTopology_iff_forall_isDFunc_continuous M (manifoldDifferentialSpace E M) tM).mpr
      fun _ hf ↦ hf.continuous)
  rw [TopologicalSpace.le_def]; intro U hU
  refine (@isOpen_iff_forall_mem_open M (@iTopology M (manifoldDifferentialSpace E M)) U).mpr
    fun x hxU ↦ ?_
  obtain ⟨b, hb_supp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E)) (hU.mem_nhds hxU)).mem_iff.mp
      (hU.mem_nhds hxU)
  exact ⟨b ⁻¹' ({0}ᶜ : Set ℝ), fun _ hy ↦ hb_supp (subset_closure hy),
    @IsOpen.preimage M ℝ (@iTopology M (manifoldDifferentialSpace E M)) _ b
      (@IsDFunc.continuous_iTopology M (manifoldDifferentialSpace E M) b b.contMDiff)
      ({0}ᶜ : Set ℝ) isOpen_compl_singleton, by simp⟩

/-- Scalar detection of smooth manifold maps: a map `f : M → N` into a finite-dimensional
Hausdorff smooth manifold `N` is `C^∞` if `g ∘ f : M → ℝ` is `C^∞` for every smooth `g : N → ℝ`. -/
theorem contMDiff_of_forall_comp_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N] {f : M → N}
    (hf : ∀ g : N → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g ∘ f)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  intro x
  let y : N := f x
  obtain ⟨b₁⟩ := (inferInstance : Nonempty (SmoothBumpFunction 𝓘(ℝ, F) y))
  have hnbhd : (chartAt F y).source ∩ { z : N | b₁ z = 1 } ∈ 𝓝 y :=
    Filter.inter_mem ((chartAt F y).open_source.mem_nhds (mem_chart_source F y)) b₁.eventuallyEq_one
  obtain ⟨b₂, hb₂_sub, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, F)) hnbhd).mem_iff.mp hnbhd
  let O : Set M := (b₂ ∘ f) ⁻¹' ({0}ᶜ : Set ℝ)
  have hO_nhds : O ∈ 𝓝 x :=
    (isOpen_compl_singleton.preimage (hf b₂ b₂.contMDiff).continuous).mem_nhds (by simp [y])
  let eF := toEuclidean (E := F)
  let g : Fin (Module.finrank ℝ F) → N → ℝ := fun i z ↦ b₁ z • ((eF (chartAt F y z)) i)
  have hg_smooth : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (g i) := fun i ↦
    b₁.contMDiff_smul <|
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        eF.toContinuousLinearMap).contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := y))
  let G : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) := fun z ↦
    WithLp.toLp 2 (fun i ↦ g i (f z))
  have hG_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞ G :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ F)) ℝ).symm.contDiff.contMDiff.comp
      (contMDiff_pi_module_iff.mpr fun i ↦ hf (g i) (hg_smooth i))
  have hchart_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (chartAt F y ∘ f) x := by
    refine (eF.symm.contDiff.contMDiff.comp hG_smooth x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hO_nhds fun z hz ↦ ?_)
    have hb₁ : b₁ (f z) = 1 := (hb₂_sub (subset_closure hz)).2
    have hGz : G z = eF (chartAt F y (f z)) := by ext i; simp [G, g, hb₁]
    simp [hGz]
  have hsymm_at : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (chartAt F y).symm (chartAt F y y) :=
    (contMDiffOn_chart_symm (x := y)).contMDiffAt
      ((chartAt F y).open_target.mem_nhds (mem_chart_target F y))
  exact (hsymm_at.comp x hchart_at).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hO_nhds fun z hz ↦
      ((chartAt F y).left_inv (hb₂_sub (subset_closure hz)).1).symm)

/-- Full faithfulness of `manifoldDifferentialSpace`: for a map `f : M → N` into a
finite-dimensional Hausdorff smooth manifold `N`, `DiffSmooth f ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f`.
In particular, for `E = 𝔼ⁿ` and `F = 𝔼ᵐ`, `DiffSmooth f ↔ ContMDiff (𝓡 n) (𝓡 m) ∞ f`. -/
theorem diffSmooth_manifoldDifferentialSpace_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N] {f : M → N} :
    @DiffSmooth M N (manifoldDifferentialSpace E M) (manifoldDifferentialSpace F N) f ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f :=
  ⟨contMDiff_of_forall_comp_real, fun hf _ hg ↦ hg.comp hf⟩
end ManifoldDifferentialSpace

/-! ### 3. The category `Dfrn` of differential spaces -/

universe u v w

/-- The category `Dfrn` of Sikorski differential spaces and smooth maps. -/
structure Dfrn : Type (u + 1) where
  /-- Construct an object of `Dfrn` from a type with a `DifferentialSpace` instance. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The differential space structure on the carrier type. -/
  [str : DifferentialSpace carrier]
attribute [instance] Dfrn.str

namespace Dfrn
/-- Coercion of a `Dfrn` object to its underlying carrier type. -/
instance instCoeSort : CoeSort Dfrn.{u} (Type u) := ⟨Dfrn.carrier⟩
attribute [coe] Dfrn.carrier
@[simp] theorem coe_of (X : Type u) [DifferentialSpace X] : (of X : Type u) = X := rfl

@[simp] theorem of_carrier (X : Dfrn.{u}) : of X = X := rfl

/-- Morphisms in `Dfrn`, wrapping `DiffSmoothMap X Y`. -/
@[ext] structure Hom (X Y : Dfrn.{u}) where
  /-- Internal constructor wrapping a `DiffSmoothMap`. -/
  _mkInternal ::
  /-- The underlying bundled smooth map. -/
  hom' : DiffSmoothMap X Y

/-- Category structure on `Dfrn`. -/
instance instCategory : Category Dfrn.{u} where
  Hom X Y := Hom X Y
  id X := ⟨DiffSmoothMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `Dfrn` over `DiffSmoothMap`. -/
instance instConcreteCategory : ConcreteCategory.{u} Dfrn (fun X Y ↦ DiffSmoothMap X Y) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- Convert a morphism in `Dfrn` into a `DiffSmoothMap`. -/
abbrev Hom.hom {X Y : Dfrn.{u}} (f : Hom X Y) := ConcreteCategory.hom (C := Dfrn) f

/-- Typecheck a `DiffSmoothMap` as a morphism in `Dfrn`. -/
abbrev ofHom {X Y : Type u} [DifferentialSpace X] [DifferentialSpace Y] (f : DiffSmoothMap X Y) :
    of X ⟶ of Y := ConcreteCategory.ofHom (C := Dfrn) f

@[simp] theorem hom_id {X : Dfrn.{u}} : (𝟙 X : X ⟶ X).hom = DiffSmoothMap.id X := rfl

@[simp] theorem hom_comp {X Y Z : Dfrn.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext] theorem hom_ext {X Y : Dfrn.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g := Hom.ext hf

@[ext] theorem ext {X Y : Dfrn.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[simp] theorem ofHom_id {X : Type u} [DifferentialSpace X] :
    ofHom (DiffSmoothMap.id X) = 𝟙 (of X) := rfl

@[simp] theorem ofHom_comp {X Y Z : Type u} [DifferentialSpace X] [DifferentialSpace Y]
    [DifferentialSpace Z] (f : DiffSmoothMap X Y) (g : DiffSmoothMap Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

theorem ofHom_apply {X Y : Type u} [DifferentialSpace X] [DifferentialSpace Y]
    (f : DiffSmoothMap X Y) (x : X) : (ofHom f) x = f x := rfl

/-- Convert a `DiffEquiv X Y` into an isomorphism in `Dfrn`. -/
def isoOfDiffEquiv {X Y : Dfrn.{u}} (e : DiffEquiv X Y) : X ≅ Y where
  hom := ofHom e.toDiffSmoothMap
  inv := ofHom e.symm.toDiffSmoothMap
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

/-- Convert an isomorphism `X ≅ Y` in `Dfrn` into a `DiffEquiv X Y`. -/
def diffEquivOfIso {X Y : Dfrn.{u}} (e : X ≅ Y) : DiffEquiv X Y where
  toFun := e.hom
  invFun := e.inv
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y
  diffSmooth_toFun := e.hom.hom.diffSmooth
  diffSmooth_invFun := e.inv.hom.diffSmooth

section Limits
variable {J : Type v} [Category.{w} J] {F : J ⥤ Dfrn.{u}}
/-- The initial differential structure on `c.pt` for a cone `c` of `F ⋙ forget Dfrn`. -/
@[instance_reducible]
def coneDifferentialSpace (c : Cone (F ⋙ forget Dfrn)) : DifferentialSpace c.pt :=
  ⨅ j, @inducedDifferentialSpace c.pt (F.obj j) (F.obj j).str (c.π.app j)

/-- Lift a cone `c` for `F ⋙ forget Dfrn` to a cone for `F` with `coneDifferentialSpace c`. -/
def coneOfConeForget (c : Cone (F ⋙ forget Dfrn)) : Cone F where
  pt := @of c.pt (coneDifferentialSpace c)
  π :=
    { app j := @ofHom c.pt (F.obj j) (coneDifferentialSpace c) (F.obj j).str
        (@DiffSmoothMap.mk c.pt (F.obj j) (coneDifferentialSpace c) (F.obj j).str (c.π.app j)
          ((@le_inducedDifferentialSpace_iff c.pt (F.obj j) (F.obj j).str (c.π.app j)
            (coneDifferentialSpace c)).mp (iInf_le _ j)))
      naturality _ _ φ := ext fun x ↦ ConcreteCategory.congr_hom (c.π.naturality φ) x }

/-- A limit cone for `F ⋙ forget Dfrn` lifts to a limit cone for `F`. -/
def isLimitConeOfForget (c : Cone (F ⋙ forget Dfrn)) (hc : IsLimit c) :
    IsLimit (coneOfConeForget c) where
  lift s := @ofHom s.pt c.pt s.pt.str (coneDifferentialSpace c)
    (@DiffSmoothMap.mk s.pt c.pt s.pt.str (coneDifferentialSpace c)
      (hc.lift ((forget Dfrn).mapCone s))
      (by
        rw [← @coinducedDifferentialSpace_le_iff s.pt c.pt s.pt.str _ (coneDifferentialSpace c)]
        refine le_iInf fun j ↦ ?_
        rw [@le_inducedDifferentialSpace_iff c.pt (F.obj j) (F.obj j).str (c.π.app j)]
        have hfac : (c.π.app j : c.pt → F.obj j) ∘ hc.lift ((forget Dfrn).mapCone s) =
            s.π.app j := funext fun x ↦
          ConcreteCategory.congr_hom (hc.fac ((forget Dfrn).mapCone s) j) x
        intro g hg
        change @IsDFunc s.pt s.pt.str
          (g ∘ (c.π.app j : c.pt → F.obj j) ∘ hc.lift ((forget Dfrn).mapCone s))
        rw [hfac]; exact (s.π.app j).hom.diffSmooth g hg))
  fac s j := ext fun x ↦ ConcreteCategory.congr_hom (hc.fac ((forget Dfrn).mapCone s) j) x
  uniq s m hm := ext fun x ↦ ConcreteCategory.congr_hom
    (hc.uniq ((forget Dfrn).mapCone s) ((forget Dfrn).map m) fun j ↦
      congrArg (forget Dfrn).map (hm j)) x

/-- `Dfrn.{u}` has all limits of any `u`-small shape `J`. -/
instance instHasLimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasLimitsOfShape J Dfrn.{u} where
  has_limit F := ⟨⟨_, isLimitConeOfForget _ (limit.isLimit (F ⋙ forget Dfrn))⟩⟩

/-- `Dfrn.{u}` has all limits of size `(w, v)` whenever `UnivLE.{v, u}`. -/
instance instHasLimitsOfSize [UnivLE.{v, u}] : HasLimitsOfSize.{w, v} Dfrn.{u} where

/-- The category `Dfrn.{u}` is complete. -/
instance instHasLimits : HasLimits Dfrn.{u} := instHasLimitsOfSize.{u, u, u}

/-- `forget Dfrn` preserves all small limits. -/
instance instPreservesLimitsOfSize [UnivLE.{v, u}] :
    PreservesLimitsOfSize.{w, v} (forget Dfrn : Dfrn.{u} ⥤ Type u) where
  preservesLimitsOfShape :=
    { preservesLimit := fun {F} ↦
        preservesLimit_of_preserves_limit_cone
          (isLimitConeOfForget _ (limit.isLimit (F ⋙ forget Dfrn)))
          ((limit.isLimit (F ⋙ forget Dfrn)).ofIsoLimit (Cone.ext (Iso.refl _) fun _ ↦ rfl)) }

/-- `forget Dfrn` preserves all limits. -/
instance instPreservesLimits : PreservesLimits (forget Dfrn : Dfrn.{u} ⥤ Type u) :=
  instPreservesLimitsOfSize.{u, u, u}
end Limits

section Colimits
variable {J : Type v} [Category.{w} J] {F : J ⥤ Dfrn.{u}}
/-- The final differential structure on `c.pt` for a cocone `c` of `F ⋙ forget Dfrn`. -/
@[instance_reducible]
def coconeDifferentialSpace (c : Cocone (F ⋙ forget Dfrn)) : DifferentialSpace c.pt :=
  ⨆ j, @coinducedDifferentialSpace (F.obj j) c.pt (F.obj j).str (c.ι.app j)

/-- Lift a cocone `c` for `F ⋙ forget Dfrn` to a cocone for `F` with `coconeDifferentialSpace c`. -/
def coconeOfCoconeForget (c : Cocone (F ⋙ forget Dfrn)) : Cocone F where
  pt := @of c.pt (coconeDifferentialSpace c)
  ι :=
    { app j := @ofHom (F.obj j) c.pt (F.obj j).str (coconeDifferentialSpace c)
        (@DiffSmoothMap.mk (F.obj j) c.pt (F.obj j).str (coconeDifferentialSpace c) (c.ι.app j)
          ((@coinducedDifferentialSpace_le_iff (F.obj j) c.pt (F.obj j).str (c.ι.app j)
            (coconeDifferentialSpace c)).mp
            (le_iSup (fun k ↦ @coinducedDifferentialSpace (F.obj k) c.pt (F.obj k).str
              (c.ι.app k)) j)))
      naturality _ _ φ := ext fun x ↦ ConcreteCategory.congr_hom (c.ι.naturality φ) x }

/-- A colimit cocone for `F ⋙ forget Dfrn` lifts to a colimit cocone for `F`. -/
def isColimitCoconeOfForget (c : Cocone (F ⋙ forget Dfrn)) (hc : IsColimit c) :
    IsColimit (coconeOfCoconeForget c) where
  desc s := @ofHom c.pt s.pt (coconeDifferentialSpace c) s.pt.str
    (@DiffSmoothMap.mk c.pt s.pt (coconeDifferentialSpace c) s.pt.str
      (hc.desc ((forget Dfrn).mapCocone s))
      (fun g hg ↦ by
        rw [coconeDifferentialSpace, isDFunc_iSup_iff]; intro j
        rw [@isDFunc_coinducedDifferentialSpace_iff (F.obj j) c.pt (F.obj j).str (c.ι.app j)]
        have hfac : hc.desc ((forget Dfrn).mapCocone s) ∘ (c.ι.app j : F.obj j → c.pt) =
            s.ι.app j := funext fun x ↦
          ConcreteCategory.congr_hom (hc.fac ((forget Dfrn).mapCocone s) j) x
        rw [Function.comp_assoc, hfac]; exact (s.ι.app j).hom.diffSmooth g hg))
  fac s j := ext fun x ↦ ConcreteCategory.congr_hom (hc.fac ((forget Dfrn).mapCocone s) j) x
  uniq s m hm := ext fun x ↦ ConcreteCategory.congr_hom
    (hc.uniq ((forget Dfrn).mapCocone s) ((forget Dfrn).map m) fun j ↦
      congrArg (forget Dfrn).map (hm j)) x

/-- `Dfrn.{u}` has all colimits of any `u`-small shape `J`. -/
instance instHasColimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasColimitsOfShape J Dfrn.{u} where
  has_colimit F := ⟨⟨_, isColimitCoconeOfForget _ (colimit.isColimit (F ⋙ forget Dfrn))⟩⟩

/-- `Dfrn.{u}` has all colimits of size `(w, v)` whenever `UnivLE.{v, u}`. -/
instance instHasColimitsOfSize [UnivLE.{v, u}] : HasColimitsOfSize.{w, v} Dfrn.{u} where

/-- The category `Dfrn.{u}` is cocomplete. -/
instance instHasColimits : HasColimits Dfrn.{u} := instHasColimitsOfSize.{u, u, u}

/-- `forget Dfrn` preserves all small colimits. -/
instance instPreservesColimitsOfSize [UnivLE.{v, u}] :
    PreservesColimitsOfSize.{w, v} (forget Dfrn : Dfrn.{u} ⥤ Type u) where
  preservesColimitsOfShape :=
    { preservesColimit := fun {F} ↦
        preservesColimit_of_preserves_colimit_cocone
          (isColimitCoconeOfForget _ (colimit.isColimit (F ⋙ forget Dfrn)))
          ((colimit.isColimit (F ⋙ forget Dfrn)).ofIsoColimit
            (Cocone.ext (Iso.refl _) fun _ ↦ rfl)) }

/-- `forget Dfrn` preserves all colimits. -/
instance instPreservesColimits : PreservesColimits (forget Dfrn : Dfrn.{u} ⥤ Type u) :=
  instPreservesColimitsOfSize.{u, u, u}
end Colimits
end Dfrn

/-! ### 4. Adjoint functors `Φ : Dflg ⥤ Dfrn` and `Π : Dfrn ⥤ Dflg` and the `I`-topology -/

section AdjunctionPhiPi

/-- The differential space structure `Φ(X)` associated to a diffeological space `X`: its structure
functions are the diffeologically smooth functions `X → ℝ`. -/
@[instance_reducible]
def toDifferentialSpace (X : Type*) [DiffeologicalSpace X] : DifferentialSpace X where
  funcs := { f : X → ℝ | DSmooth f }
  comp_contDiff hf hG _ p hp :=
    (hG.comp (contDiff_pi.mpr fun i ↦ (hf i _ p hp).contDiff)).isPlot
  locality {f} hf _ p hp := by
    let tI : TopologicalSpace X :=
      ⨅ g ∈ { u : X → ℝ | DSmooth u }, TopologicalSpace.induced g inferInstance
    have hp_cont : Continuous[inferInstance, tI] p :=
      continuous_iInf_induced fun _ hg ↦ (hg _ p hp).contDiff.continuous
    refine isPlot_iff_contDiff.mpr (contDiff_iff_contDiffAt.mpr fun z ↦ ?_)
    obtain ⟨U, hU, hpzU, g, hg, hfg⟩ := hf (p z)
    exact ((hg _ p hp).contDiff.contDiffAt (x := z)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((@IsOpen.preimage _ _ inferInstance tI p hp_cont U hU).mem_nhds
        hpzU) fun _ hw ↦ hfg hw)

@[simp] theorem isDFunc_toDifferentialSpace_iff {X : Type*} [DiffeologicalSpace X] {f : X → ℝ} :
    @IsDFunc X (toDifferentialSpace X) f ↔ DSmooth f := Iff.rfl

/-- The diffeological space structure `Π(X)` associated to a differential space `X`: its `n`-plots
are maps `p : 𝔼ⁿ → X` whose composites with all structure functions are `C^∞`. -/
@[instance_reducible]
def toDiffeologicalSpace (X : Type*) [DifferentialSpace X] : DiffeologicalSpace X where
  plots n := { p : 𝔼ⁿ → X | ∀ f : X → ℝ, IsDFunc f → ContDiff ℝ ∞ (f ∘ p) }
  constant_plots _ _ _ := contDiff_const
  plot_reparam hp hg f hf := (hp f hf).comp hg
  locality {n p} hp f hf := contDiff_iff_contDiffAt.mpr fun z ↦ by
    obtain ⟨u, hu, hzu, h⟩ := hp z
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu z hzu
    let φ := OpenPartialHomeomorph.univBall z ε
    have htarget : φ.target = Metric.ball z ε := OpenPartialHomeomorph.univBall_target z hε
    have hφu : ∀ y : 𝔼ⁿ, φ y ∈ u := fun y ↦
      hball (htarget ▸ φ.map_source (by simp [φ, OpenPartialHomeomorph.univBall_source]))
    have hcomp : ContDiffOn ℝ ∞ ((f ∘ p ∘ φ) ∘ φ.symm) (Metric.ball z ε) :=
      (h hφu OpenPartialHomeomorph.contDiff_univBall f hf).contDiffOn.comp
        (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := z) (r := ε)) (mapsTo_univ _ _)
    have hmem : Metric.ball z ε ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)
    exact (hcomp.contDiffAt hmem).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hmem fun y hy ↦ by
        simp only [Function.comp_apply, φ.right_inv (htarget ▸ hy)])

@[simp] theorem isPlot_toDiffeologicalSpace_iff {X : Type*} [DifferentialSpace X] {n : ℕ}
    {p : 𝔼ⁿ → X} :
    @IsPlot X (toDiffeologicalSpace X) n p ↔ ∀ f : X → ℝ, IsDFunc f → ContDiff ℝ ∞ (f ∘ p) :=
  Iff.rfl

/-- `toDifferentialSpace` is monotone on diffeologies on `X`. -/
theorem toDifferentialSpace_mono {X : Type*} {d₁ d₂ : DiffeologicalSpace X} (h : d₁ ≤ d₂) :
    @toDifferentialSpace X d₁ ≤ @toDifferentialSpace X d₂ :=
  fun _ hf n p hp ↦ hf n p (DiffeologicalSpace.le_iff'.mp h n p hp)

/-- `toDiffeologicalSpace` is monotone on differential structures on `X`. -/
theorem toDiffeologicalSpace_mono {X : Type*} {F₁ F₂ : DifferentialSpace X} (h : F₁ ≤ F₂) :
    @toDiffeologicalSpace X F₁ ≤ @toDiffeologicalSpace X F₂ :=
  DiffeologicalSpace.le_iff'.mpr fun _ _ hp f hf ↦ hp f (h hf)

/-- Unit inequality of `Φ ⊣ Π`: `d ≤ Π(Φ(d))`. -/
theorem le_toDiffeologicalSpace_toDifferentialSpace (X : Type*) [d : DiffeologicalSpace X] :
    d ≤ @toDiffeologicalSpace X (@toDifferentialSpace X d) :=
  DiffeologicalSpace.le_iff'.mpr fun n p hp _ hf ↦ (hf n p hp).contDiff

/-- Counit inequality of `Φ ⊣ Π`: `Φ(Π(F)) ≤ F`. -/
theorem toDifferentialSpace_toDiffeologicalSpace_le (X : Type*) [F : DifferentialSpace X] :
    @toDifferentialSpace X (@toDiffeologicalSpace X F) ≤ F :=
  fun f hf _ _ hp ↦ (hp f hf).isPlot

/-- Galois connection on a fixed carrier `X`: `Φ(d) ≤ F ↔ d ≤ Π(F)`. -/
theorem toDifferentialSpace_le_iff (X : Type*) [d : DiffeologicalSpace X]
    [F : DifferentialSpace X] :
    @toDifferentialSpace X d ≤ F ↔ d ≤ @toDiffeologicalSpace X F :=
  ⟨fun h ↦ (le_toDiffeologicalSpace_toDifferentialSpace X).trans (toDiffeologicalSpace_mono h),
   fun h ↦ (toDifferentialSpace_mono h).trans (toDifferentialSpace_toDiffeologicalSpace_le X)⟩

/-- Every `DSmooth` map is `DiffSmooth` between `Φ(X)` and `Φ(Y)`. -/
theorem DSmooth.diffSmooth_toDifferentialSpace {X Y : Type*} [DiffeologicalSpace X]
    [DiffeologicalSpace Y] {f : X → Y} (hf : DSmooth f) :
    @DiffSmooth X Y (toDifferentialSpace X) (toDifferentialSpace Y) f := fun _ hg ↦ hg.comp hf

/-- Every `DiffSmooth` map is `DSmooth` between `Π(X)` and `Π(Y)`. -/
theorem DiffSmooth.dSmooth_toDiffeologicalSpace {X Y : Type*} [DifferentialSpace X]
    [DifferentialSpace Y] {f : X → Y} (hf : DiffSmooth f) :
    @DSmooth X Y (toDiffeologicalSpace X) (toDiffeologicalSpace Y) f :=
  fun _ _ hp g hg ↦ hp (g ∘ f) (hf g hg)

/-- Adjunction Hom-set bijection on functions: `f : Φ(X) → Y` is `DiffSmooth` iff `f : X → Π(Y)` is
`DSmooth`. -/
theorem diffSmooth_toDifferentialSpace_iff {X Y : Type*} [DiffeologicalSpace X]
    [DifferentialSpace Y] {f : X → Y} :
    @DiffSmooth X Y (toDifferentialSpace X) _ f ↔ @DSmooth X Y _ (toDiffeologicalSpace Y) f :=
  ⟨fun hf n p hp g hg ↦ (hf g hg n p hp).contDiff,
   fun hf g hg n p hp ↦ (hf n p hp g hg).isPlot⟩

/-- The functor `Φ : Dflg.{u} ⥤ Dfrn.{u}`. -/
def dflgToDfrn : Dflg.{u} ⥤ Dfrn.{u} where
  obj X := @Dfrn.of X (@toDifferentialSpace X X.str)
  map {X Y} f := @Dfrn.ofHom X Y (@toDifferentialSpace X X.str) (@toDifferentialSpace Y Y.str)
    (@DiffSmoothMap.mk X Y (@toDifferentialSpace X X.str) (@toDifferentialSpace Y Y.str)
      f.hom f.hom.dSmooth.diffSmooth_toDifferentialSpace)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `Π : Dfrn.{u} ⥤ Dflg.{u}`. -/
def dfrnToDflg : Dfrn.{u} ⥤ Dflg.{u} where
  obj X := @Dflg.of X (@toDiffeologicalSpace X X.str)
  map {X Y} f := @Dflg.ofHom X Y (@toDiffeologicalSpace X X.str) (@toDiffeologicalSpace Y Y.str)
    (@DSmoothMap.mk X Y (@toDiffeologicalSpace X X.str) (@toDiffeologicalSpace Y Y.str)
      f.hom f.hom.diffSmooth.dSmooth_toDiffeologicalSpace)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The adjunction `Φ ⊣ Π` (`dflgToDfrn ⊣ dfrnToDflg`) between `Dflg` and `Dfrn`. -/
def dflgDfrnAdjunction : dflgToDfrn.{u} ⊣ dfrnToDflg.{u} where
  unit :=
    { app X := @Dflg.ofHom X X X.str (@toDiffeologicalSpace X (@toDifferentialSpace X X.str))
        (@DSmoothMap.mk X X X.str (@toDiffeologicalSpace X (@toDifferentialSpace X X.str))
          _root_.id (fun _ _ hp _ hf ↦ (hf _ _ hp).contDiff))
      naturality _ _ _ := Dflg.ext fun _ ↦ rfl }
  counit :=
    { app Y := @Dfrn.ofHom Y Y (@toDifferentialSpace Y (@toDiffeologicalSpace Y Y.str)) Y.str
        (@DiffSmoothMap.mk Y Y (@toDifferentialSpace Y (@toDiffeologicalSpace Y Y.str)) Y.str
          _root_.id (fun f hf _ _ hp ↦ (hp f hf).isPlot))
      naturality _ _ _ := Dfrn.ext fun _ ↦ rfl }
  left_triangle_components _ := Dfrn.ext fun _ ↦ rfl
  right_triangle_components _ := Dflg.ext fun _ ↦ rfl

/-- The `I`-topology of a diffeological space `X`, defined as the `I`-topology of `Φ(X)`. -/
@[instance_reducible]
def dflgITopology (X : Type*) [DiffeologicalSpace X] : TopologicalSpace X :=
  @iTopology X (toDifferentialSpace X)

theorem dflgITopology_def (X : Type*) [DiffeologicalSpace X] :
    dflgITopology X = @iTopology X (toDifferentialSpace X) := rfl

/-- The `D`-topology of any diffeological space `X` is finer than or equal to its `I`-topology
(every `I`-open set of `X` is `D`-open). -/
theorem dTopology_le_dflgITopology (X : Type*) [DiffeologicalSpace X] :
    (dTopology : TopologicalSpace X) ≤ dflgITopology X :=
  dTopology_le_iff_forall_isPlot_continuous.mpr fun _ p hp ↦
    continuous_iInf_induced fun _ hf ↦ (hf _ p hp).contDiff.continuous

/-- Every diffeological space `X` is strongly smoothly regular for its `I`-topology. -/
theorem exists_dSmooth_bump_of_isOpen_dflgITopology {X : Type*} [DiffeologicalSpace X]
    {x : X} {U : Set X} (hU : IsOpen[dflgITopology X] U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen[dflgITopology X] V ∧ x ∈ V ∧ ∃ φ : X → ℝ, DSmooth φ ∧
      (∀ y ∈ V, φ y = 1) ∧ (∀ y ∉ U, φ y = 0) :=
  @exists_isDFunc_bump_of_isOpen_iTopology X (toDifferentialSpace X) x U hU hxU
end AdjunctionPhiPi

/-! ### 5. Reflexivity, full subcategories `DflgRefl ≌ DfrnRefl`, and Frölicher spaces -/

section ReflexivityAndFrolicher

/-- A diffeological space `(X, d)` is *reflexive* if `d = Π(Φ(d))`. -/
class IsReflexiveDiffeology (X : Type*) [d : DiffeologicalSpace X] : Prop where
  /-- The diffeology equals `Π(Φ(d))`. -/
  eq_piPhi : d = @toDiffeologicalSpace X (@toDifferentialSpace X d)

@[simp, grind =] theorem isReflexiveDiffeology_iff {X : Type*} [d : DiffeologicalSpace X] :
    IsReflexiveDiffeology X ↔ d = @toDiffeologicalSpace X (@toDifferentialSpace X d) :=
  ⟨fun h ↦ h.eq_piPhi, fun h ↦ ⟨h⟩⟩

/-- Plot characterization of reflexivity for a diffeological space `X`. -/
theorem isReflexiveDiffeology_iff_forall_isPlot {X : Type*} [d : DiffeologicalSpace X] :
    IsReflexiveDiffeology X ↔
      ∀ (n : ℕ) (p : 𝔼ⁿ → X), (∀ f : X → ℝ, DSmooth f → ContDiff ℝ ∞ (f ∘ p)) → IsPlot p := by
  rw [isReflexiveDiffeology_iff]
  refine ⟨fun h n p hp ↦ ?_, fun h ↦ le_antisymm (le_toDiffeologicalSpace_toDifferentialSpace X)
    (DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ h n p hp)⟩
  rw [h]; exact hp

/-- Stability of reflexivity on diffeological spaces (`ΠΦΠ = Π`). -/
theorem isReflexiveDiffeology_toDiffeologicalSpace (X : Type*) [F : DifferentialSpace X] :
    @IsReflexiveDiffeology X (toDiffeologicalSpace X) :=
  @IsReflexiveDiffeology.mk X (toDiffeologicalSpace X) (le_antisymm
    (@le_toDiffeologicalSpace_toDifferentialSpace X (toDiffeologicalSpace X))
    (toDiffeologicalSpace_mono (toDifferentialSpace_toDiffeologicalSpace_le X)))

/-- Reflexivity of diffeological spaces is preserved by diffeomorphisms. -/
theorem IsReflexiveDiffeology.of_dDiffeomorph {X Y : Type*} [DiffeologicalSpace X]
    [DiffeologicalSpace Y] [IsReflexiveDiffeology X] (e : X ≃ᵈ Y) : IsReflexiveDiffeology Y :=
  isReflexiveDiffeology_iff_forall_isPlot.mpr fun n p hp ↦ by
    have hcomp : IsPlot (e.symm ∘ p) :=
      isReflexiveDiffeology_iff_forall_isPlot.mp inferInstance n (e.symm ∘ p) fun f hf ↦ by
        simpa only [Function.comp_assoc] using hp (f ∘ e.symm) (hf.comp e.symm.dSmooth)
    exact (funext fun z ↦ e.apply_symm_apply (p z) : e ∘ e.symm ∘ p = p) ▸ e.dSmooth n _ hcomp

/-- Reflexivity of diffeological spaces transfers across diffeomorphisms. -/
theorem isReflexiveDiffeology_congr {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
    (e : X ≃ᵈ Y) : IsReflexiveDiffeology X ↔ IsReflexiveDiffeology Y :=
  ⟨fun _ ↦ IsReflexiveDiffeology.of_dDiffeomorph e,
   fun _ ↦ IsReflexiveDiffeology.of_dDiffeomorph e.symm⟩

/-- A differential space `(X, F)` is *reflexive* if `F = Φ(Π(F))`. -/
class IsReflexiveDifferentialSpace (X : Type*) [F : DifferentialSpace X] : Prop where
  /-- The differential structure equals `Φ(Π(F))`. -/
  eq_phiPi : F = @toDifferentialSpace X (@toDiffeologicalSpace X F)

@[simp, grind =] theorem isReflexiveDifferentialSpace_iff {X : Type*} [F : DifferentialSpace X] :
    IsReflexiveDifferentialSpace X ↔ F = @toDifferentialSpace X (@toDiffeologicalSpace X F) :=
  ⟨fun h ↦ h.eq_phiPi, fun h ↦ ⟨h⟩⟩

/-- Function characterization of reflexivity for a differential space `X`. -/
theorem isReflexiveDifferentialSpace_iff_forall_isDFunc {X : Type*} [F : DifferentialSpace X] :
    IsReflexiveDifferentialSpace X ↔
      ∀ f : X → ℝ,
        (∀ (n : ℕ) (p : 𝔼ⁿ → X),
          (∀ g : X → ℝ, IsDFunc g → ContDiff ℝ ∞ (g ∘ p)) → ContDiff ℝ ∞ (f ∘ p)) →
        IsDFunc f := by
  rw [isReflexiveDifferentialSpace_iff]
  refine ⟨fun h f hf ↦ ?_, fun h ↦ le_antisymm ?_ (toDifferentialSpace_toDiffeologicalSpace_le X)⟩
  · rw [h]; exact fun n p hp ↦ (hf n p hp).isPlot
  · intro f hf; exact h f fun n p hp ↦ (hf n p hp).contDiff

/-- Stability of reflexivity on differential spaces (`ΦΠΦ = Φ`). -/
theorem isReflexiveDifferentialSpace_toDifferentialSpace (X : Type*) [d : DiffeologicalSpace X] :
    @IsReflexiveDifferentialSpace X (toDifferentialSpace X) :=
  @IsReflexiveDifferentialSpace.mk X (toDifferentialSpace X) (le_antisymm
    (toDifferentialSpace_mono (le_toDiffeologicalSpace_toDifferentialSpace X))
    (@toDifferentialSpace_toDiffeologicalSpace_le X (toDifferentialSpace X)))

/-- Reflexivity of differential spaces is preserved by `DiffEquiv`. -/
theorem IsReflexiveDifferentialSpace.of_diffEquiv {X Y : Type*} [DifferentialSpace X]
    [DifferentialSpace Y] [IsReflexiveDifferentialSpace X] (e : DiffEquiv X Y) :
    IsReflexiveDifferentialSpace Y :=
  isReflexiveDifferentialSpace_iff_forall_isDFunc.mpr fun f hf ↦ by
    have hcomp : IsDFunc (f ∘ e) :=
      isReflexiveDifferentialSpace_iff_forall_isDFunc.mp inferInstance (f ∘ e) fun n p hp ↦ by
        simpa only [Function.comp_assoc] using
          hf n (e ∘ p) fun g hg ↦ hp (g ∘ e) (e.diffSmooth_toFun g hg)
    exact (funext fun y ↦ congrArg f (e.apply_symm_apply y) : (f ∘ e) ∘ e.symm = f) ▸
      e.diffSmooth_invFun (f ∘ e) hcomp

/-- Reflexivity of differential spaces transfers across `DiffEquiv`. -/
theorem isReflexiveDifferentialSpace_congr {X Y : Type*} [DifferentialSpace X]
    [DifferentialSpace Y] (e : DiffEquiv X Y) :
    IsReflexiveDifferentialSpace X ↔ IsReflexiveDifferentialSpace Y :=
  ⟨fun _ ↦ IsReflexiveDifferentialSpace.of_diffEquiv e,
   fun _ ↦ IsReflexiveDifferentialSpace.of_diffEquiv e.symm⟩

/-- Object property picking out reflexive diffeological spaces in `Dflg.{u}`. -/
def isReflexiveDflgProperty : ObjectProperty Dflg.{u} := fun X ↦ IsReflexiveDiffeology X

/-- The full subcategory `DflgRefl.{u}` of reflexive diffeological spaces. -/
abbrev DflgRefl : Type (u + 1) := isReflexiveDflgProperty.{u}.FullSubcategory

/-- Object property picking out reflexive differential spaces in `Dfrn.{u}`. -/
def isReflexiveDfrnProperty : ObjectProperty Dfrn.{u} := fun X ↦ IsReflexiveDifferentialSpace X

/-- The full subcategory `DfrnRefl.{u}` of reflexive differential spaces. -/
abbrev DfrnRefl : Type (u + 1) := isReflexiveDfrnProperty.{u}.FullSubcategory

/-- Restriction of `Φ` to the full subcategories of reflexive spaces. -/
def dflgReflToDfrnRefl : DflgRefl.{u} ⥤ DfrnRefl.{u} where
  obj X := ⟨dflgToDfrn.obj X.obj, isReflexiveDifferentialSpace_toDifferentialSpace X.obj⟩
  map f := ObjectProperty.homMk (dflgToDfrn.map f.hom)
  map_id _ := ObjectProperty.hom_ext _ (Dfrn.ext fun _ ↦ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Dfrn.ext fun _ ↦ rfl)

/-- Restriction of `Π` to the full subcategories of reflexive spaces. -/
def dfrnReflToDflgRefl : DfrnRefl.{u} ⥤ DflgRefl.{u} where
  obj Y := ⟨dfrnToDflg.obj Y.obj, isReflexiveDiffeology_toDiffeologicalSpace Y.obj⟩
  map g := ObjectProperty.homMk (dfrnToDflg.map g.hom)
  map_id _ := ObjectProperty.hom_ext _ (Dflg.ext fun _ ↦ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Dflg.ext fun _ ↦ rfl)

/-- The categorical equivalence `DflgRefl ≌ DfrnRefl` induced by `Φ` and `Π`. -/
def dflgReflEquivDfrnRefl : DflgRefl.{u} ≌ DfrnRefl.{u} where
  functor := dflgReflToDfrnRefl
  inverse := dfrnReflToDflgRefl
  unitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _
      { hom := dflgDfrnAdjunction.unit.app X.obj
        inv := @Dflg.ofHom X.obj X.obj
          (@toDiffeologicalSpace X.obj (@toDifferentialSpace X.obj X.obj.str)) X.obj.str
          (@DSmoothMap.mk X.obj X.obj
            (@toDiffeologicalSpace X.obj (@toDifferentialSpace X.obj X.obj.str)) X.obj.str
            _root_.id (fun _ _ hp ↦ by have h := X.property.eq_piPhi; rw [h]; exact hp))
        hom_inv_id := Dflg.ext fun _ ↦ rfl
        inv_hom_id := Dflg.ext fun _ ↦ rfl })
    (fun _ ↦ ObjectProperty.hom_ext _ (Dflg.ext fun _ ↦ rfl))
  counitIso := NatIso.ofComponents
    (fun Y ↦ ObjectProperty.isoMk _
      { hom := dflgDfrnAdjunction.counit.app Y.obj
        inv := @Dfrn.ofHom Y.obj Y.obj Y.obj.str
          (@toDifferentialSpace Y.obj (@toDiffeologicalSpace Y.obj Y.obj.str))
          (@DiffSmoothMap.mk Y.obj Y.obj Y.obj.str
            (@toDifferentialSpace Y.obj (@toDiffeologicalSpace Y.obj Y.obj.str))
            _root_.id (fun _ hf ↦ by have h := Y.property.eq_phiPi; rw [h]; exact hf))
        hom_inv_id := Dfrn.ext fun _ ↦ rfl
        inv_hom_id := Dfrn.ext fun _ ↦ rfl })
    (fun _ ↦ ObjectProperty.hom_ext _ (Dfrn.ext fun _ ↦ rfl))
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (Dfrn.ext fun _ ↦ rfl)

/-- A Frölicher space structure on `X`: mutually determining sets of smooth curves `ℝ → X` and
smooth real-valued functions `X → ℝ`. -/
class FrolicherSpace (X : Type*) where
  /-- Smooth curves `ℝ → X`. -/
  curves : Set (ℝ → X)
  /-- Smooth structure functions `X → ℝ`. -/
  funcs : Set (X → ℝ)
  /-- A curve is smooth iff its composite with every structure function is `C^∞`. -/
  mem_curves_iff {c : ℝ → X} : c ∈ curves ↔ ∀ f ∈ funcs, ContDiff ℝ ∞ (f ∘ c)
  /-- A function is smooth iff its composite with every smooth curve is `C^∞`. -/
  mem_funcs_iff {f : X → ℝ} : f ∈ funcs ↔ ∀ c ∈ curves, ContDiff ℝ ∞ (f ∘ c)

/-- Two Frölicher space structures on `X` are equal if they have the same structure functions. -/
theorem FrolicherSpace.ext_funcs {X : Type*} {F₁ F₂ : FrolicherSpace X}
    (h : F₁.funcs = F₂.funcs) : F₁ = F₂ := by
  have hc : F₁.curves = F₂.curves := Set.ext fun _ ↦ by
    rw [F₁.mem_curves_iff, F₂.mem_curves_iff, h]
  cases F₁; cases F₂; cases hc; cases h; rfl

/-- Two Frölicher space structures on `X` are equal if they have the same smooth curves. -/
theorem FrolicherSpace.ext_curves {X : Type*} {F₁ F₂ : FrolicherSpace X}
    (h : F₁.curves = F₂.curves) : F₁ = F₂ :=
  FrolicherSpace.ext_funcs (Set.ext fun _ ↦ by rw [F₁.mem_funcs_iff, F₂.mem_funcs_iff, h])

/-- Predicate asserting that `c : ℝ → X` is a smooth curve of the Frölicher space `X`. -/
def IsFrolCurve {X : Type*} [F : FrolicherSpace X] (c : ℝ → X) : Prop := c ∈ F.curves

theorem isFrolCurve_def {X : Type*} [F : FrolicherSpace X] (c : ℝ → X) :
    IsFrolCurve c ↔ c ∈ F.curves := Iff.rfl

/-- Predicate asserting that `f : X → ℝ` is a smooth function of the Frölicher space `X`. -/
def IsFrolFunc {X : Type*} [F : FrolicherSpace X] (f : X → ℝ) : Prop := f ∈ F.funcs

theorem isFrolFunc_def {X : Type*} [F : FrolicherSpace X] (f : X → ℝ) :
    IsFrolFunc f ↔ f ∈ F.funcs := Iff.rfl

/-- Smoothness of a map `f : X → Y` between Frölicher spaces. -/
def FrolSmooth {X Y : Type*} [FrolicherSpace X] [FrolicherSpace Y] (f : X → Y) : Prop :=
  ∀ g : Y → ℝ, IsFrolFunc g → IsFrolFunc (g ∘ f)

theorem frolSmooth_def {X Y : Type*} [FrolicherSpace X] [FrolicherSpace Y] (f : X → Y) :
    FrolSmooth f ↔ ∀ g : Y → ℝ, IsFrolFunc g → IsFrolFunc (g ∘ f) := Iff.rfl

/-- Smoothness between Frölicher spaces in terms of composites `g ∘ f ∘ c`. -/
theorem frolSmooth_iff_comp {X Y : Type*} [FX : FrolicherSpace X] [FY : FrolicherSpace Y]
    {f : X → Y} :
    FrolSmooth f ↔ ∀ c : ℝ → X, IsFrolCurve c → ∀ g : Y → ℝ, IsFrolFunc g →
      ContDiff ℝ ∞ (g ∘ f ∘ c) :=
  ⟨fun hf c hc g hg ↦ FX.mem_funcs_iff.mp (hf g hg) c hc,
   fun hf g hg ↦ FX.mem_funcs_iff.mpr fun c hc ↦ hf c hc g hg⟩

/-- Smoothness between Frölicher spaces in terms of pushing forward smooth curves. -/
theorem frolSmooth_iff_curves {X Y : Type*} [FX : FrolicherSpace X] [FY : FrolicherSpace Y]
    {f : X → Y} : FrolSmooth f ↔ ∀ c : ℝ → X, IsFrolCurve c → IsFrolCurve (f ∘ c) := by
  rw [frolSmooth_iff_comp]
  exact ⟨fun h c hc ↦ FY.mem_curves_iff.mpr fun g hg ↦ h c hc g hg,
    fun h c hc g hg ↦ FY.mem_curves_iff.mp (h c hc) g hg⟩

/-- Bundled smooth maps between Frölicher spaces. -/
structure FrolSmoothMap (X Y : Type*) [FrolicherSpace X] [FrolicherSpace Y] where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Frölicher smoothness of `toFun`. -/
  frolSmooth_toFun : FrolSmooth toFun
namespace FrolSmoothMap
variable {X Y Z : Type*} [FrolicherSpace X] [FrolicherSpace Y] [FrolicherSpace Z]
/-- Coercion of a `FrolSmoothMap` to its underlying function. -/
instance instFunLike : FunLike (FrolSmoothMap X Y) X Y where
  coe f := f.toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[ext] theorem ext {f g : FrolSmoothMap X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem coe_mk (f : X → Y) (hf : FrolSmooth f) :
    ⇑(⟨f, hf⟩ : FrolSmoothMap X Y) = f := rfl

variable (X) in
/-- Identity bundled smooth map on a Frölicher space. -/
protected def id : FrolSmoothMap X X := ⟨_root_.id, fun _ hg ↦ hg⟩

@[simp, grind =] theorem id_apply (x : X) : FrolSmoothMap.id X x = x := rfl

/-- Composition of bundled smooth maps between Frölicher spaces. -/
def comp (g : FrolSmoothMap Y Z) (f : FrolSmoothMap X Y) : FrolSmoothMap X Z :=
  ⟨g ∘ f, fun h hh ↦ f.frolSmooth_toFun (h ∘ g) (g.frolSmooth_toFun h hh)⟩

@[simp, grind =] theorem comp_apply (g : FrolSmoothMap Y Z) (f : FrolSmoothMap X Y) (x : X) :
    g.comp f x = g (f x) := rfl
end FrolSmoothMap

/-- The category `Frol.{u}` of Frölicher spaces and smooth maps. -/
structure Frol : Type (u + 1) where
  /-- Construct an object of `Frol` from a type with a `FrolicherSpace` instance. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The Frölicher space structure on the carrier type. -/
  [str : FrolicherSpace carrier]
attribute [instance] Frol.str
namespace Frol
/-- Coercion of a `Frol` object to its underlying carrier type. -/
instance instCoeSort : CoeSort Frol.{u} (Type u) := ⟨Frol.carrier⟩
attribute [coe] Frol.carrier
/-- Morphisms in `Frol`, wrapping `FrolSmoothMap`. -/
@[ext] structure Hom (X Y : Frol.{u}) where
  /-- Internal constructor wrapping a `FrolSmoothMap`. -/
  _mkInternal ::
  /-- The underlying bundled Frölicher smooth map. -/
  hom' : FrolSmoothMap X Y

/-- Category structure on `Frol.{u}`. -/
instance instCategory : Category Frol.{u} where
  Hom X Y := Hom X Y
  id X := ⟨FrolSmoothMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `Frol.{u}` over `FrolSmoothMap`. -/
instance instConcreteCategory : ConcreteCategory.{u} Frol (fun X Y ↦ FrolSmoothMap X Y) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- Convert a morphism in `Frol` into a `FrolSmoothMap`. -/
abbrev Hom.hom {X Y : Frol.{u}} (f : Hom X Y) := ConcreteCategory.hom (C := Frol) f

/-- Typecheck a `FrolSmoothMap` as a morphism in `Frol`. -/
abbrev ofHom {X Y : Type u} [FrolicherSpace X] [FrolicherSpace Y] (f : FrolSmoothMap X Y) :
    of X ⟶ of Y := ConcreteCategory.ofHom (C := Frol) f

@[ext] theorem ext {X Y : Frol.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w
end Frol

/-- The canonical Sikorski differential space structure on a Frölicher space. -/
@[instance_reducible]
def FrolicherSpace.toDifferentialSpace (X : Type*) [F : FrolicherSpace X] :
    DifferentialSpace X where
  funcs := F.funcs
  comp_contDiff hf hG := F.mem_funcs_iff.mpr fun c hc ↦
    hG.comp (contDiff_pi.mpr fun i ↦ F.mem_funcs_iff.mp (hf i) c hc)
  locality {f} hf := F.mem_funcs_iff.mpr fun c hc ↦ contDiff_iff_contDiffAt.mpr fun t ↦ by
    let tI : TopologicalSpace X := ⨅ g ∈ F.funcs, TopologicalSpace.induced g inferInstance
    have hc_cont : Continuous[inferInstance, tI] c :=
      continuous_iInf_induced fun g hg ↦ (F.mem_curves_iff.mp hc g hg).continuous
    obtain ⟨U, hU, hctU, g, hg, hfg⟩ := hf (c t)
    exact (F.mem_curves_iff.mp hc g hg).contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem
        ((@IsOpen.preimage _ _ inferInstance tI c hc_cont U hU).mem_nhds hctU)
        fun _ hs ↦ hfg hs)

/-- The Sikorski differential space of any Frölicher space is reflexive. -/
theorem isReflexiveDifferentialSpace_of_frolicher (X : Type*) [F : FrolicherSpace X] :
    @IsReflexiveDifferentialSpace X (FrolicherSpace.toDifferentialSpace X) :=
  (@isReflexiveDifferentialSpace_iff_forall_isDFunc X (FrolicherSpace.toDifferentialSpace X)).mpr
    fun f hf ↦ F.mem_funcs_iff.mpr fun c hc ↦ by
      let p : 𝔼¹ → X := c ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      have hp : ContDiff ℝ ∞ (f ∘ p) := hf 1 p fun g hg ↦
        (F.mem_curves_iff.mp hc g hg).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
      let s : ℝ → 𝔼¹ := fun t ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      exact (funext fun t ↦ by simp [p, s] : (f ∘ p) ∘ s = f ∘ c) ▸
        hp.comp (contDiff_id.smul contDiff_const)

/-- The canonical functor `Frol.{u} ⥤ DfrnRefl.{u}`. -/
def frolToDfrnRefl : Frol.{u} ⥤ DfrnRefl.{u} where
  obj X := ⟨@Dfrn.of X (@FrolicherSpace.toDifferentialSpace X X.str),
    isReflexiveDifferentialSpace_of_frolicher X⟩
  map {X Y} f := ObjectProperty.homMk
    (@Dfrn.ofHom X Y (@FrolicherSpace.toDifferentialSpace X X.str)
      (@FrolicherSpace.toDifferentialSpace Y Y.str)
      (@DiffSmoothMap.mk X Y (@FrolicherSpace.toDifferentialSpace X X.str)
        (@FrolicherSpace.toDifferentialSpace Y Y.str) f.hom.toFun f.hom.frolSmooth_toFun))
  map_id _ := ObjectProperty.hom_ext _ (Dfrn.ext fun _ ↦ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Dfrn.ext fun _ ↦ rfl)

/-- The embedding `frolToDfrnRefl : Frol.{u} ⥤ DfrnRefl.{u}` is fully faithful. -/
def frolToDfrnReflFullyFaithful : frolToDfrnRefl.{u}.FullyFaithful where
  preimage {X Y} g := @Frol.ofHom X Y X.str Y.str
    (@FrolSmoothMap.mk X Y X.str Y.str g.hom.hom.toFun g.hom.hom.diffSmooth_toFun)
  map_preimage _ := ObjectProperty.hom_ext _ (Dfrn.ext fun _ ↦ rfl)
  preimage_map _ := Frol.ext fun _ ↦ rfl
end ReflexivityAndFrolicher

/-! ### 6. Permanence of reflexivity and non-vacuity witnesses -/

section Permanence

/-- Every finite-dimensional Hausdorff smooth manifold with a manifold-compatible diffeology is
reflexive. -/
theorem isReflexiveDiffeology_manifold (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [DiffeologicalSpace M]
    [TauCeti.IsContMDiffCompatible E M] : IsReflexiveDiffeology M :=
  isReflexiveDiffeology_iff_forall_isPlot.mpr fun _ _ hp ↦
    TauCeti.isPlot_iff_contMDiff.mpr <|
      contMDiff_of_forall_comp_real fun g hg ↦ (hp g hg.dSmooth).contMDiff

/-- Every finite-dimensional smooth-compatible real normed space is reflexive. -/
theorem isReflexiveDiffeology_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DiffeologicalSpace E] [IsContDiffCompatible E] :
    IsReflexiveDiffeology E := isReflexiveDiffeology_manifold E E

/-- `ℝ` with its standard smooth diffeology is reflexive. -/
instance instIsReflexiveDiffeologyReal : IsReflexiveDiffeology ℝ :=
  isReflexiveDiffeology_normedSpace ℝ

/-- Every Euclidean space `𝔼ⁿ` with its standard smooth diffeology is reflexive. -/
instance instIsReflexiveDiffeologyEuclideanSpace (n : ℕ) : IsReflexiveDiffeology 𝔼ⁿ :=
  isReflexiveDiffeology_normedSpace 𝔼ⁿ

/-- Any infimum of diffeologies induced from reflexive spaces is reflexive. -/
theorem isReflexiveDiffeology_iInf_induced {ι Y : Type*} {X : ι → Type*}
    [∀ i, DiffeologicalSpace (X i)] [∀ i, IsReflexiveDiffeology (X i)] (f : ∀ i, Y → X i) :
    @IsReflexiveDiffeology Y (⨅ i, inducedDiffeology (f i)) := by
  let : DiffeologicalSpace Y := ⨅ i, inducedDiffeology (f i)
  refine isReflexiveDiffeology_iff_forall_isPlot.mpr fun n p hp ↦ ?_
  rw [DiffeologicalSpace.isPlot_iInf_iff]; intro i
  rw [isPlot_inducedDiffeology_iff]
  have hf_smooth : DSmooth (f i) :=
    (le_inducedDiffeology_iff (f i)).mp (iInf_le (fun j ↦ inducedDiffeology (f j)) i)
  exact isReflexiveDiffeology_iff_forall_isPlot.mp inferInstance n (f i ∘ p) fun g hg ↦ by
    simpa only [Function.comp_assoc] using hp (g ∘ f i) (hg.comp hf_smooth)

/-- The diffeology induced along any map into a reflexive space is reflexive. -/
theorem isReflexiveDiffeology_induced {X Y : Type*} [DiffeologicalSpace X]
    [IsReflexiveDiffeology X] (f : Y → X) : @IsReflexiveDiffeology Y (inducedDiffeology f) := by
  have heq : inducedDiffeology f = ⨅ _ : Unit, inducedDiffeology f := by simp
  rw [heq]; exact isReflexiveDiffeology_iInf_induced (fun _ : Unit ↦ f)

/-- Every subspace of a reflexive diffeological space is reflexive. -/
instance isReflexiveDiffeology_subtype {X : Type*} [DiffeologicalSpace X]
    [IsReflexiveDiffeology X] (P : X → Prop) : IsReflexiveDiffeology (Subtype P) :=
  isReflexiveDiffeology_induced (Subtype.val : Subtype P → X)

/-- Any indexed product of reflexive diffeological spaces is reflexive. -/
instance isReflexiveDiffeology_pi {ι : Type*} {X : ι → Type*} [∀ i, DiffeologicalSpace (X i)]
    [∀ i, IsReflexiveDiffeology (X i)] : IsReflexiveDiffeology (∀ i, X i) := by
  rw [isReflexiveDiffeology_iff, pi_eq_iInf_induced]
  exact (isReflexiveDiffeology_iInf_induced (fun i ↦ (Function.eval i : (∀ j, X j) → X i))).eq_piPhi

/-- Binary products of reflexive diffeological spaces are reflexive. -/
instance isReflexiveDiffeology_prod {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
    [IsReflexiveDiffeology X] [IsReflexiveDiffeology Y] : IsReflexiveDiffeology (X × Y) := by
  refine isReflexiveDiffeology_iff_forall_isPlot.mpr fun n p hp ↦ isPlot_prod_iff.mpr ⟨?_, ?_⟩
  · exact isReflexiveDiffeology_iff_forall_isPlot.mp inferInstance n (Prod.fst ∘ p) fun g hg ↦ by
      simpa only [Function.comp_assoc] using hp (g ∘ Prod.fst) (hg.comp dSmooth_fst)
  · exact isReflexiveDiffeology_iff_forall_isPlot.mp inferInstance n (Prod.snd ∘ p) fun g hg ↦ by
      simpa only [Function.comp_assoc] using hp (g ∘ Prod.snd) (hg.comp dSmooth_snd)

/-- Any limit in `Dflg.{u}` of a diagram of reflexive diffeological spaces is reflexive. -/
theorem isReflexiveDiffeology_limit {J : Type v} [Category.{w} J] [UnivLE.{v, u}]
    {F : J ⥤ Dflg.{u}} (hF : ∀ j, IsReflexiveDiffeology (F.obj j)) {c : Cone F} (hc : IsLimit c) :
    IsReflexiveDiffeology c.pt := by
  let c' : Cone F := Dflg.coneOfConeForget ((forget Dflg).mapCone c)
  have hc' : IsLimit c' := Dflg.isLimitConeOfForget ((forget Dflg).mapCone c)
    (isLimitOfPreserves (forget Dflg) hc)
  have hrefl : IsReflexiveDiffeology c'.pt :=
    @isReflexiveDiffeology_iInf_induced J c.pt (fun j ↦ F.obj j) (fun j ↦ (F.obj j).str) hF
      (fun j ↦ (c.π.app j : c.pt → F.obj j))
  exact IsReflexiveDiffeology.of_dDiffeomorph
    (Dflg.dDiffeomorphOfIso (hc'.conePointUniqueUpToIso hc))

/-- Any supremum of differential structures coinduced from reflexive spaces is reflexive. -/
theorem isReflexiveDifferentialSpace_iSup_coinduced {ι Y : Type*} {X : ι → Type*}
    [∀ i, DifferentialSpace (X i)] [∀ i, IsReflexiveDifferentialSpace (X i)] (f : ∀ i, X i → Y) :
    @IsReflexiveDifferentialSpace Y (⨆ i, coinducedDifferentialSpace (f i)) := by
  let : DifferentialSpace Y := ⨆ i, coinducedDifferentialSpace (f i)
  refine isReflexiveDifferentialSpace_iff_forall_isDFunc.mpr fun g hg ↦ ?_
  rw [isDFunc_iSup_iff]; intro i
  rw [isDFunc_coinducedDifferentialSpace_iff]
  have hf_smooth : DiffSmooth (f i) :=
    (coinducedDifferentialSpace_le_iff (f i)).mp
      (le_iSup (fun j ↦ coinducedDifferentialSpace (f j)) i)
  exact isReflexiveDifferentialSpace_iff_forall_isDFunc.mp inferInstance (g ∘ f i) fun n p hp ↦ by
    simpa only [Function.comp_assoc] using
      hg n (f i ∘ p) fun h hh ↦ hp (h ∘ f i) (hf_smooth h hh)

/-- Any colimit in `Dfrn.{u}` of a diagram of reflexive differential spaces is reflexive. -/
theorem isReflexiveDifferentialSpace_colimit {J : Type v} [Category.{w} J] [UnivLE.{v, u}]
    {F : J ⥤ Dfrn.{u}} (hF : ∀ j, IsReflexiveDifferentialSpace (F.obj j)) {c : Cocone F}
    (hc : IsColimit c) : IsReflexiveDifferentialSpace c.pt := by
  let c' : Cocone F := Dfrn.coconeOfCoconeForget ((forget Dfrn).mapCocone c)
  have hc' : IsColimit c' := Dfrn.isColimitCoconeOfForget ((forget Dfrn).mapCocone c)
    (isColimitOfPreserves (forget Dfrn) hc)
  have hrefl : IsReflexiveDifferentialSpace c'.pt :=
    @isReflexiveDifferentialSpace_iSup_coinduced J c.pt (fun j ↦ F.obj j) (fun j ↦ (F.obj j).str) hF
      (fun j ↦ (c.ι.app j : F.obj j → c.pt))
  exact IsReflexiveDifferentialSpace.of_diffEquiv
    (Dfrn.diffEquivOfIso (hc'.coconePointUniqueUpToIso hc))
end Permanence

/-! ### 7. Non-vacuity and separation witnesses -/

section Witnesses

/-- For every irrational `α : ℝ`, the irrational torus `DiffeologicalTorus α` is not reflexive. -/
theorem not_isReflexiveDiffeology_diffeologicalTorus {α : ℝ} (hα : Irrational α) :
    ¬ IsReflexiveDiffeology (DiffeologicalTorus α) := fun hrefl ↦ by
  have htop : (dTopology : TopologicalSpace (DiffeologicalTorus α)) = ⊤ :=
    (dTopology_diffeologicalTorus_eq_top_iff α).mpr hα
  have hconst : ∀ f : DiffeologicalTorus α → ℝ, DSmooth f → ∀ x y, f x = f y := fun f hf x y ↦ by
    have hcont : Continuous[(⊤ : TopologicalSpace (DiffeologicalTorus α)), inferInstance] f :=
      htop ▸ hf.continuous
    have hopen : IsOpen[(⊤ : TopologicalSpace (DiffeologicalTorus α))]
        (f ⁻¹' ({f y}ᶜ : Set ℝ)) :=
      @IsOpen.preimage _ _ (⊤ : TopologicalSpace (DiffeologicalTorus α)) _ f hcont _
        isOpen_compl_singleton
    rcases (@TopologicalSpace.isOpen_top_iff (DiffeologicalTorus α) _).mp hopen with hempty | huniv
    · by_contra hne
      have hx : x ∈ f ⁻¹' ({f y}ᶜ : Set ℝ) := hne
      rw [hempty] at hx; exact hx
    · have hy : y ∈ f ⁻¹' ({f y}ᶜ : Set ℝ) := by rw [huniv]; trivial
      exact (hy rfl).elim
  have hcoarse : IsCoarseDiffeology (DiffeologicalTorus α) := by
    refine isCoarseDiffeology_iff_eq_top.mpr
      (top_unique (DiffeologicalSpace.le_iff'.mpr fun n p _ ↦ ?_))
    refine isReflexiveDiffeology_iff_forall_isPlot.mp hrefl n p fun f hf ↦ ?_
    exact (funext fun z ↦ hconst f hf (p z) (p 0) : f ∘ p = fun _ ↦ f (p 0)) ▸ contDiff_const
  exact not_isCoarseDiffeology_diffeologicalTorus α hcoarse

/-- Concrete `[Nontrivial]` negative witness for `IsReflexiveDiffeology`. -/
theorem not_isReflexiveDiffeology_diffeologicalTorus_sqrt_two :
    ¬ IsReflexiveDiffeology (DiffeologicalTorus (Real.sqrt 2)) :=
  not_isReflexiveDiffeology_diffeologicalTorus irrational_sqrt_two

/-- The continuous differential space on `ℝ`, whose structure functions are all continuous maps. -/
@[instance_reducible]
def continuousDifferentialSpace : DifferentialSpace ℝ where
  funcs := { f : ℝ → ℝ | Continuous f }
  comp_contDiff hf hG := hG.continuous.comp (continuous_pi hf)
  locality {f} hf := continuous_iff_continuousAt.mpr fun x ↦ by
    have hle : (inferInstance : TopologicalSpace ℝ) ≤
        ⨅ g ∈ { u : ℝ → ℝ | Continuous u }, TopologicalSpace.induced g inferInstance :=
      le_iInf fun _ ↦ le_iInf fun hg ↦ continuous_iff_le_induced.mp hg
    obtain ⟨U, hU, hxU, g, hg, hfg⟩ := hf x
    exact hg.continuousAt.congr (Filter.eventuallyEq_of_mem ((hle U hU).mem_nhds hxU) hfg).symm

/-- Negative witness on `[Nontrivial]` `ℝ` for `IsReflexiveDifferentialSpace`: every plot of
`Π(continuousDifferentialSpace)` is constant, so `Φ(Π(continuousDifferentialSpace))` contains
discontinuous functions. -/
theorem not_isReflexiveDifferentialSpace_continuousDifferentialSpace :
    ¬ @IsReflexiveDifferentialSpace ℝ continuousDifferentialSpace := fun hrefl ↦ by
  classical
  have hplots_const : ∀ (n : ℕ) (p : 𝔼ⁿ → ℝ),
      (∀ g : ℝ → ℝ, @IsDFunc ℝ continuousDifferentialSpace g → ContDiff ℝ ∞ (g ∘ p)) →
        ∀ z w, p z = p w := fun n p hp ↦ by
    have hp_cd : ContDiff ℝ ∞ p := hp _root_.id continuous_id
    by_contra hnc; push Not at hnc
    obtain ⟨z₁, z₂, hne⟩ := hnc
    have hex_deriv : ∃ z₀ : 𝔼ⁿ, fderiv ℝ p z₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (is_const_of_fderiv_eq_zero (hp_cd.differentiable (by simp)) hall z₁ z₂)
    obtain ⟨z₀, hz₀⟩ := hex_deriv
    have hex_v : ∃ v : 𝔼ⁿ, fderiv ℝ p z₀ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hz₀ (ContinuousLinearMap.ext hall)
    obtain ⟨v, hv⟩ := hex_v
    let c : ℝ := fderiv ℝ p z₀ v
    let γ : ℝ → 𝔼ⁿ := fun t ↦ z₀ + t • v
    let q : ℝ → ℝ := p ∘ γ
    have hγ_deriv : HasDerivAt γ v 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀ using 1 <;> simp [γ]
    have hq_deriv : HasDerivAt q c 0 := by
      have hp_fderiv : HasFDerivAt p (fderiv ℝ p z₀) (γ 0) := by
        simpa [γ] using (hp_cd.differentiable (by simp) z₀).hasFDerivAt
      simpa [c, q] using hp_fderiv.comp_hasDerivAt 0 hγ_deriv
    let g : ℝ → ℝ := fun x ↦ |x - p z₀|
    have hgq_deriv : HasDerivAt (g ∘ q) (deriv (g ∘ q) 0) 0 :=
      (((hp g (continuous_abs.comp (continuous_id.sub continuous_const))).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))).differentiable
          (by simp) 0).hasDerivAt
    have hq0 : q 0 = p z₀ := by simp [q, γ]
    have hslope : Filter.Tendsto (fun t : ℝ ↦ (q t - q 0) / t) (𝓝[≠] 0) (𝓝 c) := by
      simpa [slope_def_field, div_eq_inv_mul] using hq_deriv.tendsto_slope_zero
    have hgslope : Filter.Tendsto (fun t : ℝ ↦ (g (q t) - g (q 0)) / t) (𝓝[≠] 0)
        (𝓝 (deriv (g ∘ q) 0)) := by
      simpa [slope_def_field, div_eq_inv_mul] using hgq_deriv.tendsto_slope_zero
    have hpos : Filter.Tendsto (fun t : ℝ ↦ (g (q t) - g (q 0)) / t) (𝓝[>] 0) (𝓝 |c|) :=
      ((hslope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).abs).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ by
          simp [g, hq0, abs_div, abs_of_pos (mem_Ioi.mp ht)])
    have hneg : Filter.Tendsto (fun t : ℝ ↦ (g (q t) - g (q 0)) / t) (𝓝[<] 0) (𝓝 (-|c|)) :=
      ((hslope.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))).abs.neg).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ by
          rw [show g (q t) - g (q 0) = |q t - q 0| by simp [g, hq0],
            abs_div, abs_of_neg (mem_Iio.mp ht), div_neg, neg_neg])
    have hd_pos : deriv (g ∘ q) 0 = |c| :=
      tendsto_nhds_unique (hgslope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))) hpos
    have hd_neg : deriv (g ∘ q) 0 = -|c| :=
      tendsto_nhds_unique (hgslope.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))) hneg
    exact hv (abs_eq_zero.mp (by linarith))
  let ind : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hind_dfunc : @IsDFunc ℝ continuousDifferentialSpace ind :=
    (@isReflexiveDifferentialSpace_iff_forall_isDFunc ℝ continuousDifferentialSpace).mp hrefl ind
      fun n p hp ↦
        (funext fun z ↦ congrArg ind (hplots_const n p hp z 0) : ind ∘ p = fun _ ↦ ind (p 0)) ▸
          contDiff_const
  have hpre : ind ⁻¹' ({0}ᶜ : Set ℝ) = ({0} : Set ℝ) := by
    ext x; by_cases hx : x = 0 <;> simp [ind, hx]
  exact not_isOpen_singleton (0 : ℝ) (hpre ▸ isOpen_compl_singleton.preimage hind_dfunc)

/-- Standard Frölicher space structure on `ℝ`, whose smooth curves and structure functions are both
the `C^∞` maps `ℝ → ℝ`. -/
instance instFrolicherSpaceReal : FrolicherSpace ℝ where
  curves := { c : ℝ → ℝ | ContDiff ℝ ∞ c }
  funcs := { f : ℝ → ℝ | ContDiff ℝ ∞ f }
  mem_curves_iff := ⟨fun hc _ hf ↦ hf.comp hc, fun h ↦ h _root_.id (contDiff_id : ContDiff ℝ ∞ _)⟩
  mem_funcs_iff := ⟨fun hf _ hc ↦ hf.comp hc, fun h ↦ h _root_.id (contDiff_id : ContDiff ℝ ∞ _)⟩
end Witnesses

end Diffeology
