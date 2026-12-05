module

public import PaperLib.AlgebraicGeometry.Tropical.AffineToric
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# Generalized Extended Orthant Cone Complexes and Finite-Group Cone Quotients

ACP generalized orthant cone complexes and extended orthant cone complexes as colimits of finite
nonnegative orthants `ℝ≥0^E` and extended orthants `ℝ≥0∞^E`.

## Main declarations
1. `t2Space_quotient_orbitRel_of_finite`: Hausdorffness of finite-group orbit quotients.
2. `Orthant`, `ExtendedOrthant`, `coneInterior`, `orthantToExtended`,
   `extendedOrthantHomeomorphNonnegLocus`, `coneFaceMap`, `isClosedMap_coneFaceMap`,
   `coneScale`, `coneScaleHomeomorph`.
3. `OrthantDiagram`, `OrthantComplex`, `ConeComplex`, `ExtendedConeComplex`, `OrthantComplex.chart`,
   `ConeComplex.toExtended`, `compactSpace_extendedConeComplex`, `connectedSpace_orthantComplex`.
4. `IsFaceDiagram`, `OrthantComplex.stratumMap`, `OrthantComplex.stratumEquiv`,
   `isClosed_chart_eq`, `t2Space_extendedConeComplex`, `t2Space_coneComplex`.
5. `ConeComplexHom`, `ConeComplexHom.map`, `mapCone`, `mapExtended`, `surjective_map`,
   `injective_map`, `isClosedEmbedding_map`, `isClosedEmbedding_mapExtended`,
   `isClosedEmbedding_mapCone`, `homeomorphExtended`, `homeomorphCone`.
6. `finTwoSubsetDiagram`: `S₂`-folded 2-orthant witness.
-/

@[expose] public section

open CategoryTheory Set Topology
open scoped ENNReal NNReal

namespace AlgebraicGeometry.Tropical

universe w v u

/-! ### 1. Finite-Group Action Quotients -/

/-- The orbit quotient of a Hausdorff space by a finite group acting continuously is Hausdorff. -/
theorem t2Space_quotient_orbitRel_of_finite {G X : Type*} [Group G] [Finite G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] :
    T2Space (Quotient (MulAction.orbitRel G X)) where
  t2 := by
    let _ := MulAction.orbitRel G X; let f : X → Quotient (MulAction.orbitRel G X) := Quotient.mk'
    rintro ⟨x₀⟩ ⟨y₀⟩ hxy
    choose u v hu hv hx hy huv using fun γ : G ↦
      t2_separation (not_exists.mp (mt Quotient.sound hxy.symm :) γ)
    refine ⟨f '' (⋂ γ : G, (γ • ·) ⁻¹' u γ), f '' (⋂ γ : G, v γ),
      isOpenMap_quotient_mk'_mul _
        (isOpen_iInter_of_finite fun γ ↦ (hu γ).preimage (continuous_const_smul γ)),
      isOpenMap_quotient_mk'_mul _ (isOpen_iInter_of_finite hv),
      ⟨x₀, mem_iInter.mpr hx, rfl⟩, ⟨y₀, mem_iInter.mpr hy, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x, hux, rfl⟩ ⟨y, hvy, hxy'⟩; obtain ⟨γ, rfl⟩ := Quotient.exact hxy'
    exact (huv γ).le_bot ⟨mem_iInter.mp hux γ, mem_iInter.mp hvy γ⟩

/-! ### 2. Orthant Cones, Extended Orthant Cones, Face Maps, and Scaling -/

section Orthant

/-- Finite nonnegative orthant `ℝ≥0^E`. -/
abbrev Orthant (E : Type*) : Type _ := E → ℝ≥0

/-- Extended nonnegative orthant `ℝ≥0∞^E = (WithTop ℝ≥0)^E`. -/
abbrev ExtendedOrthant (E : Type*) : Type _ := E → ℝ≥0∞

/-- Open positive interior `{x : E → α | ∀ e, 0 < x e}`. -/
def coneInterior (E α : Type*) [Zero α] [LT α] : Set (E → α) := {x | ∀ e, 0 < x e}

/-- Open positive interior of `Orthant E`. -/
abbrev OrthantInterior (E : Type*) : Set (Orthant E) := coneInterior E ℝ≥0

/-- Extended positive interior of `ExtendedOrthant E`. -/
abbrev ExtendedOrthantInterior (E : Type*) : Set (ExtendedOrthant E) := coneInterior E ℝ≥0∞

/-- Definitional unfolding of `coneInterior`. -/
theorem coneInterior_def (E α : Type*) [Zero α] [LT α] :
    coneInterior E α = {x : E → α | ∀ e, 0 < x e} := rfl

/-- Membership characterization of `coneInterior`. -/
@[simp, grind =] theorem mem_coneInterior {E α : Type*} [Zero α] [LT α] {x : E → α} :
    x ∈ coneInterior E α ↔ ∀ e, 0 < x e := Iff.rfl

/-- For finite `E`, `coneInterior E α` is open in `E → α` under linear order topology. -/
theorem isOpen_coneInterior {E α : Type*} [Finite E] [Zero α] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] : IsOpen (coneInterior E α) := by
  rw [show coneInterior E α = ⋂ e : E, (fun x : E → α ↦ x e) ⁻¹' Set.Ioi (0 : α) by ext; simp]
  exact isOpen_iInter_of_finite fun e ↦ isOpen_Ioi.preimage (continuous_apply e)

/-- Canonical inclusion `Orthant E → ExtendedOrthant E`. -/
def orthantToExtended (E : Type*) : C(Orthant E, ExtendedOrthant E) where
  toFun x e := (x e : ℝ≥0∞)
  continuous_toFun := continuous_pi fun e ↦ ENNReal.continuous_coe.comp (continuous_apply e)

/-- Definitional unfolding of `orthantToExtended`. -/
theorem orthantToExtended_def (E : Type*) (x : Orthant E) :
    orthantToExtended E x = fun e ↦ (x e : ℝ≥0∞) := rfl

/-- Coordinate evaluation of `orthantToExtended`. -/
@[simp, grind =] theorem orthantToExtended_apply {E : Type*} (x : Orthant E) (e : E) :
    orthantToExtended E x e = (x e : ℝ≥0∞) := rfl

/-- `orthantToExtended E` is injective. -/
theorem orthantToExtended_injective (E : Type*) : Function.Injective (orthantToExtended E) :=
  fun _ _ h ↦ funext fun e ↦ ENNReal.coe_injective (congrFun h e)

/-- `orthantToExtended E` preserves and reflects interior membership. -/
@[grind =] theorem orthantToExtended_mem_interior_iff {E : Type*} {x : Orthant E} :
    orthantToExtended E x ∈ ExtendedOrthantInterior E ↔ x ∈ OrthantInterior E :=
  forall_congr' fun _ ↦ by simp

/-- For finite `E`, `orthantToExtended E` is an open topological embedding. -/
theorem isOpenEmbedding_orthantToExtended {E : Type*} [Finite E] :
    IsOpenEmbedding (orthantToExtended E) :=
  IsOpenEmbedding.piMap (f := fun _ : E ↦ ((↑) : ℝ≥0 → ℝ≥0∞)) fun _ ↦ ENNReal.isOpenEmbedding_coe

/-- `orthantToExtended E` has dense range in `ExtendedOrthant E`. -/
theorem denseRange_orthantToExtended (E : Type*) : DenseRange (orthantToExtended E) :=
  DenseRange.piMap (f := fun _ : E ↦ ((↑) : ℝ≥0 → ℝ≥0∞)) fun _ z ↦ by
    rcases eq_or_ne z ⊤ with rfl | hz
    · exact mem_closure_of_tendsto (ENNReal.tendsto_coe_nhds_top.mpr Filter.tendsto_id)
        (Filter.Eventually.of_forall fun r ↦ ⟨r, rfl⟩)
    · exact subset_closure ⟨z.toNNReal, ENNReal.coe_toNNReal hz⟩

/-- Coercion map `ℝ≥0∞ → Set.Icc (0 : WithTop ℝ) ⊤` sending `⊤ ↦ ⊤` and `r ↦ (r : ℝ)`. -/
noncomputable def ennrealToNonnegWithTop (x : ℝ≥0∞) : Set.Icc (0 : WithTop ℝ) ⊤ :=
  if x = ⊤ then ⟨⊤, le_top, le_top⟩ else
    ⟨((x.toNNReal : ℝ) : WithTop ℝ),
      ⟨by rw [← WithTop.coe_zero, WithTop.coe_le_coe]; exact x.toNNReal.2, le_top⟩⟩

/-- Order isomorphism `ℝ≥0∞ ≃o Set.Icc (0 : WithTop ℝ) ⊤` sending `⊤ ↦ ⊤` and `r ↦ (r : ℝ)`. -/
noncomputable def ennrealOrderIsoNonnegWithTopReal : ℝ≥0∞ ≃o Set.Icc (0 : WithTop ℝ) ⊤ where
  toFun := ennrealToNonnegWithTop
  invFun y := if h : y.1 = ⊤ then ⊤ else
    ENNReal.ofNNReal ⟨y.1.untop h, WithTop.coe_le_coe.mp (by simpa [WithTop.coe_untop] using y.2.1)⟩
  left_inv x := by
    induction x using ENNReal.recTopCoe <;> simp [ennrealToNonnegWithTop]; rfl
  right_inv y := by
    rcases y with ⟨y, hy⟩
    induction y using WithTop.recTopCoe with
    | top => simp [ennrealToNonnegWithTop]
    | coe r =>
      apply Subtype.ext
      let a : ℝ≥0 := ⟨r, WithTop.coe_le_coe.mp (by simpa using hy.1)⟩
      change (ennrealToNonnegWithTop (a : ℝ≥0∞) : WithTop ℝ) = (r : WithTop ℝ)
      rw [ennrealToNonnegWithTop, ite_eq_right (fun h ↦ absurd h ENNReal.coe_ne_top)]
      rfl
  map_rel_iff' {x y} := by
    change ennrealToNonnegWithTop x ≤ ennrealToNonnegWithTop y ↔ x ≤ y
    induction x using ENNReal.recTopCoe with
    | top =>
      induction y using ENNReal.recTopCoe with
      | top => simp [ennrealToNonnegWithTop]
      | coe r =>
        simp only [ennrealToNonnegWithTop, ↓reduceIte, ENNReal.coe_ne_top, top_le_iff,
          iff_false, not_le]
        exact WithTop.coe_lt_top (r : ℝ)
    | coe r =>
      induction y using ENNReal.recTopCoe with
      | top =>
        simp only [ennrealToNonnegWithTop, ENNReal.coe_ne_top, ↓reduceIte, le_top, iff_true]
        exact Subtype.mk_le_mk.mpr le_top
      | coe s =>
        simp [ennrealToNonnegWithTop, Subtype.mk_le_mk]

/-- `ennrealOrderIsoNonnegWithTopReal` sends `(r : ℝ≥0)` to `((r : ℝ) : WithTop ℝ)`. -/
@[simp, grind =] theorem coe_ennrealOrderIsoNonnegWithTopReal_coe (r : ℝ≥0) :
    (ennrealOrderIsoNonnegWithTopReal (r : ℝ≥0∞) : WithTop ℝ) = ((r : ℝ) : WithTop ℝ) := by
  simp [ennrealOrderIsoNonnegWithTopReal, ennrealToNonnegWithTop]

/-- `ennrealOrderIsoNonnegWithTopReal` sends `⊤` to `⊤`. -/
@[simp, grind =] theorem coe_ennrealOrderIsoNonnegWithTopReal_top :
    ((ennrealOrderIsoNonnegWithTopReal (⊤ : ℝ≥0∞) : Set.Icc (0 : WithTop ℝ) ⊤) : WithTop ℝ) =
      ⊤ := by simp [ennrealOrderIsoNonnegWithTopReal, ennrealToNonnegWithTop]

/-- Homeomorphism `ℝ≥0∞ ≃ₜ Set.Icc (0 : WithTop ℝ) ⊤`. -/
noncomputable def ennrealHomeomorphNonnegWithTopReal : ℝ≥0∞ ≃ₜ Set.Icc (0 : WithTop ℝ) ⊤ :=
  ennrealOrderIsoNonnegWithTopReal.toHomeomorph

/-- Additive monoid homomorphism `(E →₀ ℕ) →+ WithTop ℝ` associated to `x : ExtendedOrthant E`. -/
noncomputable def toWithTopMonoidHom {E : Type*} (x : ExtendedOrthant E) :
    (E →₀ ℕ) →+ WithTop ℝ :=
  Finsupp.liftAddHom fun e ↦
    { toFun := fun n : ℕ ↦ n • (ennrealOrderIsoNonnegWithTopReal (x e) : WithTop ℝ)
      map_zero' := zero_nsmul _, map_add' := fun a b ↦ add_nsmul _ a b }

private lemma nsmul_nonneg_withTop {n : ℕ} {z : WithTop ℝ} (hz : 0 ≤ z) : 0 ≤ n • z := by
  induction n with | zero => simp | succ _ hk => rw [succ_nsmul]; exact add_nonneg hk hz

/-- Homeomorphism `ExtendedOrthant E ≃ₜ TauCeti.Toric.AffineExtendedTrop.nonnegLocus (E →₀ ℕ)`. -/
noncomputable def extendedOrthantHomeomorphNonnegLocus (E : Type*) :
    ExtendedOrthant E ≃ₜ TauCeti.Toric.AffineExtendedTrop.nonnegLocus (E →₀ ℕ) where
  toFun x := ⟨⟨toWithTopMonoidHom x⟩, fun s ↦ by
    induction s using Finsupp.induction with
    | zero => simp
    | single_add e n s _ _ ih =>
      simp only [TauCeti.Toric.AffineExtendedTrop.mk_apply, map_add, toWithTopMonoidHom,
        Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact add_nonneg (nsmul_nonneg_withTop (ennrealOrderIsoNonnegWithTopReal (x e)).2.1) ih⟩
  invFun y e := ennrealOrderIsoNonnegWithTopReal.symm
    ⟨y.1 (Finsupp.single e 1), ⟨y.2 (Finsupp.single e 1), le_top⟩⟩
  left_inv x := funext fun e ↦ by simp [toWithTopMonoidHom]
  right_inv y := Subtype.ext <| TauCeti.Toric.AffineExtendedTrop.ext fun s ↦ by
    induction s using Finsupp.induction with
    | zero => simp
    | single_add e n s _ _ ih =>
      simp only [TauCeti.Toric.AffineExtendedTrop.mk_apply, map_add] at ih ⊢; rw [ih]; congr 1
      simp only [toWithTopMonoidHom, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, ennrealOrderIsoNonnegWithTopReal.apply_symm_apply]
      change n • y.1 (Finsupp.single e 1) = y.1 (Finsupp.single e n)
      rw [← map_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  continuous_toFun := Continuous.subtype_mk (TauCeti.Toric.AffineExtendedTrop.continuous_iff.mpr
    fun s ↦ by
      change Continuous (fun x : ExtendedOrthant E ↦ toWithTopMonoidHom x s)
      let _ := WithTop.instContinuousAddReal
      have hns (n : ℕ) : Continuous (fun z : WithTop ℝ ↦ n • z) := by
        induction n with
        | zero => simpa using continuous_const
        | succ k hk =>
          rw [show (fun z : WithTop ℝ ↦ (k + 1) • z) = fun z ↦ k • z + z from
            funext fun z ↦ succ_nsmul z k]
          exact Continuous.add (f := fun z : WithTop ℝ ↦ k • z) (g := id) hk continuous_id
      induction s using Finsupp.induction with
      | zero => simpa using continuous_const
      | single_add e n s _ _ ih =>
        simp only [map_add, toWithTopMonoidHom, Finsupp.liftAddHom_apply_single,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk] at ih ⊢
        exact ((hns n).comp (continuous_subtype_val.comp
          (ennrealHomeomorphNonnegWithTopReal.continuous.comp (continuous_apply e)))).add ih) _
  continuous_invFun := continuous_pi fun e ↦
    ennrealHomeomorphNonnegWithTopReal.symm.continuous.comp <| Continuous.subtype_mk
      ((TauCeti.Toric.AffineExtendedTrop.continuous_eval (Finsupp.single e 1)).comp
        continuous_subtype_val) _

/-- Evaluation of `extendedOrthantHomeomorphNonnegLocus x` at `Finsupp.single e 1`. -/
@[simp, grind =] theorem extendedOrthantHomeomorphNonnegLocus_apply_single {E : Type*}
    (x : ExtendedOrthant E) (e : E) :
    (extendedOrthantHomeomorphNonnegLocus E x).1 (Finsupp.single e 1) =
      (ennrealOrderIsoNonnegWithTopReal (x e) : WithTop ℝ) := by
  change toWithTopMonoidHom x (Finsupp.single e 1) = _; simp [toWithTopMonoidHom]

/-- Inverse coordinate evaluation of `extendedOrthantHomeomorphNonnegLocus`. -/
@[simp, grind =] theorem extendedOrthantHomeomorphNonnegLocus_symm_apply {E : Type*}
    (y : TauCeti.Toric.AffineExtendedTrop.nonnegLocus (E →₀ ℕ)) (e : E) :
    (extendedOrthantHomeomorphNonnegLocus E).symm y e =
      ennrealOrderIsoNonnegWithTopReal.symm ⟨y.1 (Finsupp.single e 1), ⟨y.2 _, le_top⟩⟩ := rfl

section FaceAndScale

variable {E' E E'' α : Type*}

/-- Closed face inclusion `(E' → α) → (E → α)` along `ι : E' ↪ E`, extending by `0`. -/
noncomputable def coneFaceMap [Zero α] [TopologicalSpace α] (ι : E' ↪ E) : C(E' → α, E → α) where
  toFun x := Function.extend ι x (0 : E → α)
  continuous_toFun := by
    classical
    refine continuous_pi fun e ↦ ?_
    by_cases h : e ∈ Set.range ι
    · obtain ⟨e', rfl⟩ := h; simpa [ι.injective.extend_apply] using continuous_apply e'
    · simpa [Function.extend_apply' _ _ _ h] using continuous_const

/-- Definitional unfolding of `coneFaceMap`. -/
theorem coneFaceMap_def [Zero α] [TopologicalSpace α] (ι : E' ↪ E) (x : E' → α) :
    coneFaceMap ι x = Function.extend ι x (0 : E → α) := rfl

/-- `coneFaceMap ι x` agrees with `x` on `Set.range ι`. -/
@[simp, grind =] theorem coneFaceMap_apply_self [Zero α] [TopologicalSpace α]
    (ι : E' ↪ E) (x : E' → α) (e' : E') : coneFaceMap ι x (ι e') = x e' :=
  ι.injective.extend_apply x (0 : E → α) e'

/-- `coneFaceMap ι x` vanishes outside `Set.range ι`. -/
@[simp, grind =] theorem coneFaceMap_apply_of_notMem [Zero α] [TopologicalSpace α]
    (ι : E' ↪ E) (x : E' → α) {e : E} (he : e ∉ Set.range ι) : coneFaceMap ι x e = 0 :=
  Function.extend_apply' x (0 : E → α) e he

/-- `coneFaceMap` along `Function.Embedding.refl` is the identity. -/
@[simp, grind =] theorem coneFaceMap_id (E : Type*) [Zero α] [TopologicalSpace α] :
    coneFaceMap (α := α) (Function.Embedding.refl E) = ContinuousMap.id (E → α) := by
  ext x e; exact coneFaceMap_apply_self _ x e

/-- Functoriality of `coneFaceMap` under composition of embeddings. -/
@[simp, grind =] theorem coneFaceMap_comp [Zero α] [TopologicalSpace α]
    (ι₁ : E' ↪ E) (ι₂ : E ↪ E'') :
    (coneFaceMap (α := α) ι₂).comp (coneFaceMap ι₁) = coneFaceMap (ι₁.trans ι₂) := by
  ext x e''; by_cases h : e'' ∈ Set.range (ι₁.trans ι₂)
  · obtain ⟨e', rfl⟩ := h
    rw [ContinuousMap.comp_apply, Function.Embedding.trans_apply, coneFaceMap_apply_self,
      coneFaceMap_apply_self]; exact (coneFaceMap_apply_self (ι₁.trans ι₂) x e').symm
  · rw [ContinuousMap.comp_apply, coneFaceMap_apply_of_notMem (ι₁.trans ι₂) x h]
    by_cases h₂ : e'' ∈ Set.range ι₂
    · obtain ⟨e, rfl⟩ := h₂
      simp [show e ∉ Set.range ι₁ from fun ⟨e', he'⟩ ↦ h ⟨e', by simp [← he']⟩]
    · simp [h₂]

/-- Membership in `Set.range (coneFaceMap ι)` is vanishing outside `Set.range ι`. -/
theorem mem_range_coneFaceMap_iff [Zero α] [TopologicalSpace α] (ι : E' ↪ E) {y : E → α} :
    y ∈ Set.range (coneFaceMap ι) ↔ ∀ e, e ∉ Set.range ι → y e = 0 := by
  refine ⟨fun ⟨x, hx⟩ e he ↦ hx ▸ coneFaceMap_apply_of_notMem ι x he, fun hy ↦ ⟨y ∘ ι, ?_⟩⟩
  ext e; by_cases h : e ∈ Set.range ι
  · obtain ⟨_, rfl⟩ := h; simp
  · simp [h, hy e h]

/-- `coneFaceMap ι` is a closed topological embedding when `α` is `T2Space`. -/
theorem isClosedEmbedding_coneFaceMap [Zero α] [TopologicalSpace α] [T2Space α] (ι : E' ↪ E) :
    IsClosedEmbedding (coneFaceMap (α := α) ι) := by
  refine ⟨Function.LeftInverse.isEmbedding (fun x ↦ funext fun _ ↦ coneFaceMap_apply_self ι x _)
    (continuous_pi fun e' ↦ continuous_apply (ι e')) (coneFaceMap ι).continuous, ?_⟩
  rw [show Set.range (coneFaceMap (α := α) ι) =
      ⋂ e : {e : E // e ∉ Set.range ι}, {y : E → α | y e.1 = 0} by
    ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    exact mem_range_coneFaceMap_iff ι]
  exact isClosed_iInter fun e ↦ isClosed_eq (continuous_apply e.1) continuous_const

/-- `coneFaceMap ι` is a closed map when `α` is `T2Space`. -/
theorem isClosedMap_coneFaceMap [Zero α] [TopologicalSpace α] [T2Space α] (ι : E' ↪ E) :
    IsClosedMap (coneFaceMap (α := α) ι) :=
  (isClosedEmbedding_coneFaceMap ι).isClosedMap

/-- `orthantToExtended` commutes with face inclusion maps. -/
@[simp, grind =] theorem orthantToExtended_coneFaceMap (ι : E' ↪ E) (x : Orthant E') :
    orthantToExtended E (coneFaceMap ι x) = coneFaceMap ι (orthantToExtended E' x) := by
  ext e; by_cases h : e ∈ Set.range ι
  · obtain ⟨_, rfl⟩ := h; simp
  · simp [h]

/-- Coordinatewise scaling `x ↦ fun e ↦ c e • x e` on `E → α`. -/
def coneScale [SMul ℝ≥0 α] [TopologicalSpace α] [ContinuousConstSMul ℝ≥0 α]
    (c : E → ℝ≥0) : C(E → α, E → α) where
  toFun x e := c e • x e
  continuous_toFun := continuous_pi fun e ↦ (continuous_const_smul (c e)).comp (continuous_apply e)

/-- Definitional unfolding of `coneScale`. -/
theorem coneScale_def [SMul ℝ≥0 α] [TopologicalSpace α] [ContinuousConstSMul ℝ≥0 α]
    (c : E → ℝ≥0) (x : E → α) : coneScale c x = fun e ↦ c e • x e := rfl

/-- Evaluation of `coneScale`. -/
@[simp, grind =] theorem coneScale_apply [SMul ℝ≥0 α] [TopologicalSpace α]
    [ContinuousConstSMul ℝ≥0 α] (c : E → ℝ≥0) (x : E → α) (e : E) :
    coneScale c x e = c e • x e := rfl

/-- `coneScale 1` is the identity map. -/
@[simp, grind =] theorem coneScale_one (E : Type*) [MulAction ℝ≥0 α] [TopologicalSpace α]
    [ContinuousConstSMul ℝ≥0 α] :
    coneScale (α := α) (1 : E → ℝ≥0) = ContinuousMap.id (E → α) := by ext; simp

/-- Composition of `coneScale` maps multiplies scaling weights. -/
theorem coneScale_comp [MulAction ℝ≥0 α] [TopologicalSpace α] [ContinuousConstSMul ℝ≥0 α]
    (c₁ c₂ : E → ℝ≥0) : (coneScale (α := α) c₁).comp (coneScale c₂) = coneScale (c₁ * c₂) := by
  ext x e; simp [mul_smul]

/-- Homeomorphism `(E → α) ≃ₜ (E → α)` for strictly positive coordinate scaling `c`. -/
noncomputable def coneScaleHomeomorph [MulAction ℝ≥0 α] [TopologicalSpace α]
    [ContinuousConstSMul ℝ≥0 α] {c : E → ℝ≥0} (hc : ∀ e, 0 < c e) : (E → α) ≃ₜ (E → α) where
  toFun := coneScale c; invFun := coneScale (fun e ↦ (c e)⁻¹)
  left_inv x := funext fun e ↦ by
    change (c e)⁻¹ • (c e • x e) = x e; rw [← mul_smul, inv_mul_cancel₀ (hc e).ne', one_smul]
  right_inv x := funext fun e ↦ by
    change c e • ((c e)⁻¹ • x e) = x e; rw [← mul_smul, mul_inv_cancel₀ (hc e).ne', one_smul]
  continuous_toFun := (coneScale c).continuous; continuous_invFun := (coneScale _).continuous

/-- `orthantToExtended` commutes with coordinate scaling. -/
@[simp, grind =] theorem orthantToExtended_coneScale (c : E → ℝ≥0) (x : Orthant E) :
    orthantToExtended E (coneScale c x) = coneScale c (orthantToExtended E x) := by
  ext e; simp [ENNReal.smul_def]

/-- `coneScale` commutes with `coneFaceMap ι` when weights agree along `ι`. -/
theorem coneFaceMap_coneScale [AddCommMonoid α] [DistribMulAction ℝ≥0 α] [TopologicalSpace α]
    [ContinuousConstSMul ℝ≥0 α] (ι : E' ↪ E) {c' : E' → ℝ≥0} {c : E → ℝ≥0}
    (hc : ∀ e', c (ι e') = c' e') (x : E' → α) :
    coneFaceMap ι (coneScale c' x) = coneScale c (coneFaceMap ι x) := by
  ext e; by_cases h : e ∈ Set.range ι
  · obtain ⟨_, rfl⟩ := h; simp [hc]
  · simp [h]

end FaceAndScale

end Orthant

/-! ### 3. Orthant Diagrams, Cone Complexes, and Extended Cone Complexes -/

section ConeComplex

/-- Contravariant diagram of finite coordinate sets and embeddings indexed by a category `J`. -/
structure OrthantDiagram (J : Type u) [Category.{v} J] where
  /-- Coordinate (edge) type attached to each object `j : J`. -/
  edge : J → Type w
  /-- Finiteness of the coordinate set at each object. -/
  [fintypeEdge : ∀ j, Fintype (edge j)]
  /-- Contravariant coordinate embedding `edge k ↪ edge j` induced by `f : j ⟶ k`. -/
  edgeEmbed : ∀ {j k : J}, (j ⟶ k) → (edge k ↪ edge j)
  /-- Identity morphisms induce identity embeddings. -/
  edgeEmbed_id : ∀ j, edgeEmbed (𝟙 j) = Function.Embedding.refl (edge j)
  /-- Morphism composition induces contravariant composition of embeddings. -/
  edgeEmbed_comp : ∀ {j k l : J} (f : j ⟶ k) (g : k ⟶ l),
    edgeEmbed (f ≫ g) = (edgeEmbed g).trans (edgeEmbed f)

attribute [instance] OrthantDiagram.fintypeEdge

namespace OrthantDiagram

variable {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J)

/-- Application of `D.edgeEmbed_id`. -/
@[simp] theorem edgeEmbed_id_apply (j : J) (e : D.edge j) : D.edgeEmbed (𝟙 j) e = e := by
  rw [D.edgeEmbed_id]; rfl

/-- Application of `D.edgeEmbed_comp`. -/
@[simp] theorem edgeEmbed_comp_apply {j k l : J} (f : j ⟶ k) (g : k ⟶ l) (e : D.edge l) :
    D.edgeEmbed (f ≫ g) e = D.edgeEmbed f (D.edgeEmbed g e) := by rw [D.edgeEmbed_comp]; rfl

/-- Coordinate bijection `D.edge k ≃ D.edge j` induced by an isomorphism `e : j ≅ k`. -/
def edgeEquivOfIso {j k : J} (e : j ≅ k) : D.edge k ≃ D.edge j where
  toFun := D.edgeEmbed e.hom; invFun := D.edgeEmbed e.inv
  left_inv _ := by rw [← D.edgeEmbed_comp_apply, e.inv_hom_id, D.edgeEmbed_id_apply]
  right_inv _ := by rw [← D.edgeEmbed_comp_apply, e.hom_inv_id, D.edgeEmbed_id_apply]

/-- Automorphism group representation `CategoryTheory.Aut j →* Equiv.Perm (D.edge j)`. -/
def autToPerm (j : J) : CategoryTheory.Aut j →* Equiv.Perm (D.edge j) where
  toFun g := (D.edgeEquivOfIso g.asIso).symm
  map_one' := Equiv.ext fun x ↦ D.edgeEmbed_id_apply j x
  map_mul' g h := Equiv.ext fun x ↦ by
    change D.edgeEmbed (g * h).asIso.inv x = D.edgeEmbed g.asIso.inv (D.edgeEmbed h.asIso.inv x)
    rw [← D.edgeEmbed_comp_apply]; congr 1

/-- Evaluation of `autToPerm`. -/
@[simp, grind =] theorem autToPerm_apply (j : J) (g : CategoryTheory.Aut j) (e : D.edge j) :
    D.autToPerm j g e = D.edgeEmbed g.asIso.inv e := rfl

/-- Left `Aut j`-action on `D.edge j → α` given by `g • x = fun e ↦ x (edgeEmbed g.hom e)`. -/
@[instance_reducible] def autConeAction (j : J) (α : Type*) :
    MulAction (CategoryTheory.Aut j) (D.edge j → α) where
  smul g x e := x (D.edgeEmbed g.asIso.hom e)
  one_smul x := funext fun e ↦ by simp [HSMul.hSMul, SMul.smul]
  mul_smul g h x := funext fun e ↦ by
    change x (D.edgeEmbed (g * h).asIso.hom e) =
      x (D.edgeEmbed h.asIso.hom (D.edgeEmbed g.asIso.hom e))
    rw [← D.edgeEmbed_comp_apply]; rfl

/-- Left `Aut j`-action on `coneInterior (D.edge j) α`. -/
@[instance_reducible] def autInteriorAction (j : J) (α : Type*) [Zero α] [LT α] :
    MulAction (CategoryTheory.Aut j) (coneInterior (D.edge j) α) where
  smul g x := ⟨(D.autConeAction j α).smul g x.1, fun _ ↦ x.2 _⟩
  one_smul x := Subtype.ext ((D.autConeAction j α).one_smul x.1)
  mul_smul g h x := Subtype.ext ((D.autConeAction j α).mul_smul g h x.1)

private lemma autConeAction_eq_faceMap {α : Type*} [Zero α] [TopologicalSpace α]
    (j : J) (g : CategoryTheory.Aut j) (x : D.edge j → α) :
    (D.autConeAction j α).smul g x = coneFaceMap (D.edgeEmbed g.asIso.inv) x := by
  ext e
  conv_rhs => rw [show e = D.edgeEmbed g.asIso.inv (D.edgeEmbed g.asIso.hom e) by
    rw [← D.edgeEmbed_comp_apply, g.asIso.inv_hom_id, D.edgeEmbed_id_apply]]
  rw [coneFaceMap_apply_self]; rfl

/-- Orbit equivalence relation of `CategoryTheory.Aut j` on `coneInterior (D.edge j) α`. -/
def autOrbitRel (j : J) (α : Type*) [Zero α] [LT α] : Setoid (coneInterior (D.edge j) α) :=
  let _ := D.autInteriorAction j α
  MulAction.orbitRel (CategoryTheory.Aut j) (coneInterior (D.edge j) α)

/-- Generating face-gluing relation on `Σ j : J, D.edge j → α`. -/
def coneRel (α : Type*) [Zero α] [TopologicalSpace α] (p q : Σ j : J, D.edge j → α) : Prop :=
  ∃ f : q.1 ⟶ p.1, coneFaceMap (D.edgeEmbed f) p.2 = q.2

/-- Equivalence relation generating the colimit `OrthantComplex D α`. -/
def coneSetoid (α : Type*) [Zero α] [TopologicalSpace α] : Setoid (Σ j : J, D.edge j → α) :=
  Relation.EqvGen.setoid (D.coneRel α)

end OrthantDiagram

/-- Generalized cone complex `colim (D.edge j → α)` over an `OrthantDiagram D`. -/
def OrthantComplex {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J)
    (α : Type*) [Zero α] [TopologicalSpace α] : Type _ := Quotient (D.coneSetoid α)

/-- Quotient topology on `OrthantComplex D α`. -/
noncomputable instance instTopologicalSpaceOrthantComplex {J : Type u} [Category.{v} J]
    (D : OrthantDiagram.{w, v, u} J) (α : Type*) [Zero α] [TopologicalSpace α] :
    TopologicalSpace (OrthantComplex D α) := instTopologicalSpaceQuotient

/-- Generalized orthant cone complex `colim (Orthant (D.edge j))`. -/
abbrev ConeComplex {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J) : Type _ :=
  OrthantComplex D ℝ≥0

/-- Generalized extended orthant cone complex `colim (ExtendedOrthant (D.edge j))`. -/
abbrev ExtendedConeComplex {J : Type u} [Category.{v} J]
    (D : OrthantDiagram.{w, v, u} J) : Type _ := OrthantComplex D ℝ≥0∞

namespace OrthantComplex

variable {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J)
  {α : Type*} [Zero α] [TopologicalSpace α]

/-- Canonical continuous chart `(D.edge j → α) → OrthantComplex D α`. -/
noncomputable def chart (j : J) : C(D.edge j → α, OrthantComplex D α) where
  toFun x := Quotient.mk (D.coneSetoid α) ⟨j, x⟩
  continuous_toFun := continuous_quotient_mk'.comp continuous_sigmaMk

/-- Definitional unfolding of `OrthantComplex.chart`. -/
theorem chart_def (j : J) (x : D.edge j → α) :
    chart D j x = Quotient.mk (D.coneSetoid α) ⟨j, x⟩ := rfl

/-- Every point of `OrthantComplex D α` lies in the image of some chart. -/
theorem exists_chart_eq (p : OrthantComplex D α) : ∃ j x, chart D j x = p :=
  Quotient.inductionOn p fun ⟨j, x⟩ ↦ ⟨j, x, rfl⟩

/-- `OrthantComplex D α` is empty iff `J` is empty. -/
@[simp] theorem isEmpty_iff : IsEmpty (OrthantComplex D α) ↔ IsEmpty J :=
  Iff.intro (fun h ↦ ⟨fun j ↦ h.false (chart D j 0)⟩)
    (fun h ↦ ⟨fun p ↦ by obtain ⟨j, _, _⟩ := exists_chart_eq D p; exact h.false j⟩)

/-- Compatibility of `OrthantComplex.chart` with face inclusion maps. -/
@[simp, grind =] theorem chart_coneFaceMap {j k : J} (f : j ⟶ k) (x : D.edge k → α) :
    chart D j (coneFaceMap (D.edgeEmbed f) x) = chart D k x :=
  (Quotient.sound (Relation.EqvGen.rel (r := D.coneRel α) ⟨k, x⟩ ⟨j, _⟩ ⟨f, rfl⟩)).symm

end OrthantComplex

namespace ConeComplex

variable {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J)

/-- Canonical dense open inclusion `ConeComplex D → ExtendedConeComplex D`. -/
noncomputable def toExtended : C(ConeComplex D, ExtendedConeComplex D) where
  toFun := Quotient.map' (fun p ↦ ⟨p.1, orthantToExtended (D.edge p.1) p.2⟩) fun _ _ h ↦ by
    induction h with
    | rel a b hab =>
      obtain ⟨f, hf⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨f, by dsimp; rw [← hf, orthantToExtended_coneFaceMap]⟩
    | refl _ => exact Relation.EqvGen.refl _ | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  continuous_toFun := Continuous.quotient_map' (continuous_sigma_iff.mpr fun j ↦
    (continuous_sigmaMk (σ := fun j : J ↦ ExtendedOrthant (D.edge j))).comp
      (orthantToExtended (D.edge j)).continuous) _

/-- `toExtended` commutes with canonical charts. -/
@[simp, grind =] theorem toExtended_chart (j : J) (x : Orthant (D.edge j)) :
    toExtended D (OrthantComplex.chart D j x) =
      OrthantComplex.chart D j (orthantToExtended (D.edge j) x) := rfl

private lemma truncFinite_eqv {p q : Σ j : J, ExtendedOrthant (D.edge j)}
    (h : Relation.EqvGen (D.coneRel ℝ≥0∞) p q) :
    Relation.EqvGen (D.coneRel ℝ≥0) ⟨p.1, fun e ↦ (p.2 e).toNNReal⟩
      ⟨q.1, fun e ↦ (q.2 e).toNNReal⟩ := by
  induction h with
  | rel a b hab =>
    obtain ⟨f, hf⟩ := hab; refine Relation.EqvGen.rel _ _ ⟨f, funext fun e ↦ ?_⟩
    change coneFaceMap (D.edgeEmbed f) (fun e' ↦ (a.2 e').toNNReal) e = (b.2 e).toNNReal; rw [← hf]
    by_cases he : e ∈ Set.range (D.edgeEmbed f)
    · obtain ⟨_, rfl⟩ := he; simp
    · simp [he]
  | refl _ => exact Relation.EqvGen.refl _ | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- `ConeComplex.toExtended D` is injective unconditionally. -/
theorem injective_toExtended : Function.Injective (toExtended D) := fun p₁ p₂ h ↦ by
  induction p₁ using Quotient.ind with
  | _ q₁ => induction p₂ using Quotient.ind with
    | _ q₂ =>
      have hex : Quotient.mk (D.coneSetoid ℝ≥0∞) ⟨q₁.1, orthantToExtended (D.edge q₁.1) q₁.2⟩ =
          Quotient.mk (D.coneSetoid ℝ≥0∞) ⟨q₂.1, orthantToExtended (D.edge q₂.1) q₂.2⟩ := h
      change Quotient.mk (D.coneSetoid ℝ≥0) q₁ = Quotient.mk (D.coneSetoid ℝ≥0) q₂
      simpa [orthantToExtended] using Quotient.sound (truncFinite_eqv D (Quotient.exact hex))

private lemma finiteCoords_of_extConeRel {p q : Σ j : J, ExtendedOrthant (D.edge j)}
    (h : Relation.EqvGen (D.coneRel ℝ≥0∞) p q) : (∀ e, p.2 e ≠ ⊤) ↔ ∀ e, q.2 e ≠ ⊤ := by
  induction h with
  | rel a b hab =>
    obtain ⟨f, hf⟩ := hab; refine ⟨fun ha e ↦ ?_, fun hb e' ↦ ?_⟩
    · rw [← hf]; by_cases he : e ∈ Set.range (D.edgeEmbed f)
      · obtain ⟨_, rfl⟩ := he; simp [ha]
      · simp [he]
    · have hval := hb (D.edgeEmbed f e'); rwa [← hf, coneFaceMap_apply_self] at hval
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `ConeComplex.toExtended D` is an open topological embedding unconditionally. -/
theorem isOpenEmbedding_toExtended : IsOpenEmbedding (toExtended D) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (toExtended D).continuous (injective_toExtended D) fun U hU ↦
    isOpen_coinduced.mpr (isOpen_sigma_iff.mpr fun j ↦ ?_)
  have hpre : OrthantComplex.chart D j ⁻¹' (toExtended D '' U) =
      orthantToExtended (D.edge j) '' (OrthantComplex.chart D j ⁻¹' U) := by
    ext z; refine ⟨fun ⟨p, hpU, hpz⟩ ↦ ?_, fun ⟨x, hxU, hxz⟩ ↦ ⟨OrthantComplex.chart D j x, hxU,
      by rw [toExtended_chart, hxz]⟩⟩
    obtain ⟨k, x, rfl⟩ := OrthantComplex.exists_chart_eq D p
    have hex : Quotient.mk (D.coneSetoid ℝ≥0∞) ⟨k, orthantToExtended (D.edge k) x⟩ =
        Quotient.mk (D.coneSetoid ℝ≥0∞) ⟨j, z⟩ := hpz
    have hzfin : ∀ e, z e ≠ ⊤ :=
      (finiteCoords_of_extConeRel D (Quotient.exact hex)).mp fun _ ↦ ENNReal.coe_ne_top
    let y : Orthant (D.edge j) := fun e ↦ (z e).toNNReal
    have hyz : orthantToExtended (D.edge j) y = z := funext fun e ↦ ENNReal.coe_toNNReal (hzfin e)
    have hyk : OrthantComplex.chart D j y = OrthantComplex.chart D k x :=
      injective_toExtended D (by rw [toExtended_chart, hyz, ← hpz, toExtended_chart])
    exact ⟨y, by change OrthantComplex.chart D j y ∈ U; rw [hyk]; exact hpU, hyz⟩
  change IsOpen (OrthantComplex.chart D j ⁻¹' (toExtended D '' U)); rw [hpre]
  exact isOpenEmbedding_orthantToExtended.isOpenMap _
    (hU.preimage (OrthantComplex.chart D j).continuous)

/-- `ConeComplex.toExtended D` has dense range unconditionally. -/
theorem denseRange_toExtended : DenseRange (toExtended D) := fun p ↦ by
  obtain ⟨j, z, rfl⟩ := OrthantComplex.exists_chart_eq D p
  refine closure_mono ?_ (image_closure_subset_closure_image
    (OrthantComplex.chart D j (α := ℝ≥0∞)).continuous
    ⟨z, (denseRange_orthantToExtended (D.edge j)) z, rfl⟩)
  rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩; exact ⟨OrthantComplex.chart D j y, (toExtended_chart D j y).symm⟩

end ConeComplex

section CompactConnected

variable {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J)

private noncomputable def isoClassRepFinset (J : Type u) [Category.{v} J]
    [Finite (Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J))] : Finset J := by
  classical
  let _ := Fintype.ofFinite (Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J))
  exact (Set.finite_univ
    (α := Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J))).toFinset.image Quotient.out

private lemma exists_mem_isoClassRepFinset
    [Finite (Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J))] (j : J) :
    ∃ k ∈ isoClassRepFinset J, Nonempty (j ≅ k) := by
  classical
  let _ := Fintype.ofFinite (Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J))
  exact ⟨_, Finset.mem_image_of_mem _ (Set.Finite.mem_toFinset _ |>.mpr trivial),
    Quotient.exact
      (Quotient.out_eq (Quotient.mk (CategoryTheory.isIsomorphicSetoid.{v, u} J) j)).symm⟩

/-- `ExtendedConeComplex D` is compact whenever a finite subset `S` hits every isomorphism class. -/
theorem compactSpace_extendedConeComplex_of_finset (S : Finset J)
    (hS : ∀ j : J, ∃ k ∈ S, Nonempty (j ≅ k)) : CompactSpace (ExtendedConeComplex D) := by
  refine ⟨?_⟩
  rw [show (Set.univ : Set (ExtendedConeComplex D)) = ⋃ k ∈ S, Set.range (OrthantComplex.chart D k)
    from (Set.eq_univ_of_forall fun p ↦ by
      obtain ⟨j, x, rfl⟩ := OrthantComplex.exists_chart_eq D p; obtain ⟨k, hkS, ⟨φ⟩⟩ := hS j
      exact Set.mem_biUnion hkS ⟨coneFaceMap (D.edgeEmbed φ.inv) x,
        OrthantComplex.chart_coneFaceMap D φ.inv x⟩).symm]
  exact S.isCompact_biUnion fun k _ ↦ isCompact_range (OrthantComplex.chart D k).continuous

/-- `ExtendedConeComplex D` is compact whenever `J` has finitely many isomorphism classes. -/
theorem compactSpace_extendedConeComplex
    [Finite (Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J))] :
    CompactSpace (ExtendedConeComplex D) :=
  compactSpace_extendedConeComplex_of_finset D (isoClassRepFinset J) exists_mem_isoClassRepFinset

/-- `OrthantComplex D α` is connected whenever `J` and `α` are connected. -/
theorem connectedSpace_orthantComplex {α : Type*} [Zero α] [TopologicalSpace α] [ConnectedSpace α]
    [CategoryTheory.IsConnected J] : ConnectedSpace (OrthantComplex D α) := by
  let j₀ : J := Classical.arbitrary J
  have horig : ∀ j : J, OrthantComplex.chart D j (0 : D.edge j → α) =
      OrthantComplex.chart D j₀ (0 : D.edge j₀ → α) := fun j ↦
    CategoryTheory.constant_of_preserves_morphisms
      (fun k ↦ OrthantComplex.chart D k (0 : D.edge k → α)) (fun a b f ↦ by
        rw [← OrthantComplex.chart_coneFaceMap D f (0 : D.edge b → α)]
        congr 1; ext e; by_cases h : e ∈ Set.range (D.edgeEmbed f)
        · obtain ⟨_, rfl⟩ := h; simp
        · simp [h]) j j₀
  refine { toNonempty := ⟨OrthantComplex.chart D j₀ 0⟩, isPreconnected_univ := ?_ }
  rw [isPreconnected_iff_subset_of_disjoint]; intro U V hU hV huniv hUV
  have hsub : ∀ j : J, Set.range (OrthantComplex.chart D j (α := α)) ⊆ U ∨
      Set.range (OrthantComplex.chart D j (α := α)) ⊆ V := fun j ↦
    (isConnected_range (OrthantComplex.chart D j (α := α)).continuous).isPreconnected
      |>.subset_or_subset hU hV (Set.disjoint_iff_inter_eq_empty.mpr (by simpa using hUV))
      (fun x _ ↦ huniv (Set.mem_univ x))
  rcases huniv (Set.mem_univ (OrthantComplex.chart D j₀ 0)) with h0 | h0
  · left; rintro p _; obtain ⟨j, x, rfl⟩ := OrthantComplex.exists_chart_eq D p
    exact (hsub j).resolve_right (fun hj ↦ (Set.eq_empty_iff_forall_notMem.mp hUV)
      (OrthantComplex.chart D j₀ 0) ⟨Set.mem_univ _, h0, horig j ▸ hj ⟨0, rfl⟩⟩) ⟨x, rfl⟩
  · right; rintro p _; obtain ⟨j, x, rfl⟩ := OrthantComplex.exists_chart_eq D p
    exact (hsub j).resolve_left (fun hj ↦ (Set.eq_empty_iff_forall_notMem.mp hUV)
      (OrthantComplex.chart D j₀ 0) ⟨Set.mem_univ _, horig j ▸ hj ⟨0, rfl⟩, h0⟩) ⟨x, rfl⟩

/-- `ConeComplex D` is connected whenever `J` is a connected category. -/
theorem connectedSpace_coneComplex [CategoryTheory.IsConnected J] :
    ConnectedSpace (ConeComplex D) :=
  have : ConnectedSpace ℝ≥0 :=
    { toNonempty := ⟨0⟩, isPreconnected_univ := by
        rw [← show Set.range Real.toNNReal = Set.univ from
          Set.eq_univ_of_forall fun r : ℝ≥0 ↦ ⟨r.1, Real.toNNReal_coe⟩]
        exact isPreconnected_range continuous_real_toNNReal }
  connectedSpace_orthantComplex D

/-- `ExtendedConeComplex D` is connected whenever `J` is a connected category. -/
theorem connectedSpace_extendedConeComplex [CategoryTheory.IsConnected J] :
    ConnectedSpace (ExtendedConeComplex D) :=
  have := connectedSpace_coneComplex D
  have : PreconnectedSpace (ExtendedConeComplex D) :=
    (ConeComplex.denseRange_toExtended D).preconnectedSpace (ConeComplex.toExtended D).continuous
  ⟨⟨ConeComplex.toExtended D (Classical.arbitrary _)⟩⟩

end CompactConnected

end ConeComplex

/-! ### 4. ACP Canonical Stratum Decomposition and Hausdorffness -/

section StratumDecomposition

/-- ACP face-diagram axioms ensuring every support subset determines a face object uniquely up to
isomorphism and every bijective edge embedding comes from an isomorphism. -/
class IsFaceDiagram {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J) : Prop where
  /-- Every coordinate subset `S ⊆ D.edge j` is the image of some specialization `f : j ⟶ k`. -/
  exists_edgeEmbed_range_eq : ∀ (j : J) (S : Set (D.edge j)),
    ∃ (k : J) (f : j ⟶ k), Set.range (D.edgeEmbed f) = S
  /-- Morphisms with nested edge-embedding ranges factor cleanly. -/
  factor_of_range_subset : ∀ {j k₁ k₂ : J} (f : j ⟶ k₁) (g : j ⟶ k₂),
    Set.range (D.edgeEmbed f) ⊆ Set.range (D.edgeEmbed g) → ∃ h : k₂ ⟶ k₁, g ≫ h = f
  /-- Any morphism inducing a surjective edge embedding is an isomorphism. -/
  isIso_of_surjective_edgeEmbed : ∀ {j k : J} (f : j ⟶ k),
    Function.Surjective (D.edgeEmbed f) → IsIso f

section StratumMaps

variable {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J)
  {α : Type*} [Zero α] [LT α] [TopologicalSpace α]

/-- Canonical continuous stratum map `coneInterior (D.edge j) α / Aut j → OrthantComplex D α`. -/
noncomputable def OrthantComplex.stratumMap (j : J) :
    C(Quotient (D.autOrbitRel j α), OrthantComplex D α) where
  toFun := Quotient.lift (fun y ↦ OrthantComplex.chart D j y.1) fun y₁ y₂ h ↦ by
    obtain ⟨g, hg⟩ := h; rw [← hg]
    change OrthantComplex.chart D j ((D.autConeAction j α).smul g y₂.1) = _
    rw [D.autConeAction_eq_faceMap j g y₂.1, OrthantComplex.chart_coneFaceMap]
  continuous_toFun :=
    Continuous.quotient_lift ((OrthantComplex.chart D j).continuous.comp continuous_subtype_val) _

/-- Evaluation of `OrthantComplex.stratumMap`. -/
@[simp, grind =] theorem OrthantComplex.stratumMap_mk (j : J) (y : coneInterior (D.edge j) α) :
    OrthantComplex.stratumMap D j (Quotient.mk (D.autOrbitRel j α) y) =
      OrthantComplex.chart D j y.1 := rfl

private noncomputable def transportInterior {j k : J} (φ : j ≅ k) (y : coneInterior (D.edge j) α) :
    coneInterior (D.edge k) α :=
  ⟨coneFaceMap (D.edgeEmbed φ.inv) y.1, fun e ↦ by
    rw [show e = D.edgeEmbed φ.inv (D.edgeEmbed φ.hom e) by
      rw [← D.edgeEmbed_comp_apply, φ.inv_hom_id, D.edgeEmbed_id_apply], coneFaceMap_apply_self]
    exact y.2 _⟩

/-- Stratum ranges in `OrthantComplex D α` depend only on the isomorphism class of `j`. -/
theorem OrthantComplex.range_stratumMap_eq_of_iso {j k : J} (φ : j ≅ k) :
    Set.range (OrthantComplex.stratumMap D j (α := α)) =
      Set.range (OrthantComplex.stratumMap D k (α := α)) := by
  ext p; refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · rcases Quotient.exists_rep q with ⟨y, rfl⟩
    exact ⟨Quotient.mk _ (transportInterior D φ y), by rw [← hq]; simp [transportInterior]⟩
  · rcases Quotient.exists_rep q with ⟨y, rfl⟩
    exact ⟨Quotient.mk _ (transportInterior D φ.symm y), by rw [← hq]; simp [transportInterior]⟩

end StratumMaps

section Decomposition

variable {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J)
  {α : Type*} [AddCommMonoid α] [PartialOrder α] [TopologicalSpace α]

private lemma range_eq_support_of_coneFaceMap {j k : J} (f : j ⟶ k)
    {y : D.edge k → α} (hy : y ∈ coneInterior (D.edge k) α) :
    Set.range (D.edgeEmbed f) = {e | 0 < coneFaceMap (D.edgeEmbed f) y e} := by
  ext e; refine ⟨fun ⟨e', he'⟩ ↦ ?_, fun he ↦ ?_⟩
  · change 0 < coneFaceMap (D.edgeEmbed f) y e; rw [← he', coneFaceMap_apply_self]; exact hy e'
  · by_contra hnot; simp [hnot] at he

private def interiorIsoRel (p q : Σ k : J, coneInterior (D.edge k) α) : Prop :=
  ∃ φ : p.1 ≅ q.1, coneFaceMap (D.edgeEmbed φ.inv) p.2.1 = q.2.1

private lemma equivalence_interiorIsoRel : Equivalence (interiorIsoRel (α := α) D) where
  refl p := ⟨Iso.refl p.1, by simp [D.edgeEmbed_id]⟩
  symm {p q} h := by
    obtain ⟨φ, hφ⟩ := h; refine ⟨φ.symm, ?_⟩
    rw [← hφ, ← ContinuousMap.comp_apply, coneFaceMap_comp,
      show (D.edgeEmbed φ.inv).trans (D.edgeEmbed φ.symm.inv) = Function.Embedding.refl _ by
        rw [← D.edgeEmbed_comp]; simp [D.edgeEmbed_id], coneFaceMap_id, ContinuousMap.id_apply]
  trans {p q r} h₁ h₂ := by
    obtain ⟨φ₁, hφ₁⟩ := h₁; obtain ⟨φ₂, hφ₂⟩ := h₂; refine ⟨φ₁.trans φ₂, ?_⟩
    rw [← hφ₂, ← hφ₁, ← ContinuousMap.comp_apply, coneFaceMap_comp]
    congr 2; rw [← D.edgeEmbed_comp]; rfl

private def interiorIsoSetoid : Setoid (Σ k : J, coneInterior (D.edge k) α) :=
  ⟨interiorIsoRel D, equivalence_interiorIsoRel D⟩

variable [IsFaceDiagram D]

private lemma iso_of_range_edgeEmbed_eq {j k₁ k₂ : J} (f : j ⟶ k₁) (g : j ⟶ k₂)
    (h : Set.range (D.edgeEmbed f) = Set.range (D.edgeEmbed g)) :
    ∃ φ : k₁ ≅ k₂, f ≫ φ.hom = g := by
  obtain ⟨h₁, hh₁⟩ := IsFaceDiagram.factor_of_range_subset (D := D) g f h.symm.subset
  have hsurj : Function.Surjective (D.edgeEmbed h₁) := fun e₁ ↦ by
    obtain ⟨e₂, he₂⟩ := h.subset ⟨e₁, rfl⟩
    rw [← hh₁, D.edgeEmbed_comp_apply] at he₂; exact ⟨e₂, (D.edgeEmbed f).injective he₂⟩
  have : IsIso h₁ := IsFaceDiagram.isIso_of_surjective_edgeEmbed (D := D) h₁ hsurj
  exact ⟨asIso h₁, hh₁⟩

private lemma exists_interior_rep [CanonicallyOrderedAdd α] (j : J) (x : D.edge j → α) :
    ∃ (k : J) (f : j ⟶ k) (y : coneInterior (D.edge k) α),
      coneFaceMap (D.edgeEmbed f) y.1 = x := by
  obtain ⟨k, f, hf⟩ := IsFaceDiagram.exists_edgeEmbed_range_eq (D := D) j {e | 0 < x e}
  refine ⟨k, f, ⟨x ∘ D.edgeEmbed f, fun e' ↦ hf.subset ⟨e', rfl⟩⟩, funext fun e ↦ ?_⟩
  by_cases he : e ∈ Set.range (D.edgeEmbed f)
  · obtain ⟨e', rfl⟩ := he; simp
  · rw [coneFaceMap_apply_of_notMem _ _ he]
    exact (lt_or_eq_of_le (zero_le : 0 ≤ x e)).resolve_left fun hlt ↦ he (hf.symm.subset hlt)

/-- Every point of `OrthantComplex D α` lies in some stratum `OrthantComplex.stratumMap D j`. -/
theorem OrthantComplex.exists_mem_range_stratumMap [CanonicallyOrderedAdd α]
    (p : OrthantComplex D α) :
    ∃ j : J, p ∈ Set.range (OrthantComplex.stratumMap D j (α := α)) := by
  obtain ⟨j, x, rfl⟩ := OrthantComplex.exists_chart_eq D p
  obtain ⟨k, f, y, hy⟩ := exists_interior_rep D j x
  exact ⟨k, Quotient.mk (D.autOrbitRel k α) y, by simp [← hy]⟩

variable [T2Space α]

private lemma interiorIsoRel_of_two_reps {j k₁ k₂ : J} (f₁ : j ⟶ k₁) (f₂ : j ⟶ k₂)
    {y₁ : coneInterior (D.edge k₁) α} {y₂ : coneInterior (D.edge k₂) α}
    (h : coneFaceMap (D.edgeEmbed f₁) y₁.1 = coneFaceMap (D.edgeEmbed f₂) y₂.1) :
    interiorIsoRel D ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ := by
  have hr : Set.range (D.edgeEmbed f₁) = Set.range (D.edgeEmbed f₂) := by
    rw [range_eq_support_of_coneFaceMap D f₁ y₁.2, h, ← range_eq_support_of_coneFaceMap D f₂ y₂.2]
  obtain ⟨φ, hφ⟩ := iso_of_range_edgeEmbed_eq D f₁ f₂ hr
  refine ⟨φ, (isClosedEmbedding_coneFaceMap (D.edgeEmbed f₂)).injective ?_⟩
  rw [← ContinuousMap.comp_apply, coneFaceMap_comp, ← D.edgeEmbed_comp]
  rw [show f₂ ≫ φ.inv = f₁ by rw [← hφ, Category.assoc, φ.hom_inv_id, Category.comp_id], h]

variable [CanonicallyOrderedAdd α]

private noncomputable def normalizeCone (p : Σ j : J, D.edge j → α) :
    Quotient (interiorIsoSetoid (α := α) D) :=
  let h := exists_interior_rep D p.1 p.2
  Quotient.mk (interiorIsoSetoid D) ⟨h.choose, h.choose_spec.choose_spec.choose⟩

private lemma normalizeCone_eq_mk_of_rep {j k : J} (f : j ⟶ k) (y : coneInterior (D.edge k) α)
    {x : D.edge j → α} (hxy : coneFaceMap (D.edgeEmbed f) y.1 = x) :
    normalizeCone D ⟨j, x⟩ = Quotient.mk (interiorIsoSetoid D) ⟨k, y⟩ := by
  dsimp [normalizeCone]; let h := exists_interior_rep D j x
  exact Quotient.sound (interiorIsoRel_of_two_reps D h.choose_spec.choose f
    (h.choose_spec.choose_spec.choose_spec.trans hxy.symm))

/-- Two interior points in `coneInterior (D.edge k₁) α` and `coneInterior (D.edge k₂) α` map to
the same point of `OrthantComplex D α` iff an isomorphism `φ : k₁ ≅ k₂` identifies them. -/
theorem OrthantComplex.chart_interior_eq_iff {k₁ k₂ : J} (y₁ : coneInterior (D.edge k₁) α)
    (y₂ : coneInterior (D.edge k₂) α) :
    OrthantComplex.chart D k₁ y₁.1 = OrthantComplex.chart D k₂ y₂.1 ↔
      ∃ φ : k₁ ≅ k₂, coneFaceMap (D.edgeEmbed φ.inv) y₁.1 = y₂.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ by rw [← hφ, OrthantComplex.chart_coneFaceMap]⟩
  have hwell : ∀ p q : Σ j : J, D.edge j → α,
      Relation.EqvGen (D.coneRel α) p q → normalizeCone D p = normalizeCone D q := fun p q heqv ↦ by
    induction heqv with
    | rel a b hab =>
      obtain ⟨f, hf⟩ := hab; obtain ⟨k, f₁, y, hy⟩ := exists_interior_rep D a.1 a.2
      rw [normalizeCone_eq_mk_of_rep D f₁ y hy, normalizeCone_eq_mk_of_rep D (f ≫ f₁) y
        (by rw [D.edgeEmbed_comp, ← coneFaceMap_comp, ContinuousMap.comp_apply, hy, hf])]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h1 := hwell ⟨k₁, y₁.1⟩ ⟨k₂, y₂.1⟩ (Quotient.exact h)
  rw [normalizeCone_eq_mk_of_rep D (𝟙 k₁) y₁ (by simp [D.edgeEmbed_id]),
    normalizeCone_eq_mk_of_rep D (𝟙 k₂) y₂ (by simp [D.edgeEmbed_id])] at h1
  exact Quotient.exact h1

/-- `OrthantComplex.stratumMap D j` is injective for every `j : J`. -/
theorem OrthantComplex.injective_stratumMap (j : J) :
    Function.Injective (OrthantComplex.stratumMap D j (α := α)) := fun q₁ q₂ h ↦ by
  rcases Quotient.exists_rep q₁ with ⟨y₁, rfl⟩; rcases Quotient.exists_rep q₂ with ⟨y₂, rfl⟩
  obtain ⟨φ, hφ⟩ := (OrthantComplex.chart_interior_eq_iff D y₁ y₂).mp h
  refine Quotient.sound ⟨CategoryTheory.Aut.of φ.symm, Subtype.ext ?_⟩
  change (D.autConeAction j α).smul (CategoryTheory.Aut.of φ.symm) y₂.1 = y₁.1
  rw [D.autConeAction_eq_faceMap j (.of φ.symm) y₂.1, ← hφ, ← ContinuousMap.comp_apply,
    coneFaceMap_comp, ← D.edgeEmbed_comp]
  change coneFaceMap (D.edgeEmbed (φ.symm.inv ≫ φ.inv)) y₁.1 = y₁.1; simp [D.edgeEmbed_id]

/-- Strata of non-isomorphic objects are disjoint in `OrthantComplex D α`. -/
theorem OrthantComplex.disjoint_range_stratumMap_of_not_isIsomorphic {j k : J}
    (hjk : ¬ CategoryTheory.IsIsomorphic j k) :
    Disjoint (Set.range (OrthantComplex.stratumMap D j (α := α)))
      (Set.range (OrthantComplex.stratumMap D k (α := α))) := by
  rw [Set.disjoint_left]; rintro p ⟨q₁, rfl⟩ ⟨q₂, hy₂⟩
  rcases Quotient.exists_rep q₁ with ⟨y₁, rfl⟩; rcases Quotient.exists_rep q₂ with ⟨y₂, rfl⟩
  obtain ⟨φ, _⟩ := (OrthantComplex.chart_interior_eq_iff D y₂ y₁).mp hy₂; exact hjk ⟨φ.symm⟩

/-- ACP Canonical Stratum Decomposition for `OrthantComplex D α`. -/
noncomputable def OrthantComplex.stratumEquiv :
    OrthantComplex D α ≃
      Σ c : Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J),
        Quotient (D.autOrbitRel c.out α) := by
  let F : (Σ c : Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J),
      Quotient (D.autOrbitRel c.out α)) → OrthantComplex D α :=
    fun ⟨c, q⟩ ↦ OrthantComplex.stratumMap D c.out q
  refine (Equiv.ofBijective F ⟨fun ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ h ↦ ?_, fun p ↦ ?_⟩).symm
  · by_cases hc : c₁ = c₂
    · subst hc; exact Sigma.ext rfl (heq_of_eq (OrthantComplex.injective_stratumMap D c₁.out h))
    · have hnot : ¬ CategoryTheory.IsIsomorphic c₁.out c₂.out := fun hφ ↦ hc <| by
        simpa [Quotient.out_eq] using
          Quotient.sound (s := CategoryTheory.isIsomorphicSetoid.{v, u} J) hφ
      exact False.elim <| (Set.disjoint_left.mp
        (OrthantComplex.disjoint_range_stratumMap_of_not_isIsomorphic D hnot))
        ⟨q₁, rfl⟩ ⟨q₂, h.symm⟩
  · obtain ⟨j, hp⟩ := OrthantComplex.exists_mem_range_stratumMap D p
    let c := Quotient.mk (CategoryTheory.isIsomorphicSetoid.{v, u} J) j
    obtain ⟨φ⟩ := Quotient.exact (Quotient.out_eq c).symm
    rw [OrthantComplex.range_stratumMap_eq_of_iso D φ] at hp
    obtain ⟨q, rfl⟩ := hp; exact ⟨⟨c, q⟩, rfl⟩

/-- Closedness of the chart overlap relation in `(D.edge k₁ → α) × (D.edge k₂ → α)`. -/
theorem isClosed_chart_eq (k₁ k₂ : J) :
    IsClosed {p : (D.edge k₁ → α) × (D.edge k₂ → α) |
      OrthantComplex.chart D k₁ p.1 = OrthantComplex.chart D k₂ p.2} := by
  classical
  let T := Finset (D.edge k₁) × Finset (D.edge k₂) × (D.edge k₂ → Option (D.edge k₁))
  let Valid (t : T) : Prop :=
    ∃ (m₁ m₂ : J) (f₁ : k₁ ⟶ m₁) (f₂ : k₂ ⟶ m₂) (φ : m₁ ≅ m₂),
      Set.range (D.edgeEmbed f₁) = t.1 ∧ Set.range (D.edgeEmbed f₂) = t.2.1 ∧
      ∀ e₂ : D.edge m₂, t.2.2 (D.edgeEmbed f₂ e₂) = some (D.edgeEmbed f₁ (D.edgeEmbed φ.hom e₂))
  let piece (t : T) : Set ((D.edge k₁ → α) × (D.edge k₂ → α)) :=
    {p | (∀ e ∉ t.1, p.1 e = 0) ∧ (∀ e ∉ t.2.1, p.2 e = 0) ∧
      ∀ e ∈ t.2.1, (t.2.2 e).elim True fun e₁ ↦ p.1 e₁ = p.2 e}
  have heq : {p : (D.edge k₁ → α) × (D.edge k₂ → α) |
      OrthantComplex.chart D k₁ p.1 = OrthantComplex.chart D k₂ p.2} =
      ⋃ t : {t // Valid t}, piece t.1 := by
    ext ⟨x₁, x₂⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    refine ⟨fun h ↦ ?_, fun ⟨⟨A₁, A₂, σ⟩, ⟨m₁, m₂, f₁, f₂, φ, hA₁, hA₂, hσ⟩, hx₁, hx₂, hxeq⟩ ↦ ?_⟩
    · obtain ⟨m₁, f₁, y₁, hy₁⟩ := exists_interior_rep D k₁ x₁
      obtain ⟨m₂, f₂, y₂, hy₂⟩ := exists_interior_rep D k₂ x₂
      obtain ⟨φ, hφ⟩ := (OrthantComplex.chart_interior_eq_iff D y₁ y₂).mp
        (by simpa [← hy₁, ← hy₂] using h)
      let σ : D.edge k₂ → Option (D.edge k₁) := fun e ↦
        if he : e ∈ Set.range (D.edgeEmbed f₂) then some (D.edgeEmbed f₁ (D.edgeEmbed φ.hom
          ((Equiv.ofInjective _ (D.edgeEmbed f₂).injective).symm ⟨e, he⟩))) else none
      have hσ : ∀ e₂ : D.edge m₂,
          σ (D.edgeEmbed f₂ e₂) = some (D.edgeEmbed f₁ (D.edgeEmbed φ.hom e₂)) := fun e₂ ↦ by
        dsimp only [σ]; split_ifs with hmem
        · have hs : (Equiv.ofInjective _ (D.edgeEmbed f₂).injective).symm
              ⟨D.edgeEmbed f₂ e₂, hmem⟩ = e₂ :=
            (Equiv.ofInjective _ (D.edgeEmbed f₂).injective).symm_apply_eq.mpr rfl
          rw [hs]
        · exact absurd ⟨e₂, rfl⟩ hmem
      refine ⟨((Set.range (D.edgeEmbed f₁)).toFinset, (Set.range (D.edgeEmbed f₂)).toFinset, σ),
        ⟨m₁, m₂, f₁, f₂, φ, by simp, by simp, hσ⟩,
        fun e he ↦ by dsimp only; rw [← hy₁, coneFaceMap_apply_of_notMem _ _ (by simpa using he)],
        fun e he ↦ by dsimp only; rw [← hy₂, coneFaceMap_apply_of_notMem _ _ (by simpa using he)],
        fun e he ↦ ?_⟩
      obtain ⟨e₂, rfl⟩ := Set.mem_toFinset.mp he
      dsimp only [Option.elim]; rw [hσ e₂]; dsimp only
      rw [← hy₁, coneFaceMap_apply_self, ← hy₂, coneFaceMap_apply_self, ← hφ]
      conv_rhs => rw [show e₂ = D.edgeEmbed φ.inv (D.edgeEmbed φ.hom e₂) from by
        rw [← D.edgeEmbed_comp_apply, φ.inv_hom_id, D.edgeEmbed_id_apply], coneFaceMap_apply_self]
    · let z₁ : D.edge m₁ → α := x₁ ∘ D.edgeEmbed f₁; let z₂ : D.edge m₂ → α := x₂ ∘ D.edgeEmbed f₂
      have hz₁ : coneFaceMap (D.edgeEmbed f₁) z₁ = x₁ := funext fun e ↦ by
        by_cases he : e ∈ Set.range (D.edgeEmbed f₁)
        · obtain ⟨_, rfl⟩ := he; simp [z₁]
        · rw [coneFaceMap_apply_of_notMem _ _ he]
          exact (hx₁ e fun hmem ↦ he (hA₁.symm ▸ Finset.mem_coe.mpr hmem)).symm
      have hz₂ : coneFaceMap (D.edgeEmbed f₂) z₂ = x₂ := funext fun e ↦ by
        by_cases he : e ∈ Set.range (D.edgeEmbed f₂)
        · obtain ⟨_, rfl⟩ := he; simp [z₂]
        · rw [coneFaceMap_apply_of_notMem _ _ he]
          exact (hx₂ e fun hmem ↦ he (hA₂.symm ▸ Finset.mem_coe.mpr hmem)).symm
      have hφz : coneFaceMap (D.edgeEmbed φ.inv) z₁ = z₂ := funext fun e₂ ↦ by
        conv_lhs => rw [show e₂ = D.edgeEmbed φ.inv (D.edgeEmbed φ.hom e₂) from by
          rw [← D.edgeEmbed_comp_apply, φ.inv_hom_id, D.edgeEmbed_id_apply], coneFaceMap_apply_self]
        have heq' := hxeq (D.edgeEmbed f₂ e₂) (by rw [← Finset.mem_coe, ← hA₂]; exact ⟨e₂, rfl⟩)
        rw [hσ e₂] at heq'; simpa [z₁, z₂] using heq'
      rw [← hz₁, OrthantComplex.chart_coneFaceMap, ← hz₂, OrthantComplex.chart_coneFaceMap,
        ← hφz, OrthantComplex.chart_coneFaceMap]
  rw [heq]; refine isClosed_iUnion_of_finite fun ⟨t, _⟩ ↦ ?_
  rw [show piece t = (⋂ e : {e : D.edge k₁ // e ∉ t.1}, {p | p.1 e.1 = 0}) ∩
      (⋂ e : {e : D.edge k₂ // e ∉ t.2.1}, {p | p.2 e.1 = 0}) ∩
      (⋂ e : t.2.1, {p | (t.2.2 e.1).elim True fun e₁ ↦ p.1 e₁ = p.2 e.1}) by
    ext p; simp [piece, and_assoc]]
  refine ((isClosed_iInter fun e ↦ isClosed_eq ((continuous_apply e.1).comp continuous_fst)
    continuous_const).inter (isClosed_iInter fun e ↦ isClosed_eq ((continuous_apply e.1).comp
    continuous_snd) continuous_const)).inter (isClosed_iInter fun e ↦ ?_)
  rcases hopt : t.2.2 e.1 with _ | e₁
  · simp [isClosed_univ]
  · exact isClosed_eq ((continuous_apply e₁).comp continuous_fst)
      ((continuous_apply e.1).comp continuous_snd)

end Decomposition

section Hausdorff

variable {J : Type u} [Category.{v} J] (D : OrthantDiagram.{w, v, u} J)

private theorem t2Space_of_compact_surj_closedRel {K Y : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [TopologicalSpace Y] (π : K → Y) (hcont : Continuous π)
    (hsurj : Function.Surjective π)
    (hopen : ∀ U : Set Y, IsOpen (π ⁻¹' U) → IsOpen U)
    (hs : IsClosed {p : K × K | π p.1 = π p.2}) : T2Space Y := by
  have hclosed : IsClosedMap π := fun C hC ↦ by
    rw [← isOpen_compl_iff]; refine hopen _ ?_; rw [preimage_compl]
    have hpre : π ⁻¹' (π '' C) = Prod.snd '' ((C ×ˢ Set.univ) ∩ {p | π p.1 = π p.2}) := by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨(x, y), ⟨⟨hx, trivial⟩, hxy⟩, rfl⟩,
        fun ⟨⟨x, _⟩, ⟨⟨hx, _⟩, hxy⟩, hy⟩ ↦ hy ▸ ⟨x, hx, hxy⟩⟩
    rw [hpre]
    exact (((hC.isCompact.prod isCompact_univ).inter_right hs).image
      continuous_snd).isClosed.isOpen_compl
  have : T1Space Y := ⟨fun q ↦ by
    obtain ⟨x, rfl⟩ := hsurj q; simpa using hclosed {x} isClosed_singleton⟩
  refine ⟨fun {p q} hpq ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj p; obtain ⟨y, rfl⟩ := hsurj q
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := normal_separation
    (isClosed_singleton.preimage hcont) (isClosed_singleton.preimage hcont)
    (Set.disjoint_left.mpr fun z hzx hzy ↦ hpq (hzx.symm.trans hzy))
  refine ⟨(π '' Uᶜ)ᶜ, (π '' Vᶜ)ᶜ, (hclosed _ hU.isClosed_compl).isOpen_compl,
    (hclosed _ hV.isClosed_compl).isOpen_compl,
    fun ⟨z, hzU, hzx⟩ ↦ hzU (hxU hzx), fun ⟨z, hzV, hzy⟩ ↦ hzV (hyV hzy),
    Set.disjoint_left.mpr fun r hrU hrV ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hsurj r
  exact hUV.le_bot ⟨by_contra fun h ↦ hrU ⟨z, h, rfl⟩, by_contra fun h ↦ hrV ⟨z, h, rfl⟩⟩

/-- `ExtendedConeComplex D` is Hausdorff whenever `IsFaceDiagram D` holds and `J` has finitely
many isomorphism classes. -/
theorem t2Space_extendedConeComplex [IsFaceDiagram D]
    [Finite (Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J))] :
    T2Space (ExtendedConeComplex D) := by
  classical
  let S := isoClassRepFinset J
  let K := Σ k : S, ExtendedOrthant (D.edge k.1)
  let π : K → ExtendedConeComplex D := fun ⟨k, x⟩ ↦ OrthantComplex.chart D k.1 x
  refine t2Space_of_compact_surj_closedRel π
    (continuous_sigma_iff.mpr fun k ↦ (OrthantComplex.chart D k.1).continuous)
    (fun p ↦ by
      obtain ⟨j, x, rfl⟩ := OrthantComplex.exists_chart_eq D p
      obtain ⟨k, hkS, ⟨φ⟩⟩ := exists_mem_isoClassRepFinset j
      exact ⟨⟨⟨k, hkS⟩, coneFaceMap (D.edgeEmbed φ.inv) x⟩, by simp [π]⟩)
    (fun U hU ↦ isOpen_coinduced.mpr <| isOpen_sigma_iff.mpr fun j ↦ by
      obtain ⟨k, hkS, ⟨φ⟩⟩ := exists_mem_isoClassRepFinset j
      have hpre : OrthantComplex.chart D j ⁻¹' U = coneFaceMap (D.edgeEmbed φ.inv) ⁻¹'
          ((π ⁻¹' U).preimage
            (Sigma.mk (β := fun s : S ↦ ExtendedOrthant (D.edge s.1)) ⟨k, hkS⟩)) := by
        ext x; simp [π]
      change IsOpen (OrthantComplex.chart D j ⁻¹' U); rw [hpre]
      exact (isOpen_sigma_iff.mp hU _).preimage (coneFaceMap (D.edgeEmbed φ.inv)).continuous) ?_
  rw [show {p : K × K | π p.1 = π p.2} =
      ⋃ k : S × S, Prod.map (Sigma.mk k.1) (Sigma.mk k.2) ''
        {q : ExtendedOrthant (D.edge k.1.1) × ExtendedOrthant (D.edge k.2.1) |
          OrthantComplex.chart D k.1.1 q.1 = OrthantComplex.chart D k.2.1 q.2} by
    ext ⟨⟨k₁, x₁⟩, ⟨k₂, x₂⟩⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    refine ⟨fun h ↦ ⟨(k₁, k₂), (x₁, x₂), h, rfl⟩, ?_⟩
    rintro ⟨⟨k₁', k₂'⟩, ⟨y₁, y₂⟩, hy, hxy⟩
    rcases Prod.ext_iff.mp hxy with ⟨h₁, h₂⟩; cases h₁; cases h₂; exact hy]
  exact isClosed_iUnion_of_finite fun k ↦
    ((IsClosedEmbedding.sigmaMk (σ := fun s : S ↦ ExtendedOrthant (D.edge s.1))).prodMap
      (IsClosedEmbedding.sigmaMk (σ := fun s : S ↦ ExtendedOrthant (D.edge s.1)))).isClosedMap
      _ (isClosed_chart_eq D k.1.1 k.2.1)

/-- `ConeComplex D` is Hausdorff whenever `IsFaceDiagram D` holds and `J` has finitely many
isomorphism classes. -/
theorem t2Space_coneComplex [IsFaceDiagram D]
    [Finite (Quotient (CategoryTheory.isIsomorphicSetoid.{v, u} J))] :
    T2Space (ConeComplex D) :=
  have := t2Space_extendedConeComplex D
  (ConeComplex.isOpenEmbedding_toExtended D).isEmbedding.t2Space

end Hausdorff

end StratumDecomposition

/-! ### 5. Morphisms of Orthant Diagrams and Cone Complexes -/

section Hom

/-- Morphism of orthant cone diagrams `D₁ → D₂` consisting of a functor `toFunctor : J₁ ⥤ J₂`,
coordinate embeddings `edgeMap`, and positive scaling factors `scale` commuting with face
morphisms. -/
structure ConeComplexHom {J₁ : Type u} [Category.{v} J₁] {J₂ : Type*} [Category J₂]
    (D₁ : OrthantDiagram.{w} J₁) (D₂ : OrthantDiagram J₂) where
  /-- Underlying functor on indexing categories. -/
  toFunctor : J₁ ⥤ J₂
  /-- Coordinate embedding `D₁.edge j ↪ D₂.edge (toFunctor.obj j)` on each cone. -/
  edgeMap : ∀ j : J₁, D₁.edge j ↪ D₂.edge (toFunctor.obj j)
  /-- Positive scaling weights on each cone's coordinates. -/
  scale : ∀ j : J₁, D₁.edge j → ℝ≥0
  /-- Strict positivity of every coordinate scaling weight. -/
  scale_pos : ∀ (j : J₁) (e : D₁.edge j), 0 < scale j e
  /-- Compatibility of `edgeMap` with face embeddings. -/
  edgeMap_comm : ∀ {j k : J₁} (f : j ⟶ k) (e : D₁.edge k),
    edgeMap j (D₁.edgeEmbed f e) = D₂.edgeEmbed (toFunctor.map f) (edgeMap k e)
  /-- Invariance of `scale` along face embeddings. -/
  scale_comm : ∀ {j k : J₁} (f : j ⟶ k) (e : D₁.edge k),
    scale j (D₁.edgeEmbed f e) = scale k e

namespace ConeComplexHom

variable {J₁ : Type*} [Category J₁] {J₂ : Type*} [Category J₂] {J₃ : Type*} [Category J₃]
  {D₁ : OrthantDiagram J₁} {D₂ : OrthantDiagram J₂} {D₃ : OrthantDiagram J₃}

/-- Construct a `ConeComplexHom` from positive integer scaling factors `s : ∀ j, D₁.edge j → ℕ+`. -/
def ofPNat (toFunctor : J₁ ⥤ J₂) (edgeMap : ∀ j : J₁, D₁.edge j ↪ D₂.edge (toFunctor.obj j))
    (s : ∀ j : J₁, D₁.edge j → ℕ+)
    (edgeMap_comm : ∀ {j k : J₁} (f : j ⟶ k) (e : D₁.edge k),
      edgeMap j (D₁.edgeEmbed f e) = D₂.edgeEmbed (toFunctor.map f) (edgeMap k e))
    (s_comm : ∀ {j k : J₁} (f : j ⟶ k) (e : D₁.edge k), s j (D₁.edgeEmbed f e) = s k e) :
    ConeComplexHom D₁ D₂ where
  toFunctor := toFunctor; edgeMap := edgeMap; scale j e := (s j e : ℝ≥0)
  scale_pos j e := Nat.cast_pos.mpr (s j e).pos
  edgeMap_comm := edgeMap_comm; scale_comm f e := by rw [s_comm f e]

/-- Identity morphism on `D₁`. -/
def id (D₁ : OrthantDiagram J₁) : ConeComplexHom D₁ D₁ where
  toFunctor := Functor.id J₁; edgeMap j := Function.Embedding.refl (D₁.edge j)
  scale _ _ := 1; scale_pos _ _ := one_pos; edgeMap_comm _ _ := rfl; scale_comm _ _ := rfl

/-- Composition of `ConeComplexHom`. -/
def comp (Ψ : ConeComplexHom D₂ D₃) (Φ : ConeComplexHom D₁ D₂) : ConeComplexHom D₁ D₃ where
  toFunctor := Φ.toFunctor ⋙ Ψ.toFunctor
  edgeMap j := (Φ.edgeMap j).trans (Ψ.edgeMap (Φ.toFunctor.obj j))
  scale j e := Ψ.scale (Φ.toFunctor.obj j) (Φ.edgeMap j e) * Φ.scale j e
  scale_pos j e := mul_pos (Ψ.scale_pos _ _) (Φ.scale_pos _ _)
  edgeMap_comm f e := by
    simp only [Function.Embedding.trans_apply, Functor.comp_map]
    rw [Φ.edgeMap_comm, Ψ.edgeMap_comm]
  scale_comm f e := by rw [Φ.edgeMap_comm, Ψ.scale_comm, Φ.scale_comm]

section Map

variable {α : Type*} [AddCommMonoid α] [DistribMulAction ℝ≥0 α] [TopologicalSpace α]
  [ContinuousConstSMul ℝ≥0 α]

/-- Cone-level continuous map `(D₁.edge j → α) → (D₂.edge (Φ.toFunctor.obj j) → α)`. -/
noncomputable def chartMap (Φ : ConeComplexHom D₁ D₂) (j : J₁) :
    C(D₁.edge j → α, D₂.edge (Φ.toFunctor.obj j) → α) :=
  (coneFaceMap (Φ.edgeMap j)).comp (coneScale (Φ.scale j))

private lemma chartMap_comm (Φ : ConeComplexHom D₁ D₂) {j k : J₁} (f : j ⟶ k)
    (x : D₁.edge k → α) :
    coneFaceMap (D₂.edgeEmbed (Φ.toFunctor.map f)) (Φ.chartMap k x) =
      Φ.chartMap j (coneFaceMap (D₁.edgeEmbed f) x) := by
  change ((coneFaceMap (D₂.edgeEmbed (Φ.toFunctor.map f))).comp (coneFaceMap (Φ.edgeMap k)))
      (coneScale (Φ.scale k) x) =
    coneFaceMap (Φ.edgeMap j) (coneScale (Φ.scale j) (coneFaceMap (D₁.edgeEmbed f) x))
  rw [coneFaceMap_comp, ← coneFaceMap_coneScale (D₁.edgeEmbed f) (Φ.scale_comm f) x,
    ← ContinuousMap.comp_apply (coneFaceMap (Φ.edgeMap j)), coneFaceMap_comp]
  congr 2; exact Function.Embedding.ext fun e ↦ (Φ.edgeMap_comm f e).symm

/-- Continuous map `OrthantComplex D₁ α → OrthantComplex D₂ α` induced by `ConeComplexHom`. -/
noncomputable def map (Φ : ConeComplexHom D₁ D₂) :
    C(OrthantComplex D₁ α, OrthantComplex D₂ α) where
  toFun := Quotient.map' (fun p ↦ ⟨Φ.toFunctor.obj p.1, Φ.chartMap p.1 p.2⟩) fun _ _ h ↦ by
    induction h with
    | rel a b hab =>
      obtain ⟨f, hf⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨Φ.toFunctor.map f, by dsimp; rw [← hf, chartMap_comm]⟩
    | refl _ => exact Relation.EqvGen.refl _ | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  continuous_toFun := Continuous.quotient_map' (continuous_sigma_iff.mpr fun j ↦
    (continuous_sigmaMk (σ := fun j₂ : J₂ ↦ D₂.edge j₂ → α)).comp (Φ.chartMap j).continuous) _

/-- Induced continuous map `ConeComplex D₁ → ConeComplex D₂`. -/
noncomputable abbrev mapCone (Φ : ConeComplexHom D₁ D₂) : C(ConeComplex D₁, ConeComplex D₂) := Φ.map

/-- Induced continuous map `ExtendedConeComplex D₁ → ExtendedConeComplex D₂`. -/
noncomputable abbrev mapExtended (Φ : ConeComplexHom D₁ D₂) :
    C(ExtendedConeComplex D₁, ExtendedConeComplex D₂) := Φ.map

/-- `Φ.map` commutes with charts. -/
@[simp, grind =] theorem map_chart (Φ : ConeComplexHom D₁ D₂) (j : J₁) (x : D₁.edge j → α) :
    Φ.map (OrthantComplex.chart D₁ j x) =
      OrthantComplex.chart D₂ (Φ.toFunctor.obj j) (Φ.chartMap j x) := rfl

/-- `ConeComplexHom.mapCone` commutes with `ConeComplex.toExtended`. -/
@[simp, grind =] theorem toExtended_mapCone (Φ : ConeComplexHom D₁ D₂) (p : ConeComplex D₁) :
    ConeComplex.toExtended D₂ (Φ.mapCone p) = Φ.mapExtended (ConeComplex.toExtended D₁ p) := by
  induction p using Quotient.ind with
  | _ q =>
    obtain ⟨j, x⟩ := q
    change ConeComplex.toExtended D₂ (Φ.map (OrthantComplex.chart D₁ j x)) =
      Φ.map (ConeComplex.toExtended D₁ (OrthantComplex.chart D₁ j x))
    simp [chartMap]

/-- Identity `ConeComplexHom` induces the identity continuous map. -/
@[simp, grind =] theorem map_id (D₁ : OrthantDiagram J₁) :
    (ConeComplexHom.id D₁).map (α := α) = ContinuousMap.id (OrthantComplex D₁ α) := by
  ext p; induction p using Quotient.ind with
  | _ q =>
    obtain ⟨j, x⟩ := q
    change (ConeComplexHom.id D₁).map (OrthantComplex.chart D₁ j x) = OrthantComplex.chart D₁ j x
    simp [id, chartMap, coneScale_def]

/-- Composition of `ConeComplexHom` induces composition of continuous maps. -/
theorem map_comp (Ψ : ConeComplexHom D₂ D₃) (Φ : ConeComplexHom D₁ D₂) :
    (Ψ.comp Φ).map (α := α) = Ψ.map.comp Φ.map := by
  ext p; induction p using Quotient.ind with
  | _ q =>
    obtain ⟨j, x⟩ := q
    change (Ψ.comp Φ).map (OrthantComplex.chart D₁ j x) =
      Ψ.map (Φ.map (OrthantComplex.chart D₁ j x))
    rw [map_chart, map_chart, map_chart]; congr 1
    dsimp only [comp, chartMap, ContinuousMap.comp_apply]
    rw [← coneFaceMap_coneScale (Φ.edgeMap j) (fun _ ↦ rfl), ← ContinuousMap.comp_apply,
      coneFaceMap_comp, ← ContinuousMap.comp_apply (coneScale _), coneScale_comp]; rfl

end Map

section Criteria

private noncomputable def chartHomeomorphOfSurj {α : Type*} [AddCommMonoid α]
    [DistribMulAction ℝ≥0 α] [TopologicalSpace α] [ContinuousConstSMul ℝ≥0 α]
    (Φ : ConeComplexHom D₁ D₂) (hsurj : ∀ j, Function.Surjective (Φ.edgeMap j)) (j : J₁) :
    (D₁.edge j → α) ≃ₜ (D₂.edge (Φ.toFunctor.obj j) → α) :=
  (coneScaleHomeomorph (Φ.scale_pos j)).trans
    { toFun := coneFaceMap (Φ.edgeMap j), invFun := fun y ↦ y ∘ Φ.edgeMap j
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ funext fun b ↦ by obtain ⟨a, rfl⟩ := hsurj j b; simp
      continuous_toFun := (coneFaceMap (Φ.edgeMap j)).continuous
      continuous_invFun := continuous_pi fun a ↦ continuous_apply (Φ.edgeMap j a) }

/-- `Φ.map` is surjective whenever `Φ.toFunctor` is essentially surjective and every
`Φ.edgeMap j` is surjective. -/
theorem surjective_map {α : Type*} [AddCommMonoid α] [DistribMulAction ℝ≥0 α]
    [TopologicalSpace α] [ContinuousConstSMul ℝ≥0 α] (Φ : ConeComplexHom D₁ D₂)
    (hess : ∀ k : J₂, ∃ j : J₁, Nonempty (Φ.toFunctor.obj j ≅ k))
    (hsurj : ∀ j : J₁, Function.Surjective (Φ.edgeMap j)) :
    Function.Surjective (Φ.map (α := α)) := fun p ↦ by
  obtain ⟨k, y, rfl⟩ := OrthantComplex.exists_chart_eq D₂ p; obtain ⟨j, ⟨φ⟩⟩ := hess k
  let x := (chartHomeomorphOfSurj Φ hsurj j).symm (coneFaceMap (D₂.edgeEmbed φ.hom) y)
  refine ⟨OrthantComplex.chart D₁ j x, ?_⟩; rw [map_chart]
  change OrthantComplex.chart D₂ (Φ.toFunctor.obj j) (chartHomeomorphOfSurj Φ hsurj j x) = _
  rw [Homeomorph.apply_symm_apply]; exact OrthantComplex.chart_coneFaceMap D₂ φ.hom y

private lemma smul_pos_iff {α : Type*} [AddCommMonoid α] [PartialOrder α] [CanonicallyOrderedAdd α]
    [DistribMulAction ℝ≥0 α] {c : ℝ≥0} {a : α} (hc : 0 < c) : 0 < c • a ↔ 0 < a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    have ha : a = 0 := (lt_or_eq_of_le (zero_le : 0 ≤ a)).resolve_left hnot |>.symm
    simp [ha] at h
  · have hne : c • a ≠ 0 := fun h0 ↦
      h.ne' (by simpa [hc.ne'] using congrArg (fun z ↦ c⁻¹ • z) h0)
    exact (zero_le : 0 ≤ c • a).lt_iff_ne.mpr hne.symm

private noncomputable def mapInterior {α : Type*} [AddCommMonoid α] [PartialOrder α]
    [CanonicallyOrderedAdd α] [DistribMulAction ℝ≥0 α] [TopologicalSpace α]
    [ContinuousConstSMul ℝ≥0 α] (Φ : ConeComplexHom D₁ D₂)
    (hsurj : ∀ j : J₁, Function.Surjective (Φ.edgeMap j)) (m : J₁)
    (z : coneInterior (D₁.edge m) α) : coneInterior (D₂.edge (Φ.toFunctor.obj m)) α :=
  ⟨Φ.chartMap m z.1, fun e₂ ↦ by
    obtain ⟨e₁, rfl⟩ := hsurj m e₂
    simpa [chartMap] using (smul_pos_iff (Φ.scale_pos m e₁)).mpr (z.2 e₁)⟩

/-- `Φ.map` is injective whenever `D₁`, `D₂` are face diagrams, `Φ.edgeMap` is surjective, and
isomorphisms in the image lift to `J₁`. -/
theorem injective_map {α : Type*} [AddCommMonoid α] [PartialOrder α] [CanonicallyOrderedAdd α]
    [DistribMulAction ℝ≥0 α] [TopologicalSpace α] [T2Space α] [ContinuousConstSMul ℝ≥0 α]
    (Φ : ConeComplexHom D₁ D₂) [IsFaceDiagram D₁] [IsFaceDiagram D₂]
    (hsurj : ∀ j : J₁, Function.Surjective (Φ.edgeMap j))
    (hlift : ∀ {j₁ j₂ : J₁} (ψ : Φ.toFunctor.obj j₁ ≅ Φ.toFunctor.obj j₂),
      ∃ φ : j₁ ≅ j₂, Φ.toFunctor.mapIso φ = ψ) : Function.Injective (Φ.map (α := α)) := by
  intro p₁ p₂ hp
  obtain ⟨k₁, y₁, rfl⟩ := OrthantComplex.exists_chart_eq D₁ p₁
  obtain ⟨m₁, f₁, z₁, hz₁⟩ := exists_interior_rep D₁ k₁ y₁
  rw [← hz₁, OrthantComplex.chart_coneFaceMap] at hp ⊢
  obtain ⟨k₂, y₂, rfl⟩ := OrthantComplex.exists_chart_eq D₁ p₂
  obtain ⟨m₂, f₂, z₂, hz₂⟩ := exists_interior_rep D₁ k₂ y₂
  rw [← hz₂, OrthantComplex.chart_coneFaceMap] at hp ⊢
  obtain ⟨ψ, hψ⟩ := (OrthantComplex.chart_interior_eq_iff D₂
    (mapInterior Φ hsurj m₁ z₁) (mapInterior Φ hsurj m₂ z₂)).mp (by simpa [mapInterior] using hp)
  obtain ⟨φ, rfl⟩ := hlift ψ
  have heq : Φ.chartMap m₂ (coneFaceMap (D₁.edgeEmbed φ.inv) z₁.1) = Φ.chartMap m₂ z₂.1 := by
    change _ = (mapInterior Φ hsurj m₂ z₂).1; rw [← hψ, ← chartMap_comm Φ φ.inv z₁.1]; rfl
  rw [← (chartHomeomorphOfSurj Φ hsurj m₂).injective heq, OrthantComplex.chart_coneFaceMap]

/-- `Φ.map` is a closed topological embedding whenever `D₁`, `D₂` are face diagrams, `Φ.edgeMap` is
surjective, and isomorphisms in the image lift to `J₁`. -/
theorem isClosedEmbedding_map {α : Type*} [AddCommMonoid α] [PartialOrder α]
    [CanonicallyOrderedAdd α] [DistribMulAction ℝ≥0 α] [TopologicalSpace α] [T2Space α]
    [ContinuousConstSMul ℝ≥0 α] (Φ : ConeComplexHom D₁ D₂)
    [IsFaceDiagram D₁] [IsFaceDiagram D₂]
    (hsurj : ∀ j : J₁, Function.Surjective (Φ.edgeMap j))
    (hlift : ∀ {j₁ j₂ : J₁} (ψ : Φ.toFunctor.obj j₁ ≅ Φ.toFunctor.obj j₂),
      ∃ φ : j₁ ≅ j₂, Φ.toFunctor.mapIso φ = ψ) :
    IsClosedEmbedding (Φ.map (α := α)) := by
  classical
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap Φ.map.continuous
    (Φ.injective_map hsurj hlift) fun C hC ↦ ?_
  rw [← isOpen_compl_iff]
  refine isOpen_coinduced.mpr (isOpen_sigma_iff.mpr fun k ↦ ?_)
  change IsOpen (OrthantComplex.chart D₂ k ⁻¹' (Φ.map '' C)ᶜ)
  rw [preimage_compl, isOpen_compl_iff]
  let P (S : Set (D₂.edge k)) : Prop :=
    ∃ (m₁ : J₁) (h : k ⟶ Φ.toFunctor.obj m₁), Set.range (D₂.edgeEmbed h) = S
  let mS (S : {S : Set (D₂.edge k) // P S}) : J₁ := S.2.choose
  let hS (S : {S : Set (D₂.edge k) // P S}) : k ⟶ Φ.toFunctor.obj (mS S) := S.2.choose_spec.choose
  have hrS (S : {S : Set (D₂.edge k) // P S}) : Set.range (D₂.edgeEmbed (hS S)) = S.1 :=
    S.2.choose_spec.choose_spec
  have hpre : OrthantComplex.chart D₂ k ⁻¹' (Φ.map '' C) =
      ⋃ S : {S : Set (D₂.edge k) // P S},
        coneFaceMap (D₂.edgeEmbed (hS S)) ''
          (Φ.chartMap (mS S) '' (OrthantComplex.chart D₁ (mS S) ⁻¹' C)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨p, hpC, hpx⟩
      obtain ⟨j₁, x₁, rfl⟩ := OrthantComplex.exists_chart_eq D₁ p
      obtain ⟨m₁, f₁, z₁, hz₁⟩ := exists_interior_rep D₁ j₁ x₁
      rw [← hz₁, OrthantComplex.chart_coneFaceMap] at hpC hpx
      obtain ⟨m₂, f₂, y₂, hy₂⟩ := exists_interior_rep D₂ k x
      have hchart : OrthantComplex.chart D₂ (Φ.toFunctor.obj m₁) (mapInterior Φ hsurj m₁ z₁).1 =
          OrthantComplex.chart D₂ m₂ y₂.1 := by
        simpa [mapInterior, ← hy₂] using hpx
      obtain ⟨ψ, hψ⟩ := (OrthantComplex.chart_interior_eq_iff D₂
        (mapInterior Φ hsurj m₁ z₁) y₂).mp hchart
      let h : k ⟶ Φ.toFunctor.obj m₁ := f₂ ≫ ψ.inv
      have hfx : coneFaceMap (D₂.edgeEmbed h) (Φ.chartMap m₁ z₁.1) = x := by
        rw [D₂.edgeEmbed_comp, ← coneFaceMap_comp, ContinuousMap.comp_apply]
        simpa [mapInterior, ← hy₂] using congrArg (coneFaceMap (D₂.edgeEmbed f₂)) hψ
      let S : {S : Set (D₂.edge k) // P S} := ⟨Set.range (D₂.edgeEmbed h), ⟨m₁, h, rfl⟩⟩
      obtain ⟨ω, hω⟩ := iso_of_range_edgeEmbed_eq D₂ h (hS S) (hrS S).symm
      obtain ⟨φ, hφ⟩ := hlift ω
      let zS : D₁.edge (mS S) → α := coneFaceMap (D₁.edgeEmbed φ.inv) z₁.1
      refine ⟨S, Φ.chartMap (mS S) zS, ⟨zS, ?_, rfl⟩, ?_⟩
      · change OrthantComplex.chart D₁ (mS S) zS ∈ C
        simpa [zS] using hpC
      · rw [show Φ.chartMap (mS S) zS =
            coneFaceMap (D₂.edgeEmbed (Φ.toFunctor.map φ.inv)) (Φ.chartMap m₁ z₁.1) from
          (Φ.chartMap_comm φ.inv z₁.1).symm,
          ← ContinuousMap.comp_apply, coneFaceMap_comp, ← D₂.edgeEmbed_comp,
          show hS S ≫ Φ.toFunctor.map φ.inv = h by
            have hinv : Φ.toFunctor.map φ.inv = ω.inv := by rw [← hφ]; rfl
            rw [hinv, ← hω, Category.assoc, ω.hom_inv_id, Category.comp_id]]
        exact hfx
    · rintro ⟨S, _, ⟨z, hzC, rfl⟩, hyx⟩
      refine ⟨OrthantComplex.chart D₁ (mS S) z, hzC, ?_⟩
      rw [Φ.map_chart, ← hyx, OrthantComplex.chart_coneFaceMap]
  rw [hpre]
  refine isClosed_iUnion_of_finite fun S ↦ isClosedMap_coneFaceMap (D₂.edgeEmbed (hS S)) _ ?_
  exact (chartHomeomorphOfSurj Φ hsurj (mS S)).isClosedMap _
    (hC.preimage (OrthantComplex.chart D₁ (mS S)).continuous)

/-- `Φ.mapExtended` is a closed topological embedding whenever `D₁`, `D₂` are face diagrams,
`Φ.edgeMap` is surjective, and isomorphisms in the image lift to `J₁`. -/
theorem isClosedEmbedding_mapExtended (Φ : ConeComplexHom D₁ D₂)
    [IsFaceDiagram D₁] [IsFaceDiagram D₂]
    (hsurj : ∀ j : J₁, Function.Surjective (Φ.edgeMap j))
    (hlift : ∀ {j₁ j₂ : J₁} (ψ : Φ.toFunctor.obj j₁ ≅ Φ.toFunctor.obj j₂),
      ∃ φ : j₁ ≅ j₂, Φ.toFunctor.mapIso φ = ψ) : IsClosedEmbedding Φ.mapExtended :=
  Φ.isClosedEmbedding_map hsurj hlift

/-- `Φ.mapCone` is a closed topological embedding whenever `D₁`, `D₂` are face diagrams,
`Φ.edgeMap` is surjective, and isomorphisms in the image lift to `J₁`. -/
theorem isClosedEmbedding_mapCone (Φ : ConeComplexHom D₁ D₂)
    [IsFaceDiagram D₁] [IsFaceDiagram D₂]
    (hsurj : ∀ j : J₁, Function.Surjective (Φ.edgeMap j))
    (hlift : ∀ {j₁ j₂ : J₁} (ψ : Φ.toFunctor.obj j₁ ≅ Φ.toFunctor.obj j₂),
      ∃ φ : j₁ ≅ j₂, Φ.toFunctor.mapIso φ = ψ) : IsClosedEmbedding Φ.mapCone :=
  Φ.isClosedEmbedding_map hsurj hlift

/-- Homeomorphism `ExtendedConeComplex D₁ ≃ₜ ExtendedConeComplex D₂`. -/
noncomputable def homeomorphExtended (Φ : ConeComplexHom D₁ D₂)
    [IsFaceDiagram D₁] [IsFaceDiagram D₂]
    (hess : ∀ k : J₂, ∃ j : J₁, Nonempty (Φ.toFunctor.obj j ≅ k))
    (hsurj : ∀ j : J₁, Function.Surjective (Φ.edgeMap j))
    (hlift : ∀ {j₁ j₂ : J₁} (ψ : Φ.toFunctor.obj j₁ ≅ Φ.toFunctor.obj j₂),
      ∃ φ : j₁ ≅ j₂, Φ.toFunctor.mapIso φ = ψ) :
    ExtendedConeComplex D₁ ≃ₜ ExtendedConeComplex D₂ :=
  (Φ.isClosedEmbedding_mapExtended hsurj hlift).toHomeomorphOfSurjective
    (Φ.surjective_map hess hsurj)

/-- Homeomorphism `ConeComplex D₁ ≃ₜ ConeComplex D₂`. -/
noncomputable def homeomorphCone (Φ : ConeComplexHom D₁ D₂)
    [IsFaceDiagram D₁] [IsFaceDiagram D₂]
    (hess : ∀ k : J₂, ∃ j : J₁, Nonempty (Φ.toFunctor.obj j ≅ k))
    (hsurj : ∀ j : J₁, Function.Surjective (Φ.edgeMap j))
    (hlift : ∀ {j₁ j₂ : J₁} (ψ : Φ.toFunctor.obj j₁ ≅ Φ.toFunctor.obj j₂),
      ∃ φ : j₁ ≅ j₂, Φ.toFunctor.mapIso φ = ψ) :
    ConeComplex D₁ ≃ₜ ConeComplex D₂ :=
  (Φ.isClosedEmbedding_mapCone hsurj hlift).toHomeomorphOfSurjective (Φ.surjective_map hess hsurj)

end Criteria

end ConeComplexHom

end Hom

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witness

/-- Wrapper index type for subsets of `Fin 2` carrying the face-contraction category. -/
structure FinTwoSubset where
  /-- Underlying subset of `Fin 2`. -/
  supp : Finset (Fin 2)
  deriving DecidableEq, Fintype

/-- Face-contraction category on `FinTwoSubset`, where `s ⟶ t` is `t.supp ↪ s.supp`. -/
instance instCategoryFinTwoSubset : Category FinTwoSubset where
  Hom s t := (t.supp ↪ s.supp); id s := Function.Embedding.refl s.supp
  comp f g := g.trans f; id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

/-- Folded 2-orthant cone diagram on `FinTwoSubset` whose top cone carries an `S₂` swap action. -/
def finTwoSubsetDiagram : OrthantDiagram FinTwoSubset where
  edge s := s.supp; edgeEmbed f := f; edgeEmbed_id _ := rfl; edgeEmbed_comp _ _ := rfl

/-- `finTwoSubsetDiagram` satisfies `IsFaceDiagram`. -/
instance : IsFaceDiagram finTwoSubsetDiagram where
  exists_edgeEmbed_range_eq s S := by
    classical
    let t : FinTwoSubset := ⟨s.supp.filter (fun x ↦ ∃ hx : x ∈ s.supp, (⟨x, hx⟩ : s.supp) ∈ S)⟩
    refine ⟨t, ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩, ?_⟩
    ext ⟨x, hx⟩
    exact ⟨fun ⟨⟨_, hy⟩, h⟩ ↦ h ▸ (Finset.mem_filter.mp hy).2.2,
      fun hxS ↦ ⟨⟨x, Finset.mem_filter.mpr ⟨hx, hx, hxS⟩⟩, rfl⟩⟩
  factor_of_range_subset {j k₁ k₂} f g hfg := by
    classical
    let f' : k₁.supp ↪ j.supp := f; let g' : k₂.supp ↪ j.supp := g
    refine ⟨⟨fun a ↦ (Equiv.ofInjective g' g'.injective).symm ⟨f' a, hfg ⟨a, rfl⟩⟩,
      fun a₁ a₂ h ↦ f'.injective (Subtype.ext_iff.mp <| by
        simpa [Equiv.ofInjective_apply, Equiv.apply_symm_apply] using congrArg g' h)⟩,
      Function.Embedding.ext fun a ↦
        congrArg Subtype.val ((Equiv.ofInjective g' g'.injective).apply_symm_apply _)⟩
  isIso_of_surjective_edgeEmbed {j k} f hsurj := by
    let f' : k.supp ↪ j.supp := f; let e := Equiv.ofBijective f' ⟨f'.injective, hsurj⟩
    refine ⟨⟨⟨e.symm, e.symm.injective⟩,
      Function.Embedding.ext fun x ↦ e.apply_symm_apply x,
      Function.Embedding.ext fun x ↦ e.symm_apply_apply x⟩⟩

/-- `FinTwoSubset` is a connected category (with terminal object `⟨∅⟩`). -/
instance : CategoryTheory.IsConnected FinTwoSubset := by
  let bot : FinTwoSubset := ⟨∅⟩
  have f : ∀ k : FinTwoSubset, k ⟶ bot := fun _ ↦
    ⟨fun x ↦ absurd x.2 (Finset.notMem_empty x.1), fun x ↦ absurd x.2 (Finset.notMem_empty x.1)⟩
  refine { is_nonempty := ⟨bot⟩, iso_constant := fun F j ↦
    ⟨NatIso.ofComponents (fun k ↦ Discrete.eqToIso
      ((Discrete.eq_of_hom (F.map (f k))).trans (Discrete.eq_of_hom (F.map (f j))).symm))
      (fun {_ _} _ ↦ Subsingleton.elim _ _)⟩ }

/-- Non-vacuity witness: `ConeComplex finTwoSubsetDiagram` is nontrivial (`0` vs `(1, 1)`). -/
theorem nontrivial_coneComplex_finTwoSubset : Nontrivial (ConeComplex finTwoSubsetDiagram) := by
  let top : FinTwoSubset := ⟨Finset.univ⟩; let bot : FinTwoSubset := ⟨∅⟩
  let y₀ : coneInterior (finTwoSubsetDiagram.edge top) ℝ≥0 := ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
  refine ⟨⟨OrthantComplex.chart finTwoSubsetDiagram bot 0,
    OrthantComplex.chart finTwoSubsetDiagram top y₀.1, fun h ↦ ?_⟩⟩
  obtain ⟨φ, _⟩ := (OrthantComplex.chart_interior_eq_iff finTwoSubsetDiagram
    ⟨0, fun x ↦ absurd x.2 (Finset.notMem_empty x.1)⟩ y₀).mp h
  exact Finset.notMem_empty _ (finTwoSubsetDiagram.edgeEmbed φ.hom ⟨0, Finset.mem_univ _⟩).2

/-- `ExtendedConeComplex finTwoSubsetDiagram` is nontrivial. -/
theorem nontrivial_extendedConeComplex_finTwoSubset :
    Nontrivial (ExtendedConeComplex finTwoSubsetDiagram) := by
  obtain ⟨p, q, hpq⟩ := nontrivial_coneComplex_finTwoSubset
  exact ⟨⟨ConeComplex.toExtended _ p, ConeComplex.toExtended _ q,
    fun h ↦ hpq (ConeComplex.injective_toExtended _ h)⟩⟩

/-- Coordinate swap witness: `(1, 2)` and `(2, 1)` are identified on the top cone of
`finTwoSubsetDiagram`. -/
theorem chart_swap_eq_finTwoSubset :
    let top : FinTwoSubset := ⟨Finset.univ⟩
    let x : Orthant (finTwoSubsetDiagram.edge top) := fun i ↦ if i.1 = 0 then 1 else 2
    let y : Orthant (finTwoSubsetDiagram.edge top) := fun i ↦ if i.1 = 0 then 2 else 1
    OrthantComplex.chart finTwoSubsetDiagram top x =
      OrthantComplex.chart finTwoSubsetDiagram top y := by
  intro top x y
  let sw : top.supp ↪ top.supp := ⟨fun i ↦ ⟨1 - i.1, Finset.mem_univ _⟩, fun a b h ↦
    Subtype.ext <| by
      have h' := congrArg Fin.val (congrArg Subtype.val h)
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hface : coneFaceMap (finTwoSubsetDiagram.edgeEmbed (sw : top ⟶ top)) y = x := by
    refine funext fun ⟨i, hi⟩ ↦ ?_
    let j' : finTwoSubsetDiagram.edge top := ⟨1 - i, Finset.mem_univ _⟩
    have hi' : (⟨i, hi⟩ : finTwoSubsetDiagram.edge top) =
        finTwoSubsetDiagram.edgeEmbed (sw : top ⟶ top) j' := Subtype.ext (by fin_cases i <;> rfl)
    rw [hi', coneFaceMap_apply_self]
    change (if (1 - i : Fin 2) = 0 then 2 else 1) = (if (1 - (1 - i) : Fin 2) = 0 then 1 else 2)
    fin_cases i <;> rfl
  rw [← hface]; exact OrthantComplex.chart_coneFaceMap finTwoSubsetDiagram (sw : top ⟶ top) y

/-- Separating witness: `(1, 1)` and `(1, 2)` are distinct in `ConeComplex finTwoSubsetDiagram`. -/
theorem chart_one_one_ne_one_two_finTwoSubset :
    let top : FinTwoSubset := ⟨Finset.univ⟩
    let x : Orthant (finTwoSubsetDiagram.edge top) := fun _ ↦ 1
    let y : Orthant (finTwoSubsetDiagram.edge top) := fun i ↦ if i.1 = 0 then 1 else 2
    OrthantComplex.chart finTwoSubsetDiagram top x ≠
      OrthantComplex.chart finTwoSubsetDiagram top y := by
  intro top x y h
  obtain ⟨φ, hφ⟩ := (OrthantComplex.chart_interior_eq_iff finTwoSubsetDiagram
    ⟨x, fun _ ↦ one_pos⟩ ⟨y, fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [y]⟩).mp h
  let i₁ : finTwoSubsetDiagram.edge top := ⟨1, Finset.mem_univ _⟩
  have h0 : coneFaceMap (finTwoSubsetDiagram.edgeEmbed φ.inv) x i₁ = 2 := by
    have := congrFun hφ i₁; simpa [y, i₁] using this
  rw [show i₁ = finTwoSubsetDiagram.edgeEmbed φ.inv (finTwoSubsetDiagram.edgeEmbed φ.hom i₁) by
    rw [← finTwoSubsetDiagram.edgeEmbed_comp_apply, φ.inv_hom_id,
      finTwoSubsetDiagram.edgeEmbed_id_apply], coneFaceMap_apply_self] at h0
  norm_num [x] at h0

/-- Scaling by `2 : ℕ+` induces a self-homeomorphism of `ConeComplex finTwoSubsetDiagram`. -/
noncomputable def doubleScaleHomeomorphFinTwoSubset :
    ConeComplex finTwoSubsetDiagram ≃ₜ ConeComplex finTwoSubsetDiagram :=
  (ConeComplexHom.ofPNat (D₁ := finTwoSubsetDiagram) (D₂ := finTwoSubsetDiagram)
    (Functor.id FinTwoSubset) (fun s ↦ Function.Embedding.refl s.supp)
    (fun _ _ ↦ 2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).homeomorphCone
    (fun k ↦ ⟨k, ⟨Iso.refl k⟩⟩) (fun _ e ↦ ⟨e, rfl⟩) (fun ψ ↦ ⟨ψ, rfl⟩)

end Witness

end AlgebraicGeometry.Tropical
