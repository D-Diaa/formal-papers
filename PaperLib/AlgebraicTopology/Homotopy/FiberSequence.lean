module

public import PaperLib.AlgebraicTopology.Homotopy.PointedHomotopySet
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.Homotopy.MappingPath.Functoriality

import TauCeti.Topology.Circle.Degree

/-!
# Pointed Homotopy Fibers, Iterated Fiber Equivalence, and Puppe Fiber Exactness

For a based continuous map `f : C(X, Y)` (`hf : f x₀ = y₀`), `TauCeti.MappingPathFiber f y₀` carries
basepoint `MappingPathFiber.basepoint`, source projection `MappingPathFiber.proj`, and fiber-loop
inclusion `MappingPathFiber.loopIncl : C(Ω Y y₀, MappingPathFiber f y₀)`. Iterating along
`MappingPathFiber.proj` produces an explicit pointed homotopy equivalence
`MappingPathFiber.iteratedFiberEquiv : Ω Y y₀ ≃_* Fib_*(p_f)` whose forward map satisfies
`MappingPathFiber.proj (MappingPathFiber.proj f y₀) x₀ ∘ Φ_f = MappingPathFiber.loopIncl f hf`
strictly.

For every pointed test space `(W, w₀)`, the pointed Puppe fiber sequence
`[W, Ω X]_* → [W, Ω Y]_* → [W, Fib_*(f)]_* → [W, X]_* → [W, Y]_*` is exact in the sense of pointed
sets at `[W, X]_*`, `[W, Fib_*(f)]_*`, and `[W, Ω Y]_*`, natural contravariantly in `(W, w₀)` and
covariantly in commutative squares of based maps. On `Circle` tested at `S^0 = (Bool, false)`, the
identity map has a `Subsingleton` fiber pointed homotopy set whereas the squaring map `z ↦ z ^ 2`
has a `Nontrivial` fiber pointed homotopy set of exact cardinality `2`.

## Main declarations

* `TauCeti.MappingPathFiber.basepoint`, `TauCeti.MappingPathFiber.proj_basepoint`,
  `TauCeti.MappingPathFiber.loopIncl`, `TauCeti.MappingPathFiber.loopIncl_refl`: pointed homotopy
  fiber basepoint, source projection, and fiber-loop inclusion.
* `TauCeti.MappingPathFiber.iteratedFiberToFun`, `TauCeti.MappingPathFiber.iteratedFiberInvFun`,
  `TauCeti.MappingPathFiber.iteratedFiberEquiv`,
  `TauCeti.MappingPathFiber.proj_comp_iteratedFiberEquiv_toFun`: explicit pointed homotopy
  equivalence `Ω Y y₀ ≃_* Fib_*(p_f)` strictly over `loopIncl`.
* `TauCeti.PointedHomotopySet.mapRight_eq_const_iff_mem_range_proj`,
  `TauCeti.PointedHomotopySet.mapRight_proj_eq_const_iff_mem_range_loopIncl`,
  `TauCeti.PointedHomotopySet.mapRight_loopIncl_eq_const_iff_mem_range_loopMapRight`: exactness of
  the pointed Puppe fiber sequence at `[W, X]_*`, `[W, Fib_*(f)]_*`, and `[W, Ω Y]_*`.
* `TauCeti.PointedHomotopySet.mapRight_mappingPathFiberMap_proj`,
  `TauCeti.PointedHomotopySet.mapRight_mappingPathFiberMap_loopIncl`: covariant naturality of the
  Puppe fiber sequence under commutative squares of based maps.
* `TauCeti.instSubsingletonPointedHomotopySetBoolMappingPathFiberCircleId`,
  `TauCeti.circleSqMap`, `TauCeti.circleSqFiberAntipode`,
  `TauCeti.instNontrivialPointedHomotopySetBoolMappingPathFiberCircleSq`,
  `TauCeti.pointedHomotopySetBoolMappingPathFiberCircleSqEquivBool`,
  `TauCeti.card_pointedHomotopySetBoolMappingPathFiberCircleSq`: separating `Subsingleton` vs
  `Nontrivial` (cardinality `2`) witnesses on `Circle`.
-/

public section

open Function Set Topology Topology.Homotopy unitInterval

namespace TauCeti

/-! ### 1. Pointed homotopy fiber structure and iterated fiber equivalence -/

namespace MappingPathFiber

section PointedStructure
variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']
  {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'} {f : C(X, Y)} {f' : C(X', Y')}

/-- Canonical basepoint `(x₀, const y₀)` of `MappingPathFiber f y₀` for `f : C(X, Y)`
(`hf : f x₀ = y₀`). -/
def basepoint (f : C(X, Y)) (hf : f x₀ = y₀) : MappingPathFiber f y₀ :=
  ⟨(x₀, ContinuousMap.const I y₀), hf.symm, rfl⟩

/-- Definitional unfolding of `MappingPathFiber.basepoint`. -/
theorem basepoint_def (f : C(X, Y)) (hf : f x₀ = y₀) :
    basepoint f hf = ⟨(x₀, ContinuousMap.const I y₀), hf.symm, rfl⟩ := by rw [basepoint]

/-- Underlying `(X × C(I, Y))` pair of `MappingPathFiber.basepoint`. -/
@[simp, grind =] theorem basepoint_val (f : C(X, Y)) (hf : f x₀ = y₀) :
    (basepoint f hf).val = (x₀, ContinuousMap.const I y₀) := by rw [basepoint]

/-- The source projection `MappingPathFiber.proj` preserves the canonical basepoint. -/
@[grind =] theorem proj_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    proj f y₀ (basepoint f hf) = x₀ := by rw [proj_apply, basepoint_val]

/-- Based fiber-loop inclusion `j_f : C(Ω Y y₀, MappingPathFiber f y₀)` sending `ℓ` to `(x₀, ℓ)`. -/
def loopIncl (f : C(X, Y)) (hf : f x₀ = y₀) : C(Ω Y y₀, MappingPathFiber f y₀) :=
  ⟨fun ℓ ↦ ⟨(x₀, ℓ.toContinuousMap), ℓ.source.trans hf.symm, ℓ.target⟩,
    (continuous_const.prodMk continuous_induced_dom).subtype_mk _⟩

/-- Definitional unfolding of `MappingPathFiber.loopIncl`. -/
theorem loopIncl_def (f : C(X, Y)) (hf : f x₀ = y₀) (ℓ : Ω Y y₀) :
    loopIncl f hf ℓ = ⟨(x₀, ℓ.toContinuousMap), ℓ.source.trans hf.symm, ℓ.target⟩ := by
  rw [loopIncl]; rfl

/-- Underlying `(X × C(I, Y))` pair of `MappingPathFiber.loopIncl f hf ℓ`. -/
@[simp, grind =] theorem loopIncl_val (f : C(X, Y)) (hf : f x₀ = y₀) (ℓ : Ω Y y₀) :
    (loopIncl f hf ℓ).val = (x₀, ℓ.toContinuousMap) := by rw [loopIncl_def]

/-- `MappingPathFiber.loopIncl` carries `Path.refl y₀` to `MappingPathFiber.basepoint`. -/
@[simp, grind =] theorem loopIncl_refl (f : C(X, Y)) (hf : f x₀ = y₀) :
    loopIncl f hf (Path.refl y₀) = basepoint f hf :=
  Subtype.ext <| (loopIncl_val f hf _).trans <|
    (Prod.ext rfl (ContinuousMap.ext fun _ ↦ rfl)).trans (basepoint_val f hf).symm

/-- Projecting `loopIncl f hf ℓ` to `X` yields the basepoint `x₀`. -/
@[grind =] theorem proj_loopIncl (f : C(X, Y)) (hf : f x₀ = y₀) (ℓ : Ω Y y₀) :
    proj f y₀ (loopIncl f hf ℓ) = x₀ := by rw [proj_apply, loopIncl_val]

/-- Strict composite `p_f ∘ j_f = const x₀`. -/
@[simp, grind =] theorem proj_comp_loopIncl (f : C(X, Y)) (hf : f x₀ = y₀) :
    (proj f y₀).comp (loopIncl f hf) = ContinuousMap.const (Ω Y y₀) x₀ :=
  ContinuousMap.ext (proj_loopIncl f hf)

/-- `MappingPathFiber.map` preserves canonical basepoints in a based commutative square. -/
theorem map_basepoint (a : C(X, X')) (b : C(Y, Y')) (h : b.comp f = f'.comp a)
    (hx : a x₀ = x₀') (hy : b y₀ = y₀') (hf : f x₀ = y₀) (hf' : f' x₀' = y₀') :
    map a b h hy (basepoint f hf) = basepoint f' hf' := by
  apply Subtype.ext; rw [map_val, basepoint_val, basepoint_val]
  exact Prod.ext hx (ContinuousMap.ext fun _ ↦ hy)

/-- `MappingPathFiber.map` intertwines `loopIncl` with `ContinuousMap.loopMap`. -/
theorem map_comp_loopIncl (a : C(X, X')) (b : C(Y, Y')) (h : b.comp f = f'.comp a)
    (hx : a x₀ = x₀') (hy : b y₀ = y₀') (hf : f x₀ = y₀) (hf' : f' x₀' = y₀') :
    (map a b h hy).comp (loopIncl f hf) = (loopIncl f' hf').comp (b.loopMap hy) := by
  ext ℓ : 1; apply Subtype.ext; simp only [ContinuousMap.comp_apply, map_val, loopIncl_val]
  exact Prod.ext hx (ContinuousMap.ext fun t ↦ (b.loopMap_apply hy ℓ t).symm)
end PointedStructure

section IteratedFiber
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- Forward map `Φ_f : C(Ω Y y₀, MappingPathFiber (proj f y₀) x₀)` sending `ℓ` to
`((x₀, ℓ), const x₀)`, lying strictly over `loopIncl f hf`. -/
def iteratedFiberToFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(Ω Y y₀, MappingPathFiber (proj f y₀) x₀) :=
  ⟨fun ℓ ↦ ⟨(loopIncl f hf ℓ, ContinuousMap.const I x₀), (proj_loopIncl f hf ℓ).symm, rfl⟩,
    ((loopIncl f hf).continuous.prodMk continuous_const).subtype_mk _⟩

/-- Definitional unfolding of `MappingPathFiber.iteratedFiberToFun`. -/
theorem iteratedFiberToFun_def (f : C(X, Y)) (hf : f x₀ = y₀) (ℓ : Ω Y y₀) :
    iteratedFiberToFun f hf ℓ =
      ⟨(loopIncl f hf ℓ, ContinuousMap.const I x₀), (proj_loopIncl f hf ℓ).symm, rfl⟩ := by
  rw [iteratedFiberToFun]; rfl

/-- Underlying pair `(loopIncl f hf ℓ, const x₀)` of `iteratedFiberToFun f hf ℓ`. -/
@[simp, grind =] theorem iteratedFiberToFun_val (f : C(X, Y)) (hf : f x₀ = y₀) (ℓ : Ω Y y₀) :
    (iteratedFiberToFun f hf ℓ).val = (loopIncl f hf ℓ, ContinuousMap.const I x₀) := by
  rw [iteratedFiberToFun_def]

/-- `iteratedFiberToFun f hf` sends `Path.refl y₀` to the iterated fiber basepoint. -/
@[simp, grind =] theorem iteratedFiberToFun_refl (f : C(X, Y)) (hf : f x₀ = y₀) :
    iteratedFiberToFun f hf (Path.refl y₀) = basepoint (proj f y₀) (proj_basepoint f hf) := by
  apply Subtype.ext; rw [iteratedFiberToFun_val, basepoint_val, loopIncl_refl]

/-- Strict projection property `p_{p_f} ∘ Φ_f = loopIncl f hf`. -/
@[simp, grind =] theorem proj_comp_iteratedFiberToFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    (proj (proj f y₀) x₀).comp (iteratedFiberToFun f hf) = loopIncl f hf := by
  ext ℓ : 1; rw [ContinuousMap.comp_apply, proj_apply, iteratedFiberToFun_val]

private def iterSourcePath (f : C(X, Y)) (x₀ : X) (y₀ : Y)
    (q : MappingPathFiber (proj f y₀) x₀) : Path q.val.1.val.1 x₀ :=
  ⟨q.val.2, q.property.1.trans (proj_apply f y₀ q.val.1), q.property.2⟩

private def iterTargetPath (f : C(X, Y)) (x₀ : X) (y₀ : Y)
    (q : MappingPathFiber (proj f y₀) x₀) : Path (f q.val.1.val.1) y₀ :=
  ⟨q.val.1.val.2, q.val.1.property.1, q.val.1.property.2⟩

/-- Pointed-homotopy inverse `Ψ_f : C(MappingPathFiber (proj f y₀) x₀, Ω Y y₀)` sending
`((x, γ), α)` to `(f ∘ α)⁻¹ ⬝ γ`. -/
noncomputable def iteratedFiberInvFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(MappingPathFiber (proj f y₀) x₀, Ω Y y₀) where
  toFun q := (((iterSourcePath f x₀ y₀ q).map f.continuous).symm.cast hf.symm rfl).trans
    (iterTargetPath f x₀ y₀ q)
  continuous_toFun := Path.continuous_uncurry_iff.1 <| Path.trans_continuous_family _
    (f.continuous.comp ((continuous_subtype_val.snd.comp continuous_fst).eval
      (unitInterval.continuous_symm.comp continuous_snd))) _
    ((continuous_subtype_val.snd.comp (continuous_subtype_val.fst.comp continuous_fst)).eval
      continuous_snd)

/-- Explicit path concatenation formula for `MappingPathFiber.iteratedFiberInvFun`. -/
theorem iteratedFiberInvFun_def (f : C(X, Y)) (hf : f x₀ = y₀)
    (q : MappingPathFiber (proj f y₀) x₀) :
    iteratedFiberInvFun f hf q =
      ((((⟨q.val.2, q.property.1.trans (proj_apply f y₀ q.val.1), q.property.2⟩ :
          Path q.val.1.val.1 x₀).map f.continuous).symm.cast hf.symm rfl).trans
        ⟨q.val.1.val.2, q.val.1.property.1, q.val.1.property.2⟩) := by
  rw [iteratedFiberInvFun]; rfl

/-- `iteratedFiberInvFun f hf` maps the iterated fiber basepoint to `Path.refl y₀`. -/
@[simp, grind =] theorem iteratedFiberInvFun_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    iteratedFiberInvFun f hf (basepoint (proj f y₀) (proj_basepoint f hf)) = Path.refl y₀ := by
  ext t; simp [iteratedFiberInvFun, iterSourcePath, iterTargetPath, basepoint_val, Path.trans_apply,
    hf]

private theorem iteratedFiberInvFun_toFun_apply (f : C(X, Y)) (hf : f x₀ = y₀) (ℓ : Ω Y y₀) :
    iteratedFiberInvFun f hf (iteratedFiberToFun f hf ℓ) = (Path.refl y₀).trans ℓ := by
  ext t; simp [iteratedFiberInvFun, iteratedFiberToFun_val, loopIncl_val, iterSourcePath,
    iterTargetPath, Path.trans_apply, hf]

private theorem iteratedFiber_left_inv (f : C(X, Y)) (hf : f x₀ = y₀) :
    ((iteratedFiberInvFun f hf).comp (iteratedFiberToFun f hf)).HomotopicRel
      (ContinuousMap.id (Ω Y y₀)) {Path.refl y₀} :=
  ⟨{ toFun p := Path.delayReflLeft p.1 p.2
     continuous_toFun := Path.continuous_delayReflLeft
     map_zero_left ℓ := (Path.delayReflLeft_zero ℓ).trans
       (iteratedFiberInvFun_toFun_apply f hf ℓ).symm
     map_one_left ℓ := Path.delayReflLeft_one ℓ
     prop' s ℓ hℓ := by
       rw [mem_singleton_iff.mp hℓ]
       change Path.delayReflLeft s (Path.refl y₀) =
         iteratedFiberInvFun f hf (iteratedFiberToFun f hf (Path.refl y₀))
       rw [iteratedFiberInvFun_toFun_apply, Path.refl_trans_refl]; rfl }⟩

private def iterBackSeg (f : C(X, Y)) (x₀ : X) (y₀ : Y) (s : I)
    (q : MappingPathFiber (proj f y₀) x₀) : Path (f (iterSourcePath f x₀ y₀ q s)) (f q.val.1.val.1)
    where
  toFun t := f (iterSourcePath f x₀ y₀ q (Set.Icc.convexComb s 0 t))
  continuous_toFun := f.continuous.comp ((iterSourcePath f x₀ y₀ q).continuous.comp (by fun_prop))
  source' := congrArg (fun u ↦ f (iterSourcePath f x₀ y₀ q u)) (Set.Icc.convexComb_zero s 0)
  target' := (congrArg (fun u ↦ f (iterSourcePath f x₀ y₀ q u)) (Set.Icc.convexComb_one s 0)).trans
    (congrArg f (iterSourcePath f x₀ y₀ q).source)

private def mkIterElem (f : C(X, Y)) {x₀ : X} {y₀ : Y} {x : X} (γ : Path (f x) y₀) (α : C(I, X))
    (hα0 : α 0 = x) (hα1 : α 1 = x₀) : MappingPathFiber (proj f y₀) x₀ :=
  let p : MappingPathFiber f y₀ := ⟨(x, γ.toContinuousMap), γ.source, γ.target⟩
  ⟨(p, α), hα0.trans (proj_apply f y₀ p).symm, hα1⟩

private noncomputable def iterReflPrepMap (f : C(X, Y)) (x₀ : X) (y₀ : Y) :
    C(MappingPathFiber (proj f y₀) x₀, MappingPathFiber (proj f y₀) x₀) where
  toFun q := mkIterElem f ((Path.refl (f q.val.1.val.1)).trans (iterTargetPath f x₀ y₀ q))
    q.val.2 (iterSourcePath f x₀ y₀ q).source q.property.2
  continuous_toFun := (((((continuous_subtype_val.fst.comp continuous_subtype_val.fst).prodMk <|
    ContinuousMap.continuous_of_continuous_uncurry _ <| Path.trans_continuous_family
      (fun q : MappingPathFiber (proj f y₀) x₀ ↦ Path.refl (f q.val.1.val.1))
      (f.continuous.comp (continuous_subtype_val.fst.comp
        (continuous_subtype_val.fst.comp continuous_fst)))
      (iterTargetPath f x₀ y₀)
      ((continuous_subtype_val.snd.comp (continuous_subtype_val.fst.comp continuous_fst)).eval
        continuous_snd)).subtype_mk _).prodMk continuous_subtype_val.snd).subtype_mk _)

private noncomputable def iterDelayHomotopy (f : C(X, Y)) (hf : f x₀ = y₀) :
    ContinuousMap.HomotopyRel (iterReflPrepMap f x₀ y₀) (ContinuousMap.id _)
      {basepoint (proj f y₀) (proj_basepoint f hf)} where
  toFun sq := mkIterElem f (Path.delayReflLeft sq.1 (iterTargetPath f x₀ y₀ sq.2))
    sq.2.val.2 (iterSourcePath f x₀ y₀ sq.2).source sq.2.property.2
  continuous_toFun := (((((continuous_subtype_val.fst.comp
    (continuous_subtype_val.fst.comp continuous_snd)).prodMk <|
      ContinuousMap.continuous_of_continuous_uncurry _ <| Path.delayReflLeft_continuous_family
        (fun sq : I × MappingPathFiber (proj f y₀) x₀ ↦ iterTargetPath f x₀ y₀ sq.2)
        ((continuous_subtype_val.snd.comp (continuous_subtype_val.fst.comp
          (continuous_snd.comp continuous_fst))).eval continuous_snd)
        ContinuousMap.fst).subtype_mk _).prodMk
    (continuous_subtype_val.snd.comp continuous_snd)).subtype_mk _)
  map_zero_left _ := Subtype.ext <| Prod.ext
    (Subtype.ext <| Prod.ext rfl <| congrArg Path.toContinuousMap <| Path.delayReflLeft_zero _) rfl
  map_one_left _ := Subtype.ext <| Prod.ext
    (Subtype.ext <| Prod.ext rfl <| congrArg Path.toContinuousMap <| Path.delayReflLeft_one _) rfl
  prop' s q hq := by
    rw [mem_singleton_iff.mp hq]
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl); ext t
    let bp := basepoint (proj f y₀) (proj_basepoint f hf)
    have hγbp : iterTargetPath f x₀ y₀ bp = (Path.refl y₀).cast hf rfl := Path.ext <| funext fun u ↦
      by
        change (bp.val.1).val.2 u = ((Path.refl y₀).cast hf rfl) u
        rw [Path.cast_coe, Path.refl_apply, congrArg Prod.fst (basepoint_val _ _), basepoint_val]
        rfl
    change Path.delayReflLeft s (iterTargetPath f x₀ y₀ bp) t =
      ((Path.refl (f x₀)).trans (iterTargetPath f x₀ y₀ bp)) t
    rw [hγbp]
    simp only [Path.delayReflLeft, Path.delayReflRight, Path.coe_mk_mk, Path.symm_apply,
      Path.cast_coe, Path.refl_apply, Path.trans_apply, Function.comp_apply]
    split_ifs
    · exact hf.symm
    · rfl

private noncomputable def iterSlideHomotopy (f : C(X, Y)) (hf : f x₀ = y₀) :
    ContinuousMap.HomotopyRel (iterReflPrepMap f x₀ y₀)
      ((iteratedFiberToFun f hf).comp (iteratedFiberInvFun f hf))
      {basepoint (proj f y₀) (proj_basepoint f hf)} where
  toFun sq := mkIterElem f ((iterBackSeg f x₀ y₀ sq.1 sq.2).trans (iterTargetPath f x₀ y₀ sq.2))
    ⟨fun t ↦ iterSourcePath f x₀ y₀ sq.2 (Set.Icc.convexComb sq.1 1 t),
      (iterSourcePath f x₀ y₀ sq.2).continuous.comp (by fun_prop)⟩
    (congrArg (iterSourcePath f x₀ y₀ sq.2) (Set.Icc.convexComb_zero sq.1 1))
    ((congrArg (iterSourcePath f x₀ y₀ sq.2) (Set.Icc.convexComb_one sq.1 1)).trans
      (iterSourcePath f x₀ y₀ sq.2).target)
  continuous_toFun := by
    refine ((((((continuous_subtype_val.snd.comp continuous_snd).eval continuous_fst).prodMk
      ?_).subtype_mk _).prodMk ?_).subtype_mk _)
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact Path.trans_continuous_family
        (fun sq : I × MappingPathFiber (proj f y₀) x₀ ↦ iterBackSeg f x₀ y₀ sq.1 sq.2)
        (f.continuous.comp ((continuous_subtype_val.snd.comp (continuous_snd.comp
          continuous_fst)).eval (by fun_prop : Continuous fun p :
            (I × MappingPathFiber (proj f y₀) x₀) × I ↦ Set.Icc.convexComb p.1.1 0 p.2)))
        (fun sq ↦ iterTargetPath f x₀ y₀ sq.2)
        ((continuous_subtype_val.snd.comp (continuous_subtype_val.fst.comp
          (continuous_snd.comp continuous_fst))).eval continuous_snd)
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact (continuous_subtype_val.snd.comp (continuous_snd.comp continuous_fst)).eval
        (by fun_prop : Continuous fun p : (I × MappingPathFiber (proj f y₀) x₀) × I ↦
          Set.Icc.convexComb p.1.1 1 p.2)
  map_zero_left q := by
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (iterSourcePath f x₀ y₀ q).source ?_))
      (ContinuousMap.ext fun t ↦ congrArg q.val.2 (Set.Icc.convexComb_zero_one t)))
    ext t
    simp only [mkIterElem, iterBackSeg, iterReflPrepMap, iterTargetPath, Path.coe_toContinuousMap,
      Path.trans_apply, Path.coe_mk_mk, ContinuousMap.coe_mk, Path.refl_apply]
    split_ifs
    · rw [Set.Icc.convexComb_eq, (iterSourcePath f x₀ y₀ q).source]
    · rfl
  map_one_left q := by
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (iterSourcePath f x₀ y₀ q).target ?_))
      (ContinuousMap.ext fun t ↦ (congrArg q.val.2 (Set.Icc.convexComb_eq 1 t)).trans q.property.2))
    ext t
    simp only [mkIterElem, iterBackSeg, iteratedFiberToFun_val, iteratedFiberInvFun, loopIncl_val,
      iterTargetPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Path.coe_toContinuousMap,
      Path.trans_apply, Path.coe_mk_mk, Path.cast_coe, Path.symm_apply, Path.map_coe,
      Function.comp_apply]
    split_ifs
    · exact congrArg (fun u ↦ f (iterSourcePath f x₀ y₀ q u))
        (Subtype.ext (by simp [Set.Icc.coe_convexComb]))
    · rfl
  prop' s q hq := by
    rw [mem_singleton_iff.mp hq]
    let bp := basepoint (proj f y₀) (proj_basepoint f hf)
    have hbp1 : bp.val.1 = basepoint f hf := congrArg Prod.fst (basepoint_val _ _)
    have hbp2 : bp.val.2 = ContinuousMap.const I x₀ := congrArg Prod.snd (basepoint_val _ _)
    have hbp11 : (bp.val.1).val.1 = x₀ := hbp1 ▸ congrArg Prod.fst (basepoint_val f hf)
    have hbp12 : (bp.val.1).val.2 = ContinuousMap.const I y₀ :=
      hbp1 ▸ congrArg Prod.snd (basepoint_val f hf)
    have hαbp (u : I) : iterSourcePath f x₀ y₀ bp u = x₀ := congrArg (fun g : C(I, X) ↦ g u) hbp2
    have hγbp (u : I) : iterTargetPath f x₀ y₀ bp u = y₀ := congrArg (fun g : C(I, Y) ↦ g u) hbp12
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ((hαbp s).trans hbp11.symm) ?_))
      (ContinuousMap.ext fun t ↦ (hαbp _).trans (congrArg (fun g : C(I, X) ↦ g t) hbp2).symm))
    ext t
    change ((iterBackSeg f x₀ y₀ s bp).trans (iterTargetPath f x₀ y₀ bp)) t =
      ((Path.refl (f (bp.val.1).val.1)).trans (iterTargetPath f x₀ y₀ bp)) t
    simp only [iterBackSeg, Path.trans_apply, Path.coe_mk_mk, Path.refl_apply, hαbp, hγbp, hf]
    split_ifs
    · exact hf.symm.trans (congrArg f hbp11.symm)
    · rfl

/-- Explicit pointed homotopy equivalence `Φ_f : Ω Y y₀ ≃_* Fib_*(proj f y₀)` sending `ℓ` to
`((x₀, ℓ), const x₀)` with inverse `((x, γ), α) ↦ (f ∘ α)⁻¹ ⬝ γ`, satisfying
`proj (proj f y₀) x₀ ∘ Φ_f = loopIncl f hf` strictly. -/
noncomputable def iteratedFiberEquiv (f : C(X, Y)) (hf : f x₀ = y₀) :
    PointedHomotopyEquiv (Ω Y y₀) (Path.refl y₀)
      (MappingPathFiber (proj f y₀) x₀) (basepoint (proj f y₀) (proj_basepoint f hf)) where
  toFun := iteratedFiberToFun f hf
  map_basepoint_toFun := iteratedFiberToFun_refl f hf
  invFun := iteratedFiberInvFun f hf
  map_basepoint_invFun := iteratedFiberInvFun_basepoint f hf
  left_inv := iteratedFiber_left_inv f hf
  right_inv := ⟨(iterSlideHomotopy f hf).symm.trans (iterDelayHomotopy f hf)⟩

/-- The forward map of `MappingPathFiber.iteratedFiberEquiv` is `iteratedFiberToFun`. -/
@[simp, grind =] theorem iteratedFiberEquiv_toFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    (iteratedFiberEquiv f hf).toFun = iteratedFiberToFun f hf := by rw [iteratedFiberEquiv]

/-- The homotopy inverse map of `MappingPathFiber.iteratedFiberEquiv` is `iteratedFiberInvFun`. -/
@[simp, grind =] theorem iteratedFiberEquiv_invFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    (iteratedFiberEquiv f hf).invFun = iteratedFiberInvFun f hf := by rw [iteratedFiberEquiv]

/-- Underlying pair of `MappingPathFiber.iteratedFiberEquiv f hf ℓ`. -/
@[grind =] theorem iteratedFiberEquiv_apply_val (f : C(X, Y)) (hf : f x₀ = y₀) (ℓ : Ω Y y₀) :
    (iteratedFiberEquiv f hf ℓ).val = (loopIncl f hf ℓ, ContinuousMap.const I x₀) := by
  rw [iteratedFiberEquiv_toFun, iteratedFiberToFun_val]

/-- The forward map of `MappingPathFiber.iteratedFiberEquiv` satisfies
`(proj (proj f y₀) x₀).comp (iteratedFiberEquiv f hf).toFun = loopIncl f hf` strictly. -/
@[grind =] theorem proj_comp_iteratedFiberEquiv_toFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    (proj (proj f y₀) x₀).comp (iteratedFiberEquiv f hf).toFun = loopIncl f hf := by
  rw [iteratedFiberEquiv_toFun, proj_comp_iteratedFiberToFun]

/-- Pointwise projection of `iteratedFiberEquiv f hf ℓ` onto `MappingPathFiber f y₀`. -/
@[grind =] theorem proj_iteratedFiberEquiv_apply (f : C(X, Y)) (hf : f x₀ = y₀) (ℓ : Ω Y y₀) :
    proj (proj f y₀) x₀ (iteratedFiberEquiv f hf ℓ) = loopIncl f hf ℓ := by
  rw [proj_apply, iteratedFiberEquiv_apply_val]
end IteratedFiber

end MappingPathFiber

/-! ### 2. Exactness and naturality of the pointed Puppe fiber sequence -/

namespace PointedHomotopySet

section PuppeExactness
variable {W X Y X' Y' : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']
  {w₀ : W} {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}

private noncomputable def sweepPair (u r : I) : I × I :=
  (projIcc 0 1 zero_le_one (min 1 (2 * (u : ℝ)) * r),
    projIcc 0 1 zero_le_one (min 1 (2 * (1 - (u : ℝ))) * r))

private theorem continuous_sweepPair : Continuous fun p : I × I ↦ sweepPair p.1 p.2 :=
  (continuous_projIcc.comp
    ((continuous_const.min
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd))).prodMk
    (continuous_projIcc.comp
      ((continuous_const.min
        (continuous_const.mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).mul
        (continuous_subtype_val.comp continuous_snd)))

private theorem sweepPair_zero (r : I) : sweepPair 0 r = (0, r) := by ext <;> simp [sweepPair]

private theorem sweepPair_one (r : I) : sweepPair 1 r = (r, 0) := by ext <;> simp [sweepPair]

private theorem sweepPair_apply_zero (u : I) : sweepPair u 0 = (0, 0) := by ext <;> simp [sweepPair]

private theorem sweepPair_apply_one (u : I) : (sweepPair u 1).1 = 1 ∨ (sweepPair u 1).2 = 1 := by
  simp only [sweepPair, Set.Icc.coe_one, mul_one, projIcc_eq_one]
  rcases le_total (u : ℝ) (1 / 2) with hu | hu
  · exact Or.inr (le_min le_rfl (by linarith))
  · exact Or.inl (le_min le_rfl (by linarith))

/-- Composite vanishing `f_* ∘ (p_f)_* = const` at `[W, X]_*`. -/
@[grind =] theorem mapRight_proj_comp_mapRight (f : C(X, Y)) (hf : f x₀ = y₀)
    (v : PointedHomotopySet W w₀ (MappingPathFiber f y₀) (MappingPathFiber.basepoint f hf)) :
    mapRight f hf (mapRight (MappingPathFiber.proj f y₀) (MappingPathFiber.proj_basepoint f hf) v) =
      const W w₀ Y y₀ := by
  induction v with | hmk v =>
  rw [mapRight_mk, mapRight_mk, mk_eq_const_iff]
  exact ⟨{
    toFun tw := (v.1 tw.2).val.2 tw.1
    continuous_toFun :=
      (continuous_subtype_val.snd.comp (v.1.continuous.comp continuous_snd)).eval continuous_fst
    map_zero_left w := by
      rw [BasedMap.map_apply, BasedMap.map_apply, MappingPathFiber.proj_apply]
      exact (v.1 w).property.1
    map_one_left w := (v.1 w).property.2
    prop' t w hw := by
      rw [mem_singleton_iff.mp hw]
      have h1 : (v.1 w₀).val.2 t = y₀ := by rw [v.2, MappingPathFiber.basepoint_val]; rfl
      have h2 : (BasedMap.map f hf
          (BasedMap.map (MappingPathFiber.proj f y₀) (MappingPathFiber.proj_basepoint f hf) v)).1
          w₀ = y₀ := by
        rw [BasedMap.map_apply, BasedMap.map_apply, v.2, MappingPathFiber.proj_basepoint, hf]
      exact h1.trans h2.symm }⟩

/-- **Puppe fiber exactness at `[W, X]_*`**: `f_*(u) = const` iff `u ∈ range (p_f)_*`. -/
theorem mapRight_eq_const_iff_mem_range_proj (f : C(X, Y)) (hf : f x₀ = y₀)
    (u : PointedHomotopySet W w₀ X x₀) :
    mapRight f hf u = const W w₀ Y y₀ ↔
      u ∈ range (mapRight (MappingPathFiber.proj f y₀) (MappingPathFiber.proj_basepoint f hf) :
        PointedHomotopySet W w₀ (MappingPathFiber f y₀) (MappingPathFiber.basepoint f hf) →
          PointedHomotopySet W w₀ X x₀) := by
  refine ⟨fun hu ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ mapRight_proj_comp_mapRight f hf v⟩
  induction u with | hmk u =>
  rw [mapRight_mk, mk_eq_const_iff] at hu; obtain ⟨H⟩ := hu
  let γMap : C(W, C(I, Y)) := ContinuousMap.curry ⟨fun wt : W × I ↦ H (wt.2, wt.1),
    H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let v : BasedMap W (MappingPathFiber f y₀) w₀ (MappingPathFiber.basepoint f hf) :=
    ⟨⟨fun w ↦ ⟨(u.1 w, γMap w), (H.apply_zero w).trans (BasedMap.map_apply f hf u w),
        H.apply_one w⟩, (u.1.continuous.prodMk γMap.continuous).subtype_mk _⟩,
      Subtype.ext <| (Prod.ext u.2 <| ContinuousMap.ext fun t ↦
        (H.eq_fst t (mem_singleton w₀)).trans
          ((BasedMap.map_apply f hf u w₀).trans ((congrArg f u.2).trans hf))).trans
        (MappingPathFiber.basepoint_val f hf).symm⟩
  refine ⟨mk v, ?_⟩
  rw [mapRight_mk]; congr 1; apply Subtype.ext; ext w
  rw [BasedMap.map_apply, MappingPathFiber.proj_apply]; rfl

/-- Composite vanishing `(p_f)_* ∘ (j_f)_* = const` at `[W, Fib_*(f)]_*`. -/
@[grind =] theorem mapRight_loopIncl_comp_mapRight_proj (f : C(X, Y)) (hf : f x₀ = y₀)
    (β : PointedHomotopySet W w₀ (Ω Y y₀) (Path.refl y₀)) :
    mapRight (MappingPathFiber.proj f y₀) (MappingPathFiber.proj_basepoint f hf)
        (mapRight (MappingPathFiber.loopIncl f hf) (MappingPathFiber.loopIncl_refl f hf) β) =
      const W w₀ X x₀ := by
  induction β with | hmk β =>
  rw [mapRight_mk, mapRight_mk, const_def]; congr 1; apply Subtype.ext; ext w; simp

/-- **Puppe fiber exactness at `[W, Fib_*(f)]_*`**: `(p_f)_*(v) = const` iff `v ∈ range (j_f)_*`. -/
theorem mapRight_proj_eq_const_iff_mem_range_loopIncl (f : C(X, Y)) (hf : f x₀ = y₀)
    (v : PointedHomotopySet W w₀ (MappingPathFiber f y₀) (MappingPathFiber.basepoint f hf)) :
    mapRight (MappingPathFiber.proj f y₀) (MappingPathFiber.proj_basepoint f hf) v =
        const W w₀ X x₀ ↔
      v ∈ range (mapRight (MappingPathFiber.loopIncl f hf) (MappingPathFiber.loopIncl_refl f hf) :
        PointedHomotopySet W w₀ (Ω Y y₀) (Path.refl y₀) →
          PointedHomotopySet W w₀ (MappingPathFiber f y₀) (MappingPathFiber.basepoint f hf)) := by
  rw [mapRight_eq_const_iff_mem_range_proj (MappingPathFiber.proj f y₀)
    (MappingPathFiber.proj_basepoint f hf) v]
  let Φ := MappingPathFiber.iteratedFiberEquiv f hf
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(Φ.pointedHomotopySetCongrRight W w₀).symm q, ?_⟩
    have hproj := congrArg
      (mapRight (MappingPathFiber.proj (MappingPathFiber.proj f y₀) x₀)
        (MappingPathFiber.proj_basepoint _ (MappingPathFiber.proj_basepoint f hf)))
      ((Φ.pointedHomotopySetCongrRight W w₀).apply_symm_apply q)
    rw [PointedHomotopyEquiv.pointedHomotopySetCongrRight_apply, mapRight_comp] at hproj
    exact (congrFun (mapRight_eq_of_homotopicRel _ (MappingPathFiber.loopIncl_refl f hf)
      (by rw [MappingPathFiber.proj_comp_iteratedFiberEquiv_toFun]; exact .refl _)) _).symm.trans
      hproj
  · rintro ⟨β, rfl⟩
    refine ⟨Φ.pointedHomotopySetCongrRight W w₀ β, ?_⟩
    rw [PointedHomotopyEquiv.pointedHomotopySetCongrRight_apply, mapRight_comp]
    exact congrFun (mapRight_eq_of_homotopicRel _ _
      (by rw [MappingPathFiber.proj_comp_iteratedFiberEquiv_toFun]; exact .refl _)) β

/-- Composite vanishing `(j_f)_* ∘ (Ω f)_* = const` at `[W, Ω Y]_*`. -/
@[simp, grind =] theorem loopMapRight_comp_mapRight_loopIncl (f : C(X, Y)) (hf : f x₀ = y₀)
    (α : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) :
    mapRight (MappingPathFiber.loopIncl f hf) (MappingPathFiber.loopIncl_refl f hf)
        (loopMapRight f hf α) =
      const W w₀ (MappingPathFiber f y₀) (MappingPathFiber.basepoint f hf) := by
  induction α with | hmk α =>
  rw [loopMapRight_mk, mapRight_mk, mk_eq_const_iff]
  have hα_eval : Continuous fun p : (I × W) × I ↦ α.1 p.1.2 p.2 :=
    (Path.continuous_uncurry_iff.2 α.1.continuous).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact ⟨{
    toFun sw := ⟨(α.1 sw.2 sw.1,
      ⟨fun t ↦ f (α.1 sw.2 (Set.Icc.convexComb sw.1 1 t)),
        f.continuous.comp ((α.1 sw.2).continuous.comp (by fun_prop))⟩),
      congrArg (fun u ↦ f (α.1 sw.2 u)) (Set.Icc.convexComb_zero sw.1 1),
      (congrArg (fun u ↦ f (α.1 sw.2 u)) (Set.Icc.convexComb_one sw.1 1)).trans
        ((congrArg f (α.1 sw.2).target).trans hf)⟩
    continuous_toFun := by
      refine (((hα_eval.comp (continuous_id.prodMk continuous_fst)).prodMk ?_).subtype_mk _)
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact f.continuous.comp (hα_eval.comp (continuous_fst.prodMk
        (by fun_prop : Continuous fun p : (I × W) × I ↦ Set.Icc.convexComb p.1.1 1 p.2)))
    map_zero_left w := Subtype.ext <| by
      rw [BasedMap.map_apply, BasedMap.map_apply, MappingPathFiber.loopIncl_val]
      exact Prod.ext (α.1 w).source (ContinuousMap.ext fun t ↦
        (congrArg (fun u ↦ f (α.1 w u)) (Set.Icc.convexComb_zero_one t)).trans
          (f.loopMap_apply hf (α.1 w) t).symm)
    map_one_left w := Subtype.ext <| by
      rw [ContinuousMap.const_apply, MappingPathFiber.basepoint_val]
      exact Prod.ext (α.1 w).target (ContinuousMap.ext fun t ↦
        (congrArg (fun u ↦ f (α.1 w u)) (Set.Icc.convexComb_eq 1 t)).trans
          ((congrArg f (α.1 w).target).trans hf))
    prop' s w hw := Subtype.ext <| by
      rw [mem_singleton_iff.mp hw, BasedMap.map_apply, BasedMap.map_apply,
        MappingPathFiber.loopIncl_val]
      refine Prod.ext (by change α.1 w₀ s = x₀; rw [α.2]; rfl) (ContinuousMap.ext fun t ↦ ?_)
      change f (α.1 w₀ (Set.Icc.convexComb s 1 t)) = (f.loopMap hf (α.1 w₀)) t
      rw [f.loopMap_apply, α.2]; rfl }⟩

/-- **Puppe fiber exactness at `[W, Ω Y]_*`**: `(j_f)_*(β) = const` iff `β ∈ range (Ω f)_*`. -/
theorem mapRight_loopIncl_eq_const_iff_mem_range_loopMapRight (f : C(X, Y)) (hf : f x₀ = y₀)
    (β : PointedHomotopySet W w₀ (Ω Y y₀) (Path.refl y₀)) :
    mapRight (MappingPathFiber.loopIncl f hf) (MappingPathFiber.loopIncl_refl f hf) β =
        const W w₀ (MappingPathFiber f y₀) (MappingPathFiber.basepoint f hf) ↔
      β ∈ range (loopMapRight f hf :
        PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀) →
          PointedHomotopySet W w₀ (Ω Y y₀) (Path.refl y₀)) := by
  refine ⟨fun hβ ↦ ?_, fun ⟨α, hα⟩ ↦ hα ▸ loopMapRight_comp_mapRight_loopIncl f hf α⟩
  induction β with | hmk β =>
  rw [mapRight_mk, mk_eq_const_iff] at hβ; obtain ⟨H⟩ := hβ
  have hH0 (w : W) : (H (0, w)).val = (x₀, (β.1 w).toContinuousMap) :=
    (congrArg Subtype.val (H.apply_zero w)).trans
      ((congrArg Subtype.val (BasedMap.map_apply _ _ β w)).trans
        (MappingPathFiber.loopIncl_val f hf (β.1 w)))
  have hH1 (w : W) : (H (1, w)).val = (x₀, ContinuousMap.const I y₀) :=
    (congrArg Subtype.val (H.apply_one w)).trans (MappingPathFiber.basepoint_val f hf)
  have hHw0 (s : I) : (H (s, w₀)).val = (x₀, ContinuousMap.const I y₀) :=
    (congrArg Subtype.val (H.eq_fst s (mem_singleton w₀))).trans
      ((congrArg Subtype.val (BasedMap.map_apply _ _ β w₀)).trans
        ((congrArg (fun ℓ ↦ (MappingPathFiber.loopIncl f hf ℓ).val) β.2).trans
          ((congrArg Subtype.val (MappingPathFiber.loopIncl_refl f hf)).trans
            (MappingPathFiber.basepoint_val f hf))))
  let αMap : C(W, Ω X x₀) :=
    ⟨fun w ↦
      { toFun s := (H (s, w)).val.1
        continuous_toFun := continuous_subtype_val.fst.comp
          (H.continuous.comp (continuous_id.prodMk continuous_const))
        source' := congrArg Prod.fst (hH0 w)
        target' := congrArg Prod.fst (hH1 w) },
      Path.continuous_uncurry_iff.1 <| continuous_subtype_val.fst.comp
        (H.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  refine ⟨mk ⟨αMap, Path.ext <| funext fun s ↦ congrArg Prod.fst (hHw0 s)⟩, ?_⟩
  rw [loopMapRight_mk, mk_eq_mk_iff]
  apply ContinuousMap.HomotopicRel.symm
  have hH_eval : Continuous fun p : (I × W) × I ↦ (H p.1).val.2 p.2 :=
    (continuous_subtype_val.snd.comp (H.continuous.comp continuous_fst)).eval continuous_snd
  exact ⟨{
    toFun uw :=
      { toFun r := (H ((sweepPair uw.1 r).1, uw.2)).val.2 (sweepPair uw.1 r).2
        continuous_toFun := hH_eval.comp
          (((continuous_fst.comp (continuous_sweepPair.comp
            (continuous_const.prodMk continuous_id))).prodMk continuous_const).prodMk
            (continuous_snd.comp (continuous_sweepPair.comp
              (continuous_const.prodMk continuous_id))))
        source' := by
          rw [sweepPair_apply_zero]
          exact (congrArg (fun p : X × C(I, Y) ↦ p.2 0) (hH0 uw.2)).trans (β.1 uw.2).source
        target' := by
          rcases sweepPair_apply_one uw.1 with h1 | h1
          · rw [h1]; exact congrArg (fun p : X × C(I, Y) ↦ p.2 _) (hH1 uw.2)
          · rw [h1]; exact (H ((sweepPair uw.1 1).1, uw.2)).property.2 }
    continuous_toFun := Path.continuous_uncurry_iff.1 <| hH_eval.comp
      (((continuous_fst.comp (continuous_sweepPair.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk
        (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd.comp (continuous_sweepPair.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
    map_zero_left w := Path.ext <| funext fun r ↦
      (congrArg (fun st : I × I ↦ (H (st.1, w)).val.2 st.2) (sweepPair_zero r)).trans
        (congrArg (fun p : X × C(I, Y) ↦ p.2 r) (hH0 w))
    map_one_left w := Path.ext <| funext fun r ↦ by
      rw [BasedMap.map_apply, f.loopMap_apply]
      exact (congrArg (fun st : I × I ↦ (H (st.1, w)).val.2 st.2) (sweepPair_one r)).trans
        (H (r, w)).property.1
    prop' u w hw := by
      rw [mem_singleton_iff.mp hw]; ext r
      exact (congrArg (fun p : X × C(I, Y) ↦ p.2 (sweepPair u r).2)
        (hHw0 (sweepPair u r).1)).trans (by change y₀ = β.1 w₀ r; rw [β.2]; rfl) }⟩

/-- Covariant naturality of `(p_f)_*` under a commutative square `b ∘ f = f' ∘ a` of based maps. -/
theorem mapRight_mappingPathFiberMap_proj {f : C(X, Y)} {f' : C(X', Y')}
    (a : C(X, X')) (b : C(Y, Y')) (h : b.comp f = f'.comp a)
    (hx : a x₀ = x₀') (hy : b y₀ = y₀') (hf : f x₀ = y₀) (hf' : f' x₀' = y₀')
    (v : PointedHomotopySet W w₀ (MappingPathFiber f y₀) (MappingPathFiber.basepoint f hf)) :
    mapRight (MappingPathFiber.proj f' y₀') (MappingPathFiber.proj_basepoint f' hf')
        (mapRight (MappingPathFiber.map a b h hy)
          (MappingPathFiber.map_basepoint a b h hx hy hf hf') v) =
      mapRight a hx
        (mapRight (MappingPathFiber.proj f y₀) (MappingPathFiber.proj_basepoint f hf) v) := by
  rw [mapRight_comp, mapRight_comp]
  exact congrFun (mapRight_eq_of_homotopicRel _ _
    (by rw [MappingPathFiber.proj_comp_map a b h hy]; exact .refl _)) v

/-- Covariant naturality of `(j_f)_*` under a commutative square `b ∘ f = f' ∘ a` of based maps. -/
theorem mapRight_mappingPathFiberMap_loopIncl {f : C(X, Y)} {f' : C(X', Y')}
    (a : C(X, X')) (b : C(Y, Y')) (h : b.comp f = f'.comp a)
    (hx : a x₀ = x₀') (hy : b y₀ = y₀') (hf : f x₀ = y₀) (hf' : f' x₀' = y₀')
    (β : PointedHomotopySet W w₀ (Ω Y y₀) (Path.refl y₀)) :
    mapRight (MappingPathFiber.map a b h hy)
        (MappingPathFiber.map_basepoint a b h hx hy hf hf')
        (mapRight (MappingPathFiber.loopIncl f hf) (MappingPathFiber.loopIncl_refl f hf) β) =
      mapRight (MappingPathFiber.loopIncl f' hf') (MappingPathFiber.loopIncl_refl f' hf')
        (loopMapRight b hy β) := by
  rw [loopMapRight_def, mapRight_comp, mapRight_comp]
  exact congrFun (mapRight_eq_of_homotopicRel _ _
    (by rw [MappingPathFiber.map_comp_loopIncl a b h hx hy hf hf']; exact .refl _)) β
end PuppeExactness

end PointedHomotopySet

/-! ### 3. Separating non-vacuity witnesses on `Circle` -/

section CircleWitnesses

/-- For the identity map `ContinuousMap.id Circle` at `1 : Circle` tested at `W = Bool` (`false`),
the homotopy fiber `MappingPathFiber (.id Circle) 1` is contractible and its pointed homotopy set is
a subsingleton. -/
instance instSubsingletonPointedHomotopySetBoolMappingPathFiberCircleId :
    Subsingleton (PointedHomotopySet Bool false (MappingPathFiber (ContinuousMap.id Circle) 1)
      (MappingPathFiber.basepoint (ContinuousMap.id Circle) (rfl : ContinuousMap.id Circle 1 = 1)))
    :=
  (PointedHomotopySet.boolEquivZerothHomotopy (MappingPathFiber (ContinuousMap.id Circle) 1) _
    ).subsingleton

/-- The squaring map `z ↦ z ^ 2` on `Circle` as a bundled continuous map preserving `1 : Circle`. -/
noncomputable def circleSqMap : C(Circle, Circle) := ⟨fun z ↦ z ^ 2, by fun_prop⟩

/-- Pointwise evaluation of `circleSqMap` as squaring on `Circle`. -/
@[simp, grind =] theorem circleSqMap_apply (z : Circle) : circleSqMap z = z ^ 2 := by
  rw [circleSqMap]; rfl

/-- `circleSqMap` fixes the basepoint `1 : Circle`. -/
@[grind =] theorem circleSqMap_one : circleSqMap 1 = 1 := by simp

/-- Antipodal fiber element `(-1, const 1)` in `MappingPathFiber circleSqMap 1`. -/
noncomputable def circleSqFiberAntipode : MappingPathFiber circleSqMap 1 :=
  ⟨(-1, ContinuousMap.const I 1), by simp, rfl⟩

/-- Definitional unfolding of `circleSqFiberAntipode`. -/
theorem circleSqFiberAntipode_def :
    circleSqFiberAntipode = ⟨(-1, ContinuousMap.const I 1), by simp, rfl⟩ := by
  rw [circleSqFiberAntipode]

/-- Underlying `(Circle × C(I, Circle))` pair of `circleSqFiberAntipode`. -/
@[simp, grind =] theorem circleSqFiberAntipode_val :
    circleSqFiberAntipode.val = (-1, ContinuousMap.const I 1) := by rw [circleSqFiberAntipode]

private theorem not_joined_circleSq_basepoint_antipode :
    ¬ Joined (MappingPathFiber.basepoint circleSqMap circleSqMap_one) circleSqFiberAntipode := by
  rintro ⟨P⟩
  let α : Path (1 : Circle) (-1 : Circle) :=
    ⟨⟨fun s ↦ (P s).val.1, continuous_subtype_val.fst.comp P.continuous⟩,
      (congrArg (fun q : MappingPathFiber circleSqMap 1 ↦ q.val.1) P.source).trans
        (congrArg Prod.fst (MappingPathFiber.basepoint_val _ _)),
      (congrArg (fun q : MappingPathFiber circleSqMap 1 ↦ q.val.1) P.target).trans
        (congrArg Prod.fst circleSqFiberAntipode_val)⟩
  obtain ⟨θ, hθ⟩ := Circle.exists_lift α
  have h_not_one : Circle.exp (θ 1 - θ 0) ≠ 1 := by
    rw [Circle.exp_sub, hθ 1, hθ 0, α.source, α.target, div_one]
    intro h1; have h2 := congrArg (Subtype.val : Circle → ℂ) h1; norm_num at h2
  let F : C(I × I, Circle) := ⟨fun ts ↦ (P ts.2).val.2 ts.1,
    (continuous_subtype_val.snd.comp (P.continuous.comp continuous_snd)).eval continuous_fst⟩
  have hF0 (s : I) : F (0, s) = Circle.exp (2 * θ s) := by
    change (P s).val.2 0 = Circle.exp (2 * θ s)
    rw [(P s).property.1, circleSqMap_apply, show (P s).val.1 = α s from rfl, ← hθ s, sq,
      ← Circle.exp_add, two_mul]
  let f₀ : C(I, ℝ) := ⟨fun s ↦ 2 * θ s, by fun_prop⟩
  let Θ := Circle.isCoveringMap_exp.liftHomotopy F f₀ hF0
  have hΘ (t s : I) : Circle.exp (Θ (t, s)) = F (t, s) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F f₀ hF0) (t, s)
  have hΘ0 (s : I) : Θ (0, s) = 2 * θ s := Circle.isCoveringMap_exp.liftHomotopy_zero F f₀ hF0 s
  have hΘ1_const : Θ (1, 1) = Θ (1, 0) :=
    Circle.isCoveringMap_exp.const_of_comp (g := fun s : I ↦ Θ (1, s)) (by fun_prop)
      (fun a b ↦ by rw [hΘ 1 a, hΘ 1 b]; exact ((P a).property.2).trans ((P b).property.2).symm) 1 0
  have hΘ_l : Θ (1, 0) = Θ (0, 0) :=
    Circle.isCoveringMap_exp.const_of_comp (g := fun t : I ↦ Θ (t, 0)) (by fun_prop)
      (fun a b ↦ by
        rw [hΘ a 0, hΘ b 0]; change (P 0).val.2 a = (P 0).val.2 b
        rw [P.source, MappingPathFiber.basepoint_val]; rfl) 1 0
  have hΘ_r : Θ (1, 1) = Θ (0, 1) :=
    Circle.isCoveringMap_exp.const_of_comp (g := fun t : I ↦ Θ (t, 1)) (by fun_prop)
      (fun a b ↦ by
        rw [hΘ a 1, hΘ b 1]; change (P 1).val.2 a = (P 1).val.2 b
        rw [P.target, circleSqFiberAntipode_val]; rfl) 1 0
  have h2 : 2 * θ 1 = 2 * θ 0 := by rw [← hΘ0 1, ← hΘ0 0, ← hΘ_r, ← hΘ_l, hΘ1_const]
  exact h_not_one (by rw [show θ 1 = θ 0 by linarith, sub_self, Circle.exp_zero])

private noncomputable def shrinkCircleFiberPath (θ : C(I, ℝ)) (hθ1 : Circle.exp (θ 1) = 1)
    (sgn : Circle) (hsgn : sgn ^ 2 = 1) : C(I, MappingPathFiber circleSqMap 1) where
  toFun s := ⟨(sgn * Circle.exp (θ s / 2),
      ⟨fun t ↦ Circle.exp (θ (Set.Icc.convexComb s 1 t)), by fun_prop⟩),
    by
      change Circle.exp (θ (Set.Icc.convexComb s 1 0)) = circleSqMap (sgn * Circle.exp (θ s / 2))
      rw [circleSqMap_apply, Set.Icc.convexComb_zero, mul_pow, hsgn, one_mul, sq, ← Circle.exp_add,
        add_halves],
    by change Circle.exp (θ (Set.Icc.convexComb s 1 1)) = 1; rw [Set.Icc.convexComb_one, hθ1]⟩
  continuous_toFun := (((by fun_prop : Continuous fun s : I ↦ sgn * Circle.exp (θ s / 2)).prodMk <|
    ContinuousMap.continuous_of_continuous_uncurry _
      (by fun_prop : Continuous fun st : I × I ↦
        Circle.exp (θ (Set.Icc.convexComb st.1 1 st.2)))).subtype_mk _)

private theorem joined_circleSq_basepoint_or_antipode (p : MappingPathFiber circleSqMap 1) :
    Joined p (MappingPathFiber.basepoint circleSqMap circleSqMap_one) ∨
      Joined p circleSqFiberAntipode := by
  obtain ⟨θ, hθ⟩ := Circle.exists_lift (⟨p.val.2, p.property.1, p.property.2⟩ :
    Path (circleSqMap p.val.1) 1)
  have heq_or_neg (a b : Circle) (hab : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
    have hc : (a : ℂ) ^ 2 = (b : ℂ) ^ 2 := by
      simpa only [Circle.coe_pow] using congrArg (Subtype.val : Circle → ℂ) hab
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 hc).imp Subtype.ext Subtype.ext
  have hθ1 : Circle.exp (θ 1) = 1 := (hθ 1).trans p.property.2
  have hsq0 : p.val.1 ^ 2 = (Circle.exp (θ 0 / 2)) ^ 2 := by
    rw [sq (Circle.exp _), ← Circle.exp_add, add_halves, hθ 0]
    exact (circleSqMap_apply p.val.1).symm.trans p.property.1.symm
  have hsq1 : (Circle.exp (θ 1 / 2)) ^ 2 = (1 : Circle) ^ 2 := by
    rw [one_pow, sq, ← Circle.exp_add, add_halves, hθ1]
  have hjoin (sgn : Circle) (hsgn : sgn ^ 2 = 1) (h0 : sgn * Circle.exp (θ 0 / 2) = p.val.1) :
      Joined p ⟨(sgn * Circle.exp (θ 1 / 2), ContinuousMap.const I 1),
        by rw [ContinuousMap.const_apply, circleSqMap_apply, mul_pow, hsgn, one_mul, hsq1, one_pow],
        rfl⟩ :=
    ⟨⟨shrinkCircleFiberPath θ hθ1 sgn hsgn,
      Subtype.ext (Prod.ext h0 (ContinuousMap.ext fun t ↦
        (congrArg (fun u ↦ Circle.exp (θ u)) (Set.Icc.convexComb_zero_one t)).trans (hθ t))),
      Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦
        (congrArg (fun u ↦ Circle.exp (θ u)) (Set.Icc.convexComb_eq 1 t)).trans hθ1))⟩⟩
  rcases heq_or_neg p.val.1 (Circle.exp (θ 0 / 2)) hsq0 with hp0 | hp0 <;>
    rcases heq_or_neg (Circle.exp (θ 1 / 2)) 1 hsq1 with hp1 | hp1
  · refine Or.inl ?_; convert hjoin 1 (one_pow 2) ((one_mul _).trans hp0.symm) using 1
    apply Subtype.ext; rw [MappingPathFiber.basepoint_val]; exact Prod.ext (by simp [hp1]) rfl
  · refine Or.inr ?_; convert hjoin 1 (one_pow 2) ((one_mul _).trans hp0.symm) using 1
    apply Subtype.ext; rw [circleSqFiberAntipode_val]; exact Prod.ext (by simp [hp1]) rfl
  · refine Or.inr ?_; convert hjoin (-1) (by simp) ((neg_one_mul _).trans hp0.symm) using 1
    apply Subtype.ext; rw [circleSqFiberAntipode_val]; exact Prod.ext (by simp [hp1]) rfl
  · refine Or.inl ?_; convert hjoin (-1) (by simp) ((neg_one_mul _).trans hp0.symm) using 1
    apply Subtype.ext; rw [MappingPathFiber.basepoint_val]; exact Prod.ext (by simp [hp1]) rfl

/-- The antipodal fiber class in `[S^0, Fib_*(circleSqMap)]_*` is distinct from `const`. -/
theorem circleSqFiberAntipode_mk_ne_const :
    PointedHomotopySet.mk
        ((BasedMap.boolHomeomorph (MappingPathFiber circleSqMap 1)
          (MappingPathFiber.basepoint circleSqMap circleSqMap_one)).symm circleSqFiberAntipode) ≠
      PointedHomotopySet.const Bool false (MappingPathFiber circleSqMap 1)
        (MappingPathFiber.basepoint circleSqMap circleSqMap_one) := by
  intro h
  rw [PointedHomotopySet.const_def, PointedHomotopySet.mk_eq_mk_iff,
    BasedMap.bool_homotopicRel_iff_joined, BasedMap.boolHomeomorph_symm_apply_true,
    ContinuousMap.const_apply] at h
  exact not_joined_circleSq_basepoint_antipode h.symm

/-- For the squaring map `z ↦ z ^ 2` on `Circle` at `1 : Circle` tested at `W = Bool` (`false`),
the fiber pointed homotopy set is nontrivial. -/
instance instNontrivialPointedHomotopySetBoolMappingPathFiberCircleSq :
    Nontrivial (PointedHomotopySet Bool false (MappingPathFiber circleSqMap 1)
      (MappingPathFiber.basepoint circleSqMap circleSqMap_one)) :=
  ⟨⟨_, _, circleSqFiberAntipode_mk_ne_const⟩⟩

/-- Explicit pointed bijection identifying `[S^0, Fib_*(circleSqMap)]_*` with `Bool` (`false` for
`const` and `true` for the antipodal fiber class `circleSqFiberAntipode`). -/
noncomputable def pointedHomotopySetBoolMappingPathFiberCircleSqEquivBool :
    PointedHomotopySet Bool false (MappingPathFiber circleSqMap 1)
      (MappingPathFiber.basepoint circleSqMap circleSqMap_one) ≃ Bool := by
  classical
  let bp := MappingPathFiber.basepoint circleSqMap circleSqMap_one
  let c₀ := PointedHomotopySet.const Bool false (MappingPathFiber circleSqMap 1) bp
  let c₁ := PointedHomotopySet.mk
    ((BasedMap.boolHomeomorph (MappingPathFiber circleSqMap 1) bp).symm circleSqFiberAntipode)
  refine { toFun := fun c ↦ decide (c ≠ c₀), invFun := fun b ↦ Bool.rec c₀ c₁ b,
           left_inv := fun c ↦ ?_, right_inv := fun b ↦ ?_ }
  · induction c with | hmk u =>
    rcases joined_circleSq_basepoint_or_antipode (u.1 true) with hj0 | hj1
    · have hc0 : PointedHomotopySet.mk u = c₀ := by
        rw [show c₀ = _ from PointedHomotopySet.const_def _ _ _ _, PointedHomotopySet.mk_eq_mk_iff,
          BasedMap.bool_homotopicRel_iff_joined, ContinuousMap.const_apply]
        exact hj0
      change Bool.rec c₀ c₁ (decide (PointedHomotopySet.mk u ≠ c₀)) = PointedHomotopySet.mk u
      rw [decide_eq_false (not_not.mpr hc0), hc0]
    · have hc1 : PointedHomotopySet.mk u = c₁ := by
        rw [PointedHomotopySet.mk_eq_mk_iff, BasedMap.bool_homotopicRel_iff_joined,
          BasedMap.boolHomeomorph_symm_apply_true]
        exact hj1
      change Bool.rec c₀ c₁ (decide (PointedHomotopySet.mk u ≠ c₀)) = PointedHomotopySet.mk u
      rw [decide_eq_true (hc1 ▸ circleSqFiberAntipode_mk_ne_const), hc1]
  · cases b
    · exact decide_eq_false (not_not.mpr rfl)
    · exact decide_eq_true circleSqFiberAntipode_mk_ne_const

/-- Finite type instance on `[S^0, Fib_*(circleSqMap)]_*` with cardinality `2`. -/
noncomputable instance instFintypePointedHomotopySetBoolMappingPathFiberCircleSq :
    Fintype (PointedHomotopySet Bool false (MappingPathFiber circleSqMap 1)
      (MappingPathFiber.basepoint circleSqMap circleSqMap_one)) :=
  Fintype.ofEquiv Bool pointedHomotopySetBoolMappingPathFiberCircleSqEquivBool.symm

/-- The pointed homotopy set `[S^0, Fib_*(z ↦ z ^ 2)]_*` has exact cardinality `2`. -/
theorem card_pointedHomotopySetBoolMappingPathFiberCircleSq :
    Fintype.card (PointedHomotopySet Bool false (MappingPathFiber circleSqMap 1)
      (MappingPathFiber.basepoint circleSqMap circleSqMap_one)) = 2 :=
  Fintype.card_congr pointedHomotopySetBoolMappingPathFiberCircleSqEquivBool

end CircleWitnesses

end TauCeti
