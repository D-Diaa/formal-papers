module

public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Uniform Extended Metric Spaces of Continuous Maps and Lipschitz Composition Estimates

Given a topological space `X` and an extended pseudometric (or extended metric) space `Y`, the
bundled continuous mapping space `C(X, Y)` carries the compact-open topology in Mathlib, which
differs from the topology of global uniform convergence whenever `X` is noncompact. Under standard
Lean axioms, this module introduces the type wrapper `PaperLib.ContinuousMap.Uniform X Y`
equipping bundled continuous maps `X → Y` with the global supremum extended distance
`edist f g = ⨆ x : X, edist (f x) (g x)` pulled back isometrically along `UniformFun` (`X →ᵤ Y`),
together with the extended optimal Lipschitz constant `PaperLib.EMetric.lipConst f : ℝ≥0∞` and
binary and `r`-fold chain-composition distance bounds.

## Main definitions

* `PaperLib.ContinuousMap.Uniform`, `PaperLib.ContinuousMap.toUniform`,
  `PaperLib.ContinuousMap.equivUniform`, `PaperLib.ContinuousMap.Uniform.id`,
  `PaperLib.ContinuousMap.Uniform.const`, `PaperLib.ContinuousMap.Uniform.comp`,
  `PaperLib.ContinuousMap.Uniform.toUniformFun`, `PaperLib.ContinuousMap.Uniform.chainComp`:
  bundled continuous maps equipped with the global uniform extended (pseudo)metric, equivalence with
  `C(X, Y)`, category-like operations, embedding into `X →ᵤ Y`, and `r`-fold chain composition.
* `PaperLib.ContinuousMap.Uniform.instPseudoEMetricSpace`,
  `PaperLib.ContinuousMap.Uniform.instEMetricSpace`,
  `PaperLib.ContinuousMap.Uniform.instCompleteSpace`: extended (pseudo)metric and completeness
  instances.
* `PaperLib.EMetric.lipConst`: extended optimal Lipschitz constant in `ℝ≥0∞`.

## Main results

* `PaperLib.ContinuousMap.Uniform.edist_eq_iSup`,
  `PaperLib.ContinuousMap.Uniform.tendsto_iff_tendstoUniformly`,
  `PaperLib.ContinuousMap.Uniform.tendsto_apply`,
  `PaperLib.ContinuousMap.Uniform.edist_id_const_eq_top_iff`,
  `PaperLib.ContinuousMap.Uniform.edist_id_const_zero_real`: uniform/pointwise convergence and
  infinite-distance characterization of unboundedness.
* `PaperLib.EMetric.lipConst_le_of_lipschitzWith`,
  `PaperLib.EMetric.lipConst_le_coe_iff_of_pos`, `PaperLib.EMetric.continuous_of_lipConst_lt_top`,
  `PaperLib.EMetric.lipConst_le_liminf_of_tendsto`, `PaperLib.EMetric.lipConst_le_of_tendsto`,
  `PaperLib.EMetric.lipConst_le_coe_iff`, `PaperLib.EMetric.edist_le_lipConst_mul_edist`,
  `PaperLib.EMetric.lipConst_comp_le`: equivalence with `LipschitzWith`, continuity under
  `lipConst f < ⊤`, pointwise limit lower semicontinuity, and submultiplicativity on metric spaces.
* `PaperLib.ContinuousMap.Uniform.edist_comp_le_of_lipschitzWith`,
  `PaperLib.ContinuousMap.Uniform.edist_comp_le_of_edist_ne_top`,
  `PaperLib.ContinuousMap.Uniform.edist_comp_le`,
  `PaperLib.ContinuousMap.Uniform.edist_chainComp_le`,
  `PaperLib.ContinuousMap.Uniform.edist_chainComp_le_of_prefix_lipschitzWith`: binary and `r`-fold
  iterated composition inequalities on metric and extended pseudometric spaces.

## References

* N. Bourbaki, *General Topology*, Springer, 1989, `doi:10.1007/978-3-642-61703-4`.
* Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Springer, 2019,
  `doi:10.1007/978-3-030-16489-8`.
* N. Weaver, *Lipschitz Algebras*, World Scientific, 1999, `doi:10.1142/4100`.
-/

public section

open Filter Function Set
open scoped NNReal ENNReal Topology UniformConvergence

namespace PaperLib

/-- The type of bundled continuous maps from `X` to `Y` equipped with the global uniform extended
pseudometric `edist f g = ⨆ x : X, edist (f x) (g x)` rather than the compact-open topology on
`C(X, Y)`. -/
@[ext]
structure ContinuousMap.Uniform (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The underlying bundled continuous map. -/
  toContinuousMap : C(X, Y)

namespace ContinuousMap

section Basic

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- Coercion of `PaperLib.ContinuousMap.Uniform X Y` to functions `X → Y`. -/
instance Uniform.instFunLike : FunLike (ContinuousMap.Uniform X Y) X Y where
  coe f := f.toContinuousMap
  coe_injective _ _ h := ContinuousMap.Uniform.ext (DFunLike.coe_injective h)

/-- Elements of `PaperLib.ContinuousMap.Uniform X Y` are continuous maps from `X` to `Y`. -/
instance Uniform.instContinuousMapClass :
    ContinuousMapClass (ContinuousMap.Uniform X Y) X Y where
  map_continuous f := f.toContinuousMap.continuous

@[simp, grind =]
theorem Uniform.coe_toContinuousMap (f : ContinuousMap.Uniform X Y) :
    (f.toContinuousMap : X → Y) = f :=
  rfl

@[simp, grind =]
theorem Uniform.coe_mk (f : C(X, Y)) : ((⟨f⟩ : ContinuousMap.Uniform X Y) : X → Y) = f :=
  rfl

/-- View a bundled continuous map `f : C(X, Y)` as an element of
`PaperLib.ContinuousMap.Uniform X Y`. -/
@[expose]
def toUniform (f : C(X, Y)) : ContinuousMap.Uniform X Y := ⟨f⟩

/-- Definitional unfolding of `PaperLib.ContinuousMap.toUniform`. -/
theorem toUniform_def (f : C(X, Y)) : toUniform f = ⟨f⟩ := rfl

@[simp, grind =]
theorem toContinuousMap_toUniform (f : C(X, Y)) : (toUniform f).toContinuousMap = f := rfl

@[simp, grind =]
theorem Uniform.toUniform_toContinuousMap (f : ContinuousMap.Uniform X Y) :
    toUniform f.toContinuousMap = f :=
  rfl

@[simp, grind =]
theorem coe_toUniform (f : C(X, Y)) : (toUniform f : X → Y) = f := rfl

theorem toUniform_apply (f : C(X, Y)) (x : X) : toUniform f x = f x := rfl

variable (X Y) in
/-- Canonical equivalence between `C(X, Y)` and `PaperLib.ContinuousMap.Uniform X Y`. -/
@[expose]
def equivUniform : C(X, Y) ≃ ContinuousMap.Uniform X Y where
  toFun := toUniform
  invFun := Uniform.toContinuousMap
  left_inv _ := rfl
  right_inv _ := rfl

variable (X Y) in
/-- Definitional unfolding of `PaperLib.ContinuousMap.equivUniform`. -/
theorem equivUniform_def :
    equivUniform X Y = ⟨toUniform, Uniform.toContinuousMap, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

@[simp, grind =]
theorem equivUniform_apply (f : C(X, Y)) : equivUniform X Y f = toUniform f := rfl

@[simp, grind =]
theorem equivUniform_symm_apply (f : ContinuousMap.Uniform X Y) :
    (equivUniform X Y).symm f = f.toContinuousMap :=
  rfl

@[simp]
theorem coe_equivUniform :
    (equivUniform X Y : C(X, Y) → ContinuousMap.Uniform X Y) = toUniform :=
  rfl

@[simp]
theorem coe_equivUniform_symm :
    ((equivUniform X Y).symm : ContinuousMap.Uniform X Y → C(X, Y)) =
      Uniform.toContinuousMap :=
  rfl

namespace Uniform

variable (X) in
/-- The identity map on `X` as an element of `PaperLib.ContinuousMap.Uniform X X`. -/
@[expose]
def id : ContinuousMap.Uniform X X :=
  toUniform (_root_.ContinuousMap.id X)

variable (X) in
/-- Definitional unfolding of `PaperLib.ContinuousMap.Uniform.id`. -/
theorem id_def :
    Uniform.id X = toUniform (_root_.ContinuousMap.id X) :=
  rfl

@[simp]
theorem coe_id : (Uniform.id X : X → X) = _root_.id := rfl

@[simp, grind =]
theorem id_apply (x : X) : Uniform.id X x = x := rfl

variable (X) in
/-- The constant map `x ↦ y` on `X` as an element of `PaperLib.ContinuousMap.Uniform X Y`. -/
@[expose]
def const (y : Y) : ContinuousMap.Uniform X Y :=
  toUniform (_root_.ContinuousMap.const X y)

variable (X) in
/-- Definitional unfolding of `PaperLib.ContinuousMap.Uniform.const`. -/
theorem const_def (y : Y) :
    const X y = toUniform (_root_.ContinuousMap.const X y) :=
  rfl

@[simp]
theorem coe_const (y : Y) : (const X y : X → Y) = Function.const X y := rfl

@[simp, grind =]
theorem const_apply (y : Y) (x : X) : const X y x = y := rfl

/-- Inhabitation of `PaperLib.ContinuousMap.Uniform X Y` from `[Inhabited Y]`. -/
instance instInhabited [Inhabited Y] : Inhabited (ContinuousMap.Uniform X Y) :=
  ⟨const X default⟩

/-- Composition of bundled uniform continuous maps. -/
@[expose]
def comp (g : ContinuousMap.Uniform Y Z) (f : ContinuousMap.Uniform X Y) :
    ContinuousMap.Uniform X Z :=
  toUniform (g.toContinuousMap.comp f.toContinuousMap)

/-- Definitional unfolding of `PaperLib.ContinuousMap.Uniform.comp`. -/
theorem comp_def (g : ContinuousMap.Uniform Y Z) (f : ContinuousMap.Uniform X Y) :
    g.comp f = toUniform (g.toContinuousMap.comp f.toContinuousMap) :=
  rfl

@[simp]
theorem coe_comp (g : ContinuousMap.Uniform Y Z) (f : ContinuousMap.Uniform X Y) :
    (g.comp f : X → Z) = g ∘ f :=
  rfl

@[simp, grind =]
theorem comp_apply (g : ContinuousMap.Uniform Y Z) (f : ContinuousMap.Uniform X Y) (x : X) :
    g.comp f x = g (f x) :=
  rfl

@[simp, grind =]
theorem id_comp (f : ContinuousMap.Uniform X Y) : (Uniform.id Y).comp f = f := by
  ext x; rfl

@[simp, grind =]
theorem comp_id (f : ContinuousMap.Uniform X Y) : f.comp (Uniform.id X) = f := by
  ext x; rfl

@[simp, grind =]
theorem comp_assoc (h : ContinuousMap.Uniform Z W) (g : ContinuousMap.Uniform Y Z)
    (f : ContinuousMap.Uniform X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

/-- Canonical embedding of `PaperLib.ContinuousMap.Uniform X Y` into `X →ᵤ Y`. -/
@[expose]
def toUniformFun (f : ContinuousMap.Uniform X Y) : X →ᵤ Y :=
  UniformFun.ofFun f

/-- Definitional unfolding of `PaperLib.ContinuousMap.Uniform.toUniformFun`. -/
theorem toUniformFun_def (f : ContinuousMap.Uniform X Y) :
    f.toUniformFun = UniformFun.ofFun f :=
  rfl

@[simp, grind =]
theorem toFun_toUniformFun (f : ContinuousMap.Uniform X Y) :
    UniformFun.toFun f.toUniformFun = f :=
  rfl

/-- `PaperLib.ContinuousMap.Uniform.toUniformFun` is injective. -/
theorem toUniformFun_injective :
    Injective (toUniformFun : ContinuousMap.Uniform X Y → X →ᵤ Y) :=
  fun _ _ h ↦ DFunLike.coe_injective (congrArg UniformFun.toFun h)

end Uniform

end Basic

namespace Uniform

section PseudoEMetricSpace

variable {X Y Z : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- The uniform extended pseudometric space structure on `PaperLib.ContinuousMap.Uniform X Y`,
induced from `X →ᵤ Y` with `edist f g = ⨆ x : X, edist (f x) (g x)`. -/
noncomputable instance instPseudoEMetricSpace :
    PseudoEMetricSpace (ContinuousMap.Uniform X Y) :=
  PseudoEMetricSpace.induced toUniformFun inferInstance

/-- The uniform extended distance on `PaperLib.ContinuousMap.Uniform X Y` is the supremum of
pointwise extended distances over `X`. -/
theorem edist_eq_iSup (f g : ContinuousMap.Uniform X Y) :
    edist f g = ⨆ x : X, edist (f x) (g x) :=
  rfl

/-- Pointwise extended distance is bounded above by the uniform extended distance. -/
theorem edist_apply_le (f g : ContinuousMap.Uniform X Y) (x : X) :
    edist (f x) (g x) ≤ edist f g :=
  le_iSup (fun x ↦ edist (f x) (g x)) x

/-- The uniform extended distance is at most `C` if and only if every pointwise extended distance
is at most `C`. -/
theorem edist_le_iff {f g : ContinuousMap.Uniform X Y} {C : ℝ≥0∞} :
    edist f g ≤ C ↔ ∀ x : X, edist (f x) (g x) ≤ C :=
  iSup_le_iff

/-- The embedding `toUniformFun : PaperLib.ContinuousMap.Uniform X Y → X →ᵤ Y` is an isometry. -/
theorem isometry_toUniformFun :
    Isometry (toUniformFun : ContinuousMap.Uniform X Y → X →ᵤ Y) :=
  fun _ _ ↦ rfl

/-- Convergence in `PaperLib.ContinuousMap.Uniform X Y` is equivalent to global uniform convergence
on `X`. -/
theorem tendsto_iff_tendstoUniformly {ι : Type*} {F : ι → ContinuousMap.Uniform X Y}
    {f : ContinuousMap.Uniform X Y} {l : Filter ι} :
    Tendsto F l (𝓝 f) ↔ TendstoUniformly (fun i x ↦ F i x) f l := by
  rw [isometry_toUniformFun.isUniformInducing.isInducing.tendsto_nhds_iff,
    UniformFun.tendsto_iff_tendstoUniformly]
  rfl

/-- Convergence in `PaperLib.ContinuousMap.Uniform X Y` implies pointwise convergence at every
`x : X`. -/
theorem tendsto_apply {ι : Type*} {F : ι → ContinuousMap.Uniform X Y}
    {f : ContinuousMap.Uniform X Y} {l : Filter ι}
    (h : Tendsto F l (𝓝 f)) (x : X) :
    Tendsto (fun i ↦ F i x) l (𝓝 (f x)) :=
  (tendsto_iff_tendstoUniformly.mp h).tendsto_at x

/-- Evaluation at any point `x : X` is `1`-Lipschitz on `PaperLib.ContinuousMap.Uniform X Y`. -/
theorem lipschitzWith_eval (x : X) :
    LipschitzWith 1 (fun f : ContinuousMap.Uniform X Y ↦ f x) :=
  LipschitzWith.of_edist_le fun f g ↦ edist_apply_le f g x

/-- Precomposition by a fixed continuous map `f` is `1`-Lipschitz in the uniform extended
distance. -/
theorem edist_comp_right_le (g g' : ContinuousMap.Uniform Y Z)
    (f : ContinuousMap.Uniform X Y) :
    edist (g.comp f) (g'.comp f) ≤ edist g g' :=
  edist_le_iff.mpr fun x ↦ edist_apply_le g g' (f x)

/-- The image of `PaperLib.ContinuousMap.Uniform.toUniformFun` in `X →ᵤ Y` is the set of
continuous functions. -/
theorem range_toUniformFun :
    range (toUniformFun : ContinuousMap.Uniform X Y → X →ᵤ Y) =
      {g : X →ᵤ Y | Continuous (UniformFun.toFun g)} := by
  ext g
  simp only [mem_range, mem_ofPred]
  exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ map_continuous f,
    fun hg ↦ ⟨toUniform (⟨UniformFun.toFun g, hg⟩ : C(X, Y)), UniformFun.ofFun_toFun g⟩⟩

/-- `PaperLib.ContinuousMap.Uniform X Y` embeds as a closed subset of `X →ᵤ Y`. -/
theorem isClosed_range_toUniformFun :
    IsClosed (range (toUniformFun : ContinuousMap.Uniform X Y → X →ᵤ Y)) := by
  rw [range_toUniformFun]
  exact UniformFun.isClosed_setOfPred_continuous X

/-- When `Y` is a complete extended pseudometric space, `PaperLib.ContinuousMap.Uniform X Y` is
complete. -/
instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (ContinuousMap.Uniform X Y) :=
  (completeSpace_iff_isComplete_range isometry_toUniformFun.isUniformInducing).mpr
    isClosed_range_toUniformFun.isComplete

end PseudoEMetricSpace

section EMetricSpace

variable {X Y : Type*} [TopologicalSpace X] [EMetricSpace Y]

/-- When `Y` is an extended metric space, `PaperLib.ContinuousMap.Uniform X Y` is an extended
metric space. -/
noncomputable instance instEMetricSpace : EMetricSpace (ContinuousMap.Uniform X Y) :=
  EMetricSpace.induced toUniformFun toUniformFun_injective inferInstance

end EMetricSpace

section Unbounded

/-- On a pseudometric space `X` with basepoint `x₀ : X`, the uniform extended distance between the
identity map and the constant map `x₀` is `⊤` if and only if `X` is unbounded. -/
theorem edist_id_const_eq_top_iff {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    edist (Uniform.id X) (const X x₀) = ⊤ ↔ ¬ Bornology.IsBounded (univ : Set X) := by
  rw [← not_iff_not, ← ne_eq, not_not, Metric.isBounded_iff_subset_closedBall x₀]
  constructor
  · intro hne
    lift edist (Uniform.id X) (const X x₀) to ℝ≥0 using hne with c hc
    refine ⟨c, fun x _ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_nndist, NNReal.coe_le_coe, ← edist_le_coe, hc]
    exact edist_apply_le (Uniform.id X) (const X x₀) x
  · rintro ⟨r, hr⟩
    refine ((edist_le_iff (C := ENNReal.ofReal r).mpr fun x ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top).ne
    rw [id_apply, const_apply, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hr (mem_univ x))

/-- On `ℝ`, the uniform extended distance between `PaperLib.ContinuousMap.Uniform.id ℝ` and the
constant zero map is `⊤`. -/
theorem edist_id_const_zero_real :
    edist (Uniform.id ℝ) (const ℝ (0 : ℝ)) = ⊤ := by
  rw [edist_id_const_eq_top_iff, Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  rintro ⟨r, hr⟩
  have hmem := hr (mem_univ (max r 0 + 1))
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_pos (by positivity)] at hmem
  linarith [le_max_left r 0]

end Unbounded

end Uniform

end ContinuousMap

namespace EMetric

section PseudoEMetricSpace

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The extended optimal Lipschitz constant of `f : X → Y` between extended pseudometric spaces,
defined in `ℝ≥0∞` as the supremum of `edist (f x) (f y) / edist x y` over all `x ≠ y`. -/
@[expose]
noncomputable def lipConst (f : X → Y) : ℝ≥0∞ :=
  ⨆ (x : X) (y : X) (_ : x ≠ y), edist (f x) (f y) / edist x y

/-- Definitional unfolding of `PaperLib.EMetric.lipConst`. -/
theorem lipConst_def (f : X → Y) :
    lipConst f = ⨆ (x : X) (y : X) (_ : x ≠ y), edist (f x) (f y) / edist x y :=
  rfl

/-- Every `K`-Lipschitz map between extended pseudometric spaces has
`PaperLib.EMetric.lipConst f ≤ K`. -/
theorem lipConst_le_of_lipschitzWith {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith K f) : lipConst f ≤ K :=
  iSup₂_le fun x y ↦ iSup_le fun _ ↦ ENNReal.div_le_of_le_mul (hf x y)

/-- The identity map on an extended pseudometric space satisfies
`PaperLib.EMetric.lipConst id ≤ 1`. -/
theorem lipConst_id_le_one : lipConst (id : X → X) ≤ 1 := by
  simpa using lipConst_le_of_lipschitzWith LipschitzWith.id

/-- Every constant map has extended Lipschitz constant `0`. -/
@[simp]
theorem lipConst_const (y : Y) : lipConst (fun _ : X ↦ y) = 0 :=
  nonpos_iff_eq_zero.mp <| by simpa using lipConst_le_of_lipschitzWith (LipschitzWith.const y)

/-- On a subsingleton domain, every map has extended Lipschitz constant `0`. -/
@[simp]
theorem lipConst_of_subsingleton [Subsingleton X] (f : X → Y) : lipConst f = 0 := by
  simp [lipConst_def]

/-- Lower semicontinuity of `PaperLib.EMetric.lipConst` under pointwise filter convergence: if
`F i x → f x` for every `x : X` along a nontrivial filter `l`, then
`lipConst f ≤ liminf (fun i ↦ lipConst (F i)) l`. -/
theorem lipConst_le_liminf_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → X → Y} {f : X → Y} (hF : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    lipConst f ≤ liminf (fun i ↦ lipConst (F i)) l := by
  refine iSup₂_le fun x y ↦ iSup_le fun hxy ↦ ?_
  have hed : Tendsto (fun i ↦ edist (F i x) (F i y)) l (𝓝 (edist (f x) (f y))) :=
    (hF x).edist (hF y)
  by_cases htop : edist x y = ⊤
  · simp [htop]
  by_cases h0 : edist x y = 0
  · by_cases hf0 : edist (f x) (f y) = 0
    · simp [h0, hf0]
    · have hev : ∀ᶠ i in l, 0 < edist (F i x) (F i y) :=
        hed.eventually (lt_mem_nhds (pos_iff_ne_zero.mpr hf0))
      have htop_ev : ∀ᶠ i in l, lipConst (F i) = ⊤ := by
        filter_upwards [hev] with i hi
        rw [eq_top_iff]
        refine le_iSup₂_of_le x y (le_iSup_of_le hxy ?_)
        rw [h0, ENNReal.div_zero hi.ne']
      rw [liminf_congr htop_ev, liminf_const]
      exact le_top
  · have hq : Tendsto (fun i ↦ edist (F i x) (F i y) / edist x y) l
        (𝓝 (edist (f x) (f y) / edist x y)) := by
      simp_rw [div_eq_mul_inv]
      exact ENNReal.Tendsto.mul_const hed (Or.inr (ENNReal.inv_ne_top.mpr h0))
    rw [← hq.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun i ↦
      le_iSup₂_of_le x y (le_iSup (fun _ : x ≠ y ↦ edist (F i x) (F i y) / edist x y) hxy))

/-- Pointwise limit persistence of upper bounds on `PaperLib.EMetric.lipConst`: if `F i x → f x`
for every `x : X` along a nontrivial filter `l` and `lipConst (F i) ≤ C` eventually along `l`, then
`lipConst f ≤ C`. -/
theorem lipConst_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → X → Y} {f : X → Y} {C : ℝ≥0∞}
    (hF : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x)))
    (hC : ∀ᶠ i in l, lipConst (F i) ≤ C) :
    lipConst f ≤ C :=
  (lipConst_le_liminf_of_tendsto hF).trans (liminf_le_of_frequently_le' hC.frequently)

end PseudoEMetricSpace

section EMetricSpace

variable {X Y : Type*} [EMetricSpace X] [PseudoEMetricSpace Y]

/-- On an extended metric space `X`, if `edist x y ≠ ⊤`, then
`edist (f x) (f y) ≤ lipConst f * edist x y`. -/
theorem edist_le_lipConst_mul_edist_of_ne_top {f : X → Y} {x y : X} (hxy : edist x y ≠ ⊤) :
    edist (f x) (f y) ≤ lipConst f * edist x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · rw [← ENNReal.div_le_iff_le_mul (Or.inl (edist_eq_zero.not.mpr hne)) (Or.inl hxy)]
    exact le_iSup₂_of_le x y (le_iSup (fun _ : x ≠ y ↦ edist (f x) (f y) / edist x y) hne)

/-- On an extended metric space `X`, if `0 < lipConst f`, then
`edist (f x) (f y) ≤ lipConst f * edist x y` for all `x, y : X`. -/
theorem edist_le_lipConst_mul_edist_of_pos {f : X → Y} (hf : 0 < lipConst f) (x y : X) :
    edist (f x) (f y) ≤ lipConst f * edist x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · rw [← ENNReal.div_le_iff_le_mul (Or.inl (edist_eq_zero.not.mpr hne)) (Or.inr hf.ne')]
    exact le_iSup₂_of_le x y (le_iSup (fun _ : x ≠ y ↦ edist (f x) (f y) / edist x y) hne)

/-- On an extended metric space `X`, for every positive constant `K : ℝ≥0`, `lipConst f ≤ K` holds
if and only if `f` is `K`-Lipschitz. -/
theorem lipConst_le_coe_iff_of_pos {f : X → Y} {K : ℝ≥0} (hK : 0 < K) :
    lipConst f ≤ K ↔ LipschitzWith K f := by
  refine ⟨fun h x y ↦ ?_, lipConst_le_of_lipschitzWith⟩
  rcases eq_or_ne x y with rfl | hne
  · simp
  · rw [← ENNReal.div_le_iff_le_mul (Or.inl (edist_eq_zero.not.mpr hne))
      (Or.inr (ENNReal.coe_pos.mpr hK).ne')]
    exact (le_iSup₂_of_le x y
      (le_iSup (fun _ : x ≠ y ↦ edist (f x) (f y) / edist x y) hne)).trans h

/-- Every map from an extended metric space `X` to an extended pseudometric space `Y` with
`lipConst f < ⊤` is `K`-Lipschitz for some `K : ℝ≥0`. -/
theorem exists_lipschitzWith_of_lipConst_lt_top {f : X → Y} (hf : lipConst f < ⊤) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  refine ⟨max (lipConst f).toNNReal 1, (lipConst_le_coe_iff_of_pos ?_).mp ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  · rw [ENNReal.coe_max, ENNReal.coe_toNNReal hf.ne]
    exact le_max_left _ _

/-- Every map from an extended metric space `X` with `lipConst f < ⊤` is uniformly continuous. -/
theorem uniformContinuous_of_lipConst_lt_top {f : X → Y} (hf : lipConst f < ⊤) :
    UniformContinuous f :=
  let ⟨_, hK⟩ := exists_lipschitzWith_of_lipConst_lt_top hf
  hK.uniformContinuous

/-- Every map from an extended metric space `X` with `lipConst f < ⊤` is continuous. -/
theorem continuous_of_lipConst_lt_top {f : X → Y} (hf : lipConst f < ⊤) :
    Continuous f :=
  (uniformContinuous_of_lipConst_lt_top hf).continuous

end EMetricSpace

section MetricSpace

variable {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]

/-- On a metric space `X`, `edist (f x) (f y) ≤ lipConst f * edist x y` holds unconditionally for
all `x, y : X`. -/
theorem edist_le_lipConst_mul_edist (f : X → Y) (x y : X) :
    edist (f x) (f y) ≤ lipConst f * edist x y :=
  edist_le_lipConst_mul_edist_of_ne_top (edist_ne_top x y)

/-- On a metric space `X`, `lipConst f ≤ C` holds if and only if
`edist (f x) (f y) ≤ C * edist x y` for all `x, y : X`. -/
theorem lipConst_le_iff {f : X → Y} {C : ℝ≥0∞} :
    lipConst f ≤ C ↔ ∀ x y : X, edist (f x) (f y) ≤ C * edist x y :=
  ⟨fun h x y ↦ (edist_le_lipConst_mul_edist f x y).trans (mul_left_mono h),
    fun h ↦ iSup₂_le fun x y ↦ iSup_le fun _ ↦ ENNReal.div_le_of_le_mul (h x y)⟩

/-- On a metric space `X`, `lipConst f ≤ K` holds for every `K : ℝ≥0` (including `K = 0`) if and
only if `f` is `K`-Lipschitz. -/
@[simp, grind =]
theorem lipConst_le_coe_iff {f : X → Y} {K : ℝ≥0} :
    lipConst f ≤ K ↔ LipschitzWith K f :=
  lipConst_le_iff

/-- On a nontrivial metric space `X`, the identity map has `PaperLib.EMetric.lipConst id = 1`. -/
@[simp]
theorem lipConst_id [Nontrivial X] : lipConst (id : X → X) = 1 := by
  refine le_antisymm lipConst_id_le_one ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine le_iSup₂_of_le x y (le_iSup_of_le hxy ?_)
  dsimp only [id]
  rw [ENNReal.div_self (edist_eq_zero.not.mpr hxy) (edist_ne_top x y)]

end MetricSpace

/-- Submultiplicativity of `PaperLib.EMetric.lipConst` under composition on metric spaces: if `X`
and `Y` are metric spaces and `Z` is an extended pseudometric space, then
`lipConst (g ∘ f) ≤ lipConst g * lipConst f`. -/
theorem lipConst_comp_le {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [PseudoEMetricSpace Z]
    (g : Y → Z) (f : X → Y) :
    lipConst (g ∘ f) ≤ lipConst g * lipConst f :=
  lipConst_le_iff.mpr fun x y ↦ calc
    edist (g (f x)) (g (f y))
      ≤ lipConst g * edist (f x) (f y) := edist_le_lipConst_mul_edist g (f x) (f y)
    _ ≤ lipConst g * (lipConst f * edist x y) :=
        mul_right_mono (edist_le_lipConst_mul_edist f x y)
    _ = (lipConst g * lipConst f) * edist x y := (mul_assoc _ _ _).symm

end EMetric

namespace ContinuousMap.Uniform

section TwoMapComp

private theorem edist_comp_le_of_pointwise {X Y Z : Type*} [TopologicalSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
    (g g' : ContinuousMap.Uniform Y Z) (f f' : ContinuousMap.Uniform X Y) {M : ℝ≥0∞}
    (h : ∀ x : X, edist (g' (f x)) (g' (f' x)) ≤ M * edist (f x) (f' x)) :
    edist (g.comp f) (g'.comp f') ≤ edist g g' + M * edist f f' :=
  calc
    edist (g.comp f) (g'.comp f')
      ≤ edist (g.comp f) (g'.comp f) + edist (g'.comp f) (g'.comp f') := edist_triangle _ _ _
    _ ≤ edist g g' + M * edist f f' :=
        add_le_add (edist_comp_right_le g g' f)
          (edist_le_iff.mpr fun x ↦ (h x).trans (mul_right_mono (edist_apply_le f f' x)))

/-- Driver's two-map composition inequality under an explicit `K`-Lipschitz hypothesis on `g'`:
`edist (g.comp f) (g'.comp f') ≤ edist g g' + K * edist f f'`. -/
theorem edist_comp_le_of_lipschitzWith {X Y Z : Type*} [TopologicalSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
    (g g' : ContinuousMap.Uniform Y Z) (f f' : ContinuousMap.Uniform X Y)
    {K : ℝ≥0} (hg' : LipschitzWith K g') :
    edist (g.comp f) (g'.comp f') ≤ edist g g' + K * edist f f' :=
  edist_comp_le_of_pointwise g g' f f' fun x ↦ hg' (f x) (f' x)

/-- Driver's two-map composition inequality on an extended metric intermediate space `Y` when
`edist f f' ≠ ⊤`. -/
theorem edist_comp_le_of_edist_ne_top {X Y Z : Type*} [TopologicalSpace X]
    [EMetricSpace Y] [PseudoEMetricSpace Z]
    (g g' : ContinuousMap.Uniform Y Z) {f f' : ContinuousMap.Uniform X Y}
    (hff' : edist f f' ≠ ⊤) :
    edist (g.comp f) (g'.comp f') ≤ edist g g' + EMetric.lipConst g' * edist f f' :=
  edist_comp_le_of_pointwise g g' f f' fun x ↦
    EMetric.edist_le_lipConst_mul_edist_of_ne_top (ne_top_of_le_ne_top hff' (edist_apply_le f f' x))

/-- Driver's two-map composition inequality on an extended metric intermediate space `Y` when
`0 < PaperLib.EMetric.lipConst g'`. -/
theorem edist_comp_le_of_lipConst_pos {X Y Z : Type*} [TopologicalSpace X]
    [EMetricSpace Y] [PseudoEMetricSpace Z]
    (g : ContinuousMap.Uniform Y Z) {g' : ContinuousMap.Uniform Y Z}
    (f f' : ContinuousMap.Uniform X Y) (hg' : 0 < EMetric.lipConst g') :
    edist (g.comp f) (g'.comp f') ≤ edist g g' + EMetric.lipConst g' * edist f f' :=
  edist_comp_le_of_pointwise g g' f f' fun x ↦
    EMetric.edist_le_lipConst_mul_edist_of_pos hg' (f x) (f' x)

/-- Driver's unconditional two-map composition inequality when the intermediate space `Y` is a
metric space:
`edist (g.comp f) (g'.comp f') ≤ edist g g' + PaperLib.EMetric.lipConst g' * edist f f'`. -/
theorem edist_comp_le {X Y Z : Type*} [TopologicalSpace X]
    [MetricSpace Y] [PseudoEMetricSpace Z]
    (g g' : ContinuousMap.Uniform Y Z) (f f' : ContinuousMap.Uniform X Y) :
    edist (g.comp f) (g'.comp f') ≤ edist g g' + EMetric.lipConst g' * edist f f' :=
  edist_comp_le_of_pointwise g g' f f' fun x ↦ EMetric.edist_le_lipConst_mul_edist g' (f x) (f' x)

end TwoMapComp

section ChainComp

/-- Iterated `r`-fold composition `(f 0) ∘ (f 1) ∘ ⋯ ∘ (f (r - 1))` of uniform continuous maps
along an indexed sequence of spaces `X : ℕ → Type*`, mapping `X r` to `X 0`. -/
@[expose]
def chainComp (X : ℕ → Type*) [∀ j, TopologicalSpace (X j)] :
    ∀ (r : ℕ), (∀ j : Fin r, ContinuousMap.Uniform (X (j.1 + 1)) (X j.1)) →
      ContinuousMap.Uniform (X r) (X 0)
  | 0, _ => Uniform.id (X 0)
  | r + 1, f => (f 0).comp (chainComp (fun k ↦ X (k + 1)) r (fun j ↦ f j.succ))

@[simp, grind =]
theorem chainComp_zero (X : ℕ → Type*) [∀ j, TopologicalSpace (X j)]
    (f : ∀ j : Fin 0, ContinuousMap.Uniform (X (j.1 + 1)) (X j.1)) :
    chainComp X 0 f = Uniform.id (X 0) :=
  rfl

@[simp, grind =]
theorem chainComp_succ (X : ℕ → Type*) [∀ j, TopologicalSpace (X j)] (r : ℕ)
    (f : ∀ j : Fin (r + 1), ContinuousMap.Uniform (X (j.1 + 1)) (X j.1)) :
    chainComp X (r + 1) f = (f 0).comp (chainComp (fun k ↦ X (k + 1)) r (fun j ↦ f j.succ)) :=
  rfl

/-- A `1`-fold chain composition equals its single constituent map `f 0`. -/
theorem chainComp_one (X : ℕ → Type*) [∀ j, TopologicalSpace (X j)]
    (f : ∀ j : Fin 1, ContinuousMap.Uniform (X (j.1 + 1)) (X j.1)) :
    chainComp X 1 f = f 0 := by
  simp

/-- Right-peeling recursion for `chainComp`: an `(r + 1)`-fold chain composition decomposes into
the first `r` maps composed with `f (Fin.last r)`. -/
theorem chainComp_snoc (X : ℕ → Type*) [∀ j, TopologicalSpace (X j)] (r : ℕ)
    (f : ∀ j : Fin (r + 1), ContinuousMap.Uniform (X (j.1 + 1)) (X j.1)) :
    chainComp X (r + 1) f =
      (chainComp X r (fun j ↦ f j.castSucc)).comp (f (Fin.last r)) := by
  induction r generalizing X with
  | zero => ext x; rfl
  | succ r ih =>
    ext x
    exact congrArg (f 0) (DFunLike.congr_fun (ih (fun k ↦ X (k + 1)) (fun j ↦ f j.succ)) x)

/-- Splitting a `(p + q)`-fold chain composition into the composition of its `p`-fold prefix and
its `q`-fold suffix. -/
theorem chainComp_append (X : ℕ → Type*) [∀ j, TopologicalSpace (X j)] (p q : ℕ)
    (f : ∀ j : Fin (p + q), ContinuousMap.Uniform (X (j.1 + 1)) (X j.1)) :
    chainComp X (p + q) f =
      (chainComp X p (fun j ↦ f (j.castAdd q))).comp
        (chainComp (fun k ↦ X (p + k)) q (fun j ↦ f (j.natAdd p))) := by
  induction q with
  | zero =>
    ext x
    simp [Fin.castAdd_zero]
  | succ q ih =>
    ext x
    have h1 := DFunLike.congr_fun (chainComp_snoc X (p + q) f) x
    have h2 := DFunLike.congr_fun (ih (fun j ↦ f j.castSucc)) (f (Fin.last (p + q)) x)
    have h3 := DFunLike.congr_fun
      (chainComp_snoc (fun k ↦ X (p + k)) q (fun j ↦ f (j.natAdd p))) x
    exact h1.trans (h2.trans (congrArg (chainComp X p fun j ↦ f (j.castAdd (q + 1))) h3.symm))

/-- Driver's `r`-fold iterated composition inequality for metric spaces `(X j)`:
`edist (chainComp X r f) (chainComp X r f')` is bounded by the sum over `j : Fin r` of
`(∏ i < j, lipConst (f' i)) * edist (f j) (f' j)`. -/
theorem edist_chainComp_le (X : ℕ → Type*) [∀ j, MetricSpace (X j)] (r : ℕ)
    (f f' : ∀ j : Fin r, ContinuousMap.Uniform (X (j.1 + 1)) (X j.1)) :
    edist (chainComp X r f) (chainComp X r f') ≤
      ∑ j : Fin r,
        (∏ i ∈ Finset.univ.filter (· < j), EMetric.lipConst (f' i)) *
          edist (f j) (f' j) := by
  induction r generalizing X with
  | zero => simp
  | succ r ih =>
    rw [chainComp_succ, chainComp_succ, Fin.sum_univ_succ]
    refine (edist_comp_le (f 0) (f' 0) _ _).trans ?_
    have h0 : (∏ i ∈ Finset.univ.filter (· < (0 : Fin (r + 1))), EMetric.lipConst (f' i)) = 1 := by
      convert Finset.prod_empty
      ext i
      simp
    rw [h0, one_mul]
    refine add_le_add le_rfl ((mul_right_mono (ih (fun k ↦ X (k + 1))
      (fun j ↦ f j.succ) (fun j ↦ f' j.succ))).trans ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc]
    refine mul_left_mono (le_of_eq ?_)
    simp_rw [Finset.prod_filter]
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_pos, Fin.succ_lt_succ_iff]

/-- Driver's `r`-fold iterated composition inequality on arbitrary extended pseudometric spaces
`(X j)` under Lipschitz bounds `K j` on each prefix composite `f' 0 ∘ ⋯ ∘ f' (j - 1)`. -/
theorem edist_chainComp_le_of_prefix_lipschitzWith (X : ℕ → Type*)
    [∀ j, PseudoEMetricSpace (X j)] (r : ℕ)
    (f f' : ∀ j : Fin r, ContinuousMap.Uniform (X (j.1 + 1)) (X j.1))
    {K : Fin r → ℝ≥0}
    (hK : ∀ j : Fin r,
      LipschitzWith (K j) (chainComp X j.1 (fun i ↦ f' (Fin.castLE j.isLt.le i)))) :
    edist (chainComp X r f) (chainComp X r f') ≤
      ∑ j : Fin r, (K j : ℝ≥0∞) * edist (f j) (f' j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [chainComp_snoc X r f, chainComp_snoc X r f', Fin.sum_univ_castSucc]
    have hlast : LipschitzWith (K (Fin.last r)) (chainComp X r (fun j ↦ f' j.castSucc)) :=
      hK (Fin.last r)
    refine (edist_comp_le_of_lipschitzWith _ _ _ _ hlast).trans ?_
    refine add_le_add (ih (fun j ↦ f j.castSucc) (fun j ↦ f' j.castSucc)
      (K := fun j ↦ K j.castSucc) fun j ↦ ?_) le_rfl
    exact hK j.castSucc

end ChainComp

end ContinuousMap.Uniform

end PaperLib
