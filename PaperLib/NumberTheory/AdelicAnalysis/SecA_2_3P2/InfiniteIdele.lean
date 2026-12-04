module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.NumberTheory.NumberField.Units.Log.Hyperplane
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Group.Units

/-!
# Archimedean Ideles, Norm-One Subgroup, and the Logarithmic Map

Let $K$ be a number field with infinite adele ring $K_\infty = \prod_{w \mid \infty} K_w$ and
archimedean idele group $K_\infty^\times = \prod_{w \mid \infty} K_w^\times$. This module sets up
the archimedean norm, the norm-one archimedean idele group $K_\infty^{\times,1}$, the continuous
splitting $K_\infty^\times \simeq_{\mathrm{top}} T_{v_0,\infty} \times K_\infty^{\times,1}$
associated to any fixed infinite place $v_0$, the logarithmic map
$\mathcal{L} : K_\infty^\times \to \mathbb{R}^{S_\infty}$ sending $x$ to
$(m_w \log \|x_w\|_w)_w$, and the hyperplane $H_{\log} = \{y \in \mathbb{R}^{S_\infty} :
\sum_w y_w = 0\}$.

We show that $\mathcal{L}$ is a continuous, open, proper, surjective homomorphism from
$K_\infty^\times$ onto $\mathbb{R}^{S_\infty}$ and restricts to a continuous, open, proper,
surjective homomorphism $K_\infty^{\times,1} \to H_{\log}$, and that the archimedean idele group
embeds as an open subset of $K_\infty$ whose complement is the union of the coordinate hyperplanes
$H_w = \{x \in K_\infty : x_w = 0\}$.

## Main definitions

* `NumberField.InfiniteIdele.norm`: the archimedean idele norm
  $K_\infty^\times \to \mathbb{R}_{>0}$.
* `NumberField.InfiniteIdele.normOne`: the norm-one subgroup $K_\infty^{\times,1}$.
* `NumberField.InfiniteIdele.posRay`: the canonical ray embedding
  $T_{v_0,\infty} \hookrightarrow K_\infty^\times$ at an infinite place $v_0$.
* `NumberField.InfiniteIdele.normOneProdEquiv`: the topological group splitting
  $K_\infty^\times \simeq_{\mathrm{top}} K_\infty^{\times,1} \times \mathbb{R}_{>0}$.
* `NumberField.InfiniteIdele.logHyperplane`: the trace-zero hyperplane $H_{\log}$.
* `NumberField.InfiniteIdele.logHom` and `NumberField.InfiniteIdele.normOneLogHom`: the logarithmic
  homomorphism $\mathcal{L}$ on $K_\infty^\times$ and its restriction to $K_\infty^{\times,1}$.
* `NumberField.InfiniteIdele.unitEmbedding`: the diagonal embedding
  $\mathcal{O}_K^\times \to K_\infty^{\times,1}$.
* `NumberField.InfiniteIdele.coordHyperplane`: the coordinate hyperplane $H_w \subset K_\infty$.

## Main results

* `NumberField.InfiniteIdele.isOpenEmbedding_coe`: $K_\infty^\times \hookrightarrow K_\infty$ is an
  open embedding with complement $\bigcup_w H_w$ (`compl_range_coe_eq_iUnion_coordHyperplane`).
* `NumberField.InfiniteIdele.isProperMap_logHom` and
  `NumberField.InfiniteIdele.isProperMap_normOneLogHom`: properness of the logarithmic maps.
* `NumberField.InfiniteIdele.isOpenMap_logHom` and
  `NumberField.InfiniteIdele.isOpenMap_normOneLogHom`: openness of the logarithmic maps.
* `NumberField.InfiniteIdele.normOneLogHom_surjective`: surjectivity of
  $\mathcal{L}|_{K_\infty^{\times,1}} : K_\infty^{\times,1} \to H_{\log}$.
* `NumberField.InfiniteIdele.normOneLogHom_unitEmbedding`: compatibility with
  `TauCeti.unitLogEmbedding`.
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace Topology
open scoped NNReal NumberField

namespace NumberField.InfiniteIdele

variable {K : Type*} [Field K]

/-! ### Open embedding of archimedean ideles and coordinate hyperplanes -/

/-- The coordinate hyperplane $H_w = \{x \in K_\infty : x_w = 0\}$ at an infinite place $w$. -/
def coordHyperplane (w : InfinitePlace K) : Set (InfiniteAdeleRing K) :=
  {x | x w = 0}

/-- Membership in `coordHyperplane w` is vanishing of the $w$-th coordinate. -/
@[simp, grind =]
theorem mem_coordHyperplane {w : InfinitePlace K} {x : InfiniteAdeleRing K} :
    x ∈ coordHyperplane w ↔ x w = 0 :=
  Iff.rfl

/-- Each coordinate hyperplane $H_w$ is closed in $K_\infty$. -/
theorem isClosed_coordHyperplane (w : InfinitePlace K) :
    IsClosed (coordHyperplane w) :=
  isClosed_singleton.preimage (continuous_apply w)

/-- An infinite adele is a unit if and only if it misses every coordinate hyperplane. -/
theorem isUnit_iff_forall_notMem_coordHyperplane (x : InfiniteAdeleRing K) :
    IsUnit x ↔ ∀ w : InfinitePlace K, x ∉ coordHyperplane w := by
  have hpi : IsUnit (x : ∀ w : InfinitePlace K, w.Completion) ↔
      ∀ w : InfinitePlace K, x w ≠ 0 := by
    rw [Pi.isUnit_iff]
    simp only [isUnit_iff_ne_zero]
  simpa only [mem_coordHyperplane] using hpi

/-- The complement of $K_\infty^\times$ in $K_\infty$ is the union of the coordinate hyperplanes
$H_w$. -/
theorem compl_range_coe_eq_iUnion_coordHyperplane :
    (Set.range (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K))ᶜ =
      ⋃ w : InfinitePlace K, coordHyperplane w := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_iUnion, mem_coordHyperplane]
  constructor
  · intro hx
    by_contra h
    push Not at h
    exact hx ((isUnit_iff_forall_notMem_coordHyperplane x).mpr h)
  · rintro ⟨w, hw⟩ ⟨u, hu⟩
    have hu' := (isUnit_iff_forall_notMem_coordHyperplane x).mp ⟨u, hu⟩
    exact hu' w hw

/-- Every archimedean idele avoids every coordinate hyperplane. -/
theorem coe_notMem_iUnion_coordHyperplane (x : (InfiniteAdeleRing K)ˣ) :
    (x : InfiniteAdeleRing K) ∉ ⋃ w : InfinitePlace K, coordHyperplane w := by
  rw [← compl_range_coe_eq_iUnion_coordHyperplane]
  exact Set.notMem_compl_iff.mpr ⟨x, rfl⟩

/-- Any subset of $K_\infty^\times$, viewed in $K_\infty$, is disjoint from
$\bigcup_{w \mid \infty} H_w$. -/
theorem disjoint_image_coe_iUnion_coordHyperplane (S : Set (InfiniteAdeleRing K)ˣ) :
    Disjoint ((Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) '' S)
      (⋃ w : InfinitePlace K, coordHyperplane w) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ hx
  exact coe_notMem_iUnion_coordHyperplane x hx

/-- The inclusion $K_\infty^\times \hookrightarrow K_\infty$ is an open embedding. -/
theorem isOpenEmbedding_coe [NumberField K] :
    IsOpenEmbedding (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) := by
  have hpi : IsOpenEmbedding (fun u : ∀ w : InfinitePlace K, w.Completionˣ ↦
      (fun w : InfinitePlace K ↦ (u w : w.Completion))) :=
    IsOpenEmbedding.piMap fun w ↦ Units.isOpenEmbedding_val
  have hcomp : (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) =
      (fun u : ∀ w : InfinitePlace K, w.Completionˣ ↦ fun w ↦ (u w : w.Completion)) ∘
        (ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace K ↦ w.Completion)) := by
    funext u
    rfl
  rw [hcomp]
  exact hpi.comp
    (ContinuousMulEquiv.piUnits
      (M := fun w : InfinitePlace K ↦ w.Completion)).toHomeomorph.isOpenEmbedding

/-- The image of $K_\infty^\times$ in $K_\infty$ is open. -/
theorem isOpen_range_coe [NumberField K] :
    IsOpen (Set.range (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K)) :=
  isOpenEmbedding_coe.isOpen_range

/-- For any subset $S \subseteq K_\infty^\times$, its interior inside $K_\infty$ coincides with the
image of its interior inside $K_\infty^\times$. -/
theorem interior_image_coe [NumberField K] (S : Set (InfiniteAdeleRing K)ˣ) :
    interior ((Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) '' S) =
      (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) '' interior S := by
  refine subset_antisymm ?_ ?_
  · intro y hy
    have hyS : y ∈ (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) '' S :=
      interior_subset hy
    obtain ⟨u, -, rfl⟩ := hyS
    refine ⟨u, ?_, rfl⟩
    have hpre_open : IsOpen ((Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) ⁻¹'
        interior ((Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) '' S)) :=
      isOpen_interior.preimage Units.continuous_val
    have hpre_sub : (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) ⁻¹'
        interior ((Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) '' S) ⊆ S := by
      intro x hx
      have hx' : (x : InfiniteAdeleRing K) ∈
          (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) '' S :=
        interior_subset hx
      obtain ⟨v, hv, hvu⟩ := hx'
      exact Units.val_injective hvu ▸ hv
    exact interior_maximal hpre_sub hpre_open hy
  · exact interior_maximal (Set.image_mono interior_subset)
      (isOpenEmbedding_coe.isOpenMap _ isOpen_interior)

/-! ### Coordinate projections and norm -/

/-- The coordinate of an archimedean idele at an infinite place $w$. -/
def coord (w : InfinitePlace K) : (InfiniteAdeleRing K)ˣ →* w.Completionˣ :=
  Units.map (Pi.evalMonoidHom (fun v : InfinitePlace K ↦ v.Completion) w)

@[simp]
theorem coe_coord (w : InfinitePlace K) (x : (InfiniteAdeleRing K)ˣ) :
    (coord w x : w.Completion) = (x : InfiniteAdeleRing K) w := by
  rw [coord]
  rfl

/-- The coordinate map at an infinite place is continuous. -/
@[continuity, fun_prop]
theorem continuous_coord (w : InfinitePlace K) :
    Continuous (coord w : (InfiniteAdeleRing K)ˣ → w.Completionˣ) :=
  (continuous_apply w).units_map _

/-- Two archimedean ideles with equal coordinates at every infinite place are equal. -/
@[ext]
theorem ext {x y : (InfiniteAdeleRing K)ˣ}
    (h : ∀ w : InfinitePlace K, coord w x = coord w y) : x = y :=
  Units.ext <| funext fun w ↦ by
    simpa only [coe_coord] using congrArg Units.val (h w)

/-- The archimedean idele embedded at a single infinite place $w$. -/
def ofCompletion (w : InfinitePlace K) : w.Completionˣ →* (InfiniteAdeleRing K)ˣ :=
  Units.map (InfiniteAdeleRing.ofCompletion w)

@[simp]
theorem coe_ofCompletion (w : InfinitePlace K) (u : w.Completionˣ) :
    (ofCompletion w u : InfiniteAdeleRing K) = InfiniteAdeleRing.ofCompletion w u := by
  rw [ofCompletion]
  rfl

@[simp]
theorem coord_ofCompletion_self (w : InfinitePlace K) (u : w.Completionˣ) :
    coord w (ofCompletion w u) = u := by
  classical
  apply Units.ext
  rw [coe_coord, coe_ofCompletion]
  exact (InfiniteAdeleRing.ofCompletion_apply w u w).trans (Pi.mulSingle_eq_same w _)

@[simp]
theorem coord_ofCompletion_of_ne (w' : InfinitePlace K) {w : InfinitePlace K} (h : w' ≠ w)
    (u : w.Completionˣ) :
    coord w' (ofCompletion w u) = 1 := by
  classical
  apply Units.ext
  rw [coe_coord, coe_ofCompletion]
  exact (InfiniteAdeleRing.ofCompletion_apply w u w').trans (Pi.mulSingle_eq_of_ne h _)

/-- The embedding of $K_w^\times$ into $K_\infty^\times$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofCompletion (w : InfinitePlace K) :
    Continuous (ofCompletion w : w.Completionˣ → (InfiniteAdeleRing K)ˣ) :=
  (InfiniteAdeleRing.continuous_ofCompletion K w).units_map _

/-- Compatibility between `InfiniteIdele.ofCompletion` and `IdeleGroup.ofCompletion`. -/
@[simp]
theorem ofInfiniteIdele_ofCompletion (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] (w : InfinitePlace K) (u : w.Completionˣ) :
    IdeleGroup.ofInfiniteIdele R K (ofCompletion w u) = IdeleGroup.ofCompletion R K w u := by
  apply Units.ext
  rw [IdeleGroup.coe_ofInfiniteIdele, coe_ofCompletion]
  rfl

variable (K) in
/-- The canonical positive real ray $T_{v_0,\infty} \hookrightarrow K_\infty^\times$ at an infinite
place $v_0$, given by $t \mapsto (t^{1/m_{v_0}})_{v_0}$ and $1$ at all other places. -/
def posRay (v₀ : InfinitePlace K) : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing K)ˣ where
  toMonoidHom := (ofCompletion v₀).comp (completionNormSection v₀).toMonoidHom
  continuous_toFun := (continuous_ofCompletion v₀).comp (completionNormSection v₀).continuous

/-- Formula for `posRay`. -/
theorem posRay_apply (v₀ : InfinitePlace K) (t : ℝ≥0ˣ) :
    posRay K v₀ t = ofCompletion v₀ (completionNormSection v₀ t) := by
  rw [posRay]
  rfl

/-- The image of `posRay K v₀` in $K_\infty^\times$, i.e. the subgroup $T_{v_0,\infty}$. -/
def posRaySubgroup (v₀ : InfinitePlace K) : Subgroup (InfiniteAdeleRing K)ˣ :=
  (posRay K v₀).toMonoidHom.range

variable (K) in
/-- The logarithmic homomorphism $\mathcal{L} : K_\infty^\times \to \mathbb{R}^{S_\infty}$,
sending $x$ to $(m_w \log \|x_w\|_w)_{w \mid \infty}$. -/
def logHom : Additive (InfiniteAdeleRing K)ˣ →+ (InfinitePlace K → ℝ) where
  toFun x w := Real.log (completionNormalizedAbsValue w (coord w x.toMul))
  map_zero' := by ext w; simp
  map_add' x y := by
    ext w
    simp only [toMul_add, map_mul, Units.val_mul, Pi.add_apply]
    exact Real.log_mul
      ((map_ne_zero _).mpr (coord w x.toMul).ne_zero)
      ((map_ne_zero _).mpr (coord w y.toMul).ne_zero)

/-- Formula for `logHom`. -/
@[simp]
theorem logHom_apply (x : (InfiniteAdeleRing K)ˣ) (w : InfinitePlace K) :
    logHom K (Additive.ofMul x) w = Real.log (completionNormalizedAbsValue w (coord w x)) := by
  rw [logHom]
  rfl

/-- Coordinate formula in terms of `w.mult` and `‖x w‖`. -/
theorem logHom_apply_eq_mult_mul_log (x : (InfiniteAdeleRing K)ˣ) (w : InfinitePlace K) :
    logHom K (Additive.ofMul x) w = (w.mult : ℝ) * Real.log ‖(x : InfiniteAdeleRing K) w‖ := by
  rw [logHom_apply, completionNormalizedAbsValue_apply, coe_coord, Real.log_pow]

/-- The logarithmic map $\mathcal{L} : K_\infty^\times \to \mathbb{R}^{S_\infty}$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_logHom : Continuous (logHom K) := by
  refine continuous_pi fun w ↦ Continuous.log ?_ ?_
  · exact (continuous_completionNormalizedAbsValue w).comp
      (Units.continuous_val.comp ((continuous_coord w).comp continuous_toMul))
  · intro x
    exact (map_ne_zero _).mpr (coord w x.toMul).ne_zero

/-- The positive real exponential as a continuous homomorphism `ℝ → ℝ≥0ˣ`. -/
private def expPosUnit (t : ℝ) : ℝ≥0ˣ :=
  Units.mk0 (⟨Real.exp t, (Real.exp_pos t).le⟩ : ℝ≥0)
    (NNReal.coe_ne_zero.mp (Real.exp_ne_zero t))

@[simp]
private lemma coe_expPosUnit (t : ℝ) : ((expPosUnit t : ℝ≥0) : ℝ) = Real.exp t := rfl

private lemma expPosUnit_zero : expPosUnit 0 = 1 := by
  apply Units.ext
  apply NNReal.eq
  change Real.exp 0 = 1
  exact Real.exp_zero

private lemma expPosUnit_add (s t : ℝ) : expPosUnit (s + t) = expPosUnit s * expPosUnit t := by
  apply Units.ext
  apply NNReal.eq
  change Real.exp (s + t) = Real.exp s * Real.exp t
  exact Real.exp_add s t

private lemma continuous_expPosUnit : Continuous expPosUnit := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Real.continuous_exp.subtype_mk (fun t ↦ (Real.exp_pos t).le)
  · have hinv : (fun t : ℝ ↦ ((expPosUnit t)⁻¹ : ℝ≥0)) =
        fun t : ℝ ↦ (⟨Real.exp (-t), (Real.exp_pos (-t)).le⟩ : ℝ≥0) := by
      funext t
      apply NNReal.eq
      change ((↑(expPosUnit t)⁻¹ : ℝ≥0) : ℝ) = Real.exp (-t)
      rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_expPosUnit, Real.exp_neg]
    rw [show (fun x : ℝ ↦ (↑(expPosUnit x)⁻¹ : ℝ≥0)) =
        fun t : ℝ ↦ (⟨Real.exp (-t), (Real.exp_pos (-t)).le⟩ : ℝ≥0) from hinv]
    exact (Real.continuous_exp.comp continuous_neg).subtype_mk (fun t ↦ (Real.exp_pos (-t)).le)

/-- Continuous section $\exp_{\log} : \mathbb{R}^{S_\infty} \to K_\infty^\times$ of `logHom`,
sending $y$ to $(\exp(y_w / m_w))_w$. -/
def logSection : (InfinitePlace K → ℝ) →+ Additive (InfiniteAdeleRing K)ˣ where
  toFun y := Additive.ofMul <|
    (ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace K ↦ w.Completion)).symm
      fun w ↦ completionNormSection w (expPosUnit (y w))
  map_zero' := by
    apply Additive.toMul.injective
    apply ext
    intro w
    have hcoord : coord w ((ContinuousMulEquiv.piUnits
        (M := fun w : InfinitePlace K ↦ w.Completion)).symm
        (fun w ↦ completionNormSection w (expPosUnit (0 : ℝ)))) =
        completionNormSection w (expPosUnit (0 : ℝ)) := by
      apply Units.ext
      rw [coe_coord]
      rfl
    simpa [expPosUnit_zero] using hcoord
  map_add' y z := by
    apply Additive.toMul.injective
    apply ext
    intro w
    have hcoord (f : ∀ v : InfinitePlace K, v.Completionˣ) :
        coord w ((ContinuousMulEquiv.piUnits
          (M := fun v : InfinitePlace K ↦ v.Completion)).symm f) = f w := by
      apply Units.ext
      rw [coe_coord]
      rfl
    simp only [toMul_add, toMul_ofMul, map_mul, hcoord, Pi.add_apply, expPosUnit_add]

/-- `logSection` is continuous. -/
@[continuity, fun_prop]
theorem continuous_logSection : Continuous (logSection (K := K)) :=
  continuous_ofMul.comp <|
    (ContinuousMulEquiv.piUnits
      (M := fun w : InfinitePlace K ↦ w.Completion)).symm.continuous.comp <|
    continuous_pi fun w ↦
      (completionNormSection w).continuous.comp (continuous_expPosUnit.comp (continuous_apply w))

/-- `logSection` is a right inverse to `logHom`. -/
@[simp]
theorem logHom_logSection (y : InfinitePlace K → ℝ) :
    logHom K (logSection y) = y := by
  ext w
  have hcoord : coord w (logSection y).toMul = completionNormSection w (expPosUnit (y w)) := by
    apply Units.ext
    rw [coe_coord]
    rfl
  rw [← ofMul_toMul (logSection y), logHom_apply, hcoord,
    completionNormalizedAbsValue_completionNormSection, coe_expPosUnit, Real.log_exp]

/-- `logHom` is surjective. -/
theorem logHom_surjective : Function.Surjective (logHom K) :=
  Function.RightInverse.surjective (logHom_logSection (K := K))

/-- `logHom` is an open map (being a continuous homomorphism with a continuous section). -/
theorem isOpenMap_logHom : IsOpenMap (logHom K) := by
  have hq : IsQuotientMap (logHom K) :=
    IsQuotientMap.of_inverse continuous_logSection continuous_logHom logHom_logSection
  exact (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap

/-- The closed ball of radius $B$ in an archimedean completion $K_w$ is compact. -/
private lemma isCompact_closedBall_completion (w : InfinitePlace K) (B : ℝ) :
    IsCompact (Metric.closedBall (0 : w.Completion) B) := by
  by_cases hw : w.IsReal
  · let e := Completion.isometryEquivRealOfIsReal hw
    have hpre : Metric.closedBall (0 : w.Completion) B = e ⁻¹' Metric.closedBall (0 : ℝ) B := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      have hnorm :=
        e.isometry.norm_map_of_map_zero (map_zero (Completion.ringEquivRealOfIsReal hw)) x
      change ‖x‖ ≤ B ↔ ‖e x‖ ≤ B
      rw [hnorm]
    rw [hpre]
    exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : ℝ) B)
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let e := Completion.isometryEquivComplexOfIsComplex hc
    have hpre : Metric.closedBall (0 : w.Completion) B = e ⁻¹' Metric.closedBall (0 : ℂ) B := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      have hnorm :=
        e.isometry.norm_map_of_map_zero (map_zero (Completion.ringEquivComplexOfIsComplex hc)) x
      change ‖x‖ ≤ B ↔ ‖e x‖ ≤ B
      rw [hnorm]
    rw [hpre]
    exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : ℂ) B)

/-- The single-place logarithmic map $K_w^\times \to \mathbb{R}$, $u \mapsto \log |u|_w$, is
proper. -/
private lemma isProperMap_localLog (w : InfinitePlace K) :
    IsProperMap (fun u : w.Completionˣ ↦ Real.log (completionNormalizedAbsValue w u)) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨Continuous.log ((continuous_completionNormalizedAbsValue w).comp Units.continuous_val)
    (fun u ↦ (map_ne_zero _).mpr u.ne_zero), fun S hS ↦ ?_⟩
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := Real.exp (R / w.mult)
  let Kset : Set w.Completion := Metric.closedBall 0 B
  have hKset : IsCompact Kset := isCompact_closedBall_completion w B
  have hsub : (fun u : w.Completionˣ ↦ Real.log (completionNormalizedAbsValue w u)) ⁻¹' S ⊆
      {u : w.Completionˣ |
        (u : w.Completion) ∈ Kset ∧ ((u⁻¹ : w.Completionˣ) : w.Completion) ∈ Kset} := by
    intro u hu
    have hdist : |Real.log (completionNormalizedAbsValue w u)| ≤ R := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR hu)
    have hmult_pos : (0 : ℝ) < w.mult := Nat.cast_pos.mpr (Nat.pos_of_ne_zero w.mult_ne_zero)
    have hlog_eq : Real.log (completionNormalizedAbsValue w u) =
        (w.mult : ℝ) * Real.log ‖(u : w.Completion)‖ := by
      rw [completionNormalizedAbsValue_apply, Real.log_pow]
    rw [hlog_eq, abs_mul, abs_of_pos hmult_pos] at hdist
    have habs_log : |Real.log ‖(u : w.Completion)‖| ≤ R / w.mult :=
      (le_div_iff₀' hmult_pos).mpr hdist
    have hpos : 0 < ‖(u : w.Completion)‖ := norm_pos_iff.mpr u.ne_zero
    have hle1 : ‖(u : w.Completion)‖ ≤ B := by
      rw [← Real.log_le_iff_le_exp hpos]
      exact (le_abs_self _).trans habs_log
    have hle2 : ‖((u⁻¹ : w.Completionˣ) : w.Completion)‖ ≤ B := by
      rw [Units.val_inv_eq_inv_val, norm_inv]
      have hpos' : 0 < ‖(u : w.Completion)‖⁻¹ := inv_pos.mpr hpos
      rw [← Real.log_le_iff_le_exp hpos', Real.log_inv]
      exact (neg_le_abs _).trans habs_log
    exact ⟨mem_closedBall_zero_iff.mpr hle1, mem_closedBall_zero_iff.mpr hle2⟩
  have hcomp_box : IsCompact
      {u : w.Completionˣ |
        (u : w.Completion) ∈ Kset ∧ ((u⁻¹ : w.Completionˣ) : w.Completion) ∈ Kset} :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hKset.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hKset))
  have hclosed :
      IsClosed ((fun u : w.Completionˣ ↦ Real.log (completionNormalizedAbsValue w u)) ⁻¹' S) :=
    hS.isClosed.preimage <|
      Continuous.log ((continuous_completionNormalizedAbsValue w).comp Units.continuous_val)
        (fun u ↦ (map_ne_zero _).mpr u.ne_zero)
  exact hcomp_box.of_isClosed_subset hclosed hsub

/-- Homeomorphism `Additive α ≃ₜ α`. -/
private def toMulHomeomorph (α : Type*) [TopologicalSpace α] : Additive α ≃ₜ α where
  toEquiv := Additive.toMul
  continuous_toFun := continuous_toMul
  continuous_invFun := continuous_ofMul

/-- **Properness of the logarithmic map**
$\mathcal{L} : K_\infty^\times \to \mathbb{R}^{S_\infty}$. -/
theorem isProperMap_logHom : IsProperMap (logHom K) := by
  have hpi : IsProperMap (fun (u : ∀ w : InfinitePlace K, w.Completionˣ) (w : InfinitePlace K) ↦
      Real.log (completionNormalizedAbsValue w (u w))) :=
    IsProperMap.pi_map fun w ↦ isProperMap_localLog w
  have hcomp : (logHom K : Additive (InfiniteAdeleRing K)ˣ → (InfinitePlace K → ℝ)) =
      (fun (u : ∀ w : InfinitePlace K, w.Completionˣ) (w : InfinitePlace K) ↦
        Real.log (completionNormalizedAbsValue w (u w))) ∘
      (ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace K ↦ w.Completion)) ∘
      (toMulHomeomorph (InfiniteAdeleRing K)ˣ) := by
    funext x w
    rw [← ofMul_toMul x, logHom_apply]
    rfl
  rw [hcomp]
  exact (hpi.comp (ContinuousMulEquiv.piUnits
    (M := fun w : InfinitePlace K ↦ w.Completion)).toHomeomorph.isProperMap).comp
    (toMulHomeomorph (InfiniteAdeleRing K)ˣ).isProperMap

section NumberField

variable [NumberField K]

/-- The real-valued archimedean idele norm $\prod_{w \mid \infty} |x_w|_w$. -/
private def normAux (x : (InfiniteAdeleRing K)ˣ) : ℝ :=
  ∏ w : InfinitePlace K, completionNormalizedAbsValue w (coord w x)

private lemma normAux_pos (x : (InfiniteAdeleRing K)ˣ) : 0 < normAux x :=
  Finset.prod_pos fun w _ ↦ by
    rw [completionNormalizedAbsValue_apply]
    exact pow_pos (norm_pos_iff.mpr (coord w x).ne_zero) _

private lemma normAux_mul (x y : (InfiniteAdeleRing K)ˣ) :
    normAux (x * y) = normAux x * normAux y := by
  simp only [normAux, map_mul, Units.val_mul, Finset.prod_mul_distrib]

private lemma normAux_inv (x : (InfiniteAdeleRing K)ˣ) :
    normAux x⁻¹ = (normAux x)⁻¹ := by
  have hmul : normAux x * normAux x⁻¹ = 1 := by
    rw [← normAux_mul, mul_inv_cancel]
    simp [normAux]
  exact eq_inv_of_mul_eq_one_right hmul

variable (K) in
/-- **The archimedean idele norm** $K_\infty^\times \to \mathbb{R}_{>0}$, sending $x$ to
$\prod_{w \mid \infty} \|x_w\|^{m_w}$. -/
def norm : (InfiniteAdeleRing K)ˣ →ₜ* ℝ≥0ˣ where
  toMonoidHom := MonoidHom.toHomUnits
    { toFun x := (normAux x).toNNReal
      map_one' := by simp [normAux]
      map_mul' x y := by rw [normAux_mul, Real.toNNReal_mul (normAux_pos x).le] }
  continuous_toFun := by
    have hcont : Continuous (normAux (K := K)) :=
      continuous_finsetProd _ fun w _ ↦
        (continuous_completionNormalizedAbsValue w).comp
          (Units.continuous_val.comp (continuous_coord w))
    have hnn : Continuous fun x : (InfiniteAdeleRing K)ˣ ↦ (normAux x).toNNReal :=
      continuous_real_toNNReal.comp hcont
    refine Units.continuous_iff.mpr ⟨hnn, (hnn.comp continuous_inv).congr fun x ↦ ?_⟩
    change (normAux x⁻¹).toNNReal = ((MonoidHom.toHomUnits _ x)⁻¹ : ℝ≥0ˣ).val
    rw [Units.val_inv_eq_inv_val]
    change (normAux x⁻¹).toNNReal = ((normAux x).toNNReal)⁻¹
    apply NNReal.eq
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (normAux_pos _).le,
      Real.coe_toNNReal _ (normAux_pos _).le, normAux_inv]

/-- Evaluation of the archimedean idele norm as a product over infinite places. -/
theorem coe_norm (x : (InfiniteAdeleRing K)ˣ) :
    ((norm K x : ℝ≥0) : ℝ) =
      ∏ w : InfinitePlace K, completionNormalizedAbsValue w (coord w x) :=
  Real.coe_toNNReal _ (normAux_pos x).le

/-- Evaluation of the archimedean idele norm agrees with the norm on `InfiniteAdeleRing K`. -/
@[simp]
theorem coe_norm_eq_norm (x : (InfiniteAdeleRing K)ˣ) :
    ((norm K x : ℝ≥0) : ℝ) = ‖(x : InfiniteAdeleRing K)‖ := by
  rw [coe_norm, InfiniteAdeleRing.norm_def]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [completionNormalizedAbsValue_apply, coe_coord]

/-- Agreement with `TauCeti.GlobalNumberFields.ideleNorm` via `ofInfiniteIdele`. -/
@[simp]
theorem ideleNorm_ofInfiniteIdele (x : (InfiniteAdeleRing K)ˣ) :
    TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = norm K x := by
  apply Units.ext
  apply NNReal.eq
  rw [TauCeti.GlobalNumberFields.coe_ideleNorm, coe_norm]
  have hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      ‖(v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) : v.adicCompletion K)‖ = 1 := by
    intro v
    rw [IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofInfiniteIdele]
    exact norm_one
  rw [finprod_congr hfin, finprod_one, mul_one]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele, coe_coord]

variable (K) in
/-- **The norm-one archimedean idele group** $K_\infty^{\times,1} = \ker(\|\cdot\|)$. -/
def normOne : Subgroup (InfiniteAdeleRing K)ˣ :=
  (norm K).toMonoidHom.ker

/-- Membership in `normOne K` means archimedean idele norm equal to `1`. -/
@[simp, grind =]
theorem mem_normOne_iff {x : (InfiniteAdeleRing K)ˣ} :
    x ∈ normOne K ↔ norm K x = 1 :=
  Iff.rfl

/-- Membership in `normOne K` in terms of the real product formula. -/
theorem mem_normOne_iff_prod_eq_one {x : (InfiniteAdeleRing K)ˣ} :
    x ∈ normOne K ↔ ∏ w : InfinitePlace K, ‖(x : InfiniteAdeleRing K) w‖ ^ w.mult = 1 := by
  rw [mem_normOne_iff, ← Units.val_inj, ← NNReal.coe_inj, Units.val_one, NNReal.coe_one,
    coe_norm_eq_norm, InfiniteAdeleRing.norm_def]

/-- `normOne K` is closed in $K_\infty^\times$. -/
theorem isClosed_normOne : IsClosed (normOne K : Set (InfiniteAdeleRing K)ˣ) :=
  isClosed_singleton.preimage (norm K).continuous

/-! ### Splitting $K_\infty^\times \simeq K_\infty^{\times,1} \times \mathbb{R}_{>0}$ -/

/-- The positive real ray is a right inverse to the archimedean idele norm. -/
@[simp]
theorem norm_posRay (v₀ : InfinitePlace K) (t : ℝ≥0ˣ) :
    norm K (posRay K v₀ t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_norm, posRay_apply]
  rw [Finset.prod_eq_single v₀
    (fun w _ hw ↦ by rw [coord_ofCompletion_of_ne w hw, Units.val_one, map_one])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [coord_ofCompletion_self, completionNormalizedAbsValue_completionNormSection]

/-- `posRay K v₀` is a closed embedding of $\mathbb{R}_{>0}$ into $K_\infty^\times$. -/
theorem isClosedEmbedding_posRay (v₀ : InfinitePlace K) :
    IsClosedEmbedding (posRay K v₀) :=
  Function.LeftInverse.isClosedEmbedding (norm_posRay v₀) (norm K).continuous
    (posRay K v₀).continuous

/-- The splitting $K_\infty^\times \simeq_{\mathrm{top}} K_\infty^{\times,1} \times \mathbb{R}_{>0}$
determined by an infinite place $v_0$. -/
def normOneProdEquiv (v₀ : InfinitePlace K) :
    (InfiniteAdeleRing K)ˣ ≃ₜ* normOne K × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse (norm K) (posRay K v₀) (norm_posRay v₀)
    (fun _ ↦ mem_normOne_iff)

@[simp]
theorem coe_normOneProdEquiv_fst (v₀ : InfinitePlace K) (x : (InfiniteAdeleRing K)ˣ) :
    ((normOneProdEquiv v₀ x).1 : (InfiniteAdeleRing K)ˣ) = x * (posRay K v₀ (norm K x))⁻¹ := by
  rw [normOneProdEquiv, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]

@[simp]
theorem normOneProdEquiv_snd (v₀ : InfinitePlace K) (x : (InfiniteAdeleRing K)ˣ) :
    (normOneProdEquiv v₀ x).2 = norm K x := by
  rw [normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]

@[simp]
theorem normOneProdEquiv_symm_apply (v₀ : InfinitePlace K) (p : normOne K × ℝ≥0ˣ) :
    (normOneProdEquiv v₀).symm p = (p.1 : (InfiniteAdeleRing K)ˣ) * posRay K v₀ p.2 := by
  rw [normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

/-- Multiplication of a subset of $T_{v_0,\infty}$ with a subset of $K_\infty^{\times,1}$ is the
image of their product under the homeomorphism `(normOneProdEquiv v₀).symm`. -/
theorem posRay_mul_coe_eq_image (v₀ : InfinitePlace K) (A : Set ℝ≥0ˣ) (B : Set (normOne K)) :
    {z : (InfiniteAdeleRing K)ˣ |
        ∃ t ∈ A, ∃ y ∈ B, posRay K v₀ t * (y : (InfiniteAdeleRing K)ˣ) = z} =
      (normOneProdEquiv v₀).symm '' (B ×ˢ A) := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists,
    normOneProdEquiv_symm_apply]
  constructor
  · rintro ⟨t, ht, y, hy, rfl⟩
    exact ⟨y, t, ⟨hy, ht⟩, mul_comm _ _⟩
  · rintro ⟨y, t, ⟨hy, ht⟩, rfl⟩
    exact ⟨t, ht, y, hy, mul_comm _ _⟩

/-! ### The hyperplane $H_{\log}$ and restriction of $\mathcal{L}$ to $K_\infty^{\times,1}$ -/

variable (K) in
/-- The trace-zero hyperplane $H_{\log} = \{y \in \mathbb{R}^{S_\infty} : \sum_w y_w = 0\}$. -/
abbrev logHyperplane : Submodule ℝ (InfinitePlace K → ℝ) :=
  TauCeti.singleParityCheckCode ℝ (InfinitePlace K)

/-- The sum of the coordinates of `logHom K x` equals $\log \|x\|$. -/
theorem sum_logHom (x : (InfiniteAdeleRing K)ˣ) :
    ∑ w : InfinitePlace K, logHom K (Additive.ofMul x) w = Real.log ((norm K x : ℝ≥0) : ℝ) := by
  rw [coe_norm, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [logHom_apply]
  · intro w _
    exact (map_ne_zero _).mpr (coord w x).ne_zero

/-- An archimedean idele lies in `normOne K` iff its logarithm lies in `logHyperplane K`. -/
theorem mem_normOne_iff_logHom_mem_logHyperplane (x : (InfiniteAdeleRing K)ˣ) :
    x ∈ normOne K ↔ logHom K (Additive.ofMul x) ∈ logHyperplane K := by
  rw [mem_normOne_iff, TauCeti.mem_singleParityCheckCode, sum_logHom]
  have hpos : (0 : ℝ) < ((norm K x : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (norm K x).ne_zero.bot_lt
  rw [Real.log_eq_zero]
  constructor
  · intro h
    right; left
    simp [h]
  · rintro (h0 | h1 | hm1)
    · exact absurd h0 hpos.ne'
    · exact Units.ext (NNReal.eq h1)
    · linarith

variable (K) in
/-- The restriction of the logarithmic homomorphism to the norm-one archimedean ideles,
$\mathcal{L} : K_\infty^{\times,1} \to H_{\log}$. -/
def normOneLogHom : Additive (normOne K) →+ logHyperplane K where
  toFun x := ⟨logHom K (Additive.ofMul (x.toMul : (InfiniteAdeleRing K)ˣ)),
    (mem_normOne_iff_logHom_mem_logHyperplane x.toMul.1).mp x.toMul.2⟩
  map_zero' := by ext w; simp
  map_add' x y := by
    ext w
    change logHom K (Additive.ofMul ((x.toMul : (InfiniteAdeleRing K)ˣ) * y.toMul)) w =
      logHom K (Additive.ofMul x.toMul) w + logHom K (Additive.ofMul y.toMul) w
    rw [ofMul_mul, map_add, Pi.add_apply]

@[simp]
theorem coe_normOneLogHom (x : normOne K) :
    (normOneLogHom K (Additive.ofMul x) : InfinitePlace K → ℝ) =
      logHom K (Additive.ofMul (x : (InfiniteAdeleRing K)ˣ)) := by
  rw [normOneLogHom]
  rfl

/-- `normOneLogHom` is continuous. -/
@[continuity, fun_prop]
theorem continuous_normOneLogHom : Continuous (normOneLogHom K) :=
  (continuous_logHom.comp
    (continuous_ofMul.comp (continuous_subtype_val.comp continuous_toMul))).subtype_mk _

/-- Continuous section of `normOneLogHom`: restricting `logSection` to $H_{\log}$ lands in
$K_\infty^{\times,1}$. -/
def normOneLogSection : logHyperplane K →+ Additive (normOne K) where
  toFun y := Additive.ofMul ⟨(logSection y.1).toMul,
    (mem_normOne_iff_logHom_mem_logHyperplane _).mpr (by
      rw [ofMul_toMul, logHom_logSection]
      exact y.2)⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul (map_zero (logSection (K := K)))
  map_add' y z := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul (map_add (logSection (K := K)) y.1 z.1)

@[continuity, fun_prop]
theorem continuous_normOneLogSection : Continuous (normOneLogSection (K := K)) :=
  continuous_ofMul.comp <|
    (continuous_toMul.comp (continuous_logSection.comp continuous_subtype_val)).subtype_mk _

@[simp]
theorem normOneLogHom_normOneLogSection (y : logHyperplane K) :
    normOneLogHom K (normOneLogSection y) = y := by
  apply Subtype.ext
  exact logHom_logSection y.1

/-- `normOneLogHom` is surjective onto $H_{\log}$. -/
theorem normOneLogHom_surjective : Function.Surjective (normOneLogHom K) :=
  Function.RightInverse.surjective (normOneLogHom_normOneLogSection (K := K))

/-- `normOneLogHom` is an open map onto $H_{\log}$. -/
theorem isOpenMap_normOneLogHom : IsOpenMap (normOneLogHom K) := by
  have hq : IsQuotientMap (normOneLogHom K) :=
    IsQuotientMap.of_inverse continuous_normOneLogSection continuous_normOneLogHom
      normOneLogHom_normOneLogSection
  exact (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap

/-- **Properness of $\mathcal{L} : K_\infty^{\times,1} \to H_{\log}$**. -/
theorem isProperMap_normOneLogHom : IsProperMap (normOneLogHom K) := by
  have hclosed_dom : IsClosedEmbedding (fun x : Additive (normOne K) ↦
      Additive.ofMul (x.toMul : (InfiniteAdeleRing K)ˣ)) :=
    (toMulHomeomorph (InfiniteAdeleRing K)ˣ).symm.isClosedEmbedding.comp
      ((isClosed_normOne (K := K)).isClosedEmbedding_subtypeVal.comp
        (toMulHomeomorph (normOne K)).isClosedEmbedding)
  have hcomp : ((Subtype.val : logHyperplane K → (InfinitePlace K → ℝ)) ∘ normOneLogHom K) =
      logHom K ∘ (fun x : Additive (normOne K) ↦
        Additive.ofMul (x.toMul : (InfiniteAdeleRing K)ˣ)) := by
    funext x
    rw [← ofMul_toMul x]
    exact coe_normOneLogHom x.toMul
  have hproper_comp : IsProperMap ((Subtype.val : logHyperplane K → (InfinitePlace K → ℝ)) ∘
      normOneLogHom K) := by
    rw [hcomp]
    exact isProperMap_logHom.comp hclosed_dom.isProperMap
  exact isProperMap_of_comp_of_inj continuous_normOneLogHom continuous_subtype_val
    hproper_comp Subtype.val_injective

/-- The preimage under `normOneLogHom` of a compact set in $H_{\log}$ is compact in
$K_\infty^{\times,1}$. -/
theorem isCompact_preimage_normOneLogHom {S : Set (logHyperplane K)} (hS : IsCompact S) :
    IsCompact ((normOneLogHom K) ⁻¹' S) :=
  isProperMap_normOneLogHom.isCompact_preimage hS

/-! ### Global units in $K_\infty^{\times,1}$ and `TauCeti.unitLogEmbedding` -/

variable (K) in
/-- Diagonal embedding of global units $\mathcal{O}_K^\times$ into $K_\infty^{\times,1}$. -/
def unitEmbedding : (𝓞 K)ˣ →* normOne K where
  toFun u := ⟨Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom u), by
    rw [mem_normOne_iff_prod_eq_one]
    have hnorm := InfiniteAdeleRing.coe_norm_eq_abs_norm (u : K)
    rw [InfiniteAdeleRing.norm_def] at hnorm
    have hunit : |Algebra.norm ℚ (u : K)| = 1 := NumberField.Units.norm K u
    simpa [hunit] using hnorm⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' u v := Subtype.ext (Units.ext (by simp))

@[simp]
theorem coe_unitEmbedding_apply (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    ((unitEmbedding K u : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) w =
      algebraMap K w.Completion (u : K) := by
  change algebraMap K (InfiniteAdeleRing K) (u : K) w = _
  rw [InfiniteAdeleRing.algebraMap_apply, Completion.algebraMap_apply_eq_coe]

/-- `unitEmbedding K` is injective. -/
theorem unitEmbedding_injective : Function.Injective (unitEmbedding K) := by
  intro u v huv
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw := congrArg
    (fun x : normOne K ↦ ((x : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) w) huv
  simp only [coe_unitEmbedding_apply] at hw
  exact NumberField.Units.coe_injective K ((algebraMap K w.Completion).injective hw)

/-- On global units, `normOneLogHom` coincides with `TauCeti.unitLogEmbedding`. -/
@[simp]
theorem normOneLogHom_unitEmbedding (u : (𝓞 K)ˣ) :
    normOneLogHom K (Additive.ofMul (unitEmbedding K u)) =
      TauCeti.unitLogEmbedding K (Additive.ofMul u) := by
  ext w
  rw [coe_normOneLogHom, logHom_apply_eq_mult_mul_log, coe_unitEmbedding_apply,
    Completion.norm_algebraMap, TauCeti.unitLogEmbedding_apply, toMul_ofMul]

/-- A global unit lies in the kernel of `normOneLogHom ∘ unitEmbedding` iff it is a root of
unity. -/
theorem normOneLogHom_unitEmbedding_eq_zero_iff (u : (𝓞 K)ˣ) :
    normOneLogHom K (Additive.ofMul (unitEmbedding K u)) = 0 ↔
      u ∈ NumberField.Units.torsion K := by
  rw [normOneLogHom_unitEmbedding, TauCeti.unitLogEmbedding_eq_zero_iff, toMul_ofMul]

end NumberField

end NumberField.InfiniteIdele
