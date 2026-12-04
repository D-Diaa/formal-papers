module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Metric and Euclidean Similarities: Rigidity, Topological Invariance, and Volume Scaling

This module develops general positive-ratio metric similarities `Dynamics.IsSimilarity` (without
requiring contractivity $r < 1$) and their Euclidean / Hilbert-space rigidity, topological image
identities, and Lebesgue volume scaling formulas:
1. **Metric similarities (`Dynamics.IsSimilarity`)**: exact distance scaling
   $\mathrm{dist}(S(x), S(y)) = r\,\mathrm{dist}(x, y)$ with $r > 0$, composition and identity
   closure, characterization of `Dynamics.IsContractingSimilarity`, Lipschitz / anti-Lipschitz
   bounds, injectivity, exact extended and real diameter scaling, and Hausdorff dimension
   invariance (`Dynamics.IsSimilarity.dimH_image`).
2. **Inner-product polarization rigidity and finite-dimensional homeomorphism structure**: every
   similarity $S : E \to F$ between real inner product spaces decomposes uniquely as
   $S(x) = r\,U(x) + S(0)$ for a linear isometry $U : E \to_{\ell_i} F$
   (`Dynamics.IsSimilarity.exists_linearIsometry`); on a finite-dimensional real inner product
   space $E$, $U$ upgrades to a linear isometric equivalence $E \simeq_{\ell_i} E$
   (`Dynamics.IsSimilarity.exists_linearIsometryEquiv`), making $S$ a global homeomorphism
   (`Dynamics.IsSimilarity.toHomeomorph`) that commutes with `interior` and `closure` and scales
   Lebesgue `volume` on every subset $A \subseteq E$ by $r^{\dim_{\mathbb{R}} E}$
   (`Dynamics.IsSimilarity.volume_image`, `Dynamics.IsSimilarity.volume_image_euclideanSpace`).
3. **Concrete planar witnesses**: an expanding 90-degree rotation-dilation similarity
   `Dynamics.planarRotDil` on `EuclideanSpace ℝ (Fin 2)` ($r = 2$, hence a similarity that is not a
   contracting similarity) and a volume-preserving horizontal shear `Dynamics.planarShear` that is
   not a similarity for any ratio $r$.

## Main declarations

- `Dynamics.IsSimilarity`, `Dynamics.isSimilarity_def`, `Dynamics.isSimilarity_iff`,
  `Dynamics.isSimilarity_id`, `Dynamics.IsSimilarity.comp`,
  `Dynamics.IsContractingSimilarity.isSimilarity`,
  `Dynamics.isContractingSimilarity_iff_isSimilarity_and_lt_one`: positive-ratio metric
  similarities and bridge to contracting similarities.
- `Dynamics.IsSimilarity.lipschitzWith`, `Dynamics.IsSimilarity.antilipschitzWith`,
  `Dynamics.IsSimilarity.injective`, `Dynamics.IsSimilarity.ediam_image`,
  `Dynamics.IsSimilarity.diam_image`, `Dynamics.IsSimilarity.dimH_image`: metric and Hausdorff
  dimension invariance under similarities.
- `Dynamics.IsSimilarity.exists_linearIsometry`,
  `Dynamics.IsSimilarity.exists_linearIsometryEquiv`, `Dynamics.IsSimilarity.toHomeomorph`,
  `Dynamics.IsSimilarity.isOpenMap`, `Dynamics.IsSimilarity.image_interior`,
  `Dynamics.IsSimilarity.image_closure`, `Dynamics.IsSimilarity.volume_image`,
  `Dynamics.IsSimilarity.volume_image_euclideanSpace`: Mazur–Ulam / polarization rigidity,
  homeomorphism upgrade, interior/closure commutation, and exact Lebesgue volume scaling.
- `Dynamics.planarRotDil`, `Dynamics.isSimilarity_planarRotDil`,
  `Dynamics.not_isContractingSimilarity_planarRotDil`, `Dynamics.planarShear`,
  `Dynamics.not_isSimilarity_planarShear`: two-dimensional Euclidean positive and negative
  witnesses.

## Source correspondence

- `sec:ifs-euclidean-similarity`: module overview
- `def:ifs-metric-similarity`: `Dynamics.IsSimilarity`, `Dynamics.isSimilarity_def`,
  `Dynamics.isSimilarity_iff`, `Dynamics.IsSimilarity.pos`, `Dynamics.IsSimilarity.ne_zero`,
  `Dynamics.IsSimilarity.dist_eq`, `Dynamics.IsSimilarity.edist_eq`, `Dynamics.isSimilarity_id`,
  `Dynamics.IsSimilarity.comp`, `Dynamics.IsContractingSimilarity.isSimilarity`,
  `Dynamics.isContractingSimilarity_iff_isSimilarity_and_lt_one`
- `prop:ifs-metric-similarity-properties`: `Dynamics.IsSimilarity.lipschitzWith`,
  `Dynamics.IsSimilarity.antilipschitzWith`, `Dynamics.IsSimilarity.continuous`,
  `Dynamics.IsSimilarity.uniformContinuous`, `Dynamics.IsSimilarity.injective`,
  `Dynamics.IsSimilarity.ediam_image`, `Dynamics.IsSimilarity.diam_image`,
  `Dynamics.IsSimilarity.dimH_image`
- `thm:ifs-euclidean-similarity-rigidity`: `Dynamics.IsSimilarity.exists_linearIsometry`,
  `Dynamics.IsSimilarity.exists_linearIsometryEquiv`, `Dynamics.IsSimilarity.toHomeomorph`,
  `Dynamics.IsSimilarity.toHomeomorph_apply`, `Dynamics.IsSimilarity.surjective`,
  `Dynamics.IsSimilarity.bijective`, `Dynamics.IsSimilarity.isOpenMap`,
  `Dynamics.IsSimilarity.isClosedMap`, `Dynamics.IsSimilarity.image_interior`,
  `Dynamics.IsSimilarity.image_closure`, `Dynamics.IsSimilarity.volume_image`,
  `Dynamics.IsSimilarity.volume_image_euclideanSpace`
- `ex:ifs-planar-similarity-witnesses`: `Dynamics.planarRotDil`, `Dynamics.planarRotDil_def`,
  `Dynamics.planarRotDil_apply`, `Dynamics.isSimilarity_planarRotDil`,
  `Dynamics.not_isContractingSimilarity_planarRotDil`, `Dynamics.planarShear`,
  `Dynamics.planarShear_def`, `Dynamics.planarShear_apply`,
  `Dynamics.not_isSimilarity_planarShear`, `Dynamics.exists_isSimilarity_euclideanSpace_two`,
  `Dynamics.exists_not_isSimilarity_euclideanSpace_two`
-/

namespace Dynamics

section MetricSimilarity

open Set Metric ENNReal
open scoped NNReal

variable {X Y Z : Type*}

/-- A map $S : X \to Y$ between pseudometric spaces is a similarity with ratio $r \in \mathbb{R}$
if $r > 0$ and $\mathrm{dist}(S(x), S(y)) = r\,\mathrm{dist}(x, y)$ for all $x, y \in X$. -/
@[expose]
public def IsSimilarity [PseudoMetricSpace X] [PseudoMetricSpace Y] (r : ℝ) (S : X → Y) : Prop :=
  0 < r ∧ ∀ x y : X, dist (S x) (S y) = r * dist x y

/-- Definitional equality for `Dynamics.IsSimilarity`. -/
public lemma isSimilarity_def [PseudoMetricSpace X] [PseudoMetricSpace Y] (r : ℝ) (S : X → Y) :
    IsSimilarity r S = (0 < r ∧ ∀ x y : X, dist (S x) (S y) = r * dist x y) :=
  rfl

/-- Equivalence characterization of `Dynamics.IsSimilarity`. -/
public lemma isSimilarity_iff [PseudoMetricSpace X] [PseudoMetricSpace Y] {r : ℝ} {S : X → Y} :
    IsSimilarity r S ↔ 0 < r ∧ ∀ x y : X, dist (S x) (S y) = r * dist x y :=
  Iff.rfl

/-- The scaling ratio $r$ of a similarity is strictly positive. -/
public lemma IsSimilarity.pos [PseudoMetricSpace X] [PseudoMetricSpace Y] {r : ℝ} {S : X → Y}
    (h : IsSimilarity r S) : 0 < r :=
  h.1

/-- The scaling ratio $r$ of a similarity is nonzero. -/
public lemma IsSimilarity.ne_zero [PseudoMetricSpace X] [PseudoMetricSpace Y] {r : ℝ} {S : X → Y}
    (h : IsSimilarity r S) : r ≠ 0 :=
  h.pos.ne'

/-- Exact distance scaling identity $\mathrm{dist}(S(x), S(y)) = r\,\mathrm{dist}(x, y)$. -/
public lemma IsSimilarity.dist_eq [PseudoMetricSpace X] [PseudoMetricSpace Y] {r : ℝ} {S : X → Y}
    (h : IsSimilarity r S) (x y : X) : dist (S x) (S y) = r * dist x y :=
  h.2 x y

/-- Exact extended-distance scaling identity
$d_{\mathrm{e}}(S(x), S(y)) = \mathrm{ofReal}(r)\,d_{\mathrm{e}}(x, y)$. -/
public lemma IsSimilarity.edist_eq [PseudoMetricSpace X] [PseudoMetricSpace Y] {r : ℝ} {S : X → Y}
    (h : IsSimilarity r S) (x y : X) :
    edist (S x) (S y) = ENNReal.ofReal r * edist x y := by
  rw [edist_dist, edist_dist, h.dist_eq, ENNReal.ofReal_mul h.pos.le]

/-- The identity map on any pseudometric space is a similarity with ratio $1$. -/
public theorem isSimilarity_id [PseudoMetricSpace X] : IsSimilarity 1 (id : X → X) :=
  ⟨zero_lt_one, fun x y ↦ by simp⟩

/-- Similarities are closed under composition, with product scaling ratio $r_1 r_2$. -/
public theorem IsSimilarity.comp [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {r₁ r₂ : ℝ} {T : Y → Z} {S : X → Y} (hT : IsSimilarity r₁ T) (hS : IsSimilarity r₂ S) :
    IsSimilarity (r₁ * r₂) (T ∘ S) := by
  refine ⟨mul_pos hT.pos hS.pos, fun x y ↦ ?_⟩
  simp only [Function.comp_apply, hT.dist_eq, hS.dist_eq, mul_assoc]

/-- Every contracting similarity is a metric similarity of the same ratio. -/
public lemma IsContractingSimilarity.isSimilarity [MetricSpace X] {r : ℝ} {S : X → X}
    (h : IsContractingSimilarity r S) : IsSimilarity r S :=
  ⟨h.pos, h.dist_eq⟩

/-- A self-map on a metric space is a contracting similarity of ratio $r$ if and only if it is a
similarity of ratio $r$ and $r < 1$. -/
public theorem isContractingSimilarity_iff_isSimilarity_and_lt_one [MetricSpace X]
    {r : ℝ} {S : X → X} :
    IsContractingSimilarity r S ↔ IsSimilarity r S ∧ r < 1 :=
  ⟨fun h ↦ ⟨h.isSimilarity, h.lt_one⟩, fun ⟨h, hr⟩ ↦ ⟨h.pos, hr, h.dist_eq⟩⟩

/-- Every similarity with ratio $r$ is `Real.toNNReal r`-Lipschitz. -/
public lemma IsSimilarity.lipschitzWith [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {r : ℝ} {S : X → Y} (h : IsSimilarity r S) : LipschitzWith (Real.toNNReal r) S :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by rw [Real.coe_toNNReal r h.pos.le, h.dist_eq x y]

/-- Every similarity with ratio $r$ is `(Real.toNNReal r)⁻¹`-anti-Lipschitz. -/
public lemma IsSimilarity.antilipschitzWith [PseudoMetricSpace X] [PseudoMetricSpace Y] {r : ℝ}
    {S : X → Y} (h : IsSimilarity r S) : AntilipschitzWith (Real.toNNReal r)⁻¹ S := by
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  have hr : ((Real.toNNReal r)⁻¹ : ℝ≥0) = (r⁻¹ : ℝ) := by
    rw [NNReal.coe_inv, Real.coe_toNNReal r h.pos.le]
  rw [hr, h.dist_eq x y, inv_mul_cancel_left₀ h.ne_zero]

/-- Every similarity is continuous. -/
public lemma IsSimilarity.continuous [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {r : ℝ} {S : X → Y} (h : IsSimilarity r S) : Continuous S :=
  h.lipschitzWith.continuous

/-- Every similarity is uniformly continuous. -/
public lemma IsSimilarity.uniformContinuous [PseudoMetricSpace X] [PseudoMetricSpace Y] {r : ℝ}
    {S : X → Y} (h : IsSimilarity r S) : UniformContinuous S :=
  h.lipschitzWith.uniformContinuous

/-- Every similarity from a metric space into a pseudometric space is injective. -/
public lemma IsSimilarity.injective [MetricSpace X] [PseudoMetricSpace Y] {r : ℝ} {S : X → Y}
    (h : IsSimilarity r S) : Function.Injective S :=
  h.antilipschitzWith.injective

/-- Extended diameter scales by $\mathrm{ofReal}(r)$ under a similarity of ratio $r$. -/
public theorem IsSimilarity.ediam_image [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {r : ℝ} {S : X → Y} (h : IsSimilarity r S) (A : Set X) :
    ediam (S '' A) = ENNReal.ofReal r * ediam A := by
  have hcoe : ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := rfl
  rw [← hcoe]
  refine (h.lipschitzWith.ediam_image_le A).antisymm ?_
  apply ENNReal.mul_le_of_le_div'
  rw [div_eq_mul_inv, mul_comm, ← ENNReal.coe_inv (Real.toNNReal_pos.mpr h.pos).ne']
  exact h.antilipschitzWith.le_mul_ediam_image A

/-- Metric diameter scales by $r$ under a similarity of ratio $r$. -/
public theorem IsSimilarity.diam_image [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {r : ℝ} {S : X → Y} (h : IsSimilarity r S) (A : Set X) :
    diam (S '' A) = r * diam A := by
  rw [diam, diam, h.ediam_image A, ENNReal.toReal_mul, ENNReal.toReal_ofReal h.pos.le]

/-- Similarities between metric spaces preserve the Hausdorff dimension of every subset. -/
public theorem IsSimilarity.dimH_image [MetricSpace X] [MetricSpace Y] {r : ℝ} {S : X → Y}
    (h : IsSimilarity r S) (A : Set X) :
    dimH (S '' A) = dimH A :=
  le_antisymm (h.lipschitzWith.dimH_image_le A) (h.antilipschitzWith.le_dimH_image A)

end MetricSimilarity

section EuclideanRigidity

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

/-- **Polarization rigidity for inner-product similarities**: every similarity $S : E \to F$ of
ratio $r > 0$ between real inner product spaces has the form $S(x) = r\,U(x) + S(0)$ for a
linear isometry $U : E \to_{\ell_i} F$. -/
public theorem IsSimilarity.exists_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {r : ℝ} {S : E → F} (h : IsSimilarity r S) :
    ∃ U : E →ₗᵢ[ℝ] F, ∀ x : E, S x = r • U x + S 0 := by
  let u : E → F := fun x ↦ r⁻¹ • (S x - S 0)
  have hu0 : u 0 = 0 := by simp [u]
  have hu_sub : ∀ x y : E, ‖u x - u y‖ = ‖x - y‖ := fun x y ↦ by
    have hdiff : u x - u y = r⁻¹ • (S x - S y) := by
      simp only [u, ← smul_sub, sub_sub_sub_cancel_right]
    have hSdist : ‖S x - S y‖ = r * ‖x - y‖ := by
      simpa only [dist_eq_norm] using h.dist_eq x y
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h.pos), hSdist,
      inv_mul_cancel_left₀ h.ne_zero]
  have hu_norm : ∀ x : E, ‖u x‖ = ‖x‖ := fun x ↦ by
    simpa [hu0] using hu_sub x 0
  have hu_inner : ∀ x y : E, ⟪u x, u y⟫ = ⟪x, y⟫ := fun x y ↦ by
    have h1 := norm_sub_sq_real (u x) (u y)
    have h2 := norm_sub_sq_real x y
    rw [hu_sub x y, hu_norm x, hu_norm y] at h1
    linarith
  have hu_add : ∀ x y : E, u (x + y) = u x + u y := fun x y ↦ by
    suffices h0 : ⟪u (x + y) - (u x + u y), u (x + y) - (u x + u y)⟫ = 0 by
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hu_inner]
    ring
  have hu_smul : ∀ (c : ℝ) (x : E), u (c • x) = c • u x := fun c x ↦ by
    suffices h0 : ⟪u (c • x) - c • u x, u (c • x) - c • u x⟫ = 0 by
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hu_inner]
    ring
  refine ⟨{
    toFun := u
    map_add' := hu_add
    map_smul' := hu_smul
    norm_map' := hu_norm
  }, fun x ↦ ?_⟩
  change S x = r • (r⁻¹ • (S x - S 0)) + S 0
  rw [smul_smul, mul_inv_cancel₀ h.ne_zero, one_smul, sub_add_cancel]

/-- On a finite-dimensional real inner product space $E$, every similarity $S : E \to E$ of ratio
$r > 0$ decomposes as $S(x) = r\,U(x) + S(0)$ for a linear isometric equivalence
$U : E \simeq_{\ell_i} E$. -/
public theorem IsSimilarity.exists_linearIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x : E, S x = r • U x + S 0 := by
  obtain ⟨L, hL⟩ := h.exists_linearIsometry
  have hsurj : Function.Surjective L := LinearMap.surjective_of_injective L.injective
  exact ⟨LinearIsometryEquiv.ofSurjective L hsurj, hL⟩

/-- Canonical homeomorphism upgrading a similarity $S : E \to E$ on a finite-dimensional real inner
product space. -/
@[expose]
public noncomputable def IsSimilarity.toHomeomorph {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) : E ≃ₜ E :=
  let U := h.exists_linearIsometryEquiv.choose
  have hU : ∀ x : E, S x = r • U x + S 0 := h.exists_linearIsometryEquiv.choose_spec
  { toFun := S
    invFun := fun y ↦ U.symm (r⁻¹ • (y - S 0))
    left_inv := fun x ↦ by
      dsimp only
      rw [hU x, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h.ne_zero, one_smul,
        U.symm_apply_apply]
    right_inv := fun y ↦ by
      dsimp only
      rw [hU, U.apply_symm_apply, smul_smul, mul_inv_cancel₀ h.ne_zero, one_smul, sub_add_cancel]
    continuous_toFun := h.continuous
    continuous_invFun :=
      U.symm.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const)) }

/-- Pointwise evaluation of `Dynamics.IsSimilarity.toHomeomorph`. -/
@[simp, grind =]
public lemma IsSimilarity.toHomeomorph_apply {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) (x : E) :
    h.toHomeomorph x = S x :=
  rfl

/-- Every similarity on a finite-dimensional real inner product space is surjective. -/
public theorem IsSimilarity.surjective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) : Function.Surjective S :=
  h.toHomeomorph.surjective

/-- Every similarity on a finite-dimensional real inner product space is bijective. -/
public theorem IsSimilarity.bijective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) : Function.Bijective S :=
  h.toHomeomorph.bijective

/-- Every similarity on a finite-dimensional real inner product space is an open map. -/
public theorem IsSimilarity.isOpenMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) : IsOpenMap S :=
  h.toHomeomorph.isOpenMap

/-- Every similarity on a finite-dimensional real inner product space is a closed map. -/
public theorem IsSimilarity.isClosedMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) : IsClosedMap S :=
  h.toHomeomorph.isClosedMap

/-- A similarity on a finite-dimensional real inner product space commutes with `interior`. -/
public theorem IsSimilarity.image_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) (A : Set E) :
    S '' interior A = interior (S '' A) :=
  h.toHomeomorph.image_interior A

/-- A similarity on a finite-dimensional real inner product space commutes with `closure`. -/
public theorem IsSimilarity.image_closure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) (A : Set E) :
    S '' closure A = closure (S '' A) :=
  h.toHomeomorph.image_closure A

/-- **Lebesgue volume scaling under finite-dimensional similarities**: for any subset
$A \subseteq E$ (without measurability assumptions),
$\mathrm{vol}(S(A)) = r^{\dim_{\mathbb{R}} E}\,\mathrm{vol}(A)$. -/
public theorem IsSimilarity.volume_image {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} {S : E → E} (h : IsSimilarity r S) (A : Set E) :
    volume (S '' A) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume A := by
  obtain ⟨U, hU⟩ := h.exists_linearIsometryEquiv
  have himg : S '' A = (fun y ↦ y + S 0) '' (r • (U '' A)) := by
    ext z
    simp only [mem_image, mem_smul_set]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨r • U x, ⟨U x, ⟨x, hx, rfl⟩, rfl⟩, (hU x).symm⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, hU x⟩
  have hUpre : U '' A = U.symm ⁻¹' A := U.toEquiv.image_eq_preimage_symm A
  have hUvol : volume (U '' A) = volume A := by
    rw [hUpre]
    calc volume (U.symm ⁻¹' A)
        = (Measure.map U.symm volume) A := (U.symm.toHomeomorph.toMeasurableEquiv.map_apply A).symm
      _ = volume A := by rw [U.symm.measurePreserving.map_eq]
  rw [himg, image_add_right, measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg volume h.pos.le, hUvol]

/-- **Lebesgue volume scaling on `EuclideanSpace ℝ (Fin d)`**: a similarity $S$ of ratio $r > 0$
scales `volume` of every subset $A \subseteq \mathbb{R}^d$ by $r^d$. -/
public theorem IsSimilarity.volume_image_euclideanSpace {d : ℕ} {r : ℝ}
    {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsSimilarity r S) (A : Set (EuclideanSpace ℝ (Fin d))) :
    volume (S '' A) = ENNReal.ofReal (r ^ d) * volume A := by
  rw [h.volume_image A, finrank_euclideanSpace_fin]

end EuclideanRigidity

section PlanarWitnesses

/-- Concrete expanding similarity on `EuclideanSpace ℝ (Fin 2)` combining a $90^\circ$ rotation,
dilation by $2$, and translation by $(1, -3)$:
$T(x_0, x_1) = (-2 x_1 + 1,\; 2 x_0 - 3)$. -/
@[expose]
public noncomputable def planarRotDil (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 * x 1 + 1, 2 * x 0 - 3]

/-- Definitional equality for `Dynamics.planarRotDil`. -/
public lemma planarRotDil_def :
    planarRotDil = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![-2 * x 1 + 1, 2 * x 0 - 3] :=
  rfl

/-- Coordinate evaluation of `Dynamics.planarRotDil`. -/
@[simp, grind =]
public lemma planarRotDil_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarRotDil x i = ![-2 * x 1 + 1, 2 * x 0 - 3] i :=
  rfl

/-- Positive witness: `Dynamics.planarRotDil` is a similarity of ratio $2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
public theorem isSimilarity_planarRotDil : IsSimilarity 2 planarRotDil := by
  refine ⟨zero_lt_two, fun x y ↦ ?_⟩
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [planarRotDil_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  have hsq : (-2 * x 1 + 1 - (-2 * y 1 + 1)) ^ 2 + (2 * x 0 - 3 - (2 * y 0 - 3)) ^ 2 =
      4 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
  rw [sq_abs, sq_abs, sq_abs, sq_abs, hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- `Dynamics.planarRotDil` is a similarity of ratio $2$ that is not a contracting similarity. -/
theorem not_isContractingSimilarity_planarRotDil :
    ¬ IsContractingSimilarity 2 planarRotDil := by
  rw [isContractingSimilarity_iff_isSimilarity_and_lt_one]
  rintro ⟨_, hlt⟩
  linarith

/-- Concrete invertible horizontal shear $H(x_0, x_1) = (x_0 + x_1, x_1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarShear (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + x 1, x 1]

/-- Definitional equality for `Dynamics.planarShear`. -/
lemma planarShear_def :
    planarShear = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0 + x 1, x 1] :=
  rfl

/-- Coordinate evaluation of `Dynamics.planarShear`. -/
@[simp, grind =]
lemma planarShear_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarShear x i = ![x 0 + x 1, x 1] i :=
  rfl

/-- Negative witness: the horizontal shear `Dynamics.planarShear` is not a similarity on
`EuclideanSpace ℝ (Fin 2)` for any ratio $r \in \mathbb{R}$. -/
theorem not_isSimilarity_planarShear (r : ℝ) : ¬ IsSimilarity r planarShear := by
  intro hr
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hd₀ : dist (planarShear e₀) (planarShear 0) = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [planarShear_apply, e₀]
  have he₀ : dist e₀ 0 = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [e₀]
  have hr1 : r = 1 := by
    have h0 := hr.dist_eq e₀ 0
    rw [hd₀, he₀, mul_one] at h0
    exact h0.symm
  have hd₁ : dist (planarShear e₁) (planarShear 0) = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [planarShear_apply, e₁, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq]
    norm_num
  have he₁ : dist e₁ 0 = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [e₁]
  have h1 := hr.dist_eq e₁ 0
  rw [hd₁, he₁, hr1, mul_one] at h1
  have hsq := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

/-- Existential positive witness for a non-contracting similarity on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isSimilarity_euclideanSpace_two :
    ∃ (r : ℝ) (S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsSimilarity r S ∧ ¬ IsContractingSimilarity r S :=
  ⟨2, planarRotDil, isSimilarity_planarRotDil, not_isContractingSimilarity_planarRotDil⟩

/-- Existential negative witness for `Dynamics.IsSimilarity` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isSimilarity_euclideanSpace_two :
    ∃ S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Function.Bijective S ∧ ∀ r : ℝ, ¬ IsSimilarity r S := by
  refine ⟨planarShear, ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨WithLp.toLp 2 ![y 0 - y 1, y 1], ?_⟩⟩,
    not_isSimilarity_planarShear⟩
  · have h0 := congrFun (congrArg WithLp.ofLp hxy) 0
    have h1 := congrFun (congrArg WithLp.ofLp hxy) 1
    simp only [planarShear, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i <;> simp <;> linarith
  · ext i
    fin_cases i <;> simp [planarShear_apply]

end PlanarWitnesses

end Dynamics
