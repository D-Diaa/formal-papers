module

public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Rogers–Shephard Shadow Systems, Parallel Chord Movements, and $L_p$-Minkowski Closure

This module formalizes Rogers–Shephard shadow systems (1958), Shephard and Campi–Gronchi linear
parameter systems, parallel chord movements, Bianchini–Colesanti's closure theorem under Firey
$L_p$-Minkowski addition (2008), and Rogers–Shephard chord-length and volume convexity:

- **Shadow projections, shadow systems, and linear parameter systems (`Convex.shadowProj`,
  `Convex.IsShadowSystem`, `Convex.linearParamSystem`, `Convex.IsLinearParamSystem`)**: linear
  projections $(x, r) \mapsto x + (t r) u$, basic closure properties (compactness, convexity,
  negation, dilation, Minkowski addition, affine translation along $u$, direction rescaling),
  equivalence with compact linear parameter systems in finite dimensions
  (`Convex.isLinearParamSystem_iff_isShadowSystem`), and single-valued continuous-speed realization
  (`Convex.IsShadowSystem.of_convexHull_image`).
- **Parallel chord movements (`Convex.parallelChord`, `Convex.IsShadowSystem.of_parallelChord`)**:
  chord-profile families over $P \subseteq u^\perp$, concavity-based convexity criterion,
  compactness of continuous chord-speed lifts, shadow-system realization, and Cavalieri volume
  invariance (`Convex.volume_parallelChord_eq`, `Convex.volumeReal_parallelChord_eq`).
- **Bianchini–Colesanti $L_p$-addition closure (`Convex.IsShadowSystem.lpMinkowskiSum`)**: for any
  $p \in [1, \infty]$ in a finite-dimensional real inner product space, if $K_t$ and $L_t$ are
  shadow systems along $u$ on $I$ containing the origin, then $K_t +_p L_t$ (and in particular
  $K_t +_p (-K_t)$) is a shadow system along $u$ on $I$.
- **Chord-length and volume convexity (`Convex.convexOn_chordLength_shadowSystem`,
  `Convex.convexOn_volumeReal_shadowSystem`)**: convexity of parallel chord lengths on $\mathbb{R}$,
  planar vertical-chord specialization on `EuclideanSpace ℝ (Fin 2)`, and convexity of ambient
  Lebesgue volume $t \mapsto \mathrm{vol}(K_t)$ via orthogonal slice integration.
- **Planar and sharpness witnesses**: shearing rectangle with $L_p$-difference closure, expanding
  square with volume $|1 + t|$ (non-constant and strictly midpoint-convex), and a compact non-convex
  lift refuting volume convexity without `Convex ℝ M`.

## Main declarations

- `Convex.shadowProj`, `Convex.IsShadowSystem`, `Convex.linearParamSystem`,
  `Convex.IsLinearParamSystem`, `Convex.isLinearParamSystem_iff_isShadowSystem`,
  `Convex.IsShadowSystem.of_convexHull_image`
- `Convex.parallelChord`, `Convex.convex_parallelChord`, `Convex.IsShadowSystem.of_parallelChord`,
  `Convex.IsShadowSystem.of_parallelChord_continuousOn`, `Convex.volume_parallelChord_eq`,
  `Convex.volumeReal_parallelChord_eq`
- `Convex.IsShadowSystem.lpMinkowskiSum`, `Convex.IsShadowSystem.lpMinkowskiSum_neg_right`,
  `Convex.IsLinearParamSystem.lpMinkowskiSum`
- `Convex.convexOn_chordLength_shadowSystem`, `Convex.IsShadowSystem.convexOn_chordLength`,
  `Convex.IsShadowSystem.convexOn_chordLength_euclideanFinTwo_snd`,
  `Convex.convexOn_volumeReal_shadowSystem`, `Convex.IsShadowSystem.convexOn_volumeReal`
- `Convex.shearingRectangleShadow_euclideanFinTwo`,
  `Convex.expandingSquareShadow_volumeReal_euclideanFinTwo`,
  `Convex.not_convexOn_volumeReal_of_nonconvex_lift_real`
-/

public section

open Bornology MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Shadow projections -/

section ShadowProj

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The linear shadow projection $\pi_{u, t} \colon E \times \mathbb{R} \to E$ sending $(x, r)$ to
$x + (t r) u$. -/
def shadowProj (u : E) (t : ℝ) : (E × ℝ) →ₗ[ℝ] E :=
  LinearMap.fst ℝ E ℝ + t • ((LinearMap.snd ℝ E ℝ).smulRight u)

/-- Definitional unfolding of `Convex.shadowProj`. -/
theorem shadowProj_def (u : E) (t : ℝ) :
    shadowProj u t = LinearMap.fst ℝ E ℝ + t • ((LinearMap.snd ℝ E ℝ).smulRight u) :=
  (rfl)

@[simp, grind =]
theorem shadowProj_apply (u : E) (t : ℝ) (p : E × ℝ) :
    shadowProj u t p = p.1 + (t * p.2) • u := by
  simp [shadowProj_def, smul_smul]

/-- Evaluation of `Convex.shadowProj` on an explicit pair `(x, r)`. -/
theorem shadowProj_mk (u : E) (t : ℝ) (x : E) (r : ℝ) :
    shadowProj u t (x, r) = x + (t * r) • u :=
  shadowProj_apply u t (x, r)

@[simp, grind =]
theorem shadowProj_zero_left (t : ℝ) : shadowProj (0 : E) t = LinearMap.fst ℝ E ℝ := by
  ext p <;> simp

@[simp, grind =]
theorem shadowProj_zero_right (u : E) : shadowProj u 0 = LinearMap.fst ℝ E ℝ := by
  ext p <;> simp

/-- Continuity of `Convex.shadowProj u t` in a topological real module. -/
theorem continuous_shadowProj [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (u : E) (t : ℝ) : Continuous (shadowProj u t) := by
  have heq : (shadowProj u t : E × ℝ → E) = fun p ↦ p.1 + (t * p.2) • u :=
    funext (shadowProj_apply u t)
  rw [heq]
  exact continuous_fst.add ((continuous_const.mul continuous_snd).smul continuous_const)

end ShadowProj

/-! ### Shadow systems and linear parameter systems -/

section ShadowSystemBasic

variable {E : Type*}

section ModuleTopo

variable [AddCommMonoid E] [Module ℝ E]

/-- Single-valued linear parameter family
$t \mapsto \mathrm{conv}\{z + (t\,\alpha(z)) u \mid z \in A\}$. -/
def linearParamSystem (A : Set E) (α : E → ℝ) (u : E) (t : ℝ) : Set E :=
  convexHull ℝ ((fun z ↦ z + (t * α z) • u) '' A)

/-- Definitional unfolding of `Convex.linearParamSystem`. -/
theorem linearParamSystem_def (A : Set E) (α : E → ℝ) (u : E) (t : ℝ) :
    linearParamSystem A α u t = convexHull ℝ ((fun z ↦ z + (t * α z) • u) '' A) :=
  (rfl)

@[simp, grind =]
theorem linearParamSystem_zero_right (A : Set E) (α : E → ℝ) (u : E) :
    linearParamSystem A α u 0 = convexHull ℝ A := by
  simp [linearParamSystem_def]

@[simp, grind =]
theorem linearParamSystem_zero_dir (A : Set E) (α : E → ℝ) (t : ℝ) :
    linearParamSystem A α 0 t = convexHull ℝ A := by
  simp [linearParamSystem_def]

variable [TopologicalSpace E]

/-- A family `K : ℝ → Set E` is a Rogers–Shephard shadow system along `u` on `I` if there exists a
compact convex lift `M ⊆ E × ℝ` such that `K t = shadowProj u t '' M` for all `t ∈ I`. -/
def IsShadowSystem (K : ℝ → Set E) (u : E) (I : Set ℝ) : Prop :=
  ∃ M : Set (E × ℝ), IsCompact M ∧ Convex ℝ M ∧ ∀ t ∈ I, K t = shadowProj u t '' M

/-- Definitional unfolding of `Convex.IsShadowSystem`. -/
theorem isShadowSystem_def (K : ℝ → Set E) (u : E) (I : Set ℝ) :
    IsShadowSystem K u I =
      ∃ M : Set (E × ℝ), IsCompact M ∧ Convex ℝ M ∧ ∀ t ∈ I, K t = shadowProj u t '' M :=
  (rfl)

/-- Characterization of `Convex.IsShadowSystem` in terms of a compact convex lift. -/
theorem isShadowSystem_iff {K : ℝ → Set E} {u : E} {I : Set ℝ} :
    IsShadowSystem K u I ↔
      ∃ M : Set (E × ℝ), IsCompact M ∧ Convex ℝ M ∧ ∀ t ∈ I, K t = shadowProj u t '' M :=
  Iff.rfl

/-- A family `K : ℝ → Set E` is a compact linear parameter system along `u` on `I` if there exists
a compact set of point-speed pairs `G ⊆ E × ℝ` with `K t = convexHull ℝ (shadowProj u t '' G)` for
all `t ∈ I`. -/
def IsLinearParamSystem (K : ℝ → Set E) (u : E) (I : Set ℝ) : Prop :=
  ∃ G : Set (E × ℝ), IsCompact G ∧ ∀ t ∈ I, K t = convexHull ℝ (shadowProj u t '' G)

/-- Definitional unfolding of `Convex.IsLinearParamSystem`. -/
theorem isLinearParamSystem_def (K : ℝ → Set E) (u : E) (I : Set ℝ) :
    IsLinearParamSystem K u I =
      ∃ G : Set (E × ℝ), IsCompact G ∧ ∀ t ∈ I, K t = convexHull ℝ (shadowProj u t '' G) :=
  (rfl)

/-- Characterization of `Convex.IsLinearParamSystem` in terms of a compact point-speed set. -/
theorem isLinearParamSystem_iff {K : ℝ → Set E} {u : E} {I : Set ℝ} :
    IsLinearParamSystem K u I ↔
      ∃ G : Set (E × ℝ), IsCompact G ∧ ∀ t ∈ I, K t = convexHull ℝ (shadowProj u t '' G) :=
  Iff.rfl

/-- Restriction of the parameter set preserves `Convex.IsShadowSystem`. -/
theorem IsShadowSystem.mono {K : ℝ → Set E} {u : E} {I J : Set ℝ}
    (h : IsShadowSystem K u I) (hJI : J ⊆ I) : IsShadowSystem K u J := by
  obtain ⟨M, hMcpt, hMconv, hKM⟩ := h
  exact ⟨M, hMcpt, hMconv, fun t ht ↦ hKM t (hJI ht)⟩

/-- Every slice `K t` (`t ∈ I`) of a shadow system is convex. -/
theorem IsShadowSystem.convex {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (h : IsShadowSystem K u I) {t : ℝ} (ht : t ∈ I) : Convex ℝ (K t) := by
  obtain ⟨M, _, hMconv, hKM⟩ := h
  rw [hKM t ht]
  exact hMconv.linear_image (shadowProj u t)

/-- Every slice `K t` (`t ∈ I`) of a shadow system in a topological real module is compact. -/
theorem IsShadowSystem.isCompact [ContinuousAdd E] [ContinuousSMul ℝ E]
    {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (h : IsShadowSystem K u I) {t : ℝ} (ht : t ∈ I) : IsCompact (K t) := by
  obtain ⟨M, hMcpt, _, hKM⟩ := h
  rw [hKM t ht]
  exact hMcpt.image (continuous_shadowProj u t)

/-- Every shadow system is a compact linear parameter system. -/
theorem IsShadowSystem.isLinearParamSystem {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (h : IsShadowSystem K u I) : IsLinearParamSystem K u I := by
  obtain ⟨M, hMcpt, hMconv, hKM⟩ := h
  exact ⟨M, hMcpt, fun t ht ↦ by
    rw [hKM t ht, (hMconv.linear_image (shadowProj u t)).convexHull_eq]⟩

/-- A constant compact convex set forms a shadow system along any direction. -/
theorem IsShadowSystem.const {S : Set E} (hScpt : IsCompact S) (hSconv : Convex ℝ S)
    (u : E) (I : Set ℝ) : IsShadowSystem (fun _ ↦ S) u I := by
  refine ⟨S ×ˢ {(0 : ℝ)}, hScpt.prod isCompact_singleton,
    hSconv.prod (convex_singleton 0), fun t _ ↦ ?_⟩
  ext x
  simp only [mem_image, mem_prod, mem_singleton_iff, Prod.exists]
  exact ⟨fun hx ↦ ⟨x, 0, ⟨hx, rfl⟩, by simp⟩,
    fun ⟨y, r, ⟨hy, hr⟩, hxy⟩ ↦ by subst hr; rw [← hxy]; simpa using hy⟩

/-- Scalar dilation of a shadow system by any real scalar `c` is again a shadow system. -/
theorem IsShadowSystem.smul [ContinuousSMul ℝ E] {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (h : IsShadowSystem K u I) (c : ℝ) : IsShadowSystem (fun t ↦ c • K t) u I := by
  obtain ⟨M, hMcpt, hMconv, hKM⟩ := h
  refine ⟨c • M, hMcpt.smul c, hMconv.smul c, fun t ht ↦ ?_⟩
  dsimp only; rw [hKM t ht]; ext y; simp only [mem_smul_set, mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨c • p, ⟨p, hp, rfl⟩, map_smul (shadowProj u t) c p⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨shadowProj u t p, ⟨p, hp, rfl⟩, (map_smul (shadowProj u t) c p).symm⟩

/-- Classical Minkowski addition of two shadow systems along `u` is a shadow system along `u`. -/
theorem IsShadowSystem.add [ContinuousAdd E] {K L : ℝ → Set E} {u : E} {I : Set ℝ}
    (hK : IsShadowSystem K u I) (hL : IsShadowSystem L u I) :
    IsShadowSystem (fun t ↦ K t + L t) u I := by
  obtain ⟨M, hMcpt, hMconv, hKM⟩ := hK
  obtain ⟨N, hNcpt, hNconv, hLN⟩ := hL
  refine ⟨M + N, hMcpt.add hNcpt, hMconv.add hNconv, fun t ht ↦ ?_⟩
  dsimp only; rw [hKM t ht, hLN t ht]; ext z; simp only [mem_add, mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨p + q, add_mem_add hp hq, map_add (shadowProj u t) p q⟩
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨shadowProj u t p, ⟨p, hp, rfl⟩, shadowProj u t q, ⟨q, hq, rfl⟩,
      (map_add (shadowProj u t) p q).symm⟩

/-- Translating a shadow system by `x₀ + (t * c) • u` preserves `Convex.IsShadowSystem`. -/
theorem IsShadowSystem.vadd_const_add_smul [ContinuousAdd E] {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (h : IsShadowSystem K u I) (x₀ : E) (c : ℝ) :
    IsShadowSystem (fun t ↦ (x₀ + (t * c) • u) +ᵥ K t) u I := by
  obtain ⟨M, hMcpt, hMconv, hKM⟩ := h
  refine ⟨(x₀, c) +ᵥ M, hMcpt.vadd (x₀, c), hMconv.vadd (x₀, c), fun t ht ↦ ?_⟩
  dsimp only; rw [hKM t ht]; ext y; simp only [mem_vadd_set, vadd_eq_add, mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(x₀, c) + p, ⟨p, hp, rfl⟩,
      by simp [shadowProj_apply, mul_add, add_smul, add_assoc, add_left_comm, add_comm]⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨shadowProj u t p, ⟨p, hp, rfl⟩,
      by simp [shadowProj_apply, mul_add, add_smul, add_assoc, add_left_comm, add_comm]⟩

/-- Translating a shadow system along `u` at constant speed `c` preserves `IsShadowSystem`. -/
theorem IsShadowSystem.vadd_mul_smul [ContinuousAdd E] {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (h : IsShadowSystem K u I) (c : ℝ) :
    IsShadowSystem (fun t ↦ ((t * c) • u) +ᵥ K t) u I := by
  simpa using h.vadd_const_add_smul 0 c

/-- Translating a shadow system by `t • u` preserves `Convex.IsShadowSystem`. -/
theorem IsShadowSystem.vadd_smul [ContinuousAdd E] {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (h : IsShadowSystem K u I) :
    IsShadowSystem (fun t ↦ (t • u) +ᵥ K t) u I := by
  simpa using h.vadd_mul_smul 1

/-- Rescaling the direction vector by any nonzero real `c` preserves `Convex.IsShadowSystem`. -/
theorem IsShadowSystem.smul_direction {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (h : IsShadowSystem K u I) {c : ℝ} (hc : c ≠ 0) :
    IsShadowSystem K (c • u) I := by
  obtain ⟨M, hMcpt, hMconv, hKM⟩ := h
  let L : (E × ℝ) →ₗ[ℝ] (E × ℝ) :=
    { toFun := fun p ↦ (p.1, c⁻¹ * p.2)
      map_add' := fun p q ↦ by ext <;> simp [mul_add]
      map_smul' := fun a p ↦ by ext <;> simp [mul_left_comm] }
  refine ⟨L '' M, hMcpt.image (continuous_fst.prodMk (continuous_const.mul continuous_snd)),
    hMconv.linear_image L, fun t ht ↦ ?_⟩
  rw [hKM t ht, ← image_comp]
  congr 1; ext ⟨x, r⟩
  simp only [Function.comp_apply, shadowProj_apply, L, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
  congr 2
  field_simp [hc]

end ModuleTopo

section GroupTopo

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Central negation `t ↦ -K t` of a shadow system is again a shadow system along `u`. -/
theorem IsShadowSystem.neg {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (h : IsShadowSystem K u I) : IsShadowSystem (fun t ↦ -K t) u I := by
  obtain ⟨M, hMcpt, hMconv, hKM⟩ := h
  refine ⟨-M, hMcpt.neg, hMconv.neg, fun t ht ↦ ?_⟩
  dsimp only; rw [hKM t ht]; ext y; simp only [mem_neg, mem_image]
  constructor
  · rintro ⟨p, hp, hpy⟩
    exact ⟨-p, by simpa using hp, by rw [map_neg, hpy, neg_neg]⟩
  · rintro ⟨p, hp, hpy⟩
    exact ⟨-p, hp, by rw [map_neg, hpy]⟩

end GroupTopo

section FiniteDimLinearParam

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bianchini–Colesanti Equivalence**: in a finite-dimensional real normed space, compact linear
parameter systems coincide with Rogers–Shephard shadow systems. -/
theorem isLinearParamSystem_iff_isShadowSystem {K : ℝ → Set E} {u : E} {I : Set ℝ} :
    IsLinearParamSystem K u I ↔ IsShadowSystem K u I := by
  refine ⟨fun ⟨G, hGcpt, hKG⟩ ↦ ⟨convexHull ℝ G, hGcpt.convexHull, convex_convexHull ℝ G,
    fun t ht ↦ ?_⟩, IsShadowSystem.isLinearParamSystem⟩
  rw [hKG t ht, LinearMap.image_convexHull]

/-- A linear parameter family $K_t = \mathrm{conv}\{z + (t\,\alpha(z)) u \mid z \in A\}$ with
compact base $A \subseteq E$ and speed $\alpha$ continuous on $A$ is a shadow system along $u$. -/
theorem IsShadowSystem.of_convexHull_image {K : ℝ → Set E} {u : E} {I : Set ℝ}
    {A : Set E} {α : E → ℝ} (hAcpt : IsCompact A) (hα : ContinuousOn α A)
    (hK : ∀ t ∈ I, K t = convexHull ℝ ((fun z ↦ z + (t * α z) • u) '' A)) :
    IsShadowSystem K u I := by
  rw [← isLinearParamSystem_iff_isShadowSystem]
  refine ⟨(fun z : E ↦ (z, α z)) '' A, hAcpt.image_of_continuousOn (continuousOn_id.prodMk hα),
    fun t ht ↦ ?_⟩
  rw [hK t ht, image_image]
  congr 1; ext z; simp

/-- `Convex.linearParamSystem A α u` is a shadow system on any `I ⊆ ℝ` whenever `A` is compact and
`α` is continuous on `A`. -/
theorem isShadowSystem_linearParamSystem {A : Set E} (hAcpt : IsCompact A)
    {α : E → ℝ} (hα : ContinuousOn α A) (u : E) (I : Set ℝ) :
    IsShadowSystem (linearParamSystem A α u) u I :=
  IsShadowSystem.of_convexHull_image hAcpt hα fun _ _ ↦ rfl

end FiniteDimLinearParam

end ShadowSystemBasic

/-! ### Parallel chord movements -/

section ParallelChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parallel chord movement over $P \subseteq u^\perp$ along direction $u$ with lower profile $-g$,
upper profile $f$, and chord speed $\beta$:
$\{x \in E \mid P_{u^\perp} x \in P \text{ and }
  -g(P_{u^\perp} x) + t\,\beta(P_{u^\perp} x) \le \langle x, u \rangle \le
    f(P_{u^\perp} x) + t\,\beta(P_{u^\perp} x)\}$. -/
def parallelChord (u : E) (P : Set E) (g f β : E → ℝ) (t : ℝ) : Set E :=
  {x : E | (ℝ ∙ u)ᗮ.starProjection x ∈ P ∧
    -g ((ℝ ∙ u)ᗮ.starProjection x) + t * β ((ℝ ∙ u)ᗮ.starProjection x) ≤ ⟪x, u⟫ ∧
    ⟪x, u⟫ ≤ f ((ℝ ∙ u)ᗮ.starProjection x) + t * β ((ℝ ∙ u)ᗮ.starProjection x)}

/-- Definitional unfolding of `Convex.parallelChord`. -/
theorem parallelChord_def (u : E) (P : Set E) (g f β : E → ℝ) (t : ℝ) :
    parallelChord u P g f β t =
      {x : E | (ℝ ∙ u)ᗮ.starProjection x ∈ P ∧
        -g ((ℝ ∙ u)ᗮ.starProjection x) + t * β ((ℝ ∙ u)ᗮ.starProjection x) ≤ ⟪x, u⟫ ∧
        ⟪x, u⟫ ≤ f ((ℝ ∙ u)ᗮ.starProjection x) + t * β ((ℝ ∙ u)ᗮ.starProjection x)} :=
  (rfl)

@[simp, grind =]
theorem mem_parallelChord_iff {u : E} {P : Set E} {g f β : E → ℝ} {t : ℝ} {x : E} :
    x ∈ parallelChord u P g f β t ↔
      (ℝ ∙ u)ᗮ.starProjection x ∈ P ∧
        -g ((ℝ ∙ u)ᗮ.starProjection x) + t * β ((ℝ ∙ u)ᗮ.starProjection x) ≤ ⟪x, u⟫ ∧
        ⟪x, u⟫ ≤ f ((ℝ ∙ u)ᗮ.starProjection x) + t * β ((ℝ ∙ u)ᗮ.starProjection x) :=
  Iff.rfl

private lemma starProjection_orthogonal_add_inner_smul {u : E} (hu : ‖u‖ = 1) (x : E) :
    (ℝ ∙ u)ᗮ.starProjection x + ⟪x, u⟫ • u = x := by
  have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u) x
  have hspan : (ℝ ∙ u).starProjection x = ⟪x, u⟫ • u := by
    rw [Submodule.starProjection_singleton]; simp [hu, real_inner_comm]
  rw [hspan, add_comm] at hsum; exact hsum

/-- Convexity criterion for `Convex.parallelChord`: if `P` is convex and `g - t • β`, `f + t • β`
are concave on `P`, then `parallelChord u P g f β t` is convex. -/
theorem convex_parallelChord {u : E} {P : Set E} (hP : Convex ℝ P) {g f β : E → ℝ} {t : ℝ}
    (hg : ConcaveOn ℝ P (fun y ↦ g y - t * β y))
    (hf : ConcaveOn ℝ P (fun y ↦ f y + t * β y)) :
    Convex ℝ (parallelChord u P g f β t) := by
  intro x₁ ⟨hx₁P, hx₁lo, hx₁hi⟩ x₂ ⟨hx₂P, hx₂lo, hx₂hi⟩ a b ha hb hab
  set π := (ℝ ∙ u)ᗮ.starProjection
  have hπ : π (a • x₁ + b • x₂) = a • π x₁ + b • π x₂ := by rw [map_add, map_smul, map_smul]
  have hinner : ⟪a • x₁ + b • x₂, u⟫ = a * ⟪x₁, u⟫ + b * ⟪x₂, u⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  refine ⟨hπ ▸ hP hx₁P hx₂P ha hb hab, ?_, ?_⟩
  · have hconc := hg.2 hx₁P hx₂P ha hb hab
    simp only [smul_eq_mul] at hconc; rw [hπ, hinner]
    linarith [mul_le_mul_of_nonneg_left hx₁lo ha, mul_le_mul_of_nonneg_left hx₂lo hb]
  · have hconc := hf.2 hx₁P hx₂P ha hb hab
    simp only [smul_eq_mul] at hconc; rw [hπ, hinner]
    linarith [mul_le_mul_of_nonneg_left hx₁hi ha, mul_le_mul_of_nonneg_left hx₂hi hb]

/-- If `P` is compact and `g, f, β` are continuous on `P`, then the parallel-chord lift
`{(y + s • u, β y) | y ∈ P, -g y ≤ s ≤ f y}` is compact. -/
theorem isCompact_parallelChordLift_of_continuousOn (u : E) {P : Set E} (hPcpt : IsCompact P)
    {g f β : E → ℝ} (hg : ContinuousOn g P) (hf : ContinuousOn f P) (hβ : ContinuousOn β P) :
    IsCompact {p : E × ℝ | ∃ y ∈ P, ∃ s : ℝ, -g y ≤ s ∧ s ≤ f y ∧ p = (y + s • u, β y)} := by
  obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.mp (hPcpt.image_of_continuousOn hg).isBounded
  obtain ⟨Cf, hCf⟩ := isBounded_iff_forall_norm_le.mp (hPcpt.image_of_continuousOn hf).isBounded
  set C : ℝ := max (max Cg Cf) 0
  set B : Set (E × ℝ) := P ×ˢ Icc (-C) C
  have : CompactSpace B := isCompact_iff_compactSpace.mp (hPcpt.prod isCompact_Icc)
  let πP : B → P := fun q ↦ ⟨q.1.1, q.2.1⟩
  have hπP : Continuous πP := continuous_subtype_val.fst.subtype_mk _
  have hWg : IsClosed {q : B | -g q.1.1 ≤ q.1.2} :=
    isClosed_le ((continuousOn_iff_continuous_domRestrict.mp hg).comp hπP).neg
      continuous_subtype_val.snd
  have hWf : IsClosed {q : B | q.1.2 ≤ f q.1.1} :=
    isClosed_le continuous_subtype_val.snd
      ((continuousOn_iff_continuous_domRestrict.mp hf).comp hπP)
  set W : Set (E × ℝ) := Subtype.val '' ({q : B | -g q.1.1 ≤ q.1.2} ∩ {q : B | q.1.2 ≤ f q.1.1})
  have hWcpt : IsCompact W := (hWg.inter hWf).isCompact.image continuous_subtype_val
  have hW_mem : ∀ y s, (y, s) ∈ W ↔
      (y ∈ P ∧ s ∈ Icc (-C) C) ∧ -g y ≤ s ∧ s ≤ f y := fun y s ↦ by
    simp only [W, B, mem_image, mem_inter_iff, mem_ofPred_eq, Subtype.exists, mem_prod]
    constructor
    · rintro ⟨⟨y', s'⟩, hB, ⟨h1, h2⟩, heq⟩
      cases heq
      exact ⟨hB, h1, h2⟩
    · rintro ⟨hB, h1, h2⟩
      exact ⟨(y, s), hB, ⟨h1, h2⟩, rfl⟩
  have himg : {p : E × ℝ | ∃ y ∈ P, ∃ s : ℝ, -g y ≤ s ∧ s ≤ f y ∧ p = (y + s • u, β y)} =
      (fun q : E × ℝ ↦ (q.1 + q.2 • u, β q.1)) '' W := by
    ext p; simp only [mem_ofPred_eq, mem_image, Prod.exists, hW_mem, Set.mem_Icc]
    constructor
    · rintro ⟨y, hyP, s, hslo, hshi, rfl⟩
      have hgy : |g y| ≤ C := (Real.norm_eq_abs _ ▸ hCg _ ⟨y, hyP, rfl⟩).trans
        ((le_max_left Cg Cf).trans (le_max_left _ 0))
      have hfy : |f y| ≤ C := (Real.norm_eq_abs _ ▸ hCf _ ⟨y, hyP, rfl⟩).trans
        ((le_max_right Cg Cf).trans (le_max_left _ 0))
      exact ⟨y, s, ⟨⟨hyP, ⟨by linarith [abs_le.mp hgy], by linarith [abs_le.mp hfy]⟩⟩,
        hslo, hshi⟩, rfl⟩
    · rintro ⟨y, s, ⟨⟨hyP, _⟩, hslo, hshi⟩, rfl⟩
      exact ⟨y, hyP, s, hslo, hshi, rfl⟩
  rw [himg]
  exact hWcpt.image_of_continuousOn
    ((continuousOn_fst.add (continuousOn_snd.smul continuousOn_const)).prodMk
      (hβ.comp continuousOn_fst fun q hq ↦ ((hW_mem q.1 q.2).mp hq).1.1))

/-- **Parallel Chord Realization**: in a finite-dimensional real inner product space, a parallel
chord movement along a unit vector `u` over `P ⊆ u⊥` whose slices `K t` (`t ∈ I`) are convex and
whose lift `{(y + s • u, β y) | y ∈ P, -g y ≤ s ≤ f y}` is compact is a shadow system along `u`. -/
theorem IsShadowSystem.of_parallelChord [FiniteDimensional ℝ E]
    {K : ℝ → Set E} {u : E} (hu : ‖u‖ = 1) {I : Set ℝ}
    {P : Set E} (hP : P ⊆ ((ℝ ∙ u)ᗮ : Set E)) {g f β : E → ℝ}
    (hMcpt : IsCompact {p : E × ℝ | ∃ y ∈ P, ∃ s : ℝ, -g y ≤ s ∧ s ≤ f y ∧ p = (y + s • u, β y)})
    (hKconv : ∀ t ∈ I, Convex ℝ (K t))
    (hK : ∀ t ∈ I, K t = parallelChord u P g f β t) :
    IsShadowSystem K u I := by
  set M₀ : Set (E × ℝ) :=
    {p : E × ℝ | ∃ y ∈ P, ∃ s : ℝ, -g y ≤ s ∧ s ≤ f y ∧ p = (y + s • u, β y)}
  refine ⟨convexHull ℝ M₀, hMcpt.convexHull, convex_convexHull ℝ M₀, fun t ht ↦ ?_⟩
  rw [LinearMap.image_convexHull]
  have himg : shadowProj u t '' M₀ = K t := by
    rw [hK t ht]; ext x; simp only [mem_image, M₀, mem_ofPred_eq, mem_parallelChord_iff]
    constructor
    · rintro ⟨_, ⟨y, hyP, s, hslo, hshi, rfl⟩, rfl⟩
      have hy_orth : y ∈ (ℝ ∙ u)ᗮ := hP hyP
      have hproj : (ℝ ∙ u)ᗮ.starProjection (y + s • u + (t * β y) • u) = y := by
        rw [map_add, map_add, map_smul, map_smul,
          Submodule.starProjection_eq_self_iff.mpr hy_orth,
          Submodule.starProjection_orthogonalComplement_singleton_eq_zero,
          smul_zero, smul_zero, add_zero, add_zero]
      have hinner : ⟪y + s • u + (t * β y) • u, u⟫ = s + t * β y := by
        have hyu : ⟪y, u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy_orth
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu, hyu]; ring
      rw [shadowProj_mk, hproj, hinner]; exact ⟨hyP, by linarith, by linarith⟩
    · rintro ⟨hxP, hxlo, hxhi⟩
      set y := (ℝ ∙ u)ᗮ.starProjection x
      set s := ⟪x, u⟫ - t * β y
      refine ⟨(y + s • u, β y), ⟨y, hxP, s, by linarith, by linarith, rfl⟩, ?_⟩
      rw [shadowProj_mk, add_assoc, ← add_smul, sub_add_cancel]
      exact starProjection_orthogonal_add_inner_smul hu x
  rw [himg, (hKconv t ht).convexHull_eq]

/-- Convenience specialization of `IsShadowSystem.of_parallelChord` when `P` is compact and
`g, f, β` are continuous on `P`. -/
theorem IsShadowSystem.of_parallelChord_continuousOn [FiniteDimensional ℝ E]
    {K : ℝ → Set E} {u : E} (hu : ‖u‖ = 1) {I : Set ℝ}
    {P : Set E} (hP : P ⊆ ((ℝ ∙ u)ᗮ : Set E)) (hPcpt : IsCompact P)
    {g f β : E → ℝ} (hg : ContinuousOn g P) (hf : ContinuousOn f P) (hβ : ContinuousOn β P)
    (hKconv : ∀ t ∈ I, Convex ℝ (K t))
    (hK : ∀ t ∈ I, K t = parallelChord u P g f β t) :
    IsShadowSystem K u I :=
  IsShadowSystem.of_parallelChord hu hP
    (isCompact_parallelChordLift_of_continuousOn u hPcpt hg hf hβ) hKconv hK

/-- **Volume Invariance of Parallel Chord Movements**: along a unit vector `u` over `P ⊆ u⊥`, any
two Lebesgue-measurable slices of `Convex.parallelChord` have identical extended volume. -/
theorem volume_parallelChord_eq [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) {P : Set E} {g f β : E → ℝ} {t t' : ℝ}
    (ht : NullMeasurableSet (parallelChord u P g f β t) volume)
    (ht' : NullMeasurableSet (parallelChord u P g f β t') volume) :
    volume (parallelChord u P g f β t) = volume (parallelChord u P g f β t') := by
  classical
  rw [TauCeti.volume_eq_lintegral_volume_lineSection u hu ht,
    TauCeti.volume_eq_lintegral_volume_lineSection u hu ht']
  congr 1 with y
  have hsec : ∀ τ : ℝ, {s : ℝ | (y : E) + s • u ∈ parallelChord u P g f β τ} =
      if (y : E) ∈ P then Icc (-g y + τ * β y) (f y + τ * β y) else ∅ := fun τ ↦ by
    ext s
    have hproj : (ℝ ∙ u)ᗮ.starProjection ((y : E) + s • u) = (y : E) := by
      rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
        Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    have hinner : ⟪(y : E) + s • u, u⟫ = s := by
      rw [real_inner_comm, TauCeti.inner_add_smul u hu y s]
    rw [mem_ofPred_eq, mem_parallelChord_iff, hproj, hinner]
    by_cases hyP : (y : E) ∈ P <;> simp [hyP]
  rw [hsec t, hsec t']
  by_cases hyP : (y : E) ∈ P
  · simp only [hyP, ↓reduceIte, Real.volume_Icc]; ring_nf
  · simp [hyP]

/-- Real-valued Lebesgue volume invariance of `Convex.parallelChord`. -/
theorem volumeReal_parallelChord_eq [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) {P : Set E} {g f β : E → ℝ} {t t' : ℝ}
    (ht : NullMeasurableSet (parallelChord u P g f β t) volume)
    (ht' : NullMeasurableSet (parallelChord u P g f β t') volume) :
    volume.real (parallelChord u P g f β t) = volume.real (parallelChord u P g f β t') := by
  simp only [Measure.real_def, volume_parallelChord_eq hu ht ht']

end ParallelChord

/-! ### Bianchini–Colesanti closure under Firey $L_p$-addition -/

section BianchiniColesanti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bianchini–Colesanti Closure Theorem**: in a finite-dimensional real inner product space, for
every $p \in [1, \infty]$, if `K` and `L` are shadow systems along `u` on `I` containing the origin
at each `t ∈ I`, then `t ↦ lpMinkowskiSum p (K t) (L t)` is a shadow system along `u` on `I`. -/
theorem IsShadowSystem.lpMinkowskiSum {K L : ℝ → Set E} {u : E} {I : Set ℝ}
    (hK : IsShadowSystem K u I) (hL : IsShadowSystem L u I)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h0K : ∀ t ∈ I, (0 : E) ∈ K t) (h0L : ∀ t ∈ I, (0 : E) ∈ L t) :
    IsShadowSystem (fun t ↦ Convex.lpMinkowskiSum p (K t) (L t)) u I := by
  rcases hp.eq_or_lt with rfl | hp1
  · obtain ⟨M, hMcpt, hMconv, hKM⟩ := hK.add hL
    exact ⟨M, hMcpt, hMconv, fun t ht ↦
      (lpMinkowskiSum_one (hK.isCompact ht) (hK.convex ht) ⟨0, h0K t ht⟩
        (hL.isCompact ht) (hL.convex ht) ⟨0, h0L t ht⟩).trans (hKM t ht)⟩
  · have ⟨M, hMcpt, _, hKM⟩ := hK
    have ⟨N, hNcpt, _, hLN⟩ := hL
    have hconj_enn : p.HolderConjugate (ENNReal.conjExponent p) :=
      ENNReal.HolderConjugate.conjExponent hp1.le
    have hq_lt : ENNReal.conjExponent p < ⊤ :=
      (ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1
    set q : ℝ := (ENNReal.conjExponent p).toReal
    have hpq : p.HolderConjugate (ENNReal.ofReal q) :=
      (ENNReal.ofReal_toReal hq_lt.ne).symm ▸ hconj_enn
    have hq1 : 1 ≤ q := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hq_lt.ne
        (ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p)
    have hinv_nonneg : 0 ≤ 1 / q := by positivity
    set U : Set (E × ℝ) := ⋃ s ∈ Icc (0 : ℝ) 1, ((1 - s) ^ (1 / q) • M + s ^ (1 / q) • N)
    have hU_cpt : IsCompact U := by
      have hU_img : U =
          (fun w : ℝ × (E × ℝ) × (E × ℝ) ↦
            (1 - w.1) ^ (1 / q) • w.2.1 + w.1 ^ (1 / q) • w.2.2) ''
            (Icc (0 : ℝ) 1 ×ˢ (M ×ˢ N)) := by
        ext z; simp only [U, mem_iUnion, mem_add, mem_smul_set, mem_image, mem_prod]
        constructor
        · rintro ⟨s, hs, _, ⟨m, hm, rfl⟩, _, ⟨n, hn, rfl⟩, rfl⟩
          exact ⟨(s, m, n), ⟨hs, ⟨hm, hn⟩⟩, rfl⟩
        · rintro ⟨w, ⟨hs, ⟨hm, hn⟩⟩, rfl⟩
          exact ⟨w.1, hs, _, ⟨w.2.1, hm, rfl⟩, _, ⟨w.2.2, hn, rfl⟩, rfl⟩
      rw [hU_img]
      exact (isCompact_Icc.prod (hMcpt.prod hNcpt)).image
        ((((continuous_const.sub continuous_fst).rpow_const fun _ ↦ Or.inr hinv_nonneg).smul
            (continuous_fst.comp continuous_snd)).add
          ((continuous_fst.rpow_const fun _ ↦ Or.inr hinv_nonneg).smul
            (continuous_snd.comp continuous_snd)))
    refine ⟨convexHull ℝ U, hU_cpt.convexHull, convex_convexHull ℝ U, fun t ht ↦ ?_⟩
    dsimp only; rw [LinearMap.image_convexHull]
    have himg : shadowProj u t '' U = Convex.lpMinkowskiSum p (K t) (L t) := by
      rw [lpMinkowskiSum_eq_biUnion hpq (hK.isCompact ht) (hK.convex ht) (h0K t ht)
        (hL.isCompact ht) (hL.convex ht) (h0L t ht)]
      simp only [U, image_iUnion]
      refine iUnion₂_congr fun s _ ↦ ?_
      rw [hKM t ht, hLN t ht]; ext z; simp only [mem_image, mem_add, mem_smul_set]
      constructor
      · rintro ⟨_, ⟨_, ⟨m, hm, rfl⟩, _, ⟨n, hn, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, _, ⟨_, ⟨n, hn, rfl⟩, rfl⟩,
          by rw [map_add, map_smul, map_smul]⟩
      · rintro ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, _, ⟨_, ⟨n, hn, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(1 - s) ^ (1 / q) • m + s ^ (1 / q) • n,
          ⟨_, ⟨m, hm, rfl⟩, _, ⟨n, hn, rfl⟩, rfl⟩, by rw [map_add, map_smul, map_smul]⟩
    rw [himg, (convex_lpMinkowskiSum p (K t) (L t)).convexHull_eq]

/-- For a shadow system `K` containing the origin on `I`, the $L_p$-difference body family
`t ↦ lpMinkowskiSum p (K t) (-K t)` ($p \ge 1$) is again a shadow system along `u` on `I`. -/
theorem IsShadowSystem.lpMinkowskiSum_neg_right {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (hK : IsShadowSystem K u I) {p : ℝ≥0∞} (hp : 1 ≤ p) (h0K : ∀ t ∈ I, (0 : E) ∈ K t) :
    IsShadowSystem (fun t ↦ Convex.lpMinkowskiSum p (K t) (-K t)) u I :=
  hK.lpMinkowskiSum hK.neg hp h0K fun t ht ↦ by simpa using h0K t ht

/-- Bianchini–Colesanti $L_p$-addition closure stated in terms of `Convex.IsLinearParamSystem`. -/
theorem IsLinearParamSystem.lpMinkowskiSum {K L : ℝ → Set E} {u : E} {I : Set ℝ}
    (hK : IsLinearParamSystem K u I) (hL : IsLinearParamSystem L u I)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h0K : ∀ t ∈ I, (0 : E) ∈ K t) (h0L : ∀ t ∈ I, (0 : E) ∈ L t) :
    IsLinearParamSystem (fun t ↦ Convex.lpMinkowskiSum p (K t) (L t)) u I :=
  isLinearParamSystem_iff_isShadowSystem.mpr
    ((isLinearParamSystem_iff_isShadowSystem.mp hK).lpMinkowskiSum
      (isLinearParamSystem_iff_isShadowSystem.mp hL) hp h0K h0L)

end BianchiniColesanti

/-! ### Rogers–Shephard chord-length and volume convexity -/

section ChordLengthConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Rogers–Shephard Chord-Length Convexity**: for a unit vector `u ∈ E`, a compact convex lift
`M ⊆ E × ℝ`, and any `y ∈ (ℝ ∙ u)ᗮ`, the chord length
`t ↦ volume.real {s : ℝ | (y : E) + s • u ∈ shadowProj u t '' M}` is convex on `Set.univ`. -/
theorem convexOn_chordLength_shadowSystem {u : E} (hu : ‖u‖ = 1) {M : Set (E × ℝ)}
    (hMcpt : IsCompact M) (hMconv : Convex ℝ M) (y : (ℝ ∙ u)ᗮ) :
    ConvexOn ℝ univ (fun t : ℝ ↦ volume.real {s : ℝ | (y : E) + s • u ∈ shadowProj u t '' M}) := by
  set S : Set (ℝ × ℝ) := {q : ℝ × ℝ | ((y : E) + q.1 • u, q.2) ∈ M}
  have hiso : Isometry (fun q : ℝ × ℝ ↦ ((y : E) + q.1 • u, q.2)) :=
    Isometry.of_dist_eq fun q₁ q₂ ↦ by
      simp only [Prod.dist_eq, dist_add_left, Real.dist_eq]
      rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hScpt : IsCompact S := hiso.isClosedEmbedding.isCompact_preimage hMcpt
  have hSconv : Convex ℝ S := fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
    change ((y : E) + (a * q₁.1 + b * q₂.1) • u, a * q₁.2 + b * q₂.2) ∈ M
    have heq : ((y : E) + (a * q₁.1 + b * q₂.1) • u, a * q₁.2 + b * q₂.2) =
        a • ((y : E) + q₁.1 • u, q₁.2) + b • ((y : E) + q₂.1 • u, q₂.2) := by
      ext1
      · change (y : E) + (a * q₁.1 + b * q₂.1) • u =
            a • ((y : E) + q₁.1 • u) + b • ((y : E) + q₂.1 • u)
        rw [smul_add, smul_add, smul_smul, smul_smul]
        conv_lhs => rw [← one_smul ℝ (y : E), ← hab, add_smul, add_smul]
        abel
      · rfl
    exact heq ▸ hMconv hq₁ hq₂ ha hb hab
  let φ (t : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + t • LinearMap.snd ℝ ℝ ℝ
  have hchord : ∀ t : ℝ, {s : ℝ | (y : E) + s • u ∈ shadowProj u t '' M} = φ t '' S := fun t ↦ by
    ext s
    simp only [mem_ofPred_eq, mem_image, shadowProj_apply, S, φ, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, Prod.exists]
    constructor
    · rintro ⟨x, r, hxr, hxs⟩
      refine ⟨s - t * r, r, ?_, sub_add_cancel s (t * r)⟩
      rwa [show (y : E) + (s - t * r) • u = x by
        rw [sub_smul, ← add_sub_assoc, sub_eq_iff_eq_add]; exact hxs.symm]
    · rintro ⟨a, r, har, rfl⟩
      exact ⟨(y : E) + a • u, r, har, by rw [add_smul, add_assoc]⟩
  by_cases hSne : S.Nonempty
  · have hIcc : ∀ t : ℝ, ∃ m M' : ℝ, m ≤ M' ∧ φ t '' S = Icc m M' ∧
        volume.real (φ t '' S) = M' - m := fun t ↦ by
      have hcpt_t : IsCompact (φ t '' S) :=
        hScpt.image (continuous_fst.add (continuous_const.mul continuous_snd))
      have hconv_t : Convex ℝ (φ t '' S) := hSconv.linear_image (φ t)
      have hne_t : (φ t '' S).Nonempty := hSne.image (φ t)
      obtain ⟨m, hm, hm_min⟩ := hcpt_t.exists_isLeast hne_t
      obtain ⟨M', hM', hM'_max⟩ := hcpt_t.exists_isGreatest hne_t
      have hle : m ≤ M' := hm_min hM'
      have heq : φ t '' S = Icc m M' :=
        Subset.antisymm (fun _ hz ↦ ⟨hm_min hz, hM'_max hz⟩)
          ((hconv_t.isConnected hne_t).Icc_subset hm hM')
      exact ⟨m, M', hle, heq, by rw [heq, Real.volume_real_Icc_of_le hle]⟩
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, hchord]
    obtain ⟨m₁, M₁, _, hI₁, hvol₁⟩ := hIcc t₁
    obtain ⟨m₂, M₂, _, hI₂, hvol₂⟩ := hIcc t₂
    obtain ⟨m, M', hle, hI, hvol⟩ := hIcc (a * t₁ + b * t₂)
    obtain ⟨qlo, hqloS, hqlo⟩ := hI ▸ Set.left_mem_Icc.mpr hle
    obtain ⟨qhi, hqhiS, hqhi⟩ := hI ▸ Set.right_mem_Icc.mpr hle
    have h₁lo : m₁ ≤ φ t₁ qlo := (Set.mem_Icc.mp (hI₁ ▸ mem_image_of_mem (φ t₁) hqloS)).1
    have h₁hi : φ t₁ qhi ≤ M₁ := (Set.mem_Icc.mp (hI₁ ▸ mem_image_of_mem (φ t₁) hqhiS)).2
    have h₂lo : m₂ ≤ φ t₂ qlo := (Set.mem_Icc.mp (hI₂ ▸ mem_image_of_mem (φ t₂) hqloS)).1
    have h₂hi : φ t₂ qhi ≤ M₂ := (Set.mem_Icc.mp (hI₂ ▸ mem_image_of_mem (φ t₂) hqhiS)).2
    have hlin : ∀ q : ℝ × ℝ, φ (a * t₁ + b * t₂) q = a * φ t₁ q + b * φ t₂ q := fun q ↦ by
      simp only [φ, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.smul_apply,
        LinearMap.snd_apply, smul_eq_mul]
      calc q.1 + (a * t₁ + b * t₂) * q.2
          = (a + b) * q.1 + (a * t₁ + b * t₂) * q.2 := by rw [hab, one_mul]
        _ = a * (q.1 + t₁ * q.2) + b * (q.1 + t₂ * q.2) := by ring
    rw [hvol, hvol₁, hvol₂, ← hqhi, ← hqlo, hlin qhi, hlin qlo]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub h₁hi h₁lo) ha,
      mul_le_mul_of_nonneg_left (sub_le_sub h₂hi h₂lo) hb]
  · rw [not_nonempty_iff_eq_empty] at hSne
    have hzero : (fun t : ℝ ↦ volume.real {s : ℝ | (y : E) + s • u ∈ shadowProj u t '' M}) =
        fun _ ↦ 0 := by
      ext t; rw [hchord t, hSne]; simp
    rw [hzero]; exact convexOn_const 0 convex_univ

/-- Parallel chord-length convexity along a shadow system `K` on a convex parameter set `I`. -/
theorem IsShadowSystem.convexOn_chordLength {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (hK : IsShadowSystem K u I) (hu : ‖u‖ = 1) (hIconv : Convex ℝ I) (y : (ℝ ∙ u)ᗮ) :
    ConvexOn ℝ I (fun t : ℝ ↦ volume.real {s : ℝ | (y : E) + s • u ∈ K t}) := by
  obtain ⟨M, hMcpt, hMconv, hKM⟩ := hK
  refine ((convexOn_chordLength_shadowSystem hu hMcpt hMconv y).subset
    (subset_univ I) hIconv).congr fun t ht ↦ ?_
  rw [hKM t ht]

/-- Planar vertical chord-length convexity: for a shadow system `K` on `EuclideanSpace ℝ (Fin 2)`
along `e₂ = EuclideanSpace.single 1 1` over a convex set `I`, the vertical chord length
`t ↦ volume.real {s : ℝ | WithLp.toLp 2 ![z, s] ∈ K t}` is convex on `I` for every `z : ℝ`. -/
theorem IsShadowSystem.convexOn_chordLength_euclideanFinTwo_snd
    {K : ℝ → Set (EuclideanSpace ℝ (Fin 2))} {I : Set ℝ}
    (hK : IsShadowSystem K (EuclideanSpace.single 1 1) I) (hIconv : Convex ℝ I) (z : ℝ) :
    ConvexOn ℝ I (fun t : ℝ ↦ volume.real {s : ℝ | WithLp.toLp 2 ![z, s] ∈ K t}) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hy_orth : z • e₀ ∈ (ℝ ∙ e₁)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_smul_left]
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  refine (hK.convexOn_chordLength he₁ hIconv ⟨z • e₀, hy_orth⟩).congr fun t _ ↦ ?_
  refine congrArg volume.real ?_
  ext s
  have hvec : (z • e₀ + s • e₁ : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![z, s] := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  simp only [mem_ofPred_eq, ← hvec]
  rfl

end ChordLengthConvexity

section VolumeConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma convexOn_volumeReal_shadowSystem_unit {u : E} (hu : ‖u‖ = 1) {M : Set (E × ℝ)}
    (hMcpt : IsCompact M) (hMconv : Convex ℝ M) :
    ConvexOn ℝ univ (fun t : ℝ ↦ volume.real (shadowProj u t '' M)) := by
  set K : ℝ → Set E := fun t ↦ shadowProj u t '' M
  have hKcpt : ∀ t : ℝ, IsCompact (K t) := fun t ↦ hMcpt.image (continuous_shadowProj u t)
  have hKmeas : ∀ t : ℝ, NullMeasurableSet (K t) volume := fun t ↦
    (hKcpt t).isClosed.measurableSet.nullMeasurableSet
  have hsec_lt : ∀ (t : ℝ) (y : (ℝ ∙ u)ᗮ), volume {s : ℝ | (y : E) + s • u ∈ K t} < ∞ :=
    fun t y ↦ by
      have hiso : Isometry (fun s : ℝ ↦ (y : E) + s • u) := Isometry.of_dist_eq fun s₁ s₂ ↦ by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one,
          Real.norm_eq_abs, Real.dist_eq]
      exact (hiso.isClosedEmbedding.isCompact_preimage (hKcpt t)).measure_lt_top
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set t := a * t₁ + b * t₂
  have hle_enn : volume (K t) ≤
      ENNReal.ofReal a * volume (K t₁) + ENNReal.ofReal b * volume (K t₂) := by
    rw [TauCeti.volume_eq_lintegral_volume_lineSection u hu (hKmeas t),
      TauCeti.volume_eq_lintegral_volume_lineSection u hu (hKmeas t₁),
      TauCeti.volume_eq_lintegral_volume_lineSection u hu (hKmeas t₂),
      ← lintegral_const_mul'' _ (TauCeti.aemeasurable_volume_lineSection u hu (hKmeas t₁)),
      ← lintegral_const_mul'' _ (TauCeti.aemeasurable_volume_lineSection u hu (hKmeas t₂)),
      ← lintegral_add_left'
        ((TauCeti.aemeasurable_volume_lineSection u hu (hKmeas t₁)).const_mul _)]
    refine lintegral_mono fun y ↦ ?_
    have hconv_y := (convexOn_chordLength_shadowSystem hu hMcpt hMconv y).2
      (mem_univ t₁) (mem_univ t₂) ha hb hab
    simp only [smul_eq_mul] at hconv_y
    rw [← ENNReal.ofReal_toReal (hsec_lt t y).ne, ← ENNReal.ofReal_toReal (hsec_lt t₁ y).ne,
      ← ENNReal.ofReal_toReal (hsec_lt t₂ y).ne, ← Measure.real_def, ← Measure.real_def,
      ← Measure.real_def, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha measureReal_nonneg) (mul_nonneg hb measureReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal hconv_y
  have hfin₁ : ENNReal.ofReal a * volume (K t₁) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hKcpt t₁).measure_lt_top.ne
  have hfin₂ : ENNReal.ofReal b * volume (K t₂) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hKcpt t₂).measure_lt_top.ne
  have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩) hle_enn
  simpa only [Measure.real_def, ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] using hmono

/-- **Rogers–Shephard Volume Convexity**: in a finite-dimensional real inner product space, for any
direction `u ∈ E` and compact convex lift `M ⊆ E × ℝ`, `t ↦ volume.real (shadowProj u t '' M)` is
convex on `Set.univ`. -/
theorem convexOn_volumeReal_shadowSystem (u : E) {M : Set (E × ℝ)}
    (hMcpt : IsCompact M) (hMconv : Convex ℝ M) :
    ConvexOn ℝ univ (fun t : ℝ ↦ volume.real (shadowProj u t '' M)) := by
  by_cases hu : u = 0
  · subst hu
    have hconst : (fun t : ℝ ↦ volume.real (shadowProj (0 : E) t '' M)) =
        fun _ ↦ volume.real (LinearMap.fst ℝ E ℝ '' M) := by
      ext t; rw [shadowProj_zero_left]
    rw [hconst]; exact convexOn_const _ convex_univ
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    let L : (E × ℝ) →ₗ[ℝ] (E × ℝ) :=
      { toFun := fun p ↦ (p.1, ‖u‖ * p.2)
        map_add' := fun p q ↦ by ext <;> simp [mul_add]
        map_smul' := fun a p ↦ by ext <;> simp [mul_left_comm] }
    have hLcpt : IsCompact (L '' M) :=
      hMcpt.image (continuous_fst.prodMk (continuous_const.mul continuous_snd))
    refine (convexOn_volumeReal_shadowSystem_unit he hLcpt (hMconv.linear_image L)).congr
      fun t _ ↦ ?_
    refine congrArg volume.real ?_
    rw [← image_comp]
    congr 1; ext ⟨x, r⟩
    simp only [Function.comp_apply, shadowProj_apply, L, LinearMap.coe_mk, AddHom.coe_mk, e,
      smul_smul]
    congr 2
    field_simp [hn.ne']

/-- **Rogers–Shephard Volume Convexity for `IsShadowSystem`**: the volume `t ↦ volume.real (K t)`
of any shadow system `K` on a convex set `I ⊆ ℝ` is convex on `I`. -/
theorem IsShadowSystem.convexOn_volumeReal {K : ℝ → Set E} {u : E} {I : Set ℝ}
    (hK : IsShadowSystem K u I) (hIconv : Convex ℝ I) :
    ConvexOn ℝ I (fun t : ℝ ↦ volume.real (K t)) := by
  obtain ⟨M, hMcpt, hMconv, hKM⟩ := hK
  refine ((convexOn_volumeReal_shadowSystem u hMcpt hMconv).subset
    (subset_univ I) hIconv).congr fun t ht ↦ ?_
  rw [hKM t ht]

end VolumeConvexity

/-! ### Planar and sharpness witnesses -/

section Witnesses

private lemma volumeReal_euclideanFinTwo_rect (A B : Set ℝ) :
    volume.real {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ A ∧ x 1 ∈ B} =
      volume.real A * volume.real B := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ A ∧ x 1 ∈ B} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.pi univ ![A, B]) := by
    ext x; simp [Fin.forall_fin_two]
  rw [Measure.real_def, hpre, hmp.measure_preimage_equiv, MeasureTheory.volume_pi_pi,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]

/-- Planar shearing rectangle witness on `EuclideanSpace ℝ (Fin 2)` along `e₂ = (0, 1)`:
$Q_t = \{(x_0, x_1) \mid x_0 \in [0, 1],\; -1 + t x_0 \le x_1 \le 1 + t x_0\}$ is a non-constant
shadow system on `[-1, 1]` containing `0` with constant area `2`, and for every $p \in [1, \infty]$
the $L_p$-difference family $t \mapsto Q_t +_p (-Q_t)$ is a shadow system with convex area. -/
theorem shearingRectangleShadow_euclideanFinTwo :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Q : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦
      {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ -1 + t * x 0 ≤ x 1 ∧ x 1 ≤ 1 + t * x 0}
    IsShadowSystem Q e₁ (Icc (-1 : ℝ) 1) ∧
      Q 1 ≠ Q 0 ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, volume.real (Q t) = 2) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p →
        IsShadowSystem (fun t ↦ lpMinkowskiSum p (Q t) (-Q t)) e₁ (Icc (-1 : ℝ) 1) ∧
          ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun t ↦ volume.real (lpMinkowskiSum p (Q t) (-Q t)))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Q : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦
    {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ -1 + t * x 0 ≤ x 1 ∧ x 1 ≤ 1 + t * x 0}
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀_orth : e₀ ∈ (ℝ ∙ e₁)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  set P : Set (EuclideanSpace ℝ (Fin 2)) := (fun r : ℝ ↦ r • e₀) '' Icc (0 : ℝ) 1
  have hP_orth : P ⊆ ((ℝ ∙ e₁)ᗮ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨r, _, rfl⟩; exact Submodule.smul_mem _ r he₀_orth
  have hPcpt : IsCompact P := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hproj_fst : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((ℝ ∙ e₁)ᗮ.starProjection x) 0 = x 0 ∧
        ((ℝ ∙ e₁)ᗮ.starProjection x ∈ P ↔ x 0 ∈ Icc (0 : ℝ) 1) := fun x ↦ by
    have hdecomp : x = x 0 • e₀ + x 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    have hπ : (ℝ ∙ e₁)ᗮ.starProjection x = x 0 • e₀ := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr he₀_orth,
        Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    rw [hπ]
    refine ⟨by simp [e₀], ?_⟩
    simp only [P, mem_image]
    exact ⟨fun ⟨r, hr, hre⟩ ↦ by
        have h0 : r = x 0 := by
          simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hre
        exact h0 ▸ hr,
      fun hx0 ↦ ⟨x 0, hx0, rfl⟩⟩
  have hQ_eq : ∀ t : ℝ, Q t = parallelChord e₁ P (fun _ ↦ 1) (fun _ ↦ 1) (fun y ↦ y 0) t := by
    intro t; ext x
    obtain ⟨h0, hmem⟩ := hproj_fst x
    have hinner : ⟪x, e₁⟫ = x 1 := by simp [e₁, EuclideanSpace.inner_single_right]
    simp only [Q, mem_ofPred_eq, mem_parallelChord_iff, hmem, h0, hinner]
  have hPconv : Convex ℝ P := (convex_Icc (0 : ℝ) 1).linear_image (LinearMap.id.smulRight e₀)
  have hQconv : ∀ t : ℝ, Convex ℝ (Q t) := fun t ↦ by
    rw [hQ_eq t]
    exact convex_parallelChord hPconv
      ⟨hPconv, fun y₁ _ y₂ _ a b ha hb hab ↦ by
        simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
        linarith [show (a + b) * (1 : ℝ) = 1 by rw [hab, one_mul]]⟩
      ⟨hPconv, fun y₁ _ y₂ _ a b ha hb hab ↦ by
        simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
        linarith [show (a + b) * (1 : ℝ) = 1 by rw [hab, one_mul]]⟩
  have hQshadow : IsShadowSystem Q e₁ (Icc (-1 : ℝ) 1) :=
    IsShadowSystem.of_parallelChord_continuousOn he₁ hP_orth hPcpt
      continuousOn_const continuousOn_const (EuclideanSpace.proj 0).continuous.continuousOn
      (fun t _ ↦ hQconv t) (fun t _ ↦ hQ_eq t)
  have hQne : Q 1 ≠ Q 0 := by
    intro heq
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    have hw1 : w ∈ Q 1 := by simp [Q, w]; norm_num
    have hw0 : w ∉ Q 0 := by simp [Q, w]
    exact hw0 (heq ▸ hw1)
  have hQvol : ∀ t ∈ Icc (-1 : ℝ) 1, volume.real (Q t) = 2 := by
    intro t ht
    have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have hmeas_t : NullMeasurableSet (parallelChord e₁ P (fun _ ↦ 1) (fun _ ↦ 1) (fun y ↦ y 0) t)
        volume := hQ_eq t ▸ (hQshadow.isCompact ht).isClosed.measurableSet.nullMeasurableSet
    have hmeas_0 : NullMeasurableSet (parallelChord e₁ P (fun _ ↦ 1) (fun _ ↦ 1) (fun y ↦ y 0) 0)
        volume := hQ_eq 0 ▸ (hQshadow.isCompact h0mem).isClosed.measurableSet.nullMeasurableSet
    rw [hQ_eq t, volumeReal_parallelChord_eq he₁ hmeas_t hmeas_0, ← hQ_eq 0]
    have hQ0 : Q 0 =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1} := by
      ext x; simp only [Q, mem_ofPred_eq, Set.mem_Icc]
      constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, by linarith, by linarith⟩
    rw [hQ0, volumeReal_euclideanFinTwo_rect, Real.volume_real_Icc_of_le zero_le_one,
      Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have h0Q : ∀ t ∈ Icc (-1 : ℝ) 1, (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q t := fun _ _ ↦ by simp [Q]
  refine ⟨hQshadow, hQne, hQvol, fun p hp ↦ ?_⟩
  have hlp := hQshadow.lpMinkowskiSum_neg_right hp h0Q
  exact ⟨hlp, hlp.convexOn_volumeReal (convex_Icc (-1) 1)⟩

/-- Planar non-constant and strictly convex volume witness: on `EuclideanSpace ℝ (Fin 2)` along
`e₂ = (0, 1)`, the linear parameter system $S_t = \mathrm{conv}\{(x_0, (1 + t) x_1) \mid
x \in [0, 1]^2\}$ satisfies `volume.real (S t) = |1 + t|`, witnessing both non-constant volume and
strict midpoint convexity at `t = -1`. -/
theorem expandingSquareShadow_volumeReal_euclideanFinTwo :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1}
    let S : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := linearParamSystem A (fun x ↦ x 1) e₁
    IsShadowSystem S e₁ univ ∧
      (∀ t : ℝ, volume.real (S t) = |1 + t|) ∧
      volume.real (S 0) < volume.real (S 1) ∧
      volume.real (S (-1)) <
        (1 / 2 : ℝ) * volume.real (S (-2)) + (1 / 2 : ℝ) * volume.real (S 0) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1}
  let S : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := linearParamSystem A (fun x ↦ x 1) e₁
  have hAclosed : IsClosed A :=
    (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
  have hAbdd : IsBounded A := isBounded_iff_forall_norm_le.mpr ⟨2, fun x ⟨hx0, hx1⟩ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (x 0) ^ 2 ≤ 1 := by nlinarith [hx0.1, hx0.2]
    have h1 : (x 1) ^ 2 ≤ 1 := by nlinarith [hx1.1, hx1.2]
    calc Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
        = Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by simp
      _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)⟩
  have hAcpt : IsCompact A := Metric.isCompact_of_isClosed_isBounded hAclosed hAbdd
  have hSshadow : IsShadowSystem S e₁ univ :=
    isShadowSystem_linearParamSystem hAcpt (EuclideanSpace.proj 1).continuous.continuousOn e₁ univ
  have hS_rect : ∀ t : ℝ, S t =
      {y : EuclideanSpace ℝ (Fin 2) |
        y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc (min 0 (1 + t)) (max 0 (1 + t))} := by
    intro t
    have himg_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z + (t * z 1) • e₁) '' A =
        {y : EuclideanSpace ℝ (Fin 2) |
          y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc (min 0 (1 + t)) (max 0 (1 + t))} := by
      ext y; simp only [mem_image, A, mem_ofPred_eq]
      constructor
      · rintro ⟨z, ⟨⟨hz0lo, hz0hi⟩, ⟨hz1lo, hz1hi⟩⟩, rfl⟩
        have hy0 : (z + (t * z 1) • e₁) 0 = z 0 := by simp [e₁]
        have hy1 : (z + (t * z 1) • e₁) 1 = (1 + t) * z 1 := by simp [e₁]; ring
        rw [hy0, hy1]; refine ⟨⟨hz0lo, hz0hi⟩, ?_⟩
        rcases le_total 0 (1 + t) with hpos | hneg
        · rw [min_eq_left hpos, max_eq_right hpos]; exact ⟨mul_nonneg hpos hz1lo, by nlinarith⟩
        · rw [min_eq_right hneg, max_eq_left hneg]
          exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg hneg hz1lo⟩
      · rintro ⟨hy0, hy1⟩
        rcases lt_trichotomy (1 + t) 0 with hlt | heq0 | hgt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hy1
          refine ⟨WithLp.toLp 2 ![y 0, y 1 / (1 + t)],
            ⟨hy0, div_nonneg_of_nonpos hy1.2 hlt.le, (div_le_one_of_neg hlt).mpr hy1.1⟩, ?_⟩
          ext i; fin_cases i
          · simp [Fin.zero_eta, e₁]
          · simp [Fin.mk_one, e₁]; field_simp [hlt.ne]
        · rw [heq0, min_self, max_self, Set.Icc_self, mem_singleton_iff] at hy1
          have ht1 : t = -1 := by linarith
          refine ⟨WithLp.toLp 2 ![y 0, 0], ⟨hy0, le_rfl, zero_le_one⟩, ?_⟩
          ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, e₁, hy1, ht1]
        · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hy1
          refine ⟨WithLp.toLp 2 ![y 0, y 1 / (1 + t)],
            ⟨hy0, div_nonneg hy1.1 hgt.le, (div_le_one hgt).mpr hy1.2⟩, ?_⟩
          ext i; fin_cases i
          · simp [Fin.zero_eta, e₁]
          · simp [Fin.mk_one, e₁]; field_simp [hgt.ne']
    have hrect_conv : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) |
        y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc (min 0 (1 + t)) (max 0 (1 + t))} :=
      ((convex_Icc (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
        ((convex_Icc (min 0 (1 + t)) (max 0 (1 + t))).linear_preimage
          (EuclideanSpace.proj 1).toLinearMap)
    change convexHull ℝ ((fun z ↦ z + (t * z 1) • e₁) '' A) = _
    rw [himg_eq, hrect_conv.convexHull_eq]
  have hSvol : ∀ t : ℝ, volume.real (S t) = |1 + t| := fun t ↦ by
    rw [hS_rect t, volumeReal_euclideanFinTwo_rect, Real.volume_real_Icc_of_le zero_le_one,
      Real.volume_real_Icc_of_le (min_le_max (a := (0 : ℝ)) (b := 1 + t)), sub_zero, one_mul]
    rcases le_total 0 (1 + t) with hpos | hneg
    · rw [max_eq_right hpos, min_eq_left hpos, sub_zero, abs_of_nonneg hpos]
    · rw [max_eq_left hneg, min_eq_right hneg, zero_sub, abs_of_nonpos hneg]
  refine ⟨hSshadow, hSvol, ?_, ?_⟩
  · rw [hSvol 0, hSvol 1]; norm_num
  · rw [hSvol (-1), hSvol (-2), hSvol 0]; norm_num

/-- Sharpness of lift convexity in `Convex.convexOn_volumeReal_shadowSystem`: on `ℝ` along `u = 1`,
the compact non-convex lift $M = ([0, 1] \times \{-1\}) \cup ([0, 1] \times \{1\})$ refutes
convexity of `t ↦ volume.real (shadowProj 1 t '' M)`. -/
theorem not_convexOn_volumeReal_of_nonconvex_lift_real :
    let M : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ {(-1 : ℝ)}) ∪ (Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)})
    IsCompact M ∧ ¬ Convex ℝ M ∧
      ¬ ConvexOn ℝ univ (fun t : ℝ ↦ volume.real (shadowProj (1 : ℝ) t '' M)) := by
  let M : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ {(-1 : ℝ)}) ∪ (Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)})
  have hMcpt : IsCompact M :=
    (isCompact_Icc.prod isCompact_singleton).union (isCompact_Icc.prod isCompact_singleton)
  have hMnotconv : ¬ Convex ℝ M := fun hconv ↦ by
    have hp₁ : ((0 : ℝ), (-1 : ℝ)) ∈ M := Or.inl ⟨Set.left_mem_Icc.mpr zero_le_one, rfl⟩
    have hp₂ : ((0 : ℝ), (1 : ℝ)) ∈ M := Or.inr ⟨Set.left_mem_Icc.mpr zero_le_one, rfl⟩
    have hmid := hconv hp₁ hp₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • ((0 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) =
        (0, 0) := by ext <;> simp
    rw [hmid_eq] at hmid
    rcases hmid with ⟨_, h01⟩ | ⟨_, h01⟩ <;> norm_num at h01
  have himg_M : ∀ t : ℝ, shadowProj (1 : ℝ) t '' M = Icc (-t) (1 - t) ∪ Icc t (1 + t) := fun t ↦ by
    ext x
    simp only [M, image_union, mem_union, mem_image, mem_prod, mem_singleton_iff, Prod.exists,
      Set.mem_Icc, shadowProj_mk, smul_eq_mul, mul_one]
    constructor
    · rintro (⟨s, r, ⟨⟨hs0, hs1⟩, rfl⟩, rfl⟩ | ⟨s, r, ⟨⟨hs0, hs1⟩, rfl⟩, rfl⟩)
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
      · exact Or.inl ⟨x + t, -1, ⟨⟨by linarith, by linarith⟩, rfl⟩, by ring⟩
      · exact Or.inr ⟨x - t, 1, ⟨⟨by linarith, by linarith⟩, rfl⟩, by ring⟩
  have hvol0 : volume.real (shadowProj (1 : ℝ) 0 '' M) = 1 := by
    rw [himg_M 0, neg_zero, sub_zero, add_zero, union_self, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  have hvol_half : volume.real (shadowProj (1 : ℝ) (1 / 2) '' M) = 2 := by
    have hunion : Icc (-(1 / 2 : ℝ)) (1 - 1 / 2) ∪ Icc (1 / 2 : ℝ) (1 + 1 / 2) =
        Icc (-1 / 2 : ℝ) (3 / 2) := by
      ext s; simp only [mem_union, Set.mem_Icc]
      exact ⟨fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith,
        fun ⟨h1, h2⟩ ↦ by
          rcases le_total s (1 / 2) with hs | hs
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨hs, by linarith⟩⟩
    rw [himg_M (1 / 2), hunion, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hvol1 : volume.real (shadowProj (1 : ℝ) 1 '' M) = 2 := by
    have hdisj : Disjoint (Icc (-1 : ℝ) (1 - 1)) (Icc (1 : ℝ) (1 + 1)) :=
      disjoint_left.mpr fun s hs1 hs2 ↦ by
        linarith [(Set.mem_Icc.mp hs1).2, (Set.mem_Icc.mp hs2).1]
    rw [himg_M 1, Measure.real_def, measure_union hdisj measurableSet_Icc,
      ENNReal.toReal_add measure_Icc_lt_top.ne measure_Icc_lt_top.ne, ← Measure.real_def,
      ← Measure.real_def, Real.volume_real_Icc_of_le (by norm_num),
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  refine ⟨hMcpt, hMnotconv, fun hconv ↦ ?_⟩
  have hineq := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hineq
  rw [hvol_half, hvol0, hvol1] at hineq
  linarith

end Witnesses

end Convex
