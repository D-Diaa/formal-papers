module

public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Analysis.CStarAlgebra.Action.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Regular

import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Proper Group Actions, Translation on $C_0(X, \mathbb{C})$, and Cutoff Projections

This module constructs the point-norm continuous translation action of a locally compact group $G$
on $C_0(X, \mathbb{C})$, establishes compact support and Bochner integrability of orbit slices
under proper actions, defines proper cutoff functions $c \in C_c(X, \mathbb{R})$ and the
Baum–Connes–Valette cross-kernels $v_{c_1, c_2} \in C_c(G, C_0(X, \mathbb{C}))$ and cutoff
projections $p_c = v_{c, c}$ in the twisted convolution $*$-algebra, and proves their partial
isometry calculus, Murray–von Neumann equivalence, and descent to both full and concrete regular
crossed products.

## Main declarations

- `PaperLib.ZeroAtInftyContinuousMap.liftZeroAtInftyStarAlgEquiv`,
  `PaperLib.CStarAction.ofZeroAtInfty`,
  `PaperLib.CStarAction.ofZeroAtInfty_eq_conjugate_ofMulAction`: point-norm continuous translation
  action $(\alpha_g f)(x) = f(g^{-1} \cdot x)$ on $C_0(X, \mathbb{C})$ and compatibility with
  `TauCeti.CStarAction.ofMulAction` on compact spaces.
- `PaperLib.ProperSMul.hasCompactSupport_smul_inv_const`,
  `PaperLib.ProperSMul.integrable_smul_inv_const`,
  `PaperLib.ProperSMul.IsProperCutoff`, `PaperLib.ProperSMul.isProperCutoff_iff`: compact support
  and Bochner integrability of orbit slices $g \mapsto h(g^{-1} \cdot x)$ and the proper cutoff
  predicate $\int_G c(g^{-1} \cdot x)\,d\mu(g) = 1$.
- `PaperLib.CStarAction.crossKernel`, `PaperLib.CStarAction.cutoffProjection`,
  `PaperLib.CStarAction.star_crossKernel`, `PaperLib.CStarAction.crossKernel_mul_crossKernel`,
  `PaperLib.CStarAction.isStarProjection_cutoffProjection`,
  `PaperLib.CStarAction.isPartialIsometry_crossKernel`,
  `PaperLib.CStarAction.murrayVonNeumannEquiv_cutoffProjection`: Baum–Connes–Valette cross-kernels
  and cutoff projections in `ConvolutionAlgebra (ofZeroAtInfty G X) μ`, their $*$-algebraic
  calculus, partial-isometry structure, and Murray–von Neumann equivalence.
- `PaperLib.CStarAction.fullCutoffProjection`, `PaperLib.CStarAction.fullCrossKernel`,
  `PaperLib.CStarAction.regularCutoffProjection`, `PaperLib.CStarAction.regularCrossKernel`:
  descent of cutoff projections, cross-kernels, and Murray–von Neumann equivalence to full and
  concrete regular crossed products.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti
open scoped CompactlySupported CStarAlgebra NNReal Pointwise ZeroAtInfty

namespace PaperLib

/-! ### Compact-Space Equivalence $C(X, \mathbb{C}) \simeq_{\star} C_0(X, \mathbb{C})$ -/

namespace ZeroAtInftyContinuousMap

section CompactEquiv

variable (X : Type*) [TopologicalSpace X] [CompactSpace X]

/-- On a compact space $X$, every continuous complex-valued function vanishes at infinity, giving
a canonical $\mathbb{C}$-linear $*$-algebra equivalence $C(X, \mathbb{C}) \simeq_{\star}
C_0(X, \mathbb{C})$. -/
def liftZeroAtInftyStarAlgEquiv : C(X, ℂ) ≃⋆ₐ[ℂ] C₀(X, ℂ) where
  __ := _root_.ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

lemma liftZeroAtInftyStarAlgEquiv_def :
    liftZeroAtInftyStarAlgEquiv X =
      { __ := _root_.ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_star' := fun _ ↦ rfl } := by rfl

@[simp, grind =]
lemma liftZeroAtInftyStarAlgEquiv_apply_apply (f : C(X, ℂ)) (x : X) :
    liftZeroAtInftyStarAlgEquiv X f x = f x := by rfl

@[simp, grind =]
lemma liftZeroAtInftyStarAlgEquiv_symm_apply_apply (f : C₀(X, ℂ)) (x : X) :
    (liftZeroAtInftyStarAlgEquiv X).symm f x = f x := by rfl

end CompactEquiv

end ZeroAtInftyContinuousMap

/-! ### Point-Norm Continuous Translation Action on $C_0(X, \mathbb{C})$ -/

namespace CStarAction

open TauCeti.CStarAction

section TranslationZeroAtInfty

variable (G X : Type*) [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Translation $(g \cdot f)(x) = f(g^{-1} \cdot x)$ as an isometric $*$-automorphism of
$C_0(X, \mathbb{C})$ via precomposition with the homeomorphism $x \mapsto g^{-1} \cdot x$. -/
private def smulZeroAtInftyStarAlgEquiv (g : G) : C₀(X, ℂ) ≃⋆ₐ[ℂ] C₀(X, ℂ) where
  toFun f := f.comp (Homeomorph.smul g⁻¹).toCocompactMap
  invFun f := f.comp (Homeomorph.smul g).toCocompactMap
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

variable [IsTopologicalGroup G]

private lemma continuous_orbit_smulZeroAtInfty [WeaklyLocallyCompactSpace G] (f : C₀(X, ℂ)) :
    Continuous fun g : G ↦ smulZeroAtInftyStarAlgEquiv G X g f := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨K, hK, hKf⟩ := mem_cocompact.mp
    ((Metric.tendsto_nhds.mp (zero_at_infty f)) (ε / 3) hε3)
  obtain ⟨V, hVc, hVnhds⟩ := exists_compact_mem_nhds g₀
  have hg₀V : g₀ ∈ V := mem_of_mem_nhds hVnhds
  let L : Set X := V • K
  have : CompactSpace L := isCompact_iff_compactSpace.mp (hVc.smul_set hK)
  let φ : C(G, C(L, ℂ)) := ContinuousMap.curry
    ⟨fun p : G × L ↦ f (p.1⁻¹ • (p.2 : X)),
      f.continuous.comp (continuous_fst.inv.smul (continuous_subtype_val.comp continuous_snd))⟩
  have hφ : ∀ᶠ g in 𝓝 g₀, ‖φ g - φ g₀‖ < 2 * ε / 3 := by
    simpa only [dist_eq_norm] using
      Metric.tendsto_nhds.mp (φ.continuous.tendsto g₀) (2 * ε / 3) (by positivity)
  filter_upwards [hVnhds, hφ] with g hgV hgφ
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (by linarith : 2 * ε / 3 < ε)
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ ?_
  change ‖f (g⁻¹ • x) - f (g₀⁻¹ • x)‖ ≤ 2 * ε / 3
  by_cases hxL : x ∈ L
  · exact ((φ g - φ g₀).norm_coe_le_norm ⟨x, hxL⟩).trans hgφ.le
  · have hxg : g⁻¹ • x ∉ K := fun hmem ↦ hxL ⟨g, hgV, g⁻¹ • x, hmem, smul_inv_smul g x⟩
    have hxg₀ : g₀⁻¹ • x ∉ K := fun hmem ↦ hxL ⟨g₀, hg₀V, g₀⁻¹ • x, hmem, smul_inv_smul g₀ x⟩
    have h1 : ‖f (g⁻¹ • x)‖ < ε / 3 := by simpa [dist_zero_right] using hKf hxg
    have h2 : ‖f (g₀⁻¹ • x)‖ < ε / 3 := by simpa [dist_zero_right] using hKf hxg₀
    exact (norm_sub_le _ _).trans (by linarith)

variable [WeaklyLocallyCompactSpace G]

/-- Point-norm continuous translation action of a weakly locally compact topological group $G$ on
$C_0(X, \mathbb{C})$ induced by a continuous left action of $G$ on $X$, acting by
$(\alpha_g f)(x) = f(g^{-1} \cdot x)$. -/
def ofZeroAtInfty : TauCeti.CStarAction G C₀(X, ℂ) where
  toMonoidHom :=
    { toFun := smulZeroAtInftyStarAlgEquiv G X
      map_one' := by
        ext f x
        exact congrArg f (by simp)
      map_mul' g h := by
        ext f x
        exact congrArg f (by simp [mul_smul]) }
  continuous_orbit := continuous_orbit_smulZeroAtInfty G X

lemma ofZeroAtInfty_def (g : G) (f : C₀(X, ℂ)) :
    ofZeroAtInfty G X g f = f.comp (Homeomorph.smul g⁻¹).toCocompactMap := by rfl

variable {G X}

/-- Pointwise formula `(ofZeroAtInfty G X g f) x = f (g⁻¹ • x)` for translation on `C₀(X, ℂ)`. -/
@[simp, grind =]
theorem ofZeroAtInfty_apply_apply (g : G) (f : C₀(X, ℂ)) (x : X) :
    ofZeroAtInfty G X g f x = f (g⁻¹ • x) := by rfl

variable (G X) in
/-- When $X$ is compact, the translation action `ofZeroAtInfty G X` on $C_0(X, \mathbb{C})$
is conjugate to `ofMulAction G X` on $C(X, \mathbb{C})$ via
`ZeroAtInftyContinuousMap.liftZeroAtInftyStarAlgEquiv`. -/
theorem ofZeroAtInfty_eq_conjugate_ofMulAction [CompactSpace X] :
    ofZeroAtInfty G X =
      (ofMulAction G X).conjugate (ZeroAtInftyContinuousMap.liftZeroAtInftyStarAlgEquiv X) := by
  ext g f x
  simp

/-- When $G$ acts trivially on $X$ (`∀ g x, g • x = x`), the translation action `ofZeroAtInfty G X`
coincides with `TauCeti.CStarAction.trivial`. -/
theorem ofZeroAtInfty_eq_trivial_of_smul_eq_self (htriv : ∀ (g : G) (x : X), g • x = x) :
    ofZeroAtInfty G X = TauCeti.CStarAction.trivial := by
  ext g f x
  simp [htriv]

end TranslationZeroAtInfty

@[simp]
theorem ofZeroAtInfty_punit (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] :
    ofZeroAtInfty G PUnit = TauCeti.CStarAction.trivial :=
  ofZeroAtInfty_eq_trivial_of_smul_eq_self fun _ _ ↦ rfl

end CStarAction

/-! ### Orbit Slice Integrability and Proper Cutoff Functions -/

namespace ProperSMul

section OrbitIntegrals

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X]

/-- Continuity of the orbit slice $g \mapsto h(g^{-1} \cdot x)$ for any continuous compactly
supported $h \in C_c(X, \mathbb{R})$. -/
@[fun_prop]
theorem continuous_smul_inv_const [ContinuousSMul G X] (h : C_c(X, ℝ)) (x : X) :
    Continuous fun g : G ↦ h (g⁻¹ • x) :=
  h.continuous.comp (continuous_inv.smul continuous_const)

/-- Under a proper group action `[ProperSMul G X]`, for every $h \in C_c(X, \mathbb{R})$ and every
point $x \in X$, the orbit slice $g \mapsto h(g^{-1} \cdot x)$ has compact support on $G$. -/
theorem hasCompactSupport_smul_inv_const [ProperSMul G X] (h : C_c(X, ℝ)) (x : X) :
    HasCompactSupport fun g : G ↦ h (g⁻¹ • x) := by
  have hprop : IsProperMap (fun g : G ↦ g⁻¹ • x) :=
    (ProperSMul.isProperMap_smul_const x).comp (Homeomorph.inv G).isProperMap
  exact (hprop.isCompact_preimage h.hasCompactSupport).closure_of_subset
    fun g hg ↦ subset_tsupport h hg

/-- Under `[ProperSMul G X]`, every orbit slice $g \mapsto h(g^{-1} \cdot x)$ of
$h \in C_c(X, \mathbb{R})$ is Bochner integrable against any measure finite on compact sets. -/
theorem integrable_smul_inv_const [ProperSMul G X] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (h : C_c(X, ℝ)) (x : X) :
    Integrable (fun g : G ↦ h (g⁻¹ • x)) μ :=
  (continuous_smul_inv_const h x).integrable_of_hasCompactSupport
    (hasCompactSupport_smul_inv_const h x)

end OrbitIntegrals

section CutoffPredicate

/-- A compactly supported continuous function $c \in C_c(X, \mathbb{R})$ is a *proper cutoff
function* for $(G, X, \mu)$ if $c(x) \ge 0$ for all $x \in X$ and
$\int_G c(g^{-1} \cdot x)\,d\mu(g) = 1$ for all $x \in X$. -/
@[expose] def IsProperCutoff (G : Type*) {X : Type*} [Group G] [MeasurableSpace G]
    [TopologicalSpace X] [MulAction G X] (μ : Measure G) (c : C_c(X, ℝ)) : Prop :=
  (∀ x : X, 0 ≤ c x) ∧ ∀ x : X, ∫ g : G, c (g⁻¹ • x) ∂μ = 1

lemma isProperCutoff_def (G : Type*) {X : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace X]
    [MulAction G X] (μ : Measure G) (c : C_c(X, ℝ)) :
    IsProperCutoff G μ c = ((∀ x : X, 0 ≤ c x) ∧ ∀ x : X, ∫ g : G, c (g⁻¹ • x) ∂μ = 1) := rfl

/-- Unfolding equivalence for `ProperSMul.IsProperCutoff`: nonnegativity and unit orbit integral. -/
@[simp, grind =]
theorem isProperCutoff_iff {G X : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace X]
    [MulAction G X] {μ : Measure G} {c : C_c(X, ℝ)} :
    IsProperCutoff G μ c ↔ (∀ x : X, 0 ≤ c x) ∧ ∀ x : X, ∫ g : G, c (g⁻¹ • x) ∂μ = 1 :=
  Iff.rfl

/-- A proper cutoff function is pointwise nonnegative. -/
theorem IsProperCutoff.nonneg {G X : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace X]
    [MulAction G X] {μ : Measure G} {c : C_c(X, ℝ)} (hc : IsProperCutoff G μ c) (x : X) :
    0 ≤ c x :=
  hc.1 x

/-- A proper cutoff function integrates to `1` along every `G`-orbit. -/
theorem IsProperCutoff.integral_eq_one {G X : Type*} [Group G] [MeasurableSpace G]
    [TopologicalSpace X] [MulAction G X] {μ : Measure G} {c : C_c(X, ℝ)}
    (hc : IsProperCutoff G μ c) (x : X) :
    ∫ g : G, c (g⁻¹ • x) ∂μ = 1 :=
  hc.2 x

/-- Zero is never a proper cutoff function on a nonempty space $X$. -/
theorem not_isProperCutoff_zero (G X : Type*) [Group G] [MeasurableSpace G] [TopologicalSpace X]
    [Nonempty X] [MulAction G X] (μ : Measure G) :
    ¬ IsProperCutoff G μ (0 : C_c(X, ℝ)) := by
  intro ⟨_, h1⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h0 := h1 x₀
  simp at h0

/-- Any convex combination $(1 - t) c_1 + t c_2$ ($0 \le t \le 1$) of proper cutoff functions is
again a proper cutoff function when $G$ acts properly and $\mu$ is finite on compact sets. -/
theorem IsProperCutoff.convex_combo {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [TopologicalSpace X] [MulAction G X] [ProperSMul G X]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : IsProperCutoff G μ c₁) (hc₂ : IsProperCutoff G μ c₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsProperCutoff G μ ((1 - t) • c₁ + t • c₂) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [CompactlySupportedContinuousMap.coe_add, CompactlySupportedContinuousMap.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hc₁.nonneg x))
      (mul_nonneg ht₀ (hc₂.nonneg x))
  · have hrew : (fun g : G ↦ ((1 - t) • c₁ + t • c₂) (g⁻¹ • x)) =
        fun g : G ↦ (1 - t) * c₁ (g⁻¹ • x) + t * c₂ (g⁻¹ • x) := rfl
    rw [hrew, integral_add ((integrable_smul_inv_const μ c₁ x).const_mul (1 - t))
      ((integrable_smul_inv_const μ c₂ x).const_mul t),
      integral_const_mul, integral_const_mul, hc₁.integral_eq_one x, hc₂.integral_eq_one x]
    ring

end CutoffPredicate

end ProperSMul

/-! ### Baum–Connes–Valette Cross-Kernels and Cutoff Projections -/

namespace CStarAction

open TauCeti.CStarAction

section CrossKernel

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [TopologicalSpace X] [MulAction G X] [ProperSMul G X]

/-- Slice $x \mapsto \delta(g)^{1/2}\sqrt{c_1(x)\,c_2(g^{-1} \cdot x)}$ as a compactly supported
continuous complex function on $X$, supported inside $\mathrm{tsupport}(c_1)$. -/
private def crossKernelSlice (c₁ c₂ : C_c(X, ℝ)) (g : G) : C_c(X, ℂ) where
  toFun x := (((Real.sqrt (Measure.modularCharacter g : ℝ) *
    Real.sqrt (c₁ x * c₂ (g⁻¹ • x))) : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine c₁.hasCompactSupport.mono fun x hx h0 ↦ hx ?_
    simp [h0]

private lemma support_crossKernelSlice_subset_transporter (c₁ c₂ : C_c(X, ℝ)) :
    Function.support (fun g ↦ (crossKernelSlice G c₁ c₂ g : C₀(X, ℂ))) ⊆
      {g : G | (g • tsupport c₂ ∩ tsupport c₁).Nonempty} := by
  intro g hg
  rw [Function.mem_support] at hg
  have ⟨x, hx⟩ : ∃ x : X, crossKernelSlice G c₁ c₂ g x ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (ZeroAtInftyContinuousMap.ext h)
  have hc₁ : x ∈ tsupport c₁ := subset_tsupport c₁ fun h0 ↦ hx (by simp [crossKernelSlice, h0])
  have hc₂ : g⁻¹ • x ∈ tsupport c₂ :=
    subset_tsupport c₂ fun h0 ↦ hx (by simp [crossKernelSlice, h0])
  exact ⟨x, ⟨g⁻¹ • x, hc₂, smul_inv_smul g x⟩, hc₁⟩

/-- Compactly supported continuous map $G \to C_0(X, \mathbb{C})$ underlying the
Baum–Connes–Valette cross-kernel $v_{c_1, c_2}$. -/
private def crossKernelMap (c₁ c₂ : C_c(X, ℝ)) : C_c(G, C₀(X, ℂ)) where
  toFun g := (crossKernelSlice G c₁ c₂ g : C₀(X, ℂ))
  continuous_toFun := by
    let K₁ : Set X := tsupport c₁
    have : CompactSpace K₁ := isCompact_iff_compactSpace.mp c₁.hasCompactSupport
    let Φ : C(G, C(K₁, ℂ)) := ContinuousMap.curry
      ⟨fun p : G × K₁ ↦ crossKernelSlice G c₁ c₂ p.1 p.2,
        Complex.continuous_ofReal.comp <|
          (Real.continuous_sqrt.comp
            (NNReal.continuous_coe.comp
              (TauCeti.continuous_modularCharacter.comp continuous_fst))).mul
          (Real.continuous_sqrt.comp <|
            (c₁.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
            (c₂.continuous.comp
              (continuous_fst.inv.smul (continuous_subtype_val.comp continuous_snd))))⟩
    refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hΦ : ∀ᶠ g in 𝓝 g₀, ‖Φ g - Φ g₀‖ < ε := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (Φ.continuous.tendsto g₀) ε hε
    filter_upwards [hΦ] with g hg
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hg
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun x ↦ ?_
    by_cases hx : x ∈ K₁
    · exact (Φ g - Φ g₀).norm_coe_le_norm ⟨x, hx⟩
    · have hc₁0 : c₁ x = 0 := image_eq_zero_of_notMem_tsupport hx
      change ‖crossKernelSlice G c₁ c₂ g x - crossKernelSlice G c₁ c₂ g₀ x‖ ≤ ‖Φ g - Φ g₀‖
      simp [crossKernelSlice, hc₁0]
  hasCompactSupport' :=
    (ProperSMul.isCompact_setOfPred_inter_nonempty
      c₂.hasCompactSupport c₁.hasCompactSupport).closure_of_subset
      (support_crossKernelSlice_subset_transporter G c₁ c₂)

variable [MeasurableSpace G]

/-- The Baum–Connes–Valette cross-kernel $v_{c_1, c_2} \in C_c(G, C_0(X, \mathbb{C}))$ in the
twisted convolution $*$-algebra `ConvolutionAlgebra (ofZeroAtInfty G X) μ`, given pointwise by
$v_{c_1, c_2}(g)(x) = \delta(g)^{1/2}\sqrt{c_1(x)\,c_2(g^{-1} \cdot x)}$. -/
def crossKernel (μ : Measure G) (c₁ c₂ : C_c(X, ℝ)) :
    ConvolutionAlgebra (ofZeroAtInfty G X) μ :=
  ConvolutionAlgebra.toConv (crossKernelMap G c₁ c₂)

/-- The Baum–Connes–Valette cutoff kernel $p_c \coloneqq v_{c, c}$ in the twisted convolution
$*$-algebra `ConvolutionAlgebra (ofZeroAtInfty G X) μ`. -/
def cutoffProjection (μ : Measure G) (c : C_c(X, ℝ)) :
    ConvolutionAlgebra (ofZeroAtInfty G X) μ :=
  crossKernel G μ c c

lemma cutoffProjection_def (μ : Measure G) (c : C_c(X, ℝ)) :
    cutoffProjection G μ c = crossKernel G μ c c := by rfl

variable {G}

/-- Pointwise kernel formula for `crossKernel G μ c₁ c₂` at `(g, x)`. -/
@[simp, grind =]
theorem crossKernel_ofConv_apply (μ : Measure G) (c₁ c₂ : C_c(X, ℝ)) (g : G) (x : X) :
    (crossKernel G μ c₁ c₂).ofConv g x =
      (((Real.sqrt (Measure.modularCharacter g : ℝ) *
        Real.sqrt (c₁ x * c₂ (g⁻¹ • x))) : ℝ) : ℂ) := by rfl

/-- Pointwise kernel formula for `cutoffProjection G μ c` at `(g, x)`. -/
@[simp, grind =]
theorem cutoffProjection_ofConv_apply (μ : Measure G) (c : C_c(X, ℝ)) (g : G) (x : X) :
    (cutoffProjection G μ c).ofConv g x =
      (((Real.sqrt (Measure.modularCharacter g : ℝ) *
        Real.sqrt (c x * c (g⁻¹ • x))) : ℝ) : ℂ) := by rfl

/-- Each spatial slice $v_{c_1, c_2}(g)$ has support contained in $\mathrm{supp}(c_1)$, and in
particular has compact support in $X$. -/
theorem support_crossKernel_slice_subset (μ : Measure G) (c₁ c₂ : C_c(X, ℝ)) (g : G) :
    Function.support ((crossKernel G μ c₁ c₂).ofConv g) ⊆ Function.support c₁ := by
  intro x hx hc₁
  exact hx (by simp [hc₁])

/-- As a function on $G$, $v_{c_1, c_2}$ vanishes outside the compact transporter
$\{g \in G : (g \cdot \mathrm{tsupport}(c_2) \cap \mathrm{tsupport}(c_1)) \neq \emptyset\}$. -/
theorem support_crossKernel_subset_transporter (μ : Measure G) (c₁ c₂ : C_c(X, ℝ)) :
    Function.support (crossKernel G μ c₁ c₂).ofConv ⊆
      {g : G | (g • tsupport c₂ ∩ tsupport c₁).Nonempty} :=
  support_crossKernelSlice_subset_transporter G c₁ c₂

/-- Under the twisted involution of `ConvolutionAlgebra (ofZeroAtInfty G X) μ`, the adjoint of
the cross-kernel $v_{c_1, c_2}$ is $v_{c_2, c_1}$. -/
@[simp]
theorem star_crossKernel (μ : Measure G) (c₁ c₂ : C_c(X, ℝ)) :
    star (crossKernel G μ c₁ c₂) = crossKernel G μ c₂ c₁ := by
  ext g x
  simp only [ConvolutionAlgebra.ofConv_star, twistedInvolution_apply, smul_apply,
    ofZeroAtInfty_apply_apply, ZeroAtInftyContinuousMap.coe_star, Pi.star_apply,
    crossKernel_ofConv_apply, Complex.star_def, Complex.conj_ofReal, smul_eq_mul,
    ← Complex.ofReal_mul]
  congr 1
  rw [inv_inv, smul_inv_smul, mul_comm (c₁ _) (c₂ _)]
  have hpos : 0 < (Measure.modularCharacter g : ℝ) := by
    rw [TauCeti.modularCharacter_apply]
    exact NNReal.coe_pos.mpr (Measure.modularCharacterFun_pos g)
  have hmod : (Measure.modularCharacter g : ℝ) *
      Real.sqrt (Measure.modularCharacter g⁻¹ : ℝ) =
      Real.sqrt (Measure.modularCharacter g : ℝ) := by
    calc (Measure.modularCharacter g : ℝ) * Real.sqrt (Measure.modularCharacter g⁻¹ : ℝ)
        = Real.sqrt ((Measure.modularCharacter g : ℝ) ^ 2) *
            Real.sqrt (Measure.modularCharacter g⁻¹ : ℝ) := by
          rw [Real.sqrt_sq hpos.le]
      _ = Real.sqrt ((Measure.modularCharacter g : ℝ) ^ 2 *
            (Measure.modularCharacter g⁻¹ : ℝ)) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt ((Measure.modularCharacter g : ℝ) *
            ((Measure.modularCharacter g : ℝ) * (Measure.modularCharacter g⁻¹ : ℝ))) := by
          rw [sq, mul_assoc]
      _ = Real.sqrt (Measure.modularCharacter g : ℝ) := by
          rw [TauCeti.modularCharacter_mul_inv, mul_one]
  rw [← mul_assoc, hmod]

/-- Every cutoff kernel $p_c = v_{c, c}$ is self-adjoint in
`ConvolutionAlgebra (ofZeroAtInfty G X) μ`. -/
@[simp]
theorem star_cutoffProjection (μ : Measure G) (c : C_c(X, ℝ)) :
    star (cutoffProjection G μ c) = cutoffProjection G μ c := by
  rw [cutoffProjection_def, star_crossKernel]

/-- Every cutoff kernel `p_c` is self-adjoint in the convolution algebra. -/
theorem isSelfAdjoint_cutoffProjection (μ : Measure G) (c : C_c(X, ℝ)) :
    IsSelfAdjoint (cutoffProjection G μ c) :=
  star_cutoffProjection μ c

/-- Cross-kernel multiplication law: if $c_1, c_2 \ge 0$ and $\int_G c_2(g^{-1} \cdot x)\,d\mu(g)
= 1$ for every $x \in \mathrm{supp}(c_1)$, then $v_{c_1, c_2} \star v_{c_2, c_3} = v_{c_1, c_3}$
in `ConvolutionAlgebra (ofZeroAtInfty G X) μ`. -/
theorem crossKernel_mul_crossKernel [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {c₁ c₂ : C_c(X, ℝ)} (c₃ : C_c(X, ℝ))
    (hc₁ : ∀ x, 0 ≤ c₁ x) (hc₂ : ∀ x, 0 ≤ c₂ x)
    (hnorm : ∀ x ∈ Function.support c₁, ∫ g, c₂ (g⁻¹ • x) ∂μ = 1) :
    crossKernel G μ c₁ c₂ * crossKernel G μ c₂ c₃ = crossKernel G μ c₁ c₃ := by
  ext s x
  rw [ConvolutionAlgebra.ofConv_mul, convolution_apply,
    ← ZeroAtInftyContinuousMap.evalCLM_apply ℂ x,
    ← (ZeroAtInftyContinuousMap.evalCLM ℂ x).integral_comp_comm
      ((ofZeroAtInfty G X).integrable_integrand _ _ μ s)]
  simp_rw [ZeroAtInftyContinuousMap.evalCLM_apply]
  have hint_eq : (fun r : G ↦
      ((crossKernel G μ c₁ c₂).ofConv r *
        ofZeroAtInfty G X r ((crossKernel G μ c₂ c₃).ofConv (r⁻¹ * s))) x) =
      fun r : G ↦ (((Real.sqrt (Measure.modularCharacter s : ℝ) *
        Real.sqrt (c₁ x * c₃ (s⁻¹ • x))) : ℝ) : ℂ) * ((c₂ (r⁻¹ • x) : ℝ) : ℂ) := by
    ext r
    change ((crossKernel G μ c₁ c₂).ofConv r x) *
        (ofZeroAtInfty G X r ((crossKernel G μ c₂ c₃).ofConv (r⁻¹ * s)) x) = _
    rw [ofZeroAtInfty_apply_apply, crossKernel_ofConv_apply, crossKernel_ofConv_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hsmul : (r⁻¹ * s)⁻¹ • (r⁻¹ • x) = s⁻¹ • x := by
      rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
    rw [hsmul]
    have hmod : Real.sqrt (Measure.modularCharacter r : ℝ) *
        Real.sqrt (Measure.modularCharacter (r⁻¹ * s) : ℝ) =
        Real.sqrt (Measure.modularCharacter s : ℝ) := by
      rw [← Real.sqrt_mul (NNReal.coe_nonneg _), ← NNReal.coe_mul, ← map_mul,
        mul_inv_cancel_left]
    have hc_prod : Real.sqrt (c₁ x * c₂ (r⁻¹ • x)) * Real.sqrt (c₂ (r⁻¹ • x) * c₃ (s⁻¹ • x)) =
        Real.sqrt (c₁ x * c₃ (s⁻¹ • x)) * c₂ (r⁻¹ • x) := by
      rw [Real.sqrt_mul (hc₁ x), Real.sqrt_mul (hc₂ (r⁻¹ • x))]
      calc (Real.sqrt (c₁ x) * Real.sqrt (c₂ (r⁻¹ • x))) *
            (Real.sqrt (c₂ (r⁻¹ • x)) * Real.sqrt (c₃ (s⁻¹ • x)))
          = (Real.sqrt (c₁ x) * Real.sqrt (c₃ (s⁻¹ • x))) *
              (Real.sqrt (c₂ (r⁻¹ • x)) * Real.sqrt (c₂ (r⁻¹ • x))) := by ring
        _ = Real.sqrt (c₁ x * c₃ (s⁻¹ • x)) * c₂ (r⁻¹ • x) := by
            rw [← Real.sqrt_mul (hc₁ x), Real.mul_self_sqrt (hc₂ (r⁻¹ • x))]
    calc (Real.sqrt (Measure.modularCharacter r : ℝ) * Real.sqrt (c₁ x * c₂ (r⁻¹ • x))) *
          (Real.sqrt (Measure.modularCharacter (r⁻¹ * s) : ℝ) *
            Real.sqrt (c₂ (r⁻¹ • x) * c₃ (s⁻¹ • x)))
        = (Real.sqrt (Measure.modularCharacter r : ℝ) *
            Real.sqrt (Measure.modularCharacter (r⁻¹ * s) : ℝ)) *
          (Real.sqrt (c₁ x * c₂ (r⁻¹ • x)) * Real.sqrt (c₂ (r⁻¹ • x) * c₃ (s⁻¹ • x))) := by ring
      _ = (Real.sqrt (Measure.modularCharacter s : ℝ) *
            Real.sqrt (c₁ x * c₃ (s⁻¹ • x))) * c₂ (r⁻¹ • x) := by rw [hmod, hc_prod, mul_assoc]
  have hc₂_int : ∫ r : G, ((c₂ (r⁻¹ • x) : ℝ) : ℂ) ∂μ = ((∫ r : G, c₂ (r⁻¹ • x) ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hint_eq, integral_const_mul, hc₂_int, ← Complex.ofReal_mul, crossKernel_ofConv_apply]
  congr 1
  by_cases hx : x ∈ Function.support c₁
  · rw [hnorm x hx, mul_one]
  · rw [Function.notMem_support.mp hx, zero_mul, Real.sqrt_zero, mul_zero, zero_mul]

/-- When $c_2$ is a proper cutoff function and $c_1 \ge 0$, the cross-kernels satisfy
$v_{c_1, c_2} \star v_{c_2, c_3} = v_{c_1, c_3}$ for any $c_3 \in C_c(X, \mathbb{R})$. -/
theorem crossKernel_mul_crossKernel_of_isProperCutoff [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {c₁ c₂ : C_c(X, ℝ)} (c₃ : C_c(X, ℝ))
    (hc₁ : ∀ x, 0 ≤ c₁ x) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    crossKernel G μ c₁ c₂ * crossKernel G μ c₂ c₃ = crossKernel G μ c₁ c₃ :=
  crossKernel_mul_crossKernel μ c₃ hc₁ hc₂.nonneg fun x _ ↦ hc₂.integral_eq_one x

/-- For any proper cutoff function $c$, $p_c \star p_c = p_c$ in
`ConvolutionAlgebra (ofZeroAtInfty G X) μ`. -/
theorem cutoffProjection_mul_self [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {c : C_c(X, ℝ)} (hc : ProperSMul.IsProperCutoff G μ c) :
    cutoffProjection G μ c * cutoffProjection G μ c = cutoffProjection G μ c := by
  rw [cutoffProjection_def]
  exact crossKernel_mul_crossKernel_of_isProperCutoff μ c hc.nonneg hc

/-- For any proper cutoff function $c$, $p_c = v_{c, c}$ is a self-adjoint projection
(`IsStarProjection`) in the twisted convolution $*$-algebra. -/
theorem isStarProjection_cutoffProjection [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {c : C_c(X, ℝ)} (hc : ProperSMul.IsProperCutoff G μ c) :
    IsStarProjection (cutoffProjection G μ c) :=
  ⟨cutoffProjection_mul_self μ hc, isSelfAdjoint_cutoffProjection μ c⟩

/-- Final projection identity $v_{c_1, c_2} \star v_{c_1, c_2}^* = p_{c_1}$ when $c_1 \ge 0$ and
$c_2$ is a proper cutoff function. -/
theorem crossKernel_mul_star_self [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ∀ x, 0 ≤ c₁ x) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    crossKernel G μ c₁ c₂ * star (crossKernel G μ c₁ c₂) = cutoffProjection G μ c₁ := by
  rw [star_crossKernel, crossKernel_mul_crossKernel_of_isProperCutoff μ c₁ hc₁ hc₂,
    cutoffProjection_def]

/-- Initial projection identity $v_{c_1, c_2}^* \star v_{c_1, c_2} = p_{c_2}$ when $c_1$ is a
proper cutoff function and $c_2 \ge 0$. -/
theorem star_crossKernel_mul_self [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ProperSMul.IsProperCutoff G μ c₁) (hc₂ : ∀ x, 0 ≤ c₂ x) :
    star (crossKernel G μ c₁ c₂) * crossKernel G μ c₁ c₂ = cutoffProjection G μ c₂ := by
  rw [star_crossKernel, crossKernel_mul_crossKernel_of_isProperCutoff μ c₂ hc₂ hc₁,
    cutoffProjection_def]

/-- For any two proper cutoff functions $c_1, c_2$, $v_{c_1, c_2}$ is a partial isometry in
`ConvolutionAlgebra (ofZeroAtInfty G X) μ`. -/
theorem isPartialIsometry_crossKernel [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ProperSMul.IsProperCutoff G μ c₁) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    TauCeti.IsPartialIsometry (crossKernel G μ c₁ c₂) := by
  rw [TauCeti.isPartialIsometry_iff, crossKernel_mul_star_self μ hc₁.nonneg hc₂,
    cutoffProjection_def, crossKernel_mul_crossKernel_of_isProperCutoff μ c₂ hc₁.nonneg hc₁]

/-- Murray–von Neumann equivalence $p_{c_1} \sim p_{c_2}$ in
`ConvolutionAlgebra (ofZeroAtInfty G X) μ` for any two proper cutoff functions $c_1, c_2$,
witnessed directly by $v_{c_2, c_1}$. -/
theorem murrayVonNeumannEquiv_cutoffProjection [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ProperSMul.IsProperCutoff G μ c₁) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    StarProjection.MurrayVonNeumannEquiv (cutoffProjection G μ c₁) (cutoffProjection G μ c₂) :=
  ⟨crossKernel G μ c₂ c₁, star_crossKernel_mul_self μ hc₂ hc₁.nonneg,
    crossKernel_mul_star_self μ hc₂.nonneg hc₁⟩

end CrossKernel

/-! ### Descent to Full and Concrete Regular Crossed Products -/

section CrossedProductProjections

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [MulAction G X] [ProperSMul G X]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Image $\mathrm{of}(p_c) \in C_0(X, \mathbb{C}) \rtimes_\alpha G$ of the cutoff kernel in the
full crossed product. -/
def fullCutoffProjection (c : C_c(X, ℝ)) : FullCrossedProduct (ofZeroAtInfty G X) μ :=
  FullCrossedProduct.of (ofZeroAtInfty G X) μ (cutoffProjection G μ c)

lemma fullCutoffProjection_def (c : C_c(X, ℝ)) :
    fullCutoffProjection G μ c =
      FullCrossedProduct.of (ofZeroAtInfty G X) μ (cutoffProjection G μ c) := by rfl

/-- Image $\mathrm{of}(v_{c_1, c_2}) \in C_0(X, \mathbb{C}) \rtimes_\alpha G$ of the cross-kernel
in the full crossed product. -/
def fullCrossKernel (c₁ c₂ : C_c(X, ℝ)) : FullCrossedProduct (ofZeroAtInfty G X) μ :=
  FullCrossedProduct.of (ofZeroAtInfty G X) μ (crossKernel G μ c₁ c₂)

lemma fullCrossKernel_def (c₁ c₂ : C_c(X, ℝ)) :
    fullCrossKernel G μ c₁ c₂ =
      FullCrossedProduct.of (ofZeroAtInfty G X) μ (crossKernel G μ c₁ c₂) := by rfl

variable {G μ}

/-- For any proper cutoff function $c$, `fullCutoffProjection G μ c` is a self-adjoint projection
in `FullCrossedProduct (ofZeroAtInfty G X) μ`. -/
theorem isStarProjection_fullCutoffProjection {c : C_c(X, ℝ)}
    (hc : ProperSMul.IsProperCutoff G μ c) :
    IsStarProjection (fullCutoffProjection G μ c) := by
  rw [fullCutoffProjection_def]
  exact (isStarProjection_cutoffProjection μ hc).map (FullCrossedProduct.of (ofZeroAtInfty G X) μ)

/-- Final projection identity `fullCrossKernel G μ c₁ c₂ * star (fullCrossKernel G μ c₁ c₂) =
fullCutoffProjection G μ c₁` in the full crossed product. -/
theorem fullCrossKernel_mul_star_self {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ∀ x, 0 ≤ c₁ x) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    fullCrossKernel G μ c₁ c₂ * star (fullCrossKernel G μ c₁ c₂) =
      fullCutoffProjection G μ c₁ := by
  rw [fullCrossKernel_def, fullCutoffProjection_def, ← map_star, ← map_mul,
    crossKernel_mul_star_self μ hc₁ hc₂]

/-- Initial projection identity `star (fullCrossKernel G μ c₁ c₂) * fullCrossKernel G μ c₁ c₂ =
fullCutoffProjection G μ c₂` in the full crossed product. -/
theorem star_fullCrossKernel_mul_self {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ProperSMul.IsProperCutoff G μ c₁) (hc₂ : ∀ x, 0 ≤ c₂ x) :
    star (fullCrossKernel G μ c₁ c₂) * fullCrossKernel G μ c₁ c₂ =
      fullCutoffProjection G μ c₂ := by
  rw [fullCrossKernel_def, fullCutoffProjection_def, ← map_star, ← map_mul,
    star_crossKernel_mul_self μ hc₁ hc₂]

/-- For any two proper cutoff functions $c_1, c_2$, `fullCrossKernel G μ c₁ c₂` is a partial
isometry in `FullCrossedProduct (ofZeroAtInfty G X) μ`. -/
theorem isPartialIsometry_fullCrossKernel {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ProperSMul.IsProperCutoff G μ c₁) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    TauCeti.IsPartialIsometry (fullCrossKernel G μ c₁ c₂) := by
  rw [TauCeti.isPartialIsometry_iff, fullCrossKernel_def, ← map_star, ← map_mul, ← map_mul]
  exact congrArg (FullCrossedProduct.of (ofZeroAtInfty G X) μ)
    (isPartialIsometry_crossKernel μ hc₁ hc₂).mul_star_mul_self

/-- Murray–von Neumann equivalence of `fullCutoffProjection G μ c₁` and
`fullCutoffProjection G μ c₂` in the full crossed product $C_0(X, \mathbb{C}) \rtimes_\alpha G$. -/
theorem murrayVonNeumannEquiv_fullCutoffProjection {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ProperSMul.IsProperCutoff G μ c₁) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    StarProjection.MurrayVonNeumannEquiv
      (fullCutoffProjection G μ c₁) (fullCutoffProjection G μ c₂) := by
  rw [fullCutoffProjection_def, fullCutoffProjection_def]
  exact (murrayVonNeumannEquiv_cutoffProjection μ hc₁ hc₂).map
    (FullCrossedProduct.of (ofZeroAtInfty G X) μ)

section Regular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) [μ.InnerRegularCompactLTTop]

variable (G μ) in
/-- Image $\mathrm{of}_r(p_c) \in C_0(X, \mathbb{C}) \rtimes_{\alpha, r} G$ of the cutoff kernel in
the concrete regular crossed product associated to $\rho$. -/
def regularCutoffProjection (c : C_c(X, ℝ)) : regularAlgebra (ofZeroAtInfty G X) ρ μ :=
  RegularCrossedProduct.of (ofZeroAtInfty G X) ρ μ (cutoffProjection G μ c)

lemma regularCutoffProjection_def (c : C_c(X, ℝ)) :
    regularCutoffProjection G μ ρ c =
      RegularCrossedProduct.of (ofZeroAtInfty G X) ρ μ (cutoffProjection G μ c) := by rfl

variable (G μ) in
/-- Image $\mathrm{of}_r(v_{c_1, c_2})$ of the cross-kernel in the concrete regular crossed
product associated to $\rho$. -/
def regularCrossKernel (c₁ c₂ : C_c(X, ℝ)) : regularAlgebra (ofZeroAtInfty G X) ρ μ :=
  RegularCrossedProduct.of (ofZeroAtInfty G X) ρ μ (crossKernel G μ c₁ c₂)

lemma regularCrossKernel_def (c₁ c₂ : C_c(X, ℝ)) :
    regularCrossKernel G μ ρ c₁ c₂ =
      RegularCrossedProduct.of (ofZeroAtInfty G X) ρ μ (crossKernel G μ c₁ c₂) := by rfl

/-- For any proper cutoff function $c$, `regularCutoffProjection G μ ρ c` is a self-adjoint
projection in the concrete regular crossed product `regularAlgebra (ofZeroAtInfty G X) ρ μ`. -/
theorem isStarProjection_regularCutoffProjection {c : C_c(X, ℝ)}
    (hc : ProperSMul.IsProperCutoff G μ c) :
    IsStarProjection (regularCutoffProjection G μ ρ c) := by
  rw [regularCutoffProjection_def]
  exact (isStarProjection_cutoffProjection μ hc).map
    (RegularCrossedProduct.of (ofZeroAtInfty G X) ρ μ)

/-- Murray–von Neumann equivalence of `regularCutoffProjection G μ ρ c₁` and
`regularCutoffProjection G μ ρ c₂` in every concrete regular crossed product
`regularAlgebra (ofZeroAtInfty G X) ρ μ`. -/
theorem murrayVonNeumannEquiv_regularCutoffProjection {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ProperSMul.IsProperCutoff G μ c₁) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    StarProjection.MurrayVonNeumannEquiv
      (regularCutoffProjection G μ ρ c₁) (regularCutoffProjection G μ ρ c₂) := by
  rw [regularCutoffProjection_def, regularCutoffProjection_def]
  exact (murrayVonNeumannEquiv_cutoffProjection μ hc₁ hc₂).map
    (RegularCrossedProduct.of (ofZeroAtInfty G X) ρ μ)

/-- Every cross-kernel between proper cutoffs is a partial isometry in the regular crossed
product. -/
theorem isPartialIsometry_regularCrossKernel {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ProperSMul.IsProperCutoff G μ c₁) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    TauCeti.IsPartialIsometry (regularCrossKernel G μ ρ c₁ c₂) := by
  rw [TauCeti.isPartialIsometry_iff, regularCrossKernel_def, ← map_star, ← map_mul, ← map_mul]
  exact congrArg (RegularCrossedProduct.of (ofZeroAtInfty G X) ρ μ)
    ((isPartialIsometry_crossKernel μ hc₁ hc₂).mul_star_mul_self)

end Regular

end CrossedProductProjections

end CStarAction

end PaperLib

end
