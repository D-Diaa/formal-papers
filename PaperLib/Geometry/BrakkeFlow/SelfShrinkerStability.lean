module

public import PaperLib.Geometry.BrakkeFlow.SelfShrinkerTheory
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import PaperLib.Geometry.Riemannian.SelfShrinker

/-!
# Self-Shrinker Classes, Asymptotic Cones, Stability Operator, and Weighted Norms

Canonical, paper-independent definitions and verified API under standard Lean axioms for
self-shrinker hypersurface classes, the Gaussian `F`-functional and entropy, asymptotic cones at
zero, curvature conventions, the Gaussian weighted `L^2_W` inner product, Colding–Minicozzi's
drift Laplacian `ℒ` and stability operator `L`, and conical and semi-global weighted Hölder norms:

1. **Shrinker classes, `F`-functional, and entropy**: `selfShrinkerClass`, `IsFlatHyperplane`,
   `nonFlatSelfShrinkerClass`, `shrinkerFFunctional`, `hypersurfaceEntropy`,
   `selfShrinkerClassEntropyLt`, `IsSelfShrinkerPair`, entropy inequalities, flat-plane
   computations, and witnesses.
2. **Asymptotic cone at zero**: `selfShrinkerConeAtZero`, closedness, positive dilation invariance,
   origin membership, bounded-set collapse, linear and affine subspace limits, and witnesses.
3. **Curvature conventions, `L^2_W`, and stability operator `L`**: `shrinkerScalarMeanCurvature`,
   `gaussianWeightedInner`, `gaussianWeightedNormSq`, `shrinkerDriftLaplacian`,
   `shrinkerStabilityOperator`, bilinearity/symmetry/positivity, relation to `shrinkerFFunctional`,
   and flat-plane and round-sphere witnesses.
4. **Weighted Hölder and semi-global norms**: `conicalWeightedCkNorm`,
   `conicalWeightedHolderSeminorm`, `conicalWeightedHolderNorm`, `unweightedHolderNorm`,
   `semiGlobalCylNorm`, `semiGlobalShrinkerNorm`, vanishing, monotonicity, comparison bounds, and
   finite vs. infinite witnesses.

## Main declarations

- `MeasureTheory.selfShrinkerClass`, `MeasureTheory.IsFlatHyperplane`,
  `MeasureTheory.nonFlatSelfShrinkerClass`, `MeasureTheory.shrinkerFFunctional`,
  `MeasureTheory.hypersurfaceEntropy`, `MeasureTheory.selfShrinkerClassEntropyLt`,
  `MeasureTheory.IsSelfShrinkerPair`
- `MeasureTheory.selfShrinkerConeAtZero`
- `MeasureTheory.shrinkerScalarMeanCurvature`, `MeasureTheory.gaussianWeightedInner`,
  `MeasureTheory.gaussianWeightedNormSq`, `MeasureTheory.shrinkerDriftLaplacian`,
  `MeasureTheory.shrinkerStabilityOperator`
- `MeasureTheory.conicalWeightedCkNorm`, `MeasureTheory.conicalWeightedHolderSeminorm`,
  `MeasureTheory.conicalWeightedHolderNorm`, `MeasureTheory.unweightedHolderNorm`,
  `MeasureTheory.semiGlobalCylNorm`, `MeasureTheory.semiGlobalShrinkerNorm`
-/

public section

open Bundle Filter Manifold Metric Module Set Topology
open PaperLib.Geometry.Riemannian PaperLib.MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace MeasureTheory

/-! ### 1. Shrinker Classes, `F`-Functional, and Entropy -/

section ShrinkerClasses

/-- The class `S_n` of smooth properly embedded self-shrinker hypersurfaces in `ℝ^{n+1}`. -/
def selfShrinkerClass (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  {S | IsSmoothSelfShrinkerHypersurface n S}

theorem selfShrinkerClass_def (n : ℕ) :
    selfShrinkerClass n = {S | IsSmoothSelfShrinkerHypersurface n S} := by
  rw [selfShrinkerClass]

@[simp] theorem mem_selfShrinkerClass_iff {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    S ∈ selfShrinkerClass n ↔ IsSmoothSelfShrinkerHypersurface n S := by
  rw [selfShrinkerClass, mem_ofPred_eq]

/-- A subset `S ⊆ ℝ^{n+1}` is a flat `n`-dimensional affine hyperplane if it is a translate of an
`n`-dimensional linear subspace of `ℝ^{n+1}`. -/
def IsFlatHyperplane (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))),
    Module.finrank ℝ W = n ∧ ∃ x₀ : EuclideanSpace ℝ (Fin (n + 1)),
      S = (fun w ↦ w + x₀) '' (W : Set (EuclideanSpace ℝ (Fin (n + 1))))

theorem isFlatHyperplane_def (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsFlatHyperplane n S =
      (∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))),
        Module.finrank ℝ W = n ∧ ∃ x₀ : EuclideanSpace ℝ (Fin (n + 1)),
          S = (fun w ↦ w + x₀) '' (W : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  rw [IsFlatHyperplane]

@[simp] theorem isFlatHyperplane_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsFlatHyperplane n S ↔
      ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))),
        Module.finrank ℝ W = n ∧ ∃ x₀ : EuclideanSpace ℝ (Fin (n + 1)),
          S = (fun w ↦ w + x₀) '' (W : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [IsFlatHyperplane]

/-- The class `S_n^*` of non-flat smooth self-shrinker hypersurfaces in `ℝ^{n+1}`. -/
def nonFlatSelfShrinkerClass (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  {S ∈ selfShrinkerClass n | ¬ IsFlatHyperplane n S}

theorem nonFlatSelfShrinkerClass_def (n : ℕ) :
    nonFlatSelfShrinkerClass n = {S ∈ selfShrinkerClass n | ¬ IsFlatHyperplane n S} := by
  rw [nonFlatSelfShrinkerClass]

@[simp] theorem mem_nonFlatSelfShrinkerClass_iff {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    S ∈ nonFlatSelfShrinkerClass n ↔ S ∈ selfShrinkerClass n ∧ ¬ IsFlatHyperplane n S := by
  rw [nonFlatSelfShrinkerClass, mem_ofPred_eq]

/-- Colding–Minicozzi's Gaussian `F`-functional
`F(S) = (4π)^{-n/2} ∫_S e^{-|x|^2 / 4} dℋ^n(x)` of a hypersurface `S ⊆ ℝ^{n+1}`. -/
noncomputable def shrinkerFFunctional (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ≥0∞ :=
  measureGaussianArea n 0 1 (μHE[n].restrict S)

theorem shrinkerFFunctional_def (n : ℕ) :
    shrinkerFFunctional n = fun S ↦ measureGaussianArea n 0 1 (μHE[n].restrict S) := by
  ext S; rw [shrinkerFFunctional]

@[simp] theorem shrinkerFFunctional_apply (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    shrinkerFFunctional n S = measureGaussianArea n 0 1 (μHE[n].restrict S) := by
  rw [shrinkerFFunctional]

/-- Colding–Minicozzi entropy `λ(S) = sup_{x₀, σ > 0} F_{x₀, σ}(S)` of `S ⊆ ℝ^{n+1}`. -/
noncomputable def hypersurfaceEntropy (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ≥0∞ :=
  measureEntropy n (μHE[n].restrict S)

theorem hypersurfaceEntropy_def (n : ℕ) :
    hypersurfaceEntropy n = fun S ↦ measureEntropy n (μHE[n].restrict S) := by
  ext S; rw [hypersurfaceEntropy]

@[simp] theorem hypersurfaceEntropy_apply (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    hypersurfaceEntropy n S = measureEntropy n (μHE[n].restrict S) := by
  rw [hypersurfaceEntropy]

/-- The entropy-bounded self-shrinker class `S_n(Λ) = {S ∈ S_n | λ(S) < Λ}`. -/
def selfShrinkerClassEntropyLt (n : ℕ) (Λ : ℝ≥0∞) :
    Set (Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  {S ∈ selfShrinkerClass n | hypersurfaceEntropy n S < Λ}

theorem selfShrinkerClassEntropyLt_def (n : ℕ) (Λ : ℝ≥0∞) :
    selfShrinkerClassEntropyLt n Λ = {S ∈ selfShrinkerClass n | hypersurfaceEntropy n S < Λ} := by
  rw [selfShrinkerClassEntropyLt]

@[simp] theorem mem_selfShrinkerClassEntropyLt_iff {n : ℕ} {Λ : ℝ≥0∞}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    S ∈ selfShrinkerClassEntropyLt n Λ ↔ S ∈ selfShrinkerClass n ∧ hypersurfaceEntropy n S < Λ := by
  rw [selfShrinkerClassEntropyLt, mem_ofPred_eq]

/-- A pair `(S, Ω)` is a self-shrinker pair if `S ∈ S_n`, `Ω` is a connected regular open
set (`IsOpen Ω`, `IsConnected Ω`, `interior (closure Ω) = Ω`), and `∂Ω = S`. -/
def IsSelfShrinkerPair (n : ℕ) (S Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  S ∈ selfShrinkerClass n ∧ IsOpen Ω ∧ IsConnected Ω ∧ interior (closure Ω) = Ω ∧ frontier Ω = S

theorem isSelfShrinkerPair_def (n : ℕ) (S Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsSelfShrinkerPair n S Ω =
      (S ∈ selfShrinkerClass n ∧ IsOpen Ω ∧ IsConnected Ω ∧
        interior (closure Ω) = Ω ∧ frontier Ω = S) := by
  rw [IsSelfShrinkerPair]

@[simp] theorem isSelfShrinkerPair_iff {n : ℕ} {S Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsSelfShrinkerPair n S Ω ↔
      S ∈ selfShrinkerClass n ∧ IsOpen Ω ∧ IsConnected Ω ∧
        interior (closure Ω) = Ω ∧ frontier Ω = S := by
  rw [IsSelfShrinkerPair]

theorem shrinkerFFunctional_le_hypersurfaceEntropy (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    shrinkerFFunctional n S ≤ hypersurfaceEntropy n S := by
  rw [shrinkerFFunctional_apply, hypersurfaceEntropy_apply]
  exact measureGaussianArea_le_measureEntropy one_pos _

theorem shrinkerFFunctional_empty (n : ℕ) :
    shrinkerFFunctional n (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  simp [shrinkerFFunctional_apply]

theorem hypersurfaceEntropy_empty (n : ℕ) :
    hypersurfaceEntropy n (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  simp [hypersurfaceEntropy_apply]

theorem shrinkerFFunctional_mono {n : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : S₁ ⊆ S₂) : shrinkerFFunctional n S₁ ≤ shrinkerFFunctional n S₂ :=
  measureGaussianArea_mono (Measure.restrict_mono hS le_rfl)

theorem hypersurfaceEntropy_mono {n : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : S₁ ⊆ S₂) : hypersurfaceEntropy n S₁ ≤ hypersurfaceEntropy n S₂ :=
  measureEntropy_mono (Measure.restrict_mono hS le_rfl)

theorem hypersurfaceEntropy_flatPlane {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hW : Module.finrank ℝ W = n) :
    hypersurfaceEntropy n (W : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 1 := by
  rw [hypersurfaceEntropy_apply, ← varifoldWeight_flatPlaneVarifold W hW,
    ← coldingMinicozziEntropy_def, coldingMinicozziEntropy_flatPlaneVarifold W hW]

theorem shrinkerFFunctional_flatPlane {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hW : Module.finrank ℝ W = n) :
    shrinkerFFunctional n (W : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 1 := by
  have hint : Integrable (gaussianVarifoldWeight (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (varifoldWeight n (flatPlaneVarifold n W)) := by
    by_contra hnot
    have h0 : gaussianAreaFunctional n 0 1 (flatPlaneVarifold n W) = 0 := by
      rw [gaussianAreaFunctional_def, integral_undef hnot, mul_zero]
    rw [gaussianAreaFunctional_flatPlaneVarifold W hW 0 one_pos] at h0
    exact (Real.exp_pos _).ne' h0
  rw [shrinkerFFunctional_apply, ← varifoldWeight_flatPlaneVarifold W hW,
    ← gaussianAreaENNReal_def, gaussianAreaENNReal_eq_ofReal_gaussianAreaFunctional one_pos hint,
    (gaussianAreaFunctional_flatPlaneVarifold_eq_one_iff W hW 0 one_pos).mpr W.zero_mem,
    ENNReal.ofReal_one]

theorem isFlatHyperplane_coordPlane (n : ℕ) :
    IsFlatHyperplane n (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  isFlatHyperplane_iff.mpr ⟨coordPlaneSubmodule (n + 1) n,
    finrank_coordPlaneSubmodule (Nat.le_succ n), 0, by simp⟩

theorem not_isFlatHyperplane_empty (n : ℕ) :
    ¬ IsFlatHyperplane n (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rintro ⟨W, _, x₀, h⟩
  have hmem : (0 : EuclideanSpace ℝ (Fin (n + 1))) + x₀ ∈ (∅ : Set _) := h ▸ ⟨0, W.zero_mem, rfl⟩
  exact notMem_empty _ hmem

theorem not_isFlatHyperplane_sphere {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsFlatHyperplane n
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (Real.sqrt (2 * (n : ℝ)))) := by
  rintro ⟨W, hW, x₀, h⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ ∈ W, w₀ ≠ 0 := by
    by_contra! hall
    have hW0 : W = ⊥ :=
      Submodule.ext fun x ↦ ⟨fun hx ↦ hall x hx, fun hx ↦ (Submodule.mem_bot ℝ).mp hx ▸ W.zero_mem⟩
    rw [hW0, finrank_bot] at hW; omega
  let t : ℝ := (Real.sqrt (2 * (n : ℝ)) + ‖x₀‖ + 1) / ‖w₀‖
  have hmem : t • w₀ + x₀ ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (Real.sqrt (2 * (n : ℝ))) :=
    h ▸ ⟨t • w₀, W.smul_mem t hw₀.1, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hmem
  have hnorm_ge : Real.sqrt (2 * (n : ℝ)) + 1 ≤ ‖t • w₀ + x₀‖ := by
    have htw : ‖t • w₀‖ = Real.sqrt (2 * (n : ℝ)) + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw₀.2)]
    have htri : ‖t • w₀‖ ≤ ‖t • w₀ + x₀‖ + ‖x₀‖ := by
      simpa [norm_neg] using norm_add_le (t • w₀ + x₀) (-x₀)
    linarith
  linarith

theorem coordPlane_notMem_nonFlatSelfShrinkerClass (n : ℕ) :
    (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∉
      nonFlatSelfShrinkerClass n :=
  fun h ↦ (mem_nonFlatSelfShrinkerClass_iff.mp h).2 (isFlatHyperplane_coordPlane n)

theorem coordPlane_mem_selfShrinkerClassEntropyLt {n : ℕ} {Λ : ℝ≥0∞} (hΛ : 1 < Λ) :
    (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∈
      selfShrinkerClassEntropyLt n Λ := by
  refine mem_selfShrinkerClassEntropyLt_iff.mpr
    ⟨mem_selfShrinkerClass_iff.mpr (isSmoothSelfShrinkerHypersurface_coordPlane n), ?_⟩
  rwa [hypersurfaceEntropy_flatPlane _ (finrank_coordPlaneSubmodule (Nat.le_succ n))]

theorem coordPlane_notMem_selfShrinkerClassEntropyLt_one (n : ℕ) :
    (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∉
      selfShrinkerClassEntropyLt n 1 := by
  intro h
  have hlt := (mem_selfShrinkerClassEntropyLt_iff.mp h).2
  rw [hypersurfaceEntropy_flatPlane _ (finrank_coordPlaneSubmodule (Nat.le_succ n))] at hlt
  exact lt_irrefl 1 hlt

theorem isSelfShrinkerPair_coordPlane (n : ℕ) :
    IsSelfShrinkerPair n
      (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))
      {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x ⟨n, Nat.lt_succ_self n⟩} := by
  let i₀ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let Ω : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | 0 < x i₀}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀)
  have hcl : closure Ω = {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ x i₀} := by
    refine Subset.antisymm
      (closure_minimal (fun x (hx : 0 < x i₀) ↦ hx.le)
        (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀)))
      fun x (hx : 0 ≤ x i₀) ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    refine ⟨x + (ε / 2) • EuclideanSpace.single i₀ (1 : ℝ), ?_, ?_⟩
    · change 0 < (x + (ε / 2) • EuclideanSpace.single i₀ (1 : ℝ)) i₀
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      simp [i₀]; linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
      linarith
  have hΩ_ne : Ω.Nonempty := ⟨EuclideanSpace.single i₀ (1 : ℝ), by
    change 0 < (EuclideanSpace.single i₀ (1 : ℝ)) i₀; simp [i₀]⟩
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x i₀ := hx
    have hy' : 0 < y i₀ := hy
    change 0 < (a • x + b • y) i₀
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy'
    · have : 0 ≤ b * y i₀ := mul_nonneg hb (le_of_lt hy')
      have : 0 < a * x i₀ := mul_pos ha' hx'
      linarith
  have hΩ_conn : IsConnected Ω := hΩ_conv.isConnected hΩ_ne
  have hΩ_reg : interior (closure Ω) = Ω := by
    rw [hcl]
    refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal (fun x (h : 0 < x i₀) ↦ h.le) hΩ_open)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hmem : x - (ε / 2) • EuclideanSpace.single i₀ (1 : ℝ) ∈
        {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y i₀} := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
      linarith
    change 0 ≤ (x - (ε / 2) • EuclideanSpace.single i₀ (1 : ℝ)) i₀ at hmem
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte,
      mul_one] at hmem
    change 0 < x i₀; linarith
  refine isSelfShrinkerPair_iff.mpr
    ⟨mem_selfShrinkerClass_iff.mpr (isSmoothSelfShrinkerHypersurface_coordPlane n),
      hΩ_open, hΩ_conn, hΩ_reg, ?_⟩
  rw [frontier, hcl, hΩ_open.interior_eq]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨hx0, hxle⟩
    change ¬ (0 < x i₀) at hxle
    rw [not_lt] at hxle
    rw [mem_coordPlaneSubmodule_iff]
    intro i hi
    have hieq : i = i₀ := Fin.ext (by dsimp [i₀]; have := i.isLt; omega)
    rw [hieq]; exact le_antisymm hxle hx0
  · intro hx
    have hxeq := mem_coordPlaneSubmodule_iff.mp hx i₀ le_rfl
    refine ⟨hxeq.ge, ?_⟩
    change ¬ (0 < x i₀)
    rw [not_lt]; exact hxeq.le

theorem not_isSelfShrinkerPair_empty (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ¬ IsSelfShrinkerPair n S ∅ := by
  intro h
  rcases isSelfShrinkerPair_iff.mp h with ⟨_, _, hconn, _, _⟩
  exact not_nonempty_empty hconn.1

/-- Negative witness: the disconnected two-sided complement `Sᶜ` of the coordinate hyperplane is
not a self-shrinker pair. -/
theorem not_isSelfShrinkerPair_compl_coordPlane (n : ℕ) :
    ¬ IsSelfShrinkerPair n
      (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ := by
  intro h
  rcases isSelfShrinkerPair_iff.mp h with ⟨_, _, hconn, _, _⟩
  let i₀ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | 0 < x i₀}
  let V : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | x i₀ < 0}
  have hU : IsOpen U := isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀)
  have hV : IsOpen V := isOpen_lt (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀) continuous_const
  have hcov : (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ ⊆ U ∪ V := by
    intro x hx
    have hne : x i₀ ≠ 0 := by
      intro h0
      apply hx
      rw [SetLike.mem_coe, mem_coordPlaneSubmodule_iff]
      intro i hi
      have hieq : i = i₀ := Fin.ext (by dsimp [i₀]; have := i.isLt; omega)
      rwa [hieq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  have hU_ne :
      ((coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ ∩ U).Nonempty := by
    refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_, by
      change 0 < (EuclideanSpace.single i₀ (1 : ℝ)) i₀; simp [i₀]⟩
    intro hm
    have h0 := mem_coordPlaneSubmodule_iff.mp hm i₀ le_rfl
    simp [i₀] at h0
  have hV_ne :
      ((coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ ∩ V).Nonempty := by
    refine ⟨EuclideanSpace.single i₀ (-1 : ℝ), ?_, by
      change (EuclideanSpace.single i₀ (-1 : ℝ)) i₀ < 0; simp [i₀]⟩
    intro hm
    have h0 := mem_coordPlaneSubmodule_iff.mp hm i₀ le_rfl
    simp [i₀] at h0
  obtain ⟨x, _, hxU, hxV⟩ := hconn.2 U V hU hV hcov hU_ne hV_ne
  have hxU' : 0 < x i₀ := hxU
  have hxV' : x i₀ < 0 := hxV
  exact lt_asymm hxU' hxV'

end ShrinkerClasses

/-! ### 2. Asymptotic Cone at Zero `√0 S` -/

section AsymptoticCone

/-- The asymptotic cone at zero `√0 S` of `S ⊆ E`, consisting of points `x ∈ E` approximated by
`√(-t) • y` (`y ∈ S`) as `t ↗ 0`. -/
def selfShrinkerConeAtZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) : Set E :=
  {x | ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) 0, ∃ y ∈ S, dist (Real.sqrt (-t) • y) x < ε}

theorem selfShrinkerConeAtZero_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) :
    selfShrinkerConeAtZero S =
      {x | ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) 0, ∃ y ∈ S, dist (Real.sqrt (-t) • y) x < ε} := by
  rw [selfShrinkerConeAtZero]

@[simp] theorem mem_selfShrinkerConeAtZero_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {x : E} :
    x ∈ selfShrinkerConeAtZero S ↔
      ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) 0, ∃ y ∈ S, dist (Real.sqrt (-t) • y) x < ε := by
  rw [selfShrinkerConeAtZero, mem_ofPred_eq]

@[simp] theorem selfShrinkerConeAtZero_empty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : selfShrinkerConeAtZero (∅ : Set E) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨δ, hδ, ht⟩ := (mem_selfShrinkerConeAtZero_iff.mp hx) 1 one_pos
  obtain ⟨y, hy, _⟩ := ht (-δ / 2) ⟨by linarith, by linarith⟩
  exact notMem_empty y hy

theorem selfShrinkerConeAtZero_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) :
    selfShrinkerConeAtZero S₁ ⊆ selfShrinkerConeAtZero S₂ := fun _ hx ε hε ↦ by
  obtain ⟨δ, hδ, ht⟩ := (mem_selfShrinkerConeAtZero_iff.mp hx) ε hε
  exact ⟨δ, hδ, fun t htI ↦ by obtain ⟨y, hy, hd⟩ := ht t htI; exact ⟨y, hS hy, hd⟩⟩

theorem isClosed_selfShrinkerConeAtZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) : IsClosed (selfShrinkerConeAtZero S) := by
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun x hx ↦ mem_selfShrinkerConeAtZero_iff.mpr fun ε hε ↦ ?_)
    subset_closure
  obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, ht⟩ := (mem_selfShrinkerConeAtZero_iff.mp hz) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t htI ↦ ?_⟩
  obtain ⟨y, hy, hdyz⟩ := ht t htI
  rw [dist_comm] at hzx
  exact ⟨y, hy, (dist_triangle _ z x).trans_lt ((add_lt_add hdyz hzx).trans_eq (add_halves ε))⟩

theorem selfShrinkerConeAtZero_smul_invariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {c : ℝ} (hc : 0 < c) {x : E}
    (hx : x ∈ selfShrinkerConeAtZero S) : c • x ∈ selfShrinkerConeAtZero S := by
  refine mem_selfShrinkerConeAtZero_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, ht₁⟩ := (mem_selfShrinkerConeAtZero_iff.mp hx) (ε / c) (div_pos hε hc)
  refine ⟨c ^ 2 * δ₁, mul_pos (sq_pos_of_pos hc) hδ₁, fun t ⟨htl, htr⟩ ↦ ?_⟩
  have hc2 : (0 : ℝ) < c ^ 2 := sq_pos_of_pos hc
  obtain ⟨y, hy, hdist⟩ :=
    ht₁ (t / c ^ 2) ⟨(lt_div_iff₀ hc2).mpr (by linarith), div_neg_of_neg_of_pos htr hc2⟩
  have hsqrt : Real.sqrt (-t) = c * Real.sqrt (-(t / c ^ 2)) := by
    rw [show -t = c ^ 2 * (-(t / c ^ 2)) by field_simp,
      Real.sqrt_mul (sq_nonneg c) _, Real.sqrt_sq hc.le]
  refine ⟨y, hy, ?_⟩
  rw [hsqrt, mul_smul, dist_smul₀, Real.norm_of_nonneg hc.le]
  exact (mul_lt_mul_of_pos_left hdist hc).trans_eq (mul_div_cancel₀ ε hc.ne')

theorem zero_mem_selfShrinkerConeAtZero_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hne : S.Nonempty) :
    (0 : E) ∈ selfShrinkerConeAtZero S := by
  obtain ⟨y₀, hy₀⟩ := hne
  refine mem_selfShrinkerConeAtZero_iff.mpr fun ε hε ↦ ?_
  refine ⟨(ε / (‖y₀‖ + 1)) ^ 2, sq_pos_of_pos (by positivity), fun t ⟨htl, htr⟩ ↦ ⟨y₀, hy₀, ?_⟩⟩
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : Real.sqrt (-t) < ε / (‖y₀‖ + 1) :=
    (Real.sqrt_lt_sqrt (neg_nonneg.mpr htr.le)
      (by linarith)).trans_eq (Real.sqrt_sq (by positivity))
  calc Real.sqrt (-t) * ‖y₀‖
      < (ε / (‖y₀‖ + 1)) * (‖y₀‖ + 1) := by
        nlinarith [norm_nonneg y₀, show (0 : ℝ) < ε / (‖y₀‖ + 1) by positivity]
    _ = ε := div_mul_cancel₀ ε (by positivity)

theorem selfShrinkerConeAtZero_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hbd : Bornology.IsBounded S) (hne : S.Nonempty) :
    selfShrinkerConeAtZero S = {0} := by
  refine Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr (zero_mem_selfShrinkerConeAtZero_of_nonempty hne))
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  have hR' : ∀ y ∈ S, ‖y‖ ≤ max R 0 := fun y hy ↦
    (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
  by_contra hx0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨δ, hδ, ht⟩ := (mem_selfShrinkerConeAtZero_iff.mp hx) (‖x‖ / 2) (half_pos hx_pos)
  set δ' : ℝ := min δ ((‖x‖ / (2 * (max R 0 + 1))) ^ 2)
  have hδ' : 0 < δ' := lt_min hδ (sq_pos_of_pos (by positivity))
  obtain ⟨y, hy, hdist⟩ :=
    ht (-δ' / 2) ⟨by linarith [min_le_left δ ((‖x‖ / (2 * (max R 0 + 1))) ^ 2)], by linarith⟩
  have hsq : Real.sqrt (-(-δ' / 2)) < ‖x‖ / (2 * (max R 0 + 1)) :=
    (Real.sqrt_lt_sqrt (by linarith)
      (by linarith [min_le_right δ ((‖x‖ / (2 * (max R 0 + 1))) ^ 2)])).trans_eq
      (Real.sqrt_sq (by positivity))
  have hy_norm : ‖Real.sqrt (-(-δ' / 2)) • y‖ < ‖x‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (-(-δ' / 2)) * ‖y‖
        < (‖x‖ / (2 * (max R 0 + 1))) * (max R 0 + 1) := by
          nlinarith [hR' y hy, norm_nonneg y, show (0 : ℝ) < ‖x‖ / (2 * (max R 0 +
            1)) by positivity]
      _ = ‖x‖ / 2 := by field_simp
  have htri : ‖x‖ ≤ ‖Real.sqrt (-(-δ' / 2)) • y‖ + dist (Real.sqrt (-(-δ' / 2)) • y) x := by
    rw [dist_eq_norm, norm_sub_rev]
    simpa using norm_add_le (Real.sqrt (-(-δ' / 2)) • y) (x - Real.sqrt (-(-δ' / 2)) • y)
  linarith

theorem selfShrinkerConeAtZero_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) :
    selfShrinkerConeAtZero (W : Set E) = (W : Set E) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ε hε ↦ ?_)
  · rw [← W.isClosed_of_finiteDimensional.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, ht⟩ := (mem_selfShrinkerConeAtZero_iff.mp hx) ε hε
    obtain ⟨y, hy, hdist⟩ := ht (-δ / 2) ⟨by linarith, by linarith⟩
    exact ⟨Real.sqrt (-(-δ / 2)) • y, W.smul_mem _ hy, by simpa [dist_comm] using hdist⟩
  · refine ⟨1, one_pos, fun t ⟨_, htr⟩ ↦ ?_⟩
    have hs_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr htr)
    refine ⟨(Real.sqrt (-t))⁻¹ • x, W.smul_mem _ hx, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, dist_self]; exact hε

theorem selfShrinkerConeAtZero_affineSubspace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) (x₀ : E) :
    selfShrinkerConeAtZero ((fun w ↦ w + x₀) '' (W : Set E)) = (W : Set E) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ε hε ↦ ?_)
  · rw [← W.isClosed_of_finiteDimensional.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, ht⟩ := (mem_selfShrinkerConeAtZero_iff.mp hx) (ε / 2) (half_pos hε)
    set δ' : ℝ := min δ ((ε / (2 * (‖x₀‖ + 1))) ^ 2)
    have hδ' : 0 < δ' := lt_min hδ (sq_pos_of_pos (by positivity))
    obtain ⟨_, ⟨w, hw, rfl⟩, hdist⟩ :=
      ht (-δ' / 2) ⟨by linarith [min_le_left δ ((ε / (2 * (‖x₀‖ + 1))) ^ 2)], by linarith⟩
    refine ⟨Real.sqrt (-(-δ' / 2)) • w, W.smul_mem _ hw, ?_⟩
    have hsq : Real.sqrt (-(-δ' / 2)) < ε / (2 * (‖x₀‖ + 1)) :=
      (Real.sqrt_lt_sqrt (by linarith)
        (by linarith [min_le_right δ ((ε / (2 * (‖x₀‖ + 1))) ^ 2)])).trans_eq
        (Real.sqrt_sq (by positivity))
    have hx₀_bd : ‖Real.sqrt (-(-δ' / 2)) • x₀‖ < ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (-(-δ' / 2)) * ‖x₀‖
          < (ε / (2 * (‖x₀‖ + 1))) * (‖x₀‖ + 1) := by
            nlinarith [norm_nonneg x₀, show (0 : ℝ) < ε / (2 * (‖x₀‖ + 1)) by positivity]
        _ = ε / 2 := by field_simp
    rw [dist_eq_norm, smul_add] at hdist
    calc dist x (Real.sqrt (-(-δ' / 2)) • w)
        = ‖(x - (Real.sqrt (-(-δ' / 2)) • w + Real.sqrt (-(-δ' / 2)) • x₀)) +
            Real.sqrt (-(-δ' / 2)) • x₀‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖x - (Real.sqrt (-(-δ' / 2)) • w + Real.sqrt (-(-δ' / 2)) • x₀)‖ +
            ‖Real.sqrt (-(-δ' / 2)) • x₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm, norm_sub_rev] using hdist) hx₀_bd
      _ = ε := add_halves ε
  · refine ⟨(ε / (‖x₀‖ + 1)) ^ 2, sq_pos_of_pos (by positivity), fun t ⟨htl, htr⟩ ↦ ?_⟩
    have hs_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr htr)
    refine ⟨(Real.sqrt (-t))⁻¹ • x + x₀, ⟨(Real.sqrt (-t))⁻¹ • x, W.smul_mem _ hx, rfl⟩, ?_⟩
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hsq : Real.sqrt (-t) < ε / (‖x₀‖ + 1) :=
      (Real.sqrt_lt_sqrt (neg_nonneg.mpr htr.le)
        (by linarith)).trans_eq (Real.sqrt_sq (by positivity))
    calc Real.sqrt (-t) * ‖x₀‖
        < (ε / (‖x₀‖ + 1)) * (‖x₀‖ + 1) := by
          nlinarith [norm_nonneg x₀, show (0 : ℝ) < ε / (‖x₀‖ + 1) by positivity]
      _ = ε := div_mul_cancel₀ ε (by positivity)

theorem selfShrinkerConeAtZero_coordPlane (n : ℕ) :
    selfShrinkerConeAtZero
      (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  selfShrinkerConeAtZero_submodule _

theorem not_mem_selfShrinkerConeAtZero_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    v ∉ selfShrinkerConeAtZero (Metric.closedBall (0 : E) 1) := by
  rw [selfShrinkerConeAtZero_of_isBounded isBounded_closedBall ⟨0, mem_closedBall_self zero_le_one⟩]
  exact hv

end AsymptoticCone

/-! ### 3. Curvature Conventions, `L^2_W` Inner Product, and Stability Operator `L` -/

section CurvatureAndWeightedInner

/-- Scalar shrinker mean curvature `H(x) + (1 / 2) ⟪x, ν(x)⟫` with respect to a normal field `ν`. -/
noncomputable def shrinkerScalarMeanCurvature {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E → ℝ) (ν : E → E) (x : E) : ℝ :=
  H x + (1 / 2 : ℝ) * ⟪x, ν x⟫_ℝ

theorem shrinkerScalarMeanCurvature_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → ℝ) (ν : E → E) :
    shrinkerScalarMeanCurvature H ν = fun x ↦ H x + (1 / 2 : ℝ) * ⟪x, ν x⟫_ℝ := by
  ext x; rw [shrinkerScalarMeanCurvature]

@[simp] theorem shrinkerScalarMeanCurvature_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E → ℝ) (ν : E → E) (x : E) :
    shrinkerScalarMeanCurvature H ν x = H x + (1 / 2 : ℝ) * ⟪x, ν x⟫_ℝ := by
  rw [shrinkerScalarMeanCurvature]

theorem shrinkerScalarMeanCurvature_orthogonal_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v x : E} (hx : ⟪x, v⟫_ℝ = 0) :
    shrinkerScalarMeanCurvature (fun _ ↦ 0) (fun _ ↦ v) x = 0 := by
  simp [shrinkerScalarMeanCurvature_apply, hx]

theorem shrinkerScalarMeanCurvature_sphere_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) {x : E}
    (hx : ‖x‖ = Real.sqrt (2 * (n : ℝ))) :
    shrinkerScalarMeanCurvature (fun _ ↦ Real.sqrt ((n : ℝ) / 2))
      (fun z ↦ -(Real.sqrt (2 * (n : ℝ)))⁻¹ • z) x = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [shrinkerScalarMeanCurvature_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, hx, Real.sq_sqrt (by positivity)]
  have h1 : (Real.sqrt (2 * (n : ℝ)))⁻¹ * (2 * (n : ℝ)) = Real.sqrt (2 * (n : ℝ)) := by
    calc (Real.sqrt (2 * (n : ℝ)))⁻¹ * (2 * (n : ℝ))
        = (Real.sqrt (2 * (n : ℝ)))⁻¹ * (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ))) := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ = Real.sqrt (2 * (n : ℝ)) := by field_simp [hsq_pos.ne']
  have h2 : (1 / 2 : ℝ) * Real.sqrt (2 * (n : ℝ)) = Real.sqrt ((n : ℝ) / 2) := by
    rw [show (2 * (n : ℝ)) = 4 * ((n : ℝ) / 2) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [neg_mul, mul_neg, h1, h2, add_neg_cancel]

theorem shrinkerScalarMeanCurvature_shiftedPlane_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    shrinkerScalarMeanCurvature (fun _ ↦ 0) (fun _ ↦ v) v ≠ 0 := by
  simp [shrinkerScalarMeanCurvature_apply, hv]

/-- Gaussian weighted `L^2_W` inner product
`⟨u, v⟩_{L^2_W(S)} = (4π)^{-n/2} ∫_S u(x) v(x) e^{-|x|^2 / 4} dℋ^n(x)` on `S ⊆ ℝ^{n+1}`. -/
noncomputable def gaussianWeightedInner (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(n : ℝ) / 2) *
    ∫ x in S, u x * v x * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) ∂μHE[n]

theorem gaussianWeightedInner_def (n : ℕ) :
    gaussianWeightedInner n = fun S u v ↦
      (4 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ x in S, u x * v x * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) ∂μHE[n] := by
  ext S u v; rw [gaussianWeightedInner]

@[simp] theorem gaussianWeightedInner_apply (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedInner n S u v =
      (4 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ x in S, u x * v x * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) ∂μHE[n] := by
  rw [gaussianWeightedInner]

/-- Gaussian weighted `L^2_W` squared norm `‖u‖_{L^2_W(S)}^2 = ⟨u, u⟩_{L^2_W(S)}`. -/
noncomputable def gaussianWeightedNormSq (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ :=
  gaussianWeightedInner n S u u

theorem gaussianWeightedNormSq_def (n : ℕ) :
    gaussianWeightedNormSq n = fun S u ↦ gaussianWeightedInner n S u u := by
  ext S u; rw [gaussianWeightedNormSq]

@[simp] theorem gaussianWeightedNormSq_apply (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedNormSq n S u = gaussianWeightedInner n S u u := by
  rw [gaussianWeightedNormSq]

theorem gaussianWeightedInner_comm (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedInner n S u v = gaussianWeightedInner n S v u := by
  simp only [gaussianWeightedInner_apply]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

theorem gaussianWeightedNormSq_nonneg (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : 0 ≤ gaussianWeightedNormSq n S u := by
  rw [gaussianWeightedNormSq_apply, gaussianWeightedInner_apply]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (integral_nonneg fun x ↦ mul_nonneg (mul_self_nonneg (u x)) (Real.exp_nonneg _))

theorem gaussianWeightedInner_zero_left (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedInner n S 0 v = 0 := by simp [gaussianWeightedInner_apply]

theorem gaussianWeightedInner_zero_right (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedInner n S u 0 = 0 := by simp [gaussianWeightedInner_apply]

theorem gaussianWeightedNormSq_zero (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    gaussianWeightedNormSq n S 0 = 0 := by simp [gaussianWeightedNormSq_apply]

theorem gaussianWeightedInner_empty (n : ℕ)
    (u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedInner n ∅ u v = 0 := by simp [gaussianWeightedInner_apply]

theorem gaussianWeightedNormSq_empty (n : ℕ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedNormSq n ∅ u = 0 := by simp [gaussianWeightedNormSq_apply]

theorem gaussianWeightedInner_smul_left (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (c : ℝ) (u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedInner n S (c • u) v = c * gaussianWeightedInner n S u v := by
  simp only [gaussianWeightedInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]; ring

theorem gaussianWeightedInner_smul_right (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (c : ℝ) (u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedInner n S u (c • v) = c * gaussianWeightedInner n S u v := by
  rw [gaussianWeightedInner_comm, gaussianWeightedInner_smul_left, gaussianWeightedInner_comm]

theorem gaussianWeightedNormSq_smul (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (c : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gaussianWeightedNormSq n S (c • u) = c ^ 2 * gaussianWeightedNormSq n S u := by
  rw [gaussianWeightedNormSq_apply, gaussianWeightedInner_smul_left,
    gaussianWeightedInner_smul_right, ← gaussianWeightedNormSq_apply]; ring

theorem gaussianWeightedInner_add_left (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    {u₁ u₂ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u₁ x * v x * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) S μHE[n])
    (h₂ : IntegrableOn (fun x ↦ u₂ x * v x * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) S μHE[n]) :
    gaussianWeightedInner n S (u₁ + u₂) v =
      gaussianWeightedInner n S u₁ v + gaussianWeightedInner n S u₂ v := by
  simp only [gaussianWeightedInner_apply, Pi.add_apply, add_mul]
  rw [integral_add h₁.integrable h₂.integrable, mul_add]

theorem gaussianWeightedInner_add_right (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    {u v₁ v₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u x * v₁ x * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) S μHE[n])
    (h₂ : IntegrableOn (fun x ↦ u x * v₂ x * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) S μHE[n]) :
    gaussianWeightedInner n S u (v₁ + v₂) =
      gaussianWeightedInner n S u v₁ + gaussianWeightedInner n S u v₂ := by
  rw [gaussianWeightedInner_comm, gaussianWeightedInner_add_left n S
    (h₁.congr (Eventually.of_forall fun x ↦ by ring))
    (h₂.congr (Eventually.of_forall fun x ↦ by ring)),
    gaussianWeightedInner_comm n S v₁ u, gaussianWeightedInner_comm n S v₂ u]

theorem gaussianWeightedInner_eq_shrinkerFFunctional (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hint : IntegrableOn (fun x ↦ Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) S μHE[n]) :
    ENNReal.ofReal (gaussianWeightedInner n S 1 1) = shrinkerFFunctional n S := by
  rw [gaussianWeightedInner_apply, shrinkerFFunctional_apply, measureGaussianArea_def]
  simp only [Pi.one_apply, one_mul, gaussianVarifoldWeight_apply, sub_zero, mul_one]
  have hcongr : ∫⁻ x in S, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 4)) ∂μHE[n] =
      ∫⁻ x in S, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) ∂μHE[n] :=
    lintegral_congr fun x ↦ by congr 2; ring
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]

theorem gaussianWeightedNormSq_coordPlane_one (n : ℕ) :
    gaussianWeightedNormSq n
      (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) 1 = 1 := by
  let W := coordPlaneSubmodule (n + 1) n
  have hW := finrank_coordPlaneSubmodule (Nat.le_succ n)
  have hint_var : Integrable (gaussianVarifoldWeight (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (varifoldWeight n (flatPlaneVarifold n W)) := by
    by_contra hnot
    have h0 : gaussianAreaFunctional n 0 1 (flatPlaneVarifold n W) = 0 := by
      rw [gaussianAreaFunctional_def, integral_undef hnot, mul_zero]
    rw [gaussianAreaFunctional_flatPlaneVarifold W hW 0 one_pos] at h0
    exact (Real.exp_pos _).ne' h0
  rw [varifoldWeight_flatPlaneVarifold W hW] at hint_var
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) (W : Set _) μHE[n] := by
    refine hint_var.congr (Eventually.of_forall fun x ↦ ?_)
    rw [gaussianVarifoldWeight_apply, sub_zero]; congr 1; ring
  have heq := gaussianWeightedInner_eq_shrinkerFFunctional n (W : Set _) hint
  rw [shrinkerFFunctional_flatPlane W hW, ← gaussianWeightedNormSq_apply,
    ← ENNReal.ofReal_one] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (gaussianWeightedNormSq_nonneg n (W : Set _) 1)
    zero_le_one).mp heq

end CurvatureAndWeightedInner

section StabilityOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F]

/-- Colding–Minicozzi's drift Laplacian `ℒ f = Δ f - (1 / 2) ⟨x^⊤, ∇ f⟩` for an immersion
`x : M → F` in the `e^{-|x|^2 / 4}` convention. -/
noncomputable def shrinkerDriftLaplacian (x : M → F) (f : M → ℝ) (p : M) : ℝ :=
  TauCeti.Manifold.laplaceBeltrami I f p -
    (1 / 2 : ℝ) * inner ℝ (TauCeti.Manifold.positionTangential I x p)
      (TauCeti.Manifold.mgradient I f p)

theorem shrinkerDriftLaplacian_def (x : M → F) :
    shrinkerDriftLaplacian I x = fun f p ↦
      TauCeti.Manifold.laplaceBeltrami I f p -
        (1 / 2 : ℝ) * inner ℝ (TauCeti.Manifold.positionTangential I x p)
          (TauCeti.Manifold.mgradient I f p) := by
  ext f p; rw [shrinkerDriftLaplacian]

@[simp] theorem shrinkerDriftLaplacian_apply (x : M → F) (f : M → ℝ) (p : M) :
    shrinkerDriftLaplacian I x f p =
      TauCeti.Manifold.laplaceBeltrami I f p -
        (1 / 2 : ℝ) * inner ℝ (TauCeti.Manifold.positionTangential I x p)
          (TauCeti.Manifold.mgradient I f p) := by
  rw [shrinkerDriftLaplacian]

theorem shrinkerDriftLaplacian_const (x : M → F) (c : ℝ) (p : M) :
    shrinkerDriftLaplacian I x (fun _ : M ↦ c) p = 0 := by
  simp [shrinkerDriftLaplacian_apply]

theorem shrinkerDriftLaplacian_add (x : M → F) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (p : M) :
    shrinkerDriftLaplacian I x (f + g) p =
      shrinkerDriftLaplacian I x f p + shrinkerDriftLaplacian I x g p := by
  rw [shrinkerDriftLaplacian_apply, shrinkerDriftLaplacian_apply, shrinkerDriftLaplacian_apply,
    TauCeti.Manifold.laplaceBeltrami_add I hf hg p,
    TauCeti.Manifold.mgradient_add (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)),
    Pi.add_apply, inner_add_right]
  ring

theorem shrinkerDriftLaplacian_smul (x : M → F) (c : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (p : M) :
    shrinkerDriftLaplacian I x (c • f) p = c * shrinkerDriftLaplacian I x f p := by
  rw [shrinkerDriftLaplacian_apply, shrinkerDriftLaplacian_apply,
    TauCeti.Manifold.laplaceBeltrami_smul I c hf p, TauCeti.Manifold.mgradient_smul,
    Pi.smul_apply, real_inner_smul_right]
  ring

end StabilityOperator

section StabilityOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Colding–Minicozzi's stability (Jacobi) operator
`L u = Δ u - (1 / 2) ⟨x^⊤, ∇ u⟩ + (|A|^2 + 1 / 2) u` for a codimension-one immersion `x : M → F`
with unit normal field `ν`. -/
noncomputable def shrinkerStabilityOperator (x : M → F)
    (ν : (p : M) → TangentSpace 𝓘(ℝ, F) (x p)) (u : M → ℝ) (p : M) : ℝ :=
  shrinkerDriftLaplacian I x u p +
    (TauCeti.Manifold.scalarSecondFundamentalFormNormSq I 𝓘(ℝ, F) x p (ν p) + 1 / 2) * u p

theorem shrinkerStabilityOperator_def (x : M → F)
    (ν : (p : M) → TangentSpace 𝓘(ℝ, F) (x p)) :
    shrinkerStabilityOperator I x ν = fun u p ↦
      shrinkerDriftLaplacian I x u p +
        (TauCeti.Manifold.scalarSecondFundamentalFormNormSq I 𝓘(ℝ, F) x p (ν p) + 1 / 2) * u p := by
  ext u p; rw [shrinkerStabilityOperator]

@[simp] theorem shrinkerStabilityOperator_apply (x : M → F)
    (ν : (p : M) → TangentSpace 𝓘(ℝ, F) (x p)) (u : M → ℝ) (p : M) :
    shrinkerStabilityOperator I x ν u p =
      shrinkerDriftLaplacian I x u p +
        (TauCeti.Manifold.scalarSecondFundamentalFormNormSq I 𝓘(ℝ, F) x p (ν p) + 1 / 2) * u p := by
  rw [shrinkerStabilityOperator]

theorem shrinkerStabilityOperator_neg_normal (x : M → F)
    (ν : (p : M) → TangentSpace 𝓘(ℝ, F) (x p)) (u : M → ℝ) (p : M) :
    shrinkerStabilityOperator I x (fun q ↦ -ν q) u p = shrinkerStabilityOperator I x ν u p := by
  rw [shrinkerStabilityOperator_apply, shrinkerStabilityOperator_apply,
    TauCeti.Manifold.scalarSecondFundamentalFormNormSq_neg]

theorem shrinkerStabilityOperator_const (x : M → F)
    (ν : (p : M) → TangentSpace 𝓘(ℝ, F) (x p)) (c : ℝ) (p : M) :
    shrinkerStabilityOperator I x ν (fun _ : M ↦ c) p =
      (TauCeti.Manifold.scalarSecondFundamentalFormNormSq I 𝓘(ℝ, F) x p (ν p) + 1 / 2) * c := by
  rw [shrinkerStabilityOperator_apply, shrinkerDriftLaplacian_const, zero_add]

theorem shrinkerStabilityOperator_add (x : M → F)
    (ν : (p : M) → TangentSpace 𝓘(ℝ, F) (x p)) {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v) (p : M) :
    shrinkerStabilityOperator I x ν (u + v) p =
      shrinkerStabilityOperator I x ν u p + shrinkerStabilityOperator I x ν v p := by
  simp only [shrinkerStabilityOperator_apply, shrinkerDriftLaplacian_add I x hu hv p, Pi.add_apply]
  ring

theorem shrinkerStabilityOperator_smul (x : M → F)
    (ν : (p : M) → TangentSpace 𝓘(ℝ, F) (x p)) (c : ℝ) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (p : M) :
    shrinkerStabilityOperator I x ν (c • u) p = c * shrinkerStabilityOperator I x ν u p := by
  simp only [shrinkerStabilityOperator_apply, shrinkerDriftLaplacian_smul I x c hu p,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem shrinkerStabilityOperator_euclideanSpaceIncl_one
    (ν : (p : EuclideanSpace ℝ (Fin 1)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (euclideanSpaceIncl 1 2 p))
    (p : EuclideanSpace ℝ (Fin 1)) :
    shrinkerStabilityOperator 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 1 2) ν (fun _ ↦ 1) p = 1 / 2 := by
  rw [shrinkerStabilityOperator_const,
    TauCeti.Manifold.scalarSecondFundamentalFormNormSq_euclideanSpaceIncl_eq_zero]
  ring

theorem shrinkerStabilityOperator_sphere_one (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    shrinkerStabilityOperator (𝓡 d)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
        EuclideanSpace ℝ (Fin (d + 1)))
      (TauCeti.Manifold.sphereOutwardNormal d) (fun _ ↦ 1) p = (d : ℝ) + 1 / 2 := by
  rw [shrinkerStabilityOperator_const, TauCeti.Manifold.scalarSecondFundamentalFormNormSq_sphere]
  ring

end StabilityOp

/-! ### 4. Weighted Hölder and Semi-Global Function-Space Norms -/

section WeightedHolderNorms

/-- Conically weighted `C^k_d` norm
`∑_{i=0}^k sup_{x ∈ S} |x|^{-d + i} |∇^i u(x)|` in `ℝ≥0∞`. -/
noncomputable def conicalWeightedCkNorm {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d : ℝ) (k : ℕ) (derivNorm : ℕ → E → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (k + 1), ⨆ x ∈ S, ENNReal.ofReal (‖x‖ ^ (-d + (i : ℝ)) * derivNorm i x)

theorem conicalWeightedCkNorm_def {E : Type*} [NormedAddCommGroup E] :
    (conicalWeightedCkNorm : Set E → ℝ → ℕ → (ℕ → E → ℝ) → ℝ≥0∞) =
      fun S d k derivNorm ↦
        ∑ i ∈ Finset.range (k + 1),
          ⨆ x ∈ S, ENNReal.ofReal (‖x‖ ^ (-d + (i : ℝ)) * derivNorm i x) := by
  ext S d k derivNorm; rw [conicalWeightedCkNorm]

@[simp] theorem conicalWeightedCkNorm_apply {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d : ℝ) (k : ℕ) (derivNorm : ℕ → E → ℝ) :
    conicalWeightedCkNorm S d k derivNorm =
      ∑ i ∈ Finset.range (k + 1),
        ⨆ x ∈ S, ENNReal.ofReal (‖x‖ ^ (-d + (i : ℝ)) * derivNorm i x) := by
  rw [conicalWeightedCkNorm]

/-- Conically weighted `C^{0, α}_d` Hölder seminorm
`sup_{x ≠ y ∈ S} (|x|^{d - α} + |y|^{d - α})^{-1} |f(x) - f(y)| / d_S(x, y)^α`. -/
noncomputable def conicalWeightedHolderSeminorm {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d α : ℝ) (distS : E → E → ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y),
    ENNReal.ofReal ((‖x‖ ^ (d - α) + ‖y‖ ^ (d - α))⁻¹ * (|f x - f y| / distS x y ^ α))

theorem conicalWeightedHolderSeminorm_def {E : Type*} [NormedAddCommGroup E] :
    (conicalWeightedHolderSeminorm : Set E → ℝ → ℝ → (E → E → ℝ) → (E → ℝ) → ℝ≥0∞) =
      fun S d α distS f ↦ ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y),
        ENNReal.ofReal ((‖x‖ ^ (d - α) + ‖y‖ ^ (d - α))⁻¹ * (|f x - f y| / distS x y ^ α)) := by
  ext S d α distS f; rw [conicalWeightedHolderSeminorm]

@[simp] theorem conicalWeightedHolderSeminorm_apply {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d α : ℝ) (distS : E → E → ℝ) (f : E → ℝ) :
    conicalWeightedHolderSeminorm S d α distS f =
      ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y),
        ENNReal.ofReal ((‖x‖ ^ (d - α) + ‖y‖ ^ (d - α))⁻¹ * (|f x - f y| / distS x y ^ α)) := by
  rw [conicalWeightedHolderSeminorm]

/-- Conically weighted `C^{k, α}_d` Hölder norm. -/
noncomputable def conicalWeightedHolderNorm {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ)
    (topDerivDiff : E → E → ℝ) : ℝ≥0∞ :=
  conicalWeightedCkNorm S d k derivNorm +
    ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y),
      ENNReal.ofReal
        ((‖x‖ ^ (d - (k : ℝ) - α) + ‖y‖ ^ (d - (k : ℝ) - α))⁻¹ *
          (topDerivDiff x y / distS x y ^ α))

theorem conicalWeightedHolderNorm_def {E : Type*} [NormedAddCommGroup E] :
    (conicalWeightedHolderNorm :
      Set E → ℝ → ℝ → ℕ → (E → E → ℝ) → (ℕ → E → ℝ) → (E → E → ℝ) → ℝ≥0∞) =
      fun S d α k distS derivNorm topDerivDiff ↦
        conicalWeightedCkNorm S d k derivNorm +
          ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y),
            ENNReal.ofReal
              ((‖x‖ ^ (d - (k : ℝ) - α) + ‖y‖ ^ (d - (k : ℝ) - α))⁻¹ *
                (topDerivDiff x y / distS x y ^ α)) := by
  ext S d α k distS derivNorm topDerivDiff; rw [conicalWeightedHolderNorm]

@[simp] theorem conicalWeightedHolderNorm_apply {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ)
    (topDerivDiff : E → E → ℝ) :
    conicalWeightedHolderNorm S d α k distS derivNorm topDerivDiff =
      conicalWeightedCkNorm S d k derivNorm +
        ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y),
          ENNReal.ofReal
            ((‖x‖ ^ (d - (k : ℝ) - α) + ‖y‖ ^ (d - (k : ℝ) - α))⁻¹ *
              (topDerivDiff x y / distS x y ^ α)) := by
  rw [conicalWeightedHolderNorm]

/-- Unweighted `C^{k, α}(S)` Hölder norm. -/
noncomputable def unweightedHolderNorm {E : Type*}
    (S : Set E) (α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ)
    (topDerivDiff : E → E → ℝ) : ℝ≥0∞ :=
  (∑ i ∈ Finset.range (k + 1), ⨆ x ∈ S, ENNReal.ofReal (derivNorm i x)) +
    ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y), ENNReal.ofReal (topDerivDiff x y / distS x y ^ α)

theorem unweightedHolderNorm_def {E : Type*} :
    (unweightedHolderNorm :
      Set E → ℝ → ℕ → (E → E → ℝ) → (ℕ → E → ℝ) → (E → E → ℝ) → ℝ≥0∞) =
      fun S α k distS derivNorm topDerivDiff ↦
        (∑ i ∈ Finset.range (k + 1), ⨆ x ∈ S, ENNReal.ofReal (derivNorm i x)) +
          ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y), ENNReal.ofReal (topDerivDiff x y / distS x y ^ α) := by
  ext S α k distS derivNorm topDerivDiff; rw [unweightedHolderNorm]

@[simp] theorem unweightedHolderNorm_apply {E : Type*}
    (S : Set E) (α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ)
    (topDerivDiff : E → E → ℝ) :
    unweightedHolderNorm S α k distS derivNorm topDerivDiff =
      (∑ i ∈ Finset.range (k + 1), ⨆ x ∈ S, ENNReal.ofReal (derivNorm i x)) +
        ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y), ENNReal.ofReal (topDerivDiff x y / distS x y ^ α) := by
  rw [unweightedHolderNorm]

/-- Semi-global cylindrical Hölder norm on `S ∩ B_{2R₀}(0)` and `S_cyl ∩ B_ρ(0)`. -/
noncomputable def semiGlobalCylNorm {E : Type*} [NormedAddCommGroup E]
    (S S_cyl : Set E) (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ)
    (topDerivDiff : E → E → ℝ) : ℝ≥0∞ :=
  unweightedHolderNorm (S ∩ Metric.ball 0 (2 * R₀)) α k distS derivNorm topDerivDiff +
    unweightedHolderNorm (S_cyl ∩ Metric.ball 0 ρ) α k distS derivNorm topDerivDiff

theorem semiGlobalCylNorm_def {E : Type*} [NormedAddCommGroup E] :
    (semiGlobalCylNorm :
      Set E → Set E → ℝ → ℝ → ℝ → ℕ → (E → E → ℝ) → (ℕ → E → ℝ) → (E → E → ℝ) → ℝ≥0∞) =
      fun S S_cyl R₀ ρ α k distS derivNorm topDerivDiff ↦
        unweightedHolderNorm (S ∩ Metric.ball 0 (2 * R₀)) α k distS derivNorm topDerivDiff +
          unweightedHolderNorm (S_cyl ∩ Metric.ball 0 ρ) α k distS derivNorm topDerivDiff := by
  ext S S_cyl R₀ ρ α k distS derivNorm topDerivDiff; rw [semiGlobalCylNorm]

@[simp] theorem semiGlobalCylNorm_apply {E : Type*} [NormedAddCommGroup E]
    (S S_cyl : Set E) (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ)
    (topDerivDiff : E → E → ℝ) :
    semiGlobalCylNorm S S_cyl R₀ ρ α k distS derivNorm topDerivDiff =
      unweightedHolderNorm (S ∩ Metric.ball 0 (2 * R₀)) α k distS derivNorm topDerivDiff +
        unweightedHolderNorm (S_cyl ∩ Metric.ball 0 ρ) α k distS derivNorm topDerivDiff := by
  rw [semiGlobalCylNorm]

/-- Semi-global shrinker Hölder norm combining `semiGlobalCylNorm` and the `d = 1` conical
weighted norm on `S_con`. -/
noncomputable def semiGlobalShrinkerNorm {E : Type*} [NormedAddCommGroup E]
    (S S_cyl S_con : Set E) (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ)
    (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) : ℝ≥0∞ :=
  semiGlobalCylNorm S S_cyl R₀ ρ α k distS derivNorm topDerivDiff +
    conicalWeightedHolderNorm S_con 1 α k distS derivNorm topDerivDiff

theorem semiGlobalShrinkerNorm_def {E : Type*} [NormedAddCommGroup E] :
    (semiGlobalShrinkerNorm :
      Set E → Set E → Set E → ℝ → ℝ → ℝ → ℕ → (E → E → ℝ) → (ℕ → E → ℝ) → (E → E → ℝ) → ℝ≥0∞) =
      fun S S_cyl S_con R₀ ρ α k distS derivNorm topDerivDiff ↦
        semiGlobalCylNorm S S_cyl R₀ ρ α k distS derivNorm topDerivDiff +
          conicalWeightedHolderNorm S_con 1 α k distS derivNorm topDerivDiff := by
  ext S S_cyl S_con R₀ ρ α k distS derivNorm topDerivDiff; rw [semiGlobalShrinkerNorm]

@[simp] theorem semiGlobalShrinkerNorm_apply {E : Type*} [NormedAddCommGroup E]
    (S S_cyl S_con : Set E) (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ)
    (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) :
    semiGlobalShrinkerNorm S S_cyl S_con R₀ ρ α k distS derivNorm topDerivDiff =
      semiGlobalCylNorm S S_cyl R₀ ρ α k distS derivNorm topDerivDiff +
        conicalWeightedHolderNorm S_con 1 α k distS derivNorm topDerivDiff := by
  rw [semiGlobalShrinkerNorm]

theorem conicalWeightedCkNorm_zero {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d : ℝ) (k : ℕ) : conicalWeightedCkNorm S d k 0 = 0 := by
  simp [conicalWeightedCkNorm_apply]

theorem conicalWeightedHolderSeminorm_const {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d α : ℝ) (distS : E → E → ℝ) (c : ℝ) :
    conicalWeightedHolderSeminorm S d α distS (fun _ ↦ c) = 0 := by
  simp [conicalWeightedHolderSeminorm_apply]

theorem conicalWeightedHolderSeminorm_zero {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d α : ℝ) (distS : E → E → ℝ) :
    conicalWeightedHolderSeminorm S d α distS 0 = 0 :=
  conicalWeightedHolderSeminorm_const S d α distS 0

theorem conicalWeightedHolderNorm_zero {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d α : ℝ) (k : ℕ) (distS : E → E → ℝ) :
    conicalWeightedHolderNorm S d α k distS 0 0 = 0 := by
  simp [conicalWeightedHolderNorm_apply]

theorem unweightedHolderNorm_zero {E : Type*}
    (S : Set E) (α : ℝ) (k : ℕ) (distS : E → E → ℝ) :
    unweightedHolderNorm S α k distS 0 0 = 0 := by
  simp [unweightedHolderNorm_apply]

theorem semiGlobalCylNorm_zero {E : Type*} [NormedAddCommGroup E]
    (S S_cyl : Set E) (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ) :
    semiGlobalCylNorm S S_cyl R₀ ρ α k distS 0 0 = 0 := by
  simp [semiGlobalCylNorm_apply]

theorem semiGlobalShrinkerNorm_zero {E : Type*} [NormedAddCommGroup E]
    (S S_cyl S_con : Set E) (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ) :
    semiGlobalShrinkerNorm S S_cyl S_con R₀ ρ α k distS 0 0 = 0 := by
  simp [semiGlobalShrinkerNorm_apply]

theorem conicalWeightedCkNorm_empty {E : Type*} [NormedAddCommGroup E]
    (d : ℝ) (k : ℕ) (derivNorm : ℕ → E → ℝ) :
    conicalWeightedCkNorm (∅ : Set E) d k derivNorm = 0 := by
  simp [conicalWeightedCkNorm_apply]

theorem conicalWeightedHolderSeminorm_empty {E : Type*} [NormedAddCommGroup E]
    (d α : ℝ) (distS : E → E → ℝ) (f : E → ℝ) :
    conicalWeightedHolderSeminorm (∅ : Set E) d α distS f = 0 := by
  simp [conicalWeightedHolderSeminorm_apply]

theorem conicalWeightedHolderNorm_empty {E : Type*} [NormedAddCommGroup E]
    (d α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) :
    conicalWeightedHolderNorm (∅ : Set E) d α k distS derivNorm topDerivDiff = 0 := by
  simp [conicalWeightedHolderNorm_apply]

theorem unweightedHolderNorm_empty {E : Type*}
    (α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) :
    unweightedHolderNorm (∅ : Set E) α k distS derivNorm topDerivDiff = 0 := by
  simp [unweightedHolderNorm_apply]

theorem semiGlobalCylNorm_empty {E : Type*} [NormedAddCommGroup E]
    (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) :
    semiGlobalCylNorm (∅ : Set E) ∅ R₀ ρ α k distS derivNorm topDerivDiff = 0 := by
  simp [semiGlobalCylNorm_apply]

theorem semiGlobalShrinkerNorm_empty {E : Type*} [NormedAddCommGroup E]
    (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) :
    semiGlobalShrinkerNorm (∅ : Set E) ∅ ∅ R₀ ρ α k distS derivNorm topDerivDiff = 0 := by
  simp [semiGlobalShrinkerNorm_apply]

theorem conicalWeightedCkNorm_le_conicalWeightedHolderNorm {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (d α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ)
    (topDerivDiff : E → E → ℝ) :
    conicalWeightedCkNorm S d k derivNorm ≤
      conicalWeightedHolderNorm S d α k distS derivNorm topDerivDiff := by
  rw [conicalWeightedHolderNorm_apply]; exact le_self_add

theorem semiGlobalCylNorm_le_semiGlobalShrinkerNorm {E : Type*} [NormedAddCommGroup E]
    (S S_cyl S_con : Set E) (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ)
    (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) :
    semiGlobalCylNorm S S_cyl R₀ ρ α k distS derivNorm topDerivDiff ≤
      semiGlobalShrinkerNorm S S_cyl S_con R₀ ρ α k distS derivNorm topDerivDiff := by
  rw [semiGlobalShrinkerNorm_apply]; exact le_self_add

theorem conicalWeightedCkNorm_mono_set {E : Type*} [NormedAddCommGroup E]
    {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (d : ℝ) (k : ℕ) (derivNorm : ℕ → E → ℝ) :
    conicalWeightedCkNorm S₁ d k derivNorm ≤ conicalWeightedCkNorm S₂ d k derivNorm := by
  rw [conicalWeightedCkNorm_apply, conicalWeightedCkNorm_apply]
  exact Finset.sum_le_sum fun i _ ↦ biSup_mono hS

theorem conicalWeightedHolderSeminorm_mono_set {E : Type*} [NormedAddCommGroup E]
    {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (d α : ℝ) (distS : E → E → ℝ) (f : E → ℝ) :
    conicalWeightedHolderSeminorm S₁ d α distS f ≤
      conicalWeightedHolderSeminorm S₂ d α distS f := by
  rw [conicalWeightedHolderSeminorm_apply, conicalWeightedHolderSeminorm_apply]
  exact iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦
    le_iSup₂_of_le x (hS hx) (le_iSup₂_of_le y (hS hy) (le_iSup (fun _ ↦ _) hxy))

theorem conicalWeightedHolderNorm_mono_set {E : Type*} [NormedAddCommGroup E]
    {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (d α : ℝ) (k : ℕ) (distS : E → E → ℝ)
    (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) :
    conicalWeightedHolderNorm S₁ d α k distS derivNorm topDerivDiff ≤
      conicalWeightedHolderNorm S₂ d α k distS derivNorm topDerivDiff := by
  rw [conicalWeightedHolderNorm_apply, conicalWeightedHolderNorm_apply]
  exact add_le_add (conicalWeightedCkNorm_mono_set hS d k derivNorm)
    (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦
      le_iSup₂_of_le x (hS hx) (le_iSup₂_of_le y (hS hy) (le_iSup (fun _ ↦ _) hxy)))

theorem unweightedHolderNorm_mono_set {E : Type*}
    {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (α : ℝ) (k : ℕ) (distS : E → E → ℝ)
    (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) :
    unweightedHolderNorm S₁ α k distS derivNorm topDerivDiff ≤
      unweightedHolderNorm S₂ α k distS derivNorm topDerivDiff := by
  rw [unweightedHolderNorm_apply, unweightedHolderNorm_apply]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ biSup_mono hS)
    (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦
      le_iSup₂_of_le x (hS hx) (le_iSup₂_of_le y (hS hy) (le_iSup (fun _ ↦ _) hxy)))

theorem semiGlobalCylNorm_mono_radius {E : Type*} [NormedAddCommGroup E]
    (S S_cyl : Set E) {R₀₁ R₀₂ ρ₁ ρ₂ : ℝ} (hR : R₀₁ ≤ R₀₂) (hρ : ρ₁ ≤ ρ₂)
    (α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ) (topDerivDiff : E → E → ℝ) :
    semiGlobalCylNorm S S_cyl R₀₁ ρ₁ α k distS derivNorm topDerivDiff ≤
      semiGlobalCylNorm S S_cyl R₀₂ ρ₂ α k distS derivNorm topDerivDiff := by
  rw [semiGlobalCylNorm_apply, semiGlobalCylNorm_apply]
  exact add_le_add
    (unweightedHolderNorm_mono_set
      (inter_subset_inter_right S (Metric.ball_subset_ball (by linarith))) _ _ _ _ _)
    (unweightedHolderNorm_mono_set
      (inter_subset_inter_right S_cyl (Metric.ball_subset_ball hρ)) _ _ _ _ _)

theorem semiGlobalShrinkerNorm_mono_set {E : Type*} [NormedAddCommGroup E]
    {S₁ S₂ S_cyl₁ S_cyl₂ S_con₁ S_con₂ : Set E}
    (hS : S₁ ⊆ S₂) (hcyl : S_cyl₁ ⊆ S_cyl₂) (hcon : S_con₁ ⊆ S_con₂)
    (R₀ ρ α : ℝ) (k : ℕ) (distS : E → E → ℝ) (derivNorm : ℕ → E → ℝ)
    (topDerivDiff : E → E → ℝ) :
    semiGlobalShrinkerNorm S₁ S_cyl₁ S_con₁ R₀ ρ α k distS derivNorm topDerivDiff ≤
      semiGlobalShrinkerNorm S₂ S_cyl₂ S_con₂ R₀ ρ α k distS derivNorm topDerivDiff := by
  rw [semiGlobalShrinkerNorm_apply, semiGlobalShrinkerNorm_apply,
    semiGlobalCylNorm_apply, semiGlobalCylNorm_apply]
  exact add_le_add
    (add_le_add
      (unweightedHolderNorm_mono_set (inter_subset_inter_left _ hS) _ _ _ _ _)
      (unweightedHolderNorm_mono_set (inter_subset_inter_left _ hcyl) _ _ _ _ _))
    (conicalWeightedHolderNorm_mono_set hcon _ _ _ _ _ _)

theorem conicalWeightedCkNorm_linear_eq_one :
    conicalWeightedCkNorm {x : ℝ | 1 ≤ x} 1 0 (fun _ x ↦ x) = 1 := by
  rw [conicalWeightedCkNorm_apply, Finset.range_one, Finset.sum_singleton]
  refine le_antisymm (iSup₂_le fun x (hx : 1 ≤ x) ↦ ?_) ?_
  · have hpow : ‖x‖ ^ (-(1 : ℝ) + ((0 : ℕ) : ℝ)) * x = 1 := by
      rw [Real.norm_of_nonneg (by linarith), show -(1 : ℝ) + ((0 : ℕ) : ℝ) = -1 by ring,
        Real.rpow_neg_one, inv_mul_cancel₀ (by linarith)]
    rw [hpow, ENNReal.ofReal_one]
  · refine le_iSup₂_of_le (1 : ℝ) (show (1 : ℝ) ≤ 1 from le_rfl) ?_
    simp

theorem conicalWeightedCkNorm_linear_weight_zero_eq_top :
    conicalWeightedCkNorm {x : ℝ | 1 ≤ x} 0 0 (fun _ x ↦ x) = ⊤ := by
  rw [conicalWeightedCkNorm_apply, Finset.range_one, Finset.sum_singleton, eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  rcases ENNReal.lt_iff_exists_real_btwn.mp ha with ⟨r, _, hra, _⟩
  let x : ℝ := max 1 r
  have hx : (1 : ℝ) ≤ x := le_max_left 1 r
  have hlt : a < ENNReal.ofReal (‖x‖ ^ (-(0 : ℝ) + ((0 : ℕ) : ℝ)) * x) := by
    rw [Real.norm_of_nonneg (by linarith), show -(0 : ℝ) + ((0 : ℕ) : ℝ) = 0 by ring,
      Real.rpow_zero, one_mul]
    exact hra.trans_le (ENNReal.ofReal_le_ofReal (le_max_right 1 r))
  exact lt_of_lt_of_le hlt (le_iSup₂_of_le x hx le_rfl)

theorem conicalWeightedHolderSeminorm_sq_eq_top :
    conicalWeightedHolderSeminorm {x : ℝ | 1 < x} 0 1 dist (fun x ↦ x ^ 2) = ⊤ := by
  rw [conicalWeightedHolderSeminorm_apply, eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  rcases ENNReal.lt_iff_exists_real_btwn.mp ha with ⟨r, _, hra, _⟩
  let x : ℝ := max 2 (2 * r + 1)
  let y : ℝ := x + 1
  have hx1 : (1 : ℝ) < x := by linarith [le_max_left 2 (2 * r + 1)]
  have hy1 : (1 : ℝ) < y := by linarith
  have hxy : x ≠ y := by linarith
  have hterm : (‖x‖ ^ ((0 : ℝ) - 1) + ‖y‖ ^ ((0 : ℝ) - 1))⁻¹ *
      (|x ^ 2 - y ^ 2| / dist x y ^ (1 : ℝ)) ≥ r := by
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
      show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_one,
      Real.dist_eq, show |x - y| = 1 by rw [abs_of_neg (by linarith)]; ring, div_one,
      show |x ^ 2 - y ^ 2| = 2 * x + 1 by rw [abs_of_neg (by nlinarith)]; ring]
    have hinv : x / 2 ≤ (x⁻¹ + y⁻¹)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (by positivity)]
      have hyx : y⁻¹ ≤ x⁻¹ := inv_anti₀ (by linarith) (by linarith)
      linarith [show x⁻¹ + x⁻¹ = (x / 2)⁻¹ by field_simp; ring]
    have hrx : r ≤ x / 2 := by linarith [le_max_right 2 (2 * r + 1)]
    have h2x : 1 ≤ 2 * x + 1 := by linarith
    nlinarith
  exact lt_of_lt_of_le (hra.trans_le (ENNReal.ofReal_le_ofReal hterm))
    (le_iSup₂_of_le x hx1 (le_iSup₂_of_le y hy1 (le_iSup_of_le hxy le_rfl)))

end WeightedHolderNorms

end MeasureTheory
