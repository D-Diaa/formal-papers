module

public import PaperLib.Geometry.SymplecticFloer.ArnoldConjecture
public import PaperLib.Geometry.SymplecticFloer.GromovCompactness
public import PaperLib.Geometry.SymplecticFloer.NonSqueezing

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Liouville.Radial
import TauCeti.Topology.Covering.Prod

/-!
# Gromov Width, Equal-Volume Symplectic Rigidity, and Compactness Corollaries

This module extends Gromov's Symplectic Non-Squeezing Theorem in
`PaperLib.Geometry.SymplecticFloer.NonSqueezing` and the canonical Gromov compactness pillar in
`PaperLib.Geometry.SymplecticFloer.GromovCompactness` with (under standard Lean axioms)
Gromov-width foundations,
manifold-level Gromov width, split product domains of prescribed volume, (under standard Lean
axioms)
symplectic
asphericity of the flat two-torus $(\mathbb{T}^2, d\theta_1 \wedge d\theta_2)$, (Lean with standard
axioms)
equal-volume symplectic rigidity corollaries, and consequences under standard Lean axioms of
pseudoholomorphic curve compactness.

## Main declarations

* **standard Lean axioms Euclidean and manifold Gromov width API**:
  `TauCeti.SymplecticForm.IsSymplecticEmbeddingOn.translation`, `TauCeti.gromovWidth_empty`,
  `TauCeti.gromovWidth_pos_of_isOpen_nonempty`, `TauCeti.gromovWidth_univ`,
  `TauCeti.gromovWidth_congr`, `TauCeti.gromovWidth_image_add_right`,
  `TauCeti.symplecticBallOpens`, `TauCeti.symplecticBallForm`,
  `TauCeti.SmoothTwoForm.IsSymplecticEmbedding.of_diffeomorph`,
  `TauCeti.SmoothTwoForm.gromovWidth` (with `_def`,
  `TauCeti.SmoothTwoForm.le_gromovWidth_of_isSymplecticEmbedding`,
  `TauCeti.SmoothTwoForm.gromovWidth_le_of_isSymplecticEmbedding`,
  `TauCeti.SmoothTwoForm.gromovWidth_congr`, and
  `TauCeti.ofReal_pi_mul_sq_le_gromovWidth_symplecticBallForm`).
* **Under standard Lean axioms, split product domains and equal-volume construction**:
  `TauCeti.symplecticProductBall` (with `_def`, `mem_symplecticProductBall_iff`,
  `mem_symplecticProductBall_iff_sq`, `symplecticProductBall_eq_empty_of_nonpos_left`,
  `symplecticProductBall_eq_empty_of_nonpos_right`, `zero_mem_symplecticProductBall`,
  `isOpen_symplecticProductBall`, `symplecticProductBall_subset_symplecticCylinder`,
  `isBounded_symplecticProductBall`, `volume_symplecticProductBall_eq_mul`,
  `volume_symplecticProductBall`, and `exists_equal_volume_symplecticProductBall`).
* **Under standard Lean axioms, covering-exact symplectic asphericity and the two-torus**:
  `TauCeti.SmoothTwoForm.isSymplecticallyAspherical_of_isCoveringMap_exact`,
  `TauCeti.isSymplecticallyAspherical_torusSymplecticForm`, and
  `TauCeti.tames_torusSymplecticForm_addCircleProd`.
* **Under standard Lean axioms, non-squeezing and equal-volume rigidity corollaries**:
  `TauCeti.gromovWidth_symplecticBall_eq_gromovWidth_symplecticCylinder`,
  `TauCeti.gromovWidth_symplecticProductBall_le`,
  `TauCeti.not_exists_isSymplecticEmbeddingOn_ball_productBall`, and
  `TauCeti.exists_bounded_open_equal_volume_no_symplecticEmbedding`.
* **standard Lean axioms Gromov compactness corollaries**:
  `TauCeti.apply_eq_of_isPseudoholomorphic_sphere_of_area_lt_quantum`,
  `TauCeti.gromov_compactness_bubbling_card_bound`,
  `TauCeti.gromov_compactness_no_bubbling_of_isCoveringMap_exact`, and
  `TauCeti.gromov_compactness_no_bubbling_torus`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti

/-! ### standard Lean axioms Euclidean Gromov width API -/

namespace SymplecticForm

section Translation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Translating a subset $U \subseteq V$ by a vector $v \in V$ is a symplectic embedding of $U$
onto $U + v$ for every linear symplectic form $\sigma$ on $V$. -/
theorem IsSymplecticEmbeddingOn.translation {σ : SymplecticForm V} {U : Set V} (v : V) :
    σ.IsSymplecticEmbeddingOn U ((· + v) '' U) (· + v) := by
  rw [isSymplecticEmbeddingOn_iff]
  refine ⟨(contDiff_id.add contDiff_const).contDiffOn, mapsTo_image (· + v) U,
    (add_left_injective v).injOn, fun x _ u w ↦ ?_⟩
  have hfd : HasFDerivAt (fun y : V ↦ y + v) (ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).add_const v
  rw [hfd.fderiv, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

end Translation

end SymplecticForm

section EuclideanGromovWidth

/-- The empty subset of $\mathbb{R}^{2n}$ has Gromov width $0$. -/
@[simp]
theorem gromovWidth_empty (n : ℕ) : gromovWidth n ∅ = 0 := by
  rw [gromovWidth_def]
  refine le_antisymm (iSup₂_le fun R hR ↦ iSup_le fun ⟨f, hf⟩ ↦ ?_) bot_le
  rw [SymplecticForm.isSymplecticEmbeddingOn_iff] at hf
  exact absurd (hf.2.1 (zero_mem_symplecticBall hR)) (notMem_empty _)

/-- Every nonempty open subset $U \subseteq \mathbb{R}^{2n}$ has strictly positive Gromov width. -/
theorem gromovWidth_pos_of_isOpen_nonempty {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hne : U.Nonempty) :
    0 < gromovWidth n U := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hsub : (· + x₀) '' symplecticBall n ε ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    have hxsq : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < ε ^ 2 := (mem_symplecticBall_iff_sq hε).mp hx
    have h1 : ‖x.1‖ < ε := by nlinarith [norm_nonneg x.1, norm_nonneg x.2]
    have h2 : ‖x.2‖ < ε := by nlinarith [norm_nonneg x.1, norm_nonneg x.2]
    exact max_lt h1 h2
  have hemb := (SymplecticForm.IsSymplecticEmbeddingOn.translation
    (σ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)))
    (U := symplecticBall n ε) x₀).mono_right hsub
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.pi * ε ^ 2) :=
    ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hε))
  exact hpos.trans_le (le_gromovWidth_of_isSymplecticEmbeddingOn hε hemb)

/-- The whole space $\mathbb{R}^{2n}$ has infinite Gromov width. -/
@[simp]
theorem gromovWidth_univ (n : ℕ) : gromovWidth n Set.univ = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  let R : ℝ := (M : ℝ) + 1
  have hR : 0 < R := by positivity
  have hle_real : (M : ℝ) ≤ Real.pi * R ^ 2 := by
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := M.coe_nonneg
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith [sq_nonneg ((M : ℝ))]
  calc
    (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (Real.pi * R ^ 2) := ENNReal.ofReal_le_ofReal hle_real
    _ ≤ gromovWidth n Set.univ :=
      le_gromovWidth_of_isSymplecticEmbeddingOn hR
        (SymplecticForm.IsSymplecticEmbeddingOn.id.mono_right (subset_univ _))

/-- Symplectomorphism invariance of Euclidean Gromov width: two open subsets admitting symplectic
embeddings into each other have equal Gromov widths. -/
theorem gromovWidth_congr {n : ℕ}
    {U W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {f g : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hW : IsOpen W)
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U W f)
    (hg : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn W U g) :
    gromovWidth n U = gromovWidth n W :=
  le_antisymm (gromovWidth_le_of_isSymplecticEmbeddingOn hU hf)
    (gromovWidth_le_of_isSymplecticEmbeddingOn hW hg)

/-- Translation invariance of Gromov width on open subsets of $\mathbb{R}^{2n}$. -/
theorem gromovWidth_image_add_right {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    gromovWidth n ((· + v) '' U) = gromovWidth n U := by
  have hW : IsOpen ((· + v) '' U) := (Homeomorph.addRight v).isOpenMap U hU
  have hback : (· + (-v)) '' ((· + v) '' U) = U := by
    ext x
    simp only [mem_image, exists_exists_and_eq_and, add_neg_cancel_right, exists_eq_right]
  refine gromovWidth_congr (f := (· + (-v))) hW hU ?_
    (SymplecticForm.IsSymplecticEmbeddingOn.translation v)
  simpa only [hback] using
    (SymplecticForm.IsSymplecticEmbeddingOn.translation
      (σ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (U := (· + v) '' U) (-v))

end EuclideanGromovWidth

/-! ### Under standard Lean axioms, manifold-level Gromov width -/

section ManifoldGromovWidth

/-- The open symplectic ball $B^{2n}(R)$ viewed as an open submanifold of
$\mathbb{R}^n \times \mathbb{R}^n$. -/
def symplecticBallOpens (n : ℕ) (R : ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ⟨symplecticBall n R, isOpen_symplecticBall n R⟩

/-- Definitional characterization of `TauCeti.symplecticBallOpens`. -/
theorem symplecticBallOpens_def (n : ℕ) (R : ℝ) :
    symplecticBallOpens n R = ⟨symplecticBall n R, isOpen_symplecticBall n R⟩ := (rfl)

/-- The underlying set of `TauCeti.symplecticBallOpens n R` is `TauCeti.symplecticBall n R`. -/
@[simp]
theorem coe_symplecticBallOpens (n : ℕ) (R : ℝ) :
    (symplecticBallOpens n R : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) =
      symplecticBall n R := (rfl)

/-- The restriction of the standard constant symplectic two-form on
$\mathbb{R}^n \times \mathbb{R}^n$ to the open symplectic ball $B^{2n}(R)$. -/
def symplecticBallForm (n : ℕ) (R : ℝ) :
    SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (symplecticBallOpens n R) :=
  SmoothForm.mpullback (Subtype.val : symplecticBallOpens n R → _) contMDiff_subtype_val
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth

/-- Definitional characterization of `TauCeti.symplecticBallForm`. -/
theorem symplecticBallForm_def (n : ℕ) (R : ℝ) :
    symplecticBallForm n R =
      SmoothForm.mpullback (Subtype.val : symplecticBallOpens n R → _) contMDiff_subtype_val
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth := (rfl)

namespace SmoothTwoForm

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- A smooth diffeomorphism pulling $\tau$ back to $\sigma$ is a manifold-level symplectic
embedding. -/
theorem IsSymplecticEmbedding.of_diffeomorph [I.Boundaryless] [J.Boundaryless]
    [FiniteDimensional ℝ E₂] [IsManifold I ∞ M₁] [IsManifold J ∞ M₂]
    {σ : SmoothTwoForm I M₁} {τ : SmoothTwoForm J M₂}
    (φ : M₁ ≃ₘ^∞⟮I, J⟯ M₂) (hφ : SmoothForm.mpullback φ φ.contMDiff τ = σ) :
    σ.IsSymplecticEmbedding τ φ := by
  rw [isSymplecticEmbedding_iff]
  refine ⟨by simpa only [Function.comp_id] using
      φ.isSmoothEmbedding_comp (by simp) (Manifold.IsSmoothEmbedding.id (I := I) (M := M₁)),
    fun x v w ↦ ?_⟩
  rw [← SmoothForm.eval₂_mpullback φ φ.contMDiff τ x v w, hφ]

/-- The **manifold-level Gromov width** $c_G(M, \sigma; n) \in [0, \infty]$ of a smooth manifold
$(M, \sigma)$ with respect to $2n$-dimensional symplectic balls, defined as the supremum of
$\pi R^2$ over all radii $R > 0$ such that $(B^{2n}(R), \omega_0)$ embeds symplectically into
$(M, \sigma)$ via `SmoothTwoForm.IsSymplecticEmbedding`. -/
def gromovWidth [IsManifold I ∞ M₁] (σ : SmoothTwoForm I M₁) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : 0 < R)
    (_ : ∃ f : symplecticBallOpens n R → M₁,
      (symplecticBallForm n R).IsSymplecticEmbedding σ f),
    ENNReal.ofReal (Real.pi * R ^ 2)

/-- Definitional characterization of `SmoothTwoForm.gromovWidth`. -/
theorem gromovWidth_def [IsManifold I ∞ M₁] (σ : SmoothTwoForm I M₁) (n : ℕ) :
    σ.gromovWidth n =
      ⨆ (R : ℝ) (_ : 0 < R)
        (_ : ∃ f : symplecticBallOpens n R → M₁,
          (symplecticBallForm n R).IsSymplecticEmbedding σ f),
        ENNReal.ofReal (Real.pi * R ^ 2) := (rfl)

/-- Any manifold-level symplectic embedding of $(B^{2n}(R), \omega_0)$ ($R > 0$) into $(M, \sigma)$
gives the lower bound $\pi R^2 \le c_G(M, \sigma; n)$. -/
theorem le_gromovWidth_of_isSymplecticEmbedding [IsManifold I ∞ M₁] {σ : SmoothTwoForm I M₁}
    {n : ℕ} {R : ℝ} {f : symplecticBallOpens n R → M₁} (hR : 0 < R)
    (hf : (symplecticBallForm n R).IsSymplecticEmbedding σ f) :
    ENNReal.ofReal (Real.pi * R ^ 2) ≤ σ.gromovWidth n :=
  le_iSup₂_of_le R hR (le_iSup_of_le ⟨f, hf⟩ le_rfl)

/-- Monotonicity of manifold-level Gromov width under manifold-level symplectic embeddings. -/
theorem gromovWidth_le_of_isSymplecticEmbedding [J.Boundaryless] [FiniteDimensional ℝ E₂]
    [IsManifold I ∞ M₁] [IsManifold J ∞ M₂]
    {σ : SmoothTwoForm I M₁} {τ : SmoothTwoForm J M₂} {f : M₁ → M₂}
    (hf : σ.IsSymplecticEmbedding τ f) (n : ℕ) :
    σ.gromovWidth n ≤ τ.gromovWidth n :=
  iSup₂_le fun _ hR ↦ iSup_le fun ⟨_, hg⟩ ↦
    le_gromovWidth_of_isSymplecticEmbedding hR (hf.comp hg)

/-- Symplectomorphism invariance of manifold-level Gromov width under smooth diffeomorphisms
pulling $\tau$ back to $\sigma$. -/
theorem gromovWidth_congr [I.Boundaryless] [J.Boundaryless]
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    [IsManifold I ∞ M₁] [IsManifold J ∞ M₂]
    {σ : SmoothTwoForm I M₁} {τ : SmoothTwoForm J M₂}
    (φ : M₁ ≃ₘ^∞⟮I, J⟯ M₂) (hφ : SmoothForm.mpullback φ φ.contMDiff τ = σ) (n : ℕ) :
    σ.gromovWidth n = τ.gromovWidth n := by
  have hsymm : SmoothForm.mpullback φ.symm φ.symm.contMDiff σ = τ := by
    rw [← hφ, SmoothForm.mpullback_mpullback]
    have hid : (φ : M₁ → M₂) ∘ (φ.symm : M₂ → M₁) = id := funext φ.apply_symm_apply
    simp only [hid, SmoothForm.mpullback_id, LinearMap.id_apply]
  exact le_antisymm
    (gromovWidth_le_of_isSymplecticEmbedding (.of_diffeomorph φ hφ) n)
    (gromovWidth_le_of_isSymplecticEmbedding (.of_diffeomorph φ.symm hsymm) n)

end SmoothTwoForm

/-- Non-vacuity lower bound for manifold-level Gromov width on the open symplectic ball
$(B^{2n}(R), \omega_0)$. -/
theorem ofReal_pi_mul_sq_le_gromovWidth_symplecticBallForm {n : ℕ} {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (Real.pi * R ^ 2) ≤ (symplecticBallForm n R).gromovWidth n :=
  SmoothTwoForm.le_gromovWidth_of_isSymplecticEmbedding hR SmoothTwoForm.IsSymplecticEmbedding.id

end ManifoldGromovWidth

/-! ### Under standard Lean axioms, split product domains and equal-volume construction -/

section SplitProductDomain

/-- The open split symplectic product domain
$B^2(R) \times B^{2(n-1)}(\rho) \subseteq \mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$), consisting
of pairs $(q, p)$ with $\sqrt{q_0^2 + p_0^2} < R$ and
$\sqrt{\sum_{i \ne 0} (q_i^2 + p_i^2)} < \rho$. It is empty whenever $R \le 0$ or $\rho \le 0$. -/
def symplecticProductBall (n : ℕ) [NeZero n] (R ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {x | √((x.1 0) ^ 2 + (x.2 0) ^ 2) < R ∧
    √(∑ i ∈ Finset.univ.erase (0 : Fin n), ((x.1 i) ^ 2 + (x.2 i) ^ 2)) < ρ}

/-- Definitional characterization of `TauCeti.symplecticProductBall`. -/
theorem symplecticProductBall_def (n : ℕ) [NeZero n] (R ρ : ℝ) :
    symplecticProductBall n R ρ =
      {x | √((x.1 0) ^ 2 + (x.2 0) ^ 2) < R ∧
        √(∑ i ∈ Finset.univ.erase (0 : Fin n), ((x.1 i) ^ 2 + (x.2 i) ^ 2)) < ρ} := (rfl)

/-- Membership characterization for `TauCeti.symplecticProductBall`. -/
@[simp]
theorem mem_symplecticProductBall_iff {n : ℕ} [NeZero n] {R ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ symplecticProductBall n R ρ ↔
      √((x.1 0) ^ 2 + (x.2 0) ^ 2) < R ∧
      √(∑ i ∈ Finset.univ.erase (0 : Fin n), ((x.1 i) ^ 2 + (x.2 i) ^ 2)) < ρ := Iff.rfl

/-- For positive radii $R, \rho > 0$, membership in `symplecticProductBall n R ρ` is equivalent
to the squared Euclidean inequalities on the first and complementary coordinate blocks. -/
theorem mem_symplecticProductBall_iff_sq {n : ℕ} [NeZero n] {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ symplecticProductBall n R ρ ↔
      (x.1 0) ^ 2 + (x.2 0) ^ 2 < R ^ 2 ∧
      ∑ i ∈ Finset.univ.erase (0 : Fin n), ((x.1 i) ^ 2 + (x.2 i) ^ 2) < ρ ^ 2 := by
  rw [mem_symplecticProductBall_iff, Real.sqrt_lt' hR, Real.sqrt_lt' hρ]

/-- A split product domain with nonpositive first radius is empty. -/
theorem symplecticProductBall_eq_empty_of_nonpos_left {n : ℕ} [NeZero n] {R ρ : ℝ} (hR : R ≤ 0) :
    symplecticProductBall n R ρ = ∅ := by
  ext x
  simp only [mem_symplecticProductBall_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hlt
  exact absurd (lt_of_le_of_lt (Real.sqrt_nonneg _) hlt) (not_lt_of_ge hR)

/-- A split product domain with nonpositive complementary radius is empty. -/
theorem symplecticProductBall_eq_empty_of_nonpos_right {n : ℕ} [NeZero n] {R ρ : ℝ} (hρ : ρ ≤ 0) :
    symplecticProductBall n R ρ = ∅ := by
  ext x
  simp only [mem_symplecticProductBall_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro _
  exact hρ.trans (Real.sqrt_nonneg _)

/-- The origin belongs to every split product domain with positive radii. -/
theorem zero_mem_symplecticProductBall {n : ℕ} [NeZero n] {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ symplecticProductBall n R ρ := by
  simpa [mem_symplecticProductBall_iff] using ⟨hR, hρ⟩

/-- Every split product domain $B^2(R) \times B^{2(n-1)}(\rho)$ is open in
$\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem isOpen_symplecticProductBall (n : ℕ) [NeZero n] (R ρ : ℝ) :
    IsOpen (symplecticProductBall n R ρ) := by
  have heq :
      symplecticProductBall n R ρ =
        symplecticCylinder n R ∩
          {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            √(∑ i ∈ Finset.univ.erase (0 : Fin n), ((x.1 i) ^ 2 + (x.2 i) ^ 2)) < ρ} := by
    ext x
    simp only [mem_symplecticProductBall_iff, mem_inter_iff, mem_symplecticCylinder_iff,
      mem_ofPred_eq]
  rw [heq]
  refine (isOpen_symplecticCylinder n R).inter (isOpen_lt (Continuous.sqrt ?_) continuous_const)
  fun_prop

/-- Every split product domain $B^2(R) \times B^{2(n-1)}(\rho)$ lies inside the symplectic
cylinder $Z^{2n}(R)$. -/
theorem symplecticProductBall_subset_symplecticCylinder (n : ℕ) [NeZero n] (R ρ : ℝ) :
    symplecticProductBall n R ρ ⊆ symplecticCylinder n R :=
  fun _ hx ↦ mem_symplecticCylinder_iff.mpr hx.1

/-- Every split product domain $B^2(R) \times B^{2(n-1)}(\rho)$ is bounded in
$\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem isBounded_symplecticProductBall (n : ℕ) [NeZero n] (R ρ : ℝ) :
    Bornology.IsBounded (symplecticProductBall n R ρ) := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (r := R + ρ)).subset fun x hx ↦ ?_
  have hR : 0 < R := lt_of_le_of_lt (Real.sqrt_nonneg _) hx.1
  have hρ : 0 < ρ := lt_of_le_of_lt (Real.sqrt_nonneg _) hx.2
  obtain ⟨hx0, hxrest⟩ := (mem_symplecticProductBall_iff_sq hR hρ).mp hx
  have hsum : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 =
      ((x.1 0) ^ 2 + (x.2 0) ^ 2) +
        ∑ i ∈ Finset.univ.erase (0 : Fin n), ((x.1 i) ^ 2 + (x.2 i) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
    simp only [Real.norm_eq_abs, sq_abs]
  have htot : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < (R + ρ) ^ 2 := by nlinarith
  rw [Metric.mem_ball, dist_zero_right]
  exact max_lt (by nlinarith [norm_nonneg x.1, norm_nonneg x.2])
    (by nlinarith [norm_nonneg x.1, norm_nonneg x.2])

/-- Reindexing the tail sum over `Fin (n - 1)` to `Finset.univ.erase 0` on `Fin n`. -/
private lemma sum_tail_eq_sum_erase_zero {n : ℕ} [NeZero n] (F : Fin n → ℝ) :
    ∑ j : Fin (n - 1), F ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ =
      ∑ i ∈ Finset.univ.erase (0 : Fin n), F i := by
  refine Finset.sum_nbij (fun j : Fin (n - 1) ↦ (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : Fin n))
    (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero j.1), Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun i hi ↦ ?_)
    (fun _ _ ↦ rfl)
  have h0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have hn1 : 1 ≤ n := NeZero.one_le
  refine ⟨⟨i.1 - 1, by have := i.isLt; omega⟩, Finset.mem_univ _,
    Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))⟩

/-- Orthogonal coordinate split identifying
`WithLp 2 (ℝ^n × ℝ^n)` with `WithLp 2 (WithLp 2 (ℝ^1 × ℝ^1) × WithLp 2 (ℝ^{n-1} × ℝ^{n-1}))`
for $n \ge 1$. -/
private def splitProductLinearIsometry (n : ℕ) [NeZero n] :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      WithLp 2
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
          WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - 1)))) :=
  let hn1 : 1 ≤ n := NeZero.one_le
  let f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      WithLp 2
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
          WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - 1)))) :=
    { toFun := fun x ↦
        WithLp.toLp 2
          (WithLp.toLp 2
              (WithLp.toLp 2 (fun _ : Fin 1 ↦ (WithLp.ofLp x).1 0),
                WithLp.toLp 2 (fun _ : Fin 1 ↦ (WithLp.ofLp x).2 0)),
            WithLp.toLp 2
              (WithLp.toLp 2
                  (fun j : Fin (n - 1) ↦
                    (WithLp.ofLp x).1 ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩),
                WithLp.toLp 2
                  (fun j : Fin (n - 1) ↦
                    (WithLp.ofLp x).2 ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩)))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
          (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) <;>
          (ext i; simp)
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
          (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) <;>
          (ext i; simp) }
  let g : WithLp 2
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
          WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - 1)))) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun y ↦
        WithLp.toLp 2
          (WithLp.toLp 2 (fun i : Fin n ↦
              if h : i = 0 then (WithLp.ofLp (WithLp.ofLp y).1).1 0
              else (WithLp.ofLp (WithLp.ofLp y).2).1
                ⟨i.1 - 1, by have := i.isLt; have := Fin.val_ne_of_ne h; omega⟩),
            WithLp.toLp 2 (fun i : Fin n ↦
              if h : i = 0 then (WithLp.ofLp (WithLp.ofLp y).1).2 0
              else (WithLp.ofLp (WithLp.ofLp y).2).2
                ⟨i.1 - 1, by have := i.isLt; have := Fin.val_ne_of_ne h; omega⟩))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> (ext i; by_cases hi : i = 0 <;> simp [hi])
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> (ext i; by_cases hi : i = 0 <;> simp [hi]) }
  have hgf : g.comp f = LinearMap.id := by
    ext x
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · ext i
      by_cases hi : i = 0
      · subst hi; simp [f, g]
      · have hval : i.1 ≠ 0 := Fin.val_ne_of_ne hi
        have hsub : (⟨i.1 - 1 + 1, by have := i.isLt; omega⟩ : Fin n) = i :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hval))
        simp [f, g, hi, hsub]
    · ext i
      by_cases hi : i = 0
      · subst hi; simp [f, g]
      · have hval : i.1 ≠ 0 := Fin.val_ne_of_ne hi
        have hsub : (⟨i.1 - 1 + 1, by have := i.isLt; omega⟩ : Fin n) = i :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hval))
        simp [f, g, hi, hsub]
  have hfg : f.comp g = LinearMap.id := by
    ext y
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
      (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · ext i; fin_cases i; simp [f, g]
    · ext i; fin_cases i; simp [f, g]
    · ext j; simp [f, g]
    · ext j; simp [f, g]
  { toLinearEquiv := LinearEquiv.ofLinearMap f g hfg hgf
    norm_map' := fun x ↦ by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [WithLp.prod_norm_sq_eq_of_L2, f, LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.toLp_fst, WithLp.toLp_snd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          Real.norm_eq_abs, sq_abs]
        rw [sum_tail_eq_sum_erase_zero (fun i ↦ ((WithLp.ofLp x).1 i) ^ 2),
          sum_tail_eq_sum_erase_zero (fun i ↦ ((WithLp.ofLp x).2 i) ^ 2)]
        have h1 := Finset.add_sum_erase (s := Finset.univ)
          (f := fun i : Fin n ↦ ((WithLp.ofLp x).1 i) ^ 2) (Finset.mem_univ (0 : Fin n))
        have h2 := Finset.add_sum_erase (s := Finset.univ)
          (f := fun i : Fin n ↦ ((WithLp.ofLp x).2 i) ^ 2) (Finset.mem_univ (0 : Fin n))
        change ((WithLp.ofLp x).1 0) ^ 2 + ((WithLp.ofLp x).2 0) ^ 2 +
            (∑ i ∈ Finset.univ.erase (0 : Fin n), ((WithLp.ofLp x).1 i) ^ 2 +
              ∑ i ∈ Finset.univ.erase (0 : Fin n), ((WithLp.ofLp x).2 i) ^ 2) =
          ∑ i : Fin n, ((WithLp.ofLp x).1 i) ^ 2 + ∑ i : Fin n, ((WithLp.ofLp x).2 i) ^ 2
        linarith
      change ‖f x‖ = ‖x‖
      nlinarith [norm_nonneg (f x), norm_nonneg x] }

/-- Exact Fubini factorization of the Lebesgue volume of the split product domain
$B^2(R) \times B^{2(n-1)}(\rho)$ ($n \ge 1$). -/
theorem volume_symplecticProductBall_eq_mul {n : ℕ} [NeZero n] (R ρ : ℝ) :
    volume (symplecticProductBall n R ρ) =
      volume (symplecticBall 1 R) * volume (symplecticBall (n - 1) ρ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let E₂ := EuclideanSpace ℝ (Fin (n - 1))
  let L := splitProductLinearIsometry n
  let Φ : E × E → WithLp 2 (E₁ × E₁) × WithLp 2 (E₂ × E₂) :=
    WithLp.ofLp ∘ L ∘ WithLp.toLp 2
  have hΦ : MeasurePreserving Φ volume volume :=
    (WithLp.volume_preserving_ofLp (WithLp 2 (E₁ × E₁)) (WithLp 2 (E₂ × E₂))).comp
      (L.measurePreserving.comp (WithLp.volume_preserving_toLp E E))
  have hpre :
      Φ ⁻¹' (Metric.ball (0 : WithLp 2 (E₁ × E₁)) R ×ˢ Metric.ball (0 : WithLp 2 (E₂ × E₂)) ρ) =
        symplecticProductBall n R ρ := by
    ext x
    simp only [mem_preimage, mem_prod, Metric.mem_ball, dist_zero_right,
      WithLp.prod_norm_eq_of_L2, Φ, Function.comp_apply, L, splitProductLinearIsometry,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    rw [sum_tail_eq_sum_erase_zero (fun i ↦ (x.1 i) ^ 2 + (x.2 i) ^ 2),
      mem_symplecticProductBall_iff]
  have hmeas : NullMeasurableSet
      (Metric.ball (0 : WithLp 2 (E₁ × E₁)) R ×ˢ Metric.ball (0 : WithLp 2 (E₂ × E₂)) ρ) volume :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet.nullMeasurableSet
  have hball₁ :
      volume (Metric.ball (0 : WithLp 2 (E₁ × E₁)) R) = volume (symplecticBall 1 R) := by
    have hpre₁ :
        (WithLp.toLp 2 : E₁ × E₁ → WithLp 2 (E₁ × E₁)) ⁻¹'
          Metric.ball (0 : WithLp 2 (E₁ × E₁)) R = symplecticBall 1 R := by
      ext y
      simp only [mem_preimage, Metric.mem_ball, dist_zero_right, WithLp.prod_norm_eq_of_L2,
        WithLp.toLp_fst, WithLp.toLp_snd]
      rw [mem_symplecticBall_iff]
    rw [← hpre₁, (WithLp.volume_preserving_toLp E₁ E₁).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  have hball₂ :
      volume (Metric.ball (0 : WithLp 2 (E₂ × E₂)) ρ) = volume (symplecticBall (n - 1) ρ) := by
    have hpre₂ :
        (WithLp.toLp 2 : E₂ × E₂ → WithLp 2 (E₂ × E₂)) ⁻¹'
          Metric.ball (0 : WithLp 2 (E₂ × E₂)) ρ = symplecticBall (n - 1) ρ := by
      ext y
      simp only [mem_preimage, Metric.mem_ball, dist_zero_right, WithLp.prod_norm_eq_of_L2,
        WithLp.toLp_fst, WithLp.toLp_snd]
      rw [mem_symplecticBall_iff]
    rw [← hpre₂, (WithLp.volume_preserving_toLp E₂ E₂).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  rw [← hpre, hΦ.measure_preimage hmeas, Measure.volume_eq_prod, Measure.prod_prod, hball₁, hball₂]

/-- Closed-form Lebesgue volume of the split product domain $B^2(R) \times B^{2(n-1)}(\rho)$
for $n \ge 2$:
$\mathrm{vol}(B^2(R) \times B^{2(n-1)}(\rho)) = R_+^2 \, \rho_+^{2(n-1)} \, \pi^n / (n - 1)!$. -/
theorem volume_symplecticProductBall {n : ℕ} [NeZero n] (hn : 2 ≤ n) (R ρ : ℝ) :
    volume (symplecticProductBall n R ρ) =
      ENNReal.ofReal R ^ 2 * ENNReal.ofReal ρ ^ (2 * (n - 1)) *
        ENNReal.ofReal (Real.pi ^ n / (Nat.factorial (n - 1) : ℝ)) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [volume_symplecticProductBall_eq_mul, volume_symplecticBall 1 R,
    volume_symplecticBall (n - 1) ρ]
  have hpi :
      ENNReal.ofReal (Real.pi ^ 1 / (Nat.factorial 1 : ℝ)) *
          ENNReal.ofReal (Real.pi ^ (n - 1) / (Nat.factorial (n - 1) : ℝ)) =
        ENNReal.ofReal (Real.pi ^ n / (Nat.factorial (n - 1) : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [mul_div_assoc', ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  calc
    ENNReal.ofReal R ^ (2 * 1) * ENNReal.ofReal (Real.pi ^ 1 / (Nat.factorial 1 : ℝ)) *
        (ENNReal.ofReal ρ ^ (2 * (n - 1)) *
          ENNReal.ofReal (Real.pi ^ (n - 1) / (Nat.factorial (n - 1) : ℝ)))
      = ENNReal.ofReal R ^ 2 * ENNReal.ofReal ρ ^ (2 * (n - 1)) *
          (ENNReal.ofReal (Real.pi ^ 1 / (Nat.factorial 1 : ℝ)) *
            ENNReal.ofReal (Real.pi ^ (n - 1) / (Nat.factorial (n - 1) : ℝ))) := by
        simp only [mul_one]; ring
    _ = ENNReal.ofReal R ^ 2 * ENNReal.ofReal ρ ^ (2 * (n - 1)) *
          ENNReal.ofReal (Real.pi ^ n / (Nat.factorial (n - 1) : ℝ)) := by rw [hpi]

/-- **Equal-volume split product domain construction (under standard Lean axioms):** for every $n
\ge 2$ and
$0 < R < r$, there exists $\rho > 0$ such that the bounded open split product domain
$B^2(R) \times B^{2(n-1)}(\rho)$ has the exact same finite Lebesgue volume as the symplectic ball
$B^{2n}(r)$. -/
theorem exists_equal_volume_symplecticProductBall {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {R r : ℝ} (hR : 0 < R) (hRr : R < r) :
    ∃ ρ : ℝ, 0 < ρ ∧
      volume (symplecticProductBall n R ρ) = volume (symplecticBall n r) ∧
      volume (symplecticBall n r) ≠ ⊤ := by
  have hr : 0 < r := hR.trans hRr
  let m : ℕ := 2 * (n - 1)
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let base : ℝ := r ^ (2 * n) / ((n : ℝ) * R ^ 2)
  have hbase_pos : 0 < base := div_pos (pow_pos hr (2 * n)) (mul_pos hn_pos (sq_pos_of_pos hR))
  let ρ : ℝ := base ^ ((1 : ℝ) / (m : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hbase_pos _
  have hρ_pow : ρ ^ m = base := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hm_ne, Real.rpow_one]
  refine ⟨ρ, hρ_pos, ?_, ?_⟩
  · rw [volume_symplecticProductBall hn R ρ, volume_symplecticBall n r,
      ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_pow hρ_pos.le,
      ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (sq_nonneg R),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg R) (pow_nonneg hρ_pos.le _)),
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    congr 1
    change R ^ 2 * ρ ^ m * (Real.pi ^ n / (Nat.factorial (n - 1) : ℝ)) =
      r ^ (2 * n) * (Real.pi ^ n / (Nat.factorial n : ℝ))
    have hfac : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
      have hnat : Nat.factorial n = n * Nat.factorial (n - 1) :=
        (Nat.mul_factorial_pred (NeZero.ne n)).symm
      exact_mod_cast hnat
    have hfac_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hρ_pow, hfac]
    dsimp only [base]
    field_simp [hR.ne', hn_pos.ne', hfac_ne]
  · rw [volume_symplecticBall n r]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

end SplitProductDomain

/-! ### Under standard Lean axioms, symplectic asphericity of the flat two-torus -/

section TorusAsphericity

private instance instFactZeroLtOneTorus : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "𝕋²" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
local notation "I₂" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)

/-- Pulling `TauCeti.torusSymplecticForm` back along the universal covering projection
$\mathbb{R} \times \mathbb{R} \to \mathbb{T}^2$ recovers the constant standard symplectic form
$\omega_0$ on $\mathbb{R} \times \mathbb{R}$. -/
private theorem mpullback_prodMap_coe_torusSymplecticForm :
    SmoothForm.mpullback
        (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ)))
        (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞).contMDiff
        torusSymplecticForm =
      (stdSymplecticForm (V := ℝ)).constSmooth := by
  rw [SmoothBundleForm.ext_eval₂_iff]
  intro z v w
  let v' : ℝ × ℝ := v
  let w' : ℝ × ℝ := w
  rw [SmoothForm.eval₂_mpullback, eval₂_torusSymplecticForm,
    AddCircle.mfderiv_prodMap_coe 1 1 z]
  change ((ContinuousLinearMap.id ℝ (ℝ × ℝ)) v').1 * ((ContinuousLinearMap.id ℝ (ℝ × ℝ)) w').2 -
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)) w').1 * ((ContinuousLinearMap.id ℝ (ℝ × ℝ)) v').2 =
    SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth z v' w'
  rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    SymplecticForm.constSmooth_apply, stdSymplecticForm_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **Under standard Lean axioms, symplectic asphericity from an exact covering pullback.** If
$p \colon \tilde{M} \to M$ is a surjective smooth covering map and local diffeomorphism such that
$p^*\sigma = d\alpha$ is exact on $\tilde{M}$, then $(M, \sigma)$ is symplectically aspherical:
every smooth map $v \colon S^2 \to M$ lifts to $\tilde{M}$ (since $S^2$ is simply connected), so
$\int_{S^2} v^*\sigma = 0$. -/
theorem SmoothTwoForm.isSymplecticallyAspherical_of_isCoveringMap_exact
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂' : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂' ∞ M₂]
    {σ : SmoothTwoForm I₂' M₂} {p : M₁ → M₂}
    (hp_cov : IsCoveringMap p) (hp_surj : Function.Surjective p)
    (hp_diffeo : IsLocalDiffeomorph I₁ I₂' ∞ p)
    {α : SmoothForm I₁ M₁ ℝ 1}
    (hσα : (SmoothForm.mpullback p hp_diffeo.contMDiff σ).1 = mextDeriv α.1) :
    σ.IsSymplecticallyAspherical := by
  rw [SmoothTwoForm.isSymplecticallyAspherical_iff]
  intro v hv
  have : SimplyConnectedSpace S² := simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  have : LocallyPathConnectedSpace S² := (𝓡 2).locallyPathConnectedSpace_of_chartedSpace S²
  let x₀ : S² := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨z₀, hz₀⟩ := hp_surj (v x₀)
  obtain ⟨v_tilde, ⟨-, hcomp⟩, -⟩ :=
    hp_cov.existsUnique_continuousMap_lifts ⟨v, hv.continuous⟩ x₀ z₀ hz₀
  have hcomp_eq : v = p ∘ (v_tilde : S² → M₁) := hcomp.symm
  have hv_tilde : ContMDiff (𝓡 2) I₁ ∞ (v_tilde : S² → M₁) :=
    ContMDiff.of_comp_isLocalDiffeomorph hp_diffeo v_tilde.continuous (hcomp_eq ▸ hv)
  subst hcomp_eq
  have hpull :
      SmoothForm.mpullback (p ∘ (v_tilde : S² → M₁)) hv σ =
        SmoothForm.mpullback (v_tilde : S² → M₁) hv_tilde
          (SmoothForm.mpullback p hp_diffeo.contMDiff σ) := by
    rw [SmoothForm.mpullback_mpullback]
  rw [SmoothTwoForm.symplecticArea_def, hpull, ← SmoothTwoForm.symplecticArea_def]
  exact (SmoothTwoForm.isSymplecticallyAspherical_iff _).mp
    (SmoothTwoForm.isSymplecticallyAspherical_of_eq_mextDeriv hσα) v_tilde hv_tilde

/-- **Under standard Lean axioms, symplectic asphericity of $\mathbb{T}^2$:** every smooth map $v
\colon S^2 \to
\mathbb{T}^2$ lifts to a smooth map $\tilde{v} \colon S^2 \to \mathbb{R}^2$ across the universal
covering $\mathbb{R}^2 \to \mathbb{T}^2$, pulling `torusSymplecticForm` back to the exact standard
symplectic form on $\mathbb{R}^2$, and therefore has zero symplectic area. -/
theorem isSymplecticallyAspherical_torusSymplecticForm :
    torusSymplecticForm.IsSymplecticallyAspherical :=
  SmoothTwoForm.isSymplecticallyAspherical_of_isCoveringMap_exact
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap (AddCircle.isCoveringMap_coe (1 : ℝ)))
    (AddCircle.prodMap_coe_surjective (p := 1) (q := 1))
    (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞)
    (α := (stdSymplecticForm (V := ℝ)).radialPrimitive)
    (by
      rw [mpullback_prodMap_coe_torusSymplecticForm]
      exact (stdSymplecticForm (V := ℝ)).mextDeriv_radialPrimitive.symm)

/-- **Under standard Lean axioms, non-vacuity witness on $\mathbb{T}^2$:** the standard symplectic
form
`TauCeti.torusSymplecticForm` tames the standard product almost complex structure
`SmoothAlmostComplexStructure.addCircleProd 1 1`. -/
theorem tames_torusSymplecticForm_addCircleProd :
    torusSymplecticForm.Tames (SmoothAlmostComplexStructure.addCircleProd (1 : ℝ) (1 : ℝ)) := by
  rw [SmoothTwoForm.tames_iff]
  intro x v hv
  let v' : ℝ × ℝ := v
  have hv' : v' ≠ 0 := hv
  let w : TangentSpace I₂ x := ((-v'.2, v'.1) : ℝ × ℝ)
  have hJ : SmoothAlmostComplexStructure.addCircleProd (1 : ℝ) (1 : ℝ) x v = w :=
    SmoothAlmostComplexStructure.addCircleProd_apply (1 : ℝ) (1 : ℝ) x v
  rw [hJ, eval₂_torusSymplecticForm]
  change 0 < v'.1 * v'.1 - (-v'.2) * v'.2
  rcases (show v'.1 ≠ 0 ∨ v'.2 ≠ 0 by by_contra! h; exact hv' (Prod.ext h.1 h.2)) with h1 | h2
  · linarith [mul_self_pos.mpr h1, mul_self_nonneg v'.2]
  · linarith [mul_self_nonneg v'.1, mul_self_pos.mpr h2]

end TorusAsphericity

/-! ### Non-squeezing and equal-volume symplectic rigidity corollaries -/

section NonSqueezingRigidityCorollaries

/-- In every dimension $2n \ge 2$ and for every $R \in \mathbb{R}$, the open symplectic ball
$B^{2n}(R)$ and the open symplectic cylinder $Z^{2n}(R)$ have the same Gromov width. -/
theorem gromovWidth_symplecticBall_eq_gromovWidth_symplecticCylinder
    {n : ℕ} [NeZero n] (R : ℝ) :
    gromovWidth n (symplecticBall n R) = gromovWidth n (symplecticCylinder n R) := by
  by_cases hR : 0 < R
  · rw [gromovWidth_symplecticBall hR, gromovWidth_symplecticCylinder hR]
  · rw [symplecticBall_eq_empty_of_nonpos (le_of_not_gt hR),
      symplecticCylinder_eq_empty_of_nonpos (le_of_not_gt hR)]

/-- The Gromov width of the split product domain $B^2(R) \times B^{2(n-1)}(\rho)$ is bounded above
by $\pi R^2$. -/
theorem gromovWidth_symplecticProductBall_le {n : ℕ} [NeZero n] (R ρ : ℝ) :
    gromovWidth n (symplecticProductBall n R ρ) ≤ ENNReal.ofReal (Real.pi * R ^ 2) := by
  by_cases hR : 0 < R
  · exact (gromovWidth_mono (symplecticProductBall_subset_symplecticCylinder n R ρ)).trans_eq
      (gromovWidth_symplecticCylinder hR)
  · rw [symplecticProductBall_eq_empty_of_nonpos_left (le_of_not_gt hR), gromovWidth_empty]
    exact bot_le

/-- Whenever $0 < R < r$, there is no symplectic embedding of the open ball $B^{2n}(r)$ into the
split product domain $B^2(R) \times B^{2(n-1)}(\rho)$ for any complementary radius $\rho$. -/
theorem not_exists_isSymplecticEmbeddingOn_ball_productBall {n : ℕ} [NeZero n] {r R : ℝ}
    (hR : 0 < R) (hlt : R < r) (ρ : ℝ) :
    ¬ ∃ f, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (symplecticBall n r) (symplecticProductBall n R ρ) f :=
  fun ⟨f, hf⟩ ↦ not_exists_isSymplecticEmbeddingOn_ball_cylinder_of_lt hR hlt
    ⟨f, hf.mono_right (symplecticProductBall_subset_symplecticCylinder n R ρ)⟩

/-- **Equal-volume symplectic rigidity:** for every $n \ge 2$ and $r > 0$, there exists a bounded
nonempty open subset $U \subseteq \mathbb{R}^{2n}$ having the exact same finite Lebesgue volume as
the open symplectic ball $B^{2n}(r)$, strictly smaller Gromov width $c_G(U) < c_G(B^{2n}(r))$, and
admitting no symplectic embedding of $B^{2n}(r)$. -/
theorem exists_bounded_open_equal_volume_no_symplecticEmbedding
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧
      volume U = volume (symplecticBall n r) ∧
      volume U ≠ ⊤ ∧
      gromovWidth n U < gromovWidth n (symplecticBall n r) ∧
      ¬ ∃ f, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
        (symplecticBall n r) U f := by
  let R : ℝ := r / 2
  have hR : 0 < R := half_pos hr
  have hRr : R < r := half_lt_self hr
  obtain ⟨ρ, hρ, hvol, hne_top⟩ := exists_equal_volume_symplecticProductBall hn hR hRr
  refine ⟨symplecticProductBall n R ρ, isOpen_symplecticProductBall n R ρ,
    ⟨0, zero_mem_symplecticProductBall hR hρ⟩, isBounded_symplecticProductBall n R ρ,
    hvol, hvol ▸ hne_top, ?_, not_exists_isSymplecticEmbeddingOn_ball_productBall hR hRr ρ⟩
  calc
    gromovWidth n (symplecticProductBall n R ρ)
      ≤ ENNReal.ofReal (Real.pi * R ^ 2) := gromovWidth_symplecticProductBall_le R ρ
    _ < ENNReal.ofReal (Real.pi * r ^ 2) := by
      refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos Real.pi_pos (sq_pos_of_pos hr))).mpr ?_
      exact mul_lt_mul_of_pos_left (by nlinarith) Real.pi_pos
    _ = gromovWidth n (symplecticBall n r) := (gromovWidth_symplecticBall hr).symm

end NonSqueezingRigidityCorollaries

/-! ### Gromov pseudoholomorphic compactness corollaries -/

section GromovCompactnessCorollaries

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "𝕋²" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
local notation "I₂" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)

/-- **Constancy below the sphere energy quantum.** On any closed symplectic manifold $(M, \sigma)$
with a tamed smooth almost complex structure $J$, there exists $\hbar > 0$ such that every smooth
$J$-holomorphic two-sphere $v \colon S^2 \to M$ with symplectic area strictly below $\hbar$ is
constant. -/
theorem apply_eq_of_isPseudoholomorphic_sphere_of_area_lt_quantum
    {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [BoundarylessManifold I' M] [CompactSpace M] [T2Space M]
    (σ : SmoothTwoForm I' M) (hσ : σ.IsSymplectic)
    (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J) :
    ∃ ħ : ℝ, 0 < ħ ∧
      ∀ (v : S² → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
        IsPseudoholomorphic sphereAlmostComplexStructure J v →
        σ.symplecticArea sphereTwoOrientation v hv < ħ →
        ∀ x y, v x = v y := by
  obtain ⟨ħ, hħ, hquant⟩ :=
    exists_pos_le_symplecticArea_of_isPseudoholomorphic_sphere σ hσ J htame
  refine ⟨ħ, hħ, fun v hv hhol hlt ↦ ?_⟩
  by_contra hnc
  exact not_le_of_gt hlt (hquant v hv hhol hnc)

/-- **Bubbling-set cardinality bound.** Under the hypotheses of Gromov's compactness theorem with a
nonnegative energy bound $E \ge 0$, the finite bubbling set $Z$ of the convergent subsequence
satisfies $|Z| \cdot \hbar \le E$ and $|Z| \le \lfloor E / \hbar \rfloor$. -/
theorem gromov_compactness_bubbling_card_bound.{uE', uH', uM, uE, uH, uC}
    {E' : Type uE'} {H' : Type uH'} {M : Type uM}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [BoundarylessManifold I' M] [CompactSpace M] [T2Space M]
    (σ : SmoothTwoForm I' M) (hσ : σ.IsSymplectic)
    (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J) :
    ∃ ħ : ℝ, 0 < ħ ∧
      ∀ {E : Type uE} {H : Type uH} {C : Type uC}
        [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
        [BoundarylessManifold I C] [CompactSpace C] [T2Space C]
        (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2)),
        (∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
          b 1 = j c (b 0) → b.orientation = o.orientationAt c) →
        ∀ (E_bound : ℝ), 0 ≤ E_bound →
        ∀ (u : ℕ → C → M) (hu : ∀ k, ContMDiff I I' ∞ (u k)),
        (∀ k, IsPseudoholomorphic j J (u k)) →
        (∀ k, σ.symplecticArea o (u k) (hu k) ≤ E_bound) →
        ∃ (φ : ℕ → ℕ) (Z : Finset C) (u_inf : C → M) (hu_inf : ContMDiff I I' ∞ u_inf),
          StrictMono φ ∧
          IsPseudoholomorphic j J u_inf ∧
          (Z.card : ℝ) * ħ ≤ E_bound ∧
          Z.card ≤ Nat.floor (E_bound / ħ) ∧
          σ.symplecticArea o u_inf hu_inf + (Z.card : ℝ) * ħ ≤ E_bound ∧
          Filter.Tendsto
            (fun k ↦ (⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u (φ k) p.1,
              (hu (φ k)).continuous.comp continuous_subtype_val⟩ :
                C(↑(Set.univ \ (Z : Set C)), M)))
            Filter.atTop
            (nhds ⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u_inf p.1,
              hu_inf.continuous.comp continuous_subtype_val⟩) := by
  obtain ⟨ħ, hħ, -, hcomp⟩ :=
    gromov_pseudoholomorphic_compactness.{uE', uH', uM, uE, uH, uC} σ hσ J htame
  refine ⟨ħ, hħ, fun j o ho E_bound hE_nonneg u hu hhol hE ↦ ?_⟩
  obtain ⟨φ, Z, u_inf, hu_inf, hφ, hhol_inf, -, hZcard, harea, hlim⟩ :=
    hcomp j o ho E_bound u hu hhol hE
  have hfloor : Z.card ≤ Nat.floor (E_bound / ħ) :=
    (Nat.le_floor_iff (div_nonneg hE_nonneg hħ.le)).mpr ((le_div_iff₀ hħ).mpr hZcard)
  exact ⟨φ, Z, u_inf, hu_inf, hφ, hhol_inf, hZcard, hfloor, harea, hlim⟩

/-- **Global no-bubbling compactness from an exact covering pullback.** If $p \colon \tilde{M} \to
M$ is a surjective smooth covering map and local diffeomorphism pulling a symplectic form $\sigma$
on a closed manifold $M$ back to an exact two-form $p^*\sigma = d\alpha$ on $\tilde{M}$, then for
every $\sigma$-tamed smooth almost complex structure $J$, every uniformly energy-bounded sequence of
smooth $J$-holomorphic curves from a closed complex-oriented surface converges globally
($Z = \emptyset$) along a subsequence. -/
theorem gromov_compactness_no_bubbling_of_isCoveringMap_exact
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [BoundarylessManifold I' M] [CompactSpace M] [T2Space M]
    (σ : SmoothTwoForm I' M) (hσ : σ.IsSymplectic)
    {p : M₁ → M} (hp_cov : IsCoveringMap p) (hp_surj : Function.Surjective p)
    (hp_diffeo : IsLocalDiffeomorph I₁ I' ∞ p)
    {α : SmoothForm I₁ M₁ ℝ 1}
    (hσα : (SmoothForm.mpullback p hp_diffeo.contMDiff σ).1 = mextDeriv α.1)
    (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J)
    {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
    [BoundarylessManifold I C] [CompactSpace C] [T2Space C]
    (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2))
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (E_bound : ℝ) (u : ℕ → C → M) (hu : ∀ k, ContMDiff I I' ∞ (u k))
    (hhol : ∀ k, IsPseudoholomorphic j J (u k))
    (hE : ∀ k, σ.symplecticArea o (u k) (hu k) ≤ E_bound) :
    ∃ (φ : ℕ → ℕ) (u_inf : C → M) (hu_inf : ContMDiff I I' ∞ u_inf),
      StrictMono φ ∧ IsPseudoholomorphic j J u_inf ∧
      σ.symplecticArea o u_inf hu_inf ≤ E_bound ∧
      Filter.Tendsto (fun k ↦ (⟨u (φ k), (hu (φ k)).continuous⟩ : C(C, M)))
        Filter.atTop (nhds ⟨u_inf, hu_inf.continuous⟩) :=
  gromov_compactness_no_bubbling_of_aspherical σ hσ
    (SmoothTwoForm.isSymplecticallyAspherical_of_isCoveringMap_exact hp_cov hp_surj hp_diffeo hσα)
    J htame j o ho E_bound u hu hhol hE

/-- **Global no-bubbling compactness on the flat two-torus $\mathbb{T}^2$.** For every smooth
almost complex structure $J$ on $\mathbb{T}^2$ tamed by `TauCeti.torusSymplecticForm`, every
uniformly energy-bounded sequence of smooth $J$-holomorphic curves from a closed complex-oriented
surface admits a subsequence converging globally ($Z = \emptyset$) in the compact-open topology. -/
theorem gromov_compactness_no_bubbling_torus
    (J : SmoothAlmostComplexStructure I₂ 𝕋²) (htame : torusSymplecticForm.Tames J)
    {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
    [BoundarylessManifold I C] [CompactSpace C] [T2Space C]
    (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2))
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (E_bound : ℝ) (u : ℕ → C → 𝕋²) (hu : ∀ k, ContMDiff I I₂ ∞ (u k))
    (hhol : ∀ k, IsPseudoholomorphic j J (u k))
    (hE : ∀ k, torusSymplecticForm.symplecticArea o (u k) (hu k) ≤ E_bound) :
    ∃ (φ : ℕ → ℕ) (u_inf : C → 𝕋²) (hu_inf : ContMDiff I I₂ ∞ u_inf),
      StrictMono φ ∧ IsPseudoholomorphic j J u_inf ∧
      torusSymplecticForm.symplecticArea o u_inf hu_inf ≤ E_bound ∧
      Filter.Tendsto (fun k ↦ (⟨u (φ k), (hu (φ k)).continuous⟩ : C(C, 𝕋²)))
        Filter.atTop (nhds ⟨u_inf, hu_inf.continuous⟩) :=
  gromov_compactness_no_bubbling_of_aspherical torusSymplecticForm
    isSymplectic_torusSymplecticForm isSymplecticallyAspherical_torusSymplecticForm
    J htame j o ho E_bound u hu hhol hE

end GromovCompactnessCorollaries

end TauCeti

end
