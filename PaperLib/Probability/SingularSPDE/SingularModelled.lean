module

public import PaperLib.Probability.SingularSPDE.DistributionalReconstruction
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Singular Modelled Distributions, Regularizing Kernels, and Kernel-Admissible Models

Foundational parabolic space-time regularity-structure infrastructure (proved in Lean with standard
axioms) supporting
Hairer's subcritical singular SPDE fixed-point theory:
- Parabolic space-time slabs $(0, T] \times \mathbb{R}^d$ and $(0, T) \times \mathbb{R}^d$, scaled
  distance $\|z\|_P = |z_0|^{1/\mathfrak{s}_0}$ to the initial hyperplane $P = \{z_0 = 0\}$,
  scaled polynomial multi-index degrees and centered monomials, and adjoint kernel convolution
  $(K^* \varphi)(y) = \int K(z - y) \varphi(z)\,dz$ on $\mathcal{D}(\mathbb{R}^{d+1}, \mathbb{R})$.
- Singular modelled distributions $\mathcal{D}^{\gamma, \eta}_P(\Gamma)$ weighted by distance to
  the initial hyperplane, together with two-model difference bounds
  $\|u; u'\|_{\gamma, \eta; \Gamma, \Gamma'}$.
- $\beta$-regularizing non-anticipative dyadic kernels with polynomial annihilation order $r_K$,
  abstract integration operators $\mathcal{I}$, polynomial sectors, kernel-admissible models,
  subcritical exponent tuples, and single-model and uniform-ball strongly locally Lipschitz
  nonlinearities.
- Complete definitional `_def`/`_iff`/`_apply` APIs, linear/monotonicity closure lemmas, and
  nontrivial positive and negative witnesses for every predicate.

## Main declarations

* Parabolic geometry & adjoint kernel: `ProbabilityTheory.timeCoord`, `ProbabilityTheory.timeSlab`,
  `ProbabilityTheory.openTimeSlab`, `ProbabilityTheory.hyperplaneDist`,
  `ProbabilityTheory.polyDeg`, `ProbabilityTheory.polyMonomial`,
  `ProbabilityTheory.polyIndexFinset`, `ProbabilityTheory.adjointKernelTestFunction`.
* Singular modelled spaces, kernels & models: `ProbabilityTheory.HasSingularModelledBoundOn`,
  `ProbabilityTheory.IsSingularModelledOn`, `ProbabilityTheory.HasSingularModelledDiffBoundOn`,
  `ProbabilityTheory.IsRegularizingKernel`, `ProbabilityTheory.IsAbstractIntegration`,
  `ProbabilityTheory.IsSubcriticalExponents`,
  `ProbabilityTheory.IsLocallyLipschitzOnSingularModelled`, `ProbabilityTheory.IsPolynomialBasis`,
  `ProbabilityTheory.IsKernelAdmissibleModel`, `ProbabilityTheory.HasModelOnlyDiffBoundOn`,
  `ProbabilityTheory.IsStronglyLocallyLipschitzAround`,
  `ProbabilityTheory.HasReconstructionBoundOn`, `ProbabilityTheory.HasModelDiffBoundOn`.
* Positive & negative witnesses: `ProbabilityTheory.isSingularModelledOn_const_zeroOrder`,
  `ProbabilityTheory.exists_not_isSingularModelledOn`,
  `ProbabilityTheory.exists_nonzero_isRegularizingKernel`,
  `ProbabilityTheory.exists_not_isRegularizingKernel_nonanticipative`,
  `ProbabilityTheory.exists_nonzero_isAbstractIntegration`,
  `ProbabilityTheory.not_isAbstractIntegration_id`,
  `ProbabilityTheory.isSubcriticalExponents_phi43`,
  `ProbabilityTheory.exists_not_isLocallyLipschitzOnSingularModelled`,
  `ProbabilityTheory.exists_not_isStronglyLocallyLipschitzAround`,
  `ProbabilityTheory.isPolynomialBasis_zeroOrder`,
  `ProbabilityTheory.not_isPolynomialBasis_zeroOrder_of_gt`,
  `ProbabilityTheory.isKernelAdmissibleModel_zeroOrder`.
-/

@[expose] public section

open Finset MeasureTheory TopologicalSpace Filter
open PaperLib.ProbabilityTheory
open scoped Distributions Topology Convolution

namespace ProbabilityTheory

/-! ### Parabolic space-time geometry, polynomials, and adjoint kernel convolution -/

section ParabolicGeometry

/-- The **parabolic time coordinate** $z_0$ of a space-time point $z \in \mathbb{R}^{d+1}$. -/
def timeCoord {d : ℕ} (z : Fin (d + 1) → ℝ) : ℝ := z 0

/-- Defining equation for `timeCoord`. -/
lemma timeCoord_def {d : ℕ} (z : Fin (d + 1) → ℝ) : timeCoord z = z 0 := rfl

/-- Evaluation of `timeCoord` at a space-time point. -/
@[simp, grind =] theorem timeCoord_apply {d : ℕ} (z : Fin (d + 1) → ℝ) : timeCoord z = z 0 := rfl

/-- The **parabolic time slab** $(0, T] \times \mathbb{R}^d \subset \mathbb{R}^{d+1}$. -/
def timeSlab {d : ℕ} (T : ℝ) : Set (Fin (d + 1) → ℝ) := { z | 0 < z 0 ∧ z 0 ≤ T }

/-- Defining set expression for `timeSlab`. -/
lemma timeSlab_def {d : ℕ} (T : ℝ) : timeSlab (d := d) T = { z | 0 < z 0 ∧ z 0 ≤ T } := rfl

/-- Membership characterization of `timeSlab`. -/
@[simp, grind =] theorem mem_timeSlab_iff {d : ℕ} {T : ℝ} {z : Fin (d + 1) → ℝ} :
    z ∈ timeSlab T ↔ 0 < z 0 ∧ z 0 ≤ T := Iff.rfl

/-- Monotonicity of `timeSlab` in the terminal time $T$. -/
theorem timeSlab_mono {d : ℕ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    timeSlab (d := d) T₁ ⊆ timeSlab T₂ := fun _ hz ↦ ⟨hz.1, hz.2.trans hT⟩

/-- Nonemptiness of `timeSlab T` for every $T > 0$. -/
theorem timeSlab_nonempty {d : ℕ} {T : ℝ} (hT : 0 < T) : (timeSlab (d := d) T).Nonempty :=
  ⟨fun _ ↦ T, hT, le_rfl⟩

/-- The **open parabolic time slab** $(0, T) \times \mathbb{R}^d \subset \mathbb{R}^{d+1}$. -/
def openTimeSlab {d : ℕ} (T : ℝ) : Set (Fin (d + 1) → ℝ) := { z | 0 < z 0 ∧ z 0 < T }

/-- Defining set expression for `openTimeSlab`. -/
lemma openTimeSlab_def {d : ℕ} (T : ℝ) : openTimeSlab (d := d) T = { z | 0 < z 0 ∧ z 0 < T } := rfl

/-- Membership characterization of `openTimeSlab`. -/
@[simp, grind =] theorem mem_openTimeSlab_iff {d : ℕ} {T : ℝ} {z : Fin (d + 1) → ℝ} :
    z ∈ openTimeSlab T ↔ 0 < z 0 ∧ z 0 < T := Iff.rfl

/-- Inclusion $(0, T) \times \mathbb{R}^d \subseteq (0, T] \times \mathbb{R}^d$. -/
theorem openTimeSlab_subset_timeSlab {d : ℕ} (T : ℝ) :
    openTimeSlab (d := d) T ⊆ timeSlab T := fun _ hz ↦ ⟨hz.1, hz.2.le⟩

/-- Hairer's **anisotropically scaled distance to the initial hyperplane** $P = \{z_0 = 0\}$:
$\|z\|_P = |z_0|^{1 / \mathfrak{s}_0}$. -/
noncomputable def hyperplaneDist {d : ℕ} (s : Fin (d + 1) → ℕ) (z : Fin (d + 1) → ℝ) : ℝ :=
  |z 0| ^ ((s 0 : ℝ)⁻¹)

/-- Defining formula for `hyperplaneDist`. -/
lemma hyperplaneDist_def {d : ℕ} (s : Fin (d + 1) → ℕ) (z : Fin (d + 1) → ℝ) :
    hyperplaneDist s z = |z 0| ^ ((s 0 : ℝ)⁻¹) := rfl

/-- Pointwise evaluation of `hyperplaneDist`. -/
@[simp, grind =] theorem hyperplaneDist_apply {d : ℕ} (s : Fin (d + 1) → ℕ) (z : Fin (d + 1) → ℝ) :
    hyperplaneDist s z = |z 0| ^ ((s 0 : ℝ)⁻¹) := rfl

/-- Nonnegativity of `hyperplaneDist`. -/
theorem hyperplaneDist_nonneg {d : ℕ} (s : Fin (d + 1) → ℕ) (z : Fin (d + 1) → ℝ) :
    0 ≤ hyperplaneDist s z := Real.rpow_nonneg (abs_nonneg _) _

/-- Positivity of `hyperplaneDist` on `timeSlab T`. -/
theorem hyperplaneDist_pos_of_mem_timeSlab {d : ℕ} (s : Fin (d + 1) → ℕ) {T : ℝ}
    {z : Fin (d + 1) → ℝ} (hz : z ∈ timeSlab T) : 0 < hyperplaneDist s z :=
  Real.rpow_pos_of_pos (abs_pos.mpr hz.1.ne') _

/-- The **anisotropically scaled multi-index degree**
$|k|_{\mathfrak{s}} = \sum_i k_i \mathfrak{s}_i$. -/
def polyDeg {d : ℕ} (s : Fin (d + 1) → ℕ) (k : Fin (d + 1) → ℕ) : ℕ :=
  ∑ i : Fin (d + 1), k i * s i

/-- Defining sum formula for `polyDeg`. -/
lemma polyDeg_def {d : ℕ} (s : Fin (d + 1) → ℕ) (k : Fin (d + 1) → ℕ) :
    polyDeg s k = ∑ i : Fin (d + 1), k i * s i := rfl

/-- Expansion of `polyDeg` as the weighted coordinate sum $\sum_i k_i \mathfrak{s}_i$. -/
@[grind =] theorem polyDeg_eq_sum {d : ℕ} (s : Fin (d + 1) → ℕ) (k : Fin (d + 1) → ℕ) :
    polyDeg s k = ∑ i : Fin (d + 1), k i * s i := rfl

/-- The zero multi-index has scaled degree $0$. -/
@[simp, grind =] theorem polyDeg_zero {d : ℕ} (s : Fin (d + 1) → ℕ) :
    polyDeg s (0 : Fin (d + 1) → ℕ) = 0 := by simp [polyDeg_eq_sum]

/-- Monotonicity of `polyDeg` under pointwise order on multi-indices. -/
theorem polyDeg_mono {d : ℕ} (s : Fin (d + 1) → ℕ) {m k : Fin (d + 1) → ℕ} (h : m ≤ k) :
    polyDeg s m ≤ polyDeg s k := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (s i) (h i)

/-- The **centered polynomial monomial** $(y - x)^k = \prod_i (y_i - x_i)^{k_i}$. -/
def polyMonomial {d : ℕ} (k : Fin (d + 1) → ℕ) (x y : Fin (d + 1) → ℝ) : ℝ :=
  ∏ i : Fin (d + 1), (y i - x i) ^ k i

/-- Defining product formula for `polyMonomial`. -/
lemma polyMonomial_def {d : ℕ} (k : Fin (d + 1) → ℕ) (x y : Fin (d + 1) → ℝ) :
    polyMonomial k x y = ∏ i : Fin (d + 1), (y i - x i) ^ k i := rfl

/-- Pointwise evaluation of `polyMonomial`. -/
@[grind =] theorem polyMonomial_apply {d : ℕ} (k : Fin (d + 1) → ℕ)
    (x y : Fin (d + 1) → ℝ) : polyMonomial k x y = ∏ i : Fin (d + 1), (y i - x i) ^ k i := rfl

/-- The zero multi-index yields the constant monomial $1$. -/
@[simp, grind =] theorem polyMonomial_zero {d : ℕ} (x y : Fin (d + 1) → ℝ) :
    polyMonomial (0 : Fin (d + 1) → ℕ) x y = 1 := by simp [polyMonomial_apply]

/-- The finite set of multi-indices $k \in \mathbb{N}^{d+1}$ with $|k|_{\mathfrak{s}} < B$. -/
noncomputable def polyIndexFinset {d : ℕ} (s : Fin (d + 1) → ℕ) (B : ℝ) :
    Finset (Fin (d + 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range (Nat.floor (max B 0) + 1)).filter
    fun k ↦ (polyDeg s k : ℝ) < B

/-- Defining filtered-product formula for `polyIndexFinset`. -/
lemma polyIndexFinset_def {d : ℕ} (s : Fin (d + 1) → ℕ) (B : ℝ) :
    polyIndexFinset s B = (by classical exact (Fintype.piFinset fun _ : Fin (d + 1) ↦
      Finset.range (Nat.floor (max B 0) + 1)).filter fun k ↦ (polyDeg s k : ℝ) < B) := rfl

/-- Membership characterization of `polyIndexFinset` under any valid scaling $\mathfrak{s}$. -/
@[simp, grind =] theorem mem_polyIndexFinset_iff {d : ℕ} {s : Fin (d + 1) → ℕ} (hs : IsScaling s)
    {B : ℝ} {k : Fin (d + 1) → ℕ} : k ∈ polyIndexFinset s B ↔ (polyDeg s k : ℝ) < B := by
  classical
  rw [polyIndexFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, hlt⟩⟩
  have hle_deg : k i ≤ polyDeg s k := by
    rw [polyDeg_eq_sum]
    exact (Nat.le_mul_of_pos_right (k i) ((isScaling_iff.mp hs) i)).trans
      (Finset.single_le_sum (f := fun j ↦ k j * s j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  exact_mod_cast (lt_of_le_of_lt (Nat.cast_le.mpr hle_deg)
    (lt_of_lt_of_le hlt (le_max_left B 0))).trans (Nat.lt_floor_add_one (max B 0))

/-- The **adjoint kernel convolution** $(K^* \varphi)(y) = \int_{\mathbb{R}^{d+1}} K(z - y)
\varphi(z)\,dz$ in $\mathcal{D}(\mathbb{R}^{d+1}, \mathbb{R})$. -/
noncomputable def adjointKernelTestFunction {d : ℕ} (k φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) :
    𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ) where
  toFun := (fun u ↦ (k : (Fin (d + 1) → ℝ) → ℝ) (-u)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (φ : (Fin (d + 1) → ℝ) → ℝ)
  contDiff' := HasCompactSupport.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    φ.hasCompactSupport (k.continuous.comp continuous_neg).locallyIntegrable φ.contDiff
  hasCompactSupport' := HasCompactSupport.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) (k.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)) φ.hasCompactSupport
  tsupport_subset' := Set.subset_univ _

/-- Underlying convolution representation of `adjointKernelTestFunction`. -/
lemma adjointKernelTestFunction_def {d : ℕ} (k φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) :
    (adjointKernelTestFunction k φ : (Fin (d + 1) → ℝ) → ℝ) =
      (fun u ↦ (k : (Fin (d + 1) → ℝ) → ℝ) (-u)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (φ : (Fin (d + 1) → ℝ) → ℝ) := rfl

/-- Pointwise integral formula for `adjointKernelTestFunction`. -/
@[simp, grind =] theorem adjointKernelTestFunction_apply {d : ℕ}
    (k φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) (y : Fin (d + 1) → ℝ) :
    adjointKernelTestFunction k φ y =
      ∫ z, (k : (Fin (d + 1) → ℝ) → ℝ) (z - y) * (φ : (Fin (d + 1) → ℝ) → ℝ) z := by
  change ((fun u ↦ (k : (Fin (d + 1) → ℝ) → ℝ) (-u))
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (φ : (Fin (d + 1) → ℝ) → ℝ)) y = _
  rw [convolution_lsmul]
  have hsub := integral_sub_left_eq_self (fun t : Fin (d + 1) → ℝ ↦
    (k : (Fin (d + 1) → ℝ) → ℝ) (-t) * (φ : (Fin (d + 1) → ℝ) → ℝ) (y - t)) volume y
  simpa only [smul_eq_mul, neg_sub, sub_sub_cancel] using hsub.symm

/-- Adjoint convolution with the zero kernel vanishes. -/
@[simp, grind =] theorem adjointKernelTestFunction_zero_left {d : ℕ}
    (φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) :
    adjointKernelTestFunction (0 : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) φ = 0 := by
  ext y; simp [adjointKernelTestFunction_apply]

/-- Adjoint convolution with the zero test function vanishes. -/
@[simp, grind =] theorem adjointKernelTestFunction_zero_right {d : ℕ}
    (k : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) :
    adjointKernelTestFunction k (0 : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) = 0 := by
  ext y; simp [adjointKernelTestFunction_apply]

end ParabolicGeometry

/-! ### Singular modelled distributions, regularizing kernels, and admissible models -/

section SingularModelledDefinitions

variable {d : ℕ} {I : Type*} {T : I → Type*}
  [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]

/-- Quantitative weighted bound for a **singular modelled distribution**
$f \in \mathcal{D}^{\gamma, \eta}_P(\Gamma)$ on $(0, T_{\max}] \times \mathbb{R}^d$, weighted by
the parabolic hyperplane distance $\|z\|_P = |z_0|^{1/\mathfrak{s}_0}$. -/
def HasSingularModelledBoundOn (s : Fin (d + 1) → ℕ) (deg : I → ℝ)
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ η Tmax C : ℝ) (f : (Fin (d + 1) → ℝ) → ∀ a, T a) : Prop :=
  0 ≤ C ∧
  (∀ z ∈ timeSlab Tmax, ∀ a : I, deg a < γ →
    ‖f z a‖ ≤ C * hyperplaneDist s z ^ (min (η - deg a) 0)) ∧
  (∀ z ∈ timeSlab Tmax, ∀ w ∈ timeSlab Tmax,
    scaledDist s z w ≤ min (hyperplaneDist s z) (hyperplaneDist s w) / 2 →
    ∀ b : I, deg b < γ → ‖f z b - Γ z w (f w) b‖ ≤ C * scaledDist s z w ^ (γ - deg b) *
      (min (hyperplaneDist s z) (hyperplaneDist s w)) ^ (η - γ))

/-- Hairer's space $\mathcal{D}^{\gamma, \eta}_P(\Gamma)$ of **singular modelled distributions**
on $(0, T_{\max}] \times \mathbb{R}^d$. -/
def IsSingularModelledOn (s : Fin (d + 1) → ℕ) (deg : I → ℝ)
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ η Tmax : ℝ) (f : (Fin (d + 1) → ℝ) → ∀ a, T a) : Prop :=
  ∃ C : ℝ, HasSingularModelledBoundOn s deg Γ γ η Tmax C f

/-- Two-model **singular modelled distribution difference bound**
$\|u; u'\|_{\gamma, \eta; \Gamma, \Gamma'} \le \delta$ on $(0, T_{\max}] \times \mathbb{R}^d$. -/
def HasSingularModelledDiffBoundOn (s : Fin (d + 1) → ℕ) (deg : I → ℝ)
    (Γ Γ' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ η Tmax δ : ℝ) (u u' : (Fin (d + 1) → ℝ) → ∀ a, T a) : Prop :=
  0 ≤ δ ∧
  (∀ z ∈ timeSlab Tmax, ∀ a : I, deg a < γ →
    ‖u z a - u' z a‖ ≤ δ * hyperplaneDist s z ^ (min (η - deg a) 0)) ∧
  (∀ z ∈ timeSlab Tmax, ∀ w ∈ timeSlab Tmax,
    scaledDist s z w ≤ min (hyperplaneDist s z) (hyperplaneDist s w) / 2 →
    ∀ b : I, deg b < γ → ‖(u z b - Γ z w (u w) b) - (u' z b - Γ' z w (u' w) b)‖ ≤
      δ * scaledDist s z w ^ (γ - deg b) *
        (min (hyperplaneDist s z) (hyperplaneDist s w)) ^ (η - γ))

/-- Hairer Assumption 5.1 **$\beta$-regularizing non-anticipative dyadic kernel**
$K = \sum_{n \ge 0} K_n$ annihilating polynomials up to scaled degree $\le r_K$, with anisotropic
multi-index derivative bounds
$|D^k K_n(z)| \le C_k 2^{n(|\mathfrak{s}| - \beta + |k|_{\mathfrak{s}})}$. -/
def IsRegularizingKernel (s : Fin (d + 1) → ℕ) (β : ℝ) (rK : ℕ)
    (K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) : Prop :=
  0 < β ∧ (∀ (n : ℕ) z, (2 : ℝ) ^ (-(n : ℤ)) < scaledDist s z 0 → K n z = 0) ∧
  (∀ (n : ℕ) z, z 0 ≤ 0 → K n z = 0) ∧
  (∀ (n : ℕ) (k : Fin (d + 1) → ℕ), polyDeg s k ≤ rK →
    ∫ y, polyMonomial k 0 y * (K n : (Fin (d + 1) → ℝ) → ℝ) y = 0) ∧
  (∀ (m : ℕ) (dir : Fin m → Fin (d + 1)), ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) z,
    |iteratedFDeriv ℝ m (K n : (Fin (d + 1) → ℝ) → ℝ) z
        (fun j ↦ Pi.single (dir j) (1 : ℝ))| ≤
      C * (2 : ℝ) ^ ((n : ℝ) * ((scalingDim s : ℝ) - β +
        ((∑ j : Fin m, s (dir j) : ℕ) : ℝ))))

/-- **Abstract integration operator** $\mathcal{I} \colon T \to T$ of order $\beta > 0$ shifting
homogeneities by $+\beta$, annihilating the polynomial subsector, and avoiding integer target
degrees on non-polynomial symbols. -/
def IsAbstractIntegration (deg : I → ℝ) (β : ℝ) (Iop : (∀ a, T a) →L[ℝ] (∀ a, T a))
    (poly : (Fin (d + 1) → ℕ) → ∀ a, T a) : Prop :=
  0 < β ∧
  (∀ (a b : I) (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) → deg b ≠ deg a + β → Iop τ b = 0) ∧
  (∀ (a : I) (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) → Iop τ ≠ 0 →
    ∀ m : ℕ, deg a + β ≠ (m : ℝ)) ∧
  (∀ k : Fin (d + 1) → ℕ, Iop (poly k) = 0)

/-- **Subcriticality exponent conditions** for singular modelled fixed-point problems with sector
minimal homogeneity $\alpha > -\mathfrak{s}_0$ and initial-time weights
$\eta, \bar{\eta} > -\mathfrak{s}_0$. -/
def IsSubcriticalExponents (s₀ : ℕ) (β α γ η γBar ηBar : ℝ) : Prop :=
  0 < β ∧ 0 < γ ∧ 0 < γBar ∧ η ≤ γ ∧ ηBar ≤ γBar ∧
  -(s₀ : ℝ) < α ∧ -(s₀ : ℝ) < η ∧ -(s₀ : ℝ) < ηBar ∧ γ < γBar + β ∧ η < min ηBar α + β

/-- Hairer Definition 7.5 single-model **locally Lipschitz nonlinearity**
$\mathcal{D}^{\gamma, \eta}_P(\Gamma) \to \mathcal{D}^{\bar{\gamma}, \bar{\eta}}_P(\Gamma)$
with a constant $L(T_0, R)$ uniform over all $T_{\max} \in (0, T_0]$. -/
def IsLocallyLipschitzOnSingularModelled (s : Fin (d + 1) → ℕ) (deg : I → ℝ)
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ η γBar ηBar : ℝ)
    (F : ((Fin (d + 1) → ℝ) → ∀ a, T a) → ((Fin (d + 1) → ℝ) → ∀ a, T a)) : Prop :=
  ∀ T₀ : ℝ, 0 < T₀ → ∀ R : ℝ, 0 ≤ R → ∃ L ≥ (0 : ℝ),
    ∀ Tmax : ℝ, 0 < Tmax → Tmax ≤ T₀ →
      (∀ u, HasSingularModelledBoundOn s deg Γ γ η Tmax R u →
        IsTruncatedAtOn deg (timeSlab Tmax) γ u →
        HasSingularModelledBoundOn s deg Γ γBar ηBar Tmax L (F u) ∧
        IsTruncatedAtOn deg (timeSlab Tmax) γBar (F u)) ∧
      (∀ u v δ, HasSingularModelledBoundOn s deg Γ γ η Tmax R u →
        HasSingularModelledBoundOn s deg Γ γ η Tmax R v →
        IsTruncatedAtOn deg (timeSlab Tmax) γ u → IsTruncatedAtOn deg (timeSlab Tmax) γ v →
        HasSingularModelledBoundOn s deg Γ γ η Tmax δ (u - v) →
        HasSingularModelledBoundOn s deg Γ γBar ηBar Tmax (L * δ) (F u - F v))

/-- **Abstract polynomial basis** up to scaled degree $< \gamma$ inside a regularity structure and
model $(\Pi, \Gamma)$. -/
def IsPolynomialBasis (s : Fin (d + 1) → ℕ) (deg : I → ℝ)
    (P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ : ℝ) (poly : (Fin (d + 1) → ℕ) → ∀ a, T a) : Prop :=
  ∀ k : Fin (d + 1) → ℕ, (polyDeg s k : ℝ) < γ →
    (∀ a : I, deg a ≠ (polyDeg s k : ℝ) → poly k a = 0) ∧
    (∀ x (φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)),
      P x (poly k) φ = ∫ y, (φ : (Fin (d + 1) → ℝ) → ℝ) y * polyMonomial k x y) ∧
    (∀ x y, Γ x y (poly k) = ∑ m ∈ Fintype.piFinset fun i ↦ Finset.range (k i + 1),
      (∏ i : Fin (d + 1), ((k i).choose (m i) : ℝ) * (x i - y i) ^ (k i - m i)) • poly m)

/-- **Kernel-admissible distributional model** $(\Pi, \Gamma)$ for a $\beta$-regularizing kernel
$K$ (annihilating polynomials up to degree $r_K$), abstract integration $\mathcal{I}$ commuting
with $\Gamma$ modulo polynomials, and polynomial basis $\mathrm{poly}$ below
$\gamma_{\mathrm{poly}}$, with spatially uniform bounds on bounded time slabs. -/
def IsKernelAdmissibleModel (s : Fin (d + 1) → ℕ) (deg : I → ℝ) (r : ℕ) (β γPoly : ℝ) (rK : ℕ)
    (K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ))
    (Iop : (∀ a, T a) →L[ℝ] (∀ a, T a)) (poly : (Fin (d + 1) → ℕ) → ∀ a, T a)
    (P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))) : Prop :=
  IsDistributionalModel s deg r P Γ ∧ IsRegularizingKernel s β rK K ∧
  IsAbstractIntegration deg β Iop poly ∧ IsPolynomialBasis s deg P Γ γPoly poly ∧
  (∀ x y (a : I) (τ : ∀ c, T c), deg a + β ≤ γPoly → (∀ c, c ≠ a → τ c = 0) →
    ∃ c : (Fin (d + 1) → ℕ) → ℝ,
      Γ x y (Iop τ) - Iop (Γ x y τ) = ∑ k ∈ polyIndexFinset s (deg a + β), c k • poly k) ∧
  (∀ Tmax : ℝ, 0 < Tmax → ∃ C ≥ (0 : ℝ),
    (∀ x : Fin (d + 1) → ℝ, -1 ≤ x 0 → x 0 ≤ Tmax + 1 →
      ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 → ∀ φ, IsUnitBallTestFunction r φ →
        ∀ a (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
          |P x τ (scaledTestFunction s x hlam φ)| ≤ C * ‖τ a‖ * lam ^ deg a ∧
          |P x (Iop τ) (scaledTestFunction s x hlam φ)| ≤ C * ‖τ a‖ * lam ^ (deg a + β)) ∧
    (∀ x y : Fin (d + 1) → ℝ, -1 ≤ x 0 → x 0 ≤ Tmax + 1 → -1 ≤ y 0 → y 0 ≤ Tmax + 1 →
      ∀ a b, deg b < deg a → ∀ (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
        ‖Γ x y τ b‖ ≤ C * ‖τ a‖ * scaledDist s x y ^ (deg a - deg b))) ∧
  (∀ (x : Fin (d + 1) → ℝ) (a : I) (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
    ∃ c : (Fin (d + 1) → ℕ) → ℝ, ∀ φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
      Summable (fun n ↦ P x τ (adjointKernelTestFunction (K n) φ)) ∧
      P x (Iop τ) φ = (∑' n : ℕ, P x τ (adjointKernelTestFunction (K n) φ)) -
        ∑ k ∈ polyIndexFinset s (deg a + β),
          c k * ∫ y, (φ : (Fin (d + 1) → ℝ) → ℝ) y * polyMonomial k x y)

/-- Hairer **model-only proximity bound** $\|\Pi; \Pi'\| + \|\Gamma; \Gamma'\| \le \delta$ on
$[-1, T_{\max} + 1] \times \mathbb{R}^d$. -/
def HasModelOnlyDiffBoundOn (s : Fin (d + 1) → ℕ) (deg : I → ℝ) (r : ℕ) (Tmax δ : ℝ)
    (P P' : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (Γ Γ' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))) : Prop :=
  0 ≤ δ ∧
  (∀ x : Fin (d + 1) → ℝ, -1 ≤ x 0 → x 0 ≤ Tmax + 1 →
    ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 → ∀ φ, IsUnitBallTestFunction r φ →
      ∀ a (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
        |(P x τ - P' x τ) (scaledTestFunction s x hlam φ)| ≤ δ * ‖τ a‖ * lam ^ deg a) ∧
  (∀ x y : Fin (d + 1) → ℝ, -1 ≤ x 0 → x 0 ≤ Tmax + 1 → -1 ≤ y 0 → y 0 ≤ Tmax + 1 →
    ∀ a b, deg b < deg a → ∀ (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
      ‖(Γ x y - Γ' x y) τ b‖ ≤ δ * ‖τ a‖ * scaledDist s x y ^ (deg a - deg b))

/-- Hairer Definition 7.5 **strongly locally Lipschitz nonlinearity** around a reference
kernel-admissible model $(\Pi, \Gamma)$, with a single Lipschitz constant $L(T_0, R)$ uniform
across all $T_{\max} \in (0, T_0]$ and all admissible models within unit distance of
$(\Pi, \Gamma)$. -/
def IsStronglyLocallyLipschitzAround (s : Fin (d + 1) → ℕ) (deg : I → ℝ) (r : ℕ)
    (β γPoly : ℝ) (rK : ℕ) (K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ))
    (Iop : (∀ a, T a) →L[ℝ] (∀ a, T a)) (poly : (Fin (d + 1) → ℕ) → ∀ a, T a)
    (P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ η γBar ηBar : ℝ)
    (F : ((Fin (d + 1) → ℝ) → ∀ a, T a) → ((Fin (d + 1) → ℝ) → ∀ a, T a)) : Prop :=
  ∀ T₀ : ℝ, 0 < T₀ → ∀ R : ℝ, 0 ≤ R → ∃ L ≥ (0 : ℝ),
    ∀ Tmax : ℝ, 0 < Tmax → Tmax ≤ T₀ →
      (∀ P₁ Γ₁, IsKernelAdmissibleModel s deg r β γPoly rK K Iop poly P₁ Γ₁ →
        HasModelOnlyDiffBoundOn s deg r Tmax 1 P P₁ Γ Γ₁ →
        (∀ u, HasSingularModelledBoundOn s deg Γ₁ γ η Tmax R u →
          IsTruncatedAtOn deg (timeSlab Tmax) γ u →
          HasSingularModelledBoundOn s deg Γ₁ γBar ηBar Tmax L (F u) ∧
          IsTruncatedAtOn deg (timeSlab Tmax) γBar (F u)) ∧
        (∀ u v δ, HasSingularModelledBoundOn s deg Γ₁ γ η Tmax R u →
          HasSingularModelledBoundOn s deg Γ₁ γ η Tmax R v →
          IsTruncatedAtOn deg (timeSlab Tmax) γ u → IsTruncatedAtOn deg (timeSlab Tmax) γ v →
          HasSingularModelledBoundOn s deg Γ₁ γ η Tmax δ (u - v) →
          HasSingularModelledBoundOn s deg Γ₁ γBar ηBar Tmax (L * δ) (F u - F v))) ∧
      (∀ P₁ Γ₁ P₂ Γ₂ δ₁,
        IsKernelAdmissibleModel s deg r β γPoly rK K Iop poly P₁ Γ₁ →
        IsKernelAdmissibleModel s deg r β γPoly rK K Iop poly P₂ Γ₂ →
        HasModelOnlyDiffBoundOn s deg r Tmax 1 P P₁ Γ Γ₁ →
        HasModelOnlyDiffBoundOn s deg r Tmax 1 P P₂ Γ Γ₂ →
        HasModelOnlyDiffBoundOn s deg r Tmax δ₁ P₁ P₂ Γ₁ Γ₂ →
        ∀ u₁ u₂ δ₂,
          HasSingularModelledBoundOn s deg Γ₁ γ η Tmax R u₁ →
          HasSingularModelledBoundOn s deg Γ₂ γ η Tmax R u₂ →
          IsTruncatedAtOn deg (timeSlab Tmax) γ u₁ → IsTruncatedAtOn deg (timeSlab Tmax) γ u₂ →
          HasSingularModelledDiffBoundOn s deg Γ₁ Γ₂ γ η Tmax δ₂ u₁ u₂ →
          HasSingularModelledDiffBoundOn s deg Γ₁ Γ₂ γBar ηBar Tmax (L * (δ₁ + δ₂))
            (F u₁) (F u₂))

/-- Local **reconstruction bound on a subset** $S \subseteq \mathbb{R}^{d+1}$. -/
def HasReconstructionBoundOn (s : Fin (d + 1) → ℕ) (r : ℕ)
    (P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (S : Set (Fin (d + 1) → ℝ)) (γ : ℝ)
    (f : (Fin (d + 1) → ℝ) → ∀ a, T a) (R : 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) : Prop :=
  ∀ Kset : Set (Fin (d + 1) → ℝ), IsCompact Kset → Kset ⊆ S → ∃ C ≥ (0 : ℝ),
    ∀ x ∈ Kset, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 → ∀ φ, IsUnitBallTestFunction r φ →
      |(R - P x (f x)) (scaledTestFunction s x hlam φ)| ≤ C * lam ^ γ

/-- Combined Hairer **model and initial-datum proximity bound** on
$(0, T_{\max}] \times \mathbb{R}^d$. -/
def HasModelDiffBoundOn (s : Fin (d + 1) → ℕ) (deg : I → ℝ) (r : ℕ) (γ η Tmax δ : ℝ)
    (P P' : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (Γ Γ' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (v₀ v₀' : (Fin (d + 1) → ℝ) → ∀ a, T a) : Prop :=
  HasSingularModelledDiffBoundOn s deg Γ Γ' γ η Tmax δ v₀ v₀' ∧
  HasModelOnlyDiffBoundOn s deg r Tmax δ P P' Γ Γ'

section PredicateAPI

variable {s : Fin (d + 1) → ℕ} {deg : I → ℝ} {r : ℕ}
  {P P' : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ))}
  {Γ Γ' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
  {K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)}
  {Iop : (∀ a, T a) →L[ℝ] (∀ a, T a)} {poly : (Fin (d + 1) → ℕ) → ∀ a, T a}
  {F : ((Fin (d + 1) → ℝ) → ∀ a, T a) → ((Fin (d + 1) → ℝ) → ∀ a, T a)}

/-- Defining characterization of `HasSingularModelledBoundOn`. -/
@[simp, grind =] theorem hasSingularModelledBoundOn_iff {γ η Tmax C : ℝ}
    {f : (Fin (d + 1) → ℝ) → ∀ a, T a} :
    HasSingularModelledBoundOn s deg Γ γ η Tmax C f ↔
      0 ≤ C ∧
      (∀ z ∈ timeSlab Tmax, ∀ a : I, deg a < γ →
        ‖f z a‖ ≤ C * hyperplaneDist s z ^ (min (η - deg a) 0)) ∧
      (∀ z ∈ timeSlab Tmax, ∀ w ∈ timeSlab Tmax,
        scaledDist s z w ≤ min (hyperplaneDist s z) (hyperplaneDist s w) / 2 →
        ∀ b : I, deg b < γ → ‖f z b - Γ z w (f w) b‖ ≤ C * scaledDist s z w ^ (γ - deg b) *
          (min (hyperplaneDist s z) (hyperplaneDist s w)) ^ (η - γ)) := Iff.rfl

/-- Defining characterization of `IsSingularModelledOn`. -/
@[simp, grind =] theorem isSingularModelledOn_iff {γ η Tmax : ℝ}
    {f : (Fin (d + 1) → ℝ) → ∀ a, T a} :
    IsSingularModelledOn s deg Γ γ η Tmax f ↔
      ∃ C : ℝ, HasSingularModelledBoundOn s deg Γ γ η Tmax C f := Iff.rfl

/-- Defining characterization of `HasSingularModelledDiffBoundOn`. -/
@[simp, grind =] theorem hasSingularModelledDiffBoundOn_iff {γ η Tmax δ : ℝ}
    {u u' : (Fin (d + 1) → ℝ) → ∀ a, T a} :
    HasSingularModelledDiffBoundOn s deg Γ Γ' γ η Tmax δ u u' ↔
      0 ≤ δ ∧ (∀ z ∈ timeSlab Tmax, ∀ a : I, deg a < γ →
        ‖u z a - u' z a‖ ≤ δ * hyperplaneDist s z ^ (min (η - deg a) 0)) ∧
      (∀ z ∈ timeSlab Tmax, ∀ w ∈ timeSlab Tmax,
        scaledDist s z w ≤ min (hyperplaneDist s z) (hyperplaneDist s w) / 2 →
        ∀ b : I, deg b < γ → ‖(u z b - Γ z w (u w) b) - (u' z b - Γ' z w (u' w) b)‖ ≤
          δ * scaledDist s z w ^ (γ - deg b) *
            (min (hyperplaneDist s z) (hyperplaneDist s w)) ^ (η - γ)) := Iff.rfl

/-- Defining characterization of `IsRegularizingKernel`. -/
@[simp, grind =] theorem isRegularizingKernel_iff {β : ℝ} {rK : ℕ} :
    IsRegularizingKernel s β rK K ↔
      0 < β ∧ (∀ (n : ℕ) z, (2 : ℝ) ^ (-(n : ℤ)) < scaledDist s z 0 → K n z = 0) ∧
      (∀ (n : ℕ) z, z 0 ≤ 0 → K n z = 0) ∧
      (∀ (n : ℕ) (k : Fin (d + 1) → ℕ), polyDeg s k ≤ rK →
        ∫ y, polyMonomial k 0 y * (K n : (Fin (d + 1) → ℝ) → ℝ) y = 0) ∧
      (∀ (m : ℕ) (dir : Fin m → Fin (d + 1)), ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) z,
        |iteratedFDeriv ℝ m (K n : (Fin (d + 1) → ℝ) → ℝ) z
            (fun j ↦ Pi.single (dir j) (1 : ℝ))| ≤
          C * (2 : ℝ) ^ ((n : ℝ) * ((scalingDim s : ℝ) - β +
            ((∑ j : Fin m, s (dir j) : ℕ) : ℝ)))) := Iff.rfl

/-- Defining characterization of `IsAbstractIntegration`. -/
@[simp, grind =] theorem isAbstractIntegration_iff {β : ℝ} :
    IsAbstractIntegration (T := T) deg β Iop poly ↔
      0 < β ∧
      (∀ (a b : I) (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) → deg b ≠ deg a + β → Iop τ b = 0) ∧
      (∀ (a : I) (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) → Iop τ ≠ 0 →
        ∀ m : ℕ, deg a + β ≠ (m : ℝ)) ∧
      (∀ k : Fin (d + 1) → ℕ, Iop (poly k) = 0) := Iff.rfl

/-- Defining characterization of `IsSubcriticalExponents`. -/
@[simp, grind =] theorem isSubcriticalExponents_iff {s₀ : ℕ} {β α γ η γBar ηBar : ℝ} :
    IsSubcriticalExponents s₀ β α γ η γBar ηBar ↔
      0 < β ∧ 0 < γ ∧ 0 < γBar ∧ η ≤ γ ∧ ηBar ≤ γBar ∧
      -(s₀ : ℝ) < α ∧ -(s₀ : ℝ) < η ∧ -(s₀ : ℝ) < ηBar ∧
      γ < γBar + β ∧ η < min ηBar α + β := Iff.rfl

/-- Defining characterization of `IsLocallyLipschitzOnSingularModelled`. -/
@[grind =] theorem isLocallyLipschitzOnSingularModelled_iff {γ η γBar ηBar : ℝ} :
    IsLocallyLipschitzOnSingularModelled s deg Γ γ η γBar ηBar F ↔
      ∀ T₀ : ℝ, 0 < T₀ → ∀ R : ℝ, 0 ≤ R → ∃ L ≥ (0 : ℝ),
        ∀ Tmax : ℝ, 0 < Tmax → Tmax ≤ T₀ →
          (∀ u, HasSingularModelledBoundOn s deg Γ γ η Tmax R u →
            IsTruncatedAtOn deg (timeSlab Tmax) γ u →
            HasSingularModelledBoundOn s deg Γ γBar ηBar Tmax L (F u) ∧
            IsTruncatedAtOn deg (timeSlab Tmax) γBar (F u)) ∧
          (∀ u v δ, HasSingularModelledBoundOn s deg Γ γ η Tmax R u →
            HasSingularModelledBoundOn s deg Γ γ η Tmax R v →
            IsTruncatedAtOn deg (timeSlab Tmax) γ u → IsTruncatedAtOn deg (timeSlab Tmax) γ v →
            HasSingularModelledBoundOn s deg Γ γ η Tmax δ (u - v) →
            HasSingularModelledBoundOn s deg Γ γBar ηBar Tmax (L * δ) (F u - F v)) := Iff.rfl

/-- Defining characterization of `IsPolynomialBasis`. -/
@[simp, grind =] theorem isPolynomialBasis_iff {γ : ℝ} :
    IsPolynomialBasis s deg P Γ γ poly ↔
      ∀ k : Fin (d + 1) → ℕ, (polyDeg s k : ℝ) < γ →
        (∀ a : I, deg a ≠ (polyDeg s k : ℝ) → poly k a = 0) ∧
        (∀ x (φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)),
          P x (poly k) φ = ∫ y, (φ : (Fin (d + 1) → ℝ) → ℝ) y * polyMonomial k x y) ∧
        (∀ x y, Γ x y (poly k) = ∑ m ∈ Fintype.piFinset fun i ↦ Finset.range (k i + 1),
          (∏ i : Fin (d + 1), ((k i).choose (m i) : ℝ) * (x i - y i) ^ (k i - m i)) • poly m) :=
  Iff.rfl

/-- Defining characterization of `IsKernelAdmissibleModel`. -/
@[grind =] theorem isKernelAdmissibleModel_iff {β γPoly : ℝ} {rK : ℕ} :
    IsKernelAdmissibleModel s deg r β γPoly rK K Iop poly P Γ ↔
      IsDistributionalModel s deg r P Γ ∧ IsRegularizingKernel s β rK K ∧
      IsAbstractIntegration deg β Iop poly ∧ IsPolynomialBasis s deg P Γ γPoly poly ∧
      (∀ x y (a : I) (τ : ∀ c, T c), deg a + β ≤ γPoly → (∀ c, c ≠ a → τ c = 0) →
        ∃ c : (Fin (d + 1) → ℕ) → ℝ,
          Γ x y (Iop τ) - Iop (Γ x y τ) = ∑ k ∈ polyIndexFinset s (deg a + β), c k • poly k) ∧
      (∀ Tmax : ℝ, 0 < Tmax → ∃ C ≥ (0 : ℝ),
        (∀ x : Fin (d + 1) → ℝ, -1 ≤ x 0 → x 0 ≤ Tmax + 1 →
          ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 → ∀ φ, IsUnitBallTestFunction r φ →
            ∀ a (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
              |P x τ (scaledTestFunction s x hlam φ)| ≤ C * ‖τ a‖ * lam ^ deg a ∧
              |P x (Iop τ) (scaledTestFunction s x hlam φ)| ≤ C * ‖τ a‖ * lam ^ (deg a + β)) ∧
        (∀ x y : Fin (d + 1) → ℝ, -1 ≤ x 0 → x 0 ≤ Tmax + 1 → -1 ≤ y 0 → y 0 ≤ Tmax + 1 →
          ∀ a b, deg b < deg a → ∀ (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
            ‖Γ x y τ b‖ ≤ C * ‖τ a‖ * scaledDist s x y ^ (deg a - deg b))) ∧
      (∀ (x : Fin (d + 1) → ℝ) (a : I) (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
        ∃ c : (Fin (d + 1) → ℕ) → ℝ, ∀ φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
          Summable (fun n ↦ P x τ (adjointKernelTestFunction (K n) φ)) ∧
          P x (Iop τ) φ = (∑' n : ℕ, P x τ (adjointKernelTestFunction (K n) φ)) -
            ∑ k ∈ polyIndexFinset s (deg a + β),
              c k * ∫ y, (φ : (Fin (d + 1) → ℝ) → ℝ) y * polyMonomial k x y) := Iff.rfl

/-- Defining characterization of `HasModelOnlyDiffBoundOn`. -/
@[grind =] theorem hasModelOnlyDiffBoundOn_iff {Tmax δ : ℝ} :
    HasModelOnlyDiffBoundOn s deg r Tmax δ P P' Γ Γ' ↔
      0 ≤ δ ∧
      (∀ x : Fin (d + 1) → ℝ, -1 ≤ x 0 → x 0 ≤ Tmax + 1 →
        ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 → ∀ φ, IsUnitBallTestFunction r φ →
          ∀ a (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
            |(P x τ - P' x τ) (scaledTestFunction s x hlam φ)| ≤ δ * ‖τ a‖ * lam ^ deg a) ∧
      (∀ x y : Fin (d + 1) → ℝ, -1 ≤ x 0 → x 0 ≤ Tmax + 1 → -1 ≤ y 0 → y 0 ≤ Tmax + 1 →
        ∀ a b, deg b < deg a → ∀ (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
          ‖(Γ x y - Γ' x y) τ b‖ ≤ δ * ‖τ a‖ * scaledDist s x y ^ (deg a - deg b)) := Iff.rfl

/-- Defining characterization of `IsStronglyLocallyLipschitzAround`. -/
@[grind =] theorem isStronglyLocallyLipschitzAround_iff {β γPoly : ℝ} {rK : ℕ}
    {γ η γBar ηBar : ℝ} :
    IsStronglyLocallyLipschitzAround s deg r β γPoly rK K Iop poly P Γ γ η γBar ηBar F ↔
      ∀ T₀ : ℝ, 0 < T₀ → ∀ R : ℝ, 0 ≤ R → ∃ L ≥ (0 : ℝ),
        ∀ Tmax : ℝ, 0 < Tmax → Tmax ≤ T₀ →
          (∀ P₁ Γ₁, IsKernelAdmissibleModel s deg r β γPoly rK K Iop poly P₁ Γ₁ →
            HasModelOnlyDiffBoundOn s deg r Tmax 1 P P₁ Γ Γ₁ →
            (∀ u, HasSingularModelledBoundOn s deg Γ₁ γ η Tmax R u →
              IsTruncatedAtOn deg (timeSlab Tmax) γ u →
              HasSingularModelledBoundOn s deg Γ₁ γBar ηBar Tmax L (F u) ∧
              IsTruncatedAtOn deg (timeSlab Tmax) γBar (F u)) ∧
            (∀ u v δ, HasSingularModelledBoundOn s deg Γ₁ γ η Tmax R u →
              HasSingularModelledBoundOn s deg Γ₁ γ η Tmax R v →
              IsTruncatedAtOn deg (timeSlab Tmax) γ u → IsTruncatedAtOn deg (timeSlab Tmax) γ v →
              HasSingularModelledBoundOn s deg Γ₁ γ η Tmax δ (u - v) →
              HasSingularModelledBoundOn s deg Γ₁ γBar ηBar Tmax (L * δ) (F u - F v))) ∧
          (∀ P₁ Γ₁ P₂ Γ₂ δ₁,
            IsKernelAdmissibleModel s deg r β γPoly rK K Iop poly P₁ Γ₁ →
            IsKernelAdmissibleModel s deg r β γPoly rK K Iop poly P₂ Γ₂ →
            HasModelOnlyDiffBoundOn s deg r Tmax 1 P P₁ Γ Γ₁ →
            HasModelOnlyDiffBoundOn s deg r Tmax 1 P P₂ Γ Γ₂ →
            HasModelOnlyDiffBoundOn s deg r Tmax δ₁ P₁ P₂ Γ₁ Γ₂ →
            ∀ u₁ u₂ δ₂,
              HasSingularModelledBoundOn s deg Γ₁ γ η Tmax R u₁ →
              HasSingularModelledBoundOn s deg Γ₂ γ η Tmax R u₂ →
              IsTruncatedAtOn deg (timeSlab Tmax) γ u₁ → IsTruncatedAtOn deg (timeSlab Tmax) γ u₂ →
              HasSingularModelledDiffBoundOn s deg Γ₁ Γ₂ γ η Tmax δ₂ u₁ u₂ →
              HasSingularModelledDiffBoundOn s deg Γ₁ Γ₂ γBar ηBar Tmax (L * (δ₁ + δ₂))
                (F u₁) (F u₂)) := Iff.rfl

/-- Defining characterization of `HasReconstructionBoundOn`. -/
@[simp, grind =] theorem hasReconstructionBoundOn_iff {S : Set (Fin (d + 1) → ℝ)} {γ : ℝ}
    {f : (Fin (d + 1) → ℝ) → ∀ a, T a} {R : 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)} :
    HasReconstructionBoundOn s r P S γ f R ↔
      ∀ Kset : Set (Fin (d + 1) → ℝ), IsCompact Kset → Kset ⊆ S → ∃ C ≥ (0 : ℝ),
        ∀ x ∈ Kset, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 → ∀ φ, IsUnitBallTestFunction r φ →
          |(R - P x (f x)) (scaledTestFunction s x hlam φ)| ≤ C * lam ^ γ := Iff.rfl

/-- Defining characterization of `HasModelDiffBoundOn`. -/
@[grind =] theorem hasModelDiffBoundOn_iff {γ η Tmax δ : ℝ}
    {v₀ v₀' : (Fin (d + 1) → ℝ) → ∀ a, T a} :
    HasModelDiffBoundOn s deg r γ η Tmax δ P P' Γ Γ' v₀ v₀' ↔
      HasSingularModelledDiffBoundOn s deg Γ Γ' γ η Tmax δ v₀ v₀' ∧
      HasModelOnlyDiffBoundOn s deg r Tmax δ P P' Γ Γ' := Iff.rfl

/-- The zero section satisfies `HasSingularModelledBoundOn` with constant $0$. -/
theorem hasSingularModelledBoundOn_zero (s : Fin (d + 1) → ℕ) (deg : I → ℝ)
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))) (γ η Tmax : ℝ) :
    HasSingularModelledBoundOn s deg Γ γ η Tmax 0 (0 : (Fin (d + 1) → ℝ) → ∀ a, T a) :=
  ⟨le_rfl, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ ↦ by simp⟩

/-- Increasing the bound constant preserves `HasSingularModelledBoundOn`. -/
theorem HasSingularModelledBoundOn.mono_const {γ η Tmax C₁ C₂ : ℝ}
    {f : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hf : HasSingularModelledBoundOn s deg Γ γ η Tmax C₁ f) (hC : C₁ ≤ C₂) :
    HasSingularModelledBoundOn s deg Γ γ η Tmax C₂ f :=
  ⟨hf.1.trans hC, fun z hz a ha ↦ (hf.2.1 z hz a ha).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (hyperplaneDist_nonneg s z) _)),
    fun z hz w hw hdist b hb ↦ (hf.2.2 z hz w hw hdist b hb).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (scaledDist_nonneg s z w) _))
        (Real.rpow_nonneg (le_min (hyperplaneDist_nonneg s z) (hyperplaneDist_nonneg s w)) _))⟩

/-- Restricting the time horizon $T_1 \le T_2$ preserves `HasSingularModelledBoundOn`. -/
theorem HasSingularModelledBoundOn.mono_time {γ η T₁ T₂ C : ℝ} {f : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hf : HasSingularModelledBoundOn s deg Γ γ η T₂ C f) (hT : T₁ ≤ T₂) :
    HasSingularModelledBoundOn s deg Γ γ η T₁ C f :=
  ⟨hf.1, fun z hz ↦ hf.2.1 z (timeSlab_mono hT hz),
    fun z hz w hw ↦ hf.2.2 z (timeSlab_mono hT hz) w (timeSlab_mono hT hw)⟩

/-- Addition closure of `HasSingularModelledBoundOn`. -/
theorem HasSingularModelledBoundOn.add {γ η Tmax Cf Cg : ℝ} {f g : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hf : HasSingularModelledBoundOn s deg Γ γ η Tmax Cf f)
    (hg : HasSingularModelledBoundOn s deg Γ γ η Tmax Cg g) :
    HasSingularModelledBoundOn s deg Γ γ η Tmax (Cf + Cg) (f + g) := by
  refine ⟨add_nonneg hf.1 hg.1, fun z hz a ha ↦ ?_, fun z hz w hw hdist b hb ↦ ?_⟩
  · rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hf.2.1 z hz a ha) (hg.2.1 z hz a ha))
  · have hdecomp : (f + g) z b - Γ z w ((f + g) w) b =
        (f z b - Γ z w (f w) b) + (g z b - Γ z w (g w) b) := by
      simp only [Pi.add_apply, map_add]; abel
    rw [hdecomp, add_mul, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (hf.2.2 z hz w hw hdist b hb) (hg.2.2 z hz w hw hdist b hb))

/-- Real scalar-multiplication closure of `HasSingularModelledBoundOn`. -/
theorem HasSingularModelledBoundOn.smul {γ η Tmax C : ℝ} (c : ℝ) {f : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hf : HasSingularModelledBoundOn s deg Γ γ η Tmax C f) :
    HasSingularModelledBoundOn s deg Γ γ η Tmax (|c| * C) (c • f) := by
  refine ⟨mul_nonneg (abs_nonneg c) hf.1, fun z hz a ha ↦ ?_, fun z hz w hw hdist b hb ↦ ?_⟩
  · rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2.1 z hz a ha) (abs_nonneg c)
  · have hdecomp : (c • f) z b - Γ z w ((c • f) w) b = c • (f z b - Γ z w (f w) b) := by
      simp only [Pi.smul_apply, map_smul, smul_sub]
    rw [hdecomp, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖f z b - Γ z w (f w) b‖
        ≤ |c| * (C * scaledDist s z w ^ (γ - deg b) *
            (min (hyperplaneDist s z) (hyperplaneDist s w)) ^ (η - γ)) :=
          mul_le_mul_of_nonneg_left (hf.2.2 z hz w hw hdist b hb) (abs_nonneg c)
      _ = |c| * C * scaledDist s z w ^ (γ - deg b) *
            (min (hyperplaneDist s z) (hyperplaneDist s w)) ^ (η - γ) := by ring

/-- Subtraction closure of `HasSingularModelledBoundOn`. -/
theorem HasSingularModelledBoundOn.sub {γ η Tmax Cf Cg : ℝ} {f g : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hf : HasSingularModelledBoundOn s deg Γ γ η Tmax Cf f)
    (hg : HasSingularModelledBoundOn s deg Γ γ η Tmax Cg g) :
    HasSingularModelledBoundOn s deg Γ γ η Tmax (Cf + Cg) (f - g) := by
  rw [sub_eq_add_neg]; simpa using hf.add (hg.smul (-1 : ℝ))

/-- The zero section belongs to $\mathcal{D}^{\gamma, \eta}_P(\Gamma)$. -/
theorem isSingularModelledOn_zero (s : Fin (d + 1) → ℕ) (deg : I → ℝ)
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))) (γ η Tmax : ℝ) :
    IsSingularModelledOn s deg Γ γ η Tmax (0 : (Fin (d + 1) → ℝ) → ∀ a, T a) :=
  ⟨0, hasSingularModelledBoundOn_zero s deg Γ γ η Tmax⟩

/-- Addition closure of $\mathcal{D}^{\gamma, \eta}_P(\Gamma)$. -/
theorem IsSingularModelledOn.add {γ η Tmax : ℝ} {f g : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hf : IsSingularModelledOn s deg Γ γ η Tmax f) (hg : IsSingularModelledOn s deg Γ γ η Tmax g) :
    IsSingularModelledOn s deg Γ γ η Tmax (f + g) :=
  let ⟨Cf, hCf⟩ := hf; let ⟨Cg, hCg⟩ := hg; ⟨Cf + Cg, hCf.add hCg⟩

/-- Real scalar-multiplication closure of $\mathcal{D}^{\gamma, \eta}_P(\Gamma)$. -/
theorem IsSingularModelledOn.smul {γ η Tmax : ℝ} (c : ℝ) {f : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hf : IsSingularModelledOn s deg Γ γ η Tmax f) :
    IsSingularModelledOn s deg Γ γ η Tmax (c • f) := let ⟨C, hC⟩ := hf; ⟨|c| * C, hC.smul c⟩

/-- Subtraction closure of $\mathcal{D}^{\gamma, \eta}_P(\Gamma)$. -/
theorem IsSingularModelledOn.sub {γ η Tmax : ℝ} {f g : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hf : IsSingularModelledOn s deg Γ γ η Tmax f) (hg : IsSingularModelledOn s deg Γ γ η Tmax g) :
    IsSingularModelledOn s deg Γ γ η Tmax (f - g) :=
  let ⟨Cf, hCf⟩ := hf; let ⟨Cg, hCg⟩ := hg; ⟨Cf + Cg, hCf.sub hCg⟩

/-- Time-horizon monotonicity of $\mathcal{D}^{\gamma, \eta}_P(\Gamma)$ for $T_1 \le T_2$. -/
theorem IsSingularModelledOn.mono_time {γ η T₁ T₂ : ℝ} {f : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hf : IsSingularModelledOn s deg Γ γ η T₂ f) (hT : T₁ ≤ T₂) :
    IsSingularModelledOn s deg Γ γ η T₁ f := let ⟨C, hC⟩ := hf; ⟨C, hC.mono_time hT⟩

/-- Reflexivity of `HasSingularModelledDiffBoundOn` with $\delta = 0$. -/
theorem hasSingularModelledDiffBoundOn_refl (s : Fin (d + 1) → ℕ) (deg : I → ℝ)
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ η Tmax : ℝ) (u : (Fin (d + 1) → ℝ) → ∀ a, T a) :
    HasSingularModelledDiffBoundOn s deg Γ Γ γ η Tmax 0 u u :=
  ⟨le_rfl, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ ↦ by simp⟩

/-- When $\Gamma' = \Gamma$, `HasSingularModelledDiffBoundOn` coincides with
`HasSingularModelledBoundOn` for $u - u'$. -/
theorem hasSingularModelledDiffBoundOn_self_iff {γ η Tmax δ : ℝ}
    {u u' : (Fin (d + 1) → ℝ) → ∀ a, T a} :
    HasSingularModelledDiffBoundOn s deg Γ Γ γ η Tmax δ u u' ↔
      HasSingularModelledBoundOn s deg Γ γ η Tmax δ (u - u') := by
  have hrew : ∀ z w b, (u - u') z b - Γ z w ((u - u') w) b =
      (u z b - Γ z w (u w) b) - (u' z b - Γ z w (u' w) b) := fun z w b ↦ by
    simp only [Pi.sub_apply, map_sub]; abel
  exact ⟨fun ⟨hδ, h1, h2⟩ ↦ ⟨hδ, h1, fun z hz w hw hdist b hb ↦ by
      rw [hrew]; exact h2 z hz w hw hdist b hb⟩,
    fun ⟨hδ, h1, h2⟩ ↦ ⟨hδ, h1, fun z hz w hw hdist b hb ↦ by
      rw [← hrew]; exact h2 z hz w hw hdist b hb⟩⟩

/-- Monotonicity of `HasSingularModelledDiffBoundOn` in $\delta$. -/
theorem HasSingularModelledDiffBoundOn.mono_bound {γ η Tmax δ₁ δ₂ : ℝ}
    {u u' : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (h : HasSingularModelledDiffBoundOn s deg Γ Γ' γ η Tmax δ₁ u u') (hδ : δ₁ ≤ δ₂) :
    HasSingularModelledDiffBoundOn s deg Γ Γ' γ η Tmax δ₂ u u' :=
  ⟨h.1.trans hδ, fun z hz a ha ↦ (h.2.1 z hz a ha).trans
    (mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg (hyperplaneDist_nonneg s z) _)),
    fun z hz w hw hdist b hb ↦ (h.2.2 z hz w hw hdist b hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg (scaledDist_nonneg s z w) _))
      (Real.rpow_nonneg (le_min (hyperplaneDist_nonneg s z) (hyperplaneDist_nonneg s w)) _))⟩

/-- The zero distribution locally reconstructs the zero section on every subset $S$. -/
theorem hasReconstructionBoundOn_zero (s : Fin (d + 1) → ℕ) (r : ℕ)
    (P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (S : Set (Fin (d + 1) → ℝ)) (γ : ℝ) :
    HasReconstructionBoundOn s r P S γ (0 : (Fin (d + 1) → ℝ) → ∀ a, T a) 0 :=
  fun _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ ↦ by simp⟩

/-- Shrinking the domain $S_1 \subseteq S_2$ preserves `HasReconstructionBoundOn`. -/
theorem HasReconstructionBoundOn.mono_set {S₁ S₂ : Set (Fin (d + 1) → ℝ)} {γ : ℝ}
    {f : (Fin (d + 1) → ℝ) → ∀ a, T a} {R : 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)}
    (hR : HasReconstructionBoundOn s r P S₂ γ f R) (hS : S₁ ⊆ S₂) :
    HasReconstructionBoundOn s r P S₁ γ f R := fun Kset hK hKS₁ ↦ hR Kset hK (hKS₁.trans hS)

/-- A global `HasReconstructionBound` implies `HasReconstructionBoundOn` on every subset $S$. -/
theorem HasReconstructionBoundOn.of_hasReconstructionBound {γ : ℝ}
    {f : (Fin (d + 1) → ℝ) → ∀ a, T a} {R : 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)}
    (hR : HasReconstructionBound s r P γ f R) (S : Set (Fin (d + 1) → ℝ)) :
    HasReconstructionBoundOn s r P S γ f R :=
  fun Kset hK _ ↦ (hasReconstructionBound_iff.mp hR) Kset hK

/-- Reflexivity of `HasModelOnlyDiffBoundOn` with $\delta = 0$. -/
theorem hasModelOnlyDiffBoundOn_refl (s : Fin (d + 1) → ℕ) (deg : I → ℝ) (r : ℕ) (Tmax : ℝ)
    (P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))) :
    HasModelOnlyDiffBoundOn s deg r Tmax 0 P P Γ Γ :=
  ⟨le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Monotonicity of `HasModelOnlyDiffBoundOn` in $\delta$. -/
theorem HasModelOnlyDiffBoundOn.mono_bound {Tmax δ₁ δ₂ : ℝ}
    (h : HasModelOnlyDiffBoundOn s deg r Tmax δ₁ P P' Γ Γ') (hδ : δ₁ ≤ δ₂) :
    HasModelOnlyDiffBoundOn s deg r Tmax δ₂ P P' Γ Γ' :=
  ⟨h.1.trans hδ, fun x hx₁ hx₂ lam hlam hlam1 φ hφ a τ hτ ↦
    (h.2.1 x hx₁ hx₂ lam hlam hlam1 φ hφ a τ hτ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)) (Real.rpow_nonneg hlam.le _)),
    fun x y hx₁ hx₂ hy₁ hy₂ a b hab τ hτ ↦ (h.2.2 x y hx₁ hx₂ hy₁ hy₂ a b hab τ hτ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
        (Real.rpow_nonneg (scaledDist_nonneg s x y) _))⟩

/-- Reflexivity of `HasModelDiffBoundOn` with $\delta = 0$. -/
theorem hasModelDiffBoundOn_refl (s : Fin (d + 1) → ℕ) (deg : I → ℝ) (r : ℕ) (γ η Tmax : ℝ)
    (P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (v₀ : (Fin (d + 1) → ℝ) → ∀ a, T a) :
    HasModelDiffBoundOn s deg r γ η Tmax 0 P P Γ Γ v₀ v₀ :=
  ⟨hasSingularModelledDiffBoundOn_refl s deg Γ γ η Tmax v₀,
    hasModelOnlyDiffBoundOn_refl s deg r Tmax P Γ⟩

/-- Monotonicity of `HasModelDiffBoundOn` in $\delta$. -/
theorem HasModelDiffBoundOn.mono_bound {γ η Tmax δ₁ δ₂ : ℝ} {v₀ v₀' : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (h : HasModelDiffBoundOn s deg r γ η Tmax δ₁ P P' Γ Γ' v₀ v₀') (hδ : δ₁ ≤ δ₂) :
    HasModelDiffBoundOn s deg r γ η Tmax δ₂ P P' Γ Γ' v₀ v₀' :=
  ⟨h.1.mono_bound hδ, h.2.mono_bound hδ⟩

/-- The zero kernel satisfies `IsRegularizingKernel` for $\beta > 0$ and $r_K \in \mathbb{N}$. -/
theorem isRegularizingKernel_zero (s : Fin (d + 1) → ℕ) {β : ℝ} (hβ : 0 < β) (rK : ℕ) :
    IsRegularizingKernel s β rK (fun _ ↦ (0 : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ))) := by
  refine ⟨hβ, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp,
    fun m dir ↦ ⟨0, le_rfl, fun _ z ↦ ?_⟩⟩
  have hzero : ((0 : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) : (Fin (d + 1) → ℝ) → ℝ) = 0 := rfl
  rw [hzero, iteratedFDeriv_zero, Pi.zero_apply, zero_apply, abs_zero,
    zero_mul]

/-- The zero operator satisfies `IsAbstractIntegration` for every $\beta > 0$. -/
theorem isAbstractIntegration_zero (deg : I → ℝ) {β : ℝ} (hβ : 0 < β)
    (poly : (Fin (d + 1) → ℕ) → ∀ a, T a) : IsAbstractIntegration (T := T) deg β 0 poly :=
  ⟨hβ, fun _ _ _ _ _ ↦ rfl, fun _ _ _ hne ↦ (hne rfl).elim, fun _ ↦ rfl⟩

/-- The zero nonlinearity is locally Lipschitz with constant $0$. -/
theorem isLocallyLipschitzOnSingularModelled_zero (s : Fin (d + 1) → ℕ) (deg : I → ℝ)
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ η γBar ηBar : ℝ) :
    IsLocallyLipschitzOnSingularModelled s deg Γ γ η γBar ηBar
      (fun _ : (Fin (d + 1) → ℝ) → ∀ a, T a ↦ (0 : (Fin (d + 1) → ℝ) → ∀ a, T a)) :=
  fun _ _ _ _ ↦ ⟨0, le_rfl, fun Tmax _ _ ↦
    ⟨fun _ _ _ ↦ ⟨hasSingularModelledBoundOn_zero s deg Γ γBar ηBar Tmax, fun _ _ _ _ ↦ rfl⟩,
      fun _ _ _ _ _ _ _ _ ↦ by simp [zero_mul]⟩⟩

/-- The zero nonlinearity is strongly locally Lipschitz around any reference model. -/
theorem isStronglyLocallyLipschitzAround_zero (s : Fin (d + 1) → ℕ) (deg : I → ℝ) (r : ℕ)
    (β γPoly : ℝ) (rK : ℕ) (K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ))
    (Iop : (∀ a, T a) →L[ℝ] (∀ a, T a)) (poly : (Fin (d + 1) → ℕ) → ∀ a, T a)
    (P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (γ η γBar ηBar : ℝ) :
    IsStronglyLocallyLipschitzAround s deg r β γPoly rK K Iop poly P Γ γ η γBar ηBar
      (fun _ : (Fin (d + 1) → ℝ) → ∀ a, T a ↦ (0 : (Fin (d + 1) → ℝ) → ∀ a, T a)) :=
  fun _ _ _ _ ↦ ⟨0, le_rfl, fun Tmax _ _ ↦
    ⟨fun _ Γ₁ _ _ ↦ ⟨fun _ _ _ ↦ ⟨hasSingularModelledBoundOn_zero s deg Γ₁ γBar ηBar Tmax,
      fun _ _ _ _ ↦ rfl⟩, fun _ _ _ _ _ _ _ _ ↦ by simp [zero_mul]⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦
        ⟨by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ ↦ by simp⟩⟩⟩

/-- Negative witness: any $\beta \le 0$ fails `IsRegularizingKernel`. -/
theorem not_isRegularizingKernel_of_nonpos_beta (s : Fin (d + 1) → ℕ) {β : ℝ} (hβ : β ≤ 0)
    (rK : ℕ) (K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) : ¬ IsRegularizingKernel s β rK K :=
  fun h ↦ not_lt_of_ge hβ h.1

/-- Negative witness: any $\beta \le 0$ fails `IsKernelAdmissibleModel`. -/
theorem not_isKernelAdmissibleModel_of_nonpos_beta {β : ℝ} (hβ : β ≤ 0) (γPoly : ℝ) (rK : ℕ) :
    ¬ IsKernelAdmissibleModel s deg r β γPoly rK K Iop poly P Γ :=
  fun h ↦ not_isRegularizingKernel_of_nonpos_beta s hβ rK K h.2.1

end PredicateAPI

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: constant $1$ on `Fin 1 → ℝ` belongs to
$\mathcal{D}^{\gamma, \eta}_P(\Gamma^0)$ for $\eta \ge 0$. -/
theorem isSingularModelledOn_const_zeroOrder (d : ℕ) (s : Fin (d + 1) → ℕ) {γ η Tmax : ℝ}
    (hη : 0 ≤ η) :
    IsSingularModelledOn s (fun _ : Fin 1 ↦ (0 : ℝ)) (zeroOrderModelGamma (d + 1)) γ η Tmax
      (fun _ _ ↦ (1 : ℝ)) := by
  refine ⟨1, zero_le_one, fun z _ _ _ ↦ by simp [min_eq_right hη], fun z _ w _ _ _ _ ↦ ?_⟩
  simp only [zeroOrderModelGamma_apply, sub_self, norm_zero, one_mul]
  exact mul_nonneg (Real.rpow_nonneg (scaledDist_nonneg s z w) _)
    (Real.rpow_nonneg (le_min (hyperplaneDist_nonneg s z) (hyperplaneDist_nonneg s w)) _)

/-- Negative witness: $z \mapsto z_0^{-1}$ fails `IsSingularModelledOn` for $\eta = 0$,
$\gamma > 0$, $T_{\max} > 0$. -/
theorem exists_not_isSingularModelledOn (d : ℕ) (s : Fin (d + 1) → ℕ) {γ Tmax : ℝ}
    (hγ : 0 < γ) (hT : 0 < Tmax) :
    ∃ f : (Fin (d + 1) → ℝ) → (Fin 1 → ℝ),
      ¬ IsSingularModelledOn s (fun _ : Fin 1 ↦ (0 : ℝ)) (zeroOrderModelGamma (d + 1)) γ 0 Tmax
        f := by
  refine ⟨fun z _ ↦ (z 0)⁻¹, fun ⟨C, hC, hb, _⟩ ↦ ?_⟩
  let t : ℝ := min Tmax (C + 1)⁻¹
  have ht_pos : 0 < t := lt_min hT (inv_pos.mpr (by linarith))
  have hle := hb (fun _ ↦ t) ⟨ht_pos, min_le_left _ _⟩ 0 hγ
  simp only [sub_zero, min_self, Real.rpow_zero, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht_pos)] at hle
  have hgt : C + 1 ≤ t⁻¹ := le_inv_of_le_inv₀ ht_pos (min_le_right _ _)
  linarith

/-- Positive nontrivial witness: for isotropic scaling, $\beta > 0$, and $r_K = 0$, there exists a
nonzero mean-zero $\beta$-regularizing kernel $K$ with $K_0 \ne 0$. -/
theorem exists_nonzero_isRegularizingKernel (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
      IsRegularizingKernel (fun _ ↦ 1) β 0 K ∧ K 0 ≠ 0 := by
  classical
  let ρ : ℝ := (8 * ((d + 1 : ℕ) : ℝ))⁻¹
  have hρ_pos : 0 < ρ := by positivity
  let x₁ : Fin (d + 1) → ℝ := Pi.single 0 (2 * ρ)
  let sh : Fin (d + 1) → ℝ := Pi.single 0 (3 * ρ)
  obtain ⟨f, htsupp, hsupp, hdiff, _, hf1⟩ :=
    exists_contDiff_tsupport_subset (E := Fin (d + 1) → ℝ) (n := (⊤ : ℕ∞))
      (Metric.closedBall_mem_nhds x₁ hρ_pos)
  let f₂ : (Fin (d + 1) → ℝ) → ℝ := fun y ↦ f (y - sh)
  have hdiff₂ : ContDiff ℝ (⊤ : ℕ∞) f₂ := hdiff.comp (contDiff_id.sub contDiff_const)
  have hsupp₂ : HasCompactSupport f₂ := hsupp.comp_homeomorph (Homeomorph.subRight sh)
  let g : (Fin (d + 1) → ℝ) → ℝ := fun y ↦ f y - f₂ y
  have hdiffg : ContDiff ℝ (⊤ : ℕ∞) g := hdiff.sub hdiff₂
  have hsuppg : HasCompactSupport g := hsupp.sub hsupp₂
  let ψ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ) := ⟨g, hdiffg, hsuppg, Set.subset_univ _⟩
  let K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ) := fun n ↦ if n = 0 then ψ else 0
  have hmem_bd : ∀ z ∈ Metric.closedBall x₁ ρ, 0 < z 0 ∧ ∀ i : Fin (d + 1), |z i| ≤ 3 * ρ := by
    intro z hm; rw [Metric.mem_closedBall, dist_eq_norm] at hm
    have hcoord : ∀ i, |z i - x₁ i| ≤ ρ := fun i ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (z - x₁) i).trans hm
    refine ⟨?_, fun i ↦ ?_⟩
    · have := hcoord 0; simp only [x₁, Pi.single_eq_same] at this; rw [abs_le] at this; linarith
    · have hxi : |x₁ i| ≤ 2 * ρ := by
        by_cases h0i : i = 0
        · subst h0i; simp [x₁, abs_of_pos (mul_pos two_pos hρ_pos)]
        · simp only [x₁, Pi.single_eq_of_ne h0i, abs_zero]; positivity
      calc |z i| = |(z i - x₁ i) + x₁ i| := by ring_nf
        _ ≤ |z i - x₁ i| + |x₁ i| := abs_add_le _ _
        _ ≤ 3 * ρ := by linarith [hcoord i]
  have hf_zero_of : ∀ z ∉ Metric.closedBall x₁ ρ, f z = 0 := fun z hz ↦ by
    by_contra hne; exact hz (htsupp (subset_tsupport f hne))
  refine ⟨K, ⟨hβ, fun n z hdist ↦ ?_, fun n z hz0 ↦ ?_, fun n k hk ↦ ?_, fun m dir ↦ ?_⟩,
    fun h0 ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn; simp only [K, ite_true]; by_contra hne
      have hcases : z ∈ Metric.closedBall x₁ ρ ∨ z - sh ∈ Metric.closedBall x₁ ρ := by
        by_contra hnot; push Not at hnot
        exact hne (show f z - f (z - sh) = 0 by
          rw [hf_zero_of z hnot.1, hf_zero_of (z - sh) hnot.2, sub_self])
      have hterm : ∀ i : Fin (d + 1), |z i - 0| ^ (((1 : ℕ) : ℝ)⁻¹) ≤ 6 * ρ := fun i ↦ by
        simp only [sub_zero, Nat.cast_one, inv_one, Real.rpow_one]
        rcases hcases with hm | hm
        · exact ((hmem_bd z hm).2 i).trans (by linarith)
        · have hsh : |sh i| ≤ 3 * ρ := by
            by_cases h0i : i = 0
            · subst h0i; simp [sh, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hρ_pos)]
            · simp only [sh, Pi.single_eq_of_ne h0i, abs_zero]; positivity
          calc |z i| = |(z - sh) i + sh i| := by simp
            _ ≤ |(z - sh) i| + |sh i| := abs_add_le _ _
            _ ≤ 6 * ρ := by linarith [(hmem_bd (z - sh) hm).2 i]
      have hsd : scaledDist (fun _ : Fin (d + 1) ↦ 1) z 0 ≤ 1 := by
        rw [scaledDist_def]
        have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        calc ∑ i : Fin (d + 1), |z i - 0| ^ (((1 : ℕ) : ℝ)⁻¹)
            ≤ ∑ _i : Fin (d + 1), 6 * ρ := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = 3 / 4 := by dsimp only [ρ]; simp; field_simp [hd]; ring
          _ ≤ 1 := by norm_num
      simp only [Nat.cast_zero, neg_zero, zpow_zero] at hdist; linarith
    · simp [K, hn]
  · by_cases hn : n = 0
    · subst hn; simp only [K, ite_true]
      have h1 : z ∉ Metric.closedBall x₁ ρ := fun hm ↦ not_lt_of_ge hz0 (hmem_bd z hm).1
      have h2 : z - sh ∉ Metric.closedBall x₁ ρ := fun hm ↦ by
        have hpos := (hmem_bd (z - sh) hm).1
        simp only [Pi.sub_apply, sh, Pi.single_eq_same] at hpos; linarith
      exact show f z - f (z - sh) = 0 by rw [hf_zero_of z h1, hf_zero_of (z - sh) h2, sub_self]
    · simp [K, hn]
  · have hk0 : k = 0 := by
      ext i; rw [polyDeg_eq_sum] at hk
      have hi : k i * 1 ≤ 0 := (Finset.single_le_sum (f := fun j ↦ k j * 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hk
      simp only [Pi.zero_apply]; omega
    subst hk0; simp only [polyMonomial_zero, one_mul]
    by_cases hn : n = 0
    · subst hn; simp only [K, ite_true]; change ∫ y, (f y - f (y - sh)) = 0
      rw [MeasureTheory.integral_sub (hdiff.continuous.integrable_of_hasCompactSupport hsupp)
        (hdiff₂.continuous.integrable_of_hasCompactSupport hsupp₂),
        MeasureTheory.integral_sub_right_eq_self f sh, sub_self]
    · simp [K, hn]
  · obtain ⟨M, hM⟩ := ((hdiffg.continuous_iteratedFDeriv (m := m)
        (by simp)).norm).bounded_above_of_compact_support (hsuppg.iteratedFDeriv m).norm
    refine ⟨max M 0, le_max_right _ _, fun n z ↦ ?_⟩
    by_cases hn : n = 0
    · subst hn; simp only [K, ite_true, Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one]
      have heval : |iteratedFDeriv ℝ m g z (fun j ↦ Pi.single (dir j) (1 : ℝ))| ≤
          ‖iteratedFDeriv ℝ m g z‖ := by
        have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ m g z)
          (fun j ↦ Pi.single (dir j) (1 : ℝ))
        simpa [Real.norm_eq_abs, Pi.norm_single] using hle
      have hz := hM z; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hz
      exact heval.trans (hz.trans (le_max_left _ _))
    · simp only [K, hn, ite_false]
      have hzero : ((0 : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)) : (Fin (d + 1) → ℝ) → ℝ) = 0 := rfl
      rw [hzero, iteratedFDeriv_zero, Pi.zero_apply, zero_apply, abs_zero]
      exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg zero_le_two _)
  · have hnot : x₁ - sh ∉ Metric.closedBall x₁ ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have hge : 3 * ρ ≤ ‖sh‖ := by
        simpa [sh, Real.norm_eq_abs, abs_of_pos hρ_pos] using norm_le_pi_norm sh 0
      linarith
    have hev := congrArg (fun h : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ) ↦ h x₁) h0
    change f x₁ - f (x₁ - sh) = 0 at hev
    rw [hf1, hf_zero_of (x₁ - sh) hnot, sub_zero] at hev; exact one_ne_zero hev

/-- Negative witness: violating non-anticipativity at $z = 0$ fails `IsRegularizingKernel`. -/
theorem exists_not_isRegularizingKernel_nonanticipative (d : ℕ) (s : Fin (d + 1) → ℕ)
    (β : ℝ) (rK : ℕ) :
    ∃ K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ), ¬ IsRegularizingKernel s β rK K := by
  obtain ⟨f, _, hsupp, hdiff, _, hf0⟩ :=
    exists_contDiff_tsupport_subset (E := Fin (d + 1) → ℝ) (n := (⊤ : ℕ∞))
      (Metric.closedBall_mem_nhds (0 : Fin (d + 1) → ℝ) zero_lt_one)
  let ψ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ) := ⟨f, hdiff, hsupp, Set.subset_univ _⟩
  refine ⟨fun _ ↦ ψ, fun h ↦ ?_⟩
  have h0 : ψ 0 = 0 := h.2.2.1 0 0 le_rfl
  change f 0 = 0 at h0; rw [hf0] at h0; exact one_ne_zero h0

/-- Positive nontrivial witness: the shift $(x_0, x_1) \mapsto (0, x_0)$ on `Fin 2 → ℝ` with
degrees $(-1/2, 1/2)$ is a nonzero abstract integration operator of order $1$. -/
theorem exists_nonzero_isAbstractIntegration (d : ℕ) :
    ∃ Iop : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      IsAbstractIntegration (d := d) (T := fun _ : Fin 2 ↦ ℝ)
        (fun i ↦ if i = 0 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)) 1 Iop (fun _ ↦ 0) ∧ Iop ≠ 0 := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun τ i ↦ if i = 1 then τ 0 else 0
      map_add' := fun x y ↦ by ext i; by_cases hi : i = 1 <;> simp [hi]
      map_smul' := fun c x ↦ by ext i; by_cases hi : i = 1 <;> simp [hi] }
  refine ⟨L.toContinuousLinearMap, ⟨zero_lt_one, fun a b τ hτ hdeg ↦ ?_,
    fun a τ hτ hne m hm ↦ ?_, fun _ ↦ map_zero _⟩, fun h0 ↦ ?_⟩
  · change (if b = 1 then τ 0 else 0) = 0
    by_cases hb : b = 1
    · subst hb; by_cases ha : a = 0
      · subst ha; norm_num at hdeg
      · simp [hτ 0 (Ne.symm ha)]
    · simp [hb]
  · have ha0 : a = 0 := by
      by_contra ha; apply hne; ext b
      change (if b = 1 then τ 0 else 0) = 0; simp [hτ 0 (Ne.symm ha)]
    subst ha0; simp only [ite_true] at hm
    have h2 : (2 * m : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 1)
    omega
  · have hev := congrArg (fun M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ M (fun _ ↦ 1) 1) h0
    change (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = 0 at hev; simp at hev

/-- Negative witness: the identity operator on `Fin 1 → ℝ` fails `IsAbstractIntegration`. -/
theorem not_isAbstractIntegration_id (deg : Fin 1 → ℝ) (β : ℝ)
    (poly : (Fin (d + 1) → ℕ) → (Fin 1 → ℝ)) :
    ¬ IsAbstractIntegration (T := fun _ : Fin 1 ↦ ℝ) deg β
        (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) poly := by
  intro ⟨hβ, h, _, _⟩
  have h0 := h 0 0 (fun _ ↦ 1) (fun c hc ↦ (hc (Subsingleton.elim c 0)).elim) (by linarith)
  simp at h0

/-- Positive witness: the parabolic $\Phi^4_3$ exponent tuple satisfies `IsSubcriticalExponents`. -/
theorem isSubcriticalExponents_phi43 :
    IsSubcriticalExponents 2 2 (-3 / 2) (3 / 2) (1 / 4) (1 / 2) (-3 / 2) := by
  rw [isSubcriticalExponents_iff]; norm_num

/-- Negative witness: $\beta \le 0$ violates `IsSubcriticalExponents`. -/
theorem not_isSubcriticalExponents_of_nonpos_beta (s₀ : ℕ) {β : ℝ} (hβ : β ≤ 0)
    (α γ η γBar ηBar : ℝ) : ¬ IsSubcriticalExponents s₀ β α γ η γBar ηBar :=
  fun h ↦ not_lt_of_ge hβ h.1

/-- Negative witness: $\eta \le -\mathfrak{s}_0$ violates `IsSubcriticalExponents`. -/
theorem not_isSubcriticalExponents_of_critical_eta (s₀ : ℕ) (β α γ : ℝ) {η : ℝ}
    (hη : η ≤ -(s₀ : ℝ)) (γBar ηBar : ℝ) : ¬ IsSubcriticalExponents s₀ β α γ η γBar ηBar :=
  fun h ↦ not_lt_of_ge hη h.2.2.2.2.2.2.1

/-- Negative witness: $\bar{\eta} \le -\mathfrak{s}_0$ violates `IsSubcriticalExponents`. -/
theorem not_isSubcriticalExponents_of_critical_etaBar (s₀ : ℕ) (β α γ η γBar : ℝ) {ηBar : ℝ}
    (hη : ηBar ≤ -(s₀ : ℝ)) : ¬ IsSubcriticalExponents s₀ β α γ η γBar ηBar :=
  fun h ↦ not_lt_of_ge hη h.2.2.2.2.2.2.2.1

/-- Negative witness: $\alpha \le -\mathfrak{s}_0$ violates `IsSubcriticalExponents`. -/
theorem not_isSubcriticalExponents_of_critical_alpha (s₀ : ℕ) (β : ℝ) {α : ℝ}
    (hα : α ≤ -(s₀ : ℝ)) (γ η γBar ηBar : ℝ) : ¬ IsSubcriticalExponents s₀ β α γ η γBar ηBar :=
  fun h ↦ not_lt_of_ge hα h.2.2.2.2.2.1

/-- Negative witness: the jump map $u \mapsto \mathbf{1}_{u \ne 0}$ fails
`IsLocallyLipschitzOnSingularModelled` when $\gamma, \bar{\gamma} > 0$ and
$\eta, \bar{\eta} \ge 0$. -/
theorem exists_not_isLocallyLipschitzOnSingularModelled (d : ℕ) (s : Fin (d + 1) → ℕ)
    {γ η γBar ηBar : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η) (hγBar : 0 < γBar) (hηBar : 0 ≤ ηBar) :
    ∃ F : ((Fin (d + 1) → ℝ) → Fin 1 → ℝ) → ((Fin (d + 1) → ℝ) → Fin 1 → ℝ),
      ¬ IsLocallyLipschitzOnSingularModelled s (fun _ : Fin 1 ↦ (0 : ℝ))
          (zeroOrderModelGamma (d + 1)) γ η γBar ηBar F := by
  classical
  let F : ((Fin (d + 1) → ℝ) → Fin 1 → ℝ) → ((Fin (d + 1) → ℝ) → Fin 1 → ℝ) :=
    fun u _ _ ↦ if u = 0 then 0 else 1
  refine ⟨F, fun hF ↦ ?_⟩
  obtain ⟨L, hL, hUnif⟩ := hF 1 zero_lt_one 1 zero_le_one
  have ⟨_, hLip⟩ := hUnif 1 zero_lt_one le_rfl
  let ε : ℝ := (2 * (L + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  let u : (Fin (d + 1) → ℝ) → Fin 1 → ℝ := fun _ _ ↦ ε
  have hu_ne : u ≠ 0 := fun h ↦ hε_pos.ne' (by simpa [u] using congrFun (congrFun h 0) 0)
  have hu_bd : HasSingularModelledBoundOn s (fun _ : Fin 1 ↦ (0 : ℝ))
      (zeroOrderModelGamma (d + 1)) γ η 1 ε u := by
    refine ⟨hε_pos.le, fun z _ _ _ ↦ by simp [u, min_eq_right hη, abs_of_pos hε_pos],
      fun z _ w _ _ _ _ ↦ ?_⟩
    simp only [u, zeroOrderModelGamma_apply, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hε_pos.le (Real.rpow_nonneg (scaledDist_nonneg s z w) _))
      (Real.rpow_nonneg (le_min (hyperplaneDist_nonneg s z) (hyperplaneDist_nonneg s w)) _)
  have h0_bd := (hasSingularModelledBoundOn_zero s (fun _ : Fin 1 ↦ (0 : ℝ))
    (zeroOrderModelGamma (d + 1)) γ η 1).mono_const zero_le_one
  have hdiff := hLip u 0 ε (hu_bd.mono_const (inv_le_one_of_one_le₀ (by linarith))) h0_bd
    (fun _ _ _ ha ↦ (not_le_of_gt hγ ha).elim) (fun _ _ _ _ ↦ rfl)
    (by simpa [sub_zero] using hu_bd)
  have hpt := hdiff.2.1 (fun _ ↦ 1) ⟨zero_lt_one, le_rfl⟩ 0 hγBar
  simp only [Pi.sub_apply, F, hu_ne, ite_false, ite_true, sub_zero, min_eq_right hηBar,
    Real.rpow_zero, mul_one, Real.norm_eq_abs, abs_one] at hpt
  have hlt : L * ε < 1 := by
    dsimp only [ε]; rw [mul_inv_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (L + 1))]; linarith
  linarith

/-- Positive witness: for $\gamma \le 1$ and valid scaling $\mathfrak{s}$, the zero-order model on
`Fin 1 → ℝ` admits a polynomial basis up to degree $< \gamma$. -/
theorem isPolynomialBasis_zeroOrder {s : Fin (d + 1) → ℕ} (hs : IsScaling s) {γ : ℝ}
    (hγ : γ ≤ 1) :
    ∃ poly : (Fin (d + 1) → ℕ) → (Fin 1 → ℝ),
      IsPolynomialBasis s (fun _ : Fin 1 ↦ (0 : ℝ))
        (zeroOrderModelPi (d + 1)) (zeroOrderModelGamma (d + 1)) γ poly := by
  classical
  refine ⟨fun k ↦ if k = 0 then (fun _ ↦ 1) else 0, fun k hk ↦ ?_⟩
  have hk0 : k = 0 := by
    ext i; by_contra hne
    have h1 : 1 ≤ k i * s i := Nat.mul_pos (Nat.pos_of_ne_zero hne) ((isScaling_iff.mp hs) i)
    have hdeg : 1 ≤ polyDeg s k := by
      rw [polyDeg_eq_sum]
      exact h1.trans (Finset.single_le_sum (f := fun j ↦ k j * s j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hreal : (1 : ℝ) ≤ (polyDeg s k : ℝ) := by exact_mod_cast hdeg
    linarith
  subst hk0
  refine ⟨fun _ hne ↦ by simp at hne, fun x φ ↦ by simp [zeroOrderModelPi_apply], fun x y ↦ ?_⟩
  have hpi : (Fintype.piFinset fun i : Fin (d + 1) ↦ Finset.range ((0 : Fin (d + 1) → ℕ) i + 1)) =
      {0} := by
    ext m; simp only [Fintype.mem_piFinset, Pi.zero_apply, zero_add, Finset.mem_range,
      Nat.lt_one_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩
  rw [hpi]; simp [zeroOrderModelGamma_apply]

/-- Negative witness: for valid scaling $\mathfrak{s}$ and $\gamma > \mathfrak{s}_0$, the zero-order
model on `Fin 1 → ℝ` admits no polynomial basis up to degree $< \gamma$. -/
theorem not_isPolynomialBasis_zeroOrder_of_gt {s : Fin (d + 1) → ℕ} (hs : IsScaling s) {γ : ℝ}
    (hγ : (s 0 : ℝ) < γ) (poly : (Fin (d + 1) → ℕ) → (Fin 1 → ℝ)) :
    ¬ IsPolynomialBasis s (fun _ : Fin 1 ↦ (0 : ℝ))
        (zeroOrderModelPi (d + 1)) (zeroOrderModelGamma (d + 1)) γ poly := by
  classical
  intro hpoly
  let k : Fin (d + 1) → ℕ := Pi.single 0 1
  have hdeg : polyDeg s k = s 0 := by
    rw [polyDeg_eq_sum, Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [k, Pi.single_eq_of_ne hj])
      (by simp)]; simp [k]
  have hk_lt : (polyDeg s k : ℝ) < γ := by rwa [hdeg]
  have hs0_ne : (s 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((isScaling_iff.mp hs) 0).ne'
  have hzero : poly k 0 = 0 := (hpoly k hk_lt).1 0 (by rw [hdeg]; exact hs0_ne.symm)
  obtain ⟨φ, _, _, hI_pos⟩ := exists_nonneg_isUnitBallTestFunction_integral_pos (d + 1) 0
  have h1 := (hpoly k hk_lt).2.1 (fun _ ↦ 0) φ
  have h2 := (hpoly k hk_lt).2.1 (fun _ ↦ 1) φ
  simp only [zeroOrderModelPi_apply, hzero, mul_zero, integral_zero] at h1 h2
  have hmon : ∀ x y : Fin (d + 1) → ℝ, polyMonomial k x y = y 0 - x 0 := fun x y ↦ by
    rw [polyMonomial_apply, Finset.prod_eq_single 0
      (fun j _ hj ↦ by simp [k, Pi.single_eq_of_ne hj]) (by simp)]; simp [k]
  have hint : ∀ x : Fin (d + 1) → ℝ, Integrable (fun y : Fin (d + 1) → ℝ ↦
      (φ : (Fin (d + 1) → ℝ) → ℝ) y * (y 0 - x 0)) volume := fun x ↦ by
    have hc : Continuous (fun y : Fin (d + 1) → ℝ ↦ y 0 - x 0) :=
      (continuous_apply 0).sub continuous_const
    simpa only [smul_eq_mul] using φ.integrable_smul (hc.locallyIntegrable.locallyIntegrableOn _)
  simp only [hmon] at h1 h2
  have hdiff : (∫ y, (φ : (Fin (d + 1) → ℝ) → ℝ) y * (y 0 - 0)) -
      (∫ y, (φ : (Fin (d + 1) → ℝ) → ℝ) y * (y 0 - 1)) = 0 := by rw [← h1, ← h2, sub_self]
  rw [← integral_sub (hint (fun _ ↦ 0)) (hint (fun _ ↦ 1))] at hdiff
  have hsub_eq : (fun y : Fin (d + 1) → ℝ ↦
      (φ : (Fin (d + 1) → ℝ) → ℝ) y * (y 0 - 0) - (φ : (Fin (d + 1) → ℝ) → ℝ) y * (y 0 - 1)) =
      fun y ↦ (φ : (Fin (d + 1) → ℝ) → ℝ) y := by ext y; ring
  rw [hsub_eq] at hdiff; exact hI_pos.ne' hdiff

/-- Positive witness: the zero-order model with zero kernel and zero integration operator is
kernel-admissible for valid scaling $\mathfrak{s}$, $\beta > 0$, $\gamma_{\mathrm{poly}} \le 1$,
and $r_K \in \mathbb{N}$. -/
theorem isKernelAdmissibleModel_zeroOrder (r : ℕ) {s : Fin (d + 1) → ℕ} (hs : IsScaling s)
    {β γPoly : ℝ} (hβ : 0 < β) (hγ : γPoly ≤ 1) (rK : ℕ) :
    ∃ poly : (Fin (d + 1) → ℕ) → (Fin 1 → ℝ),
      IsKernelAdmissibleModel s (fun _ : Fin 1 ↦ (0 : ℝ)) r β γPoly rK
        (fun _ ↦ 0) 0 poly (zeroOrderModelPi (d + 1)) (zeroOrderModelGamma (d + 1)) := by
  obtain ⟨poly, hpoly⟩ := isPolynomialBasis_zeroOrder hs hγ
  refine ⟨poly, isDistributionalModel_zeroOrder (d + 1) r s, isRegularizingKernel_zero s hβ rK,
    isAbstractIntegration_zero _ hβ poly, hpoly, fun _ _ _ _ _ _ ↦ ⟨0, by simp⟩, fun _ _ ↦ ?_,
    fun _ _ _ _ ↦ ⟨0, fun _ ↦ ?_⟩⟩
  · refine ⟨(volume (Metric.closedBall (0 : Fin (d + 1) → ℝ) 1)).toReal, ENNReal.toReal_nonneg,
      fun x _ _ lam hlam _ φ hφ a τ _ ↦ ⟨?_, ?_⟩,
      fun _ _ _ _ _ _ _ _ hlt ↦ (lt_irrefl (0 : ℝ) hlt).elim⟩
    · have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
      rw [zeroOrderModelPi_apply, integral_mul_const, integral_scaledTestFunction, abs_mul,
        Real.rpow_zero, mul_one, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((MeasureTheory.abs_integral_le_integral_abs).trans
        (integral_abs_le_volume_closedBall_of_isUnitBallTestFunction hφ)) (abs_nonneg _)
    · simp only [zero_apply, map_zero, abs_zero]
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
        (Real.rpow_nonneg hlam.le _)
  · simp [summable_zero]

/-- Negative witness: for any kernel-admissible zero-order model, there exists a nonlinearity
failing `IsStronglyLocallyLipschitzAround` when $\gamma, \bar{\gamma} > 0$ and
$\eta, \bar{\eta} \ge 0$. -/
theorem exists_not_isStronglyLocallyLipschitzAround (d r : ℕ) {s : Fin (d + 1) → ℕ}
    {β γPoly : ℝ} (rK : ℕ) (K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ))
    (Iop : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) (poly : (Fin (d + 1) → ℕ) → (Fin 1 → ℝ))
    (hmod : IsKernelAdmissibleModel s (fun _ : Fin 1 ↦ (0 : ℝ)) r β γPoly rK K Iop poly
      (zeroOrderModelPi (d + 1)) (zeroOrderModelGamma (d + 1)))
    {γ η γBar ηBar : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η) (hγBar : 0 < γBar) (hηBar : 0 ≤ ηBar) :
    ∃ F : ((Fin (d + 1) → ℝ) → Fin 1 → ℝ) → ((Fin (d + 1) → ℝ) → Fin 1 → ℝ),
      ¬ IsStronglyLocallyLipschitzAround s (fun _ : Fin 1 ↦ (0 : ℝ)) r β γPoly rK K Iop poly
          (zeroOrderModelPi (d + 1)) (zeroOrderModelGamma (d + 1)) γ η γBar ηBar F := by
  obtain ⟨F, hnot⟩ := exists_not_isLocallyLipschitzOnSingularModelled d s hγ hη hγBar hηBar
  refine ⟨F, fun hstrong ↦ hnot fun T₀ hT₀ R hR ↦ ?_⟩
  obtain ⟨L, hL, hUnif⟩ := hstrong T₀ hT₀ R hR
  exact ⟨L, hL, fun Tmax hT hTle ↦ (hUnif Tmax hT hTle).1 (zeroOrderModelPi (d + 1))
    (zeroOrderModelGamma (d + 1)) hmod
    ((hasModelOnlyDiffBoundOn_refl s (fun _ : Fin 1 ↦ (0 : ℝ)) r Tmax (zeroOrderModelPi (d + 1))
      (zeroOrderModelGamma (d + 1))).mono_bound zero_le_one)⟩

end Witnesses

end SingularModelledDefinitions

end ProbabilityTheory
