module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.Analysis.Convex.Body

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Semipositive Arithmetic Hilbert–Samuel Asymptotics via Geometry of Numbers

Unconditional geometry-of-numbers foundations for the semipositive arithmetic Hilbert–Samuel
theorem (Gillet–Soulé–Zhang), developed entirely under standard Lean axioms.

## Main declarations

- **Lattice Arakelov invariants & scaling**: `arithEulerChar`, `smallSectionSet`,
  `smallSectionCount`, `h0Hat`, `maxSuccessiveMin`, `volume_real_smul_convexBody`,
  `smallSectionCount_smul`, `h0Hat_smul`, `maxSuccessiveMin_smul_lattice`, `arithEulerChar_smul`,
  and `arithEulerChar_smul_exp_neg`.
- **Minkowski–Blichfeldt counting sandwich**:
  `measureReal_div_two_pow_mul_covolume_le_smallSectionCount`,
  `arithEulerChar_add_log_measureReal_sub_le_h0Hat`, `smallSectionCount_mul_covolume_le_of_basis`,
  `smallSectionCount_mul_covolume_le_of_maxSuccessiveMin`, and
  `h0Hat_le_arithEulerChar_add_log_measureReal`.
- **Gromov distortion & arithmetic Hilbert–Samuel limit**:
  `volume_real_euclideanUnitBall_le_two_pow`, `abs_log_volume_real_euclideanUnitBall_le`,
  `h0Hat_gromov_distortion_bounds`, `abs_h0Hat_sub_arithEulerChar_le_of_gromov`, `arithVolumeSeq`,
  `arithVolume`, `tendsto_h0Hat_of_tendsto_arithEulerChar`, `tendsto_arithEulerChar_metricTwist`,
  `tendsto_h0Hat_metricTwist`, and `arithVolume_comp_mul`.
-/

public section

open Filter MeasureTheory Module Set Submodule
open scoped Matrix Pointwise Topology ENNReal

namespace PaperLib.AlgebraicGeometry.Arakelov

/-! ## Section 1: Euclidean Lattice Arakelov Invariants and Scaling -/

section BasicInvariants

variable {E : Type*} [NormedAddCommGroup E]

/-- Arakelov arithmetic Euler characteristic $\widehat{\chi}(\Lambda, \mu) =
-\log \mathrm{covol}(\Lambda, \mu)$. -/
noncomputable def arithEulerChar [MeasurableSpace E] (Λ : Submodule ℤ E)
    (μ : Measure E := by volume_tac) : ℝ := -Real.log (ZLattice.covolume Λ μ)

/-- Definitional unfolding of `arithEulerChar`. -/
theorem arithEulerChar_def [MeasurableSpace E] (Λ : Submodule ℤ E) (μ : Measure E) :
    arithEulerChar Λ μ = -Real.log (ZLattice.covolume Λ μ) := by rfl

variable [NormedSpace ℝ E]

/-- Small sections $\Lambda \cap K$ of a lattice $\Lambda \subset E$ in a convex body $K$. -/
def smallSectionSet (Λ : Submodule ℤ E) (K : ConvexBody E) : Set E :=
  {x : E | x ∈ Λ ∧ x ∈ (K : Set E)}

/-- Definitional unfolding of `smallSectionSet`. -/
theorem smallSectionSet_def (Λ : Submodule ℤ E) (K : ConvexBody E) :
    smallSectionSet Λ K = {x : E | x ∈ Λ ∧ x ∈ (K : Set E)} := by rfl

/-- Membership characterization for `smallSectionSet`. -/
@[simp, grind =]
theorem mem_smallSectionSet {Λ : Submodule ℤ E} {K : ConvexBody E} {x : E} :
    x ∈ smallSectionSet Λ K ↔ x ∈ Λ ∧ x ∈ (K : Set E) := Iff.rfl

/-- Zero belongs to `smallSectionSet Λ K` whenever $0 \in K$. -/
theorem zero_mem_smallSectionSet (Λ : Submodule ℤ E) {K : ConvexBody E}
    (hK : (0 : E) ∈ (K : Set E)) : (0 : E) ∈ smallSectionSet Λ K := ⟨Λ.zero_mem, hK⟩

/-- Finiteness of $\Lambda \cap K$ for discrete $\Lambda$ and $0 \in \mathrm{int}(K)$. -/
theorem finite_smallSectionSet (Λ : Submodule ℤ E) [DiscreteTopology Λ] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) : (smallSectionSet Λ K).Finite :=
  (ZLattice.finite_setOf_gauge_le Λ hK 1).subset fun _ hx ↦ ⟨hx.1, gauge_le_one_of_mem hx.2⟩

/-- Cardinality $\#(\Lambda \cap K)$ of small sections of $\Lambda$ in $K$. -/
noncomputable def smallSectionCount (Λ : Submodule ℤ E) (K : ConvexBody E) : ℕ :=
  Set.ncard (smallSectionSet Λ K)

/-- Definitional unfolding of `smallSectionCount`. -/
theorem smallSectionCount_def (Λ : Submodule ℤ E) (K : ConvexBody E) :
    smallSectionCount Λ K = Set.ncard (smallSectionSet Λ K) := by rfl

/-- Positivity of `smallSectionCount` when $\Lambda$ is discrete and $0 \in \mathrm{int}(K)$. -/
theorem smallSectionCount_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) : 0 < smallSectionCount Λ K :=
  (Set.ncard_pos (finite_smallSectionSet Λ hK)).mpr
    ⟨0, zero_mem_smallSectionSet Λ (interior_subset hK)⟩

/-- Monotonicity of `smallSectionCount` in the convex body. -/
theorem smallSectionCount_mono (Λ : Submodule ℤ E) [DiscreteTopology Λ] {K₁ K₂ : ConvexBody E}
    (hK₂ : (0 : E) ∈ interior (K₂ : Set E)) (hK : K₁ ≤ K₂) :
    smallSectionCount Λ K₁ ≤ smallSectionCount Λ K₂ :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨hx.1, hK hx.2⟩) (finite_smallSectionSet Λ hK₂)

/-- In a zero-dimensional space, `smallSectionCount Λ K = 1` whenever $0 \in K$. -/
theorem smallSectionCount_of_subsingleton [Subsingleton E] (Λ : Submodule ℤ E) {K : ConvexBody E}
    (hK : (0 : E) ∈ (K : Set E)) : smallSectionCount Λ K = 1 := by
  have hset : smallSectionSet Λ K = {0} := by
    ext x; exact ⟨fun _ ↦ Subsingleton.elim x 0, fun hx ↦ hx ▸ ⟨Λ.zero_mem, hK⟩⟩
  rw [smallSectionCount_def, hset, Set.ncard_singleton]

/-- Logarithmic small-section count $\widehat{h}^0(\Lambda, K) = \log \#(\Lambda \cap K)$. -/
noncomputable def h0Hat (Λ : Submodule ℤ E) (K : ConvexBody E) : ℝ :=
  Real.log (smallSectionCount Λ K : ℝ)

/-- Definitional unfolding of `h0Hat`. -/
theorem h0Hat_def (Λ : Submodule ℤ E) (K : ConvexBody E) :
    h0Hat Λ K = Real.log (smallSectionCount Λ K : ℝ) := by rfl

/-- Nonnegativity of `h0Hat` for a discrete lattice and $0 \in \mathrm{int}(K)$. -/
theorem h0Hat_nonneg (Λ : Submodule ℤ E) [DiscreteTopology Λ] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) : 0 ≤ h0Hat Λ K :=
  Real.log_nonneg (by exact_mod_cast smallSectionCount_pos Λ hK)

/-- Monotonicity of `h0Hat` in the convex body. -/
theorem h0Hat_mono (Λ : Submodule ℤ E) [DiscreteTopology Λ] {K₁ K₂ : ConvexBody E}
    (hK₁ : (0 : E) ∈ interior (K₁ : Set E)) (hK : K₁ ≤ K₂) : h0Hat Λ K₁ ≤ h0Hat Λ K₂ :=
  Real.log_le_log (by exact_mod_cast smallSectionCount_pos Λ hK₁)
    (by exact_mod_cast smallSectionCount_mono Λ (interior_mono hK hK₁) hK)

/-- In a zero-dimensional space, `h0Hat Λ K = 0` whenever $0 \in K$. -/
theorem h0Hat_of_subsingleton [Subsingleton E] (Λ : Submodule ℤ E) {K : ConvexBody E}
    (hK : (0 : E) ∈ (K : Set E)) : h0Hat Λ K = 0 := by
  rw [h0Hat_def, smallSectionCount_of_subsingleton Λ hK]; simp

/-- For $t \neq 0$, $x \in t \bullet \Lambda \iff t^{-1} x \in \Lambda$. -/
theorem mem_smul_lattice_iff_inv_smul {t : ℝ} (ht : t ≠ 0) {Λ : Submodule ℤ E} {x : E} :
    x ∈ (t • Λ : Submodule ℤ E) ↔ t⁻¹ • x ∈ Λ := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa [inv_smul_smul₀ ht] using hy,
    fun hx ↦ ⟨t⁻¹ • x, hx, smul_inv_smul₀ ht x⟩⟩

/-- Scaling $\Lambda$ by $t > 0$ equals scaling $K$ by $t^{-1}$ in `smallSectionCount`. -/
theorem smallSectionCount_smul {t : ℝ} (ht : 0 < t) (Λ : Submodule ℤ E)
    (K : ConvexBody E) : smallSectionCount (t • Λ) K =
      smallSectionCount Λ (t⁻¹ • K) := by
  have himg : (fun y : E ↦ t • y) '' smallSectionSet Λ (t⁻¹ • K) =
      smallSectionSet (t • Λ) K := by
    ext x
    simp only [Set.mem_image, mem_smallSectionSet, Submodule.mem_smul_pointwise_iff_exists,
      ConvexBody.coe_smul, Set.mem_smul_set]
    exact ⟨fun ⟨y, ⟨hyΛ, z, hzK, hzy⟩, hxy⟩ ↦
        ⟨⟨y, hyΛ, hxy⟩, hxy ▸ hzy ▸ by simpa [smul_inv_smul₀ ht.ne'] using hzK⟩,
      fun ⟨⟨y, hyΛ, hxy⟩, hxK⟩ ↦ ⟨y, ⟨hyΛ, t • y, hxy ▸ hxK, inv_smul_smul₀ ht.ne' y⟩, hxy⟩⟩
  rw [smallSectionCount_def, smallSectionCount_def, ← himg,
    Set.ncard_image_of_injective _ (smul_right_injective E ht.ne')]

/-- Scaling $\Lambda$ by $t > 0$ equals scaling $K$ by $t^{-1}$ in `h0Hat`. -/
theorem h0Hat_smul {t : ℝ} (ht : 0 < t) (Λ : Submodule ℤ E) (K : ConvexBody E) :
    h0Hat (t • Λ) K = h0Hat Λ (t⁻¹ • K) := by
  rw [h0Hat_def, h0Hat_def, smallSectionCount_smul ht Λ K]

/-- Maximal successive minimum $\lambda_{\max}(\Lambda, K)$ ($0$ if $\dim_{\mathbb{R}} E = 0$). -/
noncomputable def maxSuccessiveMin (Λ : Submodule ℤ E) (K : ConvexBody E) : ℝ :=
  if h : 0 < Module.finrank ℝ E then
    ZLattice.successiveMin Λ K ⟨Module.finrank ℝ E - 1, Nat.sub_lt h zero_lt_one⟩
  else 0

/-- Definitional unfolding of `maxSuccessiveMin`. -/
theorem maxSuccessiveMin_def (Λ : Submodule ℤ E) (K : ConvexBody E) :
    maxSuccessiveMin Λ K = if h : 0 < Module.finrank ℝ E then
      ZLattice.successiveMin Λ K ⟨Module.finrank ℝ E - 1, Nat.sub_lt h zero_lt_one⟩ else 0 := by rfl

/-- Nonnegativity of `maxSuccessiveMin`. -/
theorem maxSuccessiveMin_nonneg (Λ : Submodule ℤ E) (K : ConvexBody E) :
    0 ≤ maxSuccessiveMin Λ K := by
  rw [maxSuccessiveMin_def]; split_ifs
  · exact ZLattice.successiveMin_nonneg Λ K _
  · exact le_rfl

/-- Every successive minimum is at most `maxSuccessiveMin`. -/
theorem successiveMin_le_maxSuccessiveMin (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (i : Fin (Module.finrank ℝ E)) : ZLattice.successiveMin Λ K i ≤ maxSuccessiveMin Λ K := by
  have hr : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (by rintro h0; exact Fin.elim0 (h0 ▸ i))
  rw [maxSuccessiveMin_def]; split_ifs
  exact ZLattice.monotone_successiveMin Λ hK (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))

/-- Upper bound on `maxSuccessiveMin` from linearly independent lattice vectors in $t \cdot K$. -/
theorem maxSuccessiveMin_le_of_basis (Λ : Submodule ℤ E) {K : ConvexBody E} {t : ℝ}
    (ht : 0 ≤ t) {v : Fin (Module.finrank ℝ E) → E} (hv : LinearIndependent ℝ v)
    (hvL : ∀ i, v i ∈ Λ) (hvK : ∀ i, v i ∈ t • (K : Set E)) : maxSuccessiveMin Λ K ≤ t := by
  rw [maxSuccessiveMin_def]; split_ifs with hr
  · let e : Fin ((Module.finrank ℝ E - 1) + 1) ≃ Fin (Module.finrank ℝ E) :=
      finCongr (Nat.sub_add_cancel hr)
    exact ZLattice.successiveMin_le ht (hv.comp e e.injective) (fun j ↦ hvL (e j))
      (fun j ↦ hvK (e j))
  · exact ht

/-- Positive scaling of the convex body divides `maxSuccessiveMin` by $c$. -/
theorem maxSuccessiveMin_smul (Λ : Submodule ℤ E) (K : ConvexBody E) {c : ℝ} (hc : 0 < c) :
    maxSuccessiveMin Λ (c • K) = maxSuccessiveMin Λ K / c := by
  rw [maxSuccessiveMin_def, maxSuccessiveMin_def]; split_ifs
  · exact ZLattice.successiveMin_smul Λ K hc _
  · simp

/-- Positive scaling of the lattice multiplies `maxSuccessiveMin` by $t$. -/
theorem maxSuccessiveMin_smul_lattice {t : ℝ} (ht : 0 < t) (Λ : Submodule ℤ E)
    (K : ConvexBody E) : maxSuccessiveMin (t • Λ) K = t * maxSuccessiveMin Λ K := by
  rw [maxSuccessiveMin_def, maxSuccessiveMin_def]; split_ifs with hr
  · let f : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
    have hf : Function.Injective f := smul_right_injective E ht.ne'
    have hKmap : K.map f = t • K := by ext x; simp [f, ConvexBody.coe_smul, Set.mem_smul_set]
    have hΛmap : Λ.map ((f : E →ₗ[ℝ] E).restrictScalars ℤ) = t • Λ := by
      ext x; simp [f, Submodule.mem_smul_pointwise_iff_exists]
    have h1 := ZLattice.successiveMin_map Λ K hf
      (i := ⟨Module.finrank ℝ E - 1, Nat.sub_lt hr zero_lt_one⟩)
      (j := ⟨Module.finrank ℝ E - 1, Nat.sub_lt hr zero_lt_one⟩) rfl
    rw [hΛmap, hKmap, ZLattice.successiveMin_smul (t • Λ) K ht] at h1
    field_simp [ht.ne'] at h1 ⊢; linarith
  · simp

end BasicInvariants

section HaarScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-- Haar measure of a positively scaled convex body:
$\mu_{\mathbb{R}}(t \cdot K) = t^{\dim_{\mathbb{R}} E} \, \mu_{\mathbb{R}}(K)$ for $t > 0$. -/
theorem measureReal_smul_convexBody (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) {t : ℝ} (ht : 0 < t) :
    μ.real ((t • K : ConvexBody E) : Set E) = t ^ Module.finrank ℝ E * μ.real (K : Set E) := by
  rw [ConvexBody.coe_smul, measureReal_def, Measure.addHaar_smul_of_nonneg μ ht.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _), ← measureReal_def]

/-- Lebesgue volume of a positively scaled convex body in `EuclideanSpace ℝ (Fin r)`. -/
theorem volume_real_smul_convexBody {r : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin r)))
    {t : ℝ} (ht : 0 < t) :
    volume.real ((t • K : ConvexBody (EuclideanSpace ℝ (Fin r))) :
        Set (EuclideanSpace ℝ (Fin r))) =
      t ^ r * volume.real (K : Set (EuclideanSpace ℝ (Fin r))) := by
  simpa only [finrank_euclideanSpace_fin] using
    measureReal_smul_convexBody (volume : Measure (EuclideanSpace ℝ (Fin r))) K ht

/-- Positive lattice scaling shifts `arithEulerChar` by $-(\dim_{\mathbb{R}} E) \log t$. -/
theorem arithEulerChar_smul {t : ℝ} (ht : 0 < t) (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (μ : Measure E := by volume_tac)
    [μ.IsAddHaarMeasure] :
    arithEulerChar (t • Λ) μ =
      arithEulerChar Λ μ - (Module.finrank ℝ E : ℝ) * Real.log t := by
  rw [arithEulerChar_def, arithEulerChar_def, ZLattice.covolume_smul Λ μ,
    abs_of_pos ht, Real.log_mul (pow_pos ht _).ne' (ZLattice.covolume_ne_zero Λ μ),
    Real.log_pow]; ring

/-- Constant metric twist: scaling $\Lambda$ by $e^{-c}$ adds $(\dim_{\mathbb{R}} E) \cdot c$
to `arithEulerChar`. -/
theorem arithEulerChar_smul_exp_neg (c : ℝ) (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (μ : Measure E := by volume_tac)
    [μ.IsAddHaarMeasure] :
    arithEulerChar (Real.exp (-c) • Λ) μ =
      arithEulerChar Λ μ + (Module.finrank ℝ E : ℝ) * c := by
  rw [arithEulerChar_smul (Real.exp_pos (-c)) Λ μ, Real.log_exp]; ring

end HaarScaling

/-! ## Section 2: Minkowski–Blichfeldt Lattice-Point Counting Sandwich -/

section LatticeCounting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tsum_indicator_half_le_smallSectionCount (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {K : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E))
    (hKsymm : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) (x : E) :
    (∑' γ : Λ, (((2 : ℝ)⁻¹ • (K : Set E)).indicator (1 : E → ℝ≥0∞) (γ +ᵥ x))) ≤
      (smallSectionCount Λ K : ℝ≥0∞) := by
  classical
  let S : Set E := (2 : ℝ)⁻¹ • (K : Set E)
  let A : Set Λ := {γ : Λ | (γ : E) + x ∈ S}
  have htsum : (∑' γ : Λ, S.indicator (1 : E → ℝ≥0∞) (γ +ᵥ x)) =
      ∑' γ : Λ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ := by
    refine tsum_congr fun γ ↦ ?_
    change S.indicator (1 : E → ℝ≥0∞) ((γ : E) + x) = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ
    by_cases hγ : (γ : E) + x ∈ S
    · rw [Set.indicator_of_mem hγ, Set.indicator_of_mem (show γ ∈ A from hγ)]; rfl
    · rw [Set.indicator_of_notMem hγ, Set.indicator_of_notMem (show γ ∉ A from hγ)]
  rw [htsum]
  rcases Set.eq_empty_or_nonempty A with hA | ⟨γ₀, hγ₀⟩
  · simp [hA]
  · let φ : Λ → E := fun γ ↦ (γ : E) - (γ₀ : E)
    have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (sub_left_injective h)
    have hφ_sub : φ '' A ⊆ smallSectionSet Λ K := by
      rintro _ ⟨γ, ⟨u, huK, hu⟩, rfl⟩
      obtain ⟨v, hvK, hv⟩ := hγ₀
      dsimp only at hu hv
      refine ⟨Λ.sub_mem γ.2 γ₀.2, ?_⟩
      have heq : φ γ = (2 : ℝ)⁻¹ • u + (2 : ℝ)⁻¹ • (-v) := by
        calc φ γ = ((γ : E) + x) - ((γ₀ : E) + x) := by simp [φ]
          _ = (2 : ℝ)⁻¹ • u + (2 : ℝ)⁻¹ • (-v) := by rw [← hu, ← hv, smul_neg, sub_eq_add_neg]
      rw [heq]
      exact K.convex huK (hKsymm v hvK) (by norm_num) (by norm_num) (by norm_num)
    have hA_fin : A.Finite :=
      ((finite_smallSectionSet Λ hK0).subset hφ_sub).of_finite_image hφ_inj.injOn
    have hcard : A.ncard ≤ smallSectionCount Λ K := by
      rw [smallSectionCount_def, ← Set.ncard_image_of_injective A hφ_inj]
      exact Set.ncard_le_ncard hφ_sub (finite_smallSectionSet Λ hK0)
    have hsum_eq : (∑' γ : Λ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ) = (A.ncard : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := hA_fin.toFinset)]
      · simp only [Finset.sum_congr rfl fun _γ hγ ↦
          Set.indicator_of_mem (hA_fin.mem_toFinset.mp hγ) _,
          Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card A hA_fin]
      · exact fun γ hγ ↦ Set.indicator_of_notMem (by simpa [hA_fin.mem_toFinset] using hγ) _
    rw [hsum_eq]; exact_mod_cast hcard

private theorem fundamentalDomain_subset_smul_convexBody [FiniteDimensional ℝ E]
    {r : ℕ} (hr : Module.finrank ℝ E = r) {Λ : Submodule ℤ E}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {K : ConvexBody E} (hK0 : (0 : E) ∈ (K : Set E))
    (b : Module.Basis (Fin r) ℤ Λ) {ρ : ℝ}
    (hb : ∀ i : Fin r, (b i : E) ∈ ρ • (K : Set E)) :
    ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ) ⊆ ((r : ℝ) * ρ) • (K : Set E) := by
  let bℝ : Module.Basis (Fin r) ℝ E := b.ofZLatticeBasis ℝ Λ
  intro x hx
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have : Subsingleton E := Module.finrank_zero_iff.mp hr
    exact ⟨0, hK0, by simp [Subsingleton.elim x 0]⟩
  · have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    choose u huK hu using hb
    have hu' : ∀ i : Fin r, ρ • u i = (b i : E) := fun i ↦ hu i
    let c : Fin r → ℝ := fun i ↦ bℝ.repr x i
    have hsum_le : ∑ i : Fin r, c i / (r : ℝ) ≤ 1 := by
      calc ∑ i : Fin r, c i / (r : ℝ)
          ≤ ∑ _ : Fin r, (1 : ℝ) / (r : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hx i).2.le hr'.le
        _ = 1 := by simp; field_simp [hr'.ne']
    let w : Option (Fin r) → ℝ := Option.elim' (1 - ∑ i : Fin r, c i / (r : ℝ)) (fun i ↦ c i / r)
    let p : Option (Fin r) → E := Option.elim' 0 u
    have hw_nn : ∀ j ∈ (Finset.univ : Finset (Option (Fin r))), 0 ≤ w j := by
      rintro (_ | i) _; exacts [sub_nonneg.mpr hsum_le, div_nonneg (hx i).1 hr'.le]
    have hw_sum : ∑ j ∈ (Finset.univ : Finset (Option (Fin r))), w j = 1 := by
      rw [Fintype.sum_option]; simp [w]
    have hp_mem : ∀ j ∈ (Finset.univ : Finset (Option (Fin r))), p j ∈ (K : Set E) := by
      rintro (_ | i) _; exacts [hK0, huK i]
    refine ⟨∑ j : Option (Fin r), w j • p j, K.convex.sum_mem hw_nn hw_sum hp_mem, ?_⟩
    dsimp only; rw [Fintype.sum_option]
    simp only [w, p, Option.elim'_none, Option.elim'_some, smul_zero, zero_add, Finset.smul_sum]
    calc ∑ i : Fin r, ((r : ℝ) * ρ) • (c i / (r : ℝ)) • u i
        = ∑ i : Fin r, bℝ.repr x i • bℝ i := Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_smul, show ((r : ℝ) * ρ) * (c i / (r : ℝ)) = c i * ρ by field_simp [hr'.ne'],
            ← smul_smul, hu' i]; simp [bℝ, c]
      _ = x := bℝ.sum_repr x

private theorem pairwiseDisjoint_vadd_fundamentalDomain [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis ι ℤ Λ) :
    Pairwise fun g₁ g₂ : Λ ↦
      Disjoint ((g₁ : E) +ᵥ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ))
        ((g₂ : E) +ᵥ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)) := by
  classical
  have := Fintype.ofFinite ι
  let bℝ : Module.Basis ι ℝ E := b.ofZLatticeBasis ℝ Λ
  intro g₁ g₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hEq⟩
  apply hne; apply b.repr.injective; ext i
  have hrepr : ∀ (g : Λ), bℝ.repr (g : E) i = (b.repr g i : ℝ) := fun g ↦ by
    have hg : (g : E) = ∑ j : ι, (b.repr g j : ℝ) • bℝ j := by
      have h1 := congrArg Λ.subtype (b.sum_repr g).symm
      rw [map_sum] at h1; change (g : E) = _ at h1; rw [h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (b.repr g j) • (b j : E) = (b.repr g j : ℝ) • bℝ j
      rw [Int.cast_smul_eq_zsmul ℝ]; simp [bℝ]
    have hmap : bℝ.repr (g : E) = ∑ j : ι, (b.repr g j : ℝ) • Finsupp.single j (1 : ℝ) := by
      rw [hg, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, bℝ.repr_self]
    have hval := congrArg (Finsupp.lapply (R := ℝ) i) hmap
    rw [map_sum] at hval; simpa [Finsupp.single_apply] using hval
  have hfl : ∀ (g : Λ) (p : E), p ∈ ZSpan.fundamentalDomain bℝ →
      ⌊bℝ.repr ((g : E) + p) i⌋ = b.repr g i := fun g p hp ↦ by
    rw [map_add, Finsupp.add_apply, hrepr, Int.floor_intCast_add,
      Int.floor_eq_zero_iff.mpr (hp i), add_zero]
  have hEq' : (g₁ : E) + p₁ = (g₂ : E) + p₂ := by simpa [vadd_eq_add] using hEq.symm
  have := congrArg (fun y ↦ ⌊bℝ.repr y i⌋) hEq'
  rwa [hfl g₁ p₁ hp₁, hfl g₂ p₂ hp₂] at this

variable [MeasurableSpace E]

private theorem measureReal_convexBody_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    0 < μ.real (K : Set E) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (lt_of_lt_of_le (isOpen_interior.measure_pos μ ⟨0, hK⟩) (measure_mono interior_subset)).ne'
    K.isCompact.measure_lt_top.ne

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Minkowski–Blichfeldt lower bound**: for a discrete full-rank lattice $\Lambda \subset E$
and a symmetric convex body $K$ with $0 \in \mathrm{int}(K)$,
$\mu_{\mathbb{R}}(K) / (2^{\dim_{\mathbb{R}} E} \mathrm{covol}(\Lambda,
  \mu)) \le \#(\Lambda \cap K)$. -/
theorem measureReal_div_two_pow_mul_covolume_le_smallSectionCount
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E))
    (hKsymm : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) :
    μ.real (K : Set E) / ((2 : ℝ) ^ Module.finrank ℝ E * ZLattice.covolume Λ μ) ≤
      (smallSectionCount Λ K : ℝ) := by
  classical
  let bZ := Module.Free.chooseBasis ℤ Λ
  let b := bZ.ofZLatticeBasis ℝ Λ
  let F := ZSpan.fundamentalDomain b
  have hF : IsAddFundamentalDomain Λ F μ :=
    (bZ.ofZLatticeBasis_span ℝ Λ) ▸ ZSpan.isAddFundamentalDomain b μ
  let S : Set E := (2 : ℝ)⁻¹ • (K : Set E)
  have hS_meas : MeasurableSet S := (K.isCompact.smul (2 : ℝ)⁻¹).isClosed.measurableSet
  have : VAddInvariantMeasure (↥Λ) E μ := ⟨fun c s _ ↦ measure_preimage_add μ (c : E) s⟩
  have hlint : μ S ≤ (smallSectionCount Λ K : ℝ≥0∞) * μ F := by
    have hsum_int : ∫⁻ x in F, ∑' γ : Λ, S.indicator (1 : E → ℝ≥0∞) (γ +ᵥ x) ∂μ = μ S := by
      have hmeas : ∀ γ : Λ, Measurable (fun x : E ↦ S.indicator (1 : E → ℝ≥0∞) (γ +ᵥ x)) :=
        fun γ ↦ (measurable_const.indicator hS_meas).comp (measurable_const_add (γ : E))
      rw [lintegral_tsum fun γ ↦ (hmeas γ).aemeasurable,
        ← hF.lintegral_eq_tsum'' (S.indicator (1 : E → ℝ≥0∞)), lintegral_indicator_one hS_meas]
    calc μ S = ∫⁻ x in F, ∑' γ : Λ, S.indicator (1 : E → ℝ≥0∞) (γ +ᵥ x) ∂μ := hsum_int.symm
      _ ≤ ∫⁻ _ in F, (smallSectionCount Λ K : ℝ≥0∞) ∂μ :=
          lintegral_mono fun x ↦ tsum_indicator_half_le_smallSectionCount Λ hK0 hKsymm x
      _ = (smallSectionCount Λ K : ℝ≥0∞) * μ F := setLIntegral_const _ _
  have hF_ne_top : μ F ≠ ⊤ := fun htop ↦ by
    have hpos := ZLattice.covolume_pos Λ μ
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hF, measureReal_def, htop] at hpos
    simp at hpos
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF_ne_top) hlint
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def,
    ← ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hF, measureReal_def,
    Measure.addHaar_smul_of_nonneg μ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def, inv_pow] at hreal
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Module.finrank ℝ E := by positivity
  rw [div_le_iff₀ (mul_pos hpow (ZLattice.covolume_pos Λ μ))]
  have hmul := mul_le_mul_of_nonneg_left hreal hpow.le
  have hcancel : (2 : ℝ) ^ Module.finrank ℝ E *
      (((2 : ℝ) ^ Module.finrank ℝ E)⁻¹ * μ.real (K : Set E)) = μ.real (K : Set E) := by
    field_simp [hpow.ne']
  linarith

/-- Logarithmic Minkowski–Blichfeldt lower bound on `h0Hat`. -/
theorem arithEulerChar_add_log_measureReal_sub_le_h0Hat
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E))
    (hKsymm : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) :
    arithEulerChar Λ μ + Real.log (μ.real (K : Set E)) - (Module.finrank ℝ E : ℝ) * Real.log 2 ≤
      h0Hat Λ K := by
  have hvol_pos := measureReal_convexBody_pos μ hK0
  have hcov_pos := ZLattice.covolume_pos Λ μ
  have hden_pos : 0 < (2 : ℝ) ^ Module.finrank ℝ E * ZLattice.covolume Λ μ := by positivity
  have hlog := Real.log_le_log (div_pos hvol_pos hden_pos)
    (measureReal_div_two_pow_mul_covolume_le_smallSectionCount Λ μ hK0 hKsymm)
  rw [Real.log_div hvol_pos.ne' hden_pos.ne', Real.log_mul (by positivity) hcov_pos.ne',
    Real.log_pow] at hlog
  rw [arithEulerChar_def Λ μ, h0Hat_def]; linarith

/-- Packing upper bound from a $\mathbb{Z}$-basis of $\Lambda$ contained in $\rho \cdot K$. -/
theorem smallSectionCount_mul_covolume_le_of_basis
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E))
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ Λ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ i : Fin (Module.finrank ℝ E), (b i : E) ∈ ρ • (K : Set E)) :
    (smallSectionCount Λ K : ℝ) * ZLattice.covolume Λ μ ≤
      (1 + (Module.finrank ℝ E : ℝ) * ρ) ^ Module.finrank ℝ E * μ.real (K : Set E) := by
  classical
  let r := Module.finrank ℝ E
  let bℝ : Module.Basis (Fin r) ℝ E := b.ofZLatticeBasis ℝ Λ
  let P : Set E := ZSpan.fundamentalDomain bℝ
  have hF : IsAddFundamentalDomain Λ P μ :=
    (b.ofZLatticeBasis_span ℝ Λ) ▸ ZSpan.isAddFundamentalDomain bℝ μ
  have hP_sub : P ⊆ ((r : ℝ) * ρ) • (K : Set E) :=
    fundamentalDomain_subset_smul_convexBody rfl (interior_subset hK0) b hb
  let Sfin : Finset E := (finite_smallSectionSet Λ hK0).toFinset
  have hdisj : Set.PairwiseDisjoint (Sfin : Set E) (fun γ ↦ γ +ᵥ P) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    have hm₁ : γ₁ ∈ Λ := ((finite_smallSectionSet Λ hK0).mem_toFinset.mp hγ₁).1
    have hm₂ : γ₂ ∈ Λ := ((finite_smallSectionSet Λ hK0).mem_toFinset.mp hγ₂).1
    exact pairwiseDisjoint_vadd_fundamentalDomain b
      (show (⟨γ₁, hm₁⟩ : Λ) ≠ ⟨γ₂, hm₂⟩ from fun h ↦ hne (congrArg Subtype.val h))
  have hunion_sub : (⋃ γ ∈ Sfin, γ +ᵥ P) ⊆ (1 + (r : ℝ) * ρ) • (K : Set E) := by
    intro x hx; simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨γ, hγ, p, hp, rfl⟩
    obtain ⟨y, hyK, hy⟩ := hP_sub hp; dsimp only at hy
    have hpos : (0 : ℝ) < 1 + (r : ℝ) * ρ := by positivity
    refine ⟨(1 / (1 + (r : ℝ) * ρ)) • γ + (((r : ℝ) * ρ) / (1 + (r : ℝ) * ρ)) • y,
      K.convex ((finite_smallSectionSet Λ hK0).mem_toFinset.mp hγ).2 hyK
        (by positivity) (by positivity) (by field_simp [hpos.ne']), ?_⟩
    dsimp only; rw [smul_add, smul_smul, smul_smul, vadd_eq_add, ← hy,
      mul_one_div_cancel hpos.ne', one_smul, mul_div_cancel₀ _ hpos.ne']
  have hmeas_sum : (Sfin.card : ℝ≥0∞) * μ P ≤ μ ((1 + (r : ℝ) * ρ) • (K : Set E)) := by
    calc (Sfin.card : ℝ≥0∞) * μ P
        = ∑ γ ∈ Sfin, μ (γ +ᵥ P) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun γ _ ↦ (by rw [measure_vadd])
      _ = μ (⋃ γ ∈ Sfin, γ +ᵥ P) :=
          (measure_biUnion_finset hdisj fun γ _ ↦
            (ZSpan.fundamentalDomain_measurableSet bℝ).const_vadd γ).symm
      _ ≤ μ ((1 + (r : ℝ) * ρ) • (K : Set E)) := measure_mono hunion_sub
  have hreal := ENNReal.toReal_mono
    (K.isCompact.smul (1 + (r : ℝ) * ρ)).measure_lt_top.ne hmeas_sum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← Set.ncard_eq_toFinset_card _ (finite_smallSectionSet Λ hK0), ← smallSectionCount_def,
    ← measureReal_def, ← ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hF,
    Measure.addHaar_smul_of_nonneg μ (by positivity : 0 ≤ 1 + (r : ℝ) * ρ),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hreal
  exact hreal

/-- **Lattice-point packing upper bound via `maxSuccessiveMin`**:
$\#(\Lambda \cap K) \cdot \mathrm{covol}(\Lambda, \mu) \le
(1 + r^2 \lambda_{\max}(\Lambda, K))^r \mu_{\mathbb{R}}(K)$. -/
theorem smallSectionCount_mul_covolume_le_of_maxSuccessiveMin
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E))
    (hKsymm : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) :
    (smallSectionCount Λ K : ℝ) * ZLattice.covolume Λ μ ≤
      (1 + (Module.finrank ℝ E : ℝ) ^ 2 * maxSuccessiveMin Λ K) ^ Module.finrank ℝ E *
        μ.real (K : Set E) := by
  let r := Module.finrank ℝ E
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMin Λ hK0 hKsymm
  have hρ_nn : 0 ≤ (r : ℝ) * maxSuccessiveMin Λ K :=
    mul_nonneg (Nat.cast_nonneg r) (maxSuccessiveMin_nonneg Λ K)
  have hb' : ∀ i : Fin r, (b i : E) ∈ ((r : ℝ) * maxSuccessiveMin Λ K) • (K : Set E) := by
    intro i
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by rintro h0; exact Fin.elim0 (h0 ▸ i)))
    let t := max 1 ((((i : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin Λ K i
    have ht_nn : 0 ≤ t :=
      mul_nonneg (le_max_of_le_left zero_le_one) (ZLattice.successiveMin_nonneg Λ K i)
    have ht_le : t ≤ (r : ℝ) * maxSuccessiveMin Λ K := mul_le_mul
      (max_le hr1 (by
        have hi : ((i : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
        linarith))
      (successiveMin_le_maxSuccessiveMin Λ hK0 i) (ZLattice.successiveMin_nonneg Λ K i)
      (Nat.cast_nonneg r)
    obtain ⟨y, hyK, hy⟩ := hb i; dsimp only at hy
    rcases eq_or_lt_of_le hρ_nn with h0 | hpos
    · have ht0 : t = 0 := le_antisymm (ht_le.trans h0.symm.le) ht_nn
      refine ⟨0, interior_subset hK0, ?_⟩
      dsimp only; rw [smul_zero, ← hy]
      change 0 = t • y; rw [ht0, zero_smul]
    · let s := t / ((r : ℝ) * maxSuccessiveMin Λ K)
      have hsy := K.convex hyK (interior_subset hK0) (div_nonneg ht_nn hpos.le)
        (sub_nonneg.mpr ((div_le_one hpos).mpr ht_le)) (by ring)
      exact ⟨s • y, by simpa using hsy, by
        dsimp only; rw [smul_smul, ← hy]; congr 1; exact mul_div_cancel₀ _ hpos.ne'⟩
  simpa only [sq, mul_assoc] using smallSectionCount_mul_covolume_le_of_basis Λ μ hK0 b hρ_nn hb'

/-- Logarithmic upper bound on `h0Hat` via `maxSuccessiveMin`. -/
theorem h0Hat_le_arithEulerChar_add_log_measureReal
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E))
    (hKsymm : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) :
    h0Hat Λ K ≤ arithEulerChar Λ μ + Real.log (μ.real (K : Set E)) +
      (Module.finrank ℝ E : ℝ) *
        Real.log (1 + (Module.finrank ℝ E : ℝ) ^ 2 * maxSuccessiveMin Λ K) := by
  have hcount_pos : (0 : ℝ) < (smallSectionCount Λ K : ℝ) := by
    exact_mod_cast smallSectionCount_pos Λ hK0
  have hcov_pos := ZLattice.covolume_pos Λ μ
  have hvol_pos := measureReal_convexBody_pos μ hK0
  have hbase_pos : 0 < 1 + (Module.finrank ℝ E : ℝ) ^ 2 * maxSuccessiveMin Λ K := by
    have := maxSuccessiveMin_nonneg Λ K; positivity
  have hlog := Real.log_le_log (mul_pos hcount_pos hcov_pos)
    (smallSectionCount_mul_covolume_le_of_maxSuccessiveMin Λ μ hK0 hKsymm)
  rw [Real.log_mul hcount_pos.ne' hcov_pos.ne',
    Real.log_mul (pow_pos hbase_pos _).ne' hvol_pos.ne', Real.log_pow] at hlog
  rw [h0Hat_def, arithEulerChar_def Λ μ]; linarith

end LatticeCounting

/-! ## Section 3: Gromov $L^2$-to-$L^\infty$ Distortion Transfer and Arithmetic Hilbert–Samuel -/

section GromovAndHilbertSamuel

/-- Closed Euclidean unit ball $\overline{B}_r(0, 1)$ in $\mathbb{R}^r$, defined directly via
`TauCeti`'s canonical `ConvexBody.closedUnitBall`. -/
noncomputable abbrev euclideanUnitBall (r : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin r)) :=
  ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin r))

/-- Membership in `euclideanUnitBall r` is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_euclideanUnitBall {r : ℕ} {x : EuclideanSpace ℝ (Fin r)} :
    x ∈ euclideanUnitBall r ↔ ‖x‖ ≤ 1 := by
  change x ∈ (ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin r)) : Set _) ↔ ‖x‖ ≤ 1
  rw [ConvexBody.coe_closedUnitBall, Metric.mem_closedBall, dist_zero_right]

/-- The closed Euclidean unit ball is symmetric about the origin. -/
theorem neg_mem_euclideanUnitBall {r : ℕ} {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ euclideanUnitBall r) : -x ∈ euclideanUnitBall r := by
  rw [mem_euclideanUnitBall, norm_neg]; exact mem_euclideanUnitBall.mp hx

/-- The origin lies in the interior of `euclideanUnitBall r`. -/
theorem zero_mem_interior_euclideanUnitBall (r : ℕ) :
    (0 : EuclideanSpace ℝ (Fin r)) ∈
      interior (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r))) :=
  ConvexBody.zero_mem_interior_of_coe_eq_closedBall (ConvexBody.coe_closedUnitBall)

private theorem volume_real_euclideanUnitBall_zero :
    volume.real (euclideanUnitBall 0 : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  have hmeas : NullMeasurableSet (euclideanUnitBall 0 : Set (EuclideanSpace ℝ (Fin 0))) volume := by
    rw [ConvexBody.coe_closedUnitBall]; exact Metric.isClosed_closedBall.nullMeasurableSet
  have hpre := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
    (s := (euclideanUnitBall 0 : Set (EuclideanSpace ℝ (Fin 0)))) hmeas
  have hset : WithLp.toLp 2 ⁻¹' (euclideanUnitBall 0 : Set (EuclideanSpace ℝ (Fin 0))) =
      Set.univ := Set.eq_univ_of_forall fun x ↦ by
    change WithLp.toLp 2 x ∈ euclideanUnitBall 0
    rw [mem_euclideanUnitBall, EuclideanSpace.norm_eq]; simp
  rw [hset] at hpre
  have h1 : volume (euclideanUnitBall 0 : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [← hpre, MeasureTheory.volume_pi,
      show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) by simp,
      Measure.pi_pi]
    simp
  rw [measureReal_def, h1]; simp

private theorem volume_real_euclideanUnitBall_ge_inscribed {r : ℕ} (hr : 0 < r) :
    (2 / Real.sqrt r) ^ r ≤
      volume.real (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r))) := by
  have hsq : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  let box : Set (Fin r → ℝ) :=
    Set.univ.pi fun _ : Fin r ↦ Set.Icc (-(Real.sqrt r)⁻¹) (Real.sqrt r)⁻¹
  let Q : Set (EuclideanSpace ℝ (Fin r)) := WithLp.ofLp ⁻¹' box
  have hsub : Q ⊆ (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r))) := fun x hx ↦ by
    change x ∈ euclideanUnitBall r
    rw [mem_euclideanUnitBall, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin r, ‖x i‖ ^ 2 ≤ 1 := calc
      ∑ i : Fin r, ‖x i‖ ^ 2 ≤ ∑ _ : Fin r, ((Real.sqrt r)⁻¹) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have habs : |x i| ≤ (Real.sqrt r)⁻¹ := abs_le.mpr (hx i (Set.mem_univ i))
          simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (r : ℝ) * ((Real.sqrt r)⁻¹) ^ 2 := by simp [Finset.sum_const]
      _ = 1 := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg r)]; field_simp [hsq.ne']
    exact Real.sqrt_le_one.mpr hsum
  have hQ_meas : MeasurableSet Q := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable
  have hQvol : volume Q = ENNReal.ofReal ((2 / Real.sqrt r) ^ r) := by
    have hpre := (PiLp.volume_preserving_toLp (Fin r)).measure_preimage (s := Q)
      hQ_meas.nullMeasurableSet
    rw [show WithLp.toLp 2 ⁻¹' Q = box from rfl] at hpre
    rw [← hpre, MeasureTheory.volume_pi, Measure.pi_pi]
    have hlen : (Real.sqrt r)⁻¹ - -(Real.sqrt r)⁻¹ = 2 / Real.sqrt r := by ring
    simp only [Real.volume_Icc, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt r)]
  have hBne : volume (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r))) ≠ ⊤ := by
    rw [ConvexBody.coe_closedUnitBall]; exact (isCompact_closedBall _ _).measure_lt_top.ne
  have hreal := ENNReal.toReal_mono hBne (measure_mono hsub)
  rwa [hQvol, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hreal

private theorem volume_real_euclideanUnitBall_pos (r : ℕ) :
    0 < volume.real (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [volume_real_euclideanUnitBall_zero]; exact zero_lt_one
  · exact lt_of_lt_of_le (by positivity) (volume_real_euclideanUnitBall_ge_inscribed hr)

/-- Circumscribed-cube upper bound $\mathrm{vol}(\overline{B}_r(0, 1)) \le 2^r$. -/
theorem volume_real_euclideanUnitBall_le_two_pow (r : ℕ) :
    volume.real (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r))) ≤
      (2 : ℝ) ^ r := by
  let box : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ Set.Icc (-1 : ℝ) 1
  let Q : Set (EuclideanSpace ℝ (Fin r)) := WithLp.ofLp ⁻¹' box
  have hsub : (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r))) ⊆ Q :=
    fun x hx i _ ↦ abs_le.mp <| by
      have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mem_euclideanUnitBall.mp hx)
  have hQ_meas : MeasurableSet Q := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable
  have hQvol : volume Q = ENNReal.ofReal ((2 : ℝ) ^ r) := by
    have hpre := (PiLp.volume_preserving_toLp (Fin r)).measure_preimage
      (s := Q) hQ_meas.nullMeasurableSet
    rw [show WithLp.toLp 2 ⁻¹' Q = box from rfl] at hpre
    rw [← hpre, MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  have hreal := ENNReal.toReal_mono (hQvol ▸ ENNReal.ofReal_ne_top) (measure_mono hsub)
  rwa [hQvol, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hreal

/-- Upper bound $\log \mathrm{vol}(\overline{B}_r(0, 1)) \le r \log 2$. -/
theorem log_volume_real_euclideanUnitBall_le (r : ℕ) :
    Real.log (volume.real (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r)))) ≤
      (r : ℝ) * Real.log 2 := by
  simpa [Real.log_pow] using Real.log_le_log (volume_real_euclideanUnitBall_pos r)
    (volume_real_euclideanUnitBall_le_two_pow r)

/-- Lower bound $r \log 2 - \frac{r}{2} \log r \le \log \mathrm{vol}(\overline{B}_r(0, 1))$. -/
theorem le_log_volume_real_euclideanUnitBall (r : ℕ) :
    (r : ℝ) * Real.log 2 - ((r : ℝ) / 2) * Real.log r ≤
      Real.log (volume.real (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r)))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [volume_real_euclideanUnitBall_zero]; simp
  · have hle := Real.log_le_log (by positivity : (0 : ℝ) < (2 / Real.sqrt r) ^ r)
      (volume_real_euclideanUnitBall_ge_inscribed hr)
    rw [Real.log_pow, Real.log_div (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast hr)).ne',
      Real.log_sqrt (Nat.cast_nonneg r)] at hle
    linarith

private theorem log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

/-- Two-sided log-volume bound $|\log \mathrm{vol}(\overline{B}_r)| \le
r(\log 2 + \frac{1}{2}\log r)$. -/
theorem abs_log_volume_real_euclideanUnitBall_le (r : ℕ) :
    |Real.log (volume.real (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r))))| ≤
      (r : ℝ) * (Real.log 2 + (1 / 2 : ℝ) * Real.log r) := by
  have h1 := le_log_volume_real_euclideanUnitBall r
  have h2 := log_volume_real_euclideanUnitBall_le r
  have h3 : 0 ≤ (r : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg r) (Real.log_nonneg (by norm_num))
  rw [abs_le]; constructor <;> linarith

private theorem zero_mem_interior_smul_euclideanUnitBall {r : ℕ} {c : ℝ} (hc : 0 < c) :
    (0 : EuclideanSpace ℝ (Fin r)) ∈
      interior ((c • euclideanUnitBall r : ConvexBody _) : Set _) := by
  rw [ConvexBody.coe_smul]
  refine mem_interior.mpr ⟨Metric.ball 0 c, fun x hx ↦ ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc.ne' x⟩,
    Metric.isOpen_ball, Metric.mem_ball_self hc⟩
  change c⁻¹ • x ∈ euclideanUnitBall r
  rw [mem_euclideanUnitBall, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  exact (inv_mul_le_iff₀ hc).mpr
    (by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hx).le)

private theorem neg_mem_smul_euclideanUnitBall {r : ℕ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ ((c • euclideanUnitBall r : ConvexBody _) : Set _)) :
    -x ∈ ((c • euclideanUnitBall r : ConvexBody _) : Set _) := by
  rw [ConvexBody.coe_smul] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨-y, neg_mem_euclideanUnitBall hy, by dsimp only; rw [smul_neg]⟩

/-- **Gromov $L^2$-to-$L^\infty$ distortion sandwich**: explicit lower and upper bounds for
`h0Hat Λ K` around `arithEulerChar Λ volume` under $C^{-1} \overline{B}_r \subseteq K \subseteq
M \overline{B}_r$. -/
theorem h0Hat_gromov_distortion_bounds {r : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : ConvexBody (EuclideanSpace ℝ (Fin r))) {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hlower : C⁻¹ • euclideanUnitBall r ≤ K)
    (hupper : K ≤ M • euclideanUnitBall r) :
    arithEulerChar Λ volume - (r : ℝ) * (Real.log C + (1 / 2 : ℝ) * Real.log r) ≤ h0Hat Λ K ∧
    h0Hat Λ K ≤ arithEulerChar Λ volume +
      (r : ℝ) * (Real.log (max M 1) + Real.log 2 +
        Real.log (1 + (r : ℝ) ^ 2 * maxSuccessiveMin Λ (euclideanUnitBall r))) := by
  have hCinv : 0 < C⁻¹ := inv_pos.mpr hC
  have hBpos : 0 < volume.real (euclideanUnitBall r :
      Set (EuclideanSpace ℝ (Fin r))) := volume_real_euclideanUnitBall_pos r
  have hK_low := h0Hat_mono Λ (zero_mem_interior_smul_euclideanUnitBall hCinv) hlower
  have hK_high := h0Hat_mono Λ
    (interior_mono hlower (zero_mem_interior_smul_euclideanUnitBall hCinv)) hupper
  constructor
  · have hlb := arithEulerChar_add_log_measureReal_sub_le_h0Hat Λ volume
      (zero_mem_interior_smul_euclideanUnitBall hCinv) (fun _ ↦ neg_mem_smul_euclideanUnitBall)
    rw [finrank_euclideanSpace_fin, volume_real_smul_convexBody _ hCinv,
      Real.log_mul (pow_pos hCinv r).ne' hBpos.ne', Real.log_pow, Real.log_inv] at hlb
    linarith [le_log_volume_real_euclideanUnitBall r]
  · have hub := h0Hat_le_arithEulerChar_add_log_measureReal Λ volume
      (zero_mem_interior_smul_euclideanUnitBall hM) (fun _ ↦ neg_mem_smul_euclideanUnitBall)
    rw [finrank_euclideanSpace_fin, volume_real_smul_convexBody _ hM,
      Real.log_mul (pow_pos hM r).ne' hBpos.ne', Real.log_pow, maxSuccessiveMin_smul Λ _ hM] at hub
    have hlam_nn := maxSuccessiveMin_nonneg Λ (euclideanUnitBall r)
    have hM_comb :
        Real.log M +
          Real.log (1 + (r : ℝ) ^ 2 * (maxSuccessiveMin Λ (euclideanUnitBall r) / M)) ≤
        Real.log (max M 1) +
          Real.log (1 + (r : ℝ) ^ 2 * maxSuccessiveMin Λ (euclideanUnitBall r)) := by
      have ha1 : 0 < 1 + (r : ℝ) ^ 2 *
          (maxSuccessiveMin Λ (euclideanUnitBall r) / M) := by positivity
      have ha2 : 0 < 1 + (r : ℝ) ^ 2 *
          maxSuccessiveMin Λ (euclideanUnitBall r) := by positivity
      have hmaxM : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
      rw [← Real.log_mul hM.ne' ha1.ne', ← Real.log_mul hmaxM.ne' ha2.ne']
      refine Real.log_le_log (mul_pos hM ha1) ?_
      rw [show M * (1 + (r : ℝ) ^ 2 * (maxSuccessiveMin Λ (euclideanUnitBall r) / M)) =
        M + (r : ℝ) ^ 2 * maxSuccessiveMin Λ (euclideanUnitBall r) by
        field_simp [hM.ne']]
      nlinarith [le_max_left M 1, le_max_right M 1, mul_nonneg (sq_nonneg (r : ℝ)) hlam_nn]
    linarith [log_volume_real_euclideanUnitBall_le r,
      mul_le_mul_of_nonneg_left hM_comb (Nat.cast_nonneg r)]

/-- Explicit absolute-value bound on $|h0Hat Λ K - arithEulerChar Λ volume|$ under Gromov
distortion $C^{-1} \overline{B}_r \subseteq K \subseteq M \overline{B}_r$. -/
theorem abs_h0Hat_sub_arithEulerChar_le_of_gromov {r : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : ConvexBody (EuclideanSpace ℝ (Fin r))) {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hlower : C⁻¹ • euclideanUnitBall r ≤ K)
    (hupper : K ≤ M • euclideanUnitBall r) :
    |h0Hat Λ K - arithEulerChar Λ volume| ≤
      (r : ℝ) * (Real.log (max C 1) + Real.log (max M 1) + Real.log 2 +
        (1 / 2 : ℝ) * Real.log r +
        Real.log (1 + (r : ℝ) ^ 2 * maxSuccessiveMin Λ (euclideanUnitBall r))) := by
  obtain ⟨hlb, hub⟩ := h0Hat_gromov_distortion_bounds Λ K hC hM hlower hupper
  set B := Real.log (max C 1) + Real.log (max M 1) + Real.log 2 + (1 / 2 : ℝ) * Real.log r +
    Real.log (1 + (r : ℝ) ^ 2 * maxSuccessiveMin Λ (euclideanUnitBall r))
  have hlogC : Real.log C ≤ Real.log (max C 1) := Real.log_le_log hC (le_max_left C 1)
  have h1 : 0 ≤ Real.log (max C 1) := Real.log_nonneg (le_max_right C 1)
  have h2 : 0 ≤ Real.log (max M 1) := Real.log_nonneg (le_max_right M 1)
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log (r : ℝ) := log_natCast_nonneg r
  have h5 : 0 ≤ Real.log (1 + (r : ℝ) ^ 2 * maxSuccessiveMin Λ (euclideanUnitBall r)) :=
    Real.log_nonneg (by
      have := maxSuccessiveMin_nonneg Λ (euclideanUnitBall r)
      nlinarith [sq_nonneg (r : ℝ)])
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left
      (show Real.log C + (1 / 2 : ℝ) * Real.log r ≤ B by dsimp [B]; linarith) (Nat.cast_nonneg r)]
  · linarith [mul_le_mul_of_nonneg_left (show Real.log (max M 1) + Real.log 2 +
      Real.log (1 + (r : ℝ) ^ 2 * maxSuccessiveMin Λ (euclideanUnitBall r)) ≤ B by
      dsimp [B]; linarith) (Nat.cast_nonneg r)]

/-- Normalized arithmetic volume sequence $m \mapsto \frac{(d + 1)!}{m^{d + 1}} h_0(m)$. -/
noncomputable def arithVolumeSeq (d : ℕ) (h0 : ℕ → ℝ) (m : ℕ) : ℝ :=
  ((d + 1).factorial : ℝ) * h0 m / ((m : ℝ) ^ (d + 1))

/-- Definitional unfolding of `arithVolumeSeq`. -/
theorem arithVolumeSeq_def (d : ℕ) (h0 : ℕ → ℝ) (m : ℕ) :
    arithVolumeSeq d h0 m = ((d + 1).factorial : ℝ) * h0 m / ((m : ℝ) ^ (d + 1)) := by rfl

/-- Arithmetic volume $\widehat{\mathrm{vol}}(d, h_0) = \limsup_{m \to \infty}
\frac{(d + 1)!}{m^{d + 1}} h_0(m)$. -/
noncomputable def arithVolume (d : ℕ) (h0 : ℕ → ℝ) : ℝ :=
  Filter.limsup (arithVolumeSeq d h0) Filter.atTop

/-- Definitional unfolding of `arithVolume`. -/
theorem arithVolume_def (d : ℕ) (h0 : ℕ → ℝ) :
    arithVolume d h0 = Filter.limsup (arithVolumeSeq d h0) Filter.atTop := by rfl

/-- If `arithVolumeSeq d h0` converges to $V$, then `arithVolume d h0 = V`. -/
theorem arithVolume_eq_of_tendsto {d : ℕ} {h0 : ℕ → ℝ} {V : ℝ}
    (h : Tendsto (arithVolumeSeq d h0) atTop (𝓝 V)) : arithVolume d h0 = V := h.limsup_eq

private theorem tendsto_log_nat_div_self :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_max_one_div_of_tendsto {f : ℕ → ℝ}
    (hf_pos : ∀ᶠ m in atTop, 0 < f m)
    (hf : Tendsto (fun m : ℕ ↦ Real.log (f m) / (m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ Real.log (max (f m) 1) / (m : ℝ)) atTop (𝓝 0) := by
  have hmax : Tendsto (fun m : ℕ ↦ max (Real.log (f m) / (m : ℝ)) 0) atTop (𝓝 0) := by
    simpa using hf.max (tendsto_const_nhds (x := (0 : ℝ)))
  refine hmax.congr' ?_
  filter_upwards [hf_pos, eventually_gt_atTop 0] with m hmpos hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rcases le_total (f m) 1 with hle | hle
  · rw [max_eq_right hle, Real.log_one, zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hmpos.le hle) hm_pos.le)]
  · rw [max_eq_left hle, max_eq_left (div_nonneg (Real.log_nonneg hle) hm_pos.le)]

private theorem tendsto_log_rank_div_of_growth {d : ℕ} {r : ℕ → ℕ}
    (hr : ∃ C_r > 0, ∀ᶠ m in atTop, (r m : ℝ) ≤ C_r * (m : ℝ) ^ d) :
    Tendsto (fun m : ℕ ↦ Real.log (r m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C_r, _, hCr⟩ := hr
  have hub : Tendsto (fun m : ℕ ↦ (Real.log (max C_r 1) + (d : ℝ) * Real.log (m : ℝ)) / (m : ℝ))
      atTop (𝓝 0) := by
    simpa [add_div, mul_div_assoc] using
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log (max C_r 1))).add
        (tendsto_log_nat_div_self.const_mul (d : ℝ))
  refine squeeze_zero'
    (Eventually.of_forall fun m ↦ div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg m)) ?_ hub
  filter_upwards [hCr, eventually_ge_atTop 1] with m hm hm1
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  rcases Nat.eq_zero_or_pos (r m) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have := log_natCast_nonneg m; have := Real.log_nonneg (le_max_right C_r 1); positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlog := Real.log_le_log (by exact_mod_cast hpos)
      (hm.trans (mul_le_mul_of_nonneg_right (le_max_left C_r 1) (by positivity)))
    rwa [Real.log_mul (lt_max_of_lt_right zero_lt_one).ne' (pow_pos hm_pos d).ne',
      Real.log_pow] at hlog

/-- **Gillet–Soulé–Zhang Arithmetic Hilbert–Samuel Limit Theorem**: under rank growth
$r(m) = O(m^d)$, subexponential Gromov distortion, and subexponential maximal successive minima,
$\frac{(d + 1)!}{m^{d + 1}} \widehat{\chi}(\Lambda_m) \to V$ implies
$\frac{(d + 1)!}{m^{d + 1}} \widehat{h}^0(\Lambda_m, K_m) \to V$. -/
theorem tendsto_h0Hat_of_tendsto_arithEulerChar {d : ℕ} {r : ℕ → ℕ}
    (Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))))
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    (K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))) {C_g : ℕ → ℝ} {M_g V : ℝ}
    (hr_growth : ∃ C_r > 0, ∀ᶠ m in atTop, (r m : ℝ) ≤ C_r * (m : ℝ) ^ d)
    (hC_pos : ∀ᶠ m in atTop, 0 < C_g m) (hM_pos : 0 < M_g)
    (hgromov : ∀ᶠ m in atTop, (C_g m)⁻¹ • euclideanUnitBall (r m) ≤ K m ∧
      K m ≤ M_g • euclideanUnitBall (r m))
    (hC_subexp : Tendsto (fun m : ℕ ↦ Real.log (C_g m) / (m : ℝ)) atTop (𝓝 0))
    (hlam_subexp : Tendsto (fun m : ℕ ↦ Real.log (1 + (r m : ℝ) ^ 2 *
        maxSuccessiveMin (Λ m) (euclideanUnitBall (r m))) / (m : ℝ)) atTop (𝓝 0))
    (hchi : Tendsto (arithVolumeSeq d (fun m ↦ arithEulerChar (Λ m) volume)) atTop (𝓝 V)) :
    Tendsto (arithVolumeSeq d (fun m ↦ h0Hat (Λ m) (K m))) atTop (𝓝 V) := by
  obtain ⟨C_r, hCr_pos, hCr⟩ := hr_growth
  let B : ℕ → ℝ := fun m ↦ Real.log (max (C_g m) 1) + Real.log (max M_g 1) + Real.log 2 +
    (1 / 2 : ℝ) * Real.log (r m : ℝ) + Real.log (1 + (r m : ℝ) ^ 2 *
      maxSuccessiveMin (Λ m) (euclideanUnitBall (r m)))
  have herr : Tendsto (fun m ↦ ((d + 1).factorial : ℝ) * C_r * (B m / (m : ℝ))) atTop (𝓝 0) := by
    have hsum := (((tendsto_log_max_one_div_of_tendsto hC_pos hC_subexp |>.add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log (max M_g 1)))).add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))).add
      ((tendsto_log_rank_div_of_growth ⟨C_r, hCr_pos, hCr⟩).const_mul (1 / 2 : ℝ))).add hlam_subexp
    simpa [B, add_div, mul_div_assoc] using hsum.const_mul (((d + 1).factorial : ℝ) * C_r)
  have hdiff : Tendsto (fun m ↦ arithVolumeSeq d (fun m ↦ h0Hat (Λ m) (K m)) m -
      arithVolumeSeq d (fun m ↦ arithEulerChar (Λ m) volume) m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hCr, hC_pos, hgromov, eventually_ge_atTop 1] with m hmCr hmC hgm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hfac_nn : (0 : ℝ) ≤ ((d + 1).factorial : ℝ) := Nat.cast_nonneg _
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos hm_pos _
    rw [Real.norm_eq_abs, arithVolumeSeq_def, arithVolumeSeq_def, ← sub_div, ← mul_sub,
      abs_div, abs_mul, abs_of_nonneg hfac_nn, abs_of_pos hpow_pos]
    have habs : |h0Hat (Λ m) (K m) - arithEulerChar (Λ m) volume| ≤ (r m : ℝ) * B m :=
      abs_h0Hat_sub_arithEulerChar_le_of_gromov (Λ m) (K m) hmC hM_pos hgm.1 hgm.2
    have hB_nn : 0 ≤ B m := by
      have : 0 ≤ Real.log (max (C_g m) 1) := Real.log_nonneg (le_max_right _ _)
      have : 0 ≤ Real.log (max M_g 1) := Real.log_nonneg (le_max_right _ _)
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : 0 ≤ Real.log (r m : ℝ) := log_natCast_nonneg (r m)
      have : 0 ≤ Real.log (1 + (r m : ℝ) ^ 2 *
          maxSuccessiveMin (Λ m) (euclideanUnitBall (r m))) :=
        Real.log_nonneg (by
          have := maxSuccessiveMin_nonneg (Λ m) (euclideanUnitBall (r m))
          nlinarith [sq_nonneg (r m : ℝ)])
      dsimp [B]; linarith
    calc ((d + 1).factorial : ℝ) * |h0Hat (Λ m) (K m) - arithEulerChar (Λ m) volume| /
            (m : ℝ) ^ (d + 1)
        ≤ ((d + 1).factorial : ℝ) * ((C_r * (m : ℝ) ^ d) * B m) / (m : ℝ) ^ (d + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (habs.trans (mul_le_mul_of_nonneg_right hmCr hB_nn)) hfac_nn) hpow_pos.le
      _ = ((d + 1).factorial : ℝ) * C_r * (B m / (m : ℝ)) := by
          rw [pow_succ]; field_simp [hm_pos.ne']
  simpa using hdiff.add hchi

/-- Arithmetic volume identity corresponding to `tendsto_h0Hat_of_tendsto_arithEulerChar`. -/
theorem arithVolume_h0Hat_of_tendsto_arithEulerChar {d : ℕ} {r : ℕ → ℕ}
    (Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))))
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    (K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))) {C_g : ℕ → ℝ} {M_g V : ℝ}
    (hr_growth : ∃ C_r > 0, ∀ᶠ m in atTop, (r m : ℝ) ≤ C_r * (m : ℝ) ^ d)
    (hC_pos : ∀ᶠ m in atTop, 0 < C_g m) (hM_pos : 0 < M_g)
    (hgromov : ∀ᶠ m in atTop, (C_g m)⁻¹ • euclideanUnitBall (r m) ≤ K m ∧
      K m ≤ M_g • euclideanUnitBall (r m))
    (hC_subexp : Tendsto (fun m : ℕ ↦ Real.log (C_g m) / (m : ℝ)) atTop (𝓝 0))
    (hlam_subexp : Tendsto (fun m : ℕ ↦ Real.log (1 + (r m : ℝ) ^ 2 *
        maxSuccessiveMin (Λ m) (euclideanUnitBall (r m))) / (m : ℝ)) atTop (𝓝 0))
    (hchi : Tendsto (arithVolumeSeq d (fun m ↦ arithEulerChar (Λ m) volume)) atTop (𝓝 V)) :
    arithVolume d (fun m ↦ h0Hat (Λ m) (K m)) = V :=
  arithVolume_eq_of_tendsto (tendsto_h0Hat_of_tendsto_arithEulerChar Λ K hr_growth hC_pos hM_pos
    hgromov hC_subexp hlam_subexp hchi)

/-- Metric-twist shift on `arithEulerChar`: scaling $\Lambda_m$ by $e^{-m c}$ shifts the
Hilbert–Samuel limit by $(d + 1) c \cdot \deg$. -/
theorem tendsto_arithEulerChar_metricTwist {d : ℕ} {r : ℕ → ℕ}
    (Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))))
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)] {degK V : ℝ} (c : ℝ)
    (hr : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 degK))
    (hchi : Tendsto (arithVolumeSeq d (fun m ↦ arithEulerChar (Λ m) volume)) atTop (𝓝 V)) :
    Tendsto (arithVolumeSeq d (fun m ↦
        arithEulerChar (Real.exp (-((m : ℝ) * c)) • Λ m) volume))
      atTop (𝓝 (V + ((d + 1 : ℕ) : ℝ) * c * degK)) := by
  refine (hchi.add (hr.const_mul (((d + 1 : ℕ) : ℝ) * c))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  rw [arithVolumeSeq_def, arithVolumeSeq_def,
    arithEulerChar_smul_exp_neg ((m : ℝ) * c) (Λ m) volume,
    finrank_euclideanSpace_fin, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hm_pos.ne']

/-- Nonnegative metric-twist shift on `h0Hat`: scaling $K_m$ by $e^{m c}$ ($c \ge 0$) shifts the
Hilbert–Samuel limit by $(d + 1) c \cdot \deg$. -/
theorem tendsto_h0Hat_metricTwist {d : ℕ} {r : ℕ → ℕ}
    (Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))))
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    (K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))) {C_g : ℕ → ℝ} {M_g degK V c : ℝ}
    (hc : 0 ≤ c)
    (hr : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 degK))
    (hC_pos : ∀ᶠ m in atTop, 0 < C_g m) (hM_pos : 0 < M_g)
    (hgromov : ∀ᶠ m in atTop, (C_g m)⁻¹ • euclideanUnitBall (r m) ≤ K m ∧
      K m ≤ M_g • euclideanUnitBall (r m))
    (hC_subexp : Tendsto (fun m : ℕ ↦ Real.log (C_g m) / (m : ℝ)) atTop (𝓝 0))
    (hlam_subexp : Tendsto (fun m : ℕ ↦ Real.log (1 + (r m : ℝ) ^ 2 *
        maxSuccessiveMin (Λ m) (euclideanUnitBall (r m))) / (m : ℝ)) atTop (𝓝 0))
    (hchi : Tendsto (arithVolumeSeq d (fun m ↦ arithEulerChar (Λ m) volume)) atTop (𝓝 V)) :
    Tendsto (arithVolumeSeq d (fun m ↦ h0Hat (Λ m) (Real.exp ((m : ℝ) * c) • K m)))
      atTop (𝓝 (V + ((d + 1 : ℕ) : ℝ) * c * degK)) := by
  let Λc : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))) :=
    fun m ↦ Real.exp (-((m : ℝ) * c)) • Λ m
  have : ∀ m, NeZero (Real.exp (-((m : ℝ) * c))) := fun m ↦ ⟨(Real.exp_pos _).ne'⟩
  have hr_growth : ∃ C_r > 0, ∀ᶠ m in atTop, (r m : ℝ) ≤ C_r * (m : ℝ) ^ d := by
    have hbd := (hr.eventually
      (gt_mem_nhds (lt_of_le_of_lt (le_abs_self degK) (lt_add_one _)))).mono fun _ h ↦ h.le
    refine ⟨(|degK| + 1) / (d.factorial : ℝ), by positivity, ?_⟩
    filter_upwards [hbd, eventually_ge_atTop 1] with m hm hm1
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hm' := (div_le_iff₀ (pow_pos (show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm1) d)).mp hm
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos]; linarith
  have hlam_c : Tendsto (fun m : ℕ ↦
      Real.log (1 + (r m : ℝ) ^ 2 *
        maxSuccessiveMin (Λc m) (euclideanUnitBall (r m))) / (m : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlam_subexp
    · filter_upwards [eventually_ge_atTop 1] with m _
      refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg m)
      have := maxSuccessiveMin_nonneg (Λc m) (euclideanUnitBall (r m))
      nlinarith [sq_nonneg (r m : ℝ)]
    · filter_upwards [eventually_ge_atTop 1] with m _
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
      rw [maxSuccessiveMin_smul_lattice (Real.exp_pos _)]
      have hexp : Real.exp (-((m : ℝ) * c)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have hlam_nn := maxSuccessiveMin_nonneg (Λ m) (euclideanUnitBall (r m))
      have hmul := mul_le_mul_of_nonneg_right hexp hlam_nn
      refine Real.log_le_log (by have := Real.exp_pos (-((m : ℝ) * c)); positivity) ?_
      nlinarith [sq_nonneg (r m : ℝ)]
  refine (tendsto_h0Hat_of_tendsto_arithEulerChar Λc K hr_growth hC_pos hM_pos hgromov
    hC_subexp hlam_c (tendsto_arithEulerChar_metricTwist Λ c hr hchi)).congr fun m ↦ ?_
  rw [arithVolumeSeq_def, arithVolumeSeq_def, h0Hat_smul (Real.exp_pos _),
    Real.exp_neg, inv_inv]

/-- Arithmetic volume shift under a nonnegative metric twist. -/
theorem arithVolume_metricTwist {d : ℕ} {r : ℕ → ℕ}
    (Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))))
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    (K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))) {C_g : ℕ → ℝ} {M_g degK V c : ℝ}
    (hc : 0 ≤ c)
    (hr : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 degK))
    (hC_pos : ∀ᶠ m in atTop, 0 < C_g m) (hM_pos : 0 < M_g)
    (hgromov : ∀ᶠ m in atTop, (C_g m)⁻¹ • euclideanUnitBall (r m) ≤ K m ∧
      K m ≤ M_g • euclideanUnitBall (r m))
    (hC_subexp : Tendsto (fun m : ℕ ↦ Real.log (C_g m) / (m : ℝ)) atTop (𝓝 0))
    (hlam_subexp : Tendsto (fun m : ℕ ↦ Real.log (1 + (r m : ℝ) ^ 2 *
        maxSuccessiveMin (Λ m) (euclideanUnitBall (r m))) / (m : ℝ)) atTop (𝓝 0))
    (hchi : Tendsto (arithVolumeSeq d (fun m ↦ arithEulerChar (Λ m) volume)) atTop (𝓝 V)) :
    arithVolume d (fun m ↦ h0Hat (Λ m) (Real.exp ((m : ℝ) * c) • K m)) =
      V + ((d + 1 : ℕ) : ℝ) * c * degK :=
  arithVolume_eq_of_tendsto
    (tendsto_h0Hat_metricTwist Λ K hc hr hC_pos hM_pos hgromov hC_subexp hlam_subexp hchi)

/-- Positive homogeneity of `arithVolumeSeq` under $m \mapsto k m$ ($k \ge 1$). -/
theorem tendsto_arithVolumeSeq_comp_mul {d k : ℕ} (hk : 0 < k) {h0 : ℕ → ℝ} {V : ℝ}
    (h : Tendsto (arithVolumeSeq d h0) atTop (𝓝 V)) :
    Tendsto (arithVolumeSeq d (fun m ↦ h0 (k * m))) atTop (𝓝 ((k : ℝ) ^ (d + 1) * V)) := by
  have hmul : Tendsto (fun m : ℕ ↦ k * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by nlinarith⟩
  refine ((h.comp hmul).const_mul ((k : ℝ) ^ (d + 1))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [Function.comp_def, arithVolumeSeq_def, Nat.cast_mul, mul_pow]
  field_simp [hm_pos.ne', hk_pos.ne']

/-- Positive homogeneity of `arithVolume` under $m \mapsto k m$ ($k \ge 1$). -/
theorem arithVolume_comp_mul {d k : ℕ} (hk : 0 < k) {h0 : ℕ → ℝ} {V : ℝ}
    (h : Tendsto (arithVolumeSeq d h0) atTop (𝓝 V)) :
    arithVolume d (fun m ↦ h0 (k * m)) = (k : ℝ) ^ (d + 1) * V :=
  arithVolume_eq_of_tendsto (tendsto_arithVolumeSeq_comp_mul hk h)

end GromovAndHilbertSamuel

end PaperLib.AlgebraicGeometry.Arakelov
