module

public import PaperLib.Geometry.CohnElkies.PackingDensity
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# The Cohn–Elkies Linear Programming Bound and Periodic Optimality Reduction

This module proves the general Cohn–Elkies linear programming upper bound for Euclidean sphere
packings in arbitrary dimension (for general non-periodic packings as well as periodic packings)
together with the Cohn–Elkies complementary-slackness reduction from optimal periodic unit-sphere
packings to rootless even unimodular Euclidean lattices:

1. **Real-valued Schwartz lifting and Cohn–Elkies test functions**:
   `EuclideanGeometry.schwartzToComplex`, `EuclideanGeometry.schwartzRe`,
   `EuclideanGeometry.IsCohnElkiesFunction`, and the Poisson double-sum identity
   `EuclideanGeometry.poisson_double_sum_periodic` over any full `ℤ`-lattice `Λ`.
2. **Periodic and general Cohn–Elkies linear programming bounds**:
   `EuclideanGeometry.card_le_covolume_of_schwartz`,
   `EuclideanGeometry.upperPackingDensity_periodicPointSet_le_of_schwartz`,
   `EuclideanGeometry.upperPackingDensity_le_volume_ball_of_schwartz`,
   `EuclideanGeometry.optimalSpherePackingDensity_le_volume_ball`,
   `EuclideanGeometry.optimalSpherePackingDensity_le_of_isCohnElkiesFunction`, and
   `EuclideanGeometry.euclideanSpherePackingConstant_le`.
3. **Complementary slackness and periodic optimality reduction**:
   `EuclideanGeometry.forall_mem_rootless_even_unimodular_of_periodic_optimal` and
   `EuclideanGeometry.exists_rootless_even_unimodular_of_periodic_optimal`, proving that if a
   Cohn–Elkies function for `r = 2` is strictly negative at every norm `‖x‖ ≥ 2` with
   `‖x‖ ^ 2 ∉ {2k : k ≥ 2}`, then for every `v₀ ∈ T` the shifted point set `(Λ + T) - v₀` of an
   optimal unit-radius periodic packing is a rootless even unimodular full `ℤ`-lattice.

## Main declarations

* `EuclideanGeometry.schwartzToComplex`, `EuclideanGeometry.schwartzRe`,
  `EuclideanGeometry.IsCohnElkiesFunction`.
* `EuclideanGeometry.poisson_double_sum_periodic`,
  `EuclideanGeometry.card_le_covolume_of_schwartz`,
  `EuclideanGeometry.upperPackingDensity_periodicPointSet_le_of_schwartz`.
* `EuclideanGeometry.upperPackingDensity_le_volume_ball_of_schwartz`,
  `EuclideanGeometry.optimalSpherePackingDensity_le_volume_ball`,
  `EuclideanGeometry.optimalSpherePackingDensity_le_of_isCohnElkiesFunction`,
  `EuclideanGeometry.euclideanSpherePackingConstant_le`.
* `EuclideanGeometry.forall_mem_rootless_even_unimodular_of_periodic_optimal`,
  `EuclideanGeometry.exists_rootless_even_unimodular_of_periodic_optimal`.
-/

public section

open Complex Filter Function MeasureTheory Metric Module Set Submodule
open scoped ComplexConjugate ENNReal FourierTransform Nat Pointwise Real
  RealInnerProductSpace SchwartzMap Topology

namespace EuclideanGeometry

section SchwartzLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical continuous `ℝ`-linear embedding of a real-valued Schwartz function `f : 𝓢(E, ℝ)`
into `𝓢(E, ℂ)`. -/
noncomputable def schwartzToComplex (f : 𝓢(E, ℝ)) : 𝓢(E, ℂ) :=
  f.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM

/-- Explicit definition of `schwartzToComplex`. -/
theorem schwartzToComplex_def (f : 𝓢(E, ℝ)) :
    schwartzToComplex f = f.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM := by
  rfl

/-- Pointwise evaluation of `schwartzToComplex`. -/
@[simp]
theorem schwartzToComplex_apply (f : 𝓢(E, ℝ)) (x : E) :
    schwartzToComplex f x = (f x : ℂ) := by
  rfl

/-- Function-coercion identity for `schwartzToComplex`. -/
@[simp]
theorem coe_schwartzToComplex (f : 𝓢(E, ℝ)) :
    ((schwartzToComplex f : 𝓢(E, ℂ)) : E → ℂ) = fun x : E ↦ (f x : ℂ) := by
  rfl

/-- Real-part projection `𝓢(E, ℂ) → 𝓢(E, ℝ)` for complex-valued Schwartz functions. -/
noncomputable def schwartzRe (F : 𝓢(E, ℂ)) : 𝓢(E, ℝ) :=
  F.postcompCLM (𝕜 := ℝ) Complex.reCLM

/-- Explicit definition of `schwartzRe`. -/
theorem schwartzRe_def (F : 𝓢(E, ℂ)) :
    schwartzRe F = F.postcompCLM (𝕜 := ℝ) Complex.reCLM := by
  rfl

/-- Pointwise evaluation of `schwartzRe`. -/
@[simp]
theorem schwartzRe_apply (F : 𝓢(E, ℂ)) (x : E) :
    schwartzRe F x = (F x).re := by
  rfl

/-- If `F : 𝓢(E, ℂ)` has vanishing imaginary part everywhere, lifting `schwartzRe F` back to
`𝓢(E, ℂ)` recovers `F`. -/
theorem schwartzToComplex_schwartzRe {F : 𝓢(E, ℂ)} (hF : ∀ x : E, (F x).im = 0) :
    schwartzToComplex (schwartzRe F) = F := by
  ext x
  exact Complex.ext rfl (by simpa using (hF x).symm)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An even real-valued Schwartz function `f : 𝓢(E, ℝ)` automatically has purely real Fourier
transform everywhere. -/
theorem fourier_im_eq_zero_of_even {f : 𝓢(E, ℝ)} (heven : ∀ x : E, f (-x) = f x) (y : E) :
    (𝓕 (fun x : E ↦ (f x : ℂ)) y).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [Real.fourier_eq', ← integral_conj, ← MeasureTheory.integral_neg_eq_self]
  congr 1 with x
  simp [smul_eq_mul, ← Complex.exp_conj, map_ofNat, heven x]

/-- Predicate expressing that `f : 𝓢(E, ℝ)` is a normalized Cohn–Elkies linear programming test
function at cutoff radius `r > 0`: `f 0 = 1`, `(𝓕 f 0).re = 1`, `f x ≤ 0` for `‖x‖ ≥ r`, and
`(𝓕 f y).re ≥ 0` everywhere. -/
def IsCohnElkiesFunction (r : ℝ) (f : 𝓢(E, ℝ)) : Prop :=
  0 < r ∧ f 0 = 1 ∧ (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1 ∧
    (∀ x : E, r ≤ ‖x‖ → f x ≤ 0) ∧
    (∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)

/-- Unfolding identity for `EuclideanGeometry.IsCohnElkiesFunction`. -/
theorem isCohnElkiesFunction_def (r : ℝ) (f : 𝓢(E, ℝ)) :
    IsCohnElkiesFunction r f ↔
      0 < r ∧ f 0 = 1 ∧ (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1 ∧
        (∀ x : E, r ≤ ‖x‖ → f x ≤ 0) ∧
        (∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re) := by
  rfl

/-- Constructor for `IsCohnElkiesFunction` when `𝓕 f 0 = 1` in `ℂ`. -/
theorem IsCohnElkiesFunction.of_fourier_zero_eq_one {r : ℝ} {f : 𝓢(E, ℝ)} (hr : 0 < r)
    (hf0 : f 0 = 1) (hhat0 : 𝓕 (fun x : E ↦ (f x : ℂ)) 0 = 1)
    (hf_nonpos : ∀ x : E, r ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re) :
    IsCohnElkiesFunction r f :=
  ⟨hr, hf0, by simp [hhat0], hf_nonpos, hhat_nonneg⟩

end SchwartzLift

/-! ### 1. Lattice Poisson double-sum identity and periodic Cohn–Elkies bound -/

section PeriodicBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma double_sum_phase_eq_normSq (T : Finset E) (w : E) :
    (∑ u ∈ T, ∑ v ∈ T, cexp (2 * π * I * ⟪u - v, w⟫)) =
      (Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, w⟫)) : ℂ) := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hconj_v : conj (cexp (2 * π * I * ⟪v, w⟫)) = cexp (-(2 * π * I * ⟪v, w⟫)) := by
    rw [← Complex.exp_conj]
    congr 1
    have hreal : (2 * π * I * (⟪v, w⟫ : ℂ)) = ((2 * π * ⟪v, w⟫ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hreal, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hconj_v, ← Complex.exp_add]
  congr 1
  rw [inner_sub_left]
  push_cast
  ring

/-- Summability of the dual quadratic-character series appearing in the periodic Cohn–Elkies
Poisson summation identity. -/
theorem summable_dual_fourier_normSq (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (T : Finset E) (f : 𝓢(E, ℝ)) :
    Summable fun m : ZLattice.dual Λ ↦
      (𝓕 (fun x : E ↦ (f x : ℂ)) m).re *
        Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) := by
  let F : 𝓢(E, ℂ) := schwartzToComplex f
  have hsum_double :
      Summable fun m : ZLattice.dual Λ ↦
        ∑ u ∈ T, ∑ v ∈ T, 𝓕 (F : E → ℂ) m * cexp (2 * π * I * ⟪u - v, (m : E)⟫) :=
    summable_sum fun u _ ↦ summable_sum fun v _ ↦ ZLattice.summable_poisson_right Λ F (u - v)
  refine (Complex.reCLM.summable hsum_double).congr fun m ↦ ?_
  have hmul : (∑ u ∈ T, ∑ v ∈ T, 𝓕 (F : E → ℂ) m * cexp (2 * π * I * ⟪u - v, (m : E)⟫)) =
      𝓕 (F : E → ℂ) m *
        (Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) : ℂ) := by
    simp_rw [← Finset.mul_sum]
    rw [double_sum_phase_eq_normSq]
  change (∑ u ∈ T, ∑ v ∈ T, 𝓕 (F : E → ℂ) m * cexp (2 * π * I * ⟪u - v, (m : E)⟫)).re = _
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    coe_schwartzToComplex]

/-- **Periodic Cohn–Elkies Poisson double-sum identity**: for any full lattice `Λ`, finite shift
set `T`, and `f : 𝓢(E, ℝ)`, summing `f (u - v + ℓ)` over `u, v ∈ T` and `ℓ ∈ Λ` equals
`(covolume Λ)⁻¹` times the dual sum of `(𝓕 f m).re * |∑_{u ∈ T} exp(2πi ⟪u, m⟫)|²`. -/
theorem poisson_double_sum_periodic (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (T : Finset E) (f : 𝓢(E, ℝ)) :
    (∑ u ∈ T, ∑ v ∈ T, ∑' ℓ : Λ, f (u - v + (ℓ : E))) =
      (ZLattice.covolume Λ volume)⁻¹ *
        ∑' m : ZLattice.dual Λ,
          (𝓕 (fun x : E ↦ (f x : ℂ)) m).re *
            Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) := by
  let F : 𝓢(E, ℂ) := schwartzToComplex f
  have hsum_double :
      Summable fun m : ZLattice.dual Λ ↦
        ∑ u ∈ T, ∑ v ∈ T, 𝓕 (F : E → ℂ) m * cexp (2 * π * I * ⟪u - v, (m : E)⟫) :=
    summable_sum fun u _ ↦ summable_sum fun v _ ↦ ZLattice.summable_poisson_right Λ F (u - v)
  have hsum_complex :
      Summable fun m : ZLattice.dual Λ ↦
        𝓕 (F : E → ℂ) m *
          (Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) : ℂ) := by
    refine hsum_double.congr fun m ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [double_sum_phase_eq_normSq]
  have hcomplex :
      (∑ u ∈ T, ∑ v ∈ T, ∑' ℓ : Λ, F (u - v + (ℓ : E))) =
        (ZLattice.covolume Λ volume : ℂ)⁻¹ *
          ∑' m : ZLattice.dual Λ,
            𝓕 (F : E → ℂ) m *
              (Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) : ℂ) := by
    simp_rw [SchwartzMap.tsum_eq_tsum_dual_fourier F Λ, ← Finset.mul_sum]
    congr 1
    have h1 : ∀ u ∈ T,
        (∑ v ∈ T, ∑' m : ZLattice.dual Λ,
          𝓕 (F : E → ℂ) m * cexp (2 * π * I * ⟪u - v, (m : E)⟫)) =
          ∑' m : ZLattice.dual Λ,
            ∑ v ∈ T, 𝓕 (F : E → ℂ) m * cexp (2 * π * I * ⟪u - v, (m : E)⟫) :=
      fun u _ ↦ (Summable.tsum_finsetSum
        (fun v _ ↦ ZLattice.summable_poisson_right Λ F (u - v))).symm
    rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum
      (fun u _ ↦ summable_sum fun v _ ↦ ZLattice.summable_poisson_right Λ F (u - v))]
    refine tsum_congr fun m ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [double_sum_phase_eq_normSq]
  have hre := congrArg Complex.re hcomplex
  have hlhs : (∑ u ∈ T, ∑ v ∈ T, ∑' ℓ : Λ, F (u - v + (ℓ : E))).re =
      ∑ u ∈ T, ∑ v ∈ T, ∑' ℓ : Λ, f (u - v + (ℓ : E)) := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hm := Complex.reCLM.map_tsum (ZLattice.summable_poisson_left Λ F (u - v))
    simpa [F] using hm
  have hrhs : ((ZLattice.covolume Λ volume : ℂ)⁻¹ *
      ∑' m : ZLattice.dual Λ,
        𝓕 (F : E → ℂ) m *
          (Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) : ℂ)).re =
      (ZLattice.covolume Λ volume)⁻¹ *
        ∑' m : ZLattice.dual Λ,
          (𝓕 (fun x : E ↦ (f x : ℂ)) m).re *
            Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) := by
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    congr 1
    have hm := Complex.reCLM.map_tsum hsum_complex
    refine hm.trans (tsum_congr fun m ↦ ?_)
    change (𝓕 (F : E → ℂ) m *
      (Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      coe_schwartzToComplex]
  exact hlhs.symm.trans (hre.trans hrhs)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma summable_real_poisson_left (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : 𝓢(E, ℝ)) (v : E) :
    Summable fun ℓ : Λ ↦ f (v + (ℓ : E)) :=
  ZLattice.summable_poisson_left Λ f v

/-- **Periodic Cohn–Elkies cardinality bound**: if `periodicPointSet Λ T` (`IsPeriodicCosetRep Λ T`)
is a radius-`(r / 2)` sphere packing and `f : 𝓢(E, ℝ)` satisfies the Cohn–Elkies sign and
normalization conditions for `r`, then `(T.card : ℝ) ≤ ZLattice.covolume Λ volume`. -/
theorem card_le_covolume_of_schwartz (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {T : Finset E} {r : ℝ} (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, r ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)
    (hrep : IsPeriodicCosetRep Λ T)
    (hpack : IsSpherePacking (r / 2) (periodicPointSet Λ T)) :
    (T.card : ℝ) ≤ ZLattice.covolume Λ volume := by
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hterm_nonpos : ∀ {u v : E}, u ∈ T → v ∈ T → ∀ ℓ : Λ,
      ¬ (u = v ∧ ℓ = 0) → f (u - v + (ℓ : E)) ≤ 0 := by
    intro u v hu hv ℓ hnot
    refine hf_nonpos _ ?_
    have hu_mem : u ∈ periodicPointSet Λ T :=
      (mem_periodicPointSet (Λ := Λ)).mpr ⟨u, hu, by simp⟩
    have hv_mem : v - (ℓ : E) ∈ periodicPointSet Λ T :=
      (mem_periodicPointSet (Λ := Λ)).mpr ⟨v, hv, by simp⟩
    have hne : u ≠ v - (ℓ : E) := by
      intro heq
      by_cases huv : u = v
      · apply hnot
        refine ⟨huv, Subtype.ext ?_⟩
        calc (ℓ : E) = v - (v - (ℓ : E)) := by abel
          _ = v - u := by rw [← heq]
          _ = 0 := by simp [huv]
      · have hdiff : u - v = -(ℓ : E) := by
          calc u - v = (v - (ℓ : E)) - v := by rw [heq]
            _ = -(ℓ : E) := by abel
        exact (isPeriodicCosetRep_def Λ T).mp hrep hu hv huv (hdiff ▸ Λ.neg_mem ℓ.2)
    have hdist := hpack.dist_le hu_mem hv_mem hne
    have hnorm_eq : dist u (v - (ℓ : E)) = ‖u - v + (ℓ : E)‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    linarith
  have hspatial_le : (∑ u ∈ T, ∑ v ∈ T, ∑' ℓ : Λ, f (u - v + (ℓ : E))) ≤ (T.card : ℝ) := by
    classical
    calc (∑ u ∈ T, ∑ v ∈ T, ∑' ℓ : Λ, f (u - v + (ℓ : E)))
        ≤ ∑ u ∈ T, ∑ v ∈ T, (if u = v then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
          by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte, sub_self]
            rw [(summable_real_poisson_left Λ f 0).tsum_eq_add_tsum_ite (0 : Λ)]
            have h0 : f (0 + ((0 : Λ) : E)) = 1 := by simpa using hf0
            have hrest : (∑' ℓ : Λ, if ℓ = 0 then (0 : ℝ) else f (0 + (ℓ : E))) ≤ 0 := by
              refine tsum_nonpos fun ℓ ↦ ?_
              split_ifs with hℓ
              · exact le_rfl
              · simpa using hterm_nonpos hu hu ℓ (fun h ↦ hℓ h.2)
            linarith [h0, hrest]
          · simp only [huv, ↓reduceIte]
            exact tsum_nonpos fun ℓ ↦ hterm_nonpos hu hv ℓ (fun h ↦ huv h.1)
      _ = (T.card : ℝ) := by simp
  have hm0 : (T.card : ℝ) ^ 2 ≤
      ∑' m : ZLattice.dual Λ,
        (𝓕 (fun x : E ↦ (f x : ℂ)) m).re *
          Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) := by
    have hle := (summable_dual_fourier_normSq Λ T f).le_tsum (0 : ZLattice.dual Λ)
      (fun m _ ↦ mul_nonneg (hhat_nonneg m) (Complex.normSq_nonneg _))
    have h0val : (𝓕 (fun x : E ↦ (f x : ℂ)) ((0 : ZLattice.dual Λ) : E)).re *
        Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, ((0 : ZLattice.dual Λ) : E)⟫)) =
        (T.card : ℝ) ^ 2 := by
      simp [hhat0, Complex.normSq_natCast, sq]
    linarith
  have hdual_ge : (T.card : ℝ) ^ 2 / ZLattice.covolume Λ volume ≤
      (ZLattice.covolume Λ volume)⁻¹ *
        ∑' m : ZLattice.dual Λ,
          (𝓕 (fun x : E ↦ (f x : ℂ)) m).re *
            Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hm0 (inv_nonneg.mpr hcov_pos.le)
  have hcomb : (T.card : ℝ) ^ 2 / ZLattice.covolume Λ volume ≤ (T.card : ℝ) :=
    hdual_ge.trans (poisson_double_sum_periodic Λ T f ▸ hspatial_le)
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp [hcov_pos.le]
  · have hpos_card : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    rw [div_le_iff₀ hcov_pos] at hcomb
    nlinarith

/-- **Periodic Cohn–Elkies density bound**: any periodic sphere packing of radius `r / 2` in a
nontrivial inner product space `E` has `upperPackingDensity ≤ volume.real (ball 0 (r / 2))`
whenever a Cohn–Elkies function for `r` exists. -/
theorem upperPackingDensity_periodicPointSet_le_of_schwartz [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {T : Finset E} {r : ℝ} (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, r ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)
    (hrep : IsPeriodicCosetRep Λ T)
    (hpack : IsSpherePacking (r / 2) (periodicPointSet Λ T)) :
    upperPackingDensity (r / 2) (periodicPointSet Λ T) ≤ volume.real (ball (0 : E) (r / 2)) := by
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hcard := card_le_covolume_of_schwartz Λ f hf0 hhat0 hf_nonpos hhat_nonneg hrep hpack
  rw [upperPackingDensity_periodicPointSet Λ hrep hpack, div_le_iff₀ hcov_pos]
  calc (T.card : ℝ) * volume.real (ball (0 : E) (r / 2))
      ≤ ZLattice.covolume Λ volume * volume.real (ball (0 : E) (r / 2)) :=
        mul_le_mul_of_nonneg_right hcard measureReal_nonneg
    _ = volume.real (ball (0 : E) (r / 2)) * ZLattice.covolume Λ volume := mul_comm _ _

end PeriodicBound

/-! ### 2. General (non-periodic) Cohn–Elkies linear programming bound -/

section GeneralBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma finite_packing_inter_closedBall {ρ : ℝ} {S : Set E}
    (hpack : IsSpherePacking ρ S) (c : E) (B : ℝ) :
    (S ∩ closedBall c B).Finite := by
  have hρ : 0 < ρ := hpack.pos
  let B' : ℝ := max B 0 + ρ + 1
  have hvol_pos : 0 < volume.real (ball (0 : E) ρ) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hρ)).ne'
      measure_ball_lt_top.ne
  let N : ℕ := ⌊volume.real (ball c B') / volume.real (ball (0 : E) ρ)⌋₊
  by_contra hinf
  obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  have hdisj : (F : Set E).PairwiseDisjoint fun x ↦ ball x ρ := by
    intro x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    have := hpack.dist_le (hF_sub hx).1 (hF_sub hy).1 hxy
    linarith
  have hsub_ball : (⋃ x ∈ F, ball x ρ) ⊆ ball c B' := by
    refine iUnion₂_subset fun x hx w hw ↦ ?_
    have hxc : dist x c ≤ max B 0 :=
      (mem_closedBall.mp (hF_sub hx).2).trans (le_max_left B 0)
    rw [mem_ball] at hw ⊢
    exact (dist_triangle w x c).trans_lt (by dsimp [B']; linarith)
  have hm : volume (⋃ x ∈ F, ball x ρ) ≤ volume (ball c B') := measure_mono hsub_ball
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)] at hm
  have hball_tr : ∀ x : E, volume (ball x ρ) = volume (ball (0 : E) ρ) := fun x ↦ by
    have hpre : (-x + ·) ⁻¹' ball (0 : E) ρ = ball x ρ := by
      ext y; simp [dist_eq_norm, add_comm]
    rw [← hpre, measure_preimage_add volume (-x)]
  simp_rw [hball_tr, Finset.sum_const, nsmul_eq_mul] at hm
  have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne hm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hreal
  have hdiv : (F.card : ℝ) ≤ volume.real (ball c B') / volume.real (ball (0 : E) ρ) :=
    (le_div_iff₀ hvol_pos).mpr hreal
  have hN : volume.real (ball c B') / volume.real (ball (0 : E) ρ) < (N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [hF_card, Nat.cast_add, Nat.cast_one] at hdiv
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_coord_ge_of_mem_smul_span_orthonormalBasis {ι : Type*} [Fintype ι]
    (o : OrthonormalBasis ι ℝ E) {W : ℝ} (hW : 0 < W) {w : E}
    (hw : w ∈ W • Submodule.span ℤ (Set.range o)) (hw0 : w ≠ 0) :
    ∃ i : ι, W ≤ |⟪o i, w⟫| := by
  classical
  rw [Submodule.mem_smul_pointwise_iff_exists] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  have hu0 : u ≠ 0 := fun h ↦ hw0 (by simp [h])
  have hspan : u ∈ Submodule.span ℤ (Set.range o.toBasis) := by simpa using hu
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := ℤ)).mp hspan
  have hc0 : ∃ i : ι, c i ≠ 0 := by
    by_contra! hall
    apply hu0
    simp [hall]
  obtain ⟨i, hi⟩ := hc0
  refine ⟨i, ?_⟩
  have hite := orthonormal_iff_ite.mp o.orthonormal
  have hinner : ⟪o i, c.sum fun j a ↦ a • o.toBasis j⟫ = (c i : ℝ) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_zsmul _), inner_sum]
    have hterm : ∀ j : ι, ⟪o i, (c j : ℤ) • (o j : E)⟫ =
        if i = j then (c j : ℝ) else 0 := by
      intro j
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hite i j]
      split_ifs <;> simp
    simp [OrthonormalBasis.coe_toBasis, hterm]
  rw [real_inner_smul_right, OrthonormalBasis.coe_toBasis] at *
  rw [hinner, abs_mul, abs_of_pos hW]
  have hci : (1 : ℝ) ≤ |(c i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  nlinarith

private lemma finite_and_card_cube_le_of_schwartz
    {ι : Type*} [Fintype ι] (o : OrthonormalBasis ι ℝ E)
    {r : ℝ} (hr : 0 < r) (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, r ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)
    {S : Set E} (hpack : IsSpherePacking (r / 2) S) (c : E) {L : ℝ} (hL : 0 < L) :
    ∃ T : Finset E,
      (T : Set E) = {x ∈ S | ∀ i : ι, |⟪o i, x - c⟫| ≤ L} ∧
      (T.card : ℝ) ≤ (2 * L + r) ^ finrank ℝ E := by
  let Q : Set E := {x : E | ∀ i : ι, |⟪o i, x - c⟫| ≤ L}
  have hQ_sub : S ∩ Q ⊆ S ∩ closedBall c ((Fintype.card ι : ℝ) * L) := by
    rintro x ⟨hxS, hxQ⟩
    refine ⟨hxS, ?_⟩
    rw [mem_closedBall, dist_eq_norm, ← o.sum_repr (x - c)]
    calc ‖∑ i : ι, o.repr (x - c) i • o i‖
        ≤ ∑ i : ι, ‖o.repr (x - c) i • o i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, L := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, o.orthonormal.1 i, mul_one, Real.norm_eq_abs, o.repr_apply_apply]
          exact hxQ i
      _ = (Fintype.card ι : ℝ) * L := by simp
  have hfin : (S ∩ Q).Finite := (finite_packing_inter_closedBall hpack c _).subset hQ_sub
  let T : Finset E := hfin.toFinset
  let W : ℝ := 2 * L + r
  have hW : 0 < W := by linarith
  have : NeZero W := ⟨hW.ne'⟩
  let Λ₀ : Submodule ℤ E := Submodule.span ℤ (Set.range o)
  have h_unimod : ZLattice.IsUnimodular Λ₀ := ZLattice.isUnimodular_span_orthonormalBasis o
  have : DiscreteTopology Λ₀ := h_unimod.isIntegral.discreteTopology
  have : IsZLattice ℝ Λ₀ := ⟨h_unimod.span_eq_top⟩
  let ΛW : Submodule ℤ E := W • Λ₀
  have hcovW : ZLattice.covolume ΛW volume = W ^ finrank ℝ E := by
    rw [ZLattice.covolume_smul Λ₀ volume, h_unimod.covolume_eq_one, abs_of_pos hW, mul_one]
  have hT_box : ∀ x ∈ T, ∀ y ∈ T, ∀ i : ι, |⟪o i, x - y⟫| ≤ 2 * L := by
    intro x hx y hy i
    have hxQ : |⟪o i, x - c⟫| ≤ L := (hfin.mem_toFinset.mp hx).2 i
    have hyQ : |⟪o i, y - c⟫| ≤ L := (hfin.mem_toFinset.mp hy).2 i
    have hsplit : x - y = (x - c) - (y - c) := by abel
    rw [hsplit, inner_sub_right]
    exact (abs_sub _ _).trans ((add_le_add hxQ hyQ).trans_eq (two_mul L).symm)
  have hrep : IsPeriodicCosetRep ΛW T := by
    rw [isPeriodicCosetRep_def]
    intro x hx y hy hxy hmem
    obtain ⟨i, hi⟩ := exists_coord_ge_of_mem_smul_span_orthonormalBasis o hW hmem
      (sub_ne_zero.mpr hxy)
    have hle := hT_box x hx y hy i
    linarith
  have hpackW : IsSpherePacking (r / 2) (periodicPointSet ΛW T) := by
    rw [isSpherePacking_iff]
    refine ⟨half_pos hr, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
    dsimp only
    obtain ⟨x, hxT, hxp₁⟩ := (mem_periodicPointSet (Λ := ΛW)).mp hp₁
    obtain ⟨y, hyT, hyp₂⟩ := (mem_periodicPointSet (Λ := ΛW)).mp hp₂
    let w₁ : E := p₁ - x
    let w₂ : E := p₂ - y
    by_cases hw_eq : w₁ = w₂
    · have hp_sub : p₁ - p₂ = x - y := by
        calc p₁ - p₂ = (p₁ - x) - (p₂ - y) + (x - y) := by abel
          _ = (w₁ - w₂) + (x - y) := rfl
          _ = x - y := by simp [hw_eq]
      have hxy : x ≠ y := fun h ↦ hne (sub_eq_zero.mp (by simp [hp_sub, h]))
      rw [dist_eq_norm, hp_sub, ← dist_eq_norm]
      exact hpack.dist_le (hfin.mem_toFinset.mp hxT).1 (hfin.mem_toFinset.mp hyT).1 hxy
    · obtain ⟨i, hi⟩ := exists_coord_ge_of_mem_smul_span_orthonormalBasis o hW
        (ΛW.sub_mem hxp₁ hyp₂) (sub_ne_zero.mpr hw_eq)
      have hxy_le := hT_box x hxT y hyT i
      have hp_split : p₁ - p₂ = (w₁ - w₂) + (x - y) := by dsimp [w₁, w₂]; abel
      have hcs : |⟪o i, p₁ - p₂⟫| ≤ ‖p₁ - p₂‖ := by
        simpa [o.orthonormal.1 i] using abs_real_inner_le_norm (o i) (p₁ - p₂)
      have hrev : W - 2 * L ≤ |⟪o i, p₁ - p₂⟫| := by
        rw [hp_split, inner_add_right]
        have := abs_sub_abs_le_abs_sub ⟪o i, w₁ - w₂⟫ (-⟪o i, x - y⟫)
        simp only [sub_neg_eq_add, abs_neg] at this
        linarith
      rw [dist_eq_norm]
      dsimp [W] at hrev
      linarith
  have hcard := card_le_covolume_of_schwartz ΛW f hf0 hhat0 hf_nonpos hhat_nonneg hrep hpackW
  exact ⟨T, hfin.coe_toFinset, hcovW ▸ hcard⟩

private lemma volume_vadd_cell_inter_le_of_schwartz
    (o : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    {F : Set E} {L : ℝ} (hL : 0 < L)
    (hF_coord : ∀ y ∈ F, ∀ i : Fin (finrank ℝ E), 0 ≤ ⟪o i, y⟫ ∧ ⟪o i, y⟫ ≤ 2 * L)
    {r : ℝ} (hr : 0 < r) (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, r ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)
    {S : Set E} (hpack : IsSpherePacking (r / 2) S) (g : E) :
    volume ((g +ᵥ F) ∩ ⋃ x ∈ S, ball x (r / 2)) ≤
      ENNReal.ofReal ((2 * L + 2 * r) ^ finrank ℝ E * volume.real (ball (0 : E) (r / 2))) := by
  let d := finrank ℝ E
  let V₀ : ℝ := volume.real (ball (0 : E) (r / 2))
  let cL : E := ∑ i : Fin d, L • o i
  have hite := orthonormal_iff_ite.mp o.orthonormal
  have hcL_coord : ∀ i : Fin d, ⟪o i, cL⟫ = L := fun i ↦ by
    simp [cL, inner_sum, real_inner_smul_right, hite i]
  obtain ⟨Tg, hTg_coe, hTg_card⟩ := finite_and_card_cube_le_of_schwartz o hr f
    hf0 hhat0 hf_nonpos hhat_nonneg hpack (g + cL) (L := L + r / 2) (by linarith)
  have hsub_cell : (g +ᵥ F) ∩ (⋃ x ∈ S, ball x (r / 2)) ⊆ ⋃ x ∈ Tg, ball x (r / 2) := by
    rintro w ⟨hwF, hwU⟩
    obtain ⟨x, hxS, hwx⟩ := mem_iUnion₂.mp hwU
    rcases mem_vadd_set.mp hwF with ⟨y, hyF, rfl⟩
    refine mem_biUnion ?_ hwx
    rw [hTg_coe]
    refine ⟨hxS, fun i ↦ ?_⟩
    obtain ⟨hy0, hy2L⟩ := hF_coord y hyF i
    have hcs : |⟪o i, x - (g + y)⟫| ≤ ‖x - (g + y)‖ := by
      simpa [o.orthonormal.1 i] using abs_real_inner_le_norm (o i) (x - (g + y))
    have hnorm_lt : ‖x - (g + y)‖ < r / 2 := by
      simpa [vadd_eq_add, dist_eq_norm, norm_sub_rev] using hwx
    have hsplit : x - (g + cL) = (x - (g + y)) + (y - cL) := by abel
    have hycL : ⟪o i, y - cL⟫ = ⟪o i, y⟫ - L := by rw [inner_sub_right, hcL_coord i]
    rw [hsplit, inner_add_right, hycL, abs_le]
    have habs := abs_le.mp (hcs.trans hnorm_lt.le)
    exact ⟨by linarith, by linarith⟩
  have hm : volume ((g +ᵥ F) ∩ ⋃ x ∈ S, ball x (r / 2)) ≤
      ∑ x ∈ Tg, volume (ball x (r / 2)) :=
    (measure_mono hsub_cell).trans (measure_biUnion_finset_le Tg _)
  have hball_tr : ∀ x : E, volume (ball x (r / 2)) = volume (ball (0 : E) (r / 2)) :=
    fun x ↦ by
      have hpre : (-x + ·) ⁻¹' ball (0 : E) (r / 2) = ball x (r / 2) := by
        ext y; simp [dist_eq_norm, add_comm]
      rw [← hpre, measure_preimage_add volume (-x)]
  simp_rw [hball_tr, Finset.sum_const, nsmul_eq_mul] at hm
  have hV₀_eq : volume (ball (0 : E) (r / 2)) = ENNReal.ofReal V₀ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [hV₀_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hm
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  have hrew : 2 * (L + r / 2) + r = 2 * L + 2 * r := by ring
  rw [hrew] at hTg_card
  exact mul_le_mul_of_nonneg_right hTg_card measureReal_nonneg

private lemma localPackingDensity_le_of_schwartz_grid [Nontrivial E]
    (o : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    {F : Set E} (hF_meas : MeasurableSet F) (hF_fundΓ : IsAddFundamentalDomain Γ F volume)
    {L : ℝ} (h2L : 0 < 2 * L) (hF_vol : volume.real F = (2 * L) ^ finrank ℝ E)
    (hF_coord : ∀ y ∈ F, ∀ i : Fin (finrank ℝ E), 0 ≤ ⟪o i, y⟫ ∧ ⟪o i, y⟫ ≤ 2 * L)
    {DF : ℝ} (hDF_pos : 0 < DF) (hDF : ∀ y ∈ F, ‖y‖ ≤ DF)
    {r : ℝ} (hr : 0 < r) (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, r ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)
    {S : Set E} (hpack : IsSpherePacking (r / 2) S) {R : ℝ} (hR : 0 < R) (z : E) :
    localPackingDensity (r / 2) S z R ≤
      ((2 * L + 2 * r) / (2 * L)) ^ finrank ℝ E *
        ((R + 2 * DF) / R) ^ finrank ℝ E * volume.real (ball (0 : E) (r / 2)) := by
  let d := finrank ℝ E
  let V₀ : ℝ := volume.real (ball (0 : E) (r / 2))
  have hL : 0 < L := by linarith
  have hRp : 0 < R + 2 * DF := by linarith
  have hvolR_pos : 0 < volume.real (ball z R) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hR)).ne'
      measure_ball_lt_top.ne
  have hclosedΓ : IsClosed (Γ : Set E) := by
    have : DiscreteTopology Γ.toAddSubgroup := ‹DiscreteTopology Γ›
    exact AddSubgroup.isClosed_of_discreteTopology (U := Γ.toAddSubgroup)
  have hfinG : {g : Γ | (g : E) ∈ closedBall z (R + DF)}.Finite := by
    have hc : IsCompact (closedBall z (R + DF) ∩ (Γ : Set E)) :=
      (ProperSpace.isCompact_closedBall z (R + DF)).inter_right hclosedΓ
    have himg : (Subtype.val : Γ → E) '' {g : Γ | (g : E) ∈ closedBall z (R + DF)} =
        closedBall z (R + DF) ∩ (Γ : Set E) := by
      ext w; simp [and_comm]
    exact (Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg ▸ hc)).finite_of_discrete
  let G_hit : Finset Γ := hfinG.toFinset
  have hG_sub_ball : ∀ g ∈ G_hit, (g : E) +ᵥ F ⊆ closedBall z (R + 2 * DF) := by
    intro g hg w hw
    rcases mem_vadd_set.mp hw with ⟨y, hyF, rfl⟩
    have hgz : ‖(g : E) - z‖ ≤ R + DF := by
      simpa [G_hit, mem_ofPred_eq, mem_closedBall, dist_eq_norm] using hfinG.mem_toFinset.mp hg
    have hy : ‖y‖ ≤ DF := hDF y hyF
    rw [vadd_eq_add, mem_closedBall, dist_eq_norm]
    have htri : ‖(g : E) + y - z‖ ≤ ‖(g : E) - z‖ + ‖y‖ := by
      simpa [add_sub_right_comm] using norm_add_le ((g : E) - z) y
    linarith
  have hG_card : (G_hit.card : ℝ) * (2 * L) ^ d ≤ volume.real (ball z (R + 2 * DF)) := by
    have hdisj : (G_hit : Set Γ).Pairwise (AEDisjoint volume on fun g : Γ ↦ (g : E) +ᵥ F) :=
      fun g₁ _ g₂ _ hne ↦ hF_fundΓ.aedisjoint hne
    have hunion := (measure_biUnion_finset₀ hdisj
      (fun g _ ↦ (hF_meas.const_vadd (g : E)).nullMeasurableSet)).symm.le.trans
      (measure_mono (iUnion₂_subset hG_sub_ball))
    rw [(volume : Measure E).addHaar_closedBall_eq_addHaar_ball] at hunion
    have hterm : ∀ g : Γ, volume ((g : E) +ᵥ F) = volume F :=
      fun g ↦ measure_vadd volume (g : E) F
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul] at hunion
    have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne hunion
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    change (G_hit.card : ℝ) * volume.real F ≤ volume.real (ball z (R + 2 * DF)) at hreal
    rwa [hF_vol] at hreal
  have hae_ball : ball z R ≤ᵐ[volume] ⋃ g ∈ G_hit, ((g : E) +ᵥ F) := by
    filter_upwards [hF_fundΓ.ae_covers] with w ⟨g, hg⟩ hwR
    have hw_mem : w ∈ ((-g : Γ) : E) +ᵥ F := ⟨(g : E) + w, hg, by simp [vadd_eq_add]⟩
    have hg_in : (-g : Γ) ∈ G_hit := by
      rw [hfinG.mem_toFinset, mem_ofPred_eq, mem_closedBall, dist_eq_norm]
      have hwz : ‖w - z‖ < R := by simpa [dist_eq_norm] using hwR
      have hy : ‖(g : E) + w‖ ≤ DF := hDF _ hg
      calc ‖((-g : Γ) : E) - z‖ = ‖(w - z) - ((g : E) + w)‖ := by simp; abel_nf
        _ ≤ ‖w - z‖ + ‖(g : E) + w‖ := norm_sub_le _ _
        _ ≤ R + DF := by linarith
    exact mem_biUnion hg_in hw_mem
  have hcell_vol : ∀ g ∈ G_hit,
      volume (((g : E) +ᵥ F) ∩ ⋃ x ∈ S, ball x (r / 2)) ≤
        ENNReal.ofReal ((2 * L + 2 * r) ^ d * V₀) := fun g _ ↦
    volume_vadd_cell_inter_le_of_schwartz o hL hF_coord hr f hf0 hhat0 hf_nonpos hhat_nonneg
      hpack (g : E)
  have hae_inter : ball z R ∩ (⋃ x ∈ S, ball x (r / 2)) ≤ᵐ[volume]
      ⋃ g ∈ G_hit, (((g : E) +ᵥ F) ∩ ⋃ x ∈ S, ball x (r / 2)) := by
    filter_upwards [hae_ball] with w hw ⟨hwR, hwU⟩
    obtain ⟨g, hg, hwg⟩ := mem_iUnion₂.mp (hw hwR)
    exact mem_biUnion hg ⟨hwg, hwU⟩
  have hm_tot := (measure_mono_ae hae_inter).trans
    ((measure_biUnion_finset_le G_hit _).trans (Finset.sum_le_sum hcell_vol))
  simp only [Finset.sum_const, nsmul_eq_mul] at hm_tot
  have hreal_tot := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hm_tot
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by positivity) _) measureReal_nonneg),
    ← measureReal_def] at hreal_tot
  have hscale : volume.real (ball z (R + 2 * DF)) =
      ((R + 2 * DF) / R) ^ d * volume.real (ball z R) := by
    simp only [measureReal_def, InnerProductSpace.volume_ball z R,
      InnerProductSpace.volume_ball z (R + 2 * DF), d]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hRp.le, div_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero d hR.ne')]
  have hG_le : (G_hit.card : ℝ) ≤
      ((R + 2 * DF) / R) ^ d * volume.real (ball z R) / (2 * L) ^ d := by
    rw [le_div_iff₀ (pow_pos h2L d)]
    linarith [hG_card, hscale]
  rw [localPackingDensity_of_pos _ _ hR, ballCoveredVolume_def]
  calc volume.real (ball z R ∩ ⋃ x ∈ S, ball x (r / 2)) / volume.real (ball z R)
      ≤ ((G_hit.card : ℝ) * ((2 * L + 2 * r) ^ d * V₀)) / volume.real (ball z R) :=
        div_le_div_of_nonneg_right hreal_tot hvolR_pos.le
    _ ≤ ((((R + 2 * DF) / R) ^ d * volume.real (ball z R) / (2 * L) ^ d) *
          ((2 * L + 2 * r) ^ d * V₀)) / volume.real (ball z R) := by
        gcongr
    _ = ((2 * L + 2 * r) / (2 * L)) ^ finrank ℝ E *
          ((R + 2 * DF) / R) ^ finrank ℝ E * volume.real (ball (0 : E) (r / 2)) := by
        dsimp only [d, V₀]
        have hpow_eq : ((2 * L + 2 * r) / (2 * L)) ^ finrank ℝ E =
            (2 * L + 2 * r) ^ finrank ℝ E / (2 * L) ^ finrank ℝ E := div_pow _ _ _
        rw [hpow_eq]
        field_simp [hvolR_pos.ne', (pow_pos h2L (finrank ℝ E)).ne']

/-- **General Cohn–Elkies density bound at cutoff radius `r`**: for any sphere packing `S` of
radius `r / 2` in a nontrivial inner product space `E` (periodic or non-periodic), the existence
of a Schwartz function `f : 𝓢(E, ℝ)` satisfying the Cohn–Elkies conditions for `r` implies
`upperPackingDensity (r / 2) S ≤ volume.real (ball 0 (r / 2))`. -/
theorem upperPackingDensity_le_volume_ball_of_schwartz [Nontrivial E]
    {r : ℝ} (hr : 0 < r) (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, r ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)
    {S : Set E} (hpack : IsSpherePacking (r / 2) S) :
    upperPackingDensity (r / 2) S ≤ volume.real (ball (0 : E) (r / 2)) := by
  let d := finrank ℝ E
  let o := stdOrthonormalBasis ℝ E
  let Λ₀ : Submodule ℤ E := Submodule.span ℤ (Set.range o)
  have h_unimod : ZLattice.IsUnimodular Λ₀ := ZLattice.isUnimodular_span_orthonormalBasis o
  have : DiscreteTopology Λ₀ := h_unimod.isIntegral.discreteTopology
  have : IsZLattice ℝ Λ₀ := ⟨h_unimod.span_eq_top⟩
  let V₀ : ℝ := volume.real (ball (0 : E) (r / 2))
  have hstepL : ∀ {L : ℝ}, 0 < L →
      upperPackingDensity (r / 2) S ≤ ((2 * L + 2 * r) / (2 * L)) ^ d * V₀ := by
    intro L hL
    have h2L : 0 < 2 * L := by linarith
    have : NeZero (2 * L) := ⟨h2L.ne'⟩
    let Γ : Submodule ℤ E := (2 * L) • Λ₀
    have hcovΓ : ZLattice.covolume Γ volume = (2 * L) ^ d := by
      rw [ZLattice.covolume_smul Λ₀ volume, h_unimod.covolume_eq_one, abs_of_pos h2L, mul_one]
    let u2L : ℝˣ := Units.mk0 (2 * L) h2L.ne'
    let bΓ : Basis (Fin d) ℝ E := u2L • o.toBasis
    have hbΓ_apply : ∀ i : Fin d, bΓ i = (2 * L) • o i := fun i ↦ by
      simp [bΓ, u2L, Units.smul_def]
    have hbΓ_span : Submodule.span ℤ (Set.range bΓ) = Γ := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [hbΓ_apply i]
        exact Submodule.smul_mem_pointwise_smul (o i) (2 * L) Λ₀ (subset_span ⟨i, rfl⟩)
      · intro x hx
        rw [Submodule.mem_smul_pointwise_iff_exists] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        refine Submodule.span_induction
          (fun _ h ↦ by rcases h with ⟨i, rfl⟩; rw [← hbΓ_apply i]; exact subset_span ⟨i, rfl⟩)
          (by simp)
          (fun a b _ _ ha hb ↦ by rw [smul_add]; exact add_mem ha hb)
          (fun n a _ ha ↦ by rw [smul_comm (2 * L) n a]; exact zsmul_mem ha n) hu
    let F : Set E := ZSpan.fundamentalDomain bΓ
    have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet bΓ
    have hF_fundΓ : IsAddFundamentalDomain Γ F volume := by
      rw [← hbΓ_span]
      exact ZSpan.isAddFundamentalDomain bΓ volume
    have hF_vol : volume.real F = (2 * L) ^ d :=
      (ZLattice.covolume_eq_measure_fundamentalDomain Γ volume hF_fundΓ).symm.trans hcovΓ
    have hite := orthonormal_iff_ite.mp o.orthonormal
    have hF_coord : ∀ y ∈ F, ∀ i : Fin d, 0 ≤ ⟪o i, y⟫ ∧ ⟪o i, y⟫ ≤ 2 * L := by
      intro y hy i
      obtain ⟨hlo, hhi⟩ := (ZSpan.mem_fundamentalDomain bΓ).mp hy i
      have hinner : ⟪o i, y⟫ = (2 * L) * bΓ.repr y i := by
        have hy_eq := congrArg (fun u ↦ ⟪o i, u⟫) (bΓ.sum_repr y).symm
        rw [inner_sum] at hy_eq
        have hterm : ∀ j : Fin d, ⟪o i, bΓ.repr y j • bΓ j⟫ =
            if i = j then (2 * L) * bΓ.repr y j else 0 := by
          intro j
          rw [hbΓ_apply j, smul_smul, real_inner_smul_right, hite i j]
          split_ifs <;> simp [mul_comm]
        simpa [hterm] using hy_eq
      rw [hinner]
      exact ⟨mul_nonneg h2L.le hlo, by nlinarith [hhi.le]⟩
    let DF : ℝ := 1 + ∑ i : Fin d, ‖bΓ i‖
    have hDF_pos : 0 < DF := by
      have : 0 ≤ ∑ i : Fin d, ‖bΓ i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hDF : ∀ y ∈ F, ‖y‖ ≤ DF := by
      intro y hy
      have hmem := (ZSpan.mem_fundamentalDomain bΓ).mp hy
      rw [← bΓ.sum_repr y]
      calc ‖∑ i : Fin d, bΓ.repr y i • bΓ i‖
          ≤ ∑ i : Fin d, ‖bΓ.repr y i • bΓ i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin d, 1 * ‖bΓ i‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hmem i).1]
            exact mul_le_mul_of_nonneg_right (hmem i).2.le (norm_nonneg _)
        _ ≤ DF := by simp [DF]
    have htendR : Tendsto
        (fun R : ℝ ↦ ((2 * L + 2 * r) / (2 * L)) ^ d * ((R + 2 * DF) / R) ^ d * V₀)
        atTop (𝓝 (((2 * L + 2 * r) / (2 * L)) ^ d * 1 ^ d * V₀)) := by
      have h1 : Tendsto (fun R : ℝ ↦ 1 + (2 * DF) * R⁻¹) atTop (𝓝 (1 + (2 * DF) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      simp only [mul_zero, add_zero] at h1
      have h2 : (fun R : ℝ ↦ (R + 2 * DF) / R) =ᶠ[atTop] fun R : ℝ ↦ 1 + (2 * DF) * R⁻¹ := by
        filter_upwards [eventually_gt_atTop 0] with R hR
        field_simp [hR.ne']
      exact ((tendsto_const_nhds (x := ((2 * L + 2 * r) / (2 * L)) ^ d)).mul
        ((h1.congr' h2.symm).pow d)).mul (tendsto_const_nhds (x := V₀))
    simp only [one_pow, mul_one] at htendR
    rw [upperPackingDensity_def, ← htendR.limsup_eq]
    refine Filter.limsup_le_limsup ?_ ?_ htendR.isBoundedUnder_le
    · filter_upwards [eventually_gt_atTop 0] with R hR
      exact ciSup_le fun z ↦ localPackingDensity_le_of_schwartz_grid o Γ hF_meas hF_fundΓ h2L
        hF_vol hF_coord hDF_pos hDF hr f hf0 hhat0 hf_nonpos hhat_nonneg hpack hR z
    · refine IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ)) (Frequently.of_forall fun R ↦ ?_)
      have hbR : BddAbove (range fun z : E ↦ localPackingDensity (r / 2) S z R) :=
        ⟨1, by rintro _ ⟨z, rfl⟩; exact localPackingDensity_le_one (r / 2) S z R⟩
      exact (localPackingDensity_nonneg (r / 2) S (0 : E) R).trans (le_ciSup hbR (0 : E))
  have htendL : Tendsto (fun L : ℝ ↦ ((2 * L + 2 * r) / (2 * L)) ^ d * V₀)
      atTop (𝓝 (1 ^ d * V₀)) := by
    have h1 : Tendsto (fun L : ℝ ↦ 1 + r * L⁻¹) atTop (𝓝 (1 + r * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simp only [mul_zero, add_zero] at h1
    have h2 : (fun L : ℝ ↦ (2 * L + 2 * r) / (2 * L)) =ᶠ[atTop] fun L : ℝ ↦ 1 + r * L⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with L hL
      field_simp [hL.ne']
    exact ((h1.congr' h2.symm).pow d).mul (tendsto_const_nhds (x := V₀))
  simp only [one_pow, one_mul] at htendL
  refine ge_of_tendsto htendL ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact hstepL hL

/-- **The Cohn–Elkies Linear Programming Theorem** (general inner product space form): let
`f : 𝓢(E, ℝ)` be a real-valued Schwartz function and `r > 0` satisfy `f 0 = 1`, `(𝓕 f 0).re = 1`,
`f x ≤ 0` for `‖x‖ ≥ r`, and `(𝓕 f y).re ≥ 0` for all `y`. Then the optimal sphere packing
density in `E` is at most the volume of a ball of radius `r / 2`. -/
theorem optimalSpherePackingDensity_le_volume_ball [Nontrivial E]
    {r : ℝ} (hr : 0 < r) (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, r ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re) :
    optimalSpherePackingDensity E ≤ volume.real (ball (0 : E) (r / 2)) := by
  refine optimalSpherePackingDensity_le_of_forall fun ρ S hS ↦ ?_
  have hρ : 0 < ρ := hS.pos
  let c : ℝ := r / (2 * ρ)
  have hc : 0 < c := div_pos hr (mul_pos zero_lt_two hρ)
  have hcρ : c * ρ = r / 2 := by
    dsimp [c]
    field_simp [hρ.ne']
  have hS_scaled : IsSpherePacking (r / 2) (c • S) := by
    rw [isSpherePacking_iff]
    refine ⟨half_pos hr, fun x hx y hy hxy ↦ ?_⟩
    rcases mem_smul_set.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases mem_smul_set.mp hy with ⟨y₀, hy₀, rfl⟩
    have hne₀ : x₀ ≠ y₀ := fun h ↦ hxy (by simp [h])
    have hd₀ := hS.dist_le hx₀ hy₀ hne₀
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
    calc 2 * (r / 2) = c * (2 * ρ) := by rw [← hcρ]; ring
      _ ≤ c * dist x₀ y₀ := mul_le_mul_of_nonneg_left hd₀ hc.le
  rw [← upperPackingDensity_smul hc ρ S, hcρ]
  exact upperPackingDensity_le_volume_ball_of_schwartz hr f hf0 hhat0 hf_nonpos
    hhat_nonneg hS_scaled

/-- Bundled `IsCohnElkiesFunction` form of `optimalSpherePackingDensity_le_volume_ball`. -/
theorem optimalSpherePackingDensity_le_of_isCohnElkiesFunction [Nontrivial E]
    {r : ℝ} {f : 𝓢(E, ℝ)} (hf : IsCohnElkiesFunction r f) :
    optimalSpherePackingDensity E ≤ volume.real (ball (0 : E) (r / 2)) := by
  rcases hf with ⟨hr, hf0, hhat0, hf_nonpos, hhat_nonneg⟩
  exact optimalSpherePackingDensity_le_volume_ball hr f hf0 hhat0 hf_nonpos hhat_nonneg

/-- **The Cohn–Elkies Linear Programming Theorem in `ℝⁿ`** (`n ≥ 1`): under the Cohn–Elkies
conditions at cutoff radius `r > 0`, `euclideanSpherePackingConstant n` is at most the volume of
a ball of radius `r / 2` in `ℝⁿ`. -/
theorem euclideanSpherePackingConstant_le {n : ℕ} (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (hf0 : f 0 = 1)
    (hhat0 : (𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : EuclideanSpace ℝ (Fin n), r ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
      0 ≤ (𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ (f x : ℂ)) y).re) :
    euclideanSpherePackingConstant n ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  rw [euclideanSpherePackingConstant_def]
  exact optimalSpherePackingDensity_le_volume_ball hr f hf0 hhat0 hf_nonpos hhat_nonneg

end GeneralBound

/-! ### 3. Complementary slackness and periodic optimality reduction -/

section PeriodicOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isEven_span_of_pairwise_even_sq {P : Set E} (h0 : (0 : E) ∈ P)
    (heven_diff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃ m : ℤ, ‖p - q‖ ^ 2 = 2 * (m : ℝ)) :
    ZLattice.IsEven (Submodule.span ℤ P) := by
  have hp_norm : ∀ p ∈ P, ∃ m : ℤ, ‖p‖ ^ 2 = 2 * (m : ℝ) := by
    intro p hp
    by_cases hp0 : p = 0
    · exact ⟨0, by simp [hp0]⟩
    · simpa using heven_diff p hp 0 h0 hp0
  have hp_inner : ∀ p ∈ P, ∀ q ∈ P, ∃ m : ℤ, ⟪p, q⟫ = (m : ℝ) := by
    intro p hp q hq
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨m, hm⟩ := hp_norm p hp
      exact ⟨2 * m, by rw [real_inner_self_eq_norm_sq, hm]; push_cast; ring⟩
    · obtain ⟨m₁, hm₁⟩ := hp_norm p hp
      obtain ⟨m₂, hm₂⟩ := hp_norm q hq
      obtain ⟨m₃, hm₃⟩ := heven_diff p hp q hq hpq
      refine ⟨m₁ + m₂ - m₃, ?_⟩
      have hpol := norm_sub_sq_real p q
      push_cast
      linarith
  have hspan_right : ∀ x ∈ Submodule.span ℤ P, ∀ q ∈ P, ∃ m : ℤ, ⟪x, q⟫ = (m : ℝ) := by
    intro x hx q hq
    refine Submodule.span_induction (fun p hp ↦ hp_inner p hp q hq) ⟨0, by simp⟩
      (fun u v _ _ ⟨mu, hmu⟩ ⟨mv, hmv⟩ ↦
        ⟨mu + mv, by rw [inner_add_left, hmu, hmv]; push_cast; ring⟩)
      (fun n u _ ⟨mu, hmu⟩ ↦
        ⟨n * mu, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hmu]; push_cast; ring⟩)
      hx
  have hspan_both : ∀ x ∈ Submodule.span ℤ P, ∀ y ∈ Submodule.span ℤ P,
      ∃ m : ℤ, ⟪x, y⟫ = (m : ℝ) := by
    intro x hx y hy
    refine Submodule.span_induction (fun q hq ↦ hspan_right x hx q hq) ⟨0, by simp⟩
      (fun u v _ _ ⟨mu, hmu⟩ ⟨mv, hmv⟩ ↦
        ⟨mu + mv, by rw [inner_add_right, hmu, hmv]; push_cast; ring⟩)
      (fun n u _ ⟨mu, hmu⟩ ↦
        ⟨n * mu, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hmu]; push_cast; ring⟩)
      hy
  rw [ZLattice.isEven_iff]
  intro x hx
  refine Submodule.span_induction hp_norm ⟨0, by simp⟩
    (fun u v hu hv ⟨mu, hmu⟩ ⟨mv, hmv⟩ ↦ ?_)
    (fun n u _ ⟨mu, hmu⟩ ↦ ?_) hx
  · obtain ⟨muv, hmuv⟩ := hspan_both u hu v hv
    refine ⟨mu + muv + mv, ?_⟩
    rw [norm_add_sq_real, hmu, hmv, hmuv]
    push_cast
    ring
  · refine ⟨n ^ 2 * mu, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hmu]
    push_cast
    ring

private lemma card_mul_covolume_le_of_cosetRep (Λ L : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] [DiscreteTopology L] [IsZLattice ℝ L]
    (hΛL : Λ ≤ L) {S : Finset E} (hSL : ∀ u ∈ S, u ∈ L) (hrep : IsPeriodicCosetRep Λ S) :
    (S.card : ℝ) * ZLattice.covolume L volume ≤ ZLattice.covolume Λ volume := by
  let bℤL := Free.chooseBasis ℤ L
  let bL := bℤL.ofZLatticeBasis ℝ L
  let FL := ZSpan.fundamentalDomain bL
  have hFL_meas : MeasurableSet FL := ZSpan.fundamentalDomain_measurableSet bL
  have hFL_fund : IsAddFundamentalDomain L FL volume := ZLattice.isAddFundamentalDomain bℤL volume
  have hcovL : ZLattice.covolume L volume = volume.real FL :=
    ZLattice.covolume_eq_measure_fundamentalDomain L volume hFL_fund
  let bℤΛ := Free.chooseBasis ℤ Λ
  let FΛ := ZSpan.fundamentalDomain (bℤΛ.ofZLatticeBasis ℝ Λ)
  have hFΛ_fund : IsAddFundamentalDomain Λ FΛ volume :=
    ZLattice.isAddFundamentalDomain bℤΛ volume
  have hcovΛ : ZLattice.covolume Λ volume = volume.real FΛ :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hFΛ_fund
  have hdisj_L : ∀ {x y : E}, x ∈ L → y ∈ L → x ≠ y → Disjoint (x +ᵥ FL) (y +ᵥ FL) := by
    intro x y hx hy hxy
    rw [Set.disjoint_left]
    rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have hx' : x - y ∈ Submodule.span ℤ (Set.range bL) := by
      rw [Basis.ofZLatticeBasis_span]
      exact L.sub_mem hx hy
    have h1 : (⟨x - y, hx'⟩ : Submodule.span ℤ (Set.range bL)) +ᵥ w₁ ∈ FL := by
      have h_eq : (x - y) + w₁ = w₂ := by
        have hxyw : x + w₁ = y + w₂ := heq.symm
        calc (x - y) + w₁ = (x + w₁) - y := by abel
          _ = (y + w₂) - y := by rw [hxyw]
          _ = w₂ := by abel
      change (x - y) + w₁ ∈ FL
      rwa [h_eq]
    have h0 : (0 : Submodule.span ℤ (Set.range bL)) +ᵥ w₁ ∈ FL := by simpa using hw₁
    have huniq := (ZSpan.exist_unique_vadd_mem_fundamentalDomain bL w₁).unique h1 h0
    exact hxy (sub_eq_zero.mp (congrArg Subtype.val huniq))
  let U : Set E := ⋃ u ∈ S, (u +ᵥ FL)
  have hU_meas : MeasurableSet U := MeasurableSet.biUnion S.countable_toSet
    fun u _ ↦ hFL_meas.const_vadd u
  have hU_vol : volume U = (S.card : ℝ≥0∞) * volume FL := by
    have hS_disj : (S : Set E).PairwiseDisjoint fun u ↦ u +ᵥ FL :=
      fun u hu v hv huv ↦ hdisj_L (hSL u hu) (hSL v hv) huv
    rw [measure_biUnion_finset hS_disj (fun u _ ↦ hFL_meas.const_vadd u)]
    have htr : ∀ u : E, volume (u +ᵥ FL) = volume FL := fun u ↦ measure_vadd volume u FL
    simp [htr]
  have hdisj_Λ : ∀ g : Λ, g ≠ 0 → Disjoint ((g : E) +ᵥ U) U := by
    intro g hg0
    rw [Set.disjoint_left]
    rintro z ⟨w, hwU, rfl⟩ hzU
    obtain ⟨u, huS, hwu⟩ := mem_iUnion₂.mp hwU
    obtain ⟨v, hvS, hzv⟩ := mem_iUnion₂.mp hzU
    have hgw : (g : E) +ᵥ w ∈ (u + (g : E)) +ᵥ FL := by
      rcases mem_vadd_set.mp hwu with ⟨f, hf, rfl⟩
      refine ⟨f, hf, ?_⟩
      simp [vadd_eq_add, add_left_comm, add_comm]
    have hne_uv : u + (g : E) ≠ v := by
      intro heq
      by_cases huv : u = v
      · apply hg0
        ext
        calc (g : E) = (u + (g : E)) - u := by abel
          _ = v - u := by rw [heq]
          _ = 0 := by simp [huv]
      · have hdiff : u - v = -(g : E) := by
          calc u - v = u - (u + (g : E)) := by rw [← heq]
            _ = -(g : E) := by abel
        exact (isPeriodicCosetRep_def Λ S).mp hrep huS hvS huv (hdiff ▸ Λ.neg_mem g.2)
    exact Set.disjoint_left.mp (hdisj_L (L.add_mem (hSL u huS) (hΛL g.2)) (hSL v hvS) hne_uv)
      hgw hzv
  have : MeasurableVAdd Λ E := (inferInstance : MeasurableVAdd Λ.toAddSubgroup E)
  have : VAddInvariantMeasure Λ E volume :=
    (inferInstance : VAddInvariantMeasure Λ.toAddSubgroup E volume)
  have hm_le : volume U ≤ volume FΛ :=
    hFΛ_fund.measure_le_of_disjoint_vadd hU_meas.nullMeasurableSet hdisj_Λ
  rw [hU_vol] at hm_le
  have hreal := ENNReal.toReal_mono
    (ZSpan.fundamentalDomain_isBounded (bℤΛ.ofZLatticeBasis ℝ Λ)).measure_lt_top.ne hm_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  change (S.card : ℝ) * volume.real FL ≤ volume.real FΛ at hreal
  rwa [← hcovL, ← hcovΛ] at hreal

private lemma tsum_eq_zero_of_nonpos {α : Type*} {g : α → ℝ}
    (hsum : Summable g) (hnonpos : ∀ a : α, g a ≤ 0) (htsum : ∑' a : α, g a = 0) :
    ∀ a : α, g a = 0 := by
  intro a
  have hsum_neg : Summable (fun x : α ↦ -g x) := hsum.neg
  have hle := hsum_neg.le_tsum a (fun x _ ↦ neg_nonneg.mpr (hnonpos x))
  rw [tsum_neg, htsum, neg_zero] at hle
  linarith [hnonpos a]

private lemma slackness_zero_of_periodic_optimal
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {T : Finset E} (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, 2 ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)
    (hrep : IsPeriodicCosetRep Λ T)
    (hpack : IsSpherePacking 1 (periodicPointSet Λ T))
    (hcard_cov : (T.card : ℝ) = ZLattice.covolume Λ volume) :
    ∀ p ∈ periodicPointSet Λ T, ∀ q ∈ periodicPointSet Λ T, p ≠ q → f (p - q) = 0 := by
  classical
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hterm_nonpos : ∀ {u v : E}, u ∈ T → v ∈ T → ∀ ℓ : Λ,
      ¬ (u = v ∧ ℓ = 0) → f (u - v + (ℓ : E)) ≤ 0 := by
    intro u v hu hv ℓ hnot
    refine hf_nonpos _ ?_
    have hu_mem : u ∈ periodicPointSet Λ T :=
      (mem_periodicPointSet (Λ := Λ)).mpr ⟨u, hu, by simp⟩
    have hv_mem : v - (ℓ : E) ∈ periodicPointSet Λ T :=
      (mem_periodicPointSet (Λ := Λ)).mpr ⟨v, hv, by simp⟩
    have hne : u ≠ v - (ℓ : E) := by
      intro heq
      by_cases huv : u = v
      · apply hnot
        refine ⟨huv, Subtype.ext ?_⟩
        calc (ℓ : E) = v - (v - (ℓ : E)) := by abel
          _ = v - u := by rw [← heq]
          _ = 0 := by simp [huv]
      · have hdiff : u - v = -(ℓ : E) := by
          calc u - v = (v - (ℓ : E)) - v := by rw [heq]
            _ = -(ℓ : E) := by abel
        exact (isPeriodicCosetRep_def Λ T).mp hrep hu hv huv (hdiff ▸ Λ.neg_mem ℓ.2)
    have hdist := hpack.dist_le hu_mem hv_mem hne
    have hnorm_eq : dist u (v - (ℓ : E)) = ‖u - v + (ℓ : E)‖ := by
      rw [dist_eq_norm]; congr 1; abel
    linarith
  have hrow_le : ∀ u ∈ T, ∀ v ∈ T,
      (∑' ℓ : Λ, f (u - v + (ℓ : E))) ≤ if u = v then (1 : ℝ) else 0 := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, sub_self]
      rw [(summable_real_poisson_left Λ f 0).tsum_eq_add_tsum_ite (0 : Λ)]
      have h0 : f (0 + ((0 : Λ) : E)) = 1 := by simpa using hf0
      have hrest : (∑' ℓ : Λ, if ℓ = 0 then (0 : ℝ) else f (0 + (ℓ : E))) ≤ 0 := by
        refine tsum_nonpos fun ℓ ↦ ?_
        split_ifs with hℓ
        · exact le_rfl
        · simpa using hterm_nonpos hu hu ℓ (fun h ↦ hℓ h.2)
      linarith [h0, hrest]
    · simp only [huv, ↓reduceIte]
      exact tsum_nonpos fun ℓ ↦ hterm_nonpos hu hv ℓ (fun h ↦ huv h.1)
  have hdual_ge : (T.card : ℝ) ≤
      (∑ u ∈ T, ∑ v ∈ T, ∑' ℓ : Λ, f (u - v + (ℓ : E))) := by
    rw [poisson_double_sum_periodic]
    have hm0 := (summable_dual_fourier_normSq Λ T f).le_tsum (0 : ZLattice.dual Λ)
      (fun m _ ↦ mul_nonneg (hhat_nonneg m) (Complex.normSq_nonneg _))
    have h0val : (𝓕 (fun x : E ↦ (f x : ℂ)) ((0 : ZLattice.dual Λ) : E)).re *
        Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, ((0 : ZLattice.dual Λ) : E)⟫)) =
        (T.card : ℝ) ^ 2 := by
      simp [hhat0, Complex.normSq_natCast, sq]
    rw [h0val] at hm0
    calc (T.card : ℝ) = (ZLattice.covolume Λ volume)⁻¹ * (T.card : ℝ) ^ 2 := by
          rw [← hcard_cov]; field_simp [hcov_pos.ne']
      _ ≤ (ZLattice.covolume Λ volume)⁻¹ * ∑' m : ZLattice.dual Λ,
            (𝓕 (fun x : E ↦ (f x : ℂ)) m).re *
              Complex.normSq (∑ u ∈ T, cexp (2 * π * I * ⟪u, (m : E)⟫)) :=
          mul_le_mul_of_nonneg_left hm0 (inv_nonneg.mpr hcov_pos.le)
  have hsum_target : (∑ u ∈ T, ∑ v ∈ T, if u = v then (1 : ℝ) else 0) = (T.card : ℝ) := by simp
  have hrow_eq : ∀ u ∈ T, ∀ v ∈ T,
      (∑' ℓ : Λ, f (u - v + (ℓ : E))) = if u = v then (1 : ℝ) else 0 := by
    intro u₀ hu₀ v₀ hv₀
    by_contra hlt_ne
    have hlt : (∑' ℓ : Λ, f (u₀ - v₀ + (ℓ : E))) < if u₀ = v₀ then (1 : ℝ) else 0 :=
      lt_of_le_of_ne (hrow_le u₀ hu₀ v₀ hv₀) hlt_ne
    have hinner_lt : (∑ v ∈ T, ∑' ℓ : Λ, f (u₀ - v + (ℓ : E))) <
        ∑ v ∈ T, if u₀ = v then (1 : ℝ) else 0 :=
      Finset.sum_lt_sum (fun v hv ↦ hrow_le u₀ hu₀ v hv) ⟨v₀, hv₀, hlt⟩
    have houter_lt : (∑ u ∈ T, ∑ v ∈ T, ∑' ℓ : Λ, f (u - v + (ℓ : E))) <
        ∑ u ∈ T, ∑ v ∈ T, if u = v then (1 : ℝ) else 0 :=
      Finset.sum_lt_sum (fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hrow_le u hu v hv)
        ⟨u₀, hu₀, hinner_lt⟩
    linarith [hdual_ge, hsum_target]
  intro p hp q hq hpq
  obtain ⟨u, huT, hpu⟩ := (mem_periodicPointSet (Λ := Λ)).mp hp
  obtain ⟨v, hvT, hqv⟩ := (mem_periodicPointSet (Λ := Λ)).mp hq
  let ℓ : Λ := ⟨(p - u) - (q - v), Λ.sub_mem hpu hqv⟩
  have hpq_eq : p - q = u - v + (ℓ : E) := by dsimp [ℓ]; abel
  rw [hpq_eq]
  by_cases huv : u = v
  · subst huv
    have hℓ0 : ℓ ≠ 0 := by
      intro h0
      apply hpq
      have : p - q = 0 := by simpa [h0] using hpq_eq
      exact sub_eq_zero.mp this
    have heq1 := hrow_eq u huT u huT
    simp only [↓reduceIte, sub_self] at heq1 ⊢
    rw [(summable_real_poisson_left Λ f 0).tsum_eq_add_tsum_ite (0 : Λ)] at heq1
    have h0 : f (0 + ((0 : Λ) : E)) = 1 := by simpa using hf0
    have hite_zero : (∑' m : Λ, if m = 0 then (0 : ℝ) else f (0 + (m : E))) = 0 := by
      linarith [heq1, h0]
    have hsum_ite : Summable (fun m : Λ ↦ if m = 0 then (0 : ℝ) else f (0 + (m : E))) :=
      (summable_real_poisson_left Λ f 0).norm.of_norm_bounded
        (fun m ↦ by by_cases hm : m = 0 <;> simp [hm])
    have hall := tsum_eq_zero_of_nonpos hsum_ite
      (fun m ↦ by
        by_cases hm : m = 0
        · simp [hm]
        · simpa [hm] using hterm_nonpos huT huT m (fun h ↦ hm h.2))
      hite_zero ℓ
    simpa [hℓ0] using hall
  · have heq0 := hrow_eq u huT v hvT
    simp only [huv, ↓reduceIte] at heq0
    exact tsum_eq_zero_of_nonpos (summable_real_poisson_left Λ f (u - v))
      (fun m ↦ hterm_nonpos huT hvT m (fun h ↦ huv h.1)) heq0 ℓ

/-- **Universal periodic optimality reduction**: let `f : 𝓢(E, ℝ)` satisfy the Cohn–Elkies
conditions at cutoff radius `r = 2`, and assume `f x < 0` strictly at every vector `‖x‖ ≥ 2` with
`‖x‖ ^ 2 ∉ {2k : k ≥ 2}`. If `periodicPointSet Λ T` (`IsPeriodicCosetRep Λ T`) is a unit-radius
sphere packing achieving `upperPackingDensity = volume.real (ball 0 1)`, then for **every**
`v₀ ∈ T`, the shifted set `(fun x ↦ x - v₀) '' periodicPointSet Λ T` is the carrier of a rootless
even unimodular full `ℤ`-lattice `L` with `periodicPointSet Λ T = (v₀ + ·) '' L`. -/
theorem forall_mem_rootless_even_unimodular_of_periodic_optimal [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {T : Finset E} (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, 2 ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)
    (hstrict : ∀ x : E, 2 ≤ ‖x‖ → (¬ ∃ k : ℕ, 2 ≤ k ∧ ‖x‖ ^ 2 = 2 * (k : ℝ)) → f x < 0)
    (hrep : IsPeriodicCosetRep Λ T)
    (hpack : IsSpherePacking 1 (periodicPointSet Λ T))
    (hdens : upperPackingDensity 1 (periodicPointSet Λ T) = volume.real (ball (0 : E) 1))
    {v₀ : E} (hv₀T : v₀ ∈ T) :
    ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.IsEven L ∧ ZLattice.IsUnimodular L ∧
      (∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) ∧
      (L : Set E) = (fun x : E ↦ x - v₀) '' periodicPointSet Λ T ∧
      periodicPointSet Λ T = (v₀ + ·) '' (L : Set E) := by
  classical
  have hvol_pos : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
      measure_ball_lt_top.ne
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hcard_cov : (T.card : ℝ) = ZLattice.covolume Λ volume := by
    rw [upperPackingDensity_periodicPointSet Λ hrep hpack] at hdens
    have := (div_eq_iff hcov_pos.ne').mp hdens
    nlinarith
  let T' : Finset E := T.image (fun v ↦ v - v₀)
  have hT'_card : T'.card = T.card :=
    Finset.card_image_of_injective T sub_left_injective
  have h0_mem_T' : (0 : E) ∈ T' := Finset.mem_image.mpr ⟨v₀, hv₀T, sub_self v₀⟩
  have hT'_nonempty : T'.Nonempty := ⟨0, h0_mem_T'⟩
  have hrep' : IsPeriodicCosetRep Λ T' := by
    rw [isPeriodicCosetRep_def]
    intro u₁ hu₁ u₂ hu₂ hne hmem
    rcases Finset.mem_image.mp hu₁ with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨w₂, hw₂, rfl⟩
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (by simp [h])
    have hsub : (w₁ - v₀) - (w₂ - v₀) = w₁ - w₂ := by abel
    exact (isPeriodicCosetRep_def Λ T).mp hrep hw₁ hw₂ hw_ne (hsub ▸ hmem)
  let P' : Set E := periodicPointSet Λ T'
  have hshift_eq : periodicPointSet Λ T = (v₀ + ·) '' P' := by
    ext x
    dsimp only [P', T']
    simp only [mem_periodicPointSet, Finset.mem_image, mem_image]
    constructor
    · rintro ⟨w, hwT, hxw⟩
      refine ⟨x - v₀, ⟨w - v₀, ⟨w, hwT, rfl⟩, ?_⟩, by abel⟩
      have : (x - v₀) - (w - v₀) = x - w := by abel
      rwa [this]
    · rintro ⟨y, ⟨_, ⟨w, hwT, rfl⟩, hyw⟩, rfl⟩
      refine ⟨w, hwT, ?_⟩
      have : (v₀ + y) - w = y - (w - v₀) := by abel
      rwa [this]
  have hpack' : IsSpherePacking 1 P' := by
    rw [isSpherePacking_iff]
    refine ⟨zero_lt_one, fun p hp q hq hpq ↦ ?_⟩
    have hpT : v₀ + p ∈ periodicPointSet Λ T := hshift_eq ▸ ⟨p, hp, rfl⟩
    have hqT : v₀ + q ∈ periodicPointSet Λ T := hshift_eq ▸ ⟨q, hq, rfl⟩
    have hdist := hpack.dist_le hpT hqT (fun h ↦ hpq (add_left_cancel h))
    simpa [dist_add_left] using hdist
  have hcard_cov' : (T'.card : ℝ) = ZLattice.covolume Λ volume := by rw [hT'_card, hcard_cov]
  have hzero_slack := slackness_zero_of_periodic_optimal Λ f hf0 hhat0
    hf_nonpos hhat_nonneg hrep' hpack' hcard_cov'
  have h0P' : (0 : E) ∈ P' := (mem_periodicPointSet (Λ := Λ)).mpr ⟨0, h0_mem_T', by simp⟩
  have heven_diff : ∀ p ∈ P', ∀ q ∈ P', p ≠ q → ∃ m : ℤ, ‖p - q‖ ^ 2 = 2 * (m : ℝ) := by
    intro p hp q hq hpq
    have h2 : 2 ≤ ‖p - q‖ := by
      have := hpack'.dist_le hp hq hpq
      simpa [dist_eq_norm] using this
    have hf_eq := hzero_slack p hp q hq hpq
    have hk : ∃ k : ℕ, 2 ≤ k ∧ ‖p - q‖ ^ 2 = 2 * (k : ℝ) := by
      by_contra hnk
      linarith [hstrict (p - q) h2 hnk]
    obtain ⟨k, _, hk_eq⟩ := hk
    exact ⟨(k : ℤ), by simpa using hk_eq⟩
  let L : Submodule ℤ E := Submodule.span ℤ P'
  have hEven : ZLattice.IsEven L := isEven_span_of_pairwise_even_sq h0P' heven_diff
  have hDisc : DiscreteTopology L := hEven.discreteTopology
  have hInt : ZLattice.IsIntegral L := hEven.isIntegral
  have hΛL : Λ ≤ L := by
    intro x hx
    exact Submodule.subset_span
      ((mem_periodicPointSet (Λ := Λ)).mpr ⟨0, h0_mem_T', by simpa using hx⟩)
  have hFull : IsZLattice ℝ L :=
    ⟨eq_top_iff.2 (IsZLattice.span_top (K := ℝ) (L := Λ) ▸ Submodule.span_mono hΛL)⟩
  have hT'_sub_L : ∀ u ∈ T', u ∈ L := fun u hu ↦
    Submodule.subset_span ((mem_periodicPointSet (Λ := Λ)).mpr ⟨u, hu, by simp⟩)
  have hcovL_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have h1_le_covL : 1 ≤ ZLattice.covolume L volume := by
    have hdet : 1 ≤ ZLattice.covolume L volume ^ 2 := by
      simpa [ZLattice.det_def] using hInt.one_le_det
    nlinarith
  have hcovL_le_1 : ZLattice.covolume L volume ≤ 1 := by
    have hle := card_mul_covolume_le_of_cosetRep Λ L hΛL hT'_sub_L hrep'
    have hpos_card : (0 : ℝ) < (T'.card : ℝ) := Nat.cast_pos.mpr hT'_nonempty.card_pos
    rw [← hcard_cov'] at hle
    nlinarith
  have hcovL_eq_1 : ZLattice.covolume L volume = 1 := le_antisymm hcovL_le_1 h1_le_covL
  have hUnimod : ZLattice.IsUnimodular L :=
    hInt.isUnimodular_iff_covolume_eq_one.mpr hcovL_eq_1
  have hP'_eq_L : P' = (L : Set E) := by
    apply Subset.antisymm Submodule.subset_span
    intro x hxL
    by_contra hx_not
    have hx_not_T' : x ∉ T' := fun hxT' ↦ hx_not
      ((mem_periodicPointSet (Λ := Λ)).mpr ⟨x, hxT', by simp⟩)
    let T'' : Finset E := insert x T'
    have hT''_sub_L : ∀ u ∈ T'', u ∈ L := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hxL
      · exact hT'_sub_L u hu'
    have hrep'' : IsPeriodicCosetRep Λ T'' := by
      rw [isPeriodicCosetRep_def]
      intro u hu v hv huv hmem
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact huv rfl
        · exact hx_not ((mem_periodicPointSet (Λ := Λ)).mpr ⟨v, hv', hmem⟩)
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hx_not ((mem_periodicPointSet (Λ := Λ)).mpr ⟨u, hu',
            by simpa using Λ.neg_mem hmem⟩)
        · exact (isPeriodicCosetRep_def Λ T').mp hrep' hu' hv' huv hmem
    have hle'' := card_mul_covolume_le_of_cosetRep Λ L hΛL hT''_sub_L hrep''
    rw [Finset.card_insert_of_notMem hx_not_T', hcovL_eq_1, mul_one, ← hcard_cov',
      Nat.cast_add, Nat.cast_one] at hle''
    linarith
  have hrootless : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2 := by
    intro x hxL hx0
    have hxP' : x ∈ P' := hP'_eq_L ▸ hxL
    have h2 : 2 ≤ ‖x‖ := by
      have := hpack'.dist_le hxP' h0P' hx0
      simpa [dist_eq_norm] using this
    nlinarith
  have hL_sub_eq : (L : Set E) = (fun x : E ↦ x - v₀) '' periodicPointSet Λ T := by
    rw [← hP'_eq_L, hshift_eq]
    ext y
    simp only [mem_image]
    constructor
    · intro hy
      exact ⟨v₀ + y, ⟨y, hy, rfl⟩, add_sub_cancel_left v₀ y⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa [add_sub_cancel_left] using hz
  exact ⟨L, hDisc, hFull, hEven, hUnimod, hrootless, hL_sub_eq, hP'_eq_L ▸ hshift_eq⟩

/-- **Existential periodic optimality reduction**: under the hypotheses of
`forall_mem_rootless_even_unimodular_of_periodic_optimal`, if `T` is nonempty, then
`periodicPointSet Λ T` equals `v₀ + L` for some `v₀ ∈ T` and a rootless even unimodular full
`ℤ`-lattice `L`. -/
theorem exists_rootless_even_unimodular_of_periodic_optimal [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {T : Finset E} (hT : T.Nonempty) (f : 𝓢(E, ℝ))
    (hf0 : f 0 = 1) (hhat0 : (𝓕 (fun x : E ↦ (f x : ℂ)) 0).re = 1)
    (hf_nonpos : ∀ x : E, 2 ≤ ‖x‖ → f x ≤ 0)
    (hhat_nonneg : ∀ y : E, 0 ≤ (𝓕 (fun x : E ↦ (f x : ℂ)) y).re)
    (hstrict : ∀ x : E, 2 ≤ ‖x‖ → (¬ ∃ k : ℕ, 2 ≤ k ∧ ‖x‖ ^ 2 = 2 * (k : ℝ)) → f x < 0)
    (hrep : IsPeriodicCosetRep Λ T)
    (hpack : IsSpherePacking 1 (periodicPointSet Λ T))
    (hdens : upperPackingDensity 1 (periodicPointSet Λ T) = volume.real (ball (0 : E) 1)) :
    ∃ v₀ ∈ T, ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.IsEven L ∧ ZLattice.IsUnimodular L ∧
      (∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) ∧
      periodicPointSet Λ T = (v₀ + ·) '' (L : Set E) := by
  obtain ⟨v₀, hv₀T⟩ := hT
  obtain ⟨L, hDisc, hFull, hEven, hUnimod, hrootless, _, hper⟩ :=
    forall_mem_rootless_even_unimodular_of_periodic_optimal Λ f hf0 hhat0 hf_nonpos
      hhat_nonneg hstrict hrep hpack hdens hv₀T
  exact ⟨v₀, hv₀T, L, hDisc, hFull, hEven, hUnimod, hrootless, hper⟩

end PeriodicOptimality

end EuclideanGeometry
